import GoogologyProofs.Y.One.ReturnLimit

namespace Googology.Y.One.Graft
open Prime
open BM4 (Column)

/-- Insert a block after the shared leading one. Only positive addresses move. -/
def addr (k i : ℕ) := if i = 0 then 0 else k+i
@[simp] theorem zero (k) : addr k 0 = 0 := rfl
theorem positive {i : ℕ} (k) (h : 0 < i) : addr k i = k+i := ite_eq_right h.ne'
theorem strict (k) : StrictMono (addr k) := by
  intro i j l
  simp only [addr]
  split <;> split <;> omega

structure Pair (k : ℕ) (m t : Layer) : Prop where
  val : ∀ i, t.value (addr k i) = m.value i
  par : ∀ i, t.parent (addr k i) = (m.parent i).map (addr k)

structure Match (k : ℕ) (c b : Column) : Prop where
  ht : b.height = c.height
  par : ∀ r, r < c.height → b.parent r = addr k (c.parent r)

variable {k : ℕ} {m t : Layer}

theorem of_prior (v : ∀ i, t.value (addr k i) = m.value i)
    (p : ∀ i, t.prior (addr k i) = addr k (m.prior i)) : Pair k m t := by
  refine ⟨v,fun i => ?_⟩
  unfold Layer.parent
  rw [v]
  generalize m.value i = y
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [Layer.seek,Layer.seek.eq_1 m,p,v]
    by_cases l : m.prior i < i
    · rw [dite_eq_left (strict k l),dite_eq_left l]
      split
      · rfl
      · exact ih _ l
    · rw [dite_eq_right (mt (strict k).lt_iff_lt.mp l),dite_eq_right l];rfl

theorem Pair.next (a : Pair k m t) : Pair k m.next t.next := by
  apply of_prior
  · intro i
    simp only [Layer.next,a.par,a.val]
    cases m.parent i <;> simp [a.val]
  · intro i
    simp only [Layer.next,a.par]
    cases m.parent i <;> rfl

theorem Pair.summit {m t : Layer} (a : Pair k m t) (i) :
    t.roof (addr k i) = m.roof i ∧ Match k (m.col i) (t.col (addr k i)) := by
  unfold Layer.roof Layer.col
  rw [Layer.climb,Layer.climb.eq_1 m,a.par]
  cases e : m.parent i with
  | none => exact ⟨a.val i,rfl,fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
  | some p =>
    obtain ⟨v,c⟩ := summit a.next i
    refine ⟨v,congrArg Nat.succ c.ht,?_⟩
    intro r hr
    cases r with
    | zero => rfl
    | succ r => exact c.par r (Nat.lt_of_succ_lt_succ hr)
termination_by m.value i
decreasing_by exact (Layer.decreases e).2

abbrev word (x : State) := x.val.val
abbrev gap (p : State) := (word p).length - 1
def attach (p : State) (w : List ℕ) := word p ++ w.tail

theorem size (p : State) : (word p).length = gap p + 1 := by
  have : 0 < (word p).length := List.length_pos_iff.mpr p.property.1
  unfold gap;omega

theorem first (x : State) : (initial (word x)).value 0 = 1 := by
  simp [word,initial,← List.head?_eq_getElem?,(legal x.val.property).2.resolve_left x.property.1]

variable {x p y : State}

theorem length (e : word y = attach p (word x)) :
    (word y).length = gap p + (word x).length := by
  have := size x
  rw [e,attach,List.length_append,List.length_tail,size p]
  omega

theorem val (e : word y = attach p (word x)) (i) :
    (initial (word y)).value (addr (gap p) i) = (initial (word x)).value i := by
  cases i with
  | zero => rw [zero,first,first]
  | succ i =>
    rw [positive _ (by omega),show gap p+(i+1) = (word p).length+i by have := size p;omega,e]
    simp [attach,initial,List.getElem?_append_right]

theorem two_parent {i} (u : (initial (word x)).value i = 2) :
    (initial (word x)).parent i = some 0 := by
  have hi : i < (word x).length := by
    by_contra! b
    simp [initial,List.getElem?_eq_none b] at u
  have a := anchored (legal x.val.property) (size x)
  obtain ⟨j,h⟩ := seek_hit a (i := i) (z := 2) (by have := size x;omega) (by decide) u.ge
  have g := Layer.seek_spec h
  have z : j = 0 := by
    by_contra! b
    have v := x.property.2 j (Nat.pos_of_ne_zero b) (g.1.trans hi)
    omega
  rw [Layer.parent,u,h,z]

theorem search (e : word y = attach p (word x)) (b : (initial (word x)).value 1 = 2)
    (i u : ℕ) (hi : 1 < i) (hu : 2 < u) :
    (initial (word y)).seek (addr (gap p) i) u =
      ((initial (word x)).seek i u).map (addr (gap p)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have f : (initial (word y)).prior (addr (gap p) (i+1)) = addr (gap p) i := by
      change addr (gap p) (i+1)-1 = _
      rw [positive _ (by omega),positive _ (by omega)]
      omega
    have g : (initial (word x)).prior (i+1) = i := rfl
    rw [Layer.seek,Layer.seek.eq_1 (initial (word x)),f,g,dite_eq_left (strict _ (by omega)),
      dite_eq_left (by omega),val e]
    split
    · rfl
    next no =>
      apply ih
      by_contra! l
      exact no (by rw [show i = 1 by omega,b];omega)

theorem aligned (e : word y = attach p (word x)) (b : (initial (word x)).value 1 = 2) :
    Pair (gap p) (initial (word x)) (initial (word y)) := by
  refine ⟨val e,fun i => ?_⟩
  rcases lt_trichotomy ((initial (word x)).value i) 2 with h | h | h
  · rw [Layer.stop (by rw [val e];omega),Layer.stop (by omega)];rfl
  · rw [two_parent (x := y) ((val e i).trans h),two_parent h];rfl
  · have l : 1 < i := by
      by_contra! l
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [first] at h;omega
      · omega
    rw [Layer.parent,Layer.parent,val e]
    exact search e b i _ l h

end Googology.Y.One.Graft

import GoogologyProofs.Y.One.SpineReduced

namespace Googology.Y.One.Spine.Insert
open BM4
variable {c k j i n r : ℕ} {m t : Layer}

/-- Make room for a block of length k just before column c. -/
def move (c k i : ℕ) := if i < c then i else k+i

theorem before (k : ℕ) (h : i < c) : move c k i = i := ite_eq_left h
theorem after (k : ℕ) (h : c ≤ i) : move c k i = k+i := ite_eq_right (by omega)
theorem mono (c k : ℕ) : StrictMono (move c k) := by
  intro i j lt
  unfold move
  split <;> split <;> omega

theorem bound (c k i : ℕ) : move c k i ≤ k+i := by
  unfold move;split <;> omega

theorem shift_parent (k w a : ℕ) (lo : c ≤ j) :
    bump (k+j) w (move c k a) = move c k (bump j w a) := by
  by_cases l : a < c
  · rw [before _ l,bump,ite_eq_left (by omega),bump,ite_eq_left (by omega),before _ l]
  · rw [after _ (by omega : c ≤ a),after _ (by unfold bump;split <;> omega : c ≤ bump j w a),
      Offset.bump_eq]

structure Pair (c k : ℕ) (m t : Layer) : Prop where
  val : ∀ i, t.value (move c k i) = m.value i
  par : ∀ i, t.parent (move c k i) = (m.parent i).map (move c k)

structure Match (c k : ℕ) (src b : Column) : Prop where
  ht : b.height = src.height
  par : ∀ r, r < src.height → b.parent r = move c k (src.parent r)

theorem of_prior (v : ∀ i, t.value (move c k i) = m.value i)
    (p : ∀ i, t.prior (move c k i) = move c k (m.prior i)) : Pair c k m t := by
  refine ⟨v,fun i => ?_⟩
  unfold Layer.parent
  rw [v]
  generalize m.value i = y
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [Layer.seek,Layer.seek.eq_1 m,p,v]
    by_cases l : m.prior i < i
    · rw [dite_eq_left (mono c k l),dite_eq_left l]
      split
      · rfl
      · exact ih _ l
    · rw [dite_eq_right (mt (mono c k).lt_iff_lt.mp l),dite_eq_right l];rfl

theorem Pair.next (a : Pair c k m t) : Pair c k m.next t.next := by
  apply of_prior
  · intro i
    simp only [Layer.next,a.par,a.val]
    cases m.parent i <;> simp [a.val]
  · intro i
    simp only [Layer.next,a.par]
    cases m.parent i <;> rfl

theorem Pair.summit {m t : Layer} (a : Pair c k m t) (i) :
    t.roof (move c k i) = m.roof i ∧ Match c k (m.col i) (t.col (move c k i)) := by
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

variable {s v : Tape}

def Maps (c k : ℕ) (s v : Tape) (n : ℕ) :=
  ∀ i, i < n → Match c k (cell s i) (cell v (move c k i))

theorem inserted (cols : Maps c k s v (n+1)) (z : (cell s n).height = r+1)
    (lo : c ≤ j) (lt : j < n) :
    Maps c k (BM4.insert s n j r) (BM4.insert v (k+n) (k+j) r) (n+(n-j)+1) := by
  intro i hi
  have le := bound c k i
  unfold BM4.insert
  simp only [Nat.add_sub_add_left]
  rw [read_tab hi,read_tab (by omega)]
  by_cases b : i < n
  · rw [ite_eq_left b,ite_eq_left (by omega)]
    exact cols _ (by omega)
  rw [after _ (by omega : c ≤ i),ite_eq_right b,ite_eq_right (show ¬ k+i < k+n by omega)]
  by_cases e : i = n
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have u := cols j (by omega)
    have h := cols n (by omega)
    rw [after _ lo] at u
    rw [after _ (by omega : c ≤ n)] at h
    refine ⟨by simp [splice,u.ht],?_⟩
    intro l hl
    simp only [splice] at hl ⊢
    split
    · exact h.par _ (by omega)
    · exact u.par _ (by omega)
  have u := cols (i-(n-j)) (by omega)
  rw [after _ (by omega : c ≤ i-(n-j))] at u
  rw [ite_eq_right e,ite_eq_right (by omega),show k+i-(n-j) = k+(i-(n-j)) by omega]
  refine ⟨u.ht,fun l h => ?_⟩
  simp only [shift,u.par _ h,shift_parent _ _ _ lo]

theorem expanded (cols : Maps c k s v (n+1)) (l : s.length = n+1)
    (l' : v.length = k+n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lo : c ≤ j) (lt : j < n) (d : ℕ) :
    Maps c k (BM4.expand s d) (BM4.expand v d) (n+d*(n-j)) := by
  induction d generalizing s v n j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    intro i hi
    have le : move c k i ≤ k+i := bound c k i
    simpa only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
      ite_eq_left (show i < s.length-1 by omega),ite_eq_left (show move c k i < v.length-1 by omega)]
      using cols i (by omega)
  | succ d ih =>
    let w := n-j
    have b := cols n (by omega)
    rw [after _ (by omega : c ≤ n)] at b
    have z' := b.ht.trans z
    have p' := b.par r (by omega)
    rw [p,after _ lo] at p'
    have g : grow s = BM4.insert s n j r := by simp [grow,l,z,p]
    have gt : grow v = BM4.insert v (k+n) (k+j) r := by simp [grow,l',z',p']
    have endCol : cell (grow s) (n+w) = shift j w (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [w]
    have next : Maps c k (grow s) (grow v) (n+w+1) := by
      rw [g,gt]
      exact inserted cols z lo lt
    have hz : (cell (grow s) (n+w)).height = r+1 := by rw [endCol];exact z
    have hp : (cell (grow s) (n+w)).parent r = n := by
      rw [endCol];simp [shift,p,bump,w,Nat.add_sub_of_le lt.le]
    have b' := ih next (by simp [g,BM4.insert,w])
      (by simp [gt,BM4.insert,w,Nat.add_assoc,Nat.add_sub_add_left]) hz hp (by omega) (by omega)
    rw [show n+w-n = w by omega] at b'
    simp only [BM4.expand,Function.iterate_succ_apply,Nat.succ_mul]
    rw [show n+(d*(n-j)+(n-j)) = n+w+d*w by unfold w;omega]
    exact b'

theorem read_eq {f g : ℕ → ℕ} (a : Maps c k s v n)
    (vals : ∀ i, i < n → g (move c k i) = f i) {i} (hi : i < n) (r) :
    integrate v g (move c k i) r = integrate s f i r := by
  have b := a i hi
  rw [integrate,integrate.eq_1 s f i r]
  by_cases u : r < (cell s i).height
  · rw [b.ht,b.par _ u]
    by_cases l : (cell s i).parent r < i
    · rw [dite_eq_left ⟨u,mono c k l⟩,dite_eq_left ⟨u,l⟩,
        read_eq a vals hi (r+1),read_eq a vals (l.trans hi) r]
    · rw [dite_eq_right (fun h => l ((mono c k).lt_iff_lt.mp h.2)),dite_eq_right (by omega),vals i hi]
  · rw [dite_eq_right (by rw [b.ht];omega),dite_eq_right (by omega),vals i hi]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end Googology.Y.One.Spine.Insert

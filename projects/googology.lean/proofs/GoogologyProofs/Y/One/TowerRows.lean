import GoogologyProofs.Y.One.TowerFrame

namespace Googology.Y.One.Tower
open Prime Graft

variable {x : State} (t : Frame) (l : word x < [1,3]) {i : ℕ}
include l

theorem diff (i) : (dst t x).next.value (addr (off t) i) = (src x).next.value i := by
  by_cases zero : i = 0
  · subst i
    have stop (m : Layer) : m.parent 0 = none := by rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
    simp [Layer.next,stop]
  have pos := Nat.pos_of_ne_zero zero
  have f : addr (off t) i = atCol t i := by rw [Graft.positive _ pos,(layout t).pos _ pos]
  rw [f]
  by_cases h : i < (word x).length
  · simp only [Layer.next,bottom t l pos]
    cases eq : (src x).parent i with
    | none => rfl
    | some j =>
      have b := (Layer.hit eq).1.trans h
      simp only [Option.map_some,value t h,value t b]
      omega
  obtain ⟨a,b⟩ := outside t (le_of_not_gt h)
  simp [Layer.next,Layer.stop a.le,Layer.stop b.le]

theorem raised (i z) (hz : 1 < z) (h : z ≤ (src x).next.value i) :
    (dst t x).next.seek (addr (off t) i) z =
      ((src x).next.seek i z).map (addr (off t)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨j,e,u,pos⟩ := Panel.parent_pos l (hz.trans_le h)
    change 0 < (src x).next.value j at pos
    have lt := (Layer.hit e).1
    have a : (src x).next.prior i = j := by simp [Layer.next,e]
    have b : (dst t x).next.prior (addr (off t) i) = addr (off t) j := by
      have same (k) (g : 0 < k) : addr (off t) k = atCol t k := by
        rw [Graft.positive _ g,(layout t).pos _ g]
      rw [same i (by omega),same j u]
      change ((dst t x).parent (atCol t i)).getD _ = _
      rw [bottom t l (u.trans lt),e];rfl
    rw [Layer.seek,Layer.seek.eq_1 (src x).next,b,a,dite_eq_left (strict _ lt),dite_eq_left lt,diff t l]
    split
    · rfl
    next no => exact ih j lt (by omega)

theorem aligned : Pair (off t) (src x).next (dst t x).next := by
  refine ⟨diff t l,fun i => ?_⟩
  by_cases h : 1 < (src x).next.value i
  · rw [Layer.parent,Layer.parent,diff t l]
    exact raised t l i _ h le_rfl
  · rw [Layer.stop (by rw [diff t l];omega),Layer.stop (by omega)];rfl

theorem summit (pos : 0 < i) (hi : i < (word x).length) :
    (dst t x).roof (atCol t i) = 1 ∧
    Along (atCol t) ((src x).col i) ((dst t x).col (atCol t i)) := by
  let k := off t
  have eq : addr k i = atCol t i := by rw [Graft.positive _ pos,(layout t).pos _ pos]
  obtain ⟨v,c⟩ := (aligned t l).summit i
  rw [eq] at v c
  have one : (src x).roof i = 1 := roof l i hi
  obtain ⟨q,h⟩ := seek_hit (anchored (legal x.val.property) (size x)) (i := i)
    (by have := size x;omega) (x.property.2 _ pos hi) le_rfl
  change (src x).parent i = some q at h
  have r := bottom t l pos
  rw [h] at r
  have nz (j) (g : j < ((src x).next.col i).height) :
      0 < ((src x).next.col i).parent j := by
    have z : j+1 < ((src x).col i).height := by
      unfold Layer.col
      rw [Layer.climb,h]
      exact Nat.succ_lt_succ g
    have up := (src x).parent_height i _ z
    have par : ((src x).col i).parent (j+1) = ((src x).next.col i).parent j := by
      unfold Layer.col
      rw [Layer.climb,h];rfl
    rw [par] at up
    apply Nat.pos_of_ne_zero
    intro b
    have ht : ((src x).col 0).height = 0 := by
      unfold Layer.col
      rw [Layer.climb,Layer.stop (first x).le];rfl
    rw [b,ht] at up;omega
  unfold Layer.col Layer.roof at one ⊢
  rw [Layer.climb,h] at one
  rw [Layer.climb,r,Layer.climb.eq_1 (src x),h]
  refine ⟨v.trans one,congrArg Nat.succ c.ht,?_⟩
  intro j g
  cases j with
  | zero => rfl
  | succ j =>
    have b : j < ((src x).next.col i).height := Nat.lt_of_succ_lt_succ g
    have f := c.par j b
    rw [Graft.positive _ (nz j b),← (layout t).pos _ (nz j b)] at f
    exact f


open BM4 (Tape cell)
variable {s v : Tape} {n : ℕ} {f g : ℕ → ℕ}

omit l in
theorem read_eq (a : Layout.Maps (atCol t) s v n)
    (cap : ∀ i, 0 < i → i < n → g (atCol t i) = 1 ∧ f i = 1)
    (base : ∀ r, integrate v g (atCol t 0) r = integrate s f 0 r + (if r = 0 then t.n+1 else 0))
    (big : ∀ i, 0 < i → i < n → 1 < integrate s f i 0) {i} (hi : i < n) (r) :
    integrate v g (atCol t i) r = integrate s f i r + (if r = 0 then t.n+1 else 0) := by
  by_cases z : i = 0
  · subst i;exact base r
  have pos := Nat.pos_of_ne_zero z
  have b := a i pos hi
  have cc := cap i pos hi
  by_cases h : r < (cell s i).height ∧ (cell s i).parent r < i
  · rw [integrate,integrate.eq_1 s f i r,b.ht,b.par _ h.1,
      dite_eq_left ⟨h.1,(layout t).mono h.2⟩,dite_eq_left h,
      read_eq a cap base big hi (r+1),read_eq a cap base big (h.2.trans hi) r]
    simp [Nat.add_assoc]
  · have nz : r ≠ 0 := by
      intro e
      subst r
      have l := big i pos hi
      rw [integrate,dite_eq_right h,cc.2] at l
      exact lt_irrefl _ l
    have no : ¬ (r < (cell v (atCol t i)).height ∧ (cell v (atCol t i)).parent r < atCol t i) := by
      rw [b.ht]
      rintro ⟨u,e⟩
      rw [b.par _ u] at e
      exact h ⟨u,(layout t).mono.lt_iff_lt.mp e⟩
    rw [integrate,integrate.eq_1 s f i r,dite_eq_right no,dite_eq_right h,cc.1,cc.2,
      ite_eq_right nz,Nat.add_zero]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end Googology.Y.One.Tower

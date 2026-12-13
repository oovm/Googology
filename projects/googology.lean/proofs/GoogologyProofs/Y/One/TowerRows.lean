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

/-- Above the bottom row a read never depends on the distinguished root. -/
def ProtectedRows (s : Tape) : Prop :=
  ∀ i r, r < (cell s i).height → (cell s i).parent r = 0 → r = 0

omit l in
theorem protected_expand (a : ProtectedRows s) (d : ℕ) : ProtectedRows (BM4.expand s d) := by
  have grow {u : Tape} (h : ProtectedRows u) : ProtectedRows (BM4.grow u) := by
    let j := u.length - 1
    cases z : (cell u j).height with
    | zero => simpa only [BM4.grow,← show j = u.length - 1 from rfl,z] using h
    | succ k =>
      let p := (cell u j).parent k
      have e : BM4.grow u = BM4.insert u j p k := by
        simp only [BM4.grow,← show j = u.length - 1 from rfl,z];rfl
      rw [e]
      intro i r hi hp
      by_cases b : i < j+(j-p)+1
      · simp only [BM4.insert,BM4.read_tab b] at hi hp
        by_cases old : i < j
        · rw [ite_eq_left old] at hi hp;exact h _ _ hi hp
        rw [ite_eq_right old] at hi hp
        by_cases eq : i = j
        · simp only [ite_eq_left eq,BM4.splice] at hi hp
          split at hp
          · exact h j _ (by omega) hp
          · exact h p _ (by omega) hp
        · simp only [ite_eq_right eq,BM4.shift,BM4.bump] at hi hp
          exact h _ _ hi (by split at hp <;> omega)
      · have miss : (BM4.insert u j p k).length ≤ i := by simpa [BM4.insert] using le_of_not_gt b
        simp only [BM4.cell,List.getElem?_eq_none miss] at hi
        exact (Nat.not_lt_zero _ hi).elim
  have it : ProtectedRows (BM4.grow^[d] s) := by
    induction d with
    | zero => exact a
    | succ d ih => rw [Function.iterate_succ_apply'];exact grow ih
  intro i r hi hp
  simp only [BM4.expand,cell,List.getElem?_dropLast] at hi hp
  by_cases b : i < (BM4.grow^[d] s).length - 1
  · rw [ite_eq_left b] at hi hp;exact it _ _ hi hp
  · rw [ite_eq_right b] at hi;exact (Nat.not_lt_zero _ hi).elim

omit l in
theorem read_eq (a : Layout.Maps (atCol t) s v n)
    (cap : ∀ i, 0 < i → i < n → g (atCol t i) = 1 ∧ f i = 1)
    (safe : ProtectedRows s) (base : integrate v g (atCol t 0) 0 = integrate s f 0 0 + (t.n+1))
    (big : ∀ i, 0 < i → i < n → 1 < integrate s f i 0) {i} (hi : i < n) (r) (useRoot : i = 0 → r = 0) :
    integrate v g (atCol t i) r = integrate s f i r + (if r = 0 then t.n+1 else 0) := by
  by_cases z : i = 0
  · subst i;rw [useRoot rfl];exact base
  have pos := Nat.pos_of_ne_zero z
  have b := a i pos hi
  have cc := cap i pos hi
  by_cases h : r < (cell s i).height ∧ (cell s i).parent r < i
  · rw [integrate,integrate.eq_1 s f i r,b.ht,b.par _ h.1,
      dite_eq_left ⟨h.1,(layout t).mono h.2⟩,dite_eq_left h,
      read_eq a cap safe base big hi (r+1) (by omega),
      read_eq a cap safe base big (h.2.trans hi) r (safe _ _ h.1)]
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

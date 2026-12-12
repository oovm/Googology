import GoogologyProofs.Y.One.Graft

namespace Googology.Y.One.Graft
open BM4
variable {k j n r : ℕ} {s t : Tape}

/-- Outside the distinguished root, column addresses are translated by
a constant. A root represented by a whole block is checked separately. -/
structure Layout (k : ℕ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  pos : ∀ i, 0 < i → f i = k+i

structure Along (f : ℕ → ℕ) (c b : Column) : Prop where
  ht : b.height = c.height
  par : ∀ r, r < c.height → b.parent r = f (c.parent r)

namespace Layout
variable {f : ℕ → ℕ} (a : Layout k f)

include a in
theorem le (i) : f i ≤ k+i := by
  have g := a.mono (Nat.lt_succ_self i)
  rw [a.pos _ (Nat.succ_pos _)] at g
  omega

def Maps (f : ℕ → ℕ) (s t : Tape) (n : ℕ) :=
  ∀ i, 0 < i → i < n → Along f (cell s i) (cell t (f i))

include a
theorem bump_addr (lo : 0 < j) (w p : ℕ) :
    bump (k+j) w (f p) = f (bump j w p) := by
  by_cases h : p = 0
  · subst p
    rw [bump,ite_eq_left ((a.mono lo).trans_eq (a.pos j lo)),bump,ite_eq_left lo]
  · rw [a.pos _ (Nat.pos_of_ne_zero h),Offset.bump_eq,a.pos _ (by unfold bump;split <;> omega)]

theorem inserted (cols : Maps f s t (n+1)) (z : (cell s n).height = r+1)
    (lo : 0 < j) (lt : j < n) :
    Maps f (BM4.insert s n j r) (BM4.insert t (k+n) (k+j) r) (n+(n-j)+1) := by
  intro i pi hi
  have le : f i ≤ k+i := a.le i
  unfold BM4.insert
  simp only [Nat.add_sub_add_left]
  rw [read_tab hi,read_tab (by omega)]
  by_cases b : i < n
  · rw [ite_eq_left b,ite_eq_left (by omega)]
    exact cols _ pi (by omega)
  rw [a.pos _ (by omega : 0 < i),ite_eq_right b,ite_eq_right (show ¬ k+i < k+n by omega)]
  by_cases e : i = n
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have u := cols j lo (by omega)
    have v := cols n (by omega) (by omega)
    rw [a.pos _ lo] at u
    rw [a.pos _ (by omega : 0 < n)] at v
    refine ⟨by simp [splice,u.ht],?_⟩
    intro l h
    simp only [splice] at h ⊢
    split
    · exact v.par _ (by omega)
    · exact u.par _ (by omega)
  have u := cols (i-(n-j)) (by omega) (by omega)
  rw [a.pos _ (by omega : 0 < i-(n-j))] at u
  rw [ite_eq_right e,ite_eq_right (by omega),show k+i-(n-j) = k+(i-(n-j)) by omega]
  refine ⟨u.ht,fun l h => ?_⟩
  simp only [shift,u.par _ h,a.bump_addr lo]

theorem expanded (cols : Maps f s t (n+1)) (l : s.length = n+1)
    (l' : t.length = k+n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lo : 0 < j) (lt : j < n) (d : ℕ) :
    Maps f (BM4.expand s d) (BM4.expand t d) (n+d*(n-j)) := by
  induction d generalizing s t n j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    intro i pi hi
    have le : f i ≤ k+i := a.le i
    simpa only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
      ite_eq_left (show i < s.length-1 by omega),ite_eq_left (show f i < t.length-1 by omega)]
      using cols i pi (by omega)
  | succ d ih =>
    let w := n-j
    have b := cols n (by omega) (by omega)
    rw [a.pos _ (by omega : 0 < n)] at b
    have z' := b.ht.trans z
    have p' := b.par r (by omega)
    rw [p,a.pos _ lo] at p'
    have g : grow s = BM4.insert s n j r := by simp [grow,l,z,p]
    have gt : grow t = BM4.insert t (k+n) (k+j) r := by simp [grow,l',z',p']
    have endCol : cell (grow s) (n+w) = shift j w (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [w]
    have next : Maps f (grow s) (grow t) (n+w+1) := by
      rw [g,gt]
      exact a.inserted cols z lo lt
    have hz : (cell (grow s) (n+w)).height = r+1 := by rw [endCol];exact z
    have hp : (cell (grow s) (n+w)).parent r = n := by
      rw [endCol];simp [shift,p,bump,w,Nat.add_sub_of_le lt.le]
    have b' := ih next (by simp [g,BM4.insert,w])
      (by simp [gt,BM4.insert,w,Nat.add_assoc,Nat.add_sub_add_left]) hz hp (by omega) (by omega)
    rw [show n+w-n = w by omega] at b'
    simp only [BM4.expand,Function.iterate_succ_apply,Nat.succ_mul]
    rw [show n+(d*(n-j)+(n-j)) = n+w+d*w by unfold w;omega]
    exact b'

end Layout

def Maps (k : ℕ) (s t : Tape) (n : ℕ) :=
  ∀ i, i < n → Match k (cell s i) (cell t (addr k i))

theorem expanded (a : Maps k s t (n+1)) (l : s.length = n+1)
    (l' : t.length = k+n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lo : 0 < j) (lt : j < n) (d : ℕ) :
    Maps k (BM4.expand s d) (BM4.expand t d) (n+d*(n-j)) := by
  have layout : Layout k (addr k) := ⟨strict k,fun _ h => positive k h⟩
  have apply : Layout.Maps (addr k) s t (n+1) := fun i _ h => ⟨(a i h).ht,(a i h).par⟩
  have b := layout.expanded apply l l' z p lo lt d
  intro i hi
  by_cases u : 0 < i
  · exact ⟨(b _ u hi).ht,(b _ u hi).par⟩
  have first {v : Tape} (len : 1 < v.length) : cell (BM4.expand v d) 0 = cell v 0 := by
    have pre : v.dropLast <+: BM4.expand v d := by
      clear b hi
      induction d with
      | zero => exact List.prefix_rfl
      | succ d ih =>
        unfold BM4.expand
        rw [Function.iterate_succ_apply']
        exact ih.trans (grow_prefix _)
    unfold cell
    rw [List.prefix_iff_getElem?.mp pre 0 (by simp;omega),List.getElem_dropLast,
      List.getElem?_eq_getElem (by omega)]
  rw [show i = 0 by omega,zero,first (by omega),first (by omega)]
  exact a 0 (by omega)

theorem read_eq {f g : ℕ → ℕ} (a : Maps k s t n)
    (v : ∀ i, i < n → g (addr k i) = f i) {i} (hi : i < n) (r) :
    integrate t g (addr k i) r = integrate s f i r := by
  have b := a i hi
  rw [integrate,integrate.eq_1 s f i r]
  by_cases u : r < (cell s i).height
  · rw [b.ht,b.par _ u]
    by_cases l : (cell s i).parent r < i
    · rw [dite_eq_left ⟨u,strict k l⟩,dite_eq_left ⟨u,l⟩,
        read_eq a v hi (r+1),read_eq a v (l.trans hi) r]
    · rw [dite_eq_right (fun h => l ((strict k).lt_iff_lt.mp h.2)),dite_eq_right (by omega),v i hi]
  · rw [dite_eq_right (by rw [b.ht];omega),dite_eq_right (by omega),v i hi]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end Googology.Y.One.Graft

import GoogologyProofs.Y.One.PanelRows

namespace Googology.Y.One.Panel
open BM4 Graft

variable {s t : Tape} {n k : ℕ} {f g : ℕ → ℕ}

theorem read_eq (a : Layout.Maps (atCol k) s t n)
    (cap : ∀ i, 0 < i → i < n → g (atCol k i) = 1 ∧ f i = 1)
    (base : ∀ r, integrate t g (atCol k 0) r = integrate s f 0 r + (if r = 0 then 1 else 0))
    (big : ∀ i, 0 < i → i < n → 1 < integrate s f i 0) {i} (hi : i < n) (r) :
    integrate t g (atCol k i) r = integrate s f i r + (if r = 0 then 1 else 0) := by
  by_cases z : i = 0
  · subst i;exact base r
  have pos := Nat.pos_of_ne_zero z
  have b := a i pos hi
  have v := cap i pos hi
  by_cases h : r < (cell s i).height ∧ (cell s i).parent r < i
  · rw [integrate,integrate.eq_1 s f i r,b.ht,b.par _ h.1,
      dite_eq_left ⟨h.1,(layout k).mono h.2⟩,dite_eq_left h,
      read_eq a cap base big hi (r+1),read_eq a cap base big (h.2.trans hi) r]
    simp [Nat.add_assoc]
  · have nz : r ≠ 0 := by
      intro e
      subst r
      have l := big i pos hi
      rw [integrate,dite_eq_right h,v.2] at l
      exact lt_irrefl _ l
    have no : ¬ (r < (cell t (atCol k i)).height ∧ (cell t (atCol k i)).parent r < atCol k i) := by
      rw [b.ht]
      rintro ⟨u,e⟩
      rw [b.par _ u] at e
      exact h ⟨u,(layout k).mono.lt_iff_lt.mp e⟩
    rw [integrate,integrate.eq_1 s f i r,dite_eq_right no,dite_eq_right h,v.1,v.2,
      ite_eq_right nz,Nat.add_zero]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem old {m : Layer} {i} (hi : i < n) (d) :
    cell (BM4.expand (m.diagram n) d) i = m.col i := by
  have pre : (m.diagram n).dropLast <+: BM4.expand (m.diagram n) d := by
    induction d with
    | zero => exact List.prefix_rfl
    | succ d ih =>
      unfold BM4.expand
      rw [Function.iterate_succ_apply']
      exact ih.trans (grow_prefix _)
  have h : i < (m.diagram n).length := by simp [Layer.diagram];omega
  have e : cell (m.diagram n) i = m.col i := read_tab (by omega)
  unfold cell at e ⊢
  rw [List.prefix_iff_getElem?.mp pre i (by simp [Layer.diagram,hi]),List.getElem_dropLast]
  rw [List.getElem?_eq_getElem h] at e
  exact e

theorem origin_at {j i} (lo : 0 < j) (u : 0 < i) (k n) :
    origin (k+n) (k+j) (atCol k i) = atCol k (origin n j i) := by
  rw [(layout k).pos _ u,Offset.source,(layout k).pos _ (by unfold origin;split <;> omega)]

end Googology.Y.One.Panel

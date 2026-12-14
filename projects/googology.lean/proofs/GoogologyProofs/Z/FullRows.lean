import GoogologyProofs.Z.Spectrum
import GoogologyProofs.Z.Orders

noncomputable section
namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal

/-- A comparison can be re-certified in a larger language. This statement
    concerns the certificate, not strict growth of the sequence of ordinals. -/
theorem full_ticket {c : Ticket} {k n : Nat} (g : c.rows = some k) (l : k ≤ n+1) :
    ∃ d : Ticket, d.code = c.code ∧ d.rows = some (n+1) := by
  obtain ⟨a,e,q⟩ := c.correct g
  have cost := Nat.le_of_succ_le_succ (q.le.trans l)
  cases n with
  | zero => exact ⟨c,rfl,by rw [g,q.symm,Nat.eq_zero_of_le_zero cost]⟩
  | succ n =>
    have p : Provable (n+1) (Form.include₂ (Arithmetic.inductionOn c.code)) := by
      generalize c.code = R at e cost ⊢
      cases e with
      | nat => exact ((First.induction_iff Natural.presentation.arith).mpr
          First.Number.natural_ti).weaken (by omega)
      | proof t => exact ⟨t,cost⟩
    obtain ⟨t,b⟩ := p
    have w : ∃ d : Deriv (Form.include₂ (Arithmetic.inductionOn c.code)), d.cost = n+1 := by
      cases n with
      | zero =>
        refine ⟨t,Nat.le_antisymm b ?_⟩
        change 1 ≤ t.cost
        exact (le_max_right (Form.include₂ (progressive c.code)).level 1).trans t.level_le
      | succ n =>
        let f := Form.include₂ (Arithmetic.inductionOn c.code)
        let r := Form.sets n (.eq .zero .zero)
        let d : Deriv f := .mp (.mp (.ax (.konst f r)) t) (.setGen n (.ax (.refl .zero)))
        have u : f.level ≤ t.cost := t.level_le
        refine ⟨d,?_⟩
        change max (max (max f.level (max (max (n+2) 1) f.level)) t.cost)
          (max (n+2) 1) = n+2
        omega
    obtain ⟨d,h⟩ := w
    exact ⟨ticket (.proof d),rfl,by rw [ticket_rows _ a,Evidence.cost,h]⟩

theorem same_code {c d : Ticket} {k l} (h : c.rows = some k) (g : d.rows = some l)
    (e : c.code = d.code) (a : Point) : rank (.inr (c,a)) = rank (.inr (d,a)) := by
  rw [point_rank h,point_rank g]
  exact (show ∀ p q, p = q → ∀ w : (machine p).Terminates, ∀ v : (machine q).Terminates,
    (machine p).ordinalRank w a = (machine q).ordinalRank v a from by
      rintro _ _ rfl _ _; rfl) _ _ e _ _

/-- All lower ordinals occur with the row budget met exactly. -/
theorem full_point (n : Nat) {α : O} (l : α < Sorts.pto n) :
    ∃ (c : Ticket) (a : Point), c.rows = some (n+1) ∧ program.Steps (.inr (c,a)) (.inl (.finite (n+1))) ∧
      rank (.inr (c,a)) = α := by
  rw [Sorts.exact_finite,← finite_exact,height,rank,program.rank_eq] at l
  obtain ⟨⟨z,h⟩,u⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨c,x,k,g,f,rfl⟩ := (start_iff ..).mp h
  obtain ⟨d,eq,r⟩ := full_ticket (n := n) g f
  let s : Node := .inr (d,⟨x,[]⟩)
  have start : program.Step s (.inl (.finite (n+1))) :=
    (start_iff ..).mpr ⟨d,x,_,r,le_rfl,rfl⟩
  have v : α ≤ rank s := (Order.lt_succ_iff.mp u).trans_eq (same_code g r eq.symm _)
  rcases v.eq_or_lt with e|e
  · exact ⟨d,_,r,.single start,e.symm⟩
  obtain ⟨t,p,b⟩ := (program.rank_spectrum wf s α).mpr e
  obtain ⟨a,rfl⟩ := keeps_ticket p
  exact ⟨d,a,r,.tail p start,b⟩

theorem exact_rows (n : Nat) (α : O) :
    (∃ m : List (List Nat), m.length = n+1 ∧
      zms.vm.Steps (.rows m) (.seed (.finite (n+1))) ∧
      zms.vm.ordinalRank zms.terminates (.rows m) = α) ↔ α < Sorts.pto n := by
  constructor
  · rintro ⟨m,_,p,e⟩
    rw [Sorts.exact_finite,← finite_exact]
    exact (zms.spectrum _ _).mp ⟨_,p,e⟩
  · intro h
    obtain ⟨c,a,g,p,r⟩ := full_point n h
    refine ⟨grid c a.pos (batches (index c) a.pending),?_,?_,?_⟩
    · simpa [grid] using ticket_index g
    · exact (zms.paths (s := .inl (.finite (n+1)))).mpr ⟨_,p,rfl⟩
    · exact (zms.exact_rank (.inr (c,a))).trans r

theorem exact_words (n : Nat) (α : O) :
    (∃ r, zss.vm.Steps (0 :: n :: r) [1,n+1] ∧ zssRank (0 :: n :: r) = α) ↔
      α < Sorts.pto n := by
  constructor
  · rintro ⟨r,p,e⟩
    rw [Sorts.exact_finite,← finite_exact]
    exact (zss.spectrum _ _).mp ⟨_,p,e⟩
  · intro h
    obtain ⟨c,a,g,p,r⟩ := full_point n h
    have t : index c = n := Nat.succ.inj (ticket_index g)
    refine ⟨row c a,?_,?_⟩
    · subst n
      exact (zss.paths (s := .inl (.finite (index c+1)))).mpr ⟨_,p,rfl⟩
    · rw [← t]
      exact (zss.exact_rank (.inr (c,a))).trans r

end Googology.Z.Trial

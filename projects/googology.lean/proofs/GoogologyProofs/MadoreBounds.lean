import GoogologyProofs.Calibration
import GoogologyProofs.Madore

/-! The uncountable generator must not create new countable values
between ε₀ and Ω. In particular, powers with base zero need a separate case. -/
noncomputable section
namespace Googology.Madore
open Ordinal Set
open scoped Ordinal

private theorem stage_mono (a : O) : Monotone (stage a psi) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inl (Or.inl (Or.inl (Or.inl hx)))

private theorem pair_mem {a x y : O} (hx : x ∈ closure a) (hy : y ∈ closure a) :
    x + y ∈ closure a ∧ x * y ∈ closure a ∧ x ^ y ∈ closure a := by
  obtain ⟨m, h⟩ := mem_iUnion.mp hx
  obtain ⟨n, k⟩ := mem_iUnion.mp hy
  have u := stage_mono a (le_max_left m n) h
  have v := stage_mono a (le_max_right m n) k
  exact ⟨mem_iUnion.mpr ⟨max m n + 1, .inl (.inl (.inl (.inr ⟨_, u, _, v, rfl⟩)))⟩,
    mem_iUnion.mpr ⟨max m n + 1, .inl (.inl (.inr ⟨_, u, _, v, rfl⟩))⟩,
    mem_iUnion.mpr ⟨max m n + 1, .inl (.inr ⟨_, u, _, v, rfl⟩)⟩⟩

theorem cantor_mem (a : O) (t : Cantor.Term) : Cantor.denote t ∈ closure a := by
  have base (x : O) (h : x ∈ ({0, 1, ω, ω₁} : Set O)) : x ∈ closure a :=
    mem_iUnion.mpr ⟨0, h⟩
  induction t with
  | zero => exact base 0 (by simp)
  | cons _ _ he ht => exact (pair_mem (pair_mem (base ω (by simp)) he).2.2 ht).1

private theorem gap {x : O} (h : x ∈ closure 0) : x < ε₀ ∨ ω₁ ≤ x := by
  have z : (0 : O) < ε₀ := epsilon_pos _
  have o : (1 : O) < ε₀ := one_lt_omega0.trans (omega0_lt_epsilon _)
  have add := isPrincipal_add_omega0_opow (ε₀ : O)
  have mul := isPrincipal_mul_omega0_opow_opow (ε₀ : O)
  simp only [omega0_opow_epsilon] at add mul
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  clear h
  induction n generalizing x with
  | zero =>
    simp only [stage, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact .inl z
    · exact .inl o
    · exact .inl (omega0_lt_epsilon _)
    · exact .inr le_rfl
  | succ n ih =>
    rcases hn with (((h | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
      ⟨a, ha, b, hb, rfl⟩) | ⟨a, ⟨_, lt⟩, rfl⟩
    · exact ih h
    · rcases ih ha with u | u
      · rcases ih hb with v | v
        · exact .inl (add u v)
        · exact .inr (v.trans le_add_self)
      · exact .inr (u.trans le_self_add)
    · rcases eq_zero_or_pos a with rfl | pa
      · exact .inl (by simp)
      rcases eq_zero_or_pos b with rfl | pb
      · exact .inl (by simp)
      rcases ih ha with u | u
      · rcases ih hb with v | v
        · exact .inl (mul u v)
        · exact .inr (v.trans (Ordinal.le_mul_right _ pa))
      · exact .inr (u.trans (Ordinal.le_mul_left _ pb))
    · rcases eq_zero_or_pos b with rfl | pb
      · exact .inl (by simpa using o)
      rcases ih ha with u | u
      · rcases ih hb with v | v
        · exact .inl (isPrincipal_opow_epsilon _ u v)
        rcases le_or_gt a 1 with le | gt
        · exact .inl ((opow_le_opow_left _ le).trans_lt (by simpa using o))
        · exact .inr (v.trans (right_le_opow _ gt))
      · exact .inr (u.trans (left_le_opow _ pb))
    · exact (not_lt_of_ge (show (0 : O) ≤ a from zero_le) lt).elim

theorem countable_zero : closure 0 ∩ Iio (ω₁ : O) = Iio ε₀ := by
  ext x
  constructor
  · rintro ⟨hx, lt⟩
    exact (gap hx).resolve_right (not_le_of_gt lt)
  · intro lt
    obtain ⟨t, _, rfl, _⟩ := Cantor.represent x lt
    exact ⟨cantor_mem _ t, lt_of_lt_of_le (show Cantor.denote t < ε₀ from lt)
      epsilon_zero_lt_omega_one.le⟩

theorem psi_zero : psi 0 = ε₀ := by
  apply le_antisymm
  · rw [psi_eq]
    refine csInf_le' ⟨epsilon_zero_lt_omega_one, fun h => ?_⟩
    exact (gap h).elim (lt_irrefl _) epsilon_zero_lt_omega_one.not_ge
  · apply le_of_not_gt
    intro a
    exact (spec 0).2 (show psi 0 ∈ closure 0 ∩ Iio (ω₁ : O) from
      countable_zero.symm ▸ (show psi 0 ∈ Iio (ε₀ : O) from a)).1

end Googology.Madore

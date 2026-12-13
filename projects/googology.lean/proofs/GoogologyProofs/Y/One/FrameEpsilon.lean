import GoogologyProofs.Y.One.FrameStable

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Nest (up)

variable {s : Word} {n : ℕ} {α ξ : O}

/-- The least fixed point of exponentiation above the starting price. -/
theorem nest_least (α : O) :
    let r := ⨆ d, nest α d
    α < r ∧ ω ^ r = r ∧ ∀ β : O, α < β → ω ^ β = β → r ≤ β := by
  intro r
  have high : α < r := (lt_add_of_pos_right α (opow_pos α omega0_pos)).trans_le
    (Ordinal.le_iSup (nest α) 1)
  have fp : ω ^ r = r := by
    refine le_antisymm ?_ (isNormal_opow one_lt_omega0).strictMono.le_apply
    have c : ω ^ r = ⨆ d, ω ^ nest α d :=
      (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [c]
    exact Ordinal.iSup_le fun d =>
      (show ω ^ nest α d ≤ nest α (d+1) from le_add_self).trans (Ordinal.le_iSup _ _)
  refine ⟨high,fp,fun β above fixed => ?_⟩
  apply Ordinal.iSup_le
  intro d
  induction d with
  | zero => exact above.le
  | succ d ih =>
    have eq : α + ω ^ β = β := (add_omega0_opow (above.trans_eq fixed.symm)).trans fixed
    exact (add_le_add_right (opow_le_opow_right omega0_pos ih) α).trans_eq eq

theorem next (ξ : O) : (⨆ d, nest (epsilon ξ) d) = epsilon (ξ+1) := by
  obtain ⟨lt,fp,least⟩ := nest_least (epsilon ξ)
  have norm := Prime.normal_epsilon.strictMono
  apply le_antisymm
  · exact least _ (norm (by rw [← Order.succ_eq_add_one];exact Order.lt_succ _))
      (omega0_opow_epsilon _)
  · obtain ⟨i,e⟩ := mem_range_epsilon.mpr fp
    rw [← e,← Order.succ_eq_add_one]
    exact norm.monotone (Order.succ_le_iff.mpr (norm.lt_iff_lt.mp (lt.trans_eq e.symm)))

theorem Uniform.iterate (h : Above (n+2) s) (f : Uniform n s (epsilon ξ)) (k : ℕ) :
    Uniform n (s ++ List.replicate k (n+4)) (epsilon (ξ+↑k)) := by
  induction k with
  | zero => simpa using f
  | succ k ih =>
    have u : Above (n+2) (s ++ List.replicate k (n+4)) := by
      intro x e
      rcases List.mem_append.mp e with m|m
      · exact h x m
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
        omega
    have a := ih.limit u
    rw [next] at a
    rw [List.replicate_succ',← List.append_assoc,Nat.cast_succ,← add_assoc]
    exact a

theorem nil (n : ℕ) : Uniform n [] 0 := fun _ => stop _

theorem first (n : ℕ) : Uniform n [n+4] (epsilon 0) := by
  have a := (nil n).limit (by simp [Above])
  have eq : (⨆ d, nest 0 d) = epsilon 0 := by
    obtain ⟨_,fp,least⟩ := nest_least 0
    obtain ⟨i,b⟩ := mem_range_epsilon.mpr fp
    exact le_antisymm (least _ (omega0_pos.trans (omega0_lt_epsilon _)) (omega0_opow_epsilon _))
      ((Prime.normal_epsilon.monotone (show (0 : O) ≤ i from bot_le)).trans_eq b)
  rw [eq] at a
  exact a

theorem consecutive (n k : ℕ) :
    Uniform n (List.replicate (k+1) (n+4)) (epsilon k) := by
  rw [List.replicate_succ]
  simpa using (first n).iterate (by simp [Above]) k

end Googology.Y.One.Level
end

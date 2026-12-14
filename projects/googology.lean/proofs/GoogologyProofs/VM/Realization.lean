import Mathlib.SetTheory.Ordinal.Basic
import Googology.VM.Descent

namespace Googology.VM
variable {S I T : Type} {M : VM S I} {r : T → T → Prop}

/-- 每个当前见证都必须模拟每条指令。每个状态取一次最小
见证，即得到路径序的严格嵌入。 -/
theorem realized_iff [IsWellOrder S M.Steps] [IsWellOrder T r] :
    Nonempty (M.Steps ↪r r) ↔ ∃ D : M.Descent r, ∀ x, ∃ t, D.holds x t := by
  constructor
  · rintro ⟨e⟩
    let d : M.Descent r := {
      holds := fun x t => e x = t
      lower := by
        rintro x y t h step
        exact ⟨e y,h ▸ e.map_rel_iff.mpr (.single step),rfl⟩ }
    exact ⟨d,fun x => ⟨e x,rfl⟩⟩
  · rintro ⟨D,total⟩
    have least (x : S) : ∃ t, D.holds x t ∧ ∀ u, D.holds x u → ¬r u t :=
      (IsWellOrder.wf (α := T) (r := r)).has_min {t | D.holds x t} (total x)
    choose f holds minimal using least
    have one {x y : S} (e : M.Step x y) : r (f x) (f y) := by
      obtain ⟨u,l,h⟩ := D.lower (holds y) e
      by_contra bad
      have reverse : r (f y) (f x) ∨ f x = f y := by
        by_cases g : r (f y) (f x)
        · exact .inl g
        exact .inr ((inferInstance : IsWellOrder T r).trichotomous _ _ bad g)
      apply minimal x u h
      exact reverse.elim (fun g => _root_.trans l g) (fun e => e.symm ▸ l)
    refine ⟨RelEmbedding.ofMonotone f ?_⟩
    intro x y p
    induction p with
    | single e => exact one e
    | tail _ e ih => exact _root_.trans ih (one e)

end Googology.VM

import Googology.VM.Descent

namespace Googology.VM
universe u v
variable {S : Type u} {E : Type v}

/-- 非平凡的展开（如 0-Y、数值 1-Y 与 BM4）。
未改变的结果没有严格边。仅凭这一点并不能证明进展。 -/
def expansion (expand : S → Nat → S) : VM S Nat where
  exec s n t := expand s n = t ∧ t ≠ s

theorem expansion_iff (expand : S → Nat → S) (t s : S) :
    (expansion expand).Step t s ↔ (∃ i, expand s i = t) ∧ t ≠ s := by
  constructor
  · rintro ⟨i, eq, ne⟩
    exact ⟨⟨i, eq⟩, ne⟩
  · rintro ⟨⟨i, eq⟩, ne⟩
    exact ⟨i, eq, ne⟩

theorem expansion_terminates (expand : S → Nat → S)
    (h : WellFounded (fun t s => (∃ i, expand s i = t) ∧ t ≠ s)) :
    (expansion expand).Terminates :=
  Subrelation.wf (fun edge => (expansion_iff expand _ _).mp edge) h

/-- 活跃状态上的成功操作即使原地踏步也算数。
失败不会被重写为空词。 -/
def partialExpansion (live : S → Prop) (expand : S → Nat → Except E S) : VM S Nat where
  exec s n t := live s ∧ expand s n = .ok t

theorem partial_terminates (live : S → Prop) (expand : S → Nat → Except E S)
    (h : WellFounded (fun t s => live s ∧ ∃ n, expand s n = .ok t)) :
    (partialExpansion live expand).Terminates := by
  apply Subrelation.wf _ h
  rintro _ _ ⟨n, hs, ht⟩
  exact ⟨hs, n, ht⟩

/-- 独立的进展证明把严格下降提升为任意调度下的实际终止。
不需要公平性，也不需要固定选择下标。 -/
theorem reaches_halt (expand : S → Nat → S) (halt : S → Prop)
    (h : (expansion expand).Terminates)
    (progress : ∀ s, ¬ halt s → ∀ i, expand s i ≠ s)
    (run : Nat → S) (next : ∀ n, ∃ i, expand (run n) i = run (n + 1)) :
    ∃ n, halt (run n) := by
  apply Classical.byContradiction
  intro never
  apply (expansion expand).no_infinite_run h run
  intro n
  obtain ⟨i, eq⟩ := next n
  exact ⟨i, eq, eq ▸ progress (run n) (fun x => never ⟨n, x⟩) i⟩

end Googology.VM

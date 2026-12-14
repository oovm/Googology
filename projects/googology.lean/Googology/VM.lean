/-!
一个记法拥有它自己的状态与指令。一次转移可以依赖
任意下标，或依赖对归约式（redex）的选择。这里没有全局燃料计数器。
-/

namespace Googology

universe u v w

/-- 关系式 VM。用子类型表示一个记法可接受的状态。 -/
structure VM (State : Type u) (Instruction : Type v) where
  exec : State → Instruction → State → Prop

namespace VM

variable {S : Type u} {I : Type v} {T : Type w} (M : VM S I)

/-- Lean 的良基关系把指令的*结果*放在前面。 -/
def Step (next current : S) : Prop := ∃ i, M.exec current i next

/-- 一条或多条指令。零步模拟无法证明下降。 -/
abbrev Steps := Relation.TransGen M.Step

/-- 对全部指令选择的可达性，包括无界下标。 -/
abbrev Terminates := WellFounded M.Step

/-- 秩不必是数值的、全的或可计算的。 -/
theorem terminates_of_rank {r : T → T → Prop} (wf : WellFounded r)
    (rank : S → T) (decreases : ∀ {s i t}, M.exec s i t → r (rank t) (rank s)) :
    M.Terminates := by
  apply Subrelation.wf _ (InvImage.wf rank wf)
  rintro t s ⟨i, h⟩
  exact decreases h

/-- 局部覆盖已经足够：对任意更小的目标，一条指令可以
到达它，或把它留在下一个状态的严格下方。对执行过程作归纳，
因此这里不假设符号序的良基性。 -/
theorem steps_of_cover (h : M.Terminates) {lt : S → S → Prop}
    (cover : ∀ {a b}, lt a b → ∃ c, M.Step c b ∧ (a = c ∨ lt a c))
    {a b : S} (hab : lt a b) : M.Steps a b := by
  induction b using h.induction with
  | h b ih =>
    obtain ⟨c, step, eq | smaller⟩ := cover hab
    · subst c
      exact .single step
    · exact .tail (ih c step smaller) step

/-- 只有当每个严格比较都由一次非空运行实现时，才把 VM 终止性
转移回符号关系。 -/
theorem wellFounded_of_simulation (h : M.Terminates) {lt : T → T → Prop}
    (encode : T → S)
    (simulate : ∀ {a b}, lt a b → M.Steps (encode a) (encode b)) :
    WellFounded lt :=
  Subrelation.wf (fun hab => simulate hab) (InvImage.wf encode h.transGen)

/-- 不存在无限轨迹，即使每一步都选择不同的指令。 -/
theorem no_infinite_run (h : M.Terminates) (run : Nat → S) :
    ¬ ∀ n, M.Step (run (n + 1)) (run n) := by
  intro steps
  suffices ∀ s, ∀ n, run n = s → False from this (run 0) 0 rfl
  intro s
  induction s using h.induction with
  | h s ih =>
    rintro n rfl
    exact ih _ (steps n) (n + 1) rfl

end VM
end Googology

import GoogologyProofs.Y.OneIndependent.Witness.Interface

/-!
P5 下降接口的通用引理。这里证明的是“给定见证即可推出良基”，不是见证
存在性本身；在 `Witness.OwnWitness` 被实际构造之前，不得把本文件当作
`Y1` 已完成证明。
-/

namespace GoogologyProofs.Y.OneIndependent.Witness

open GoogologyProofs.Y.OneIndependent

theorem accessible_of_lowerable_labels {State : Type} (step : State → State → Prop)
    {W : OwnWitness} (valid : State → W.Label → Prop)
    (lower : ∀ {s t : State} {a : W.Label}, valid s a → step t s →
      ∃ b : W.Label, W.lt b a ∧ valid t b)
    {a : W.Label} (ha : Acc W.lt a) :
    ∀ s : State, valid s a → Acc step s := by
  induction ha with
  | intro a _ ih =>
    intro s hs
    exact Acc.intro s fun t hStep => by
      obtain ⟨b, hb, hValid⟩ := lower hs hStep
      exact ih b hb t hValid

/-- 条件形式：若已构造一个自有下降见证，则 `Y1` 成立。 -/
theorem y1_of_witness (W : OwnWitness) : Y1 := by
  refine ⟨fun w => ?_⟩
  obtain ⟨a, ha⟩ := W.total w
  exact accessible_of_lowerable_labels LegalStep (fun x b => W.valid x b)
    (fun {s t a} hvalid hstep => W.lower hvalid hstep)
    (W.wellFounded.apply a) w ha

end GoogologyProofs.Y.OneIndependent.Witness
import GoogologyProofs.Y.OneIndependent.Targets
import GoogologyProofs.Y.OneIndependent.Copy.Splice

/-!
P0 的自有对象有限样例核对。

这里不用枚举或外部证明替代全域定理，只钉住冻结定义与原规则的首批可执行样例。
-/

namespace GoogologyProofs.Y.OneIndependent

open Googology
open Googology.Sequence
open Googology.Y.One

/-- `[1,2]` 按指标 `1` 展开得到 `[1,1]`，与代码中的最小非平凡样例一致。 -/
theorem sample_seed_step : raw.Step [1,1] [1,2] :=
  ⟨1, Googology.Y.One.Contour.first_pair⟩

/-- 删尾分支：合法词 `[1,1]` 在任意指标下展开到 `[1]`。 -/
theorem sample_drop_step : LegalStep ⟨[1], by simp [Legal]⟩ ⟨[1, 1], by simp [Legal]⟩ := by
  refine ⟨0, ?_⟩
  change raw.exec [1, 1] 0 [1]
  refine ⟨by simp, ?_⟩
  simp [instruction]

example : instruction [1, 2] 1 = some [1, 1] :=
  Googology.Y.One.Contour.first_pair.2

#eval instruction [1, 3] 1
#eval instruction [1, 3] 2
#eval instruction [1, 2, 1] 2

end GoogologyProofs.Y.OneIndependent
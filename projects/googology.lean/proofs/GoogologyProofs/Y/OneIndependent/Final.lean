import GoogologyProofs.Y.OneIndependent.Targets
import GoogologyProofs.Y.OneIndependent.Conformance
import GoogologyProofs.Y.OneIndependent.Structure.Diagram
import GoogologyProofs.Y.OneIndependent.Structure.Reconstruct
import GoogologyProofs.Y.OneIndependent.Copy.Splice
import GoogologyProofs.Y.OneIndependent.Witness.Descent

/-!
独立 1-Y 证明入口（当前状态：条件目标与负向定理已闭合，`Y1` 本身待 P5）。

重要：本文件没有 `theorem y1 : Y1`。在 `Witness.OwnWitness` 被实际构造之前，
不得把本工程或任何下游导出标记为“自有 1-Y 良序性已证”。本文件的导入闭包
不含 `OneY`、`ZeroY` 或 `GoogologyProofs.OneYTruth`。
-/

namespace GoogologyProofs.Y.OneIndependent

/-- 若自有下降见证已构造，则 `Y1` 成立。 -/
theorem y1_of_own_witness (W : Witness.OwnWitness) : Y1 :=
  Witness.y1_of_witness W

/-- 条件归约：`Y1` 蕴含任意固定起点的后代集字典序良序。 -/
theorem y3_of_y1_independent (h : Y1) : Y3 := y3_of_y1 h

/-- 条件归约：`Y1` 蕴含任意指标展开链终止。 -/
theorem y2_of_y1_independent (h : Y1) : ∀ c : ℕ → LegalWord, Chain c →
    ∃ n : ℕ, (c n).val = [] := y2_of_y1 h

/-- 条件归约：`Y1` 蕴含标准生成域字典序良序。 -/
theorem y4_of_y1_independent (h : Y1) : Y4 := y4_of_y1 h

/-- 已无条件证明的负向定理：全部合法词字典序不是良序。 -/
theorem negative_independent : N := negative

end GoogologyProofs.Y.OneIndependent
import GoogologyProofs.Y.OneIndependent.Copy.Geometry
import GoogologyProofs.Y.OneIndependent.Structure.Reconstruct

/-!
P4 的拼接层：删尾步与自有数值带展开接口。
-/

namespace GoogologyProofs.Y.OneIndependent.Copy

open Googology
open Googology.Y.One

/-- 末项取值为 1（或词为空）时，任意指标的自有展开都走删尾分支。 -/
theorem instruction_dropLast_of_last_one {w : List ℕ}
    (hlast : w[w.length - 1]?.getD 1 = 1) (d : ℕ) :
    instruction w d = some w.dropLast := by
  simp only [instruction, hlast, ite_true]

/-- 对带 `Chart` 的数值带，一次自有展开在 `Zero.word` 编码下就是一次
`BM4.expand`。 -/
theorem instruction_zero_word_of_chart {s : BM4.Tape} (chart : Googology.Y.One.Chart s)
    (live : s ≠ []) (d : ℕ) :
    instruction (Googology.Y.Zero.word s) d =
      some (Googology.Y.Zero.word (BM4.expand s d)) :=
  chart.instruction_eq live d

end GoogologyProofs.Y.OneIndependent.Copy
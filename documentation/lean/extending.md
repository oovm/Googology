# 接入新记号

从 [Countdown.lean](../../projects/googology.lean/examples/Countdown.lean) 开始。在 `projects/googology.lean` 中执行 `lake env lean examples/Countdown.lean` 即可检查示例。它只导入 `Googology.Framework`。

## 确定状态和关系

先确定定理对哪些对象成立。语法允许非正规表达式时，可以使用 `{t // Normal t}` 这样的子类型。只研究一族种子生成的状态时，使用 `M.generated entry`。满足编码不变量和能从指定种子到达是两个不同条件。

```lean
import Googology.Framework

open Googology

def countdown : VM Nat Unit where
  exec s _ t := s = t + 1

example : countdown.Step 2 3 := ⟨(), rfl⟩
example : countdown.Steps 1 3 :=
  .tail (.single (show countdown.Step 1 2 from ⟨(), rfl⟩)) ⟨(), rfl⟩
```

`exec source instruction target` 按执行方向书写。Lean 的良基关系把较小的参数放在前面：`Step target source` 隐去具体指令，`Steps target source` 表示**至少一步**的执行路径。零步路径不能证明严格比较。

## 按性质选择证明接口

| 要证明的性质 | 接口 | 需要提供的证据 |
| --- | --- | --- |
| 任意指令选择均终止 | `VM.terminates_of_rank` | 标签次序良基，且每条边严格下降 |
| 标签依赖执行历史 | `VM.Descent` | 对当前的每个见证，每一步都能找到更小的后继见证 |
| 仅在生成域上终止 | `Descent.generated_terminates` | 每个入口都有满足可达性谓词 `Acc` 的标签见证 |
| 借助另一台机器比较 | `VM.wellFounded_of_realizations` | 初始实现，以及从当前实现出发、模拟每次严格比较的非空路径 |
| 带指标的全函数展开 | `VM.expansion`、`VM.reaches_halt` | 排除原地不动的边；要证明到达终态，还需证明每个指标都能推进非终态 |
| 部分展开 | `VM.partialExpansion` | 声明活跃状态谓词，只用成功返回建边；另证不会出错 |
| 嵌套递归 | `VM.Body`、`VM.evaluate_eq` | 每次回调都要提供子调用边，包含代入内层返回值后的调用 |

例如，一个总是返回输入的展开函数没有严格下降边。它的严格关系良基，但从 3 出发永远到不了 0。这就是到达终态还需要进展性前提的原因。

## 从执行恢复比较

对独立定义的严格次序 `r`，分别证明 `M.Sound r`（每条边都使状态变小）和 `M.Covers r`（对任意更小的目标，存在一步能够落在目标上或仍严格高于目标）。倒计时示例选择直接前驱；极限处可根据目标选择指标，不要求单个有限指标覆盖全部较小目标。

[Coverage.lean](../../projects/googology.lean/Googology/VM/Coverage.lean) 的 `covers_iff_paths` 表明，在机器终止、每步下降、次序传递的前提下，覆盖性等价于 `M.Steps = r`。当 `r` 是良序时，[Rank.lean](../../projects/googology.lean/proofs/GoogologyProofs/VM/Rank.lean) 的 `covers_iff_rank` 证明同一覆盖条件等价于每个状态的最小 VM 排名等于其严格初始段序型。用法见 [CountdownRank.lean](../../projects/googology.lean/proofs/Examples/CountdownRank.lean)。

## 标定序型

当比较关系已证为良序且有语义赋值时，使用 [Calibration](../../projects/googology.lean/proofs/GoogologyProofs/Order/Calibration.lean)。提供三个证明：`compare` 证明两个方向的比较等价，`below` 证明所有值都低于候选界，`covers` 证明界下每个序数都有原像。最后一项要求**满射到整个初始段**，不同于 VM 的局部覆盖。仅有共终性还不够：ω 的有限倍在 ω² 中共终，自身序型却只有 ω。`rank` 给出每个初始段的序型，`orderType` 给出整体序型。

将新机器和初等证明放在核心包，把 Mathlib 语义放进 `proofs/GoogologyProofs`。具体体系由相应的汇总入口导入，不放进两个框架模块。将公开定理及适用域加入[定理索引](results.md)，并补充公理检查。跨体系定理应明确保持的是值、次序、单步展开还是非空路径。

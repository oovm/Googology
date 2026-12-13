# 定理索引

下列本地声明均相对于 `Googology` 命名空间。按[构建指南](README.md)选择包。各项结论只针对相应的 Lean 状态域和关系；产品支持范围见[规则表](../rules.md)。

## 核心包

| 导入模块 | 主要声明 | 适用范围 |
| --- | --- | --- |
| [Googology.VM](../../projects/googology.lean/Googology/VM.lean) | `VM.no_infinite_run`、`VM.steps_of_cover` | 任意指令选择与非空路径 |
| [Googology.VM.Descent](../../projects/googology.lean/Googology/VM/Descent.lean) | `VM.Descent.compose`、`VM.wellFounded_of_realizations` | 允许多个见证的关系；从当前实现出发模拟 |
| [Googology.Ordinal.Cantor](../../projects/googology.lean/Googology/Ordinal/Cantor.lean) | `Cantor.strict`、`Cantor.normal_wellFounded` | 重复主项表示系数，嵌入零下标 Veblen 项 |
| [Googology.Ordinal.Veblen](../../projects/googology.lean/Googology/Ordinal/Veblen.lean) | `Veblen.decreases`、`Veblen.wellFounded` | 用[树路径序](../../projects/googology.lean/Googology/Ordinal/Path.lean)处理二元 φ 和有限和 |
| [Googology.BM4.OmegaSquared](../../projects/googology.lean/Googology/BM4/OmegaSquared.lean) | `BM4.OmegaSquared.smaller_iff_steps`、`no_nat_rank` | 仅限形如 `(01)^m 0^n` 的词，不覆盖全部一行矩阵 |
| [Googology.Growth.Nested](../../projects/googology.lean/Googology/Growth/Nested.lean) | `Growth.Nested.terminates`、`ack_succ_succ`、`arrows_succ_succ`、`one_arrow` | Ackermann–Péter 和 Knuth 递归，零箭头表示乘法 |
| [Googology.Growth.Conway](../../projects/googology.lean/Googology/Growth/Conway.lean) | `Growth.Conway.terminates`、`nest` | 有限正整数链，反向存储，元素和结果均减一编码 |
| [Googology.Ordinal.Sequence](../../projects/googology.lean/Googology/Ordinal/Sequence.lean) | `Sequence.legal_lex_not_wellFounded` | 全部合法词上的字典序存在下降链：[1,2] > [1,1,2] > [1,1,1,2] > … |

[VM.Realization](../../projects/googology.lean/proofs/GoogologyProofs/VM/Realization.lean) 的 `VM.realized_iff` 证明总下降模拟与序嵌入等价，前提是非空路径序和目标序均已良序。

## 二阶算术

[理论侧定义与比较](z2.md)使用单独的公式语法。下表短名相对于 `Googology.Z2`。

| 模块 | 主要声明与范围 |
| --- | --- |
| [Syntax](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Syntax.lean) | `Formula.holds_sub`、`holds_rename` 和 `agree` 分别处理数项替换、集合重命名和算术公式的自由变量。 |
| [Calculus](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Calculus.lean) | `Proves.sound` 在标准模型中验证每条有限推导，`consistent` 排除假命题的推导。 |
| [Presentation](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Presentation.lean) | `least_iff`、`least_element` 将对象语言中的最小元原理转为良基性与最小元存在。`Presentation.exact_rank`、`height_eq` 识别对应机器的排名和序型。 |
| [Natural](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Natural.lean) | `Natural.least_nat` 给出通常小于关系的有限推导，`Natural.rank` 和 `Natural.height` 分别给出排名 n 和序型 ω。 |
| [Comparison](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Comparison.lean) | `countable_pto` 证明范数可数，`first_match` 对齐零行实例，`upper_iff`、`lower_iff` 给出一般比较各自的等价条件。 |
| [Extend](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Extend.lean) 与 [Transport](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Transport.lean) | `Extend.least_extend` 构造添加一个最大元后的最小元原理推导。 |
| [Successor](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Successor.lean) | `Presentation.extend_height` 证明序型恰好加一，`omega_twice` 和 `pto_limit` 给出 ω + ω 下界和极限性，`finite_cap_iff` 将每份表示的上界限制到有限行。 |
| [Simulation](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Simulation.lean) | `row_paths` 保留有限行内路径，`bounds_by_machines` 给出双向模拟判据，`match_zero` 构造零行实例。 |
| [Induct](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Induct.lean) | `Induct.derive` 从最小元推导构造任意带参数公式的超限归纳推导。 |
| [Product](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Product.lean) 与 [ProductStep](../../projects/googology.lean/proofs/GoogologyProofs/Z2/ProductStep.lean) | `Product.relation` 验证配对地址的字典序语义，`Product.least_product` 用两层归纳构造最小元推导。 |
| [Multiply](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Multiply.lean) | `Presentation.product_paths`、`product_height` 计算路径和序型，`mul_closed` 证明范数以下的乘法封闭性，`omega_power_le` 给出 ω ^ ω 下界。 |
| [Exponent](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Exponent.lean) | `Radix.least_power` 构造有限推导，`Presentation.power_height` 给出指数序型，`pto_fixed` 与 `epsilon_lower` 证明 ω ^ pto = pto、ε₀ ≤ pto。 |
| [Tower](../../projects/googology.lean/proofs/GoogologyProofs/Z2/Tower.lean) | `match_tower` 和 `covers_one` 给出覆盖一行的逐段双向模拟，`seed_two` 标定 [1,2,4]，`same_index` 给出 ε 索引相等判据。 |
| [OneRow](../../projects/googology.lean/proofs/GoogologyProofs/Z2/OneRow.lean) | `Hereditary.height` 验证一份序型恰为 ε₀ 的可证表示，`match_one` 覆盖完整一行的双向模拟，`next_lower` 给出 ε₁ ≤ pto。 |
| [NextEpsilon.lean](../../projects/googology.lean/proofs/GoogologyProofs/Z2/NextEpsilon.lean) | `Presentation.next_le` 刻画严格大于输入的最小 ε 数。`finite_epsilon` 为每个有限 n 给出 εₙ 的精确表示，`omega_lower` 得 ε_ω ≤ pto。 |
| [FiniteCuts.lean](../../projects/googology.lean/proofs/GoogologyProofs/Z2/FiniteCuts.lean) | `match_finite` 给出各 εₙ 前段的双向 VM 模拟，`native_covered_iff` 确定这些前段合起来恰好覆盖排名小于 ε_ω 的 0-Y 标准词。 |
| [EpsilonHeight.lean](../../projects/googology.lean/proofs/GoogologyProofs/Z2/EpsilonHeight.lean) | 对无最大元的可证序 Q，`EpsilonOrder.label_exact` 标定每个平方地址，`EpsilonOrder.height` 构造序型恰为 ε_(height(Q)) 的单份表示。 |
| [EpsilonClosure.lean](../../projects/googology.lean/proofs/GoogologyProofs/Z2/EpsilonClosure.lean) | `omega_exact` 给出单份 ε_ω 表示。`epsilon_fixed` 得 ε_(pto) = pto，`zeta_lower` 给出 φ₂(0) ≤ pto。 |
| [OmegaMatch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Z2/OmegaMatch.lean) | `OmegaMatch.both_ways` 对所有有限前段的并给出双向 VM 模拟；`marker` 对齐各边界词和平方地址。 |

## 序数证明

| 导入模块 | 结论 |
| --- | --- |
| [GoogologyProofs.Normal](../../projects/googology.lean/proofs/GoogologyProofs/Normal.lean) | `Cantor.less_iff` 与 `Veblen.less_iff` 证明正规形比较与序数值比较等价。正规形排除不动点别名。 |
| [GoogologyProofs.Calibration](../../projects/googology.lean/proofs/GoogologyProofs/Calibration.lean) | `Cantor.orderType` 为 ε₀，`Veblen.orderType` 为 Γ₀。各自的 `represent` 定理为界下每个序数给出一个正规形。 |
| [GoogologyProofs.Madore](../../projects/googology.lean/proofs/GoogologyProofs/Madore.lean) | `Madore.spec`、`strict`、`wellFounded` 分别刻画最小遗漏可数序数、参数属于自身闭包时的严格单调性、语义比较的良基性。 |
| [GoogologyProofs.MadoreBounds](../../projects/googology.lean/proofs/GoogologyProofs/MadoreBounds.lean) | `Madore.countable_zero` 与 `psi_zero` 证明 C(0) 的可数部分是 [0, ε₀)，因此 ψ(0) = ε₀。这里仅标定一个坍缩值。 |
| [GoogologyProofs.CallBounds](../../projects/googology.lean/proofs/GoogologyProofs/CallBounds.lean) | `Growth.Nested.active_type` 证明抽象调用图中正级非空路径的序型是 ω²。`Growth.Conway.ordinal_bound` 给出低于 ω³ 的严格排名。两者都不是快增长层级的下标。 |
| [GoogologyProofs.BM4](../../projects/googology.lean/proofs/GoogologyProofs/BM4.lean) | [矩阵良序](bms.md)：生成域上任意指标的执行都终止；数字字典序与严格路径等价。 |
| [GoogologyProofs.BM4.Height](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Height.lean) | `below_seed_iff` 对齐实际列高和种子前段，`diagonal_shape` 给出每个对角阵的父列。 |
| [GoogologyProofs.BM4.OneRow](../../projects/googology.lean/proofs/GoogologyProofs/BM4/OneRow.lean) | `OneRow.rowType_one` 通过逐步森林赋值证明一行序型恰为 ε₀。 |
| [GoogologyProofs.BM4.Bottom](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Bottom.lean) | `Cuts.fragment_type` 识别末行有界片段，`Cuts.limit` 识别固定高度的上确界。 |
| [GoogologyProofs.Y.Sum](../../projects/googology.lean/proofs/GoogologyProofs/Y/Sum.lean) | `Y.Zero.word_order`、`faithful`、`limit` 识别父链接生成状态的数列读数、字典序与序型。 |
| [GoogologyProofs.Y.Native](../../projects/googology.lean/proofs/GoogologyProofs/Y/Native.lean) | `Y.Zero.Native.generated_iff`、`exec_iff` 对齐 0-Y 的原生数列生成域和父链接 VM，`reaches_empty` 证明任意调度到空列，`orderType` 证明序型是有限行序型的上确界。 |
| [NativeExact.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/NativeExact.lean) | `Native.zero_eq_bm4` 直接给出两边序型相等，`dynamicsIso` 对应非空路径，`schedule_iff` 与 `seed_schedule` 保留每个有限指标序列。 |
| [GoogologyProofs.Y.Flat](../../projects/googology.lean/proofs/GoogologyProofs/Y/Flat.lean) | `Y.Flat.commute`、`generated_iff`、`terminates`、`limit` 证明阶梯种子下的数列复制指令终止，生成域字典序型恰为 ε₀。 |
| [GoogologyProofs.Y.Limit](../../projects/googology.lean/proofs/GoogologyProofs/Y/Limit.lean) | `Y.Exhaustion.limit` 给出初始段覆盖的一般定理。`Y.Zero.diagonal_limit`、`isLimit` 与 `epsilon_cut` 用于读数域。 |
| [GoogologyProofs.Y.One.Native](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Native.lean) | `Y.One.progress`、`preserves`、`step_lt` 证明合法输入的单步进展、合法性保持与严格下降。`Y.One.segment` 给出从 [1,3] 可达的 ε₀ + ω 子序。 |
| [GoogologyProofs.Y.One.Seeds](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Seeds.lean) | `Y.One.seed_instruction` 证明种子 [1,k+2] 的第 d 个展开为以 k+1 为底、指数从 0 到 d 的幂数列。 |
| [GoogologyProofs.Y.One.Synchronize](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Synchronize.lean) | `Y.One.Triangle.commute` 在末项大于 1 时逐指标交换展开与编码；`step` 对所有合法词保持单步。 |
| [GoogologyProofs.Y.One.Extra](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Extra.lean) | `Y.One.Triangle.reflects`、`cofinal` 证明编码保持并反映比较且像共终。`four` 和 `criterion` 将可及性归约到末项为 1 的标准词提升后的正指标分支。 |
| [GoogologyProofs.Y.One.Order](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Order.lean) | `Y.One.paths` 证明标准词字典序等价于非空执行路径，`covers` 给出一步覆盖。 |
| [GoogologyProofs.Y.One.Threshold](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Threshold.lean) | `Y.One.threshold_type` 将 [1,2,4] 的严格前段标定为 ε₀，`below_terminates` 证明直到该入口的终止性。 |
| [GoogologyProofs.BM4.PaddedRank](../../projects/googology.lean/proofs/GoogologyProofs/BM4/PaddedRank.lean) | `BM4.MarkedDomain.padded` 证明保留有效地址的前缀平移和补行不会降低带标记列带的排名。 |
| [GoogologyProofs.Y.One.Three](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Three.lean) | `Y.One.Chart.instruction_eq` 对齐每个指标，`through_three` 给出直到 [1,3] 的可及性。 |
| [GoogologyProofs.Y.One.First](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/First.lean) | `Y.One.First.initial_type` 无条件证明 [1,3] 的严格前段序型恰为完整 0-Y 的序型。将它解释为全域排名的 `rank_three` 和比较全域序型的 `strict` 需要 1-Y 全域终止。 |
| [GoogologyProofs.Y.One.Successor](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Successor.lean) | `Y.One.append_one`、`successor_step` 给出标准词的紧邻后继及其唯一的直接展开结果。 |
| [GoogologyProofs.Y.One.Unit](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Unit.lean) | `Y.One.Beyond.through` 给出直到 [1,3,1,2] 的终止性，`Beyond.initial_type` 证明其严格前段序型为 0-Y 的序型加 ω。 |
| [GoogologyProofs.BM4.Absorption](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Absorption.lean) | `BM4.MarkedDomain.padded_add` 证明前缀与补行后缀的排名和下界，`Cuts.absorb` 证明 α < β(h) 时 α + β(h) = β(h)。 |
| [GoogologyProofs.Y.One.Plateau](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Plateau.lean) | `Y.One.Triangle.unit_instruction` 给出提升后末项为 1 的原词的展开公式。[Shelf.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Shelf.lean) 的 `Shelf.prior_extract` 恢复提取层的候选指针。 |
| [GoogologyProofs.Y.One.Partition](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Partition.lean) | `Y.One.Triangle.partition`、`projection` 给出全域唯一分区和每条原指令的投影。 |
| [GoogologyProofs.Y.One.Local](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Local.lean) | `Y.One.Triangle.four_iff`、`global_iff` 分别给出 [1,4] 可及性和全域终止性的局部判据。 |
| [GoogologyProofs.Y.One.Width](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Width.lean) | `Y.One.Triangle.width_eq`、`width_limit` 针对非空索引的良基区间；`successor_width` 要求上端点可及。 |
| [GoogologyProofs.Y.One.Powers](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Powers.lean) | `Y.One.First.power_seed` 将 1-Y 的二次幂边界逐层对齐 0-Y 的种子排名。 |
| [GoogologyProofs.Y.One.Units](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Units.lean) | `Y.One.Triangle.units_width`、`units_limit` 计算全 1 索引区间的序型与上确界。 |
| [Offset](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Offset.lean)、[CopyOffset](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CopyOffset.lean)、[LiftOffset](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/LiftOffset.lean) | `Y.One.Offset.append_exec` 保持合法后缀的逐指标执行，包含复制与递归提升。 |
| [Addition](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Addition.lean) | `Y.One.Offset.append_acc`、`append_rank` 对可生成的拼接词证明可及性及序数加法。 |
| [Repeat](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Repeat.lean)、[Multiples](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Multiples.lean) | `Y.One.Repeat.exact_rank` 计算 [1,p,2] 的严格前段，`three` 无条件给出 [1,3,2] 的严格前段序型为 0-Y 序型右乘 ω。 |
| [Single](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Single.lean)、[Linked](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Linked.lean)、[Prime](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Prime.lean) | `Y.One.Prime.two` 和 `large` 分别处理复制与保持单块的情形，`acc_iff` 和 `terminates_iff` 证明可及性与终止性等价。 |
| [Index](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Index.lean)、[BasePower](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BasePower.lean)、[PrimePower](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PrimePower.lean) | `Y.One.Prime.power` 将可及单块词的原排名精确表示为 ω 的单块排名次幂。 |
| [PrimeLimit](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PrimeLimit.lean) | `Y.One.Prime.mixed` 缩小 [1,4] 的待证范围；`three` 给出 0-Y 的指数表示，`fixed` 在全域终止前提下证明 1-Y 序型为指数固定点。 |
| [Solid](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Solid.lean)、[RowFixed](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowFixed.lean) | `Y.One.Prime.simulate` 保持非首列底行链接，`row_fixed`、`zero_fixed` 证明正行序型及完整 0-Y 序型为指数固定点。 |
| [FlatRank](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FlatRank.lean)、[StairLimit](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StairLimit.lean)、[FlatStrip](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FlatStrip.lean) | `Y.One.Period.iso` 将一行矩阵与 [p,p ++ [2,4]) 的单块词对应，要求 p 可及且两端点都是标准单块词。`top_rank` 给出 [1,3,2,4] 的排名为 ∣0-Y∣ · ε₀。 |
| [ShiftRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftRank.lean)、[ShiftBound.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftBound.lean) | `ShiftRows.full_rank` 证明可及单块前缀拼接加一读数后的排名乘法公式，要求拼接词标准且矩阵满足 `Chart`。`first_excluded` 排除 [1,3,2,3,5] 及其所有延长。 |
| [Return.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Return.lean)、[ReturnLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnLimit.lean) | `Return.instruction_eq` 给出 [1,3,2,5] 的全部二次幂分支；`criterion` 与 `limit` 分别给出可及性判据和以可及性为前提的排名上确界公式。 |
| [GraftRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GraftRank.lean)、[ReturnRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnRank.lean) | `Graft.full_rank` 证明共享首项的单块拼接使完整排名相乘。令 H = ∣0-Y∣，则 [1,3,2,5] 可及，完整排名为 H · H，单块排名为 H + H。 |
| [ReturnMap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnMap.lean)、[ReturnStrip.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnStrip.lean) | `Return.iso` 把 [1,3] 以下的标准单块词与从 [1,3] 到 [1,3,2,5] 的半开单块区间逐一对应，`strip_type` 给出区间序型 H。 |
| [DoubleRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/DoubleRank.lean)、[DoubleLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/DoubleLimit.lean) | 标准单块前缀 p 可及时，追加 [2,5]、[2,5,3] 后的完整排名分别右乘 H 和 H^ω，要求整词仍为标准单块词。 |
| [CrossRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CrossRead.lean)、[CrossRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CrossRank.lean) | `Cross.instruction_eq` 计算 [1,3,3] 的全部分支；`exact_rank`、`exact_index` 给出 [1,3,2,5,3] 的完整排名 H^ω 和单块排名 H · ω。 |
| [BatchRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchRank.lean)、[BatchAction.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchAction.lean) | `Batch.Factor.iterate` 刻画块首严格最小时的重复；`Batch.flat` 证明在 [2,5] 后追加排名为 α 的一行矩阵读数加二，完整排名的右乘因子为 H^(ω^α)。 |
| [BatchBoundary.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchBoundary.lean) | `Batch.exact_rank`、`Batch.exact_index` 给出 [1,3,2,5,3,5] 的完整排名 H^ε₀ 和单块排名 H · ε₀。`through` 不要求全域终止。 |
| [PanelRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelRank.lean) | `Panel.full` 证明对 [1,3] 以下单块 x，拼接 pack(x) 的完整排名因子为 H^ρ(x)，要求拼接结果为标准单块词。 |
| [PanelBoundary.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelBoundary.lean) | `Panel.exact_rank`、`Panel.exact_index` 给出 [1,3,2,5,3,6] 的完整排名 H^H 和单块排名 H · H。`Panel.through` 覆盖端点及以下所有标准词。 |
| [LadderRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/LadderRead.lean)、[LadderLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/LadderLimit.lean) | `Ladder.instruction_eq` 给出 [1,3,2,5,4] 的全部成对阶梯分支，`criterion` 只需检查指标 2 起的分支，`limit` 以端点可及为前提。 |
| [Tower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Tower.lean)、[TowerRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerRank.lean) | `Acts.limit` 和 `Acts.iterate` 处理任意有限嵌套层数。`Tower.pair` 证明第 k 层的 [k+2,k+5] 作用因子为 H。 |
| [TowerLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerLimit.lean) | 若 H = ε_ξ，`Tower.calibrated` 给出 [1,3,2,5,4] 的完整排名和单块排名均为 ε_(ξ+1)。`through` 无条件覆盖端点及以下所有标准词。 |
| [RayStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RayStep.lean)、[RayLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RayLimit.lean) | `Ray.instruction_eq` 计算 [1,3,3] 任意分支的再次展开。`first_iff` 对 [1,3,2,5,4,9] 消去指标 0，`limit` 需要对应分支可及。 |
| [BandStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandStep.lean)、[BandRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandRank.lean) | `Band.instruction_eq` 证明任意宽度的块如何逐次升高。`Band.factor` 将第 k 层的 [k+2,k+5] 后接 n 个 k+4 标定为作用因子 ε_(ξ+n)。 |
| [BandLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandLimit.lean) | `Band.ranks` 覆盖所有正次数的重复。端点 [1,3,2,5,4,5] 的完整排名、单块排名均为 ε_(ξ+ω)，`Band.through` 不要求全域终止。 |
| [RibbonStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonStep.lean)、[RibbonRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonRank.lean) | `Ribbon.factor` 将任意一行矩阵的排名 α 转为第 k 层的作用因子 ε_(ξ+α)。`instruction_eq` 验证末项为 k+4 时的整块展开。 |
| [RibbonLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonLimit.lean) | `Ribbon.exact_rank` 与 `exact_index` 标定 [1,3,2,5,4,5,7] 为 ε_(ξ+ε₀)。`through` 无条件覆盖该初段，`lower_bound` 在全域终止下给出 ε_(ξ+ε₀+1) 的下界。 |
| [RibbonAdd.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonAdd.lean)、[RibbonWord.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonWord.lean) | `Ribbon.add_word` 证明低于 [1,3] 的标准单块 x 令 ε 下标右加 ρ(x)。`repeat_index` 将增量 β 变为 β · ω。 |
| [Span.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Span.lean) | `Ribbon.add_height` 的下标增量为 H。`Span.exact_rank` 标定 [1,3,2,5,4,5,8] 为 ε_(ξ+H)。 |
| [Stride.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Stride.lean)、[StrideLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StrideLimit.lean) | `Stride.instruction_eq` 计算 [1,3,2,5,4,6] 的全部分支。`Stride.exact_rank` 标定 [1,3,2,5,4,5,8,5] 为 ε_(ξ+H·ω)，`Stride.through` 无条件覆盖此初段。 |
| [RibbonMultiply.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonMultiply.lean)、[StridePower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StridePower.lean) | `Ribbon.mult_height` 将下标增量由 β 变为 β · H。`StridePower.exact_rank` 标定 [1,3,2,5,4,5,8,6] 为 ε_(ξ+H^ω)。 |
| [Nest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Nest.lean)、[NestDerive.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestDerive.lean) | `native` 从原生 VM 构造块作用，`derived` 证明下一层的下标乘法作用仍满足相同的三项性质。 |
| [NestBranch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestBranch.lean)、[NestLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestLimit.lean) | `Nest.ranks` 计算所有三列分支的排名；`Nest.through` 证明 [1,3,2,5,4,6] 及以下标准词可及，`calibration` 将端点标定为严格大于 H 的最小 ε 函数不动点。 |
| [Even.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Even.lean)、[EvenStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EvenStep.lean)、[EvenLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EvenLimit.lean) | `Even.instruction_eq`、`expand` 给出末项为 7 的起点及其偶数尾分支的展开，`cofinal` 允许每个尾长任选一个指标。 |
| [Pitch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Pitch.lean)、[PitchStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PitchStep.lean) | `Pitch.value` 和 `instruction_eq` 由高、低行的两个父地址推出复制宽度和读数步长。 |
| [ZetaRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ZetaRank.lean)、[ZetaLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ZetaLimit.lean) | `Zeta.advance` 逐次推进到下一个 ε 函数不动点；`Zeta.exact_rank` 标定 [1,3,2,5,4,6,5] 为这些不动点的上确界。 |
| [Scope.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Scope.lean)、[ScopeLevel.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeLevel.lean) | `Valid` 与 `Stable` 控制任意嵌套前缀，`row_ranked` 给出每个偶数尾长的统一排名见证。 |
| [ScopeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeLimit.lean)、[ScopeFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeFixed.lean) | `Scope.through` 无条件覆盖 [1,3,2,5,4,7] 及以下标准词；`exact_rank` 给出排名 K，`strict`、`fixed` 证明 Dω < K 和 ε_K = K。 |
| [Slope.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Slope.lean)、[SlopeStable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeStable.lean) | `Slope.step` 给出相邻差值为 a、a+1 时的平移公式；`all_copies`、`extend` 证明跨任意深度的前缀稳定性。 |
| [SlopeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeLimit.lean)、[SlopeFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeFixed.lean) | `Slope.through` 无条件覆盖 [1,3,2,5,4,7,8] 及以下标准词；`exact_rank`、`exact_index`、`strict` 和 `fixed` 给出共同排名 J、K < J 与 ε_J = J。 |
| [SlopeQuadratic.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeQuadratic.lean) | `Slope.expand`、`linear` 给出任意二次尾长的再展开公式；`cofinal_lines` 将 [1,3,2,5,4,8] 的可及性归约到每个尾长任选一个分支。 |
| [Track.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Track.lean)、[TrackContext.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackContext.lean) | `Track.locate`、`expand` 给出混合步长下的父地址与复制增量，`front_gap` 计算嵌套入口的一阶差。 |
| [TrackTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackTest.lean)、[TrackLocal.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackLocal.lean)、[TrackGround.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackGround.lean)、[TrackLevel.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackLevel.lean) | `flatten` 保留最后一步的差值，`ground`、`all_steps` 给出逐层复制的保持律。 |
| [TrackRow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackRow.lean)、[TrackLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackLimit.lean)、[TrackFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackFixed.lean) | `Track.through` 无条件覆盖 [1,3,2,5,4,8] 及以下标准词；`envelope`、`exact_rank`、`exact_index` 给出共同排名 M，`strict`、`fixed` 给出 J < M 与 ε_M = M。 |
| [Fan.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Fan.lean)、[FanRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanRead.lean)、[FanStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanStep.lean) | `Fan.inherited`、`upper` 证明拼接点以上的父地址与读数保持，`instruction_eq` 给出任意拼接高度和副本数的输出。 |
| [FanEntry.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanEntry.lean)、[FanShape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanShape.lean)、[FanBand.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanBand.lean) | `Fan.limit` 保留入口的二阶信息，`Fan.flat` 对层数和等值尾长均无限制。 |
| [FanLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanLimit.lean)、[FanFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanFixed.lean) | `Fan.through` 覆盖 [1,3,2,5,4,8,9] 及以下标准词；`exact_rank`、`exact_index`、`strict` 和 `fixed` 证明共同排名为 N、M < N 且 ε_N = N。 |
| [FanClimb.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanClimb.lean)、[FanCascade.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanCascade.lean)、[FanReduction.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanReduction.lean) | `Fan.expand` 适用于 k+n > 0 的逐次求和尾词。`sampled` 给出可及性归约，`envelope` 有可及性前提。 |
| [Spine.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Spine.lean)、[SpineDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDigit.lean)、[SpineMachine.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMachine.lean) | `extension_iff` 给出标准追加的精确范围，`Node.child`、`smaller`、`longer` 核对逐位指令。 |
| [SpineAccess.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineAccess.lean)、[SpineTrace.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTrace.lean) | `global` 与 `no_trace` 给出全域终止的等价判据；`four` 只处理 [1,4]。 |
| [SpineCost.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCost.lean)、[SpineRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRank.lean) | `partial_sum` 与 `cost_exact` 从子节点的序数和恢复单块指数，要求左端有指数。 |
| [SpineLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLimit.lean)、[SpineRows.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRows.lean) | `three_column` 与 `three_peak` 无条件给出每个正行数的增量；`limit` 仍要求 `All`。 |
| [SpineScore.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineScore.lean)、[SpinePlain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePlain.lean)、[SpineDescent.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDescent.lean) | `plain_output` 还原原样复制。分块序数排名在复制、截取和降低末项后严格下降，`Trace.nonplain` 排除最终只复制的轨迹。 |
| [SpineHard.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineHard.lean)、[SpineJump.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineJump.lean) | `Trace.hard` 证明无限轨迹反复遇到末项至少为 4 的非复制节点；`jump_global` 是等价式，`jump_limit` 以 `JumpAll` 为前提。 |
| [SpineFloor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloor.lean)、[SpineWindow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWindow.lean)、[SpineBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBlock.lean) | `four_suffix` 证明新列的读数严格大于 2；`Plain.pays` 与 `four_decreases` 分别给出记录排名的不增与严格下降。 |
| [SpineDeep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDeep.lean)、[SpineVisit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineVisit.lean) | `Trace.deep` 排除最终只原样复制或在末项 4 处非复制的无限轨迹；`visit_global` 为等价式，`visit_limit` 要求 `VisitAll`。 |
| [SpineGuard.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineGuard.lean)、[SpineInterval.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInterval.lean)、[SpineWall.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWall.lean) | `Guard.extract` 和 `Wall.extract` 控制提取时的指针；`Wall.output` 给出所有提取深度上的回填下界。 |
| [SpineBoundary.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBoundary.lean)、[SpineStable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineStable.lean) | `Boundary.output` 与 `Boundary.step` 分别处理原生和逐位指令；`Trace.return_below` 给出两次末项 a+2 之间的必要条件。 |
| [SpineReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReturn.lean)、[SpineCrossing.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCrossing.lean) | `Trace.crossing` 连接已确定列与末项；`Trace.new_two`、`Trace.recurrent_two` 和 `Trace.four_returns` 约束回返。 |
| [SpinePair.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePair.lean)、[SpineBase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBase.lean)、[SpineTransplant.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransplant.lean) | `Tail.synchronize` 证明在最后一个 2 处更换单块前缀保持同指标的展开后缀，辅助词只要求合法。 |
| [SpinePortable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePortable.lean)、[SpineUpper.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineUpper.lean)、[SpineReduced.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReduced.lean) | `portable_of_acc` 转移可及性，`three_iff` 处理已含 2 的单块词。由 `upper_trace_criterion`，只需排除最终总选末项至少为 4 的无限轨迹。 |
| [CascadeStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CascadeStep.lean)、[CascadeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CascadeLimit.lean) | `Cascade.instruction_eq` 计算二次幂后缀的再次展开，`quadratic` 给出 [1,3,2,5,4,8] 的闭式。`cofinal` 对每个深度保留任意一项。`lower_bound` 在全域终止前提下证明 ε_(ξ+ω+1) ≤ \|1-Y\|。 |
| [EpsilonIndex](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EpsilonIndex.lean) | `Y.One.Prime.epsilon_bound` 给出 ε_ω 下界，`epsilon_zero_type` 表示极限编号，`next_epsilon` 给出 1-Y 终止时的下一固定点下界。 |
| [GoogologyProofs.Y.One.Limit](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Limit.lean) | `Y.One.seed_test` 将终止性归约到各个种子。全域排名及 `limit_eq` 仍以全域终止为前提。 |
| [GoogologyProofs.Y.Lift](../../projects/googology.lean/proofs/GoogologyProofs/Y/Lift.lean) | `Y.Lift.segment_type` 计算所选子序的序型，`lower` 在指令与良序前提下给出 ε₀ + ω 的下界。 |

[数列证明的适用域](y.md)列出了 0-Y 与矩阵的对应关系，以及 1-Y 和 ω-Y 仍需满足的条件。

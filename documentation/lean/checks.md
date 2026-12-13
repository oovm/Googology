# 复验本地证明

[Lean 工作流](../../.github/workflows/check-lean.yml) 在推送到 `dev`、`master` 或以它们为目标的拉取请求中运行，也可手动触发。它独立构建两个 Lean 包，检查示例和公理依赖，最后核对两份 Lake 锁文件。使用仓库锁定的工具链，从 `projects/googology.lean` 开始可在本地复验：

```sh
lake build
lake env lean examples/Countdown.lean
cd proofs
lake build
lake env lean Examples/CountdownRank.lean
lake env lean Examples/Audit.lean
git diff --exit-code -- ../lake-manifest.json lake-manifest.json
```

[依赖清单](../../projects/googology.lean/proofs/lakefile.toml)只直接引入本地核心包和 Mathlib。所有矩阵证明随默认目标构建。只检查矩阵时，可在 `proofs` 下运行 `lake build GoogologyProofs.BM4`。

[审计入口](../../projects/googology.lean/proofs/Examples/Audit.lean)使用 `Lean.collectAxioms` 逐条计算声明的传递公理依赖，仅允许 `propext`、`Classical.choice`、`Quot.sound`。出现 `sorryAx`、其他公理或缺少目标声明时，Lean 返回非零退出码。检查只覆盖 `targets` 里的声明及其依赖，不会判断定理的前提是否已由具体记号满足。

| 修改的位置 | 需要核对的声明 |
| --- | --- |
| 标记与搬移 | `Room.start`、`smaller`、`terminates` |
| 可达性、比较与数值输出 | `comparable`、`digit_order`、`matrix_injective` |
| 高度与片段 | `below_seed_iff`、`diagonal_shape`、`diagonal_digit`、`Cuts.fragment_iff`、`Cuts.fragment_type` |
| 排名及上确界 | `rank_exact`、`rowType_diagonal`、`Cuts.limit`、`Cuts.strata`、`full_eq_sup` |
| 补行与排名比较 | `Pads.simulate_keep`、`MarkedDomain.padded_add`、`Cuts.absorb` |
| 一行森林 | `OneRow.reads_iff_rank`、`OneRow.diagonal_rank`、`OneRow.rowType_one` |

单独运行 `lake build GoogologyProofs.Z2.FragmentTower` 检查分层推导。核对 `Fragment.Proof` 的归纳和理解均检查主体，`Ctx.known` 只接收同层推导。`tower_zero` 的层号应恒为 0，幂塔高度任意。`row_lower` 允许表示随对角阵宽度变化，`strict_row_upper` 则要求同一个宽度界覆盖一份表示的全部地址。`assemble` 是条件结论。

运行 `lake build GoogologyProofs.Z2.FragmentZeta` 检查正层。核对 `Fragment.complement` 使用两次同层理解，且第二次只读取成员关系。检查 `EpsilonOrder.least_at` 的输入和输出同为第 n+1 层；`Fragment.Zeta.certified` 的证明层号恒为 1。比对 `Zeta.instruction` 时要同时映射源、指令与目标。`Zeta.ranks` 枚举的是各阶段地址排名的并，不是单份表示的高度。

在 `proofs` 中运行 `lake build GoogologyProofs.Z2.OmegaMatch` 可单独复验[二阶算术比较](z2.md)。检查 `Z2.Natural.least_nat` 的结论是 `Proves (least natural)`，检查 `Presentation` 没有以良基性为字段。`Extend.least_extend` 必须从原表示的有限推导得到新推导。检查 `match_zero` 覆盖双向模拟的全部零行状态和自然数状态。检查 `Product.least_product` 的输入是两份 `Proves` 推导；`Presentation.product_height` 的左因子是内序，右因子是外序。检查 `Radix.code_arith`、`guard_true`、`relation` 和 `least_power`：前者排除集合量化，中间两项保证比较保持原义，最后一项必须产出 `Proves`。`pto_fixed` 和 `epsilon_lower` 依赖这份推导。`match_tower` 逐段匹配，`covers_one` 允许段号随状态改变。完整一行要求 `Hereditary.match_one` 的两个方向使用同一份固定表示。核对 `SelfOrder.least_checked` 的有限推导、`laws_true` 的算术条件、`rank_lt_epsilon` 的逐点上界和 `next_lower` 的 ε₁ 下界。

对带初始段的地址序，先核对 `Seeded.least_checked` 使用输入表示的推导，再检查 `Seeded.laws_true`、`Seeded.recursive` 与 `Seeded.least`。`Presentation.next_le` 中输入侧必须是严格小于，否则会丢失取下一个不动点的性质。`finite_epsilon` 要求序型等式，`omega_lower` 只给出上确界下界。检查 `match_finite` 的两个方向以及 `native_covered_iff` 的严格边界。

统一表示的入口是 `EpsilonOrder.presentation`。核对 `least_checked` 的输入是原表示的推导，`rules_true` 在标准模型中验证算术条件，`height` 使用无最大元条件。自然数序特例要求 `omega_exact` 和 `omega_strict`。核对 `OmegaMatch.instruction`、`paths`、`both_ways` 与 `marker` 使用同一个 `omegaStage`，且作用域只到 ε_ω。`epsilon_fixed` 不直接推出整体等式，须分别检查 `index_lower_iff` 和 `index_upper_iff` 的全称量词。`bounds_by_machines` 只给出一般判据，不能替代两族模拟的构造。

运行 `lake build GoogologyProofs.Y.Endpoint GoogologyProofs.Y.One.RootSearch` 检查端点和找根。对 0-Y，先核对 `Endpoint.distinct` 中两种长度，再核对 `standard_cut` 的起始词与 `paths_cut` 的非空路径。对 1-Y，检查 `Diagonal.walk_spec` 的同高分支，以及 `RootSearch.run` 在查找失败时是否仍返回 `none`。两侧使用相同的差分行表示和回填操作，不能据此断言其他行构造或回填实现与之等价。

运行 `lake build GoogologyProofs.Y.One.RowRoot` 检查稀疏建行。核对 `RowScan.probe_eq` 的阈值上界、`First.sparse` 的提取保持性、`all_columns` 的任意提取次数以及 `root_eq` 中独立于复制次数的根。单步建行的预算不能用作整条展开路径的界。

表中短名相对于 `Googology.BM4`。数列部分可运行 `lake build GoogologyProofs.Y.One.SpineAlternatives`，并按 [Y 数列证明](y.md) 中的适用域核对 `Zero`、`One`、`Flat`、`Lift` 与 `Exhaustion` 各组声明。核对 `One.Spine.no_trace` 中的轨迹仅使用数值指令；`three_column` 与 `three_peak` 对每个正行数成立，`limit` 另要求 `All`。检查 `Plain.decreases` 时，上界 k 在整段复制中固定；`Trace.hard` 的起始位置任意，`jump_global` 要覆盖 [1,n+4] 的所有自然数 n。检查 `Trace.deep` 时，k 只约束最后一个 2 后、首个 3 前的记录。`visit_four` 的起点不必满足 `Deep`，终点必须满足，且每次访问都要经过非空路径。检查 `Trace.crossing` 时，边界列的一阶差分必须为 1，目标词的末列不计入已确定前缀；`Trace.new_two` 要求起点已确定前缀含 2。检查 `Zero.Native.schedule_iff` 时，两侧使用同一完整指标列表。`One.Spine.three_iff` 需要单块词已有 2；`upper_trace_criterion` 是反例存在性的归约。

检查 `Insert.synchronize` 时，插入段允许等于边界值，原尾段和新尾段均须严格大于它。`Chain.iff_ready` 要求追加后的词标准；`gaps_exec` 在原生逐位边上对新词的删尾前缀扫描。核对 `split_criterion` 两个分支的量词：固定情形要求每段新增读数全都高于固定值，无界情形要求最终超过任意给定自然数。

检查 `One.First.initial_type` 时，核对左边使用的 `SegmentLt` 是严格前段，且定理没有 `program.Terminates` 参数。`One.First.strict` 才要求全域终止。`One.Beyond.classify` 与 `One.Beyond.initial_type` 要覆盖严格前段的全部标准词，包括 [1,3] 本身。检查 `One.Offset.append_rank` 时，拼接后的词也必须在生成域中。`One.Repeat.three` 只依赖 [1,3] 的局部可及性，右乘 ω 的顺序由 `finite_rank` 决定。检查 `One.Triangle.commute` 时，应保留末项大于 1 的条件；`One.Triangle.criterion` 右侧的 `Extra` 是需要独立验证的可及性命题。核对 `One.Triangle.projection` 不依赖全域终止；`four_iff` 的索引是 `First.Segment` 中的所有词，`units_width` 只处理全 1 索引。核对 `One.Prime.power` 只要求当前单块词可及。`One.Prime.mixed` 限制区间内的状态，不能把索引也限制为单块词。`One.Period.iso` 的目标只含半开区间内的单块词。核对 `push_branch`、`pull_branch` 覆盖两个方向，`top_rank` 的右乘因子是 ε₀，`through` 不要求全域终止。核对 `ShiftRows.full_rank` 时，确认 z 有标准单块词的类型，`ShiftRows.first_excluded` 排除任意延长。`Return.instruction_eq` 的后缀从 2 开始倍增，`Return.criterion` 从指标 2 开始，`Return.limit` 的前提是端点可及。`Return.accessible` 消去该前提，`exact_rank`、`exact_index` 与 `strip_type` 分别给出完整排名 H · H、单块排名 H + H 和半开单块区间序型 H。核对 `Graft.full_rank` 的源词严格小于 [1,3]，`Return.generated` 和 `Return.onto` 覆盖映射的两个方向。核对 `Double.repeat_eq` 在指标 0 保留一个 [2,5]。`Cross.exact_rank` 的端点为 [1,3,2,5,3]；`Cross.criterion` 的端点为 [1,3,3]，其指标 2 起的分支仍需验证。核对 `Batch.flat` 的参数是完整一行生成域，`Factor` 要求整词标准。`Batch.example_step` 的结果末项为 6，`Batch.through` 的端点末项为 5。核对 `Panel.commute` 要求源末项大于 2，末项等于 2 时 `Panel.full` 使用整块重复。`Panel.child_factor` 的 d 从 0 开始，指数为 β(d)。`Panel.through` 覆盖末项为 6 的端点，`Panel.exact_rank` 无全域终止假设。核对 `Ladder.instruction_eq` 的第 d 个分支含 d+1 对，`Ladder.criterion` 归约后首个分支以 [4,7] 结尾。`Tower.rank` 覆盖任意 d，前缀因子 H 位于左侧，`Tower.calibrated` 同时核对完整排名与单块排名。`Tower.through` 无需全域终止；`Tower.cross_bound` 仍要求 [1,3,3] 可及。`Ray.instruction_eq` 的幂从 k 开始，共 d+1 项。`Ray.first_iff` 的首个剩余分支以 [4,8] 结尾。核对 `Band.factor` 是块的作用因子，`Band.ranks` 给出完整排名时使用 d+1 个 4。零个 4 时使用 `Return.exact_rank`。核对 `Band.exact_rank` 和 `Band.exact_index` 的下标是 ξ+ω，两者均无全域终止假设。核对 `Cascade.quadratic` 的指标 0 不追加任何项，指标 2 追加 [7,11]。`Cascade.cofinal` 中 f 无单调性要求，`envelope` 需要 [1,3,3] 可及，`lower_bound` 需要全域终止。`Ribbon.factor` 的矩阵域为完整一行，`Ribbon.stairs` 的第 d 个分支用第 d+1 个对角阵。`Ribbon.through` 不依赖全域终止，`Ribbon.lower_bound` 依赖全域终止。

核对 `Tower.protected_expand` 时仅限制有效的正行父指针。`Ribbon.add_word` 的源词严格小于 [1,3]，`Ribbon.add_height` 单独对所有 β(d) 取上确界。`Stride.instruction_eq` 在 d = 1 时必须以 [5,8,7] 结尾；`Stride.through` 与 `StridePower.through` 的端点分别以 [5,8,5] 和 [5,8,6] 结尾。`Ribbon.mult_word` 的乘法顺序是 β · ρ(x)，`mult_height` 才对整个有限行族取上确界。`Stride.limit` 需要起点可及，`Stride.lower_bound` 需要全域终止。

核对 `Nest.realize` 对任意作用基础归纳，`Nest.ranks` 已实例化为原生 VM，且指标 d 无上界。`Nest.accessible` 必须消去 `Stride.limit` 的前提。`Nest.calibration` 要同时检查 `above` 的严格不等式、`fixed` 的 ε_C = C 和 `least` 的最小性。`Nest.through` 无全域终止前提，`Nest.lower_bound` 才需要全域终止。

核对 `Even.expand` 的副本数为 d+1，复制宽度 n+3 与读数增量 3+2n 分别由两个父地址确定。`Even.envelope` 需要起点可及。检查 `Zeta.advance` 的前提量化任意作用基础，`Zeta.calibration` 需要 H ≤ α。`Zeta.ranks` 及 `Zeta.through` 不依赖全域终止；`Zeta.lower_bound` 才有此前提。

检查 `Scope.Ranked` 的同一见证覆盖所有基础。`Scope.test` 仅验证前缀稳定性，`raw_rank` 必须在 `native` 上取数值。`valid_odds` 的尾长和嵌套深度要分别任意。`Scope.accessible` 应消去 `Even.limit` 的前提，`Scope.interleave` 须证明中间词确实标准且排名受两个相邻分支控制。`Scope.fixed` 和 `Scope.through` 无条件成立；`Scope.lower_bound` 需要全域终止。

核对 `Pitch.upper` 的根列只要求正高度，`Slope.step` 仍要求输入合法且填充项不小于末项。`Slope.all_copies` 的深度与副本数独立取值，`Slope.exec` 在指标 0 保留一个 7。`Slope.through`、`Slope.exact_rank`、`Slope.fixed` 不要求全域终止，`Slope.lower_bound` 要求全域终止。`Slope.expand` 展开的是第 d+2 个二次尾词，`Slope.linear` 给出 r+1 项等差列，`Slope.envelope` 要求原端点可及。

核对 `Track.expand` 要求所有分隔差值不小于 t，最后一步等于 t，根列第一阶差为 t−1。`Track.flatten` 必须保留最后一步的限制。`Track.all_steps` 覆盖所有层数，`Track.rows` 的起始层与尾长互相独立。`Track.lines`、`Track.envelope`、`Track.through` 和 `Track.fixed` 无需全域终止；`Track.lower_bound` 仍以全域终止为前提。`Track.remaining` 首个待证分支的尾部为 [4,8,16]。

核对 `Fan.upper` 保留拼接点读数，允许根列高度大于拼接高度。`Fan.filled` 读取下一根的值再加 1；`Fan.flat` 要量化全部层数和尾长。`Fan.through`、`Fan.fixed` 无条件成立，`Fan.lower_bound` 仍要求全域终止。`Fan.expand` 的高度为 k+n−1，要求 k+n > 0，输出含 r+1 个新段。`Fan.sampled` 只做等价归约；`Fan.envelope` 要求原端点可及。

`One.Prime.row_fixed` 要求 h > 0。`One.Prime.zero_fixed`、`One.Prime.epsilon_bound` 无需全域终止；`One.Prime.fixed` 和 `One.Prime.next_epsilon` 需要 1-Y 全域终止。适用域和证明过程见[矩阵良序](bms.md)，其他记号的检查入口见[定理索引](results.md)。

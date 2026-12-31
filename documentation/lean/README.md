# Lean 开发指南

[Lean 工程](../../projects/googology.lean/) 用于证明记号系统和递归调用的数学性质。各系统自行定义状态与指令，通过关系接入公共框架。新增记号不要求实现解析器、CLI 命令或共享语法树。

- [接入新记号](extending.md)：从倒计时示例理解覆盖性、排名和序型。
- [定理索引](results.md)：按模块查找已证明的结论及其适用域。
- [独立复验](checks.md)：在本地构建证明并审计公理依赖。
- [葛立恒超立方体问题归档](../graham-cube/README.md)：对称性阈值、一般二染色的八层上界与带前提的加权估计。
- [Y 数列的生成域与极限](y.md)：区分数列指令、父链接读数、提升分支和有限层覆盖。
- [二阶算术与证明论序数](z2.md)：从有限推导构造可证良序表示和对应的下降机器。
- [固定行数的 BM4](bms.md)：查看父列指令、良序、精确排名和一行 ε₀ 证明。
- [燃烧数与递归间距](fusible.md)：真后继、伪燃烧数、修正递归及加权变体。
- [对数伪燃烧函数](../fusible/logarithmic-fusible-bounds-and-graham.md)：$f(2)$ 的上下界、$f(3)>G_{64}$ 的详细证明及[精确箭头数分界](../fusible/arrow-threshold.md)。

## 构建核心包

安装 elan 和 Git。以下命令从仓库根目录开始执行。[工具链文件](../../projects/googology.lean/lean-toolchain) 指定 Lean 4.36.0。核心包不依赖 Rust、Node.js、Mathlib 或产品构建产物。

```sh
cd projects/googology.lean
lake build
lake env lean examples/Countdown.lean
```

[倒计时示例](../../projects/googology.lean/examples/Countdown.lean) 证明前驱机器的非空路径关系恰好等于自然数严格小于关系。示例文件单独检查，需执行最后一条命令；成功时退出码为 0。

## 加载序数语义

从 `projects/googology.lean` 目录继续执行：

```sh
cd proofs
lake exe cache get \
  Mathlib.SetTheory.Ordinal.Rank \
  Mathlib.SetTheory.Ordinal.Veblen \
  Mathlib.SetTheory.Cardinal.Regular \
  Mathlib.Computability.RE \
  Mathlib.Tactic.DeriveCountable \
  Mathlib.Data.Nat.Factorization.Basic \
  Mathlib.Data.Finsupp.WellFounded \
  Mathlib.Data.Nat.Hyperoperation \
  Mathlib.Data.Nat.Log \
  Mathlib.Data.Nat.ModEq
lake build
lake env lean Examples/CountdownRank.lean
lake env lean Examples/Audit.lean
```

`lake exe cache get` 可选，用于减少从源码编译 Mathlib 的工作量。首次构建需要联网获取[依赖清单](../../projects/googology.lean/proofs/lake-manifest.json)锁定的版本，复验时请保留清单。只需通用序数接口及其依赖时，在 `proofs` 中运行 `lake build GoogologyProofs.Framework`。

| 导入名 | 工作目录 | 提供的能力 |
| --- | --- | --- |
| `Googology.Framework` | 核心包根目录 | 虚拟机、下降证明、模拟、调用、展开与覆盖 |
| `Googology` | 核心包根目录 | 核心框架和各记号系统示例 |
| `GoogologyProofs.Framework` | `proofs` | 核心框架、序数排名和精确标定 |
| [`GoogologyProofs.PFR`](../../projects/googology.lean/proofs/GoogologyProofs/PFR.lean) | `proofs` | 三盒递推的终止性、反馈界与条件判据 |
| `GoogologyProofs` | `proofs` | 证明框架和各体系定理，包括矩阵与 Y 数列片段 |

在 `proofs` 下运行 `lake build GoogologyProofs.PFR`，可单独构建 Prime-Factor Feedback Rewriting。`Googology.PFR.Question` 定义了比较命题 `graham 64 < F 52969`，目前尚未证明。

[公理审计程序](../../projects/googology.lean/proofs/Examples/Audit.lean) 自动检查选定声明直接或间接依赖的公理。若发现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理（包括 `sorryAx`），检查失败。新增主要定理时须把声明名加入审计数组。

## 独立复验

[复验指南](checks.md)按模块列出要核对的声明。矩阵的所有定理都在本地证明包中构建。

Lean 模型独立于 Rust、SDK 和 CLI 的构建与发布。Lean 关系上的证明不能直接证明对应解析器、正规化器或可执行程序正确。运行时适用域见[产品规则](../rules.md)，产品测试命令见[开发指南](../development.md)。

# 记号目录

`gog catalog` 读取记号族注册表，涵盖现代大数记号、方法、结构和函数。各体系保留自己的语义。Rust 核心实现可执行规则；TypeScript 目录记录名称、版本、来源和支持范围。

## 能力分层

每个方案独立记录以下九层能力：

| 层 | 含义 |
| --- | --- |
| `syntax` | 解析与正规化 |
| `construct` | 对象构造与相等判定 |
| `compare` | 按该方案的规则比较次序 |
| `expand` | 展开、斩首、基本列或重写 |
| `termination` | 终止性或良序性的证据 |
| `ordinal` | 序数解释及其适用域 |
| `convert` | 向其他方案转换以及转换所保持的性质 |
| `diagram` | 深渊图、展开图或依赖图 |
| `export` | `toTex()`、JSON 和可共享样例格式 |

状态包括 `supported`（支持）、`partial`（部分支持）、`evidence-gap`（缺少证据）、`planned`（计划中）和 `not-supported`（不支持）。`evidence-gap` 表示可能已有计算能力，但当前版本未完成相应证明。`planned` 方案尚无可执行规则。

## 记号族

| 记号族 | 范围 |
| --- | --- |
| 基础序数 | 序数算术、CNF、ε/ζ、Veblen φ 及其扩展 |
| OCF 与坍缩函数 | ψ、ψZ、BOCF、MOCF、NOCF 和自定义坍缩方案 |
| 序列与 Hydra | PrSS、PSS、LPrSS、HPrSS、等待型、可容许型和星型 Hydra，HSS/SSS/ZSS、SGH 和 Catching |
| 矩阵系统 | BMS4、双行 BMS、BM3.3、TBMS、非递归 BMS、LPMS/LPMS2、UPMS、GBMS、Ω 行 DBMS、IBMS、Martant BMS、BLM |
| Y 序列 | 0-Y、1-Y、ω-Y、弱 MMS、BrSS、III Y、TBMS 分析和同层深渊图；1-Y 与 ω-Y 支持记录驱动的块图，ω-Y 提供 `legBasedAscension` 显式变体 |
| 反射与稳定性 | Π₁ 至 Πω 反射、满射复合、I/M 函数、不可达基数、Mahlo 基数、弱紧致基数、稳定性及 M 记号 |
| 投影 | 一、二、三重投影，向上投影、ψH、投影序列和 OCF 内的反射行为 |
| Worm 与 Cutting | Cutting、BO、超限 Worm、P 记号、复杂度与传递模式、自定义方案 |
| 大数函数 | FGH、Hardy、SGH、Hydra 函数、坏序列函数、缓慢下降、Goodstein、TREE、SCG |

## 注册表

`src/catalog.ts` 导出 `NotationCatalog`、`CATALOG`、`NOTATION_FAMILIES` 和能力层类型。`NotationCatalog.register` 拒绝重复的族 ID 或方案 ID。同族方案仍各自维护规则版本。

`gog catalog` 用于查有哪些方案及各层的支持状态；`gog support` 用于查当前系统有哪些可执行操作。两者分别对应记号目录和[操作支持矩阵](support.md)。

## 将能力标为已支持的条件

1. 锁定定义和来源。
2. 固定输入与版本，能够复现来源样例。
3. 通过独立预期值或证明核对结果。
4. 超出已声明的适用域时返回准确的错误。

解析或渲染成功不能证明支持展开；展开结果一致不能证明序数解释正确。登记转换时必须说明其承诺：保持单步展开、保持次序，或仅提出候选序数对应。

# 深渊图第一批样张（D1）

本目录是 08 号任务书 D1 的两对真实深渊图产物：每组同一份结构分别渲染数值视图与矩阵视图，画布、字位、折角与线段坐标完全一致。

## 复现命令

在仓库根目录运行：

```text
cargo run --offline -p googology-presentation --example abyss_first_batch -- documentation/abyss
```

示例程序会重新写出同目录下的四份 `.svg` 与四份 `.json`（每份图对应一份机器可读摘要）。

## 两组输入

| 组 | 输入 | 系统 |
| --- | --- | --- |
| 十五列 | `1,4,7,10,7,9,4,7,9,13,17,21,17,19,5` | 0-Y |
| 八列 | `(0,0,0)(1,1,1)(2,2,2)(2,2,0)(3,3,1)(4,2,0)(5,3,1)(3,3,1)` | BMS |

## 产物

| 文件 | 系统 | 视图 | 数字 | 矩阵格 | 腿 | 画布 | 红色追踪格 |
| --- | --- | --- | ---: | ---: | ---: | --- | ---: |
| `0y-15.svg` / `.json` | 0-Y | 数值 | 60 | 45 | 37 | 1151 × 429 | 3 |
| `bms-15.svg` / `.json` | 0-Y | 矩阵 | 45 | 45 | 37 | 1151 × 429 | 2 |
| `0y-8.svg` / `.json` | BMS | 数值 | 32 | 24 | 19 | 745 × 369 | 7 |
| `bms-8.svg` / `.json` | BMS | 矩阵 | 24 | 24 | 19 | 745 × 369 | 6 |

- 八列末列 c7 在三个深度上的父列都是 c3；数值视图的差依次为 `6`、`2`、`1`。
- 十五列末列 c14 只有深度 0 的父项 c6（差 `1`）；完整数值视图写到第四行全 1 辅助行，共 60 个数字。
- 矩阵视图保留末层行槽与空深度标签，不写出第四个 BMS 分量。
- `.json` 的 `abyss` 字段携带规则层结构（`values`、`levels`、`parents`、`matrix`、`pairable`、`pair_block`）、视图行文本、追踪腿与追踪格。

独立固定样例预期见 `documentation/fixtures/abyss.json`，由 `googology-rewrite` 的 `tests/abyss.rs` 与 `googology-presentation` 的 `diagram.rs` 单元测试核对。

本批只落地 Rust 规则层与 Boost Plotter 渲染。SDK、CLI、N-API、WASM 的 `abyss` 图种入口与其余图种整改属于后续 D2–D4。
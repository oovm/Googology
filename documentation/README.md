# OpenGoogology 开发者文档

这里面向扩展记号系统、维护 Rust 核心与语言绑定、编写 Lean 证明的开发者。产品使用说明由 VMZ 官网提供，站点源码在 [homepage](../projects/googology.ts/sites/homepage/)。

| 开发任务 | 参考文档 |
| --- | --- |
| 搭建环境、构建原生模块、运行测试 | [开发指南](development.md) |
| 理解 Rust、绑定层、SDK 和站点的职责 | [架构](architecture.md) |
| 添加记号、声明能力、核对实现范围 | [记号目录](catalog.md)、[支持矩阵](support.md) |
| 实现正规化、比较、基本列和跨体系转换 | [数学规则与依据](rules.md) |
| 维护命令行参数、报告和退出码 | [CLI 接口约定](cli.md) |
| 复现研究样例、区分观测与证明 | [研究记录](research.md) |
| 葛立恒数的原问题（已结项） | [超立方体染色：论文、Lean 证明与复核数据](graham-cube/README.md) |
| 对数伪燃烧函数的整数值 | [逐步证明 $f(2)$ 的上下界和 $f(3)>G_{64}$](fusible/logarithmic-fusible-bounds-and-graham.md)、[箭头数分界](fusible/arrow-threshold.md) |
| 构建证明库、接入新记号、复验序型 | [Lean 开发指南](lean/README.md) |
| 构建本地证明并检查公理依赖 | [独立复验](lean/checks.md) |
| 核对各阶段交付条件与范围 | [验收标准](roadmap.md) |

开发者文档使用中文，代码标识符、规则 ID、可执行命令和协议字段沿用原文。文档随源码一起维护。修改规则 ID 或适用域时，在同一提交中更新 [规则表](rules.md) 和 VMZ 官网支持页。

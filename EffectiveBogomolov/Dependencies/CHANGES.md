# 内置依赖与来源

根目录的 Lake 配置直接从 `Dependencies/Stacks` 和 `Dependencies/Mordell` 读入源文件。这里只收录默认目标所需的 Lean 模块及其传递依赖。不同项目的原始命名空间保持不变。

| 上游 | 固定提交 | 原工具链 | 模块数 | 许可证 |
| --- | --- | --- | ---: | --- |
| [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) | [d759079eeb1f37f8ae49e7c725b6b6838ac64a9e](https://github.com/AxiomMath/Stacks/tree/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e) | Lean 4.37.0 | 4,864 | [Apache 2.0](../LICENSES/Stacks.txt) |
| [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) | [5678849972bbad0fb58362c61b553f413a33c86a](https://github.com/AxiomMath/Mordell/tree/5678849972bbad0fb58362c61b553f413a33c86a) | Lean 4.36.0 | 61 | [Apache 2.0](../LICENSES/Mordell.txt) |

Stacks 部分由 442 个 StacksCore 模块和 4,422 个 StacksFrontier 模块组成。完整清单见 [SOURCES.tsv](SOURCES.tsv)，列出本地文件名、原仓库内的相对路径、原始文件摘要及工程内文件摘要。摘要是以 UTF-8 编码并将换行统一为 LF 后的 SHA-256。除下列六个模块外，文件均照录自固定提交。

## 编译设置

`lakefile.toml` 为内置库保留严格的隐式参数检查和实例合成深度 3，使用单线程同步展开证明，并把每个命令的心跳预算设为 2,000,000，避免复杂的层论证明在默认预算下超时。这些选项只控制编译过程。工程同时使用传统 Lean 文件和带 `module` 头的上游文件，`allowNonModules` 声明这种混合组织方式。

## 兼容调整

* Mordell.Algebra.BiprojectiveNormality 调整一个不等式的方向。
* Mordell.BombieriVojta.Representative.BasicSystem 显式取出簇的整性实例。
* Mordell.Height.Weil.LinearMapUpper 适配系数公式的命名与等号方向。
* Mordell.General.FormRestriction 保留 CurveProduct.FormRestriction 中适用于任意闭子概形的双齐次限制证明，并改为直接导入所需的图册结果。去掉仅用于特定曲线的末节。
* StacksFrontier.AlgebraicGeometry.TwistGluedProduct.Comparison 将图册映射的复合等式分步证明，降低内核归约的内存使用。
* StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DegreeExpansion 在独立命名空间中保留 AsymptoticRiemannRoch 的维数展开及完整证明。去掉独立的正性结论，加入 HilbertPolynomialHighTwist 和 DivisorFirstDifference 中实际用到的两个引理证明，并公开一个已有张量幂同构的存在性结论。

[changes.json](changes.json) 给出六个文件的精确逐行差异。每项的 `source` 和 `module` 分别是上游与工程内的模块名，`initial` 和 `final` 是对应摘要。`changes` 的每一项为 `[start, end, text]`，按零起点的左闭右开行区间记录。文件均已应用这些调整并附来源说明。差异记录仅用于查阅。

部分原始注释讨论了其他版本或其他声明中的证明占位符。Lean 对本工程的公理审计以实际声明及其传递依赖为准。

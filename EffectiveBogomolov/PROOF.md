# 证明导读

对应[论文第 1 节的主定理及次数推论](https://github.com/Zzi-Wang/elliptic-lehmer-bounds/blob/8ff877ff1d248e5e708bf9deeaa74ccc5d029e64/tex/effective-bogomolov.tex)。固定版本为 `8ff877ff1d248e5e708bf9deeaa74ccc5d029e64`。本文解释 Lean 声明之间的关系，所有数学结论以可编译的源码为准。

## 从陈述开始核查

设 $K$ 为特征零、代数闭且代数于 $\mathbb Q$ 的域。$A/K$ 是 $g$ 维阿贝尔簇，$L$ 是对称丰沛有理线丛，$X\subsetneq A$ 是闭整子簇，$r=\dim X>0$。要求 $X-X$ 生成的子群在 $A$ 中 Zariski 稠密。

| 原稿记号 | 定义所在文件 | 核查重点 |
| --- | --- | --- |
| $A$ | [Main](SchemeBridge/Main.lean) | 底为 $\operatorname{Spec} K$ 的群概形，满足 Stacks 的固有性和几何整性条件 |
| $X$ | [Subvariety](SchemeBridge/Subvariety.lean) | 由理想层指定，闭子概形须为整概形 |
| $X-X$ 生成 $A$ | [Cycles](SchemeBridge/Cycles.lean) | 先取点群中差集生成的子群，再取其在概形中的闭包 |
| $L$ | [Polarization](SchemeBridge/Polarization.lean) | 对称丰沛可逆层与正整数分母，反演拉回在 Picard 群中固定其类 |
| $\widehat h_L$ | [NeronTate](SchemeBridge/NeronTate.lean) 和 [HeightEquality](SchemeBridge/HeightEquality.lean) | 证明与 Faltings 高度机器给出的 Néron–Tate 高度一致，并用唯一性定理消除选择 |
| $V=d_L(A),\ D=d_L(X)$ | [Degree](SchemeBridge/Degree.lean) | 取几何交数，维数为 $d$ 时除以分母的 $d$ 次方 |
| $\mu_L(X)$ | [Cycles](SchemeBridge/Cycles.lean) | 低于或等于阈值的点在 $X$ 上稠密，取所有这类实数的下确界 |
| $\delta_L(X)$ | [Degree](SchemeBridge/Degree.lean) 和 [Obstruction](SchemeBridge/Obstruction.lean) | 遍历 $X\subseteq Z\subsetneq A$ 的全部闭整子簇，证明下确界为正且能取到 |

[PicardRepresentative](SchemeBridge/PicardRepresentative.lean) 证明上述 $L$ 的表示覆盖有理 Picard 群中的每个对称丰沛类。反演不变性在张量 $\mathbb Q$ 后成立时，先消去整系数差类的扭元，再用正张量幂得到对称代表。两个代表取适当的共同倍数，能用同一射影嵌入计算。这说明体积、次数、障碍指数、高度和必要最小值均与代表的选择无关。

[EquivalentForms](SchemeBridge/EquivalentForms.lean) 给出有理 Picard 类表述、两个极值在序理论意义下的刻画、任意稠密高度阈值的下界和满足标准 Néron–Tate 定义的任意高度函数的下界。

## 从概形到射影模型

[Realization](SchemeBridge/Realization.lean) 构造一个正整数 $m$、射影坐标 $P$ 和满足加减公式的极化模型，使射影次数除以 $m^{\dim Z}$ 等于 $d_L(Z)$。在点上构造的高度为
$$
  \lim_{n\to\infty}\frac{h(P([2^n]x))}{m\,4^n}.
$$
极限及缩放在 [AbsoluteTate](Bogomolov/AbsoluteTate.lean) 中证明。取共同高次嵌入后，双齐次限制与立方体定理给出所需的坐标公式。几何次数的比较使用 [DegreeEquality](SchemeBridge/DegreeEquality.lean) 中的 Hilbert 函数与几何交数比较。

[RealizationGeometry](SchemeBridge/RealizationGeometry.lean) 逐项传送维数、闭子簇、横截性、必要最小值和障碍指数。因而射影模型上得到的下界可原样用于概形上的陈述。取 $Z=X$ 得到次数推论。

## 规范度量与切投影

1. [ActionField](Bogomolov/ActionField.lean) 的 simultaneous_model 选取包含坐标方程、群运算及有限多个自同态图像方程的全虚数域。扩域后的嵌入由 [ArithPlaceMap](Bogomolov/ArithPlaceMap.lean) 作用到固定复纤维。
2. [MetricCycle](SchemeBridge/MetricCycle.lean) 证明实际复周期胞中的子簇体积乘以维数阶乘，等于射影次数。奇异部分用较低维的 Hausdorff 测度估计处理。
3. 令 $Q_v$ 为对归一化体积测度积分所得的实正交切投影平均。通过 [GeoTanMeanPeriods](Bogomolov/GeoTanMeanPeriods.lean) 的周期整性、图像的代数化及 [MetricTrace](SchemeBridge/MetricTrace.lean) 的迹恒等式，[CommonMean](SchemeBridge/CommonMean.lean) 得到同一个代数自同态，它在各无穷处实现 $Q_v$ 的同一个正整数倍。因此可以在各处使用同一个谱 $q$。
4. [SpectralLift](SchemeBridge/SpectralLift.lean) 和 [SpectralPair](SchemeBridge/SpectralPair.lean) 用整自同态逼近选定的两个谱投影。点高度控制来自 [MetricFamilyHeight](SchemeBridge/MetricFamilyHeight.lean) 的线性泛函及 [PointBands](SchemeBridge/PointBands.lean) 的非负性。

## 算术估计的实际证明

形式化采用低高度截面、算术行列式估计和规范度量变分，直接得到热流所需的算术协方差不等式。证明未将任意维数的一般 adelic 交叉理论或完整的 Yuan–Zhang 算术 Hodge 指数定理作为已知结论使用。工程中保留的其他条件归约单独陈述其前提。

### 两层截取

* 第一层在 $[2^k]$ 的图上把 $X$ 截到整曲线 $T$。若 $r=1$，第一层长度为零。第二层在 $T\times T$ 上用带符号的自同态拉回及正倍数的原极化截到整曲线 $U$。
* 在曲线的乘积上，相对度量有两个相同的对角块 $B$ 和两个相同的非对角块 $C$。若 $Q_T$ 为曲线的平均实切投影，则 [ProductSurface](Bogomolov/ProductSurface.lean) 的公式为
  $$
  2\,\operatorname{vol}(T)^2\left(
    \frac{\operatorname{tr}(Q_T B)^2}{4}
    -\frac{\operatorname{tr}(Q_T C Q_T C)}{2}
  \right).
  $$
  [SurfaceFive](SchemeBridge/SurfaceFive.lean) 用这条公式处理三组截面及两组张量积的曲面次数。[CutMass](SchemeBridge/CutMass.lean) 再由混合次数算出第二层截面的总质量，对每个延拓嵌入都成立。
* [GeoTanPolarFormula](Bogomolov/GeoTanPolarFormula.lean) 处理对数势与周期 Poincaré–Lelong 公式。[MetricCutBase](Bogomolov/MetricCutBase.lean) 给出实际嵌入的权函数、度量比较及曲率。[GeoTanSelectFlag](Bogomolov/GeoTanSelectFlag.lean) 在共同的充分大 $k$ 下选取两层截面，使给定的有限组测试在所有相应的共轭上同时满足误差界。

### 从度量变分到协方差

[ArithLocalGaugeTest](Bogomolov/ArithLocalGaugeTest.lean) 在相邻的截面族之间证明相对指数估计。[MetricGauge](SchemeBridge/MetricGauge.lean) 把曲线的几何变分接到该估计。经 [ArithLine](SchemeBridge/ArithLine.lean) 和 [ArithUniform](SchemeBridge/ArithUniform.lean) 处理扩域、归一化与误差后，可在每个谱逼近阶次上对无穷处作加权平均。

[MetricMixedMoment](Bogomolov/MetricMixedMoment.lean) 用切投影和梯度的矩计算变分。对中心化测试函数，固定共同谱中的 $q_i\le q_j$，令 $L_v$ 为两个谱块间带权投影矩阵元的平方和，令 $Z_v$ 为切向能量乘以第二个谱块上平方权的迹。令 $a$ 为一个使高度次水平集稠密的实阈值。[SpectralMoment](SchemeBridge/SpectralMoment.lean) 给出对一切 $t\in\mathbb R$ 的估计
$$
  \sum_{v\mid\infty} n_v
  \left(-2t\frac{D^2}{r^2}L_v
       -\frac{t^2}{2\pi}\frac{D^2}{r^2}Z_v\right)
       \le 432g^4 q_iq_jD^2 a .
$$
这里 $D$ 是所用射影模型上的次数。实际定义见 [MomentBounds](Bogomolov/MomentBounds.lean) 和 [MomentScale](Bogomolov/MomentScale.lean)。[MomentPolynomial](Bogomolov/MomentPolynomial.lean) 取二次式判别式，[MomentCovariance](Bogomolov/MomentCovariance.lean) 用矩阵元和能量估计得到四次方不等式。[ArithSlices](SchemeBridge/ArithSlices.lean) 完成两层切片的选择，给出 covariance_unconditional。

## 从热流返回原命题

[CovarianceLevels](Bogomolov/CovarianceLevels.lean) 将稠密阈值上的协方差估计传到下确界。[HeatEstimate](Bogomolov/HeatEstimate.lean) 先处理三角多项式，再由一致逼近处理连续周期测试函数。在这里有界测试的系数为 $256g^5$。

[TorusObstruction](Bogomolov/TorusObstruction.lean) 对每个候选 $Z$ 用距离测试函数和管状邻域体积估计，得到
$$
  \mu_L(X)\ge \frac{1}{576\pi\,512^4g^{23}}
    \left(\frac{V}{d_L(Z)}\right)^{1/(g-\dim Z)} .
$$
取使障碍指数达到最小值的 $Z$ 得主定理。整个推导只使用原稿的主定理常数。附录中的改进常数及其他独立命题均不在本次验收范围中。

## 如何阅读验证记录

* [默认入口](EffectiveBogomolov.lean) 在 Lake 中导入两个完整的审计模块。[Bogomolov.lean](Bogomolov.lean) 和 [SchemeBridge.lean](SchemeBridge.lean) 用 Lean 自带的 `#guard_msgs` 比对每个本地公开定理和引理的公理报告。匹配内容包括命名空间、声明名和具体公理集合。
* [定理索引](Audit/Theorems.tsv) 记录源码路径、行号和公理集合。最后一列标记相应声明是否出现在十个入口的证明导出中。辅助结果也接受默认目标的逐项检查。
* [声明检查](Audit/Inspect.log) 列出主要定义、定理类型及其公理依赖。[重放程序](Audit/Replay.lean) 递归读取定理的类型和证明项，拒绝超出白名单的公理，将依赖逐项提交到空的 Lean 内核环境，并比对重放前后的目标类型和证明项。
* [独立检查](Audit/Nanoda.log) 来自 Rust 实现的 Nanoda。Lean 导出器会把相关归纳类型、构造子和递归原理成组导出，因此导出检查和直接从证明项提取依赖所得的声明数可以不同。日志中的 `_` 表示打印签名时省略证明体。


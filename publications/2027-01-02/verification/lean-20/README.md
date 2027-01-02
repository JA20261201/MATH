# 不变的上同调类，哪些不能提升？ · The range of restriction defects

[Hexagon 2701.01340v1](https://hexagonmath.org/2701.01340v1) · [原稿源包](https://hexagonmath.org/src/2701.01340v1) · [原有独立链证明与复算](https://github.com/JA20261201/MATH/tree/8afc857398dc448da90f360926541d77b09160c5/publications/2027-01-02/groups/FixedAction) · [Lean](FixedRange.lean) · [有限复算](check.py)

**局部不变不等于能从整体限制下来。** 例如在二元域的四维空间取基 u,v,a,b，令 Tu=a、Tv=b、Nv=a，其余基向量的像为零。两个循环群都取二阶。由 u 给出的类不变，因为 Tu=Nv。但使 Nw=a 的 w 必须含有 v 分量，故 Tw 的 b 分量不为零。这就排除了提升。这个例子中恰有一维缺陷。

对应 *How many invariant classes fail to lift? Restriction in degree one with a fixed cyclic action* 的 `thm:range`、`lem:quot`、`lem:chains`。设 P、Q 分别是 r、s 阶循环群，作用为 1+N、1+T，限制到 P。令 U 为 T 的 s−1 次幂的像，f 为 U 的维数，n 为环境空间维数。d 衡量不变类空间模掉可提升类之后还剩几维。

| 允许改变的作用 | 一般情形 | 例外 r=s=2 |
| --- | --- | --- |
| 只改 N，固定 T | 0 ≤ d ≤ f | 0 ≤ 2d ≤ f |
| N 和 T 都可变 | 0 ≤ sd ≤ n | 0 ≤ 4d ≤ n |

这里说的是每个整数都可达到，不仅是上界。下文说明 Lean 中维数和余核的具体含义。

## 从交叉同态到范围 · Proof map

1. **从群作用开始。** `Fixed.Data` 给出加法群、标量作用及交换的幂零算子。r,s ≥ 2。`Powers` 指定同一素数 p 的两个幂，并要求 p 倍加法为零。`X_norm_sum` 与 `Y_norm_sum` 从这些条件推出范数公式。交叉同态满足 z(gh)=z(g)+g·z(h)。证明同时处理周期指数和有限剩余类上的方程，包括模加法、边界和限制。
2. **不变的是类。** 记 K=ker N^(r−1)，L=ker T^(s−1)。生成元取值 u,v 能给出整体交叉同态，当且仅当 u∈K、v∈L 且 Tu=Nv。局部类 [u] 不变只要求 Tu∈NM，不要求 Tu=0。`FixedCocycle` 要求每个 Q 元素作用后的代表与原代表只差一个边界；`mkCoker_eq_iff_res` 将两个代表的等价关系同实际限制像对上。
3. **余核不是预设的矩阵公式。** `Coker` 从不变类的交叉同态代表出发，模掉整体限制和边界。`restriction_cokernel_iso` 证明取 Tu 诱导到 (TK∩NM)/(TK∩NL) 的双射，两个方向都保加法和标量作用。`finite_target` 在有限代表上直接给出满射及其纤维。若 T=0 而 N 非零，NL=NM 不在 TK 中，分母不能直接写成 NL。
4. **损失从哪来？** U 满射到 NM/NL，核是 T^(s−1)(ker N)。余核嵌入 NM/NL，剩下的商是 NM/(NL+(TK∩NM))。见 `fromTop_kernel`、`loss_exact`、`loss_linear` 和 `no_loss_criterion`。这里验证的是取维数之前的结构及两个损失同时消失的条件；数值式 `eq:loss` 的一般秩与零度计算不在 Lean 范围内。
5. **固定 T。** `CokerSize` 指存在从上述余核到 k 的 d 元组空间的保加法、保标量双射。`fixed_action_range` 对同一空间、同一标量作用、同一 r,s,T 上所有允许的 N 给出第一行的充要条件。从坐标单位向量的原像得到独立族，经独立链和无除法消元得到上界。反向取 N=B∘T^(s−1)，通常 B 选取前 d 个坐标；两个对合时把第二组 d 个坐标移到第一组，使 B²=0。
6. **两个作用都可变。** `varying_action_ambient_floor` 只需要环境空间线性嵌入 kⁿ。一般情形使用 d 条长度为 s 的独立链，两个对合时每一维缺陷需要四个独立向量。`varying_action_range` 在给定环境坐标同构后，构造相应的移位算子 T，再用固定作用的构造达到第二行中的每个 d。

## 检查边界 · Scope

The statements use explicit operations and preservation laws rather than Mathlib interfaces. The dimension bounds use `Bound.Scalar` (commutative integral-domain laws) and zero acting by zero. For the fixed operator, `Chart` supplies linear coordinates defined on all of M with a linear inverse on U, whose image is U. For varying operators the construction uses an ambient coordinate isomorphism; it does not assume a basis of the obstruction space. The two range statements characterize precisely which coordinate sizes can occur. They do not assert freeness of arbitrary cokernels over rings.

在论文的域上，选基、把 U 的坐标延拓到整个空间、任一有限维余核有坐标表示以及与通常维数的对应仍用常规线性代数，没有在此形式化。未验证 Jordan 分类、与一般导出函子定义的比较或论文后续的刚性结论。This is a coordinate formulation of the main range theorem, not a formalization of the entire paper. AI-generated and independently AI-checked, not human peer-reviewed.

## 独立有限复算 · Finite controls

[程序](check.py) 沿群的生成路径生成候选函数，逐对检查交叉方程，实际取陪集并计算不变类与限制像，再与 `eq:pair`、`eq:quot` 和 `eq:loss` 对照。没有用目标商公式来生成上同调群。

- 二元域，r=s=2，维数 1、2、3：遍历 1、10、148 对允许算子，无正缺陷。
- 三维，(r,s)=(4,2) 与 (2,4)：各 232 对，分别 21 对和 0 对具有正缺陷。
- 首段四维例子固定 T：28 个 N 中 3 个有正缺陷。另验二维缺陷、分母与余核同时非零，以及三元域 (3,3)、(9,3) 的例子。这些有限复算不代替一般证明。

## 复验 · Reproduction

Linux x86-64，CPython 3.12.16 标准库；将 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 放在 PATH 首位，需 lean、leanchecker、leanexport、nanoda_bin。仅导入 Std，无需 Mathlib。使用本目录中已审查的整套文件：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > run.txt && diff -u crossed-expected.txt run.txt
python3 -I -B -O check.py > opt.txt && diff -u crossed-expected.txt opt.txt
```

[版本](lean-toolchain) · [清单](manifest.json) · [验证器](verify.py) · [Lean 输出](expected.txt) · [有限复算输出](crossed-expected.txt) · [校验值](SHA256SUMS)

The runner checks the Lean hash, strict compilation, axiom lists, module replay, exports, kernel replay and Nanoda. Only propext, Classical.choice and Quot.sound are permitted. It is not a sandbox. The source archive was checked separately: main.tex SHA256 `5feb5c3e40740172e83b34bf24249a25942434c83ce89e3211b0afe0d2f908ba`. The offline runner does not download the manuscript.

原版 Chains.lean 的 15,300 字节原样保留为前缀，开头注释的范围只针对旧模块。原有 26 项，新增 445 项，共 471 项核查目标，含定义，不是独立定理的数量。负对照分别运行，两者均应退出 1：

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: raw denominator NL not contained in TK (T=0, N nonzero square-zero, r=s=2)
```

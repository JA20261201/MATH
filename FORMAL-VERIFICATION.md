# 形式化验证的范围

[返回首页](README.md) · [下载拉丁方、等精度异或与圆锥曲线证明包](MATH-Lean-proofs.zip)

前三节使用 Lean **4.37.1**；Mathlib **v4.37.1**，提交
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。验证的是下列明确陈述，
不等于同行评审、首创审查，也不覆盖仓库里另外两篇异或张量手稿。

## Latin square

[拉丁方张量的秩稳定性](Latin-Square-Tensor-Rank.md)

- `LatinTheorem.finite_tensor_bound_unscaled` 对应拉丁方论文定理 1：给定二进制网格、模误差和 Frobenius 误差，验证复 CP 秩的定量下界。
- `LatinMatrix.finite_rank_bound` 对应引理 2 的单个矩阵下界。
- `LatinSharp.group_power_limits`、`LatinSharp.grouped_power_entries` 对应推论 3：在文中极限条件下，有限阿贝尔群的群表张量幂达到该首项下界。

## XOR

[等精度异或张量论文](XOR-Tensor-Rank-at-Equal-Precision.md)

- `XorMain.theorem_one_construction`：对应 *XOR Tensor Rank at Equal Precision* v1.1 定理 1 的构造部分，至少两位，$q\ge 7$，秩至多精确秩的四分之三。
- `XorRealInterval.original_lower`：对应同一定理的一般下界，使用实数误差容差，不要求近似张量对称。
- `XorRealInterval.original_endpoint`、`XorRealInterval.eta_original_bound`：对应两位、$q\ge 8$ 时的精确最小秩区间及构造的误差上界。

## Conics

[圆锥曲线论文 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf)

- `ConicsClassification.theorem_one`、`ConicsClassification.theorem_one_all_four_ranks`：对应 v1.1 定理 1，在较低的充分精度门槛下，按整数平方和判据分别得到 3 或 4。包括有理、实数、复数 CP 秩和复边界秩；没有对整数修正大小加上额外的下界假设。
- `ConicsSharpObstruction.zero_pair_sharp`：对应证明中的强形式障碍。下界在复边界秩下成立，不靠假设有理分解。
- `ConicsTheoremTwo.theorem_two`：对应 v1.1 定理 2。光滑性用 Pfaffian 二次型的极化形式非退化来表达。构造适用于某个正整数的所有固定正倍数；下界对每个固定正整数倍成立。精度从各自的充分阈值起算。
- `ConicsPrecision.matched_corollary_five` 和 `ConicsPrecision.unequal_corollary_five`：对应推论 5 的两条下界，在光滑且圆锥曲线无有理点的原设定下成立。Lean 使用等价的缩放误差 `C = P E` 表述；没有宣称存在匹配的上界。

第 9 节关于固定误差倍数的稳健性说明、个别参数的二进制整除特例，以及第 10 节示例，仍按正文的数学证明或直接计算核对，不计作独立的 Lean 定理。

## OLS3

[新版论文](OLS3-Exact-Rank.md)的六项构造和部分下界步骤已通过 Lean 4.37.0；见[证书与复验说明](OLS3-Verification.zip)。检查包括任意正整数尺度（含所有二进制精度）的复数六项外积分解、81 格的整数网格恒等式、误差平方和 9、六阶 Pfaffian 与行列式恒等式，以及 48 个终筛输入的有限模运算证明。终筛输入可从完整复算生成，逐字节重建。上游枚举覆盖性、张量秩与切片条件之间的数学归约，以及完整精确秩定理尚未端到端形式化。

[原始复算包](OLS3-Reproduction.zip)已重跑全部阶段，并用独立程序复核末端。$q\ge3$ 的最终候选为零；$q=2$ 有四个未排除残差轨道，$q=1,2$ 的精确秩尚未确定。几何与整数论证没有被脚本输出替代。

## S₃

独立证书 [S3SixTerm.lean](S3SixTerm.lean) 用 Lean **4.37.0**（无需 Mathlib）核验：

- `sixTermCoefficientIdentity`：在 $\mathbb{Z}[W]/(W^2+W+1)$ 中，六项构造按 $Q$ 的三个次数逐项系数相等。
- `residualHasEighteenUnits`：缩放后的小误差恰有 18 个单位条目。

运行 `lean S3SixTerm.lean`。未使用 `sorry` 或 `native_decide`。复数 CP 秩解释、精确下界及 [16 位充分门槛](S3-Precision-Threshold-16.md) 不属于这个 Lean 证书；下界可用独立的整数和模运算脚本复算。

## 原三篇从源码复验

本节适用于拉丁方、等精度异或与圆锥曲线。

把证明包解压，分别准备指定版 Lean 和 Mathlib。让 `lean --version` 与
`lake env lean --version` 都显示 4.37.1；在 Mathlib 目录执行 `lake exe cache get`。
若缓存没有以下模块，执行：

```sh
lake build Mathlib.LinearAlgebra.Matrix.DualNumber Mathlib.LinearAlgebra.BilinearForm.TensorProduct Mathlib.Analysis.Matrix.Normed
```

然后在证明包解压目录执行：

```sh
python3 replay-source.py --mathlib /path/to/mathlib --src sources --out replay --jobs 2 \
  --entry LatinTensorTheorem LatinSharpness XorMain XorRealInterval \
  ConicsTheoremOne ConicsRankMeaning ConicsTheoremTwoFinal ConicsPrecisionSmooth
```

脚本从源码依照导入顺序构建，并保留逐模块日志。请用一个新的 `--out` 目录做干净复验。


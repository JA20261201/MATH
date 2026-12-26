# Verification status / 核验状态

**结果：** 同一套完整数学结论，已经从 Lean/Mathlib 4.19.0 迁到 4.37.1。此包
不声称发明新定理；迁移验收期间未投稿、未改许可，也未改动原版证明。

**读者从哪里看：** 打开 `current/Challenge.lean`，不必先读证明。它只导入 Mathlib：
把“张量”写成复值数组，把“r 项”写成 r 个逐坐标函数乘积之和，再把真正的最小
可行项数写成 `IsLeast`。这同时要求找到可行分解、证明所有分解都不能更短，
而不是只检查某个数值不等式。四个结论的证明入口在单独的 `current/Solution.lean`。

**本轮实测：**
- 基准仓库 commit `afd780120b072f83116dd69bbaf90d02aa3282bb`；老版本 32 个
  文件全部通过原 SHA256 清单；示例重新计算和原日志逐字一致。没有重新声称
  在本机运行了 4.19 的 Lean；4.19 的凭证保留原样。
- Lean `4.37.1`，commit `6be762c4573d467cf3159beda61a8e74cc269a36`；
  Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，八个依赖固定至 manifest。
- 在空项目编译输出目录（保留固定的 Mathlib 依赖缓存），以 warnings-as-errors 从源码重建全部 **21 个原模块 +
  1 个独立题面 + 1 个解答**；完整记录（本版新增 PartialTwo 及对应 proof） `evidence/clean437.log`。独立题面先编译，
  不导入本仓库证明；四个解答按原始含义检查“达到＋最小性”，公理集均为
  `propext, Classical.choice, Quot.sound`。独立 `leanchecker -v Solution` 通过。
- 附加负控 `examples/ExactnessCheck.lean` 证明：把预计最小值夸大 1 与实际
  的可达见证矛盾。这是接口的语义自测，不是对锐利门槛或新猜想的证明。
- 修改过 15 个原证明文件，其余 6 个按字节不变；所有原始文件和旧日志仍保留于父级补充目录，许可保持不变。`migration.patch.gz` 完整列出 15 个差异。
- 主要迁移点：矩阵秩与复数的导入路径、有限集差集基数定理、强归纳、矩阵与
  向量的数乘、二项式恒等式的新名称、少数证明步骤的显式化。没有以公理或
  未完成证明代替失败步骤。

**结论范围不变：** 不是所有近似张量都有相同秩；求的是所有可行近似里能达到
的最小值。严格能量 4 的边界、更一般的整除条件、独创性与同行评审均未获证明。

**逐模块附加核验：** 同一版源码产生的 23 个模块各自再经 `leanchecker -v 模块名`
独立重放，23/23 全部成功（`evidence/kernel23.log`）。这里“独立重放”指
Lean 自带内核检查器以各模块的导入环境重放本模块新增声明，不代表由另一种
证明器独立验证 Mathlib 本身或整篇自然语言论文。

## Matched-precision and intermediate-congruence extension

The current replay additionally covers the two composite actual CP witnesses, the full-array simultaneous flattening loss for general j, finite orbit energy and convolution support rank, and intermediate-precision matrix/marker/short-center lemmas. See [semantic review](evidence/matched-precision-semantic-audit.md) for precise limits. Unlike the frozen 23-module publication artifact, this is an extension of the live research repository.

Fresh full replay: 59 current modules, 153 expected named axiom reports, all current modules kernel-replayed, pinned Mathlib examples passed. [Replay log](evidence/matched-precision-replay.log).

## Exact intermediate precision and actual matched overlap

The current extension includes genuine end-to-end CP results: joint averaging and conditioned-cut exact spectrum, including absence of off-code error at equality under the stronger binomial criterion; and the all-integer d≥2 matched canonical OA9 rank-eight witness with energy two. See [independent scope review](evidence/intermediate-overlap-semantic-audit.md). The large-array packing, written binomial range, folded-block bounds, and dense resolvent results are not asserted as Lean-formalized.

Fresh complete replay: 66 current modules, 171 expected named axiom reports, every current module kernel-replayed, pinned Mathlib examples passed. [Exact replay](evidence/intermediate-overlap-replay.log).


## Exact matched Fourier CP witnesses

The new [FourierMatchedWitness.lean](current/FourierMatchedWitness.lean) was compiled with warnings as errors and individually kernel-replayed on the pinned toolchain. Four named axiom reports use only the standard axioms ([targeted receipt](evidence/fourier-matched-witness-replay.log)). It proves actual canonical ternary OA9 complex CP≤8 and CP≤7 at matched integer Q=d≥2, with exact integer residual energies 1 and 2, including the actual grid identity. The generic optimality lower bound, arbitrary full-OA relabeling, additive packing and complex border statements are separate written proofs, not asserted here as Lean-covered. The complete new live-tree CI replay is pending; the frozen original publication snapshot is unchanged.


## End-to-end canonical matched minimum energies

The [general energy-count lower bound](current/GeneralEnergyLower.lean) and [exact matched energy interface](current/MatchedEnergyExact.lean) now compile with warnings-as-errors and independently replay in the Lean kernel. The lower bound is actual CP length r plus integer residual energy E ≥ code cardinality for any projection-injective support with a balanced cut, positive d and integer Q≥2. The two `IsLeast` statements combine this lower bound and the actual Fourier witnesses for canonical OA9 at integer Q=d≥2, proving exact ordinary complex CP energy minima 1 and 2. Five named reports use standard axioms only. The [targeted replay receipt](evidence/matched-energy-exact-replay.log) does not claim a full live-tree replay, arbitrary OA normalization, packed-array or border-rank formalization. Original frozen certXiv source is unchanged.


## Fixed intermediate precision: actual exact rank-seven witness

The [fixed rational eight-term witness](current/IntermediateFixedWitness.lean) establishes the grid identity at d=16 and Q=32, residual energy 236<256, and complex CP≤8. The [fixed complex Fourier witness](current/IntermediateFixedFourierWitness.lean) supplies seven terms and a rank-seven triangular minor for the same tensor, proving actual ordinary complex CP rank exactly 7. Both compiled warnings-as-errors and independently replayed in the Lean kernel. The [targeted replay receipt](evidence/intermediate-fixed-replay.log) lists six named reports, all standard axioms. The general intermediate family and global energy optimum remain written/open as appropriate; no full live-tree replay claim in this receipt.

## Canonical third rank loss: terminal ordinary CP lower bound (27 December 2026)

The canonical grid model now proves the energy lower bound 4 in Lean end to end for ordinary complex CP rank at most six. The earlier written inequality is unchanged; this is a new formalization, not a new numeric optimum or priority claim. [Terminal proof](current/CanonicalThirdObstruction.lean) and [matched/valuation statements](current/CanonicalMatchedThird.lean) use the genuinely derived finite certificate including original rank saturation, global inverse congruence, exact rational fiber graph, dimension descent, encoded coordinates and p-adic contradiction. Strict compilation and targeted kernel replay passed, with standard-only axioms; the [receipt](../new-evidence/oa-third-loss-assembly-replay.log) includes source hashes. The complete live-head CI is separately pending. [Both OLS3 conventions and explicit symbol-relabeling transfer](current/CanonicalRelabelThird.lean) are also kernel-verified. Arbitrary-array classification and border rank remain written mathematics.

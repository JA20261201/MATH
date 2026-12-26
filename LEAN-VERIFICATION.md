# Unified Lean verification / 统一 Lean 复验

**Canonical toolchain:** Lean 4.37.1 (`leanprover/lean4:v4.37.1`), Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (v4.37.1). The checked-in lock is [lean-toolchain](lean-toolchain). All current replay routes target that exact pair. Use fresh proof output directories; do not reuse old project `.olean` files. A historical receipt is evidence for its original snapshot and is not automatically evidence of a new replay.

**Last verified baseline:** [Verify run 51963200428](https://github.com/JA20261201/MATH/actions/runs/51963200428) passed all five jobs on commit `9290e028f6ceec1101b59e74e5dd293e9fc384fa`. This is a baseline, not evidence of any newer source revision.

**Acceptance:** all five jobs passed in [Verify run 51915590894](https://github.com/JA20261201/MATH/actions/runs/51915590894) on proof-source commit `a99ba80cf8d9c29bfb47ee8760207f90eb455112` (2026-12-26). The CH job finished at 08:36 UTC. The documentation-only receipt update does not change those proof sources or their replay scripts.

**New targeted proof replay:** [OA third-loss inverse-block and safe-projection bridges](supplements/oa-cut-rigidity/new-evidence/oa-third-loss-bridges-replay.log) independently compiled and kernel-replayed at the same exact pins, with the nine named axiom reports limited to standard axioms. They are added to the root manifest; the current full-repository CI must still pass on the new head. See the [claim ledger](RESEARCH-ROADMAP.md) for the unproved mathematical interfaces.

**New targeted replay (27 December):** the [fiber algebra](lean/OA9ThirdLossFiber.lean) and [signed-support/vertex-cover bridge](supplements/oa-cut-rigidity/lean437/current/SignedCover.lean) compiled strictly and passed targeted kernel replays, with named standard-axiom reports. See [receipt](supplements/oa-cut-rigidity/new-evidence/oa-third-loss-fiber-replay.log). The canonical ordered-support adapter, second-order inverse congruence and [uniform six-product matched upper witness](supplements/oa-cut-rigidity/lean437/current/FourierThirdWitness.lean) also passed separate strict compilation and kernel replay. They do not establish the full original theorem; newer full CI still pending.

## Coverage and reproducibility

| Proof family | Current replay route | Status and scope |
|---|---|---|
| Root / graph theory / rank-saving / local Yeo lemmas / OLS3 / S3 | [verify_lean.py](verify_lean.py) | 177 modules and 663 named axiom reports passed the pinned toolchain in [Verify run 51915590894](https://github.com/JA20261201/MATH/actions/runs/51915590894), including the new finite ternary certificate. |
| OA cut rigidity, including all 21 prior 4.19.0 module names | [replay437.sh](supplements/oa-cut-rigidity/lean437/replay437.sh) | 71 current modules, 186 axiom reports in the same successful run. Older scripts and logs are historical; current exact-minimum statements, spectral extensions and limitations are described in the [guide](supplements/oa-cut-rigidity/lean437/README.md). |
| Frozen OA publication | [standalone package](publications/oa-rigidity-v1/README.md) | 23 modules, already 4.37.1; original published hashes and certXiv TCB-0 receipt retained. All 22 non-Solution source files match the active versions exactly; active Solution only adds imports. |
| OLS3 historical supplement | [current root sources and guide](lean/README.md) | All five Lean files in the original 4.37.0 ZIP exactly match current loose sources verified with 4.37.1. The original ZIP remains immutable. |
| Latin-square, XOR and Conics paper proof archive | [replay_paper_archive.py](replay_paper_archive.py) | 108 proof sources plus 1 flagship report module in the original 4.37.1 ZIP. New common CI route checks all 109, not just the headline statements; fresh local and [independent CI replay](https://github.com/JA20261201/MATH/actions/runs/51908884648) both passed all 109. Three archived ConicsCoefficient finite-census lemmas use native computation; the 14 flagship axiom reports are separately required to depend only on standard axioms. |
| Yeo base and higher-precision supplement | [replay437.py](supplements/yeo-rank-drops/replay437.py) | Migrated runner targeting 4.37.1: 25 base and 12 addendum modules (including BernoulliKL), 1 prerequisite audit, plus the pinned original ATG dependency closure. Twelve source files have digest-bound proof-body-only [compatibility edits](supplements/yeo-rank-drops/yeo437-upstream-edits.json). All 68 modules were rebuilt and kernel-replayed from fresh sources, with 111 named axiom reports, in both a [local receipt](supplements/yeo-rank-drops/evidence/YEO-437-SERIAL-CLEAN.log) and the [hosted CI run 51910828392](https://github.com/JA20261201/MATH/actions/runs/51910828392). The exact DOI ZIP is now [mirrored with its original licenses](supplements/yeo-rank-drops/upstream/README.md) to avoid download outages. Kernel replays use a single thread without changing what is checked. Legacy 4.34.1 receipts and upstream archive preserved. |
| CH finite-order external-density bridge | [check.sh](supplements/ch96a/check.sh) | Migrated runner rebuilds the upstream proof closure from its immutable Git revision and checks the local bridge on 4.37.1 in isolation. **Fresh replay passed**: 118 external and 4 local modules, 14 local axiom checks, including all five terminal `Finite` statements with only standard axioms. The original 60-minute jobs timed out on large finite certificates; the 180-minute job completed in about 67 minutes without weakening the checks. [CH job receipt](https://github.com/JA20261201/MATH/actions/runs/51915590894/job/160510642457) and [retained log excerpt](supplements/ch96a/evidence/CH-437-CI-REPLAY.log). Legacy 4.36.0 receipts preserved. |

The latest CI status is available on [PR #1](https://github.com/JA20261201/MATH/pull/1). A blueprinted or configured runner is not a successful replay. Written proofs, numerical witnesses, or computer-assisted certificates listed outside the Lean theorem claims remain such; using a common compiler is not the same as formalizing every research conclusion.

## Local use

Prepare the exact Mathlib checkout and use its pinned Lean binary. The root scripts and CI reject divergent version/commit combinations. Run from the repository's Mathlib checkout as described by [verification guide](FORMAL-VERIFICATION.md), or use the package-specific commands above. The root inventory check `python3 -I check_lean_versions.py` verifies the version locks, frozen source hashes, legacy OA names and OLS3 file equivalence. It is not a proof checker.

## 中文说明

统一当前验收环境为 Lean 4.37.1 / Mathlib v4.37.1 的精确提交。根目录统一验证、OA 现行包、冻结论文与 OLS3 当前证明已经在这一环境通过。历史版本保留原样，不重写既有公开证据。

新增三条隔离重验路线：三篇早期论文的完整源码归档（109 个文件）、Yeo 的原模型及高精度证明（含遗漏的 BernoulliKL），以及依赖外部密度定理的 CH 有限阶证明。三条路线全部通过同一版本下的源码重建和相应验收：早期论文 109 个模块、Yeo 68 个模块与 111 项公理报告、CH 118 个外部模块及 4 个本地模块与 14 项公理报告。根目录 177 个模块及 663 项公理报告、OA 71 个模块及 186 项公理报告也在同一次 CI 通过。各路线可能包含重叠模块，不能相加当成独立数学成果数。原有限枚举中的三项原生计算公理单独披露，不能与仅标准公理的主定理混为一谈。

已有书面数学证明及计算辅助结论仍按原范围标记，不冒称端到端 Lean 形式化。版本统一并不抹去未解决的数学问题，也不等于同行评审。

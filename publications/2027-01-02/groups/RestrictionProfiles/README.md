# 从限制映射恢复 Klein 四元群的模 · Recovering Klein modules

[论文 PDF / Paper](RestrictionProfiles.pdf) · [TeX](RestrictionProfiles.tex) · [证明清单 / Proof manifest](manifest.json) · [SHA-256](SHA256SUMS)

**问题。** 两个表示在每个普通方向上看起来相同，能否区分？在特征 2 上，把一个方向换成带重数的点就能获得新信息。例如同一有理点处，长度分别为 (2,4) 和 (3,3) 的两组正则块，在所有单个约化点、所有正次数上的余核维数都相同。取该点的三重截断后，结果分别为 5 和 6。

**结论。** 已知模维数上界 n ≥ 1 时，只用上同调次数 2n，按定理 1.1 在截断环上取限制映射的余核维数，可恢复全部非投射不可分解块及其重数。若再知道实际维数，还能确定自由块数。这里用的是代数映射，始终只取原域上的全局类，不把它们的像扩张成截断环上的子模。无限域上，这个检验族一般不是有限集。

**固定任意正次数 m。** 允许同一全局类同时限制到两个点，其中一个是有理点，就能恢复所有正则块、全部左奇异块以及长度不超过 m 的右奇异块。更长的右奇异块只能恢复总个数。三个真正的二阶子群给出的信息更少；第 5 节分别计算单个及联合提升的障碍。

**Scope.** In characteristic two the cokernel dimensions of shifted restrictions in degree 2n detect stable isomorphism for modules of dimension at most n. They use a k-linear source, full local targets and homology after reduction. In arbitrary positive degree, joint tests determine exactly the data in Theorem 4.1. These are not ordinary subgroup restrictions. Section 5 separately treats the three actual subgroups, with invariant targets. The module classification and global pencil are classical; no priority claim is made.

## 复验 · Replay

环境 / Tested: Linux x86-64, CPython 3.12.16 (standard library only), official Lean 4.37.1 release with `lean`, `leanchecker`, `leanexport` and `nanoda_bin` on PATH. No Mathlib or network needed after installation. Run here:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check_jets.py
python3 -I -B check_profile.py
```

All four commands must exit 0. Expected program outputs: [Lean](expected.txt), [jets](jets-expected.txt), [subgroups](profile-expected.txt). Both finite checks also give identical output with Python's `-O` flag.

- [Zigzag.lean](Zigzag.lean) · 17 项，Lemma 5.1：端点递推，任意长度的右奇异块和幂零正则块的提升条件。Endpoint recursion and exact coordinate tests, not the comparison of resolutions.
- [Inversion.lean](Inversion.lean) · 24 项，Lemma 3.1：给定分块公式后，用二阶差分恢复三类块的重数。The pointwise inversion identities use neighboring values; the auxiliary uniqueness statements use a uniform, slightly larger observation range.
- [Padding.lean](Padding.lean) · 22 项，Theorem 4.1：给定联合分块公式后，用等长度的辅助点消去、差分和截断恢复可见数据。Equal-length cancellation, multiplicities and the indistinguishable tail, assuming the numerical block contributions.
- [check_jets.py](check_jets.py) · 用全局多项式核及局部矩阵复算。11,560 finite defect checks over F₂, four mixed reconstructions at degree 2n, 120 single-support and 162 mixed-support comparisons for the counterexample in Section 4.
- [check_profile.py](check_profile.py) · 用归一化 bar 复形检验三个实际子群。36 modules, 2,160 ordered zigzag checks in degrees 1–10; 180 joint rank gaps and 1,080 axis comparisons with normalized cochains in degrees 1–5.

### 负对照 · Negative controls

Each command below must exit **1**, not 0, with the respective diagnostic on stderr. Run individually:

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check_jets.py --negative-fixture
python3 -I -B check_profile.py --negative-fixture
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
EXPECTED REJECTION: reduced-point prediction fails on a double jet
EXPECTED REJECTION: R_2 in degree 3 needs the previous-size term
```

[verify.py](verify.py) checks the pinned declarations, strict compilation, allowed axioms (propext, Classical.choice, Quot.sound), leanchecker, export and kernel replay including Nanoda. Use the supplied files, not an untrusted replacement manifest. The [toolchain pin](lean-toolchain) and manifest bind the proofs to the indicated TeX revision; the package checksum list also covers the PDF and programs.

**边界 / Limits.** 论文由 AI 推导撰写并经独立 AI 复核，未经人类同行评议。Lean 只验证列明的数学步骤，未形式化分解定理、上同调比较、分块公式的推导或全文。有限复算不是一般证明。AI-generated manuscript, independently AI-checked, not human peer-reviewed. Neither the 63 Lean declarations nor the finite tests certify the entire paper or its novelty.

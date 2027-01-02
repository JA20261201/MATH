# 正次数看不见的扩张 · Invisible extensions

[论文 / Paper](InvisibleExtensions.pdf) · [TeX](InvisibleExtensions.tex) · [Lean 目标 / Manifest](manifest.json) · [校验清单 / Checksums](SHA256SUMS) · [前篇：三角形模族 / Triangle family](https://github.com/JA20261201/MATH/tree/653c006f6355c6335a058ebab08c7102d33e9cc5/publications/2027-01-02/groups/TriangleMonodromy)

**问题。** 在前篇的三角形模族中，让几个局部检验共用一套截断环系数，就能找回 Jordan 块的长度。这个办法能否识别更一般的模？

**结论。** 不能。固定特征 2 和秩至少为 3 的初等阿贝尔 2 群，可以找到整族彼此不同的不可分解模。所有正次数的限制映射，连同系数环变化和同一套全局坐标，都可以同时对应。即便允许共享系数，也分不出它们。在相邻的两个负次数之间，保留一次上同调作用的标签，乘法就能恢复参数。

**Scope.** Theorem 1.1 concerns the specified extensions with fixed s and a and the positive restriction diagrams of Section 1. The negative-degree invariant is a labelled action tensor, not just the dimensions of two Tate groups. For s = 3, a = 1, ranks for labelled pairs suffice. The construction of the scalar extensions from negative Tate classes and their field-point splitting have explicit precedents. The comparison is not a loss of information by the full derived category.

## 复验 · Replay

Tested with CPython 3.12.16 (standard library only) and official Lean 4.37.1 on Linux x86-64. Put the release's `lean`, `leanchecker`, `leanexport` and `nanoda_bin` on PATH. No Mathlib, downloads or network access are required after setup. In this directory:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check_extensions.py
```

All commands must exit 0. Compare the [Lean output](expected.txt) and [finite output](extensions-expected.txt). The finite replay also produced identical output with Python's `-O` flag.

- [Shear.lean](Shear.lean) · 32 项声明，对应 Lemma 3.1 的 s = 3 标量坐标情形。给定单项式递推、交换性和坐标生成单位理想，证明一个变换可同时消去额外项，并保持共享系数下的线性关系。The certificate works with word presentations and explicit ring laws, not a construction of the cohomology groups.
- [Rigidity.lean](Rigidity.lean) · 12 项声明，对应 §5 中 s = 3、a = 1 的收缩论证。由带标记的乘法比较和给定收缩律推出超平面相同，继而得到比例关系。The symmetric-square model, contractions, parametrizations and independent pairs are inputs. This is not the full descent of Lemma 4.1.
- [check_extensions.py](check_extensions.py) · 在三生成元、二元域情形直接构造 8 个扩张，包含分裂情形。每个模在 1 至 3 次上检验 231 个映射，共 5,544 个限制矩阵；另核查 72 组联合张成空间秩和 168 组负次数配对秩。The 231 tests comprise 112 field maps, 112 selected dual-number maps and seven third-order maps. The cap ranks distinguish the split case and seven labelled hyperplanes. The program does not exhaust all test algebras.

### 负对照 · Negative controls

Run separately. Each must exit **1** with the corresponding diagnostic on stderr:

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check_extensions.py --negative-fixture
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
EXPECTED REJECTION: matching positive tests do not force equal cap ranks
```

The [verifier](verify.py) checks pinned Lean sources, strict compilation, permitted axioms (propext, Classical.choice, Quot.sound), leanchecker, export and kernel replay including Nanoda. The [toolchain](lean-toolchain), manifest and checksums identify the version. Use the supplied files, not an untrusted replacement manifest.

**边界 / Limits.** 由 AI 推导和撰写，经独立 AI 复核，未经过人类同行评议。44 项 Lean 声明与有限复算不能替代全文证明。上同调识别、由深度得到分裂、不可分解性和一般参数恢复未完整形式化。AI-generated and independently AI-checked, not human peer-reviewed. Partial proof certificates and finite calculations do not certify the entire theorem or its novelty.

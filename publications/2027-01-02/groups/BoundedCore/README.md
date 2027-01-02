# 指定 Jordan 型的有界核心 · A bounded core for restriction defects

[研究稿 PDF](BoundedCore.pdf) · [TeX](BoundedCore.tex) · [验证清单 / Manifest](manifest.json) · [文件校验 / SHA256SUMS](SHA256SUMS)

**主要推导、撰写与复核由 AI 完成，未经人类同行评议。** AI-generated research draft, independently AI-checked, not human peer-reviewed. No claim of priority.

## 问题与结果 · Scope

给定两个循环 p 群的直积，在特征 p 上指定全部正次数的限制余核及杯积作用。此前问第二个作用最少有几个满长块。这次还指定**第一作用在第二个范数算子像空间上的 Jordan 型**。不指定两个算子在整个系数模上的类型。

- **定理 1.1、3.1。** 第一群阶 r 至少为 3 时，只需区分长度 1、长度 r−1、中间长度这三类块的数量。长度 r 不影响答案。先选出控制每条串的路径，再补足零级关系中的缺失见证，保留全部次数和乘积。只保留原路径可能产生假类，文中给出两种反例。
- **命题 4.1。** 任意大的输入都能先把三个计数分别截到 4λ，λ 按文中第一节的目标串长计。给出四条嵌入不等式和极小三元组。界的线性量级必要，不主张系数 4 最优。有限域上可有限枚举，不主张高效。
- **定理 5.1、6.2。** 第一群阶为 2 时另给精确门槛。第一群阶至少为 3 时，对固定目标串表，存在统一扩域次数，使有限域上的可实现类型与代数闭包上一致。标记模型在充分大素数处用同一个有限伽罗瓦扩张中的 Frobenius 作用判断全部类型。没有断言实际发生域依赖。

For a prescribed positive graded restriction cokernel, we ask which Jordan types of N on the image of the second norm can occur. For r ≥ 3 a diagram of total dimension at most 4λ suffices; the spectrum is a union of explicitly tested upward regions. This includes ranks above their minimum. The theorem does not bound the size of the original coefficient module. The arithmetic transfer uses classical results and does not require or exhibit nontrivial variation with the field.

**Inputs:** [Block costs](https://github.com/JA20261201/MATH/tree/6ebd9c541ea55ca1764e64d4a61edbf41b5f6cae/publications/2027-01-02/groups/BlockCost) · [Graded classification](https://github.com/JA20261201/MATH/tree/bd87c9743e357d322fa64f70211e491e652de60f/publications/2027-01-02/groups/DefectModules) · [Marked model](https://github.com/JA20261201/MATH/tree/a1717bf162f3360fa4599a4d488d8fe9f5ee4b22/publications/2027-01-02/groups/MixedCost) · [Alternating model](https://github.com/JA20261201/MATH/tree/26e3c0affd17d380be4533c41e3a35c4c2398a52/publications/2027-01-02/groups/BinaryCost)

## 局部形式化 · Partial Lean proofs

67 项检查目标含定义，不是 67 个独立定理。These checks do not formalize the entire manuscript. The manifest pins every module to this TeX revision.

- [Core.lean](Core.lean), 28 targets: from the stage-zero and generation hypotheses and retained deaths, derives quotient bijections at every stage and compatibility with the shifted actions. Supplied inputs include the spanning properties of the ambient decomposition.
- [Repair.lean](Repair.lean), 19 targets: finite-span transport, stability and both stage-zero repairs given initial stable subspaces, algebraic laws and chosen witnesses for generators. The existence of bases and the dimension budget are on paper.
- [Cone.lean](Cone.lean), 20 targets: constructive allocation of distinct source and target slots, the minimal triples, total bound and clipping for bounded signature families. The reduction to split coordinates, cohomology comparison and arithmetic transfer are not formalized.

## 有限复算 · Finite controls

- [core.py](core.py) → [core-expected.txt](core-expected.txt): 1,000 seeded binary diagrams of each kind, two chain tests and both stage-zero challenges. Tests inclusion through stabilization, compatibility with u and α, and the size bound.
- [embed.py](embed.py) → [embed-expected.txt](embed-expected.txt): 1,000 comparisons with direct binary embeddings, 105 signatures, 294 minimal triples, 72,529 clipping comparisons.
- [fixed.py](fixed.py) → [fixed-expected.txt](fixed-expected.txt): eight coefficient examples with a length-r block in the norm image and a nonzero defect, after changes of basis. Compares compressed restriction kernels and multiplication graphs with the tensor calculation through degree 6 in characteristics 2, 3 and 5. Reuses linear algebra and constructions from the earlier controls.

These finite programs are neither universal solvers nor a proof of the field-transfer statements.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Use a trusted copy; run in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B core.py
python3 -I -B embed.py
python3 -I -B fixed.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to Python for the three finite controls must give identical outputs. Hashes check integrity only.

四项负控分别检出错误定理、省略修补、错误嵌入及“存在满长块就没有缺陷”的错误推断。Run separately; **each should exit 1** with its corresponding message below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B core.py --negative-control
python3 -I -B embed.py --negative-control
python3 -I -B fixed.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: injectivity parity=1 stage=0
FAIL: negative control: rank-one pi cannot embed in a zero-map pair
FAIL: false claim: full first-action block forces zero defect
```

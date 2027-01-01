# 混合标量表中，哪些分量不可替代？

[英文手稿 · 5 页](OneGate.pdf) · [TeX](OneGate.tex) · [前稿：分离判据](https://github.com/JA20261201/MATH/tree/f4cfa578e71f9f1a2bebe8512518fdcdfd2f46df/publications/2027-01-02/tensors/ScalarJetSeparation)

固定一个标签，把它的各个命中位置上的标量行按分量做张量积。目标是用这些积线性表示该标签的坐标张量。**去掉一个分量，目标就不再能被表示，这个分量就是不可替代的。** 整个检验可以用线性代数完成。

## 什么时候能据此判定可实现性？

对任意域、正整数 a、b、m，考察 m 个分裂局部代数直积的有序 (b+1)a 输入乘法。每个根基 J 满足 J 的 ab+1 次幂为零，J/J² 维数至多 b。

1. 一个位置的所有标量行能线性表示某个标签坐标，就算命中该标签。假定每个标签恰好命中 a 次。
2. 每个位置的标量行可以混合多个标签，但它们张成的空间须由坐标轴张成。容量定理另给出只针对所考察标签组的局部版本。
3. 如果目标张量不在全部分量的张成空间里，一定不可实现。如果**仅用不可替代分量就能表示每个目标**，那么在截断自由词代数上，可实现当且仅当没有一个分量被超过 b 个标签同时需要。每标签也可以有多个不可替代分量。

若每个目标都能表示，但只用不可替代分量还不够，这个判据不作完整分类。它也没有证明任意普通子秩可加性。

证明先用双重计数迫使每个位置恰好命中假设中的一组 b+1 个标签之一，进而得到每个位置的一阶映射满秩。于是能把一组有序根基类完整转移到另一标签的测试上，造成矛盾。

**为什么需要第二项？** 对任意域，a≥3、b≥a+1 时，手稿用周期变化的字母和块内标记，构造了 b+1 个标签都需要同一个主分量的例子。每个标签甚至可以在一个位置单独隔离该分量。构造借助其他分量修正误差，否定的是缺少张成空间条件的局部容量界。

**English scope.** An indispensable component is one whose removal destroys a label’s scalar tensor representation. For tight labels with clean scalar spans, at most b labels can require one component. When the indispensable terms themselves represent each target and the slot spans are coordinate spaces, this gives an exact criterion for truncated free words. A marked-deletion construction shows why the span condition matters. No general direct-sum counterexample or priority claim is made.

## 验证覆盖

- [Cover.lean](Cover.lean)：4 项声明，从实际布尔关联表、每个标签的命中数和局部秩界推出恰好一次覆盖与满秩。
- [Markers.lean](Markers.lean)：10 项声明，验证删除列表的指标界、周期字母的错位、Hamming 失配计数等步骤。额外失配的存在仍为显式前提，手稿用相邻位置给出见证。
- [check_supports.py](check_supports.py) · [预期输出](supports-expected.txt)：对 a=2、b=1、m=3、两个标签的二元域小模型，按命中位置交集大小选代表，检查 6,223 张表。864 个可行构造共通过 27,648 次输出恒等式检验，包括 144 张含混合行的可行表和 48 张需要多分量支撑的可行表。没有把未满足判据前提的 832 张表判为不可实现。
- [check_markers.py](check_markers.py) · [预期输出](markers-expected.txt)：检查四组参数的标记删除距离。对 a=3、b=4 的二元域实例，按适配基计算 2,275 个输出切片，核对 15,066 个非零残差系数的修正支撑和全部五个隔离位置，没有实体化整个大张量。

14 项 Lean 声明和有限复算不替代一般性证明。尚未形式化从张量到秩前提的全部推导、有序列表转移及完整纠正构造。AI 生成并经过独立 AI 复核，未经人类同行评审。

```sh
python3 -I -B check_supports.py
python3 -I -B check_markers.py
```

各脚本分别附加 `--negative-fixture` 后应退出 1：前者输出 `FAIL: omitted output support broke the diagonal`，后者输出 `FAIL: periodic marker distance bound failed`。These are partial formal proofs and finite tests, not an end-to-end formalization.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

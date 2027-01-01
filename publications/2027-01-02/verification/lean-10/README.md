# Lean 10 · 从秩不等式到同时消去

[统一缺口原稿](https://github.com/JA20261201/MATH/tree/cd17230a40fa1e225ede38d8c96fa644b24ed966/publications/2027-01-02/tensors/UniformDeficit) · [本次 Lean 源码](IndependentRepresentatives.lean) · [清单](manifest.json)

原稿中的配额问题是：每个分量都要在若干个不同的位置取零，而同一位置的选择不能互相冲突。原有形式化证明了秩不等式，却没有从这些不等式构造选择。这份补充证明给出满足条件的选择函数，并把它们拼成同一组输入。它是存在性证明，不是可执行的排程算法。

对应手稿 *A uniform gap for ordered multiplication via simultaneous scalar cancellation* 的 `lem:quota` 和 `prop:owner`。TeX SHA256 为 `5f84460d1038589deae0917ed6469b30020efa611af009e10ee7529d7ac54154`。清单中的手稿名指上述固定提交中的文件，不是本目录的副本。

## 已经形式化的部分

以下声明位于 `Transversal` 命名空间。共核对 **45 项声明**，其中含前稿 `Quotas.lean` 的 8 项，不能将其重复计作新增结果。

1. **独立代表。** `rado` 在显式秩结构下证明 Rado 独立代表定理的充分性方向。对有限无重复标签列表，从每个子族并集的秩至少为子族大小，推出可逐标签选择、像列表的秩达到标签数。证明先取最大的紧子族，再选取使秩上升的点，证明收缩后所有剩余条件仍成立。这里的定理是经典结果，非新数学发现。
2. **多重配额。** `direct` 证明各位置直和秩满足所需性质；`quotaHall` 对每分量的每份需求建立实际副本。`schedule_exists` 证明同一分量选择的位置互异，且每个位置承接的分量集相互独立。`simultaneous` 再调用单个位置的实现条件得到同时满足所有需求的输入。
3. **强制分量。** `robust_alternative` 在半秩条件下，给出完整选择，或找出一个秩不足的分量；移去它后，在仍够长的任意保留子列表上能为其余分量同时完成配额。`compulsory_owner` 进一步在文中给定的计数和不可全消去条件下，证明某一分量至少有 a 个命中位置无论如何不能取零。恰有 a 个时，能使它在剩余 s 个命中位置取零，同时使每个其他分量在至少 s+2 个命中位置取零。

## 边界

- 输入的秩函数定义在集合谓词上，取自然数值，要求空集秩零、单调、次模、加一点秩最多增一、集合能提高秩时其中有一个点能提高秩。没有把独立代表的存在性当成假设。选择函数在全类型上定义，相关定理显式使用非空环境类型。
- 有效输入、标量取零、单位置独立集可实现性和无法同时消去所有分量，仍是抽象谓词与假设。论文中这些假设来自具体线性代数及根基次数；本文件未从一般域上构造全部商空间并验证这一对应。半秩及可用位置数量也须由论文的收缩与计数给出。
- 未形式化后续的满组行空间、保序移位和全部张量论证。这不是统一缺口定理的端到端 Lean 证明。AI 生成并经独立 AI 复核，未经人类同行评审。

**English scope.** This certificate proves the sufficient direction of Rado's theorem for finite indexed families with an explicit rank interface, direct-sum scheduling with distinct per-component slots, and a robust simultaneous cancellation alternative. Given local realization, half-rank, cardinality and diagonal-pressure hypotheses, it proves the combinatorial owner conclusion. Concrete vector-space instantiation and the rest of the tensor proof remain external. It is an existence proof, not an executable scheduler. The 45 checked declarations include eight from the earlier quota module.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

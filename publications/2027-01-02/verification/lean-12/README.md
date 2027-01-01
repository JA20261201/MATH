# 有限覆盖分离：从余循环构造转移

[Hexagon 原稿 v1](https://hexagonmath.org/2701.00270v1) · [原稿源包](https://hexagonmath.org/src/2701.00270v1) · [第一批 Lean 证书](https://github.com/JA20261201/MATH/tree/204f8f403f8b40665579662806b0c77d17566337/publications/2027-01-01/verification/lean-01) · [本次证明](Transfer.lean)

**第一批证明把两条转移公式作为输入。这次从余循环代表元构造转移，再证明两条公式。** 对应原稿的 Simultaneous component alignment 引理（源文件标签 `lem:assembly`）。这是对原有证明的补验，不是新的群上同调定理，也没有改动学术平台原稿。

## 代表元为什么可以换

设有限群为直积 G=P×Q。先在局部取一个余循环代表，把它的各个 Q 平移相加，得到不变的余循环。如果更换代表，差是某个上链的余边界。对这个上链也作同样的求和，所得不变上链的余边界正好是两次求和的差。因此将和映到整体上同调类后，结果不依赖于最初选的代表。这里不能只假设两个不变代表在局部同类，就直接说它们在整体同类。

[Transfer.lean](Transfer.lean) 保留了原 SylowAlignment.lean 的完整字节前缀。验证清单共 26 项，其中 7 项沿用，新增 19 项包括定义和辅助引理：

- `CocycleTransfer.pretransferDescends` 和 `Presentation.cor`：证明代表元无关性并构造整数线性转移映射。
- `resCorNorm`、`resCorFixed`：先转移再限制，得到 Q 的作用求和；在不变类上就是乘以指数。
- `corResIndex`：先限制再转移，在整体类上等于乘以指数。
- `jointZeroDetectionPresented` 和 `simultaneousPrimeAlignmentPresented`：把新推导的恒等式接回原来的联合零检测和同时对齐证明。

## 仍需哪些输入

形式化使用整数模、有限平移列表、等变余边界与商映射、局部投影的满射及核条件。还要求不变余循环到整体类的线性满射，它消去有不变原像的余边界，且与限制相容。指数由列表长度给出。应用时须实例化恰好枚举 Q 的列表，提供与平均作用相容的条件、湮灭数和相应整数互素或逆元关系。

书面上，可在同一个自由可缩 G 空间 EG 上取 P 等变上链，Q 作用同时平移自变量和系数。Q 不变的 P 等变上链就是 G 等变上链，因而整体类可以由不变余循环代表。这一具体上链模型与抽象数据的对接、正次数群上同调被群阶湮灭、几何障碍和 Postnikov 塔的收敛都未在此形式化。

**English scope.** The transfer is constructed from a finite sum on cocycle representatives, with descent through equivariant boundaries. The norm and index identities are derived in the stated additive presentation and applied to the earlier alignment and detection arguments. The cochain model on EG, annihilation by group order, topology and convergence are not formalized here. This is not an end-to-end proof of the manuscript.

## 有限群实例

[程序](check_transfer.py) · [预期输出](transfer-expected.txt)。用实际群运算和带非平凡作用的系数模计算一阶群上同调，枚举生成元赋值，核对余循环等式、余边界、陪集代表求和及商类。三组算例合计枚举 9,722 次生成元赋值。

| G 和系数 | P 上的类数 | 其中 Q 不变的类数 | G 上的类数 |
| --- | ---: | ---: | ---: |
| C₃ × C₂，F₃³ | 9 | 3 | 3 |
| C₃² × C₂，F₃³ | 81 | 9 | 9 |
| C₂ × C₃，F₂⁷ | 8 | 2 | 2 |

有 222 个整体余循环在先限制再转移后，所得具体代表与直接乘以指数不同，但两者属于同一上同调类。这个区别说明为什么要检查商类，不应把恒等式误写成每个代表都逐项相等。有限复算不替代一般证明。

```sh
python3 -I -B check_transfer.py
```

加上 `--negative-fixture` 故意漏掉一个陪集求和项，应退出 1 且输出 `FAIL: negative fixture rejected: missing coset summand changes restriction norm`。意外通过时退出 2。正常与 Python 优化模式的结果应一致。

## 版本

公开 v1 源包中 main.tex 的 SHA256 为 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`。第一批 SylowAlignment.lean 为 `8b2598a39d9df04d20635791233824d0f37a550691589d8c39c7541286ebe41f`。源稿对应关系在发布前另行核对；离线验证器不下载或检查论文。AI 生成并经独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

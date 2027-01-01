# 预先指定商的分支长度 · Prescribed quotients and branch lengths

[PDF](../../geometry/PrescribedBranchQuotients.pdf) · [TeX](../../geometry/PrescribedBranchQuotients.tex) · [程序](verify.py) · [预期输出](expected.txt) · [版本清单](verification.json)

**类型：有限精确验算，不是全文证明。** 程序直接计算小规模实例，比较相互独立的计算路径。研究稿和代码主要由 AI 生成，经过独立 AI 核查及程序复跑，未经人类同行评议。

## 运行 · Run

在本目录执行以下命令。Python 3.10 以上，仅标准库，测试环境 CPython 3.12.16。无需网络、第三方包、外部输入或随机种子。

```sh
python3 -I -B verify.py
```

正常返回 0 并在末行给出 PASS。在 POSIX 系统可以比对全部输出：

```sh
python3 -I -B verify.py > actual.txt && cmp expected.txt actual.txt
```

单独执行负测试：

```sh
python3 -I -B verify.py --negative-fixture
```

这会故意让共轭旗标中的参数重复，保留共轭对称性却破坏线性无关性。预期返回 1 并输出 `FAIL: flag projection not injective on U`。若通过，说明检查器没有识别这处错误。

## 验算范围 · Coverage

| 对应论证 | 算法与边界 |
| --- | --- |
| 定理 1.1，式 (3)、(4) 的特化限制 | 在 7 组剩余域次数下，将按次数加权的跳变与拆成共轭分支后的非负整系数枚举对照。检查 2,142 组有方向的长度比较，长度取 0 到 2，分别测试固定源和固定目标。 |
| 式 (2) 的最小商长度与同余条件 | 在 6 组次数下取商长度 0 到 6、分支长度 0 到 4。先枚举非负整数容量，再与闭式条件比较，共 1,610 项。 |
| 第 3.1 节固定目标 | 在 25 元素域直接构造含自由坐标的商映射，核对两组变化中的秩和投影损失，最小商长度分别为 2 和 4。另验算 6 组共轭约束中的轨道生成元。 |
| 第 3.2 节固定源 | 在 25 元素域核对 Frobenius 共轭、Vandermonde 旗标、固定读出和纯分支分解。共 30 个分支秩、8 组联合分解。 |

**Limits.** These are bounded integer comparisons and exact matrix calculations, not a Lean proof. The finite-field models test conjugation, ranks and the sum of the fixed projection blocks. They do not establish descent in characteristic zero, the global sheaf construction, semicontinuity on arbitrary schemes or the general support theorem. The replay does not read the manuscript. File digests in [verification.json](verification.json) and the [archive manifest](../../SHA256SUMS) identify what was tested; they do not validate the mathematics.

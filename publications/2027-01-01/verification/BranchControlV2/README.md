# 逐分支控制与固定端障碍 v2 · Finite replay

[论文 PDF](../../geometry/BranchControlV2.pdf) · [LaTeX 源稿](../../geometry/BranchControlV2.tex) · [版本清单](verification.json) · [预期输出](expected.txt)

**验证类型：有限组合与精确线性代数复算。** 验算针对下表列出的内容，不是全文 Lean 证明，不能替代一般几何论证或同行评审。程序由 AI 编写，经独立 AI 核查及隔离复跑。

## 运行 · Run

在本目录使用 Python 3.10 或更高版本，仅用标准库，无须联网或安装第三方包。实测环境为 CPython 3.12.16。单独下载 [verify.py](verify.py) 即可运行；对照输出时还需下载 expected.txt。

```sh
python3 -I -B verify.py
```

成功时返回 0，末行为 `PASS: all finite checks; not an algebraic-geometric proof checker`。在 POSIX 环境可逐字节比对：

```sh
python3 -I -B verify.py > actual.txt && cmp expected.txt actual.txt
```

**故障测试，请单独运行。** 下列命令故意把两列的 Vandermonde 参数改成相同值，应以退出码 1 拒绝，报错 `FAIL: flag projection is not injective on U`。这不是正常复算的失败。

```sh
python3 -I -B verify.py --negative-fixture
```

## 验了什么 · Scope

| 稿件位置 | 可复算对象 | 方法 |
| --- | --- | --- |
| 引理 2.2 | 两个线性开关中恰有一个可读出非零首坐标 | 在三元域上穷举两个二维向量的 81 种配对，直接求秩，8 种触发指定分支。 |
| 定理 4.1、6.1、7.1 | 支撑判据与有界整数长度解的一致性 | 3、4 个分支，5 个有限偏序，固定源与固定目标分开计算。对每个偏序按分支置换去重，共检查 3,324 个代表，对应 34,324 个带标号的单调配置。 |
| 第 6 节固定源构造 | 两组具体旗标的投影与核维数 | 在 1,009 元素的素域上对实际矩阵消元；核对 24 个分支秩、7 个联合映射和纯分支分解，包括一个非零同余类。 |
| 反例 | 连通性障碍、单支跳变、重复列、非法长度 | 要求错误输入被拒绝，不能只靠正常输入得到 PASS。 |

支撑判据直接读连通分量或支撑大小；另一路不调用这个判据，而是用定理 6.1 的半连续性条件搜索长度。对分支数 `r`，每个长度取 `(r-1) v`，其中 `v` 为 0 到 `2r` 的整数。对找到的解再重建每次跳变的非负整系数。查不到解只说明该搜索范围内无解。有限偏序模拟特化关系，不代表所有参数空间。

## Limits and integrity

Run the command above from this directory. The solver compares the support test against a separate bounded search, not against a table of preselected answers. Branch permutations are counted with multiplicity but only one representative is solved per orbit. Finite-field ranks and finite diagrams do not verify arbitrary bases, the global sheaf constructions, or the entire paper. The matrix examples concern the fixed-source construction.

The printed TeX digest identifies the intended edition; the script does **not** read or hash the manuscript. For independent integrity checking with a complete copy of the dated archive, run `sha256sum -c SHA256SUMS` from [the archive root](../../). File integrity is distinct from mathematical verification.

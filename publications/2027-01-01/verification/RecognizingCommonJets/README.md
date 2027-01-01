# 共同截断展开的识别 · Common-jet recognition

[论文](../../geometry/RecognizingCommonJets.pdf) · [TeX](../../geometry/RecognizingCommonJets.tex) · [代码](verify.py) · [预期输出](expected.txt) · [版本清单](verification.json)

**验证类型：有限模型的精确代数验算。** 对照的是定理 1.1 的见证构造和第 5 节的次数区别。这里没有把数值测试或 AI 审查计作形式化证明。论文与程序主要由 AI 生成，经独立 AI 核查及运行测试，未经人类同行评议。

## 复跑 · Run

在本目录执行，Python 3.10 或更新版本，实测 CPython 3.12.16。只用标准库，不联网，不读取论文或外部数据。

```sh
python3 -I -B verify.py
```

正常返回 0，最后一行以 PASS 开头。若要在 POSIX 环境比对输出：

```sh
python3 -I -B verify.py > actual.txt && cmp expected.txt actual.txt
```

负测试须单独运行。它故意把商长度换成满足同余式的错误值，检查程序能否发现这个数与直接计算的维数不符。预期退出码为 1，报错 `FAIL: tampered quotient length differs from rank measurement`。

```sh
python3 -I -B verify.py --negative-fixture
```

## 检查对象 · Evidence

- **第 4 节，最大导子指数处的见证。** 令 p 为素数、r 为分支数、N 为截断阶数。对 (p,r,N) = (2,3,3)、(2,3,4)、(3,3,3)、(2,4,3) 枚举含公共参数 t、常数项相同的候选空间。用行最简形去重，检查乘法封闭。四组共检查 5,929 个子空间，得到 191 个局部子代数实例。
- **两种独立计算。** 一边直接比较环的整个行空间是否具有共同截断形式，另一边计算导子、见证格、商维数、分支赋值和同余式。13 个共同截断实例与 178 个其他实例均吻合。通过额外一阶截断计算两个格的双对偶；不同截断窗口的实例不按同构类去重。
- **第 5 节，四次剩余域扩张。** 在 16 元域及其中间子域中检验商长度 2、分支长度 1 的模型。另对秩 1 至 12 的 26,662 对有序重数组合检查两层维数限制。8 元域的三次扩张另作对照，给出商长度 1、分支长度 0 的违规见证，不是四次反例的替代品。

**Limits.** This is finite exact linear algebra on truncated rings. It does not prove the characteristic-zero recognition theorem, arbitrary-rank parity statement, fixed-end family construction, or global reflexivity. The split enumeration tests the maximal-conductor construction, not the stronger reduction to minimal support and a length-one witness. See [the earlier replay](https://github.com/JA20261201/MATH/tree/4ed1f0b9d7bd247b08aafeb290a9658dfae99077/publications/2027-01-01/verification/PrescribedBranchQuotients) for the ordinary length-profile examples. Hashes identify editions; they do not check mathematical truth.

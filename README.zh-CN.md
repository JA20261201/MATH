[English](README.md) · 简体中文

# 算术张量几何、双重误差下的张量秩与有限图

**JA20261201 与 GPT** · 独立研究 · 未经人类同行评审 · 不主张首创

本仓库研究算术秩刚性与降秩构造，另有独立的有向三角形研究。请先阅读下面的代表性成果；迭代计算与已被改进的旧结果均保留在详细历史中。

**许可：** [MITNC-1.1（MIT + No Capture）](LICENSE)，非标准 MIT。[许可范围与第三方声明](LICENSE-SCOPE.md)。

## 代表性成果与验证范围

| 成果 | 数学范围与验证情况 |
| --- | --- |
| [高距离编码张量的多切面精度保护](supplements/oa-cut-rigidity/lean437/README.md) | 在指定严格能量门槛与整除条件下，精确证明最小秩等于支撑大小。四项普通复 CP 题面端到端 Lean 验证。[certXiv v1](https://certxiv.org/abs/certxiv:2612.00184v1) 获 TCB-0、AI 评审 69/100（大修）；[Hexagon v1](https://hexagonmath.org/2612.07876v1)。两者均不等于人类同行评审。 |
| [规范三元 OLS3 第三次降秩的精确代价](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md) | 整数 d,Q≥2，普通及边界 CP 第三次降秩代价为 3 当且仅当 d≡±1 (mod Q)，为 4 当且仅当 Q 整除 d，其他至少 5（书面证明和精确证书）。[统一 Lean 定理](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean) 端到端验证匹配普通秩最优值为四；[混合精度桥接](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean) 验证全整除可达四及指定赋值条件下的最优性；通用混合下界和边界秩尚未 Lean 形式化。 |
| [无缩放双重误差降秩律](Unscaled-Rank-Saving.md) | 指定对角构造族的尖锐降秩与最优尺度，[主定理端到端 Lean](lean/Unscaled.lean)；自适应星形障碍为书面证明，不排除一般 CP。 |
| [通用 Mirsky 解析饱和定理](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) | 在任意维数、任意降秩数及二幂 d≥4 下，q≥bd²+4d 是精确饱和充分条件；无区间搜索的书面证明，完整 Lean 尚未实现。 |
| [Seymour 第二邻域定理](lean/CHSeymour.lean) 与[有向三角形特例](CH-Three-Parts.zh-CN.md) | 具体定理端到端 Lean，非一般 Caccetta–Häggkvist 猜想的证明。[形式化范围](lean/README.md#directed-triangles)。 |

[OA v1 冻结证明包](publications/oa-rigidity-v1/README.md)包含 23 个原始模块。TCB-0 对应冻结版本内核重放；平台列出的 15 项是辅助引理，不是五项正文主结论。[详细验证边界](FORMAL-VERIFICATION.md)。[v2 修订源码、评审答复及中文导读（尚未重新投稿）](publications/oa-rigidity-v2-draft/README.md)。

## 三条独立研究主线

| 方向 | 阅读入口 | 主要待解问题 |
| --- | --- | --- |
| 双重误差张量秩 | [拉丁方模型](Latin-Square-Tensor-Rank.md)、[等精度异或](XOR-Tensor-Rank-at-Equal-Precision.md)、[降秩律](Rank-Saving-Law.md)、[加权 Walsh](Weighted-Walsh-Interpolation.md)、[圆锥曲线 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf)、[OLS3](OLS3-Exact-Rank.md)、[S₃](S3-Precision-Threshold-16.md)、[Pasch 交换](Pasch-Trade-Fixed-Power-Two-Error.md)、[高度权衡](XOR-Height-Tradeoff.pdf)。 | [部分赋值时张量独有下界七](supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md)、[CRT 及接触下界](supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md)、一般不匹配谱和边界秩形式化。 |
| 算术矩阵高阶降秩 | [通用解析界](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md)、[四分网格 q≥34 无维数限制定理](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md)、[次线性精度间隙](supplements/yeo-rank-drops/Universal-Sublinear-Precision-Gap.md)。 | q33、q32 仍开放；局部区间证书与条件算术 Lean 模块只是证据，不是完整定理形式化。 |
| 有向三角形 | [Seymour 形式化](lean/CHSeymour.lean)、[三块](CH-Three-Parts.zh-CN.md)、[额外顶点](CH-Three-Extra.zh-CN.md)、[有限阶与不等大小](CH-Finite-and-Unequal.zh-CN.md)、[有限阶转移](supplements/ch96a/Finite.lean)。 | 一般 CH 猜想与无条件三块问题仍开放；已证有限阶和结构性特例各有明确前提。 |

## 统一验证与研究历史

- [结论证据表及当前优先方向](RESEARCH-ROADMAP.md) · [详细形式化范围](FORMAL-VERIFICATION.md) · [统一 Lean 复验](LEAN-VERIFICATION.md)。
- [完整历史及 12 月 28 日详细更新](RESEARCH-HISTORY.zh-CN.md) · [早期三篇论文证明归档](MATH-Lean-proofs.zip)。
- [当前研究 PR](https://github.com/JA20261201/MATH/pull/1) · [GitHub Actions](https://github.com/JA20261201/MATH/actions/workflows/verify.yml)。验证仅对对应提交负责，不代表最新提交必然通过。

[根目录复验程序](verify_lean.py)当前配置 181 个模块、至少 676 个具名公理报告（图论 116 个，其余 65 个），仅是构建清单，不是证明覆盖率或数学贡献。统一使用 [Lean 4.37.1](lean-toolchain) 及 Mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。书面证明、条件引理、精确证书与端到端 Lean 分别标注。

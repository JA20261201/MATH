# OLS3: two minimum-energy thresholds for loss of three

For the standard four-way ternary orthogonal-array tensor and integral $X=dT+R+dQB$, the minimum squared residual energy at $d=2$ is **9 at $Q=4$** and **12 whenever $8\mid Q$**, for both ordinary and complex border CP rank at most six.

- [Precision four: proof, six explicit integral products, and CRT extension](partial/Q4-Exact.md). The value 9 holds for every $d$ with $v_2(d)=1$ when $Q=4$ exactly. It does not extend to all $Q$ with $v_2(Q)=2$.
- [Prime and 2-adic lower bounds](partial/README.md): at any strict partial valuation $0<v_p(d)<v_p(Q)$ the cost is at least 8. At $v_2(d)=1,4\mid Q$ it is at least 9.
- [Four-bit census](four-bit/Four-Bit-OLS3.md): at $v_2(d)=1,8\mid Q$ the cost is at least 12 even for independent three-cut lifts. At $d=2,Q=8$ a *common* tensor achieves rank six in any two chosen cuts at cost 10, whereas the third cut raises the minimum to 12.

**Replay.** Run `sh partial/replay.sh` and `sh four-bit/replay.sh`. No large input files, binary executables or external dependencies other than C++17, Node.js and Python 3.10+. Every witness is exact over the integers. Search heuristics are not premises of the positive constructions. These are written and computer-assisted results, not end-to-end Lean formalizations or human peer review.

**中文。** 对同一个三元 OLS 张量，目标系数取 2：精度 4 时最低代价是 9（有六个整数直积项实现）；精度是 8 的倍数时最低代价恰为 12。在精度 8，即使同一个张量能让两种切口同时降秩，第三种切口仍会迫使代价从 10 升到 12。

# Why both exceptional moduli produce five actual terms

**Manuscript note; not a uniqueness statement.** The matched OLS3 full target reaches rank five first at energy eight for Q=2 and nine for Q=3. The two constructions have a common finite-algebra mechanism, while the proofs that smaller energy cannot suffice are separate.

Let F(t) be a monic quartic, A=ℤ[t]/F, and λ:A→ℤ an integral linear functional. Choose one A-valued vector in each of the four slots. Multiplication followed by λ gives an integer tensor Z. If F has four distinct complex roots, then A⊗ℂ≅ℂ⁴, so λ is a weighted sum of the four evaluations and Z is a sum of four ordinary complex simple tensors. Concretely the weight at ρ is λ(F(t)/((t−ρ)F′(ρ))). When all four roots are real, the four summands are real. Adding one elementary tensor gives an actual five-term decomposition, with no limiting procedure. The role of the residue algebra is **congruence construction**, not a substitution of finite-field rank for complex rank.

### Binary precision

The two exhibited quartics are
\[
(t^2-3t+1)(t^2+t+1),\qquad
(t^2-3t+1)(t^2+t-3).
\]
They are congruent modulo four. Both reduce modulo two to p(t)², where p=t²+t+1 is irreducible over F₂. Thus Spec(F₂[t]/p²) has **one closed point of residue degree two and thickness two**. After scalar extension to F₄ it consists of two Frobenius-conjugate geometric points, each of multiplicity two (the two geometric points are not equal to one another). The second quartic has four distinct real roots because the quadratic discriminants are 5 and 13 and the quadratics are coprime. The selected functional is the sum of the t² and t³ coefficients and the fifth term is 2e_(2,0,2,2).

This explains a concrete feature of the discovery: the successful power-basis model has four-dimensional residue algebra with a *doubled degree-two closed point*. Searching only products of small algebras of dimensions at most two need not reproduce it. It does **not** show that all rank-five expressions require this particular residue scheme.

### Ternary precision

Here F=(t−1)(t³−3t+1) reduces modulo three to (t−1)(t+1)³. Over F₃ there are **two rational closed points**, one simple and the other of multiplicity three. The real specialization has four distinct roots, 1 and three real roots of the cubic. The functional on the quartic power basis is λ=(1,1,0,1). Splitting away the rational root gives the particularly transparent formula λ(w)=w(1)−[t²](w mod (t³−3t+1)). The fifth term is 3e_(2,2,1,0).

Thus the binary and ternary exceptions display two genuinely different nonreduced fibers inside one interpolation idea. Their reduction need not visibly be a sum of four evaluations at rational residue-field points, even though the integral construction splits into four ordinary real terms after base change. The proven uniqueness at Q=3, if invoked elsewhere, is **uniqueness of the optimal signed residual up to the stated affine action and negation**. It is not uniqueness of the quartic, the decomposition, the lift B, the residue algebra, or the limiting scheme. Nor does this comparison by itself prove the low-energy exclusions or the all-Q≥4 lower bound.

**中文提要。** 两个低模数都能用“四次代数的四项＋一个坐标项”给出真正五项实分解，但模掉底素数后的形状不同：模 2 是一个次数 2、厚度 2 的闭点，在 F₄ 上分成两个共轭的二重点；模 3 是两个有理点，重数分别是 1 和 3。换回合适的实数特化，两者都变成四个互异实根。这解释了为什么只枚举剩余域里的几个独立点会错过构造；并不声称所有最优分解都长这样。真正的下界仍来自独立的矩阵和枚举证明。

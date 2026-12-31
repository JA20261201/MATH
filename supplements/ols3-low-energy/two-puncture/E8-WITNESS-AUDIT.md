# Independent OLS3 Q=2 witness audit

**Independent mathematical report, not peer-reviewed.** This is an independent verification of the explicit quartic witness discovered by the OLS3 lead, not a second discovery claim.

Flat indices are 27a+9b+3c+d. Define T to have a 1 at each of the nine points (a,b,a+b,a+2b), over F3. Let R=e12+e19+e21+2e31+e36. Its energy is 8; 31 and 62 are distinct codewords, the other four residual positions are not codewords.

Use the following table of polynomial factors, with each row giving its three entries in the corresponding slot:

| slot | level 0 | level 1 | level 2 |
|---|---|---|---|
| a | −1+2t²+2t³ | 1−t−t²+2t³ | 2+2t²+2t³ |
| b | 2+2t+2t² | 1 | t |
| c | 1 | −1+t³ | 2 |
| d | 1 | t+t²+t³ | 2t²+2t³ |

In the quotient by f=(t²−3t+1)(t²+t+1), define λ to send coefficient vector (p0,p1,p2,p3) to p2+p3. If the remainder modulo the first factor is a+bt and the remainder modulo the second is c+dt, λ=(a+b−c−d)/4. This identity follows by checking 1,t,t²,t³; it gives a computational route independent of the lead's quartic remainder reduction.

The tensor X is entrywise λ(A_i B_j C_k D_l)+2e62. Its first summand is a sum of four complex simple tensors. Indeed the four distinct roots r_i of f give an isomorphism of the quotient over C with C^4, and each Lagrange interpolation functional has coefficient λ(ℓ_i)=(r_i−1)/f'(r_i). Distinctness follows from the discriminants 5 and −3, and from the quadratics' difference 4t: their only possible common root 0 is not a root. Thus X has ordinary CP rank at most 5. The independent quadratic CRT script checks every one of the 81 entries exactly, verifying X=R+2T+4B with integer B, maximum absolute entry 15688, sum of absolute entries 84239, squared Frobenius norm 722139743. There is no size bound on B in the problem.

**Fully real variant.** Replace the second quadratic by t²+t−3 and keep every other piece unchanged. Its discriminant is 13; the difference from the first quadratic is 4(t−1), but 1 is not a root of the first, so the four roots are distinct and real. The new quartic is congruent to f modulo 4, so the same coordinate congruences follow automatically. The independent CRT function is now λ=(b−d)/4 and was explicitly checked entrywise. This gives a completely real rank-five construction. Its lift is larger but valid.

**Punctures at Q=2, E=4.** Delete 31 from T: the residual changes to four unit entries, since the previous +2 at 31 becomes +4 when accounting against the new target and can be moved into 4B. X remains a rank-five upper witness. Delete 31 and 62, and subtract 2e62 from X, its fifth simple summand. This gives a rank-four upper witness with the same four-entry residual. Both constructions transfer to any deleted word or pair by the target symmetries; the script independently verifies all 432 target-preserving permutations and their coverage of all 72 ordered distinct pairs.

Using the previously established full-target lower bounds (not re-proved in this audit), E≤7 excludes full border rank≤5 at Q=2 and E≤9 excludes full border rank≤4. Thus the E8 full-target witness gives exact ordinary and complex border rank five. In the E4 one-deletion case a hypothetical border-rank-four witness, with the removed rank-one term added back, gives a full-target E4 border-rank≤5 witness. In the E4 two-deletion case a hypothetical border-rank-three witness gives the same forbidden full-target bound after adding both terms. Thus the punctured minima at Q=2 are exactly five and four, respectively. The real upper witnesses plus the complex lower bounds also establish the corresponding real ordinary and Euclidean border minima.

The separate E3 packet proves that the two-deletion budget four is optimal for rank four against smaller energy at *every* integer Q≥2. It makes no uniform E4 upper claim.

**中文。** 四个单根对应四个可分离外积，再加一个明确的纯坐标外积。独立 CRT 运算核对81格全部整数同余；E8 见证和一删／两删 E4 见证均有效。只替换一个二次因子，还能得到四根全实的版本。之前完整全目标下界保证 Q=2 的三个秩端点分别为5、5、4；这里不重复把上游枚举当作本独立审计的新证明。尚无其他全部 Q 的两删格 E4 上界。

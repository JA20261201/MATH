# Uniform sharp puncture energy for OLS3

**Reconstructed research note, 29 December 2026 UTC. Not peer reviewed.** The scratch-workspace reset erased the first frozen local copy. This note reconstructs the same analytic theorem from the retained equations and tests. Its bytes and archive hash are new, not asserted identical to the lost archive.

Let a,b,c,d run over 0,1,2 and define \(T_{abcd}=[c=a+b,d=a+2b\pmod3]\). Write \(e_z\) for the coordinate tensor at z. An admissible lift for target S and integer Q≥2 is an integer tensor \(X=R+QS+Q^2 C\), with energy \(\sum R_z^2\). No bound is imposed on the integral lift C. We prove a real four-term construction for every two-punctured target at energy four, a real five-term construction for every single puncture at energy four, and a five-term upper bound for the full tensor at energy Q²+4. The subsequent separate lower-bound note gives sharp punctured energy four for each integer Q≥2. The full-target minimum at Q≥4 is not claimed.

## 1. The symbolic algebra construction

Set \(m=(0,0,0,0)\), \(n=(2,0,2,2)\). In the commutative integer algebra
\[
\mathcal A_Q=\mathbb Z[A,B]/(A^2-Q^2,\ B^2-B+1-Q^2)
\]
use basis \(1,B,A,AB\), justified by the two monic reductions. Define the integer-linear map \(\lambda\) to extract the coefficient of A. The four vectors, in original ternary label order 0,1,2, are
\[
\begin{array}{c|ccc}
 &0&1&2\\\hline
 v_0&Q(B-1)&1&A\\
 v_1&QA&1&B\\
 v_2&Q&1&A(B-1)\\
 v_3&-QB&1&-AB
\end{array}
\]
Set \(Z_{abcd}=\lambda(v_0(a)v_1(b)v_2(c)v_3(d))\). By monic reduction this is integral. We claim
\[
Z\equiv R+Q(T-e_m-e_n)\pmod{Q^2},\qquad R=-e_{43}+e_{50}-e_{52}+e_{67},\qquad \|R\|_F^2=4,
\]
where scalar indices encode the original tuples by \(p=27a+9b+3c+d\).

### Exact congruence proof for arbitrary integer Q≥2

Reduce in the algebra modulo Q²; then A²=0, B²=B−1, B(B−1)=−1 and (B−1)²=−B. Any entry with at least two zero labels contains Q² and vanishes. Since any two coordinates determine the unique codeword, the only codeword with two or more zero labels is m, which is deleted. Every other codeword has exactly one zero label: each of four slots contains exactly two non-origin codewords with a zero label, and these eight are mutually distinct.

On the active cube with no zero labels the label-1 values are all 1, and the label-2 values are \(A,B,A(B-1),-AB\). If two of slots 0,2,3 have label 2 the product contains A². If none has label 2 the product contains no A. In both cases the functional value is zero. The remaining six products, according to their unique label-2 slot among 0,2,3, with b=1 or2, have values:

| selected slot | b=1 | b=2 |
|---:|---:|---:|
| 0 | 1 | 0 |
| 2 | -1 | -1 |
| 3 | 0 | 1 |

Thus precisely the four entries of R in the claimed active cube are nonzero; there is no active-cube codeword.

For a single zero label in slot i divide out the explicit factor Q. Write bits 0 and1 for labels 1 and2 in the other three slots, in increasing slot order. Multiplying respectively by B−1,A,1,−B and applying lambda in the reduced algebra gives the complete table:

| zero slot | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| 3 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |

The seven ones coincide with the seven surviving codewords by direct substitution of the two defining equations. The missing slot-1 pattern 111 is n. These cases exhaust all 81 cells. This is a symbolic proof, independent of factorization of Q and finite modulus tests.

### Ordinary real CP decomposition

Over the reals the polynomial for A has two distinct roots a=±Q, and that for B has two distinct roots \(b=(1\pm\sqrt{4Q^2-3})/2\). Evaluating at all four root pairs identifies \(\mathcal A_Q\otimes\mathbb R\) with \(\mathbb R^4\). Indeed univariate degree-one Lagrange factors give an interpolation basis in the product algebra. The basis product at (a,b) is
\[
\frac{A+a}{2a}\frac{B+b-1}{2b-1}.
\]
Its coefficient of A is \((b-1)/(2a(2b-1))\). Hence
\[
Z=\sum_{a=\pm Q}\sum_{b^2-b+1-Q^2=0}\frac{b-1}{2a(2b-1)}\,v_0(a,b)\otimes v_1(a,b)\otimes v_2(a,b)\otimes v_3(a,b).
\]
Here v_i(a,b) means evaluation of its algebra-valued entries at A=a,B=b. The four terms are real. The modular algebra is nonreduced, but the real lift is a product of four fields: this is an actual CP bound, not merely a border-rank degeneration.

## 2. Arbitrary deletions and sharpness

Every affine map x↦Lx+t on the parameter plane F3² with L invertible acts on codewords (a,b,a+b,a+2b) by permuting the four slots and independently relabeling their coordinates. This follows because the displayed four forms exhaust the four one-dimensional directions of the dual plane; their compositions with L are permuted up to ±1, and translation adds a slot constant. The group is transitive on ordered pairs of distinct codewords: translate the first to zero and send the nonzero difference to any other nonzero difference by an invertible linear map. Consequently the construction applies after *any* two deletions while preserving integer lift, energy, ordinary and border rank.

Adding back one missing coordinate Qe_m or Qe_n yields a real five-term tensor at energy four for a single deletion. Treat the remaining missing target coefficient as residual −Q instead of adding it back: the same tensor gives full-target rank at most five and energy Q²+4, since that cell is disjoint from R. In particular the full bound is 8 at Q=2 and 20 at Q=4, without asserting full-target optimality at the latter modulus.

A direct lower bound also shows the double-deletion rank at E=4 cannot fall below four. In any cut, with the target seven-coordinate diagonal projection P, rank(P+QC)≥7 by its unit 7-minor modulo Q. If Y=M+QP+Q²C had rank≤3, rank M≥4. Energy≤4 would force four unit cells in distinct rows and columns, so M has a 4-minor ±1 and Y has a nonvanishing 4-minor mod Q, a contradiction.

The separately verified `Single-Puncture-E3.md` establishes rank≥6 for one deletion when E≤3, for every Q≥2. The independently recovered previous two-deletion lower bound gives rank≥5 for two deletions when E≤3. Together with the new upper construction these prove **least energy exactly four** for achieving rank≤5 and rank≤4, respectively, at every Q≥2. The single-deletion minimum rank at budget 4 is exactly five by rank-one completion: a rank≤4 witness would restore a missing coordinate and contradict the previously proved complete full-target rank-five exclusion at E=4. These lower bounds hold for complex border rank and therefore for all four real/complex ordinary/border variants. Do not treat the previous full-target lower proof as newly formalized by this note.

## 3. Replay and verification boundary

`verify_uniform.py` symbolically recomputes all 81 congruences as identities of integer polynomials in Q; the constant and linear coefficients are checked individually, so this is not sampled extrapolation. The explicit face rows, prescribed residual and energy are checked again. The same construction had separately been verified before the reset by another agent using dictionary polynomial arithmetic and rational balanced cuts. This recovered copy has a new digest, independently replayed locally. The analytic proof has no enumeration; the single-/double-puncture lower certificates are finite exact computations, not end-to-end Lean proofs or human peer review.

**中文摘要。** 两次删格后的四项构造对所有整数 Q≥2 生效：取四维代数 A²=Q²、B²−B+1=Q²，模 Q² 下 A²=0、B²=B−1，有四个显式单位残差格。两元二次方程在实数域各有两个不同根，直接得到四项实普通秩分解。加回一格得到单删五项；将另一缺格计入残差则完整目标五项能量上界 Q²+4。结合独立的小型下界，单删降到五项与双删降到四项所需最小能量均为四，适用于所有整数模数和实／复普通秩及边界秩。完整目标 Q≥4 的最优能量仍未解决。此文据保留公式重建，不声称与维护前文件逐字节相同。

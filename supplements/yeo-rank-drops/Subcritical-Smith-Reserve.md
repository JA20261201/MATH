# The subcritical Smith reserve and the q33 isolation obstruction

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. Written proof using the published [q34 necessary-resource certificate](Q34-Unrestricted-Saturation.md), not a new full Lean verification and not an unrestricted solution at q33.

Let $`d=4`$, $`C=4I+A`$ with integral square $`A`$, and $`E=\|A\|_F^2`$. Fix an integer $`4\le q\le34`$. Write $`g=\dim\ker C`$, $`a`$ for the algebraic multiplicity of $`-4`$ in $`A`$, and $`e_i`$ for the **finite** 2-adic Smith valuations of $`C`$, sorted nonincreasingly. Zero Smith entries are *not* in this list. Put
```math
 h=g+\#\{i:e_i\ge q+2\},\quad H=h-g,\quad \delta=a-g.
```
If $`h\le a`$, Schur directly gives $`E\ge16h`$. Henceforth assume $`h>a`$.

At q33, let $`M=\#\{i:e_i=35\}`$, $`P=\sum_i(e_i-36)_+`$, and $`S=\sum_{e_i<35}(e_i-4)_+`$. Then **every positive energy deficit $`D=16h-E>0`$ satisfies**
```math
 2D<\max\{M-P,\min(M,h-a)\}-S.
```
In particular $`M\le S+2`$ implies $`E\ge16h`$: a putative deficit of even one unit requires at least three more exact-35 factors than the entire intermediate reserve $`S`$. The result is unrestricted in dimension, number and coupling of support blocks, and all spectral types. It does **not** assert that every matrix meets this sufficient condition.

## 1. Keep the whole deflated capped group

Let $`W=\mathbf Z^n\cap\ker C^n`$, the saturated generalized zero-primary lattice for **$`C`$** (thus the generalized $`-4`$ primary for $`A`$). Write $`N_-=C|_W`$, and $`C'`$ for the induced endomorphism of the free group $`\mathbf Z^n/W`$. Since $`C'`$ is invertible over the rationals, the two-row kernel/cokernel exact sequence gives
```math
 0\longrightarrow\mathrm{coker}N_-\longrightarrow
 \mathrm{coker} C\longrightarrow\mathrm{coker}C'\longrightarrow0.
```
In particular, for $`T=\mathrm{Tor}_2\mathrm{coker} C`$ the kernel of its map into $`P'=\mathrm{Tor}_2\mathrm{coker} C'`$ is exactly $`P_-=\mathrm{Tor}_2\mathrm{coker}N_-`$. The torsion group $`P_-`$ has at most $`\delta`$ cyclic factors, because $`N_-`$ has rational rank $`a-g`$. We do not assume surjectivity **on torsion** or any integral primary splitting.

For $`j=1,2`$ define $`Q_j=36-2j`$, $`F=T[2^{36}]`$, $`w_{ij}=(\min(e_i,36)-2j)_+`$, and take the descending exponents $`t_i`$ of $`P_-`$, padded by zeros. The group $`4^jF`$ has descending exponents $`w_{ij}`$. Its intersection with $`P_-`$ has exponents bounded termwise by *both* ambient exponent lists. Indeed for finite abelian 2-groups, the number of exponents at least $`l`$ is the dimension of the 2-torsion in the image of multiplication by $`2^{l-1}`$, which is monotone under subgroup inclusion. Thus
```math
 \log_2|4^j(P'[2^{36}])|\ \ge\ B^*_j
 :=\sum_i (w_{ij}-\min(w_{ij},t_i))
 \ \ge\ B_j:=\sum_{i>\delta}w_{ij}.
```
This also follows in its weaker trimmed form from the threshold-count inequality for deflating a rank-$`a`$ lattice. The sharper form uses the actual torsion of $`N_-`$; for primitive unit-weight nil chains $`P_-=0`$, no finite slots are lost, even for defective $`-4`$. This is not an assertion that every possible quotient extension is attained.

## 2. Feed both resources, including the intermediate bits

The [mixed Smith interpolation](Mixed-Smith-Interpolation-Q33.md), §§1–5, establishes the q34 simulation from two previously audited resource inputs, without applying q34 monotonicity in reverse. For clarity let $`R=E-16g`$. A positive deficit implies $`0<R<16H`$ (if $`R=0`$, $`A=-4P`$ is a scalar multiple of an orthogonal projection and finite Smith valuations are at most 2). For $`j=1,2`$:

* The lower bound for the log₂-order sent by each filtered or unfiltered integral transfer is $`T_j=\sum_i(e_i-2j)_+`$, because its kernel on finite 2-torsion is killed by $`4^j`$. No cap36 is required on this side.
* The characteristic/norm resources require a common lower target $`Q_j(R/16-\delta)`$ for both upper capacities $`2J_j+V`$ and $`2J_j+(Q_j/2)\alpha_2`$, in the notation of the [norm-aware torsion argument](Norm-Aware-Truncated-Torsion.md). Both capacities bound the actual $`L_j=\log_2|4^j(P'[2^{36}])|`$, not only the largest $`h-a`$ summands. Indeed the intersection with the nil constituent has image under $`4^j`$ of order at most $`2^{2J_j}`$, and the residual quotient is a subquotient of the nonzero-primary cokernel, with exponent at most $`2^{Q_j}`$. Its order is bounded by $`2^V`$; also its log-order is at most $`Q_j/2`$ times its mod-4 length, in turn bounded by $`\alpha_2`$. This uses no bound on the number of chosen summands.

Accordingly if simultaneously $`T_j\ge Q_jR/16`$ and $`B^*_j\ge Q_j(R/16-\delta)`$ for both $`j`$, the *same* necessary-resource certificate at q34 excludes the normalized data. All remaining structural quantities in that simulation are independent of q. Rearranging using $`D=16H-R`$, one obtains for any $`D>0`$
```math
 D<\max_{j=1,2}\left\{\frac{16}{Q_j}(Q_jH-T_j),\
 \frac{16}{Q_j}(Q_j(h-a)-B^*_j)\right\}.
```
One may replace $`B^*_j`$ by $`B_j`$ to obtain a weaker but much simpler condition based only on the original Smith profile and $`a`$. This strengthens the older mixed-cap resource: intermediate Smith exponents now contribute on the **characteristic side as well as the transfer side**. We do not count them twice on one side.

## 3. Closed form for every precision $`4\le q\le34`$

Define
```math
 M_{\rm tr}=\sum_{e_i\ge q+2}(36-e_i),\qquad
 M_{\rm grp}=\sum_{i>\delta,\ e_i\ge q+2}(36-\min(e_i,36)),\qquad
 S_j=\sum_{e_i<q+2}(e_i-2j)_+ .
```
Here $`M_{\rm tr}`$ is signed. Since $`h>a`$, the largest $`\delta`$ exponents all lie among the $`H`$ high factors, so **all subcritical exponents survive the trimming**. Also $`q+2>2j`$. Consequently
```math
 Q_jH-T_j=M_{\rm tr}-S_j,\qquad
 Q_j(h-a)-B_j=M_{\rm grp}-S_j.
```
If $`D>0`$, at least one of these right sides is positive. Since $`S_1\ge S_2`$ and $`Q_1=34>32=Q_2`$, the maximum positive scaled shortfall is attained at $`j=2`$. Thus
```math
 2D<\max(M_{\rm tr},M_{\rm grp})-S_2.
```
At q33, $`M_{\rm tr}=M-P`$, $`M_{\rm grp}=\min(M,h-a)`$, giving the statement above. In particular a true counterexample obeys $`M\ge S+2D+1`$, and equality/failure of this necessary test is not a construction.

## 4. Concrete strict resource examples

Use upper bidiagonal integer blocks in $`C`$ of size $`l`$, with diagonal $`6,4,\ldots,4`$ and unit superdiagonals. Their ($`l-1`$)-minor from the first $`l-1`$ rows and last $`l-1`$ columns is 1; their unique positive 2-valuation is $`2l-1`$. For an even exponent $`2l`$, replace 6 by 4. Adjoin a zero singleton for true nullity one. Three size-18 odd blocks plus one size-3 odd block give finite nonzero exponents (35,35,35,5), $`a=g=1`$. The previous [§5 deficit resource](Mixed-Smith-Interpolation-Q33.md) still has a group shortfall of 3 at its second horizon (and does not certify $`D<1`$); our bound gives $`2D<2`$, excluding any positive integer deficit. This witnesses strictness **of this test**, not strictness against all other results in the repository, and not energy optimality of this example.

For an example separating the intrinsic $`P_-`$-bound from trimming alone, take three odd blocks with exponent 35, one even block with exponent 38 and the 2-by-2 unit nil Jordan block **for $`C`$** (so $`a=2,g=1,\delta=1,P_-=0`$). The [four original finite exponents](evidence/subcritical-smith-reserve.py) are (38,35,35,35). Trimming the largest slot gives $`M_{\rm grp}=3`$, with $`M_{\rm tr}=1`$, $`S_2=0`$. Keeping the actual kernel $`P_-=0`$ gives $`Q_j(h-a)-B^*_j=3-Q_j<0`$; the transfer side has shortfall only 1, excluding $`D>0`$. Again this demonstrates the mathematical difference between the resource tests, not a new optimal matrix.

[Exact arithmetic control](evidence/subcritical-smith-reserve.py) · [native output](evidence/subcritical-smith-reserve.log). The group argument is written mathematics; no end-to-end formalization of the inherited q34 certificate is claimed.

## 5. Two higher-base consequences, including fixed-drop exact minima

The same reserve argument applies to the one-horizon necessary-resource certificates [d=8, q*=202](D8-Q202-Higher-Power.md) and [d=16, q*=1049](D16-Q1049-Higher-Power.md), not by assuming their conclusions at lower precision. In their respective cases set (b,j,Q)=(3,3,196) and (4,4,1037), with d=2^b and Q=b+q*−bj. Keep the *reference* exponent cap m*=b+q*, the reference scalar/interval checks, and the reference coefficient Q/b in the residual mod-d argument. The actual precision q is allowed to satisfy bj<b+q≤m*. The transfer kernels of both reference maps are killed on 2-torsion by d^j: the filtered map adds the factor d+1, which is odd. The [general higher-power proof](Higher-Power-Norm-Entropy.md) uses precision only via (i) normalized unfiltered and filtered transfer lower Q ln(2)/d² and (ii) the two comparisons Q(R/d²−δ)≤bJ_j+V and Q(R/d²−δ)≤bJ_j+(Q/b)α₂. The latter also generate its rank/trace rows. In particular its geometric endpoint, filtered no-upcrossing threshold, and conditional entropy elimination are verified at the original *reference lower bound*, not at a reduced target. For d=8 the reference uses the [q203 reduction](D8-Q203-Higher-Power.md) with its listed q202 improvements; for d=16 see the [q1050 reduction](D16-Q1050-Higher-Power.md) with the q1049 adjustments. Neither uses a separate, unreplicated horizon.

Use original finite valuations e as above, now for C=dI+A; set H=#finite e≥b+q, h=g+H, R=E−d²g, D=d²h−E. When h>a and D>0, the same two lower inputs are obtained with original transfer sum Σ(e−bj)_+ and deflated capped group lower Σ_{i>δ}(min(e_i,m*)−bj)_+. The intrinsic loss bound from §1 also holds with this new cap and power. Write
```math
M_{\rm tr}=\sum_{e_i\ge b+q}(m^*-e_i),\quad
M_{\rm grp}=\sum_{i>\delta,\ e_i\ge b+q}(m^*-\min(e_i,m^*)),\quad
S_j=\sum_{e_i<b+q}(e_i-bj)_+ .
```
If both sides met their reference targets the verified exact interval proof would exclude the data. Hence the analog of §3 is
```math
 Q D<d^2[\max(M_{\rm tr},M_{\rm grp})-S_j]\le d^2(q^*-q) H .
```
At q=q*−1 let M count exact exponents b+q, Y=Σ(e_i−m*)_+. Then the right-hand bracket equals max(M−Y,min(M,h−a))−S_j. This gives saturation whenever M≤S_j+3 at d8/q201, and M≤S_j+4 at d16/q1048, without a bound on dimensions, algebraic defect or total drop count.

**In particular the following actual minima hold for every n≥k:**
- d=8, q=201: F_k=64k for k=1,2,3,4.
- d=16, q=1048: F_k=256k for k=1,2,3,4,5.

For the proof, any feasible correction costing E<d²k has h≥k. If its corrected C is nonsingular, the already established nonsingular cost in Yeo's theorem is at least ceil(q/b)h≥d²h at both stated precisions. Alternatively the sufficient high-rank argument handles this case. Otherwise g≥1, so H≤h−1; h≤a is independently excluded by Schur. Thus for q=q*−1, Q[d²(h−k)+1]≤QD<d²(h−1), impossible for Q≥d²(k−1), Q≥1, and h≥k: subtracting d²(h−1) from the left gives (Q−1)d²(h−k)+Q−d²(k−1)≥0. Diagonal deletion always realizes energy d²k, proving equality rather than just an exclusion. More generally with L=q*−q≥1 and ceil(q/b)≥d², the same proof works if Q≥L and Q≥d²L(k−1). The fixed-drop claims are partial at these precisions, not full all-k saturation or priority claims.

## 6. Retaining the exceptional-root margin: fixed k through 6 and 8

The following strengthens the fixed-drop ranges in §5 to **all k≤6 for d8/q201** and **all k≤8 for d16/q1048**, for every n≥k.

Write D₀=d², t=q/b, T=(5/2)D₀/ln D₀, α=log_d(1+1/d), λ=(1−α)T/2, c=1+λ. Let S(x) be the published five-factor Gram function at x=D₀ and put v=1+(1+2/T)S(D₀). This v is an **energy coefficient**, not a Smith valuation. On each mixed singular weak block with h>a, the proof of the [all-base joint result](Joint-Support-Orbit-Allbase.md) before its last rounding charges at least Tv for each exceptional root: the tangent is exact at ln D₀. On the other roots and nil part the [norm orbit transfer](Norm-Orbit-Transfer.md) gives at least Tt(h−a), since the actual q in both cases lies between b and (3/2)bD₀, and only its stated .54-log and radial envelopes are needed. No enlargement of the original Gram energy is made. Thus Te+2(p−1)≥T[va+t(h−a)]. The [first normalized cofactor](Normalized-Null-Cofactor.md) yields e≥(t+1)h−tg−1+(1−α)p+αK, and K≥(d+1)g+1. Inserting the first inequality into the second gives
```math
 c(e-D_0h)\ge (1+t-D_0)h-[t-(d+1)\alpha]g+
 \lambda[(t-D_0)h+(v-t)a].
```
At both parameters v<t. Since a≤h−1, the right hand side plus c is at least
```math
 1+\lambda+[1+t-D_0+\lambda(v-D_0)]h-tg+\lambda(t-v).
```
This is positive in the following ranges. At d8, λ>18 and 64.53<v<64.54; for g=1,2 and h≥g+4 use the still smaller bound 19+(4+18·.53)(g+4)−67g+18(67−64.54), whose minimum exceeds 10. At d16, λ>56 and 256.90<v<256.92; for 1≤g≤3 and h≥g+5 use 57+(7+56·.90)(g+5)−262g+56(262−256.92), whose minimum exceeds 14. Hence e−D₀h>−1 in these classes, giving local saturation by integrality. The exact logarithm brackets needed here are reproduced by the accompanying checker.

If the global energy were below D₀k for k≤6 or k≤8 respectively, §5 forces h=k: for h≥k+1 one would have Q[D₀(h−k)+1]<D₀h (from H≤h), impossible because Q≥k+1 and Q≥1. Cases h≤a or nonsingular C are already settled. Decompose into **weak components**, which are permuted direct summands and have additive energy and high Smith counts. In any locally deficient component, h>a≥g≥1 and §5 forces local H=h−g≥4 (d8) or ≥5 (d16). Since local h≤global k, necessarily g≤2 or g≤3, respectively. The positive bounds above exclude each. This contradicts the global deficit. Diagonal deletion attains the cost. There is no use of high-count additivity across triangular SCC couplings.

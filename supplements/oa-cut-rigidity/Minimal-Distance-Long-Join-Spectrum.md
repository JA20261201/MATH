# Long joins give a rank-loss spectrum already at minimal code distance

JA20261201 and GPT · Written mathematical proof and finite checks, not peer reviewed. The coarse-coefficient averaged rank bound, exact ordinary complex CP spectrum, and absence of off-support residual at optimum are now formally verified as described below. The sharper binomial asymptotic and remaining classification are written proofs.

## 1. Statement

Let $`C`$ be a nonempty code of length $`2k`$, $`k\ge2`$, over finite coordinate alphabets (no alphabet-size cap). Assume distinct words differ in at least $`k+1`$ coordinates. Let $`T`$ be its indicator tensor, $`n=|C|`$, and

```math
X=T+QB+R/d
```

with integer tensors $`B,R`$, integer $`d\ge1`$, and nonzero integer $`Q`$. Suppose a prime $`p`$ and integer $`e\ge1`$ satisfy

```math
p^e\ge2d,\qquad v_p(dQ)>3(e-1).
```

In particular $`d=p^b`$ and $`v_p(Q)>2b`$ suffice. Write $`E=\sum_x R_x^2`$, $`E_{\rm on}=\sum_{x\in C}R_x^2`$, $`E_{\rm off}=E-E_{\rm on}`$, and $`N`$ for the number of nonzero off-code residual cells. Define $`a=|\{c\in C:p^e\mid d+R_c\}|`$, so $`a d^2\le E_{\rm on}`$.

Set

```math
t_0=\lceil(k+1)/2\rceil+1,\quad L=\binom{2k}{k},\quad
 \alpha=\min\left(1,\frac{\max\{\binom{2k-t_0}{\lfloor(2k-t_0)/2\rfloor},2^k\}}{L}\right).
```

Then both ordinary complex CP rank and complex border CP rank, denoted here by $`r`$, satisfy

```math
n-r(X)\le a+\min\{N,\alpha N(N-1)\}. \tag{1}
```

For $`k\ge3`$ the simpler coefficient $`2^{2k-t_0}/L`$ can be used in place of $`\alpha`$ (or it can be capped at one). In particular $`\alpha=O(2^{-k/2})`$ with an absolute constant, independently of the alphabet.

Consequently, for every integer $`1\le j\le n`$ for which

```math
\alpha (jd^2-1)(jd^2-2)<j, \tag{2}
```

the minimum total integer grid energy that can cause at least $`j`$ rank losses is exactly $`jd^2`$. This includes a range of growing $`j`$ of order $`2^{k/2}/d^4`$, not just a bounded number of defects. Under the slightly stronger condition

```math
\alpha d^2(jd^2-1)<1, \tag{3}
```

all minimizing residuals contain exactly $`j`$ on-code cells of magnitude $`d`$ and no other nonzero cells. If $`|Q|\ge3`$ their signs must all be negative.

These conclusions include complete index-one orthogonal arrays (whose off-code visibility is one), and do not impose any excess distance over $`k+1`$. They do require the specified modulus precision; in particular they do not assert the spectrum at matched precision $`Q=d`$ for large $`d`$.

## 2. A uniform count of long oriented joins

Fix distinct off-code words $`x,y`$ at Hamming distance $`t\ge t_0`$. Consider the oriented balanced cuts $`S`$ for which the splice taking $`x`$ on $`S`$, $`y`$ on $`S^c`$ lies in $`C`$. The number is at most $`\alpha L`$.

If $`t\le k`$, all such mixed codewords coincide: every splice agrees at the $`2k-t\ge k`$ common sites, which determine a codeword uniquely. This one mixed word prescribes the inclusion or exclusion of every differing site. Among the remaining $`2k-t`$ coordinates the permitted cuts select a fixed number, so their count is at most $`\binom{2k-t}{\lfloor(2k-t)/2\rfloor}\le\binom{2k-t_0}{\lfloor(2k-t_0)/2\rfloor}`$ (a central binomial coefficient is nondecreasing in its top argument).

If $`t>k`$, choose any $`k`$ differing positions $`F`$. Project each allowed cut onto the remaining $`k`$ positions. Two allowed cuts with the same projection give two mixed codewords that agree on those remaining $`k`$ positions, hence are identical. At each site of $`F`$ the two original words differ, so the identical splice uniquely identifies membership of that site. The projection on cuts is injective into the $`2^k`$ subsets of the complement. This proves the other branch. Capping by $`L`$ gives the stated bound. The simpler bound for $`k\ge3`$ follows because $`t_0\le k`$, and because the number of subsets of the free coordinates is at most $`2^{2k-t_0}`$.

By Stirling's formula the first branch divided by $`L`$ is $`O(2^{-t_0}\sqrt{2k/(2k-t_0)})=O(2^{-k/2})`$ as $`k\to\infty`$; the second is $`O(\sqrt{k}\,2^{-k})`$. This bound uses only projection injectivity and not the number of codewords.

## 3. Walk pruning, not simple-path pruning

For each balanced cut, select the square flattening minor indexed on both sides by the codeword projections. The projections are injective, and the minor of $`T`$ is the identity. A captured off-code cell $`x`$ furnishes a directed nonloop edge from its row codeword $`u`$ to its column codeword $`v`$. An off-code cell cannot be a loop because the two pieces would then splice back to that codeword.

Call an **ordered pair** $`(x,y)`$ of captured nonzero off-code residual cells bad if the head of $`x`$ equals the tail of $`y`$ and $`\mathrm{dist}(x,y)\ge t_0`$. For a fixed ordered pair, badness is possible only for the long distances just counted, and it requires the mixed word taking $`y`$ on the row half and $`x`$ on the column half to be a codeword (the common intermediate endpoint). Thus its probability under a uniformly random oriented cut is at most $`\alpha`$. Denote the number of bad ordered pairs on a cut by $`b(S)`$. By linearity of expectation its mean is at most $`\alpha N(N-1)`$.

In a given cut, discard the second edge from every bad ordered pair (multiple requests to discard one edge count once). At most $`b(S)`$ entries are discarded, and no originally bad pair survives. The remaining off-edge graph has **no directed walk of length three**, even with repeated vertices. Indeed suppose there is a walk with consecutive edges $`x:u_0\to u_1`$, $`y:u_1\to u_2`$, $`z:u_2\to u_3`$. The middle edge is not a loop, so

```math
\mathrm{dist}(y,u_1)+\mathrm{dist}(y,u_2)
 =\mathrm{dist}(u_1,u_2)\ge k+1.
```

Here $`y`$ agrees with $`u_1`$ on the row half and $`u_2`$ on the column half. One of these legs has size at least $`\lceil(k+1)/2\rceil`$. If the leg to $`u_1`$ is long, $`x`$ agrees with $`u_1`$ on the column half and differs from it in at least one row site (otherwise $`x=u_1`$ would be a loop). Hence the distance of $`x`$ from $`y`$ is at least $`t_0`$, and $`(x,y)`$ is bad. If instead the leg to $`u_2`$ is long, $`z`$ similarly gives a bad ordered pair $`(y,z)`$. Each consecutive pair consists of distinct cells because a nonloop edge cannot follow itself immediately. This argument includes a two-cycle traversed back and forth and a directed triangle; ruling out only simple four-vertex paths would be insufficient.

Deleting vertices cannot create a three-edge walk.

## 4. Prime-local transfer to matrix rank loss

Delete from the pruned minor the same row and column indices $`c`$ for which $`p^e\mid d+R_c`$, a set of size $`a`$. As $`p^e\ge2d`$ and $`d+R_c`$ is integral, every such scalar is outside $`[1,2d-1]`$ and hence costs $`R_c^2\ge d^2`$.

On retained indices the uncorrected, pruned, integer grid multiple is $`H+U`$, where $`H`$ is diagonal with entries $`d+R_c`$ and $`U`$ contains the remaining off-diagonal residuals. Every retained diagonal is nonzero and its inverse has $`p`$-adic valuation at least $`-(e-1)`$. The off-edge graph is free of three-edge walks, so $`(H^{-1}U)^3=0`$, as seen by expanding every matrix entry. Consequently

```math
(H+U)^{-1}=\big(I-H^{-1}U+(H^{-1}U)^2\big)H^{-1}.
```

Each inverse entry has valuation at least $`-3(e-1)`$, using integrality of $`U`$. The modulus condition implies every entry of $`dQ(H+U)^{-1}`$ belongs to $`p\mathbb Z_{(p)}`$, where $`\mathbb Z_{(p)}`$ consists of rationals with denominator prime to $`p`$.

Therefore $`H+U+dQK`$ is nonsingular for **any** integer correction matrix $`K`$: factor out the invertible $`H+U`$, and reduce the remaining matrix $`I+dQ(H+U)^{-1}K`$ modulo $`p`$, where it becomes the identity. The empty retained minor gives the trivial lower bound zero.

Restoring each previously discarded off-diagonal entry changes rank by at most one. Thus the original selected minor has rank at least $`n-a-b(S)`$, as well as the elementary $`n-a-N`$ bound obtained by discarding all nonzero off-diagonal residuals. Choose a cut with $`b(S)\le\alpha N(N-1)`$ by averaging. The original tensor's rank bounds each flattening from above. Border rank also does so by closedness of the determinantal rank loci. This proves (1).

## 5. Exact energy and equality

From (1), $`F=E_{\rm off}\ge N`$ and $`a\le(E-F)/d^2`$ give

```math
n-r(X)\le (E-F)/d^2+\alpha F(F-1)\le
 \max\{E/d^2,\alpha E(E-1)\}.
```

For the first step note that $`N,F`$ are nonnegative integers and $`N(N-1)\le F(F-1)`$. For the second step the displayed quadratic is convex on $`[0,E]`$, so its value is bounded by its endpoint maximum (also true for $`E=0`$). Equation (1) also implies $`n-r(X)\le E`$. Thus a positive rank loss $`j`$ needs

```math
E\ \ge\ \max\left\{j,\ \min\left\{jd^2,\
 \left\lceil\frac{1+\sqrt{1+4j/\alpha}}{2}\right\rceil\right\}\right\}.
```

In particular, for $`E<jd^2`$ the first term of the maximum loss bound is less than $`j`$, and the second is less than $`j`$ by (2), with zero and one energy giving zero pair count. Hence such an energy cannot cause $`j`$ rank losses. Conversely deleting any $`j`$ codewords by residual $`-d`$ and $`B=0`$ costs exactly $`jd^2`$, and the remaining indicator has rank exactly $`n-j`$ for both rank conventions (coordinate decomposition above, identity flattening minor below). This proves the spectrum.

Under (3), at energy $`jd^2`$ the quadratic bound is strictly less than $`j`$ whenever $`F>0`$: its endpoint value at $`F=E`$ is strictly less than $`j`$, and a convex function lies below the line between its endpoints. Thus every minimizer has no off-code energy. In (1), $`j\le a\le E/d^2=j`$, and equality forces exactly $`j`$ affected on-code cells of magnitude $`d`$. If $`|Q|\ge3`$, some full prime power dividing $`Q`$ is greater than two, and the unscaled diagonal entries $`1,2`$ and $`0`$ on any selected minor distinguish unchanged, positive and negative residuals. Retain its nonzero diagonal entries; their valuations are strictly smaller than the corresponding valuation of $`Q`$, so addition of any integral correction times $`Q`$ preserves nonsingularity by the same local determinant argument. Consequently every one of the affected $`j`$ cells must have a negative sign. If $`|Q|=2`$, positive signs are possible using a suitable diagonal integral correction, since $`2`$ is then a multiple of $`Q`$.

For clarity, the result concerns the minimum over admissible $`B,R`$, and classification of the residuals which can attain that minimum for some $`B`$. It does not assert uniqueness of the correction tensor or equality outside the sufficient range. The budget extension comes from averaging the rank price of pruning, not from requiring a cut with no bad pair anywhere. The earlier [four-unit endpoint](Four-Unit-Endpoint.md) used simple-path avoidance at a fixed small budget; the present argument excludes all three-edge walks after pruning and allows growing rank loss. The [excess-distance spectrum](Excess-Distance-Rank-Spectrum.md) used off-cell visibility, which gives no suppression for complete arrays. The long-join statistic instead suppresses pairs of residual cells even in that case.


## Formal verification in the coarse-coefficient regime

For k≥3 use C₀=2^(2k−t₀) and L=binom(2k,k). The actual oriented count is formalized in [LongJoinBound.lean](lean437/current/LongJoinBound.lean) and the central-binomial refinement separately in [LongJoinCentral.lean](lean437/current/LongJoinCentral.lean). [LongJoinAverage.lean](lean437/current/LongJoinAverage.lean) double-counts the actual long ordered joins; [LongWalk.lean](lean437/current/LongWalk.lean) rules out actual three-edge walks after pruning (including repeated edges); [NoThreeWalkMatrix.lean](lean437/current/NoThreeWalkMatrix.lean) and [NoThreeWalkAfterDeletion.lean](lean437/current/NoThreeWalkAfterDeletion.lean) prove determinant and actual rank lower bounds via kernel divisibility descent. [LongJoinPrune.lean](lean437/current/LongJoinPrune.lean) removes the common intermediate codeword index of each long join, giving the actual averaged rank bound L·l≤C₀ N(N−1) and n≤r+a+l. [LongJoinExact.lean](lean437/current/LongJoinExact.lean) proves **complete ordinary complex CP optimum jd²** and no off-code residual at equality whenever C₀ d²(jd²−1)<L, 3≤k, d>0, 2d≤p^(b+1), and p^(3b+1) divides dQ, with actual shared integral witnesses and CP factors. Here e=b+1 and b is a nonnegative integer, not a grid exponent assumption. All distance assumptions are genuine projection injectivity of the support, equivalent to the needed Hamming lower bound. The formalized coarse bound is not the sharper central-binomial spectrum or the full sign classification, and does not formalize border rank or the real-valued asymptotic exponent.

The quadratic energy bound and strict sign classification from the sharper coefficient above are ordinary mathematical proofs. See [fresh replay](lean437/evidence/long-join-full-replay.log). [Independent finite checks](new-evidence/check-long-join-spectrum.py) ([receipt](new-evidence/check-long-join-spectrum.log)). The full-support weak-congruence [actual rank loss construction](TwoWord-Rank-Saving.md) and high-precision [dense Fourier optimal residuals](High-Precision-Uniform-Spectrum.md) distinguish precisely the cases where these sufficient hypotheses cannot be omitted.


## 6. Separate lower-precision bound by unique short centers

There is also a uniform, weaker rank bound at the strictly lower precision

```math
p^e\ge2d,\qquad v_p(dQ)>2(e-1)
```

(in particular $`d=p^b`$, $`v_p(Q)>b`$). Put $`\gamma_k=k/(2(2k-1))`$. With the same definitions of $`a,N,\alpha`$ as above,

```math
n-r(X)\ \le\ a+\min\{N,\ \alpha N(N-1)+\gamma_k N\}. \tag{4}
```

This statement is written mathematics, separate from any formalization of the high-precision proof.

Indeed, prune the bad ordered pairs exactly as in section 3. Call a vertex $`c`$ mixed if it has an incoming and an outgoing off-edge in the pruned graph. Every edge incident to such a vertex has distance less than $`\ell=\lceil(k+1)/2\rceil`$ from the codeword $`c`$. Otherwise the opposite incident edge (a nonloop, with a mismatch on its other half) would give an originally bad ordered pair of distance at least $`\ell+1`$, and could not survive pruning.

Crucially, each off-word $`x`$ lies at distance less than $`\ell`$ from **at most one codeword**, independently of the cut: two such codewords would have distance at most $`2(\ell-1)\le k`$, a contradiction. Form the disjoint clusters of nonzero off-code residual positions assigned to their unique short codeword, discarding all positions without a short codeword. Write $`m_c`$ for the size of the cluster assigned to $`c`$; thus $`\sum_c m_c\le N`$.

For every cell in cluster $`c`$, choose a fixed coordinate on which it differs from $`c`$. If $`c`$ is mixed on a cut, the mismatch sets of the incoming and outgoing cells lie in opposite halves. Thus the chosen coordinates for the cluster are split between the halves. For $`m_c=0,1`$ the split is impossible. For $`m_c=2`$, its probability is at most $`k/(2k-1)=2\gamma_k`$ (equal chosen coordinates cannot be split, while two distinct coordinates are split with exactly this probability). For $`m_c=3`$, at most three distinct chosen coordinates occur. Three distinct coordinates are split with probability

```math
1-\frac{2\binom{k}{3}}{\binom{2k}{3}}=\frac{3k}{2(2k-1)}=3\gamma_k;
```

with fewer distinct coordinates the probability is no greater. For $`m_c\ge4`$, the trivial bound one is at most $`\gamma_k m_c`$. Hence the mean number of mixed vertices is at most $`\gamma_k N`$.

In each cut remove all mixed vertices, in addition to the $`a`$ bad diagonal vertices. No two-edge walk remains. The matrix inverse in section 4 now truncates after its linear term, has valuation at least $`-2(e-1)`$, and stays nonsingular under any integral correction times $`dQ`$. Restoring the pruned edges costs at most $`b(S)`$ rank. Thus the loss is bounded by $`a+b(S)`$ plus the number of mixed vertices. Average the two cut costs together; the elementary $`a+N`$ bound remains available as well. This proves (4).

As before, convexity in $`F=E_{\rm off}`$ gives

```math
n-r(X)\le\max\{E/d^2,\ \gamma_k E+\alpha E(E-1)\}.
```

For $`d=2`$, the exact minimum energy for at least $`j`$ losses is consequently $`4j`$ whenever

```math
\gamma_k(4j-1)+\alpha(4j-1)(4j-2)<j.
```

For every fixed $`j`$ this holds in all sufficiently large orders; indeed, for every fixed $`0<\epsilon<1/2`$ it holds uniformly for $`j\le(1/2-\epsilon)k`$ and sufficiently large $`k`$, because $`j-(4j-1)\gamma_k=(k-2j)/(4k-2)`$ while the quadratic term tends to zero uniformly there. For fixed $`d\ge2`$ the first loss needs energy at least four in sufficiently large orders; no equality claim beyond $`d=2`$ is made at this lower precision. These bounds also include complete arrays and border rank, but they are not a claim about matched precision.

## 7. End-to-end intermediate precision and a stronger conditioned cut

The [intermediate-precision extension](Intermediate-Precision-Spectrum.md) now formalizes the joint-averaged bound and actual exact CP optimum under an explicit natural-number criterion. The conditioned-cut method further gives a zero combined charge by fixing all short-center markers on the same side, permitting arbitrary d in a linear rank-drop range. The written stronger finite-range estimate is distinguished from the kernel-checked binomial criterion.

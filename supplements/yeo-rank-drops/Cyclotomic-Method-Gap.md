# Positive-gap obstruction for cyclotomic-only positive-log pointwise method

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This is a limitation of a defined proof technique, NOT a counterexample to any rank conjecture or a general limitation on arithmetic methods.

Fix integer d≥2. Consider inequalities
ln|d+z| + α ln|z|² + Σ_{m∈F} w_m ln|Φ_m(z)|² ≤ β |z|²
holding for all complex z except zero, −d, and roots of factors used. Here F is any finite set of positive integers, Φ_m monic cyclotomic polynomial, α≥0 and w_m≥0. The finite family and coefficients may vary. Then there is a strictly positive gap between ln d and the infimum of achievable β in this class. In particular no sequence of such inequalities attains or approaches β=ln d. This does not rule out per-factor gains using nonzero constants, valuation information, nonlocal root constraints, other auxiliary functions or other proof methods.

Proof. On the complex unit circle, the normalized angular mean of ln|d+z| is ln d, by the convergent power series for ln|1+z/d| (all nonconstant Fourier terms integrate to zero). For each Φ_m the angular mean of ln|Φ_m(z)|² is zero: factor Φ_m into its unit-circle roots, and each term log|e^{iθ}−ζ| has integrable logarithmic singularity and angular mean zero (Jensen's elementary formula, or the standard integral of ln|2 sin(θ/2)|). The α ln|z|² term is identically zero. Thus every feasible β≥ln d.

Suppose toward contradiction a sequence of feasible inequalities has β_n→ln d. Extend each coefficient sequence by zeros outside its finite support. Evaluate at z=3, which is not any excluded point. Since every cyclotomic root has unit modulus,
|Φ_m(3)|=∏_{ζ primitive m}|3−ζ|≥2^{φ(m)}.
All log terms there are nonnegative, so bounded β_n implies a uniform finite bound C_0 on α_n and M on Σ_m w_{m,n} φ(m): for example α_n ln9≤9 sup β_n and 2 ln2 Σ_m w_{m,n}φ(m)≤9 sup β_n. (Discard the positive base ln(d+3).)

For each fixed m, w_{m,n}→0. Otherwise along a subsequence w_{m,n}≥ε>0. Choose a root ζ of Φ_m. On a fixed sufficiently short angular arc around ζ, excluding ζ itself, log|Φ_m(z)|²≤−K for an arbitrarily large fixed K. Every other cyclotomic log term is bounded above by 2 φ(l) ln2 on the unit circle, so their total weighted contribution is at most 2M ln2; base term at most ln(d+1), α term zero. Choose K so ln(d+1)+2M ln2−εK<ln d−1. Then the total numerator on that arc is ≤ln d−1, while on the entire circle it is ≤β_n except a finite set of measure zero. Its angular mean is exactly ln d, so if the arc has normalized measure δ>0,
ln d≤δ(ln d−1)+(1−δ)β_n.
The right side tends to ln d−δ, contradiction. This establishes convergence to zero for every fixed m.

For a fixed real r∈(0,1), prove that ln|Φ_m(r)|²/φ(m)→0 as m→∞. Expand each root term by the absolutely convergent series
ln|1−rζ^{-1}|=−Σ_{k≥1} r^k Re(ζ^{-k})/k.
The sum over primitive roots is the real Ramanujan sum c_m(k), with formula c_m(k)=Σ_{l|gcd(m,k)} l μ(m/l) by elementary Möbius inversion of the sum over all m-th roots. Thus |c_m(k)|≤Σ_{l|k} l≤ k τ(k), independent of m, and Σ r^k τ(k) converges (τ(k)≤k). It follows that |ln|Φ_m(r)|²|≤C_r, uniformly in m. Also φ(m)→∞; for example φ(m)≥√(m/2), by multiplying φ(p^a)/p^{a/2}≥1 for odd primes and ≥1/√2 for the possible factor p=2. This proves the normalized convergence.

The total weighted cyclotomic potential at r tends to zero: its absolute value is at most
Σ_m w_{m,n} φ(m) · |ln|Φ_m(r)|²|/φ(m).
For finitely many low m the coefficients tend to zero as just proved. The high-m tail has absolute value at most M times a quantity tending to zero as the cutoff increases, by normalized convergence. This is a direct dominated-tail argument, valid for varying finite support.

Finally choose a fixed r∈(0,1) sufficiently close to 1 that ln(d+r)+C_0 ln(r²)>ln d; possible since its limit at r→1− is ln(d+1). Since α_n≤C_0 and ln(r²)<0, the left numerator evaluated at r has limit inferior at least ln(d+r)+C_0 ln(r²)>ln d, whereas its required upper β_n r² tends to r² ln d<ln d. Contradiction.

This establishes a strictly positive gap for the entire variable finite cyclotomic-only, nonnegative-coefficient pointwise class. It motivates using arithmetic information, such as the constant-term gain in the [bounded-orbit-degree result](Bounded-Orbit-Threshold.md), instead of expecting further tuning of this particular pointwise method to attain the ideal d4 q32. It gives no explicit size of the gap and no limitation on mathematical proofs beyond this specified technique.

# An unconditional exterior-circle charge for every semisimple quarter-shift

JA20261201 and GPT. Written proof with exact scalar checks; not independently peer reviewed.

Use the notation of [the cross-energy Gram charge](Cross-Energy-Gram-Charge.md), with arbitrary semisimple multiplicity s, P the product of positive Gram eigenvalues, and B=w−sF(16)−.4591 ln P. Let p be the even-constant part of the nonzero residual spectrum, m its degree, α the valuation of its constant and V the valuation at −4. Then, **without a bound on B or any of the root moduli**,
```
B ≥ .928 ‖U‖² + 1.08 ln 2 · α,
V ≤ 2.074m + 2B − 1.16 ln 2 · α − 1.818 ‖U‖².
```
The norms of U here are Frobenius norms. The inequalities are separate, not additive. One may enlarge m to the full nonzero residual degree in the upper bound.

**Angular witness with bounded slope.** Write u=ln⁺|z|², let k=167/200, x₁=k+.76=1.595, and let T(u)=x₁−1−.76 ln x₁+k(u−ln x₁) be the tangent to exp(u)−1−.76u at ln x₁. Set φ(u)=max(.54u,T(u)). This convex nondecreasing function is zero at 0 (T(0)=x₁−1−x₁ ln x₁<0), and is everywhere at most h(u)=max(.54u,exp(u)−1−.76u). Its slopes are at most .835.

Let A(z) be the [cycle-69 auxiliary polynomial](Cyclotomic-Orbit-Allocation.md), of degree 434 with leading coefficient of absolute value 1, and M(r)=max log₂|A(z)|/288 on |z|=r. The audited circle bounds are M(1)≤1194/576 and M(4/3)≤1360/576.
* For r≤1 the first bound suffices. For 1≤r≤4/3, log-radius convexity and φ(u)≥.54u suffice: both endpoints satisfy M−2−(1.08−.58)u<.074.
* For r≥4/3 apply the disk maximum modulus principle to the reversed polynomial z^434 A(1/z) on |z|≤3/4. Thus M(r)≤1360/576+(434/288)log₂(r/(4/3)). This affine upper bound in u=ln r² has slope (434/288)/(2 ln2)<2k−.58. At r=4/3 it is strictly below 2+2T(ln(16/9))−.58 ln(16/9)+.074; so the same upper bound holds at every larger radius. In particular there is no need for a root radius cutoff.

Summing the angular inequality on the roots of p (all extra cyclotomic resultants nonzero integers, with repetitions allowed) gives V≤2.074m+2Σφ(u)−1.16 ln2·α.

**Gram transfer.** F(x)≥φ(ln⁺x) on the positive real axis with the original patched value at 1. For x≥16, convexity of F and the Lipschitz constant k give F(x)−φ(ln x)≥F(16)−φ(ln16)+(F′(16)−k/16)(x−16). The last slope exceeds .909. Transfer the φ sum to eigenvalue log moduli by clipped weak log-majorization, retaining the linear excess on the s largest Gram eigenvalues only. Their individual values are ≥16 and their sum exceeds 16s by at least ‖U‖² by Ky Fan for AAᵀ. Thus B≥Σφ(u)+.909‖U‖², proving the second inequality. Using only .54u for φ instead gives F′(16)−.54/16>.928 for the first. Odd-constant roots that are omitted have nonnegative cost.

[Exact new rational comparisons](evidence/unconditional-orbit.py) · [native receipt](evidence/unconditional-orbit.log). The two input circle certificates are unchanged.

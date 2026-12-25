# Bounded-orbit entropy criterion without Gram-invariant zero

JA20261201 and GPT · 25 December 2026 · Independently audited written theorem, not peer reviewed or Lean formalized. No priority claim. Existing Bounded-Orbit-Threshold §4 gives degree ≤72 with Gram-invariant zero (or semisimple zero), and Norm-Aware-Truncated-Torsion improves that class to arbitrary degree. New claim is specifically a different sufficient condition requiring no assumption on zero-primary geometry, nilpotency, dimensions, or lattice alignment.

Let A integral, d=4, C=4I+A, E=||A||², h count SNF factors divisible by 2^(q+2) including zeros; a alg multiplicity −4, H=h−a. Let J rank on generalized zero-primary; retained residual factors p monic irreducible with even constant, excluding X and X+4, with multiplicities e_p. If H≤0 Schur suffices. Otherwise:

**Theorem.** Suppose each retained p either has ν₂p(−4)≤2 deg p, or log|p(0)|≥(29/200) deg p. Then E≥14a+(q/2)H. Thus at q≥33, H≥4a suffices for E≥16h. At q≥32, a=0 suffices for this argument; the nonsingular corrected case a=0 was already proved more generally by Yeo, so the distinct new use is a>0. The condition covers all even-constant residual irreducibles of degree at most 9: those with ν₂p(−4)≤1 are immediate, otherwise 4|p(0) and ln4>.29·9/2. No Gram-invariance assumption. Use exact group budget qH≤2J+Σe_pν₂p(−4) from Nilpotent-Primary-Subclasses §A (no need to reuse specialized invariant-factor bound).

## Entropy allocation over all nonzero roots

Let positive Gram eigenvalues x_i=σ_i(A)^2, u=rank A. The proof in Nilpotent-Primary-Subclasses §D establishes w=E−u≥Σ_i φ(ln⁺x_i), φ(y)=exp(y)−1−Ky, K=1/(2ln2), y≥0. Reproduce: the products of positive x_i and of |x_i−1| for positive x_i≠1 are positive integers by stripping zero and unit roots from the monic Gram characteristic polynomial. For x≠1 define g=x−1−αln x−γln|x−1|, with α=1/(4ln2)+1/4, γ=1/(4ln2)−1/4. On 0<x<1 it is strictly convex and has minimum 0 at x=1/2, and for x>1 g≥x−1−Kln x. Set g(1)=0. Summed log gain nonnegative, yielding the claimed bound. For all nonzero eigenvalues λ_i of A with algebraic multiplicity, take y_i=ln⁺|λ_i|². Exterior power spectral radius ≤ norm gives for each k≤#nonzero roots the largest k ordinary log eigenvalue moduli sum ≤ largest k singular logs sum (squared moduli). Clipping at zero preserves weak majorization: sum of largest k clipped logs = max over j≤k of sum largest j unclipped, both sides padded by zero. Standard convex increasing weak majorization for φ(0)=0 (or representation as positive linear term plus nonnegative integral of positive-part tangents) gives Σ_i φ(ln⁺ x_i)≥Σ_i φ(y_i). Since u=J+#nonzero roots, E≥J+Σ_i G(|λ_i|²), where G(x)=1 for 0<x≤1, and x−Kln x for x≥1. Importantly G(16)=16−K ln16=14 exactly. This is energy of original integral A; no projection norm assertion. Discard odd residual contributions (G≥1) to obtain E≥14a+J+Σ_p e_pΣroots G.

## Weighted AM-GM helper

For z∈C with p(z)=0, set x=|z|² and u=|4+z|²,v=|1−z|². Neither is zero. Identity u+4v=20+5x. Weighted AMGM for six copies of u/6 and one copy of 4v gives u^6 v ≤ ((120+30x)/7)^7/24. (Equivalently maximize u^6v with fixed u+4v). Then log₂|4+z|+(1/6)log₂|1−z|≤B(x)=[7ln((120+30x)/7)−ln24]/(12ln2).

Claim B(x)−2G(x)+ln x<29/100 for x>0. For x≤1 this is increasing, so maximum at 1. For x≥1 let F=B−2x+(1+1/ln2)ln x. F strictly concave, F'=7/[12ln2(4+x)]−2+(1+1/ln2)/x. Unique maximum in [33/25,133/100], because derivative respectively in (.008,.009) and (−.006,−.005); F(33/25)<.288. Concave tangent gives max≤.288+.009·.01<.29. Rigorous rational bounds via atanh series below. This avoids interval checker and all nonradial box work.

Summing over roots, |p(1)| is nonzero integer (p≠X−1), Σln x=2ln|p(0)|. Thus ν₂p(−4)≤log₂|p(−4)|<2Σ G+(.29)deg p−2ln|p(0)|. If ν₂p(−4)≤2deg p, use G≥1 directly; otherwise the hypothesis cancels the final two terms. Hence each residual factor pays at least its entire valuation budget through 2Σ G. Combine group and energy: qH≤2(J+Σ e_pΣG)≤2(E−14a). QED.

## Exact log verification

For positive rational r, scale by integer power 2 to get 1≤t≤2. For t∈[1,2], y=(t−1)/(t+1)∈[0,1/3]; define L20(t)=2Σ_{j=0}^{19} y^(2j+1)/(2j+1). Then L20≤ln t≤L20+2*(1/3)^41/(41(1−1/9)) by geometric tail. Bound for all quantities by adding interval for scaled ln2 (sign-aware). Verified enclosures, deliberately loose:
.69314718055 < ln2 < .69314718057
3.17805383034 < ln24 < 3.17805383036
3.12676053595 < ln(798/35) < 3.12676053597
.27763173659 < ln(33/25) < .27763173661.
The last two arguments are exactly (120+30*(33/25))/7 and 33/25. Rational substitution in F' at 33/25 and 133/100 gives the bounds above; substitution in F yields F(33/25)<.288. Moreover ln4>1.386>1.305=9*.145. For the previous weaker one-log degree5 variant, G_weak(x)=x−ln x for x≥1, 1 for x≤1; Fweak=B−2x+3ln x; derivative at 1.61 positive and at 1.63 negative; ln(1689/70)<3.18339667477, ln(163/100)<.48858001483, so B(1.63)−3.22+3ln1.63<.543<.55, and |p(0)|≥4 pays 5*.55<2ln4. That weaker variant gives H≥6a; above improves to degree9/H≥4a.

## Comparison and limitations

Compare [bounded orbits](Bounded-Orbit-Threshold.md), [norm-aware torsion](Norm-Aware-Truncated-Torsion.md), [nilpotent primary subclasses](Nilpotent-Primary-Subclasses.md), [universal Mirsky bound](Universal-Mirsky-Saturation.md), [joint spectral trace](Joint-Spectral-Trace-Resource.md), and [kernel-layer curvature](Q32-Kernel-Layer-Curvature-Saturation.md). The bounded-degree 72 result applies with semisimple/Gram-invariant zero; the norm-aware theorem supersedes that geometry-restricted bound. Nilpotent-Primary-Subclasses §D proves the Gram entropy premise and allocates it to −d alone; here allocation to all nonzero orbits plus the elementary weighted norm gain is the distinct coupling. Universal Mirsky proves unconditional q≥bd²+4d and is weaker at d4. Joint spectral-trace is another weighted multi-resultant resource, not this closed-form bounded-degree criterion. Q32 kernel-layer curvature requires explicit covolume criterion, not imposed here. No claim of strict set-theoretic enlargement over every existing q33 structural exclusion: possible overlap with rank-entropy or curvature classes must be retained in release. No unrestricted q33 or new general threshold proof. Low-degree factors do not settle the arbitrarily high degree core.

[Exact rational log certificate](evidence/spectral-integral-energy.js) and [native replay receipt](evidence/spectral-integral-energy.log) verify the final .29 tangent and degree-nine bound. The prior Gram entropy itself is classical in this project; allocating it simultaneously to the full nonzero spectrum and combining the weighted resultant is the new argument. No claim of precedence over all prior work.


**Subsequent stronger allocation.** [Gram spectrum allocation](Gram-Entropy-Orbit-Allocation.md) improves the degree-nine test to degree 14, retaining the same lack of a Gram-invariance requirement.

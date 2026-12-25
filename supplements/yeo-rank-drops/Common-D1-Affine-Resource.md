# First-power common-discriminant affine rank and nil resource

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independent mathematical and outward-endpoint audits passed. This strengthens the [common discriminant powers](Common-Discriminant-Powers.md) specifically at the first power, using its stronger exact denominator square-root bound and rank gap. It gives a directly usable outer-box entropy-line predicate but does not close general q34.

## 1. Retaining both the rank gap and nil entropy

Let C=dI+A, K=ker C, P orthogonal projection, M=A+dP, R=||M||²_F>0, J=|dD_K| as in the [exact rank bridge](Kernel-Discriminant-Rank-Bridge.md). Orthogonal split K⊕V writes M=[0,U;0,X]. Normalize b1=rank X/R, η=||U||²/R, p0=rank(U|ker X)/R. Let N=X|L0 be the generalized zero-primary restriction, j0=rank N/R, v=||N||²/R.

M has rank (b1+p0)R and generalized zero-primary K⊕L0. Its nil rank is exactly (j0+p0)R: projection onto V gives rank N, and extra rank in K comes precisely from U on ker X⊂L0. Its nil energy is at most (v+η)R. Since vol(M)≥J^(−1/2) by the exact rank bridge, nil/nonnil determinant AMGM and nonnegative Bernoulli variational parameter μ give

    ln J/R ≥ t ln t + μ z − t ln(1+(exp μ−1)u),

where t=b1+p0,z=j0+p0,u=v+η≤1. This is safe if u overestimates nil energy because μ≥0. The exact determinant square-root denominator doubles the logarithmic volume loss. Endpoint cases follow from the variational bound without dividing by zero; t=0 is immediate.

Let λ=exp μ−1. Tangent the convex function t ln t at b1≥1. The result is

    ln J/R ≥ B0 + α p0,
    B0=b1 ln b1+μ j0−b1 ln(1+λ(v+η)),
    α=1+ln b1+μ−ln(1+λ(v+η)).

These are one combined lower, not yet an additional independent additive discriminant loss. In d4 the established [energy/trace row](Rank-Entropy-FM-Q35.md) (20g+x/2+v≤1−η−τ, with g,x≥0) yields u≤min(1,1−τ). Use any valid upper u_max and thus lower α0=1+ln b1+μ−ln(1+λu_max). For a=max(0,2ln d−α0), the [gluing and skew constraints](Kernel-Discriminant-Torsion-Penalty.md) imply

    B0 ≤ 2L + a p0 + η/d²,

where L=ln D1/R. For ρ≥1 set c=1+lnρ. The skew tangent gives c p0≤2L+ηρ, hence

    L ≥ (B0−η/d²−aηρ/c)/(2+2a/c).

If α0≥2ln d, dropping the nonpositive p0 term is sufficient. All replacements weaken the inequality in the correct direction; no assumption that p0 vanishes.

## 2. Exact affine line for the first unfiltered transfer

Choose anchor θ≥0, D=1+λθ. The log upper tangent gives

    ln(1+λ(v+η)) ≤ ln D−1+(1+λη)/D+λv/D.

Write c0=ln D−1+(1+λη)/D, den=2+2a/c. This yields the affine lower L≥l_j j0−l_v v+l_0, where

    l_j=μ/den,
    l_v=b1λ/(D den),
    l_0=(b1 ln b1−b1 c0−η/d²−aηρ/c)/den.

For another nonnegative variational parameter ν use the independent first-unfiltered transfer with its original unsubtracted raw upper U1raw and the nil entropy. Then

    (l_j+ν/2)j0 ≤ U1raw−req1−l_0 + l_v v + (b1/2)ln(1+(expν−1)v/A0),

where A0=1−η. A second tangent at Dν=1+(expν−1)θ' bounds the last log by ln Dν−1+1/Dν+(expν−1)v/(A0 Dν). This is a valid affine upper line for j0 as a function of v whenever the coefficient on j0 is positive. Do not also subtract the previously selected L from U1raw in this alternative line. Intersect the resulting lines with the earlier upper lines, keeping all earlier unfiltered, filtered and rank2 resources unchanged.

For interval implementation use the outward lower α at u_max and the point upper a, outward lower l_j,l_0 and upper l_v; denominator positive; j0,v nonnegative. Infeasible η=0 limit has p0=0 and the skew tangent remains valid. This is an optional line family, not a replacement for the second-transfer proof.

## 3. Exact deterministic diagnostic

[Source](evidence/q34-common-D1-affine-diagnostic.js) applies this optional line family to the prior [nested D2 predicate](Nested-Discriminant-D2.md) with an enable/disable flag. Its fixed 801 diagnostic points (one specified point plus 800 deterministic rounded samples) are converted to exact rational coordinates before any predicate is evaluated. Native Node and hosted V8 [receipt](evidence/q34-common-D1-affine-diagnostic.json) match exactly: previous predicate leaves 141 points unexcluded; added lines leave 110 unexcluded, prunes 31 additional points, and loses no previous prune. All listed rejection reasons are exact; unexcluded points are not witnesses of actual integral matrices or of full relaxation feasibility. No whole-domain solver is invoked. Source SHA-256 `aaeda0ea2fa5967c5d498fc7a930bd6f1dcffefa5eb6f6a844dd19df0978f08d`. This family is useful but insufficient by itself; do not infer unrestricted q34.

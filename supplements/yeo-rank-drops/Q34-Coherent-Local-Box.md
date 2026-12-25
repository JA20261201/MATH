# q34 coherent three-power LP: exact local-box exclusion

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently reviewed exact Farkas and interval certificates for a specified small region only, not unconditional q34. No counterexample matrix is produced. Main new contribution: the joint coherent relaxations now exclude a five-dimensional box simultaneously, irrespective of inner choices, rather than only the previous rational inner diagnostic.

## 1. Shared setup and exact point

Use d=4, R=E−16s>0,H=h−s>0 in the hypothesized case R≤16H. Normalize energy/trace/rank by R; b_j=r_j/R, r_j=rank X^j; η=||U||²/R, A0=1−η, τ=tr X/R; ℓ_j=b1−b_j, g=(a−s)/R, z_j=j0−ℓ_j=J_j/R. All three powers must refer to the same matrix and the normalized transfer requirements are q_j ln2/16 with q_j=34−2(j−1). Fix the exact rational outer center

    b1=1.117421, b2=1.075409, b3=1.045990,
    η=.048738, τ=.214839.

The LP standard form uses nonnegative inner variables. Shift the even/odd traces t_e,t_o by +1; their absolute values are bounded by respective eigen-energies and therefore at most 1. x,y are actual even/odd residual squared eigenvalue energies; m_e,m_o are degrees normalized by R; α,V are common even-factor 2-adic constant/evaluation valuations. u2,u3 are fractions of top r2,r3 singular energies of X. v0 is actual zero-primary restriction energy and v1,v2 may be the maximal sums of the relevant rank J2,J3 squared singulars of the nil restriction (upper caps for actual restriction energies). The bottom rank loss constraints A0(1−u_j)≤v0−v_(j−1) hold by restriction interlacing: the positive singular tail of X after index r_j is bounded by the nil restriction tail after J_j, because the nonnil column block has dimension equal to the nonzero eigenvalue count. For the shared group caps use E0 equal to the energy of the top m=b1−j0 singulars. The group counts and energies are

    n=(b1−j0,z3,b2−b3,b1−b2),
    E=(E0,A0u3−E0,A0(u2−u3),A0(1−u2)).

Total nil-tail energy A0−E0≤v0 by the [joint singular quota proof](Joint-Singular-Discriminant-Quotas.md). L1=ln D1/R, B=ln |4D_K|/R, p0=rank(U|ker X)/R, η0=||U|ker X||²/R are actual shared quantities. The LP slack is solely a search objective, actual matrix values use slack zero.

Primary arithmetic/trace/energy rows follow the [common higher-power constraints](Higher-Power-Norm-Entropy.md) and [rank and entropy bounds](Rank-Entropy-FM-Q35.md): true even trace coefficient .6525 on actual energy, normalized spectral scalar with auxiliary 1.38 and coefficient 1.439, joint spectral–trace coefficient tuple (4.909,7.75,5,5). See also [correlated spectral-trace resource](Q34-Correlated-Row-Integration.md). Norm-rank logarithm tangents are arbitrary positive rational anchors and do not need optimality.

## 2. Graph and first-power affine support rows

From the [graph-normalized stack](Graph-Normalized-Eta0-Stack.md), for z=1/b_j and any L>0, write

    S0=sqrt(A0(16+(A0+8τ)z)),
    S_new(h)=S0+sqrt(η(η−h))sqrt(z),
    U_j(h)≤h/32 + b_j[ln L+S_new(h)/L−1+8eη/L²
                      −(j+1)/2 ln b_j+j/2 ln A0].

Here h=η0∈[0,η] (not the Smith count in this formula), and e is safely replaced in the upper by 2.719. At arbitrary rational anchor h*<η, concavity gives

    S_new(h)≤S_new(h*) − ηsqrt(z)/(2sqrt(η(η−h*)))·(h−h*).

Both endpoints are valid; chosen L and h* need not be optimal. Graph rows replace the raw upper in the corresponding unfiltered nil entropy rules; they do not add a second stack loss.

The [doubled split discriminant](Doubled-First-Power-Discriminant.md) gives, for η0 actual and arbitrary nonnegative increments d_i with sum≤η−η0,

    −B≤p0 ln(η0/p0)+Σ n_i ln((E_i+d_i)/n_i).

For arbitrary positive λ_p,λ_i, take the affine upper

    −B≤λ_p η0−p0(1+ln λ_p)
        +(η−η0) max_i λ_i+Σ[λ_i E_i−n_i(1+ln λ_i)].

This is the implemented split dual. The common gluing upper B≤2L1+2p0 ln4+η0/16 and skew tangent p0(1+lnρ)−η0ρ≤2L1, ρ>0, are separate necessary rows. Zero-count groups are interpreted by limits. All selected multipliers and anchors are exact rationals or rigorously enclosed logarithms; they need not be optimal.

## 3. Fixed-center certificate

The [standalone static exact replay](evidence/q34-j3-fixed-point-static-replay.js) and [full 20-row Farkas certificate](evidence/q34-j3-fixed-point-farkas.json) use outward interval arithmetic at 10^9 scale. Numerical simplex is used only to select rational tangent anchors and rows, never as evidence. The exact rows are weakened by coefficient lower endpoints and RHS upper endpoints in A_i w≤c_i, w≥0. The static verifier regenerates every selected row and requires exact equality with saved integer coefficients.

The 20 nonnegative rational weights y satisfy Aᵀy≥0 (2 positive columns, 20 zero columns including the extra slack column in the count) and cᵀy<0. Thus any nonnegative vector would imply 0≤(Aᵀy)ᵀw≤cᵀy<0, contradiction. Independent rational arithmetic also sums all original certificate rows and weights directly. [Native/hosted V8 exact receipt](evidence/q34-j3-fixed-point-static-result.json) matches: 323 generated rows, 20 support rows, strict normalized negative RHS approximately −.000236532509. The exact fraction is in the JSON; no floating sign check is relied upon.

Support IDs are 1,14,15,19,21,24,27,29,34,36,37,42,43,61,217,270,316,318,320,322, representing energy, bottom nil, degree/trace, group budget, α/V, scalar/joint scalar, glue, adaptive skew, split first power and graph raw/joint transfer rows. No row depends on the optional geometric +1 fraction γ. Storage of a dummy γ=.084621 for initialization does not restrict the exclusion.

## 4. Exact robust box exclusion

The same dual weights certify a genuine five-dimensional neighborhood. For nonnegative actual variables w_i≤C_i, multiply the valid outward rows by nonnegative y. Even when some weighted left coefficients become negative after widening, we have

    cᵀy ≥ (Aᵀy)ᵀw ≥ Σ_i min(0,(Aᵀy)_i) C_i.

The strict reverse inequality excludes the box without requiring all originally zero weighted coefficients to remain nonnegative.

Finite caps: g≤1/16; x,y,v_i,m_e,m_o,p_plus,E0≤A0 (energy and degree/rank); u_i≤1; j0≤b1; shifted traces≤1+A0; η0≤η. Spectral scalar nonnegative α,V gives V≤(1.439/ln2)A0 and α≤(1.439/ln2)A0/2.76. Let L*=max(0,U1raw−req1). Integer determinant denominator and nonnegative entropy give L1≤L*, skew tangent ρ=1 gives p0≤2L*+η, gluing gives B≤2L*+4ln2(2L*+η)+η/16. All caps are enlarged at exact interval endpoints; slack zero is permitted by the use of the looser cap 1.

[Exact local-box verifier](evidence/q34-j3-local-box-certificate.js) reconstructs selected static and frozen tangent rows for outward intervals; no numerical LP is needed to check this box. Center equality to every saved row is checked. For **each of b1,b2,b3,η,τ independently within ±1/20000=.00005 of the specified center**, exact outward interval coefficients, nonnegative weights and inner upper caps certify a strictly positive robust gap. [Native/hosted V8 receipt](evidence/q34-j3-local-box-certificate.json) gives exact positive rational margin approximately .0000234924428 (six negative weighted left coefficients charged at proven upper caps). This conclusion holds for any allowed actual η0 and any γ.

The exact box/center row construction, all cap arguments, coefficient signs and rational identities passed independent mathematical and source reviews. Sources: static replay SHA-256 cc12e0acd8aeb8ed3ef9e7d366428e003485317046880f5b4af7f5697d7cace7, box verifier SHA-256 15f29b5de7ba557a50b7b359355cc12ded7f921ba4124848cb89cafd4886eb0a. Typed proof only covers this local region, leaves the remaining q34 domain open, and adds no Lean theorem objects.

## 5. Independent second fixed-outer point

The same coherent resources, including the joint-group common-power constraint and actual η0 graph stack, give a second exact Farkas exclusion at

    b1=1.098279, b2=1.071667, b3=1.047987,
    η=.051107, τ=.211231.

The [standalone static replay](evidence/q34-j3-second-point-static-replay.js) embeds the exact 19 weighted rows and checks regenerated integer coefficients and both dual products, using one positive common denominator. Its [native receipt](evidence/q34-j3-second-point-static-replay.json) agrees with independent hosted V8 on every exact field (296 generated rows, 19 positive multipliers, 2 positive and 20 zero weighted left coefficients, exact negative RHS). Approximate simplex proposal history may differ at the last floating bit and is not evidence. The exact normalized negative RHS is about −.00012065777; the full negative rational is in the receipt and embedded certificate. No selected row uses geometric +1 fraction γ, whose input is null in this diagnostic. This excludes all inner choices for the fixed outer point, not a neighborhood or any other parameter domains. Independent ordinary mathematical review of the added joint group row and exact dual replay passed. Source SHA-256 87780e516e7522b8fa7020f4d74c3712d38b108438e3d532b42047d839df7eb3. Unrestricted q34 remains open.

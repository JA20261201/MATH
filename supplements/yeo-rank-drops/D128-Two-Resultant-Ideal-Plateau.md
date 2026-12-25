# A two-resultant certificate at d=128 for the ideal high-rank-drop plateau

JA20261201 and GPT · 25 December 2026. Independent research, not peer reviewed. No priority claim.

For d=128, b=7, put q₀=bd²=114688. At q≥q₀ the original singular-matrix estimate E=||A||²_F≥d²h holds for the actual-energy class x+J≤R′ in [the norm-aware torsion theorem](Norm-Aware-Truncated-Torsion.md), in arbitrary dimensions and drop counts. Here h counts the Smith factors, including zeros, of dI+A divisible by 2^(b+q); a is the algebraic multiplicity of −d, R′=E−d²a, J is the rank on the generalized zero-primary, and x is the squared absolute-root energy of the retained nonzero even-constant factors after removing −d. The class contains matrices whose original generalized zero-primary is Gram invariant (invariant under AᵀA). The local SCC version of that theorem, with arbitrary cross-component couplings, extends to d=128 as well: each singular diagonal strong component must have semisimple −d and Gram-invariant generalized zero-primary; nonsingular components are unrestricted. For semisimple zero alone the threshold improves to q≥114679. These are sufficient classes and cutoffs, not a universal solution. Diagonal deletion gives matching upper cost d²k on these classes in every n≥k. The lattice-curvature sufficient condition B_lat≤0 in [the kernel-layer paper](Q32-Kernel-Layer-Curvature-Saturation.md) implies the same ideal threshold at d=128: its geometric proof is valid for all d and ensures J≤E₀, x+E₀≤R′. No claim of a strict improvement for q33 at d=4.

## Signed trace envelope

For z≠0,1 and Φ₆(z)=z²−z+1≠0, put r=|z|, t=Re(z)/r, and use natural logs throughout. The following deliberately simple global estimate is sufficient:

    F = rt + (29/80) ln |z−1|² + (17/80) ln |Φ₆(z)|²
      ≤ 600(r−1)² + (5/16)r².                                (1)

Outside 93/100≤r≤107/100 one has F≤r+(29/40)ln(1+r)+(17/40)ln(1+r+r²)≤(103/40)r, using 1+r+r²≤(1+r)² and ln(1+r)≤r. The function (r−1)²/r increases away from 1, and at both outside endpoints 600(r−1)²>(103/40)r. This proves (1) there.

Inside, the algebraic identities are A=|z−1|²=(r−1)²+2r(1−t) and B=|Φ₆(z)|²=(2rt−(r²+1)/2)²+3(r²−1)²/4. Partition r in [.93,1.07] and t in [−1,1] at steps 1/100; closed rectangles cover boundaries. On a given box take the full interval [u,v] for rt from endpoints of the product. A is bounded above by max(r−1)²+2r_hi(1−t_lo); for the first square in B take the maximum absolute endpoint of [2u−(r_hi²+1)/2, 2v−(r_lo²+1)/2], and for the second square take its endpoint maximum. Subtract the lower bounds 600 min(r−1)²+(5/16)r_lo² before checking each box. For an upper bound on ln(x), write x=2^k y with 1≤y<2; 0.69<ln2<0.70 (positive atanh series at 1/3) bounds k ln2 according to sign. With u=(y−1)/(y+1), one has ln y≤2u+2u³/[3(1−u²)] by summing the remaining positive geometric series. All upper rounding is outward. The accompanying BigInt program checks 2,800 boxes exactly. Maximum upper residual of (1) = −100502/10^8 (box lower endpoints r=1, t=.83). No floating-point comparisons enter the certificate. Reproduce: `node evidence/d128-cyclo-ideal.js` from this directory. [Exact replay receipt](evidence/d128-cyclo-ideal.log).

## Use of algebraic conjugates and the norm-aware inequality

Set α=ln d=7ln2 and β=ln d+(5/16)/d+1/(2d²). The elementary inequalities
ln|d+z|≤ln d+rt/d+r²/(2d²) (by ln(1+s)≤s), r²−1−ln r²≥(r−1)², and d ln d>600 together with (1) give

    ln|d+z| + α ln r² + [29/(40d)]ln|z−1| + [17/(40d)]ln|Φ₆(z)|
      ≤ β r².                                                  (2)

For the even-constant monic irreducible factors retained in f, neither 1 nor a Φ₆ root is a root: their minimal polynomials have odd constant. Both |f(1)| and |Res(f,Φ₆)| are nonzero integers, each at least one, so the summed auxiliary terms are nonnegative. Hence ln|f(−d)|+α ln|f(0)|²≤β x. For f=1 this is immediate. Λ=ln2 satisfies .693<Λ<.70 by the positive atanh expansion through its 1/3⁵ term and the elementary upper bound above. In particular β<ln d+2ln²d/d², since 40.5<98Λ². This supplies c=β/Λ < b+2bα/d² in [the existing norm-aware theorem](Norm-Aware-Truncated-Torsion.md), eq. (3). Thus for q=q₀ and the high-factor selection L=q₀(h−a), h>a,

    (1+2bα/q₀)L ≤ c x + b(1+2bα/q₀)J ≤ b(1+2bα/q₀)R′.

For h≤a use Schur; higher precision is covered by capping selected factors at b+q₀. For the local-SCC conclusion apply §4 of the cited theorem to the full truncated length on every eligible singular component, combine its nonsingular determinant bound and its off-diagonal-energy composition bound without any additional spectral hypotheses. For semisimple zero J=0, hence (q+2bα)(h−a)≤c x≤cR′. Since 98Λ²−9Λ>40.5 by the displayed rational brackets, at q=q₀−9 one has q+2bα>d²c, as required. This last threshold is not claimed minimal.

The spectral proof is written and computer-assisted (finite rational inequalities); it is not a new Lean formalization.

## One certificate for every dyadic d≥128

For all d=2^b with b≥7, the very same box certificate (1) applies; d ln d>600 is the only size assumption needed for (2). Keep α=ln d, set β_d=ln d+5/(16d)+1/(2d²) and c=β_d/ln2. Define

    Q(d)=max{b d², ceil[b d²+(5d/16+1/2−2(ln d)²)/ln2]}.

For q≥Q(d) both b≤q/d² and c/(1+2bα/q)≤q/d². Dividing the norm-aware inequality (3) by 1+2bα/q then gives L≤(q/d²)(x+J)≤(q/d²)R′. For high factors L=q(h−a), this proves E≥d²h on the stated energy class. For the semisimple-zero class J=0, the first ceiling threshold alone suffices when q≥b. For the local-SCC version, cap at any integer q≥Q(d). On each eligible singular diagonal component, its true nullity equals its algebraic multiplicity a_i by semisimplicity at −d, and its finite truncated length is at most (q/d²)(E_i−d²a_i) by the full capped-group argument and torsion injection in §4 of the norm-aware note. The true zero factors contribute q a_i. The same note's nonsingular bound bE_i and the off-diagonal composition charge b||T||² are each at most q/d² times the corresponding energy. Summing gives the claimed saturation. The curvature subclass with B_lat≤0 also transfers, by its proof of x+J≤R′.

For example d=256 satisfies this sufficient bound already at q=524316=8·256²+28: 128(.693)²+28(.693)>80.5. This is **not** a d=256 ideal-threshold claim. At large d, the elementary coefficient c_old=½ log₂(d²+d+1) in the same restricted-class proof yields an additive precision overhead with linear term d/(2 ln2), since d² ln(1+1/d+1/d²)=d+O(1). Here that term is 5d/(16 ln2), with the same negative logarithm-squared term. The leading additive coefficient drops by 37.5%; this is not a 37.5% reduction in total q and not a claim to beat every other unrestricted or large-base estimate.

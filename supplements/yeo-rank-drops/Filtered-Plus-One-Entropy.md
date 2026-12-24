# Filtered quotient-chain entropy for the +1 primary

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete ordinary-mathematics necessary upper bound. Intended to connect the new q34 odd-root trace constraint to filtered volume, without assuming orthogonality of distinct algebraic primary spaces. No q34 theorem or exact checker claim.

Use prior orthogonal split A=[−dI,U;0,X], C=[0,Y], total residual R, A0=||X||²/R=1−eta, normalized trace tau=tr X/R, rank rho=r_j/R for fixed power j≥1. Let L0,L1 be real generalized primary spaces of X for eigenvalues 0,1. Let P=dim L1 (algebraic +1 multiplicity), Z=ker(X−I), G=dim Z (geometric multiplicity). Write p=P/R, gamma=G/R, beta=rho−gamma. Nonzero filtered transfer rank r'=r_j−G because Z⊂im X^j. For positive torsion lower at q'≥1, r'>0, beta>0.

Define the orthogonal quotient V1=(L0+L1)/L0 using Euclidean quotient metric; induced X on V1 is I+N1, where N1 is nilpotent of dimension P and rank P−G. This is conjugate (not necessarily isometric) to X−I on algebraic L1. Put w1=||N1||²/R. In orthogonal flag L0⊂L0+L1⊂ambient, X is block triangular with diagonal blocks N0=X|L0, I+N1, and remaining nonzero non-one primary quotient D. Trace N1=0 gives ||I+N1||²=P+||N1||². Schur on D counts residual squared eigenvalue energy other than the P ones, including extra −d copies. Hence
v + p+w1 + d²g+x+y−p≤A0,
so w1≤xi:=A0−d²g−x−y−v,
where g=(a−s)/R, x,y true even and odd residual spectral energies, v=||N0||²/R. All cross-block energies only tighten this. If x has been adjusted downward for exceptional-orbit LP, replacing it by x' in xi gives a weaker but safe upper; trace/count lower p must separately handle the adjustment.

## 1. Factor filter first and identify nil +1 block isometrically

Let F=X−I, K=ker[X^j F]. Coprime primary decomposition gives K=ker X^j ⊕ Z as vector sum (not orthogonal). Also im F contains the full L0 because F invertible on L0, and contains all other non-one primary spaces. Put K1=im F ∩ ker X^j=ker X^j. Define Euclidean quotient spaces
Q0=ambient/K, Q1=im F/K1.
Both dimension r'=r_j−G, and F induces an isomorphism B0:Q0→Q1. Indeed F maps K into K1, and if Fv∈K1 then X^j Fv=0 so v∈K; surjectivity obvious. Product with induced X^j:Q1→S=im X^j F equals X^j F:Q0→S, hence maximal rank volume equals determinant magnitudes product. Orthogonal quotient is isometric to kernel-perp representatives.

On Q0 use image flag of L0⊂L0+L1; on Q1 use image flag of L0⊂L0+F L1. These are preserved by B0, with dimensions equal on both sides. Because im F contains **full** L0 and K0,K1 respectively consist of ker X^j plus Z or ker X^j alone, the middle flag quotients have Euclidean metrics isometric to
Domain: (L0+L1)/(L0+Z) ≅ V1 / image(Z),
Output: (L0+F L1)/L0 ≅ im N1 ⊂ V1.
Here transitivity of Euclidean quotient norms follows from orthogonal projection: distance to nested lower subspace after first quotient equals distance to its full preimage. Quotient metric on a subspace is the inherited one. Image of Z in V1 is exactly ker N1 (distinct primary decomposition; dimension G). Therefore middle diagonal block of B0 is precisely the map N1 from V1/ker N1 to im N1 in orthonormal quotient metrics. Its dimension P−G, squared Frobenius norm ≤||N1||²=w1 R (indeed equals sum nonzero singular squares). Other diagonal blocks are unrestricted. This is why ordering F first is essential: filtering on im X^j would remove only im N0^j, changing the quotient metric.

## 2. Total filter-factor energy and entropy

Orthogonal representatives identify B0 as compression of F|K^⊥ to output quotient. K invariant for X, tr X|K=G (zeros plus G ones), ||X|K||²≥G by Schur. Thus
||B0||²≤||F|K^⊥||²
=||X|K^⊥||²+r'−2 tr(induced X on ambient/K)
≤A0 R−G+r'−2(tr X−G)
=A0 R+r_j−2tr X
=D R, where D=A0+rho−2tau.
Positive determinant requires D>0. Orthogonal bases adapting each flag make B0 block triangular, so its determinant magnitude is product of three diagonal block determinants, the middle +1-defective block having dimension P−G and energy ≤w1 R. Group this middle block versus the other two combined. AMGM for diagonal block singular values gives
log |det B0|/R ≤ (beta/2) ln(D/beta) − (beta/2) KL((p−gamma)/beta || w_actual/D),
where w_actual≤w1≤xi is its actual normalized energy. Empty groups use endpoint limits; off-block costs only reduce diagonal-block energy, so artificial total D R is safe. If (p−gamma)/beta>xi/D, monotone KL in second argument gives penalty at least beta KL((p−gamma)/beta || xi/D)/2; otherwise use zero penalty. If xi=0 and p>gamma, impossible since middle block nonsingular. This clipped KL avoids evaluating probability xi/D outside [0,1]. Equivalently for any mu≥0, variational loss is at least
(beta/2)[mu*(p−gamma)/beta−ln(1+(exp mu−1)*xi/D)],
valid even if negative (combine with zero) and even if xi/D>1 by monotone log upper. This form permits affine tangent relaxations.

## 3. Remaining powers and full filtered transfer

The invariant space im F has codimension G, and induced X on ambient/im F is identity because F vanishes in quotient. Thus orthogonal Schur block decomposition gives ||X|im F||²≤A0 R−G. The rank-r' volume of X^j from Q1 to S is bounded by [(A0−gamma)/beta]^(j r'/2) by exterior submultiplicativity on im F. The left AᵀY multiplier on S is unchanged and injective (S⊂im X^j). Since X acts identity on im X^j/S and nilpotently on ambient/im X^j, the quotient by S has exactly G ones and remaining zeros; hence tr X|S=tr X−G and ||X|S||²≤A0R−G.

Using earlier stacked nuclear estimate with z=1/beta, bottom scalar upper
S_gamma=sqrt[A0(d²+(A0+2d tau−(2d+1)gamma)z)]+eta sqrt z.
(If easier, drop favorable gamma and replace tau by max(0,tau) in radical, preserving an upper bound.) Top energy ≤d² eta R. Any positive scalar L gives stack upper ln L+S_gamma/L−1+euler d² eta/(2L²). Combining left multiplier, X powers and B0 determinant gives normalized filtered log upper
beta[ln L+S_gamma/L−1+euler d² eta/(2L²)
 +(j+2)/2 ln(1/beta)+(j/2)ln(A0−gamma)+(1/2)ln D]
 minus (beta/2) clipped KL((p−gamma)/beta || xi/D).
All terms use earlier exterior volume scaling; positive rank requires beta>0,A0−gamma>0. This improves previous filtered bound by the extra Bernoulli cost of defective +1 block. Optimizing over gamma∈[0,p] trades geometric rank loss against defective block entropy. No additional orthogonality assumption.

## 4. Lower bound for algebraic +1 from odd-root trace

For each odd-constant irreducible factor other than z−1, product |lambda−1|²=|f(1)|²≥1, so AMGM gives sum |lambda−1|²≥degree. Hence twice its trace ≤its squared root energy. The eigenvalue +1 contributes trace and energy both P. Therefore whole odd trace T_o/R≤(y+p)/2, i.e. p≥2 T_o/R−y.

For a direct lower p resource take true x,y (no exceptional adjustment), even trace bound T_e/R≤x−r M_e−alpha2 ln2/R with universally valid r=.6525. Since M_e≥rho−g−z_j−y and norm-aware alpha2/R≥b(1/d²−g)−b² z_j/q', we get
p ≥ 2tau + (2d−2r−2b ln2)g −2x−(1+2r)y +2r rho −(2r+2b² ln2/q') z_j +2b ln2/d².
This follows from tau=−d g+T_e/R+T_o/R and substituting the even upper. For d4,b2, q'=q−2(j−1), constants simplify accordingly. If using exception-adjusted x', must account for the exceptional trace slack explicitly; do not simply substitute x' into this lower bound without justification.

The resulting constraints couple odd trace saturation, plus-one geometric multiplicity and filtered volume defect, and may eliminate q34 relaxation witnesses. A robust neighborhood argument is still needed before any unrestricted threshold claim. Independent written mathematical audit passed.

## 5. Exact zero-leftover boundary refinement and rational witness exclusion

At xi=0 exactly, energy equality in the orthogonal primary flag implies every off-diagonal flag block vanishes, ||N1||²=0, and remaining D has Frobenius energy exactly its spectral squared sum, so is normal (Schur upper off-diagonal all zero). In particular L0 and L1 are orthogonal reducing subspaces, +1 is semisimple, gamma=p. If all odd roots are +1, the remaining nonzero filter branch contains only even roots (and possible excess −d, which can be treated separately; here g=0). The filter factor B0 from Section 1 then decomposes orthogonally: on nil primary quotient by ker N0^j, induced F=N0−I has determinant magnitude exactly1, since nilpotent; on +1 removed; on even residual, determinant magnitude product |lambda−1|. Therefore normalized log filter volume is at most
lf=(M_e/2) ln((x+M_e−2T_e/R)/M_e),
using AMGM (zero even count gives lf=0). This replaces the old beta/2 ln(D/beta) contribution entirely. No assumption about normality of N0 needed.

The rational diagnostic witness from [rational relaxation diagnostic](Q34-Rational-Relaxation-Witness.md) has A0=.9996, eta=.0004, tau=.25, x=.3855, y=.1141, v=.500, g=0, so xi=0; m_o=T_o/R=y gives p=.1141, all odd roots +1. Its even count M_e=.3069, even trace T_e/R=.1359. Filtered ranks beta_j=b_j−p with b_j=(1.158,1.112,1.092). Use prior left-stack bound choosing L=S_gamma (the simple valid choice, no numerical optimization), power factor A0−p, and new lf. Then normalized upper is
beta_j[ln S_gamma + euler d² eta/(2 S_gamma²) +((j+1)/2)ln(1/beta_j)+(j/2)ln(A0−p)] + lf.
Exact fixed-point BigInt interval arithmetic (same audited atanh interval log/sqrt routines, euler≤2.719) yields:
- j1 upper interval [1445859024,1445859132]/10^9; required [1472937749,1472937781]/10^9, strict contradiction.
- j2 upper [1372047182,1372047287]/10^9; required [1386294352,1386294382]/10^9, strict contradiction.
- j3 upper [1327782571,1327782695]/10^9; required [1299650955,1299650984]/10^9, no contradiction.
Thus **the specific existing rational witness is excluded at the exact xi=0 boundary** by this stronger flag determinant estimate.

Caution: do not extend the determinant-one nil factor naively to xi>0. When L0 and Z are not orthogonal, domain flag0 metric in Q0=ambient/(kerX^j+Z) can shrink relative to output flag0 L0/kerX^j, and determinant of induced F on this metric pair can be inflated by the angle. Small normalized cross-block energy alone need not control it continuously because solving the eigenspace graph involves the potentially large nilpotent resolvent (I−N0)^−1. A new robust angle-volume inequality is needed before this boundary argument can rule out a neighborhood or yield unrestricted q34. The general clipped +1 entropy bound remains valid for xi>0 but does not itself exclude this witness (with gamma=p, approximate j1/2/3 margins +.166,+.177,+.218). No q34 claim.

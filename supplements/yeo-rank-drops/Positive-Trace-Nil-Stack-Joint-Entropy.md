# Positive-trace nil-sector stack–power joint entropy

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary proof, no threshold claimed. New relative to signed filter and weighted determinant rows. All logarithms natural. The lemma holds for general integer d≥2, all j≥1; its useful regime is positive trace.

## 1. Setup

Use the existing orthogonal decomposition A=[−dI U;0 X], C=dI+A, residual energy R=||X||_F²+||U||_F²>0, eta=||U||²/R, A0=1−eta. Assume A0>0 and r=rank X^j>0. Normalize b=r/R, tau=tr X/R. On W=im X^j (invariant, dimension r), write T=(dI+X)|W. Then tr(X|W)=tr X. Set D=d²b+2d tau+A0; necessarily D≥||T||²/R≥0. The following bound concerns D>0. If D=0 then T=0 and the ordinary stack bound using U alone remains available.

Let X have nonzero squared singular values. Denote its top-r singular values by x_i and T's singular values (including zeros) by c_i. If desired a tighter available top-r X energy cap A_* may replace A0 in the x_i normalization below; it must satisfy Σ x_i²≤A_* R, A_*>0. The factor ||X||² in the stack numerator is then also replaced by A_* where justified because the singular values of Xᵀ|W are bounded individually by x_i. Keep D as a valid upper for the actual T energy; replacing A0 in D by A_* is separately justified by ||X|W||²≤A_*R.

Write the unfiltered injective transfer Tstack=Aᵀ[U;dI+X]|W, bottom P=Xᵀ T+UᵀU|W and top Q=−dU|W. Column spaces in these two blocks are orthogonal. The power factor X^j has rank r and volume ≤(Π x_i)^j by exterior powers. By the singular-value product inequalities, ||Xᵀ|W T||_*≤Σ x_i c_i. Hence ||P||_*≤Σ x_i c_i+eta R, and ||Q||²≤d² eta R. Fixed L>0 denotes the *actual singular-value scale*, not its sqrt(b)-rescaled counterpart in some code.

The standard scalar Hadamard stack bound gives log vol(Tstack) ≤r(ln L−1)+||P||_*/L+euler ||Q||²/(2L²). The resulting raw unfiltered bound per R is
 U_L=b(ln L−1)+(sqrt(A_* D)+eta)/L+euler d² eta/(2L²)+(jb/2)ln(A_*/b).
This bound is for the product including the X^j power factor, before lattice denominator. It is valid at every fixed L>0.

## 2. Joint, not additive, entropy correction

Set a=sqrt(A_*/b), l=sqrt(D/b), K=a l/L, and normalized vectors x'=x/a, c'=c/l. Both have squared sum ≤r. Let dx=r−Σ(x'_i)²≥0, dc=r−Σ(c'_i)²≥0. Exact polarization:
 Σ x_i c_i = a l [r−(||x'−c'||²+dx+dc)/2].
For θ with 0<θ≤j, use θ of the power determinant deficit:
 −θ Σ ln x'_i ≥ (θ/2)(||x'−1||²+dx),
by ln t≤t−1 (x'_i positive). Completing squares in x' gives
 K||x'−c'||²+θ||x'−1||² ≥ k||c'−1||², k=θ K/(θ+K).
Since K≥k and all missing masses are nonnegative, the total extracted loss in the raw bound per R is at least
 (k/(2R))(||c'−1||²+dc)= k(b−Σ c'_i/R).
Retain the remaining (j−θ) times top-r determinant deficit D_x=(b/2)ln(A_*/b)−Σ ln x_i/R≥0. Consequently, if a lower bound Lambda for the primitive lattice denominator log/R is available, the 2-primary transfer requirement req implies
 req + Lambda + (j−θ)D_x + k(b−||T||_*/(lR)) ≤ U_L.       (1)
This is an alternate raw upper using common allocation of the power determinant deficit and nuclear polarization; it does NOT justify adding a full existing j-power entropy loss again. If desired subtract only a weakened (j−θ) fraction of an independent valid *top-r determinant* deficit lower. For a stronger separately proved full X^j determinant bound, combine by convexity or reallocate its terms explicitly rather than double counting.

## 3. Positive-trace invariant nil column split

Let Z be generalized zero-primary of X (real subspace), N=X|Z nilpotent. For W'=im X^j, W_N=im N^j=W'∩Z, invariant nil subspace of dimension zR. Here z=J_j/R=j0−(b1−b_j), and v_j=||X|W_N||²/R. The complementary subspace is orthogonal but need not invariant. Trace of compression onto W_N vanishes, and onto its orthogonal complement equals tau R. Thus T column energy on W_N is exactly U R with U=d²z+v_j. Remaining T column energy ≤(D−U)R. The nuclear norm triangle over the two domain projections and rank Cauchy imply
 ||T||_*/R ≤ sqrt(z U)+sqrt((b−z)(D−U)).
When using only a cap v_j≤v, set Ubar=d²z+v. If Ubar/D≤z/b then the concave expression above is increasing in U up to D z/b; cap Ubar can be substituted. Otherwise keep trivial b l. This handles empty subspaces by continuity. In normalized form, the extracted penalty is the Bernoulli Hellinger loss
 k b [1−sqrt(p u)−sqrt((1−p)(1−u))],
 where p=z/b, u=min(p,Ubar/D). Positive tau increases the nonnil trace energy and thus tends to increase the mismatch for fixed nil energy.

For an exact affine inequality without a new inner dimension, take any fixed p0,q0 with d≤p0<q0. (The symbols here are singular-value tangent anchors, not ranks.) AMGM separately gives
 ||T||_*/R ≤ (p0 z + q0(b−z)+D/q0+(1/p0−1/q0)(d²z+v))/2,
because 1/p0−1/q0>0. This is valid regardless of whether Ubar crosses the maximizing share, although it may be weaker than the unpartitioned bound. Define
 h0=b−(q0 b+D/q0)/(2l),
 hz=(q0−p0)(1−d²/(p0 q0))/(2l) >0,
 hv=−(1/p0−1/q0)/(2l)<0.
Then b−||T||_*/(lR) ≥ max(0,h0+hz z+hv v).
With z=j0−ell_j, ell_j=b1−b_j, (1) yields
 k hz j0 + k hv v + Lambda +(j−θ)D_x ≤ U_L−req−k h0+k hz ell_j.  (2)
All coefficients depend only on outer variables b_j, eta, tau and fixed anchor choices, so an interval lower of positive or signed coefficients and upper of RHS safely yields affine rows in nonnegative inner variables. The stronger q33 norm-aware jlower=((Tconst−Cstar)(1−16g)+Cstar*v)/Gamma or old jlower=(107(1−16g)+850v)/928 may replace j0 when hz>0, or retain j0 with existing lines. Alternative from q33 strict Δ_N lower: j0≥v+(1−16g)/32.

For j=1, D_x is the full first X uniform determinant deficit. Its existing nil log tangent bound can use the remaining (1−θ) fraction directly. For j>1, D_x measures top-r of X, not the quotient-chain log determinant; use the separately proved first/top joint determinant rows or a compatible top-r entropy lower. Setting θ=j and discarding the remainder is simplest and rigorously independent of entropy line construction. The lattice penalty Lambda can be the prior direct/reverse lower on L_j, and no new lattice claim is made.

## 4. Multiple nested nil sectors

The same triangle may split W_N into the orthogonal layers of any nested nil image flag im N^j⊃im N^{j+1}⊃...⊃0, plus W_N⊥. Each layer's compression trace is zero by subtracting the traces of the invariant nil restrictions. Its T energy is exactly d² times its dimension plus the difference of X restriction energies. With m_i normalized layer counts and e_i their normalized T energies, sum≤D, the nuclear bound is Σ sqrt(m_i e_i). Therefore the same k(b−Σ sqrt(m_i e_i)/l) correction holds. Tangent with chosen positive anchors p_i gives linear energy combination. If all nil anchors coincide, this is exactly (2); varying anchors is useful only with credible separate bounds on the consecutive nil energy differences. No independence between the layers or singular vectors is assumed.

## 5. Illustrative numeric diagnostic (not coverage)

At b1=1.04,b2=.97,eta=.04,tau=.1,j0=.65,v=.54, let A*=A0 and choose p0=4.1,q0=4.4 and fixed L=4.6 for j=1 or L=4.76 for j=2. The affine correction with θ=j is about .000237 and .000267 respectively at optimized nearby L; exact enclosure supplied separately using rational anchors. These are chosen relaxation coordinates, not an actual counterexample, and no new domain closure follows. At finite boxes with tiny margins this resource can be useful; do not claim it materially reduces current global interval work until demonstrated.

Exact hosted interval diagnostic at scale 10^9, fixed L1=4.6,L2=4.76, p0=4.1,q0=4.4: affine h_1 in [.000498730,.000498736], penalty k_1 h_1 in [.000233239,.000233243]; exact Hellinger penalty [.000236736,.000236738]. Affine h_2 in [.000427663,.000427669], penalty [.000261786,.000261791]; exact Hellinger [.000268502,.000268503]. These exact interval values were independently evaluated as diagnostics, not as domain coverage. The [optional fixed-point patch](evidence/positive-trace-nil-stack-joint-patch.js) implements the earlier affine inequalities; it is not a standalone proof of a threshold.

## 6. Exact combined active-Gram logarithmic-deficit cancellation

This combines the independently audited [active nonzero-spectrum lemma](Active-Log-Deficit-Nonzero-Spectrum.md) without double-charging the power determinant. In that note let D_s=.55, b_s=.2, c_s=.88, Q_j=b_j−theta_j+2c_s V. Its two relations are Q_j+D_s ell_T≤2 b_s L_j and L_j≥Q_j/[2(D_s+b_s)], with ell_T≥2 mu_j, mu_j=ln vol(X|E_j)/R. Write Htop=Σ ln x_i/R; Huni=(b_j/2)ln(A_*/b_j), stackUni=U_L−j Huni, actual normalized stack upper before determinant correction. For compatibility use A_*=A0 unless the active upper trace and Huni are consistently replaced by an independently justified top-r cap. Let Pθ=k max(0,h0+hz z+hv v). Section 2 actually proves the stronger bookkeeping statement
 stack_actual + θ Htop ≤ stackUni+θ Huni−Pθ.
Indeed the proof uses θ of the top determinant loss, not the actual power product. The exact transfer lower req+L_j≤stack_actual+lambda_j therefore gives
 mu_j≥lambda_j−(j−1)Htop
     ≥req+L_j−stackUni−θ Huni−(j−1−θ)Htop+Pθ.
When 0≤θ≤j−1, substitute valid upper Htop≤Huni+C_j, C_j≤0. With delta=U_L−req, this reads
 mu_j≥Huni+L_j−delta−(j−1−θ)C_j+Pθ.
Insert in active Gram Q + D_s ell_T≤2b_s L; then use L≥Q/[2(D_s+b_s)] with positive coefficient D_s−b_s. Exact simplification yields
 Q_j≤(D_s+b_s)[delta−Huni+(j−1−θ)C_j−Pθ].               (3)
For θ=0 we interpret P=0 and recover the old formula. For θ>0, an independent upper top-energy share u implies C_j≤(b_j/2)ln u if A_*=A0. If A_* already incorporates that cap, choose C_j=0 rather than double discounting.

For j=1, lambda_1=Htop=mu_1 exactly. For 0≤θ<1, the same joint bookkeeping yields
 lambda_1≥Huni−(delta−L_1−Pθ)/(1−θ).
Substitute in Q + D_s ell_T≤2b_s L, with ell_T≥2lambda_1. Coefficient D_s/(1−θ)−b_s is positive; use L≥Q/[2(D_s+b_s)]. The resulting coefficient on Q is D_s(2−θ)/[(1−θ)(D_s+b_s)], giving
 Q_1≤[2(D_s+b_s)/(2−θ)]·[delta−(1−θ)Huni−Pθ].        (4)
At θ=1 this follows instead directly from Q≤2(D_s+b_s)L and req+L≤U_L−P_1. Thus (4) includes the endpoint without division by zero. At θ=0 it recovers old active cancellation. Both (3) and (4) are new combined necessary rows; **not** the invalid substitution U_L−P into the original C while also retaining a full Htop/λ deficit.

For an affine FM implementation use Pθ≥k(h0+hz z+hv v), Q_j≥b_j−(A_j+eta)+2c_s ln2(1/8−4 z/q_j) at d4. The latter is the audited group lower D, regardless of sign; z=j0−ell_j. Rearranged coefficient on j0 is k h_z times the RHS multiplier minus 8 c_s ln2/q_j; it can be negative, so check sign before substituting j0 with an upper envelope versus lower bound. Keeping j0 as a linear variable is safe. No new threshold claimed.

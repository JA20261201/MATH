# Multiple rational resultants for active Gram logarithmic deficit

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

New exact strengthening and generalization of the active logarithmic-deficit resource. It does not independently settle unrestricted q33 or q32.

## 1. Scalar lemma

For positive real x outside {1/3,1/2,1}, use
 a=1.360, c=.888, D=a−c=.472,
 b_1=.213, b_2=.017, b_3=.020, B=b_1+b_2+b_3=.250, P=D+B=.722.
Then
 x−1−a ln x−b_1 ln|x−1|−b_2 ln|2x−1|−b_3 ln|3x−1|
    ≥ c(−ln x)_+ .                                      (1)
All coefficients exact rational.

On x<1, subtract the right side and replace a by D in the negative log term. On x>1, retain a. On each of (0,1/3),(1/3,1/2),(1/2,1),(1,∞), the difference is strictly convex since its second derivative is (D or a)/x²+Σ b_q q²/(qx−1)²>0. Use exact convex tangent anchors .275323,.395510,.535540,1.866411 on respectively [0,1/3],[1/3,1/2],[1/2,1],[1,4]. Outward fixed-point evaluation gives lower numerators 1273981,742071,48583973,682233 at scale1e9. Derivative at4 interval [578688311,578688313]/1e9 positive, so convexity covers all x≥4. Also P ln2−1/2≥.000452261 and P ln3−2/3≥.126531400 by exact intervals. D−B=.222>0. [Exact standalone checker](evidence/log-deficit-three-rational-scalar.js) and [native receipt](evidence/log-deficit-three-rational-scalar.log); no floating premise.

## 2. Remove exceptional rational roots of an integral Gram numerator

At any active power level j in the active rational Gram proof, T_j=(A|E_j)^*A|E_j has positive real eigenvalues μ_i. Its characteristic polynomial after multiplying by D_lat² is det(tG−H)∈Z[t], leading D_lat² (primitive input-lattice determinant). Let m_2,m_3 be multiplicities of 1/2,1/3. Divide off primitive integral factors (t−1)^u (2t−1)^{m_2}(3t−1)^{m_3} by Gauss's lemma. Remaining polynomial F has integer coefficients, lead D_lat²/(2^{m_2}3^{m_3}). For each q=1,2,3, the resultant Res(F,qt−1) is a nonzero integer; equivalently cleared evaluation q^deg F F(1/q) nonzero integer. Thus
 Σ_{nonexceptional i} ln|q μ_i−1|≥−2 ln D_lat +m_2 ln2+m_3 ln3.
The remaining log sum of μ_i equals R ℓ_T+m_2 ln2+m_3 ln3, where ℓ_T=ln det T_j/R (unit roots contribute zero). In the scalar sum (1), omitted root 1/q contributes trace excess −(1−1/q) and low logarithmic deficit ln q. Hence, with θ_j=trace/R, b_j=rank/R, L_j=ln D_lat/R, L_-=Σ_i(−ln μ_i)_+/R,
 c L_-+a ℓ_T≤θ_j−b_j+2B L_j
       +(1/R)Σ_{q=2,3} m_q[(1−1/q)−P ln q].
The bracket is nonpositive by the exact charge checks, so discard it. No charge for unit roots. This gives the same type of log-deficit inequality as the two-log proof, with new coefficients c=.888, D=.472, B=.250, P=.722. All root multiplicities retained; no assumption that these rational Gram roots are impossible.

## 3. Spectral product, transfer and exact cancellation

Use the [previous active log-deficit nonzero spectral product proof](Active-Log-Deficit-Nonzero-Spectrum.md): V=g ln d+(α₂/R)ln2, positive logs of T_j/R at least 2V, hence L_-≥2V−ℓ_T. Let Q_j=b_j−θ_j+2cV. Then
 Q_j+Dℓ_T≤2B L_j.
Since ℓ_T≥−2 L_j (det H integer), L_j≥Q_j/(2P).
Also ℓ_T≥2 μ_j^⊥, exact determinant comparison to X|E_j. Actual transfer gives μ_j^⊥≥jHuni−(j−1)Htop−δraw+L_j. Because D>B, substitute the lower L_j in Q_j+2D(...)+2(D−B)L_j≤0. Simplify:
 **Q_j≤P[δraw−jHuni+(j−1)Htop].**
Independently L_j≤δraw+j(Htop−Huni), by actual transfer and λ_j≤jHtop, gives endpoint
 **Q_j≤2P[δraw+j(Htop−Huni)].**
Both are the same forms as previous, with c improved .880→.888 and P .750→.722. On V≥0 and positive RHS-bracket this is stricter; otherwise take intersection of valid old/new inequalities. All-power Smith group gives V≥ln2[b/d²−b² z_j/q_j] weakly under E≤d²h,h>a. Also V≥g ln d always. Thus direct j0 lower, direct g upper and entropy rows transfer exactly by replacement c,P, keeping old constraints if desired. On hard sampled q33 V≈.025, W≈.087, improvement 2(.008)V+(.028)W≈.00284 in normalized Q margin, modest but exact. No full-domain claim.

## 4. General rational/non-totally-positive auxiliary family

More generally, let scalar support
 x−1−a ln x−Σ_i b_i ln|p_i(x)|≥c(−ln x)_+, with b_i≥0 and integral primitive auxiliary polynomials.
Let D=a−c>0, B=Σ_i b_i·deg p_i, P=D+B. For rational-root auxiliaries q_i x−p_i with reduced positive p_i/q_i, strip every exact such Gram root from the integral numerator; charge in the actual logdet inequality for root r=p/q<1 is (1−r)−D ln(q/p)−B ln q, and for r>1 is a ln r−(r−1)−B ln q. If these are nonpositive, discard. For r=1 charge0. Any irreducible auxiliary polynomial with at least one nonpositive or nonreal conjugate cannot divide a totally positive Gram numerator, so needs no exceptional root removal (otherwise provide separate charge handling). The nonzero resultant lower pays deg(p_i) times −2 ln D_lat plus the denominator factors from stripped roots. Thus the same inequality Q+D ℓ_T≤2B L_j follows. If D>B, both cancellation forms hold.

Numerical LP screens of small rational roots 1/2,1/3,1/4,2/5,3/7,3/8,2/3,3/4 and several quadratics with negative conjugate suggested only modest improvement over the three-rational choice above. No stronger coefficient is claimed from screening. This construction is an exact resource family, not a claim that arbitrary coefficients or unhandled auxiliary roots are valid.

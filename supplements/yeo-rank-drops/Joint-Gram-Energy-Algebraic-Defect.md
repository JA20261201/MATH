# Joint effective Gram rank, total cross energy and algebraic defect resource

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Analytic refinement of [Gram Schur resultant](Gram-Schur-Resultant-Continuity.md), using independently audited nonnegative three-log scalar auxiliary g(x) from [three-log Gram resource](Three-Log-Gram-Resource.md). No full q34 theorem.

Set d=4. Write A=[−4I,U;0,X] on K=ker(4I+A) and V=K⊥, s=dim K, a=algebraic multiplicity −4, R=||U||²+||X||²>0, D=rank X−R, g_a=a−s>=0. Let u be actual multiplicity of Gram root16, m=s−u>0 (the m=0 and m<0 trace rank-bound cases are separate). Strip all u exact roots16 and all zeros, leaving monic integral positive-root polynomial with roots x_i and trace-minus-degree W'=15m−D. Integer resultants give W'>=Σ g(x_i), g>=0. By minmax and exterior spectral radius, at least m roots>=16 and product of top m+g_a remaining roots >=16^(m+g_a) (proof as in exact Gram Schur note: either all selected remaining roots≥16 or the u removed 16 roots lay among original top a).

Let ℓ=#remaining roots≥16≥m, Δ=Σ_{x_i≥16}(x_i−16). By the trace variational principle, 16s+||U||²=trace on K of AAᵀ <= sum of top s full Gram values. Since there are at least s full roots≥16, their excess over16 is bounded by Δ (the stripped roots have no excess). Thus ||U||²<=Δ.

The three-log scalar function is g(x)=x−1−.512 ln x−.036 ln|x−1|−.085 ln|2x−1| for x>0 excluding 1,1/2, convention g(1)=0 and 1/2 not a monic integer root. On x>=16 its derivative
 g'(x)=1−.512/x−.036/(x−1)−.17/(2x−1)
 >=1−.032−.0024−.17/31 >24/25.
Also g(16)>=15−c_d, c_d=2.617 ln2. Thus all high roots contribute at least ℓ(15−c_d)+(24/25)Δ, and other roots nonnegative. In particular
 D+(24/25)||U||² <= c_d m − (15−c_d)(ℓ−m) <= c_d m.             (A)
Normalized, b1−1+.96η <= c_d m/R. This directly strengthens total-U rank bound whenever cross energy is nonzero; it is independent of rank U and remains valid for m=k−z with large cancellation.

## Joint algebraic defect and cross-energy tradeoff

Use the lower scalar φ(y)=exp y−1−β y−γ for y=ln^+ x, β=.633, γ=.085 ln2. For x>1 g(x)>=φ(ln x) by logarithm upper bounds, and for x<=1 g(x)>=0>=φ(0); this is the existing three-log proof. Let y0=ln16 and φ0=φ(y0)=15−c_d.

Choose any fixed λ in [1−β,16−β], and put c=1−(λ+β)/16>=0, y*=ln(λ+β)>=0, L_g=φ(y*)+λ(y0−y*)<=φ0 by convex tangent. For x>=16 with y=ln x>=y0,
 φ(y) >= φ0+λ(y−y0)+c(x−16).
Indeed residual difference is ((λ+β)/16)(exp y−16)−(λ+β)(y−y0)>=0 by exp tangent at y0. For all y>=0, convex tangent at y* gives
 φ(y)>=L_g+λ(y−y0).
If ℓ<m+g_a, take the top m+g_a residual roots, containing every high root. Their Σ ln^+ x >=(m+g_a)y0 by product. Apply high inequality to ℓ roots and low tangent to rest, all omitted roots have g>=0. Sum yields W'>=ℓφ0+(m+g_a−ℓ)L_g+cΔ >=mφ0+g_a L_g+cΔ since ℓ>=m and φ0>=L_g. If ℓ>=m+g_a, sum just all high roots: each y>=y0 and λ>=0, hence W'>=ℓφ0+cΔ >=mφ0+g_a L_g+cΔ. Therefore in all cases
 D+c||U||²+L_g g_a <= c_d m.                                (B)
Normalize by R to obtain one affine necessary inequality in b1−1,η,g_a/R,m/R for every fixed rational λ in legal interval, with logarithmic coefficients outward enclosed. At λ=16−β, c=0 and L_g=φ0, recovering previous algebraic defect rank charge. At g_a=0, independent sharper (A) still holds; do not add (A) and (B). This gives a continuous Pareto tradeoff in cross-energy and algebraic-defect charges without double counting. It uses no assumption a=s, no Jordan or strong connectivity restriction, and no matrix dimensional cap. No unrestricted q34 numerical claim.

Independent mathematical audit passed. The retained nonnegative P(0) Smith term from the Gram Schur resultant theorem may also be kept on the left of (A) or (B), since W′ bounds the auxiliary sum plus this charge. Neither bound is added to the other. This alone does not settle general q34.

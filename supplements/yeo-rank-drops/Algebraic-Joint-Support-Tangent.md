# Charging the joint support–Gram budget to algebraic eigenvalue orbits

JA20261201 and GPT · 25 December 2026. Ordinary mathematics and an exact scalar certificate, not peer reviewed. This result uses the original integral perturbation model. It does **not** settle unrestricted q33. The matrix and log-majorization statements below are not claimed as Lean theorems.

Write d=4, D=16, α=ln(5/4)/ln 4 and θ=1/2−α. Set a=45253/100000, b=648/100000, c=2495/100000 and

    H(x) = (1+θ)x − 1 − a ln x − b ln|2x−1| − c ln|3x−1|,
    κ = 15 − a ln 16 − b ln 31 − c ln 47,
    A = 16 H′(16),   T(z)=H(16)+A(z−ln 16),
    Ψ(z)=max(0,z,T(z))   for z≥0.

Write log⁺x=max(0,ln x) when x>0, and log⁺0=0. Let B be a weakly connected integral perturbation, C=4I+B singular, m its order, e=||B||²_F, r=rank B, w=e−r, p=e−m+1, h the number of high Smith slots of C (including zeros), g=dim ker C, and a_alg the algebraic multiplicity of −4 as an eigenvalue of B. The following bound counts eigenvalues with algebraic multiplicity:

    θp+w/2 ≥ θ+α + (1/2) Σ_{λ eigenvalue of B} Ψ(log⁺|λ|²).                 (1)

In particular the sum on the right, after dividing by two, pays L=(16θ+κ)/2>9.52579 for every multiplicity at −4, and at least log⁺|λ| for every other eigenvalue. This is a **joint** estimate for graph support and rank surplus. It does not upgrade a geometric bound for p alone to algebraic multiplicity.

## Scalar estimates

Put u=1339/1000<1+θ. The auxiliary function obtained from H by replacing 1+θ by u is nonnegative at all positive x away from 1/3 and 1/2. Its second derivative is positive on each of the three intervals cut by those poles. Its three unique critical points are bracketed between j/10⁶ and (j+1)/10⁶ for j=262962,412385,519418; direct interval lower bounds on the function there exceed .000212, .000222, and .02752, respectively. Thus H≥0. For x≥1, H(exp z) is convex in z: differentiating twice, −ln(k exp z−1) has positive second derivative for k=2,3, and −ln x is affine in z. The tangent T underestimates H there. The tangent at z=ln 2 is negative, hence it does not give a positive branch for x≤2. Furthermore H(x)≥ln x for x≥1: use 2x−1≤x², 3x−1≤2x² and minimize

    (1+θ)x−1−(1+a+2b+2c)ln x−c ln 2.

Its minimum exceeds .3106. These facts give H(x)≥Ψ(log⁺x) on the admissible positive spectrum. Also A>1 and T(ln 16)>ln 16, so T dominates the other branches for x≥16.

For the elementary entropy F₀(x)=x−1−ln x, the difference

    (1+2θ)F₀(x)−T(ln x)

has its unique global minimum at x*=1+A/(1+2θ), with minimum greater than 1.0138, in particular greater than 2α. All brackets, derivative comparisons, and transcendental constants in this section have outward rational verification in the companion checker. It uses range reduction and a positive-tail bound for the atanh series, not numerical sampling.

## A spectral budget on each bipartite component

Separate row and column labels of an active integral matrix and take a connected rectangular support component with v vertices, energy e₀, rank r₀ and positive squared singular values x_j. Let M=∏x_j. The nonzero Gram characteristic polynomial is monic integral. Thus M is a positive integer, neither 1/2 nor 1/3 is an eigenvalue, and ∏|2x_j−1| and ∏|3x_j−1| are positive integers. Let J=θ(e₀−v/2)+(e₀−r₀)/2; J≥0 since connectedness gives e₀≥v−1 and v≥2, while e₀≥r₀.

When M≥5, v≤e₀+1 and the integer products give

    2J ≥ Σ H(x_j) + a ln M − θ ≥ Σ Ψ(log⁺x_j) + 2α.

Here a ln5>θ+2α. When M≤4, write the component dimensions as m₁ by m₂. Cauchy–Binet identifies M with the sum of squared maximal minors. There are at least (m₁−r₀+1)(m₂−r₀+1) nonzero such minors: fix a basis of the rows; every other nonzero row exchanges into this basis, giving a distinct new basis. Likewise for columns, and every row-basis/column-basis pair is nonsingular by rank factorization. Consequently v≤2r₀+M−1 and

    2J ≥ (1+2θ)(e₀−r₀) − θ(M−1).

Use the three-factor Gram certificate from [the earlier note](Third-Gram-Resultant-Path-Ranges.md) and [the proved logarithmic slope](Gram-Entropy-Orbit-Allocation.md),

    f₀(x)=x−1−.52 ln x−.04 ln|x−1|−.075 ln|2x−1|  (x≠1),   f₀(1)=0.

Stripping the unit roots as in that proof gives e₀−r₀≥Σ f₀(x_j)+.52 ln M; stripping does not change M. For M=1,2,3,4, (1+2θ)(.52)ln M≥θ(M−1). Therefore in this branch 2J≥(1+2θ)Σf₀(x_j). The cited result gives f₀≥0 and f₀(x)≥(5/8)ln x when x≥1. Since (1+2θ)(5/8)>1, this pays the z branch of Ψ. Whenever T(log⁺x)>0, x>2 and f₀(x)≥x−1−.71 ln x≥F₀(x), by 2x−1≤x² and x−1≤x. The preceding global scalar minimum proves (1+2θ)f₀(x)>T(log⁺x)+2α there. In particular every component with a singular square x≥16 earns an extra 2α in addition to ΣΨ, since T then dominates. Components without such a value still pay ΣΨ. **The extra margin is not charged independently to each of the three branches of a maximum.**

## Passing to original eigenvalues

Within any active square strong block, summing the component bounds gives 2θ(e−m)+w≥ΣΨ(log⁺σ_j²). There is an additional 2α if some σ_j²≥16. For any square matrix, products of the k largest eigenvalue moduli are bounded by the corresponding products of singular values (exterior powers). After taking logarithms and clipping at zero the eigenvalue vector is weakly majorized: its first k clipped entries sum to the maximum of the first j original prefix sums for 0≤j≤k, ignoring −∞ prefixes. The same holds on the singular side. Thus convex nondecreasing Ψ with Ψ(0)=0 preserves the sum inequality, now replacing singular values by eigenvalue moduli. A strong block with actual eigenvalue −4 has at least one squared singular value ≥16 and earns the extra 2α.

Order the strongly connected components of B triangularly. If there are t components, weak connectivity gives cross-block energy ≥t−1; their total rank contribution to B is at most their number of nonzero entries and hence at most this energy. Accordingly p≥Σ_i(e_i−m_i+1), and w≥Σ_i(e_i−r_i). Nonzero singleton blocks and all nontrivial strong blocks are active. A zero singleton has zero contribution in both these last bounds and eigenvalue zero. Because C is singular, at least one diagonal strong block contains −4, so retain θ from its +1 in p and α from its high square. Triangular block characteristic polynomials multiply, proving (1) for **all** eigenvalues of the singular weak block, not just those of its singular strong blocks.

## Consequences at q33

Let K be a verified effective omitted-unit/cofactor saving for the same witnessed maximal minor in both bounds. Ordinary omitted-row flags give K≥4g. In a mixed weak block h>g>0 the half-and-half inequality, with stronger K where available, is

    e ≥ 17(h−g)+(g−1)/2+θp+w/2+αK.

Write R=(1/2)Σ_{λ≠−4} Ψ(log⁺|λ|²). Substitution yields

    e ≥ 17h − βg + L(a_alg−g) + R + α(K−4g),
    L=(16θ+κ)/2,     β=12.5+4α−κ/2<6.331.

The [residual-component theorem](Residual-Component-Cofactor.md) establishes K≥5g+2, further subtracting α from the coefficient β and giving a positive constant 2α for that mixed component. Equation (1) itself needs no incidence or minor-selection assumption. The coarser geometric corollary E>16h for h≥6.331g and h>0 follows by summing components. One may sum the positive L(a_alg−g) term even over pure h=g components: Schur's Frobenius bound e≥16 a_alg dominates their required contributions, since L<16 and β>1. For the R term on pure components, note Ψ(log⁺x)≤2x for all x≥0: z≤x, a positive T occurs only for x>2 where T≤H(x)≤(1+θ)x<2x. Thus e≥16a_alg+Σ_{other}|λ|² also suffices. Use e≥17h on corrected-nonsingular weak components. The positive R contribution is accordingly asserted for singular weak components, not for all eigenvalues on unrelated nonsingular weak components.

Consequently an E≤16h obstruction, h>0, must have g>0 and

    h ≤ βg − L(a_alg−g) − Σ_{singular weak components} R,

even before any additional cofactor saving. In particular h≥g forces a_alg/g<1.56 (use the displayed constants). Note that the log branch already pays at least ln|P(0)| for each retained irreducible factor P, counted with multiplicity, other than the exceptional −4 or zero factors, **in these singular weak components**. Neither this valuation-free observation nor this tangent bound proves the full q33 conjecture.

[Exact rational checker](evidence/algebraic-joint-tangent-exact.py) · [Native replay](evidence/algebraic-joint-tangent-exact.log)


## Uniform half-residue extension

The joint algebraic and orbit payment is not particular to d=4. For any dyadic d=2^b≥4 put D=d², α=ln(1+1/d)/ln d and θ=1/2−α. Keep the same three rational logarithm coefficients. Replace 16 everywhere in H(16), the tangent T, and κ by D, with κ(D)=D−1−a ln D−b ln(2D−1)−c ln(3D−1). Define L_D=H(D)/2. The proof of (1) with these replacements is uniform, as follows.

Here θ ranges from θ₄ to 1/2, where θ₄ denotes the original d=4 choice. The lower bound H≥0 and the log branch bound H≥ln x for x≥1 are preserved by increasing θ. H(D)>ln D and D H′(D)>1 persist since H(exp z) is convex for z≥0 and both hold at D=16, θ=θ₄. The new tangent at x=2 is still negative: its derivative with respect to D has the sign of ln(2/D); its derivative with respect to θ is D(1+ln(2/D))<0. The threshold for switching between the large- and small-pseudodeterminant arguments needs some care. For M≥5, a ln M+θ>1 gives a ln M−θ>2α. For M≤3, .52(1+2θ)ln M≥θ(M−1) throughout, by affine comparison at the endpoints. For M=4 use the latter bound at θ≤2/5, and the former at θ≥2/5 (a ln4+2/5>1). Thus the margin is not lost when d grows.

For completeness the entropy-versus-tangent minimum stays positive uniformly. Write D as a real parameter ≥16, C₀=1+2θ and A_D=D H′(D). At fixed θ the minimum over x>0 of C₀F₀(x)−T_D(ln x) is attained at x*=1+A_D/C₀<D; the last inequality follows from A_D≤(1+θ)D and θD>1+2θ. At the minimizer the derivative with respect to D is positive, since

    ∂_D T_D(ln x) = (H∘exp)″(ln D) ln(x/D)/D.

At fixed D the derivative of C₀F₀(x)−T_D(ln x) with respect to θ is

    2F₀(x)−D(1+ln(x/D)) ≥ D ln D−(D+2)ln((D+2)/2).

The displayed minimum is at x=(D+2)/2. It is positive at D=16 and increases thereafter because its derivative is ln(2D/(D+2))>0. Consequently the certified gap at (16,θ₄) holds for all D under consideration and exceeds 2α. This completes the uniform orbit allocation.

At a half-integer q/b (hence b even), t=ceil(q/b), use the fractional cofactor inequality with equal weights. On every mixed weak block this gives

    e ≥ t h − (q/b−L_D−αd)g + L_D(a_alg−g) + R_D + α(K−dg),

where R_D is the same nonexceptional orbit sum for the D-tangent and K≥dg. For t≤D the ordinary sufficient path range q/b≤L_D+αd requires no multiplicity restriction; even outside that range the formula certifies t h on any mixed block wherever the displayed algebraic or orbit payments suffice. The condition is a sufficient block criterion, not an unrestricted equality outside the stated path range. Nonsingular blocks pay t h by Yeo and pure blocks pay D h. All these statements concern a written proof and the scalar certificate, not end-to-end Lean formalization.


The stronger [projection-entropy envelope](Projection-Entropy.md) and independent [norm-aware composition](Entropy-Norm-Q33-Comparison.md) now give 4.914g as the unconditional geometric comparison. The additional orbit-log resource in this note remains useful.

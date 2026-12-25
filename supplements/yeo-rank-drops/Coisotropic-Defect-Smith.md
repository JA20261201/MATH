# The boundary discriminant controls both endpoint Smith loss and exterior charge

JA20261201 and GPT. Written proof; not peer reviewed. This refines the [exact defect-energy core](Exact-Defect-Energy-Core.md) and the [whole-minimum one-bit comparison](Toral-Exterior-Smith.md). The input is just the integral pair F,G, not the boundary column lattice, the clean graph, or the dimension of the exterior. It is a rejection screen for a candidate, not resolution of general q33.

## 1. The admissible boundary lattices are coisotropic

Use the former note's notation: F is the defect block, G=BBᵀ, M=im_Q G, and N₋=Gℤᴰ ⊆ N=Bℤᴼ ⊆ N₊=M∩ℤᴰ. Choose columns P forming an integral basis of N₊. They form a primitive embedding. Write B=PT, G=PKPᵀ. Then K=TTᵀ is an invertible positive integral r-by-r matrix, recovered from G: if UP=I with U integral, K=UGUᵀ. In P coordinates N₋,N,N₊ are Kℤʳ, V=Tℤᴼ, ℤʳ, respectively, since Pᵀ is surjective. Rank zero uses the trivial group throughout.

On H=ℤʳ/Kℤʳ the nonsingular symmetric pairing is λ(x,y)=xᵀK⁻¹y modulo ℤ. The integral coordinate action A on M defined by FP=PA satisfies AK=KAᵀ by FG=GFᵀ. Therefore A is self-adjoint on (H,λ). The image V/Kℤʳ is A-invariant (FB=−B(dI+U_ext)) and has annihilator KV* /Kℤʳ, where V* denotes the ordinary dot-product dual. For v∈V*, Tᵀv is integral, so Kv=T(Tᵀv)∈V. Thus the annihilator lies in the subgroup itself. On the 2-primary group H₂ the actual subgroup is L^⊥ for an A-stable totally isotropic L⊆H₂, where L is the annihilator of the actual subgroup, by perfect duality. Here totally isotropic means λ vanishes on all pairs in L. No quadratic refinement is used. If ℓ=log₂|H₂| and i=log₂|L|, the upper lattice index has dyadic length i≤⌊ℓ/2⌋. Keep all admissible L when excluding a given F,G; we do not assert each is realized.

## 2. A common budget for all finite Smith layers

Let fⱼ(X) count finite Smith valuations at least j, excluding zero invariants, and let aⱼ,bⱼ be those counts for the lower and upper endpoint localized operators. Set uⱼ=fⱼ(C̃_N) for the true quotient. For an A-invariant finite 2-group W put Q_A(W)=W/AW, k(W)=log₂|Q_A(W)|, t(W)=dim over F₂ of Q_A(W)/2Q_A(W). For every nonempty finite set of positive indices J of size s,
```
 Σ_{j∈J}(uⱼ−aⱼ)₊ ≤ min(k(L^⊥), s t(L^⊥)),
 Σ_{j∈J}(uⱼ−bⱼ)₊ ≤ min(k(L),   s t(L)).
```
The same actual L serves at every precision. In particular the second total budget is at most i, not ℓ; no assumption of equal Smith forms of rationally similar matrices is needed.

Proof. For two A-invariant lattices X⊆Y between the endpoints, the induced corrected operator C̃ on the quotient of ℤᴰ⊕Y by ℤᴰ⊕X is **−A**, since its first component is in ℤᴰ. The snake sequence shows that the map of full cokernels has kernel a quotient of ker(A|Y/X) and cokernel (Y/X)/A(Y/X). The map on rational cokernels is an isomorphism, so its finite-torsion cokernel embeds in that full cokernel and its finite-torsion kernel is bounded by the indicated quotient. Apply this first from the lower endpoint to N (W=L^⊥ at 2), and then from N to the upper endpoint (W dual to L, with dual A-action). For the latter kernel, ker(A|W) is the dual of Q_A(L). Passing through the image, finite subgroup and quotient layer counts weakly decrease, and their sum over all j is the group's dyadic length. Hence each sum of positive discrepancies is bounded by the relevant kernel or cokernel length. For the generator bound, killing one generator of a finite abelian 2-group changes each layer downward by at most one: on 2^{j−1} of the quotient the kernel of the surjection is cyclic and reduction modulo 2 loses at most one dimension. Apply this successively; the inclusion case follows by finite duality. Subgroups/quotients of finite abelian groups have no more generators than the original. This proves both bounds.

## 3. The same discriminant pays for pure exterior charge

Let S=(im_Q Bᵀ)∩ℤᴼ be the saturated exterior row-space lattice, in its **original** dot product. Its integral discriminant group S*/S is isomorphic at 2 to L^⊥/L. Indeed S=TᵀV*, since Tᵀv is integral exactly when v pairs integrally with every column of T, and Tᵀ is injective. The metric of Tᵀv is vᵀKv on these coordinates. Hence S*=Tᵀ K⁻¹V, and S*/S≅V/KV*. The last quotient is precisely the full boundary subgroup divided by its annihilator. In particular its dyadic length equals ℓ−2i. This argument transports the metric; it does not equate the Frobenius energy in an arbitrary integral basis with the physical energy.

In the hypotheses of the whole-minimum d=4 theorem, the full pure lattice S^⊥∩ℤᴼ splits across clean components (their cut images on D are orthogonal). Its discriminant group is isomorphic as a group to S*/S: the projection of ℤᴼ onto S spans S*, since every integral functional on primitive S extends to ℤᴼ. The common quotient ℤᴼ/(S⊕(S^⊥∩ℤᴼ)) therefore identifies with the discriminant of either primitive orthogonal summand. Across components these exterior pure discriminant groups form a direct sum. Every potentially charged component in that theorem has even pure Gram determinant and hence contributes at least one generator to the dyadic discriminant. Thus its true charge count satisfies
```
 c ≤ e₀(L) := dim_F₂((L^⊥/L)/2(L^⊥/L)) ≤ ℓ−2i.
```
Even discriminant is necessary, not sufficient for charging; this only bounds c. In particular a self-annihilating actual boundary (L=L^⊥) cannot lose any high layer to pure exterior torsion. If H has odd order all three boundary lattices have identical dyadic layers **and** no exterior charge at j≥3. The coarse dyadic loss traded across the two effects satisfies 2i+c≤ℓ.

There is a sharper A-aware bound. Set W=L^⊥/L and e(L)=t(W)=dim_F₂ W/(2W+AW). We have **c≤e(L)≤e₀(L)**. Indeed G=−F²−dF on M implies A²+dA=−KPᵀP in coordinate matrices; on H and all its stable sections A²+dA=0. At d=4 the induced action on W/2W has square zero. To see explicitly that the component summands of W are stable for this A, write AT=−T(dI+U_ext). In the identification S=TᵀV*, the exterior action −dI−U_ext is Aᵀ on the parameter v; on S*/S, using x=Kv, its action is A since KAᵀ=AK. The exterior action preserves each clean component. On every nonzero dyadic discriminant summand the mod-two space is nonzero and a square-zero operator cannot be surjective. Counting at least one coinvariant per summand proves the sharper inequality. If independent component data detect s distinct **even**-Gram components which cannot charge high layers (for example by the [binary pure detector](Pure-Torsion-Detection.md)), their contributions to this count are still present and the effective charge is at most e(L)−s. Do not subtract odd-Gram components or count one component twice.

For an explicit F,G-only test write a(J)=Σaⱼ, b(J)=Σbⱼ for j∈J, and
```
 U_L(J)=min{a(J)+min(k(L^⊥),|J|t(L^⊥)),
            b(J)+min(k(L),  |J|t(L))}.
```
For J⊂{3,4,…}, writing J−1={j−1:j∈J}, the whole-minimum one-bit theorem yields
```
 Σ_{j∈J} fⱼ(C) ≤ max_L min{U_L(J−1), U_L(J)+e(L)}.
```
With J={35}, multiply this bound by 16 and subtract the exact R from the earlier note to bound 16 h₃₅(C)−||A||². Maximization over the trivial group includes L=0; we maximize over stable totally isotropic subgroups of H₂, not arbitrary subgroups of H. This is a sufficient exclusion test; it need not find a witness or solve the full open range.

## 4. Optional exact local filter and a rank-one illustration

The coisotropy test is necessary but does not assume that an arbitrary positive integral Gram form is a Gram of integer vectors in a standard Euclidean space. There is an independent finite **exact** filter for this more basic realizability issue. From G=dQ−Q² at d=4, all eigenvalues of G lie in [0,4]. If a nonzero integer column v occurs then vvᵀ≤G, so ||v||²≤4. List v in M∩ℤᴰ with that bound up to a global sign: its nonzero entries are at most four signed units, or a single ±2. There are O(|D|⁴) **types**, not necessarily polynomially many solutions. Solve the finite bounded integer equations
```
 Σ_v n_v vvᵀ=G,    0≤n_v≤min_{i:v_i≠0} floor(G_ii/v_i²).
```
For each solution retain the span over ℤ of the vectors with n_v>0. These are exactly the boundary lattices for *integer Gram factors* BBᵀ=G: the converse simply repeats each column n_v times. Intersect with F-invariance; possible obstructions to a full clean-host completion remain. This filter can rule out spurious candidates before doing Smith computations; it does not claim unrestricted extension.

For instance at boundary rank one write G=k ppᵀ with p a primitive integer column. Then k||p||²≤4, k a positive integer. Every candidate factor is p times a row of integers with squared length k. If k<4, the boundary lattice is uniquely ℤp; if k=4 then ||p||²=1 and only ℤp and 2ℤp are possible. These two possibilities really occur at the Gram-factor level (four unit columns or one doubled column). The actual pure discriminant at 2 has length v₂(k) in the saturated case, and vanishes in the doubled case. A doubled column must not be silently ruled out by treating every cut column as primitive.

## 5. A genuine full-matrix loss at arbitrarily high precision

The high-layer gap is not just an artefact of an abstract finite-group comparison. Use the original positive toral host H=T₈ (four fibers of two vertices, zero diagonal), with forward 2×2 edge blocks (1,1)ᵀ(1,−1) and their transposes on reversed edges; vertex order 0,…,7 is by fiber. H²=4I. Put C₀=2I+H, D={0,1,2,3}, and z=(−1,−1,−1,1,0,0,0,0)ᵀ. In coker C₀ its class has order exactly two: C₀(−e₀−e₁)=2z, and the row (e₁−e₄)ᵀ annihilates C₀ mod 2 but pairs oddly with z. In the true localized quotient the image of z is zero. Indeed choose the basis (−1,1,0,0),(0,0,1,1) of Bℤᴼ. In the resulting four-plus-two coordinates the integral vector (−1,0,0,0;−1,0) maps to (z_D;0,0) under C̃₀. The signed host and these identities are checked directly below.

Adjoin a single spectator to the defect, replacing C₀ by the full integer matrix
```
       [ C₀    z ]
 C_h = [  0   2ʰ ],       h≥2.
```
The real right kernel has spectator coordinate zero and is precisely the embedded old kernel. For A_h=C_h−4I, the residual A_h+4P_h is supported on the enlarged D: the old host satisfies C₀²=4C₀ and A₀=−4P₀, while the new column z is supported on D. Consequently the actual core is obtained from C̃₀ by exactly the same one-column operation with the image of z. The original cokernel embeds in the new one (look at the last coordinate); the new generator g satisfies 2ʰg=−[z] and has order exactly 2^{h+1}. It is torsion, and the quotient by the old cokernel is cyclic, so no generated torsion factor can have larger order. The old finite torsion is killed by 4 because C₀²=4C₀; likewise for its induced core. In the core the zero class of z makes the extension a direct sum with ℤ/2ʰ. Therefore the maximum finite dyadic order is 2^{h+1} in the full matrix and exactly 2ʰ in its core. In particular **at least one high layer is lost** at j=h+1, for arbitrarily large h (in fact the ambient layer there equals one, by splitting off the new generator modulo the old group or by cyclic generation after multiplication by 2ʰ).

The same effect can be obtained at **linear residual energy**, not just by a large spectator entry. Replace 2ʰ by the s-by-s upper bidiagonal matrix J with diagonal 4 and superdiagonal 1, and attach z only to its first column, treating the chain as defect coordinates. The new right kernel is still the old one with zeros appended. The appended relations express successive chain generators as (signed) multiples of the last generator and finally impose 4ˢg=±[z]; in the core the right side is zero. The old cokernels embed because J is rationally invertible. Thus the top finite exponents are exactly 2s+1 and 2s. In original Euclidean coordinates the energy excess is exactly
```
 R = ||z||² + ||J−4I||² = 4+(s−1)=s+3.
```
At s=17 this gives a full example with f₃₅(C)=1, f₃₅(C̃)=0, f₃₄(C̃)=1, R=20 and finite-threshold deficit 16−20=−4, not a positive deficit. In this bipartite unweighted signed host the head cost four is itself optimal for a nonzero integral vector in the positive host eigenspace: writing z=(x,y) in the two parts gives Wy=2x and Wᵀx=2y, hence ||x||²=||y||²≥1. Equality to one would require a host entry ±2, whereas all have absolute value ≤1. Thus ||z||²≥4; no claim is made about other heads, mixed interfaces or globally optimal constructions.

These are localized integer examples with an actual high-bit loss, **not proved to be global minimum representatives**. They do not show positive q33 deficit or disprove a stronger theorem specific to actual minimizers. They do rule out equal high layers deduced solely from these localization identities or the surviving exceptional-host cut mask. The retained mask passes the earlier connected/unit-peeling test; it does not follow that all other optimality conditions hold.

[Independent exact-arithmetic controls](evidence/cycle77-boundary-discriminant.py) · [receipt](evidence/cycle77-boundary-discriminant.log). On the signed ten-vertex toral host, defect mask 0xa4 (bits numbered from zero), the residual discriminant has dyadic generator rank two but only one A-coinvariant, and the exterior has exactly one even-Gram component. The checker finds 30 such strict improvements in its 446 signed-host cuts. This does not assert that the component actually causes any high-layer loss. Controls are ordinary finite computations, not Lean formalization.

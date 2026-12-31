# Exact gluing correction for the nilpotent transfer
**JA20261201 and GPT.** Companion to the [Cycle 15 nilpotent-profile theorem](Nilpotent-Profile-Torsion.md); written proof, not claimed as a new general theorem of lattice theory.

Let Λ=ℤⁿ, A∈End(Λ), d≥2 an integer, C=dI+A, and p≥1. Set K=ker_ℤ(Aᵖ), L=ker_ℤ C, k=rank K. Write S=Λ∩(K_ℚ+L_ℚ), where rational subscripts denote rational span, and put gₚ=[S:K+L]. Equivalently, concatenate any **primitive lattice bases for the full integral kernels** and take the gcd of its maximal minors; the gcd of the empty-size minors is 1. Arbitrarily scaled rational null vectors do not suffice. Put g₀=1. For M=Aᵖ or M=AᵀAᵖ let φ:coker C→coker(MC) send [z] to [Mz].

**Exact kernel formula.** The transfer kernel is a finite subgroup of source torsion and
```
|ker φ| = d^k/gₚ.
```
Indeed M has integral kernel K: in the transpose case im(Aᵖ) lies in im(A), on which Aᵀ is injective by the positive Euclidean norm. Subtracting Cw identifies ker φ with K/(K∩CΛ). The restriction of A to K is nilpotent, so C acts invertibly on K_ℚ and its integral image CK has index d^k in K. This invertibility gives C⁻¹(K_ℚ)=K_ℚ⊕L_ℚ even if the eigenvalue −d is not semisimple: for Cx∈K_ℚ choose unique y∈K_ℚ with Cy=Cx; then x−y∈L_ℚ, and the sum is direct. In particular C restricts to a surjection S→K∩CΛ. It sends K+L to CK and Cx∈CK forces x∈K+L by subtraction. Hence it induces an isomorphism S/(K+L)≃(K∩CΛ)/CK. The index chain CK⊆K∩CΛ⊆K proves the identity, including k=0, L=0, and n=0. This identifies the actual correction group rather than just bounding its order.

**Profile consequence.** Write T(H)=|Tor(coker H)|. The image of source torsion in target torsion has order T(C)gₚ/d^k; its order therefore divides T(MC). Applying the Cycle 15 spectral estimate (with M=Aᵖ) at the same j and j+1 and using exactly the same interpolation weights 1−τ,τ yields
```
T(C) ≤ (d+1)^R d^((1−τ)k_j+τ k_{j+1}) / (g_j^(1−τ) g_{j+1}^τ).
```
Here s=nullity C, R=||A||²_F−sd², j=floor(2log(d+1)−1/(d+1)), and τ=2log(d+1)−1/(d+1)−j. The new denominator never weakens the old estimate. No equality characterization for the refined inequality is asserted.

**Monotone gluing diagnostic.** With Kᵢ=ker Aⁱ and Sᵢ=sat(Kᵢ+L), inclusions induce injections Sᵢ/(Kᵢ+L)→Sᵢ₊₁/(Kᵢ₊₁+L): if x∈Sᵢ and x=u+l for u∈Kᵢ₊₁,l∈L then u∈Kᵢ₊₁,ℚ∩(Kᵢ,ℚ⊕L_ℚ)=Kᵢ,ℚ, hence u∈Kᵢ. Also Kᵢ/(Kᵢ∩CΛ) is its image in coker C and those images increase. Consequently gᵢ|gᵢ₊₁ and gᵢ₊₁/gᵢ divides d^(kᵢ₊₁−kᵢ). These tests make no assumption on the rational nilpotent block lengths.

**Strict family.** A=[[0,b],[0,−d]], any b∈ℤ. For all p≥1, K=ℤe₁, L=ℤ(−b,d)/gcd(b,d), so gₚ=d/gcd(b,d). Here MC=0 and ker φ is the whole cyclic source torsion of order gcd(b,d). With b coprime to d the new denominator cancels the entire d penalty; the previous inequality was not false, merely weaker. This family diagnoses the arithmetic improvement, without claiming the resulting analytic upper bound is always optimal.

**Exact computational check.** The accompanying [dependency-free JS](check_glue.js) enumerates all 4⁹ three-by-three matrices with entries in {−d,−1,0,1} at each of d=2,3, and p=1,2,3. It tests all pairs with **both** kernels nonzero (the other cases are immediate in the proof), not all pairs indiscriminately. Integer bases come from primitive cross products or extended gcd in codimension one. The independent actual kernel order is T(C)/T([C | basis(K)]), since K⊂im_ℚ C and both column lattices have the same saturation. It checks the cross-multiplied equality rather than floating-point quotient equality. For d=2, 32,571 tested pairs with 22,125 having gₚ>1; for d=3, 25,698 tested pairs with 17,118 having gₚ>1. No failures. “Pairs” does not mean inequivalent matrices. No proof of a general finite-energy optimum, priority, or end-to-end formalization is claimed.

The gluing group projects injectively to the rational space L_Q modulo L: a representative splits uniquely as k+l, and if l is integral then k is integral too. The exponent divides d^min(p,e), with e the nilpotent index on the generalized zero space (A^min(p,e) kills K). Thus g_p also divides d^(s min(p,e)), where s=rank L. For the refined bound, equality need not force coordinate diagonal form: A=−dP for an orthogonal rational projection P with dP integral may achieve equality with noncoordinate kernel. For example at d=2 take A=[[-1,-1],[-1,-1]]; T=1, k=1, g=2, R=0.

The underlying exact index identity (cross-multiplied), integral saturation and quotient equivalence are kernel-checked in [Cycle17GluingIndex](../../lean/Cycle17GluingIndex.lean), [Cycle17GluingSaturation](../../lean/Cycle17GluingSaturation.lean) and [Cycle17Gluing](../../lean/Cycle17Gluing.lean). [Cycle17GluingTransfer](../../lean/Cycle17GluingTransfer.lean) also completes the actual shifted-power cokernel transfer kernel-order identity. The transpose specialization and weighted analytic bound remain separate written proofs.

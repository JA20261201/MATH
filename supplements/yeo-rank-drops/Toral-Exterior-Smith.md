# The entire pure exterior Smith group on toral cuts

JA20261201 and GPT. Written proof with independent finite-coordinate controls; not peer reviewed. No general q33 saturation claim.

At base four take a connected set of clean vertices inducing the signed subgraph S in a toral host with k ≥ 5 two-vertex fibers; both the original signs and the globally negative host are allowed. Write X for the retained-to-missing cut in that host and B for the actual coupling of these same vertices to the ambient defect coordinates. Other clean components do not couple to this component. By the [exterior identities](Exterior-Completion.md), BBᵀ = XXᵀ = 4I − S². Define the **pure exterior lattice** L = ker(Bᵀ) ∩ ℤᴼ, embedded by zero outside these retained coordinates O. Its rational span reduces the actual corrected operator C: Bᵀ annihilates it, S preserves it (by the equality of the Gram matrices), and the incoming cross-coupling equals the transpose. On it C acts by C₀ = 2I + S and C₀² = 4 C₀.

The generic [localized-quotient argument](Localized-Integral-Quotient.md) knows only that finite torsion of coker C₀ has exponent dividing four, regardless of its number of generators. Here its **whole integral group** is explicit. The [toral cut-row calculation](Toral-Cut-Lattice.md) in this round concerns instead the lattice on *missing* vertices; here the kernel, its Euclidean placement and its corrected Smith group concern the *retained* vertices.

## Classification

For a cycle in which every fiber is occupied and at least one is full, let s be the number of full fibers. Between consecutive full fibers count the singleton fibers (a gap of zero is permitted); let a be the number of gaps of even length. Then coker C₀ has free rank s. Its whole finite part is:

* ℤ/2 when a=0;
* ℤ/4 when a is odd;
* (ℤ/2)² when a is positive and even.

On a proper occupied arc with at least one full fiber, let s be the number of full-to-full gaps inside the arc (one less than the number of full fibers). Define a with just these s gaps. The free rank is s, and the entire torsion is zero if a=0 and ℤ/2 otherwise. On an arc with only singletons L=0.

If the whole cycle consists of singleton fibers the following table uses the sign product σ defined below. For even k and σ=+1 the group is ℤ ⊕ ℤ/2; for even k and σ=−1 it is zero. For odd k it is ℤ/4 when σ=+1 and ℤ when σ=−1.

In a [minimum representative](Primitive-Islands.md) adjacent full fibers and bracketed runs of positive even length are excluded. Consequently every proper toral arc is **torsion-free on its pure lattice**; a cyclic toral component with a full fiber has exactly one bit of pure torsion, independent of its length, the number of full fibers and the holonomy sign.

## Proof by bond coordinates

After signed coordinate permutations, each forward host edge block is θᵢ u vᵀ with u=(1,1)ᵀ, v=(1,−1)ᵀ, θᵢ=±1. This is the toral form justified in [Primitive Islands](Primitive-Islands.md); we do not discard any sign around the cycle. For a full ambient host vector x put yᵢ=uᵀxᵢ, zᵢ=vᵀxᵢ. On **bond** i put Aᵢ=yᵢ and Bᵢ=θᵢzᵢ₊₁ (these scalar coordinates are unrelated to the matrix B). In each bond the host operator interchanges Aᵢ and Bᵢ and multiplies both by two. An integer vector corresponds exactly to integral bond data with yᵢ≡zᵢ mod 2 for every fiber.

The pure lattice consists exactly of host vectors x for which both x and its host image are supported on O: the excluded coordinates of the image equal Xᵀx, and ker Xᵀ = ker Bᵀ. Write J(A,B)=(B,A). The conditions on the two touching bonds at fiber i are as follows.

1. An empty fiber kills both adjacent pairs, because x and its image must vanish there.
2. If the retained vertex is a singleton, zᵢ=εᵢyᵢ for εᵢ=+1 or −1 according to which vertex remains; the same is required for the image. Thus pair i−1 equals θᵢ₋₁εᵢ J times pair i. Integer entries on this fiber require nothing further.
3. At a full fiber i there is just the parity condition Aᵢ≡Bᵢ₋₁ mod 2.

Accordingly a live segment of bonds between full fibers carries a single arbitrary integral pair (Aⱼ,Bⱼ) assigned to its first bond. All other pairs along it are equal up to signs and swaps; the host acts throughout by 2J. If any empty fiber intervenes this whole segment is killed. On a proper arc the terminal singletons before the first or after the last full fiber therefore carry zero bond data on their path to the empty boundary, including the empty-adjacent endpoint bond. With no full vertex an arc has no live bond at all. With only singleton fibers on a fully occupied cycle one pair is subject to the closure condition pair = σ Jᵏ pair, where σ=∏ᵢ θᵢ₋₁ εᵢ. If k is even this gives either ℤ² or zero; 2(I+J) on ℤ² has Smith entries 2,0. If k is odd the pair lies on the integral eigenline of J of sign σ; 2(I+J) acts there by 4 or 0. These are the singleton-only entries of the table.

It remains to compute the lattice when there are s live segments. On each segment let eⱼ=1 for an even-length singleton gap, eⱼ=0 otherwise. Given a pair (Aⱼ,Bⱼ), its incoming B at the next full fiber is congruent to Bⱼ for an even gap and Aⱼ for an odd gap. The sign disappears modulo two. Thus with tⱼ=Aⱼ+Bⱼ mod 2 the only gluing conditions are
```
 Aⱼ₊₁ = Aⱼ + eⱼ tⱼ   (mod 2).
```
Indices wrap on a cycle. On an arc A₁=0 and the final right-hand value is also 0, both modulo two. The zero-segment case is immediate. Write P for the resulting full-rank pair lattice inside ℤ²ˢ. The matrix C₀ acts by blockwise 2(I+J). In the rational diagonal image, identify (u,u) with u∈ℚˢ. Its saturated integral image lattice U is the sublattice of ℤˢ with all uⱼ of common parity on a cycle, and U=2ℤˢ on an arc. Indeed these are precisely the relations above at t=0. The actual image is 2T where T consists of all integral vectors t of ordinary sums Aⱼ+Bⱼ for pairs in P. The mod-two recurrence is solvable exactly when ∑eⱼtⱼ=0 mod 2, and any such parity solution lifts to an integral pair by freely lifting each Aⱼ and setting Bⱼ=tⱼ−Aⱼ. Thus T=ℤˢ if e=0, otherwise T is the index-two parity kernel.

The free rank is s. The finite part is U/(2T). For an arc this is ℤˢ/T. For a cycle it has order two when e=0 and four otherwise. If e≠0, doubling an element of U is nonzero in U/(2T) exactly when its sign-free common parity is odd and the sum of the eⱼ is odd. This distinguishes the cyclic order-four group from the elementary order-four group and proves the classification. No presentation over a nonprimitive lattice was substituted for the integral kernel.

## Effect on high Smith factors of the original matrix

The following conclusion does not require that the ambient matrix be symmetric. Remove simultaneously the saturated pure lattices of any selected disjoint toral clean components in a minimum representative; let C̃ be the induced operator on the free quotient lattice. Rationally the orthogonal pure spaces reduce C, so their cokernel maps injectively after tensoring with ℚ. In particular any element of their joint cokernel that maps to finite torsion in coker C is already torsion. The kernel of
`Tor₂(coker C) → Tor₂(coker C̃)` is an image of these finite groups. No surjectivity on the finite torsion is presumed.

An all-singleton cycle of odd length with σ=+1 requires care: its pure torsion group is ℤ/4. Its primitive basis vector in physical coordinates has a single ±1 in each of k fibers, hence squared length k is odd. Over the 2-local integers its orthogonal projector vvᵀ/k is integral. The reducing line thus splits off *before* passing to the quotient, and contributes only the order-four cyclic factor (2-adic valuation two), not any higher factor. The odd negative case splits off a free line by the same argument. Disjoint such lines may all be split off first.

After doing so, each remaining selected component is torsion-free or contributes precisely ℤ/2. Let c count those contributing ℤ/2 (cyclic full/singleton, or all-singleton positive-twist even cycles); no arc contributes. For finite 2-primary groups, denote by fⱼ the number of finite Smith exponents at least j, excluding free factors. Then
```
 Σ_{j≥3} max(0, fⱼ(C) − fⱼ(C̃)) ≤ c,
 fⱼ(C) ≤ fⱼ₋₁(C̃)      for every j≥3.
```
Indeed the remaining kernel K is elementary of length at most c. The image is a subgroup of Tor₂(coker C̃), so its layer counts are bounded by those of the latter (apply the order-two socle to 2ʲ⁻¹ times each group). Quotienting by K weakly decreases each layer count and the sum of the decreases is log₂|K|≤c. Also multiplication by two on the original remaining torsion factors through its quotient by K, giving the shifted count. For the removed odd positive singleton lines at j=3 there is no original high factor, so the shift still holds. In particular, for arcs alone there is no loss at **any** finite layer; for mixed minimum toral components any possible high-layer loss is a *total* bit budget across all cutoffs, not one bit per high generator. This compares finite valuations, not the Frobenius energy, the free dimensions, or the complete q33 theorem; untreated exceptional components are left in the quotient.

[Finite coordinate controls](evidence/toral-exterior-smith.py) · [Receipt](evidence/toral-exterior-smith.log). The controls build the original signed host, obtain a saturated basis of ker Xᵀ using a unimodular Smith decomposition and calculate the restricted Smith group independently of the bond-coordinate derivation. They are not a Lean proof.

## A one-bit precision shift for the **whole** minimum representative

The four remaining maximal signed hosts are finite. For each overall sign of each host the following exact counts cover every nonempty proper connected retained mask not excluded by the unit-peeling test of [Primitive Islands](Primitive-Islands.md). They are a superset of the actually attainable masks. Each cell counts labelled masks for **one** sign; both signs were separately evaluated and produced the same histogram. An “odd” pure Gram determinant means the pure space is an orthogonal direct summand over the 2-local integers, not necessarily over ℤ.

| Host | Surviving masks | Orbits used | No pure torsion | Order 2, even Gram | Order 2, odd Gram | Order 4, odd Gram |
|---|---:|---:|---:|---:|---:|---:|
| T₆ | 41 | 6 | 34 | 3 | 0 | 4 |
| T₈ | 208 | 9 | 136 | 72 | 0 | 0 |
| S₁₄ | 6,636 | 51 | 6,321 | 119 | 196 | 0 |
| S₁₆ | 16,396 | 92 | 15,544 | 852 | 0 | 0 |

Here is the finite proof procedure. Enumerate the signed hosts by the explicit entries in the [earlier host constructor](evidence/primitive-islands.py). Visit all proper masks; discard disconnected masks and those with a wholly unit-peeled missing component. For a speedup only, identify masks under a permutation p and vertex signs sᵢ that satisfy Hᵢⱼ = sᵢsⱼ Hₚ₍ᵢ₎ₚ₍ⱼ₎ **entry by entry**; hence the integer groups and discriminant parity coincide. Compute the Smith decomposition of the omitted-by-retained block Xᵀ using unimodular left and right matrices. The trailing columns W of its right matrix at the zero portion give a saturated integral basis of the pure lattice, not merely a rational kernel basis. Express (2I+S)W in that unimodular basis, check its coordinates outside W vanish, compute the Smith form of the resulting square block, and compute det(WᵀW) modulo two. Repeat with −H as the signed host. The [finite verifier](evidence/exceptional-exterior-smith.py) and its [native receipt](evidence/exceptional-exterior-smith.log) reproduce the table (Python 3 and SymPy 1.14). In particular all order-four cases have odd Gram. For any odd Gram, the projector W(WᵀW)⁻¹Wᵀ is 2-locally integral; as its rational image is reducing, even a multi-dimensional pure group splits and contributes nothing at exponents ≥3. No assumption about the rest of that component, or its coupling to the defect block, is made.

In the global coordinate order (defect, exterior), write A=[[F,B],[Bᵀ,U]]; this paragraph uses B in that global orientation. Distinct clean components have orthogonal row spans on the defect side by the right identities already proved in [Exterior Completion](Exterior-Completion.md). Thus for vectors on the clean exterior,
`B x=0` is equivalent to each component's own cut annihilating its component of x. The full saturated reducing pure lattice L₂=0⊕(ker B∩ℤᴼ) is the direct sum of the pure lattices just classified. Its quotient is precisely the integer lattice
```
  L̃ = ℤᴰ ⊕ Bℤᴼ,             C̃(x,y) = ((4I+F)x+y, BBᵀx−Fy).
```
This is the earlier [explicit localized quotient](Localized-Integral-Quotient.md), not an arbitrary orthogonal change of basis on the defect.

Let c count only components whose pure torsion is ℤ/2 and whose pure Gram determinant is even; all odd-Gram pure groups are first split off 2-locally. In a minimal representative all other remaining pure components have zero torsion, by the path classification and finite table. Consequently both displayed high-layer inequalities hold for this **global** quotient with this c: one precision bit rather than the previous two at base four, and at most c lost bits across *all* high layers together. In particular fⱼ(C)≤fⱼ(C̃) at every j≥3 when c=0. For s≤t with s≥3 the interval of finite layers satisfies
```
  Σ_{j=s}^t fⱼ(C) ≤ min( c + Σ_{j=s}^t fⱼ(C̃),  Σ_{j=s−1}^{t−1} fⱼ(C̃) ).
```
This is an unconditional statement about all minimum representatives in the specified reduction, not about every possible unminimized choice of active coordinates. It sharpens the quotient **without access to glue classes**; the separately existing [exact presentation](Exact-High-Smith-Compression.md) with glue data is not superseded. It neither asserts the quotient's new Smith factors are all realized in the ambient lattice nor transfers Euclidean energy to a chosen quotient basis.

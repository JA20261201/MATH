# Characteristic onset of non-coordinate optimal rank loss for affine orthogonal arrays

**JA20261201 and GPT · Research note, 28 December 2026.** Independently checked written proof; not Lean-certified or peer-reviewed. Scope: the affine four-index, length-four, strength-two array only. This is an equality-case result, not a claim to have improved the numerical optimum in the already known large-grid regime.

## Setup and result

Take k = F_q of odd characteristic p, λ ∈ k ∖ {0,1}, n = q², C = {(a,b,a+b,a+λb)}, and let T be its indicator tensor. The integer lift is X = 2T + R + 2Q B with unconstrained integer tensors R, B, positive integer Q, and energy E = ∑ R_i². Minimize E over ordinary complex CP rank ≤ n−j or its complex border-rank analogue. Call a residual a coordinate deletion when it equals −2 on j codewords and zero everywhere else. We describe R, not B; there is no claim that an arbitrary lift attaining equality must have B = 0.

Fix 1 ≤ j ≤ n and ℓ = n−j+1. A self-contained sufficient high-precision hypothesis is
  2Q > (2 + 2√(j/ℓ))^ℓ.                         (H_j)
Take (H_i) for every i up to the claimed onset when comparing different loss indices. The unoptimized uniform hypothesis 2Q > (2+2√n)^n suffices. Put s = [F_p(λ):F_p], t = p^s, and h = p for s=1 and p² otherwise.

1. Both optima at j under (H_j) equal 4j. This value follows from the known high-precision spectral mechanism; the new content is the structure of optimal residuals.
2. Every optimizing R satisfies j = m + hN, where m is the number of full codeword deletions and N is the number of nonzero off-codeword transpose orbits. In particular every optimum with j<h consists of coordinate deletions, even for the relaxation imposing only the three balanced matrix-rank bounds.
3. A concrete nondeletion residual at j=t attains 4t with B=0 and exact ordinary and border ranks n−t. Consequently, for s≤2 the first possible nondeletion optimum occurs precisely at j=h=t. This includes every odd prime alphabet (h=q=p), and quadratic slopes over arbitrarily large odd extension alphabets (h=t=p²). For s>2 the proof gives only h≤first onset≤t; do not claim equality here.

## Proof

**Integral minor transfer, with unbounded B.** Each of the three two-against-two flattenings of T is a permutation P, with rows and columns naturally indexed by codewords. In a square ℓ-minor of the integer matrix Z=2P+R', the determinant is divisible by 2Q, since the corresponding X minor vanishes (including for border rank). Here R' denotes the cut flattening of R. If E≤4j, the Frobenius norm of the ℓ-block is at most 2√ℓ+2√j. Hadamard or the geometric-mean inequality for singular values bounds the absolute determinant by the right side of (H_j). Thus the determinant is zero and rank Z≤n−j. Apply this separately to every balanced cut. Relabeling by the codeword row and column makes P=I; the R' diagonals are exactly the same R_c across cuts.

**Forced projectors.** On a j-dimensional orthonormal subspace of ker(2I+R'), R' equals −2I, so E=‖R'‖²_F≥4j. At equality R' must vanish on the orthogonal complement (account for every term of its Frobenius norm in an extended orthonormal basis), hence R'=−2P_j for an orthogonal projection P_j of rank j. Removing any j codeword atoms gives E=4j and an ordinary-rank upper n−j, proving both optima. Each R' is symmetric and (R')²=−2R'. Its diagonal entries are 0,−1,−2 since it is real and integral. For diagonal 0 or −2 there are no off-diagonal entries in that row; for diagonal −1 exactly one off-diagonal entry is nonzero, equal to ±1. The fractional rows therefore form a matching in each cut. The trace identity gives j=m+(number of nonzero off-codeword cells)/2.

**Transpose group.** Write a cell as (a,b,a+b+u,a+λb+v), with x=(a,b) and e=(u,v). At a fixed balanced cut its two labels determine codewords c_L,c_R. Transposition interchanges the two labels; in symbol coordinates the transposed cell is c_L+c_R−z. Therefore its base and syndrome are (x+t_i(e),−e), in the order 12|34, 13|24 and 14|23, where
  t_A=(u−ξ,ξ), ξ=(v−u)/(λ−1);
  t_B=(v,u); t_C=(u,v/λ).
These formulas follow by solving the two equations imposed by each pair of symbols; e.g. at cut B the two label bases are x+(0,u) and x+(v,0). Among the even words the induced translations at syndrome e form W = span_Fp{w,−w/(λ−1)}, w=(v−u,u−v/λ), since these vectors equal t_B−t_C and t_A−t_C; any even word is a product of ordered pairs. If e≠0 then w≠0. Thus |W|=h; the two generators are scalar-collinear over k but independent over F_p precisely for λ∉F_p. The two syndrome signs are distinct in odd characteristic, so every off-codeword orbit consists of 2h cells. Symmetry in each cut preserves signed entries, not just support, so nonzero off-codeword cells are a disjoint union of N entire orbits. Substitution in the trace identity proves (2).

**Complex CP upper, not just cut ranks.** Embed K=F_p(λ) into k and its K² subarray into C. Write T_K = Σ_{u∈K} e_u⊗D_u with the fourth symbol written first. Each D_u consists of t coordinate atoms. Let L=Σ_u D_u; its entries on K³ are δ_{c=a+b}. The t additive characters of K give the t-term complex CP decomposition
  L(a,b,c) = (1/t) Σχ χ(a)χ(b)conj(χ(c)).
Choose α≠β in K, b₀=(e_α+e_β)/2, and let P project onto span(e_α−e_β). Define X to equal 2(I−P)T_K on the subarray, plus the unchanged 2T from the n−t² other codewords. The identity
  (I−P)T_K = b₀⊗L + Σ_{u∉{α,β}} (e_u−b₀)⊗D_u
costs at most t+(t−2)t=t²−t products, yielding total rank ≤n−t. R=−2P T_K is −1 on 2t words with fourth symbol α or β, and +1 on the corresponding 2t swapped off-codeword cells. They are distinct because the other three coordinates determine a unique word. Hence E=4t. Every balanced flattening of T_K is a permutation of order t²; on the side containing the fourth symbol it has been multiplied by (I−P)⊗I_t, of rank t(t−1). The n−t² remaining codewords occupy distinct rows and columns outside K² on both sides of each cut, because either pair of coordinates in K uniquely decodes a word in K². Thus each cut rank is n−t. The construction has exact ordinary and border ranks n−t. Its algebra and rank do not need (H_j); the optimality statement does.

## Further necessary geometry (separate from the main result)

If N=1, at the positive-syndrome half of its orbit the base elements are x+W. In cut A the fractional-label set is the union of x+W and x+t_A+W. The two cosets are distinct because the h disjoint matching edges have 2h end vertices. Cut B gives the same union as x+(0,u)+W and x+(v,0)+W, as its fractional diagonals have the same codeword labels in every cut. Consequently (0,u) or (v,0) lies in W⊆k w, which implies u=0, v=0, u=v or v=λu. Thus any single nonzero orbit, including when some full deletions are present, has a one-symbol error direction. If h=q its two fractional cosets are complete affine fibers. This necessary condition does not assert optimality of a same-sign pair projector for CP rank.

## Relationship to earlier work and limitations

The repository's [one-loss equality classification](One-Loss-Equality-Classification.md) treats one rank loss and arbitrary d by support reconstruction. The high-precision spectral law is prior; compare [high-precision uniform spectrum](High-Precision-Uniform-Spectrum.md). No claim of global literature priority has been established. New contribution here: the affine transpose action, its orbit length and the matching count yield rigidity for multiple losses up to h−1 and the explicit localized Fourier construction attains its boundary for slopes of field degree one or two. Does not settle mixed small-Q/aliasing, even characteristic, or the higher-degree gap; a full Lean formalization remains outstanding.

## Stronger dimension-free sufficient precision from the existing repository

The direct elementary (H_j) proof above is independent. For actual application one need not increase Q with q or j: the previously written matrix lemma in [One-Cut-Uniform-Modulus.md](One-Cut-Uniform-Modulus.md) explicitly gives equality F=−dP on every separating cut, with unrestricted integer B, whenever ln|dQ| ≥ d² ln d + 3d + 2(ln d)². Taking d=2, the exact sufficient condition is 2Q ≥ 16 exp(6 + 2(ln 2)²); in particular every integer Q ≥ 8437 satisfies it. This single bound certifies the entire characteristic-onset theorem for all sizes, slopes and losses at once. It is not a sharp threshold claim. Alternatively [High-Precision-Uniform-Spectrum.md](High-Precision-Uniform-Spectrum.md) permits a prime power P^a dividing 2Q with P^a > 2·3^(4j) for equality classification at index j. Here P denotes a divisor prime of the modulus, unrelated to the characteristic p of the alphabet.


The [exact construction checker](new-evidence/check_characteristic_onset.py) independently verifies sample prime-field and quadratic-field residuals, transposition invariance and matrix ranks; it cannot substitute for the Fourier decomposition proof or the universal orbit argument.


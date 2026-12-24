# Exact plateau under SCC composition of zero-primary classes

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This written proof combines the nilpotent-primary subclasses with the block-kernel-count inequality. It permits arbitrary directed cross-block entries and globally defective eigenvalues, but imposes an explicit condition on each singular diagonal SCC. No unrestricted new threshold is claimed. The later [norm-aware truncated torsion theorem](Norm-Aware-Truncated-Torsion.md) improves this same local class to the ideal q=b d² for d=4,8,16,32,64, with arbitrary retained irreducible degrees.

Let d=2^b≥2, N=d·2^q, A integral, C=dI+A, E=||A||²_F, h number of Smith factors of C divisible by N including zeros. Form the directed support graph of A off the diagonal (arc i→j when i≠j and A_ij≠0). Order its strongly connected components so A and C are block upper triangular; use their actual integer principal blocks A_i,C_i.

Let c≥b be any valid spectral coefficient of the following form: for every retained product f of even-constant irreducible monic integer factors of a characteristic polynomial with roots excluding 0,−d, write X for summed squared moduli of these roots, and suppose ν₂ f(−d)≤c X. The general coefficient c=(1/2)log₂(d²+d+1) is proved in [nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md). For d=4, the stronger c=184/(125 ln2) is proved and independently audited in [cyclotomic spectral charge](Cyclotomic-Spectral-Charge.md) via exact interval certificate. This latter c>2 because ln2<.694, and c<34/16 by the certified comparison 184/125<(34/16)ln2.

Define q0=ceil(d² c), M=b+q0, c'=q0/d²≥c≥b. Assume every singular block C_i satisfies:
- eigenvalue −d of A_i is semisimple;
- either eigenvalue 0 of A_i is semisimple, or its generalized zero primary subspace L0_i is invariant under A_iᵀ A_i.
Nonsingular C_i require no hypothesis. Then E≥d²h whenever q≥q0. In particular this gives d4,q≥34 using the cyclotomic coefficient; d8,q≥199 and d16,q≥1036 with the general coefficient. Diagonal deletion realizes sharp cost d²k within this class. Cross couplings can make global −d or zero defective, so the statement concerns local primary data.

## 1. Truncated 2-adic length and composition

For any integral square B let v_j∈Z_{≥0}∪{∞} be the 2-adic valuations of its Smith factors, counting zero factors as ∞. Define
H_t(B)=log₂|ker(B mod 2^t)|=Σ_j min(v_j,t),
L_{b,M}(B)=H_M(B)−H_b(B)=Σ_j[min(v_j,M)−min(v_j,b)].
These formulas follow directly by Smith reduction.

For block triangular B=[B1 T;0 B2], work modulo 2^t. Projection of ker B onto the second coordinate has image equal to the kernel of the obstruction map ker B2→coker B1 sending x to [Tx]. Its fibers have cardinal |ker B1|. If i_t denotes log₂ size of the obstruction image, then
H_t(B)=H_t(B1)+H_t(B2)−i_t.
Hence
L_{b,M}(B)≤L_{b,M}(B1)+L_{b,M}(B2)+i_b.
The image obstruction modulo 2^b has size≤|im(T mod2^b)|≤2^{b rank_Q T} by the Smith form of T. Since rank_Q T≤number of nonzeros≤||T||²_F (T integral), i_b≤b||T||²_F. Inducting over SCC blocks yields
L_{b,M}(C)≤Σ_i L_{b,M}(C_i)+b Σ_{i<j}||A_{ij}||²_F.   (1)
No simultaneous integral diagonalization or control of global Jordan form is required.

## 2. Singular diagonal block

Fix A_i and C_i singular, real nullity s. Since −d semisimple, algebraic multiplicity a=s and im_Q C_i∩ker_Q C_i={0}. Quotient the saturated kernel lattice L=ker_Q C_i∩Z^m. Induced C' is nonsingular over Q. The natural map Tor(coker C_i)→coker C' is injective: if a torsion representative x∈im_Q C_i has image zero in coker C', write x−C_i y∈L for some integral y; this difference belongs both to im_Q C_i and ker_Q C_i, so is zero.

On this quotient remove saturated generalized-zero primary of A' (the original zero-primary data unchanged under the distinct −d quotient). Its nilpotent block N0 has rank J and dimension z. The finite cokernel exact sequence with G0=coker(dI+N0), G'=coker C', GD=coker CD gives |dG'| divides |dG0||GD| since G0[d] injects into G'[d]. Also |dG0|≤d^J via |G0|=d^z, |G0/dG0|=|coker(N0 mod d)|≥d^(z−J), using Smith rank. Consequently
log₂ |d Tor(coker C_i)|_2 ≤ bJ+ν₂ det CD ≤ bJ+cX,
where X is the squared spectral energy of retained even-constant factors as above (odd-constant factors contribute no 2-adic valuation).

By local zero-primary hypothesis, the energy bound E_i=||A_i||²≥d²s+J+X holds (see full proof in [nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md)): if zero semisimple then J=0 and Schur suffices; otherwise rational L0 invariant under integer Gram, so positive restricted Gram root product integer≥1, trace≥J, and the complementary orthonormal block contributes ≥d²s+X by Schur. Since c≥b, get log₂ |dTor|_2≤c(E_i−d²s).
Therefore
L_{b,M}(C_i)
≤(M−b)s + Σ_finite max(v_j−b,0)
=q0 s+log₂ |d Tor(coker C_i)|_2
≤q0 s+c(E_i−d²s)
≤c'E_i.   (2)
Last step uses q0=c'd² and E_i≥d²s.

## 3. Nonsingular diagonal block

Here no primary hypothesis is needed. We give the elementary graph determinant estimate (same determinant-support method used in Yeo's nonsingular analysis; no unverified external theorem necessary).

Let the weakly connected support of this SCC have v vertices and edge/loop weight ℓ=Σ |(A_i)_{kl}|. For v=1, if ℓ=0 det C_i=d and L=0; otherwise the argument below applies. A weak spanning tree of off-diagonal support has v−1 edges. Choose one signed unit entry along either available direction for each edge, giving T. The bipartite support of dI+T is a tree: diagonal matching contraction produces the chosen undirected spanning tree, with 2v vertices and 2v−1 edges. Every square minor has at most one perfect matching (two would give an alternating cycle), hence any r×r minor magnitude≤d^r. Remaining integer entrywise correction A_i−T can be represented as p=ℓ−v+1 signed unit edits. Determinant multilinearity over these edits bounds
|det C_i|≤d^v(1+1/d)^p:
for any selected k edits with distinct used rows and columns, cofactor of size v−k contributes at most d^(v−k); conflicts contribute zero; at most binomial(p,k) choices. If ℓ≥v, p≥1 and ratio to d^ℓ is ≤d((d+1)/d²)^p≤(d+1)/d<2. Thus |det C_i|<2d^ℓ, and integrality implies ν₂ det C_i≤bℓ. Since L_{b,M}≤Σ v_j=ν₂ det C_i for nonsingular matrices,
L_{b,M}(C_i)≤bℓ≤b E_i≤c'E_i.

If ℓ=v−1 then p=0, the support consists exactly of the chosen directed unit tree with no loops. It has no directed cycle, so det C_i=d^v. If all v_j≤b then L=0; otherwise one finite v_j>b contributes at least b to Σ min(v_j,b), giving L_{b,M}≤Σ(v_j−min(v_j,b))≤bv−b=bℓ. Again ≤c'E_i. These cover all weakly connected diagonal SCCs.

## 4. Conclusion and exact thresholds

Insert (2) and nonsingular block bound into (1), using b≤c'. Because Frobenius energy partitions exactly into principal and cross-block energies, L_{b,M}(C)≤c'E. When q≥q0, each Smith factor divisible by N has v_j≥b+q≥M (including ∞) and contributes exactly M−b=q0. Hence q0 h≤L_{b,M}(C)≤c'E, yielding E≥d²h.

Threshold comparisons:
- d4 with cyclotomic c: 184/125<(34/16)ln2 and ≥(33/16)ln2 (the latter from ln2<.694). Thus q0=34, c'=17/8≥b.
- d8 general c: 2^198<73^32<2^199, q0=199.
- d16 general c: 2^1035<273^128<2^1036, q0=1036.
All are exact integer or certified logarithm comparisons. d2 universal theorem already stronger.
The diagonal projection A=−d diag(1,…,1,0,…,0) satisfies all local hypotheses and realizes equality in dimension n≥k.

No claim of global semisimplicity, no unrestricted q34/q36 result, no Lean verification.

# Localized arithmetic core: exact quotient and one-factor precision comparison

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Companion to [sparse residual localization](Sparse-Residual-Localization.md). This is an independently reviewed written local quotient theorem, not a solution of q34 saturation. The localization theorem was independently audited: its integral quadratic identity, good-column symmetry, radius-two graph argument and count are valid. Below, take any coordinate set D such that Z=A+dP has zero rows and columns outside D, with P the orthogonal projection onto ker C, C=dI+A. Localization supplies |D|<=K_d R where R=||A||²-d² dim ker C and K_d explicit. Coordinates outside D need not form a separate integral projection block.

## 1. Local block identities

Permute coordinate indices so D first, and write
 A = [[F, B], [Bᵀ, U]].
Indeed off-D rows/columns of A equal those of -dP, so the outside block U is integral symmetric and off-diagonal blocks are transposes. Let m=|D|. From ZP=0 (A=-d on im P), exact identity
 M=A C = d(I-P)Z+Z²
has zero columns outside D. The off-D column blocks yield
 B(dI+U)=-F B,
 U²+dU=-BᵀB.
In particular U commutes BᵀB, so W=im_Q Bᵀ and W^⊥=ker_Q B are invariant under U, using symmetry. Thus rational orthogonal subspaces
 S=Q^D⊕W, S⊥=0⊕W⊥
reduce A and C, and C²=d C on S⊥, either directly from U²+dU=-BᵀB or from Z annihilating off-D coordinates. The rank r=dim W<=m. From P²=P,
 BBᵀ = d² P_{D,Dc}P_{Dc,D}=d²(P_{D,D}-P_{D,D}²),
so ||B||_F²=tr BBᵀ<=d² m/4 because the principal symmetric P_{D,D} is a positive contraction (its eigenvalues in [0,1]). All of these identities also cover B empty or r=0.

## 2. Exact computable integral quotient without Smith equality assumption

Let the ambient lattice be Λ=Z^n and L2=0⊕(W⊥∩Z^{Dc}) (primitive saturated invariant lattice). Consider the homomorphism
 φ:Λ→L̃=Z^D⊕B Z^{Dc},  φ(x_D,x_o)=(x_D,Bx_o).
It is surjective by definition and has kernel L2. It identifies Λ/L2 with the explicit free abelian lattice L̃ of rank m+r<=2m, not necessarily carrying the standard Euclidean metric. Write G=BBᵀ. From block multiplication and B(dI+U)=-FB, the induced endomorphism of C on L̃ is
 C̃(x,y) = ((dI_m+F)x+y, Gx-Fy).
This formula is integral on the lattice L̃: Gx∈B Z^{Dc}, and Fy∈B Z^{Dc} since y=Bz and F B z=-B(dI+U)z. It depends only on the localized integral block F and cross block B. The matrix of C̃ can be computed in any integer lattice basis of B Z^{Dc} (via column Hermite normal form); one must not replace that lattice with W∩Z^{Dc} or standard full Z^D unless justified.

The exterior part of A is not needed to form the quotient. B has nonzero columns only in the graph neighborhood of D, bounded in original localization proof by squared norms:
 #off-D neighbors<=4d² |D|+4R.
Thus F and B with zero columns omitted have bounded coordinate description in terms of R,d. The earlier note also makes M=A C itself an integral small-support transfer matrix. The new contribution here is an explicit actual lattice quotient of C, with reducing rational complement and precise one-factor precision comparison, not merely a separate multiplication target; do not claim the general transfer principle itself is new.

## 3. Exact bound on torsion-kernel and high Smith factors

The short exact sequence of invariant free lattices 0→L2→Λ→L̃→0 induces a right-exact sequence
 coker(C|L2) → coker(C|Λ) → coker C̃ →0.
The first map need not be injective integrally. However its rationalization is injective because C reduces on the rational direct sum S⊥⊕S; its rational map is inclusion of the direct rational cokernel summand. Therefore any element of coker(C|L2) whose image in the ambient cokernel is finite torsion must itself be torsion (tensor with Q gives kernel zero).

On L2 we have C²=d C, so its finite cokernel torsion is killed by d: an integer representative z of a torsion class lies in im_Q C|L2, hence Cz=d z, and Cz belongs to C L2. This proves that the kernel of the induced map
 T = Tor coker(C|Λ) → T̃ = Tor coker C̃
is killed by d. No surjectivity of this restricted torsion map is claimed; the full cokernel map is surjective.

For any j>=0, its restriction to d^j T has kernel in (d^j T)[d]. Hence
 |d^{j+1}T| = |d^j T|/|(d^j T)[d]| <= |image(d^j T)| <= |d^j T̃|.
The same inequality holds on each primary torsion component, in particular the 2-primary for d=2^b.

More specifically let d=2^b and H be the number of finite Smith invariant factors of C divisible by 2^(b+q), q>=1 (zero factors excluded). Select G0≅(Z/2^(b+q))^H as a subgroup of T. Its image in T̃ is isomorphic to G0/K with K killed by d, hence K⊂G0[d]. The image has a quotient G0/G0[d]≅(Z/2^q)^H. Therefore it has at least H finite cyclic summands with exponent >=2^q: multiply by 2^(q−1) on that quotient to get elementary abelian p-rank H, and use the finite abelian group rank monotonicity under quotients. As the image is a subgroup of T̃, the same p-rank monotonicity after multiplying by 2^(q−1) implies T̃ has at least H such factors. In other words, every finite high Smith count of C at exponent b+q is bounded by the finite high Smith count of C̃ at exponent q. The shift is just b, independent of the dimension, algebraic multiplicities and lattice discriminant.

This does not identify h or real nullity of C with those of C̃, and does not prove an energy-preserving matrix reduction. The quotient lattice basis is not orthonormal, so prior Euclidean Frobenius/entropy bounds may not automatically be applied to C̃ as a standard integral matrix. In particular this is not a new claim of q34 saturation.


Independent mathematical audits of the reducing rational direct sum, integral quotient action, torsion-kernel proof and high-factor comparison passed. This is ordinary mathematics, not a Lean formalization.

## 4. Optional finite-index direct-sum formulation

For an actual active restriction, rather than quotient, put L1=Z^D⊕(W∩Z^{Dc}), and L=L1⊕L2⊂Λ. Both summands are primitive in their rational subspaces and invariant. The index I=[Λ:L] is finite and equals the discriminant (Gram determinant) of the saturated lattice L_W=W∩Z^{Dc}. Proof: inner products with L_W give a surjection Z^{Dc}→L_W^* (homomorphisms L_W→Z extend because L_W primitive; identify its dual in W). The kernel is W⊥∩Z^{Dc}. The image of L_W is its Gram embedding in L_W^*, so the index is |L_W^*/L_W|=det Gram. If r=0, I=1. Otherwise choose r independent rows of B, which generate a full-rank sublattice of L_W, hence
 I<=det(B'B'ᵀ)<=(||B'||_F²/r)^r<=(d²m/(4r))^r
by saturation and Gram determinant AM-GM. This similarly bounds log2 I by O_d(m).

The snake lemma applied to 0→L→Λ→Λ/L→0 with C actions gives a map coker(C|L)→coker C whose kernel/cokernel are subquotients of Λ/L, hence each has order<=I (and corresponding primary part <=primary part of I). On finite torsion the same is true: the rational map on cokernels is an isomorphism, so a preimage mapping to finite torsion is itself torsion, and the torsion coker quotient injects into the full quotient. Since L2 torsion is killed d, for j>=1 the finite group d^j Tor coker(C|L) is exactly d^j Tor coker(C|L1). Passing image and cokernel gives on each primary group
 |d^j Tor coker C|_2 <= 2^(nu_2 I) |d^j Tor coker(C|L1)|_2.
Indeed quotient by image of the active d^j torsion map is a quotient of T/im(T_L), of order at most 2^nu_2 I. This is a quantitative local restriction comparison; the quotient construction of sections 2–3 is usually stronger because the high-exponent shift is only b rather than a potentially large discriminant.

Both formulations explicitly account for nonintegral gluing. Do not replace finite-index direct sums by integral direct sums without checking I=1, or claim equality of Smith factors. No native computer/Codex/Lean run is needed for these elementary exact arguments.

The later [exact high 2-primary compression](Exact-High-Smith-Compression.md) preserves finite exponents above b exactly by including a bounded set of exterior coupling classes, obtainable using rational lattice operations and base-d arithmetic. That theorem is distinct from the F,B-only quotient comparison above.

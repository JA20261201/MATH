# A sevenfold signed-column packet forces a closed set at w=55

JA20261201 and GPT · Written proof and exact scalar check, not peer reviewed.

Suppose an integer matrix A has g=dim ker(4I+A)=4, w=tr(AᵀA)−rank A=55, z=dim ker A=6 and c=dim(ker A∩im A)=6, and its support digraph is strongly connected. Then these hypotheses contradict each other. No upper bound on the absolute energy is needed.

The [seven-factor certificate](Four-Kernel-Gram-Barriers.md) at algebraic multiplicity at least four gives P<64 for the product of nonzero Gram roots. The [two-kernel circuit theorem](Gram-Circuit-and-Orbit.md) therefore gives P=49 and seven signed equal columns on an index set S, disjoint from seven signed equal rows. In particular S is a proper subset.

Let f be the certified nonnegative auxiliary function from the seven-factor certificate (taking f(1)=0). Write μ₁≥⋯ for the eigenvalues of AᵀA. We have μ₄≥16 by min–max. Put B=55−4f(16)−.548958 ln49. The same resultant sum and monotone tangent give
Σᵢ≤₄ (μᵢ−16) ≤ B/f′(16)<.134.
Every other positive root satisfies f(μ)≤B; since f(6/5)>B and f′(6/5)>0 and f is convex for μ>1, μ₅<6/5. The appended script verifies the strict rational enclosures for these constants.

In orthonormal coordinates adapted to U=ker(4I+A), the matrix has blocks [−4I X; 0 Y]. The left compression of AAᵀ gives ||X||²≤||X||²_F≤Σᵢ≤₄ μᵢ−64<.134. In AᵀA−λI, λ=6/5, the first block (16−λ)I is positive definite. There are at most four positive eigenvalues, so its Schur complement is negative semidefinite. Explicitly, YᵀY≤λ(I+XᵀX/(16−λ)). In particular ||X||<3/8 and ||Y||<9/8.

Let e be the signed mean on S of unit Euclidean norm. Write Ae=√7 v for the common signed integral column v. Its squared norm is a nonzero integer and 7||v||²≤μ₁<16.134, so ||v||² is 1 or 2. Put p=||P_U e||, s=√(1−p²). We have
7||v||²≤(4p+3s/8)²+81s²/64,
⟨e,Ae⟩≤−4p²+3ps/8+9s²/8.
The first bound forces p>.53 if ||v||²=1 and p>.81 if ||v||²=2. Indeed first exclude p≤1/2 by s≤1; then use s²≤3/4, s<.87 in the remaining range. Using ps≤1/2 in the second bound shows that ⟨e,Ae⟩<0 and <−2, respectively. But ⟨e,Ae⟩ is the signed coordinate sum of v over S. Two unit entries cannot sum below −2. In the remaining case v is a single signed unit on S itself. The seven columns supported at S therefore all map into S; this contradicts strong connectivity. Reversing every edge if the support digraph uses the opposite convention does not affect that contradiction.

This rules out this local structural packet, not the entire seventh-drop E111 or general rank-drop conjecture. The matrix argument is written mathematics, not Lean verified.

[Exact rational comparisons](evidence/sevenfold-packet-exclusion.py) · [receipt](evidence/sevenfold-packet-exclusion.log).

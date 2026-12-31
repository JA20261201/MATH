# Full classification of the prescribed affine monogenic-tower problem for elliptic 2-primary kernels

Supplement to [Punctured elliptic isogenies](PuncturedEllipticIsogenies.pdf). The deformation criterion used below is from [Monogenic towers](AffineMonogenicDeformations.pdf). This is an AI-assisted mathematical note, not a report of human peer review.

## 1. A quadratic stage with arbitrary finite torsion punctures

Let $E/\mathbb C$ be an elliptic curve, $T\subset E$ a finite subgroup, and $G=\langle P\rangle\subset T$ a subgroup of order two. Set $D=E/G$, $\pi:E\to D$, $\bar T=\pi(T)$. Let
$$
             R=\mathbb C[D\setminus\bar T],\qquad
             S=\mathbb C[E\setminus T].
$$
The punctures on the source are the full inverse image of $\bar T$; the resulting map is finite étale of degree two.

**Quadratic criterion.** $S$ is monogenic as an R-algebra if and only if $E[2]\subset T$.

Indeed, on the complete curves the degree-two torsor decomposes
$$
                         \pi_*\mathcal O_E=\mathcal O_D\oplus L,
$$
where L is the nontrivial character line, $L^2\simeq\mathcal O_D$, and multiplication $L\otimes L\to\mathcal O_D$ is an isomorphism. These are immediate from the character idempotents and the étale torsor splitting. The class L is nontrivial because a nonzero section of the nontrivial character on a complete connected E would be a nonconstant global regular function. Its pullback is trivial, since the torsor itself trivializes its associated character line.

We identify this line without any implicit ambiguity about the dual isogeny. Choose $Q\in E[2]\setminus G$ and write $\bar Q=\pi(Q)$, a nonzero order-two point of D. The degree-zero line $M=\mathcal O_D([\bar Q]-[0])$ is nontrivial. Its pullback divisor
$$
               [Q]+[Q+P]-[O]-[P]
$$
is principal on E because the sum of its points is $2Q=0$. Thus $\pi^*M\simeq\mathcal O_E$. By the projection formula,
$$
  1=h^0(E,\pi^*M)=h^0(D,M)+h^0(D,M\otimes L).
$$
The first summand is zero because M is nontrivial of degree zero. Hence $M\otimes L\simeq\mathcal O_D$, so $L=M$ as classes (both have order two). This also proves that the character line in question is precisely the nontrivial class associated to the image $\pi(E[2])$, equivalently the nonzero kernel point of the dual isogeny on the Picard variety.

Restriction of M to the punctured D is trivial if and only if its degree-zero class can be represented by a divisor supported on $\bar T$: this is the usual kernel of Picard restriction on a smooth curve. Under the elliptic $\operatorname{Pic}^0$ identification, these supported degree-zero classes are exactly $\bar T$, because $\bar T$ is a finite subgroup containing the origin. Thus $L|_{D\setminus\bar T}$ is trivial iff $\bar Q\in\bar T$, equivalently $Q\in T$ since $G\subset T$. This amounts to $E[2]\subset T$, precisely the two independent order-two elements $P,Q$.

The algebra S is $R\oplus L|_{D\setminus\bar T}$ on its affine base (line bundle interpreted as its module of global sections). If S is monogenic, it has basis $1,w$ over R by the degree-two monic minimal relation over the normal base. Its determinant line $L|_{D\setminus\bar T}$ is then trivial. Conversely if this line is trivial, a global basis w of its character module has $w^2\in R^\times$, by the character multiplication isomorphism. The whole algebra $S=R\oplus Rw$ is $R[w]$. This proves the iff and shows the actual nontrivial character generator.

For clarity, a literal unit generator is available whenever the positive criterion holds. In a short Weierstrass model $y^2=\prod_i(x-e_i)$, take $P=(e_i,0)$. The function
$$
                         w=\frac{y}{x-e_i}
$$
has divisor equal to the other two nonzero 2-torsion points minus P and O. All of these lie in the removed T; hence w is a unit of S. Translation by P preserves the divisor and negates w: for the invariant differential $\eta=dx/(2y)$, $w\eta=(1/2)d\log(x-e_i)$ has residues -1 at O and +1 at P, interchanged by translation. Consequently the scalar relating $\sigma_Pw$ to w is -1. The two conjugate values have difference $2w\in S^\times$; finite étale fiber interpolation and Nakayama again yield $S=R[w]$. In particular this works for every degree-two stage used below, independently of how many additional torsion punctures are present.

## 2. Complete 2-primary tower classification

Let $H\subset E$ be a finite 2-primary subgroup (including the trivial subgroup). Put $E^\circ=E\setminus H$, $D^\circ=(E/H)\setminus\{0\}$, with their prescribed finite punctured isogeny. Multiply this map by $\mathbb A^{n-1}$, $n\ge2$, using the affine Weierstrass plane realization of $D^\circ$. We refer precisely to the globally defined affine deformation of the affine deformation criterion (C152): finite-type A over $\mathbb C[t]$, $t$ regular, the smooth given special source, and exact generation $A[t^{-1}]=\mathbb C[t,t^{-1},U_1,\ldots,U_{n+1}]$ by the specified lifted output functions. The criterion requires a smooth integral finite monogenic tower of actual affine rings.

**Theorem.** The prescribed finite map admits this affine family if and only if H is trivial or H is noncyclic. For the nontrivial noncyclic case an explicit tower can be chosen with one degree-four full-two-torsion step followed only by degree-two monogenic steps. This is a criterion for a tower; it does not assert global monogenicity of the total cover at degrees beyond the first step.

Necessity for nontrivial cyclic H: its order is a power of two greater than one. The total direct-image determinant is nontrivial by the cyclic parity argument (single puncture at the target and the character line of exact order $|H|$). This determinant remains nontrivial after adjoining the spectator variables, by the zero-section specialization. A finite monogenic tower of normal rings is finite free over the base by multiplying the successive power bases, so it is impossible. The exact C152 criterion excludes the family. For H trivial the map is the given affine Weierstrass hypersurface identity, with spectators, and the constant family (no strict steps) has exact Laurent recovery.

For sufficiency suppose H noncyclic. Since $H$ is a finite subgroup of the torsion of an elliptic curve, it has at most two generators; its 2-primary structure is $C_{2^a}\times C_{2^b}$ with $a,b\ge1$. Therefore $H/2H\simeq(\mathbb Z/2)^2$.

Choose the descending chain
$$
              H=K_0\supset K_1=2H\supset K_2\supset\cdots
                                  \supset K_s=\{0\},
$$
where every strict step after $K_1$ has index two (such a subgroup chain exists for every finite abelian 2-group). If $2H=0$, the chain stops at $K_1=0$ and there is just the first step. Let $E_j=E/K_j$, with puncture set $T_j=H/K_j$ viewed as an actual subgroup of $E_j$. The stage
$$
                    E_j\setminus T_j\longrightarrow
                         E_{j-1}\setminus T_{j-1}
$$
is the actual restriction of the quotient with kernel $K_{j-1}/K_j$; its source puncture set is precisely the full inverse image of its target punctures. In particular $T_0=0$, so the initial target has just one puncture, and $T_s=H$, so the final source has the stipulated full removed subgroup.

At $j=1$, $K_0/K_1=H/2H$ is the full two-torsion $E_1[2]$ (its order is four and its exponent is two), and $E_1/(H/2H)=E_0$. The source puncture set is that kernel. This first map is globally monogenic by the classical tangent/halving ring calculation in the companion manuscript (C153): if $E_1:y^2=x^3+a x+b$, $T=(3x^2+a)/(2y)$, and $(X,Y)=[2]\,(x,y)$, then
$$
    x=(T^2-X)/2,\qquad y=T(x-X)-Y,\qquad
    1/y=U(x)y+2V(x)T
$$
with $U(x)(x^3+a x+b)+V(x)(3x^2+a)=1$. These identities recover the actual punctured source ring. The isomorphism of the degree-four quotient with the target of [2] identifies their punctures, so the generator applies to the specified first step, not just an auxiliary field extension.

For every $j\ge2$, the subgroup $T_j=H/K_j$ surjects onto $H/2H$, because $K_j\subseteq2H$. It is therefore a noncyclic finite 2-group of rank at most two inside $E_j$. Its 2-torsion has order four, and equals the full $E_j[2]$. Its order-two quotient kernel $K_{j-1}/K_j$ lies in $T_j$. The exact quadratic criterion in §1 shows each such step is globally monogenic; specifically the trace-zero line is trivial on $E_{j-1}\setminus T_{j-1}$ and the displayed unit $w$ using a Weierstrass coordinate on $E_j$ is an actual generator. All source and target open curves are smooth integral affine curves.

Adjoining the spectators preserves these actual monogenic ring extensions. Their monic relations over the preceding normal rings have polynomial coefficient representatives in the preceding actual algebra generators. Thus they constitute a finite smooth integral monogenic tower, and the affine converse of C152 constructs the prescribed graph family by deforming the relations; the displayed functions recover all auxiliary generators after inverting t. This yields the required exact family, not merely local or function-field generation. The theorem follows.

## 3. Classical antecedents and limits

- Classical character line splitting for finite étale double covers, the connection with determinant/Steinitz and twisted monogenicity are not new. Arpin–Bozlee–Herr–Smith, *The Scheme of Monogenic Generators II: Local Monogenicity and Twists*, arXiv:2205.04620v2, https://arxiv.org/pdf/2205.04620, Corollary 3.8 p15 explicitly includes even groups with noncyclic Sylow-2; Lemma 4.18 p22 gives degree-two twisted monogenicity on affine bases and Theorems 4.15/4.19 provide determinant and class obstructions. The quadratic argument here computes precisely when the nontrivial character line is killed by the specified punctures, then supplies a literal generator.
- The full-two-torsion one-step calculation is classical tangent/halving: G. Salmon, *A Treatise on the Higher Plane Curves*, directly consulted 2nd ed., Dublin 1873, Art.78 pp60–61; J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., III.2.3; B. M. Bekker and Y. G. Zarhin, arXiv:1702.02255, §2 eqs (3)–(8).
- The affine deformation criterion is given in the companion paper C152, which gives an affine analogue of the projective theorem Catanese–Lee, JMPA 125(2019), Thm.2.4.
- Initial searches for monogenicity of quadratic punctured isogenies gave these general line-bundle and tangent antecedents, not the stated 2-primary affine-tower classification. This is not exhaustive and no first-publication claim is made.

The contribution is the exact puncture-supported quadratic character-line criterion for arbitrary finite elliptic torsion subgroups and its assembly into a complete prescribed global affine-family criterion for 2-primary kernels, with explicit actual monogenic stages. It is deliberately restricted to the stipulated global affine family (no claim about arbitrary embeddings or deformation spaces), and to 2-primary kernels in the full classification; the quadratic edge criterion itself holds for any finite subgroup T containing the kernel. No claim of total monogenicity for all noncyclic 2-groups, no assertion for noncyclic odd-primary or mixed groups.


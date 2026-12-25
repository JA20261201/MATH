# Coordinate chart rank and a structural q33 discriminator floor

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary integer structural result, not unrestricted q33. It excludes exact and dimension-uniform near-coordinate kernel spaces with small algebraic −4 defect, and gives a complementary all-power condition. No numerical certificate required except reliance on previously proved nonsingular truncated support bound.

## 1. Primitive chart rank controlled logarithmically by determinant

Let W⊂R^n rational of dimension m, primitive lattice Λ_W with covol D. Choose any coordinate set of m rows giving a nonzero minor of an integer basis of Λ_W. After permutation write W as graph T:R^m→R^{n−m}. Let r=rank T. Then
r≤2 ln D / ln2.                                        (1)
Proof: in graph basis [I;T], choose r linearly independent nonbasic rows of T. Every subset S of those r rows is independent; some minor on |S| columns of T is nonzero. Exchanging those |S| identity rows for S gives a nonzero coordinate maximal minor. Different S yield different coordinate row sets, so at least 2^r nonzero Plücker minors. Their being nonzero is basis invariant; in the original integral lattice basis each has absolute value at least1. Cauchy–Binet gives D²=sum squares all minors≥2^r. This is valid for any chart, including r=0. In particular D=1 forces a coordinate subspace.

## 2. Setup, rank perturbations and energy-preserving repair

Let integral A, C=4I+A, E=||A||²_F, s=dim ker C, a multiplicity of −4, h count factors divisible 2^(q+2) including zeros, q≥32 integer. In Euclidean K=ker C⊕K⊥ write A=[−4I,U;0,X], R=E−16s>0, g=(a−s)/R. Write K_j=ker(C A^j)=K⊕ker X^j, L_j=ln detΛ_Kj/R. Let W=K1 initially, take coordinate chart graph T as above, rank r≤2 L1 R/ln2. In that coordinate decomposition A=[B,V;P,Y], invariance of W gives
P=T(B+VT)−YT,
so rank P≤2r. The matrix of A|W in its graph chart is B+VT, while on quotient A/W the chart matrix is Y−TV. Thus B differs rank≤r from A|W, Y differs rank≤r from A/W. These chart matrices need not be integral; only B,P,V,Y are integer coordinate blocks.

For any two integer square matrices differing by rank z, high Smith counts at every modulus 2^M differ by at most z. Indeed image of one mod2^M is contained in sum of image of other and rank-z perturbation image. On finite 2-primary groups minimal generator count is monotone under subgroup and subadditive under sum; each image count is n−number of Smith factors with valuation≥M, including zeros. Therefore truncated length L_{2,q+2}=Σ_{t=3}^{q+2} h_t changes by ≤qz.

For any singular integer corrected block C_Y=4I+Y of nullity z, there exists a nonsingular integer corrected block C_Y' differing in at most z entries by ±1, with E_Y'=||C_Y'−4I||²≤E_Y+z. Choose a nonzero maximal rank minor of C_Y, pair its complement rows and columns using z distinct positions, and perturb these positions by z variables. The coefficient of the product of all z variables in determinant is the nonzero minor up to sign. A nonzero multilinear polynomial cannot vanish on a product of two-point sets, so choose each variable either zero or a signed unit, with sign opposite the associated nonzero Y entry (arbitrary +1 when zero). At least one choice is nonsingular; each changed entry has energy increase at most1. The perturbation rank is ≤z. The known nonsingular corrected block truncated-support bound L_{2,q+2}(C_Y')≤2 E_Y' therefore yields
L_{2,q+2}(C_Y)≤2E_Y+(q+2)z.                            (2)
Since A/W has −4 algebraic multiplicity a−s, C_Y nullity z≤a−s+r. This argument holds for any K_j because the W spectrum includes exactly s copies of −4 and remaining zeros.

## 3. K1 chart, exact degree-two defect

On W=K1, (A|W)^2+4A|W=0, because its orthogonal K⊕ker X block is [−4I,U0;0,0]. Thus corrected chart C_W=4I+B+VT satisfies C_W²−4C_W=0. With C_B=4I+B, rank(C_B−C_W)≤r. Polynomial defect Q=C_B²−4C_B has rank≤2r, by Q=C_B(C_B−C_W)+(C_B−C_W)(C_W−4I). Its rational kernel is invariant under C_B, hence its saturated integer lattice can be extended to a unimodular ambient basis. On that restriction C0²=4C0, so every finite torsion class of coker C0 is killed by4: if x lies in rational image, C0x=4x and 4x is in the integral image. Its nullity equals s_B=dim ker C_B since every zero kernel lies in ker Q. The remaining quotient dimension is ≤2r. Triangular composition in this unimodular basis incurs truncated correction at most 2 rank offdiagonal ≤4r, regardless of that basis's Euclidean norm. The quotient's length ≤q times its dimension. Thus
L_{2,q+2}(C_B)≤q s_B+2(q+2)r.                          (3)
Also |s_B−s|≤r by rank perturbation relative C_W. By Schur on integer coordinate block B, E_B≥16s_B.

Delete P (rank≤2r) to get coordinate triangular A'=[B,V;0,Y]. Rank perturbation plus triangular composition gives
L_{2,q+2}(C)≤L(C_B)+L(C_Y)+2 E_V+q rank P.
Since E=E_B+E_Y+E_V+E_P and E_P≥rank P (integer nonzero entries), (2),(3) imply
q h≤L(C)≤2E+(q−32)s_B+2(q+2)r+(q+2)(a−s+r)+(q−2)rank P.
Subtract q s, use q≥32, s_B−s≤r, rank P≤2r:
q(h−s)≤2R+(6q−30)r+(q+2)(a−s).                        (4)
In particular if q=33 and E<16h, H=h−s so H/R>1/16, and
1/16 <168 r/R+35g ≤336 L1/ln2+35g.                    (5)
This is a strict necessary arithmetic constraint on actual normalized L1 and g, valid all dimensions. It excludes the exact zero L1,g point and a dimension-uniform neighboring region. No assertion every near q33 matrix meets this region. If D1=1 and a=s then r=0,g=0; (4) gives even q32 saturation E≥16h, with the same proof for all higher q, regardless U0. The class has attainable diagonal deletion, but no further equality classification claimed.

## 4. Optional all-power chart

Use W=K_j, chart rank r≤2 L_j R/ln2, and let ell_j=r1−r_j with r_i=rank X^i. The restriction A|W has rank s+ell_j and spectrum −4 semisimple (dimension s), zero nilpotent of index≤j. Corrected chart polynomial p(C_W)=C_W(C_W−4I)^j=0. Since rank E'=rank(C_B−C_W)≤r, rank p(C_B)≤(j+1)r: for every k≤j+1, C_B^k−C_W^k is telescoping sum with image in Σ_{l=0}^{j} im(C_B^l E'), dimension ≤(j+1)r. Saturated kernel of p(C_B) is invariant and contains all of ker C_B. On that kernel C0 has spectrum zero semisimple and 4 plus nilpotent (polynomial divides p), so A0=C0−4I has rank s_B+J0, J0 rank of its nilpotent zero-primary. Since rank B≤s+ell_j+r and s_B≥s−r, J0≤ell_j+2r.

As in the audited norm-aware nil group proof, finite torsion of C0 injects into quotient by its semisimple zero eigspace. This quotient is 4I+N0, N0 nilpotent rank J0, so |4G0|≤4^J0 for its finite 2-primary group. Thus its finite truncated length ≤2J0. Adding zero factors and the remaining quotient dimension ≤(j+1)r (and triangular offblock rank correction) gives
L(C_B)≤q s_B+2ell_j+4r+(q+2)(j+1)r.
The same Y repair and P rank estimate as before imply
qH≤2R+2ell_j+[(q+2)(j+2)+3q−32]r+(q+2)(a−s),          (6)
where H=h−s. Hence q33 counterexamples obey
1/16 <2(b1−b_j)+[2(35(j+2)+67)/ln2]L_j+35g.
For j1 the sharper (5) uses exact nil rank0 instead of bounding J0≤2r. This optional extension can constrain small later-rank-drop regions with very small discriminator L_j. No unrestricted q33 claim.

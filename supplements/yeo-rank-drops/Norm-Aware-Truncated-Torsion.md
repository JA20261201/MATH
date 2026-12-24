# Norm-aware truncated 2-adic torsion charge

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This is a new valuation-aware estimate, not a refinement of the four-bound interval relaxation. It combines the absolute spectral estimates with the 2-adic norm of f(0), forced by Smith-mod-d information. It applies to arbitrary degrees of retained irreducible factors, and gives both global and composable SCC subclasses at the ideal threshold under the stated zero-primary energy hypothesis. No unrestricted q32 or q36 assertion. Written proof, independently audited.

## 1. Setup and exact group inequality

Let d=2^b≥2. Let A integral, C=dI+A, E=||A||²_F, a algebraic multiplicity of −d, J rank on the original generalized zero-primary subspace L0=ker(A^n), R'=E−d²a. For the desired cutoff q≥b, define truncated length of finite 2-primary group G by its cyclic exponents v_i:
T_{b,q}(G)=Σ_i min(q,max(v_i−b,0)).
For an integral square matrix C, additionally each true zero Smith factor contributes q; we use L_{b,b+q}(C) to denote the resulting total length as in prior SCC proof.

Remove saturated generalized −d lattice, obtaining integral quotient C'=dI+A' nonsingular. Quotient by the saturated generalized-zero lattice gives nonzero-spectrum quotient C''=dI+A'' with A'', C'' nonsingular. As in characteristic paper,
0→G₀→G'→G''→0,
where G₀=coker(dI+N₀), N₀ nilpotent rank J, G'=coker C', G''=coker C''. Restrict all groups to 2-primary parts, exactness still holds. |dG₀|≤d^J from |G₀|=d^z and |G₀/dG₀|=|coker(N₀ mod d)|≥d^(z−J), integer Smith rank.

In G' choose an arbitrary subgroup G that is a direct sum of cyclic subgroups each capped at exponent b+q (e.g. all finite invariant factors of G', capped, for total length; or exactly h−a selected high factors, capped, for global rank-drop bound). Thus G exponent at most 2^(b+q). Let L=log₂|dG|. In the full choice L=T_{b,q}(G'). Let K=G∩G₀, Q=G/K embedded in G''. Define D=dG/dK. The map G/K→D, [g]↦[dg mod dK], is well-defined, surjective. Thus D is a quotient of Q and has exponent at most 2^q. Also |dK|≤|dG₀|≤d^J and |dG|=|dK|·|D|. Therefore
L≤bJ+log₂|D|≤bJ+ν₂|det C''|.   (1)

For each exponent w of D, 0≤w≤q and q≥b, so w≤(q/b) min(b,w). It follows
log₂|D|≤(q/b)log₂|D/dD|≤(q/b)log₂|Q/dQ|≤(q/b)log₂|G''/dG''|.
The second inequality holds because Q→D surjects also mod d. The third uses |Q/dQ|=|Q[d]| and Q[d]⊂G''[d]. More generally, #cyclic factors with exponent≥t equals dim over F₂ of (2^(t−1)G)[2]. Subgroup embedding preserves that count inequality by inclusion of these socles; quotient surjection gives the inequality because 2^(t−1) of the quotient is a quotient of 2^(t−1) of the group, whose number cyclic factors is dim of mod-2 quotient. Summing counts proves monotonicity for all truncated lengths, not just b. This justifies all subgroup/quotient comparisons used here.
Since C''≡A'' modulo d, G''/dG'' agrees with coker(A'' mod d). Writing α₂=ν₂|det A''|, we have log₂|G''/dG''|≤α₂ by Smith (sum min(b,ν)). Thus
L ≤ bJ+(q/b)α₂, equivalently α₂≥(b/q)(L−bJ).   (2)
This order argument is simpler than choosing bases for individual quotient lattices and works for varying capped exponents as well. It does not assume dG∩G₀=dK.

## 2. Spectral auxiliary estimates retaining the norm term

Let f product of all even-constant monic irreducible factors of χ_{A''}, with multiplicities. Its roots avoid 0, −d, 1. Define X=sum squared moduli of these roots. Then ν₂det C''=ν₂ f(−d), α₂=ν₂ f(0) (odd factors contribute neither). Schur on original A gives X≤R'. If no even factors f=1, both valuations and X zero, inequalities trivial. Suppose a valid absolute logarithmic estimate
ln |f(−d)| + α ln|f(0)|² ≤ β X.
All additional odd-constant cyclotomic resultant gains may be dropped if nonnegative. With c=β/ln2, we obtain ν₂ f(−d)≤ c X−2α α₂.
Combine (1),(2):
L ≤ bJ+cX−2αα₂ ≤ bJ+cX−(2bα/q)(L−bJ),
or equivalently
**(1+2bα/q)L ≤ cX+(b+2b²α/q)J.**   (3)
If E≥d²a+X+J then X+J≤R'. In particular zero semisimple implies J=0 and this energy inequality by Schur. More generally if the rational generalized-zero primary subspace L0 invariant under AᵀA, its restricted Gram characteristic monic integer (rational invariant block of integer symmetric Gram), positive eigenvalue product integer≥1, trace≥rank A|L0=J. The orthogonal decomposition beginning with L0 then gives remaining eigenvalue energy ≥d²a+X by Schur, so E≥d²a+J+X. (No assumption AᵀA commutes with A; this is the explicit Gram-invariant L0 class from earlier note.)

**Elementary coefficients valid for every d:** α=ln d, c=(1/2)log₂(d²+d+1). Proof if m=deg f>0: X≥m and product |λ−1|²≥1 as before. Identity |d+λ|²=d²+d+(d+1)|λ|²−d|λ−1|² gives ln|f(−d)|≤m ln d+(m/2)ln(1+γ s) with s=X/m≥1, γ=(d+1)/d². Also ln|f(0)|²≤m ln s by AMGM. Their sum with α=ln d is ≤m F(s), F(s)=ln d+(1/2)ln(1+γs)+ln d·ln s. F concave; F'(1)−F(1)=(1/2)[γ/(1+γ)−ln(1+γ)]<0. Thus F(s)/s decreases for s≥1 (derivative numerator sF'−F nonincreasing), so mF(s)≤X F(1)=(1/2)ln(d²+d+1) X. This proves the retained norm gain without any pointwise computational proof, general d.

**Stronger d4 coefficients:** existing independently audited q34 cyclotomic inequality gives α=33/25=1.32, β=184/125=1.472 and c<34/16. Richer q33 gives α=1211/1000=1.211, β=357/250=1.428, c<33/16, but for ideal-threshold truncated proof either suffices.

## 3. Global semisimple-zero and small-J consequences

If h≤a, E≥d²a≥d²h by Schur. If h>a, integer quotient by generalized −d and rank-lift restriction give C' at least h−a high finite factors (divisible N=d·2^q). Choose exactly H'=h−a summands capped at b+q, then L=qH'. In the semisimple-zero case J=0, (3) gives
(q+2bα)(h−a)≤c X≤cR'.
Consequently whenever q+2bα≥d² c, E≥d²h. If inequality strict, equality minimizers must have a=h and Schur energy equality, so A=−dP with integral dP and rank k projection P as before.

At d4 q≥29 use q34 coefficients: 29+4*(33/25)=34.28>34>16c. Thus semisimple zero alone (arbitrary complex/non-normal, defective −4 allowed) gives exact cost 16k uniformly already at q29. Earlier unconditional spectral bounds in the subclass are weaker, but retained for the independent per-factor valuation method; no unrestricted q29 claim.

Elementary coefficient threshold q≥ceil(d² c−2b ln d) (also require q≥b). Certified d4=q30 (weaker than q29), d8=q186, d16=q1014, d32=q5109, d64=q24573. These may lie below bd² because path corrections have defective zero primary and are outside semisimple-zero class. Diagonal deletion lies in class and realizes exact cost.

For unrestricted d4 q36, still with c<34/16 and α=1.32, (3) for L=qH' gives (36+5.28)H'≤c X+(2+10.56/36)J. If E≤16h then R'≤16H'. If J≤R'/6 and X≤R', RHS<(34/16+(2+10.56/36)/6)R'≈2.5072R' whereas LHS≥(41.28/16)R'=2.58R', contradiction. Hence any remaining actual q36 counterexample must have J>R'/6, stronger than R'/16 and older /40 restrictions. Using the richer independently audited q33 coefficients gives an even stronger exclusion J≤R'/5: (36+4·1.211)/16 > 33/16+(2+8·1.211/36)/5 by exact rational comparison. Thus a candidate with E≤16h and a<h must have J>R'/5. These restrictions still do not prove the unrestricted case. This is an arithmetic necessary condition, not actual counterexample.

## 4. Ideal plateau q=bd² for Gram-invariant zero, and composable local SCC classes (arbitrary orbit degree)

Set q₀=b d². Assume c≤b+2bα/d², equivalent c≤b+2b²α/q₀. Then (3) at q₀ and E≥d²a+J+X gives
(1+2bα/q₀) L ≤ (b+2b²α/q₀)(X+J) ≤ b(1+2bα/q₀)R',
so L≤bR'. Globally taking exactly h−a high summands shows q₀(h−a)≤bR' and E≥d²h for all q≥q₀: for larger q still cap at q₀ since selected factors divisible 2^(b+q)≥2^(b+q₀).

For d4 c<34/16<2+4*(1.32)/16=2.33, condition holds. For all d=4,8,16,32,64 elementary coefficients suffice: c−b=(1/2)log₂(1+(d+1)/d²). Since ln(1+x)≤x, c≤b+2b ln d/d² follows from d+1≤4(ln d)² (because b=ln d/ln2). Exact comparisons for b=2..6 use ln2>.6931 and integer/rational arithmetic. d2 already covered unrestricted by prior proof. Thus for these d, Gram-invariant generalized zero primary gives ideal threshold q₀=b d² with **no restriction on nonzero orbit degrees**, −d need not globally semisimple. Semisimple-zero is special case but has stronger threshold in §3.

**Local SCC composition arbitrary degree:** Assume each singular diagonal strong support component C_i has −d semisimple in A_i, and generalized zero primary Gram-invariant (or zero semisimple). Then a_i=s_i=true nullity, and Tor(coker C_i) injects into nonsingular quotient G'_i by removing ker C_i: if torsion representative x∈im_Q C_i maps zero, x−C_i y∈ker C_i∩im_Q C_i=0 by semisimplicity. Truncated finite lengths monotone under subgroup, so choose full capped G in quotient and derive T_{b,q0}(Tor coker C_i)≤L≤b(E_i−d² s_i). Each zero factor contributes q₀=b d², giving L_{b,b+q0}(C_i)≤bE_i. This is arbitrary retained orbit degree. For nonsingular SCCs no condition needed: prior determinant support / spanning tree gives L_{b,M}(C_i)≤b E_i (see [SCC composition, §3](SCC-Primary-Composition.md)): if ℓ=Σ|entries A_i| and v=size, choose signed tree, p=ℓ−v+1. If p≥1, |det C_i|≤d^v(1+1/d)^p<2d^ℓ, hence v₂det≤bℓ≤bE_i. If p=0, det=d^v and any factor with val>b contributes at least b to subtracted min lengths, so L≤b(v−1)=bℓ≤bE_i (or zero). For v1 and ℓ0, det=d, L0.

For arbitrary block coupling recall exact composition inequality: H_t(C)=log₂|ker(C mod2^t)|, L=H_{b+q0}−H_b. For block C=[C1 T;0 C2], kernel projection on second coordinate has obstruction to solving C1x=−Ty; image size log i_t≥0. Fiber kernel C1, hence H_t(C)=H_t(C1)+H_t(C2)−i_t, and i_b≤b rank_Q T≤b||T||². Thus L(C)≤L(C1)+L(C2)+b||T||². Iterate over ordered SCC blocks, energies partition, obtain L(C)≤bE. For q≥q0, each of h Smith factors divisible N contributes q0 to L (including zeros), hence q0 h≤bE ⇒ E≥d²h. Sharp diagonal deletion meets all hypotheses. No restriction on global Jordan form, arbitrary cross coupling allowed, and NO bounded even-orbit degree assumption. This subsumes prior degree≤72 SCC result as a threshold statement; that earlier ideal per-factor valuation inequality remains independently useful. It does not solve unrestricted q32 or unrestricted lower precision. Equality classification for Gram-invariant q=q0 may permit path constructions, so do not assert only projections at ideal cutoff.

## 5. Exact comparisons

Python Fraction reproducible arithmetic (atanh series positive tail); equivalent BigInt checked all:
```python
from fractions import Fraction as F
def logm(t):
    s=sum((2*t**(2*i+1)/(2*i+1) for i in range(16)),F(0))
    return s,s+2*t**33/(33*(1-t*t))
l2,h2=logm(F(1,3))
def logint(n):
    p=1;k=0
    while n>=2*p:p*=2;k+=1
    l,h=logm(F(n-p,n+p))
    return l+k*l2,h+k*h2
for b,q in [(2,30),(3,186),(4,1014),(5,5109),(6,24573)]:
    d=2**b
    assert q*l2+2*b*b*l2*l2>F(d*d,2)*logint(d*d+d+1)[1]
    assert d+1<4*b*b*l2*l2
assert F(29)+4*F(33,25)>34
assert F(2)+4*F(33,25)/16>F(34,16)
assert F(36)+4*F(33,25)>16*(F(34,16)+(2+8*F(33,25)/36)/6)
```
All comparisons strict; q34 auxiliary c<34/16 already independently verified. For general-d exact semisimple minimizer classification uses strict threshold; SCC ideal-threshold proof only claims exact minimum, not uniqueness of projection because nilpotent path equality possible. No Lean claim and no unrestricted q32/q36 closure.

[Exact rational comparison script](evidence/norm-aware-torsion-constants.py) and [replay log](evidence/norm-aware-torsion-constants.log). The group and matrix arguments are written, not end-to-end Lean formalized.

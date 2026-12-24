# The q=36 obstruction and a semisimple-zero saturation theorem

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

The [joint q37 interval proof](Joint-Volume-Interval-Certificate.md) cannot directly extend one bit further using the same inequalities. This note establishes that limitation and proves a separate arithmetic subclass theorem.

## 1. Current four-bound q37 scalar relaxation does not settle q36

At d=4, q36, the two transfer requirements are req₁=36 ln2/16 and req₂=34 ln2/16. Consider the rational parameter vector
η=0, z₁=z₂=6/7, b₁=b₂=7/6, τ=21/40, u=1.
It obeys the compact rank/trace constraints and the energy share p=u=1, giving no KL penalty. The unfiltered stack-value S²=16+(8τ+1)z=716/35. At this point baseline bound is at least trace bound, because (4+√z)²≥16+(8τ+1)z iff τ≤1/√z. Thus U_j=(7/12)ln[(716/35)(6/7)^(j+1)]. Strict inequalities U₁>req₁, U₂>req₂ are exactly
(716/35·(6/7)^2)^7 > 2^27,
(716/35·(6/7)^3)^14 > 2^51.
For the filtered global tangent, S₁²=106/5, c=13/106, D=67/60, L=S₁²D=3551/150. With m=j+2,
F_j=c+(m/2)[L exp(−m−2c)]^(1/m).
Exact Taylor upper exp(x)≤Σ_{i=0}^{20} x^i/i! + (x^21/21!)/(1−x/22), at x=m+2c, verifies F₁>158/100 and F₂>164/100. Since ln2<.694, both exceed req_j. All these rational inequalities were reproduced with [exact rational arithmetic](evidence/q36-witness-semisimple-certificate.py), including the baseline comparison. Thus the q37 certificate does not simply refine to q36; this is a feasible point of the **relaxation**, not a counterexample to the matrix conjecture. Numerically U₁≈1.580851, F₁≈1.582716, U₂≈1.490930, F₂≈1.649044; required ≈1.559581,1.472938.

This particular point cannot arise from an actual matrix: η=0 means ker C is reducing for A, so Gram AᵀA splits as 16I_s⊕XᵀX. The positive Gram roots of X have nonzero integral product because the monic integer characteristic polynomial divides by (x−16)^s and zero factors. Hence rank X≤||X||²_F=R by AMGM, contradictory to b₁=7/6>1. It is also rank-stable (r₁=r₂), meaning zero is semisimple in X. Nearby matrix-compatible parameters are not yet excluded: small nonzero η does not give integral Gram quotient, and r₁−r₂ small does not bound the total nilpotent rank (one long chain can have difference1). Simple rank-only nilpotent rounding is false, as documented earlier with rank3/h2/q3 SNF example.

## 2. New uniform subclass: semisimple zero, complex spectrum allowed

**Theorem.** Let d=2^b≥2, q≥1. For any integral square A with semisimple eigenvalue 0 (including invertible A), the model has E=||A||²≥d²h whenever
q ≥ (d²/2) log₂(d²+d+1).
Here h counts N=d·2^q divisible Smith factors of C=dI+A including zeros. In particular, for all matrices in this subclass, d=4 q≥36, d=8 q≥199, and d=16 q≥1036 give the exact bound d²k; all three thresholds are strict and include the diagonal deletion construction. No normality, real spectrum, or semisimplicity at −d is assumed.

Proof. Let a be algebraic multiplicity of −d as eigenvalue of A. Schur triangularization gives E≥d²a. If a≥h this suffices. Otherwise take saturated invariant lattice L=(generalized −d eigenspace over Q)∩Z^n. Monic integer characteristic polynomial and integer A make this subspace rational; saturation means L extends to an integer basis. In such basis, A,C block upper triangular with top block size a and quotient A'=X, C'=dI+X nonsingular (because generalized −d fully removed). Given a lift C+NK of rank≤n−h, simultaneously change basis by the integer unimodular matrix and restrict its lower-right (n−a) square block. This is a congruent lift C'+NK' of rank≤n−h. Yeo Smith rank-lift equivalence therefore guarantees at least h−a finite Smith factors of C' divisible N. Zero remains semisimple in X: the original generalized zero primary space is complementary to generalized −d and projects isomorphically to quotient zero primary space (no change in its Jordan blocks).

Take saturated invariant zero eigenspace lattice L₀ in this quotient. Since zero is semisimple, X acts as 0 on L₀ and has no zero eigenvalue on the quotient. Thus C' acts as dI on L₀. The further quotient C'' is nonsingular (removed eigenvalues exactly zero and −d). There is a short exact sequence
0 → L₀/dL₀ → coker C' → coker C'' → 0.
Indeed any element in the kernel of quotient map lifts to L₀ after subtracting a C' image; if y∈L₀ equals C' w, then w projects to ker C''=0 and lies in L₀, so y lies in dL₀. The kernel is killed by d. Restrict to the 2-primary subgroup G formed by choosing exactly h−a of the finite Smith factors divisible N, whose order is ≥N^(h−a). Intersection with kernel has size at most d^(h−a) because it is killed by d and each of these cyclic factors contributes at most d. Hence
q(h−a) ≤ v₂ |det C''|.
No Euclidean bound on a nonorthogonal quotient lattice is asserted or needed.

Let f be product with multiplicities of the monic irreducible integral characteristic factors of the final A quotient with even constant. Every odd-constant factor gives odd value at −d (because d even), so v₂|det C''|=v₂|f(−d)|. All f roots λ exclude 0,−d,1: zero and −d removed in the quotients; root1 would give irreducible x−1, odd constant. If f=1 then right valuation zero contradict h>a,q>0. Let m=deg f>0 and X=Σ|λ|² over roots with algebraic multiplicity. From nonzero integral f(0) and f(1),
Π |λ|²≥1 and Π |λ−1|²≥1, so X≥m and Σ|λ−1|²≥m by AMGM. Schur energy bound on ORIGINAL A gives X≤E−d²a.
The exact identity
|d+λ|² = d²+d+(d+1)|λ|²−d|λ−1|²
yields Σ|d+λ|²≤d²m+(d+1)X. Arithmetic-geometric mean gives
|f(−d)|≤(d²+(d+1)X/m)^(m/2)≤(d²+d+1)^(X/2).
For the last inequality, with X fixed, the function t ln(d²+(d+1)X/t) increases for t>0: derivative is ln(d²+cX/t)−cX/(td²+cX)>ln d²−1>0 for d≥2, with c=d+1. Then substitute m≤X. Consequently
q(h−a)≤v₂|f(−d)|≤log₂|f(−d)|≤(X/2)log₂(d²+d+1).
Under stated precision, X≥d²(h−a). Adding d²a proves bound E≥d²h. Exact upper by A=−dP coordinate projection rank k; zero is semisimple and h=k. At strict threshold q>(d²/2)log₂(d²+d+1), exact minimizer E=kd² must have a≥h from strictness in the other branch, forcing a=h=k and equality in Schur energy. This implies A unitarily diagonal with eigenvalues only −d and 0, thus real A=−dP for an orthogonal projection P, with dP integral. Conversely every such projection attains cost: C²=dC, so if a nonzero multiple of an integer vector z lies in im C, then (dI−C)z=0 and dz=Cz lies in im C. Hence finite cokernel torsion is killed by d and h=s=k. The subclass result improves the prior normal/real-spectrum theorem by allowing arbitrary nonnormal matrices with complex spectra, provided zero semisimple, and also allows defective −d whenever its energy does not saturate. At d2 it is weaker than already known universal theorem.
Exact arithmetic threshold comparisons: 21^8<2^36, 73^32<2^199, 273^128<2^1036 (all strict). For context, universal all-A at d4 is q≥37, d8 is q≥205, d16 is q≥1055; the gap remains general nonsemisimple-zero residual.

## 3. Reproducible rational witness and threshold certificate

Python Fraction (standard library), no external dependencies:
```python
from fractions import Fraction as F
from math import factorial
B=F(716,35); z=F(6,7)
assert (B*z**2)**7>2**27
assert (B*z**3)**14>2**51
c=F(13,106); L=F(3551,150)
def expUpper(x):
    return sum((x**i/F(factorial(i)) for i in range(21)),F(0))+x**21/F(factorial(21))/(1-x/22)
for m,target in [(3,F(158,100)),(4,F(164,100))]:
    assert expUpper(m+2*c)<L*(F(m,2)/(target-c))**m
assert F(36,16)*F(694,1000)<F(158,100)
assert F(34,16)*F(694,1000)<F(164,100)
assert 21**8<2**36
assert 73**32<2**199
assert 273**128<2**1036
```
[Standalone reproduction script](evidence/q36-witness-semisimple-certificate.py) and [replay log](evidence/q36-witness-semisimple-certificate.log). Independent written proof and arithmetic audits pass. This is not a general q36 proof and not an end-to-end Lean theorem.

## 4. Small nonzero nilpotent-rank extension

The semisimple-zero argument admits an additional exact necessary condition on any unrestricted counterexample. Let J be the rank of A on its generalized zero eigenspace (zero if semisimple), a algebraic multiplicity of −d, and R'=E−d²a. If a≥h, already E≥d²h. Otherwise remove the generalized −d lattice as in the theorem. On the next saturated generalized-zero lattice of dimension z, let N₀ be integral nilpotent block of rank J; rank and Jordan data unchanged by the −d quotient. Its cokernel G₀=coker(dI+N₀) has order d^z. Reduction modulo d gives
|G₀/dG₀|=|coker(N₀ mod d)| ≥ d^(z−J)
by the integer Smith form of N₀ (its J nonzero Smith factors can have additional divisibility). Hence |dG₀|≤d^J. Nonsingularity yields the same short exact sequence 0→G₀→G'→G''→0 as before, all finite. Use the order identity on the 2-primary components of all three finite groups:
|dG'₂|=|G'₂|/|G'₂[d]| ≤ |G₀,₂||G''₂|/|G₀,₂[d]|=|dG₀,₂||G''₂|
because G₀,₂[d] injects into G'₂[d]. As the h−a high-invariant factors in G' each contribute q bits to dG', we obtain the improved characteristic estimate
q(h−a) ≤ bJ + v₂|f(−d)| ≤ bJ + (1/2) log₂(d²+d+1)·X,
where X≤R' is the nonzero even-factor spectral energy from the theorem.
Thus for d4,q≥36, if J≤R'/40 then RHS≤(1/20+.5 log₂21)R' <(9/4)R' by exact integer comparison 21^5<2^22. This gives R'>16(h−a) if h>a, closing the full lower bound under this small nilpotent-rank condition. Any actual d4 q36 candidate with E≤16h and a<h therefore must have J>R'/40. This is a verified algebraic restriction, not an unrestricted solution. The main theorem, witness and extension are independently audited written arguments; exact threshold comparisons passed. For group kernel size in semisimple theorem, one can explicitly choose exactly h−a high finite 2-primary cyclic direct summands, so its intersection with d-torsion has order ≤d^(h−a).

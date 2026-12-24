# Uniform asymptotically ideal saturation by adjacent-power entropy

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Complete elementary written proof, no numerical interval certificate needed. For every d=2^b≥4 (b≥2), define
c=1/[2(d+1)], L=ln(d+1)−c, m=floor(2L)/2, j=2m−1.
For d≥32, m≥3 and j≥5; the smaller powers d=4,8,16 are treated explicitly below. A sufficient unrestricted precision threshold is
q ≥ j b + ceil(d² log₂(d+1)).
For every n≥k this implies F_k=d²k in Yeo's model. Thus a dimension-independent saturation threshold is bd²+O(d+b²), with relative gap O(1/(bd)). The joint-power argument avoids separately maximizing at two adjacent rank values. The excess over bd² is O(d) as b grows, since b²=O(d). No claim of optimal finite threshold or exact cutoff bd² is made.

## Proof

Let A be integral n×n, C=dI+A, E=||A||², h the number of Smith factors divisible by d·2^q, counting zero factors. Write s=dim ker C, H=h−s, R=E−d²s. Assume E<d²h, so H>0 and R<d²H. In orthonormal coordinates ker C⊕ker C^⊥, write A=[−dI,U;0,X], C=[0,Y] where Y=[U;dI+X]. Then R=||U||²+||X||². The [earlier fully proved left-multiplier transfer](General-Stacked-Thresholds.md) for AᵀA^i C, i≥1, yields target torsion order divisible by 2^{[q−(i−1)b]H}. Its actual rank is r_i=rank X^i, since AᵀY is injective on im X^i. A zero rank contradicts this positive torsion lower bound for i=j,j+1. In particular R>0 and ||X||²>0.

For completeness, the transfer kernel on the torsion cokernel is killed by d^i: if AᵀA^i(z−Cw)=0, then A^i(z−Cw)=0 because im A^i⊂im A and ker Aᵀ is orthogonal to im A. In coker C the polynomial A^i acts as (−d)^i. Multiplication d^i therefore kills the kernel. Taking H high finite Smith summands, capped at order d·2^q, the image has 2-primary order at least 2^{[q−(i−1)b]H}. Maximal nonzero singular product of the integral target dominates its finite torsion order by the sum-of-squares maximal-minor formula. For rank: Yw∈im A for w∈im X^i because Y X^i is the nonzero column block of C A^i; hence AᵀYw=0 implies Yw=0. Y injective because C has kernel exactly its first orthogonal block. The nonzero column block of AᵀA^i C is AᵀY X^i by commutation.

For any rank l, nuclear top-l estimate for AᵀY is ≤ d sqrt(lR)+R: split AᵀY=d[-U;Xᵀ]+[0;UᵀU+XᵀX]. First block's Frobenius norm is d sqrt R, second nuclear norm exactly R. Thus its rank-l exterior volume is at most [(d+sqrt(R/l))sqrt(R/l)]^l via AMGM. The Frobenius rank-l exterior volume of X is at most (||X||²/l)^(l/2)≤(R/l)^(l/2). Exterior submultiplicativity for X^i gives normalized log torsion upper
[ln(d+sqrt z)+(i+1)ln(z)/2]/z,
z=R/r_i. Tangent ln(d+sqrt z)≤ln(d+1)+c(z−1) follows by concavity and derivative at 1. In terms of normalized rank x_i=r_i/R, this yields U_i=c+x_i[L−(i+1)ln(x_i)/2].

The q threshold ensures both transfers i=j,j+1 have normalized log lower strictly >ln(d+1): q−jb≥d² log₂(d+1), and H/R>1/d². Set x=r_j/R, y=r_{j+1}/R; then 0<y≤x. With m' = m+1/2 and a=L−m∈[0,1/2), b'=m'−L=1/2−a>0, both scalar uppers must exceed base c+L=ln(d+1). This entails x>1 and y<1: derivative of x(L−m ln x) nonnegative for x≤1 because L≥m; derivative of y(L−m' ln y) nonpositive for y≥1 because L≤m'. If a=0, no x at all can give strict excess, hence contradiction already. Otherwise both a,b'>0.

Write f(w)=w ln w−w+1. Since f''(w)=1/w, f(x)≥(x−1)²/(2x) at x>1, and f(y)≥(1−y)²/2 at y<1 (integrate second derivative from 1). Excesses satisfy
0 < U_j−base=a(x−1)−m f(x) ≤ a(x−1),
0 < U_{j+1}−base=b'(1−y)−m' f(y) ≤ b'(1−y).
Consequently 1/x>1−2a/m, y>1−2b'/m'. Put p=y/x. Their product gives
p>(1−2a/m)(1−2b'/m')≥1−1/m.
Last inequality holds because expression with b'=1/2−a is a concave quadratic in a∈[0,1/2], whose endpoint values are 1−1/m' and 1−1/m; the latter smaller. For d≥32 (the main large-d case), this gives 2mp>2(m−1)≥4. The smaller bases use the final section's sharper KL estimate; the preceding common arguments still apply.

Now use joint energy instead of independently maximizing both powers. Let u∈(0,1] be fraction of ||X||² lying in the top r_{j+1} squared singular values of X. Group the first r_j singular values into top r_{j+1} and remaining r_j−r_{j+1}. AMGM per group (with artificial total ||X||² even if the actual first r_j sum is smaller) gives
vol_{r_j}(X) ≤ (||X||²/r_j)^(r_j/2) exp[−r_j KL(p||u)/2].
Here KL(p||u)=p ln(p/u)+(1−p)ln((1−p)/(1−u)). If u=1, since p<1 the latter factor is zero and rank loss contradiction already (indeed r_j≤rank X). Thus 0<u<1. Also vol_{r_{j+1}}(X) ≤ (u||X||²/r_{j+1})^(r_{j+1}/2). Applying exterior submultiplicativity to every power factor X^j or X^{j+1} yields respective normalized log upper bounds
U_j−(j/2)x KL(p||u),
U_{j+1}−m y(−ln u).
The second must exceed base, hence using −ln u≥1−u,
1−u < b'(1−y)/(m y) ≤ (x−y)/(2m y).
Put Delta=x−y>0. Since y ln(p/u)≥y ln p=−y ln(x/y)≥−Delta (ln w≤w−1), obtain
x KL(p||u) ≥ Delta [ln(Delta/[x(1−u)])−1] > Delta[ln(2mp)−1] > Delta/3.
Last step: 2mp>4 and ln4>4/3, since ln2=2 atanh(1/3)>2/3. Therefore first power loss (j/2)x KL > (5/6) Delta > (1/2)(x−1) ≥ U_j−base. Contradiction to normalized log lower >base. This proves E≥d²h.

A rank-deficit k admissible lift has h≥k by Smith criterion, so E≥d²k. Diagonal deletion of k entries realizes d²k for n≥k, giving exact saturation.

## Asymptotic and range

d≥32 gives L≥ln32−1/66>3 (since ln2>2/3), hence m≥3 and j≥5. Also j≤2 ln(d+1)−1=O(b). Because ln(d+1)=ln d+ln(1+1/d)≤b ln2+1/d,
q_suff ≤ bd²+d/ln2+jb+1
=bd²+O(d+b²).
An entirely integer/simple uniform sufficient threshold is q≥bd²+ceil(3d/2)+2b²+1: ln2>2/3 gives d/ln2<1.5d; j<2b for b≥5 follows ln(d+1)<b (e.g. ln2<.7, ln(1+1/d)<1/d, so b*.7+1/d<b); thus jb≤2b². This bound is not minimal. Unlike separately optimized integer-power estimates, the adjacent-power entropy argument uses both ranks simultaneously without assuming any diagonalizability.

The theorem is universal over every d≥32 and all dimensions/codimensions; the finite extension below covers all smaller bases d≥4. It is not end-to-end Lean verified, and does not supersede tighter finite thresholds when available.

## Exact concrete examples

For d=32 (b=5), L=5 ln2+ln(33/32)−1/66 is strictly between 3 and 7/2, using .6931<ln2<.694 and bounds below. Thus j=5. For d=64 (b=6), L=6 ln2+ln(65/64)−1/130 is strictly between 4 and 9/2, giving j=7.

For t=2d+1, atanh expansion gives 2/t < ln((d+1)/d) < 2t/(t²−1). These and .6931<ln2<.694 imply:
- d=32: 45 < 1024 log₂(33/32) < 46. Exact rational cross-product differences for lower and upper inequalities respectively 18050 and 15521024, positive.
- d=64: 91 < 4096 log₂(65/64) < 92. Exact cross-product differences 45134 and 42849280, positive.

Thus d32 sufficient q=5*5+5120+46=5191 (ideal cutoff 5120, overhead71); d64 sufficient q=7*6+24576+92=24710 (ideal 24576, overhead134). These examples are illustrative sufficient thresholds, not assertions of best known finite values or novelty for specific d.

## Extension to d=4,8,16 (hence every d=2^b≥4)

Retain m,j,a,b',p,Delta as above. Define w=Delta/x=1−p and epsilon=1−u. Second transfer excess gives epsilon < b'(1−y)/(m y), so epsilon/w < kappa=b'/(m p). Whenever kappa<1, use ln t≥1−1/t on the first Bernoulli term:
KL(p||u)=(1−w)ln[(1−w)/(1−epsilon)]+w ln(w/epsilon) ≥ epsilon−w+w ln(w/epsilon)
≥w[ln(1/kappa)−1+kappa].
Last function is decreasing in epsilon/w on (0,1], so upper kappa yields lower bound. Consequently first power penalty ≥(j/2)Delta[ln(1/kappa)−1+kappa]. It suffices to bound this coefficient above a, since a(x−1)<a Delta.

Exact small-d cases:
- d4: 1.5<L<1.51, m=1.5,j=2,a<.01,b'<.5,m'=2. Detailed p product gives p>(1−.02/1.5)(1−1/2)=37/75>.493. Thus kappa<.5/(1.5*(37/75))=25/37<.7. Loss coefficient >ln(10/7)−.3>6/17−.3>.05>.01>a, using first positive atanh term.
- d8: 2<L<2.15, m=2,j=3,a<.15. General concave product p>1−1/m=.5, hence kappa<.5. Loss coefficient >1.5(ln2−.5)>1.5(2/3−.5)=.25>.15>a.
- d16: 2.8<L<2.81, m=2.5,j=4,.3<a<.31,b'<.2. General p>1−1/m=.6, hence kappa<.2/(2.5*.6)=2/15. Loss coefficient >2[ln(15/2)−1+2/15]>2(ln4−1)>2/3>.31>a.

Exact rational L comparisons can be reproduced with Python standard library:
```python
from fractions import Fraction as F
def log_bounds(t):
    # log((t+1)/(t-1)), t>1
    lo=2*sum(F(1,(2*k+1)*t**(2*k+1)) for k in range(5))
    hi=lo+F(2,11*t**9*(t*t-1))
    return lo,hi
l2,u2=log_bounds(3)
for d,b,a,z in [(4,2,F(3,2),F(151,100)),
                (8,3,F(2),F(215,100)),
                (16,4,F(28,10),F(281,100))]:
    lo,hi=log_bounds(2*d+1)
    c=F(1,2*(d+1))
    assert a<b*l2+lo-c and b*u2+hi-c<z
assert F(6,17)-F(3,10)>F(1,20)>F(1,100)
assert F(3,2)*(F(2,3)-F(1,2))>F(15,100)
assert 2*(F(4,3)-1)>F(31,100)
```
Atanh upper tail uses denominators at least 11 and geometric ratio 1/t². The [exact rational checker](evidence/universal-adjacent-power-constants.py) was separately replayed, all comparisons PASS; [native log](evidence/universal-adjacent-power-constants.log). The small cases are weaker than dedicated finite thresholds, but establish the adjacent-power elementary theorem uniformly for every d=2^b≥4. d=2 already has exact plateau from earlier theorem; it need not be included here.

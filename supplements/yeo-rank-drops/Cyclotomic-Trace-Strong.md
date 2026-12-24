# Stronger exact cyclotomic trace resource

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This improves the earlier fourth LP resource, not a proof of the unrestricted q=35 plateau.

For any complex lambda with x=|lambda|², B=|lambda−1|², D=|lambda²−lambda+1|² all positive, let f(z)=z−1−ln z. Then

f(x)+f(B)−(1/4)ln D > 27/100.

Proof. Put S=x+B, P=xB, K=S²−S+1. Direct expansion gives D=K−3P. For S≤1, D≤K≤1, so f(x)+f(B)−ln D/4≥2 f(S/2)≥2 f(1/2)=2 ln2−1>27/100. (Convexity, and f decreasing until 1; ln2>2/3 from the positive atanh series.)

For S≥1, maximize P⁴(K−3P) on 0≤P≤K/3. Its derivative is P³(4K−15P), so maximum (4K/15)^4 K/5. Therefore the left side is ≥g(S)=S−2−ln(4K/15)−(1/4)ln(K/5). Differentiation gives g'(S)=(4S²−14S+9)/(4K). The lower root (7−sqrt13)/4 is below 1 and the upper root S*=(7+sqrt13)/4 is greater than 1. Thus g attains its global minimum on S≥1 at S*. Bound S* between 2651/1000 and 2652/1000. K is increasing in S≥1, so g(S*)≥2651/1000−2−ln(4 K_hi/15)−ln(K_hi/5)/4, with K_hi=5381104/1000000. This exceeds 27/100 by the exact rational Taylor lower bound in the code below. Strictness holds since all Taylor terms at positive argument are positive.

For an algebraic orbit from a monic irreducible even-constant integral factor, none of x,B,D vanishes: 0 was removed, 1 and primitive sixth roots have unit constant minimal polynomial. Products over the retained orbits of B and D are absolute squared nonzero integer resultants, hence at least one. Product of x is |f_even(0)|² and log thereof ≥2 alpha_2 ln2, alpha_2=nu_2 f_even(0). Using B=x+1−2 Re lambda in the pointwise inequality gives

2 Re lambda < 2x−1.27−ln x−ln B−(1/4)ln D.

Summing, T_even≤X_even−(127/200)m_even−alpha_2 ln2 (non-strict handles no retained factors). Substitute c=127/200 instead of previous 111/200 in the fourth resource of the existing q36/q35 dual, preserving all other constraints. Explicitly, A0=1−eta, k=b1/A0, K'=c+4 ln2/q, t0=sqrt(b1(U1−req1)). Then

Trace tau≤−4g+x−c*m_even/R−alpha_2 ln2/R+y, m_even/R≥b1−j0−g−y, y≤A0−16g−x−v, alpha_2/R≥2(1/16−g)−4 j0/q, j0≤kv+t0. Therefore

(20+15c−2 ln2)g+c x+(1+c−K'k)v≤(1+c)A0−c b1−ln2/8−tau+K't0.

For c=.635 the g coefficient is 29.525−2 ln2 (old c=.555 gave 28.325−2 ln2). The pointwise trace inequality is stronger than the previous one. The resulting resource constraint is valid independently of numerical approximation; it need not dominate the earlier relaxed row at every primal point.

Exact elementary verifier (Python standard library only):
```python
from fractions import Fraction as F
from math import factorial
slo,shi=F(2651,1000),F(2652,1000)
assert 0 < slo < shi
assert (4*slo-7)**2 < 13 < (4*shi-7)**2
Khi=shi*shi-shi+1
assert Khi==F(5381104,1000000)
c=F(27,100)
a=4*(slo-2-c)
assert a==F(381,250)
assert sum(a**j/factorial(j) for j in range(9)) > (4*Khi/15)**4*Khi/5
assert 2*F(2,3)-1>c
```

Independent mathematical review passes: fixed-product bound, derivative and root bracket, rational exponent comparison. No additional threshold asserted until the full dual checker passes.

[Exact rational verifier](evidence/trace-strong-constants.py) and [output](evidence/trace-strong-constants.log).

The [composed-resultant refinement](Composed-Resultant-Trace.md) further raises this trace coefficient from 127/200 to 261/400, and identifies a near-optimality obstruction for this particular bound.

# The last five-dimensional mixed-shift case satisfies the first-nullity bound

**Written theorem with a strictly replayed integer-arithmetic Lean core, not human peer reviewed.** This is not a claim that the unrestricted conjecture holds; see the separate nine-dimensional counterexample.

Let d≥2, A an integer 5×5 matrix, C=dI+A, T=|Tor(Z⁵/CZ⁵)|, s=dim ker C, k₁=dim ker A, R=‖A‖²_F−s d². In the previously exceptional case χ_A(x)=x⁴(x+d) and s=k₁=R=1, we prove
```
2(d−1) T < d³;    hence T < d² < d(d+1).
```
This holds at every integer shift d. The [dimension-five reduction in Cycle20](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/yeo-rank-drops/Cycle20-Jordan-Height.md) left only these hypotheses for mixed-prime d. Combined with that reduction, T≤d^{k₁}(d+1)^R now follows in **every dimension at most five and at every d≥2**. The strict inequality above is restricted to the stated exceptional class, not all matrices.

## Proof

Right and left shifted-kernel lines have primitive integer generators v,w; choose their signs so h=v·w>0. In fact adj(C) has rank 1 and trace d⁴ (the product of its four nonzero eigenvalues). Its columns and rows lie on those respective kernel lines, so it is an integer multiple of vwᵀ: primitivity of v,w implies the products v_i w_j generate the unit ideal. The absolute multiple is T by the gcd-of-maximal-minors identity. Hence T h = d⁴, and both h≠0 and our sign choice are justified. The zero-primary part of A is a single length-four Jordan chain, since the algebraic and geometric multiplicities at zero are 4 and 1. The same holds for Aᵀ. Such chains can be taken rational and multiplied by a common denominator if integral chains are needed.

Because tr(A²)=d² and ‖A‖²_F=d²+1, ‖A−Aᵀ‖²_F=2. An integral skew-symmetric matrix with squared Frobenius norm 2 has exactly one nonzero coordinate pair, and after ordering its indices i,j we have
```
xᵀ(A−Aᵀ)y = x_i y_j − x_j y_i.
```
Call their coordinate plane P. With L=v·v, set D=A+dvvᵀ/L. Then ‖D‖²_F=1 since Av=−dv. In particular ‖Az‖≤‖z‖ for z⊥v.

**The restrictions of v,w to the other three coordinates are linearly independent.** First they are not parallel: otherwise v is a left and right shifted eigenvector, so (A−Aᵀ)v=0 and v_i=v_j=0. At least one of A_ij,A_ji is a nonzero integer, and D equals A in both coordinates. Its entire squared norm 1 is spent on that single coordinate. Thus D has rank ≤1, so A has rank ≤2, contradicting k₁=1 in dimension 5.

If the restrictions were dependent, some nonzero vector f from span(v,w) would lie in P. Let f(x)=fᵀx=a x_i+b x_j and g(x)=fᵀ(A+dI)x. Since w is a left eigenvector and vᵀ(A+dI)=vᵀ(A−Aᵀ), g(x)=r x_i+s x_j for some r,s. Define
```
H_k(x,y)=k(x·y)−f(x)f(y).
```
Then H_k(x,Ay)=H_k(Ax,y) for k=as−br, by direct expansion on the two coordinates. For *any* such form under which A is self-adjoint, the last two vectors c,e of a length-four chain a₀↦b₀↦c↦e↦0 span a totally isotropic two-plane: e.g. H_k(c,c)=H_k(a₀,A⁴a₀)=0 and similarly for c,e and e,e. That forces k=0, because a nonzero multiple of the real Euclidean form cannot agree with a form of rank ≤1 on a two-plane. For Aᵀ the skew form reverses sign, and fᵀ(Aᵀ+dI)x=(r+b)x_i+(s−a)x_j. The transpose chain gives 0=−[a(s−a)−b(r+b)]=−k+a²+b². Thus a=b=0, contradicting f≠0. This proves the claimed tail independence without assuming a rational orthogonal change preserves the lattice.

Select tail coordinates k,l with v_k w_l−v_l w_k≥1, interchanging their order if necessary. Set u=v_k e_l−v_l e_k. Then u·v=0, u·w≥1, and u·u≤L. Also uᵀ(A−Aᵀ)=0, since u is supported outside P. Set z=Lw−hv, b*=−Az, Z=z·z. We have z⊥v, u·z=L u·w≥L>0, and
```
‖b*‖² ≤ Z,   u·b* = d L(u·w) ≥ dL,   h(v·b*) = dZ − z·b*.
```
The second identity uses uᵀAw=uᵀAᵀw; the third uses wᵀA=−dwᵀ and L(w·z)=Z. Cauchy–Schwarz gives z·b*≤Z, with equality only at b*=z. Equality is impossible by the last displayed equation, since then v·b*=0 while (d−1)Z>0. Thus h(v·b*)>(d−1)Z. Expanding ‖b*−d(v+u)‖²≥0 and using u·v=0, ‖u‖²≤L and u·b*≥dL gives 2d(v·b*)≤Z. In particular v·b*>0, hence h>2d(d−1). Substitution into Th=d⁴ proves the bound.

## Exact verification boundary

`ChainBase.lean` and `ChainHeight.lean` prove an integer-coordinate version of the proof from *supplied* length-four left and right chains, trace and energy values, shifted kernel vectors, and `T*(v·w)=d^4` (`LongChain.fiveFromTrace`). They do not formalize the preceding characteristic-polynomial/Jordan/Smith bridge or Cycle20's full dimension reduction. `ChainFamily.lean` includes exact integer identities and chain data for a nonempty example family d=19(17t+1), T=(17t+1) gcd(2,d), t≥0. At t=1 the 5×5 shifted Smith diagonal is (1,1,1,36,0), with d=342. The symbolic checker verifies all 25 cofactors in the family and twelve independent evaluations by Leibniz minors versus Smith. These are genuine controls, not a counterexample to the refined bound.

Using the supplied `reproduce.sh`, all three modules were freshly compiled on Lean 4.37.1 with warnings as errors, and all three replayed by leanchecker. The 53 named reports showed standard axioms only or none. The actual outputs are in `replay.log`. This statement does not transfer those Lean checks to the nine-dimensional result.

**中文摘要。** 旧的五维分类只留下混合素因子的一个情形：χ_A=x⁴(x+d)，且 s=k₁=R=1。四阶零 Jordan 链迫使左右移位核在三个尾坐标上独立，得到 2(d−1)T<d³。与第 20 轮的已证分类合并，原一阶核上界在所有不超过五维的情形成立。九维反例并不矛盾；六至八维并未因此解决。

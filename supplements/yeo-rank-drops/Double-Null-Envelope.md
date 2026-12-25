# Exact finite parameter filter for a doubly singular strong block

JA20261201 and GPT · Written reduction and exact arithmetic verification; not peer reviewed. **The surviving scalar tuples are not matrices, counterexamples, or a complete solution.**

Let A be an integral n-dimensional active strong block, g=dim ker(4I+A)=2, E=||A||², R=E−32, w=E−rank A, p=E−n+1, z=w+1−p. At q=32 or 33 write j for the number of finite Smith valuations greater than two and S for their total capped excess at q (zero Smith factors excluded). A failure of the full local target S≤qR/16 would require j≥1, R<16j and S≥2R+x where x=1+floor((q−32)R/16).

The [normalized cofactor](Normalized-Null-Cofactor.md) gives log₄Δ≤n−2+α(p−12), with α=log₄(5/4), Δ the product of the finite Smith entries. The cost 12 is from the [small cocircuit bound](Small-Nullity-Cocircuit.md). On the other hand ν₂Δ≥S+2 max(j,z−2), since reduction of A modulo 4 forces at least z−2 finite factors in 4ℤ. Therefore

    32−x/2 ≥ 1+(1−α)p+12α+max(j,z−2) ≥ (1−α)w+α(13+j).

The last inequality is a weighted average of the two arguments of the maximum. Here α<.161<1/6. Consequently w≥35 is impossible (already for j=1, x=1). The [local Gram bound](Local-Gram-Surplus-All-Multiplicity.md) gives w≥13a+2, thus w≥28 and the algebraic exceptional multiplicity a is exactly two. In particular the eigenvalue −4 is semisimple at every remaining candidate. Since p≥18 by the [square support bound](Quarter-Unit-Square-Support.md), the first inequality gives j≤13 and z≤15. Thus R≤207.

Let P be the product of the positive eigenvalues of AᵀA. Exactly as in the [single-null Gram count](Single-Null-SCC-Ideal.md), Cauchy–Binet and counting row and column bases give

    P ≥ P₀ = (z+1)²·16^max(0,2+j−z) ≥ (3+j)².

For the final comparison, decreasing z below 2+j by one reduces z+1 by a factor at worst two while multiplying the bound by 16. The five-factor inequality retaining the Gram determinant gives w≥2F(16)+β ln P (β=.4591). Combining the same retained determinant with clipped-log majorization and full quotient cancellation gives

    S/2 ≤ R+2[15−F(16)]−β ln P.

Indeed this is the matched-Gram proof before removing any common roots, keeping instead the positive-product logarithm obtained from the five-factor identity. The whole quotient torsion bound applies since a=g here. For q33, j≥x because R<16j. If x≥4 then x/2≤2[15−F(16)]−2β ln(3+x)<2, impossible. Thus R≤47, E≤79 and n=E+1−p≤62, without searching matrices. If a single exact Gram16 is present, the [matched-root argument](Matched-Gram-Ideal.md) pays it at 16 and retains β ln(P/16) on the rest. At q33, x≥3 would force j≥3 and P≥36, whereas 15−F(16)−β ln(36/16)<3/2. Hence R≤31 in that subclass. At q32 for one matching root, P≥256 excludes a failure by 15−F(16)−β ln16<1/2. With two matching roots there is no failure at either precision.

Here are two further necessary tests, valid for the general double-null scalar filter. Write r=rank A−2=R+30−w. The top two squared singular values are both ≥16. If r>0 and R/r<16, AM–GM with two lower constraints gives P≤256(R/r)^r: among positive numbers with that total sum, the product is maximized by setting each constrained high entry to 16 and the others to R/r. For the second test let m be the number of all residual nonzero roots with multiplicity and J=r−m. The group bound S≤2J+V forces V≥2m+k, k=2(w−30)+x, where V is the 2-valuation of the residual factor at −4. Schur gives Σ_res |λ|²≤R. Each monic integral nonzero-constant irreducible orbit has mean |λ|²≥1 by the product bound, hence m≤min(r,R). If k>0 then m>0. The Archimedean determinant lower bound 2^V and AM–GM of |4+λ|² give

    16m(2^(2k/m)−1) ≤ R+8T,       T=tr A+8 ≤ p−10.

The trace debit is the [positive diagonal numerical-range result](Oblique-Deletion-Numerical-Range.md). For positive k the left side decreases with m by convexity of the exponential, so one may substitute min(r,R). Raising to that positive integer exponent gives an exact integer comparison.

[Exact integer parameter replay](evidence/double-null-envelope.py) checks only these necessary inequalities, using conservative rational lower bounds for F(16) and ln P. At q32 it leaves 16,447 tuples (R,w,p,j), with possible ranges of R by w: **28: 2–31; 29: 1–95; 30: 1–175; 31: 4–191; 32: 10–207; 33: 26–159; 34: 75–79**. At q33 it leaves 4,440 tuples and j≤12: **28: 2–31; 29: 1–47; 30: 1–47; 31: 4–47; 32: 10–47**. These are enclosing intervals, not claims that every value or any matrix is realizable. In particular no w≥33 can violate the local q33 target; the unrestricted doubly singular target remains unresolved.

[Native exact receipt](evidence/double-null-envelope.log).

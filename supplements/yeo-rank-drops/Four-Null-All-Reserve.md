# One-bit local slack at semisimple nullity four, without an energy cap

JA20261201 and GPT · Written proof and independently replayed exact integer relaxations. Not peer reviewed or end-to-end Lean.

**Theorem.** For any integral principal strong block with geometric and algebraic −4 multiplicity both four, write E=64+R and S for the capped finite q32 Smith excess. Then S≤2R+1, without any reserve or dimension restriction. In particular its full clipped length satisfies L32≤2E+1. This is not the stronger local bound S≤2R.

The [previous small-reserve proof](Four-Null-Small-Reserve.md) covers 0≤R≤47. Assume R≥48 and S≥2R+2. Use its scalar envelope with x=2: w≥54, p≥34, z=w+1−p≥0, 1≤j≤30 (a relaxed upper bound), R≤16j−1, r=R+60−w, and
```
63 ≥ 3+p+α(22−p)+max(j,z−4), α=ln(5/4)/ln 4<.161.
```
Replacing α by .161 strictly weakens this because p≥34. Since max(j,z−4)≥z−4 and p≤w+1, the right side is at least w+.161(21−w); w≥72 is impossible. The implementation allows w=72 as well. Thus r≥R−12>0 and R≤16r throughout. The prior Gram bound for fixed R reads G≤16^4(R/r)^r. Also let e=max(0,4+j−z), P0=(z+1)^2·16^e, c the nontrivial nil-chain count, and L the actual glue bit count. Define
```
j2 ≥ max(0,ceil((2R+2−j)/31)),
L ≥ max(0,2e,4+j−c+e,2(4−c)+j+j2),
P=max(P0,(c+1)^2·4^L),  B=w−4F(16)−.4591 ln P.
```
The necessary bound 1≤B+(60−w)=60−4F(16)−.4591 ln P gives P<2^20 and L<10, using F(16)>13.23645. For each integer residual degree m, the same previous necessary tests use D=2m+2(w−60)+2, D0=max(0,D+2max(0,c−j)), v=max(D0,D+8−L), a=2 floor(D0/32)+min(2,D0 mod32). Require 1.08a ln2≤B, V≥v with V≤2.074m+2B−1.16a ln2, Schur product R^m≥4^a m^m, and (16m+R+8min(p−18,floor sqrt(mR)))^m≥4^v m^m. The m=0 case requires a=v=0. The existing w55/P≥64 and w56/P≥400 [Gram barriers](Four-Kernel-Gram-Barriers.md) are also retained.

**Entire reserve interval at once.** For fixed j put Rhi=16j−1 and rhi=Rhi+60−w. Replace j2 by its lower cap at R=48, and r and R by their upper caps in degree and nil-count upper bounds, Schur and trace. If c=0, m=r≥48+60−w. For the Gram bound, r ln(R/r)=r ln(1+(w−60)/r) increases with r because its derivative is ln t+1/t−1≥0 for t=R/r>0. Thus G≤16^4(Rhi/rhi)^rhi. All replacements relax necessary tests, and so cannot lose a matrix. The primary directed-integer replay enumerates the resulting enlarged domain, including all j=4,…,30, with zero projected profiles after the tests. No enumeration of matrices or assumption that R=Rhi is made.

The independent replay uses an even weaker bound, ln G≤4ln16+w−60 by ln t≤t−1, hence G≤65536·3^(w−60) for w≥60, or G≤65536/2^(60−w) otherwise. Its logarithm lower bound uses two rational atanh terms after integer binary range reduction (ln2>.693140); it does not impose the P<2^20 or L<10 cap directly. It visits 127,576 glue profiles after its scalar checks, with no degree candidate even reaching the trace check. A third R-first exact replay checks R=48,…,63 individually instead of enlarging to Rhi; no profile survives. These proofs use the same earlier mathematical necessary inequalities but different finite enclosures. [Primary](evidence/four-null-all-reserve.py) · [receipt](evidence/four-null-all-reserve.log) · [independent all-reserve](evidence/four-null-all-reserve-independent.py) · [receipt](evidence/four-null-all-reserve-independent.log) · [R-first check](evidence/four-null-48-63-independent.py) · [receipt](evidence/four-null-48-63-independent.log).

**Composition.** When at most one singular strong diagonal block has semisimple nullity four and every other singular strong block has nullity at most three, the previous [full local theorem through three](Triple-Null-Full-Length.md) and [arbitrary-coupling composition](SCC-Primary-Composition.md) give L32(C)≤2E+1. Hence h high factors imply E≥16h by integrality. More generally if there are t such nullity-four blocks and no other singular block exceeds nullity three, L32(C)≤2E+t. This proves the ideal lower bound in the one-block class, not in arbitrary nullity. The diagonal deletion witness attains 16h. By monotonicity of normalized clipped length the one-block ideal lower bound extends to q≥32.

[Conditional integer implications](../../lean/Cycle81Final.lean) · [compiler and kernel receipt](evidence/Cycle81Final.log).

**Later extensions:** [nonsemisimple four-nullity](Defective-Four-All-Reserve.md) removes semisimplicity from the all-reserve one-bit bound; [large-reserve result](Four-Null-Large-Reserve.md) improves it to zero local slack for semisimple R≥48.

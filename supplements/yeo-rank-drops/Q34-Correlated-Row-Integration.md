# Exact correlated row insertion into generic q34 chain-FM checker (option)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently reviewed exact resource insertion, with no new threshold claim or complete run. This integrates the already published exact joint scalar from [certified joint spectral-trace scalar](Joint-Spectral-Trace-Resource.md) into the existing exact q34 LP predicate. It is an independent extra necessary row, so old proof predicates remain valid. One can apply it to a verified serialized frontier preserving complete coverage and prefix/version provenance, or begin a whole-domain replay.

## Derivation and signs

Use published normalized variables A0=1−η, b_j=r_j/R, g=(a−s)/R≥0, x=X_e/R, y=X_o/R, v=nil-primary energy/R≥0, τ=tr X/R, j0=J1/R and z_j=J_j/R=j0−ell_j, ell1=0, ell2=b1−b2. Under E<16h, H/R≥1/16. The already verified joint scalar is
ln|4+z|+α ln|z|²+5 Re z+5+positive odd-constant resultant logs≤β|z|²,
α=4909/1000, β=31/4=7.75.
Summation over even residual orbits gives
β x ≥ ln2(V+2α A₂)/R + 5 T_e/R + 5 m_e/R.
The established group constraints L_j=q_j(H−gR)≤2J_j+V and L_j≤2J_j+(q_j/2)A₂ imply
V+2α A₂≥(1+4α/q_j)(L_j−2J_j),
even if right side is negative. Define W_j=(q_j+4α) ln2 and F_j=5+2W_j/q_j. Then after dividing by R, using T_e/R≥τ+4g−y, m_e/R≥b_j−z_j−g−y, and energy y≤A0−16g−x−v:
βx≥W_j(H/R−g)−(2W_j/q_j)z_j+5τ+20g−5y+5b_j−5z_j−5g−5y
≥ W_j H/R +(175−W_j)g−F_j z_j+5τ+5b_j−10A0+10x+10v.
Move terms and use H/R≥1/16 (W_j>0):
(175−W_j)g+(9/4)x+10v≤F_j z_j−W_j/16−5τ−5b_j+10A0.
The prior effective strong trace resource adjusts x'=x−(p/r)z_exception≤x, nonnegative. Left x coefficient 9/4>0, so replacing by x' safely weakens. No new exception slack assumption: the original joint scalar uses only odd resultant polys and applies to every retained even orbit, including the previous exceptional quadratic. This is the exact same sign as the earlier correlated row (negative x coefficient if written ≥).

On each active lower-envelope segment, existing independent entropy gives j0≤aa v+bb. As F_j>0, z_j≤aa v+bb−ell_j yields
(175−W_j)g+(9/4)x'+(10−F_j aa)v ≤ F_j(bb−ell_j)−W_j/16−5τ−5b_j+10A0.
This is an upper x' row. x',g,v all nonnegative; in box interval arithmetic take lower endpoints of every left coefficient (even if signed), upper endpoint of RHS. Products use existing outward mul/div/sc, so bb−ell may have either sign without issue. The exact x coefficient 9/4 positive ensures existing cross multiplication with lower x rows and FM elimination safe. Both j1 and j2 independent.

## Minimal patch

Insert after the existing four-element upper array and before lower x array within lpCheck's active envelope loop in exact generic q34 chain-FM source (e.g. [rank-bounded exact source](evidence/q34-rank-bounded-certificate.js), or trusted fringe source with same function):
```js
// Correlated joint spectral-trace resource (ordinary proof: q34 joint scalar note).
  // Work in unnormalized natural-log coefficients, avoiding unnecessary divisions.
  // W_j = ln(2)*(q_j+4*4.909), F_j = 5+2*W_j/q_j.
  // (175-W_j)g + (9/4)x' + (10-F_j*aa)v
  // <= F_j*(bb-ell_j) - W_j/16 - 5*tau - 5*b_j + 10*A.
  for(let [qj,bj,ellj] of [[34,b1,rat(0)],[32,b2,ell]]){
   const Wj=mul(LN2,add(rat(qj),sc(rat(4909,1000),4)));
   const Fj=add(rat(5),sc(Wj,2,qj));
   const G=sub(rat(175),Wj),XC=rat(9,4),VC=sub(rat(10),mul(Fj,point(aa)));
   const RHS=add(sub(sub(sub(mul(Fj,sub(point(bb),ellj)),sc(Wj,1,16)),sc(t,5)),sc(bj,5)),sc(A,10));
   if(XC[0]<=0n||Fj[0]<=0n)throw Error("correlated row coefficient");
   upper.push([G[0],XC[0],VC[0],RHS[1]]);
  }
```
All other predicates, interval arithmetic, envelope, rank/eta/trace domain and subdivision unchanged. The snippet is an option, not a standalone complete checker. If applying to higher/lower q, adjust q_j and domain separately; as written q1=34,q2=32 and generic H/R≥1/16.

## Diagnostic only

The original and patched test functions were evaluated on 240 deterministic narrow boxes around b1≈.9–1.18,b2≈.85–1.11,η≤.04,τ≈.1–.36, with no heavy DFS. All 156 original prunable boxes stayed prunable; three more boxes pruned; unpruned84→81. Known exact rational q34 relaxation witness still unpruned (both return −1), as expected from previous witness checks. This is a safe strengthening, not a complete unrestricted q34 solution. No new full coverage claim or threshold.

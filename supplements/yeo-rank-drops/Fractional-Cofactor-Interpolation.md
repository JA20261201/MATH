# Fractional precision extension using the multi-row cofactor correction

JA20261201 and GPT · 25 December 2026 · Independent written proof, not peer reviewed. No priority claim.

## Setting and inherited lemmas

Let b ≥ 1, d = 2^b, q ≥ 1, t = ceil(q/b), δ = q/b − t + 1 ∈ (0,1], α = log_d(1+1/d), G = d²−1−b. In the original Yeo integer-grid reduction, C=dI+A for integral square A, and the energy is E=||A||_F². The number h of Smith factors divisible by 2^(b+q), with zero factors counted, is the admissible rank-drop budget. Let g be the nullity of C. Energy, h and g add over weakly connected support components, so it suffices to prove the inequality componentwise. For a connected component write m for its order, e for energy, u for rank(A), w=e−u and p=e−m+1. These quantities belong to the component.

Use the existing Yeo nonsingular bound e≥th for g=0, pure singular bound e≥d²h for h=g, and the existing mixed-component Gram/support estimates w>Gg and p≥1+Gg/2 for h>g≥1. In the mixed case the [multi-row omitted cofactor estimates](Multiple-Omitted-Rows-Cofactor.md) are:

(1) (1+q/b)(h−g) ≤ e+1−g−(1−α)p−αdg.

(2) (q/b)(h−g) ≤ e−w+αp−αdg.

The earlier fractional criterion had no −αdg terms in (1)–(2). We use just these inherited results; this note supplies the new interpolation algebra. It is not a claim of independent rediscovery of the inherited lemmas.

## Claim

If δ≤1−α and q/b ≤ (1+δ−α)G/2+αd, then E≥th. If δ≥1−α and t≤(1−α)G+α(d+1), then E≥th. For n≥(t+1)k the minimum energy for at least k divisible factors is exactly tk, by the established disjoint signed-path construction with t units of energy on each (t+1)-vertex path. In particular, no independence assumption on different kernel vectors or on the original matrix dimension is introduced in the lower bound.

These cutoffs imply t≤d² (for b≥2 combine G<d², d≤G and t≤1−δ+(1+δ−α)G/2+αd≤G when G≥2 and d≤G/2; for b=1 only δ=1 arises and the second cutoff is <d²). Thus the nonsingular and pure singular cases give the desired conclusion. If h=0 the conclusion is trivial.

## Proof

Set H=h−g. Taking (1) with weight 1−δ and (2) with weight δ gives

e ≥ tH+(1−δ)(g−1)+(1−δ−α)p+δw+αdg.  (3)

If δ≤1−α, both the relevant p coefficient and the w coefficient are nonnegative, and the latter is positive. Substitute p≥1+Gg/2 and w>Gg. The right side of (3) is strictly greater than

th−α + g[(1−δ)+(1+δ−α)G/2+αd−t].

The stated sufficient inequality is exactly the condition making the square-bracketed expression nonnegative. As 0<α<1 and e is integral, e>th−α implies e≥th.

If δ≥1−α, suppose for contradiction e≤th−1. Inequality (1) becomes

(1−α)p ≤ (t−1−αd)g−δH,

because 1+q/b=t+δ. The coefficient of p in (3) is nonpositive. Substitution of this upper bound in (3), with w>Gg, yields strictly

e > th−(1−δ)
   + δ/(1−α) · [(1−α)G+α(d+1)−t]g
   + δ(δ+α−1)/(1−α) · H.

Both last terms are nonnegative by hypothesis, and 1−δ<1. Hence e>th−1, contradiction. Summing the component bounds proves E≥th. The proof was independently mathematically reviewed.

**Dyadic simplification.** Write δ=j/b, with 1≤j≤b. Since bα=log₂(1+1/d)<1, the branch δ≥1−α only occurs at δ=1. The second criterion is an integer refinement by +α of the [previous integer cutoff](Multiple-Omitted-Rows-Cofactor.md) (1−α)G+αd. It is an analytical refinement, not an automatic gain of one whole integer precision unit.

## Exact strict advances over the prior fractional criterion

For nonintegral q/b, the prior displayed criterion read q/b ≤ (1+δ−α)G/2. The new one adds +αd. With δ=j/b and N=(b+j)G+2(b−j)−2bt, the old criterion is α≤N/(bG) and the new criterion is α≤N/[b(G−2d)], provided G−2d>0. For the five examples below the ratios are positive. To compare α with u/v exactly, compare the integers (d+1)^v and d^(v+u); their ordering gives the ordering of α and u/v. The following five strict integer comparisons were executed and independently confirmed:

| d | b | j | t | q=b(t−1)+j | old upper α | new upper α |
|---|---|---|---|---|---|---|
| 8 | 3 | 1 | 39 | 115 | 1/18 | 5/66 |
| 8 | 3 | 2 | 49 | 146 | 2/45 | 2/33 |
| 16 | 4 | 1 | 155 | 617 | 21/1004 | 7/292 |
| 32 | 5 | 4 | 912 | 4559 | 22/2545 | 22/2385 |
| 64 | 6 | 5 | 3741 | 22445 | 89/24534 | 89/23766 |

For every row, α is strictly greater than the old upper bound and strictly smaller than the new upper bound. Therefore at the stated precision the minimum energy equals tk for n≥(t+1)k: respectively 39k for n≥40k, 49k for n≥50k, 155k for n≥156k, 912k for n≥913k, and 3741k for n≥3742k. The q115 case is the first possible q with t=39. For q146, the only earlier q in t=49 is q145, whose previous residue-one criterion stopped at t=38. More generally in each fixed-t nonintegral precision interval the old sufficient cutoff is nondecreasing in δ because G/2−1≥0; the earlier residues cannot pass that old condition if the displayed residue fails it. The lower bound at later precision cannot be propagated backward by monotonicity. Thus these comparisons are genuine gains relative to the previously displayed interpolation criterion, not a priority assertion relative to all possible prior arguments.

Reproduce the comparisons without floating point (Python):

```python
for d,t,old,new in [
  (8,39,(1,18),(5,66)),
  (8,49,(2,45),(2,33)),
  (16,155,(21,1004),(7,292)),
  (32,912,(22,2545),(22,2385)),
  (64,3741,(89,24534),(89,23766)),
]:
    u,v=old
    assert (d+1)**v > d**(v+u)
    u,v=new
    assert (d+1)**v < d**(v+u)
```

## Optional bounded audit of integer refinement

No floor increases occur for the revised integer cutoff (1−α)G+α(d+1) relative to (1−α)G+αd for 1≤b≤500. This is a finite computational observation, not an all-b theorem. Exact BigInt checks, rather than decimal logs, independently verified every value; [source and receipt](evidence/fractional-integer-floor.js), [replay result](evidence/fractional-integer-floor.log). To reproduce, use the series ln((y+1)/(y−1))=2 sum_{i≥0}1/((2i+1)y^(2i+1)), y≥3. Scale by S=2^1100, floor each term, accumulate m nonzero terms; first omitted term is <1 scaled unit and subsequent terms decay by factor less than 1/y²≤1/9, so tail is <2 scaled units. Total scaled lower/upper bounds differ by at most m+2 units. This encloses ln2 with y=3 and ln(1+1/d) with y=2d+1. Since G is integral, floor of the old cutoff is G−ceil((G−d)α), and the new one is G−ceil((G−d−1)α). The exact enclosures establish equal singleton ceil intervals for b=2,...,500; b=1 directly gives floor 2 in both cases.

```javascript
const S=1n<<1100n;
function at(y){
  let z=y,k=1n,s=0n,c=0n;
  while(true){
    let q=(2n*S)/(k*z);
    if(!q)return [s,s+c+2n];
    s+=q;c++;k+=2n;z*=y*y;
  }
}
const [L,U]=at(3n);
const ceil=(x,y)=>(x+y-1n)/y;
for(let b=2;b<=500;b++){
  let n=BigInt(b),d=1n<<n,G=d*d-1n-n,[l,u]=at(2n*d+1n);
  let vals=[G-d,G-d-1n].map(k=>[ceil(k*l,U*n),ceil(k*u,L*n)]);
  if(vals.some(([x,y])=>x!==y)||vals[0][0]!==vals[1][0])
    throw Error("unexpected b="+b);
}
```

The branch identities and five integer-power checks are ordinary mathematical proof plus exact arithmetic. This note does not claim that the new proof itself has been encoded in Lean, nor that the full Yeo conjecture has been solved.

[Independent exact arithmetic certificate](evidence/gram-fraction-exact.py) and [receipt](evidence/gram-fraction-exact.log) include all five integer-power comparisons. The [third integral Gram resultant](Third-Gram-Resultant-Path-Ranges.md) strengthens the Gram input in these same inequalities; no general q33 proof.

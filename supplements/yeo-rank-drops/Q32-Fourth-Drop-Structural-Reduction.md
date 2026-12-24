# Quarter-grid q32 fourth-drop structural reduction

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Assume E<64, h≥4, d=4,q=32. This is an independently reviewed written reduction; the companion [lower-bound theorem](Q32-Fourth-Drop-Near-Saturation.md) excludes E≤62. Published q35 resource simulation implies contradiction whenever R=E−16s≤16(q−2)H/33=480H/33, H=h−s, s=true nullity. If s=0, Yeo nonsingular lower E≥h ceil(q/2)=16h contradiction; if a≥h, Schur E≥16a contradiction. Hence s≤3. For h≥5, R≤63−16s≤480(5−s)/33, so h=4. Integer case list:
- s=1,H=3,E=60..63,R=44..47.
- s=2,H=2,E=62,63,R=30,31.
- s=3,H=1,E=63,R=15.
All lower integer E excluded by simulation. (For fixed k4, h≥4 includes any extra high factors; no rounding assumption.)

## Exclude a>s in all residual cases
Established two-log rank estimate w=E−rank A>13a gives r=rank X=rank A−s≤E−13(s+1)−1−s if a≥s+1. For s3 this contradicts a≤3 immediately. For s1,r≤32,33,34,35 respectively; s2,r≤20,21. Since X has eigenvalue −4 when a>s, σ₁(X)≥4. The standard unfiltered AᵀY nuclear-volume estimate at rank r is
  vol_r(AᵀY) ≤ [(4+sqrt(R/r)) sqrt(R/r)]^r.
r=rank X>0 by torsion transfer. For r>1,R<16r, AMGM on positive singulars and top σ₁²≥16 gives
  vol_r(X)² ≤16 ((R−16)/(r−1))^(r−1).
Indeed fixing largest squared singular λ≥16, remaining sum≤R−λ and λ[(R−λ)/(r−1)]^(r−1) decreases for λ≥R/r in its positive domain. For r=1 or R≥16r use ordinary (R/r)^r. Thus square of transfer target volume bounded by product of these two squared-volume resources. Actual target has torsion order≥2^(qH) (left multiplier AᵀA); hence square≥2^(64H). Every possible integer r excluded by exact rational comparison below, using upper approximation of sqrt(R/r). All 175 comparisons pass; no actual matrix enumeration.

```javascript
function isqrt(n){if(n===0n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
let S=1000000n,N=0;
for(let [s,Es] of [[1,[60,61,62,63]],[2,[62,63]]])for(let E of Es){
 let R=E-16*s,H=4-s,rmax=E-13*(s+1)-1-s;
 for(let r=1;r<=rmax;r++){
  let br=BigInt(r),BR=BigInt(R),sq=isqrt((BR*S*S+br-1n)/br)+1n;
  // Verify sq/S is an upper sqrt(R/r); then top AᵀY volume².
  if(sq*sq*br<=BR*S*S)throw Error("sqrt bound");
  let p=(4n*S+sq)**(2n*br)*BR**br,den=(S*S*br)**br;
  if(r===1||R>=16*r){p*=BR**br;den*=br**br}
  else{p*=16n*BigInt(R-16)**BigInt(r-1);den*=BigInt(r-1)**BigInt(r-1)}
  if(p>=(1n<<BigInt(64*H))*den)throw Error("fail rank");
  N++;
 }
}
if(N!==175)throw Error("count");
```
Therefore a=s (−4 semisimple) in all remaining tuples.

## Exclude true nullity s=1 (a=1)
On weak support components, h and E additive; if every component has h_i≤3, the published exact d4 k≤3 q32 lower yields E_i≥16h_i, contradiction. Thus one weak component carries h=4; restrict to it, E≤63. It has s≤1, and s=0 nonsingular impossible. We may assume weak connected A. Let p=E−dim A+1 and α=log_4(5/4)<1/6. Published omitted-row tree minor bound gives
  N^3≤4^(dim A−1)(5/4)^(p−4).
Taking log_4, 51≤E−p+α(p−4). If p≥14, RHS≤63−14+10/6<51, impossible; so p≤13.

Published row-envelope theorem gives p_B≥12 for any SCC B with −4 eigenvalue (row surplus≥11). The positive-diagonal refinement in One-Kernel-Trace-Obstruction removes all positive diagonal entries before row-envelope, yielding p≥12+sum positive diagonal squares, and hence tr A≤p−12≤1. Explicit reason: choose −4 singular SCC, entrywise abs after removing its positive diag still has spectral radius≥4 because (A−diag positive)|x| row inequality uses |−4−positive|≥4; remaining weak tree contraction charges every exterior vertex at least one non-diagonal unit, all positive diagonal costs remain extra. Other SCC contributions nonnegative. Thus trace bound valid.

Let w=E−rank A≥15 by published dimension-free local W15 lemma and SCC rank-energy subadditivity, r=rank A−1≤47, J=rank zero-primary, m=r−J residual nonzero eigenvalue count. From characteristic group budget 96=q(h−a)≤2J+V, V=ν₂(f(−4)), we have gain G=V−2m≥96−2r. If r≤46 then G≥4. If m=0 this already impossible; otherwise determinant modulus |det(4I+D)|≥2^V≥4^m 2^G. AMGM over residual roots λ yields
  8 tr D+X_e+X_o ≥16m(2^(2G/m)−1)>32G ln2≥128ln2>88.
But tr D=tr A+4≤5 and X_e+X_o≤E−16≤47 by Schur, so LHS≤87, contradiction. Thus r=47, forcing E=63,w=15.

There is a unique full SCC B with −4 (a=1) and W_B=15; all other blocks W_i=0 by subadditivity and local W15. Such blocks are signed permutations or zero singletons, so no even-constant residual factor there. SCC surplus p_B≤p≤13, hence z_B=dim B−rank B=W_B−p_B+1≥3; no empty rows/cols in B implies P_B=product positive squared singulars≥(z_B+1)^2≥16 by rank-basis counting. Gain G≥2 requires at least one residual factor with constant divisible4: otherwise all even-constant factors have valuation1 at −4 (mod4), so V≤m and G≤0. So B contains such an irreducible monic factor degree m≥1 and norm≥4.

Established W15 high-orbit Gram bound (same method as published q29/q32 k3): put r_B=rank B−1≤47, E_B=r_B+16. Top m+1 squared singular product H≥256 by exterior spectrum, with largest≥16. Tangent logarithm at [16,16^(1/m),...,16^(1/m)] and AMGM on remaining r_B−m factors gives
  P_B ≤ 256[(r_B−m16^(1/m))/(r_B−m)]^(r_B−m)
when positive (if m=r_B or numerator nonpositive, impossible). For fixed m increases with r_B. At r_B=47, exact root table below gives upper <16 for every m=1..46, contradiction. Proof of tangent: if x₁≥16 and a=16^(1/m)≤16, then ln(H/256)≤(sum top −16−ma)/a; remaining mean≤β−a ln(H/256)/(r_B−m), β=(r_B−ma)/(r_B−m)<1. Tangent log at β yields ln(P_B/(256 β^(r_B−m)))≤(1−a/β)ln(H/256)≤0. Exact table:
```javascript
let r=47,S=1000000n,max=0n,arg=0;
for(let m=1;m<r;m++){
 let lo=S,hi=16n*S+1n,goal=16n*S**BigInt(m);
 while(hi-lo>1n){let x=(lo+hi)>>1n;if(x**BigInt(m)<=goal)lo=x;else hi=x}
 if(!(lo**BigInt(m)<=goal&&goal<(lo+1n)**BigInt(m)))throw Error("root bracket");
 let a=BigInt(r)*S-BigInt(m)*lo;if(a<=0n)continue;
 let den=(BigInt(r-m)*S)**BigInt(r-m),num=256n*a**BigInt(r-m);
 if(num>=16n*den)throw Error("fail high orbit");
 let cap=(1000n*num+den-1n)/den;if(cap>max){max=cap;arg=m}
}
if(max!==11039n||arg!==23)throw Error("unexpected max");
```
Independent hosted V8 and native Node PASS, maximum rounded upper 11.039 at m23. This closes s1 completely.

## Remaining branches
s2 E62/R30 and E63/R31, H2, a=s=2; dimension-free local W28 gives w≥28, rank X≤E−28−2=32,33. s3 E63/R15,H1,a=s=3; two-log w>39 gives rank X≤20. The companion lower-bound proof excludes the E=62 branch exactly; the E=63 branches remain unresolved.
[Exact structural checks](evidence/q32-k4-structural-certificate.js), [native receipt](evidence/q32-k4-structural-certificate.log); source SHA-256 `0ddade4ee4c21b8bb6c693a85aeed696f4c66b819b8413f05405809b8decf697`.

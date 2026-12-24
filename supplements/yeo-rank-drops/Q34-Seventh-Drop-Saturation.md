# Exact seventh-drop saturation at q34

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** For d=4, all n≥7 and q≥34, F₇=112. Suppose integer E<112,h≥7, q=34. This uses published [q34 fixed k≤6 plateau](Q34-Sixth-Drop-Saturation.md), [q35 ratio simulation](Precision-Resource-Interpolation.md), [rank-bounded q34 class](Q34-Rank-Bounded-Subclass.md) r1≤R, and exact forests for R63/H4/r1=64 (k6) and R47/H3/r1≤48 (k4) plus 49..52 (k6). The structural reductions and exact forests below were independently reviewed and replayed. No unrestricted q34 or full Lean claim.

## Residual tuples
s=true nullity, a=algebraic −4 multiplicity, H=h−s,R=E−16s. If h≤a Schur contradicts E<16h; s0 nonsingular Yeo contradiction. E≤111 gives s≤6. The q35 simulation excludes R≤512H/33 at q34. If h≥8, R≤111−16s≤512(8−s)/33≤512H, contradiction. Thus h7. For s≥5, same simulation excludes E≤111. Remaining:
- s1 E110/111 R94/95,H6;
- s2 E110/111 R78/79,H5;
- s3 E111,R63,H4;
- s4 E111,R47,H3.
Lower E excluded by integer ratio threshold. If all weak component h_i≤6, published k≤6 q34 plateau gives E≥16h, contradiction. Restrict to connected h7 component, reapply reduction to its energy.

s1: published [omitted-row tree bound](Precision-Interpolation.md) with N=2^36, H6 gives 108≤E−p+α(p−4), α=ln(5/4)/ln4<1/6. Any singular SCC forces p≥12 by [row envelope](One-Kernel-Trace-Obstruction.md), so RHS≤111−12+8/6<108 contradiction.

a>s for s2/3/4: two-log w=E−rank A>13a ⇒ integer r1=rank X≤E−13(s+1)−1−s. Max values 68/69 for s2,55 for s3,41 for s4, all strictly below R; published rank-bounded theorem excludes. Thus a=s, all −4 primary semisimple (g0).


## Local W41 at multiplicity three
Extend published W14/W27 two-log argument. Let a_B=s_B=3, W_B=E_B−rank B. Nontrivial full SCC B has no empty rows/columns; if corank positive, P_B=product positive squared singulars≥(z_B+1)^2≥4, and if invertible det divisible by 4³ gives greater P_B. Two-log estimate W_B>39. Suppose W_B=40. Use a0=1/(4ln2)+1/4, c0=a0−1/2, G(x)=x−1−a0 ln x−c0 ln|x−1| for x≠1, G(1)=0. Established nonnegative G and product of |x−1| over nonunit Gram roots integer≥1 give ΣG≤W_B−a0 ln P_B. Top three squared singulars each≥16 by semisimple geometric multiplicity3. The residual budget
  40−3G(16)−a0 ln4 < .14
is exact (outward fixed-point enclosure [0.131998086,0.131998402]), and G′(16)>.95 (enclosure [.954454638,.954454641]). Therefore top total excess δ<.15 and every residual nonunit x<1 because published G(x>1)>.22.

The deficits of all m residual nonunit roots sum 45+δ−40=5+δ. Each deficit<1 so m≥6. Since top x−1≤15.15 and all nonunit product ≥1, product of residual deficits ≥1/(15.15)^3. If m≥11, AMGM ≤(5.15/11)^11<1/(15.15)^3, exact integer comparison 515^11·1515^3 < 1100^11·100^3 (monotone decreasing in m≥11). Thus 6≤m≤10. AMGM top and residual gives
  P_B≤(16+δ/3)^3 [1−(5+δ)/m]^m≤4096(1/2)^10=4.
For fixed δ the residual term increases with m; at m10 product strictly decreases in δ≥0 (log derivative 1/(16+δ/3)−10/(5−δ)<0). Equality requires δ=0,m10, all residual x=1/2, impossible for a monic integer Gram polynomial. Hence W_B≥41. If −4 multiplicity3 is distributed over ≥2 SCCs, prior W15+W28 gives global w≥43. This local result is independent of E and q.


## Local W54 at multiplicity four
Previously audited W15/W28 (see [q33 fourth-drop saturation](Q33-Fourth-Drop-Saturation.md)) and the W41 local lemma above apply to multiplicity1,2,3 SCCs. For a_B=4 prove W_B≥54. Strict two-log gives W_B>52; suppose W_B53. As in W40 lemma, P_B≥4 (nonzero rows/cols give (z+1)^2 if deficient, else det divisible4^4). Top four squared singular values≥16, using semisimplicity. With a0,c0,G from two-log lemma, residual budget 53−4G(16)−a0 ln4 <.13 (exact outward base1e9 interval [.124855317,.124855728]). G′(16)>.95 and G(x>1)>.22 give top excess δ<.15 and all residual nonunit roots<1. Their deficits sum60+δ−53=7+δ, hence number m≥8. Integer product of |x−1| over nonunit Gram roots gives residual deficit product≥1/(15.15)^4. If m≥15, AMGM ≤(7.15/15)^15<1/(15.15)^4 (exact 715^15·1515^4<1500^15·100^4; monotone decreasing for m≥15). Thus m≤14. Then
  P_B≤(16+δ/4)^4[1−(7+δ)/m]^m≤16^4(1/2)^14=4,
using monotonic increase in m and strict decrease in δ≥0 at m14. Equality would force δ=0,m14 and every residual x=1/2, rational noninteger eigenvalue of monic integer Gram polynomial, impossible. Thus W_B≥54. If multiplicity4 split across SCCs, previous local sums at least56. Similarly s3 unique SCC if w41.

The W41 and W54 arguments use only top a_B singular-values bound from semisimple geometric eigenspace and integer product; don't use algebraic multiplicity alone without semisimplicity.

## Three exact high-orbit sieve applications
General formula: unique singular SCC B with multiplicity s, W_B=w equal global w, all other SCC W_i=0 (unit signed permutation or zero), and r_B=rank B−s. If any retained irreducible residual factor has constant divisible4, degree m≥1, top m+s squared singular product H≥16^(s+1) from s eigenvalues−4 and factor norm≥4. Tangent logs at [16 repeated s, a=16^(1/m) repeated m] give Σtop≥16s+m a + a ln(H/16^(s+1)) (top s each≥16). Remaining mean≤β−a ln(H/16^(s+1))/(r_B−m), β=(r_B−(15s−w)−m a)/(r_B−m)<1. If m=r_B or β≤0 contradiction; otherwise tangent log on remaining factors gives
  P_B≤16^(s+1) β^(r_B−m).
It increases with r_B at fixed m (β=1−D/(r_B−m),D=15s−w+m(a−1)>0).

In each following class, global P_A upper by top-s singular values≥16 and AMGM residual: P_A≤16^s(R/r1)^r1<256. (Fix top sum≥16s and optimize their product by AMGM; full bound decreases in top sum beyond16s since E/(s+r1)<16.) Exact integer comparisons for (s,r1,R)=(2,81,79),(3,67,63),(4,53,47) all pass; s2 E110 uses same deficit2 and smaller r1=80, so also valid. Since A≡C mod4 and h7, if z_A≤5 then at least two finite Smith factors divisible4 ⇒ maximal determinantal divisor divisible16 ⇒ P_A≥256 contradiction. Thus z_A≥6, p≤w−5; p_B≤p and z_B=W_B−p_B+1≥6 ⇒P_B≥49 by basis-counting.

- s2,w28 (r1≤81): local W28, unique B; high-orbit table at r_B81, deficit 15s−w=2 gives maximum rounded upward23.592<49. Hence no norm divisible4; V≤m_total ⇒q(h−a)=170≤2J+V≤2r1≤162 contradiction. Therefore w≥29; rank-bounded r1≤R already excluded, leaves only r1=79 for E110/R78 and r1=80 for E111/R79.
- s3,w41 (r1=67): local W41, unique B; high-orbit table r67 deficit4 max34.523<49. Thus V≤m_total ⇒136≤2r1=134 contradiction; w≥42,r1≤66. Reuse published R63,H4 rank-bounded and k6 r1=64 certificates, leave r1=65,66.
- s4,w54 (r1=53): local W54, unique B; table r53 deficit6 max34.827<49. Thus no high norm; V≤m_total ⇒102≤2r1−m_total=106−m_total, so m_total≤4 (additional optional checker resource). Reuse published R47,H3 rank-bounded and k4 ≤48 and k6 49..52 exact forests. Leave r1=53 only.

Exact table code executed hosted V8 PASS:
```javascript
let S=1000000n;
for(let [a,w,r,expected] of [[2,28,81,23592],[3,41,67,34523],[4,54,53,34827]]){
 let max=0n,def=15*a-w;
 for(let m=1;m<r;m++){
  let lo=S,hi=16n*S+1n,goal=16n*S**BigInt(m);
  while(hi-lo>1n){let x=(lo+hi)>>1n;if(x**BigInt(m)<=goal)lo=x;else hi=x}
  if(!(lo**BigInt(m)<=goal&&goal<(lo+1n)**BigInt(m)))throw Error("root bracket");
  let c=BigInt(r-def)*S-BigInt(m)*lo;if(c<=0n)continue;
  let den=(BigInt(r-m)*S)**BigInt(r-m),num=16n**BigInt(a+1)*c**BigInt(r-m);
  if(num>=49n*den)throw Error("high orbit");
  let k=(1000n*num+den-1n)/den;if(k>max)max=k;
 }
 if(max!==BigInt(expected))throw Error("table max");
}
for(let[a,r,R]of[[2,81,79],[3,67,63],[4,53,47]])
 if(16n**BigInt(a)*BigInt(R)**BigInt(r)>=256n*BigInt(r)**BigInt(r))throw Error("global Gram bound");
if(!(715n**15n*1515n**4n<1500n**15n*100n**4n))throw Error("W53 deficit product");
```

## Remaining exact forest
Adapt [previously audited q34 k6 source](evidence/q34-k6-discrete-certificate.js), identical predicates and q1=34,q2=32, cases [E,s,H]=[110,2,5],[111,2,5],[111,3,4],[111,4,3], respective rank bands {79},{80},{65,66},{53}. Same conservative b1>.8,b2>.5,eta<.2 prechecks, integer trace and r2 constraints. Exact run results follow.

## Hosted completion and final exact source
All four reduced exact forests passed with no added optional low-orbit predicates (not needed). Raw output:
```json
[
  {
    "E": 110,
    "s": 2,
    "R": 78,
    "H": 5,
    "rootCount": 5420,
    "count": 12140,
    "hist": [
      0,
      3029,
      810,
      1906,
      142,
      74,
      0,
      0,
      2819,
      0
    ],
    "left": 0,
    "steps": 3360,
    "cache": 200000,
    "pass": true
  },
  {
    "E": 111,
    "s": 2,
    "R": 79,
    "H": 5,
    "rootCount": 5613,
    "count": 15657,
    "hist": [
      0,
      3110,
      836,
      2349,
      142,
      78,
      0,
      0,
      4120,
      0
    ],
    "left": 0,
    "steps": 5022,
    "cache": 200000,
    "pass": true
  },
  {
    "E": 111,
    "s": 3,
    "R": 63,
    "H": 4,
    "rootCount": 7597,
    "count": 22829,
    "hist": [
      0,
      4067,
      1373,
      3615,
      172,
      125,
      0,
      0,
      5861,
      0
    ],
    "left": 0,
    "steps": 7616,
    "cache": 200000,
    "pass": true
  },
  {
    "E": 111,
    "s": 4,
    "R": 47,
    "H": 3,
    "rootCount": 2530,
    "count": 9118,
    "hist": [
      0,
      877,
      777,
      1840,
      57,
      43,
      0,
      0,
      2211,
      19
    ],
    "left": 0,
    "steps": 3294,
    "cache": 200000,
    "pass": true
  }
]
```
Each root count +2 splits equals visits and terminal hist sum=root count+splits, no failures or pending. Final source [exact final source](evidence/q34-k7-discrete-certificate.js) contains identical mathematical checker predicates and root domains as executed, plus unified W40/W53 budgets/deficit checks, exact high-orbit tables and global Gram checks and assertions of complete counts. Native independent replay matched every visit count, terminal histogram and split count; independent mathematical and source audit passed. Thus all E<112 impossible, diagonal deletion gives F7=112 for all n≥7,q≥34; this remains fixed k7, not unrestricted q34. No Lean claim.
[Native exact receipt](evidence/q34-k7-discrete-certificate.log); source SHA-256 `c5350749f3a202c8548508c41a1956d44183b147a01257e92d0258b1a5beb71d`. The same mathematical checker is run from every original root in each of four forests. Reproduce with `node evidence/q34-k7-discrete-certificate.js` in this supplement.

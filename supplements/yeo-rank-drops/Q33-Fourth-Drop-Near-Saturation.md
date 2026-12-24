# Fourth-drop q33: the cost is either 63 or 64

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Historical intermediate theorem.** For d=4, q=33, and every n≥4, the minimum energy F₄ is either 63 or 64. The case E≤62 is excluded by the reduction and complete exact certificate below; diagonal deletion attains 64. The E=63 cases are unresolved. This is an independently reviewed written/computer-assisted bound, not a new Lean theorem.

## Reduction

Suppose E<64,h≥4. Integer E≤63. If h≤a (algebraic multiplicity of −4), Schur gives E≥16h, contradiction. Otherwise H=h−s>0, R=E−16s>0 with s=dim ker(4I+A). By the published q35 resource simulation, R≤16H(31/33) contradicts a high-order rank drop. For h≥5, R≤63−16s≤(496/33)(5−s)≤(496/33)H (s≤3). For h=4,s=3, R≤15<496/33. For s=2, all E≤62 give R≤30<2·496/33. For s=1, all E≤61 give R≤45<3·496/33. s=0 is ruled out by Yeo's nonsingular theorem at t=ceil(33/2)=17>d²=16. Thus exactly the three residual tuples (E,s,R,H)=(62,1,46,3),(63,1,47,3),(63,2,31,2) remain.

The two-log Gram rank estimate gives w=E−rank A>13a for a>0, hence r1=rank X=rank A−s≤E−13a−1−s in orthogonal kernel splitting. If a≥s+1, replace a by s+1 in this bound. Then the baseline unfiltered tangent Env_j(z)=.1+(ln5−.1+((j+1)/2)ln z)/z at z≥R/(E−13(s+1)−1−s) gives strictly less than req1=33H ln2/R for all three cases; derivative negative beyond that endpoint. The source verifies each strictly with outward rational intervals. Hence a=s exactly, so g=0. Then r1≤E−14s−1. Also b1=r1/R>.75,b2=r2/R>.45 by same baseline tangent at z=4/3 and 20/9 respectively. η<.25 from the maximum of the j2 tangent with 1−η≤3/4, namely .1+1.5 exp((2/3)(ln(15/4)−.1)−1). Every domain precheck exact. Trace X is integer m and m²≤R r2, since X restricted to im X² has same trace and squared Frobenius energy ≤R. Enumerate integer r1,r2,m within these bounds and η∈[0,.25], using outward intervals.

## Discrete common-primary charge stronger than q35 relaxation

For J=rank N on nilpotent generalized zero-primary part, J2=J−(r1−r2) because each nonzero primary is invertible and r_j=J_j+number of nonzero eigenvalues (here a=s implies no residual −4). J is integer, r1−r2≤J≤r1. Put M=r1−J, m0=M/R. All nonzero residual roots (even or odd constant factors) have total count M. In each box r1,r2 are fixed integers. For j=1,2 let q_j=33,31 and J_j=J,J2. From published higher-power norm-aware group lemma, same residual polynomial f (product even-constant factors), V=ν₂ f(−4), A2=ν₂ f(0), satisfy simultaneously
q_j H≤2J_j+V, q_jH≤2J_j+(q_j/2)A2.
Therefore use integer lower bounds
V0=max(0,33H−2J,31H−2J2),
a0=max(0,ceil(2H−4J/33),ceil(2H−4J2/31)).
These are common lower bounds, not separate independently chosen actual values. The established scalar inequality with α=1.38, β=1.439 yields c0 X_e≥V+2α A2, c0=2077/1000>β/ln2. For exceptional orbit polynomial z²−2z+2 (degree2, X_e=4,V=1,A2=1), extra slack c0(4−2p/r)>1+2α (p=.012,r=.665) is strict and checked. Thus by summing factorwise even after x'=x−(p/r)z0 adjustment, where z0=exceptional root count/R, x'≥0 and c0 R x'≥V0+2α a0. This exact discrete lower x bound is stronger than continuous group interpolation.

Let A0=1−η, τ=tr X/R, v=nilpotent Frobenius energy/R, x=X_e/R, y=X_o/R. Energy gives x+y+v≤A0. Odd/even orbit AMGM count gives y≥m_o/R, and total logarithmic norm inequality gives x+y≥m0+2A2 ln2/R. Thus v≤A0−m0−2a0 ln2/R. Existing trace resource τ≤x/2+y gives v≤A0−τ−x'/2. The strengthened trace inequality effective r=.665, originally with exceptional p allowance, reads T_e/R≤x−r m_e/R−A2 ln2/R+p z0. Using T_o/R≤y, m_e/R=m0−m_o/R≥m0−y, and y≤A0−v−x yields
r x'+(1+r)v≤(1+r)A0−r m0−a0 ln2/R−τ.
Also v≤A0−x'.

Published joint scalar α'=4.909,β'=7.75, λ=ν=5 gives after summing even factors β' x≥ln2(V+2α'A2)/R+5(T_e/R)+5(m_e/R). Since T_e/R≥τ−y and m_e/R≥m0−y, substitute y≤A0−v−x:
(β'−10)x≥ln2(V+2α'A2)/R+5τ+5m0−10A0+10v.
β'−10=−9/4<0; replacing x by x'≤x weakens safely. Replace V,A2 by V0,a0, use x' lower. This supplies a fifth upper bound on v.

For each integer J candidate, set xL=(V0+2α a0)/(c0 R) and compute v upper as minimum of the five bounds with x' replaced by xL (all upper bounds decreasing with x'). Every affine entropy line J/R≤a v+b from the exact q35 joint quotient-chain entropy holds independently. Intersect the v interval [0,vU] with these linear constraints, using upper line coefficients/offset and lower J/R, exact integer denominator comparisons. If every J yields empty interval, prune. This removes the need for a lower envelope and FM: the discrete J makes remaining LP one-dimensional. A preliminary smaller line set and stronger full set are both checked. The other unfiltered/filtered and joint top-energy volume predicates are unchanged from q35.

Source [exact source](evidence/q33-k4-discrete-certificate.js). It uses exact BigInt rational enclosures as q35/q34 restricted certificate. Limit ≤150,000 nodes/case; any fail or remaining box means not proved. Do not claim beyond verified complete cases.

## Exact replay and remaining cases

The E=62, s=1, R=46, H=3 forest completes in native Node and independently hosted V8 with identical 20,593 roots, 42,019 visits, 10,713 splits, 31,306 terminals, histogram `[21,13753,3350,5183,248,150,0,0,8601,0]`, zero unresolved. The two E=63 runs return unresolved boxes, not counterexamples or proof of feasibility. For example, the initial unresolved r1=r2 boxes are invalid for positive nil rank; the stricter r1−r2≥1 condition still leaves additional unresolved cases. The verified E=62 exclusion does not depend on that extra restriction. The executable prints per-case PASS only if exact forest closure succeeds; a normal process exit is not a claim that all three cases are proved. Native [receipt](evidence/q33-k4-discrete-certificate.log) and [source](evidence/q33-k4-discrete-certificate.js), source SHA-256 `1258beac9d7003acf729176804210b41193e950e8dc9fa86043ddec666b685b5`. The verified result improves the all-dimension lower bound to 63, one unit below the available upper bound. The q33 all-k case remains open.

**Update:** [complete q33 proof](Q33-Fourth-Drop-Saturation.md) now excludes both remaining energy-63 cases and establishes F₄=64. The earlier incomplete boxes below remain preserved as proof history.

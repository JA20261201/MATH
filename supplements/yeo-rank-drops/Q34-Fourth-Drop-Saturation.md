# Exact fourth-drop saturation at q34

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** In Yeo's quarter-grid model, for every integer dimension n≥4 and q≥34, F₄=64. This is an independently reviewed written and exact computer-assisted proof, not an unrestricted all-k q34 theorem or a new Lean proof. Reduction from the already published q35 resources is proved separately in [resource simulation](Precision-Resource-Interpolation.md). Suppose E<64,h≥4. Integer energy E≤63. If h≥5, E≤62, or s≥2, ratio R≤(32/33)16H implies all q35 normalized resources true and contradiction by its exact checker. If s=0, use Yeo's existing nonsingular path-rigidity theorem (see [original model and references](Rank-Drops-Beyond-Two.md)): for b=2, t=17, q=34, the hypotheses b>0 and bt<b+q hold, so cost is at least 4t=68, a contradiction. Therefore only E=63,h=4,s=1,R=47,H=3. Gram two-log estimate E−rank A>13a (a algebraic multiplicity −4) gives rank A≤49, hence r1≤48. If a≥2, rank A≤36, r1≤35. Yet actual transfer req1=102 ln2/47 and coarse rank cutoff at b1=4/5 excludes b1≤4/5; contradiction since 35/47<4/5. Thus a=s=1 and g=(a−s)/R=0 exactly. This uses earlier audited Gram lemma in [Nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md).

Power transfer q1=34,q2=32 gives req1=102 ln2/47, req2=96 ln2/47 (exact lower in code via ln2>.6931). Coarse domain prechecks as q35 still valid at these req: b1>4/5,b2>1/2, η<.2, |τ|≤sqrt(A0 b2). Since r1,r2, tr X integers and R=47, enumerate r1=38..48,r2=24..r1, m=tr X integer with -47≤m≤47 and m²≤47r2, using b1=r1/47,b2=r2/47,τ=m/47 as outward rational intervals. m bound follows r2≤48 and √(47·48)<48. This finite root forest covers every actual discrete parameter with η∈[0,.2]. Code subdivisions preserve every root; only η has macroscopic continuous width.

Use strongest published q35 checker predicates (unfiltered/filtered, top energy, joint nil entropy incl quotient chain, exact lower envelope and FM), but arithmetic inputs q_j and H/R exact. For higher-power group L_j=q_j(H−gR), actual H/R=3/47:
Characteristic row (q_j/2)g+C_j x'+z_j≥T_j where T_j=3q_j/94, C1=.897,C2=.891 retained conservative q35 spectral uppers (Γ_j larger at q34 so safe; prior exceptional slack improves). z_j=j0−(b1−b_j), hence j1 T=51/47, g coefficient17, j2 T=48/47, g coefficient16. Norm rank α₂/R≥2(3/47−g)−4z_j/q_j gives
A00 g+v≤A0−b1−12ln2/47+χ_j j0−(χ_j−1)(b1−b_j),
χ_j=1+8ln2/q_j.
Fourth trace row with existing adjusted x′ r=.665:
H4 g+r x'+(1+r)v≤(1+r)A0−r b1−6ln2/47−τ+K4_j j0−(K4_j−r)(b1−b_j),
K4_j=r+4ln2/q_j.
Old direct dual cheap prune can use weaker generic q34 H/R≥1/16, T=17/16, C=.897; still valid. FM enforces g=0 with both g≥0 and g≤0. All other exact entropy code unchanged (joint chain audit in q35). No new q34 joint spectral resource needed initially, so proof simpler.

Source [exact checker](evidence/q34-k4-restricted-certificate.js). Exact V8 run uses only async instrumentation for programmatic checkpoint/result saves. Final forest assertion requires no pending/fail, count=2*steps+rootCount and terminal hist sum=steps+rootCount. No manual transcription. Independent structural and exact-source audits passed. This rules out remaining E63,h4,s1 and thus F4≥64 at d4,q34 (diagonal witness equality for n≥4). This does not imply unrestricted k≥5 q34 or ideal q32 and lower.


## Exact replay

Native Node and independent V8 whole-forest runs agree: 17,420 roots, 30,682 visits, 6,631 splits, 24,051 terminal boxes, histogram `[0,10642,1814,4306,0,0,2996,0,4293,0]`, zero unresolved. The counts satisfy the forest identities. [Native final receipt](evidence/q34-k4-restricted-certificate.log). Source SHA-256 `640b64ec0d1e367d24d0bb6edef9cec0a953e99eb6bd56db289c222d2fcdfed0`. Run `node evidence/q34-k4-restricted-certificate.js` from this supplement. Diagonal deletion attains 64, and increasing precision restricts admissibility. The general q34 case remains open.

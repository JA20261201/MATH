# Fixed fourth-drop q32: the cost is either 63 or 64

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Historical result:** This document records the former fixed-k gap. The [Round 78 triple-null theorem](Triple-Null-Full-Length.md) now excludes E=63 and gives unrestricted F4=64 for every n≥4 and q≥32. The original proof below was not itself an exact F4=64 proof. Independent mathematical and source audit passed, and native exact replay matched the hosted counts. The upper diagonal-deletion witness gives F4≤64.

Combine Sections 1–3 in [structural reduction](Q32-Fourth-Drop-Structural-Reduction.md) (exact integral tuple reduction, excluded a>s, all s1 excluded) with the following E62,s2 argument. At E≤62, s3 excluded by q35 ratio simulation; s0 impossible nonsingular. Thus only E62,s2,a=s=2,H2,R30 remains. Work weak connected as usual: if every block h_i≤3, existing exact d4 k≤3 q32 lower contradicts E<64. Otherwise restrict to one h=4 block, not increasing E; lower E already excluded by preceding reductions, so E62. −4 semisimple, local W15/W28 Gram lemma gives w=E−rank A≥28 (if multiplicity split into two SCCs, w≥30). Rank X=r=E−w−2≤32.

## W28 branch
Suppose w=28, hence r=32, unique singular SCC B with −4 multiplicity2 and W_B=28, all other SCCs W_i=0. Nontrivial W_i=0 blocks have no empty rows/cols, energy=rank=dimension, hence exactly one signed unit in each row and column (signed permutation). Singleton zero/unit similarly has no even-constant residual orbit.

Global z_A=dim A−rank A≥3: A≡C mod4 and h=4 forces ≥4 Smith factors of A zero mod4. If z_A≤2, ≥2 finite factors divisible4 ⇒ maximal determinantal divisor divisible16, squared Gram product P_A≥256. Top two squared singulars ≥16, E=rank A+28=r+30. If their product t²≥256 then sum≥2t; remaining r positive squared singulars sum≤r+30−2t, so
  P_A≤t²[(r+30−2t)/r]^r≤256[(r−2)/r]^r<256,
since the middle expression decreases for t≥16 in positive domain (log derivative 2/t−2r/(r+30−2t)<0). Contradiction. Hence p=E−dim A+1=w−z_A+1≤26, p_B≤p by contracting SCCs in weak tree, so z_B=W_B−p_B+1≥3 and P_B≥(z_B+1)^2≥16.

A residual irreducible monic factor of B with norm divisible4 would give top m+2 squared-singular product≥4096 by exterior spectral radius; same published W28 high-orbit Gram sieve (q33 fourth-drop proof) gives
  P_B≤4096[(r_B−2−m16^(1/m))/(r_B−m)]^(r_B−m),
where r_B=rank B−2≤32≤33, positive denominator/numerator; impossible if m=r_B. Monotonic in r_B; exact upper table at 33 <16 for every degree m1..32. Included as source precheck in [exact E62 source](evidence/q32-k4-E62-certificate.js). Thus no such factor. All even-constant irreducible factors have v₂f(−4)=1 by congruence mod4; odd factors contribute0. So V≤m, where m=r−J total nonzero residual count. Characteristic group budget q(h−a)=64≤2J+V≤J+r≤2r=64 forces J=r32, m=0, hence tr X=0. Exact fU(1,b1=32/30,eta,τ=0) precheck below req1=64·.6931/30 over 1200 closed eta boxes of width1/4000 covering [0,.3]; all PASS in hosted V8. Eta<.3 justified by adapted compact domain cutoff in source.

## w≥29 branch
Now r1≤31, R30,H2,a=s=2. Use the previously audited q33 discrete common-primary group/entropy certificate, replacing q_j by 32,30. Integer lower V0=max(0,32H−2J,30H−2J2), a0=max(0,ceil((64H−4J)/32),ceil((60H−4J2)/30)), shared by both powers; all previous scalar, trace, norm, joint entropy and LP predicates unchanged. Conservative compact domain b1>7/10, b2>9/20, eta<3/10, trace integer m with m²≤R r2. Exact source prechecks verify lower rank endpoints z=10/7,20/9 and eta tangent at eta=.3. Enumerate all integer r1,r2,m within these, closed eta interval; finite rank bound r1≤31. As in prior checker, plateau true zero semisimple if r1=r2, forcing J=0; nilpotent rank loss J≥r1−r2. Exact source contains 6659 root boxes; all coverage by DFS bisection with rational outward bounds. Hosted V8 original adapted run result:
{"E":62,"s":2,"R":30,"H":2,"rootCount":6659,"count":16517,"hist":[61,4016,1228,2260,42,42,0,0,3939,0],"left":0,"steps":4929,"cache":123889,"pass":true}
Count=6659+2·4929, terminal hist sum=6659+4929. Final standalone exact source [exact E62 source](evidence/q32-k4-E62-certificate.js) isolates this case and additionally asserts W28 root and tau0 prechecks and exact output identities. Native exact replay matches all forest counts and terminal histogram (cache size may differ when auxiliary prechecks are included). No source tuning on unresolved E63 is part of this proof.

Therefore all E≤62 excluded, hence integer F4≥63. For n≥4 diagonal deletion gives F4≤64. Remaining E63 cases s2/s3 not closed; generic finite checker tiny-failed, not an actual matrix witness. No claim exact q32 plateau or unrestricted q32. No repo edits by this agent.
Native [receipt](evidence/q32-k4-E62-certificate.log); source SHA-256 `7dbfc02c7e1d47f3de2a6baa88b4b96315b87ff6913fc980254602e7957c3015`. The [structural exact arithmetic](evidence/q32-k4-structural-certificate.js) also passed independent native and V8 checks. No additional Lean count.

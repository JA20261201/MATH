# d16 q≥1050 unrestricted saturation: exact higher-power certificate

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

For d=16,b=4,j=4,q=1050, q'=1038, req=q' ln2/256, suppose E<256h in the same integer correction model as [the q203 proof](D8-Q203-Higher-Power.md). If h≤a then Schur already proves the bound; otherwise the positive transfer from AᵀA⁴ and AᵀA⁴(A−I) gives normalized lower req for both targets, R>0 and A0>0. Use the higher-power norm-aware group, rank-j resources and entropy proof in [Higher-Power-Norm-Entropy.md](Higher-Power-Norm-Entropy.md). Strong trace r=.635 as in [the exact strong trace inequality](Cyclotomic-Trace-Strong.md). Here the previously proved elementary spectral bound alpha=ln16, beta=ln(273)/2 suffices; C=.991 ≥ beta/[ln2*4(1+8alpha/q')] verified exactly. Other resources T=q'/1024, H3=255−8ln2, chi=1+32ln2/q', H4=272+255r−4ln2, K4=r+16ln2/q'. Trace rows 256g+x+v≤A0 and 272g+x/2+v≤A0−tau.

The quotient-by-ker(X−I) no-upcrossing lemma gives the filtered actual-rank test because req>49/32=(j+3)^2/(8j). Independent structural audit passed that generic lemma previously. Filtered old tangent additionally retained but no need to assume equality of ranks. Unfiltered bottom nuclear bound as previous general stack with d=16, choosing a positive scalar L (the stack inequality permits any positive choice). Binary variational tangent family exactly as q202: μ∈{1/4,1/2,1,2,4}, u0∈{0,1/20,2/20,4/20,8/20,14/20}. LP activity interval and exact polygon maximum proof same as q203/q202.

Compact domain: baseline (ln(16+sqrt z)+(5/2)ln z+2ln(1−eta))/z, tangent ln(16+sqrt z)≤ln17+(z−1)/34. Exact endpoint and derivative checks at z=2/5 and z=2 show b_j∈[1/2,5/2]. Analytic max for eta≥1/5, 1/34+(5/2)exp((ln17−1/34+2ln(4/5))*2/5−1), below req. Trace |tau|≤sqrt(A0 b_j)<2. These are the exact source checks. No floating result used in proof.

V8 exact output:
{"count":89051,"hist":[0,28574,153,15799],"left":0}
44,526 certified terminal boxes; no unresolved. Hence E≥256h; the exact minimum cost for every n≥k is 256k by diagonal deletion, with larger q following by modulus monotonicity. Prior unrestricted threshold q1055, new q1050 exact; no q1049 claim.

[Standalone exact checker](evidence/d16-q1050-higher-power-certificate.js) · [Native replay](evidence/d16-q1050-higher-power-certificate.log). Independently audited computer-assisted written proof, not end-to-end Lean.

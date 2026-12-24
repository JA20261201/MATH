# Optimized normalized spectral coefficient for q=35

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

The following exact scalar inequality holds for all complex z avoiding the displayed polynomial zeros:

ln|4+z| + (69/50) ln|z|² + (803/10000) ln|Φ1(z)|² + (129/10000) ln|Φ4(z)|² + (466/10000) ln|Φ6(z)|² + (171/10000) ln|Φ10(z)|² + (69/10000) ln|Φ14(z)|² ≤ (1439/1000)|z|².

Use the same resultant argument and scalar interval proof as the earlier independently audited [richer cyclotomic certificate](Rich-Cyclotomic-Spectral-Charge.md): coefficients are positive; every Φn has odd constant; even-constant irreducible retained factors cannot coincide, so their resultants are nonzero integers. For α=69/50, β=1439/1000, Γ=2+8α/35, the exact inequality β < (897/1000) Γ ln2 is checked below. Thus C=.897 is a valid improved normalized spectral coefficient in the q35 LP dual. This alone is not a q35 theorem.

Candidate selection was numerical (finite point LP), while the proof is exact BigInt outward interval verification of the entire domain and elementary tails. Independent V8 replay and native checker, 9565 nodes, 4783 certified terminals, 4782 splits, no unresolved boxes. The [standalone checker](evidence/q35-normalized-auxiliary.js) is the previously audited q33 checker with only BETA/POLYS/COEFF and normalized threshold assertion changed; Φ8 with zero weight is removed entirely. Node-compatible output.

[Exact native replay](evidence/q35-normalized-auxiliary.log). This is a spectral inequality certificate only, not a q35 matrix proof.

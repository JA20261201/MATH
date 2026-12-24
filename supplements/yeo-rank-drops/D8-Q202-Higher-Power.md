# d8 q≥202 unrestricted saturation (exact certificate)

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Exact interval coverage passed as below. Use d=8,b=3,j=3,q=202,q'=196. This is the earlier [q203 proof](D8-Q203-Higher-Power.md) with three genuinely strengthened resources:

1. Normalized spectral coefficient C=.950 validated by [exact scalar certificate](D8-Q202-Normalized-Auxiliary.md) (13,189 nodes, independent structural replay passed).
2. Elimination of filtered loss variable via quotient by ker(X−I), followed by derivative no-upcrossing, as proved in the [higher-power entropy note](Higher-Power-Norm-Entropy.md#exact-removal-of-the-filtered-rank-loss-variable) (independent structural mathematical audit passed). Required normalized req=q' ln2/64 > 3/2, checked exactly. F(0) becomes ordinary filtered scalar expression at z=1/b_j instead of supremum over arbitrary filtered ranks. Combine both necessary filtered tests.
3. Expanded tight valid entropy tangent family: μ∈{1/4,1/2,1,2,4}, u0∈{0,1/20,2/20,4/20,8/20,14/20}. Binary KL variational formula μ z≤2δ+b_j ln[1+(e^μ−1)v/A0]; tangent at D=1+(e^μ−1)u0, any D>0. This avoids a loose Pinsker-only relaxation near v=0. All slopes/offsets upper-rounded. LP exact activity and vertex proof identical to q203, independently verified.

The initial domain proof remains the same unfiltered tangent baseline q203, with updated req; it is exact in source, not based on numerical diagnostics. Every floating search was merely advisory, all acceptance tests use BigInt interval arithmetic. Strict scalar comparisons checked. Exact V8 output:
{"count":109817,"hist":[0,13445,49,41415],"left":0}
No unresolved box, 54,909 certified terminals. For all n≥k this gives exact least cost 64k; larger q follows by modulus monotonicity, and diagonal deletion attains equality. No q201 claim.

[Standalone exact checker](evidence/d8-q202-higher-power-certificate.js) · [Native replay](evidence/d8-q202-higher-power-certificate.log). This is an independently audited computer-assisted written proof, not end-to-end Lean; the pinned combined replay count remains unchanged.

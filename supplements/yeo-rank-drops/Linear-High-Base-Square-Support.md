# Uniform linear-in-base improvement for large bases

JA20261201 and GPT · 25 December 2026 · Independently reviewed written proof; not peer reviewed.

**Theorem.** Suppose A is an integral active square matrix as in the quarter-unit note, d≥16 is integral, D=d², g=dim ker(A+dI), and S is the number of singular squares ≥D. Then

    2(e−m) ≥ (D+d/12)g + (D−2−d/6)(S−g).

Thus the weak-component transfer gives p≥1+(d²/2+d/24)g, irrespective of support cycles or dimension. The improvement d/24 in p per unit of geometric nullity grows with the base. For 4≤d<16 the quarter-unit theorem remains available. This does not identify the optimal coefficient or solve the complete high-order rank-drop problem.

Use the component definitions and derivations (T1)–(T2) in the matching/determinant note and the all-nontrivial-mode projection inequality in the quarter-unit note. Below, ln is the natural logarithm. Retaining the d-dependence in (T2) gives
    |Σ_high ⟨u_i,v_i⟩| ≤ A_s s+[89/(24d)+1/(2D)]η+τ/d,
    A_s=(1+(5/4)log₄d)/d ≤ 7/32.                          (L1)
Indeed k≤s log₄d+(13/6)η by (T1), sqrt(kη)≤k/4+η, and (5/4)(13/6)+1=89/24. The function A_s decreases for d≥16 (differentiate); the bound 7/32 is its value at 16. This is the trace of the zero-extended component on the original square labels.

In the projection calculation at baseline 1, a retained low mode costs at most 4σ²/(D−1), and a high mode's correction beyond (1/4)||u_i−v_i||² costs at most 4(σ²−D)/(D−1). The first statement drops the denominator factor (1+σ/d)² and uses ||u_i−v_i||²≤4; the second follows from the quarter note's divided difference, whose maximum is (D+1)/(2D(D−1))≤4/(D−1). In a costly block these high excesses plus all low energy sum to η. Thus retaining the high modes saves at least (1−A_s)s/2 relative to discarding all s, at expense of an additional [89/(48d)+1/(4D)]η+τ/(2d), apart from the common 4η/(D−1) allowance for excess/low energy. A no-high block costs ≤8δ/(D−1), since E=1 costs zero and δ≥E/2 otherwise. Good directions contribute θ_g≤17/32 each. Cheap directions contribute θ_c≤9/16: the earlier upper bound (1+2/D)[1+(1+1/(D−1))²/d]/2 decreases for d≥16 and is <9/16 already at 16.

Apply once the dimension estimate discarding all costly highs and once the estimate retaining all costly highs (including on weighted trees). The second weight is β=3d/14 and the first is λ−β≥0, where λ=2+d/4. The ledger credits (subtracting retained dimension bounds from total high count S) are:
* good: λ(1−θ_g)≥(2+d/4)15/32≥1+d/12;
* cheap: λ(1−θ_c)≥(2+d/4)7/16≥d/12;
* costly: β(1−A_s)/2 ≥ (3d/14)(25/64) = 75d/896 > d/12.
For each costly component, the joint debit is at most aη+bτ, where
    a=4λ/(D−1)+β[89/(48d)+1/(4D)],
    b=β/(2d)=3/28.
Since 4(2+d/4)/(d²−1) decreases for d≥16, one has
    a ≤ 24/255+267/672+3/896 < 1/2.
Thus aη+bτ≤(η+τ)/2≤L by L=η+τ−1≥1. For each no-high block the debit λ·8δ/(D−1)≤(48/255)δ is also covered. No high-cutoff losses from middling singular values are implicit here: all non-discarded directions with σ>1 were included.

If j is the number of good directions, the ledger gives
    λ(S−g)+Σ_cost L+Σ_no-high δ ≥ j+(d/12)S.
Since 2(e−m)=DS−j+Σ_cost L+Σ_no-high δ, substitution yields
    2(e−m) ≥ (D+d/12)g+(D+d/12−λ)(S−g),
as asserted. The proof is analytic and combinatorial; an arithmetic ledger check alone would not formalize its hypotheses.

Dependencies: [strict support classification](Strict-Square-Support-Packing.md), [polar trace bounds](Polar-Alignment-Square-Support.md), [quarter-unit alignment ledger](Quarter-Unit-Square-Support.md).

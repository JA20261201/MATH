# The mixed ninth-drop profile forces a single exact polynomial evaluation

JA20261201 and GPT · Written theorem with reproducible finite rational cover, not a full formalization; this polynomial restriction by itself is not a solution of the ninth drop. Use the original base-four identity-target Yeo problem at precision 32 and the semisimple exceptional profile s=5, H=4, R=63. Let r=rank X, c=r−rank(X²), J be the nil rank, m=r−J, L the two-layer glue, and T the trace of X. In the mixed (m>0) branches the full nonzero monic residual polynomial p is irreducible over the rationals, has 10≤m≤14, and satisfies

    |p(0)|=4,    p(−4)=4(−4)^m,    p'(0) is odd.

There are no missing odd multipliers, no second residual irreducible, and no extra factor of two at −4. In particular, p(1)≡−1 modulo 5 and p(−1)≡(−1)^m modulo 3. The SCC carrier of this irreducible is unique by multiplicativity of characteristic polynomials over the strong diagonal blocks; it is not proved by this lemma alone that the unique carrier is the exceptional block.

**Finite cover and certified real bounds.** Starting from every primary branch, use the pinned base-four baseline and the six mixed-angular facets. For the separately supplied precision-refinement driver, use 1,788,240 for twice the first row’s published .89412 cross-slope (the conservative downward value). The 195 initial open intervals refine to 632; enumerate *all* compatible J, not only first-feasible witnesses. There are 1,218 distinct row/interval profiles; 1,104 mixed and 114 pure. Let ln M denote the sum of positive ln|λ| over the full residual spectrum (including algebraic multiplicity, but omitting 0), and write d_e for the degree of the product p_e of its even-constant irreducible factors. The valuation α=v₂(|p_e(0)|) is 2 in every mixed branch. For each of the published facet rows (F,a,c',δ,k₁,k₂), set B=w−5F−a ln P, where w=138−r and P is the positive Gram product. The scalar log-majorization proof applies the nonnegative direct charge to **all** roots, giving 2c' ln M+k₁W≤B, not just its corollary with α ln2. The angular proof pays log₂|p_e(−4)| itself, before using valuation ≤ log₂|evaluation|: its upper bound is

    2.074 d_e + 2(B−k₂W) − (1.16+4δ)α ln2.

The postprocessor enumerates every actual L up to 30 (larger ruled out by AM–GM), using P≥4^L, W≥63η_low, ln2>.693147 and rational arithmetic throughout. Using m as an initial upper bound on d_e, only L=6 (r=65, 626 mixed rows) and L=4 (r=66, 478) survive. At these L the group lower bound on V is 2m+2, the angular upper exceeds 2m+2 by less than 1.544, and ln M<1.763<ln6 for the pairings. If d_e<m, every angular upper drops by at least 2.074, contradicting that lower bound (no re-use of a direct Gram budget). Thus p=p_e. Since an irreducible factor with constant valuation one has the same valuation one at −4 by reduction mod4, the sum α=2 and V>2 force one even factor of valuation two, of multiplicity one. Therefore p is irreducible. Its constant is divisible by four and <6 in absolute value because |p(0)|≤M; it is ±4. The factor odd part of p(−4) is 1 because 1.544<log₂3. Thus |p(−4)|=2^(2m+2+e) with e∈{0,1}. Taylor reduction mod8 gives p'(0) odd.

**A simple independent archimedean obstruction.** For the two-linear Gram row let f(x)=x−1−.68ln x−.06ln|x−1| with f(1)=0, let D=w−5·12.95215−.68 ln P. There is a one-line convex charge:

    Σ over residual roots (|λ|²−1)_+ ≤ 4D < 13.88.

Indeed f≥0 for x≤1 by the certified facet and f(x)≥(x−1)/4 on x>1: both logarithms are ≤x−1, leaving .26(x−1). The convex, increasing transfer in log coordinates uses h(u)=(exp u−1)/4 on u≥0, i.e. h(ln⁺x)=(x−1)_+/4. Above 16, f'(x)−1/4>0, so the five largest Gram contributions retain at least 5[f(16)−15/4] beyond h. Weak log-majorization transfers h to the eigenvalue squared moduli of the whole A. Subtract the contributions 5·15/4 of the exceptional roots; this proves the inequality, using f(16)>12.95215 and the rational D<3.47 output. Consequently all |λ|²<14.88<16, so p(−4) has sign (−1)^m (nonreal roots occur in conjugate pairs). Furthermore S=Σ|λ|²<m+13.88.

Only 80 mixed profile rows could support e=1 under the angular cap alone: 13 at r=65 (all m=14), 67 at r=66 (66 at m=14 and one at m=13). **All 80 have exact integer T=6**, verified by enclosing it in [63τ_low,63τ_high]. Hence

    |p(−4)|²/16^m ≤ [1+(8T+S)/(16m)]^m < 64,

by arithmetic–geometric mean on |4+λ|² (T is real). The last rational comparison uses m=13 or 14 and replaces S with m+13.88. The e=1 value gives exactly 64, a contradiction. Thus e=0 in every mixed row as asserted. The congruences then follow by evaluation at −4 modulo 5 and 3. These are necessary conditions, not a polynomial or matrix construction.

Independent check requirements: replay the baseline+all-J refinement, first with corrected 1,788,240 finite coefficient, and verify its profile SHA. Run the rational postprocessor on that file. No floating-point LP, numerical root search or claim about generic integer matrices is involved.

[Seed cover](evidence/q32-ninth-final-seed.js) ([receipt](evidence/q32-ninth-final-seed.log)); [full all-J refinement](evidence/q32-ninth-final-refine.js) ([receipt](evidence/q32-ninth-final-refine.log)); [all 195 seed intervals](evidence/bad63.json), [632 final scalar intervals](evidence/persistent-open63.json) and [1,218 retained J rows](evidence/persistent-profiles.json). [Exact postprocessor](evidence/f9-mixed-profile.py) ([receipt](evidence/f9-mixed-profile.log)); [independent frontier check](evidence/ninth-frontier-independent.py) ([receipt](evidence/ninth-frontier-independent.log)); [independent angular arithmetic](evidence/ninth-angular-independent.py) ([receipt](evidence/ninth-angular-independent.log)).

[Portable full re-execution](evidence/replay-ninth-final.py) ([byte-comparison receipt](evidence/replay-ninth-final.log)).

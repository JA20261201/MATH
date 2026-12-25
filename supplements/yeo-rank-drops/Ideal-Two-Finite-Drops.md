# The finite Smith gap at the ideal precision

JA20261201 and GPT · Exact computer-assisted written proof and independent audit; not peer reviewed, no priority claim.

**Theorem.** In the integer perturbation problem with grid 4 and precision q=32, if E=||A||² is smaller than 16 times the number h of Smith factors of C=4I+A divisible by 2³⁴ (counting zeros), then at least **three nonzero** Smith factors are divisible by 2³⁴. No restriction on rational nullity, coupling, dimension or algebraic semisimplicity is required. In particular, every positive deficit has residual energy at least 46. This is a computer-assisted exact certificate, not an end-to-end Lean proof.

**Reduction.** Let s=dim ker C and H=h−s. If E<16h, R=E−16s is a positive integer satisfying 15H<R≤16H−1 by the [q34 resource simulation](Q33-Nil-Energy-Deficit.md), §1, at q=32. The H=0 case contradicts the elementary true-kernel energy bound, H=1 is impossible, and H=2 forces R=31. Let a be the algebraic multiplicity of −4 as an eigenvalue of A. Schur yields E≥16a, so at R=31, a=s or s+1.

**Defective shift, any s.** In the orthogonal kernel split A=[−4I,U;0,X], the algebraic defect gives a −4 eigenvalue in X and its largest singular value is therefore at least 4. Write r=rank X>0; the first transfer target is 64 bits, by H=2, and its volume squared is at least 2¹²⁸. The existing [unfiltered nuclear/volume and exceptional-top argument](Q32-Fourth-Drop-Structural-Reduction.md) bounds this square above by

    (4+√(31/r))^(2r) (31/r)^r × [31 if r=1; else 16(15/(r−1))^(r−1)].

Here 31/r<16 when r≥2. At r=1,…,154 (inclusive), exact upward rounding of the square root gives all squared caps <2¹²⁰. For r≥155 the ordinary bound, without charging the top singular value, is already ≤[(4+√(31/r))(31/r)]^(2r) <1 because 31/r≤1/5 and 4+√(1/5)<5. This precludes the defective case for every integral s.

**Semisimple shift, any s.** Use r_i=rank X^i, b_i=r_i/31, η=||U||²/31, τ=tr X/31. The two q32 lower targets per unit R are 64 ln2/31 and 60 ln2/31. In contrast to a full local g=4 bound, no assumption about s or a strong connected block is needed in this branch. The [direct-rank inequality](Q33-Compact-Outer-Domain.md), valid at the actual first-transfer target, for b=b1≥1 gives the upper cap φ(b)=b log(4+1/√b)−b log b−(b−1)log2, with derivative ≤ln5−(ln b+1)−ln2. The driver checks both φ(73/50)<64·.6931/31 and negative derivative there, so b1<1.46 hence r1≤45. The q32 baseline rank/η prechecks from [the prior q32 certificate](evidence/q32-k4-E62-certificate.js), rerun at these two targets, give b1>.7,b2>.45,η<.3. The integer trace m=tr A+4s satisfies m²≤31r2; r2≤r1. Thus every candidate occurs in the 26,962 (r1,r2,m) integer triples: 22≤r1≤45, 14≤r2≤r1, |m|≤floor(sqrt(31r2)). No grid truncation of η is made.

For each triple set l=r1−r2 and let J be the zero-primary rank of X: J=0 when l=0, and otherwise l≤J≤r1; the second-power nil rank is J−l. The common residual polynomial from its r1−J nonzero roots has necessary valuation lower bounds

    V≥max(0,64−2J,60−2(J−l)),
    α≥max(0,ceil((128−4J)/32),ceil((120−4(J−l))/30))

at −4 and zero, respectively. These feed the unmodified **q32** integer-J common spectral/trace constraints in q32-k4-E62-certificate.js. The improved transferable volume uppers, reverse Gram rank propagation, split energy, and affine entropy bounds for J are the precision-independent rows from [the q34 split Gram proof](Q34-Unrestricted-Saturation.md), [q33 outer-ratio proof](Q33-Exact-Outer-Ratio-Certificate.md), [joint nil-volume](Weighted-Nil-Volume-Propagation-Q33.md) and [rational Gram/nil bounds](Active-Rational-Gram-Nil-Deficit.md), with exactly the two q32 targets above. The harness deliberately excludes the q33 primary/J linear program, all q33 cut-based conclusions, and the q33-only ldEntropyExtra row. Finite J is enumerated for every surviving η interval; passing one outer constraint does not certify existence of a matrix.

Run [the hash-pinned driver](evidence/q32-twofinite-drop.js) with Node in the supplement evidence directory (or pass that directory as the only argument). The two original predicate files are hash-pinned before evaluation. For every triple start with the closed η interval [0,.3]; otherwise undecided intervals are bisected into two closed children. Fresh exact replay: 26,962 roots, 30,832 tested nodes, 1,935 splits, 28,897 closed leaves, zero pending, terminal histogram [0,21366,590,2046,50,122,0,0,4723,0]. Counts obey both node and leaf tree identities. This excludes H=2 at R=31 and proves the theorem.

**Consequences.** At q32 any E<16h has global s≥4 by [round 78](Triple-Null-Full-Length.md), hence h≥s+3≥7 and E≥15h+s+1≥15h+5≥110. Consequently F_k=16k for k≤6 in every n≥k at q32; monotonicity and the diagonal construction cover q≥32. For F7 at q32, energies ≤111 and h≥7 can fail only at h=7,s=4,H=3,R∈{46,47}, or E=110,111. These regimes are not excluded by the two-finite-drop theorem itself. The [seventh-drop companion](Ideal-Seventh-Drop.md) newly excludes E110 and both defective branches, leaving only E111 semisimple. It yields no unrestricted-in-k plateau and proves no g=4 strongly connected full-length inequality.

[Fresh exact replay](evidence/q32-twofinite-drop.log). Driver SHA-256: `f59f921263c3b0efcce18c5dd207a2541f96b0f3135bd34001be33be9ffddf14`. This extends the [separately replayed fixed sixth-drop forest](Ideal-Sixth-Drop.md) to all nullities. [Conditional Lean integer consequences](../../lean/Cycle79Ideal.lean) · [receipt](evidence/Cycle79Ideal.log).

[Independent mathematical audit](evidence/q32-sixth-independent-audit.md) · [independent universal replay](evidence/q32-twofinite-independent-replay.log) · [independent defective branch check](evidence/q32-twofinite-independent-defect.py) ([receipt](evidence/q32-twofinite-independent-defect.log)).

**Later theorem:** [Universal three-finite obstruction](Universal-Three-Finite.md) excludes H=3 as well; every deficit requires H≥4, R≥61 without any nullity bound.

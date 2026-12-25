# Seventh drop at ideal precision: the final one-unit gap

JA20261201 and GPT · Written proof and exact finite certificate with independent replay. Not peer reviewed, no priority claim.

**Historical stage, now closed by [Round 80](Ideal-Seventh-Final.md): F₇=112 for every n≥7 and q≥32.** This document preserves the earlier E110 proof.

For q=32, every n≥7, the [finite-Smith-gap theorem](Ideal-Two-Finite-Drops.md) restricts any hypothetical counterexample E≤111,h≥7 to global true nullity s=4 and H=h−s=3, with (E,R)=(110,46) or (111,47). This follows directly from s≥4,H≥3,R>15H and E=16s+R. The two cases are not themselves counterexamples.

**Defective exceptional spectrum, both energies.** By Schur, algebraic multiplicity a≤6. If a>s, then a≥5 and the global Gram surplus satisfies w≥13a+2≥67 by the [all-multiplicity Gram theorem](Local-Gram-Surplus-All-Multiplicity.md). Hence the rank r of X in the true-kernel orthogonal split is at most E−67−4=R−7. As in the [earlier structural transfer](Q32-Fourth-Drop-Structural-Reduction.md), X has an eigenvalue −4; its largest singular value is at least four. The first transfer volume is at least 2^(32H)=2^96. The squared unfiltered volume cap is
```
(4+sqrt(R/r))^(2r) (R/r)^r × Q_r,
Q_r=(R/r)^r if R≥16r, otherwise 16*((R−16)/(r−1))^(r−1).
```
The second branch only occurs for r≥2 here. The exact rational grid bounds in the driver give strict squared caps less than 2^184 for all r≤39 at R=46 and less than 2^189 for all r≤40 at R=47. Both are below the necessary 2^192. No defective case can survive at either energy.

**Semisimple E=110.** The same q32 integer-J LP, precision-independent transfer, Gram and entropy inequalities and outward-rounded arithmetic as in [the unrestricted two-finite-factor proof](Ideal-Two-Finite-Drops.md) are evaluated with the actual H=3,R=46 targets, 96 ln2/46 and 90 ln2/46. The rank bounds are 0.7<r1/R, 0.45<r2/R, r1≤E−54−4=52 by the global W54 Gram surplus for algebraic multiplicity four; r2≤r1, trace integer m satisfying m²≤R r2, and 0≤η≤.3. The driver reruns the prior baseline prechecks at these actual targets and the integer-J group bounds with H=3. No q33-only group, primary or strict-counterexample predicate is imported. Every triple is covered, with the η interval split into two closed children when needed.

The [hash-pinned exact certificate](evidence/q32-seventh-near.js) checks both defective branches and closes the E=110 semisimple forest: 34,514 roots, 41,202 visits, 3,344 splits, 37,858 closed leaves, zero pending. The terminal histogram is [0,24562,1382,3349,156,230,0,0,8179,0]. Therefore **111≤F₇≤112** at q=32, all dimensions n≥7, with the upper diagonal witness. The E111 semisimple case is the only remaining gap; this does not claim that a real witness exists, nor that the whole local g=4 theorem is proved. At q≥33 the previous finite-drop result already gives F₇=112.

[Native exact receipt](evidence/q32-seventh-near.log) · [independent verification](evidence/q32-seventh-independent-audit.md). [Conditional boundary arithmetic](../../lean/Cycle79Ideal.lean); the interval certificate and matrix inequalities are not formalized end-to-end.

[Independent native replay](evidence/q32-seventh-independent-replay.log) · [independent Fraction defect control](evidence/q32-seventh-independent-defect.py) ([receipt](evidence/q32-seventh-independent-defect.log)). Driver SHA-256: `5db9bbf349ccf12854083dac7916858acb96b157d9786d9c495cc5b813e1ef01`.

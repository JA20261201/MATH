# Simultaneous-cut rigidity: a statement a reviewer can challenge

This is a **migration and reproducibility artifact**, not a claim
of a new bound, priority, or peer review. Upstream snapshot:
[`JA20261201/MATH@afd7801`](https://github.com/JA20261201/MATH/tree/afd780120b072f83116dd69bbaf90d02aa3282bb/supplements/oa-cut-rigidity).
The authors' original materials and receipts are preserved in the [parent supplement](../README.md). The [repository licence](../../../LICENSE) and [scope](../../../LICENSE-SCOPE.md) are unchanged; no external submission or relicensing is implied. See `STATUS.md` for exactly what was run.

**28 December update:** [OAMatchedFourBridge.exact_matched_cost](current/OAMatchedFourBridge.lean) is a single joined ordinary complex CP least-energy theorem for matched precision; [OAMixedFourBridge](current/OAMixedFourBridge.lean) proves modulus transfer, energy-four attainment throughout dividing precisions, and exactness under the previous valuation hypotheses. Fresh strict compilation and independent kernel replay on the pinned toolchain, standard axioms only; [receipt](../new-evidence/oa-cycle12-complex-bridge-replay.log). The new all-divisor lower and partial-valuation seven result are written/exact-check evidence, not Lean. Full remote CI is separate.

**Current third-loss formal bridge (27 December 2026).** [SignedCover](current/SignedCover.lean), [CanonicalCover](current/CanonicalCover.lean) and [CanonicalGrid](current/CanonicalGrid.lean) derive the genuine ordered support and finite witness from one original admissible complex tensor, assuming ordinary CP at most six and scaled squared error <4 (common divisor m≥2). This uses the root finite certificate source, rebuilt in the replay, and does not assume the support. The [actual reverse congruence](current/CanonicalReverseNorm.lean), [actual fiber graph](current/TensorCleanFiber.lean), [padded rational graph-space dimension](current/OA9PairGraphStack.lean) and [finite certificate contradiction](current/OA9ThirdLossCertificateGraph.lean) are now separately kernel-checked, with explicit hypotheses. **Final coordinate assembly is verified:** [CanonicalThirdObstruction](current/CanonicalThirdObstruction.lean) and [CanonicalMatchedThird](current/CanonicalMatchedThird.lean) prove the canonical ordinary complex CP energy lower bound directly from the original unscaled error, integer grid, shared lift and six-product hypothesis, at matched precision and the general p-valuation condition. [Both OLS3 conventions and explicit coordinate-symbol relabeling transfer](current/CanonicalRelabelThird.lean) are also verified. Border rank closure and classification of arbitrary full ternary arrays remain written. See the [claim ledger](../../../RESEARCH-ROADMAP.md). The [FourierThirdWitness.exists_three](current/FourierThirdWitness.lean) theorem separately verifies the genuine six-product matched upper bound d²+2 for all integers d≥2 (ordinary CP feasibility with explicit grid and energy, not global optimum or formal border rank).

**Problem.** Index a complex tensor by words of length 2k (k≥2) over any finite
alphabet. Start with the 0/1 indicator of a partial code: knowing *any* k
coordinates identifies a codeword. A full array also realizes every k-tuple
exactly once. How many rank-one tensors are necessary after a bounded
perturbation and an unrestricted integer lift may be used together? Counting
nonzeros or maximizing an individual flattening's rank does not, by itself,
answer this question.

**The exact claim.** There is one approximant A, with integer dA, of the form
A = indicator + QB + E, where B is integer-valued. The witnesses B,E apply to
every cut simultaneously. The cost r is the length of an ordinary complex CP
decomposition (a sum of r products of one-coordinate functions). The theorems
give the *minimum over admissible A*, not equality for every A.

| Regime | Conditions | Minimum r |
|---|---|---|
| Partial array; scaled squared error <3 | integer m≥2, d≠0, m divides d, md divides Q | number of codewords |
| Full array; scaled squared error <3 | integer m≥2, d=m^b, Q=m^q, 1≤b<q | alphabet size to power k |
| Partial array; scaled squared error <4 | integer m≥2, d≠0, m divides d, md² divides Q | number of codewords |
| Full array; scaled squared error <4 | integer m≥2, d=m^b, Q=m^q, 1≤b, 2b<q | alphabet size to power k |

`PartialTwo` and `FullTwo` express the exact-CP-minimum consequence of
the manuscript's Theorem 1; `PartialThree` and `FullThree` express that
of Theorem 2. The original end-to-end proofs establish the balanced-cut
argument internally; this independent challenge interface states the ordinary
CP optimum, not a separately quantified nonsingular-minor claim. In these
four statements m denotes the modulus/base (the manuscript calls the number
of support words m). The OLS3 application is rebuilt and its printed axiom dependencies are
inspected in its original module, outside the four general challenge statements.

“Scaled squared error” means d² times the sum of |E(w)|² over **all** words.
The hypotheses are sufficient; no sharp converse is claimed at equality,
without divisibility, or for error ≥4. This is not a statement about border rank.

**Proof idea and audit route.** The integer grid turns a small norm budget into
at most two or three signed erroneous entries. A combinatorial argument chooses
a balanced cut where these entries cannot form a specified directed path; the
three-error, four-coordinate case transfers a 625-pattern kernel calculation.
A determinant obstruction on that cut forces the rank lower bound. The support
indicators give a decomposition attaining it. Thus choosing a good cut is a
proof step, not an assumption that the tensor changes from one cut to another.

1. Read `current/Challenge.lean` first: it imports **only Mathlib**, explicitly
   defines the data, the budget, and CP rank, and states `PartialTwo`, `FullTwo`,
   `PartialThree`, `FullThree` as least-element propositions. It does not
   depend on the solution modules.
2. Read `current/Solution.lean`: the attainment and lower-bound halves are each
   supplied by substantive upstream end-to-end results: respectively
   `OAGeneralRigidity.minimum_exact_{partial,power}` and
   `OAThreeComplete.minimum_exact_{partial,power}`.
3. To replay, obtain Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`,
   use the Lean 4.37.1 toolchain, and run
   `FETCH_CACHE=1 bash replay437.sh /absolute/path/to/mathlib4`.
   The script compiles the statement first, then all sources in dependency order
   in a fresh directory, with warnings as errors, followed by an axiom audit
   and kernel replay. The migrated proof sources are rebuilt; no cached project .olean files are used. The pinned Mathlib dependency .olean cache is reused.
4. For the original 4.19.0 verifier, use the unmodified [parent guide](../VERIFICATION.md).

**Useful next question, not an established result.** At scaled energy exactly
4, an integral residual may contain one entry of magnitude 2 or four unit
entries. Whether either mechanism *actually lowers the global CP minimum* is
stronger than producing a bad cut; the same perturbation must work across all
cuts. An explicit admissible lower-rank decomposition would disprove a
candidate extension, whereas a failed enumeration would not prove it.

For full per-module kernel replay and the wrong-minimum negative control, set
`EXTRA_CHECKS=1` on the same replay command. The four flagship statements
were checked in this package; theorem reproducibility is not peer review.

[Independent evaluation](evidence/independent-audit.md) · [independent replay](evidence/independent-v2-replay.log). The audit refers to the original standalone v2 archive; the 23 mathematical source files in this directory are identical, while the repository representation avoids duplicating the frozen parent package. The repository CI replay checks all named axiom reports in addition to the four main conclusions.

[Repository-layout replay](evidence/repository-replay.log) independently checks all 49 printed axiom reports and all 23 modules from fresh output directories. The additional [partial-code composite-base test](examples/NonFull.lean) is included in the extra semantic checks; see its independent audit above. The workflow runs the same pinned replay on the current Mathlib toolchain.

**New higher-distance incidence theorem:** [HighDistance.lean](current/HighDistance.lean), theorem `OAGeneralCuts.surviving_count_bound`, proves a bound on actual balanced cut counts for codeword agreements, assuming twice the maximum pair agreement is below k. [Clean compile and kernel record](evidence/high-distance-replay.log). The replay now includes this 24th module; the original 23-module migration statements and proof receipts remain unchanged. The associated [rank–energy theorem](../Excess-Distance-Rank-Spectrum.md) has independently reviewed written proof. Four additional substantive modules now complete the ordinary complex CP theorem in the 2s<k regime: real weighted cut selection, prime-power determinant/rank, deletion witnesses and the combined exact-spectrum theorem. See [HighDistanceSpectrum.lean](current/HighDistanceSpectrum.lean) and [full fresh replay](evidence/spectrum-full-replay.log) and [independent semantic audit](evidence/spectrum-semantic-audit.md). Two further modules [ShadowBound](current/ShadowBound.lean) and [ShadowAveraging](current/ShadowAveraging.lean) prove the one-step shadow bound (actual injection and complement double counting) and selected minor count. `HighDistanceSpectrum.exact_spectrum_shadow_one` uses these to prove the full finite ordinary CP rank-loss spectrum beyond 2s<k, under the stated cross-multiplied threshold and s+1<k. The [all-depth and finite-alphabet extension](current/ListShadowSpectrum.lean), [simple fixed-alphabet criterion](current/FixedAlphabetCriterion.lean), and [stronger refined list-shadow spectrum](current/RefinedListShadow.lean) are now formalized, with actual Plotkin pair counts, common-weight complement frequencies and genuine word/cut incidence. [VisibilityMean](current/VisibilityMean.lean) formalizes the finite off-word incidence identity. [Fresh replay](evidence/list-shadow-full-replay.log). Strict optimizer classification, border rank, sharp incidence attainment, full-shadow refinement, entropy asymptotic and TVZ code-rate consequence remain written proofs.


**Minimum distance and weak congruence.** [LongJoinExact](current/LongJoinExact.lean) verifies the actual averaged rank-price argument for every projection-injective support, with energy jd² attained and no off-support residuals at equality in the stated coarse-coefficient regime. [LongJoinCentral](current/LongJoinCentral.lean) proves a sharper per-pair count separately. [LowCongruenceWitness](current/LowCongruenceWitness.lean) verifies an explicit actual CP≤8 construction on the full ternary OA9 at d=8,Q=2, energy 40. [Fresh complete replay](evidence/long-join-full-replay.log), [independent semantic review](evidence/precision-semantic-audit.md). The general higher-precision determinant/Fourier proof and weak-congruence constructions, sharper spectrum formula, strict sign and border-rank statements remain ordinary mathematics.

**Matched precision and intermediate components:** [scope and mathematical audit](../Matched-Precision-Summary.md). [Fresh complete replay](evidence/matched-precision-replay.log). Original frozen migration receipts are preserved.

**Prime-power matched and exact intermediate precision:** [MatchedLayerWitness](current/MatchedLayerWitness.lean) verifies actual CP≤8 at energy 2 for all integer d≥2, Q=d, on the ternary full OA. [Intermediate spectrum](../Intermediate-Precision-Spectrum.md) gives the joint average and the stronger conditioned zero-charge exact optimum with a genuine CP lower bound. [Fresh replay](evidence/intermediate-overlap-replay.log).


- [Fourier-completed canonical OA9 matched witnesses](current/FourierMatchedWitness.lean) verify actual ordinary complex CP≤8 at E=1 and CP≤7 at E=2 for every integer d≥2, with Q=d and explicit integral grid lifts. [Targeted compiler/kernel receipt](evidence/fourier-matched-witness-replay.log). The written optimality lower bound, arbitrary OA relabeling and packing, and border-rank statements are not machine claims in this module.

- [Exact canonical matched CP energy](current/MatchedEnergyExact.lean) proves the actual `IsLeast` statements for losses one and two using [a generic projection-injective lower bound](current/GeneralEnergyLower.lean). Both compiled and individually kernel-replayed. General OA relabeling, packing and border claims remain written.

- [Fixed d=16,Q=32 intermediate example](current/IntermediateFixedFourierWitness.lean): verifies the actual grid with E=236 and exact ordinary complex CP rank seven. The earlier rational eight-term decomposition is [also verified](current/IntermediateFixedWitness.lean). [Targeted replay](evidence/intermediate-fixed-replay.log). General parameter families and global minimum energy are not formalized here.

# Tenth rank drop: at most one unit from the ideal plateau

JA20261201 and GPT · Written proof and independently replayed exact finite certificates. Not peer reviewed; no priority claim.

**Theorem.** In the original quarter-grid matched-error matrix problem, 159≤F₁₀≤160 for every n≥10 and q≥32. At q32 a counterexample to the ideal value can only have E=159 and h=10, and either s=5,H=5,R=79 or s=6,H=4,R=63. Both are semisimple at −4. These remaining parameter cells are necessary conditions, not examples.

The diagonal deletion witness establishes the upper bound. The [tenth defective and four-null reduction](F10-Defective-Checklist.md) reduces any E≤159 deficit with h≥10 to nine semisimple parameter cells, with s=5,6,7. For s5 use r≤R+8, for s6 r≤R+10, for s7 r≤R+12, from w≥sF(16)>13.23645s and r=R+15s−w. The group and Gram constraints are those of the [ninth near](Ideal-Ninth-Near.md) and [ninth final](Ideal-Ninth-Final.md) proofs, with H=10−s, glue L≥max(0,20−2c,10−c), plus L≥32H+2s−2J−V. The actual valuation lower bounds and both transfer levels remain q32. No q33 group, LP, or precision hypothesis is imported. The primary prechecks certify r>.7R, r₂>.45R, η<.3 for each of the seven closed cells. Every integer r,r₂, signed trace T with T²≤Rr₂ under these bounds is included; there is no truncation of η before its covering refinement.

The hash-pinned source drivers use the two published predicate files from the ninth proof and refine the entire closed η interval. Separate explicit-L covers use new outward Gram arithmetic and direct glue enumeration, with no assumption that the first feasible L is the actual one. Both covers close all seven cells. All counts below satisfy roots+2·splits=visits and roots+splits=leaves.

| s | H | R | E | integer roots | primary visits | splits | leaves | independent visits | splits | leaves |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|5|5|76|156|137079|137079|0|137079|137079|0|137079|
|5|5|77|157|144778|145248|235|145013|145434|328|145106|
|5|5|78|158|147050|149846|1398|148448|150228|1589|148639|
|6|4|61|157|89154|89536|191|89345|89440|143|89297|
|6|4|62|158|93301|95563|1131|94432|95125|912|94213|
|7|3|46|158|52195|52761|283|52478|52833|319|52514|
|7|3|47|159|54381|57595|1607|55988|57669|1644|56025|

[Independent s5 scope review](evidence/tenth-s5-review.md); [s5 primary](evidence/q32-tenth-s5-seed.js), [independent](evidence/q32-tenth-s5-independent.js); [s6 primary](evidence/q32-tenth-s6-seed.js), [independent](evidence/q32-tenth-s6-independent.js); [s7 primary](evidence/q32-tenth-s7-seed.js), [independent](evidence/q32-tenth-s7-independent.js). Use `node DRIVER EVIDENCE_DIR OUT_DIR R` for primary and `node INDEPENDENT EVIDENCE_DIR R` for independent runs. Receipts: s5 R76 [primary](evidence/q32-tenth-s5-R76.log) [independent](evidence/q32-tenth-s5-R76-independent.log), R77 [primary](evidence/q32-tenth-s5-R77.log) [independent](evidence/q32-tenth-s5-R77-independent.log), R78 [primary](evidence/q32-tenth-s5-R78.log) [independent](evidence/q32-tenth-s5-R78-independent.log); s6 R61 [primary](evidence/q32-tenth-s6-R61.log) [independent](evidence/q32-tenth-s6-R61-independent.log), R62 [primary](evidence/q32-tenth-s6-R62.log) [independent](evidence/q32-tenth-s6-R62-independent.log); s7 R46 [primary](evidence/q32-tenth-s7-R46.log) [independent](evidence/q32-tenth-s7-R46-independent.log), R47 [primary](evidence/q32-tenth-s7-R47.log) [independent](evidence/q32-tenth-s7-R47-independent.log).

Consequently all E≤158 are excluded. Higher q restricts feasibility and the same witness costs 160. The remaining E159 branches are not included in the proof of closure; [s5 R79 seed](evidence/q32-tenth-s5-79-seed.js) ([receipt](evidence/q32-tenth-s5-R79.log)) uses the broader checked r>2R/3, r₂>2R/5 bounds and leaves 1606 unresolved seed intervals. The [s6 R63 seed](evidence/q32-tenth-s6-R63.log) leaves 344, and [all-J refinement](evidence/q32-tenth-s6-refine.js) ([receipt](evidence/q32-tenth-s6-R63-refine.log)) leaves 1439 refined scalar intervals and 3438 J records. Compressed exact data: [seed](evidence/tenth-s6-bad63.json.gz), [refined](evidence/tenth-s6-persistent-open63.json.gz), [profiles](evidence/tenth-s6-persistent-profiles.json.gz). These are relaxations, not actual counterexamples. They serve as targets for subsequent structural work.

[Conditional integer implications](../../lean/Cycle84Bounds.lean) · [compiler and kernel receipt](evidence/Cycle84Bounds.log). The actual matrix proof is written and computational, not fully formalized in Lean.

**Additional refinement of the remaining cells.** At s5 R79 the all-J refinement takes the 1606 seed intervals to 16,318 visits/7,356 splits/826 excluded leaves and 8,136 open scalar cells, recording all 28,052 J witnesses. [Refinement driver](evidence/q32-tenth-s5-79-refine.js), [complete receipt](evidence/q32-tenth-s5-R79.log). Its [five-core valuation-gap postcheck](evidence/s5-core-orbit.py) ([receipt](evidence/q32-tenth-s5-R79-post.log)) excludes 686 pure records and 11,416 further records through the [general mixed five-core theorem](Five-Mixed-Valuation-Gap.md); 15,950 necessary rows remain. Compressed [seed](evidence/tenth-s5-bad79.json.gz), [refined intervals](evidence/tenth-s5-persistent-open79.json.gz), [all-J profiles](evidence/tenth-s5-persistent-profiles.json.gz). Decompress to `bad79.json`, `persistent-open79.json`, `persistent-profiles.json` in the output directory for the scripts.

The [six-null frontier](S6-Tenth-Frontier.md) independently refines the other branch to one necessary six-null strong core. Its mixed residue is a single irreducible polynomial of degree 10–14 with |p(0)|=4 and p(−4)=4(−4)^m. No claim of excluding the six-null core or the s5 R79 branch.

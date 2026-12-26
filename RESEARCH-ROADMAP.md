# Research roadmap and evidence policy / 研究路线与证据规范

Effective 26 December 2026. Applies to future work in this repository. Preserve the existing license and upstream notices; never reinterpret a verifier's success as peer review, novelty, or a priority claim.

## Decision rule

Choose a meaningful mathematical statement before choosing the computation or Lean lemma. Prefer a reusable theorem that removes a substantive hypothesis, settles a clearly stated open case, supplies a counterexample to a plausible conjecture, or gives a genuinely new method. A faster search, another finite parameter exclusion, a larger module count, or a second run of the same code is supporting work, not by itself a research breakthrough.

For each candidate, freeze the problem, definitions, quantifiers, current literature baseline, exact milestone, and falsification test. Rank by mathematical significance, generalizability, tractability, and verification cost. Avoid repeating nominally separate tasks that depend on the same unproved bridge. A failed search is not a lower-bound proof.

## Claim-to-evidence ledger

Evidence classes are intentionally separate:

- **End-to-end Lean:** the public mathematical statement (including every hypothesis and both directions of an optimum when claimed) is expressed as a named theorem and kernel-replayed with the stated dependencies and axiom report. A conditional theorem is valid under its hypotheses, not evidence that those hypotheses follow from the original problem.
- **Partial formalization:** a named reduction, identity, finite certificate or construction is kernel-replayed; remaining reasoning is explicitly identified. A certificate's mathematical applicability must be proved independently from its enumeration.
- **Written / computer-assisted proof:** read the paper and independently audit the reasoning and inputs. A computation must have a sound criterion, complete coverage and exact arithmetic or rigorously outward bounds. Include a negative control and record the actual tested commit. Replaying an identical algorithm in another environment tests reproducibility; a distinct implementation tests the computation; a different mathematical argument tests the proof. Never conflate the three.
- **Open / exploratory:** conjecture, example, necessary condition, unfinished search, or unverified implementation. No stronger claim than the evidence.

The current priority is the third rank-loss obstruction for a ternary strength-two OA. The [written theorem](supplements/oa-cut-rigidity/Ternary-Third-Loss-Modular-Obstruction.md) asserts that with integral residual and lift, under the stated prime-valuation condition, energy at most three cannot reduce ordinary or border complex CP rank to six. The matched case is included. The actual optimum at energy four is **open**. The [explicit six-product Fourier construction and four-unit single-cut classification](supplements/oa-cut-rigidity/Matched-Third-Loss-Upper-and-Four-Unit-Cuts.md) establish the upper bound F₃≤d²+2 at matched precision for ordinary and border complex CP, and a reusable necessary-and-sufficient matrix support criterion. Neither is a full Lean theorem; d=2 leaves exactly the candidate energies 4,5,6.

| Required inference | Evidence at the verified baseline | Acceptance condition |
| --- | --- | --- |
| Admissible rank at most six and energy at most three implies a three-cell support with distinct labels on all six cuts | [Signed-cover saturation](supplements/oa-cut-rigidity/lean437/current/SignedCover.lean) now derives the three non-loop, vertex-disjoint residual positions from the original shared tensor model and ordinary CP rank for any nine-word projection-injective code. [reverse_entry_of_rank_le_six](lean/OA9ThirdLossKernel.lean) now checks the rank-saturated inverse block after a base and coordinate selectors have been supplied | [CanonicalCover.exists_certificate](supplements/oa-cut-rigidity/lean437/current/CanonicalCover.lean) now derives the ordered complete global support and actual finite witness from the original shared integer-lift/energy/ordinary CP model for the canonical array; kernel-replayed. [CanonicalGrid.grid_certificate](supplements/oa-cut-rigidity/lean437/current/CanonicalGrid.lean) further derives this from the original unscaled complex error, integral dA and strict norm budget. Remaining: arbitrary array equivalence, border rank, and actual inverse/graph inputs. |
| Such a support has a witness giving one of the finite obstructions | Lean [OA9Third.finite_support_certificate](lean/OA9ThirdLossFinite.lean), plus projection lookup checks and separate Python and JS implementations | Checked on Lean 4.37.1. Quantifies over ordered cell indices with the six-label hypothesis, not over tensors or rank. |
| The witness contradicts the modular/coefficient constraints of the hypothetical tensor | Partial Lean: [reverse block](lean/OA9ThirdLossKernel.lean) and [normalized_lift / unsafe_norm_le](lean/OA9ThirdLossSafeProjection.lean) establish the inverse-block and local-integral safe-coordinate lift under their explicit linear-map/graph hypotheses. [Targeted replay](supplements/oa-cut-rigidity/new-evidence/oa-third-loss-bridges-replay.log). [Fiber reduction](lean/OA9ThirdLossFiber.lean) now proves zero and nonzero of the same reverse coefficient from the two fiber equations and second-order divisibility, with explicit hypotheses. [InverseCongruence](lean/OA9ThirdLossInverseCongruence.lean) derives the second-order divisibility from an actual inverse in the coefficient ring. Actual original-tensor derivation of the localized inverse, reverse entry and fiber graph inputs remains written | Connect original matrix data to the graph relations and dimension bound, then formalize the witness-to-contradiction and residue divisibility. |
| Border rank extension | Written limiting/constant-rank-chart argument | Formalize the closure step separately; an ordinary CP proof does not automatically prove border rank. |
| Energy four attainment | Open | The genuine six-product construction costs d²+2, not 4. Supply an energy-four witness or prove a stronger simultaneous-cut obstruction; single-cut sufficiency is insufficient. |

Other selected claims:

| Claim | Evidence | Boundary |
| --- | --- | --- |
| [Strict two/three-error ordinary complex CP minima](supplements/oa-cut-rigidity/lean437/README.md) | End-to-end challenge statements `PartialTwo`, `FullTwo`, `PartialThree`, `FullThree`; [Challenge](supplements/oa-cut-rigidity/lean437/current/Challenge.lean) and [Solution](supplements/oa-cut-rigidity/lean437/current/Solution.lean) | Only their divisibility and strict-budget hypotheses; not border rank or endpoint classification. |
| [Matched OA first and second losses](supplements/oa-cut-rigidity/Fourier-Completion-Exact-Matched.md) | [FourierMatchedWitness](supplements/oa-cut-rigidity/lean437/current/FourierMatchedWitness.lean) gives explicit CP witnesses; general lower bound, relabeling/packing and border-rank statements are written | Do not label the full spectrum as formalized. |
| [Unscaled diagonal family](Unscaled-Rank-Saving.md) | End-to-end [Saving.NoScale.unscaled and unscaledXor](lean/Unscaled.lean) for their hypotheses; propositions 2–3 have partial supporting formalization | Theorems 4–5 are written arithmetic/subspace-theorem arguments for the stated star architecture, not the general CP case or a fully formalized theorem. The published text is complete. |
| [Yeo quarter-grid unrestricted q≥34 saturation](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md) | Written + exact interval certificate; local Lean infrastructure only | General q33, q32 and the original general problem are open; execution in different V8 environments is reproduction of a checker, not an independent proof. A new [independent rational scalar checker](check_three_log_gram.py) verifies the three-log Gram margins by a different integration algorithm; it is not a checker for the entire q34 interval forest. |
| [Directed triangles](CH-Three-Extra.md) | Named theorem and scoped finite cases in [Lean source index](lean/README.md#directed-triangles), including [finite transfer](supplements/ch96a/Finite.lean) with external dependency closure | Full Caccetta–Häggkvist conjecture and unrestricted three-part problem remain open. |

A reusable progress milestone is the [exact single-cut unit-energy classification and minimum-valuation projection lemma](supplements/oa-cut-rigidity/Unit-Energy-Cut-Classification.md): independently reviewed written proof, not yet the formal original-tensor theorem. In particular the residue obstruction holds uniformly in n,j,d,Q beyond the prior common-prime case; the sufficient matrix blocks do not imply tensor sufficiency. The valuation proof replaces the saturated-lattice argument with a finite-coordinate minimum, reducing the formalization burden. Both reusable bridge modules are kernel-replayed with standard axioms only, but their inputs must still be derived from the original tensor.

The ledger is not an exhaustive inventory. See [current version and replay coverage](LEAN-VERIFICATION.md), [detailed formal status](FORMAL-VERIFICATION.md), and [historical research index](RESEARCH-HISTORY.md) for the full archive. Historic receipts are evidence only for their pinned snapshot. Update this ledger when a mathematical interface actually closes, not whenever an isolated lemma is added.

## Work sequence and verification gate

1. First attack the two OA proof bridges above, using the finite certificate without changing the original problem. Compare a statement-only challenge against the paper before implementing its proof. Try to falsify the assumptions and boundary cases.
2. If a bridge cannot be proved, record the exact missing inference, not a substituted easier theorem. Research energy four separately. Investigate a reusable pair-space/modular obstruction rather than generating more parameter patches.
3. For Yeo, pursue an analytic obstruction or a witness that resolves the remaining unrestricted precision gap; do not expand a catalog of minor boxes as the main outcome. Strengthen independent exact checker coverage before treating computational closure as established.
4. Use a clean proof rebuild with the pinned Lean 4.37.1 and pinned Mathlib revision, no old project artifacts, named axiom report on the final theorem. If appropriate, use a separately implemented checker with negative tests. Keep frozen published proof packages unchanged. Do not require a different compiler version just to call a second run independent.
5. Report the theorem and verified scope first; preserve source, exact environment, dependencies, reviewer findings, counterexamples/limitations, and reproducible commands. Update the English and Chinese landing pages and the ledger in the same reviewable change. Submit changes through PR; distinguish PR head verification from a previous commit or merged main. Archive detailed logs rather than listing every run in README.

## 中文工作原则

以后先选值得解决、能明确陈述和反驳的数学问题，再安排证明和计算。先查已有结果与最接近的文献，找出真正的缺口；优先移除重要假设、解决一般情形或创造可复用的方法。模块、参数排除和公理报告数量只用于追溯，不能评价数学贡献。

当前第一优先级是把三元 OA 第三次降秩下界的两段书面推理接上已通过 Lean 的有限证书。普通秩、边界秩分别验收；能量 4 的可达性另行研究。证书重放不等于全定理形式化，两个运行环境也不等于两套独立证明。

以后每个重要结论以原题陈述、证明范围、独立核查、可复现证据和未解决问题为准。完整 Lean 定理须明确写出全部真实条件，经内核重验；书面证明、条件引理、计算证书与未解决猜想分开标注。优先使用已有 Lean 4.37.1 统一环境，不牺牲验证质量换速度。不改变许可，不把 AI 评审说成人类同行评审，不主张未经核实的首创。

# The three-finite obstruction at ideal precision, independently of true nullity

JA20261201 and GPT · Exact computer-assisted written proof. Not peer reviewed. No general tenth-drop or arbitrary-k saturation is asserted here.

In the original base-four dyadic problem at q=32, write C=4I+A, E=‖A‖²_F, s=dim ker C, let h count the Smith factors divisible by 2³⁴ (count zeros), and put H=h−s and R=E−16s. **Every positive deficit E<16h has at least four nonzero high Smith factors (H≥4), in arbitrary dimension and with arbitrary true nullity. In particular R≥61.** This is a necessary condition, not an example of a deficit.

Indeed the [two-finite theorem](Ideal-Two-Finite-Drops.md) proves H≥3 and 15H<R<16H. If H≥4, already R≥61. If H=3, R is 46 or 47. The [directional theorem](Directional-Defective-Any-Nullity.md) excludes a defective −4 at both reserves for every s. It remains to exclude the semisimple branches at R=46 and 47. We may take s≥1: in fact the [triple-nullity bound](Triple-Null-Full-Length.md) gives s≥4 for any deficit.

In the true-kernel splitting A=[−4I,U;0,X], write r=rank X, r₂=rank X², e=‖U‖²/R, T=tr X∈ℤ. Every finite high factor survives the exceptional quotient in the semisimple case. The two required normalized transfer logarithms are at least 96 ln2/46 and 90 ln2/46. Precisely the [unrestricted two-finite transfer proof](Ideal-Two-Finite-Drops.md) applies with those lower targets instead of the H=2 targets: the rerun checks r>.7R, r₂>.45R, e<.3, and T²≤Rr₂ follows from Schur on nonzero eigenvalues. For b=r/R≥1 the [active lattice bound](Q33-Compact-Outer-Domain.md) gives the **upper** first-transfer exponent φ(b)=b ln(4+1/√b)−b ln b−(b−1)ln2. On b≥2 its derivative is at most ln5−ln b−1−ln2<0, and φ(2)<96·.6931/46; hence the primary run's conservative r≤92 covers all true r. A second exact evaluation gives φ(66/46)<96·.6931/46 and a negative derivative upper there; hence r≤65 suffices in the independent implementation. Neither bound uses s.

For each integral pair of ranks put c=r−r₂. The nil-primary rank J is 0 if c=0; otherwise enumerate every J=c,…,r. The m=r−J remaining eigenvalues are roots of an integral monic polynomial p with nonzero constant. The three selected homocyclic factors give the [two packet bounds](Ideal-Seventh-Final.md#2-new-genuine-packet-and-energy-bounds)
```
D₁=(96−2J+2(c−3)₊)₊,   D₂=(90−2(J−c))₊,    V≥max(D₁,D₂),
α≥max(2⌊D₁/32⌋+min(2,D₁ mod 32), 2⌊D₂/30⌋+min(2,D₂ mod 30)).
```
Here α and V are 2-adic valuations at 0 and −4 of the nonzero residual polynomial. These statements count the **three finite** factors, not the s free factors: reducing 4G or 16G gives lengths 96 or 90; the cap 2J−2(c−3)₊ is the nilpotent prefix bound for three generators. Consequently [the common-packet argument](Shared-Horizon-Smith-Packets.md) applies unchanged for arbitrary s. For m>0, Schur and AM–GM on the residual roots and their translates require at least m·4^(α/m) and m·4^(V/m)−16m−8T units of nonzero spectral squared energy, respectively. For m=0, V=α=T=0. These are the only additions to the hash-pinned common q32 transfer/entropy tests. No bound on A's total Gram roots, free nullity, local graph, exceptional height or number of components is imported. The q33-only primary program and its extra entropy row are omitted, as in the audited H=2 proof. The box variable for e remains continuous and every unresolved parent is split into closed intervals covering it.

[Primary exact certificate](evidence/universal-H3-R46.js) ([receipt](evidence/universal-H3-R46.log)) covers 228,460 rank/trace roots, 231,084 visits, 1,312 splits, 229,772 closed leaves, zero pending. [Second cover](evidence/universal-H3-R46-audit.js) ([receipt](evidence/universal-H3-R46-audit.log)) starts with 77,575 roots at the smaller independently certified cutoff, checks the per-root conservation law individually and closes 78,887 leaves after 1,312 splits. Both use outward-directed integer arithmetic on the same pinned analytic transfer predicates; this is not two independently derived analytic transfer theorems. Root totals can also be counted directly by summing 2⌊√(46r₂)⌋+1 over r=33,…,92 (respectively 65), r₂=21,…,r.


## Centered glue eliminates the large exceptional eigenspace

Write G for the product of the positive squared singular values of A. Use the integer bit count L from the [mixed glue–Gram bound](Pure-Glue-Gram-Transfer.md#mixed-residual-spectrum-correcting-the-determinant-term) and the [two-layer bordering inequality](Multi-Layer-Bordered-Smith.md). Discard any extra radical height (so no no-coordinate-axis assumption is needed). The statements used are exactly G≥4ᴸ, L≥2(s+H−c), and 32H≤2J+V−2s+L. Equivalently the integer ell=L−2s obeys
```
G/16^s ≥ 4^ell,      ell ≥ max(2(H−c), 32H−2J−V).
```
Consequently the actual value of s will cancel. This centering is a general identity for the present base-four setting.

The range of A in the orthogonal true-kernel splitting is K⊕im X: the first s columns generate all K. On this active codomain AAᵀ has diagonal compressions 16I+UUᵀ and XXᵀ restricted to im X. Fischer's determinant inequality and det(I+B)≤exp tr B for B positive semidefinite show
```
G/16^s ≤ exp(R e/16) · det₊(XᵀX).
```
Here det₊ is the product of strictly positive eigenvalues, the empty product being 1. In particular with A₀=1−e and r=rank X, the elementary arithmetic–geometric mean yields det₊(XᵀX)≤(R A₀/r)^r. Its product with exp(R e/16) decreases with e on our full domain since r>.7R. For a closed e interval we thus get an integer upper bound on ell from its lower endpoint. As p(−4)≡p(0) modulo 4, α≥min(2,V) as well. Using only the lower valuation needed at this stage is a relaxation: the determinant/trace/Schur charges for V and α are monotone.

**Split by the actual nilpotent energy.** Let N be the restriction of X to its generalized zero-eigenspace Z, and v=‖N‖²_F/R. In the active domain (ker X)⊥, the J-dimensional subspace M=Z∩(ker X)⊥ accounts for exactly Rv units of trace of XᵀX: N vanishes on ker X and maps the rest of Z into Z. The orthogonal m-dimensional complement in the active domain accounts for the remaining R(1−e−v) units, including all transfer cross terms. Apply Fischer's inequality again on these orthogonal subspaces, followed by AM–GM on each diagonal compression. For J,m>0 this gives the following necessary single inequality **without any s**:
```
4^max(2(H−c), 32H−2J−V)
  ≤ exp(R e/16) (Rv/J)^J [R(1−e−v)/m]^m.
```
For J=0 or m=0 the code uses the weaker unsplit bound; nothing is discarded on account of a zero divisor. The v here is the *same* normalized nil energy appearing in the pinned affine entropy inequalities of the two-finite proof, so their interval [v_low,v_high] is valid here, not an independent variable. To test a box use its upper e for exp and its lower e for both energy factors (outward). At fixed upper total A₀ the energy product increases until v=J A₀/r then decreases, so its maximum on the allowed v interval is the projection of that point onto the interval. If only an interval for the optimum is available, independently upper-bound both factors. Enumerate every integral V between the derived lower threshold and 4m inclusive. The loose upper cutoff holds because every residual root satisfies |4+λ|≤4+√47<16 and p(−4)≠0 by semisimplicity, so 2^V≤|p(−4)|<16^m for m>0. For m=0, p=1,V=0. At each V use actual V, but only a lower bound for α, in the spectral constraints.

**Full R47 cover.** [Primary three-stage program](evidence/universal-H3-R47.js) ([receipt](evidence/universal-H3-R47.log)) starts with every r>.7R, r₂>.45R and r≤69: the φ bound at 70/47 is below the required 96·.6931/47. The 93,144 integer rank/trace roots first yield 4,273 unresolved eta intervals. The unsplit centered-glue pass leaves just 287 intervals, all with (r,r₂,T)=(48,44,5), (48,44,6) or (48,44,7). Testing the split inequality for every J and every possible V on those 287 boxes leaves **zero**. These are closed-cover exclusions, not numerical sampling.

[Independent full cover](evidence/universal-H3-R47-audit.js) ([receipt](evidence/universal-H3-R47-audit.log)) uses a different cutoff b<3/2, checks parent/children counts separately for each root, uses 1:2 subdivision rather than midpoint bisection, and tests centered glue directly in its first pass. It compares rational powers instead of logging the split product: exp(x)≤(1−x/256)^−256 for 0≤x<256, including in the unsplit cap. Negative ell is retained, not clamped to zero. The final split solver enumerates integer V in descending order and maximizes the energy product with exact projection in a rationally widened interval. The independent first pass covers 97,637 roots, 102,297 visits and 2,330 splits, closing 99,892 leaves with 75 retained. Its second pass closes all 76 descendant leaves after one more split (77 visits). Both drivers use the same underlying earlier analytic transfer/entropy lemmas. Each can replay directly using the two hash-pinned dependency sources without any saved frontier, in a fresh writable output directory. They certify necessary conditions for nonexistence; they do not construct matrices, prove peer review or replace matrix-level Lean verification.

For q≥32, if E<16h_q with H_q≤3, then R<48. At q32 the same matrix has at least as many high Smith factors, still a deficit, hence R≥61 by the q32 result, a contradiction. More generally the q32 reserve lower bound also applies to every higher-precision deficit, independently of its high count. The existence of any deficit with H≥4 remains open.

The [independent rational-power final-stage check](evidence/u-split-rational.js) ([receipt](evidence/split-audit47.log)) also excludes all 287 primary middle-stage boxes. [Dimension consequence](Shifted-Root-Dimension.md): exact ideal value for arbitrary k with n−k≤58.

[Independent coverage review](evidence/h3-r47-independent-review.md) · [source](evidence/h3-r47-independent-coverage.py) · [receipt](evidence/h3-r47-independent-coverage.log).

For independent frontier replay, run the three primary stages in a fresh output directory, then `python evidence/h3-r47-independent-coverage.py OUT_DIR`. For the rational-power check, copy `OUT_DIR/U47-stage2.json` to `OUT_DIR/glue-open47.json` and run `node evidence/u-split-rational.js EVIDENCE_DIR OUT_DIR 47`.

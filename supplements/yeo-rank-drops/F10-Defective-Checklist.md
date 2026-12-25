# First tenth-drop boundary: no defective candidate remains
JA20261201 and GPT · Written proof and independently reproduced exact arithmetic. Not peer reviewed.

Original quarter-grid problem, q=32. Any candidate at E<160 for h≥10 must have h=10: the published reduction requires E>15h+s (and s≥4) whenever E<16h. Write H=h−s, R=E−16s; then H≥3, 15H<R<16H and s≥4. Thus s=4…7.

In the full-length argument each diagonal strong component has geometric nullity at −4 at most s: passage to the −4 primary is exact, and the first Weyr number is nonincreasing on invariant subquotients (duality handles submodules). If s=4 and there is at most one four-null component, the triple-null full-length bound, the four-null all-reserve bound and SCC composition give L₃₂≤2E+1<320, contradicting L₃₂≥32h. This case does not require semisimplicity. If there are at least two four-null components then the total algebraic −4 multiplicity is at least eight, so the basic global real-Gram bound w>13a used in the preceding ninth-drop theorem gives w≥105. Therefore r=rank A−s=16s+R−s−w≤R−45. Since s=4 this multi-core case is defective.

For the remaining defective candidates with s=5…7, algebraic multiplicity is ≥s+1, so the older w>13(s+1) gives r≤R+2s−14. Apply Directional-Defective-Any-Nullity's first-transfer upper to these finite r and R. Strict binary exponents for the square of the transfer volume, in ascending R, are:

|s,H|R|strict caps|target|
|---|---|---|---|
|4,6|91–95|293,298,303,308,313|384|
|5,5|76–79|303,307,312,317|320|
|6,4|61–63|233,238,243|256|
|7,3|46–47|162,167|192|

The exact quadratic-ring check f10flag.py and a second outward rational-square-root implementation f10flag-independent.py both verify the needed strict inequalities, without any assumption on ambient dimension.

Consequently a tenth-drop deficit at E≤159 can only be **semisimple**, with (s,H,R) equal to (5,5,76…79), (6,4,61…63), or (7,3,46…47). Hence 156≤F₁₀≤160 for all n≥10,q≥32 (monotonicity and the diagonal witness). These nine remaining cells have not been excluded by this argument. As with F9, here s5,6,7 semisimple algebraic multiplicity <8 ensures at most one four-null core; some core must have g≥5. No end-to-end Lean or priority claim.

[Exact quadratic-ring check](evidence/f10flag.py) · [receipt](evidence/f10flag.log) · [outward-rational check](evidence/f10flag-independent.py) · [receipt](evidence/f10flag-independent.log) · [third independent check](evidence/f10-third-audit.py) · [receipt](evidence/f10-third-audit.log) · [mathematical audit](evidence/f10-independent-review.md).

**Later improvement:** [Tenth near-plateau](Ideal-Tenth-Near.md) excludes seven of the nine semisimple cases and gives 159≤F₁₀≤160.

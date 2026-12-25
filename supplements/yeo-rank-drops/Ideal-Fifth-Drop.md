# The ideal fifth-drop plateau from the local-nullity closure

JA20261201 and GPT · Written proof using the previously audited exact resource certificate. Not peer reviewed, no priority claim. This does not settle arbitrary k at ideal precision.

**Theorem.** For the original integral matrix rank-drop model at d=4 and every n≥k, q≥32,
```
F_k ≥ min(16k, 15k+5),     F_k ≤16k.
```
In particular **F₅=80 for all n≥5,q≥32**, without any condition on Jordan structure, dimension, or strong components. This argument alone gives 95≤F₆≤96 at q32; [the companion exact sixth-drop proof](Ideal-Sixth-Drop.md) closes the last unit. The earlier q≥33 results for k≤37 already cover fifth and sixth drops at those higher precisions.

Proof suffices at q32 by monotonicity. Let A be integral, E=||A||², C=A+4I, h the number of Smith factors of C divisible by 2^(q+2), including free factors, and s the true geometric nullity of C. Write H=h−s and R=E−16s. Suppose E<16h. Then the [whole length theorem through local true nullity three](Triple-Null-Full-Length.md) and the fact that global nullity dominates each square diagonal strong-block nullity imply s≥4. Moreover the [previous resource simulation based on the unrestricted q34 proof](Q33-Nil-Energy-Deficit.md), §1, gives
```
R > 16H(q−2)/32 = 15H       at q=32.
```
This uses the *necessary resources* of the completed q34 certificate, not an invalid reversal of monotonicity. In particular R and H are integers, and H>0 by the energy of the true kernel. Therefore
```
E = 16s+R ≥ 16s+15(h−s)+1 = 15h+s+1 ≥ 15h+5.
```
If instead E≥16h then the first branch of the claimed minimum already holds. Since h≥k both lower expressions are nondecreasing in h, hence E≥min(16k,15k+5). A diagonal error consisting of k entries −4 and other entries zero attains 16k for all n≥k.

This proves the exact unrestricted fifth-drop value by combining two existing proven ingredients in a new way. The previous low-nullity local result at g≤3 alone gave the exact fourth-drop value; the stronger q34 resource simulation supplies the additional step. There is no assumption that the entire local g=4 class is closed.

**Next finite global boundary.** If h≥6 and E≤95 is a failure, then s≥4 and E≥16s imply s≤5. For s=5, H≥1 and R≤15 contradict R>15H. Thus s=4, E≥15h+5≥95 implies E=95,h=6,R=31. This is the unique possible global energy/count/nullity triple for the sixth drop. Since E<96, the algebraic multiplicity of −4 is at most five. The [companion certificate](Ideal-Sixth-Drop.md) excludes this final tuple.

[Conditional Lean arithmetic](../../lean/Cycle79Ideal.lean) · [compiler and kernel receipt](evidence/Cycle79Ideal.log). The reused q34 certificate and local-length theorems are not proved end-to-end inside this Lean module.

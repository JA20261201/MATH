# Sharper compact q33 domain from the active determinant

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This independently audited analytic reduction improves the outer rectangle for the unrestricted q33 investigation. It is a necessary-resource result, not a proof that the new rectangle is empty.

Use the [q34 matrix reduction](Q34-Unrestricted-Saturation.md) now at d=4,q=33. If E<=16h and h>a, then H=h-s>0, R>0, r1,r2>0 and required transfer lower bounds are req_j=(33-2(j−1))ln2/16 (j=1,2). The established first and second unfiltered baseline without eta savings is
```math
 U_j\le b_j\ln(4+b_j^{-1/2})-\frac{j+1}{2} b_j\ln b_j.
```
By the independent [active rational Gram two-log result](Direct-Active-Lattice-Volume.md), each kernel determinant satisfies L_j>=ln2*(b_j−1) when b_j>=1, since the active Gram trace is no greater than R. The corrected transfer upper at such b is therefore at most

```math
 \phi_j(b)=b\ln(4+b^{-1/2})-\frac{j+1}{2}b\ln b-(\ln2)(b-1).
```

For b>=1 its derivative is at most ln5−(j+1)(ln b+1)/2−ln2. At b1=73/50 and b2=13/10 this upper derivative is negative and decreases with b. The outward exact upper of phi_1 at 1.46 is less than 1.427188, below the rigorous req1 lower 1.429518750; that of phi_2 at 1.3 is less than 1.340351, below req2 lower 1.342881250. Consequently b1<1.46 and b2<1.3. The old tangent envelope check still gives b1>.7,b2>.45.

If eta>=.26, the established [scalar optimized baseline](Rank-Entropy-FM-Q35.md) for j=2 is at most .1+1.5 exp((2 ln(3.7)−.2)/3−1), with exact upper .1+...≤1.334937471<req2. Thus eta<.26. Trace Cauchy and rank order give |tau|<=sqrt((1−eta)b2)<sqrt(1.3)<1.15 and b2<=b1. The fresh rectangle

```math
 [0.7,1.46]\times[0.45,1.3]\times[0,0.26]\times[-1.15,1.15]
```

contains every relevant actual q33 counterexample candidate, closed endpoints included for verification. Exact [standalone outward prechecks](evidence/q33-compact-domain-prechecks.js) and [native receipt](evidence/q33-compact-domain-prechecks.log) confirm all stated bounds. No unresolved-box result or matrix counterexample asserted.

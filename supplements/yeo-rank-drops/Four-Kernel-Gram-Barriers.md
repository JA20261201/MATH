# Two four-kernel Gram barriers at denominator four

JA20261201 and GPT · Exact scalar certificate and ordinary proof, not peer reviewed.

For an integral square A put G=AᵀA, P equal to the product of its nonzero eigenvalues, and w=tr G−rank G. If −4 has algebraic multiplicity a, each of the following (b,s) gives w ≥ a·s+b ln P:

* (548958/1000000,13184094164/1000000000);
* (579930/1000000,13144298219/1000000000).

The first at a=4,P≥64 exceeds 55.019; the second at a=4,P≥400 exceeds 56.05182. Nonsemisimple eigenvalues are allowed.

**Proof.** Set f(x)=x−1−Σᵢ bᵢ ln |pᵢ(x)|, and set f(1)=0. For the two lists:

1. p=(x,x−1,2x−1,3x−2,5x²−5x+1,7x²−8x+2,11x²−12x+3); weights 10⁻⁶·(548958,32597,48826,7381,1063,142,137).
2. p=(x,x−1,2x−1,3x−2,5x−3); weights 10⁻⁶·(579930,31700,30985,13106,1236).

Divide all factors x,x−1 out of the monic integral characteristic polynomial of G. None of the remaining eigenvalues is a zero of the listed pᵢ (the quadratics are irreducible, primitive and nonmonic). Thus each resultant is a nonzero integer. Taking absolute logarithms, retaining the first resultant P, gives w ≥ Σ_{μ>0} f(μ)+b ln P.

The scalar function is strictly convex between consecutive poles since its factors have only real roots. Exact integer isolations of all poles and rational sign checks for the unique derivative zero in each interval give f≥0 and f(16)>s. The tangent line at 16 has positive slope and is negative at 1, hence lies below f throughout (0,1] (all poles are ≤1), and lies below f on (1,∞) by convexity. The squared product of the top a singular values is at least 16ᵃ by exterior-power spectral radius: the largest product of a absolute eigenvalues of A is at least 4ᵃ. Hence the sum of the top a Gram eigenvalues is at least 16a by AM–GM. Summing the tangent line over those a values and f≥0 over all others proves the bounds. See the [seven-factor certificate](evidence/four-kernel-gram.py) ([receipt](evidence/four-kernel-gram.log)) and [five-linear-factor certificate](evidence/four-kernel-gram-mid.py) ([receipt](evidence/four-kernel-gram-mid.log)); both use exact rational log enclosures and integer square root. The optimizer used to discover the weights is not part of the proof.

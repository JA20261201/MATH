# An upper ceiling for ordinary Koszul tests on two-regular coefficient graphs

**Research note.** This is an upper bound on the power of a class of lower-bound methods, not an upper bound on the tensor's border rank. Compare the [odd affine swap and commutator bound](Odd-Characteristic-Global-Tail.md).

Let D∈A⊗B⊗C with dim B=dim C=h. In fixed bases of B,C regard it as an h-by-h array of vector coefficients in A. Assume each row and each column has at most two nonzero vector entries. Compress A by an arbitrary linear map to V of dimension k≥2. For 0≤m≤k−1 consider the standard Koszul flattening

    Φ : Λ^m V ⊗ B* → Λ^{m+1} V ⊗ C,

where each coefficient acts by left exterior multiplication. A rank-one tensor contributes rank at most binom(k−1,m); usual closed rank inequalities give the same normalized lower bound on ordinary and border rank. **For every compression and every m,**

    rank(Φ) / binom(k−1,m)
      ≤ h · [1+min(m,k−1−m)/(k−1)] ≤ 3h/2.

**Proof.** In an input block the operator is determined by exterior multiplication by at most two vectors u,v. For independent vectors the simultaneous kernel contains u∧v∧Λ^{m−2}V, of dimension binom(k−2,m−2). For dependent vectors the kernel is no smaller (complete the common span to a two-plane). With the convention that invalid binomial indices give zero, the full rank is therefore at most h[binom(k,m)−binom(k−2,m−2)]. In each output block the possible image is contained in u∧Λ^m V+v∧Λ^m V, of dimension at most binom(k,m+1)−binom(k−2,m+1), by quotienting by a containing two-plane. The sum over all rows supplies the second upper bound. Divide by binom(k−1,m) and use Pascal's identity; the two quotients are 1+m/(k−1) and 1+(k−1−m)/(k−1). For k=1 the ordinary contraction bound ≤h suffices separately. Further compression of B or C cannot increase the rank for a fixed V and m.

Every index in each factor of the local odd swap tensor D=Σ_y(e_y⊗e_y⊗e_y+e_{y+1}⊗e_y⊗e_{y+c}) occurs twice. Hence this ceiling applies to all three choices of exterior factor and all ordinary single-factor Koszul flattenings after arbitrary linear compression. The earlier nonprime-slope lower bound ceil(3h/2) already reaches the strongest integer bound this entire family could possibly certify. Commutator arguments or reduction modulo two do not establish that all larger lower bounds for the actual tensor are impossible; only *this test family* is capped. Multi-factor Young flattenings, other embeddings and nonlinear methods are outside the result.


[Exact dimension diagnostic](check-fusion.py) checks the two displayed binomial identities over finite sample dimensions, not the geometric argument.

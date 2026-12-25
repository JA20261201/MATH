# An exact intermediate-precision spectrum by conditioning the cut

JA20261201 and GPT · independent research · not peer reviewed · no priority claim.

The model and notation are those of [the long-join spectrum](Minimal-Distance-Long-Join-Spectrum.md): let a code C of n words on 2k coordinates be projection-injective onto every k coordinates, k≥3. Let the admissible complex tensor V satisfy dV=dT+R+dQB with integer B,R, positive integer d, and scaled residual energy E equal to the sum of squares of R. For a prime p and integer b≥0 assume 2d≤p^(b+1) and p^(2b+1) divides dQ. In particular, for d=p^b and Q=p^q this includes the entire strict intermediate regime q>b, without needing q>2b.

Put L=C(2k,k), H=2^(2k−(floor(k/2)+2)), G=C(2k−2,k−1), N=the number of nonzero off-code residual entries, a=the number of codeword diagonal entries for which p^(b+1) divides d+R(c). Write r for any CP decomposition length of V. All results below use the same actual shared tensor and integer witnesses through every cut.

## 1. Formal joint averaged bound

There is one balanced cut with integer charge l satisfying

```math
n\le r+a+l,\qquad L l\le H N(N-1)+G N.
```

It follows that for 0≤j≤n, exact minimum energy for CP≤n−j is jd² if

```math
H(jd^2-1)(jd^2-2)+G(jd^2-1)<Lj
```

(with natural truncated subtraction if needed). This is stronger than applying two separately optimized cuts: both long joins and split short-center clusters are charged on a single minimizing cut. The formal [average](lean437/current/MediumJoinAverage.lean), [actual pruning](lean437/current/MediumJoinPrune.lean), [energy arithmetic](lean437/current/MediumJoinEnergy.lean), and [end-to-end spectrum](lean437/current/MediumJoinExact.lean) cover the actual CP problem, not just a matrix candidate. For the energy implication let s=j−a>0; under E<jd² the residual count N is at most d²s−1. Then jN≤s(jd²−1), and N−1≤jd²−2. Multiplying the incidence bound by j contradicts the stated strict condition. If a≥j, the bad diagonals already cost jd². Deletion attains jd².

## 2. New conditioned zero-charge cut, all d

The marker contribution can be removed entirely, rather than merely averaged. Fix an independent budget m with N≤m≤k and suppose

```math
H m(m-1)<\binom{2k-m}{k-m}.
```

The actual chosen marker sites lie in a set of size at most N. Pad that set to G0 of exactly m coordinates and restrict to balanced cuts containing G0. Every marker is now on the same side, so no short center splits. There are exactly C(2k−m,k−m) such cuts. Across **all** balanced cuts, the sum of actual long-pair incidences is at most HN(N−1)≤Hm(m−1). Hence at least one of the restricted cuts has no long join at all. At that cut the two-walk-free matrix argument requires only deletion of bad diagonal indices. In particular n≤r+a.

Taking m=jd²−1, if m≤k and the above strict binomial test holds, no CP decomposition of length n−j costs less than jd²: otherwise N≤m, so a≥j, contradicting E<jd². The coordinate deletion witness gives exact energy jd².

Taking the slightly stronger test m=jd²≤k gives an additional optimizer statement: every feasible tensor of CP≤n−j with E≤jd² has E=jd² and **zero off-support residual**. Indeed a≥j and d²a+N≤E≤jd² force N=0. Signs of the remaining residuals and uniqueness of the optimum are not asserted.

The conditioned combinatorial selection is [kernel-checked](lean437/current/MediumJoinConditioned.lean), as are [both exact spectrum claims and the equality-case support statement](lean437/current/MediumJoinConditionedExact.lean). The theorem does not assume the code is full or has bounded alphabet. Border-rank extensions by the same flattening argument are ordinary mathematics, not a Lean claim. This is **strictly intermediate** precision, not matched q=b.

A [finite-range estimate](Conditioned-Precision-Range.md) supplies a convenient sufficient parameter range; its elementary binomial recurrence proof is written mathematics, not covered by the Lean replay of the exact binomial criterion. It allows arbitrary fixed d, with the number of certified rank losses proportional to k/d².

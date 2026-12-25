# Independent audit: shadows of endpoint clusters

**Scope.** Let a finite code have words of length 2k, at least two words, and pair agreement at most s≤k−2. Fix an off-support word x. No linearity, alphabet size, or exact minimum distance is required. These are ordinary mathematical proofs, not machine-checked Lean results.

Write A_w for the coordinates where x matches w. A surviving oriented k-set S has S⊆A_u and Sᶜ⊆A_v; each endpoint is unique since k>s, and u≠v since x is not a codeword. Within an ordered cluster (u,v), let a=|A_u|−k and b=|A_v|−k. Then A_u∪A_v=[2k] and a+b=|A_u∩A_v|≤s. With mandatory B=[2k]∖A_v and free F=A_u∩A_v, its cut family is exactly S=B∪P with P⊆F, |P|=b. Its size m=C(a+b,b) equals that of the reversed cluster (v,u).

**Why distinct shadows cannot collide.** For 1≤t≤k−s−1, if two surviving k-sets S,T share a (k−t)-subset, |S∩T| and |Sᶜ∩Tᶜ| are equal and both at least k−t>s. Distinct left endpoints cannot agree with x on that common subset; likewise right endpoints. Hence their ordered endpoint pairs coincide. The (k−t)-shadows of distinct clusters are disjoint even if the endpoint pairs are reversals.

**Count the full shadow, not only mandatory-site deletions.** Define C(n,r)=0 outside 0≤r≤n. For given cluster and shadow subset U, distinguish the j missing mandatory positions. Then U has k−t−(k−b−j)=b−t+j free positions. Conversely every choice of these two sets extends to a valid cut by adding missing mandatory sites and enough free sites. Consequently its number of distinct shadow subsets is exactly
  H_t(a,b) = sum_{j=0}^t C(k−b,j) C(a+b,b−t+j).
The proposed mandatory-deletion-only bound is the j=t summand m*C(k−b,t); rebuilding the original S using U∪B is injective for this summand. These bounds compare shadow cardinality to C(2k,k−t), not C(2k,k) and not two times the same shadow. Both orientations have m members; count their shadows separately and average the lower bound per member. The sum over clusters implies the all-t bound
  |V|/C(2k,k) ≤ C(2k,k−t)/C(2k,k) divided by
  min over integers a,b≥0, a+b≤s of [H_t(a,b)+H_t(b,a)]/[2 C(a+b,b)].
Take the minimum over admissible t; this does not assert attainability of that optimum.

**Uniform one-step theorem.** For t=1 the orientation-averaged shadow weight is
  W(a,b)=k−(a+b)/2 + (b/(a+1)+a/(b+1))/2.
Indeed C(a+b,b−1)/C(a+b,b)=b/(a+1) including b=0. At fixed l=a+b the doubled ratio is (l+1)(1/(a+1)+1/(b+1))−2, minimized at balanced integers by maximizing (a+1)(b+1). At even l=2n the extra term is n/(n+1); at odd l=2n+1 it is (n+1)/(n+2). The increment of the extra term is at most 1/2 (either zero or 1/((n+1)(n+2))). Thus the minimized W is nonincreasing in l. With B(k,s)=W(floor(s/2),ceil(s/2)),
  α(x) ≤ k/[(k+1)B(k,s)]
because C(2k,k−1)/C(2k,k)=k/(k+1). Dropping the nonnegative extra term yields the original proposed α≤2k/((k+1)(k+2)) for s≤k−2.

**Worst allowed s=k−2.** The full one-step estimate simplifies to α≤2/(k+5) for odd k; for even k it gives α≤2k²/[(k+1)(k²+4k−4)]. Thus k≥2d²−5 suffices for α≤1/d² for every integer d≥2: for odd k clear, for even k we have 2d²≤k+4 and the denominator minus k²(k+4) is k²−4≥0. This improves the lead's valid threshold 2d²−3. At k=2d²−5 use non-strict α only; no strict minimizer classification follows from this estimate alone. This is a sufficient threshold for the full rank-energy spectrum under the published arithmetic modulus condition, not a proved sharp rank threshold or a result about minimum-distance full OAs. The explicit sample agreement constructions for much higher distance involve other sharper bounds; this result neither requires nor supersedes them.

**Reproduction.** check.py independently builds the subsets from bit masks and compares the *entire* shadows with the formula, explicitly checks intercluster disjointness and the alpha bound, and validates the parity identity across k=2..99. Match masks with fewer than k sites cannot be endpoints; a full mask would make x a codeword. At k=2,3 the families of remaining masks are exhaustive; at k=4 only families with at most three such masks are enumerated.

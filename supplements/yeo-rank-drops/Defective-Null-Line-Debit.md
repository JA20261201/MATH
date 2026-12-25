# Exact clipped-length debit for a defective null-line contraction

JA20261201 and GPT · Written group argument and finite exact regression. Not peer reviewed and not an unconditional local closure.

Let C=4I+A be integral and x a primitive integer vector in ker_Q(C)∩im_Q(C). Use the free quotient lattice Zⁿ/Zx and its induced integral endomorphism C'. Put G=coker C, H=<[x]>⊂G. The subgroup H is finite and cyclic because x lies in the rational image. The natural cokernel map identifies coker C' with G/H. At a prime 2, restrict to the 2-primary and free part of the integer cokernel. For any 0≤b<m write L_{b,m}(G)=log₂|2^bG/2^mG|. There is an exact identity
```
L_{b,m}(G)−L_{b,m}(G/H) = log₂ |(H∩2^bG)/(H∩2^mG)|.
```
Indeed multiplication by powers of 2 in the quotient is obtained by projecting the same subgroups of G. The induced surjection between the clipped-length groups has kernel ((H∩2^bG)+2^mG)/2^mG, identified with the displayed quotient. If o_k is the order of the image of [x] in G/2^kG, the debit is log₂(o_m/o_b). It is nonnegative and at most min(m−b,ν₂(|H|)): H is cyclic, and multiplication by 2 moves H∩2^iG into H∩2^(i+1)G, decreasing the order by at most a factor two at each step. The finite odd-order part contributes zero. This exact debit contrasts with the uniform one-free-generator payment in the earlier [semisimple quotient criterion](Null-Line-Contraction-and-Assembly.md).

If the algebraic multiplicity of the eigenvalue 0 in C is exactly one more than its geometric multiplicity g, the sole nonsimple zero Jordan block has length two. Then ker C∩im C is its terminal line. Quotienting by the primitive x spanning it turns the exceptional primary semisimple: the algebraic multiplicity drops by one while the geometric multiplicity remains g. Thus if a semisimple g class satisfies its full clipped-length bound, the defective instance is certified whenever there is an integral quotient basis such that
```
E−E' ≥ ceil(Δ/2),     Δ=L_{2,34}(G)−L_{2,34}(G/H),
```
where E'=||C'−4I||² in that basis. In particular it suffices to save ceil(min(32,ν₂(|H|))/2). When the debit is zero no positive energy saving is required. This is a descent criterion, not an assertion that all defective blocks admit a paying basis.

**Actual example.** Take C with rows (1,1,2), (0,0,2), (1,1,4), x=(1,−1,0). Then Cx=0 and C(4,0,−1)=2x, while reduction mod 2 shows that x is not in im_Z C. The quotient uses the common class of e₁,e₂ and e₃, with C' rows (1,4),(1,4). Both matrices have g=1, with algebraic zero multiplicities respectively 2 and 1. For these matrices the energy saving is 10 and the exact debit at (b,m)=(2,34) is 0; the conservative cyclic order bound is 1. This example illustrates a condition stronger than paying a fixed 16, not a counterexample to saturation.

[Exact integer Smith regression](evidence/defective-null-line.py) · [native receipt](evidence/defective-null-line.log). The script independently computes finite image orders via the index of C Zⁿ+2^kZⁿ, checking all 1,875 identities in 625 small cases.

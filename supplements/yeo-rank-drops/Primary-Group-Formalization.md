# Exact connecting-image balance for finite abelian groups: Lean verification

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed.

This companion formalizes actual finite-abelian-group maps used in [primary gluing](Primary-Glue-and-Smith-Profile.md) and [bit-resolved torsion](Bit-Resolved-Nil-Torsion.md), rather than only the integer-profile inequalities. The underlying general group facts are classical; no new priority is claimed.

Let f:A→B be a surjective additive homomorphism of finite abelian groups, K=ker f, p,t nonnegative integers. Let I_t(A)=p^t A, and L_t(A)=ker(p:I_t(A)→I_(t+1)(A)). The first module proves the exact cardinality identity
```
|L_t(A)| |I_(t+1)(A)| = |I_t(A)|.
```
It constructs the actual injection on layers induced by an injective group homomorphism, so |L_t(K)|≤|L_t(A)|; it also proves the quotient-layer inequality |L_t(B)|≤|L_t(A)| for surjective f without assuming surjectivity on torsion. Write D_t=[K∩I_t(A): I_t(K)]; this index is defined by the image of the explicit subgroup map. The exact layer-defect theorem states
```
|L_t(A)| D_(t+1) = |L_t(K)| |L_t(B)| D_t.
```

The second module constructs the connecting homomorphism δ_t:B[p^t]→K/p^tK using an actual surjective lift map. For any lift a of b it proves δ_t(b)=[p^t a] without dependence on the choice of lift; its image is precisely the natural image of K∩p^tA. It proves |im δ_t|=D_t and substitutes this into the exact adjacent-layer balance above. This is a proof about real homomorphisms and finite group cardinalities. For p=2 in a finite abelian 2-group, taking binary logarithms recovers the Smith-layer count and the signed adjacent correction from the written primary-gluing result. The identification with Smith cyclic-factor decompositions of the particular integral corrected matrix, and the matrix/energy proof, are not formalized by these modules.

The [first module](../../lean/PrimaryGroupProfile.lean) contains 18 named theorem declarations (six central axiom reports). The [connecting module](../../lean/PrimaryConnecting.lean) contains eight (three central reports). Both were independently compiled from source with warnings as errors under Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36, and Mathlib v4.37.1, commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Both passed actual leanchecker kernel replay. All nine printed transitive axiom reports contain only propext, Classical.choice, Quot.sound. See the [combined replay receipt](evidence/primary-group-connecting-lean-replay.log). The default CI now requires all nine reports.

No unrestricted q33 claim, no assertion of formal verification of the entire prior matrix theorem.

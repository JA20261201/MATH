# A critical-bit pairing certificate for q33

JA20261201 and GPT. A written deduction from the earlier [eighth-unit obstruction](Q33-Eighth-Smith-Concentration.md), not peer reviewed. This converts the existing numerical Smith constraint into a bilateral modular test; it is not a sharper universal energy bound.

For an integral square matrix C, let K_s(C) consist of the binary vectors x for which some integer lift X satisfies C X ≡ 0 mod 2^s. Define L_s=K_s(Cᵀ). The left and right spaces have dimension h_s. Put g=nullity over Q. For s≥1 there is a canonical binary pairing
```
      β_s(y,x) = (Yᵀ C X / 2^s) mod 2,   y ∈ L_s, x ∈ K_s.
```
Here both representatives satisfy the relevant congruence. Changing X by an even vector leaves the expression unchanged mod 2 because YᵀC is divisible by 2^s; the dual argument handles Y. Additivity follows by adding admissible representatives. Under integral Smith equivalence the left and right spaces transform contragrediently with respect to the matrix change: if D=P C Q, take X=Q X_D and Y=Pᵀ Y_D. For diagonal D, only the coordinates of exponent ≥s or zero can have nonzero residue in K_s and L_s. Taking representatives supported on those coordinates shows the pairing is the identity on the exponent-exactly-s coordinates and zero on the others. Consequently its right and left radicals are K_(s+1) and L_(s+1), and the induced pairing on the quotients is perfect. No symmetry or diagonalizability of C is assumed.

**Deficit certificate.** Work now in Yeo's q33 model C=4I+A with h=h_35, H=h−g, δ=16h−∥A∥². The radical need not be the rational nullspace. The reductions of the primitive integral right and left null lattices are g-dimensional subspaces in K_s,L_s for all s (use Smith bases). Set
```
   J = Σ_(s=3)^34 (h_s−h_35),       u = floor((16H−265δ−1)/128).
```
If δ>0, the induced pairing on K_35 and L_35 modulo their respective rational nullspaces has size H by H, and
```
   corank β̄_35 = h_36−g ≤ u−J,
   rank β̄_35 ≥ H−u+J.
```
Indeed the full profile charge U is exactly J + Σ_(s≥36)(h_s−g), by counting each finite valuation by levels. These are finite sums. The earlier strict inequality gives U≤u; quotienting by the rational nullspaces preserves the pairing and its rank. In particular more than u−J independent right directions modulo the primitive rational kernel that lift through 36 **exclude** a positive deficit. Constructing these directions only requires modular linear solves and binary independence, not a Smith decomposition. Conversely if J=u, the induced pairing is perfect, all critical nonrational directions fail the one-bit lift, and every higher K_s (s≥36) equals the reduction of the primitive rational kernel. For u=1, exactly one exceptional nonrational direction at level 36 forces J=0 and K_37 equal to the rational kernel; a one-unit obstruction spent below 35 cannot simultaneously survive above it. Passing this test does not construct an admissible matrix.

**Parity obstruction from a supplied identification.** No symmetry of C is necessary. Suppose a specified isomorphism S:K_35→L_35 makes (x,y)↦β_35(Sx,y) alternating. On a binary basis this requires a symmetric matrix with diagonal zero; checking the diagonal alone is insufficient unless symmetry is already known. An alternating binary form has even rank, and precomposing by S does not change the rank. Thus for odd H, positive deficit forces J+1≤u. More strongly the [joint transfer bound](Q33-Twenty-Transfer-Gap.md) gives 660δ+319V<33H, where V includes every finite excess above 35. If H is odd, the induced nonrational corank H−rank(β_35) is now odd, hence ≥1, so V≥1 and 660δ+319<33H. For δ≥1 this implies H≥31. This conditional test needs an actual alternating identification; symmetry of C does not guarantee alternation. For literally symmetric C the previous reducing-kernel obstruction is already stronger. This test does not settle H=27 for general matrices.

One way to obtain the identification without first computing either critical basis is to exhibit an integer matrix P with odd determinant such that B=Pᵀ C has zero diagonal modulo 2^36 and B+Bᵀ≡0 mod 2^36. Then CᵀP≡−PᵀC, so P sends right level-35 lifts to left level-35 lifts. On residues P is invertible; the flag dimensions agree, giving the required isomorphism. For every right lift X, Xᵀ B X≡0 mod 2^36 by expansion into diagonal and off-diagonal pairs, so the critical form is alternating. Only the resulting parity obstruction is claimed.

**Small control.** The executable [exhaustive control](evidence/cycle77-critical-pair.py) works with actual lifts, not a Smith decomposition or theorem lookup, for all 256 two-by-two matrices with entries 0,1,2,3 at s=1 and all 81 matrices with entries in {−4,0,4} at s=2. It checks invariance under all representatives modulo 2^(s+1), both radical identities, and even rank whenever the symmetric form is alternating. It checks the implementation and relevant boundary cases, not all matrices.

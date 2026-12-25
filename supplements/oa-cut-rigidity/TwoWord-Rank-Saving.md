# A full orthogonal-array rank-saving construction in the weak congruence regime

JA20261201 and GPT · Independent research, unreviewed preprint.

**Scope.** This is an actual tensor construction, not evidence from necessary flattening conditions. It does not determine the minimum rank or minimum energy, and does not settle the matched or high-precision regimes.

Let C = {(i,j,i+j,i+2j) : i,j in F_3}, with additions modulo 3. Every two coordinates determine i,j, by inspection of the nonproportional column vectors (1,0),(0,1),(1,1),(1,2). Thus C is a full strength-two index-one orthogonal array of size 9, with minimum distance 3. Its indicator T has complex CP rank exactly 9: its 2+2 flattening is a permutation matrix, and its nine coordinate products attain that lower bound.

Choose u=(0,0,0,0), v=(0,1,1,2). The mixed cube consists of (0,j,a,b) with j,a in {0,1} and b in {0,2}. The Hamming distance between u,v is 3. No other C word belongs to this cube: to satisfy the first coordinate being zero, a C word has form (0,j,j,2j), whose allowed j must be zero or one.

Fix d=8, Q=2. Define the scaled integer rank-one tensor S as

```math
S=5 e_0\otimes(e_0+3e_1)\otimes(e_0+3e_1)\otimes(e_0+3e_2).
```

Define A=T-e_u-e_v+S/d, where e_w is the coordinate tensor at the codeword w. A has an explicit CP decomposition into eight rank-one terms (seven unchanged codewords and S/d), and dA is integer. Let m=0,1,2,3 count the number of v-symbols among the three differing coordinates. Inside the cube the integer residual R is, respectively, -3,-1,-3,-1. Indeed S is 5,15,45,135 by weight, and the difference S-d times the two endpoint indicators is congruent modulo 16 to R, in all four cases. Outside the cube set R=0. Then the integer tensor

```math
B=(dA-dT-R)/(dQ)
```

satisfies A=T+QB+R/d. Grid energy is 9+3+27+1=40<64=d².

In particular this case meets the prime condition 2^{v_2(dQ)}=2d used in the general high-distance spectrum. It is a counterexample to extending the *deletion-optimal conclusion* to all full OAs at distance k+1 with that modulus alone. The high-distance theorem imposes stronger occupancy assumptions, so is unaffected.

## Infinite family of the same type

Keep Q=2 and replace 5 by a positive integer a. Select

```math
a={\rm nearestInteger}(347d/500).
```

Define R by weight as a-d, 3a-2d, 9a-6d, 27a-19d, and zero outside the cube. The differences between S-d times the two endpoint indicators and these residual values are 0, 2d, 6d, 18d respectively. These are divisible by dQ. The same eight-term decomposition and integral correction hold exactly. The energy is

```math
(a-d)^2+3(3a-2d)^2+3(9a-6d)^2+(27a-19d)^2
= (91/250)d^2 +1000(a-347d/500)^2.
```

Since the rounding error is at most 1/2, this is strictly less than d² whenever d>=20. At d=16 the chosen a=11 gives E=104<256. Together with d=8 above, the conclusion holds for every dyadic d>=8; for those d the stated prime condition still holds. We make no assertion about the actual rank being exactly 8 or this construction being optimal, and no priority claim.

The arithmetic identity is coefficient comparison, so the rounding estimate is rigorous, not a statistical inference. The accompanying exact script checks all 81 tensor entries, the coordinate product decomposition and integer correction, including samples from the infinite family.


**Actual formal verification.** [LowCongruenceWitness.lean](lean437/current/LowCongruenceWitness.lean) proves the OLS3 full array of code size 9 and an actual complex tensor with integral grid representative, integral lift and residual, energy exactly 40 and a genuine CP decomposition of length 8 at d=8,Q=2. All 81 grid coordinates and the exact finite residual cost are checked in Lean's kernel; the tensor factorization is verified, not inferred from a matrix rank test. [Replay](lean437/evidence/low-congruence-replay.log). This refutes the universal 64-energy first-loss lower bound in this precision regime, but does not identify the exact minimum. The infinite family and general positional construction remain written proofs.

[Exact verification script](new-evidence/verify-two-word.py) ([receipt](new-evidence/two-word-check.log)).

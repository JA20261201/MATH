# OLS3 at d = Q = 2: a six-term energy-five point

## Result
Use coordinates a, b, c, e in {0,1,2}; T = 1 if c = a + b and e = 2a + b modulo 3, and 0 otherwise. Enumerate cells in the order i = 27a + 9b + 3c + e. Define an integer tensor X as the sum of the six fourfold product tensors below. Each block of three digits gives the integer entries of one of the four factor vectors, in coordinate order 0, 1, 2.

| Term | a | b | c | e |
| --- | --- | --- | --- | --- |
| 1 | 120 | 010 | 001 | 121 |
| 2 | 320 | 012 | 111 | 021 |
| 3 | 120 | 112 | 310 | 001 |
| 4 | 001 | 001 | 112 | 210 |
| 5 | 023 | 121 | 102 | 210 |
| 6 | 121 | 120 | 100 | 211 |

Let R be +1 on positions {1, 5, 15, 56, 76} and zero elsewhere. Then X = 2T + R + 4B with integral B, verified directly on every coordinate, and ∥R∥² = 5. A six by six minor of the ab | ce flattening, on 0-based rows (0,1,2,3,4,8) and columns (0,1,2,3,5,6), is exactly 128. Thus the ordinary complex CP rank and the complex border rank of this particular X both equal six, not just at most six. This upper bound is constructive, does not need the search or any unrestricted lower-bound result, and improves F₃(2,2) ≤ 6 to F₃(2,2) ≤ 5 in the arithmetic model. The simultaneous [exact-four theorem](Matched-Third-Loss-Exact-Four.md) supersedes this upper bound for unrestricted complex CP. This witness matters because its coefficients are integers. Together with the earlier separate six-orbit mod-4 exclusion, the threshold is precisely 5 among six-term decompositions whose summands are 2-integral rank-one products. This last sharpness assertion uses that previous computer-assisted result. No novelty claim is made. The [Lean 4.37.1 module](lean437/current/OA11Energy5.lean) checks all 81 grid coordinates, the squared energy, selected determinant and normalized rational product representation. The earlier restricted lower bound remains written plus exact computation.

The odd directions showing overlap, in binary mask notation (1 = {0}, 2 = {1}, 4 = {2}): (1,2,4,5), (1,2,7,4), (1,3,3,4), (4,4,3,2), (4,5,1,2), (5,1,1,6). On support orbit [1,5,15,56,76] the mod-4 cut filter returned 109 allowable product directions. We used XOR matching and linear first-order lifts, then generated the integer entries above. The independent arithmetic replay is the certificate, not these enumeration timings or heuristics.


Run `python3 supplements/oa-cut-rigidity/new-evidence/check_energy5_integral.py` for independent integer and rational arithmetic replay.

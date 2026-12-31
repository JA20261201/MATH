# Sharp central-weight criterion for adaptive dyadic star decompositions

**JA20261201 and GPT · Research note, 28 December 2026.** Written proof. Extension of the existing adaptive-star obstruction in Unscaled-Rank-Saving.md. Reviewed internally; not a Lean certificate, not peer reviewed, and no claim of literature priority.

## Statement

Let the integer r≥3 be fixed. Work in integral diagonal coordinates, with standard basis e_0,...,e_r, and fix nonzero rational weights d_0,...,d_r with |d_i|∈2^Z for every leaf i≥1. Put T=Σ_(i=0)^r d_i e_i^{⊗3}, Q=2^q and t=Q^(1/r).

An admissible adaptive common-star decomposition means a real tensor A, symmetric in its first two slots, that is a sum of at most r products. For each product the first and second factors have supports contained in the *same* pair {0,i}, i≥1. The products' factors and slopes may change arbitrarily with q and initially may be complex; the output vectors are arbitrary. No hypotheses on primitive factor heights, fixed polynomial interpolation, or equality of the two input vectors are imposed.

The critical budgets are

```math
A=T+QB+E,\quad B\in\mathbb Z^{(r+1)^3},\quad
PA\in\mathbb Z^{(r+1)^3},\quad
P=2^p,\quad 0\le p\le q,\quad p\le 2q/r+O(1),
```
```math
\|B\|_\infty=O(t),\qquad \|E\|_\infty=O(t^{-1}).
```

All implied constants are independent of q. The following are equivalent:

1. The critical budgets admit an adaptive common-star decomposition on any unbounded sequence of integer precisions q.
2. The center satisfies
```math
\boxed{\frac{d_0}{(r-1)!}\in\mathbb Z[1/2].}
```
3. The critical budgets admit an explicit common-star decomposition for every sufficiently large integer q.

The construction in (3) has complex CP rank and complex border rank both exactly r. The negative assertion concerns actual common-star decompositions, not unrestricted CP or border rank competitors.

This improves the previous all-dyadic-unit obstruction, which showed impossibility for r≥4 when the center is itself a dyadic unit: the new statement determines *exactly* which rational center weights permit the optimal grid.

## 1. Reduction to arithmetic

We may increase p to max(p,ceil(2q/r)) without sacrificing grid integrality; this remains ≤q for sufficiently large q and gives P≍t². We use the established normalization theorem in [Automatic-Sparse-Inputs.md, Theorem A](https://github.com/JA20261201/MATH/blob/203e3dcf74834f926200a66da1bdf303113fd655/supplements/unscaled-rank-saving/Automatic-Sparse-Inputs.md). Each diagonal leaf entry is nonzero modulo Q for large q, so there is exactly one product incident to each leaf. Theorem A shows that this adaptive class automatically has the balanced primitive form
```math
 A=\sum_{i=1}^r(n_i e_i+c_i e_0)^{\otimes2}\otimes Y_i,\quad
 n_i>0,\quad n_i\asymp t,\quad \gcd(n_i,c_i)=1,\quad
 1\le |c_i|=O(1).
```
In particular the bounded coefficients assumption is a conclusion, not an additional restriction on the proposed competing decompositions.

By the proof of [Unscaled-Rank-Saving.md, §5, Theorem 4](https://github.com/JA20261201/MATH/blob/203e3dcf74834f926200a66da1bdf303113fd655/Unscaled-Rank-Saving.md#adaptive-star-obstruction), pass to a subsequence so there are fixed nonzero integers h_i,J, fixed integers C_i=c_i²u_i, and a fixed power of two ρ=P^r/Q², with
```math
 n_i=\sqrt{P|d_i/h_i|}+O(1),\qquad
 \sum_i\frac{C_i}{n_i}=\frac{J}{\prod_i n_i},\qquad
 J^2\prod_i|h_i|=\rho\,d_0^2\prod_i|d_i|.
 \tag{1}
```
For clarity, h_i are the integer grid numerators in the private output slice, whose diagonal entries satisfy n_i²h_i=P d_i+O(t); c_i²u_i are fixed bounded integers from the central output equation. Its numerator J is asymptotic to d_0∏n_i/Q and is therefore bounded and nonzero. These are exact consequences of the existing theorem and its proof, not an assumed form of the interpolation nodes. No C_i can be zero: clearing all denominators in (1) would make n_i divide the fixed nonzero integer J if C_i=0, contrary to n_i→∞.

## 2. All slopes belong to one rational square class

The following argument does not require the leaves to be dyadic units. Fix the parity of p on a subsequence, and set x=2^{floor(p/2)}. The first relation in (1) writes
```math
 n_i=\alpha_i\gamma_s x+O(1),
```
where α_i is positive rational, γ_s=√s for a positive squarefree integer s, and s indexes a finite collection of distinct square classes (including s=1 when present). Choose one positive integer M clearing the denominators of all α_i. Set y_s=floor(γ_s x). Then, after a further subsequence,
```math
 M n_i=a_i y_s+b_i
 \tag{2}
```
with a_i=M α_i a positive integer and b_i a fixed integer. Indeed the integer difference M n_i−a_i y_s is uniformly bounded.

For each class put
```math
 F_s(Y)=\sum_{i\text{ in class }s}\frac{M C_i}{a_iY+b_i}.
```
No F_s can vanish identically: otherwise omit all its summands in (1) and clear denominators, forcing n_i|J for every omitted index. A nonzero F_s has an order k_s at infinity between 1 and the size of its class, by writing the sum over a product of its linear denominators.

Suppose more than one class occurs. Let m=min_s k_s, necessarily m<r. Expand
```math
 F_s(Y)=f_s Y^{-k_s}+g_sY^{-k_s-1}+O(Y^{-k_s-2})
 \quad (f_s\in\mathbb Q^\times,\ g_s\in\mathbb Q).
```
Since the right hand side of (1) is O(x^(-r)), cancellation at order x^(-m) gives
```math
 \sum_{k_s=m} f_s\gamma_s^{-m}=0.
```
At least two classes attain m. Also m is even: if it were odd, each γ_s^{-m} would be a nonzero rational multiple of √s, and the distinct squarefree radicals (including 1) are linearly independent over Q. This elementary independence follows, for example, from the distinct sign characters of the multiquadratic extension generated by the square roots of the primes dividing the s. Therefore m≥2, and r≥2m≥m+2.

Writing δ_s=y_s−γ_sx, comparison at the next order x^(-m-1) gives
```math
 \beta+\sum_{k_s=m}(-m f_s\gamma_s^{-m-1})\delta_s=O(x^{-1}),
 \tag{3}
```
where β is fixed algebraic, including contributions of the classes of order m+1. For s=1, δ_s=0. At least one class with k_s=m is irrational.

We use Schlickewei's S-adic Subspace Theorem, in the same form as [the earlier Theorem 5](https://github.com/JA20261201/MATH/blob/203e3dcf74834f926200a66da1bdf303113fd655/Unscaled-Rank-Saving.md#adaptive-star-obstruction); reference: J. H. Evertse, [The p-adic Subspace Theorem, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). In the standard formulation, a primitive integer vector whose product of absolute values of independent algebraic linear forms at each place in a fixed finite set S (including infinity) is less than the inverse of a positive power of its height lies in finitely many proper rational linear subspaces. The cited theorem is a classical existence theorem; this application is ineffective in q.

Use S={∞,2} and the primitive integer vector V=(x,y_s : s irrational and k_s=m,1), of height comparable to x. At the real place take the independent linear forms x, the final coordinate, the left side of (3) homogenized by the final coordinate, and all but one of the forms y_s−γ_s x. Omit an error form whose coefficient in (3) is nonzero. This system is independent by construction. Their product is O(1), because the homogenized left side of (3) is O(1/x) and every retained error form is O(1). At the prime 2 use the coordinate forms; their 2-adic product is at most |x|_2=x^(-1). Thus the combined product is O(x^(-1)), less than height(V)^(-1/2) for all sufficiently large vectors.

The theorem places these vectors in a finite union of proper rational linear subspaces. One nonzero rational linear relation holds along an infinite subsequence:
```math
 A x+\sum B_s y_s+C=0.
```
Dividing by x and taking the limit gives A+Σ B_s γ_s=0. Squarefree radical independence gives A=B_s=0, and the original relation gives C=0, a contradiction. Consequently all slopes in (2) belong to a single rational square class.

## 3. Odd-prime packing forces the factorial

There is now just one parameter y. Pass to a fixed residue y_0 of y modulo M, and put X=(y−y_0)/M. Equation (2) becomes
```math
 n_i=a_i X+b_i',\quad a_i\in\mathbb Z_{>0},\quad b_i'\in\mathbb Z.
```
From a_i=M α_i and the definition of the slopes, |h_i|a_i²/|d_i| is one positive rational constant, independent of i. Clearing the second relation in (1) gives the polynomial identity
```math
 J=\sum_i C_i\prod_{j\ne i}(a_j X+b_j').
 \tag{4}
```
This holds identically because it holds at infinitely many integer values of X tending to infinity. Put θ_i=−b_i'/a_i. All θ_i are distinct: if two linear factors shared a root, the right side of (4) would be zero at that root, contradicting J≠0.

Fix an odd prime ℓ. Let e_i=v_ℓ(a_i), m_ℓ=max_i e_i, D=Σ_i(m_ℓ−e_i), and z_i=ℓ^(m_ℓ)θ_i∈Z_ℓ. Evaluate (4) at θ_i to obtain
```math
 v_\ell(J)=v_\ell(C_i)+\sum_{j\ne i} e_j-(r-1)m_\ell
       +\sum_{j\ne i}v_\ell(z_i-z_j).
```
Hence every residue-clustering potential
```math
 S_i=\sum_{j\ne i}v_\ell(z_i-z_j)
```
is at most v_ℓ(J)+D, since v_ℓ(C_i) and m_ℓ−e_i are nonnegative integers.

Here is an elementary packing lower bound. Choose a residue class mod ℓ containing the most of the r points z_i, and repeatedly choose the most populated refinement mod ℓ^(k+1). If N_k is the number of points in the chosen class mod ℓ^k, then N_k≥ceil(r/ℓ^k). The points are distinct, so the nested choices eventually single out one fixed index i. For that i, collecting the valuations by depth gives
```math
 S_i=\sum_{k\ge1}(N_k-1)
 \ge\sum_{k\ge1}\left\lfloor\frac{r-1}{\ell^k}\right\rfloor
 =v_\ell((r-1)!).
 \tag{5}
```
This argument uses only the branching of residue classes, not a finite search or p-ordering theorem.

Since the leaf weights are dyadic units, |h_i|a_i²/|d_i| being constant implies that v_ℓ(h_i)+2e_i=κ_ℓ is independent of i. Every h_i is a nonzero integer; at an index with e_i=m_ℓ this gives κ_ℓ≥2m_ℓ. Taking the ℓ-adic valuation of the third relation in (1), and using the facts that ρ is a power of two and every d_i for i≥1 has ℓ-adic valuation zero, yields
```math
 \begin{aligned}
 v_\ell(d_0)
 &=v_\ell(J)+\tfrac12\sum_i v_\ell(h_i)\\
 &=v_\ell(J)+r\kappa_\ell/2-\sum_i e_i\\
 &\ge v_\ell(J)+D\\
 &\ge v_\ell((r-1)!).
 \end{aligned}
```
This applies to every odd prime, even those larger than r−1, and says exactly that d_0/(r−1)! is dyadic.

## 4. Explicit converse at every sufficiently large precision

Assume d_0/(r−1)!∈Z[1/2]. Choose consecutive nodes b_i=i−1 for 1≤i≤r, and define
```math
 \lambda_i=\frac{(-1)^{r-i}}{(i-1)!(r-i)!},\qquad w_i=d_0\lambda_i,
```
```math
 S_i(z)=\sum_{h=0}^{r+1} b_i^h z^{r+1-h},
 \qquad X_i=(z-b_i)e_i+e_0,\qquad
 Y_i=d_i e_i+w_i S_i(z)e_0 .
```
All w_i are dyadic: w_i is d_0/(r−1)! multiplied by a signed binomial coefficient. The standard Lagrange interpolation identities are Σ_i w_i b_i^h=0 for 0≤h<r−1 and Σ_i w_i b_i^(r−1)=d_0.

Set U(z)=Σ_i X_i⊗X_i⊗Y_i. Multiplying (z−b_i)S_i(z)=z^(r+2)−b_i^(r+2) and applying those moment identities gives exactly (cf. the existing [§2 polynomial identity](https://github.com/JA20261201/MATH/blob/203e3dcf74834f926200a66da1bdf303113fd655/Unscaled-Rank-Saving.md)):
```math
 U(z)=L_0+zL_1+z^2 T+z^{r+2}(H_0+zH_1),
```
where L_0,L_1,H_0,H_1 are fixed dyadic tensors. The two high-degree tensors are explicitly
```math
 H_0=\sum_i w_i(e_0\otimes e_i+e_i\otimes e_0-b_i e_i\otimes e_i)\otimes e_0,\quad
 H_1=\sum_i w_i e_i\otimes e_i\otimes e_0.
```
Fix an integer a≥0 so that multiplying every coefficient tensor by 2^a makes it integral. For every integer q choose z=2^{ceil((q+a)/r)}. Define
```math
 A=z^{-2}U(z),\quad B=(z^r/Q)(H_0+zH_1),\quad
 E=z^{-2}(L_0+zL_1),\quad P=2^a z^2.
```
The exact expansion proves A=T+QB+E. Since 2^a divides z^r/Q, B is integral. Also PA=2^a U(z) is integral. Since z≍Q^(1/r) and all coefficient tensors are fixed, the height is O(t), error O(1/t), and p=a+2 ceil((q+a)/r)=2q/r+O(1). For r≥3 this is at most q for all sufficiently large integers q, so P divides Q as required.

The displayed decomposition has r products. It has first-mode flattening rank r for large q: the vectors X_i have independent private nonzero coordinates, and so do the second-and-third-slot vectors X_i⊗Y_i (their respective coordinates (i,i) equal (z−b_i)d_i, nonzero). Therefore rank and border rank are both at least r by flattening, and at most r by the explicit CP decomposition. This proves the converse and the equivalence.

## 5. Positive and negative examples

With leaf weights all 1:

| r | Odd part of (r−1)! | Smallest positive odd feasible integer center | Center 1 |
|---|---:|---:|---|
| 3 | 1 | 1 | feasible |
| 4 | 3 | 3 | impossible |
| 7 | 45 | 45 | impossible |
| 15 | 42567525 | 42567525 | impossible |

For r=4, center 3 is feasible at the critical grid for every sufficiently large q but center 1 and 2 are impossible even along any unbounded subsequence. For r=7, center 45 is feasible while every dyadic unit center is impossible. More generally feasibility permits exactly the nonzero dyadic multiples of the odd part of (r−1)! for these fixed leaves. It is a criterion for the original target coefficient, not a claim that one can freely change the target.

## Scope and validation

The source assumptions are integral diagonal coordinates and actual common-star decompositions in the two symmetric input slots, no initial height restriction on primitive slopes. For a fixed rational diagonal basis one must handle the change of lattice separately; a dyadic denominator change such as the Walsh transport in the cited paper preserves the relevant asymptotic exponents. The existing Automatic-Sparse-Inputs Theorem B also reduces arbitrary two-sparse support graphs with bounded primitive factor height to a common star, but changing the center can change the hypotheses on its leaves.

The proof uses two established results in the repository (automatic normalization and balanced-star arithmetic rigidity) and the classical S-adic Subspace Theorem. It does not claim a global optimal grid result for general dense CP, general border-rank competitors, arbitrary rational leaf weights, or an effective impossibility onset. Formalization of the S-adic input and the reduction remains outstanding; this is a written result, separate from older verified Lean packages. No external novelty claim is made.



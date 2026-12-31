# Mixed-prime rank-six lifts of the weighted ternary pencil

**JA20261201 and GPT · Research note, 30 December 2026. Written theorem with a small Lean-checked algebraic layer; not peer reviewed.** This continues the [weighted-pencil theorem at the frozen Cycle 20 commit](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/oa-cut-rigidity/Cycle20-Weighted-Pencil.md). It does not assert priority, or solve the unrestricted orthogonal-array error problem.

**中文摘要。** 对加权三元笔，先前精确分类要求九个权都与模数互素。这里允许非单位和零，甚至允许在素数 2 处全是“顺向”项、在素数 3 处全是“逆向”项。每个素数幂上只需对角权是单位，且顺、逆两组三项至少有一整组是单位。判别结果：每个素数幂下，两个乘积相等，或者某一整组三项全部为零，当且仅当存在一个复普通秩六的**整数提升**。其余情形所有提升的复边界秩至少七，且七可达。最重要的是“各素数都允许”真的能由同一个整数张量实现，而不是仅仅在各素数上有不同的解。

## Statement

Work in three copies of the free module with basis indexed by numbers 0,1,2, and an output with two distinguished basis vectors φ, ψ (additional zero coordinates are harmless). Subscripts on letters are cyclic modulo 3. Let

    D_i = e_i ⊗ e_i ⊗ e_i,
    E_i = e_i ⊗ e_{i+1} ⊗ e_{i−1},
    O_i = e_i ⊗ e_{i−1} ⊗ e_{i+1},
    T   = φ ⊗ Σ_i d_i D_i + ψ ⊗ Σ_i (b_i E_i + c_i O_i),
    B = b_0 b_1 b_2,   C = c_0 c_1 c_2,   Δ = B−C.

The weights are integers. Fix Q≥2; by a lift we mean **any** integer four-tensor X≡T mod Q entrywise, not only a pencil with the same support. R and BR denote ordinary CP and border ranks over the complex numbers. Suppose

    gcd(Q,d_0 d_1 d_2)=1,      gcd(Q,B,C)=1.

The second hypothesis means: at every prime factor p of Q, either all three b's or all three c's are p-units. The chosen orientation need not be the same at different primes.

**Theorem.** For each exact prime-power factor q=p^ν of Q, test

    (i)    B≡C  (mod q), or
    (ii)   c_0≡c_1≡c_2≡0 (mod q), or
    (iii)  b_0≡b_1≡b_2≡0 (mod q).

If every local test passes, min_X R(X)=min_X BR(X)=6. Otherwise both minima are 7. No coefficient or height bound is imposed on X. An integer lift of complex ordinary rank 6 need not have a six-term decomposition over the integers or rationals. Here Q is the **actual congruence modulus** (not the half-modulus in an earlier signed-example normalization).

## 1. A bad prime power excludes all six-term limits

Fix q=p^ν exactly dividing Q and assume, after interchanging the second and third ordinary slots if necessary, that all b_i are p-units. Set R_p=Z localized away from p. For each of the three pairs of ordinary slots, choose the six columns of its balanced flattening indexed by the omitted letter and either φ or ψ. At T choose the three diagonal pair rows and the three pair projections of E_i. The resulting determinant is ±(∏d_i)B, a p-unit, so each such flattening has rank at least 6 at every lift. This already supplies the universal lower bound 6.

Suppose BR(X)≤6 for an integral lift X. Those columns now span the entire corresponding pair image over Q. Gaussian elimination using their invertible 6-by-6 pivot over R_p gives the three image equations with an identity on the other three coordinates. All coefficients agree with the same normalization at T mod q, since the pivot determinant is a unit. Multiplying a normalized equation by the corresponding unit b_i is harmless. Pull the three pairs' equations back to the 27-dimensional space on the ordinary slots. If z is any R_p-valued solution of the exact equations at X, its entries obey the following graph equations modulo q:

For each i,j, the triples E_i and O_j agree in exactly one slot k. In both triples replace their shared coordinate k by the same arbitrary letter u. Call the resulting two words P,N, respectively. Then

    b_i z_N − c_j z_P ≡ 0 (mod q).                                (1)

Indeed the pair columns at T consist of diagonal basis vectors, and weighted pairs b_i e_{proj E_i}+c_j e_{proj O_j} on disjoint two-element supports. Thus these are intrinsic congruences for the actual image kernel of an arbitrary lift.

* On each of the six multisets {a,a,b}, a≠b, the three permutations and (1) form a triangle. Its 3-by-3 determinant is ±Δ. Precisely, ordering the three columns lexically and the three edges by (i,j), the signs for 001,002,011,022,112,122 are +,+,−,−,+,−. Each determinant has exactly two monomials: one uses every b_i once and the other every c_i once, with opposite signs. The supplied script verifies this over symbolic labels, not by sampling coefficients. The componentwise adjugate therefore implies Δ z_P≡0 mod q at every two-equal word. If q does not divide Δ, these 18 coordinates vanish modulo p: writing v_p(Δ)=a<ν gives p^(ν-a)|z_P over R_p. No c_i was inverted.
* On the six distinct-letter words (a K_3,3), the equations are b_i z_{O_j}≡c_j z_{E_i} mod q for every i,j. If some c_j has valuation t<ν, comparing its three incident edges yields z_{E_i}/b_i≡z_{E_0}/b_0 mod p^(ν-t). Thus all three even coordinates are determined by a single scalar modulo p. All three odd coordinates are then determined by the edges from E_0, including when their c_j is divisible by p. This retains information lost by reducing first modulo p when every c_i is a nonunit.
* The three equal-letter coordinates are free for purposes of this bound.

If q fails all tests, at most four independent parameters (one scalar and three diagonals) can survive in the reduction of the exact R_p-kernel. This kernel K is a free saturated submodule of R_p^27: if px maps to zero, so does x, since the target is torsion-free. Consequently K/pK injects into the ambient F_p^27; its dimension equals the rational, hence complex, dimension of the actual intersection of the three pulled-back pair spaces. That dimension is ≤4.

For clarity, BR≤6 with the three saturated rank-six cuts would instead require dimension ≥6. Approximate by tensors with six decomposable terms: a surviving unit minor in each cut forces the six corresponding products in that pair to be independent. Their six triple products are independent as well and span a six-plane lying in all three pulled-back images. Pass to a Grassmannian limit. The pair images converge at the fixed-rank point and incidence is closed, so the limiting six-plane would be in the very intersection just bounded by four. The contradiction is valid for all lifts without requiring their decomposition fields to reduce modulo p. The universal seven-term upper bound is the known Cycle 20 complex decomposition for a pencil with nine nonzero weights, applied to any choice of nonzero integer representatives of the nine classes. This proves the answer at any modulus with a bad prime power.

### Independent algebraic re-derivation

For R = Z/p^ν Z, with the b_i units, write J = (c_0,c_1,c_2) ⊂ R. Eliminate the two unit pivots in each triangle and use q_i = z_(E_i)/b_i in the distinct-letter component. The three isolated coordinates, q_0, six triangle parameters and the differences q_i − q_0 (i = 1,2) give the exact decomposition

    ker(G(T) mod p^ν) ≅ R^4 ⊕ Ann_R(B−C)^6 ⊕ Ann_R(J)^2.

Here G(T) is the graph equation matrix from (1). The dimension of the **image of reduction** of this kernel modulo p, not the kernel formed directly modulo p, is 4 + 6·1_(B=C) + 2·1_(J=0); the two indicators cannot both be one under the unit hypothesis. This gives 4, 10, or 6, respectively. For instance, b=(1,1,1), c=(2,4,4) gives minimum 6 at Q=2 and 7 at Q=4, despite the directly reduced modulo-2 kernel having dimension six. In the characteristic-zero closure step one may alternatively multiply each 22-minor of the polynomial Cramer-constraint matrix by the product of the three chart determinants; these polynomials vanish on rank-at-most-six tensors and hence on their closure. This independently establishes the same border-rank obstruction.

## 2. An integral algebra connecting the two local types

A CRT gluing of two arbitrary complex tensor decompositions is *not* justified: their coefficients may not even admit reduction. Instead glue integral multiplication tables. For an integer λ put s=1−λ. Let A_λ be free of rank three over Z on 1,x,y, with 1 the unit and commutative multiplication

    xy = λ²,    x² = −λs + sx + λy,   y² = −λs + λx + sy.         (2)

This multiplication is associative by bilinearity: the only nontrivial monomial checks are (x²)y=x(xy)=λ²x and x(y²)=(xy)y=λ²y. Equivalently the companion Lean file proves associativity for *all* integer triples. The endpoints are

* λ=1: x²=y, xy=1, y²=x, so A_1=Z[t]/(t³−1) via x=t,y=t²;
* λ=0: x²=x, y²=y, xy=0, so A_0=Z³ with ε_0=1−x−y, ε_1=x, ε_2=y pairwise orthogonal idempotents summing to 1.

Over C let v=x−y. Then v²=x+y−2λ and v³=(1−4λ)v, and x=(v²+2λ+v)/2, y=(v²+2λ−v)/2. Thus the algebra is generated by v and is C[v]/(v(v²−(1−4λ))). Its three roots are distinct for **every integer** λ. Consequently any scalar tensor of the form W_ijk=ℓ(f_i g_j h_k), with integer coefficients in A_λ and an integral linear functional ℓ, has ordinary complex CP rank ≤3: pass to its three complex characters and apply the three scalar weights of the functional on primitive idempotents. This argument does not divide by 2 or 3 over the residue rings; the diagonalization is used only *after* an integral tensor has been made. In particular it includes p=2 and p=3.

## 3. Simultaneous lift when all local tests pass

For each q=p^ν∥Q prepare a small table of λ, f_i,g_j,h_k,ℓ and a_i modulo q in the basis 1,x,y:

**Balanced type (i).** Here both chiral triples consist of units, since at least one does and B=C in Z/q. Take λ=1 and let h_k=t^k, where t^0=1,t^1=x,t²=y. Write r_i=b_i/c_i, v_0=1, v_2=r_1, v_1=r_0r_1, u_i=b_i/v_{i+1}. Since r_0r_1r_2=1, we have v_{i+1}/v_{i−1}=r_i. Choose

    f_i=u_i t^i,  g_j=v_j t^j,  h_k=t^k,  ℓ=[t^0],  a_i=u_i v_i.

The tensor ℓ(f_i g_j h_k) is supported on i+j+k=0 in F_3: these triples are exactly D_i,E_i,O_i. Its weights there are a_i,b_i,c_i respectively.

**Sparse types.** Use λ=0 and ε_i above. For type (ii) take

    f_i=b_i ε_i,  g_j=ε_{j−1}, h_k=ε_{k+1},  a_i=0.

Take ℓ(ε_i)=1 for all three i, i.e. ℓ(1,x,y)=(3,1,1). Then ℓ(f_i g_j h_k) is supported on E_i with the prescribed b_i, zero elsewhere. For type (iii) use f_i=c_i ε_i, g_j=ε_{j+1}, h_k=ε_{k−1}; its support is the O_i with c_i.

Finally choose integers λ, all coordinates of all f,g,h, all three values ℓ(1,x,y), and all a_i **coefficientwise by CRT**, meeting the local choices. The table (2) is polynomial in λ, so multiplication, evaluation by ℓ, and reduction commute. The single integer tensor

    X = Σ_i (d_i φ−a_i ψ)⊗D_i + ψ⊗(ℓ(f_i g_j h_k))_ijk

therefore agrees with T at *every* coordinate modulo Q. The first sum uses three decomposable terms, and the single complex algebra of §2 decomposes the second into three. This proves the required upper bound 6 even when different prime powers demand different branches. Section 1 supplied the lower bound 6.

## 4. A genuine mixed CRT example

Let Q=6, d_i=b_i=1, c_i=3 for all i. Mod 2 the balanced type applies; mod 3 the E-only sparse type applies. Globally B=1, C=27 are *not* congruent mod 6 and the c_i are *not* all zero there. A global nonzero, support-preserving product-balance argument cannot account for this example.

Here λ=3, t=(1,x,y), ε=(1−x−y,x,y). Set f_i=3t_i−2ε_i, g_j=3t_j−2ε_{j−1}, h_k=3t_k−2ε_{k+1}; the symbol t_i denotes the i-th entry of the listed basis triple, not a power in A_3. Take ℓ(1,x,y)=(3,4,4) and a_i=3. In §2's global decomposition use v=z, z∈{0,√−11,−√−11}, substituting x=(z²+6+z)/2, y=(z²+6−z)/2. The three scalar weights are respectively 23/11, 5/11, 5/11: this follows from ℓ(1)=3, ℓ(v)=0, ℓ(v²)=−10. Consequently an explicit six-simple-tensor formula is

    (φ−3ψ)⊗Σ_i D_i  +  ψ⊗Σ_z α_z (f_i(z))_i ⊗ (g_j(z))_j ⊗ (h_k(z))_k.

The displayed factors live over C, but the assembled tensor is integral. The checker computes its two complete slices and matches all 54 coefficients modulo 6; its three balanced cut ranks are six over Q. If embedded into three output letters, the additional 27 coordinates are identically zero.

## 5. Reproduction and limits

Run <code>python3 -IB check_weighted_crt.py</code>. No network or dependencies. The program independently reconstructs the six oriented triangle determinants; obtains reduction dimensions of local graph kernels by row/column elimination over Z/p^ν in **372** cases (327 bad give 4, 10 sparse give 6, 35 balanced give 10); glues **135** mixed configurations across Q=6, 36, 360 including switches of the surviving chirality; and checks all lift congruences and rational balanced-cut ranks. It also checks the literal Q=6 example separately. These tests are diagnostics, not an exhaustive proof over all lifts. The upper bound is over C, not an integral decomposition claim.

<code>Cycle21WeightedCRT.lean</code> uses Std only, Lean 4.37.1. Its 13 named declarations certify integer algebra associativity/linearity/commutativity/unit, the generator square/cubic and integer root separation, both endpoint multiplication tables, two scalar CRT interpolation congruences, a unit-divisibility consequence, and the cyclic determinant identity. The full theorem (actual image lifts, saturation, complex border closure, general CRT assembly and complex rank bound) is a **written proof, not an end-to-end Lean formalization**. No general conclusion here covers primes where a diagonal coefficient fails to be a unit or both chiral products fail to be units simultaneously. Nothing here concerns the entire small-error ball, full higher-alphabet arrays, or arithmetical priority.


## 6. Relation to earlier work and independent review

The three ordinary-slot tensors D, E, O are classical three-qutrit orbit coordinates, explicitly displayed by Di Trani, de Graaf and Marrani in [Classification of real and complex 3-qutrit states, §7.1 (2023)](https://arxiv.org/html/2305.01270#S7.SS1). The general multigraded incidence technique belongs to the established [border-apolarity framework of Buczyńska and Buczyński (2019/2021)](https://arxiv.org/abs/1910.01944). Neither the underlying coordinate family nor that general method is claimed as new. The specific contribution here is the single-copy, all-integer-lifts six/seven classification over a mixed modulus, and simultaneous integer CRT construction in a generically split three-dimensional algebra.

Related recent arithmetic tensor work includes [Sheshadri (1 December 2026)](https://arxiv.org/abs/2612.00999) on asymptotic rank and integral descent over rings, [OpenAI, Arithmetic tensor geometry (11 December 2026)](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) on arithmetic tensor comparisons and wire cost, and [Ganz (17 December 2026)](https://hexagonmath.org/2612.03148v1) on ranks of fixed arrays over subrings. [Pullagurla (14 December 2026)](https://zenodo.org/records/25181257) also treats double-error CP questions and CRT constructions for other target families. These works do not supply the specific weighted four-slot prime-power six/seven criterion proved here; no claim is made about inventing the double-error framework or CRT constructions generally. A targeted comparison on arXiv, certXiv, Hexagon, and the public research repositories on 30 December did not identify the same mixed-modulus criterion; this is a bounded search observation, not a claim of priority or exhaustive literature coverage.

An independent AI mathematical review rederived the full theorem, including the polynomial closed-locus test, the exact local kernel splitting above, both sparse orientations and the CRT construction. It independently checked all 1,343 admissible pairs of local weight triples at moduli 2, 3, and 4, and an explicit (Q=60) example with both sparse orientations and a balanced factor. The companion checked-in script reproduces the original diagnostics and a second literal mixed-modulus example. This is not human peer review. The Lean scope remains the thirteen algebraic declarations in §5.

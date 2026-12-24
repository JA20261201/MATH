# Discrete structural reductions and an obstruction for Yeo's rank-drop problem

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Standalone written proofs, independently audited, not a Lean theorem or a new general conjecture proof. The dimension/deficit reductions concern **strongly connected support**, not arbitrary interactions between SCCs. The rounded-tail obstruction below rules out one tempting extension argument. The independently proven unrestricted d=4 saturation threshold q≥37 is separate.

## 1. Model and notation

Let b≥1 be an integer, d=2^b, q≥1, N=2^{b+q}, and t=ceil(q/b). Let A be an integral n×n matrix and C=dI+A. Let E=||A||_F². Write h for the number of Smith factors of C divisible by N, counting zero factors. As in [Yeo Lemma 4](https://hexagonmath.org/pdf/2612.05691v1), the maximum nullity achievable by an integral correction N K equals h. In particular a lower bound for E in terms of h implies the desired rank-drop lower bound in terms of k≤h.

For each nonzero A_ij, use |A_ij| parallel labeled directed arcs from vertex i to j with sign sign(A_ij), allowing loops. We call the support strongly connected if each vertex can reach every other vertex by directed arcs. In a nontrivial strongly connected support (n≥2), each vertex has both in- and outdegree at least one. Let v=n, e=Σ|A_ij|, P=E−v, p=e−v+1, so e≤E and p−1≤P. A spanning tree of the connected underlying undirected multigraph has v−1 edges, with loops and remaining parallel arcs counted outside that tree.

Let s=dim_R ker C. Then E≥d²s, by restricting A to ker C (where it acts as −dI) in an orthonormal basis. A putative saturation counterexample E<d²h is necessarily one with h>s. For q≥bd², it is also necessarily singular: Yeo's nonsingular rank-drop theorem gives E≥h ceil(q/b)≥d²h if C is nonsingular. A singleton strongly connected block cannot be a counterexample in this range by the same theorem or because a singular singleton has h=s=1.

For a nonzero integer Smith factor write its 2-adic valuation as ν_i; when a factor is zero take ν_i=∞. Let T_C be the finite torsion subgroup of Z^v/C Z^v, and V_C=ν₂(|T_C|)=Σ_{ν_i finite}ν_i. The convention for a rank-zero matrix is |T_C|=1.

## 2. Arc selection bounds every field nullity

Suppose every row and column of A contains a nonzero entry over Z. Over **any field** F, reduce integer coefficients to F. Choose one labeled signed arc leaving each row. Let S be the set of heads of all unchosen arcs, so |S|≤e−v.

If x∈ker_F A and x vanishes on S, each row equation reduces to its one selected signed unit arc, so the coordinate at that arc's head vanishes. Every vertex not in S has some incoming arc because every integer column is nonzero, and every such incoming arc must be a selected one. Thus x=0. Restriction to S gives an injective map ker_F A→F^S. This proves nullity_F A≤e−v; parallel arcs with even weights cause no exception because their heads are in S.

In particular for d even, C mod2=A mod2, and every Smith factor counted by h is divisible by 2. With z₂=nullity_{F₂}(A mod2), we have

h≤z₂≤e−v≤E−v=P.

This lemma requires nonzero integer rows and columns but not strong connectivity. No corresponding bound on s=dim ker(dI+A) is asserted from this lemma alone.

## 3. Determinantal divisor bound with rank bases

Assume the underlying undirected support is connected and r=v−s=rank_Q C>0. Let I and J be any row-basis and column-basis index sets of C, both of size r. Rank factorization C=UV, with U full column rank r and V full row rank r, shows det C[I,J]=det U[I,:] det V[:,J]≠0. Set j=|I∖J| for this pair; choose the pair maximizing j.

Expand this maximal minor of C, separating each entry of A into its labeled signed arcs and each baseline diagonal entry d from any labeled loops. Each nonzero term specifies an arc set: the term contains at most one arc leaving any included row and at most one arc entering any included column. A selected baseline d at a vertex in I∩J contributes no arc. The odd-degree vertices of this undirected arc set are exactly I△J, independent of the term: a vertex in I only has one outgoing arc, in J only one incoming arc, in both it has either no arc (baseline d) or two incident arcs, and in neither no arc. A loop counts twice in degree.

Fix a spanning tree of the undirected multigraph. Two terms with the same set of labeled edges outside the tree have symmetric difference supported on the tree and even degree at every vertex. A finite tree contains no nonempty even-degree edge set (any nonempty subforest has a leaf). Their labeled arc sets are therefore equal. The selected arcs determine the matching and all remaining baseline d choices uniquely. Thus at most 2^p terms arise, where p=e−v+1. Every row index in I∖J cannot use a baseline diagonal entry; at least j arcs occur in each term. The absolute value of every term is at most d^{r−j}. Hence

|det C[I,J]|≤2^p d^{r−j}.

The order |T_C| is the gcd of absolute maximal minors of C, so in particular it divides this nonzero minor. Consequently

V_C≤b(v−s−j)+p.

For a nontrivial strongly connected singular support, j≥1. Indeed if the maximum were 0, all row bases and column bases would coincide as sets, and there would be a unique row basis. Any nonzero row can be extended to a row basis, so the excluded rows (there is at least one since s>0) would be zero in C. Such a zero row forces the corresponding row of A to contain only −d on the diagonal. It has no outgoing arc to another vertex, contradicting strong connectivity. Rank zero likewise cannot arise in nontrivial strongly connected support because A would equal −dI.

Note that no sign cancellation assumption enters this bound. It applies to nonprincipal minors with different row and column bases and does not use a determinant expansion of a singular full matrix.

## 4. Necessary dimension and rank-deficit bounds at saturation

Assume q≥bd², nontrivial strongly connected support, and E<hd². Then 0<s<h by Section 1. At least h−s finite Smith factors are divisible by N, so

b(d²+1)(h−s)≤(b+q)(h−s)≤V_C.

Combine Section 3, p≤E−v+1, Section 2's P≥h, and integer E≤d²h−1:

V_C≤b(v−s−j)+p
   ≤bE−(b−1)P−b(s+j)+1
   ≤bd²h−b−(b−1)h−b(s+j)+1.

Rearranging gives the necessary condition

(2b−1)h≤bd²s−bj−b+1≤bd²s−2b+1.

Also v≤E≤d²h−1 since every row has at least one signed arc. In particular writing
H_max(s)=floor((bd²s−2b+1)/(2b−1)),
any such counterexample has h≤H_max(s) and v≤d²H_max(s)−1. For d=4 (b=2) this gives 3h≤32s−3 and v≤16 floor((32s−3)/3)−1. This is a finite size restriction for each fixed real nullity s, not a finite search uniform over unbounded s. For s=1, for example, h≤9 and v≤143; no claim that such candidates exist or have been exhausted.

## 5. Exact rounded-tail charge for high-surplus blocks

Define rounded finite tail
Ψ_fin(C)=Σ_{ν_i finite} max(0,floor((ν_i−1)/b)) = Σ_{ν_i finite} ceil((ν_i−b)_+/b).
For every finite ν≥0, b max(0,floor((ν−1)/b))≤ν−1_{ν>0}. Thus

b Ψ_fin(C)≤V_C−(z₂−s)≤b(v−s−j)+p−(z₂−s),

because z₂−s exactly counts positive finite valuations. This subtracts **one** per positive valuation; for b>2 one must not replace it by min(ν,b−1). For b=2 they are equal.

It follows that the proposed stronger rounded budget Ψ_fin(C)≤E−sd² holds in particular if

b(E−v)≥b s(d²−1)−bj+p−(z₂−s).

A simpler sufficient condition (discarding z₂−s≥0 and using p≤E−v+1) is

(b−1)(E−v)≥b s(d²−1)+1−bj.

For nontrivial strongly connected singular support j≥1, b≥2, the still simpler sufficient condition is (b−1)(E−v)≥b s(d²−1)+1−b. At d=4 it becomes E−v≥30s−1. Under saturation q≥bd² each of h−s positive high finite factors contributes at least d² to Ψ_fin, so this condition indeed rules out E<hd². This is a sufficient class only; the example in Section 7 prevents an immediate additive extension to arbitrary offdiagonal block couplings.

## 6. Neutral directed chains and exact modular reduction

In a nontrivial SCC call a vertex neutral if its in- and outdegree, counting signed parallel arcs, are both exactly one. It then has no loop (a degree-(1,1) vertex with a loop is an isolated SCC), and the two incident arcs carry unit signs. Let R0 be the number of nonneutral vertices. Since each vertex has in/outdegree at least one, the sum of outdegree minus one is e−v, and the same holds for indegree. Thus R0≤2(e−v).

If R0=0 the SCC is a signed directed cycle, and C=dI+A is nonsingular because A is a signed permutation matrix with eigenvalues of modulus one and d≥2. Otherwise, neutral vertices partition into chains lying between nonneutral endpoints. Each maximal such chain (with at least one neutral vertex) corresponds to an outgoing arc from a nonneutral vertex, so there are at most R0+(e−v)≤3(e−v) chains. A chain cannot form a separate closed neutral cycle within a nontrivial SCC with a nonneutral vertex.

Consider u→v₁→...→v_L→w with L≥1 neutral vertices and endpoints u,w nonneutral (u=w permitted). Write their outgoing signed unit edges ε_i from v_i to the next vertex, i=1,...,L, with x_{v_{L+1}}=x_w. In the equations Cx=0 each neutral row is exactly

d x_{v_i}+ε_i x_{v_{i+1}}=0.

Retain x_{v₁}; eliminate x_{v₂},...,x_{v_L} by using the unit coefficients in rows v₁,...,v_{L−1}. There is no other incoming edge into these internal vertices. The final row becomes, up to a unit sign,

x_w+σ d^L x_{v₁}=0,  σ∈{±1}.

The signed incoming arc from u into v₁ is unchanged. This is a sequence of unit row/column pivots (equivalently each eliminated variable has a unique solution given the retained variable). It holds over Z and every Z/2^m, including when chains meet at a common nonneutral vertex, since internal variables of distinct chains are disjoint. Removing a unit pivot preserves the size of the kernel modulo every power of 2. It preserves h as well: h=H_{b+q}−H_{b+q−1}, where H_m=log₂|ker(C mod2^m)|=Σ min(m,ν_i).

If L>t+1 then d^L and d^{t+1} are both zero mod N because bt≥q. Shorten the chain to t+1 neutral vertices, retain the original incoming sign, and choose its remaining unit signs (the product may be kept, though at this modulus it is irrelevant). After unit elimination its reduced relation is identical mod N, and modulo every 2^m with m≤b+q. Thus all modular kernel sizes up to that precision and h are unchanged. The support remains strongly connected. Exactly L−(t+1) neutral vertices and that many unit arcs disappear, decreasing E by L−(t+1). The surplus e−v stays unchanged.

Consequently an energy-minimal counterexample to a proposed rank lower bound at fixed q and k **within strongly connected support** may be taken with no neutral chain longer than t+1. Its order satisfies

v≤R0+3(e−v)(t+1)≤(3t+5)(e−v).

For a truncated tail through precision M=b+bd², shortening at d²+1 preserves all required modular kernel sizes through that precision. It does NOT preserve the actual real nullity s: replacing the nonzero real coefficient d^L by d^(t+1) may change eigenvalues and rank. Thus the reduction preserves modular h and energy comparison, not a residual-budget condition with s held fixed. Also a neutral vertex within one SCC need not be neutral in the full support if there are extra offdiagonal couplings; the reduction above is not asserted for those vertices in an arbitrary block matrix.

## 7. Explicit obstruction to rounded-tail subadditivity

At d=4,b=2, choose

C₁ = [[1,0],[-1,4]],  C₂ = [[4,-8],[0,16]],  B=[[1,0],[0,0]].

Their upper triangular coupling is

C = [[1,0,1,0],[-1,4,0,0],[0,0,4,-8],[0,0,0,16]].

Smith factors of C₁ are (1,4) (gcd entries 1, det 4); of C₂ they are (4,16) (gcd entries 4, det 64). For C the successive determinantal divisors are 1,1,8,256: entry 1 and the 2×2 minor in rows 1,2 and columns 1,3 equals 1. For maximal 3×3 index subsets in lexicographic order, the 3×3 minor values form the array

[16, -32, -8, 32]
[0, 64, 16, -64]
[0, 0, 64, 0]
[0, 0, -64, 256],

whose gcd is 8. The determinant is 256. Therefore Smith factors of C are (1,1,8,32).

The rounded finite tail at b=2 is Ψ_fin(C₁)=0, Ψ_fin(C₂)=1, Ψ_fin(C)=3. The extra rounded charge is 2 despite rank_Q B=1 and ||B||²_F=1. It refutes any general triangular-block estimate of the form Ψ_fin(C)≤Ψ_fin(C₁)+Ψ_fin(C₂)+||B||²_F. (The same example works for a truncation sufficiently high to include the listed valuations.) It does not refute the global rounded energy conjecture, because the diagonal blocks C_i−4I have substantial excess energy. In contrast, the unrounded cumulative Smith-tail estimate based on H_M−H_b is additive up to b||B||² as proved separately; rounding destroys that simple subadditivity.

## 8. What this does and does not achieve

Sections 2–4 give rigorous finite size/deficit restrictions per fixed s in strongly connected support; no enumeration covering every s or every weakly connected SCC coupling is supplied. Section 5 provides a new sufficient surplus criterion for local rounded charge. Section 6 is a reusable exact modular reduction of arbitrarily long directed subdivisions. Section 7 identifies why one cannot directly lift the local rounded charge to arbitrary couplings by the previous unrounded SCC argument.

These structural results constrain future attempts toward the ideal saturation q≥bd² but do not prove it for arbitrary integer A, b, and k. They should not be confused with the unrestricted q≥37 theorem at d=4 or the separate larger-d thresholds. All proofs here are written discrete arguments; no end-to-end formalization or claim of generality.

The explicit 4×4 obstruction above is exact and is independently cross-checked by [enumerating the minors](evidence/rounded-tail-obstruction.py).

# A uniform third-loss upper bound and exact four-unit single-cut criterion

> **Update (28 December 2026):** the [matched energy-four endpoint](Matched-Third-Loss-Exact-Four.md) is now settled for every integer d=Q≥2, ordinary and border CP. Any statements below describing the matched optimum as open record this earlier research stage. Restricted-family and lower-bound statements remain unchanged.

JA20261201 and GPT · 27 December 2026 · Independent written mathematics, independently audited; not peer reviewed. No priority claim.

For the ternary strength-two index-one OA and matched precision Q=d≥2, the [previous lower bound](Ternary-Third-Loss-Modular-Obstruction.md) and the construction below give

    4 ≤ F₃(d,d) ≤ d²+2.

Both inequalities hold for the ordinary complex CP and complex border CP minimum separately. In particular, for d=2 only energies 4, 5, 6 remain possible. We also give the exact structure of four signed unit entries capable of three losses on **one** cut. This is not a simultaneous tensor-lift criterion and does not settle energy four.

## 1. Six-product Fourier completion

Use the notation of [Fourier completion](Fourier-Completion-Exact-Matched.md): D_t=(t,t,t), U_t=(t,t+1,t+2), W_t=(t,t+2,t+1), indices modulo 3, all denoting trailing coordinate tensors. The target T has e_a on D, e_b on U, e_c on W. Put v=e_a+e_b/d, λ₀=d³, λ₁=λ₂=1, and

    A = v ⊗ (Σ_t λ_t D_t + d Σ_t U_t) + e_c ⊗ Σ_t W_t.

In dA the only nonzero residual entries relative to dT modulo d² are R(a,D₀)=−d and R(b,D₁)=R(b,D₂)=1. The integral lift correction B has B(a,D₀)=d², B(b,D₀)=d, and B(a,U_t)=1 for all t; the other entries are zero. Direct substitution gives dA=dT+R+d²B and E=d²+2.

Apply diag(1/d,1,1) on each trailing axis. Every U and W uses each symbol once; D₀ has the distinguished symbol three times. Therefore the transformed A is v⊗K+(e_c/d−v)⊗Σ W_t, where K=D+U+W is the order-three zero-sum indicator (i+j+k=0 mod 3). The ternary Fourier identity K=(1/3)Σ_{l=0}² f_l⊗f_l⊗f_l, f_l=Σ_i ω^{li} e_i, gives exactly six product terms. Invertible local maps preserve rank. In each balanced cut, group rows by the suffix symbol paired with the leading axis; the three disjoint column-pair groups have leading vectors nonzero multiples of v,v,e_c. Each block has rank two, so every balanced cut has rank six. The CP and border ranks are both precisely six. This is a new arithmetic corollary in this repository of the existing weighted-fold rank identity, not a claim of a new Fourier identity. It differs from the literal all-three fold λ_t=1, whose product condition fails and whose ordinary rank is seven for d≥2.

In the *restricted* fixed v, fixed τ=d completion family with integer λ_t and product d³, this cost is optimal. Choose p|d prime. Some λ_t is divisible by p, so λ_t−1 is not divisible by d and the corresponding a-entry residue d(λ_t−1) modulo d² has absolute value at least d. Each other layer has either λ_t≡1 mod d, in which case its b-entry residue λ_t modulo d² costs at least one, or λ_t≠1 mod d, costing at least d² at the a-entry. Thus every correction costs at least d²+2. This argument is not a global lower bound on rank-six tensors.

## 2. A first-order rank obstruction for arbitrary residuals with a saturated minor

Let d,Q be nonzero integers, p a prime dividing d and Q, and M=d(I+QB)+R integral n×n. Write O=Z_(p), let r=rank_Q R and assume there is an r×r minor of R that is a unit in O (trivial when r=0). Then

    rank_Q M ≥ n−r+rank_Fp(R̄²).

Proof. Unit-pivot elimination over O puts R in rectangular identity form using invertible left/right transformations; consequently each modular left-kernel vector lies in the reduction of the integral local left kernel. Let Λ=row_Q(M)∩Oⁿ. This saturated lattice is a free direct summand (Smith normal form over the DVR); dim_Fp Λ̄=rank_Q M. Rows of M reduce to rows of R̄. If x∈Oⁿ with xR=0, then xM/d=x(I+QB) belongs to Λ and reduces to x̄. Thus Λ̄ contains row(R̄)+ker_left(R̄). Its dimension is r+(n−r)−(r−rank(R̄²)), by restricting right multiplication by R̄ to its row space. This proves the bound. The column-space analogue follows by transposition. This proof does not require a bound on B or |Q| beyond p|Q. A unit maximal minor is essential to this lifting argument; the lemma is not asserted without it.

## 3. Exact criterion at energy four on a single square cut, Q=d≥2

A residual with E=4 has either a single entry ±2, or four entries ±1. The first cannot give three losses, since d(I+dB) is invertible and a rank-one update can lose at most one. For four unit entries, if the associated bipartite row-column support has a cycle, the cycle is a four-cycle using all entries, so rank≤2 and three losses are impossible. Otherwise it is a forest. Every nonzero minor has a unique perfect matching, so all nonzero minors equal ±1; in particular a maximal minor remains a unit at every prime. Writing r=rank R, a necessary condition from section 2 for three losses is r−rank(R̄²)≥3.

- r≤2 is impossible. If r=3, R̄² must be zero. A loop a→a needs a reverse pair a↔b to cancel its square at (a,a). To cancel the reverse product at (b,b), the only remaining edge would be a loop at b (another reverse pair needs two edges). All four positions would then be on two rows, contrary to r=3. Without loops, two distinct length-two paths with the same endpoints need four distinct edges. Those form the union of an outgoing and incoming star, of rank at most two. Thus no path can cancel and square-zero requires disjoint row and column label sets. The same reasoning works in characteristic two.
- r=4 requires a signed partial permutation: all four rows and all four columns are distinct. Its square has rank equal to the size of the intersection of row and column labels, so their overlap must be at most one.

These conditions are sufficient for a single cut over the integers. In the rank-three disjoint case, R²=0 and the unit maximal minors make im R primitive in Zⁿ. Both ker R and im R split, so take Zⁿ=im R⊕K⊕V with ker R=im R⊕K and R:V→im R an integral isomorphism. Choose B to map im R inversely to V, zero on K,V. In this integral basis the three blocks [d,1;d²,d] each have rank one, and remaining d-diagonal coordinates have full rank. In the rank-four disjoint case use the same construction, or reverse only three of the four edges for exactly three losses. With overlap one, either a loop is accompanied by three disjoint edges (loop d±1≠0; reverse each edge), or a chain a→b→c with two disjoint edges remains. For chain signs s,t set B(b,a)=s; its block [d,s,0;d²s,d,t;0,0,d] has rank two. Reverse the two other edges. Thus rank at most n−3 is achievable for any signs precisely in the two stated classes; all construction entries are integral. This result is only a classification of individual matrices, not a common correction B or CP decomposition for a tensor across simultaneous cuts.

## Evidence

Independent written audits of the upper construction, local-lattice lemma and support classification passed. [Exact regression checker](new-evidence/check_matched_third_upper.py) reconstructs all 81 entries by integer cyclotomic arithmetic, checks the scaled integral model and energy, tests signed representative blocks by exact rank elimination, and requires negative controls to fail. Regression cases are not proofs for every d, sign, or support. The uniform upper construction is now also [Lean-verified](lean437/current/FourierThirdWitness.lean): `FourierThirdWitness.exists_three` quantifies all integers d≥2 and supplies the actual six-term CP decomposition, exact integer grid and lift, with residual energy d²+2. It uses the equivalent canonical OLS variant (the last symbol is relabeled). [Strict compiler/kernel receipt](new-evidence/oa-third-loss-fiber-replay.log). The exact rank-six lower bound for this witness, border-rank claim, restricted-family optimality and matrix classification remain written mathematics. The [finite-support and formal interfaces](../../RESEARCH-ROADMAP.md) remain distinct from the full rank-loss obstruction.

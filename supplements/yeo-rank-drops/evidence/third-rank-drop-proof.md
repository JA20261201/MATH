# Three layers of kernel-frame charging

## Problem from the literature

Junho Yeo, *The First Two Rank Drops under a Norm Error and a Divisible Error*, preprint, December 22, 2026, [PDF](https://hexagonmath.org/pdf/2612.05691v1), Section 9, p.17, leaves the higher-loss question open when the corrected matrix is singular. Section 4, Proposition 3, proves the unrestricted-in-k lower bounds F_k >= k and F_k >= 2k when q>b. The theorem below extends this second inequality by one layer, covers singular corrected matrices, and agrees with his known Theorem C for nonsingular corrected matrices. For terminology: d=2^b, Q=2^q, N=dQ, F_k=d^2 E_k^2.

## Theorem (conditional on no reliance on any computational test)

Let b,q,n,k be positive integers, k<=n, q>2b. Let A,K be n by n integer matrices with rank(d I+A+d Q K)<=n-k (rank over Q or R). Then ||A||_F^2 >= 3k.

Consequently, when 2b<q<=3b and n>=4k, F_k(n;b,q)=3k for all k, including k>=3. This is a subregion of the explicit open higher-loss question, not a solution for all b,q,n,k. If n<4k, the lower bound holds but an attaining example is not asserted.

## Proof

By the integral Smith normal form, take n×k integral kernel frame X with rank k modulo two. Select a set J of k linearly independent rows modulo two; write e_i=x_i mod 2 for these rows (they are a basis). In particular no e_i is zero. Here x_i in Z^k denotes row i of X. Put m_i=sum_j A_ij^2 and m=sum_i m_i. The equation is

    d*x_i + sum_j A_ij*x_j == 0 (mod d Q)

coordinatewise. If m_i=0, Q divides every coordinate of x_i. Thus every basis row i∈J has m_i≥1.

Let L_1 (respectively L_2) be the basis indices with m_i=1 (respectively 2). Each row in L_1 has one coefficient ±1 at some column u; each row in L_2 has two coefficients ±1 at distinct columns u,v. We will show m >= sum_{i∈J} m_i + 2|L_1|+|L_2|.

Construct a finite signed multigraph G from these relations, reduced modulo 2d. The vertices are a root * representing every row whose x_i is zero modulo 2d, and the individual remaining row indices that occur as targets in these relations. Set x_*=0. Each i∈L_1 contributes an edge between its sole target and *, and each i∈L_2 contributes an edge between its two targets, after replacing zero-mod-2d targets by *. The two endpoints are never the same: in L_1 the target is d*x_i up to sign, nonzero mod 2d; in L_2 the columns are distinct and cannot both represent the root because the RHS is nonzero mod 2d. Hence there are no loops; parallel edges are allowed. Its edge relation, with suitable orientation and sign epsilon_e∈{±1}, is

    x_u - epsilon_e*x_v == d*x_i (mod 2d).

The sign on the RHS can be made positive since d*(-x_i)==d*x_i mod 2d. Different edges carry different labels e_i=x_i mod 2, which are linearly independent.

Along any path one has x_u ≡ ±x_v+d*w (mod 2d) for some integral w, and in particular x_u≡x_v mod 2. For any simple cycle (including a pair of parallel edges), successive signed telescoping gives

    (1-product_e epsilon_e)*x_v == d*sum_{cycle e} e_label(e) (mod 2d),

where representatives of the mod-2 labels can be chosen arbitrarily. The sum of these distinct basis labels is nonzero modulo 2, hence the RHS is nonzero modulo 2d. Thus every cycle has sign product -1 and determines 2x_v modulo 2d. If two distinct simple cycles lie in one component, transport both equations to the same vertex along a connecting path. Doubling a path equation gives 2x_u≡±2x_v; the sign is immaterial for 2x_v now because its value d*sum(labels) has order two. The two cycles must therefore have equal label sums mod 2, hence equal edge sets, impossible for distinct simple cycles. Every component is either a tree or a connected unicyclic graph.

The component of * is a tree: a cycle would force 2x_* nonzero modulo 2d after transport. All its nonroot vertices have parity zero, so none is a basis row. A nonroot component has at most one basis row, because all its vertices have the same parity. Moreover, if this component has a cycle, it contains no basis row: its doubled cycle relation gives x_v ≡ (d/2)*sum_{cycle} e_i (mod d). As d is a positive power of two, for b≥2 this has parity zero; for b=1 its parity is the sum of at least two distinct basis labels (no loops), which is not a basis label. The parity is constant on the component. Thus in each component its number of edges is no greater than the number of nonroot vertices outside J: a tree has one fewer edge than vertices, permitting the root or at most one basis row; a unicyclic component has equal counts and neither root nor basis rows.

Write U for all nonroot graph vertices outside J. We have |U|≥|L_1|+|L_2|. Every u∈U has m_u≥1: its x_u is nonzero modulo 2d, while a zero-cost row has Q|x_u and 2d|Q. This supplies |L_1|+|L_2| additional units disjoint from basis rows.

To supply the remaining |L_1| units, for every i∈L_1 denote its sole target by u_i. We have x_{u_i}≡±d*x_i modulo dQ. It is even and nonzero modulo 2d, so u_i∈U and all u_i are distinct (reduce modulo 2d, divide by d, obtain the distinct e_i). If m_{u_i}≥2, its second unit was not used in the baseline count of U; charge it. Otherwise m_{u_i}=1, so its equation gives a sole target v_i with x_{v_i}≡±d²*x_i modulo dQ. In particular x_{v_i}=0 mod 2d, so v_i∉U and v_i∉J; it is nonzero mod 2d², so Q cannot divide x_{v_i} since 2d²|Q. Therefore m_{v_i}≥1. The v_i for the different i in this second case are distinct, by reduction modulo 2d² and division by d², yielding distinct basis labels e_i. Charge one unit at v_i. These charges are mutually disjoint and disjoint from the initial basis and U charges (additional charges at u_i use their second units, and v_i are outside both sets).

It follows that m≥sum_{i∈J}m_i+2|L_1|+|L_2|≥3k, since each i∈L_1 is charged 1+2, each i∈L_2 2+1, and all other basis rows cost ≥3.

## Attainment when 2b<q<=3b, n>=4k

For each of k disjoint four-coordinate blocks use a 4×4 scaled lift with d on each diagonal, -1 on each of the three consecutive super-diagonal entries, and -d^4 at bottom-left. Its kernel contains (1,d,d²,d³)^T. The leading 3×3 principal minor is d³≠0, so rank exactly three. The bottom-left term is removed by dQ because q<=3b. Therefore its residual is exactly the three -1 entries, costing 3. Use identity-scaled blocks dI on unused vertices. Rank becomes n-k and total squared grid error exactly 3k.

## Verification status

Ordinary written proof; no Lean formalization of the graph cycle and charging argument yet. The prior Lean three-error lemma addressed arbitrary matrix sizes but rank drop one and total energy ≤3; it does not itself imply this arbitrary-rank result. Priority not established; literature search beyond the supplied paper is needed before asserting newness.

# Cycle 18: sharp noncoordinate onset for all balanced cuts of odd-characteristic affine arrays

Written mathematical argument, not Lean-verified, not peer-reviewed, no claim of literature priority. Starting point: the proof in `supplements/oa-cut-rigidity/Characteristic-Onset.md` at `8d1c888d97b09892490dd331e4ceaf82ce533655`. Its lower bound applied also to three cuts, but its upper used a subfield of order p^s. Below the gap between p² and p^s is closed for the three-cut relaxation, not general CP, even where s≥3. 

## Statement

Let k=F_q of odd characteristic p, choose λ∈k∖{0,1}, put n=q², and take T the 0/1 indicator of the codeword set C={(a,b,a+b,a+λb)}. Let X=2T+R+2QB with integer R,B and positive integer Q. For the index j require all three balanced (2|2) flattenings of X to have complex rank ≤n−j. Energy means ∑R². Call R a coordinate deletion if it is −2 on j codewords and zero elsewhere. Put h=p if λ∈F_p, h=p² otherwise. At sufficiently high precision, the first j for which a nondeletion residual minimizes energy under these three rank constraints equals h, for every extension degree. An elementary sufficient common hypothesis for all j tested is 2Q>(2+2√n)^n. The explicit B=0 witness and its ranks do not need a bound on Q.

## Lower bound, recalled with its justification

Optimal energy is 4j: a deletion attains it; putting ℓ=n−j+1, every ℓ-minor of 2T+R is divisible by 2Q since every ℓ-minor of X vanishes. When E≤4j, Hadamard bounds its magnitude by (2+2√(j/ℓ))^ℓ<2Q. Thus 2T+R has all three cut ranks ≤n−j. Index cut rows/columns by codewords decoded from their coordinate pair, so T becomes I. On a j-plane in ker(2I+R), R acts by −2, forcing E≥4j. Equality forces each cut of R to be −2 times an orthogonal projector. Its integral diagonal is 0,−1,−2. A row with diagonal −1 has exactly one off-diagonal ±1 by R²=−2R; other rows have none. The fractional rows are paired in every cut.

For a cell indexed by x=(a,b), syndrome e=(u,v), the cell is (a,b,a+b+u,a+λb+v). The three codeword-label transpositions send (x,e)→(x+t_i(e),−e). Direct decoding gives t_A=(u−ξ,ξ) with ξ=(v−u)/(λ−1), t_B=(v,u), t_C=(u,v/λ). Even compositions translate by W=span_Fp{t_B−t_C,t_A−t_C}=span_Fp{w,−w/(λ−1)}, w=(v−u,u−v/λ). If e≠0 then w≠0, so |W|=h. Because p is odd and the syndrome e flips sign, each off-codeword orbit has 2h cells. Symmetry of the three cut matrices forces constant entries on each orbit. If there are N nonzero such orbits then j=m+hN, where m is the number of codewords with value −2, by taking the trace. Thus no j<h admits an optimal nondeletion, even with arbitrary B.

## Upper bound, new explicit minimal-support swap

Fix v≠0 and S=span_Fp{1,(λ−1)⁻¹}⊆k, |S|=h. For z∈S set
- A_z=(vz,−vz/λ,v(1−1/λ)z,0).
- B_z=A_z+(v,0,v,v).

They are 2h distinct codewords. Put R=−1 on these codewords and +1 on the 2h resulting cells after switching the fourth symbol 0↔v, and set R zero elsewhere, B=0. Distinctness of the modified cells uses that any two of the first three symbols determine a unique codeword. In the cut grouping letter i with letter 4, i=1,2,3, define d_i=1,0,c respectively, c=λ/(λ−1)=1+(λ−1)⁻¹∈S. Codewords A_z and B_{z−d_i} have the same ith coordinate. The swapped A_z decodes from the side including letter 4 as B_{z−d_i}, and from the other side as A_z; the swapped B_{z−d_i} interchanges these labels. Thus each cut is a direct sum of h blocks [[1,1],[1,1]] and n−2h scalar blocks [2]. Rank is n−h exactly; E=4h. This proves the first nondeletion optimum is at h for the three-cut relaxation, even for degrees s>2.

## Why replacing only the modified coordinate terms cannot prove a CP upper bound

The modified part of 2T (leaving n−2h untouched coordinate atoms set aside) factors as a single last-axis vector e_0+e_v times a 3-tensor D. After separate coordinate relabelings,
D=Σ_{z∈S}(e_z⊗e_z⊗e_z+e_{z+1}⊗e_z⊗e_{z+c}).
The h middle-axis slices are independent because their diagonal positions are distinct. For a contraction M(a) along that axis, all nonzero entries occur on two shifted diagonals, with shifts 0 and Δ=c−1≠0. Their support graph is a disjoint union of bipartite cycles of length 2p, since each translation by Δ has exact order p. In particular its support graph contains no 2×2 rectangle. At a nonzero coefficient a_z the two positions (z,z) and (z+1,z+c) both occur; their rows and columns are distinct (also the shifted diagonal does not meet the main one). Thus no nonzero M(a) is rank one, since a rank-one support is a rectangle.

Consequently the complex border rank of D is at least h+1: if border rank ≤h, D is a limit of rank-≤h tensors; its middle slicing has full rank h, so nearby tensors in the sequence eventually have h-dimensional slice spaces. Each is therefore spanned by h rank-one matrices. At least one projective rank-one matrix lies in each such slice plane; a projective convergent subsequence, or the closed incidence correspondence with the projective Segre variety, supplies one in the limiting slice plane, contradiction. Complex Euclidean and Zariski closures agree here by constructibility. This also bounds ordinary CP rank. For slopes outside the prime field, the [companion global-tail argument](Odd-Characteristic-Global-Tail.md) obtains a stronger commutator certificate and applies it to arbitrary integer lifts near the high-loss endpoint. This is strictly an isolated-block lower bound, not additivity of border rank: factoring with the untouched codewords may still save ranks jointly. For s≤2 the earlier global Fourier construction already illustrates this distinction. For s>2 the full CP or border onset is still between p² and p^s.

## Independent finite reproducibility

[The checker](check-odd-onset.js) constructs the complete codewords and six pair decoders, reads the residual as actual cells, and checks matching symmetry of the three sparse matrices without assuming the index shifts d_i. It checks that every nonzero polynomial residue in each sample is invertible and that the local slice union has no four-cycle. Sample verified rows (q,h,E,ranks):
- 3,3,12,(6,6,6)
- 9,9,36,(72,72,72)
- 27,9,36,(720,720,720)
- 81,9,36,(6552,6552,6552)
- 125,25,100,(15600,15600,15600)




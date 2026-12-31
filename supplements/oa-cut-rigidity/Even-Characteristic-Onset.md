# Sharp onset of non-coordinate optimal corrections for four-column affine arrays in characteristic two

JA20261201 and GPT · working note · 29 December 2026 · written proof, not Lean-verified or peer reviewed. No claim of external priority.

## Main statement

Let k be a finite field of characteristic two, with λ in k other than 0 and 1. Put q=|k|, n=q², s=[F₂(λ):F₂]. Let T be the integer indicator tensor of the words c(a,b)=(a,b,a+b,a+λb). (The alphabet has characteristic two; all tensor entries and their lift are integers and tensor rank is over the complex numbers.)

For 1≤j≤n and a positive integer Q, write X=2T+R+2QB with R,B arbitrary integer tensors. Minimize the energy E=ΣRᵢ² subject to ordinary or border CP rank ≤n−j; alternatively require just the same rank bounds on the three balanced matrix cuts. A coordinate deletion is a residual R equal to −2 at j codewords and zero elsewhere. This says nothing about uniqueness of B. Throughout the minimizer classifications take Q large enough for the relevant j; the explicit sufficient bound with ℓ=n−j+1 is 2Q>(2+2√(j/ℓ))^ℓ. For simultaneous statements at several j assume the bound for each such j.

1. In each model the minimum is 4j. For j=1,2,3 every minimizing residual is a coordinate deletion.
2. For every allowed λ the first noncoordinate minimizer in the three-cut relaxation occurs **exactly at j=4**, with B=0.
3. For s=2 the first noncoordinate minimizer for **actual ordinary and border CP rank** also occurs exactly at 4. For s>2 we obtain only 4≤first CP onset≤2^s. A three-cut witness does not certify CP feasibility.

Part 1's energy formula and the projector mechanism are inherited; the characteristic-two orbit and matching classification is the step missing from [the previous odd-characteristic note](Characteristic-Onset.md).

## Equality forces matchings, independently of the alphabet characteristic

For each balanced cut, both pairs of coordinates uniquely determine a codeword, so identify the cut of T with I_n. Put Z=2I+R' in that labeling. If E≤4j, every ℓ-minor of Z is divisible by 2Q, since the corresponding minor of the cut of X vanishes; this holds for complex border CP by vanishing of flattening minors on the closure. An ℓ-square submatrix of 2I has Frobenius norm ≤2√ℓ. The AM–GM singular-value bound shows the determinant's magnitude is ≤(2+2√(j/ℓ))^ℓ<2Q. Hence rank Z≤n−j. On an orthonormal j-frame of its kernel R' acts by −2, so E≥4j. The j-word coordinate deletion realizes equality even in ordinary CP. At equality the entire Frobenius budget is spent on that j-frame, so R' vanishes on its orthogonal complement. Thus R'=−2P for a real orthogonal rank-j projector in every cut. The diagonal entries are integral in {−2,−1,0}; from R'²=−2R' their rows are isolated at −2 and 0, while each −1 row has exactly one off-diagonal unit ±1. Call its codeword label fractional. In every cut these entries make a signed matching on the same fractional label set because diagonal word entries do not depend on the cut. Therefore j=(number of −2 codewords)+(number of nonzero offword cells)/2. Offword entries are invariant, including signs, under each cut transpose.

## Transpose translations and the obstruction below four

Write a cell as (a,b,a+b+u,a+λb+v), with base x=(a,b) and syndrome e=(u,v). In a cut the left and right coordinate pairs decode codeword labels L and R; the transposed cell uses the left pair of c(R) and right pair of c(L). The cell plus c(L)+c(R) is precisely that transposed cell, because addition here is in the binary-characteristic alphabet, not in the coefficient tensor. The syndrome e is therefore unchanged. In the order A=12|34, B=13|24, C=14|23, the decoded labels and their differences are

|cut|left label|right label|translating increment|
|---|---|---|---|
|A|x|x+(u+ξ,ξ)|t_A=(u+ξ,ξ), ξ=(v+u)/(λ+1)|
|B|x+(0,u)|x+(v,0)|t_B=(v,u)|
|C|x+(0,v/λ)|x+(u,0)|t_C=(u,v/λ)|

These follow by solving the two known affine equations in each pair. Let w=t_B+t_C=(v+u,u+v/λ) and α=1/(λ+1). Then t_A+t_C=αw. At e≠0, w≠0 and α∉F₂. Thus W=span_F₂{w,αw} is two-dimensional and lies on the single k-line k w. Each offword transpose orbit at fixed syndrome is exactly the affine set x+U, where U=span_F₂{w,αw,t_C}. Its size is four or eight. Each t_i is nonzero (the two codewords in a transpose are distinct at an offword cell).

With j<4, any noncoordinate optimum has exactly one four-cell orbit and at most one full deletion, so U=W. In cut A its fractional labels are x+U exactly: the left labels are x+U and the right labels equal the same coset as t_A∈U. Similarly the fractional labels in cut B, respectively C, are x+(0,u)+U=x+(v,0)+U, respectively x+(u,0)+U=x+(0,v/λ)+U. Isolated −2 rows contribute no fractional labels. Consequently
V=span_F₂{(u,0),(v,0),(0,u),(0,v/λ)} ⊆ U.
At least one nonzero horizontal and one nonzero vertical vector belong to V, so V is not contained in k w; contradiction.

## A four-loss three-cut minimizer

Set u=0 and v≠0. Now w=(v,v/λ) and t_C=(0,v/λ) are k-independent, whence |U|=8. Moreover V⊂U as (v,0)=w+t_C. Set R=−1 at the eight codewords c(x) with x∈U and +1 at the eight cells of syndrome (0,v) and base x∈U, zero elsewhere. Each cut has those same eight fractional labels, and transposition there pairs each label with its translate by the nonzero vector t_i. Its cut of 2T+R therefore consists after relabeling of four blocks [[1,1],[1,1]] and n−8 scalar blocks [2], and so has rank n−4. E=16; no B required. This proves Part 2.

One can classify one-orbit minimizers of this kind without enumerating the field. Necessity: V⊆U, so if u,v≠0, v≠u and v≠λu, then the two horizontal and the two vertical vectors are separately F₂-independent, giving dim(V)=4>dim(U). Sufficiency for each of the four remaining one-symbol directions follows from the generators:
- u=0: as just shown.
- v=0: t_C=(u,0), w=(u,u), whence (0,u)∈U.
- v=u≠0: w=(0,(λ+1)u/λ), αw=(0,u/λ); together they span (0,u) and (0,u/λ); t_C supplies (u,0).
- v=λu≠0: w=((λ+1)u,0), αw=(u,0); together they span (u,0),(v,0); t_C supplies (0,u).
In each case |U|=8 because U contains V and a two-dimensional U would have to lie on k w. The above projector construction works at each such orbit. This does not classify unions of multiple orbits.

## Actual CP witness at subfield size

K=F₂(λ) has size t=2^s. Inside the K² word block write T_K=Σ_b e_b⊗D_b, with the fourth coordinate first (here b denotes the fourth symbol). Each D_b consists of t coordinate atoms. The tensor L=Σ_b D_b is the indicator of z=x+y over K; additive character orthogonality gives L(x,y,z)=t⁻¹Σ_χ χ(x)χ(y)conj(χ(z)), so its complex CP rank is ≤t. These characters take ±1; the decomposition is over characteristic zero. For distinct α₀,β₀∈K let P project onto e_{α₀}−e_{β₀}, and h=(e_{α₀}+e_{β₀})/2. Replace 2T_K by 2(I−P)T_K and retain all other words. The identity (I−P)T_K=h⊗L+Σ_{b∉{α₀,β₀}} (e_b−h)⊗D_b yields ≤t²−t terms on the subblock and ≤n−t globally. R is −1 on 2t distinct words and +1 on the 2t swapped fourth-symbol cells. Thus E=4t. In each balanced cut the side containing the fourth symbol has been multiplied on the subblock by (I−P)⊗I_t, of rank t²−t. The remaining n−t² diagonal pivots use disjoint rows and columns because any coordinate pair in K uniquely decodes to a base in K². All cuts equal n−t, proving exact ordinary and border CP rank. Setting s=2 proves Part 3.

## Audit and scope

Run `node check-even-onset.js`. The independent checker constructs the codeword lookup tables for all three cuts, traverses actual transpose orbits without using t_A,t_B,t_C, and tests matching and equality of fractional label sets. It tests all nonzero syndromes at base zero for every slope over F4, F8, F16; also a degree-five example over F32. Translation identifies all other base-point orbits. Finite tests corroborate the proof; they do not establish arbitrary-slope CP onset or formalize the argument in Lean.

### Selective Lean 4.37.1 certificate

[Cycle18EvenOA.lean](../../lean/Cycle18EvenOA.lean) uses only `Std`. It checks eight named facts: the elementary line obstruction under the two zero product laws; exactly twelve explicitly specified product terms for four times the finite-field-of-four-elements witness; equality on all 256 integer tensor entries; squared error 16; a nonzero offword residual; twelve distinct chosen rows; twelve distinct chosen columns; and entries of their diagonal minor. The diagonal entries are 1 or 2. The CP upper bound follows from dividing by four over the complex numbers, the border lower from the nonzero minor. These two standard implications are mathematical arguments, not abstract rank declarations in the Lean module. The general field and all-Q structural proof is written rather than kernel-checked. No external generic matrix multiplication identity is needed.

# Exact dimension for the singular equality class

JA20261201 and GPT · 25 December 2026 · Independent written proof, not peer reviewed. No priority claim.

Let d=2^b, Q=2^q, T=Q-d, q>b>=1. In the [rank-equals-drop equality stratum](Rank-Limited-Perturbation-Energy.md) the perturbation rank is h=a+H, the energy is ad²+HT², and equality gives an integral symmetric C=dI+A with eigenvalues 0,Q,d of multiplicities a,H,z=n-a-H, respectively, where a,H>=1. Require exactly H nonzero Smith exponents >=b+q, counting the a zeros separately. With H=4l+j, 0<=j<=3, the least dimension is:

* b=1: a+2H.
* b=2: a+8l+[0,3,5,7]_j.
* b>=3: a+8l+[0,4,6,7]_j.

This relies on the [previously proved nonsingular dimension law](Rank-Limited-Perturbation-Energy.md) and its block constructions. This is an equality-class theorem, not an unrestricted minimum-energy theorem.

## Discriminant
K=ker(C) intersect Z^n is primitive; M=K^perp intersect Z^n. Let B be an integral basis of K, Delta=det(B^t B), and extend to unimodular U=[B,V]. The integer invertible matrix D=V^t C V has the nonzero Smith factors of C by U^t C U=diag(0,D). Let P project orthogonally to K^perp. Schur complement on the Gram matrix U^t U gives det Gram(PV)=1/Delta. Since det(C|K^perp)=d^z Q^H, det D=d^z Q^H/Delta. Thus Delta is a power of 2, and H high factors give Delta<=d^{n-a-2H}; n>=a+2H.

Let W be the last n-a columns of U^{-t}. Then B^t W=0, V^t W=I, W is an integral basis for M (apply U^t to express each integer vector of M), and W^t PV=I. Consequently det Gram(W)=Delta and D^{-1}=W^t C^+ W, where C^+ is inverse on K^perp, zero on K.

At n=a+2H, Delta=1. Cauchy–Binet says squared maximal minors of B sum to 1; exactly one equals +/-1, and all others zero. Make that minor identity by changing the integral basis of B. Entries in any other row are maximal minors up to sign, hence zero. K is coordinate, and C is 0_a plus nonsingular size 2H block, with exactly H high nonzero Smith factors. The nonsingular law excludes this except b=1 or H multiple of 4.

## Excess-one obstruction
At n=a+2H+1, Delta|d. P_K=B(B^tB)^{-1}B^t implies dP_K integral. Spectral formula C=dI-dP_K+T P_Q shows R=T P_Q integral, rank H, taking Z^n into M. Since C^+=(I-P_K)/d-R/(dQ), we obtain dQ D^{-1}=Q W^tW-W^t R W integral. All Smith exponents are therefore <=q+b; the number attaining q+b equals rank mod2 of dQ D^{-1}, by an integral unimodular Smith decomposition of D. The rank of W^t R W mod2 is exactly H (at least H from high-factor hypothesis, at most H from rank R).

Select H columns v_i of RW with independent pairings against W modulo 2. These are in M; <v_i,v_j>=T<w_i,Rw_j> divisible by 2^b. For b>=3, lift to a totally isotropic H-plane over Q_2. Choose dual x_j in M with <v_i,x_j>=delta_ij mod2. At r>=2, assume offdiagonal pairings divisible by 2^r, diagonal norms by 2^{r+1}; initially true at r=2. Replace v_i by v_i+2^r sum_j c_ij x_j with coefficients 0 or 1. Offdiagonal corrections modulo 2^{r+1} are 2^r(c_ij+c_ji); independently choose one free coefficient per unordered pair to cancel bit r. Diagonal corrections modulo 2^{r+2} are 2^{r+1}c_ii; choose to cancel bit r+1. Quadratic terms vanish modulo 2^{r+2} since 2r>=r+2. Mod-2 pairing functionals remain unchanged, so convergence and their independence provide an isotropic H-plane.

M has rank 2H+1, determinant Delta a power of 2. At every odd prime p its Gram is unimodular; the finite-field nondegenerate odd-rank quadratic form has Witt index H, and hyperbolic pairs lift (nonsingular Hensel; split pairs off using unit determinant). Thus at every finite prime M has Witt index H. Compare to rational split model H hyperbolic planes diag(1,-1) plus line (-1)^H Delta. Same dimension and determinant square class; same finite-prime Witt index H, hence isometric by Witt decomposition. Local Hasse invariants agree at every finite prime. Hilbert reciprocity (product formula of Hilbert symbols) forces equality of real Hasse invariants, but positive definite M gives +1 whereas model has m=H+(H mod2) negatives and real invariant (-1)^{m(m-1)/2}. For H=1,2 mod4 this is -1. Contradiction. Hence b>=3,H=1,2 mod4 excludes excess one. Standard finite-field classification and Hilbert reciprocity are the external theorems; no Lean formalization claimed.

## Sharp constructions
Use one kernel vector k of norm squared 2 and H0 mutually orthogonal integer u_i of norm squared d, perpendicular to k, on N coordinates. Set C=d(I-kk^t/2)+(T/d)sum_i u_i u_i^t. Integral, symmetric, correct eigenvalues 0,Q,d, multiplicities 1,H0,N-1-H0; A=C-dI has rank 1+H0 and exact energy d^2+H0 T^2. Delta=2. The inverse formula above holds since R integral here directly; R=(T/d)sum u_i u_i^t. T/d odd. If L with columns W^t u_i has independent columns modulo2, then LL^t has rank H0 (L injective and L^t surjective). Thus rank of dQ D^-1 modulo2 equals H0 and all positive Smith exponents <=b+q; exactly H0 actual high nonzero factors.

* b=2,H0=1,N=4: k=(1,1,0,0), u=(1,-1,1,1); e3 pairs oddly.
* b=2,H0=2,N=6: k=(0,0,1,-1,0,0), u=(1,1,1,1,0,0), v=(1,-1,0,0,1,1). e1,e5 pair as (1,1),(0,1) mod2, giving rank2.
* b>=3,H0=1,N=5: Legendre three-square theorem gives y²+z²+t²=2^b-2 (6 mod8, not excluded form 4^r(8s+7)). Mod8 forces y,z odd and t even after permutation. k=(1,-1,0,0,0), u=(1,1,y,z,t); e3 pairs oddly.

Independent exact minors/GCD check: b2,q3 first example nonzero SNF [1,2,32]; second [1,1,2,32,32]. Third example for b3...10 and q=b+1 yields [1,2^{b-1},2^b,2^{q+b}] in all eight cases. No computational dependency in proof.

Pad a-1 coordinate zeros and direct sum with nonsingular H=4l block size 8l for j=1 (b>=2) and j=2 (b=2). For b>=3,j=2 use nonsingular block size6 and a zeros; for j=3 nonsingular size7 and a zeros. j=0 use only the H=4l block and a zeros. b=1 nonsingular size2H plus a zeros. The high-factor count adds under direct sum by cyclic 2-primary decomposition of the finite torsion groups. Energy and rank add too. Lower bounds already proved show all these minima sharp. The nonsingular dimension law supplies the block constructions and the zero-excess obstruction used here. The result does not establish the unrestricted energy minimum in smaller dimensions, nor does it assert priority or peer review.

## Classical ingredients

* Legendre's three-square theorem: a nonnegative integer is the sum of three integer squares if and only if it is not of the form 4^r(8s+7), r,s nonnegative integers.
* The quadratic-form classification over finite fields of odd characteristic: a nondegenerate form of dimension 2H+1 has Witt index H. Unimodular forms at odd primes lift this decomposition by nonsingular Hensel lifting, as in the proof above.
* Witt decomposition and Hilbert reciprocity for rational quadratic forms: compare local Hasse invariants using the product formula for Hilbert symbols. See J. S. Milne, [Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFTc.pdf), § Classification of Quadratic Forms and Aside 4.2 (Hilbert product formula).

Independent AI mathematical review checked the lattice-discriminant identity, dyadic lift, reciprocity obstruction and all residue-class constructions. [Exact integer witness replay](evidence/near-floor-exact.log) and [source](evidence/near-floor-exact.py) also confirm the actual Smith factors, rank, dimension, energy and discriminant relation. This reciprocity proof is not Lean-formalized.

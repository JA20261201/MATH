# Reverse active-lattice propagation and the rank-area obstruction

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary-mathematics theorem. The bounds apply to all powers and all dimensions in the integral kernel split of [direct active lattice volume](Direct-Active-Lattice-Volume.md). They constrain slow rank decline without introducing later-power rank variables. No unrestricted q34 theorem.

## 1. Lattice image in the reverse direction

Keep the notation of the earlier direct theorem: integral square matrix A, d a positive integer, C=dI+A, K=ker C, V=K-perp, X=P_V A|V, R=||X||²+||U||²>0 and A0=||X||²/R. For j>=1 let K_j=ker(C A^j)=K plus ker X^j, E_j=K_j-perp, D_j=det(E_j intersect Z^n), L_j=ln(D_j)/R, r_j=dim E_j=rank X^j, b_j=r_j/R. Each lattice is primitive. All zero-rank volumes are 1.

Since K_(j+1)=A^(-1)(K_j), duality of finite-dimensional real linear maps gives A^T E_j=E_(j+1). Thus the restriction A^T|E_j has rank r_(j+1) with integral lattice domain and image. Its image of the primitive E_j lattice is a full-rank sublattice of the primitive E_(j+1) lattice, and its kernel lattice is integral, hence has covolume at least 1. The exact rank-volume identity (orthogonally project the domain lattice off the primitive kernel) therefore gives

```math
 \mathrm{vol}_{r_{j+1}}(A^{\mathsf T}|E_j)\ge D_{j+1}/D_j .
```

Moreover the image covolume is at least the product of D_(j+1) and the positive determinantal divisor Delta_(r_(j+1))(A). Indeed the wedge of an image lattice basis is divisible by this integer in the ambient exterior lattice by Cauchy-Binet; the basis wedge of the primitive target lattice is primitive in that exterior lattice (extend to a unimodular integer basis). The integer index of the image in the target is therefore divisible by this determinantal divisor. This includes rank zero with Delta_0=1.

On E_j, which is contained in V, the block A^T restriction is exactly X^T restricted to E_j, with zero K component. Its rank-volume is at most the top-r_(j+1) singular product of X. Define Htop_i to be the normalized logarithm of that product (0 when r_i=0); let A_i bound the sum of top r_i squared singulars of X divided by R. Then

```math
 \boxed{L_j\ge L_{j+1}+\frac{\ln\Delta_{r_{j+1}}(A)}{R}-Htop_{j+1}},\qquad
 Htop_i\le\frac{b_i}{2}\ln(A_i/b_i).
```

The endpoint b_i=0 is interpreted by the rank-zero convention, including Htop_i=0. The inequality is independent of the earlier forward discriminant identity: it uses a different integral map. It telescopes, so for any n>=0,

```math
 L_j\ge L_{j+n}-\sum_{t=1}^n Htop_{j+t}
 +\frac1R\sum_{t=1}^n\ln\Delta_{r_{j+t}}(A).
```

Drop the nonnegative arithmetic terms if unknown. It is valid to use any independently verified terminal L_(j+n) lower bound. Substitute this improved lower bound into the *raw* unfiltered transfer once, rather than combining multiple lower bounds on the same determinant as additive losses. If using an alternative compensated forward-transfer argument, retain it as an independent resource.

## 2. Rank-area bound with no later rank variables

The differences r_i-r_(i+1) are nonnegative and nonincreasing, by the Jordan block ranks for the zero-primary of X (all nonzero-primary summands have constant rank). Put ell=b1-b2>=0 and delta_j=b_j-A0 for j=1 or 2. Then b_(j+t)>=b_j-t ell. The inequality x ln x>=x-1 gives -Htop_i >= (b_i-A0)/2, valid also for rank zero. Hence, for every integer n>=0,

```math
 \boxed{L_j\ge L_{j+n}+\frac{n\delta_j}{2}-\frac{\ell n(n+1)}{4}}.
```

Since positive-volume primitive lattices have D>=1, discard the terminal L if desired. For delta_j>0 and ell>0, set n=floor(delta_j/ell); the resulting lower bound is at least delta_j²/(4 ell)-delta_j/4. Indeed if delta_j/ell=n+f, 0<=f<1, the difference after multiplication by 4/ell is f(1-f)>=0. If ell=0 and delta_j>0, arbitrarily large n is contradictory. For delta_j<=0, the following affine family is also valid provided kappa>=1/2 (its right side is then nonpositive):

```math
 \boxed{4 L_j\ge (2\kappa-1)\delta_j-\kappa^2\ell\quad(\kappa\ge1/2)} .
```

This is the quadratic tangent from delta²/ell >= 2 kappa delta-kappa² ell when delta>0; the zero ell endpoint follows from the impossibility above. It is a convenient family of affine necessary inequalities in the first two ranks and the original energy. No upper limit on the dimension or length of a nilpotent chain is needed.

For a tighter fixed horizon, the top-r2 energy cap A2 may replace A0 in every subsequent Htop bound, since later ranks are no greater than r2. The terminal two-log direct bound yields for j=1 or 2 and any integer n>=1

```math
 L_j\ge (\ln2)(b_j-n\ell-A_2-\eta_E)+\frac n2(b_j-A_2)-\frac{\ell n(n+1)}4,
```

where eta_E=||U|E1||²/R. All signs are valid even if the terminal rank proxy is negative, since the actual terminal rank is nonnegative. Use the maximum over these alternative lower bounds, and the independently audited direct image/Gram bounds. These constraints need not be individually tight.

## 3. Diagnostic and scope

At the earlier rounded outer tuple b1=1.098279, b2=1.071667, eta=.051107, eta0=.050288, with u2=.988967, the direct Gram lower for L2 at scale L=.901 is .117432778 (outward lower, see direct theorem). The upper on Htop2 is approximately -.092. Thus the reverse step forces L1 above .209, independently of the earlier assigned L1=.015091; the first-power direct Gram lower alone was .135199617. These rounded numbers illustrate the gain, not a new domain certificate. The rank-area bound with no top-energy split is also strictly positive at this point.

Two independent algebraic proofs were reviewed, one via the integral transpose restriction above and one via the induced injective map on primitive lattice quotients, whose dual exterior volume is bounded using Hodge star. No full-domain closure or additional Lean verification is claimed.

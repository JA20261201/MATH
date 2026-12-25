# Active rational Gram nil-deficit resource for d=4 (unrestricted)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This is a necessary inequality, not a full q33 theorem. Use the established reduction A integer, K=ker(A+4I), s=dim K, P=P_K, X=P_{K^perp} A|_{K^perp}, U=P_K A|_{K^perp}, R=||A||_F²−16s>0. Set Z=ker X, E=K1^perp=(K⊕Z)^perp, r=rank X, b1=r/R. Decompose U=U0+UE on Z and E, with η0=||U0||²/R, ηE=||UE||²/R, η=η0+ηE. Let L1=(ln D1)/R, where D1 is primitive lattice covolume of E (also of K1). Let L0 be the generalized zero-primary space of X, N=X|L0, j0=rank N/R and v0=||N||²/R. The active nil domain M=L0∩Z^perp⊂E has dimension rank N and ||X|M||²=||N||² (since ker X=ker N⊂L0). On E the injective map A has Gram T=A|E* A|E=X|E*X|E+UE*UE, positive definite. Its positive eigenvalues μ_i have sum R(1−η0). The trace on M is ≤R(v0+ηE). The sum of the smallest rank N eigenvalues is bounded by that trace (Ky Fan minimum principle). Therefore
  Σ_i(1−μ_i)_+ ≥R(j0−v0−ηE).

## Rational integral polynomial at 0 and 1

Choose an integer basis matrix V of the primitive lattice E∩Z^n. G=V^TV positive integer matrix with det G=D1². H=V^T A^T A V positive integer matrix. The Gram T in orthonormal coordinates is similar to G^-1 H, so the polynomial P(t)=det(tG−H) is integer with leading coefficient D1². Divide off all exact roots 1 by the monic integer polynomial (t−1) once per multiplicity, obtaining P*(t) still in Z[t] with the same leading coefficient. Its remaining nonzero, nonunit roots have
  Σ_{μ_i≠1} ln μ_i ≥−2 ln D1,     Σ_{μ_i≠1} ln|μ_i−1|≥−2 ln D1,
since |P*(0)| and |P*(1)| are nonzero integers. Empty product safe since D1≥1. Indeed first sum equals full log det T; as T>=X|E*X|E, it is also ≥2 ln vol(X). Define λ0=(ln vol X)/R, finite since r>0 (the empty rank case is trivial).

Use the audited [Gram negative-part scalar inequality](Q33-Gram-Negative-Part.md), for x>0,x≠1:
  x−1−1.30 ln x−0.72 ln|x−1|≥1.55 (1−x)_+.
Sum only nonunit roots; unit deficits and trace excess zero. It yields both
  1.55(j0−v0−ηE) ≤1−η0−b1+4.04 L1,                 (G1)
  1.55(j0−v0−ηE)+2.60 λ0 ≤1−η0−b1+1.44 L1.         (G2)
The second follows from PSD determinant comparison and does not add to first. If Smith Δ_r(A|lattice E) known, P*(0)=det H≥ Δ² adds an independent improvement; not required.

Scalar elimination weakens (G1) by writing ηE=η−η0 and dropping +2.55η0:
  j0≤v0+(1−b1+1.55η+4.04 L1)/1.55.
Use any *valid upper* on L1, e.g. raw U1−req1, not an unjustified already-discounted transfer. Combine with necessary q33 norm-aware row from structural bridge E0≥R(v0+η0):
  928 j0−850(v0+η0)>107(1−16g).
It holds for strict counterexample E<16h only, not equality classification. Dropping η0 and replacing > with ≥ weakens safely.

## Parent scalar certificate

Let g(x)=x−1−1.3 ln x−.72 ln|x−1|−1.55(1−x)_+. For x∈(0,1), g is convex, tangent at .355 gives minimum of linear tangent over [0,1] positive .015773...; for x>1, x>4 derivative positive, tangent at 2.5 positive on [1,4] (minimum margin .016887...). Each log enclosable by parent outward 12-term atanh routine. Independent exact checking verifies these constants; this note does not rely on printed decimals for proof.

## Actual nil cross-energy cancellation (stronger for q33)

Let η_N=||U|L0||_F²/R, so η_N≥η0 and η_N−η0=||U|M||²/R. Trace on M is now exactly R(v0+η_N−η0). The original generalized-zero outgoing row energy E_orig is at least R(v0+η_N) by the invariant W=K⊕L0 graph bridge (see [q33 nil-energy deficit](Q33-Nil-Energy-Deficit.md) §6). Thus writing Δ_N=j0−v0−η_N, the stronger exact active rational Gram resources are
  c Δ_N+(c+1)η0 ≤1−b1+C L1,                  (N1)
  c Δ_N+(c+1)η0+2.6 λ0 ≤1−b1+1.44 L1,       (N2)
where c=1.55,C=4.04. The actual nil deficit required by q33 strict counterexample is
  Δ_N>(1−16g)/32,
  78 j0+850 Δ_N>107(1−16g).
Consequently, dropping η0 safely,
  c(1−16g)/32 ≤1−b1+C L1,
  107(1−16g)≤78j0+(850/c)(1−b1+C L1).       (N3)
Note no η term: the *same* actual nil coupling energy cancels. N2 supplies analogous bounds replacing C L1 by 1.44 L1−2.6λ0. For scalar use λ0≥Huni−δraw+L1 where Huni=(b1/2)ln(A0/b1), δraw=raw U1−req1; then N2 ≤1−b1−2.6Huni+2.6δraw−1.16L1, with L1≥0.

For independent entropy coupling, define B0=1−b1+Cδraw,M=C/2, K=850/c. For any μ>0, variational bound 2L1+μ j0≤2δraw+b1 ln(1+(e^μ−1)v0/A0), since raw transfer pays actual L1 once. Let T(v0)=c_n+s_l v0 bound that log from above via positive rational tangent anchor. Then N3 gives
  c/32−(c/2)g ≤ B0−M μ j0+M b1 T(v0),
  107−1712g ≤ (78−KM μ)j0+K(B0+M b1 T(v0)).
For μ≥1/2, both coefficients of j0 on the RHS are nonpositive. Use independent necessary lower j0≥(107−1712g+850 v0)/928 (dropping η_N≥0). Rearrange to g,v0 rows; coefficients rounded down, RHS up since g,v0≥0. The resulting rows and exact interval signs passed independent mathematical audit.

Optional stronger constants use already certified normalized scalar α=69/50,β=1439/1000 and exact C_* =20761/10000 >β/ln2, Γ=642/275,T=963/400. For an actual strict q33 counterexample, (Γ−C_*)j0+C_*Δ_N>(T−C_*)(1−16g). This follows from norm-aware plus Schur energy X≤R'(=R(1−16g))−E_orig. No newer scalar certification required. All these are necessary below-plateau resources, not equality theorems.

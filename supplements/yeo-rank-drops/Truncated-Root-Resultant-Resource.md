# Two-adic truncated root resultant resource (new mathematical direction)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Status: independently reviewed ordinary mathematical lemma; no new threshold or scalar certificate yet. Unlike prior odd-constant resultant family, it incorporates nonarchimedean lower charges from auxiliary polynomials. Numeric finite-grid diagnostics alone are not proofs.

## 1. Hodge–Newton inequality elementary via exterior powers

Let M be a nonsingular integral n×n matrix and v_i its 2-adic Smith exponents sorted ascending. Let t_i be the valuations of its eigenvalues in a fixed algebraic closure of Q₂, sorted ascending, counted with algebraic multiplicity. Since M integral, t_i≥0. For every k, all entries (k-minors) of wedge^k M are divisible by 2^{s_k}, s_k=Σ_{i≤k} v_i. Thus wedge^k M /2^{s_k} integral and its eigenvalues are 2-adic algebraic integers. The eigenvalues of wedge^k M are every k-fold eigenvalue product (triangularization over algebraic closure); smallest valuation is Σ_{i≤k} t_i. Therefore Σ_{i≤k}v_i≤Σ_{i≤k}t_i. This holds also for k=0; k=n equality from determinant. For any real c≥0,
Σ min(c,v_i)=min_{0≤k≤n}(Σ_{i≤k}v_i+(n−k)c) ≤ min_k(Σ_{i≤k}t_i+(n−k)c)=Σ min(c,t_i).
No normality assumption.

## 2. Improved group inputs

Use previously audited norm-aware higher-power group setup in [higher-power norm and entropy group setup](Higher-Power-Norm-Entropy.md). Remove saturated generalized −d and zero primary lattices. In notation there, residual A'' nonsingular, C''=dI+A'' nonsingular, G'' 2-primary coker C''. For selected capped subgroup G and Q=G/(G∩G0)≤G'', D=d^jG/d^j(G∩G0) is quotient of Q with exponent≤2^{q'}, q'=q−(j−1)b≥b. Let L=q'(h−a), J_j=nilpotent rank. |d^j(G∩G0)|≤d^{J_j}, so L−bJ_j≤log₂|D|.

For a finite 2-group, number of invariant exponents at least k equals dimension of socle of 2^{k−1}G, equivalently dimension of (2^{k−1}G)/2(2^{k−1}G). Thus each such number is nonincreasing under subgroup (socle injection) and quotient (mod2 surjection). In particular truncated exponent sum Σ min(c,ν_i) at any integer c is nonincreasing. Since D exponent ≤2^{q'}, log₂|D|≤Σ min(q',ν_i(C'')). Applying exterior inequality and using residual eigenvalues λ_i:
S:=Σ min(q',ν₂(d+λ_i)), then L−bJ_j≤S.
Likewise standard group inequality log₂|D|≤(q'/b)log₂|D/dD|≤(q'/b)Σ min(b,ν_i(A'')) (since C''≡A'' mod d). Applying exterior inequality again gives
T:=Σ min(b,ν₂ λ_i), then L−bJ_j≤(q'/b) T.
Both S,T contributions from odd-constant monic irreducible factors vanish: product valuation0 and nonnegative individual valuations. Thus sum only over retained even-constant f. Prior bounds instead used V=ν₂ f(−d)≥S and α₂=ν₂ f(0)≥T. No extra usefulness claimed if S=V,T=α₂.

## 3. New nonarchimedean resultant charges

For monic integer auxiliary polynomial g with no common roots with f, roots γ_k algebraic integers, nonzero evaluations g(0) and/or g(−d). All resultant factors may be evaluated in same fixed algebraic closure of Q₂. By ultrametric inequality
ν₂(λ−γ)≥min(ν₂ λ,ν₂γ).
For nonnegative numbers u_k, Σ min(t,u_k)≥min(t,Σu_k). Thus with c0=ν₂ g(0)≥0,
ν₂ Res(f,g)≥Σ_i min(ν₂ λ_i,c0)≥min(1,c0/b) T.
More importantly center at −d:
ν₂(λ−γ)≥min(ν₂(λ+d),ν₂(γ+d)).
With c_d=ν₂ g(−d), obtain
ν₂ Res(f,g)≥Σ_i min(ν₂(λ_i+d),c_d)≥min(1,c_d/q') S.
These are separate lower bounds; take either or maximum, not sum unless independently justified. For ordinary positive real logarithm, resultant nonzero integer gives ln|Res|≥ln2 times valuation. For odd g both may vanish except c_d could be positive only if g0 even (d even).

## 4. How to combine with scalar certificate, including exceptions

Suppose a globally certified pointwise inequality away from zeros
ln|d+z|+α ln|z|²+Σ w_g ln|g(z)|²≤β|z|²
with nonnegative α,w_g. For each auxiliary choose T-charge κ_g=min(1,c0/b) or S-charge κ'_g=min(1,c_d/q') (or convex mixture with weights summing≤1, optionally no charge). For f with no common roots,
K S+2 A_T T ≤ (β/ln2) X,
where K=1+2 Σ_{S-charge} w_g κ'_g, A_T=α+Σ_{T-charge} w_g κ_g, X=sum squared complex root moduli. This follows by log resultant and V≥S, α₂≥T. If f contains any irreducible factor e dividing some auxiliary g, remove all such copies before summation; then need verify each exceptional orbit directly:
K S_e+2 A_T T_e≤(β/ln2) X_e.
A sufficient check uses S_e≤ν₂e(−d), T_e≤ν₂e(0), X_e≥deg(e)·|e(0)|^{2/deg(e)} (AMGM), or sharper exact algebraic energy. If exceptional check fails, cannot drop orbit; keep exception variables/slack or reject chosen auxiliary. Pointwise roots −d and0 already absent.

Then since S≥L−bJ_j and T≥(b/q')(L−bJ_j), nonnegative K,A_T give
(K+2b A_T/q')(L−bJ_j)≤(β/ln2)X.
For d4,b2 normalized char resource C=β/[ln2(2K+8 A_T/q')], i.e. denominator 2+4Σ w_g κ'_g+8 A_T/q'. The old odd-only family has K=1. New direct S charges potentially have much higher leverage than even constant T charges.

A promising class is monic g(z)=z^m+(z+4)h(z), h integer polynomial degree≤m−2. Then g(−4)=(-4)^m, valuation 2m. At q'=34, degree m≥17 gives maximal S-charge κ'=1, even though g can have all complex roots near unit circle if h small. Need exception factoring/check and exact scalar interval proof for selected nonzero weights. No new threshold is asserted.

## 5. Numeric exploratory diagnostic

Finite sampled LP only (not certificate): even-constant auxiliaries z±2,z−4 and irreducible z²+bz+c, c∈{±2,±4}, b in small integer range, with T-charge, did not improve normalized q34 or q32 point LP; all fitted even weights zero. A joint trace/degree point LP with even T-charge also returned all even weights zero (known rational q34 witness retains positive slack). A finite numerical diagnostic of selected high-valuation centered auxiliaries likewise did not materially close the relaxation. This is not an optimality result or a scalar certificate.

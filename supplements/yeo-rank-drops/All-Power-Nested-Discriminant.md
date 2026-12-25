# All-power nested kernel discriminant resource (power-to-B1 method)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary theorem extending [the second-transfer resource](Nested-Discriminant-D2.md); no numerical full-domain certification. Key: use X^(i−1) on new nilpotent layer, target ker A graph for EVERY i, so no growing graph angle. Restore ranks b1,b2,…,bj through exact orthogonal quotient layer compensation. This is independent alternative to previous repeated-rank-j entropy.

## A. Determinant propagation

K=ker C,V=K⊥, A=[−dI,U;0,X], π=P_V. B_i=ker A^i,Z_i=ker X^i,K_i=K⊕Z_i=K+B_i=ker(CA^i). Primitive integer lattice Λ_W=W∩Z^n with covolume det Λ_W. D_K=det Λ_K,D_i=det Λ_{K_i}, E_i'=det πΛ_{B_i} (π injective), mixing index I_i=[Λ_{K_i}:Λ_K⊕Λ_{B_i}]. Basis projection gives D_i=D_K E_i'/I_i.

H_i=Λ_{K_i}/(Λ_K⊕Λ_{B_i}) embeds in rational K/Λ_K along decomposition K+B_i. H_{i−1}⊂H_i by B_{i−1}⊂B_i. dH_i⊂H_{i−1} because A(k+b)=−dk+Ab∈Λ_{K_{i−1}} for b∈B_i. H_i/H_{i−1} quotient of free Λ_{K_i}/Λ_{K_{i−1}}, rank l_i=dim Z_i−dim Z_{i−1}=r_{i−1}−r_i. Hence I_i/I_{i−1}≤d^{l_i}.

For i≥2, X^(i−1) maps πΛ_{B_i} to πΛ_{B1}. Exact kernel πΛ_{B_{i−1}}: if X^(i−1)πx=0 for x∈B_i then A^(i−1)x∈K∩B1=0. Image lifts to integer A^(i−1)Λ_{B_i}⊂Λ_{B1}. B1 is graph U0/d over Z1=ker X, U0=U|Z1. Thus projected image lattice determinant≥exp(−||U0||²/(2d²)) for every i: integer lifted image determinant≥1, orthogonal projection of graph subspace has volume scale at least det(I+T^T T)^−1/2≥exp(−||T||²/2), T=U0/d. Exact rank-volume identity on lattice πΛ_{B_i} gives vol_{l_i}(X^(i−1)|Z_i⊖Z_{i−1})≥exp(−||U0||²/(2d²)) E'_{i−1}/E'_i. Consequently D_{i−1}/D_i≤d^{l_i} exp(||U0||²/(2d²)) vol_{l_i}(X^(i−1)|Z_i⊖Z_{i−1}). If l_i=0 spaces equal and bound safe with empty volume1.

Multiplying i=2..j, normalize R>0,L_i=ln D_i/R,b_i=r_i/R,η=||U||²/R:
L_j≥L1−(b1−bj)ln d−(j−1)η/(2d²)−Σ_{i=2}^j ln vol_{l_i}(X^(i−1)|Z_i⊖Z_{i−1})/R. (A)
All angle costs SAME small U0, no T_i growth.

## B. Factor each compensating power into orthogonal quotient layers

Set W_t=im X^t, W0=V, Z0=0. For i≥2,t=0..i−1 define Q_{t,i}=(W_t∩Z_{i−t})⊖(W_t∩Z_{i−t−1}); dim=l_i (nil Jordan chains of length≥i). X induces isomorphism Q_{t,i}→Q_{t+1,i}, t≤i−2, via orthogonal quotient projection: maps W_t∩Z_{i−t} onto W_{t+1}∩Z_{i−t−1} and lower denominator onto lower denominator (lift any y in im X^{t+1}, its preimage in W_t automatically in corresponding kernel). Kernel on quotient zero. The determinant product of these maps equals vol_{l_i}(X^(i−1)|Q_{0,i}), because projected-out vectors at stage t lie in a kernel killed by all remaining factors; final quotient Q_{i−1,i}=W_{i−1}∩Z1 with denominator0. Q0,i=Z_i⊖Z_{i−1}. This is exact composition, not a missing-angle estimate.

For fixed t<j, raw j-factor domain Q_t^raw=W_t⊖(W_t∩Z_{j−t}) of dimension r_j. Extra layers Q_{t,i} for i=t+2,…,j are mutually orthogonal inside removed kernel W_t∩Z_{j−t}, and excluded from raw domain. Together raw domain and all these layers decompose W_t⊖(W_t∩Z1), dimension r_{t+1}; omitted first kernel layer killed by X. All extra layers in generalized nil-primary L0. This simultaneous orthogonal energy partition is crucial.

## C. Compensation restores lower-rank nil AMGM factor by factor

Let N=X|L0, v_t=||N|im N^t||²/R,z_i=J_i/R with J_i=rank N^i. W_t∩L0=im N^t. Raw nil reps within Q_t^raw form orthogonal complement of W_t∩Z_{j−t} inside im N^t, dimension J_j; raw nonnil complement is W_t⊖im N^t dimension r_j−J_j. Define ell_i=l_i/R=z_{i−1}−z_i for i≥2, e_{t,i}=||X|Q_{t,i}||²/R (unprojected restriction upper-bounds quotient map). Raw nil input energy≤R(v_t−Σ_{i=t+2}^j e_{t,i}). Total X energy on W_t ≤ top r_{t+1} squared singular energy of X by restriction interlacing and rank r_{t+1}. Normalize A_{t+1}=A0 u_{t+1}, A0=1−η,u1=1, u_{t+1} actual top-energy fraction or safe upper cap. Raw nonnil energy≤R(A_{t+1}−v_t), since domain exactly W_t⊖im N^t. Quotient projections reduce energy; raw factor respects nil subspace, so block triangular determinant AMGM bound
log vol(raw factor)/R≤.5[z_j ln((v_t−Σe)/z_j)+(b_j−z_j)ln((A_{t+1}−v_t)/(b_j−z_j))].
Assigned compensation layers in (A) at this same t contribute ≤Σ_{i=t+2}^j (.5 ell_i)ln(e_{t,i}/ell_i) by AMGM (each determinant factor in exact power factorization). Weighted log concavity merges nil energy terms into z_{t+1} ln(v_t/z_{t+1}), since z_j+Σell_i=z_{t+1}; b_j−z_j=b_{t+1}−z_{t+1} counts all nonzero eigenvalues, constant. Therefore raw plus assigned compensation factor upper
.5[z_{t+1}ln(v_t/z_{t+1})+(b_{t+1}−z_{t+1})ln((A_{t+1}−v_t)/(b_{t+1}−z_{t+1}))]
=(b_{t+1}/2)ln(A_{t+1}/b_{t+1})−(b_{t+1}/2) KL(z_{t+1}/b_{t+1} || v_t/A_{t+1}).
Zero-count terms zero by limits. Every extra energy used once, indexed distinct t,i. Last t=j−1 no compensation, ordinary rankj AMGM.

## D. General unfiltered torsion resource

J=A^T C A^j has ker K_j (im C A^j⊂im A for j≥1, A^T injective there). Exact torsion-volume denominator ≥D_j. For any j with the established positive unfiltered transfer requirement req_j, prior normalized raw upper U_j includes baseline (j b_j/2)ln(A0/b_j) for j factors of X^j, plus other factor A^T Y. Subtract L_j lower (A) and replace each raw factor plus its compensation by section C:
req_j≤U_j−L1+(b1−bj)ln d+(j−1)η/(2d²)
+Σ_{t=0}^{j−1}[(b_{t+1}/2)ln(A_{t+1}/b_{t+1})−(b_{t+1}/2)KL(z_{t+1}/b_{t+1}||v_t/A_{t+1})]
−(j b_j/2)ln(A0/b_j). (B)
L1 lower from established kernel discriminant penalty. Artificial upper cap A_i valid since full AMGM expression monotone in A_i at fixed v_t; if v_t itself upper, use variational KL with μ≥0. j1 reduces ordinary rank1 loss; j2 exactly prior D2 resource. j≥3 recovers all successive ranks rather than repeated rankj, with explicit compensation constants. Treat as independent alternative constraint: do not separately subtract same determinant/energy loss from raw U_j then apply original j-factor entropy; that would double count. Independent mathematical audits passed, including the direct power-to-B1 lattice map, quotient-layer factorization, energy caps and endpoints. The j2 exact point diagnostic is supplied in the companion note; the full all-j formula has not been used to close any new whole parameter domain. No unrestricted q34 claim or Lean theorem count.

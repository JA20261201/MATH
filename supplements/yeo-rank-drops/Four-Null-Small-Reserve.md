# Four-nullity full-length bound up to one extra bit at small reserve

JA20261201 and GPT · Written proof and exact finite integer envelope, independently audited. Not peer reviewed or end-to-end Lean.

**Theorem.** If A is a principal strong block with geometric and algebraic −4 multiplicity four and E=64+R, 0≤R≤47, then the finite q32 clipped excess S≤2R+1. Consequently the full length is at most 2E+1. This is not full length S≤2R for arbitrary R.

At R=0, A is minus four times an orthogonal projection by equality in the kernel Frobenius bound, so C²=4C and the finite excess is zero.

For a nontrivial strongly connected integral block A with g=a=4, E=64+R, 1≤R≤47, write S for total q32 capped finite excess length. Test S≥2R+x for x=2,3, j finite excess count. The fixed-nullity finite-domain bound at the end of [Triple-Null-Full-Length](Triple-Null-Full-Length.md) gives j≤29 (we allow 30). Its proof uses the normalized cofactor bound and p≥1+65g/8, K≥5g+2. In particular p≥34 and K≥22. Its stronger uncombined cofactor gives
64−x/2 ≥ 3+p+α(22−p)+max(j,z−4), α=ln(5/4)/ln4<.161.
Replacing α by .161 weakens strictly, since p≥34; the integer driver rejects equality as well.

With w=E−rank A≥54, z=w+1−p≥0 and r=R+60−w≥0, follow the notation and inequalities of [Triple-Null-Full-Length](Triple-Null-Full-Length.md) unchanged, with 3→4 and 45→60 (the latter equals (16−1)g). Then e=max(0,4+j−z), P0=(z+1)^2 16^e, j2=max(0,ceil((2R+x−j)/31)). The actual glue length L satisfies L≥max(0,2e,4+j−c+e,2(4−c)+j+j2). Write P=max(P0,(c+1)^2 4^L), B=w−4F(16)−.4591 lnP; we need x/2≤B+60−w and 1.08a0 ln2≤B. Hence P<2^20 and L<10; allowing 30 is safe. The driver also rejects w55,P≥64 and w56,P≥400 using the two separately verified [four-kernel Gram barriers](Four-Kernel-Gram-Barriers.md).

Gram upper: if R≤16r, tangents at 16 and R/r give G≤16^4(R/r)^r; otherwise ordinary AM–GM over r+4 positive roots gives G≤((64+R)/(r+4))^(r+4) (also valid r=0). The residual root degree m≤min(r,R); if c=0 then m=r, else m≤r−c. Put D=2m+2(w−60)+x, D0=max(0,D+2 max(0,c−j)), v=max(D0,D+8−L), a0=2 floor(D0/32)+min(2,D0 mod32).
The strengthened degree-retaining orbit estimate is V≤2.074m+2B−1.16 ln2 α0. Substitute the weakest bounds V≥v,α0≥a0. Schur and trace give R^m≥4^a0 m^m and (16m+R+8T)^m≥4^v m^m with T=min(p−18,floor(sqrt(mR))). For the first bound on T, remove positive diagonal entries and use the quarter-unit numerical-range argument on the exceptional eigenspace: p−sum positive diagonal squares≥34, whence residual trace ≤16+p−34. If m=0 then v=a0=0 are mandatory. The driver uses outward rational log lower bounds and exact integer powers.

At x=2,j≤3, 50 profiles before structural exclusion, all nil-only w55,L=0. The 27 with j=2,z=c=6 are impossible by the [signed-column packet lemma](Sevenfold-Packet-Exclusion.md). The 23 remaining have j=1,c=5,z=5 or6. For the latter class, set q'=2R+2. The sole finite excess supplies torsion order 2^(q'+2), hence by the pure nilpotent characteristic annihilator the longest zero chain has rank t≥q'/2=R+1. Its rank is at most J−(c−1)=R+1 because J=r=R+5. It is unique, because a second such chain would imply J≥2(R+1)+3>R+5. Thus T=C A^t has rank one. Adapt the polynomial torsion-transfer argument of [Terminal-Chain-Obstruction](Terminal-Chain-Obstruction.md): since v₂((-4)^t)=q', its induced image in coker T has order≥4, so gcd(T entries)≥4. On the orthogonal exceptional quotient, adjacent nilpotent kernel-layer blocks give ||X^t||≤((R−||U||²_F)/t)^(t/2); the left multiplication by C on its rank-one range costs at most sqrt(16+||U||²_F). The same monotonicity in U energy gives ||T||_F≤4(R/t)^(t/2)<4. Contradiction.

The scalar filters and matrix proof are ordinary mathematical arguments; neither is yet end-to-end Lean.

With all j≤30, x=2 gives 67 projected rows: exactly the above 27 signed packets and 23 terminal rows, plus 17 profiles (w,R,m,j,c,L,v)=(57,16,1,4,5,3,3), z=8,…,24. In the latter profiles the sole nonzero residual eigenvalue λ is an integer different from −4, and v₂(4+λ)≥3 means λ≡4 mod8. By Schur, λ²≤R=16. Hence λ=4, spending the entire residual Frobenius energy. Equality in Schur forces the residual block to be normal, indeed orthogonally diagonalizable because all residual eigenvalues are real. All zero Jordan blocks have rank zero. This contradicts J=r−m=18.

Testing x=3 is unnecessary once x=2 is excluded. The x=2 run together with the three disjoint exact exclusions proves S≤2R+1 for every tested strong block (g=a=4, R≤47). There is no assumption that only three positive local excesses occur.

[Exact complete scalar replay](evidence/four-null-small-reserve.py) · [receipt](evidence/four-null-small-reserve.log).

## Independent composition consequence for the seventh drop

At q32, suppose E≤111 and h≥7. The [prior near-saturation proof](Ideal-Seventh-Drop.md) reduces to global E111, geometric and algebraic multiplicity four. If every singular strong block has nullity at most three, the previous full-length theorem applies. Otherwise there is a unique block of true nullity four, necessarily semisimple (algebraic multiplicities add in the block triangular ordering and global a=4), and all other blocks are nonsingular. Its energy is at most111; this theorem gives L32(C_core)=128+S≤2E_core+1. All other diagonal blocks satisfy L32≤2E_i, and the [arbitrary-coupling composition inequality](SCC-Primary-Composition.md) charges 2 units of clipped length per off-block energy unit. Thus L32(C)≤2E+1≤223, while seven high factors require L32≥224. This supplies a second proof of [F₇=112](Ideal-Seventh-Final.md) without a global interval forest. The two proofs share established upstream ingredients but eliminate the final case in different ways.

**Later result:** [All-reserve extension](Four-Null-All-Reserve.md) removes R≤47 from the one-bit local bound.

# Liftable kernel cross-charge for truncated Smith mass

JA20261201 and GPT · 25 December 2026 · Independent written proof with exact finite controls; not peer reviewed, no priority claim.

For an integral square matrix B, write v_i(B) for its Smith 2-adic valuations, with infinity for a zero factor. Put H_t(B)=sum_i min(t,v_i), L_{b,M}(B)=H_M(B)−H_b(B), where 1≤b<M. As in [SCC composition](SCC-Primary-Composition.md), an upper triangular coupling C=[B1 U;0 B2] has exact difference L(C)−L(B1)−L(B2)=i_b−i_M, where i_t is log₂ of the image size of the modular obstruction from ker(B2 mod 2^t) into coker(B1 mod 2^t). The following result bounds this difference using only the two diagonal Smith profiles and the cross-block rank, independently of the integral bases.

## 1. Two-sided lifting bound

Let
    lambda(B)=sum_i [min(b,v_i)−max(0,b−max(M−v_i,0))],
using max(M−infinity,0)=0. This is nonnegative. Equivalently each finite valuation 0≤v<M contributes min(v,b,M−b,M−v), and all v≥M, including infinity, contribute zero.

Then
    L(C) ≤ L(B1)+L(B2)+min(b rank_Q U, lambda(B1), lambda(B2)).       (1)

Proof. Reduce the kernel K_M=ker(B2 mod 2^M) modulo 2^b to a subgroup R of K_b=ker(B2 mod 2^b). Smith reduction commutes with integral reduction; for a single valuation v, the allowed kernel coordinates modulo 2^M are precisely multiples of 2^max(M−v,0). Their image modulo 2^b has log-order max(0,b−max(M−v,0)). Thus log₂[K_b:R]=lambda(B2). The modular obstruction map on R is the reduction of the obstruction map on K_M, since reducing both the relation and its representative commutes with multiplication by U. Its image size is therefore at most 2^i_M. The image of K_b has index over the image of R at most [K_b:R], by the induced surjection of quotient groups. Hence i_b−i_M≤lambda(B2). Transpose C and interchange the two diagonal blocks; H_t and hence i_t are unchanged by this transposition since they depend only on the Smith profile and the diagonal profiles. Apply the same argument to B1 to get i_b−i_M≤lambda(B1). Finally i_b−i_M≤i_b≤b rank_Q U by rectangular Smith reduction of U. This proves (1), including singular blocks and arbitrary rank couplings.

The four-way minimum formula for lambda follows by considering v≤M−b and v≥M−b separately: if v≤M−b the expression is min(v,b); otherwise it is min(v,b)−b+M−v, which is min(M−b,M−v).

In particular if either block has only unit/long Smith factors (v=0 or v≥M), coupling cannot increase the combined truncated length at all, regardless of U. The earlier rank-one connecting formula remains a sharper exact diagnostic when the actual bridge is known, not a prerequisite for (1).

## 2. Application to arbitrary SCC coupling

Let d=2^b, A integral, C=dI+A, E=||A||_F²; order the diagonal strongly connected blocks A_i in a topological order and write C_i=dI+A_i. Define U_i as the top-right submatrix with rows in the preceding block prefix and columns in the new block i. By (1),
    L(C) ≤ sum_i L(C_i)+sum_{i≥2} min(b rank_Q U_i, lambda(C_i), lambda(C_{<i})),
where C_{<i} is the full preceding principal prefix, with its actual coupling retained. One may omit the last lambda for a certificate based solely on individual local profiles; reverse the ordering and transpose for another bound, then take the better valid total. Never add two independently derived credits.

At d=4,b=2,M=35, lambda(C_i) counts one bit for each finite valuation 1 or 34, two for 2 through 33, and zero for 0 or ≥35. Thus if local excesses above the target beta E_i (beta=33/16) sum to at most
    beta E_cross − sum_{i≥2} min(2 rank_Q U_i,lambda(C_i)),
the whole coupled matrix satisfies 33h≤L(C)≤beta E, hence E≥16h for h of all dimensions. This allows local deficits to be paid by unused directed cross-block energy. For the ideal precision q=32, one may use b=2,M=34,beta=2 instead, with the same argument. No assumption of local −d semisimplicity, or actual global kernel equal to a direct sum, is needed. The inequality is a sufficient certificate based on local Smith computations; not a claim that every matrix satisfies it.

## 3. Strict examples and reproduction

For d=4, C1=[0], C2=[4], U=[1], both block lengths total M−2 and the coupled Smith factors are 1,0, so L(C)=M−2. The earlier rank charge allows two extra bits; (1) allows zero, since lambda(C1)=0. This also demonstrates why a long/free factor and short factor cannot always be combined into an extra long factor.

For C1=C2=[4], U=[1], C has Smith valuations 0,4. At b=2,M=35 its length is 2, while both original lengths are zero: both lambda=2 and rank U=1. The cross charge in (1) is exactly attained. For arbitrary b,M the exact controls include independent determinantal divisors on signed dense, sparse, singular and high-diagonal examples; finite tests do not replace the written proof.

[Exact control source](evidence/liftable-kernel-cross-charge.py) · [Native receipt](evidence/liftable-kernel-cross-charge.log).

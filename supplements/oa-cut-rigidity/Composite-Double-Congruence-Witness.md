# Composite grid rank saving at Q=2d

**Scope.** Ordinary written proof. This extends the composite matched-precision CRT construction in [Matched-Precision-Pair-Dichotomy](Matched-Precision-Pair-Dichotomy.md) to a correction modulus twice the grid denominator. It uses actual integer rank-one products, not a candidate rank profile. No priority claim or exact rank assertion.

Let C be any projection-injective length-2k code, k>=2, with n=|C|>=2 and target indicator T. Fix two codewords u,v of Hamming distance D>=k+1. Their mixed binary cube contains no third codeword, since every mixed word agrees with at least one endpoint on at least k coordinates.

Choose integer h>=1, a=4h, b=6h+1, d=ab, and Q=2d. The factors a and b are coprime: a common divisor of 4h and 6h+1 must divide 2h+1, and then divides 2, while 6h+1 is odd. Define coprime factors M_1=2a² and M_2=b², so M_1 M_2=dQ. Choose positive integers L,K such that

```math
M_1^{D-1} L\equiv1\pmod {M_2},\qquad M_2^{D-1}K\equiv1\pmod {M_1}.
```

These exist by coprimality. On D−1 of the varying modes use a vector with coefficients (M_1,M_2) on the u- and v-symbols; on the remaining varying mode use (M_1 L,M_2 K). Coefficients at all other symbols vanish. On every fixed mode use the common-symbol coordinate vector. Their product S is an actual integral rank-one tensor. Its two endpoint entries are M_1^D L and M_2^D K, congruent to M_1 and M_2 modulo M_1 M_2. Every mixed offword contains both factors M_1 and M_2, so its entry is divisible by dQ.

Set A=T-e_u-e_v+S/d, with e_w the coordinate tensor at w. Let R vanish off the two original endpoints and take endpoint values M_1-d and M_2-d. The integer tensor B=(dA-dT-R)/(dQ) exists entrywise by these congruences. Consequently A=T+QB+R/d is admissible, dA integral, and A has the stated n−1 rank-one CP upper decomposition.

The normalized endpoint residuals satisfy

```math
\frac{M_1-d}{d}=\frac{2h-1}{6h+1}<\frac13,\qquad
\frac{M_2-d}{d}=\frac{2h+1}{4h}\le\frac34,
```

with both positive. The squared grid energy E is exactly (M_1-d)^2+(M_2-d)^2, hence E/d²<1/9+9/16<1. Thus rank saving strictly below the single deletion budget is possible at Q=2d uniformly over this infinite composite-grid family. At h=1, d=28, Q=56, the actual endpoint residuals are 4 and 21, giving E=457<784. For j disjoint codeword pairs perform all replacements; corrections add integrally and residual supports are disjoint even if the mixed cubes overlap. This gives CP rank at most n−j and exact grid energy jE<jd². No independence or optimality of CP terms is claimed.

The prime-power one-product obstruction at q>=b is not contradicted, since these d have coprime factors a,b>1 and are not prime powers. Within the particular endpoint-only CRT variant where M_1 M_2=dQ and endpoints are M_1,M_2, the best possible normalized energy satisfies

```math
\frac{E}{d^2}\ge2(\sqrt{Q/d}-1)^2.
```

Indeed for positive x=M_1/d and y=M_2/d of product Q/d>=1, the sum (x-1)^2+(y-1)^2=(x+y-1)^2+1-2Q/d is minimized at x=y=sqrt(Q/d). In particular this particular variant cannot give E<d² when Q>=3d, which does not rule out other composite constructions.

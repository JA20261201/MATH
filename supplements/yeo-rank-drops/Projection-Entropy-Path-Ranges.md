# All fractional residues: sharp entropy, linear support and cofactor paths

JA20261201 and GPT · 25 December 2026 · Independently checked written implications; not peer reviewed.

Use the original integer-grid reduction with d=2^b≥4, D=d², q≥1, t=ceil(q/b), δ=q/b−t+1, α=log_d(1+1/d). Put

    c_s = 1/4 if 4≤d<16, and d/12 if d≥16,
    θ₀ = 1/4 if d=4, and 2 ln D/(D−1) if d≥8.

Then for every q with 0<δ<1 and t≤D,

    q/b ≤ (1−δ−α)D/2 + δ(D−1−θ₀) + α(d+1)
                          + (1−δ−α−2δθ₀)c_s/2                    (1)

implies F_k≥tk for every n≥k, and F_k=tk for n≥(t+1)k. At the integer residue δ=1 the criterion is

    t ≤ (1−α)S(D)+α(d+2),  t≤D,                                 (2)

where S(D) is the verified [five-factor Gram value](Five-Factor-Gram-Resultant.md). At integer precision in this range the norm transfer below gives the much stronger t≤1+S(D). The ordinary signed-path construction gives the upper bounds. These are sufficient conditions, not the full optimal range.

## Proof

Extend the [projection entropy](Projection-Entropy.md) argument to a variable tilt at d≥8. Set γ=ln D/(D−1), θ₀=2γ and use a=1,c=γ in the same scalar F; its minimum is ln(1+3γ)−2γ≥0 since γ≤1/6 and ln(1+3γ)≥3γ/(1+3γ). The derivative at x≥D is 1+3γ−1/x≥2γ. The same determinant/coordinate-entropy cancellation therefore gives

    w+θ₀(2e−v−Ds) ≥ (D−1−θ₀)s

in every active rectangular block, and w+2θ₀(p−1)≥[D−1−θ₀+θ₀D]g in every singular weak block. At d=4 use the sharp quarter tilt already proved. The [quarter support theorem](Quarter-Unit-Square-Support.md) and [linear-in-base improvement](Linear-High-Base-Square-Support.md) give p−1≥(D+c_s)g/2. The independent [cofactor theorem](Residual-Component-Cofactor.md) gives K≥(d+1)g+γ_K−1, where γ_K=min(d−1,log_{1+1/d}2)≥2.

For a mixed weak component, use the two normalized cofactor inequalities from the [primitive normalization](Normalized-Null-Cofactor.md). Their interpolation at δ gives

    e ≥ t(h−g)+(1−δ)(g−1)+(1−δ−α)p+δw+αK.                     (3)

For noninteger q/b put ρ=(1−δ−α)/(2δ). Then ρ≥θ₀ for every dyadic fractional residue under consideration. At d=4 this follows from δ=1/2 and θ₀=1/4. At b≥3 it is enough to check 4(b−1)γ+bα≤1 for δ≤1−1/b. At b=3 the left side is <.70 and both its terms decrease thereafter: b(b−1)/(4^b−1) decreases and bα=ln(1+1/d)/ln2 decreases. Add 2(ρ−θ₀)(p−1)≥(ρ−θ₀)(D+c_s)g to the tilted inequality. Substitute into (3). The coefficient of g in e−th is nonnegative by (1), and the constant contribution α(γ_K−2) is nonnegative. Importantly, the support gain c_s is only charged to the *remaining* coefficient after the tilt, not reused in the tilted budget.

For δ=1 and t=q/b, suppose e≤th−1 in a mixed weak block. The first normalized cofactor inequality gives (1−α)p≤(t−1)g−(h−g)−αK. Insert this upper bound into the second, using w≥S(D)g, to obtain

    e ≥ th + [(1−α)w+αK+(α−t)g+α(h−g)]/(1−α).

The correction is nonnegative under (2), a contradiction. Nonsingular and purely singular weak blocks satisfy e≥th directly (t≤D), so summation proves the result for arbitrary dimensions.

## Interpolate the degree-free norm inequality

Put u=q/b, Q₀=1+S(D), A₀=(1−α)(D+c_s)/2+α(d+1). At q≥b and u≤D the [norm-aware orbit transfer](Norm-Orbit-Transfer.md) gives e≥u h+(Q₀−u)a. Also A₀≤Q₀: d+1≤D/2, c_s≤D/2 and Q₀≥D−ln D, with ln D≤D/4. Thus if u≤(1−δ)A₀+δQ₀ then u≤Q₀, so e≥u h+(Q₀−u)g because a≥g. Independently the first normalized cofactor inequality, using p≥1+(D+c_s)g/2 and K≥(d+1)g+γ_K−1, yields

    e ≥ (u+1)h+(A₀−u)g+α(γ_K−2).

Combine these inequalities on each mixed weak block with weights 1−δ, δ, giving e≥th whenever

    u ≤ (1−δ)A₀+δ Q₀.                                         (4)

The other weak blocks again obey e≥th by t≤D. At δ=1, (4) becomes t≤Q₀ directly, yielding exact path cost with a gap from D only of logarithmic order at integer precision. This is stronger than the previous integer criterion. The two different fractional criteria (1) and (4) may be used by taking their maximum; this is not a summation of two energy budgets.

## Exact endpoints

The [exact rational checker](evidence/entropy-norm-combined-exact.py) compares with the immediately preceding unrounded square-star/five-factor criterion at every residue b=2,…,16. It verifies 135 strict integer-cutoff gains (all compared residues), including several gains larger than a single t. This comparison is not a claim of strict improvement over every other possible earlier theorem. Some examples:

| d | q | t | sufficient n for exact F_k=tk |
|---:|---:|---:|---:|
| 4 | 21 | 11 | 12k |
| 8 | 152 | 51 | 52k |
| 8 | 183 | 61 | 62k |
| 16 | 883 | 221 | 222k |
| 16 | 1008 | 252 | 253k |
| 32 | 4584 | 917 | 918k |
| 256 | 491455 | 61432 | 61433k |
| 1024 | 10485670 | 1048567 | 1048568k |
| 65536 | 68719476512 | 4294967282 | 4294967283k |

Each lower bound applies already for all n≥k. The new contribution is not just a collection of endpoints: at integer precision the entire range t≤floor(Q₀) follows from norm transfer, and the entropy tilt works for every noninteger residue and the active-square gain grows linearly in d at large bases. General saturation at all precisions is not asserted.

[Native exact replay](evidence/entropy-norm-combined-exact.log).

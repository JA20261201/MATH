# q33 inner shells: three further complete domains

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Starting from the [nine-shell theorem](Q33-Positive-Outer-Shells.md), a potential quarter-grid q33 candidate with E≤16h,h>a must lie in .95<b1<1.08, .9<b2<1.04, .015<eta<.1 and 0<tau<.2. Three further fresh exact rectangles exclude high b1, low trace, and then low cross energy, leaving only

```math
 .95<b_1<1.07,\quad .9<b_2<1.04,\quad .025<\eta<.1,\quad .03<\tau<.2.
```

The exact checker is unchanged from the previous complete nine-shell predicates, except for fresh root initialization and completion assertions. The rank/trace domain clamps remain necessary conditions. In order, the explicit closed rectangles (coordinate order b1,b2,eta,tau) are

| Domain | b1 | b2 | eta | tau | Visits | Splits |
|---|---|---|---|---|---:|---:|
| b1-high107 | [1.07,1.08] | [0.9,1.04] | [0.015,0.1] | [0,0.2] | 2,189 | 1,094 |
| tau-low03-full | [0.95,1.07] | [0.9,1.04] | [0.015,0.1] | [0,0.03] | 2,939 | 1,469 |
| eta-low025-full | [0.95,1.07] | [0.9,1.04] | [0.015,0.025] | [0.03,0.2] | 6,461 | 3,230 |

The union of earlier exclusions and these three complete regions is exact. Every boundary value indicated above is included in the excluded closed rectangles. Native and independent hosted V8 proof-bearing receipts match for all three, totaling 11,589 visits, zero pending, zero failures. This proof does not use the incomplete central prefix, the new spectral-log-deficit predicates, or any point sample. See [source](evidence/q33-inner-shells-exact.js), [native receipt](evidence/q33-inner-shells-native.json) and [independent hosted receipt](evidence/q33-inner-shells-hosted.json). Replay from this supplement with `node evidence/q33-inner-shells-exact.js`, or supply an individual root name.

This narrows the unresolved range, not the unrestricted precision threshold. No new Lean or priority claim.

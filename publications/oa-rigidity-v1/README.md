# Simultaneous-cut rigidity: frozen Lean proof artifact

This standalone Lean project reconstructs exactly the 23 original proof modules from
[JA20261201/MATH, commit 7604fd720bf265953c0a07f8f341712a62c25eeb](https://github.com/JA20261201/MATH/tree/7604fd720bf265953c0a07f8f341712a62c25eeb/supplements/oa-cut-rigidity/lean437/current).
The files in `current/` are byte-for-byte copies of those sources. No later research
extensions or source modifications are included.

The corresponding
[proof guide](https://github.com/JA20261201/MATH/blob/7604fd720bf265953c0a07f8f341712a62c25eeb/supplements/oa-cut-rigidity/lean437/README.md)
specifies the arithmetic-grid model, hypotheses and actual ordinary complex CP
rank minima. The principal interface is `current/Challenge.lean`; the
four proved exact-minimum statements appear in `current/Solution.lean` as
`OACutChallenge.partial_two`, `OACutChallenge.full_two`,
`OACutChallenge.partial_three`, and `OACutChallenge.full_three`.
The selected 23-module snapshot is not a proof of later spectrum extensions,
border CP rank, or additional hypotheses not stated there.

## Reproduce

With Git, elan and network access to the official Mathlib Git repository/cache:

```sh
lake exe cache get
lake build
lake env leanchecker -v Solution
for f in current/*.lean; do
  lake env leanchecker -v "$(basename "$f" .lean)"
done
sha256sum -c SOURCE-SHA256SUMS.txt
```

The Lean version is pinned in `lean-toolchain` (4.37.1), and Mathlib and
its dependency revisions in `lakefile.lean` and `lake-manifest.json`
(Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
All 23 source modules are explicit roots of the default Lake target.
The certXiv configuration selects only this Lean project, with no Python checks.
TCB-0 is a requested hosted replay tier, not a claim that certXiv has assigned it.
The material is not human-peer-reviewed.

## License

The original MITNC-1.1 source-available license and license-scope notice are
preserved without amendment from the original snapshot
([LICENSE](LICENSE), [LICENSE-SCOPE.md](LICENSE-SCOPE.md)).
The original notice refers to an upstream MIT license, preserved at its original
path; this standalone artifact does not contain the upstream Yeo proof.
Third-party dependencies retain their own licenses.

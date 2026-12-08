# The maximum density of Kravitz sets tends to 1/4

A Lean 4 formalization of *The maximum density of Kravitz sets tends to 1/4*.
The main theorem, `Kravitz.density_limit`, proves that the maximum of
`|A| / p` over sets `A ⊆ ZMod p` with `A + A − 2 · A ≠ ZMod p` tends to `1/4`
along the primes.
The `manuscript/` directory contains the Overleaf source as checked on
December 8, 2026.

## Local verification

With Git and Elan installed, run these commands from the repository root.
The Lean and Mathlib versions are pinned in `lean-toolchain` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks that the main theorem and the supporting results depend
only on `propext`, `Classical.choice`, and `Quot.sound`. To replay the
compiled declarations one module at a time in PowerShell, run

```powershell
foreach ($module in @('Basic', 'CircleGrid', 'Covering', 'Progression', 'Fourier', 'AlmostPeriod', 'Removal', 'Main')) {
    lake env leanchecker "Kravitz.$module"
    if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed for $module" }
}
```

## Correspondence with the manuscript

| Manuscript | Lean declarations |
| --- | --- |
| §1, definition of the maximum and interval lower bound | `maximumSize`, `exists_maximumSize`, `intervalExample_missing`, `interval_lower_bound` |
| §2, circle covering and the progression obstruction | `circle_sumset_inequality`, `circleCovering`, `noMissingProgression` |
| §3, Fourier expansion, Parseval, and almost-periods | `representation_fourier`, `fourier_parseval`, `almostPeriods` |
| §4, arithmetic removal and the limit | `arithmeticTriangleRemoval`, `eventual_upper_bound`, `primeFilter_neBot`, `density_limit` |

The compact-circle case of Kemperman’s inequality follows from
Cauchy–Davenport on prime grids. The arithmetic triangle removal lemma
follows from Mathlib’s graph triangle removal theorem using a tripartite
Cayley graph. The final upper bound applies removal to the original set at
both translated values, then deletes the union of the two deletion sets.

The Lean formalization was prepared with OpenAI Codex.

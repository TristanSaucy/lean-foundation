# Frozen Tier 0 challenge

`foundation.ndjson` is the challenge export of `Foundation.foundation_pulls_away_all_axioms` together with the kernel primitives the comparator requires (`Nat.add` through `outParam`, and the `propext` declaration those gadgets mention).

SHA-256: `D03E5D534C0D3DFF9E01019FF31F1934E87E8AC7FA3C52CE00B6167B589E30C4`

CI exports `Foundation` again and passes this file as `--challenge-from-export` and the new export as `--solution-from-export`. Replacing this file is a separate commit from a change to the statement. `Challenge.lean` states the same theorem and is not imported by the library.

Lean 4.36.0 `con-leche` and `con-ron` take one `FILE.ndjson`. They have no `--compare`. `con-agua --compare` is run on this challenge and the fresh solution.

# Frozen Tier 1 challenge

`physicstree.ndjson.gz` is the gzip of the Tier 1 export, including `PhysicsTree.Gauge.ymSpectralSchwinger_cauchySeq_atMostOne` and `PhysicsTree.Gauge.sigma_tower_closes_clay_final`. The first is the proved `n ≤ 1` Cauchy statement and pulls the finite-shell curvature truncation into the export. The `n ≥ 2` tail stays a field of `YMFlatAnalyticResidual` and is not a term in the file. The second is the official Clay discharge: `ClayFinalStatement` from the σ-tower.

Raw export: 386,751,373 bytes. Gzip: 59,213,415 bytes.
SHA-256 of the gzip: `24BC79F01766407ADEE72F16BB1910153643858D8A1CD058BE854CC26BCF5BF5`

GitHub rejects a blob over 100 MB and warns above 50 MB. The gzip is under the hard limit. CI unzips it and uses that file as the Tier 1 challenge.

# Frozen Tier 0 challenge

`foundation.ndjson` is the challenge export of `Foundation.foundation_pulls_away_all_axioms` together with the kernel primitives the comparator requires (`Nat.add` through `outParam`, and the `propext` declaration those gadgets mention).

SHA-256: `D03E5D534C0D3DFF9E01019FF31F1934E87E8AC7FA3C52CE00B6167B589E30C4`

CI exports `Foundation` again and passes this file as `--challenge-from-export` and the new export as `--solution-from-export`. Replacing this file is a separate commit from a change to the statement. `Challenge.lean` states the same theorem and is not imported by the library.

Lean 4.36.0 `con-leche` and `con-ron` take one `FILE.ndjson`. They have no `--compare`. `con-agua --compare` is run on this challenge and the fresh solution.

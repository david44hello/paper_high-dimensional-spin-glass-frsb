# Comparing the statements

`Challenge.lean` states the 37 theorems of `lean/SpinGlassHighDim/Paper/Statements.lean` with their proofs left open. `comparator.json` lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` builds both sides in a sandbox. It checks that each listed theorem is proved in the library with exactly the challenge's statement, using only those axioms.

## How to run

1. Make a new folder. Copy into it `SpinGlassHighDim.lean`, `SpinGlassHighDim/`, `lean-toolchain` and `lake-manifest.json` from `lean/`, and `Challenge.lean`, `comparator.json` and `lakefile.toml` from this folder.
2. In that folder, put the pinned toolchain's `bin` directory first on `PATH`:

       export PATH="$(lean --print-prefix)/bin:$PATH"

   then run

   ```sh
   lake comparator --config=comparator.json
   lake comparator --config=comparator.json --paranoid
   ```

   Each run ends with `Your solution is okay!`. The `--paranoid` run also checks the export with further kernels.

## NanoDa 0.4.32

`comparator.json` enables NanoDa, which the comparator runs as the `nanoda_bin` executable found on `PATH`. To name a NanoDa 0.4.32 binary explicitly instead, copy `comparator.json` to `comparator-nanoda.json` and replace the line `"enable_nanoda": true` by

    "external_kernels": {"nanoda": ["/absolute/path/to/nanoda-0.4.32"]}

with the path to your NanoDa 0.4.32 binary. Then run `lake comparator --config=comparator-nanoda.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

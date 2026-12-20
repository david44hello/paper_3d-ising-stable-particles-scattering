# Comparator configuration

This folder contains the statement-only `Challenge.lean`, `comparator.json`, and `lakefile.toml` used to compare the verified solution library (`IsingStableParticles`) against the locked signatures.

To reproduce the comparison in a workspace containing both `lean/IsingStableParticles` and this folder's `Challenge.lean`, `comparator.json`, and `lakefile.toml`:

```bash
lake comparator
lake comparator --paranoid
```

For a separate check with standalone NanoDa `0.4.32`, supply an `external_kernels` map pointing `"nanoda"` at the standalone `nanoda_bin` binary with `"enable_nanoda": false`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).

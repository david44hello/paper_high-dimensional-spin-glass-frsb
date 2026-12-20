#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json SpinGlassHighDim.lean RegistryChallenge.lean RegistrySolution.lean comparator.json CLAIM_MAP.tsv PrintAxioms.lean FROZEN_STATEMENTS_SHA256SUMS; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done

sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
python3 -B scripts/audit.py --scan

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked package cache is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi

lake --no-cache build SpinGlassHighDim RegistrySolution RegistryChallenge
python3 -B scripts/audit.py
echo 'PASS Build, source scan and mapped declaration audit.'

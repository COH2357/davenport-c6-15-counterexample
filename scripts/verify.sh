#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== Lean version =="
lake env lean --version

echo "== Fetch pinned Mathlib cache (first run only) =="
if [ ! -d .lake/packages ]; then
  lake exe cache get
fi

echo "== Build formalization =="
lake build DavenportCounterexample

echo "== Kernel-check main file =="
lake env lean DavenportCounterexample.lean

echo "== Axiom check =="
lake env lean AxiomCheck.lean

echo "== Main file hash =="
sha256sum DavenportCounterexample.lean

echo "== Independent SAT check (optional, requires python-sat) =="
python3 scripts/independent_sat.py

echo "All verification steps completed."

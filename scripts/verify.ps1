$ErrorActionPreference = 'Stop'
Set-Location (Split-Path -Parent $PSScriptRoot)

Write-Host "== Lean version =="
lake env lean --version

Write-Host "== Fetch pinned Mathlib cache (first run only) =="
if (!(Test-Path '.lake/packages')) {
    lake exe cache get
}

Write-Host "== Build formalization =="
lake build DavenportCounterexample

Write-Host "== Kernel-check main file =="
lake env lean DavenportCounterexample.lean

Write-Host "== Axiom check =="
lake env lean AxiomCheck.lean

Write-Host "== Main file hash =="
Get-FileHash DavenportCounterexample.lean -Algorithm SHA256

Write-Host "== Independent SAT check (optional, requires python-sat) =="
python scripts/independent_sat.py

Write-Host "All verification steps completed."

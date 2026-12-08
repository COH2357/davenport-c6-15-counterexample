# Verification record

Date: 2026-12-09
Machine: local Windows x86_64 workstation
Repository: `COH2357/davenport-c6-15-counterexample`

This file records the verification evidence and the exact reproduction steps.
It is a record of what was run, not a substitute for independent human review.

---

## 1. Environment

| Item | Value |
|---|---|
| Lean | `4.36.0` |
| Toolchain | `leanprover/lean4:v4.36.0` |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Build | Lake, pinned by `lakefile.toml` and `lake-manifest.json` |

The main file imports only Mathlib modules. It does not import platform-specific
modules, `Main`, or any GRH module.

---

## 2. Main artifact

| Item | Value |
|---|---|
| File | `DavenportCounterexample.lean` |
| Size | 54,852 bytes |
| SHA-256 | `3D6AA54B713E42175B4B84FE60FBEA34A58565AA21AAC8E4B75A843029BB8304` |
| Kernel compile | `exit 0` |
| Warm-cache compile time | about 75 seconds |

Command:

```powershell
lake env lean DavenportCounterexample.lean
```

Expected: no output, exit code `0`.

---

## 3. Static guard

Scan of `DavenportCounterexample.lean`:

```text
no sorry
no axiom
no admit
no native_decide
no bv_decide
no unsafe
no partial
no opaque
no # commands
```

The file uses ordinary Lean 4 tactics and the Lean kernel; it does not use
`native_decide` or any external certificate as an axiom. The finite case check
in `global_counts_trivial` uses `decide` over bounded `Fin` types, which remains
kernel-checked.

---

## 4. Axiom check

`AxiomCheck.lean` contains:

```lean
import DavenportCounterexample
#print axioms davenport_counterexample
#print axioms davenport_counterexample_fin15
#print axioms davenport_six_fifteen_not_76
#print axioms davenport_six_fifteen_not_76_fin15
```

Observed output:

```text
'davenport_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'davenport_counterexample_fin15' depends on axioms: [propext, Classical.choice, Quot.sound]
'davenport_six_fifteen_not_76' depends on axioms: [propext, Classical.choice, Quot.sound]
'davenport_six_fifteen_not_76_fin15' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard Lean/Mathlib axioms; there is no project-specific axiom.

Command:

```powershell
lake env lean AxiomCheck.lean
```

---

## 5. Independent SAT check

`scripts/independent_sat.py` encodes the same explicit 76-term sequence as a
SAT instance (15 coordinates modulo 6 plus a “selected” variable per term) and
asks whether a non-empty zero-sum subsequence exists.

Observed result:

```text
Cadical195: result False (UNSAT)
Glucose4:   result False (UNSAT)
```

This is **computational evidence only**. It is not used as a proof in Lean and
is not an axiom of the formal development. Its role is to independently check
that the explicit sequence has the expected combinatorial property.

---

## 6. Logical structure of the Lean proof

The proof is not a brute-force `decide` over all subsequences. Its layers are:

1. `Wtag_zeroSumFree`: the 19-term block `W` is zero-sum-free.
2. `H12_not_mem`, `H23_not_mem`, `H13_not_mem`: three excluded sums are not
   realized by any non-empty sublist of `W`.
3. `sublist_Stag2_decomp`: every sublist of the 76-term tagged sequence splits
   into 9 segment sublists.
4. `block1_eq`, `block2_eq`, `block3_eq`, `F1_eq`, `F2_eq`, `u_eq`: projection
   equations for the block, F1/F2, and final `u` coordinates.
5. `block_selection_not_two`: the hole lemmas imply `x + B_i ≠ 2` for each
   block.
6. `global_counts_trivial`: a finite `Fin`-bounded arithmetic lemma showing
   that the count equations have only the all-zero solution.
7. `Stag2_zeroSumFree`: all segments must be empty, so every non-empty sublist
   has nonzero sum.
8. `davenport_counterexample`: the length-76 witness.
9. `fin15AddEquiv`: explicit additive equivalence to `(Fin 15 → ZMod 6)`.
10. `davenport_counterexample_fin15`, `davenport_six_fifteen_not_76_fin15`:
    literal `C_6^15` statements.

The only large finite search is the small arithmetic lemma in step 6; all
block-level combinatorial content is proved mathematically in steps 1–5.

---

## 7. Reproduce from scratch

```powershell
git clone https://github.com/COH2357/davenport-c6-15-counterexample.git
cd davenport-c6-15-counterexample

lake exe cache get
lake build DavenportCounterexample
lake env lean DavenportCounterexample.lean
lake env lean AxiomCheck.lean
python scripts/independent_sat.py
```

Notes:

- `lake exe cache get` downloads the pinned Mathlib cache; this is normally the
  slowest step and requires network access.
- If you already have the pinned Mathlib cache, the Lean compile is about 75
  seconds on the verification machine.
- `scripts/independent_sat.py` needs Python 3 and `python-sat`.

---

## 8. Limits of this verification

- The result is kernel-checked, but it has not yet been independently reviewed
  by a human Lean expert.
- The mathematical counterexample is attributed to the unpublished manuscript
  by Gao–Geroldinger–Wang–Zeng; this repository does not independently establish
  priority or the full general theorem.
- The manuscript is not a preprint and has no public identifier, so no public
  version can be cited at this time.
- The formalization covers `n = 6, r = 15` only.

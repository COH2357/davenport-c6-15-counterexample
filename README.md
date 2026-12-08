# C_6^15 的 Davenport 常数反例：Lean 4 形式化

**A length-76 zero-sum-free sequence in `C_6^15 = (Fin 15 → ZMod 6)`, fully formalized in Lean 4.**

This repository contains a self-contained Lean 4 formalization of the explicit
counterexample to the `(n, r) = (6, 15)` instance of the
van Emde Boas–Kruyswijk conjecture on the Davenport constant.

---

## Abstract

The van Emde Boas–Kruyswijk conjecture (1969) predicts
`D(C_n^r) = r(n-1)+1` for all positive integers `n, r`.
For `n = 6, r = 15` the predicted value is `76`.
This repository constructs an explicit sequence `S` of length `76` in
`C_6^15 = (Fin 15 → ZMod 6)` and proves, in Lean 4, that no non-empty
subsequence of `S` has sum zero. Consequently `D(C_6^15) ≥ 77 > 76`, so the
conjectured equality fails for this instance; one counterexample refutes the
universal conjecture.

The formal development is in `DavenportCounterexample.lean` and uses only
Mathlib. It contains:

- the 19-term block `W`, proved zero-sum-free;
- the three excluded sums `H12, H23, H13`;
- the full 76-term sequence as a tagged object;
- the block/F1/F2/u projection equations;
- a finite arithmetic lemma forcing all relevant counts to vanish;
- a global zero-sum-free theorem;
- an explicit additive equivalence `(Fin 15 → ZMod 6) ≃+ G15`, and the theorem
  in the literal group `(Fin 15 → ZMod 6)`.

---

## Main results

The final literal-group theorems are:

```lean
theorem davenport_counterexample_fin15 :
    ∃ S : List (Fin 15 → ZMod 6), S.length = 76 ∧
      ∀ V : List (Fin 15 → ZMod 6), V.Sublist S → V ≠ [] → V.sum ≠ 0

theorem davenport_six_fifteen_not_76_fin15 :
    ¬ (∀ S : List (Fin 15 → ZMod 6), S.length = 76 →
        ∃ T : List (Fin 15 → ZMod 6), T.Sublist S ∧ T ≠ [] ∧ T.sum = 0)
```

The product-group versions are also proved:

```lean
theorem davenport_counterexample :
    ∃ S : List G15, S.length = 76 ∧
      ∀ V : List G15, V.Sublist S → V ≠ [] → V.sum ≠ 0

theorem davenport_six_fifteen_not_76 : ...
```

where

```lean
abbrev G4 := Fin 4 → ZMod 6
abbrev G15 := G4 × G4 × G4 × ZMod 6 × ZMod 6 × ZMod 6
```

and `fin15AddEquiv : (Fin 15 → ZMod 6) ≃+ G15` is the explicit additive
equivalence used to transport the result.

---

## Source and attribution

**No preprint is cited in this repository.**

The mathematical counterexample is attributed to

> Weidong Gao, Alfred Geroldinger, Guoqing Wang, Xiangneng Zeng,
> *A disproof of the van Emde Boas–Kruyswijk conjecture on the Davenport constant*.

According to the authors, this manuscript has **not been uploaded** and is
**not a preprint**; it has no public arXiv/DOI identifier. This repository
therefore deliberately does not cite or link a preprint version. It also does
not redistribute the manuscript.

The contribution of this repository is the independent Lean 4 formalization
and kernel verification of the explicit `n = 6, r = 15` construction. We do not
claim priority for the counterexample itself; that belongs to the authors of
the manuscript.

If a public version of the manuscript appears later, its identifier should be
added here and the formalization should be checked against that version.

---

## Verification

- Lean: `4.36.0` (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Main file: `DavenportCounterexample.lean`
- SHA-256 of the main file:
  `3D6AA54B713E42175B4B84FE60FBEA34A58565AA21AAC8E4B75A843029BB8304`
- Local kernel compile: exit `0`, about 75 seconds after Mathlib cache warm-up
- No `sorry`, `axiom`, `admit`, `native_decide`, `bv_decide`, `unsafe`, `partial`, `opaque`, or `#` command in the main file
- Axioms of the final theorems:
  ```
  propext, Classical.choice, Quot.sound
  ```
  (checked with `AxiomCheck.lean`; see `VERIFICATION.md`)

An independent SAT check of the same 76-term sequence is included under
`scripts/` (Cadical195 and Glucose4 both return UNSAT). This is computational
evidence only; the Lean proof is the formal result.

---

## Reproducibility

Requirements:

- Lean 4.36.0 / Lake
- Network access for `lake exe cache get` (or an existing Mathlib cache)
- Python 3 with `python-sat` only for the optional independent SAT check

Commands (PowerShell):

```powershell
# 1. Fetch the pinned Mathlib cache (first run)
lake exe cache get

# 2. Build and check the main formalization
lake build DavenportCounterexample
lake env lean DavenportCounterexample.lean

# 3. Check the final axioms
lake env lean AxiomCheck.lean

# 4. Optional independent SAT check
python scripts/independent_sat.py
```

Expected: step 2 exits `0`; step 3 prints only `propext`,
`Classical.choice`, `Quot.sound`; step 4 prints `result False` (UNSAT).

If you prefer not to use `lake build`:

```powershell
lake env lean DavenportCounterexample.lean
```

The file itself imports only pinned Mathlib modules, so no external data,
generated certificates, or platform-specific modules are required.

---

## Repository layout

| Path | Description |
|---|---|
| `DavenportCounterexample.lean` | Complete Lean 4 formalization (self-contained) |
| `AxiomCheck.lean` | `#print axioms` checks for the final theorems |
| `MAPPING.md` | Manuscript-to-Lean declaration and verification table |
| `VERIFICATION.md` | Detailed verification record and reproduction notes |
| `scripts/independent_sat.py` | Independent PySAT check of the same 76-term sequence |
| `scripts/verify.ps1` | One-command local verification script |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Pinned build environment |

---

## Scope and limitations

- This repository formalizes the **explicit `n = 6, r = 15` counterexample**,
  not the full general theorem for all non-prime-power exponents and all
  sufficiently large ranks.
- It is a formal verification of a mathematical counterexample; it is not a new
  discovery of the counterexample.
- The manuscript is unpublished and not a preprint. No public version is
  available at the time of writing; the counterexample attribution is to the
  authors named above.
- The Lean kernel is the trust base. The formalization has been kernel-checked
  locally; it has not yet undergone independent human peer review.

---

## AI assistance disclosure

The Lean 4 formalization, verification scripts, and documentation were produced
with AI assistance (DeepSeek Harness / `deepseek-flash`). The repository owner
is responsible for the content. The mathematical counterexample is due to the
authors of the unpublished manuscript cited above, not to this repository.

---

## Citation

If you use this formalization, please cite the repository and attribute the
counterexample as follows:

```text
COH2357. C_6^15 Davenport Counterexample: Lean 4 Formalization. GitHub, 2026.
https://github.com/COH2357/davenport-c6-15-counterexample

Counterexample: W. Gao, A. Geroldinger, G. Wang, X. Zeng,
"A disproof of the van Emde Boas--Kruyswijk conjecture on the Davenport constant",
unpublished manuscript (not a preprint; no public identifier).
```

A `CITATION.cff` is not provided because no public identifier for the
manuscript exists yet; add one when available.

---

## License

No license has been selected by the repository owner yet. Until a license is
added, all rights are reserved by the owner; please contact the owner before
reuse.

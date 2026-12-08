# Manuscript ↔ Lean 对照表 / Mapping table

This table maps the mathematical objects and proof steps of the explicit
`n = 6, r = 15` counterexample to the corresponding Lean 4 declarations.
It also records what is **not** formalized.

**Source note.** No preprint is cited. The counterexample is from an
unpublished manuscript by W. Gao, A. Geroldinger, G. Wang, and X. Zeng; the
authors have stated that it is not uploaded and is not a preprint. The table
therefore refers to manuscript-level constructions, not to numbered sections of
a public paper.

---

## 1. Result-level mapping

| Manuscript-level statement | Lean declaration | Status |
|---|---|---|
| There is a zero-sum-free sequence of length `76` in `C_6^15` | `davenport_counterexample_fin15` | Kernel-checked |
| The `(n,r)=(6,15)` instance of `D(C_n^r)=r(n−1)+1` fails | `davenport_six_fifteen_not_76_fin15` | Kernel-checked |
| Same witness in the product group `G15` | `davenport_counterexample` | Kernel-checked |
| Same failure statement in the product group | `davenport_six_fifteen_not_76` | Kernel-checked |
| Explicit additive identification `(Fin 15 → ZMod 6) ≃+ G15` | `fin15AddEquiv` | Kernel-checked |

The general all-parameter theorem of the manuscript is **not** formalized here.
The repository proves only the explicit `n = 6, r = 15` counterexample.

---

## 2. Construction-level mapping

| Manuscript construction | Lean declaration | What is checked |
|---|---|---|
| 19-term block `W = z·f^3·∏ e_i^2(e_i+f)^3` in `C_6^4` | `Wtag : List WT`, `evalW` | Length 19, tagged evaluation |
| `W` has no non-empty zero-sum subsequence | `Wtag_zeroSumFree` | Proven from the coordinate-count case analysis |
| Excluded sums corresponding to `H12`, `H23`, `H13` | `H12_not_mem`, `H23_not_mem`, `H13_not_mem` | Each hole is not a subsum of `W` |
| Three `W` blocks plus `F_1^4`, `F_2^4` | `segW1..3`, `segF1`, `segF2` | Segment definitions |
| Center term | `segCenter` | Singleton segment |
| Block 1/2 leaves and block 3 leaves | `segL1`, `segL2`, `segL3` | Leaf segments |
| Total 76-term tagged sequence | `Stag2 : List GT` | `Stag2.length = 76` |
| Any sublist splits into 9 segments | `sublist_Stag2_decomp` | Structural decomposition |
| Block selection restriction `x + B_i ≠ 2` | `block_selection_not_two` | Uses the three hole lemmas |
| Block 1/2/3 projection equations | `block1_eq`, `block2_eq`, `block3_eq` | Kernel-checked |
| F1 coordinate equation | `F1_eq` | Kernel-checked mod-6 equation |
| F2 coordinate equation | `F2_eq` | Kernel-checked mod-6 equation |
| Final u-coordinate equation | `u_eq` | Kernel-checked mod-6 equation |
| Finite count arithmetic: only the zero solution | `global_counts_trivial` | `Fin`-bounded enumeration with `decide` |
| Global zero-sum-free property | `Stag2_zeroSumFree` | Kernel-checked |
| 76-term witness and failure statement | `davenport_counterexample`, `davenport_six_fifteen_not_76` | Kernel-checked |
| Transport to literal `(Fin 15 → ZMod 6)` | `fin15AddEquiv`, `davenport_counterexample_fin15`, `davenport_six_fifteen_not_76_fin15` | Kernel-checked |

---

## 3. Verification matrix

| Check | Result |
|---|---|
| Lean kernel compile | `exit 0` (about 75 s with warm Mathlib cache) |
| `sorry` / `admit` / `axiom` / `native_decide` / `bv_decide` / `unsafe` / `partial` / `opaque` | none in `DavenportCounterexample.lean` |
| Axioms of the final theorems | `propext`, `Classical.choice`, `Quot.sound` only |
| Exact file hash | `3D6AA54B713E42175B4B84FE60FBEA34A58565AA21AAC8E4B75A843029BB8304` |
| Literal `(Fin 15 → ZMod 6)` theorem | present |
| Independent SAT check (optional) | Cadical195 and Glucose4 both UNSAT on the same 76-term sequence |
| Reproducibility | pinned `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`; commands in `README.md` |

---

## 4. What is deliberately not claimed

- No claim that this repository discovered the counterexample.
- No claim that the manuscript has a public preprint version; it does not, per
  the authors.
- No claim that the manuscript's full general theorem has been formalized.
- No claim of independent human peer review; the formal result is
  kernel-checked and the verification record is reproducible.

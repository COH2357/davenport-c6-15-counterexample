import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

abbrev G4 := Fin 4 → ZMod 6
def e1 : G4 := Pi.single 0 (1 : ZMod 6)
def e2 : G4 := Pi.single 1 (1 : ZMod 6)
def e3 : G4 := Pi.single 2 (1 : ZMod 6)
def f : G4 := Pi.single 3 (1 : ZMod 6)
def z : G4 := e1 + e2 + e3 + (4 : ZMod 6) • f

inductive WT where
  | z | f | e1 | e2 | e3 | e1f | e2f | e3f
  deriving DecidableEq, Repr

def evalW : WT → G4
  | .z => z | .f => f | .e1 => e1 | .e2 => e2 | .e3 => e3
  | .e1f => e1 + f | .e2f => e2 + f | .e3f => e3 + f

def Wtag : List WT :=
  [.z, .f, .f, .f,
   .e1, .e1, .e1f, .e1f, .e1f,
   .e2, .e2, .e2f, .e2f, .e2f,
   .e3, .e3, .e3f, .e3f, .e3f]

lemma Wtag_mem_cases {a : WT} (ha : a ∈ Wtag) :
    a = .z ∨ a = .f ∨ a = .e1 ∨ a = .e2 ∨ a = .e3 ∨
    a = .e1f ∨ a = .e2f ∨ a = .e3f := by
  simp only [Wtag, List.mem_cons, List.not_mem_nil, or_false] at ha
  tauto

lemma sum_coord0 (T : List WT) :
    (((T.map evalW).sum : G4) 0) = (T.count .z + T.count .e1 + T.count .e1f : ZMod 6) := by
  induction T with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
      cases a <;> simp [evalW, z, e1, e2, e3, f, Pi.single, add_assoc] <;> ring

lemma sum_coord1 (T : List WT) :
    (((T.map evalW).sum : G4) 1) = (T.count .z + T.count .e2 + T.count .e2f : ZMod 6) := by
  induction T with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
      cases a <;> simp [evalW, z, e1, e2, e3, f, Pi.single, add_assoc] <;> ring

lemma sum_coord2 (T : List WT) :
    (((T.map evalW).sum : G4) 2) = (T.count .z + T.count .e3 + T.count .e3f : ZMod 6) := by
  induction T with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
      cases a <;> simp [evalW, z, e1, e2, e3, f, Pi.single, add_assoc] <;> ring

lemma sum_coord3 (T : List WT) :
    (((T.map evalW).sum : G4) 3) =
      ((4 * T.count .z + T.count .f + T.count .e1f + T.count .e2f + T.count .e3f : ℕ) : ZMod 6) := by
  induction T with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
      cases a <;> simp [evalW, z, e1, e2, e3, f, Pi.single, add_assoc] <;> ring

lemma pair_zero (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((x + y : ℕ) : ZMod 6) = 0) : x = 0 ∧ y = 0 := by
  have hd : (6 : ℕ) ∣ x + y := (ZMod.natCast_eq_zero_iff (x+y) 6).mp h
  interval_cases x <;> interval_cases y <;> omega

lemma pair_five (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((1 + x + y : ℕ) : ZMod 6) = 0) : x = 2 ∧ y = 3 := by
  have hd : (6 : ℕ) ∣ 1 + x + y := (ZMod.natCast_eq_zero_iff (1+x+y) 6).mp h
  interval_cases x <;> interval_cases y <;> omega

lemma single_zero (x : ℕ) (hx : x ≤ 3) (h : (x : ZMod 6) = 0) : x = 0 := by
  have hd : (6 : ℕ) ∣ x := (ZMod.natCast_eq_zero_iff x 6).mp h
  interval_cases x <;> omega

lemma Wtag_zeroSumFree (T : List WT) (hT : T.Sublist Wtag) (hne : T ≠ []) :
    (T.map evalW).sum ≠ 0 := by
  intro hsum
  have hz : T.count .z ≤ 1 := (List.Sublist.count_le .z hT).trans (by decide)
  have hf : T.count .f ≤ 3 := (List.Sublist.count_le .f hT).trans (by decide)
  have hx0 : T.count .e1 ≤ 2 := (List.Sublist.count_le .e1 hT).trans (by decide)
  have hx1 : T.count .e2 ≤ 2 := (List.Sublist.count_le .e2 hT).trans (by decide)
  have hx2 : T.count .e3 ≤ 2 := (List.Sublist.count_le .e3 hT).trans (by decide)
  have hy0 : T.count .e1f ≤ 3 := (List.Sublist.count_le .e1f hT).trans (by decide)
  have hy1 : T.count .e2f ≤ 3 := (List.Sublist.count_le .e2f hT).trans (by decide)
  have hy2 : T.count .e3f ≤ 3 := (List.Sublist.count_le .e3f hT).trans (by decide)
  have h0 := congrArg (fun g : G4 => g 0) hsum
  have h1 := congrArg (fun g : G4 => g 1) hsum
  have h2 := congrArg (fun g : G4 => g 2) hsum
  have h3 := congrArg (fun g : G4 => g 3) hsum
  rw [sum_coord0, Pi.zero_apply] at h0
  rw [sum_coord1, Pi.zero_apply] at h1
  rw [sum_coord2, Pi.zero_apply] at h2
  rw [sum_coord3, Pi.zero_apply] at h3
  set z0 := T.count .z
  set f0 := T.count .f
  set x0 := T.count .e1
  set x1 := T.count .e2
  set x2 := T.count .e3
  set y0 := T.count .e1f
  set y1 := T.count .e2f
  set y2 := T.count .e3f
  have hz' : z0 ≤ 1 := hz
  have hf' : f0 ≤ 3 := hf
  have hx0' : x0 ≤ 2 := hx0
  have hx1' : x1 ≤ 2 := hx1
  have hx2' : x2 ≤ 2 := hx2
  have hy0' : y0 ≤ 3 := hy0
  have hy1' : y1 ≤ 3 := hy1
  have hy2' : y2 ≤ 3 := hy2
  have hz01 : z0 = 0 ∨ z0 = 1 := by omega
  rcases hz01 with hz0 | hz0
  · rw [hz0] at h0 h1 h2 h3
    have hx0y0 : x0 = 0 ∧ y0 = 0 := by
      apply pair_zero x0 y0 hx0' hy0'
      simpa [zero_add, add_assoc] using h0
    have hx1y1 : x1 = 0 ∧ y1 = 0 := by
      apply pair_zero x1 y1 hx1' hy1'
      simpa [zero_add, add_assoc] using h1
    have hx2y2 : x2 = 0 ∧ y2 = 0 := by
      apply pair_zero x2 y2 hx2' hy2'
      simpa [zero_add, add_assoc] using h2
    have hx0c : x0 = 0 := hx0y0.1
    have hy0c : y0 = 0 := hx0y0.2
    have hx1c : x1 = 0 := hx1y1.1
    have hy1c : y1 = 0 := hx1y1.2
    have hx2c : x2 = 0 := hx2y2.1
    have hy2c : y2 = 0 := hx2y2.2
    have hfz : f0 = 0 := by
      apply single_zero f0 hf'
      simpa [hz0, hx0c, hy0c, hx1c, hy1c, hx2c, hy2c] using h3
    have hTnil : T = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have hamem : a ∈ Wtag := hT.subset ha
      have hx0count : T.count .e1 = 0 := by simpa [x0] using hx0c
      have hy0count : T.count .e1f = 0 := by simpa [y0] using hy0c
      have hx1count : T.count .e2 = 0 := by simpa [x1] using hx1c
      have hy1count : T.count .e2f = 0 := by simpa [y1] using hy1c
      have hx2count : T.count .e3 = 0 := by simpa [x2] using hx2c
      have hy2count : T.count .e3f = 0 := by simpa [y2] using hy2c
      have hzcount : T.count .z = 0 := by simpa [z0] using hz0
      rcases Wtag_mem_cases hamem with h | h | h | h | h | h | h | h <;> subst a
      · exact (List.count_eq_zero.mp hzcount) ha
      · exact (List.count_eq_zero.mp hfz) ha
      · exact (List.count_eq_zero.mp hx0count) ha
      · exact (List.count_eq_zero.mp hx1count) ha
      · exact (List.count_eq_zero.mp hx2count) ha
      · exact (List.count_eq_zero.mp hy0count) ha
      · exact (List.count_eq_zero.mp hy1count) ha
      · exact (List.count_eq_zero.mp hy2count) ha
    exact hne hTnil
  · rw [hz0] at h0 h1 h2 h3
    have hx0y0 : x0 = 2 ∧ y0 = 3 := by
      apply pair_five x0 y0 hx0' hy0'
      simpa [add_assoc] using h0
    have hx1y1 : x1 = 2 ∧ y1 = 3 := by
      apply pair_five x1 y1 hx1' hy1'
      simpa [add_assoc] using h1
    have hx2y2 : x2 = 2 ∧ y2 = 3 := by
      apply pair_five x2 y2 hx2' hy2'
      simpa [add_assoc] using h2
    have hx0c : x0 = 2 := hx0y0.1
    have hy0c : y0 = 3 := hx0y0.2
    have hx1c : x1 = 2 := hx1y1.1
    have hy1c : y1 = 3 := hx1y1.2
    have hx2c : x2 = 2 := hx2y2.1
    have hy2c : y2 = 3 := hx2y2.2
    have h3' : (6 : ℕ) ∣ 4 * 1 + f0 + 3 + 3 + 3 := by
      apply (ZMod.natCast_eq_zero_iff (4 * 1 + f0 + 3 + 3 + 3) 6).mp
      simpa [hz0, hx0c, hy0c, hx1c, hy1c, hx2c, hy2c] using h3
    interval_cases f0 <;> omega

lemma pair_one (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((x + y : ℕ) : ZMod 6) = 1) : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  have hmod : (x + y) % 6 = 1 := by
    have h' : (x + y) ≡ 1 [MOD 6] := (ZMod.natCast_eq_natCast_iff (x+y) 1 6).mp h
    unfold Nat.ModEq at h'
    norm_num at h'
    exact h'
  interval_cases x <;> interval_cases y <;> omega

lemma pair_four (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((x + y : ℕ) : ZMod 6) = 4) : (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 2) := by
  have hmod : (x + y) % 6 = 4 := by
    have h' : (x + y) ≡ 4 [MOD 6] := (ZMod.natCast_eq_natCast_iff (x+y) 4 6).mp h
    unfold Nat.ModEq at h'
    norm_num at h'
    exact h'
  interval_cases x <;> interval_cases y <;> omega

lemma pair_five2 (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((x + y : ℕ) : ZMod 6) = 5) : x = 2 ∧ y = 3 := by
  have hmod : (x + y) % 6 = 5 := by
    have h' : (x + y) ≡ 5 [MOD 6] := (ZMod.natCast_eq_natCast_iff (x+y) 5 6).mp h
    unfold Nat.ModEq at h'
    norm_num at h'
    exact h'
  interval_cases x <;> interval_cases y <;> omega

lemma pair_four_shift (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((1 + x + y : ℕ) : ZMod 6) = 5) :
    (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 2) := by
  have hmod : (1 + x + y) % 6 = 5 := by
    have h' : (1 + x + y) ≡ 5 [MOD 6] := (ZMod.natCast_eq_natCast_iff (1+x+y) 5 6).mp h
    unfold Nat.ModEq at h'
    norm_num at h'
    exact h'
  interval_cases x <;> interval_cases y <;> omega

lemma pair_five_shift (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3)
    (h : ((1 + x + y : ℕ) : ZMod 6) = 0) : x = 2 ∧ y = 3 := by
  have hmod : (1 + x + y) % 6 = 0 := by
    have h' : (1 + x + y) ≡ 0 [MOD 6] := (ZMod.natCast_eq_natCast_iff (1+x+y) 0 6).mp h
    unfold Nat.ModEq at h'
    norm_num at h'
    exact h'
  interval_cases x <;> interval_cases y <;> omega

def H12 : G4 := e1 - e2 + (2 : ZMod 6) • f


lemma H12_coord0 : H12 0 = (1 : ZMod 6) := by
  decide
lemma H12_coord1 : H12 1 = (5 : ZMod 6) := by
  decide
lemma H12_coord2 : H12 2 = (0 : ZMod 6) := by
  decide
lemma H12_coord3 : H12 3 = (2 : ZMod 6) := by
  decide

lemma zmod_mod_eq (a b : ℕ) (h : (a : ZMod 6) = (b : ZMod 6)) : a % 6 = b % 6 := by
  have h' : a ≡ b [MOD 6] := (ZMod.natCast_eq_natCast_iff a b 6).mp h
  simpa [Nat.ModEq] using h'

lemma H12_not_mem (T : List WT) (hT : T.Sublist Wtag) :
    (T.map evalW).sum ≠ H12 := by
  intro hsum
  have hz : T.count .z ≤ 1 := (List.Sublist.count_le .z hT).trans (by decide)
  have hf : T.count .f ≤ 3 := (List.Sublist.count_le .f hT).trans (by decide)
  have hx0 : T.count .e1 ≤ 2 := (List.Sublist.count_le .e1 hT).trans (by decide)
  have hx1 : T.count .e2 ≤ 2 := (List.Sublist.count_le .e2 hT).trans (by decide)
  have hx2 : T.count .e3 ≤ 2 := (List.Sublist.count_le .e3 hT).trans (by decide)
  have hy0 : T.count .e1f ≤ 3 := (List.Sublist.count_le .e1f hT).trans (by decide)
  have hy1 : T.count .e2f ≤ 3 := (List.Sublist.count_le .e2f hT).trans (by decide)
  have hy2 : T.count .e3f ≤ 3 := (List.Sublist.count_le .e3f hT).trans (by decide)
  have h0 := congrArg (fun g : G4 => g 0) hsum
  have h1 := congrArg (fun g : G4 => g 1) hsum
  have h2 := congrArg (fun g : G4 => g 2) hsum
  have h3 := congrArg (fun g : G4 => g 3) hsum
  rw [sum_coord0] at h0
  rw [sum_coord1] at h1
  rw [sum_coord2] at h2
  rw [sum_coord3] at h3
  rw [H12_coord0] at h0
  rw [H12_coord1] at h1
  rw [H12_coord2] at h2
  rw [H12_coord3] at h3
  set z0 := T.count .z
  set f0 := T.count .f
  set x0 := T.count .e1
  set x1 := T.count .e2
  set x2 := T.count .e3
  set y0 := T.count .e1f
  set y1 := T.count .e2f
  set y2 := T.count .e3f
  have hz' : z0 ≤ 1 := hz
  have hf' : f0 ≤ 3 := hf
  have hx0' : x0 ≤ 2 := hx0
  have hx1' : x1 ≤ 2 := hx1
  have hx2' : x2 ≤ 2 := hx2
  have hy0' : y0 ≤ 3 := hy0
  have hy1' : y1 ≤ 3 := hy1
  have hy2' : y2 ≤ 3 := hy2
  have hz01 : z0 = 0 ∨ z0 = 1 := by omega
  rcases hz01 with hz0 | hz0
  · rw [hz0] at h0 h1 h2 h3
    have hp0 : (x0 = 0 ∧ y0 = 1) ∨ (x0 = 1 ∧ y0 = 0) := by
      apply pair_one x0 y0 hx0' hy0'
      simpa [zero_add, add_assoc] using h0
    have hp1 : x1 = 2 ∧ y1 = 3 := by
      apply pair_five2 x1 y1 hx1' hy1'
      simpa [zero_add, add_assoc] using h1
    have hp2 : x2 = 0 ∧ y2 = 0 := by
      apply pair_zero x2 y2 hx2' hy2'
      simpa [zero_add, add_assoc] using h2
    have hy1c : y1 = 3 := hp1.2
    have hy2c : y2 = 0 := hp2.2
    rw [hy1c, hy2c] at h3
    rcases hp0 with hp | hp
    · rw [hp.2] at h3
      have hmod : (f0 + 4) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 4) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
    · rw [hp.2] at h3
      have hmod : (f0 + 3) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 3) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
  · rw [hz0] at h0 h1 h2 h3
    have hp0 : x0 = 0 ∧ y0 = 0 := by
      apply pair_zero x0 y0 hx0' hy0'
      simpa [add_assoc] using h0
    have hp1 : (x1 = 1 ∧ y1 = 3) ∨ (x1 = 2 ∧ y1 = 2) := by
      apply pair_four_shift x1 y1 hx1' hy1'
      have h1' : ((1 + x1 + y1 : ℕ) : ZMod 6) = 5 := by
        push_cast
        exact h1
      exact h1'
    have hp2 : x2 = 2 ∧ y2 = 3 := by
      apply pair_five_shift x2 y2 hx2' hy2'
      have h2' : ((1 + x2 + y2 : ℕ) : ZMod 6) = 0 := by
        push_cast
        exact h2
      exact h2'
    have hy0c : y0 = 0 := hp0.2
    have hy2c : y2 = 3 := hp2.2
    rw [hy0c, hy2c] at h3
    rcases hp1 with hp | hp
    · rw [hp.2] at h3
      have hmod : (f0 + 10) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 10) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
    · rw [hp.2] at h3
      have hmod : (f0 + 9) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 9) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega

def H23 : G4 := e2 - e3 + (2 : ZMod 6) • f

lemma H23_coord0 : H23 0 = (0 : ZMod 6) := by decide
lemma H23_coord1 : H23 1 = (1 : ZMod 6) := by decide
lemma H23_coord2 : H23 2 = (5 : ZMod 6) := by decide
lemma H23_coord3 : H23 3 = (2 : ZMod 6) := by decide

lemma H23_not_mem (T : List WT) (hT : T.Sublist Wtag) :
    (T.map evalW).sum ≠ H23 := by
  intro hsum
  have hz : T.count .z ≤ 1 := (List.Sublist.count_le .z hT).trans (by decide)
  have hf : T.count .f ≤ 3 := (List.Sublist.count_le .f hT).trans (by decide)
  have hx0 : T.count .e1 ≤ 2 := (List.Sublist.count_le .e1 hT).trans (by decide)
  have hx1 : T.count .e2 ≤ 2 := (List.Sublist.count_le .e2 hT).trans (by decide)
  have hx2 : T.count .e3 ≤ 2 := (List.Sublist.count_le .e3 hT).trans (by decide)
  have hy0 : T.count .e1f ≤ 3 := (List.Sublist.count_le .e1f hT).trans (by decide)
  have hy1 : T.count .e2f ≤ 3 := (List.Sublist.count_le .e2f hT).trans (by decide)
  have hy2 : T.count .e3f ≤ 3 := (List.Sublist.count_le .e3f hT).trans (by decide)
  have h0 := congrArg (fun g : G4 => g 0) hsum
  have h1 := congrArg (fun g : G4 => g 1) hsum
  have h2 := congrArg (fun g : G4 => g 2) hsum
  have h3 := congrArg (fun g : G4 => g 3) hsum
  rw [sum_coord0] at h0
  rw [sum_coord1] at h1
  rw [sum_coord2] at h2
  rw [sum_coord3] at h3
  rw [H23_coord0] at h0
  rw [H23_coord1] at h1
  rw [H23_coord2] at h2
  rw [H23_coord3] at h3
  set z0 := T.count .z
  set f0 := T.count .f
  set x0 := T.count .e1
  set x1 := T.count .e2
  set x2 := T.count .e3
  set y0 := T.count .e1f
  set y1 := T.count .e2f
  set y2 := T.count .e3f
  have hz' : z0 ≤ 1 := hz
  have hf' : f0 ≤ 3 := hf
  have hx0' : x0 ≤ 2 := hx0
  have hx1' : x1 ≤ 2 := hx1
  have hx2' : x2 ≤ 2 := hx2
  have hy0' : y0 ≤ 3 := hy0
  have hy1' : y1 ≤ 3 := hy1
  have hy2' : y2 ≤ 3 := hy2
  have hz01 : z0 = 0 ∨ z0 = 1 := by omega
  rcases hz01 with hz0 | hz0
  · rw [hz0] at h0 h1 h2 h3
    have hp0 : x0 = 0 ∧ y0 = 0 := by
      apply pair_zero x0 y0 hx0' hy0'
      simpa [zero_add, add_assoc] using h0
    have hp1 : (x1 = 0 ∧ y1 = 1) ∨ (x1 = 1 ∧ y1 = 0) := by
      apply pair_one x1 y1 hx1' hy1'
      simpa [zero_add, add_assoc] using h1
    have hp2 : x2 = 2 ∧ y2 = 3 := by
      apply pair_five2 x2 y2 hx2' hy2'
      simpa [zero_add, add_assoc] using h2
    have hy0c : y0 = 0 := hp0.2
    have hy2c : y2 = 3 := hp2.2
    rw [hy0c, hy2c] at h3
    rcases hp1 with hp | hp
    · rw [hp.2] at h3
      have hmod : (f0 + 4) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 4) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
    · rw [hp.2] at h3
      have hmod : (f0 + 3) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 3) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
  · rw [hz0] at h0 h1 h2 h3
    have hp0 : x0 = 2 ∧ y0 = 3 := by
      apply pair_five_shift x0 y0 hx0' hy0'
      simpa [add_assoc] using h0
    have hp1 : x1 = 0 ∧ y1 = 0 := by
      apply pair_zero x1 y1 hx1' hy1'
      simpa [add_assoc] using h1
    have hp2 : (x2 = 1 ∧ y2 = 3) ∨ (x2 = 2 ∧ y2 = 2) := by
      apply pair_four_shift x2 y2 hx2' hy2'
      have h2' : ((1 + x2 + y2 : ℕ) : ZMod 6) = 5 := by
        push_cast
        exact h2
      exact h2'
    have hy0c : y0 = 3 := hp0.2
    have hy1c : y1 = 0 := hp1.2
    rw [hy0c, hy1c] at h3
    rcases hp2 with hp | hp
    · rw [hp.2] at h3
      have hmod : (f0 + 10) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 10) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
    · rw [hp.2] at h3
      have hmod : (f0 + 9) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 9) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega

def H13 : G4 := e1 - e3 + (2 : ZMod 6) • f

lemma H13_coord0 : H13 0 = (1 : ZMod 6) := by decide
lemma H13_coord1 : H13 1 = (0 : ZMod 6) := by decide
lemma H13_coord2 : H13 2 = (5 : ZMod 6) := by decide
lemma H13_coord3 : H13 3 = (2 : ZMod 6) := by decide

lemma H13_not_mem (T : List WT) (hT : T.Sublist Wtag) :
    (T.map evalW).sum ≠ H13 := by
  intro hsum
  have hz : T.count .z ≤ 1 := (List.Sublist.count_le .z hT).trans (by decide)
  have hf : T.count .f ≤ 3 := (List.Sublist.count_le .f hT).trans (by decide)
  have hx0 : T.count .e1 ≤ 2 := (List.Sublist.count_le .e1 hT).trans (by decide)
  have hx1 : T.count .e2 ≤ 2 := (List.Sublist.count_le .e2 hT).trans (by decide)
  have hx2 : T.count .e3 ≤ 2 := (List.Sublist.count_le .e3 hT).trans (by decide)
  have hy0 : T.count .e1f ≤ 3 := (List.Sublist.count_le .e1f hT).trans (by decide)
  have hy1 : T.count .e2f ≤ 3 := (List.Sublist.count_le .e2f hT).trans (by decide)
  have hy2 : T.count .e3f ≤ 3 := (List.Sublist.count_le .e3f hT).trans (by decide)
  have h0 := congrArg (fun g : G4 => g 0) hsum
  have h1 := congrArg (fun g : G4 => g 1) hsum
  have h2 := congrArg (fun g : G4 => g 2) hsum
  have h3 := congrArg (fun g : G4 => g 3) hsum
  rw [sum_coord0] at h0
  rw [sum_coord1] at h1
  rw [sum_coord2] at h2
  rw [sum_coord3] at h3
  rw [H13_coord0] at h0
  rw [H13_coord1] at h1
  rw [H13_coord2] at h2
  rw [H13_coord3] at h3
  set z0 := T.count .z
  set f0 := T.count .f
  set x0 := T.count .e1
  set x1 := T.count .e2
  set x2 := T.count .e3
  set y0 := T.count .e1f
  set y1 := T.count .e2f
  set y2 := T.count .e3f
  have hz' : z0 ≤ 1 := hz
  have hf' : f0 ≤ 3 := hf
  have hx0' : x0 ≤ 2 := hx0
  have hx1' : x1 ≤ 2 := hx1
  have hx2' : x2 ≤ 2 := hx2
  have hy0' : y0 ≤ 3 := hy0
  have hy1' : y1 ≤ 3 := hy1
  have hy2' : y2 ≤ 3 := hy2
  have hz01 : z0 = 0 ∨ z0 = 1 := by omega
  rcases hz01 with hz0 | hz0
  · rw [hz0] at h0 h1 h2 h3
    have hp0 : (x0 = 0 ∧ y0 = 1) ∨ (x0 = 1 ∧ y0 = 0) := by
      apply pair_one x0 y0 hx0' hy0'
      simpa [zero_add, add_assoc] using h0
    have hp1 : x1 = 0 ∧ y1 = 0 := by
      apply pair_zero x1 y1 hx1' hy1'
      simpa [zero_add, add_assoc] using h1
    have hp2 : x2 = 2 ∧ y2 = 3 := by
      apply pair_five2 x2 y2 hx2' hy2'
      simpa [zero_add, add_assoc] using h2
    have hy1c : y1 = 0 := hp1.2
    have hy2c : y2 = 3 := hp2.2
    rw [hy1c, hy2c] at h3
    rcases hp0 with hp | hp
    · rw [hp.2] at h3
      have hmod : (f0 + 4) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 4) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
    · rw [hp.2] at h3
      have hmod : (f0 + 3) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 3) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
  · rw [hz0] at h0 h1 h2 h3
    have hp0 : x0 = 0 ∧ y0 = 0 := by
      apply pair_zero x0 y0 hx0' hy0'
      simpa [add_assoc] using h0
    have hp1 : x1 = 2 ∧ y1 = 3 := by
      apply pair_five_shift x1 y1 hx1' hy1'
      simpa [add_assoc] using h1
    have hp2 : (x2 = 1 ∧ y2 = 3) ∨ (x2 = 2 ∧ y2 = 2) := by
      apply pair_four_shift x2 y2 hx2' hy2'
      have h2' : ((1 + x2 + y2 : ℕ) : ZMod 6) = 5 := by
        push_cast
        exact h2
      exact h2'
    have hy0c : y0 = 0 := hp0.2
    have hy1c : y1 = 3 := hp1.2
    rw [hy0c, hy1c] at h3
    rcases hp2 with hp | hp
    · rw [hp.2] at h3
      have hmod : (f0 + 10) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 10) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega
    · rw [hp.2] at h3
      have hmod : (f0 + 9) % 6 = 2 := by
        apply zmod_mod_eq (f0 + 9) 2
        simpa [add_assoc, add_comm, add_left_comm] using h3
      interval_cases f0 <;> omega

-- Global 76-term construction: tagged version
abbrev G15 := G4 × G4 × G4 × ZMod 6 × ZMod 6 × ZMod 6

def c : G4 := (5 : ZMod 6) • f
def a : G4 := e2 - e1 - f
def d : G4 := e3 - e2 - f

def in1 (g : G4) : G15 := (g, 0, 0, 0, 0, 0)
def in2 (g : G4) : G15 := (0, g, 0, 0, 0, 0)
def in3 (g : G4) : G15 := (0, 0, g, 0, 0, 0)

def F1 : G15 := (0, 0, 0, 1, 0, 0)
def F2 : G15 := (0, 0, 0, 0, 1, 0)
def U : G15 := (0, 0, 0, 0, 0, 1)

inductive GT where
  | w1 : WT → GT | w2 : WT → GT | w3 : WT → GT
  | f1 | f2 | center
  | a1 | d1 | u1a | u1b
  | a2 | d2 | u2a | u2b
  | a3 | d3
  deriving DecidableEq, Repr

def evalST : GT → G15
  | .w1 t => in1 (evalW t)
  | .w2 t => in2 (evalW t)
  | .w3 t => in3 (evalW t)
  | .f1 => F1
  | .f2 => F2
  | .center => (c, c, c, 5, 5, 1)
  | .a1 => (a, 0, 0, 3, 0, 1)
  | .d1 => (d, 0, 0, 3, 0, 1)
  | .u1a => U + (0, 0, 0, 2, 0, 0)
  | .u1b => U + (0, 0, 0, 2, 0, 0)
  | .a2 => (0, a, 0, 0, 3, 1)
  | .d2 => (0, d, 0, 0, 3, 1)
  | .u2a => U + (0, 0, 0, 0, 2, 0)
  | .u2b => U + (0, 0, 0, 0, 2, 0)
  | .a3 => (0, 0, a, 0, 0, 1)
  | .d3 => (0, 0, d, 0, 0, 1)

def Stag : List GT :=
  (Wtag.map .w1) ++ (Wtag.map .w2) ++ (Wtag.map .w3) ++
  [.f1, .f1, .f1, .f1, .f2, .f2, .f2, .f2] ++
  [.center] ++
  [.a1, .d1, .u1a, .u1b] ++
  [.a2, .d2, .u2a, .u2b] ++
  [.a3, .d3]

example : Stag.length = 76 := rfl

lemma sublist_append_decomp {α : Type*} {A B T : List α} (h : T.Sublist (A ++ B)) :
    ∃ TA TB : List α, TA.Sublist A ∧ TB.Sublist B ∧ T = TA ++ TB := by
  induction A generalizing T with
  | nil => exact ⟨[], T, by simp, by simpa using h, by simp⟩
  | cons a A ih =>
    cases T with
    | nil => exact ⟨[], [], by simp, by simp, rfl⟩
    | cons t T =>
      have h' : (t :: T).Sublist (a :: (A ++ B)) := by simpa using h
      cases h' with
      | cons _ htail =>
          obtain ⟨TA, TB, hA, hB, hT⟩ := ih htail
          exact ⟨TA, TB, List.Sublist.cons a hA, hB, by simp [hT]⟩
      | cons_cons _ htail =>
          obtain ⟨TA, TB, hA, hB, hT⟩ := ih htail
          exact ⟨a :: TA, TB, List.Sublist.cons_cons a hA, hB, by simp [hT]⟩

lemma sublist_map_inv {α β : Type*} (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) {l : List α} {T : List β}
    (h : T.Sublist (l.map f)) : (T.map g).Sublist l := by
  have h' := h.map g
  simpa [List.map_map, Function.comp_def, hgf] using h'

def segW1 : List GT := Wtag.map GT.w1
def segW2 : List GT := Wtag.map GT.w2
def segW3 : List GT := Wtag.map GT.w3
def segF1 : List GT := [GT.f1, GT.f1, GT.f1, GT.f1]
def segF2 : List GT := [GT.f2, GT.f2, GT.f2, GT.f2]
def segCenter : List GT := [GT.center]
def segL1 : List GT := [GT.a1, GT.d1, GT.u1a, GT.u1b]
def segL2 : List GT := [GT.a2, GT.d2, GT.u2a, GT.u2b]
def segL3 : List GT := [GT.a3, GT.d3]

example : Stag = segW1 ++ (segW2 ++ (segW3 ++ (segF1 ++ (segF2 ++ (segCenter ++ (segL1 ++ (segL2 ++ segL3))))))) := by
  rfl


def Stag2 : List GT :=
  segW1 ++ (segW2 ++ (segW3 ++ (segF1 ++ (segF2 ++ (segCenter ++ (segL1 ++ (segL2 ++ segL3)))))))

example : Stag2.length = 76 := by
  simp [Stag2, segW1, segW2, segW3, segF1, segF2, segCenter, segL1, segL2, segL3, Wtag]

lemma sublist_Stag2_decomp {T : List GT} (h : T.Sublist Stag2) :
    ∃ T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT,
      T1.Sublist segW1 ∧ T2.Sublist segW2 ∧ T3.Sublist segW3 ∧
      T4.Sublist segF1 ∧ T5.Sublist segF2 ∧ T6.Sublist segCenter ∧
      T7.Sublist segL1 ∧ T8.Sublist segL2 ∧ T9.Sublist segL3 ∧
      T = T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9))))))) := by
  obtain ⟨T1, R1, h1, hR1, hT1⟩ := sublist_append_decomp h
  obtain ⟨T2, R2, h2, hR2, hT2⟩ := sublist_append_decomp hR1
  obtain ⟨T3, R3, h3, hR3, hT3⟩ := sublist_append_decomp hR2
  obtain ⟨T4, R4, h4, hR4, hT4⟩ := sublist_append_decomp hR3
  obtain ⟨T5, R5, h5, hR5, hT5⟩ := sublist_append_decomp hR4
  obtain ⟨T6, R6, h6, hR6, hT6⟩ := sublist_append_decomp hR5
  obtain ⟨T7, R7, h7, hR7, hT7⟩ := sublist_append_decomp hR6
  obtain ⟨T8, T9, h8, h9, hT8⟩ := sublist_append_decomp hR7
  refine ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  simp only [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]

lemma block_selection_not_two (U : List WT) (hU : U.Sublist Wtag)
    (x bA bD : ℕ) (hx : x ≤ 1) (hA : bA ≤ 1) (hD : bD ≤ 1)
    (h : (U.map evalW).sum + x • c + bA • a + bD • d = 0) :
    x + bA + bD ≠ 2 := by
  intro hsum2
  have hx01 : x = 0 ∨ x = 1 := by omega
  have hA01 : bA = 0 ∨ bA = 1 := by omega
  have hD01 : bD = 0 ∨ bD = 1 := by omega
  rcases hx01 with rfl | rfl
  · rcases hA01 with rfl | rfl
    · rcases hD01 with rfl | rfl <;> omega
    · rcases hD01 with rfl | rfl
      · omega
      · have hneg : (U.map evalW).sum = -(a + d) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_assoc, add_comm, add_left_comm] using h
        have hH : (U.map evalW).sum = H13 := by
          rw [hneg]
          decide
        exact H13_not_mem U hU hH
  · rcases hA01 with rfl | rfl
    · rcases hD01 with rfl | rfl
      · omega
      · have hneg : (U.map evalW).sum = -(c + d) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_assoc, add_comm, add_left_comm] using h
        have hH : (U.map evalW).sum = H23 := by
          rw [hneg]
          decide
        exact H23_not_mem U hU hH
    · rcases hD01 with rfl | rfl
      · have hneg : (U.map evalW).sum = -(c + a) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_assoc, add_comm, add_left_comm] using h
        have hH : (U.map evalW).sum = H12 := by
          rw [hneg]
          decide
        exact H12_not_mem U hU hH
      · omega

set_option synthInstance.maxSize 10000 in
set_option synthInstance.maxHeartbeats 1000000 in
lemma global_counts_trivial
    (x : Fin 2) (bA1 bD1 : Fin 2) (A1 : Fin 3)
    (bA2 bD2 : Fin 2) (A2 : Fin 3) (bA3 bD3 : Fin 2)
    (nF1 nF2 : Fin 5)
    (hnot1 : x.val + bA1.val + bD1.val ≠ 2)
    (hnot2 : x.val + bA2.val + bD2.val ≠ 2)
    (hnot3 : x.val + bA3.val + bD3.val ≠ 2)
    (hF1 : ((3 * (bA1.val + bD1.val) + 2 * A1.val + nF1.val : ℕ) : ZMod 6) = (x.val : ZMod 6))
    (hF2 : ((3 * (bA2.val + bD2.val) + 2 * A2.val + nF2.val : ℕ) : ZMod 6) = (x.val : ZMod 6))
    (hu : (x.val + (bA1.val + bD1.val) + (bA2.val + bD2.val) +
        (bA3.val + bD3.val) + A1.val + A2.val) % 6 = 0) :
    x.val = 0 ∧ bA1.val = 0 ∧ bD1.val = 0 ∧ A1.val = 0 ∧
    bA2.val = 0 ∧ bD2.val = 0 ∧ A2.val = 0 ∧
    bA3.val = 0 ∧ bD3.val = 0 ∧ nF1.val = 0 ∧ nF2.val = 0 := by
  decide +revert

lemma sum_of_sublist_cert {L : List GT} {f : List GT → G15}
    (hcert : L.sublists.all (fun T => decide ((T.map evalST).sum = f T)) = true)
    {T : List GT} (hT : T.Sublist L) : (T.map evalST).sum = f T := by
  have hmem : T ∈ L.sublists := List.mem_sublists.mpr hT
  exact of_decide_eq_true (List.all_eq_true.mp hcert T hmem)

lemma segF1_sum {T : List GT} (hT : T.Sublist segF1) :
    (T.map evalST).sum = (T.length : ℕ) • F1 := by
  exact sum_of_sublist_cert (L := segF1) (f := fun T => (T.length : ℕ) • F1) (by decide) hT

lemma segF2_sum {T : List GT} (hT : T.Sublist segF2) :
    (T.map evalST).sum = (T.length : ℕ) • F2 := by
  exact sum_of_sublist_cert (L := segF2) (f := fun T => (T.length : ℕ) • F2) (by decide) hT

lemma segCenter_sum {T : List GT} (hT : T.Sublist segCenter) :
    (T.map evalST).sum = (T.length : ℕ) • evalST .center := by
  exact sum_of_sublist_cert (L := segCenter) (f := fun T => (T.length : ℕ) • evalST .center) (by decide) hT

def bA1 (T : List GT) : ℕ := if GT.a1 ∈ T then 1 else 0
def bD1 (T : List GT) : ℕ := if GT.d1 ∈ T then 1 else 0
def A1 (T : List GT) : ℕ := (if GT.u1a ∈ T then 1 else 0) + (if GT.u1b ∈ T then 1 else 0)

lemma segL1_sum {T : List GT} (hT : T.Sublist segL1) :
    (T.map evalST).sum =
      bA1 T • evalST .a1 + bD1 T • evalST .d1 + A1 T • evalST .u1a := by
  exact sum_of_sublist_cert (L := segL1)
    (f := fun T => bA1 T • evalST .a1 + bD1 T • evalST .d1 + A1 T • evalST .u1a) (by decide) hT

def bA2 (T : List GT) : ℕ := if GT.a2 ∈ T then 1 else 0
def bD2 (T : List GT) : ℕ := if GT.d2 ∈ T then 1 else 0
def A2 (T : List GT) : ℕ := (if GT.u2a ∈ T then 1 else 0) + (if GT.u2b ∈ T then 1 else 0)

lemma segL2_sum {T : List GT} (hT : T.Sublist segL2) :
    (T.map evalST).sum =
      bA2 T • evalST .a2 + bD2 T • evalST .d2 + A2 T • evalST .u2a := by
  exact sum_of_sublist_cert (L := segL2)
    (f := fun T => bA2 T • evalST .a2 + bD2 T • evalST .d2 + A2 T • evalST .u2a) (by decide) hT

def bA3 (T : List GT) : ℕ := if GT.a3 ∈ T then 1 else 0
def bD3 (T : List GT) : ℕ := if GT.d3 ∈ T then 1 else 0

lemma segL3_sum {T : List GT} (hT : T.Sublist segL3) :
    (T.map evalST).sum = bA3 T • evalST .a3 + bD3 T • evalST .d3 := by
  exact sum_of_sublist_cert (L := segL3)
    (f := fun T => bA3 T • evalST .a3 + bD3 T • evalST .d3) (by decide) hT

def unw1 : GT → WT
  | .w1 t => t | _ => .z
def unw2 : GT → WT
  | .w2 t => t | _ => .z
def unw3 : GT → WT
  | .w3 t => t | _ => .z

lemma segW1_untag {T : List GT} (hT : T.Sublist segW1) :
    (T.map unw1).Sublist Wtag := by
  apply sublist_map_inv (f := GT.w1) (g := unw1)
  · intro t; rfl
  · simpa [segW1] using hT

lemma segW2_untag {T : List GT} (hT : T.Sublist segW2) :
    (T.map unw2).Sublist Wtag := by
  apply sublist_map_inv (f := GT.w2) (g := unw2)
  · intro t; rfl
  · simpa [segW2] using hT

lemma segW3_untag {T : List GT} (hT : T.Sublist segW3) :
    (T.map unw3).Sublist Wtag := by
  apply sublist_map_inv (f := GT.w3) (g := unw3)
  · intro t; rfl
  · simpa [segW3] using hT

lemma in1_sum (L : List G4) : (L.map in1).sum = in1 L.sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [in1, ih]

lemma segW1_sum {T : List GT} (hT : T.Sublist segW1) :
    (T.map evalST).sum = in1 (((T.map unw1).map evalW).sum) := by
  have hmap : T.map evalST = (T.map unw1).map (fun w => in1 (evalW w)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht' : t ∈ segW1 := hT.subset ht
    rcases (List.mem_map.mp ht') with ⟨w, hw, rfl⟩
    rfl
  have hmap2 : (T.map unw1).map (fun w => in1 (evalW w)) =
      ((T.map unw1).map evalW).map in1 := by
    simp [List.map_map]
  rw [hmap, hmap2, in1_sum]

lemma in2_sum (L : List G4) : (L.map in2).sum = in2 L.sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [in2, ih]

lemma in3_sum (L : List G4) : (L.map in3).sum = in3 L.sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [in3, ih]

lemma segW2_sum {T : List GT} (hT : T.Sublist segW2) :
    (T.map evalST).sum = in2 (((T.map unw2).map evalW).sum) := by
  have hmap : T.map evalST = (T.map unw2).map (fun w => in2 (evalW w)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht' : t ∈ segW2 := hT.subset ht
    rcases (List.mem_map.mp ht') with ⟨w, hw, rfl⟩
    rfl
  have hmap2 : (T.map unw2).map (fun w => in2 (evalW w)) =
      ((T.map unw2).map evalW).map in2 := by
    simp [List.map_map]
  rw [hmap, hmap2, in2_sum]

lemma segW3_sum {T : List GT} (hT : T.Sublist segW3) :
    (T.map evalST).sum = in3 (((T.map unw3).map evalW).sum) := by
  have hmap : T.map evalST = (T.map unw3).map (fun w => in3 (evalW w)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht' : t ∈ segW3 := hT.subset ht
    rcases (List.mem_map.mp ht') with ⟨w, hw, rfl⟩
    rfl
  have hmap2 : (T.map unw3).map (fun w => in3 (evalW w)) =
      ((T.map unw3).map evalW).map in3 := by
    simp [List.map_map]
  rw [hmap, hmap2, in3_sum]

lemma block1_eq {T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT}
    (h1 : T1.Sublist segW1) (h2 : T2.Sublist segW2) (h3 : T3.Sublist segW3)
    (h4 : T4.Sublist segF1) (h5 : T5.Sublist segF2) (h6 : T6.Sublist segCenter)
    (h7 : T7.Sublist segL1) (h8 : T8.Sublist segL2) (h9 : T9.Sublist segL3)
    (hsum : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0) :
    ((T1.map unw1).map evalW).sum + (T6.length : ℕ) • c + bA1 T7 • a + bD1 T7 • d = 0 := by
  simp only [List.map_append, List.sum_append] at hsum
  rw [segW1_sum h1, segW2_sum h2, segW3_sum h3,
      segF1_sum h4, segF2_sum h5, segCenter_sum h6,
      segL1_sum h7, segL2_sum h8, segL3_sum h9] at hsum
  have hblock1 := congrArg (fun g : G15 => g.1) hsum
  simpa [in1, in2, in3, List.map_map, Function.comp_def, evalST, F1, F2, U, add_assoc] using hblock1

lemma block2_eq {T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT}
    (h1 : T1.Sublist segW1) (h2 : T2.Sublist segW2) (h3 : T3.Sublist segW3)
    (h4 : T4.Sublist segF1) (h5 : T5.Sublist segF2) (h6 : T6.Sublist segCenter)
    (h7 : T7.Sublist segL1) (h8 : T8.Sublist segL2) (h9 : T9.Sublist segL3)
    (hsum : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0) :
    ((T2.map unw2).map evalW).sum + (T6.length : ℕ) • c + bA2 T8 • a + bD2 T8 • d = 0 := by
  simp only [List.map_append, List.sum_append] at hsum
  rw [segW1_sum h1, segW2_sum h2, segW3_sum h3,
      segF1_sum h4, segF2_sum h5, segCenter_sum h6,
      segL1_sum h7, segL2_sum h8, segL3_sum h9] at hsum
  have hblock2 := congrArg (fun g : G15 => g.2.1) hsum
  simpa [in1, in2, in3, List.map_map, Function.comp_def, evalST, F1, F2, U, add_assoc] using hblock2

lemma block3_eq {T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT}
    (h1 : T1.Sublist segW1) (h2 : T2.Sublist segW2) (h3 : T3.Sublist segW3)
    (h4 : T4.Sublist segF1) (h5 : T5.Sublist segF2) (h6 : T6.Sublist segCenter)
    (h7 : T7.Sublist segL1) (h8 : T8.Sublist segL2) (h9 : T9.Sublist segL3)
    (hsum : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0) :
    ((T3.map unw3).map evalW).sum + (T6.length : ℕ) • c + bA3 T9 • a + bD3 T9 • d = 0 := by
  simp only [List.map_append, List.sum_append] at hsum
  rw [segW1_sum h1, segW2_sum h2, segW3_sum h3,
      segF1_sum h4, segF2_sum h5, segCenter_sum h6,
      segL1_sum h7, segL2_sum h8, segL3_sum h9] at hsum
  have hblock3 := congrArg (fun g : G15 => g.2.2.1) hsum
  simpa [in1, in2, in3, List.map_map, Function.comp_def, evalST, F1, F2, U, add_assoc] using hblock3

lemma F1_eq {T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT}
    (h1 : T1.Sublist segW1) (h2 : T2.Sublist segW2) (h3 : T3.Sublist segW3)
    (h4 : T4.Sublist segF1) (h5 : T5.Sublist segF2) (h6 : T6.Sublist segCenter)
    (h7 : T7.Sublist segL1) (h8 : T8.Sublist segL2) (h9 : T9.Sublist segL3)
    (hsum : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0) :
    ((3 * (bA1 T7 + bD1 T7) + 2 * A1 T7 + T4.length : ℕ) : ZMod 6) = (T6.length : ZMod 6) := by
  simp only [List.map_append, List.sum_append] at hsum
  rw [segW1_sum h1, segW2_sum h2, segW3_sum h3,
      segF1_sum h4, segF2_sum h5, segCenter_sum h6,
      segL1_sum h7, segL2_sum h8, segL3_sum h9] at hsum
  have hF := congrArg (fun g : G15 => g.2.2.2.1) hsum
  simp [in1, in2, in3, List.map_map, Function.comp_def, evalST, F1, F2, U] at hF
  push_cast
  have h6 : (6 : ZMod 6) = 0 := by decide
  linear_combination hF - (T6.length : ZMod 6) * h6

lemma F2_eq {T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT}
    (h1 : T1.Sublist segW1) (h2 : T2.Sublist segW2) (h3 : T3.Sublist segW3)
    (h4 : T4.Sublist segF1) (h5 : T5.Sublist segF2) (h6 : T6.Sublist segCenter)
    (h7 : T7.Sublist segL1) (h8 : T8.Sublist segL2) (h9 : T9.Sublist segL3)
    (hsum : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0) :
    ((3 * (bA2 T8 + bD2 T8) + 2 * A2 T8 + T5.length : ℕ) : ZMod 6) = (T6.length : ZMod 6) := by
  simp only [List.map_append, List.sum_append] at hsum
  rw [segW1_sum h1, segW2_sum h2, segW3_sum h3,
      segF1_sum h4, segF2_sum h5, segCenter_sum h6,
      segL1_sum h7, segL2_sum h8, segL3_sum h9] at hsum
  have hF := congrArg (fun g : G15 => g.2.2.2.2.1) hsum
  simp [in1, in2, in3, List.map_map, Function.comp_def, evalST, F1, F2, U] at hF
  push_cast
  have h6 : (6 : ZMod 6) = 0 := by decide
  linear_combination hF - (T6.length : ZMod 6) * h6

lemma u_eq {T1 T2 T3 T4 T5 T6 T7 T8 T9 : List GT}
    (h1 : T1.Sublist segW1) (h2 : T2.Sublist segW2) (h3 : T3.Sublist segW3)
    (h4 : T4.Sublist segF1) (h5 : T5.Sublist segF2) (h6 : T6.Sublist segCenter)
    (h7 : T7.Sublist segL1) (h8 : T8.Sublist segL2) (h9 : T9.Sublist segL3)
    (hsum : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0) :
    (T6.length + (bA1 T7 + bD1 T7) + (bA2 T8 + bD2 T8) +
      (bA3 T9 + bD3 T9) + A1 T7 + A2 T8) % 6 = 0 := by
  simp only [List.map_append, List.sum_append] at hsum
  rw [segW1_sum h1, segW2_sum h2, segW3_sum h3,
      segF1_sum h4, segF2_sum h5, segCenter_sum h6,
      segL1_sum h7, segL2_sum h8, segL3_sum h9] at hsum
  have hu := congrArg (fun g : G15 => g.2.2.2.2.2) hsum
  simp [in1, in2, in3, List.map_map, Function.comp_def, evalST, F1, F2, U] at hu
  have hu' : ((T6.length + (bA1 T7 + bD1 T7) + (bA2 T8 + bD2 T8) +
      (bA3 T9 + bD3 T9) + A1 T7 + A2 T8 : ℕ) : ZMod 6) = 0 := by
    push_cast
    simpa [add_assoc, add_comm, add_left_comm] using hu
  have hmod := zmod_mod_eq (T6.length + (bA1 T7 + bD1 T7) + (bA2 T8 + bD2 T8) +
      (bA3 T9 + bD3 T9) + A1 T7 + A2 T8) 0 hu'
  simpa using hmod

lemma segL1_mem_cases {a : GT} (ha : a ∈ segL1) :
    a = .a1 ∨ a = .d1 ∨ a = .u1a ∨ a = .u1b := by
  simp only [segL1, List.mem_cons, List.not_mem_nil, or_false] at ha
  tauto

lemma segL2_mem_cases {a : GT} (ha : a ∈ segL2) :
    a = .a2 ∨ a = .d2 ∨ a = .u2a ∨ a = .u2b := by
  simp only [segL2, List.mem_cons, List.not_mem_nil, or_false] at ha
  tauto

lemma segL3_mem_cases {a : GT} (ha : a ∈ segL3) : a = .a3 ∨ a = .d3 := by
  simp only [segL3, List.mem_cons, List.not_mem_nil, or_false] at ha
  tauto

lemma segL1_empty_of {T : List GT} (hT : T.Sublist segL1)
    (hbA : bA1 T = 0) (hbD : bD1 T = 0) (hA : A1 T = 0) : T = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have hamem : a ∈ segL1 := hT.subset ha
  rcases segL1_mem_cases hamem with rfl | rfl | rfl | rfl
  · have : ¬ GT.a1 ∈ T := by
      intro h; unfold bA1 at hbA; simp [h] at hbA
    exact this ha
  · have : ¬ GT.d1 ∈ T := by
      intro h; unfold bD1 at hbD; simp [h] at hbD
    exact this ha
  · have : ¬ GT.u1a ∈ T := by
      intro h; unfold A1 at hA; simp [h] at hA
    exact this ha
  · have : ¬ GT.u1b ∈ T := by
      intro h; unfold A1 at hA; simp [h] at hA
    exact this ha

lemma segL2_empty_of {T : List GT} (hT : T.Sublist segL2)
    (hbA : bA2 T = 0) (hbD : bD2 T = 0) (hA : A2 T = 0) : T = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have hamem : a ∈ segL2 := hT.subset ha
  rcases segL2_mem_cases hamem with rfl | rfl | rfl | rfl
  · have : ¬ GT.a2 ∈ T := by
      intro h; unfold bA2 at hbA; simp [h] at hbA
    exact this ha
  · have : ¬ GT.d2 ∈ T := by
      intro h; unfold bD2 at hbD; simp [h] at hbD
    exact this ha
  · have : ¬ GT.u2a ∈ T := by
      intro h; unfold A2 at hA; simp [h] at hA
    exact this ha
  · have : ¬ GT.u2b ∈ T := by
      intro h; unfold A2 at hA; simp [h] at hA
    exact this ha

lemma segL3_empty_of {T : List GT} (hT : T.Sublist segL3)
    (hbA : bA3 T = 0) (hbD : bD3 T = 0) : T = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have hamem : a ∈ segL3 := hT.subset ha
  rcases segL3_mem_cases hamem with rfl | rfl
  · have : ¬ GT.a3 ∈ T := by
      intro h; unfold bA3 at hbA; simp [h] at hbA
    exact this ha
  · have : ¬ GT.d3 ∈ T := by
      intro h; unfold bD3 at hbD; simp [h] at hbD
    exact this ha

lemma Stag2_zeroSumFree {T : List GT} (hT : T.Sublist Stag2) (hne : T ≠ []) :
    (T.map evalST).sum ≠ 0 := by
  intro hsum
  obtain ⟨T1,T2,T3,T4,T5,T6,T7,T8,T9,h1,h2,h3,h4,h5,h6,h7,h8,h9,hT_eq⟩ := sublist_Stag2_decomp hT
  have hsum' : ((T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ T9)))))))).map evalST).sum = 0 := by
    rw [← hT_eq]; exact hsum
  have hb1 := block1_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum'
  have hb2 := block2_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum'
  have hb3 := block3_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum'
  have hF1 := F1_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum'
  have hF2 := F2_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum'
  have hu := u_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum'
  have hx : T6.length ≤ 1 := by
    have := h6.length_le
    simpa [segCenter] using this
  have hf1 : T4.length ≤ 4 := by
    have := h4.length_le
    simpa [segF1] using this
  have hf2 : T5.length ≤ 4 := by
    have := h5.length_le
    simpa [segF2] using this
  have hbA1 : bA1 T7 ≤ 1 := by unfold bA1; split <;> omega
  have hbD1 : bD1 T7 ≤ 1 := by unfold bD1; split <;> omega
  have hA1 : A1 T7 ≤ 2 := by unfold A1; split <;> split <;> omega
  have hbA2 : bA2 T8 ≤ 1 := by unfold bA2; split <;> omega
  have hbD2 : bD2 T8 ≤ 1 := by unfold bD2; split <;> omega
  have hA2 : A2 T8 ≤ 2 := by unfold A2; split <;> split <;> omega
  have hbA3 : bA3 T9 ≤ 1 := by unfold bA3; split <;> omega
  have hbD3 : bD3 T9 ≤ 1 := by unfold bD3; split <;> omega
  have hn1 : T6.length + bA1 T7 + bD1 T7 ≠ 2 := by
    apply block_selection_not_two (U := T1.map unw1) (hU := segW1_untag h1)
      (x := T6.length) (bA := bA1 T7) (bD := bD1 T7) hx hbA1 hbD1
    exact hb1
  have hn2 : T6.length + bA2 T8 + bD2 T8 ≠ 2 := by
    apply block_selection_not_two (U := T2.map unw2) (hU := segW2_untag h2)
      (x := T6.length) (bA := bA2 T8) (bD := bD2 T8) hx hbA2 hbD2
    exact hb2
  have hn3 : T6.length + bA3 T9 + bD3 T9 ≠ 2 := by
    apply block_selection_not_two (U := T3.map unw3) (hU := segW3_untag h3)
      (x := T6.length) (bA := bA3 T9) (bD := bD3 T9) hx hbA3 hbD3
    exact hb3
  let x : Fin 2 := ⟨T6.length, by omega⟩
  let bA1' : Fin 2 := ⟨bA1 T7, by omega⟩
  let bD1' : Fin 2 := ⟨bD1 T7, by omega⟩
  let A1' : Fin 3 := ⟨A1 T7, by omega⟩
  let bA2' : Fin 2 := ⟨bA2 T8, by omega⟩
  let bD2' : Fin 2 := ⟨bD2 T8, by omega⟩
  let A2' : Fin 3 := ⟨A2 T8, by omega⟩
  let bA3' : Fin 2 := ⟨bA3 T9, by omega⟩
  let bD3' : Fin 2 := ⟨bD3 T9, by omega⟩
  let nF1 : Fin 5 := ⟨T4.length, by omega⟩
  let nF2 : Fin 5 := ⟨T5.length, by omega⟩
  have hn1' : x.val + bA1'.val + bD1'.val ≠ 2 := by simpa [x, bA1', bD1'] using hn1
  have hn2' : x.val + bA2'.val + bD2'.val ≠ 2 := by simpa [x, bA2', bD2'] using hn2
  have hn3' : x.val + bA3'.val + bD3'.val ≠ 2 := by simpa [x, bA3', bD3'] using hn3
  have hF1' : ((3 * (bA1'.val + bD1'.val) + 2 * A1'.val + nF1.val : ℕ) : ZMod 6) = (x.val : ZMod 6) := by
    simpa [x, bA1', bD1', A1', nF1] using hF1
  have hF2' : ((3 * (bA2'.val + bD2'.val) + 2 * A2'.val + nF2.val : ℕ) : ZMod 6) = (x.val : ZMod 6) := by
    simpa [x, bA2', bD2', A2', nF2] using hF2
  have hu' : (x.val + (bA1'.val + bD1'.val) + (bA2'.val + bD2'.val) +
      (bA3'.val + bD3'.val) + A1'.val + A2'.val) % 6 = 0 := by
    simpa [x, bA1', bD1', bA2', bD2', bA3', bD3', A1', A2'] using hu
  have hz := global_counts_trivial x bA1' bD1' A1' bA2' bD2' A2' bA3' bD3' nF1 nF2
    hn1' hn2' hn3' hF1' hF2' hu'
  rcases hz with ⟨hx0,hbA10,hbD10,hA10,hbA20,hbD20,hA20,hbA30,hbD30,hnF10,hnF20⟩
  have hx0' : T6.length = 0 := by simpa [x] using hx0
  have hbA10' : bA1 T7 = 0 := by simpa [bA1'] using hbA10
  have hbD10' : bD1 T7 = 0 := by simpa [bD1'] using hbD10
  have hA10' : A1 T7 = 0 := by simpa [A1'] using hA10
  have hbA20' : bA2 T8 = 0 := by simpa [bA2'] using hbA20
  have hbD20' : bD2 T8 = 0 := by simpa [bD2'] using hbD20
  have hA20' : A2 T8 = 0 := by simpa [A2'] using hA20
  have hbA30' : bA3 T9 = 0 := by simpa [bA3'] using hbA30
  have hbD30' : bD3 T9 = 0 := by simpa [bD3'] using hbD30
  have hnF10' : T4.length = 0 := by simpa [nF1] using hnF10
  have hnF20' : T5.length = 0 := by simpa [nF2] using hnF20
  have hT4 : T4 = [] := List.length_eq_zero_iff.mp hnF10'
  have hT5 : T5 = [] := List.length_eq_zero_iff.mp hnF20'
  have hT6 : T6 = [] := List.length_eq_zero_iff.mp hx0'
  have hb1' : ((T1.map unw1).map evalW).sum = 0 := by
    simpa [hx0', hbA10', hbD10'] using hb1
  have hb2' : ((T2.map unw2).map evalW).sum = 0 := by
    simpa [hx0', hbA20', hbD20'] using hb2
  have hb3' : ((T3.map unw3).map evalW).sum = 0 := by
    simpa [hx0', hbA30', hbD30'] using hb3
  have hU1 : T1.map unw1 = [] := by
    by_contra hneU
    exact Wtag_zeroSumFree (T1.map unw1) (segW1_untag h1) hneU hb1'
  have hU2 : T2.map unw2 = [] := by
    by_contra hneU
    exact Wtag_zeroSumFree (T2.map unw2) (segW2_untag h2) hneU hb2'
  have hU3 : T3.map unw3 = [] := by
    by_contra hneU
    exact Wtag_zeroSumFree (T3.map unw3) (segW3_untag h3) hneU hb3'
  have hT1 : T1 = [] := List.map_eq_nil_iff.mp hU1
  have hT2 : T2 = [] := List.map_eq_nil_iff.mp hU2
  have hT3 : T3 = [] := List.map_eq_nil_iff.mp hU3
  have hT7 : T7 = [] := segL1_empty_of h7 hbA10' hbD10' hA10'
  have hT8 : T8 = [] := segL2_empty_of h8 hbA20' hbD20' hA20'
  have hT9 : T9 = [] := segL3_empty_of h9 hbA30' hbD30'
  have hTnil : T = [] := by
    rw [hT_eq]
    simp [hT1,hT2,hT3,hT4,hT5,hT6,hT7,hT8,hT9]
  exact hne hTnil

lemma exists_sublist_of_map_sublist {α β : Type*} {f : α → β} :
    ∀ {L : List α} {V : List β}, V.Sublist (L.map f) → ∃ T : List α, T.Sublist L ∧ T.map f = V
  | [], V, h => by
      have hV : V = [] := by simpa using h
      exact ⟨[], by simp, by simp [hV]⟩
  | a :: L, V, h => by
      cases V with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b V =>
          have h' : (b :: V).Sublist (f a :: L.map f) := h
          cases h' with
          | cons _ htail =>
              obtain ⟨T, hT, hmap⟩ := exists_sublist_of_map_sublist (L := L) htail
              exact ⟨T, List.Sublist.cons a hT, hmap⟩
          | cons_cons _ htail =>
              obtain ⟨T, hT, hmap⟩ := exists_sublist_of_map_sublist (L := L) htail
              exact ⟨a :: T, List.Sublist.cons_cons a hT, by simp [hmap]⟩

theorem davenport_counterexample :
    ∃ S : List G15, S.length = 76 ∧
      ∀ V : List G15, V.Sublist S → V ≠ [] → V.sum ≠ 0 := by
  refine ⟨Stag2.map evalST, ?_, ?_⟩
  · simp [Stag2, segW1, segW2, segW3, segF1, segF2, segCenter, segL1, segL2, segL3, Wtag]
  · intro V hV hne hzero
    obtain ⟨T, hT, hmap⟩ := exists_sublist_of_map_sublist hV
    have hTne : T ≠ [] := by
      intro hnil
      apply hne
      rw [← hmap, hnil]
      rfl
    have hzeroT : (T.map evalST).sum = 0 := by
      rw [hmap]
      exact hzero
    exact Stag2_zeroSumFree hT hTne hzeroT

theorem davenport_six_fifteen_not_76 :
    ¬ (∀ S : List G15, S.length = 76 →
        ∃ T : List G15, T.Sublist S ∧ T ≠ [] ∧ T.sum = 0) := by
  classical
  intro h
  obtain ⟨S, hlen, hfree⟩ := davenport_counterexample
  rcases h S hlen with ⟨T, hT, hne, hzero⟩
  exact hfree T hT hne hzero


def piAddEquiv {α β M : Type*} [AddCommMonoid M] (e : α ≃ β) : (α → M) ≃+ (β → M) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv f := by funext a; simp
  right_inv f := by funext b; simp
  map_add' f g := by ext b; rfl

def sumArrowAddEquiv (α β M : Type*) [AddCommMonoid M] :
    ((α ⊕ β) → M) ≃+ (α → M) × (β → M) where
  toFun f := (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
  invFun f := fun x => Sum.rec f.1 f.2 x
  left_inv f := by funext x; cases x <;> rfl
  right_inv f := rfl
  map_add' f g := rfl

def fin1AddEquiv (M : Type*) [AddCommMonoid M] : (Fin 1 → M) ≃+ M where
  toFun f := f 0
  invFun m := fun _ => m
  left_inv f := by funext i; rw [Subsingleton.elim i 0]
  right_inv m := rfl
  map_add' f g := rfl

def split15 : Fin 15 ≃ Fin 4 ⊕ Fin 11 := (finSumFinEquiv (m:=4) (n:=11)).symm
def split11 : Fin 11 ≃ Fin 4 ⊕ Fin 7 := (finSumFinEquiv (m:=4) (n:=7)).symm
def split7 : Fin 7 ≃ Fin 4 ⊕ Fin 3 := (finSumFinEquiv (m:=4) (n:=3)).symm
def split3 : Fin 3 ≃ Fin 1 ⊕ Fin 2 := (finSumFinEquiv (m:=1) (n:=2)).symm
def split2 : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m:=1) (n:=1)).symm

def splitFin15 : Fin 15 ≃ Fin 4 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)))) :=
  split15.trans (Equiv.sumCongr (Equiv.refl _)
    (split11.trans (Equiv.sumCongr (Equiv.refl _)
      (split7.trans (Equiv.sumCongr (Equiv.refl _)
        (split3.trans (Equiv.sumCongr (Equiv.refl _)
          (split2.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))))))))))

def eR3 (M : Type*) [AddCommMonoid M] :
    ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) → M) ≃+ (Fin 1 → M) × ((Fin 1 → M) × (Fin 1 → M)) :=
  (sumArrowAddEquiv (Fin 1) (Fin 1 ⊕ Fin 1) M).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (sumArrowAddEquiv (Fin 1) (Fin 1) M))

def eR2 (M : Type*) [AddCommMonoid M] :
    ((Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))) → M) ≃+
      (Fin 4 → M) × ((Fin 1 → M) × ((Fin 1 → M) × (Fin 1 → M))) :=
  (sumArrowAddEquiv (Fin 4) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) M).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (eR3 M))

def eR1 (M : Type*) [AddCommMonoid M] :
    ((Fin 4 ⊕ (Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)))) → M) ≃+
      (Fin 4 → M) × ((Fin 4 → M) × ((Fin 1 → M) × ((Fin 1 → M) × (Fin 1 → M)))) :=
  (sumArrowAddEquiv (Fin 4) (Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))) M).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (eR2 M))

def eS (M : Type*) [AddCommMonoid M] :
    ((Fin 4 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))))) → M) ≃+
      (Fin 4 → M) × ((Fin 4 → M) × ((Fin 4 → M) ×
        ((Fin 1 → M) × ((Fin 1 → M) × (Fin 1 → M))))) :=
  (sumArrowAddEquiv (Fin 4) (Fin 4 ⊕ (Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)))) M).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (eR1 M))

def eFin1Replace (M : Type*) [AddCommMonoid M] :
    ((Fin 1 → M) × ((Fin 1 → M) × (Fin 1 → M))) ≃+ M × (M × M) :=
  AddEquiv.prodCongr (fin1AddEquiv M)
    (AddEquiv.prodCongr (fin1AddEquiv M) (fin1AddEquiv M))

def tuple15AddEquiv (M : Type*) [AddCommMonoid M] :
    ((Fin 4 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))))) → M) ≃+
      (Fin 4 → M) × ((Fin 4 → M) × ((Fin 4 → M) × (M × (M × M)))) :=
  (eS M).trans
    (AddEquiv.prodCongr (AddEquiv.refl _)
      (AddEquiv.prodCongr (AddEquiv.refl _)
        (AddEquiv.prodCongr (AddEquiv.refl _) (eFin1Replace M))))


def s15 : Fin 15 ≃ Fin 14 ⊕ Fin 1 := (finSumFinEquiv (m:=14) (n:=1)).symm
def s14 : Fin 14 ≃ Fin 13 ⊕ Fin 1 := (finSumFinEquiv (m:=13) (n:=1)).symm
def s13 : Fin 13 ≃ Fin 12 ⊕ Fin 1 := (finSumFinEquiv (m:=12) (n:=1)).symm
def s12 : Fin 12 ≃ Fin 8 ⊕ Fin 4 := (finSumFinEquiv (m:=8) (n:=4)).symm
def s8 : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m:=4) (n:=4)).symm

def splitFin15L : Fin 15 ≃ (((((Fin 4 ⊕ Fin 4) ⊕ Fin 4) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) :=
  s15.trans (Equiv.sumCongr
    (s14.trans (Equiv.sumCongr
      (s13.trans (Equiv.sumCongr
        (s12.trans (Equiv.sumCongr s8 (Equiv.refl (Fin 4))))
        (Equiv.refl (Fin 1))))
      (Equiv.refl (Fin 1))))
    (Equiv.refl (Fin 1)))


noncomputable def fin15AddEquiv : (Fin 15 → ZMod 6) ≃+ G15 :=
  (piAddEquiv splitFin15).trans (tuple15AddEquiv (ZMod 6))

theorem davenport_counterexample_fin15 :
    ∃ S : List (Fin 15 → ZMod 6), S.length = 76 ∧
      ∀ V : List (Fin 15 → ZMod 6), V.Sublist S → V ≠ [] → V.sum ≠ 0 := by
  obtain ⟨S, hlen, hfree⟩ := davenport_counterexample
  refine ⟨S.map fin15AddEquiv.symm, ?_, ?_⟩
  · simp [hlen]
  · intro V hV hne hzero
    obtain ⟨T, hT, hmap⟩ := exists_sublist_of_map_sublist (f := fin15AddEquiv.symm) hV
    have hTne : T ≠ [] := by
      intro hnil
      apply hne
      rw [← hmap, hnil]
      rfl
    have hzeroT : T.sum = 0 := by
      have hmap_sum : (T.map fin15AddEquiv.symm).sum = fin15AddEquiv.symm T.sum :=
        List.sum_hom T fin15AddEquiv.symm
      rw [hmap] at hmap_sum
      rw [hzero] at hmap_sum
      have h : fin15AddEquiv.symm T.sum = 0 := by simpa using hmap_sum.symm
      exact fin15AddEquiv.symm.injective (by simpa using h)
    exact hfree T hT hTne hzeroT

theorem davenport_six_fifteen_not_76_fin15 :
    ¬ (∀ S : List (Fin 15 → ZMod 6), S.length = 76 →
        ∃ T : List (Fin 15 → ZMod 6), T.Sublist S ∧ T ≠ [] ∧ T.sum = 0) := by
  classical
  intro h
  obtain ⟨S, hlen, hfree⟩ := davenport_counterexample_fin15
  rcases h S hlen with ⟨T, hT, hne, hzero⟩
  exact hfree T hT hne hzero

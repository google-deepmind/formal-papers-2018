module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanzhong Li, Zhisheng Liu, Bao Shou,
   "Inner Product in Highest-Weight Representation", arXiv:1803.02679 (v2, 2024-07-09),
   https://arxiv.org/abs/1803.02679. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1803_02679.Recursion
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.RootSystem.RankTwo

/-!
# Explicit Computations in the Second Fundamental Representation of `G_2`

This module formalizes the concrete `G_2` fundamental representation `(0, 1)` example of
Section 3.2 and the worked recursive calculations of Appendix A in Chuanzhong Li, Zhisheng Liu,
and Bao Shou, *Inner Product in Highest-Weight Representation* (`arXiv:1803.02679v2`), on
TauCeti's Chevalley Lie algebra `DynkinType.G2.lieBasis`, fundamental weight
`ω_2 = DynkinType.G2.fundamentalWeight DynkinType.valid_G2 1`, and
`PaperLib.Algebra.Lie.ShapovalovForm`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_02679.g2Basis` and `Papers.arxiv_1803_02679.g2Omega2`: the
  Chevalley--Serre basis of `G_2` over `ℚ` (with index `0` for the short simple root `α_1` and
  index `1` for the long simple root `α_2`) and its second fundamental weight `ω_2 = (0, 1)`.
* `Papers.arxiv_1803_02679.g2ZeroPathSec3_1` and `Papers.arxiv_1803_02679.g2ZeroPathSec3_2`:
  the two valid weight-diagram paths from `(0, 1)` to `(0, 0)`, their exact Shapovalov Gram matrix
  `[[72, 36], [36, 24]]`, linear independence of the two path states, and the path-dependence
  theorem `Papers.arxiv_1803_02679.exists_valid_weightPaths_same_weight_pathInner_ne`.
* `Papers.arxiv_1803_02679.g2PathA`, `Papers.arxiv_1803_02679.g2PathB`,
  `Papers.arxiv_1803_02679.g2PathC`, and `Papers.arxiv_1803_02679.g2PathD`: the four valid
  weight-diagram paths from the highest weight `(0, 1)` to the lowest weight `(0, -1)`, their
  intermediate prefix norms, stepwise reduction identities, and exact Shapovalov norms.

## Source correspondence

* Section 3.2, Theorem 5 (`L564--586`, Fig. 3): `g2ZeroPathSec3_1`,
  `g2ZeroPathSec3_2`, `g2ZeroPathSec3_1_isWeightPath`, `g2ZeroPathSec3_2_isWeightPath`,
  `g2ZeroPathSec3_1_weight`, `g2ZeroPathSec3_2_weight`, `g2ZeroPathSec3_1_norm`,
  `g2ZeroPathSec3_2_1_inner`, `g2ZeroPathSec3_2_norm`, `g2ZeroPathStates_linearIndependent`,
  `g2ZeroPath_inner_path_dependent`, `exists_valid_weightPaths_same_weight_pathInner_ne`.
* Appendix A (`L905--1082`, Figs. 4 and 5):
  - Intermediate weight-diagram states (`L940--1008`): `g2HighestWeight_norm`, `g2Path3m1_norm`,
    `g2Path10_norm`, `g2PathM11_norm`, `g2PathM32_norm`, `g2Path2m1_norm`,
    `g2ZeroPathSec3_2_norm`, `g2ZeroPathSec3_1_2_inner` (Eq. (A.1), `L983--990`),
    `g2ZeroPathSec3_1_norm`, `g2ZeroPathSec3_2_1_inner`.
  - Lowest-weight paths `a`, `b`, `c`, `d` (`L907--920`): `g2PathA`, `g2PathB`, `g2PathC`,
    `g2PathD`, their weight-path validity (`g2Path*_isWeightPath`) and endpoint weight `(0, -1)`
    (`g2Path*_weight`).
  - Lowest-weight norm calculation (`L1055--1080`): `g2PathA_reduction_steps`, `g2PathA_norm`,
    `g2PathA_norm_ne_432`, `g2PathB_norm`, `g2PathC_norm`, `g2PathD_norm`, `g2PathA_g2PathD_inner`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace Papers.arxiv_1803_02679

/-! ### 1. The second fundamental representation `(0, 1)` of `G_2` -/

/-- The Chevalley--Serre basis of the split simple Lie algebra `G_2` over `ℚ`, with index `0`
corresponding to the short simple root `α_1` and index `1` to the long simple root `α_2`. -/
noncomputable def g2Basis :
    LieAlgebra.Basis (Fin 2) (DynkinType.G2.cartanSubalgebra DynkinType.valid_G2) :=
  DynkinType.G2.lieBasis DynkinType.valid_G2

/-- Definitional unfolding of `g2Basis`. -/
theorem g2Basis_def : g2Basis = DynkinType.G2.lieBasis DynkinType.valid_G2 := (rfl)

/-- The second fundamental weight `ω_2 = (0, 1)` of `G_2`, satisfying `ω_2(h_1) = 0` and
`ω_2(h_2) = 1`. -/
noncomputable def g2Omega2 : Dual ℚ (DynkinType.G2.cartanSubalgebra DynkinType.valid_G2) :=
  DynkinType.G2.fundamentalWeight DynkinType.valid_G2 (1 : Fin 2)

/-- Definitional unfolding of `g2Omega2`. -/
theorem g2Omega2_def :
    g2Omega2 = DynkinType.G2.fundamentalWeight DynkinType.valid_G2 (1 : Fin 2) := (rfl)

private def g2Cartan : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => -3
    | 1, 1 => 2

private def g2LabelsInt : Fin 2 → ℤ :=
  fun k ↦ if k = (1 : Fin 2) then 1 else 0

private def g2Labels : Fin 2 → ℚ :=
  fun k ↦ (g2LabelsInt k : ℚ)

private lemma g2Labels_eq : g2Labels = fun k ↦ (g2LabelsInt k : ℚ) := rfl

private lemma g2Basis_A_eq_g2Cartan : g2Basis.A = g2Cartan := by
  rw [g2Basis_def, DynkinType.lieBasis_A_eq, TauCeti.DynkinType.cartanMatrix_G2_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g2Cartan]

private lemma g2Omega2_apply_h'_eq_g2Labels :
    (fun k : Fin 2 ↦ g2Omega2 (g2Basis.h' k)) = g2Labels := by
  funext k
  have hk : g2Omega2 (g2Basis.h' k) = if k = (1 : Fin 2) then (1 : ℚ) else 0 := by
    rw [g2Basis_def, g2Omega2_def]
    exact DynkinType.G2.fundamentalWeight_apply_h' DynkinType.valid_G2 (1 : Fin 2) k
  rw [hk, g2Labels, g2LabelsInt]
  split_ifs <;> rfl

/-- Evaluation of the second fundamental weight `g2Omega2` on `h_1` (`0`). -/
@[simp] theorem g2Omega2_apply_h'_zero : g2Omega2 (g2Basis.h' (0 : Fin 2)) = 0 := by
  simpa [g2Labels, g2LabelsInt] using congrFun g2Omega2_apply_h'_eq_g2Labels (0 : Fin 2)

/-- Evaluation of the second fundamental weight `g2Omega2` on `h_2` (`1`). -/
@[simp] theorem g2Omega2_apply_h'_one : g2Omega2 (g2Basis.h' (1 : Fin 2)) = 1 := by
  simpa [g2Labels, g2LabelsInt] using congrFun g2Omega2_apply_h'_eq_g2Labels (1 : Fin 2)

private lemma intCast_algWeight {ι : Type*} (A : Matrix ι ι ℤ) (lam : ι → ℤ)
    (p : List ι) (i : ι) :
    ((algWeight A lam p i : ℤ) : ℚ) = algWeight A (fun k ↦ (lam k : ℚ)) p i := by
  induction p with
  | nil => simp
  | cons j js ih => simp [ih]

private lemma map_intCast_algRaise {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → ℤ)
    (a : ι) (q : List ι) :
    (algRaise A lam a q).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      algRaise A (fun k ↦ (lam k : ℚ)) a q := by
  induction q with
  | nil => simp
  | cons j js ih =>
    simp only [algRaise_cons, List.map_append, ← ih]
    congr 1
    · split_ifs <;> simp [intCast_algWeight]
    · simp only [List.map_map]
      rfl

private lemma map_intCast_insertTerm {ι : Type*} [DecidableEq ι] (c : ℤ) (r : List ι)
    (terms : List (ℤ × List ι)) :
    (insertTerm c r terms).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      insertTerm (c : ℚ) r (terms.map fun x ↦ ((x.1 : ℚ), x.2)) := by
  induction terms with
  | nil =>
    change (if c = 0 then [] else [(c, r)]).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      if (c : ℚ) = 0 then [] else [((c : ℚ), r)]
    by_cases hc : c = 0
    · simp [hc]
    · have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      simp [hc, hcq]
  | cons t rest ih =>
    rcases t with ⟨c', r'⟩
    change (if r = r' then if c + c' = 0 then rest else (c + c', r') :: rest
        else (c', r') :: insertTerm c r rest).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      if r = r' then
        if (c : ℚ) + (c' : ℚ) = 0 then rest.map fun x ↦ ((x.1 : ℚ), x.2)
        else ((c : ℚ) + (c' : ℚ), r') :: rest.map fun x ↦ ((x.1 : ℚ), x.2)
      else ((c' : ℚ), r') :: insertTerm (c : ℚ) r (rest.map fun x ↦ ((x.1 : ℚ), x.2))
    by_cases hrr' : r = r'
    · subst hrr'
      simp only [↓reduceIte]
      by_cases hsum : c + c' = 0
      · have hsumq : (c : ℚ) + (c' : ℚ) = 0 := by exact_mod_cast hsum
        simp [hsum, hsumq]
      · have hsumq : (c : ℚ) + (c' : ℚ) ≠ 0 := by exact_mod_cast hsum
        simp [hsum, hsumq]
    · simp only [hrr', ↓reduceIte, List.map_cons, ih]

private lemma map_intCast_foldr_insertTerm {ι : Type*} [DecidableEq ι] (c : ℤ)
    (rs acc : List (ℤ × List ι)) :
    (rs.foldr (fun (c', r) acc' ↦ insertTerm (c * c') r acc') acc).map
        (fun x ↦ ((x.1 : ℚ), x.2)) =
      (rs.map fun x ↦ ((x.1 : ℚ), x.2)).foldr
        (fun (c', r) acc' ↦ insertTerm ((c : ℚ) * c') r acc')
        (acc.map fun x ↦ ((x.1 : ℚ), x.2)) := by
  induction rs with
  | nil => simp
  | cons t rs ih =>
    rcases t with ⟨c', r⟩
    simp only [List.foldr_cons, List.map_cons, map_intCast_insertTerm, ih, Int.cast_mul]

private lemma map_intCast_algRaiseComb {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℤ)
    (lam : ι → ℤ) (a : ι) (terms : List (ℤ × List ι)) :
    (algRaiseComb A lam a terms).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      algRaiseComb A (fun k ↦ (lam k : ℚ)) a (terms.map fun x ↦ ((x.1 : ℚ), x.2)) := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨c, q⟩
    change ((algRaise A lam a q).foldr (fun (c', r) acc' ↦ insertTerm (c * c') r acc')
        (algRaiseComb A lam a rest)).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      (algRaise A (fun k ↦ (lam k : ℚ)) a q).foldr
        (fun (c', r) acc' ↦ insertTerm ((c : ℚ) * c') r acc')
        (algRaiseComb A (fun k ↦ (lam k : ℚ)) a (rest.map fun x ↦ ((x.1 : ℚ), x.2)))
    rw [map_intCast_foldr_insertTerm, map_intCast_algRaise, ih]

private lemma map_intCast_algRaiseWordComb {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℤ)
    (lam : ι → ℤ) (p : List ι) (terms : List (ℤ × List ι)) :
    (algRaiseWordComb A lam p terms).map (fun x ↦ ((x.1 : ℚ), x.2)) =
      algRaiseWordComb A (fun k ↦ (lam k : ℚ)) p (terms.map fun x ↦ ((x.1 : ℚ), x.2)) := by
  induction p generalizing terms with
  | nil => rfl
  | cons i ps ih =>
    change (algRaiseWordComb A lam ps (algRaiseComb A lam i terms)).map
        (fun x ↦ ((x.1 : ℚ), x.2)) =
      algRaiseWordComb A (fun k ↦ (lam k : ℚ)) ps
        (algRaiseComb A (fun k ↦ (lam k : ℚ)) i (terms.map fun x ↦ ((x.1 : ℚ), x.2)))
    rw [ih, map_intCast_algRaiseComb]

private lemma intCast_algInnerFast {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℤ) (lam : ι → ℤ)
    (p q : List ι) :
    ((algInnerFast A lam p q : ℤ) : ℚ) = algInnerFast A (fun k ↦ (lam k : ℚ)) p q := by
  have hsum : ∀ ts : List (ℤ × List ι),
      (((ts.map fun (c, r) ↦ if r = [] then c else 0).sum : ℤ) : ℚ) =
        ((ts.map fun x ↦ ((x.1 : ℚ), x.2)).map fun (c, r) ↦ if r = [] then c else 0).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rcases t with ⟨c, r⟩
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      split_ifs <;> simp
  change ((((algRaiseWordComb A lam p [(1, q)]).map
      fun (c, r) ↦ if r = [] then c else 0).sum : ℤ) : ℚ) =
    ((algRaiseWordComb A (fun k ↦ (lam k : ℚ)) p [(1, q)]).map
      fun (c, r) ↦ if r = [] then c else 0).sum
  rw [hsum, map_intCast_algRaiseWordComb]
  simp

private lemma g2PathWeight_apply_h'_eq (p : List (Fin 2)) (i : Fin 2) :
    pathWeight g2Basis g2Omega2 p (g2Basis.h' i) =
      ((algWeight g2Cartan g2LabelsInt p i : ℤ) : ℚ) := by
  rw [← algWeight_eq_pathWeight, g2Basis_A_eq_g2Cartan, g2Omega2_apply_h'_eq_g2Labels,
    g2Labels_eq, ← intCast_algWeight]

private lemma g2PathInner_eq (p q : List (Fin 2)) :
    pathInner g2Basis g2Omega2 p q = ((algInnerFast g2Cartan g2LabelsInt p q : ℤ) : ℚ) := by
  rw [algInnerFast_sound, g2Basis_A_eq_g2Cartan, g2Omega2_apply_h'_eq_g2Labels, g2Labels_eq,
    ← intCast_algInnerFast]

private lemma g2_dual_ext {w₁ w₂ : Dual ℚ (DynkinType.G2.cartanSubalgebra DynkinType.valid_G2)}
    (h0 : w₁ (g2Basis.h' (0 : Fin 2)) = w₂ (g2Basis.h' (0 : Fin 2)))
    (h1 : w₁ (g2Basis.h' (1 : Fin 2)) = w₂ (g2Basis.h' (1 : Fin 2))) :
    w₁ = w₂ := by
  refine g2Basis.cartanBasis.ext fun i ↦ ?_
  rw [g2Basis.cartanBasis_apply]
  fin_cases i
  · exact h0
  · exact h1

private lemma isWeightPath_cons_of_pathInner_ne_zero {j : Fin 2} {js : List (Fin 2)}
    (hjs : IsWeightPath g2Basis g2Omega2 js)
    (hne : pathInner g2Basis g2Omega2 (j :: js) (j :: js) ≠ 0) :
    IsWeightPath g2Basis g2Omega2 (j :: js) :=
  (isWeightPath_cons_iff g2Basis g2Omega2 j js).mpr
    ⟨genWeightSpace_ne_bot_of_pathInner_ne_zero g2Basis g2Omega2 hne, hjs⟩

private lemma g2PathInner_eq_of_int {p q : List (Fin 2)} {n : ℤ}
    (h : algInnerFast g2Cartan g2LabelsInt p q = n) :
    pathInner g2Basis g2Omega2 p q = (n : ℚ) := by
  rw [g2PathInner_eq, h]

private lemma g2PathWeight_eq_of_int {p : List (Fin 2)} {i : Fin 2} {n : ℤ}
    (h : algWeight g2Cartan g2LabelsInt p i = n) :
    pathWeight g2Basis g2Omega2 p (g2Basis.h' i) = (n : ℚ) := by
  rw [g2PathWeight_apply_h'_eq, h]

/-! ### 2. Intermediate paths in the weight diagram of `L(ω_2)` -/

/-- Path from `(0, 1)` to `(3, -1)` via `E_2^-`. -/
def g2Path3m1 : List (Fin 2) := [1]

/-- Definitional unfolding of `g2Path3m1`. -/
theorem g2Path3m1_def : g2Path3m1 = [1] := (rfl)

/-- Path from `(0, 1)` to `(1, 0)` via `E_1^- E_2^-`. -/
def g2Path10 : List (Fin 2) := [0, 1]

/-- Definitional unfolding of `g2Path10`. -/
theorem g2Path10_def : g2Path10 = [0, 1] := (rfl)

/-- Path from `(0, 1)` to `(-1, 1)` via `E_1^- E_1^- E_2^-`. -/
def g2PathM11 : List (Fin 2) := [0, 0, 1]

/-- Definitional unfolding of `g2PathM11`. -/
theorem g2PathM11_def : g2PathM11 = [0, 0, 1] := (rfl)

/-- Path from `(0, 1)` to `(-3, 2)` via `E_1^- E_1^- E_1^- E_2^-`. -/
def g2PathM32 : List (Fin 2) := [0, 0, 0, 1]

/-- Definitional unfolding of `g2PathM32`. -/
theorem g2PathM32_def : g2PathM32 = [0, 0, 0, 1] := (rfl)

/-- Path from `(0, 1)` to `(2, -1)` via `E_2^- E_1^- E_1^- E_2^-`. -/
def g2Path2m1 : List (Fin 2) := [1, 0, 0, 1]

/-- Definitional unfolding of `g2Path2m1`. -/
theorem g2Path2m1_def : g2Path2m1 = [1, 0, 0, 1] := (rfl)

/-- First zero-weight path `E_2^- E_1^- E_1^- E_1^- E_2^- |Λ_2⟩` from `(0, 1)` to `(0, 0)` passing
through `(-3, 2)`. -/
def g2ZeroPathSec3_1 : List (Fin 2) := [1, 0, 0, 0, 1]

/-- Definitional unfolding of `g2ZeroPathSec3_1`. -/
theorem g2ZeroPathSec3_1_def : g2ZeroPathSec3_1 = [1, 0, 0, 0, 1] := (rfl)

/-- Second zero-weight path `E_1^- E_2^- E_1^- E_1^- E_2^- |Λ_2⟩` from `(0, 1)` to `(0, 0)`,
passing through `(2, -1)`. -/
def g2ZeroPathSec3_2 : List (Fin 2) := [0, 1, 0, 0, 1]

/-- Definitional unfolding of `g2ZeroPathSec3_2`. -/
theorem g2ZeroPathSec3_2_def : g2ZeroPathSec3_2 = [0, 1, 0, 0, 1] := (rfl)

/-- Dynkin labels of `g2Path3m1` are `(3, -1)`. -/
theorem g2Path3m1_labels :
    pathWeight g2Basis g2Omega2 g2Path3m1 (g2Basis.h' (0 : Fin 2)) = 3 ∧
      pathWeight g2Basis g2Omega2 g2Path3m1 (g2Basis.h' (1 : Fin 2)) = -1 :=
  ⟨by rw [g2Path3m1_def]; exact_mod_cast g2PathWeight_eq_of_int (n := 3) (by decide),
   by rw [g2Path3m1_def]; exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide)⟩

/-- Dynkin labels of `g2Path10` are `(1, 0)`. -/
theorem g2Path10_labels :
    pathWeight g2Basis g2Omega2 g2Path10 (g2Basis.h' (0 : Fin 2)) = 1 ∧
      pathWeight g2Basis g2Omega2 g2Path10 (g2Basis.h' (1 : Fin 2)) = 0 :=
  ⟨by rw [g2Path10_def]; exact_mod_cast g2PathWeight_eq_of_int (n := 1) (by decide),
   by rw [g2Path10_def]; exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)⟩

/-- Dynkin labels of `g2PathM11` are `(-1, 1)`. -/
theorem g2PathM11_labels :
    pathWeight g2Basis g2Omega2 g2PathM11 (g2Basis.h' (0 : Fin 2)) = -1 ∧
      pathWeight g2Basis g2Omega2 g2PathM11 (g2Basis.h' (1 : Fin 2)) = 1 :=
  ⟨by rw [g2PathM11_def]; exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide),
   by rw [g2PathM11_def]; exact_mod_cast g2PathWeight_eq_of_int (n := 1) (by decide)⟩

/-- Dynkin labels of `g2PathM32` are `(-3, 2)`. -/
theorem g2PathM32_labels :
    pathWeight g2Basis g2Omega2 g2PathM32 (g2Basis.h' (0 : Fin 2)) = -3 ∧
      pathWeight g2Basis g2Omega2 g2PathM32 (g2Basis.h' (1 : Fin 2)) = 2 :=
  ⟨by rw [g2PathM32_def]; exact_mod_cast g2PathWeight_eq_of_int (n := -3) (by decide),
   by rw [g2PathM32_def]; exact_mod_cast g2PathWeight_eq_of_int (n := 2) (by decide)⟩

/-- Dynkin labels of `g2Path2m1` are `(2, -1)`. -/
theorem g2Path2m1_labels :
    pathWeight g2Basis g2Omega2 g2Path2m1 (g2Basis.h' (0 : Fin 2)) = 2 ∧
      pathWeight g2Basis g2Omega2 g2Path2m1 (g2Basis.h' (1 : Fin 2)) = -1 :=
  ⟨by rw [g2Path2m1_def]; exact_mod_cast g2PathWeight_eq_of_int (n := 2) (by decide),
   by rw [g2Path2m1_def]; exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide)⟩

/-- The highest-weight state of `L(ω_2)` has unit Shapovalov norm. -/
theorem g2HighestWeight_norm : pathInner g2Basis g2Omega2 [] [] = 1 :=
  pathInner_nil_nil g2Basis g2Omega2

/-- The state at weight `(3, -1)` has Shapovalov norm `1`. -/
theorem g2Path3m1_norm : pathInner g2Basis g2Omega2 g2Path3m1 g2Path3m1 = 1 := by
  rw [g2Path3m1_def]; exact_mod_cast g2PathInner_eq_of_int (n := 1) (by decide)

/-- The state at weight `(1, 0)` has Shapovalov norm `3`. -/
theorem g2Path10_norm : pathInner g2Basis g2Omega2 g2Path10 g2Path10 = 3 := by
  rw [g2Path10_def]; exact_mod_cast g2PathInner_eq_of_int (n := 3) (by decide)

/-- The state at weight `(-1, 1)` has Shapovalov norm `12`. -/
theorem g2PathM11_norm : pathInner g2Basis g2Omega2 g2PathM11 g2PathM11 = 12 := by
  rw [g2PathM11_def]; exact_mod_cast g2PathInner_eq_of_int (n := 12) (by decide)

/-- The state at weight `(-3, 2)` has Shapovalov norm `36`. -/
theorem g2PathM32_norm : pathInner g2Basis g2Omega2 g2PathM32 g2PathM32 = 36 := by
  rw [g2PathM32_def]; exact_mod_cast g2PathInner_eq_of_int (n := 36) (by decide)

/-- The state at weight `(2, -1)` has Shapovalov norm `12`. -/
theorem g2Path2m1_norm : pathInner g2Basis g2Omega2 g2Path2m1 g2Path2m1 = 12 := by
  rw [g2Path2m1_def]; exact_mod_cast g2PathInner_eq_of_int (n := 12) (by decide)

/-- `g2Path3m1` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2Path3m1_isWeightPath : IsWeightPath g2Basis g2Omega2 g2Path3m1 := by
  rw [g2Path3m1_def]
  exact isWeightPath_cons_of_pathInner_ne_zero (isWeightPath_nil g2Basis g2Omega2)
    (by rw [← g2Path3m1_def, g2Path3m1_norm]; norm_num)

/-- `g2Path10` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2Path10_isWeightPath : IsWeightPath g2Basis g2Omega2 g2Path10 := by
  rw [g2Path10_def]
  exact isWeightPath_cons_of_pathInner_ne_zero g2Path3m1_isWeightPath
    (by rw [← g2Path10_def, g2Path10_norm]; norm_num)

/-- `g2PathM11` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2PathM11_isWeightPath : IsWeightPath g2Basis g2Omega2 g2PathM11 := by
  rw [g2PathM11_def]
  exact isWeightPath_cons_of_pathInner_ne_zero g2Path10_isWeightPath
    (by rw [← g2PathM11_def, g2PathM11_norm]; norm_num)

/-- `g2PathM32` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2PathM32_isWeightPath : IsWeightPath g2Basis g2Omega2 g2PathM32 := by
  rw [g2PathM32_def]
  exact isWeightPath_cons_of_pathInner_ne_zero g2PathM11_isWeightPath
    (by rw [← g2PathM32_def, g2PathM32_norm]; norm_num)

/-- `g2Path2m1` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2Path2m1_isWeightPath : IsWeightPath g2Basis g2Omega2 g2Path2m1 := by
  rw [g2Path2m1_def]
  exact isWeightPath_cons_of_pathInner_ne_zero g2PathM11_isWeightPath
    (by rw [← g2Path2m1_def, g2Path2m1_norm]; norm_num)

/-! ### 3. Zero-weight path inner products and path-dependence -/

/-- `g2ZeroPathSec3_1` terminates at the zero weight `(0, 0)`. -/
theorem g2ZeroPathSec3_1_weight : pathWeight g2Basis g2Omega2 g2ZeroPathSec3_1 = 0 := by
  refine g2_dual_ext ?_ ?_
  · rw [g2ZeroPathSec3_1_def, LinearMap.zero_apply]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)
  · rw [g2ZeroPathSec3_1_def, LinearMap.zero_apply]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)

/-- `g2ZeroPathSec3_2` terminates at the zero weight `(0, 0)`. -/
theorem g2ZeroPathSec3_2_weight : pathWeight g2Basis g2Omega2 g2ZeroPathSec3_2 = 0 := by
  refine g2_dual_ext ?_ ?_
  · rw [g2ZeroPathSec3_2_def, LinearMap.zero_apply]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)
  · rw [g2ZeroPathSec3_2_def, LinearMap.zero_apply]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)

/-- Exact Shapovalov self-pairing of `g2ZeroPathSec3_1`: `⟨v^1_{(0,0)} | v^1_{(0,0)}⟩ = 72`. -/
theorem g2ZeroPathSec3_1_norm :
    pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_1 = 72 := by
  rw [g2ZeroPathSec3_1_def]; exact_mod_cast g2PathInner_eq_of_int (n := 72) (by decide)

/-- Exact Shapovalov self-pairing of `g2ZeroPathSec3_2`: `⟨v^2_{(0,0)} | v^2_{(0,0)}⟩ = 24`. -/
theorem g2ZeroPathSec3_2_norm :
    pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_2 = 24 := by
  rw [g2ZeroPathSec3_2_def]; exact_mod_cast g2PathInner_eq_of_int (n := 24) (by decide)

/-- Exact Shapovalov cross-pairing `⟨v^2_{(0,0)} | v^1_{(0,0)}⟩ = 36`. -/
theorem g2ZeroPathSec3_2_1_inner :
    pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_1 = 36 := by
  rw [g2ZeroPathSec3_2_def, g2ZeroPathSec3_1_def]
  exact_mod_cast g2PathInner_eq_of_int (n := 36) (by decide)

/-- Exact Shapovalov cross-pairing `⟨v^1_{(0,0)} | v^2_{(0,0)}⟩ = 36`. -/
theorem g2ZeroPathSec3_1_2_inner :
    pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_2 = 36 := by
  rw [pathInner_comm, g2ZeroPathSec3_2_1_inner]

/-- Disproof of the transposed cross-pairing value `24` for `⟨v^2_{(0,0)} | v^1_{(0,0)}⟩`. -/
theorem g2ZeroPathSec3_2_1_inner_ne_24 :
    pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_1 ≠ 24 := by
  rw [g2ZeroPathSec3_2_1_inner]
  norm_num

/-- Disproof of the transposed self-pairing value `36` for `⟨v^2_{(0,0)} | v^2_{(0,0)}⟩`. -/
theorem g2ZeroPathSec3_2_norm_ne_36 :
    pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_2 ≠ 36 := by
  rw [g2ZeroPathSec3_2_norm]
  norm_num

/-- `g2ZeroPathSec3_1` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2ZeroPathSec3_1_isWeightPath : IsWeightPath g2Basis g2Omega2 g2ZeroPathSec3_1 := by
  rw [g2ZeroPathSec3_1_def]
  exact isWeightPath_cons_of_pathInner_ne_zero g2PathM32_isWeightPath
    (by rw [← g2ZeroPathSec3_1_def, g2ZeroPathSec3_1_norm]; norm_num)

/-- `g2ZeroPathSec3_2` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2ZeroPathSec3_2_isWeightPath : IsWeightPath g2Basis g2Omega2 g2ZeroPathSec3_2 := by
  rw [g2ZeroPathSec3_2_def]
  exact isWeightPath_cons_of_pathInner_ne_zero g2Path2m1_isWeightPath
    (by rw [← g2ZeroPathSec3_2_def, g2ZeroPathSec3_2_norm]; norm_num)

/-- The two zero-weight path states `pathState g2Basis g2Omega2 g2ZeroPathSec3_1` and
`pathState g2Basis g2Omega2 g2ZeroPathSec3_2` are `ℚ`-linearly independent (their Shapovalov Gram
determinant is `72 * 24 - 36^2 = 432 ≠ 0`). -/
theorem g2ZeroPathStates_linearIndependent :
    LinearIndependent ℚ
      ![pathState g2Basis g2Omega2 g2ZeroPathSec3_1,
        pathState g2Basis g2Omega2 g2ZeroPathSec3_2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum :
      c 0 • pathState g2Basis g2Omega2 g2ZeroPathSec3_1 +
        c 1 • pathState g2Basis g2Omega2 g2ZeroPathSec3_2 = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h1 : 72 * c 0 + 36 * c 1 = 0 := by
    have h0 := congrArg
      (LieAlgebra.Basis.irreducibleShapovalovForm g2Basis g2Omega2
        (pathState g2Basis g2Omega2 g2ZeroPathSec3_1))
      hsum
    simp only [map_add, map_smul, map_zero, smul_eq_mul, ← pathInner_def,
      g2ZeroPathSec3_1_norm, g2ZeroPathSec3_1_2_inner] at h0
    linarith
  have h2 : 36 * c 0 + 24 * c 1 = 0 := by
    have h0 := congrArg
      (LieAlgebra.Basis.irreducibleShapovalovForm g2Basis g2Omega2
        (pathState g2Basis g2Omega2 g2ZeroPathSec3_2))
      hsum
    simp only [map_add, map_smul, map_zero, smul_eq_mul, ← pathInner_def,
      g2ZeroPathSec3_2_1_inner, g2ZeroPathSec3_2_norm] at h0
    linarith
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- Path-dependence of Shapovalov inner products in `L(ω_2)` of `G_2`: the two valid
weight-diagram paths `g2ZeroPathSec3_1` and `g2ZeroPathSec3_2` reach the same zero weight in the
same number of steps, yet have distinct self-pairings (`72 ≠ 24`) and cross-pairing (`72 ≠ 36`).
-/
theorem g2ZeroPath_inner_path_dependent :
    IsWeightPath g2Basis g2Omega2 g2ZeroPathSec3_1 ∧
      IsWeightPath g2Basis g2Omega2 g2ZeroPathSec3_2 ∧
      g2ZeroPathSec3_1.length = g2ZeroPathSec3_2.length ∧
      pathWeight g2Basis g2Omega2 g2ZeroPathSec3_1 =
        pathWeight g2Basis g2Omega2 g2ZeroPathSec3_2 ∧
      pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_1 ≠
        pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_2 ∧
      pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_1 ≠
        pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_2 := by
  refine ⟨g2ZeroPathSec3_1_isWeightPath, g2ZeroPathSec3_2_isWeightPath,
    by rw [g2ZeroPathSec3_1_def, g2ZeroPathSec3_2_def]; rfl,
    by rw [g2ZeroPathSec3_1_weight, g2ZeroPathSec3_2_weight], ?_, ?_⟩
  · rw [g2ZeroPathSec3_1_norm, g2ZeroPathSec3_2_norm]
    norm_num
  · rw [g2ZeroPathSec3_1_norm, g2ZeroPathSec3_1_2_inner]
    norm_num

/-- Shapovalov inner products of path states depend on the chosen weight-diagram paths reaching a
given weight: there exist a simple Lie algebra of valid Dynkin type, a fundamental highest weight,
and two valid weight-diagram paths of equal length and equal terminal weight whose self-pairings
and cross-pairing are distinct. -/
theorem exists_valid_weightPaths_same_weight_pathInner_ne :
    ∃ (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) (p q : List (Fin t.rank)),
      IsWeightPath (t.lieBasis ht) (t.fundamentalWeight ht i) p ∧
      IsWeightPath (t.lieBasis ht) (t.fundamentalWeight ht i) q ∧
      p.length = q.length ∧
      pathWeight (t.lieBasis ht) (t.fundamentalWeight ht i) p =
        pathWeight (t.lieBasis ht) (t.fundamentalWeight ht i) q ∧
      pathInner (t.lieBasis ht) (t.fundamentalWeight ht i) p p ≠
        pathInner (t.lieBasis ht) (t.fundamentalWeight ht i) q q ∧
      pathInner (t.lieBasis ht) (t.fundamentalWeight ht i) p p ≠
        pathInner (t.lieBasis ht) (t.fundamentalWeight ht i) p q :=
  ⟨DynkinType.G2, DynkinType.valid_G2, (1 : Fin 2), g2ZeroPathSec3_1, g2ZeroPathSec3_2,
    g2ZeroPath_inner_path_dependent⟩

/-! ### 4. The four lowest-weight paths in `L(ω_2)` and recursive calculations -/

/-- First lowest-weight path `a` from `(0, 1)` to `(0, -1)` passing through `(-3, 2)` and
`(-2, 1)`. -/
def g2PathA : List (Fin 2) := [1, 0, 0, 1, 0, 1, 0, 0, 0, 1]

/-- Definitional unfolding of `g2PathA`. -/
theorem g2PathA_def : g2PathA = [1, 0, 0, 1, 0, 1, 0, 0, 0, 1] := (rfl)

/-- Second lowest-weight path `b` from `(0, 1)` to `(0, -1)` passing through `(2, -1)` and
`(-2, 1)`. -/
def g2PathB : List (Fin 2) := [1, 0, 0, 1, 0, 0, 1, 0, 0, 1]

/-- Definitional unfolding of `g2PathB`. -/
theorem g2PathB_def : g2PathB = [1, 0, 0, 1, 0, 0, 1, 0, 0, 1] := (rfl)

/-- Third lowest-weight path `c` from `(0, 1)` to `(0, -1)` passing through `(-3, 2)` and
`(3, -2)`. -/
def g2PathC : List (Fin 2) := [1, 0, 0, 0, 1, 1, 0, 0, 0, 1]

/-- Definitional unfolding of `g2PathC`. -/
theorem g2PathC_def : g2PathC = [1, 0, 0, 0, 1, 1, 0, 0, 0, 1] := (rfl)

/-- Fourth lowest-weight path `d` from `(0, 1)` to `(0, -1)` passing through `(2, -1)` and
`(3, -2)`. -/
def g2PathD : List (Fin 2) := [1, 0, 0, 0, 1, 0, 1, 0, 0, 1]

/-- Definitional unfolding of `g2PathD`. -/
theorem g2PathD_def : g2PathD = [1, 0, 0, 0, 1, 0, 1, 0, 0, 1] := (rfl)

/-- `g2PathA` terminates at the lowest weight `-ω_2 = (0, -1)`. -/
theorem g2PathA_weight : pathWeight g2Basis g2Omega2 g2PathA = -g2Omega2 := by
  refine g2_dual_ext ?_ ?_
  · rw [g2PathA_def, LinearMap.neg_apply, g2Omega2_apply_h'_zero]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)
  · rw [g2PathA_def, LinearMap.neg_apply, g2Omega2_apply_h'_one]
    exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide)

/-- `g2PathB` terminates at the lowest weight `-ω_2 = (0, -1)`. -/
theorem g2PathB_weight : pathWeight g2Basis g2Omega2 g2PathB = -g2Omega2 := by
  refine g2_dual_ext ?_ ?_
  · rw [g2PathB_def, LinearMap.neg_apply, g2Omega2_apply_h'_zero]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)
  · rw [g2PathB_def, LinearMap.neg_apply, g2Omega2_apply_h'_one]
    exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide)

/-- `g2PathC` terminates at the lowest weight `-ω_2 = (0, -1)`. -/
theorem g2PathC_weight : pathWeight g2Basis g2Omega2 g2PathC = -g2Omega2 := by
  refine g2_dual_ext ?_ ?_
  · rw [g2PathC_def, LinearMap.neg_apply, g2Omega2_apply_h'_zero]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)
  · rw [g2PathC_def, LinearMap.neg_apply, g2Omega2_apply_h'_one]
    exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide)

/-- `g2PathD` terminates at the lowest weight `-ω_2 = (0, -1)`. -/
theorem g2PathD_weight : pathWeight g2Basis g2Omega2 g2PathD = -g2Omega2 := by
  refine g2_dual_ext ?_ ?_
  · rw [g2PathD_def, LinearMap.neg_apply, g2Omega2_apply_h'_zero]
    exact_mod_cast g2PathWeight_eq_of_int (n := 0) (by decide)
  · rw [g2PathD_def, LinearMap.neg_apply, g2Omega2_apply_h'_one]
    exact_mod_cast g2PathWeight_eq_of_int (n := -1) (by decide)

/-- Exact Shapovalov self-pairing of `g2PathA`: `⟨v^a_{(0,-1)} | v^a_{(0,-1)}⟩ = 1296 = 36 * 36`.
-/
theorem g2PathA_norm : pathInner g2Basis g2Omega2 g2PathA g2PathA = 1296 := by
  rw [g2PathA_def]; exact_mod_cast g2PathInner_eq_of_int (n := 1296) (by decide)

/-- Disproof of the `12 * 36 = 432` evaluation for `⟨v^a_{(0,-1)} | v^a_{(0,-1)}⟩`. -/
theorem g2PathA_norm_ne_432 : pathInner g2Basis g2Omega2 g2PathA g2PathA ≠ 12 * 36 := by
  rw [g2PathA_norm]
  norm_num

/-- Exact Shapovalov self-pairing of `g2PathB`: `⟨v^b_{(0,-1)} | v^b_{(0,-1)}⟩ = 576`. -/
theorem g2PathB_norm : pathInner g2Basis g2Omega2 g2PathB g2PathB = 576 := by
  rw [g2PathB_def]; exact_mod_cast g2PathInner_eq_of_int (n := 576) (by decide)

/-- Exact Shapovalov self-pairing of `g2PathC`: `⟨v^c_{(0,-1)} | v^c_{(0,-1)}⟩ = 5184`. -/
theorem g2PathC_norm : pathInner g2Basis g2Omega2 g2PathC g2PathC = 5184 := by
  rw [g2PathC_def]; exact_mod_cast g2PathInner_eq_of_int (n := 5184) (by decide)

/-- Exact Shapovalov self-pairing of `g2PathD`: `⟨v^d_{(0,-1)} | v^d_{(0,-1)}⟩ = 1296`. -/
theorem g2PathD_norm : pathInner g2Basis g2Omega2 g2PathD g2PathD = 1296 := by
  rw [g2PathD_def]; exact_mod_cast g2PathInner_eq_of_int (n := 1296) (by decide)

/-- Cross-pairing `⟨v^a_{(0,-1)} | v^d_{(0,-1)}⟩ = 1296`, matching `g2PathA_norm` and
`g2PathD_norm` in the one-dimensional lowest-weight space of `L(ω_2)`. -/
theorem g2PathA_g2PathD_inner : pathInner g2Basis g2Omega2 g2PathA g2PathD = 1296 := by
  rw [g2PathA_def, g2PathD_def]; exact_mod_cast g2PathInner_eq_of_int (n := 1296) (by decide)

/-- Stepwise reduction identities for `⟨v^a_{(0,-1)} | v^a_{(0,-1)}⟩`, peeling `E_2^+`, `E_1^+`,
`E_1^+`, `E_2^+`, and `E_1^+` down to `36 * ⟨v^1_{(0,0)} | v^2_{(0,0)}⟩ = 36 * 36 = 1296`. -/
theorem g2PathA_reduction_steps :
    pathInner g2Basis g2Omega2 g2PathA g2PathA =
        pathInner g2Basis g2Omega2 [0, 0, 1, 0, 1, 0, 0, 0, 1] [0, 0, 1, 0, 1, 0, 0, 0, 1] ∧
      pathInner g2Basis g2Omega2 [0, 0, 1, 0, 1, 0, 0, 0, 1] [0, 0, 1, 0, 1, 0, 0, 0, 1] =
        3 * pathInner g2Basis g2Omega2 [0, 1, 0, 1, 0, 0, 0, 1] [0, 0, 1, 0, 1, 0, 0, 1] ∧
      3 * pathInner g2Basis g2Omega2 [0, 1, 0, 1, 0, 0, 0, 1] [0, 0, 1, 0, 1, 0, 0, 1] =
        12 * pathInner g2Basis g2Omega2 [1, 0, 1, 0, 0, 0, 1] [0, 1, 0, 1, 0, 0, 1] ∧
      12 * pathInner g2Basis g2Omega2 [1, 0, 1, 0, 0, 0, 1] [0, 1, 0, 1, 0, 0, 1] =
        12 * pathInner g2Basis g2Omega2 [0, 1, 0, 0, 0, 1] [0, 1, 0, 0, 0, 1] ∧
      12 * pathInner g2Basis g2Omega2 [0, 1, 0, 0, 0, 1] [0, 1, 0, 0, 0, 1] =
        36 * pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_2 ∧
      36 * pathInner g2Basis g2Omega2 g2ZeroPathSec3_1 g2ZeroPathSec3_2 = 1296 := by
  have hA9 : pathInner g2Basis g2Omega2 [0, 0, 1, 0, 1, 0, 0, 0, 1]
      [0, 0, 1, 0, 1, 0, 0, 0, 1] = 1296 := by
    exact_mod_cast g2PathInner_eq_of_int (n := 1296) (by decide)
  have hAD8 : pathInner g2Basis g2Omega2 [0, 1, 0, 1, 0, 0, 0, 1]
      [0, 0, 1, 0, 1, 0, 0, 1] = 432 := by
    exact_mod_cast g2PathInner_eq_of_int (n := 432) (by decide)
  have hAD7 : pathInner g2Basis g2Omega2 [1, 0, 1, 0, 0, 0, 1]
      [0, 1, 0, 1, 0, 0, 1] = 108 := by
    exact_mod_cast g2PathInner_eq_of_int (n := 108) (by decide)
  have hA6 : pathInner g2Basis g2Omega2 [0, 1, 0, 0, 0, 1] [0, 1, 0, 0, 0, 1] = 108 := by
    exact_mod_cast g2PathInner_eq_of_int (n := 108) (by decide)
  rw [g2PathA_norm, hA9, hAD8, hAD7, hA6, g2ZeroPathSec3_1_2_inner]
  norm_num

private lemma g2PathInner_ne_zero_of_int {p : List (Fin 2)} {n : ℤ}
    (h : algInnerFast g2Cartan g2LabelsInt p p = n) (hn : n ≠ 0) :
    pathInner g2Basis g2Omega2 p p ≠ 0 := by
  rw [g2PathInner_eq_of_int h]
  exact Int.cast_ne_zero.mpr hn

/-- `g2PathA` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2PathA_isWeightPath : IsWeightPath g2Basis g2Omega2 g2PathA := by
  have h6 : IsWeightPath g2Basis g2Omega2 [0, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero g2ZeroPathSec3_1_isWeightPath
      (g2PathInner_ne_zero_of_int (n := 108) (by decide) (by decide))
  have h7 : IsWeightPath g2Basis g2Omega2 [1, 0, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h6
      (g2PathInner_ne_zero_of_int (n := 108) (by decide) (by decide))
  have h8 : IsWeightPath g2Basis g2Omega2 [0, 1, 0, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h7
      (g2PathInner_ne_zero_of_int (n := 432) (by decide) (by decide))
  have h9 : IsWeightPath g2Basis g2Omega2 [0, 0, 1, 0, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h8
      (g2PathInner_ne_zero_of_int (n := 1296) (by decide) (by decide))
  rw [g2PathA_def]
  exact isWeightPath_cons_of_pathInner_ne_zero h9
    (by rw [← g2PathA_def, g2PathA_norm]; norm_num)

/-- `g2PathB` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2PathB_isWeightPath : IsWeightPath g2Basis g2Omega2 g2PathB := by
  have h6 : IsWeightPath g2Basis g2Omega2 [0, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero g2ZeroPathSec3_2_isWeightPath
      (g2PathInner_ne_zero_of_int (n := 48) (by decide) (by decide))
  have h7 : IsWeightPath g2Basis g2Omega2 [1, 0, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h6
      (g2PathInner_ne_zero_of_int (n := 48) (by decide) (by decide))
  have h8 : IsWeightPath g2Basis g2Omega2 [0, 1, 0, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h7
      (g2PathInner_ne_zero_of_int (n := 192) (by decide) (by decide))
  have h9 : IsWeightPath g2Basis g2Omega2 [0, 0, 1, 0, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h8
      (g2PathInner_ne_zero_of_int (n := 576) (by decide) (by decide))
  rw [g2PathB_def]
  exact isWeightPath_cons_of_pathInner_ne_zero h9
    (by rw [← g2PathB_def, g2PathB_norm]; norm_num)

/-- `g2PathC` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2PathC_isWeightPath : IsWeightPath g2Basis g2Omega2 g2PathC := by
  have h6 : IsWeightPath g2Basis g2Omega2 [1, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero g2ZeroPathSec3_1_isWeightPath
      (g2PathInner_ne_zero_of_int (n := 144) (by decide) (by decide))
  have h7 : IsWeightPath g2Basis g2Omega2 [0, 1, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h6
      (g2PathInner_ne_zero_of_int (n := 432) (by decide) (by decide))
  have h8 : IsWeightPath g2Basis g2Omega2 [0, 0, 1, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h7
      (g2PathInner_ne_zero_of_int (n := 1728) (by decide) (by decide))
  have h9 : IsWeightPath g2Basis g2Omega2 [0, 0, 0, 1, 1, 0, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h8
      (g2PathInner_ne_zero_of_int (n := 5184) (by decide) (by decide))
  rw [g2PathC_def]
  exact isWeightPath_cons_of_pathInner_ne_zero h9
    (by rw [← g2PathC_def, g2PathC_norm]; norm_num)

/-- `g2PathD` is a valid weight-diagram path in `L(ω_2)`. -/
theorem g2PathD_isWeightPath : IsWeightPath g2Basis g2Omega2 g2PathD := by
  have h6 : IsWeightPath g2Basis g2Omega2 [1, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero g2ZeroPathSec3_2_isWeightPath
      (g2PathInner_ne_zero_of_int (n := 36) (by decide) (by decide))
  have h7 : IsWeightPath g2Basis g2Omega2 [0, 1, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h6
      (g2PathInner_ne_zero_of_int (n := 108) (by decide) (by decide))
  have h8 : IsWeightPath g2Basis g2Omega2 [0, 0, 1, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h7
      (g2PathInner_ne_zero_of_int (n := 432) (by decide) (by decide))
  have h9 : IsWeightPath g2Basis g2Omega2 [0, 0, 0, 1, 0, 1, 0, 0, 1] :=
    isWeightPath_cons_of_pathInner_ne_zero h8
      (g2PathInner_ne_zero_of_int (n := 1296) (by decide) (by decide))
  rw [g2PathD_def]
  exact isWeightPath_cons_of_pathInner_ne_zero h9
    (by rw [← g2PathD_def, g2PathD_norm]; norm_num)

end Papers.arxiv_1803_02679

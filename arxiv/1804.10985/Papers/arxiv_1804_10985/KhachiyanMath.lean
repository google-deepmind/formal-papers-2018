module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.KhachiyanGeom
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounded Khachiyan Ellipsoid Algorithm: Loop Invariant and Soundness

Proves the loop invariant, intermediate bit-size bounds (`ellipsoidLoop_state_bounds`), and
exact soundness and completeness (`ellipsoidDecide_eq_true_iff`) of the fixed-point rounded
Khachiyan ellipsoid algorithm defined in `Papers.arxiv_1804_10985.KhachiyanGeom`.

## Main results

* `Papers.arxiv_1804_10985.ellipsoidLoop_state_bounds`: structural and entrywise magnitude bounds
  for every reachable iterate of `ellipsoidStep`.
* `Papers.arxiv_1804_10985.ellipsoidDecide_eq_true_iff`:
  `ellipsoidDecide C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`.
-/

public section

namespace Papers.arxiv_1804_10985

open Cslib.Complexity Cslib.Complexity.LPFeasibility Finset Matrix MeasureTheory
open Mathlib.Tactic.Matrix

/-! ### Representation Bridge and Loop Invariant -/

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private noncomputable def shapeToMatrix (n P : ℕ) (M : List (List ℤ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((M.getD i.1 []).getD j.1 0 : ℝ) / (P : ℝ)

private noncomputable def vecToReal (n P : ℕ) (v : List ℤ) : Fin n → ℝ :=
  fun i => (v.getD i.1 0 : ℝ) / (P : ℝ)

private theorem dotProduct_list_eq_sum_fin {n : ℕ} (a b : List ℤ) :
    ListMatrix.dotProduct n a b = ∑ j : Fin n, a.getD j.1 0 * b.getD j.1 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]

private theorem ellipsoidStep_feasible_false_of_halted_false (par : EllipsoidParams)
    {s : EllipsoidState} :
    (ellipsoidStep par s).halted = false → (ellipsoidStep par s).feasible = false := by
  intro hh
  rw [ellipsoidStep_eq] at hh ⊢
  by_cases h1 : s.halted = true
  · simp only [h1, ↓reduceIte] at hh
    exact absurd hh (by decide)
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hh ⊢
    cases hf : par.sys.find? _ with
    | none =>
      simp only [hf] at hh
      exact absurd hh (by decide)
    | some row =>
      simp only [hf] at hh ⊢
      by_cases hs : ListMatrix.dotProduct par.dim row.coeffs
          ((List.range par.dim).map fun i =>
            ListMatrix.dotProduct par.dim (s.shape.getD i []) row.coeffs) ≤ 0
      · simp only [hs, ↓reduceIte] at hh
        exact absurd hh (by decide)
      · simp only [hs, ↓reduceIte] at hh ⊢
        by_cases hr : Nat.sqrt (par.prec * (ListMatrix.dotProduct par.dim row.coeffs
            ((List.range par.dim).map fun i =>
              ListMatrix.dotProduct par.dim (s.shape.getD i []) row.coeffs)).toNat) = 0
        · simp only [hr, ↓reduceIte] at hh
          exact absurd hh (by decide)
        · simp only [hr, ↓reduceIte]

/-- Full loop invariant for iteration `k ≤ N + 1` of the rounded ellipsoid algorithm, parameterized
by opaque scaling integers `P`, `R2` to avoid `whnf` expansion of large powers of `2`. -/
private def EllipsoidInv (C : List LinearInequality) (S P R2 k : ℕ) (s : EllipsoidState) : Prop :=
  let n := lpDim C
  let R2R : ℝ := (R2 : ℝ)
  let lam : ℝ := (4 : ℝ) ^ (-(k : ℤ)) * R2R
  let Lam : ℝ := (4 : ℝ) ^ k * R2R
  let A : Matrix (Fin n) (Fin n) ℝ := shapeToMatrix n P s.shape
  let c : Fin n → ℝ := vecToReal n P s.center
  s.shape.length = n ∧
  (∀ row ∈ s.shape, row.length = n) ∧
  s.center.length = n ∧
  (∀ row ∈ s.shape, ∀ z ∈ row, |z| ≤ ((P * 4 ^ k * R2 : ℕ) : ℤ)) ∧
  (∀ z ∈ s.center, |z| ≤ ((P * 2 ^ k * (2 ^ lpRExp S + 1) : ℕ) : ℤ)) ∧
  (if s.halted then
      (s.feasible = true ↔ C ∈ LPFeasibility)
    else
      A.IsSymm ∧
      A.PosDef ∧
      LoewnerLe (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) A ∧
      LoewnerLe A (Lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      perturbedPolytope C ⊆ ellipsoid A c ∧
      volume (ellipsoid A c) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1)))) *
          volume (ellipsoid (R2R • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))

private theorem ellipsoidInv_zero {C : List LinearInequality} {S P R2 : ℕ}
    (hSeq : S = lpBitSize C) (hPeq : P = 2 ^ lpPrec (lpDim C) S)
    (hR2eq : R2 = 2 ^ (2 * lpRExp S)) :
    EllipsoidInv C S P R2 0 (ellipsoidInit (lpDim C) P R2) := by
  let n := lpDim C
  have hPpos : (0 : ℝ) < (P : ℝ) := by rw [hPeq]; exact Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hR2pos : (0 : ℝ) < (R2 : ℝ) := by rw [hR2eq]; exact Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hR2R : (R2 : ℝ) = (((2 ^ lpRExp S : ℕ) : ℝ)) ^ 2 := by
    have : R2 = (2 ^ lpRExp S) ^ 2 := by rw [hR2eq, mul_comm, pow_mul]
    rw [this, Nat.cast_pow]
  have hAeq : shapeToMatrix n P (ellipsoidInit n P R2).shape =
      (R2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [shapeToMatrix, ellipsoidInit_shape, of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [getD_map_range n _ [] i.2, getD_map_range n _ 0 j.2]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      push_cast
      field_simp [hPpos.ne']
    · have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [hij, hval, ↓reduceIte, Int.cast_zero, zero_div, mul_zero]
  have hceq : vecToReal n P (ellipsoidInit n P R2).center = 0 := by
    funext i
    simp only [vecToReal, ellipsoidInit_center, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact i.2),
      List.getElem_replicate]
    simp only [Int.cast_zero, zero_div]
  dsimp only [EllipsoidInv]
  refine ⟨by simp only [ellipsoidInit_shape, List.length_map, List.length_range],
    fun row hrow => ?_,
    by simp only [ellipsoidInit_center, List.length_replicate],
    fun row hrow z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [ellipsoidInit_shape] at hrow
    rcases List.mem_map.mp hrow with ⟨_, _, rfl⟩
    simp only [List.length_map, List.length_range]
  · rw [ellipsoidInit_shape] at hrow
    rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
    split_ifs
    · simp only [pow_zero, mul_one, Int.abs_natCast]; exact le_rfl
    · simp only [abs_zero]; exact Int.natCast_nonneg _
  · rw [ellipsoidInit_center, List.mem_replicate] at hz
    rw [hz.2, abs_zero]
    exact Int.natCast_nonneg _
  · simp only [ellipsoidInit_halted, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul, pow_zero,
      Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    rw [hAeq, hceq]
    refine ⟨?_, PosDef.one.smul hR2pos, loewner_refl _, loewner_refl _, ?_, le_rfl⟩
    · ext i j
      simp only [transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
    · intro x hx
      rw [hR2R, ellipsoid_sq_smul_one (Nat.cast_pos.mpr (Nat.two_pow_pos _)).ne']
      simpa only [Set.mem_ofPred_eq, sub_zero, hSeq] using hx.2

private theorem ellipsoidInv_step {C : List LinearInequality} (hn : 1 ≤ lpDim C)
    {S P Qpow R2 k : ℕ} (hSeq : S = lpBitSize C) (hPeq : P = 2 ^ lpPrec (lpDim C) S)
    (hQeq : Qpow = 2 ^ lpQExp S) (hR2eq : R2 = 2 ^ (2 * lpRExp S))
    (hk : k ≤ lpSteps (lpDim C) S) {s : EllipsoidState}
    (hInv : EllipsoidInv C S P R2 k s) :
    EllipsoidInv C S P R2 (k + 1) (ellipsoidStep ⟨C, lpDim C, P, Qpow⟩ s) := by
  let n := lpDim C
  let N := lpSteps n S
  let R2R : ℝ := (R2 : ℝ)
  let par : EllipsoidParams := ⟨C, n, P, Qpow⟩
  change EllipsoidInv C S P R2 (k + 1) (ellipsoidStep par s)
  have hkN : k ≤ N := hk
  have hS1 : 1 ≤ S := hSeq ▸ one_le_lpBitSize C
  have hnS : n ≤ S := hSeq ▸ lpDim_le_lpBitSize C
  have hP1 : 1 ≤ P := hPeq ▸ Nat.one_le_two_pow
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hP1)
  have hQpos : (0 : ℝ) < (Qpow : ℝ) := by rw [hQeq]; exact Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hR2ge1 : (1 : ℝ) ≤ R2R := by
    dsimp [R2R]; rw [hR2eq]; exact Nat.one_le_cast.mpr Nat.one_le_two_pow
  rcases hInv with ⟨hShapeLen, hRowLen, hCenterLen, hShapeBnd, hCenterBnd, hBody⟩
  by_cases hHalt : s.halted = true
  · have hstepEq : ellipsoidStep par s = s := by
      rw [ellipsoidStep_eq]; simp only [hHalt, ↓reduceIte]
    rw [hstepEq]
    simp only [hHalt, ↓reduceIte] at hBody
    refine ⟨hShapeLen, hRowLen, hCenterLen, fun row hr z hz => ?_, fun z hz => ?_, ?_⟩
    · refine (hShapeBnd row hr z hz).trans ?_
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
    · refine (hCenterBnd z hz).trans ?_
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
    · simpa only [hHalt, ↓reduceIte] using hBody
  · have hHaltF : s.halted = false := Bool.eq_false_iff.mpr hHalt
    simp only [hHaltF, Bool.false_eq_true, ↓reduceIte] at hBody
    rcases hBody with ⟨hASymm, hAPos, hALo, hAHi, hPolySub, hVolLe⟩
    set A : Matrix (Fin n) (Fin n) ℝ := shapeToMatrix n P s.shape
    set c : Fin n → ℝ := vecToReal n P s.center
    let pred : LinearInequality → Bool := fun row =>
      decide ((Qpow : ℤ) * (P : ℤ) * row.bound + (P : ℤ) <
        (Qpow : ℤ) * ListMatrix.dotProduct n row.coeffs s.center)
    cases hfind : C.find? pred with
    | none =>
      have hstepEq : ellipsoidStep par s = { s with halted := true, feasible := true } := by
        rw [ellipsoidStep_eq]
        simp only [hHaltF, Bool.false_eq_true, ↓reduceIte]
        change (match C.find? pred with | none => _ | some _ => _) = _
        rw [hfind]
      rw [hstepEq]
      have hMemC : C ∈ LPFeasibility := by
        by_contra hnot
        obtain ⟨i, hi⟩ := no_perturbed_sol_of_not_mem hnot c
        rw [← hSeq, ← hQeq] at hi
        have hfalse : pred C[i.1] = false :=
          Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind C[i.1] (List.getElem_mem i.2))
        have hleZ : (Qpow : ℤ) * ListMatrix.dotProduct n C[i.1].coeffs s.center ≤
            (Qpow : ℤ) * (P : ℤ) * C[i.1].bound + (P : ℤ) := by
          simp only [pred, decide_eq_false_iff_not, not_lt] at hfalse
          exact hfalse
        have hleR : ((Qpow : ℝ) * (P : ℝ)) * (((matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ c) i) ≤
            ((Qpow : ℝ) * (P : ℝ)) * ((rhs C i : ℝ) + (Qpow : ℝ)⁻¹) := by
          have hdot : ((matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ c) i =
              ((ListMatrix.dotProduct n C[i.1].coeffs s.center : ℤ) : ℝ) / (P : ℝ) := by
            rw [dotProduct_list_eq_sum_fin, Int.cast_sum, Finset.sum_div]
            simp only [mulVec, dotProduct, map_apply, matrix, of_apply, vecToReal, Int.cast_mul, c]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hdot]
          have h1 : (Qpow : ℝ) * ((ListMatrix.dotProduct n C[i.1].coeffs s.center : ℤ) : ℝ) ≤
              (Qpow : ℝ) * (P : ℝ) * (rhs C i : ℝ) + (P : ℝ) := by
            exact_mod_cast hleZ
          have hL : (Qpow : ℝ) * (P : ℝ) *
              (((ListMatrix.dotProduct n C[i.1].coeffs s.center : ℤ) : ℝ) / (P : ℝ)) =
              (Qpow : ℝ) * ((ListMatrix.dotProduct n C[i.1].coeffs s.center : ℤ) : ℝ) := by
            field_simp [hPpos.ne']
          have hR : (Qpow : ℝ) * (P : ℝ) * ((rhs C i : ℝ) + (Qpow : ℝ)⁻¹) =
              (Qpow : ℝ) * (P : ℝ) * (rhs C i : ℝ) + (P : ℝ) := by
            field_simp [hQpos.ne']
          rw [hL, hR]; exact h1
        have hlt := mul_lt_mul_of_pos_left hi (mul_pos hQpos hPpos)
        linarith
      refine ⟨hShapeLen, hRowLen, hCenterLen, fun row hr z hz => ?_, fun z hz => ?_, ?_⟩
      · refine (hShapeBnd row hr z hz).trans ?_
        exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
      · refine (hCenterBnd z hz).trans ?_
        exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
      · simp only [↓reduceIte, true_iff]; exact hMemC
    | some row =>
      have hrowMem : row ∈ C := List.mem_of_find?_eq_some hfind
      have hrowPred : pred row = true := List.find?_some hfind
      have hViolZ : (Qpow : ℤ) * (P : ℤ) * row.bound + (P : ℤ) <
          (Qpow : ℤ) * ListMatrix.dotProduct n row.coeffs s.center :=
        of_decide_eq_true hrowPred
      let a : Fin n → ℝ := fun j => (row.coeffs.getD j.1 0 : ℝ)
      have haDotc : (row.bound : ℝ) + (Qpow : ℝ)⁻¹ < a ⬝ᵥ c := by
        have hdot : a ⬝ᵥ c = ((ListMatrix.dotProduct n row.coeffs s.center : ℤ) : ℝ) / (P : ℝ) := by
          rw [dotProduct_list_eq_sum_fin, Int.cast_sum, Finset.sum_div]
          simp only [dotProduct, a, c, vecToReal, Int.cast_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot]
        have h1 : (Qpow : ℝ) * (P : ℝ) * (row.bound : ℝ) + (P : ℝ) <
            (Qpow : ℝ) * ((ListMatrix.dotProduct n row.coeffs s.center : ℤ) : ℝ) := by
          exact_mod_cast hViolZ
        have hQP : 0 < (Qpow : ℝ) * (P : ℝ) := mul_pos hQpos hPpos
        refine lt_of_mul_lt_mul_left ?_ hQP.le
        have hL : (Qpow : ℝ) * (P : ℝ) * ((row.bound : ℝ) + (Qpow : ℝ)⁻¹) =
            (Qpow : ℝ) * (P : ℝ) * (row.bound : ℝ) + (P : ℝ) := by
          field_simp [hQpos.ne']
        have hR : (Qpow : ℝ) * (P : ℝ) *
            (((ListMatrix.dotProduct n row.coeffs s.center : ℤ) : ℝ) / (P : ℝ)) =
            (Qpow : ℝ) * ((ListMatrix.dotProduct n row.coeffs s.center : ℤ) : ℝ) := by
          field_simp [hPpos.ne']
        rw [hL, hR]; exact h1
      let uList : List ℤ := (List.range n).map fun i =>
        ListMatrix.dotProduct n (s.shape.getD i []) row.coeffs
      let sInt : ℤ := ListMatrix.dotProduct n row.coeffs uList
      have huEq : ∀ i : Fin n, (uList.getD i.1 0 : ℝ) = (P : ℝ) * (A *ᵥ a) i := fun i => by
        have hget : uList.getD i.1 0 = ListMatrix.dotProduct n (s.shape.getD i.1 []) row.coeffs :=
          getD_map_range n _ 0 i.2
        rw [hget, dotProduct_list_eq_sum_fin, Int.cast_sum]
        simp only [mulVec, dotProduct, A, shapeToMatrix, of_apply, a, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by field_simp [hPpos.ne']
      have hsIntEq : (sInt : ℝ) = (P : ℝ) * (a ⬝ᵥ (A *ᵥ a)) := by
        dsimp [sInt]
        rw [dotProduct_list_eq_sum_fin, Int.cast_sum]
        simp only [dotProduct, a, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [huEq i]; ring
      by_cases ha0 : a = 0
      · have hs0 : sInt = 0 := by
          have : (sInt : ℝ) = 0 := by rw [hsIntEq, ha0, zero_dotProduct, mul_zero]
          exact_mod_cast this
        have hstepEq : ellipsoidStep par s = { s with halted := true, feasible := false } := by
          rw [ellipsoidStep_eq]
          simp only [hHaltF, Bool.false_eq_true, ↓reduceIte]
          change (match C.find? pred with | none => _ | some _ => _) = _
          rw [hfind]
          change (if sInt ≤ 0 then _ else _) = _
          rw [hs0]; simp only [le_refl, ↓reduceIte]
        rw [hstepEq]
        have hNotMem : C ∉ LPFeasibility := fun hmem => by
          obtain ⟨x, hx⟩ := hmem
          have hrowx := hx row hrowMem
          have hzeroSum : ∑ j ∈ range row.coeffs.length, (row.coeffs.getD j 0 : ℚ) * x j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjLt : j < n := (Finset.mem_range.mp hj).trans_le (coeffs_length_le_lpDim hrowMem)
            have h0 : (row.coeffs.getD j 0 : ℝ) = 0 := congrFun ha0 ⟨j, hjLt⟩
            have h0Z : row.coeffs.getD j 0 = 0 := by exact_mod_cast h0
            simp only [h0Z, Int.cast_zero, zero_mul]
          rw [hzeroSum] at hrowx
          have hbNeg : (row.bound : ℝ) < 0 := by
            rw [ha0, zero_dotProduct] at haDotc
            have : (0 : ℝ) < (Qpow : ℝ)⁻¹ := inv_pos.mpr hQpos
            linarith
          have hbNegQ : (row.bound : ℚ) < 0 := by
            have : row.bound < 0 := by exact_mod_cast hbNeg
            exact_mod_cast this
          linarith
        refine ⟨hShapeLen, hRowLen, hCenterLen, fun r hr z hz => ?_, fun z hz => ?_, ?_⟩
        · refine (hShapeBnd r hr z hz).trans ?_
          exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
        · refine (hCenterBnd z hz).trans ?_
          exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
        · simp only [↓reduceIte, Bool.false_eq_true, false_iff]; exact hNotMem
      · have haNorm : (1 : ℝ) ≤ a ⬝ᵥ a := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp ha0
          have hjZ : row.coeffs.getD j.1 0 ≠ 0 := fun h => hj (by dsimp only [a]; rw [h]; simp)
          have h1Z : (1 : ℤ) ≤ row.coeffs.getD j.1 0 * row.coeffs.getD j.1 0 := by
            have hpos : 0 < row.coeffs.getD j.1 0 * row.coeffs.getD j.1 0 := mul_self_pos.mpr hjZ
            omega
          have h1R : (1 : ℝ) ≤ a j * a j := by dsimp only [a]; exact_mod_cast h1Z
          have hle : a j * a j ≤ ∑ i : Fin n, a i * a i :=
            Finset.single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg (a i))
              (Finset.mem_univ j)
          exact h1R.trans hle
        set lam : ℝ := (4 : ℝ) ^ (-(k : ℤ)) * R2R
        set Lam : ℝ := (4 : ℝ) ^ k * R2R
        have hlamPos : 0 < lam := mul_pos (zpow_pos (by norm_num) _) (by linarith)
        have haAaGe : lam ≤ a ⬝ᵥ (A *ᵥ a) := by
          have h1 := loewnerLe_apply hALo a
          simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
          exact (le_mul_of_one_le_right hlamPos.le haNorm).trans h1
        have hlamGe2N : (((2 ^ (2 * N) : ℕ) : ℝ))⁻¹ ≤ lam := by
          have h1 : (4 : ℝ) ^ (-(N : ℤ)) ≤ (4 : ℝ) ^ (-(k : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 : (((2 ^ (2 * N) : ℕ) : ℝ))⁻¹ = (4 : ℝ) ^ (-(N : ℤ)) := by
            rw [_root_.zpow_neg, zpow_natCast, show (4 : ℝ) ^ N = ((2 ^ (2 * N) : ℕ) : ℝ) by
              rw [pow_mul]; norm_num]
          rw [h2]
          exact h1.trans (le_mul_of_one_le_right (zpow_nonneg (by norm_num) _) hR2ge1)
        have hPge : ((2 ^ (2 * N + 2) : ℕ) : ℝ) ≤ (P : ℝ) := by
          rw [hPeq]
          have hexp : 2 * N + 2 ≤ lpPrec (lpDim C) S := by
            change 2 * lpSteps n S + 2 ≤ lpPrec n S
            rw [lpPrec_eq]; omega
          exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hexp)
        have hsIntGe4 : (4 : ℝ) ≤ (sInt : ℝ) := by
          rw [hsIntEq]
          have h1 : (((2 ^ (2 * N) : ℕ) : ℝ))⁻¹ ≤ a ⬝ᵥ (A *ᵥ a) := hlamGe2N.trans haAaGe
          have h2 : (4 : ℝ) = ((2 ^ (2 * N + 2) : ℕ) : ℝ) * (((2 ^ (2 * N) : ℕ) : ℝ))⁻¹ := by
            have hpow : 2 ^ (2 * N + 2) = 4 * 2 ^ (2 * N) := by rw [pow_add]; ring
            rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [(Nat.cast_pos.mpr (Nat.two_pow_pos (2 * N))).ne']
          rw [h2]
          exact mul_le_mul hPge h1 (inv_nonneg.mpr (Nat.cast_nonneg _)) hPpos.le
        have hsIntPos : 0 < sInt := by
          have : (0 : ℝ) < (sInt : ℝ) := by linarith
          exact_mod_cast this
        have hsIntToNat : (sInt.toNat : ℤ) = sInt := Int.toNat_of_nonneg hsIntPos.le
        let rNat : ℕ := Nat.sqrt (P * sInt.toNat)
        have hPsIntGe4 : 4 ≤ P * sInt.toNat := by
          have hs4 : 4 ≤ sInt.toNat := by
            have : (4 : ℤ) ≤ sInt := by exact_mod_cast hsIntGe4
            omega
          simpa only [one_mul] using Nat.mul_le_mul hP1 hs4
        have hrNatGe2 : 2 ≤ rNat := Nat.le_sqrt.mpr hPsIntGe4
        have hrNatNe0 : rNat ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) hrNatGe2)
        let cDen : ℕ := (n + 1) * rNat
        let newCenter : List ℤ := (List.range n).map fun i =>
          s.center.getD i 0 - intDivNat ((P : ℤ) * uList.getD i 0) cDen
        let newShape : List (List ℤ) :=
          if n = 1 then
            [[intDivNat (9 * (s.shape.getD 0 []).getD 0 0) 32]]
          else
            let nZ : ℤ := (n : ℤ)
            let dilNum : ℤ := 4 * nZ * (nZ + 1) + 1
            let aDen : ℕ := 4 * n * (n + 1) * (n + 1) * (n * n - 1) * sInt.toNat
            (List.range n).map fun i =>
              (List.range n).map fun j =>
                intDivNat
                  (dilNum * nZ * nZ *
                    ((nZ + 1) * sInt * (s.shape.getD i []).getD j 0 -
                      2 * uList.getD i 0 * uList.getD j 0))
                  aDen
        have hstepEq : ellipsoidStep par s =
            { halted := false, feasible := false, shape := newShape, center := newCenter } := by
          rw [ellipsoidStep_eq]
          simp only [hHaltF, Bool.false_eq_true, ↓reduceIte]
          change (match C.find? pred with | none => _ | some _ => _) = _
          rw [hfind]
          change (if sInt ≤ 0 then _ else if rNat = 0 then _ else _) = _
          simp only [not_le.mpr hsIntPos, hrNatNe0, ↓reduceIte]
          rfl
        rw [hstepEq]
        set A' : Matrix (Fin n) (Fin n) ℝ := shapeToMatrix n P newShape
        set c' : Fin n → ℝ := vecToReal n P newCenter
        have hNewShapeLen : newShape.length = n := by
          dsimp [newShape]; split_ifs with h1
          · rw [h1]; rfl
          · simp only [List.length_map, List.length_range]
        have hNewRowLen : ∀ r ∈ newShape, r.length = n := by
          intro r hr
          dsimp [newShape] at hr
          split_ifs at hr with h1
          · simp only [List.mem_singleton] at hr; rw [hr, h1]; rfl
          · rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
            simp only [List.length_map, List.length_range]
        have hNewCenterLen : newCenter.length = n := by
          simp only [newCenter, List.length_map, List.length_range]
        have hA'Symm : A'.IsSymm := by
          ext i j
          simp only [transpose_apply, A', shapeToMatrix, of_apply]
          congr 2
          dsimp [newShape]
          split_ifs with h1
          · have hi0 : i.1 = 0 := by omega
            have hj0 : j.1 = 0 := by omega
            simp only [hi0, hj0]
          · have hget : ∀ r c : Fin n,
                (((List.range n).map fun i =>
                    (List.range n).map fun j =>
                      intDivNat
                        ((4 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ) * (n : ℤ) *
                          (((n : ℤ) + 1) * sInt * (s.shape.getD i []).getD j 0 -
                            2 * uList.getD i 0 * uList.getD j 0))
                        (4 * n * (n + 1) * (n + 1) * (n * n - 1) * sInt.toNat)).getD r.1 []).getD
                  c.1 0 =
                intDivNat
                  ((4 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ) * (n : ℤ) *
                    (((n : ℤ) + 1) * sInt * (s.shape.getD r.1 []).getD c.1 0 -
                      2 * uList.getD r.1 0 * uList.getD c.1 0))
                  (4 * n * (n + 1) * (n + 1) * (n * n - 1) * sInt.toNat) := fun r c => by
              rw [getD_map_range n _ [] r.2, getD_map_range n _ 0 c.2]
            rw [hget j i, hget i j]
            have hSymEntry :
                (s.shape.getD j.1 []).getD i.1 0 = (s.shape.getD i.1 []).getD j.1 0 := by
              have hEqR : A j i = A i j := by
                have := congrFun (congrFun hASymm i) j
                simpa only [transpose_apply] using this
              simp only [A, shapeToMatrix, of_apply] at hEqR
              have hEqR' : ((s.shape.getD j.1 []).getD i.1 0 : ℝ) =
                  ((s.shape.getD i.1 []).getD j.1 0 : ℝ) :=
                (div_left_inj₀ hPpos.ne').mp hEqR
              exact_mod_cast hEqR'
            rw [hSymEntry]
            congr 1; ring
        have hErrA : ∀ i j : Fin n,
            |A' i j - (1 + (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹) * centralCutShape A a i j| ≤
              (P : ℝ)⁻¹ := by
          intro i j
          simp only [A', shapeToMatrix, of_apply]
          dsimp [newShape]
          split_ifs with h1
          · have hi0 : i.1 = 0 := by omega
            have hj0 : j.1 = 0 := by omega
            have hcard1 : Fintype.card (Fin n) = 1 := by simp [h1]
            rw [centralCutShape_of_card_eq_one hAPos ha0 hcard1]
            simp only [hi0, hj0, Matrix.smul_apply, smul_eq_mul, List.getD_cons_zero, h1,
              Nat.cast_one]
            have hAij : A i j = ((s.shape.getD 0 []).getD 0 0 : ℝ) / (P : ℝ) := by
              simp only [A, shapeToMatrix, of_apply, hi0, hj0]
            rw [hAij]
            have herr := intDivNat_err (9 * (s.shape.getD 0 []).getD 0 0) (by norm_num : 0 < 32)
            have hrew : (intDivNat (9 * (s.shape.getD 0 []).getD 0 0) 32 : ℝ) / (P : ℝ) -
                (1 + (4 * (1 : ℝ) * ((1 : ℝ) + 1))⁻¹) *
                  ((1 / 4 : ℝ) * (((s.shape.getD 0 []).getD 0 0 : ℝ) / (P : ℝ))) =
                ((intDivNat (9 * (s.shape.getD 0 []).getD 0 0) 32 : ℝ) -
                  ((9 * (s.shape.getD 0 []).getD 0 0 : ℤ) : ℝ) / (32 : ℕ)) / (P : ℝ) := by
              push_cast; field_simp [hPpos.ne']; ring
            rw [hrew, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos, inv_mul_cancel₀ hPpos.ne']
            exact herr
          · have hn2 : 2 ≤ n := by omega
            have hcard2 : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
            rw [centralCutShape_of_two_le_card A a hcard2, Fintype.card_fin]
            rw [getD_map_range n _ [] i.2, getD_map_range n _ 0 j.2]
            let nZ : ℤ := (n : ℤ)
            let dilNum : ℤ := 4 * nZ * (nZ + 1) + 1
            let aDen : ℕ := 4 * n * (n + 1) * (n + 1) * (n * n - 1) * sInt.toNat
            let numZ : ℤ := dilNum * nZ * nZ *
              ((nZ + 1) * sInt * (s.shape.getD i.1 []).getD j.1 0 -
                2 * uList.getD i.1 0 * uList.getD j.1 0)
            have haDenPos : 0 < aDen := by
              have hnn : 0 < n * n - 1 := by
                have h4 : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2
                omega
              have hsN : 0 < sInt.toNat := by omega
              dsimp [aDen]; positivity
            have herr := intDivNat_err numZ haDenPos
            have haAaPos : 0 < a ⬝ᵥ (A *ᵥ a) := by
              simpa only [star_trivial] using hAPos.dotProduct_mulVec_pos ha0
            have hbb : vecMulVec (centralCutDir A a) (centralCutDir A a) i j =
                (uList.getD i.1 0 : ℝ) * (uList.getD j.1 0 : ℝ) / ((P : ℝ) * (sInt : ℝ)) := by
              simp only [vecMulVec_apply, centralCutDir, Pi.smul_apply, smul_eq_mul]
              have hui := huEq i
              have huj := huEq j
              have h1 : (A *ᵥ a) i = (uList.getD i.1 0 : ℝ) / (P : ℝ) := by
                rw [hui, mul_div_cancel_left₀ _ hPpos.ne']
              have h2 : (A *ᵥ a) j = (uList.getD j.1 0 : ℝ) / (P : ℝ) := by
                rw [huj, mul_div_cancel_left₀ _ hPpos.ne']
              rw [h1, h2, hsIntEq]
              have hsqrt : Real.sqrt (a ⬝ᵥ (A *ᵥ a)) * Real.sqrt (a ⬝ᵥ (A *ᵥ a)) =
                  a ⬝ᵥ (A *ᵥ a) := Real.mul_self_sqrt haAaPos.le
              have hsq : (Real.sqrt (a ⬝ᵥ (A *ᵥ a)))⁻¹ * ((uList.getD i.1 0 : ℝ) / (P : ℝ)) *
                  ((Real.sqrt (a ⬝ᵥ (A *ᵥ a)))⁻¹ * ((uList.getD j.1 0 : ℝ) / (P : ℝ))) =
                  ((uList.getD i.1 0 : ℝ) * (uList.getD j.1 0 : ℝ)) /
                    ((Real.sqrt (a ⬝ᵥ (A *ᵥ a)) * Real.sqrt (a ⬝ᵥ (A *ᵥ a))) *
                      ((P : ℝ) * (P : ℝ))) := by
                field_simp [hPpos.ne', (Real.sqrt_pos.mpr haAaPos).ne']
              rw [hsq, hsqrt]; ring
            have hAij : A i j = ((s.shape.getD i.1 []).getD j.1 0 : ℝ) / (P : ℝ) := rfl
            have haDenR : (aDen : ℝ) = 4 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 1) *
                ((n : ℝ) ^ 2 - 1) * (sInt : ℝ) := by
              dsimp [aDen]
              have hsub : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
                have h1nn : 1 ≤ n * n := le_trans (by decide : 1 ≤ 4) (Nat.mul_le_mul hn2 hn2)
                rw [Nat.cast_sub h1nn]; push_cast; ring
              have hsR : (sInt.toNat : ℝ) = (sInt : ℝ) := by exact_mod_cast hsIntToNat
              push_cast [hsub, hsR]; ring
            have hnnNe : (n : ℝ) ^ 2 - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              nlinarith only [this]
            have hnumR : (numZ : ℝ) / (aDen : ℝ) =
                (P : ℝ) * ((1 + (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹) *
                  (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
                    (A i j - (2 / ((n : ℝ) + 1)) *
                      vecMulVec (centralCutDir A a) (centralCutDir A a) i j))) := by
              rw [hAij, hbb, haDenR]
              dsimp [numZ, dilNum, nZ]
              push_cast
              have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
              have hn10 : (n : ℝ) + 1 ≠ 0 := by positivity
              have hs0 : (sInt : ℝ) ≠ 0 := by linarith
              field_simp [hPpos.ne', hn0, hn10, hnnNe, hs0]
            have hrew : (intDivNat numZ aDen : ℝ) / (P : ℝ) -
                (1 + (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹) *
                  (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
                    (A - (2 / ((n : ℝ) + 1)) •
                      vecMulVec (centralCutDir A a) (centralCutDir A a))) i j =
                ((intDivNat numZ aDen : ℝ) - (numZ : ℝ) / (aDen : ℝ)) / (P : ℝ) := by
              simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
              rw [hnumR, sub_div, mul_div_cancel_left₀ _ hPpos.ne']
            rw [hrew, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos, inv_mul_cancel₀ hPpos.ne']
            exact herr
        set εc : ℝ := (4 : ℝ) ^ (k + 1) / (P : ℝ)
        have hErrc : ∀ i : Fin n, |c' i - centralCutCenter A c a i| ≤ εc := by
          intro i
          simp only [c', vecToReal, newCenter, centralCutCenter, Pi.sub_apply, Pi.smul_apply,
            centralCutDir, smul_eq_mul, Fintype.card_fin]
          rw [getD_map_range n _ 0 i.2]
          have hcDenPos : 0 < cDen := Nat.mul_pos (Nat.succ_pos n) (by omega)
          have herrDiv := intDivNat_err ((P : ℤ) * uList.getD i.1 0) hcDenPos
          have hPSpos : (0 : ℝ) < (P : ℝ) * (sInt : ℝ) :=
            mul_pos hPpos (by exact_mod_cast hsIntPos)
          have haAaPos : 0 < a ⬝ᵥ (A *ᵥ a) := by
            simpa only [star_trivial] using hAPos.dotProduct_mulVec_pos ha0
          have hsqrtEq : Real.sqrt ((P : ℝ) * (sInt : ℝ)) =
              (P : ℝ) * Real.sqrt (a ⬝ᵥ (A *ᵥ a)) := by
            rw [hsIntEq, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _),
              Real.sqrt_mul_self hPpos.le]
          have hPsNat : ((P * sInt.toNat : ℕ) : ℝ) = (P : ℝ) * (sInt : ℝ) := by
            rw [Nat.cast_mul, show (sInt.toNat : ℝ) = (sInt : ℝ) by exact_mod_cast hsIntToNat]
          have hrLeSqrt : (rNat : ℝ) ≤ Real.sqrt ((P : ℝ) * (sInt : ℝ)) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) hPSpos.le, ← hPsNat, sq]
            exact_mod_cast Nat.sqrt_le (P * sInt.toNat)
          have hsqrtLtSucc : Real.sqrt ((P : ℝ) * (sInt : ℝ)) < (rNat : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity), ← hPsNat, sq]
            exact_mod_cast Nat.lt_succ_sqrt (P * sInt.toNat)
          have hrHalf : Real.sqrt ((P : ℝ) * (sInt : ℝ)) ≤ 2 * (rNat : ℝ) := by
            have hr2 : (2 : ℝ) ≤ (rNat : ℝ) := by exact_mod_cast hrNatGe2
            linarith
          have hExTerm : ((n : ℝ) + 1)⁻¹ * ((Real.sqrt (a ⬝ᵥ (A *ᵥ a)))⁻¹ * (A *ᵥ a) i) =
              ((P : ℝ) * (uList.getD i.1 0 : ℝ)) /
                ((P : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((P : ℝ) * (sInt : ℝ)))) := by
            rw [huEq i, hsqrtEq]
            field_simp [hPpos.ne', (Real.sqrt_pos.mpr haAaPos).ne']
          have hrPosR : (0 : ℝ) < (rNat : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrew :
              ((s.center.getD i.1 0 - intDivNat ((P : ℤ) * uList.getD i.1 0) cDen : ℤ) : ℝ) /
                (P : ℝ) -
                (c i - ((n : ℝ) + 1)⁻¹ * ((Real.sqrt (a ⬝ᵥ (A *ᵥ a)))⁻¹ * (A *ᵥ a) i)) =
              -(((intDivNat ((P : ℤ) * uList.getD i.1 0) cDen : ℝ) -
                  (((P : ℤ) * uList.getD i.1 0 : ℤ) : ℝ) / (cDen : ℝ)) / (P : ℝ)) -
                (((uList.getD i.1 0 : ℝ) / (((n : ℝ) + 1) * (rNat : ℝ))) -
                  ((uList.getD i.1 0 : ℝ) /
                    (((n : ℝ) + 1) * Real.sqrt ((P : ℝ) * (sInt : ℝ))))) := by
            rw [hExTerm]
            simp only [c, vecToReal, cDen, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
              Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [hPpos.ne', hrPosR.ne', (Real.sqrt_pos.mpr hPSpos).ne']
            ring
          rw [hrew]
          have hterm1 : |((intDivNat ((P : ℤ) * uList.getD i.1 0) cDen : ℝ) -
              (((P : ℤ) * uList.getD i.1 0 : ℤ) : ℝ) / (cDen : ℝ)) / (P : ℝ)| ≤ (P : ℝ)⁻¹ := by
            rw [abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos, inv_mul_cancel₀ hPpos.ne']
            exact herrDiv
          have hLamNn : 0 ≤ Lam := mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)
          have huBound : |(uList.getD i.1 0 : ℝ)| ≤
              Real.sqrt Lam * Real.sqrt ((P : ℝ) * (sInt : ℝ)) := by
            rw [huEq i, hsqrtEq, abs_mul, abs_of_pos hPpos,
              show Real.sqrt Lam * ((P : ℝ) * Real.sqrt (a ⬝ᵥ (A *ᵥ a))) =
                (P : ℝ) * (Real.sqrt Lam * Real.sqrt (a ⬝ᵥ (A *ᵥ a))) by ring]
            refine mul_le_mul_of_nonneg_left ?_ hPpos.le
            have hsq := mulVec_entry_sq_le hAPos hAHi a i
            have hsq2 : (|(A *ᵥ a) i|) ^ 2 ≤ (Real.sqrt Lam * Real.sqrt (a ⬝ᵥ (A *ᵥ a))) ^ 2 := by
              rw [sq_abs, mul_pow, Real.sq_sqrt hLamNn, Real.sq_sqrt haAaPos.le]
              exact hsq
            exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have hterm2 : |((uList.getD i.1 0 : ℝ) / (((n : ℝ) + 1) * (rNat : ℝ))) -
              ((uList.getD i.1 0 : ℝ) /
                (((n : ℝ) + 1) * Real.sqrt ((P : ℝ) * (sInt : ℝ))))| ≤
              2 * (4 : ℝ) ^ k / (P : ℝ) := by
            have hdiff : ((uList.getD i.1 0 : ℝ) / (((n : ℝ) + 1) * (rNat : ℝ))) -
                ((uList.getD i.1 0 : ℝ) /
                  (((n : ℝ) + 1) * Real.sqrt ((P : ℝ) * (sInt : ℝ)))) =
                (uList.getD i.1 0 : ℝ) * (Real.sqrt ((P : ℝ) * (sInt : ℝ)) - (rNat : ℝ)) /
                  (((n : ℝ) + 1) * (rNat : ℝ) * Real.sqrt ((P : ℝ) * (sInt : ℝ))) := by
              field_simp [hrPosR.ne', (Real.sqrt_pos.mpr hPSpos).ne']
            have hDenPos : 0 < ((n : ℝ) + 1) * (rNat : ℝ) * Real.sqrt ((P : ℝ) * (sInt : ℝ)) :=
              mul_pos (mul_pos (by positivity) hrPosR) (Real.sqrt_pos.mpr hPSpos)
            rw [hdiff, abs_div, abs_mul, abs_of_pos hDenPos,
              abs_of_nonneg (sub_nonneg.mpr hrLeSqrt)]
            have h1 : |(uList.getD i.1 0 : ℝ)| * (Real.sqrt ((P : ℝ) * (sInt : ℝ)) - (rNat : ℝ)) ≤
                Real.sqrt Lam * Real.sqrt ((P : ℝ) * (sInt : ℝ)) := by
              have hsub1 : Real.sqrt ((P : ℝ) * (sInt : ℝ)) - (rNat : ℝ) ≤ 1 := by linarith
              calc |(uList.getD i.1 0 : ℝ)| * (Real.sqrt ((P : ℝ) * (sInt : ℝ)) - (rNat : ℝ))
                  ≤ |(uList.getD i.1 0 : ℝ)| * 1 :=
                    mul_le_mul_of_nonneg_left hsub1 (abs_nonneg _)
                _ = |(uList.getD i.1 0 : ℝ)| := mul_one _
                _ ≤ Real.sqrt Lam * Real.sqrt ((P : ℝ) * (sInt : ℝ)) := huBound
            have h2 : Real.sqrt Lam / (rNat : ℝ) ≤ 2 * (4 : ℝ) ^ k / (P : ℝ) := by
              have hsqrtLam : Real.sqrt Lam = (2 : ℝ) ^ k * Real.sqrt R2R := by
                dsimp [Lam]
                rw [Real.sqrt_mul (pow_nonneg (by norm_num) _),
                  show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
                    rw [← pow_mul, mul_comm, pow_mul]; norm_num,
                  Real.sqrt_sq (pow_nonneg (by norm_num) _)]
              have hsqrtlam : Real.sqrt lam = ((2 : ℝ) ^ k)⁻¹ * Real.sqrt R2R := by
                dsimp [lam]
                rw [Real.sqrt_mul (zpow_nonneg (by norm_num) _), _root_.zpow_neg, zpow_natCast,
                  Real.sqrt_inv,
                  show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
                    rw [← pow_mul, mul_comm, pow_mul]; norm_num,
                  Real.sqrt_sq (pow_nonneg (by norm_num) _)]
              have hrLow : (P : ℝ) * Real.sqrt lam ≤ 2 * (rNat : ℝ) := by
                calc (P : ℝ) * Real.sqrt lam
                    ≤ (P : ℝ) * Real.sqrt (a ⬝ᵥ (A *ᵥ a)) :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt haAaGe) hPpos.le
                  _ = Real.sqrt ((P : ℝ) * (sInt : ℝ)) := hsqrtEq.symm
                  _ ≤ 2 * (rNat : ℝ) := hrHalf
              rw [div_le_div_iff₀ hrPosR hPpos]
              have hprod : Real.sqrt Lam * (P : ℝ) =
                  (2 * (4 : ℝ) ^ k) * ((P : ℝ) * Real.sqrt lam / 2) := by
                rw [hsqrtLam, hsqrtlam]
                have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
                  rw [← mul_pow]; norm_num
                rw [h4k]
                field_simp
              have h4nn : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ k := by positivity
              nlinarith only [hprod, hrLow, h4nn]
            calc |(uList.getD i.1 0 : ℝ)| * (Real.sqrt ((P : ℝ) * (sInt : ℝ)) - (rNat : ℝ)) /
                    (((n : ℝ) + 1) * (rNat : ℝ) * Real.sqrt ((P : ℝ) * (sInt : ℝ)))
                ≤ (Real.sqrt Lam * Real.sqrt ((P : ℝ) * (sInt : ℝ))) /
                    (((n : ℝ) + 1) * (rNat : ℝ) * Real.sqrt ((P : ℝ) * (sInt : ℝ))) :=
                  div_le_div_of_nonneg_right h1 (by positivity)
              _ = Real.sqrt Lam / (((n : ℝ) + 1) * (rNat : ℝ)) := by
                  field_simp [(Real.sqrt_pos.mpr hPSpos).ne']
              _ ≤ Real.sqrt Lam / (rNat : ℝ) := by
                  refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrPosR ?_
                  nlinarith only [hrPosR, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
              _ ≤ 2 * (4 : ℝ) ^ k / (P : ℝ) := h2
          have htri : |-(((intDivNat ((P : ℤ) * uList.getD i.1 0) cDen : ℝ) -
                  (((P : ℤ) * uList.getD i.1 0 : ℤ) : ℝ) / (cDen : ℝ)) / (P : ℝ)) -
                (((uList.getD i.1 0 : ℝ) / (((n : ℝ) + 1) * (rNat : ℝ))) -
                  ((uList.getD i.1 0 : ℝ) /
                    (((n : ℝ) + 1) * Real.sqrt ((P : ℝ) * (sInt : ℝ)))))| ≤
              (P : ℝ)⁻¹ + 2 * (4 : ℝ) ^ k / (P : ℝ) := by
            have := abs_sub
              (-(((intDivNat ((P : ℤ) * uList.getD i.1 0) cDen : ℝ) -
                  (((P : ℤ) * uList.getD i.1 0 : ℤ) : ℝ) / (cDen : ℝ)) / (P : ℝ)))
              (((uList.getD i.1 0 : ℝ) / (((n : ℝ) + 1) * (rNat : ℝ))) -
                ((uList.getD i.1 0 : ℝ) /
                  (((n : ℝ) + 1) * Real.sqrt ((P : ℝ) * (sInt : ℝ)))))
            rw [abs_neg] at this
            linarith
          have h4pow : (P : ℝ)⁻¹ + 2 * (4 : ℝ) ^ k / (P : ℝ) ≤ εc := by
            dsimp [εc]
            rw [inv_eq_one_div, ← add_div]
            refine div_le_div_of_nonneg_right ?_ hPpos.le
            have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            rw [pow_succ]
            linarith
          exact htri.trans h4pow
        have hn2S : n ≤ 2 ^ S := hnS.trans Nat.lt_two_pow_self.le
        have hn12S : n + 1 ≤ 2 ^ (S + 1) := by
          have h1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have hThrA : (n : ℝ) * (P : ℝ)⁻¹ ≤
            ((4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ * lam) / 16 := by
          have hnat : 64 * n * n * (n + 1) * 2 ^ (2 * N) ≤ P := by
            have h1 : 64 * n * n * (n + 1) ≤ 2 ^ (3 * S + 7) := by
              have hmul := Nat.mul_le_mul (Nat.mul_le_mul hn2S hn2S) hn12S
              have hpow : 2 ^ 6 * (2 ^ S * 2 ^ S * 2 ^ (S + 1)) = 2 ^ (3 * S + 7) := by
                rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
              calc 64 * n * n * (n + 1) = 2 ^ 6 * (n * n * (n + 1)) := by ring
                _ ≤ 2 ^ 6 * (2 ^ S * 2 ^ S * 2 ^ (S + 1)) := Nat.mul_le_mul_left _ hmul
                _ = 2 ^ (3 * S + 7) := hpow
            have h2 : 2 ^ (3 * S + 7) * 2 ^ (2 * N) ≤ P := by
              rw [← pow_add, hPeq]
              have hexp : 3 * S + 7 + 2 * N ≤ lpPrec (lpDim C) S := by
                change 3 * S + 7 + 2 * lpSteps n S ≤ lpPrec n S
                rw [lpPrec_eq]; omega
              exact Nat.pow_le_pow_right (by norm_num) hexp
            exact (Nat.mul_le_mul_right _ h1).trans h2
          have hreal : 64 * (n : ℝ) * (n : ℝ) * ((n : ℝ) + 1) * ((2 ^ (2 * N) : ℕ) : ℝ) ≤
              (P : ℝ) := by exact_mod_cast hnat
          have hinv : (n : ℝ) * (P : ℝ)⁻¹ ≤
              ((4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ * (((2 ^ (2 * N) : ℕ) : ℝ))⁻¹) / 16 := by
            have hpos1 : (0 : ℝ) < 4 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
            have hpos2 : (0 : ℝ) < ((2 ^ (2 * N) : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.two_pow_pos _)
            rw [← div_eq_mul_inv, div_le_iff₀ hPpos, div_mul_eq_mul_div,
              le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
            have hrew : ((4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ *
                  (((2 ^ (2 * N) : ℕ) : ℝ))⁻¹) * (P : ℝ) =
                (P : ℝ) / (4 * (n : ℝ) * ((n : ℝ) + 1) * ((2 ^ (2 * N) : ℕ) : ℝ)) := by
              field_simp [hpos1.ne', hpos2.ne']
            rw [hrew, le_div_iff₀ (mul_pos hpos1 hpos2)]
            linarith
          exact hinv.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlamGe2N (by positivity)) (by norm_num))
        have hThrc : (1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1))) * (4 * (n : ℝ) / lam) * εc ^ 2 ≤
            (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ / 4 := by
          have h12 : 1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ 16 * (n : ℝ) * ((n : ℝ) + 1) := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith only [this]
          have hεcLe : εc ≤ ((2 ^ (2 * N + 2) : ℕ) : ℝ) / (P : ℝ) := by
            dsimp [εc]
            refine div_le_div_of_nonneg_right ?_ hPpos.le
            have : 4 ^ (k + 1) ≤ 2 ^ (2 * N + 2) := by
              have h4 : 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
                rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
              rw [h4]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          have hnat : 1024 * n ^ 3 * (n + 1) ^ 2 * 2 ^ (6 * N + 4) ≤ P ^ 2 := by
            have h1 : 1024 * n ^ 3 * (n + 1) ^ 2 ≤ 2 ^ (5 * S + 12) := by
              have h3 : n ^ 3 ≤ (2 ^ S) ^ 3 := Nat.pow_le_pow_left hn2S 3
              have h2 : (n + 1) ^ 2 ≤ (2 ^ (S + 1)) ^ 2 := Nat.pow_le_pow_left hn12S 2
              have hpow : 2 ^ 10 * ((2 ^ S) ^ 3 * (2 ^ (S + 1)) ^ 2) = 2 ^ (5 * S + 12) := by
                rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
              calc 1024 * n ^ 3 * (n + 1) ^ 2 = 2 ^ 10 * (n ^ 3 * (n + 1) ^ 2) := by ring
                _ ≤ 2 ^ 10 * ((2 ^ S) ^ 3 * (2 ^ (S + 1)) ^ 2) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h2)
                _ = 2 ^ (5 * S + 12) := hpow
            have h2 : 2 ^ (5 * S + 12) * 2 ^ (6 * N + 4) ≤ P ^ 2 := by
              rw [← pow_add, hPeq, ← pow_mul]
              have hexp : 5 * S + 12 + (6 * N + 4) ≤ lpPrec (lpDim C) S * 2 := by
                change 5 * S + 12 + (6 * lpSteps n S + 4) ≤ lpPrec n S * 2
                rw [lpPrec_eq]; omega
              exact Nat.pow_le_pow_right (by norm_num) hexp
            exact (Nat.mul_le_mul_right _ h1).trans h2
          have hreal : 1024 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * ((2 ^ (6 * N + 4) : ℕ) : ℝ) ≤
              (P : ℝ) ^ 2 := by exact_mod_cast hnat
          have hlamInv : (1 : ℝ) / lam ≤ ((2 ^ (2 * N) : ℕ) : ℝ) := by
            rw [div_le_iff₀ hlamPos]
            have h2Npos : (0 : ℝ) < ((2 ^ (2 * N) : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.two_pow_pos _)
            have := mul_le_mul_of_nonneg_left hlamGe2N h2Npos.le
            rwa [mul_inv_cancel₀ h2Npos.ne'] at this
          have hstep1 : (1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1))) * (4 * (n : ℝ) / lam) * εc ^ 2 ≤
              (16 * (n : ℝ) * ((n : ℝ) + 1)) * (4 * (n : ℝ) * ((2 ^ (2 * N) : ℕ) : ℝ)) *
                (((2 ^ (2 * N + 2) : ℕ) : ℝ) / (P : ℝ)) ^ 2 := by
            have hmid : 4 * (n : ℝ) / lam ≤ 4 * (n : ℝ) * ((2 ^ (2 * N) : ℕ) : ℝ) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left hlamInv (by positivity)
            have hsq : εc ^ 2 ≤ (((2 ^ (2 * N + 2) : ℕ) : ℝ) / (P : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (pow_nonneg (by norm_num) _) hPpos.le) hεcLe 2
            exact mul_le_mul
              (mul_le_mul h12 hmid (div_nonneg (by positivity) hlamPos.le) (by positivity)) hsq
              (sq_nonneg _) (by positivity)
          refine hstep1.trans ?_
          have hpowEq : ((2 ^ (2 * N) : ℕ) : ℝ) * ((2 ^ (2 * N + 2) : ℕ) : ℝ) ^ 2 =
              ((2 ^ (6 * N + 4) : ℕ) : ℝ) := by
            have : 2 ^ (2 * N) * (2 ^ (2 * N + 2)) ^ 2 = 2 ^ (6 * N + 4) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            exact_mod_cast this
          have hposD : 0 < 4 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
          rw [div_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
            inv_eq_one_div, le_div_iff₀ hposD]
          have hrew : 16 * (n : ℝ) * ((n : ℝ) + 1) * (4 * (n : ℝ) * ((2 ^ (2 * N) : ℕ) : ℝ)) *
                (((2 ^ (2 * N + 2) : ℕ) : ℝ) ^ 2 / (P : ℝ) ^ 2) * 4 *
                (4 * (n : ℝ) * ((n : ℝ) + 1)) =
              (1024 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * ((2 ^ (6 * N + 4) : ℕ) : ℝ)) /
                (P : ℝ) ^ 2 := by
            rw [← hpowEq]; field_simp [hPpos.ne']; ring
          rw [hrew, div_le_one (sq_pos_of_pos hPpos)]
          exact hreal
        obtain ⟨hA'Pos, hA'Lo, hA'Hi, hCont, hVolStep⟩ :=
          rounded_step_geometry hn hlamPos hAPos hALo hAHi ha0 hA'Symm
            (inv_nonneg.mpr hPpos.le) (div_nonneg (pow_nonneg (by norm_num) _) hPpos.le)
            hErrA hErrc hThrA hThrc
        have hlamNext : lam / 4 = (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * R2R := by
          dsimp [lam]
          rw [neg_add, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), _root_.zpow_neg_one]
          ring
        have hLamNext : 4 * Lam = (4 : ℝ) ^ (k + 1) * R2R := by
          dsimp [Lam]; rw [pow_succ]; ring
        rw [hlamNext] at hA'Lo
        rw [hLamNext] at hA'Hi
        have hPolyNext : perturbedPolytope C ⊆ ellipsoid A' c' := by
          intro x hx
          refine hCont ⟨hPolySub hx, ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrowMem
          have hxRow := hx.1 ⟨i, hi⟩
          rw [← hSeq] at hxRow
          have hax : ((matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i, hi⟩ = a ⬝ᵥ x := by
            simp only [mulVec, dotProduct, map_apply, matrix, of_apply, a]
          rw [hax] at hxRow
          rw [← hQeq] at hxRow
          exact hxRow.trans haDotc.le
        have hVolNext : volume (ellipsoid A' c') ≤
            ENNReal.ofReal (Real.exp (-((k + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
              volume (ellipsoid (R2R • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
          refine hVolStep.le.trans ?_
          refine (mul_le_mul_right hVolLe _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          push_cast; ring
        have hNewShapeBnd : ∀ r ∈ newShape, ∀ z ∈ r,
            |z| ≤ ((P * 4 ^ (k + 1) * R2 : ℕ) : ℤ) := by
          intro r hr z hz
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
          have hiN : i < n := by rwa [hNewShapeLen] at hi
          have hjN : j < n := by rwa [hNewRowLen _ (List.getElem_mem hi)] at hj
          have hA'ent := entry_le_of_loewner_smul hA'Pos
            (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)) hA'Hi ⟨i, hiN⟩ ⟨j, hjN⟩
          have hentEq : A' ⟨i, hiN⟩ ⟨j, hjN⟩ = (newShape[i][j] : ℝ) / (P : ℝ) := by
            simp only [A', shapeToMatrix, of_apply]
            rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
          rw [hentEq, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos] at hA'ent
          have hGoalR : |(newShape[i][j] : ℝ)| ≤
              ((P * 4 ^ (k + 1) * R2 : ℕ) : ℝ) := by
            have hEq : (4 : ℝ) ^ (k + 1) * R2R * (P : ℝ) =
                ((P * 4 ^ (k + 1) * R2 : ℕ) : ℝ) := by
              dsimp [R2R]; push_cast; ring
            linarith
          exact_mod_cast hGoalR
        have hNewCenterBnd : ∀ z ∈ newCenter,
            |z| ≤ ((P * 2 ^ (k + 1) * (2 ^ lpRExp S + 1) : ℕ) : ℤ) := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
          have hiN : i < n := by rwa [hNewCenterLen] at hi
          have hciOld : |c ⟨i, hiN⟩| ≤ (2 : ℝ) ^ k * (((2 ^ lpRExp S : ℕ) : ℝ) + 1) := by
            have hmem : s.center[i]'(by omega) ∈ s.center := List.getElem_mem (by omega)
            have h1 := hCenterBnd _ hmem
            have h1R : |(s.center[i]'(by omega) : ℝ)| ≤
                ((P * 2 ^ k * (2 ^ lpRExp S + 1) : ℕ) : ℝ) := by exact_mod_cast h1
            have hcEq : c ⟨i, hiN⟩ = (s.center[i]'(by omega) : ℝ) / (P : ℝ) := by
              simp only [c, vecToReal]
              rw [List.getD_eq_getElem _ _ (by omega)]
            rw [hcEq, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
            have hEq : (2 : ℝ) ^ k * (((2 ^ lpRExp S : ℕ) : ℝ) + 1) * (P : ℝ) =
                ((P * 2 ^ k * (2 ^ lpRExp S + 1) : ℕ) : ℝ) := by
              push_cast; ring
            linarith
          have hStepDir : |centralCutCenter A c a ⟨i, hiN⟩ - c ⟨i, hiN⟩| ≤
              (2 : ℝ) ^ k * ((2 ^ lpRExp S : ℕ) : ℝ) := by
            simp only [centralCutCenter, Pi.sub_apply, Pi.smul_apply, centralCutDir, smul_eq_mul,
              Fintype.card_fin, sub_sub_cancel_left, abs_neg, abs_mul, abs_inv]
            have haAaPos : 0 < a ⬝ᵥ (A *ᵥ a) := by
              simpa only [star_trivial] using hAPos.dotProduct_mulVec_pos ha0
            have hsq := mulVec_entry_sq_le hAPos hAHi a ⟨i, hiN⟩
            have hLamNn : 0 ≤ Lam := mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)
            have h1 : |(A *ᵥ a) ⟨i, hiN⟩| ≤ Real.sqrt Lam * Real.sqrt (a ⬝ᵥ (A *ᵥ a)) := by
              have hsq2 : (|(A *ᵥ a) ⟨i, hiN⟩|) ^ 2 ≤
                  (Real.sqrt Lam * Real.sqrt (a ⬝ᵥ (A *ᵥ a))) ^ 2 := by
                rw [sq_abs, mul_pow, Real.sq_sqrt hLamNn, Real.sq_sqrt haAaPos.le]
                exact hsq
              exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            have h2 : |Real.sqrt (a ⬝ᵥ (A *ᵥ a))|⁻¹ * |(A *ᵥ a) ⟨i, hiN⟩| ≤ Real.sqrt Lam := by
              rw [abs_of_pos (Real.sqrt_pos.mpr haAaPos),
                inv_mul_le_iff₀ (Real.sqrt_pos.mpr haAaPos)]
              linarith
            have h3 : |((n : ℝ) + 1)|⁻¹ ≤ 1 := by
              rw [abs_of_pos (by positivity)]
              have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              exact inv_le_one_of_one_le₀ (by linarith)
            have hsqrtLam : Real.sqrt Lam = (2 : ℝ) ^ k * ((2 ^ lpRExp S : ℕ) : ℝ) := by
              dsimp [Lam, R2R]
              have hR2sq : (R2 : ℝ) = (((2 ^ lpRExp S : ℕ) : ℝ)) ^ 2 := by
                have : R2 = (2 ^ lpRExp S) ^ 2 := by rw [hR2eq, mul_comm, pow_mul]
                rw [this, Nat.cast_pow]
              rw [Real.sqrt_mul (pow_nonneg (by norm_num) _),
                show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num,
                Real.sqrt_sq (pow_nonneg (by norm_num) _), hR2sq,
                Real.sqrt_sq (Nat.cast_nonneg _)]
            calc |((n : ℝ) + 1)|⁻¹ * (|Real.sqrt (a ⬝ᵥ (A *ᵥ a))|⁻¹ * |(A *ᵥ a) ⟨i, hiN⟩|)
                ≤ 1 * Real.sqrt Lam := mul_le_mul h3 h2 (by positivity) zero_le_one
              _ = (2 : ℝ) ^ k * ((2 ^ lpRExp S : ℕ) : ℝ) := by rw [one_mul, hsqrtLam]
          have hεcLe1 : εc ≤ 1 := by
            dsimp [εc]
            rw [div_le_one hPpos]
            have : 4 ^ (k + 1) ≤ P := by
              have h4 : 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
                rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
              rw [h4, hPeq]
              have hexp : 2 * k + 2 ≤ lpPrec (lpDim C) S := by
                change 2 * k + 2 ≤ lpPrec n S
                rw [lpPrec_eq]; omega
              exact Nat.pow_le_pow_right (by norm_num) hexp
            exact_mod_cast this
          have hc'Abs : |c' ⟨i, hiN⟩| ≤ (2 : ℝ) ^ (k + 1) * (((2 ^ lpRExp S : ℕ) : ℝ) + 1) := by
            have htri1 : |c' ⟨i, hiN⟩| ≤ |c' ⟨i, hiN⟩ - centralCutCenter A c a ⟨i, hiN⟩| +
                |centralCutCenter A c a ⟨i, hiN⟩ - c ⟨i, hiN⟩| + |c ⟨i, hiN⟩| := by
              have h1 := abs_add_le (c' ⟨i, hiN⟩ - centralCutCenter A c a ⟨i, hiN⟩)
                (centralCutCenter A c a ⟨i, hiN⟩)
              have h2 := abs_add_le (centralCutCenter A c a ⟨i, hiN⟩ - c ⟨i, hiN⟩) (c ⟨i, hiN⟩)
              simp only [sub_add_cancel] at h1 h2
              linarith
            have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
            have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have := hErrc ⟨i, hiN⟩
            rw [hpow2]
            linarith
          have hc'Eq : c' ⟨i, hiN⟩ = (newCenter[i] : ℝ) / (P : ℝ) := by
            simp only [c', vecToReal]
            rw [List.getD_eq_getElem _ _ hi]
          rw [hc'Eq, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos] at hc'Abs
          have hGoalR : |(newCenter[i] : ℝ)| ≤
              ((P * 2 ^ (k + 1) * (2 ^ lpRExp S + 1) : ℕ) : ℝ) := by
            have hEq : (2 : ℝ) ^ (k + 1) * (((2 ^ lpRExp S : ℕ) : ℝ) + 1) * (P : ℝ) =
                ((P * 2 ^ (k + 1) * (2 ^ lpRExp S + 1) : ℕ) : ℝ) := by
              push_cast; ring
            linarith
          exact_mod_cast hGoalR
        refine ⟨hNewShapeLen, hNewRowLen, hNewCenterLen, hNewShapeBnd, hNewCenterBnd, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hA'Symm, hA'Pos, hA'Lo, hA'Hi, hPolyNext, hVolNext⟩

private theorem ellipsoidInv_iterate {C : List LinearInequality} (hn : 1 ≤ lpDim C)
    {S P Qpow R2 k : ℕ} (hSeq : S = lpBitSize C) (hPeq : P = 2 ^ lpPrec (lpDim C) S)
    (hQeq : Qpow = 2 ^ lpQExp S) (hR2eq : R2 = 2 ^ (2 * lpRExp S))
    (hk : k ≤ lpSteps (lpDim C) S + 1) :
    EllipsoidInv C S P R2 k
      ((ellipsoidStep ⟨C, lpDim C, P, Qpow⟩)^[k] (ellipsoidInit (lpDim C) P R2)) := by
  induction k with
  | zero => exact ellipsoidInv_zero hSeq hPeq hR2eq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ellipsoidInv_step hn hSeq hPeq hQeq hR2eq (by omega) (ih (by omega))

/-- Every reachable iterate `i ≤ lpSteps n S + 1` of the rounded Khachiyan loop has matrix and
center dimensions `n` and polynomially bit-bounded entries. -/
theorem ellipsoidLoop_state_bounds (C : List LinearInequality) (hn : 1 ≤ lpDim C)
    {i : ℕ} (hi : i ≤ lpSteps (lpDim C) (lpBitSize C) + 1) :
    let n := lpDim C
    let S := lpBitSize C
    let N := lpSteps n S
    let P := 2 ^ lpPrec n S
    let Qpow := 2 ^ lpQExp S
    let R2 := 2 ^ (2 * lpRExp S)
    let st := (ellipsoidStep ⟨C, n, P, Qpow⟩)^[i] (ellipsoidInit n P R2)
    st.shape.length = n ∧
    (∀ row ∈ st.shape, row.length = n) ∧
    st.center.length = n ∧
    (∀ row ∈ st.shape, ∀ z ∈ row, |z| ≤ ((P * 4 ^ (N + 1) * 2 ^ (2 * lpRExp S) : ℕ) : ℤ)) ∧
    (∀ z ∈ st.center, |z| ≤ ((P * 2 ^ (N + 1) * (2 ^ lpRExp S + 1) : ℕ) : ℤ)) := by
  rcases ellipsoidInv_iterate hn (S := lpBitSize C) (P := 2 ^ lpPrec (lpDim C) (lpBitSize C))
      (Qpow := 2 ^ lpQExp (lpBitSize C)) (R2 := 2 ^ (2 * lpRExp (lpBitSize C)))
      rfl rfl rfl rfl hi with ⟨h1, h2, h3, h4, h5, _⟩
  refine ⟨h1, h2, h3, fun row hr z hz => (h4 row hr z hz).trans ?_,
    fun z hz => (h5 z hz).trans ?_⟩
  · exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)))
  · exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)))

/-- **Soundness and completeness of the rounded Khachiyan ellipsoid algorithm**:
`ellipsoidDecide C = true` if and only if `C ∈ Cslib.Complexity.LPFeasibility`. -/
theorem ellipsoidDecide_eq_true_iff (C : List LinearInequality) :
    ellipsoidDecide C = true ↔ C ∈ LPFeasibility := by
  rw [ellipsoidDecide_eq]
  split_ifs with h0
  · simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      refine ⟨fun _ => 0, fun c hc => ?_⟩
      have hlen : c.coeffs.length = 0 := Nat.eq_zero_of_le_zero (h0 ▸ coeffs_length_le_lpDim hc)
      rw [hlen, Finset.range_zero, Finset.sum_empty]
      exact_mod_cast hall c hc
    · intro hmem c hc
      rcases hmem with ⟨x, hx⟩
      have hlen : c.coeffs.length = 0 := Nat.eq_zero_of_le_zero (h0 ▸ coeffs_length_le_lpDim hc)
      have h1 := hx c hc
      rw [hlen, Finset.range_zero, Finset.sum_empty] at h1
      exact_mod_cast h1
  · have hn : 1 ≤ lpDim C := Nat.pos_of_ne_zero h0
    let n := lpDim C
    obtain ⟨S, hSeq⟩ : ∃ S, S = lpBitSize C := ⟨lpBitSize C, rfl⟩
    let N := lpSteps n S
    obtain ⟨P, hPeq⟩ : ∃ P, P = 2 ^ lpPrec n S := ⟨_, rfl⟩
    obtain ⟨Qpow, hQeq⟩ : ∃ Qpow, Qpow = 2 ^ lpQExp S := ⟨_, rfl⟩
    obtain ⟨R2, hR2eq⟩ : ∃ R2, R2 = 2 ^ (2 * lpRExp S) := ⟨_, rfl⟩
    have hrunEq : ellipsoidRun C =
        (ellipsoidStep ⟨C, n, P, Qpow⟩)^[N + 1] (ellipsoidInit n P R2) := by
      rw [ellipsoidRun_eq]
      simp only [← hSeq, ← hPeq, ← hQeq, ← hR2eq, n, N]
    rw [hrunEq]
    set st := (ellipsoidStep ⟨C, n, P, Qpow⟩)^[N + 1] (ellipsoidInit n P R2)
    have hInv : EllipsoidInv C S P R2 (N + 1) st :=
      ellipsoidInv_iterate hn hSeq hPeq hQeq hR2eq le_rfl
    rcases hInv with ⟨_, _, _, _, _, hBody⟩
    by_cases hHalt : st.halted = true
    · simp only [hHalt, ↓reduceIte] at hBody
      exact hBody
    · have hHaltF : st.halted = false := Bool.eq_false_iff.mpr hHalt
      simp only [hHaltF, Bool.false_eq_true, ↓reduceIte] at hBody
      rcases hBody with ⟨_, _, _, _, hPolySub, hVolLe⟩
      have hFeasFalse : st.feasible = false := by
        have hsucc : st = ellipsoidStep ⟨C, n, P, Qpow⟩
            ((ellipsoidStep ⟨C, n, P, Qpow⟩)^[N] (ellipsoidInit n P R2)) :=
          Function.iterate_succ_apply' _ N _
        rw [hsucc] at hHaltF ⊢
        exact ellipsoidStep_feasible_false_of_halted_false _ hHaltF
      rw [hFeasFalse]
      simp only [Bool.false_eq_true, false_iff]
      intro hMem
      obtain ⟨⟨x₀, hBallSub⟩, _⟩ := perturbedPolytope_ball_sandwich hMem
      rw [← hSeq] at hBallSub
      set r : ℝ := (((2 ^ lpSmallRExp S : ℕ) : ℝ))⁻¹
      set R : ℝ := ((2 ^ lpRExp S : ℕ) : ℝ)
      have hrPos : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos _))
      have hRPos : 0 < R := Nat.cast_pos.mpr (Nat.two_pow_pos _)
      have hR2R : (R2 : ℝ) = R ^ 2 := by
        have : R2 = (2 ^ lpRExp S) ^ 2 := by rw [hR2eq, mul_comm, pow_mul]
        rw [this, Nat.cast_pow]
      have hVolBall : volume (ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x₀) ≤
          ENNReal.ofReal (Real.exp (-((N + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
            volume (ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
        rw [← hR2R]
        exact (measure_mono (hBallSub.trans hPolySub)).trans hVolLe
      rw [volume_ellipsoid_sq_smul_one hrPos, volume_ellipsoid_sq_smul_one hRPos,
        Fintype.card_fin, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hVolBall
      have hRealLe : r ^ n ≤
          Real.exp (-((N + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n := by
        have h1 := (ENNReal.mul_le_mul_iff_left
          (volume_ellipsoid_one_zero_pos (ι := Fin n)).ne'
          (volume_ellipsoid_one_zero_lt_top (ι := Fin n)).ne).mp hVolBall
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg hRPos.le _))).mp h1
      have hRatioLt : (R / r) ^ n < Real.exp (((N + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) := by
        have hRr : (R / r) ^ n = ((2 : ℝ)) ^ (n * (lpRExp S + lpSmallRExp S)) := by
          dsimp [R, r]
          rw [div_inv_eq_mul, ← Nat.cast_mul, ← pow_add, ← Nat.cast_pow, ← pow_mul, mul_comm]
          push_cast; rfl
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 : (2 : ℝ) ^ (n * (lpRExp S + lpSmallRExp S)) ≤
            Real.exp ((n * (lpRExp S + lpSmallRExp S) : ℕ) : ℝ) := by
          calc (2 : ℝ) ^ (n * (lpRExp S + lpSmallRExp S))
              ≤ (Real.exp 1) ^ (n * (lpRExp S + lpSmallRExp S)) :=
                pow_le_pow_left₀ (by norm_num) h2e _
            _ = Real.exp ((n * (lpRExp S + lpSmallRExp S) : ℕ) : ℝ) := by
                rw [← Real.exp_nat_mul, mul_one]
        have h2 : ((n * (lpRExp S + lpSmallRExp S) : ℕ) : ℝ) <
            ((N + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have hNat : n * (lpRExp S + lpSmallRExp S) * (4 * (n + 1)) < N + 1 := by
            have hEq : n * (lpRExp S + lpSmallRExp S) * (4 * (n + 1)) + 1 = N := by
              dsimp [N]; rw [lpSteps_eq]; ring
            omega
          have hCast : ((n * (lpRExp S + lpSmallRExp S) * (4 * (n + 1)) : ℕ) : ℝ) <
              ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hNat
          push_cast at hCast ⊢
          exact hCast
        rw [hRr]
        exact h1.trans_lt (Real.exp_lt_exp.mpr h2)
      have hContr : Real.exp (-((N + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n < r ^ n := by
        rw [neg_div, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _),
          ← div_lt_iff₀ (pow_pos hrPos n), ← div_pow]
        exact hRatioLt
      linarith

end Papers.arxiv_1804_10985

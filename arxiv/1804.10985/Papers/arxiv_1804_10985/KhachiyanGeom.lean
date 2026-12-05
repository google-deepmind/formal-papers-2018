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

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounded Khachiyan Ellipsoid Algorithm: Definitions, Geometry, and Perturbed Polytope

Defines the fixed-point integer rounded Khachiyan ellipsoid algorithm (`ellipsoidDecide`) for
rational linear-programming feasibility (`Cslib.Complexity.LPFeasibility`), together with the
elementary Loewner-order geometry of rounded central-cut steps and the perturbed-polytope ball
sandwich needed by `Papers.arxiv_1804_10985.KhachiyanMath`.

## Main definitions

* `Papers.arxiv_1804_10985.intDivNat`: signed truncating division of an integer by a natural.
* `Papers.arxiv_1804_10985.lpDim`, `Papers.arxiv_1804_10985.lpBitSize`,
  `Papers.arxiv_1804_10985.lpSteps`, `Papers.arxiv_1804_10985.lpPrec`: unary parameters of the
  rounded ellipsoid algorithm.
* `Papers.arxiv_1804_10985.EllipsoidParams`, `Papers.arxiv_1804_10985.EllipsoidState`,
  `Papers.arxiv_1804_10985.ellipsoidInit`, `Papers.arxiv_1804_10985.ellipsoidStep`,
  `Papers.arxiv_1804_10985.ellipsoidRun`, `Papers.arxiv_1804_10985.ellipsoidDecide`: fixed-point
  rounded Khachiyan ellipsoid decider.
* `Papers.arxiv_1804_10985.LoewnerLe`: quadratic-form Loewner order `vᵀ A v ≤ vᵀ B v`.
* `Papers.arxiv_1804_10985.perturbedPolytope`: bounded `2^(-q)`-perturbed polytope `P_ε(C)`.

## Main results

* `Papers.arxiv_1804_10985.rounded_step_geometry`: Loewner preservation, half-ellipsoid
  containment, and strict `exp(-1 / (4 (n + 1)))` volume decrease for one rounded central-cut step.
* `Papers.arxiv_1804_10985.no_perturbed_sol_of_not_mem`: infeasible systems admit no perturbed
  real solution.
* `Papers.arxiv_1804_10985.perturbedPolytope_ball_sandwich`: feasible systems contain a full
  Euclidean ball inside `perturbedPolytope C ⊆ ellipsoid (R^2 • 1) 0`.
-/

public section

namespace Papers.arxiv_1804_10985

open Cslib.Complexity Cslib.Complexity.LPFeasibility Finset Matrix MeasureTheory
open Mathlib.Tactic.Matrix

/-! ### Signed Integer Division and Algorithm Parameters -/

/-- Signed truncating division of `z : ℤ` by `d : ℕ`: `sign(z) * (|z| / d)`. -/
@[expose] def intDivNat (z : ℤ) (d : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs / d : ℕ) : ℤ) else ((z.natAbs / d : ℕ) : ℤ)

/-- Maximum coefficient-list length (ambient dimension `n`) of an LP system `C`. -/
@[expose] def lpDim (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c => max acc c.coeffs.length) 0

/-- Unary bit-size parameter `S ≥ 1` bounding `C.length`, `lpDim C`, and all coefficient bit
lengths of `C`. -/
@[expose] def lpBitSize (C : List LinearInequality) : ℕ :=
  (C.map fun c =>
    c.bound.natAbs.size + (c.coeffs.map fun z => z.natAbs.size + 1).sum + 1).sum + 1

/-- Exponent `E = 36 S^2` bounding basic-solution and Farkas-certificate integers by `2^E`. -/
@[expose] def lpE (S : ℕ) : ℕ := 36 * S * S

/-- Perturbation exponent `q = E + S + 1` (perturbation `2^(-q)`). -/
@[expose] def lpQExp (S : ℕ) : ℕ := lpE S + S + 1

/-- Outer ball radius exponent `R_exp = E + S + 2` (`R = 2^R_exp`). -/
@[expose] def lpRExp (S : ℕ) : ℕ := lpE S + S + 2

/-- Inner ball radius exponent `r_exp = q + 2 S + 1` (`r = 2^(-r_exp)`). -/
@[expose] def lpSmallRExp (S : ℕ) : ℕ := lpQExp S + 2 * S + 1

/-- Number of ellipsoid iterations `N = 4 n (n + 1) (R_exp + r_exp) + 1`. -/
@[expose] def lpSteps (n S : ℕ) : ℕ := 4 * n * (n + 1) * (lpRExp S + lpSmallRExp S) + 1

/-- Fixed-point precision exponent `p = 4 N + 4 S + 16` (`P = 2^p`). -/
@[expose] def lpPrec (n S : ℕ) : ℕ := 4 * lpSteps n S + 4 * S + 16

/-- Captured constant parameters passed into each rounded ellipsoid step. -/
@[ext]
structure EllipsoidParams where
  /-- Input inequality system. -/
  sys : List LinearInequality
  /-- Ambient dimension `n ≥ 1`. -/
  dim : ℕ
  /-- Fixed-point scaling factor `P = 2^p`. -/
  prec : ℕ
  /-- Perturbation denominator `2^q`. -/
  qPow : ℕ
  deriving DecidableEq

/-- Fixed-point state of the rounded Khachiyan ellipsoid iteration. -/
@[ext]
structure EllipsoidState where
  /-- Whether the iteration has halted early with a decision. -/
  halted : Bool
  /-- Decision recorded once `halted = true`. -/
  feasible : Bool
  /-- Integer matrix `A_int` representing `A = A_int / P`. -/
  shape : List (List ℤ)
  /-- Integer vector `c_int` representing `c = c_int / P`. -/
  center : List ℤ
  deriving DecidableEq

/-- Initial ellipsoid `E(R^2 I, 0)` scaled by `P`. -/
@[expose] def ellipsoidInit (n P R2 : ℕ) : EllipsoidState :=
  { halted := false
    feasible := false
    shape := (List.range n).map fun i =>
      (List.range n).map fun j => if i = j then ((P * R2 : ℕ) : ℤ) else 0
    center := List.replicate n 0 }

/-- One fixed-point rounded central-cut ellipsoid iteration with dilation `1 + 1/(4 n (n + 1))`. -/
@[expose] def ellipsoidStep (par : EllipsoidParams) (s : EllipsoidState) : EllipsoidState :=
  if s.halted then s
  else
    match par.sys.find? fun c =>
        decide ((par.qPow : ℤ) * (par.prec : ℤ) * c.bound + (par.prec : ℤ) <
          (par.qPow : ℤ) * ListMatrix.dotProduct par.dim c.coeffs s.center) with
    | none => { s with halted := true, feasible := true }
    | some row =>
      let u := (List.range par.dim).map fun i =>
        ListMatrix.dotProduct par.dim (s.shape.getD i []) row.coeffs
      let sInt := ListMatrix.dotProduct par.dim row.coeffs u
      if sInt ≤ 0 then { s with halted := true, feasible := false }
      else
        let rNat := Nat.sqrt (par.prec * sInt.toNat)
        if rNat = 0 then { s with halted := true, feasible := false }
        else
          let cDen := (par.dim + 1) * rNat
          let newCenter := (List.range par.dim).map fun i =>
            s.center.getD i 0 - intDivNat ((par.prec : ℤ) * u.getD i 0) cDen
          let newShape :=
            if par.dim = 1 then
              [[intDivNat (9 * (s.shape.getD 0 []).getD 0 0) 32]]
            else
              let nZ : ℤ := (par.dim : ℤ)
              let dilNum : ℤ := 4 * nZ * (nZ + 1) + 1
              let aDen : ℕ :=
                4 * par.dim * (par.dim + 1) * (par.dim + 1) *
                  (par.dim * par.dim - 1) * sInt.toNat
              (List.range par.dim).map fun i =>
                (List.range par.dim).map fun j =>
                  intDivNat
                    (dilNum * nZ * nZ *
                      ((nZ + 1) * sInt * (s.shape.getD i []).getD j 0 -
                        2 * u.getD i 0 * u.getD j 0))
                    aDen
          { halted := false, feasible := false, shape := newShape, center := newCenter }

/-- Full `N + 1`-step rounded ellipsoid run on `C`. -/
@[expose] def ellipsoidRun (C : List LinearInequality) : EllipsoidState :=
  let n := lpDim C
  let S := lpBitSize C
  let N := lpSteps n S
  let P := 2 ^ lpPrec n S
  let Qpow := 2 ^ lpQExp S
  let R2 := 2 ^ (2 * lpRExp S)
  (ellipsoidStep ⟨C, n, P, Qpow⟩)^[N + 1] (ellipsoidInit n P R2)

/-- Complete polynomial-time decider for rational LP feasibility via rounded Khachiyan. -/
@[expose] def ellipsoidDecide (C : List LinearInequality) : Bool :=
  if lpDim C = 0 then
    C.all fun c => decide (0 ≤ c.bound)
  else
    (ellipsoidRun C).feasible

/-! ### Basic Bounds on `intDivNat`, `lpDim`, and `lpBitSize` -/

/-- Formula for `intDivNat`. -/
theorem intDivNat_eq (z : ℤ) (d : ℕ) :
    intDivNat z d = if z < 0 then -((z.natAbs / d : ℕ) : ℤ) else ((z.natAbs / d : ℕ) : ℤ) := rfl

/-- Formula for `lpE`. -/
theorem lpE_eq (S : ℕ) : lpE S = 36 * S * S := rfl

/-- Formula for `lpQExp`. -/
theorem lpQExp_eq (S : ℕ) : lpQExp S = lpE S + S + 1 := rfl

/-- Formula for `lpRExp`. -/
theorem lpRExp_eq (S : ℕ) : lpRExp S = lpE S + S + 2 := rfl

/-- Formula for `lpSmallRExp`. -/
theorem lpSmallRExp_eq (S : ℕ) : lpSmallRExp S = lpQExp S + 2 * S + 1 := rfl

/-- Formula for `lpSteps`. -/
theorem lpSteps_eq (n S : ℕ) :
    lpSteps n S = 4 * n * (n + 1) * (lpRExp S + lpSmallRExp S) + 1 := rfl

/-- Formula for `lpPrec`. -/
theorem lpPrec_eq (n S : ℕ) : lpPrec n S = 4 * lpSteps n S + 4 * S + 16 := rfl

/-- Halted flag of `ellipsoidInit`. -/
theorem ellipsoidInit_halted (n P R2 : ℕ) : (ellipsoidInit n P R2).halted = false := rfl

/-- Feasible flag of `ellipsoidInit`. -/
theorem ellipsoidInit_feasible (n P R2 : ℕ) : (ellipsoidInit n P R2).feasible = false := rfl

/-- Shape matrix of `ellipsoidInit`. -/
theorem ellipsoidInit_shape (n P R2 : ℕ) :
    (ellipsoidInit n P R2).shape =
      (List.range n).map fun i =>
        (List.range n).map fun j => if i = j then ((P * R2 : ℕ) : ℤ) else 0 := rfl

/-- Center vector of `ellipsoidInit`. -/
theorem ellipsoidInit_center (n P R2 : ℕ) :
    (ellipsoidInit n P R2).center = List.replicate n 0 := rfl

/-- Branching equation for `ellipsoidStep`. -/
theorem ellipsoidStep_eq (par : EllipsoidParams) (s : EllipsoidState) :
    ellipsoidStep par s =
      if s.halted then s
      else
        match par.sys.find? fun c =>
            decide ((par.qPow : ℤ) * (par.prec : ℤ) * c.bound + (par.prec : ℤ) <
              (par.qPow : ℤ) * ListMatrix.dotProduct par.dim c.coeffs s.center) with
        | none => { s with halted := true, feasible := true }
        | some row =>
          let u := (List.range par.dim).map fun i =>
            ListMatrix.dotProduct par.dim (s.shape.getD i []) row.coeffs
          let sInt := ListMatrix.dotProduct par.dim row.coeffs u
          if sInt ≤ 0 then { s with halted := true, feasible := false }
          else
            let rNat := Nat.sqrt (par.prec * sInt.toNat)
            if rNat = 0 then { s with halted := true, feasible := false }
            else
              let cDen := (par.dim + 1) * rNat
              let newCenter := (List.range par.dim).map fun i =>
                s.center.getD i 0 - intDivNat ((par.prec : ℤ) * u.getD i 0) cDen
              let newShape :=
                if par.dim = 1 then
                  [[intDivNat (9 * (s.shape.getD 0 []).getD 0 0) 32]]
                else
                  let nZ : ℤ := (par.dim : ℤ)
                  let dilNum : ℤ := 4 * nZ * (nZ + 1) + 1
                  let aDen : ℕ :=
                    4 * par.dim * (par.dim + 1) * (par.dim + 1) *
                      (par.dim * par.dim - 1) * sInt.toNat
                  (List.range par.dim).map fun i =>
                    (List.range par.dim).map fun j =>
                      intDivNat
                        (dilNum * nZ * nZ *
                          ((nZ + 1) * sInt * (s.shape.getD i []).getD j 0 -
                            2 * u.getD i 0 * u.getD j 0))
                        aDen
              { halted := false, feasible := false, shape := newShape, center := newCenter } := rfl

/-- Characterization of `ellipsoidRun` as an iterate of `ellipsoidStep`. -/
theorem ellipsoidRun_eq (C : List LinearInequality) :
    ellipsoidRun C =
      (ellipsoidStep ⟨C, lpDim C, 2 ^ lpPrec (lpDim C) (lpBitSize C),
        2 ^ lpQExp (lpBitSize C)⟩)^[lpSteps (lpDim C) (lpBitSize C) + 1]
        (ellipsoidInit (lpDim C) (2 ^ lpPrec (lpDim C) (lpBitSize C))
          (2 ^ (2 * lpRExp (lpBitSize C)))) := rfl

/-- Formula for `ellipsoidDecide`. -/
theorem ellipsoidDecide_eq (C : List LinearInequality) :
    ellipsoidDecide C =
      if lpDim C = 0 then C.all fun c => decide (0 ≤ c.bound)
      else (ellipsoidRun C).feasible := rfl

/-- Rounding error of signed integer division `intDivNat z d` is at most `1`. -/
theorem intDivNat_err (z : ℤ) {d : ℕ} (hd : 0 < d) :
    |(intDivNat z d : ℝ) - (z : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv : ∀ m : ℕ, |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)| ≤ 1 := fun m => by
    have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have h2 : m % d < d := Nat.mod_lt m hd
    have h1R : (d : ℝ) * ((m / d : ℕ) : ℝ) + ((m % d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h1
    have h2R : ((m % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2
    have hdiff : ((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ) = -(((m % d : ℕ) : ℝ) / (d : ℝ)) := by
      field_simp [hdR.ne']
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdR.le),
      div_le_one hdR]
    exact h2R.le
  unfold intDivNat
  split_ifs with hz
  · have hEq : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      have : z = -((z.natAbs : ℕ) : ℤ) := by omega
      exact_mod_cast this
    rw [hEq, Int.cast_neg, Int.cast_natCast, neg_div, sub_neg_eq_add,
      show -((z.natAbs / d : ℕ) : ℝ) + (z.natAbs : ℝ) / (d : ℝ) =
        -(((z.natAbs / d : ℕ) : ℝ) - (z.natAbs : ℝ) / (d : ℝ)) by ring, abs_neg]
    exact hdiv z.natAbs
  · have hEq : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
      have hzEq : z = ((z.natAbs : ℕ) : ℤ) := (Int.ofNat_natAbs_of_nonneg (not_lt.mp hz)).symm
      exact (congrArg (Int.cast (R := ℝ)) hzEq).trans (Int.cast_natCast z.natAbs)
    rw [hEq]
    exact hdiv z.natAbs

private theorem foldl_max_ge (C : List LinearInequality) (init : ℕ) :
    init ≤ C.foldl (fun acc c => max acc c.coeffs.length) init := by
  induction C generalizing init with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init c.coeffs.length).trans (ih _)

/-- Every constraint's coefficient list has length at most `lpDim C`. -/
theorem coeffs_length_le_lpDim {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) : c.coeffs.length ≤ lpDim C := by
  have hgen : ∀ (l : List LinearInequality) (init : ℕ),
      c ∈ l → c.coeffs.length ≤ l.foldl (fun acc x => max acc x.coeffs.length) init := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a as ih =>
      intro init hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact (le_max_right init c.coeffs.length).trans (foldl_max_ge as _)
      · exact ih _ htail
  exact hgen C 0 hc

private theorem lpDim_le_of_forall {C : List LinearInequality} {B : ℕ}
    (hB : ∀ c ∈ C, c.coeffs.length ≤ B) : lpDim C ≤ B := by
  have hgen : ∀ (l : List LinearInequality) (init : ℕ), init ≤ B →
      (∀ c ∈ l, c.coeffs.length ≤ B) →
      l.foldl (fun acc x => max acc x.coeffs.length) init ≤ B := by
    intro l
    induction l with
    | nil => intro _ hi _; exact hi
    | cons a as ih =>
      intro init hi hall
      simp only [List.foldl_cons]
      exact ih _ (max_le hi (hall a List.mem_cons_self))
        fun c hc => hall c (List.mem_cons_of_mem a hc)
  exact hgen C 0 (Nat.zero_le B) hB

/-- `lpBitSize C` is always at least `1`. -/
theorem one_le_lpBitSize (C : List LinearInequality) : 1 ≤ lpBitSize C := by
  dsimp [lpBitSize]; omega

/-- The number of constraints `C.length` is strictly less than `lpBitSize C`. -/
theorem length_lt_lpBitSize (C : List LinearInequality) : C.length < lpBitSize C := by
  have hsum : ∀ l : List LinearInequality,
      l.length ≤ (l.map fun c =>
        c.bound.natAbs.size + (c.coeffs.map fun z => z.natAbs.size + 1).sum + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  dsimp [lpBitSize]
  have := hsum C
  omega

private theorem coeffs_length_lt_lpBitSize {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) : c.coeffs.length < lpBitSize C := by
  have h1 : c.coeffs.length ≤ (c.coeffs.map fun z => z.natAbs.size + 1).sum := by
    induction c.coeffs with
    | nil => simp
    | cons z zs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h2 : c.bound.natAbs.size + (c.coeffs.map fun z => z.natAbs.size + 1).sum + 1 ≤
      (C.map fun x =>
        x.bound.natAbs.size + (x.coeffs.map fun z => z.natAbs.size + 1).sum + 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  dsimp [lpBitSize]; omega

/-- `lpDim C ≤ lpBitSize C`. -/
theorem lpDim_le_lpBitSize (C : List LinearInequality) : lpDim C ≤ lpBitSize C :=
  lpDim_le_of_forall fun _ hc => (coeffs_length_lt_lpBitSize hc).le

private theorem abs_entry_le_two_pow_lpBitSize {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ lpBitSize C : ℕ) : ℤ) := by
  have hsize : z.natAbs.size ≤ lpBitSize C := by
    have hrow : c.bound.natAbs.size + (c.coeffs.map fun w => w.natAbs.size + 1).sum + 1 ≤
        (C.map fun x =>
          x.bound.natAbs.size + (x.coeffs.map fun w => w.natAbs.size + 1).sum + 1).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hc)
    rcases hz with hmem | rfl
    · have hzm : z.natAbs.size + 1 ≤ (c.coeffs.map fun w => w.natAbs.size + 1).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      dsimp [lpBitSize]; omega
    · dsimp [lpBitSize]; omega
  rw [Int.abs_eq_natAbs]
  have hlt : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have hle : 2 ^ z.natAbs.size ≤ 2 ^ lpBitSize C := Nat.pow_le_pow_right (by norm_num) hsize
  exact_mod_cast (hlt.trans_le hle).le

private theorem abs_matrix_le_lpBitSize (C : List LinearInequality) (n : ℕ)
    (i : Fin C.length) (j : Fin n) :
    |matrix C n i j| ≤ ((2 ^ lpBitSize C : ℕ) : ℤ) := by
  simp only [matrix, of_apply]
  by_cases hj : (j : ℕ) < C[i.1].coeffs.length
  · have hmem : C[i.1].coeffs.getD (j : ℕ) 0 ∈ C[i.1].coeffs := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact abs_entry_le_two_pow_lpBitSize (List.getElem_mem i.2) (Or.inl hmem)
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]
    positivity

private theorem abs_rhs_le_lpBitSize (C : List LinearInequality) (i : Fin C.length) :
    |rhs C i| ≤ ((2 ^ lpBitSize C : ℕ) : ℤ) :=
  abs_entry_le_two_pow_lpBitSize (List.getElem_mem i.2) (Or.inr rfl)

private theorem add_two_le_two_pow_succ (S : ℕ) : S + 2 ≤ 2 ^ (S + 1) := by
  induction S with
  | zero => norm_num
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [pow_succ]; omega

private theorem factorial_mul_pow_le_two_pow {k l S : ℕ} (hS : 1 ≤ S)
    (hk : k ≤ 3 * S) (hl : l ≤ S + 1) :
    k.factorial * (l * (2 ^ S + 1) ^ 2 + 1) ^ k ≤ 2 ^ lpE S := by
  set T : ℕ := 2 ^ (3 * S + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * S + 3).trans Nat.lt_two_pow_self.le
  have h2S : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  have hB : 2 ^ S + 1 ≤ 2 ^ (S + 1) := by rw [pow_succ]; omega
  have hbase : l * (2 ^ S + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (2 ^ S + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ S + 1) ^ 2 := by
      have : 1 ≤ (2 ^ S + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (S + 1) := (by omega : l + 1 ≤ S + 2).trans (add_two_le_two_pow_succ S)
    have h3 : (2 ^ S + 1) ^ 2 ≤ 2 ^ (2 * S + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (2 ^ S + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ S + 1) ^ 2 := h1
      _ ≤ 2 ^ (S + 1) * 2 ^ (2 * S + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  have hexp : (3 * S + 3) * (6 * S) ≤ lpE S := by
    dsimp [lpE]
    nlinarith
  calc k.factorial * (l * (2 ^ S + 1) ^ 2 + 1) ^ k
      ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * S) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ ((3 * S + 3) * (6 * S)) := by rw [hT, ← pow_mul]
    _ ≤ 2 ^ lpE S := Nat.pow_le_pow_right (by norm_num) hexp

/-! ### Elementary Loewner Order and Rounded Ellipsoid Geometry -/

/-- Pointwise quadratic-form Loewner order `vᵀ A v ≤ vᵀ B v` on real square matrices. -/
def LoewnerLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)

/-- Evaluate a Loewner inequality on a vector. -/
theorem loewnerLe_apply {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : LoewnerLe A B) (v : Fin n → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) :=
  h v

/-- Reflexivity of `LoewnerLe`. -/
theorem loewner_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : LoewnerLe A A :=
  fun _ => le_rfl

/-- Transitivity of `LoewnerLe`. -/
theorem loewner_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (h1 : LoewnerLe A B) (h2 : LoewnerLe B C) : LoewnerLe A C :=
  fun v => (h1 v).trans (h2 v)

/-- Nonnegative scalar monotonicity of `LoewnerLe`. -/
theorem loewner_smul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : LoewnerLe A B) : LoewnerLe (c • A) (c • B) := fun v => by
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h v) hc

/-- A symmetric matrix dominating `lam • 1` (`lam > 0`) in Loewner order is positive definite. -/
theorem posDef_of_isSymm_loewner_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) {lam : ℝ} (hlam : 0 < lam)
    (hLoew : LoewnerLe (lam • (1 : Matrix _ _ ℝ)) A) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change Aᴴ = A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  · have hxPos : 0 < x ⬝ᵥ x := by
      have hne : ∃ i : Fin n, x i ≠ 0 := Function.ne_iff.mp hx
      rcases hne with ⟨i, hi⟩
      have hsq : 0 < x i * x i := mul_self_pos.mpr hi
      have hle : x i * x i ≤ ∑ j : Fin n, x j * x j :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
          (Finset.mem_univ i)
      exact hsq.trans_le hle
    have h1 := hLoew x
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
    simpa only [star_trivial] using (mul_pos hlam hxPos).trans_le h1

/-- Elementary Loewner inverse antitonicity `A ≼ B ⇒ B⁻¹ ≼ A⁻¹` for positive definite matrices
using only `PosDef.star_dotProduct_mulVec_mul_le`. -/
theorem loewner_inv_antitone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : LoewnerLe A B) : LoewnerLe B⁻¹ A⁻¹ := by
  intro u
  by_cases hu : u = 0
  · subst hu; simp
  let x : Fin n → ℝ := B⁻¹ *ᵥ u
  let y : Fin n → ℝ := A⁻¹ *ᵥ u
  have hBx : B *ᵥ x = u := by
    rw [show x = B⁻¹ *ᵥ u from rfl, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  have hAy : A *ᵥ y = u := by
    rw [show y = A⁻¹ *ᵥ u from rfl, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hCS := hA.star_dotProduct_mulVec_mul_le x y
  simp only [star_trivial, hAy] at hCS
  have hxu : x ⬝ᵥ u = u ⬝ᵥ (B⁻¹ *ᵥ u) := dotProduct_comm x u
  have hyu : y ⬝ᵥ u = u ⬝ᵥ (A⁻¹ *ᵥ u) := dotProduct_comm y u
  have hxAx : x ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ (B⁻¹ *ᵥ u) := by
    calc x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := hAB x
      _ = x ⬝ᵥ u := by rw [hBx]
      _ = u ⬝ᵥ (B⁻¹ *ᵥ u) := hxu
  have hBpos : 0 < u ⬝ᵥ (B⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hB.inv.dotProduct_mulVec_pos hu
  have hAnn : 0 ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg u
  rw [hxu, hyu] at hCS
  have hprod : (u ⬝ᵥ (B⁻¹ *ᵥ u)) * (u ⬝ᵥ (B⁻¹ *ᵥ u)) ≤
      (u ⬝ᵥ (B⁻¹ *ᵥ u)) * (u ⬝ᵥ (A⁻¹ *ᵥ u)) :=
    hCS.trans (mul_le_mul_of_nonneg_right hxAx hAnn)
  exact le_of_mul_le_mul_left hprod hBpos

private theorem ellipsoid_mono_of_loewner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : LoewnerLe A B) (c : Fin n → ℝ) :
    ellipsoid A c ⊆ ellipsoid B c := fun x hx => by
  rw [mem_ellipsoid] at hx ⊢
  exact (loewner_inv_antitone hA hB hAB (x - c)).trans hx

private theorem volume_ellipsoid_mono_of_loewner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : LoewnerLe A B) (c : Fin n → ℝ) :
    volume (ellipsoid A c) ≤ volume (ellipsoid B c) :=
  measure_mono (ellipsoid_mono_of_loewner hA hB hAB c)

private theorem volume_ellipsoid_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 < α) (c : Fin n → ℝ) :
    volume (ellipsoid (α • A) c) =
      ENNReal.ofReal ((Real.sqrt α) ^ n) * volume (ellipsoid A c) := by
  have hsp : Real.sqrt (α ^ n) = (Real.sqrt α) ^ n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hα.le _) (pow_nonneg (Real.sqrt_nonneg _) _),
      ← mul_pow, Real.mul_self_sqrt hα.le]
  rw [volume_ellipsoid (hA.smul hα), volume_ellipsoid hA, det_smul, Fintype.card_fin,
    Real.sqrt_mul (pow_nonneg hα.le n), hsp,
    ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg α) n), mul_assoc]

private theorem entrywise_loewner_bound {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : ∀ i j : Fin n, |E i j| ≤ ε) :
    ∀ v : Fin n → ℝ, |v ⬝ᵥ (E *ᵥ v)| ≤ ((n : ℝ) * ε) * (v ⬝ᵥ v) := by
  intro v
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
    simpa [sq_abs] using h
  have hvEq : v ⬝ᵥ v = ∑ i : Fin n, (v i) ^ 2 := by
    simp only [dotProduct, sq]
  calc |v ⬝ᵥ (E *ᵥ v)|
      = |∑ i : Fin n, ∑ j : Fin n, v i * (E i j * v j)| := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, |∑ j : Fin n, v i * (E i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * (E i j * v j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ε * (|v i| * |v j|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        calc |v i| * (|E i j| * |v j|)
            = |E i j| * (|v i| * |v j|) := by ring
          _ ≤ ε * (|v i| * |v j|) :=
              mul_le_mul_of_nonneg_right (hE i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = ε * (∑ i : Fin n, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    _ ≤ ε * ((n : ℝ) * ∑ i : Fin n, (v i) ^ 2) := mul_le_mul_of_nonneg_left hcs hε
    _ = ((n : ℝ) * ε) * (v ⬝ᵥ v) := by rw [hvEq]; ring

/-- Every entry of a positive definite matrix `A ≼ Lam • 1` has absolute value at most `Lam`. -/
theorem entry_le_of_loewner_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hUp : LoewnerLe A (Lam • (1 : Matrix _ _ ℝ))) (i j : Fin n) : |A i j| ≤ Lam := by
  have hdiag : ∀ k : Fin n, 0 ≤ A k k ∧ A k k ≤ Lam := fun k => by
    have h1 := hUp (Pi.single k 1)
    have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (Pi.single k 1)
    have hEq : Pi.single k (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single k 1) = A k k := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hEq1 : Pi.single k (1 : ℝ) ⬝ᵥ ((Lam • (1 : Matrix _ _ ℝ)) *ᵥ Pi.single k 1) = Lam := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hEq, hEq1] at h1
    simp only [star_trivial, hEq] at h0
    exact ⟨h0, h1⟩
  have hCS := hA.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
  have hij : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hii : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hjj : Pi.single j (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A j j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  simp only [star_trivial, hij, hii, hjj] at hCS
  have hsq : (A i j) ^ 2 ≤ Lam ^ 2 := by
    rw [sq, sq]
    exact hCS.trans (mul_le_mul (hdiag i).2 (hdiag j).2 (hdiag j).1 hLam)
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hLam] at this

/-- Coordinate Cauchy–Schwarz bound `((A *ᵥ a) i)^2 ≤ Lam * (a ⬝ᵥ (A *ᵥ a))` when `A ≼ Lam • 1`. -/
theorem mulVec_entry_sq_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {Lam : ℝ} (hUp : LoewnerLe A (Lam • (1 : Matrix _ _ ℝ)))
    (a : Fin n → ℝ) (i : Fin n) :
    ((A *ᵥ a) i) ^ 2 ≤ Lam * (a ⬝ᵥ (A *ᵥ a)) := by
  have hCS := hA.star_dotProduct_mulVec_mul_le (Pi.single i 1) a
  have hi : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ a) = (A *ᵥ a) i := by
    simp [dotProduct, Pi.single_apply]
  have hii : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hdi : A i i ≤ Lam := by
    have h1 := hUp (Pi.single i 1)
    have hEq1 : Pi.single i (1 : ℝ) ⬝ᵥ ((Lam • (1 : Matrix _ _ ℝ)) *ᵥ Pi.single i 1) = Lam := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rwa [hii, hEq1] at h1
  have hann : 0 ≤ a ⬝ᵥ (A *ᵥ a) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg a
  simp only [star_trivial, hi, hii] at hCS
  rw [sq]
  exact hCS.trans (mul_le_mul_of_nonneg_right hdi hann)

private theorem centralCutShape_loewner_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) :
    LoewnerLe ((1 / 4 : ℝ) • A) (centralCutShape A a) ∧
      LoewnerLe (centralCutShape A a) ((2 : ℝ) • A) := by
  have hnPos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact ha (Subsingleton.elim _ _)
  constructor
  · have hInvUpper : LoewnerLe (centralCutShape A a)⁻¹ (((1 / 4 : ℝ) • A)⁻¹) := by
      intro v
      have h4inv : ((1 / 4 : ℝ) • A)⁻¹ = (4 : ℝ) • A⁻¹ := by
        refine inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)]
        norm_num
      rw [h4inv, inv_centralCutShape hA ha, Fintype.card_fin]
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos ha
      have hqnn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
        simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
      have hCS := hA.inv.star_dotProduct_mulVec_mul_le v (A *ᵥ a)
      have hAinvA : A⁻¹ *ᵥ (A *ᵥ a) = a := by
        rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
      simp only [star_trivial, hAinvA] at hCS
      have hquad : v ⬝ᵥ (vecMulVec a a *ᵥ v) = (v ⬝ᵥ a) * (v ⬝ᵥ a) := by
        rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm a v]
      have hAaa : (A *ᵥ a) ⬝ᵥ a = a ⬝ᵥ (A *ᵥ a) := dotProduct_comm _ _
      rw [hAaa] at hCS
      have hratio : (v ⬝ᵥ (vecMulVec a a *ᵥ v)) / (a ⬝ᵥ (A *ᵥ a)) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
        rw [hquad, div_le_iff₀ hs]
        exact hCS
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnPos
      have hcoeff : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 4 := by
        have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
        rw [← add_div, div_le_iff₀ hn2]
        nlinarith
      have hterm2 : 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (A *ᵥ a))) *
          (v ⬝ᵥ (vecMulVec a a *ᵥ v)) ≤
          (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
        have hrew : 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (A *ᵥ a))) *
            (v ⬝ᵥ (vecMulVec a a *ᵥ v)) =
            (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) *
              ((v ⬝ᵥ (vecMulVec a a *ᵥ v)) / (a ⬝ᵥ (A *ᵥ a))) := by
          field_simp [hs.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
      have hsum : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) +
          2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (A *ᵥ a))) * (v ⬝ᵥ (vecMulVec a a *ᵥ v)) ≤
          (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) *
            (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
        linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff hqnn)
    have hPos1 : ((1 / 4 : ℝ) • A).PosDef := hA.smul (by norm_num)
    have hPos2 : (centralCutShape A a).PosDef := hA.centralCutShape ha
    have hInv := loewner_inv_antitone hPos2.inv hPos1.inv hInvUpper
    rw [Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hPos1.isUnit),
      Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hPos2.isUnit)] at hInv
    exact hInv
  · rcases hnPos.eq_or_lt with h1 | h2
    · rw [centralCutShape_of_card_eq_one hA ha (by simpa using h1.symm)]
      intro v
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
        simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v
      linarith
    · rw [centralCutShape_of_two_le_card A a (by simpa using Nat.succ_le_of_lt h2)]
      intro v
      simp only [Fintype.card_fin, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul]
      have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
        simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v
      have hbb : 0 ≤ v ⬝ᵥ (vecMulVec (centralCutDir A a) (centralCutDir A a) *ᵥ v) := by
        rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm]
        exact mul_self_nonneg _
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h2
      have hden : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      have hfac : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 2 := by
        rw [div_le_iff₀ hden]; nlinarith
      have h1 : v ⬝ᵥ (A *ᵥ v) -
          2 / ((n : ℝ) + 1) * v ⬝ᵥ (vecMulVec (centralCutDir A a) (centralCutDir A a) *ᵥ v) ≤
          v ⬝ᵥ (A *ᵥ v) := by
        have : 0 ≤ 2 / ((n : ℝ) + 1) *
            v ⬝ᵥ (vecMulVec (centralCutDir A a) (centralCutDir A a) *ᵥ v) :=
          mul_nonneg (by positivity) hbb
        linarith
      calc (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * (v ⬝ᵥ (A *ᵥ v) -
              2 / ((n : ℝ) + 1) * v ⬝ᵥ (vecMulVec (centralCutDir A a) (centralCutDir A a) *ᵥ v))
          ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * (v ⬝ᵥ (A *ᵥ v)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 2 * (v ⬝ᵥ (A *ᵥ v)) := mul_le_mul_of_nonneg_right hfac hnn

private theorem quadForm_add_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (u δ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (u + δ) ⬝ᵥ (M *ᵥ (u + δ)) ≤
      (1 + t) * (u ⬝ᵥ (M *ᵥ u)) + (1 + t⁻¹) * (δ ⬝ᵥ (M *ᵥ δ)) := by
  have hsym : u ⬝ᵥ (M *ᵥ δ) = δ ⬝ᵥ (M *ᵥ u) := hM.isHermitian.isSymm.dotProduct_mulVec_comm
  have hnn : 0 ≤ (t • u - δ) ⬝ᵥ (M *ᵥ (t • u - δ)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (t • u - δ)
  have h0 : 0 ≤ t⁻¹ * ((t • u - δ) ⬝ᵥ (M *ᵥ (t • u - δ))) := mul_nonneg (inv_nonneg.mpr ht.le) hnn
  have hid : (1 + t) * (u ⬝ᵥ (M *ᵥ u)) + (1 + t⁻¹) * (δ ⬝ᵥ (M *ᵥ δ)) -
      (u + δ) ⬝ᵥ (M *ᵥ (u + δ)) = t⁻¹ * ((t • u - δ) ⬝ᵥ (M *ᵥ (t • u - δ))) := by
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    field_simp [ht.ne']
    ring
  linarith

/-- One rounded central-cut step preserves the Loewner sandwich (`λ/4` to `4 Λ`), contains the exact
half-ellipsoid, and shrinks volume by `< exp(-1 / (4 (n + 1)))`. -/
theorem rounded_step_geometry {n : ℕ} (hn : 1 ≤ n)
    {A A' : Matrix (Fin n) (Fin n) ℝ} {c c' a : Fin n → ℝ}
    {lam Lam εA εc : ℝ}
    (hlam : 0 < lam) (hA : A.PosDef)
    (hLo : LoewnerLe (lam • (1 : Matrix _ _ ℝ)) A)
    (hHi : LoewnerLe A (Lam • (1 : Matrix _ _ ℝ)))
    (ha : a ≠ 0) (hA'Symm : A'.IsSymm)
    (hεA : 0 ≤ εA) (hεc : 0 ≤ εc)
    (hErrA : ∀ i j : Fin n,
      |A' i j - (1 + (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹) * centralCutShape A a i j| ≤ εA)
    (hErrc : ∀ i : Fin n, |c' i - centralCutCenter A c a i| ≤ εc)
    (hThrA : (n : ℝ) * εA ≤ ((4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ * lam) / 16)
    (hThrc : (1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1))) * (4 * (n : ℝ) / lam) * εc ^ 2 ≤
      (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ / 4) :
    A'.PosDef ∧
      LoewnerLe ((lam / 4) • (1 : Matrix _ _ ℝ)) A' ∧
      LoewnerLe A' ((4 * Lam) • (1 : Matrix _ _ ℝ)) ∧
      ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' ∧
      volume (ellipsoid A' c') <
        ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) * volume (ellipsoid A c) := by
  set η : ℝ := (4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹ with hηDef
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hηPos : 0 < η := by dsimp [η]; positivity
  have hηLe : η ≤ 1 / 8 := by
    rw [hηDef, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  set Aex : Matrix (Fin n) (Fin n) ℝ := centralCutShape A a with hAexDef
  set cex : Fin n → ℝ := centralCutCenter A c a with hcexDef
  have hAexPos : Aex.PosDef := hA.centralCutShape ha
  obtain ⟨hExLo, hExHi⟩ := centralCutShape_loewner_bounds hA ha
  have hAexLoLam : LoewnerLe ((lam / 4) • (1 : Matrix _ _ ℝ)) Aex := by
    refine loewner_trans ?_ hExLo
    have h1 := loewner_smul (by norm_num : (0 : ℝ) ≤ 1 / 4) hLo
    simpa only [smul_smul, show (1 / 4 : ℝ) * lam = lam / 4 by ring] using h1
  have hAexHiLam : LoewnerLe Aex ((2 * Lam) • (1 : Matrix _ _ ℝ)) := by
    refine loewner_trans hExHi ?_
    have h1 := loewner_smul (by norm_num : (0 : ℝ) ≤ 2) hHi
    simpa only [smul_smul] using h1
  let E : Matrix (Fin n) (Fin n) ℝ := A' - (1 + η) • Aex
  have hEbound : ∀ v : Fin n → ℝ, |v ⬝ᵥ (E *ᵥ v)| ≤ (η / 4) * (v ⬝ᵥ (Aex *ᵥ v)) := fun v => by
    have h1 := entrywise_loewner_bound hεA (fun i j => by
      simpa only [E, sub_apply, smul_apply, smul_eq_mul] using hErrA i j) v
    have h2 := hAexLoLam v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    calc |v ⬝ᵥ (E *ᵥ v)| ≤ ((n : ℝ) * εA) * (v ⬝ᵥ v) := h1
      _ ≤ ((η * lam) / 16) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hThrA hvv
      _ = (η / 4) * ((lam / 4) * (v ⬝ᵥ v)) := by ring
      _ ≤ (η / 4) * (v ⬝ᵥ (Aex *ᵥ v)) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hSandLo : LoewnerLe ((1 + 3 / 4 * η) • Aex) A' := fun v => by
    have hEv := (abs_le.mp (hEbound v)).1
    have hdecomp : v ⬝ᵥ (A' *ᵥ v) = (1 + η) * (v ⬝ᵥ (Aex *ᵥ v)) + v ⬝ᵥ (E *ᵥ v) := by
      have : A' = (1 + η) • Aex + E := by simp [E]
      conv_lhs => rw [this]
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  have hSandHi : LoewnerLe A' ((1 + 5 / 4 * η) • Aex) := fun v => by
    have hEv := (abs_le.mp (hEbound v)).2
    have hdecomp : v ⬝ᵥ (A' *ᵥ v) = (1 + η) * (v ⬝ᵥ (Aex *ᵥ v)) + v ⬝ᵥ (E *ᵥ v) := by
      have : A' = (1 + η) • Aex + E := by simp [E]
      conv_lhs => rw [this]
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  have hA'LoLam : LoewnerLe ((lam / 4) • (1 : Matrix _ _ ℝ)) A' := by
    refine loewner_trans hAexLoLam (loewner_trans (fun v => ?_) hSandLo)
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn : 0 ≤ v ⬝ᵥ (Aex *ᵥ v) := by
      simpa only [star_trivial] using hAexPos.posSemidef.dotProduct_mulVec_nonneg v
    nlinarith
  have hA'Pos : A'.PosDef := posDef_of_isSymm_loewner_smul_one hA'Symm (by positivity) hA'LoLam
  have hA'HiLam : LoewnerLe A' ((4 * Lam) • (1 : Matrix _ _ ℝ)) := by
    refine loewner_trans hSandHi (fun v => ?_)
    have h1 := hAexHiLam v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hnn : 0 ≤ v ⬝ᵥ (Aex *ᵥ v) := by
      simpa only [star_trivial] using hAexPos.posSemidef.dotProduct_mulVec_nonneg v
    nlinarith
  have hCont : ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' := by
    intro x hx
    have hxEx : x ∈ ellipsoid Aex cex := ellipsoid_inter_halfspace_subset hA ha c hx
    rw [mem_ellipsoid] at hxEx ⊢
    let u : Fin n → ℝ := x - cex
    let δ : Fin n → ℝ := cex - c'
    have hsplit : x - c' = u + δ := by funext i; simp [u, δ]
    have h1 : (1 + 3 / 4 * η) > 0 := by positivity
    have hInvLe : LoewnerLe A'⁻¹ ((1 + 3 / 4 * η)⁻¹ • Aex⁻¹) := by
      have h1inv : ((1 + 3 / 4 * η) • Aex)⁻¹ = (1 + 3 / 4 * η)⁻¹ • Aex⁻¹ := by
        refine inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, inv_mul_cancel₀ h1.ne',
          nonsing_inv_mul _ ((isUnit_iff_isUnit_det Aex).mp hAexPos.isUnit), one_smul]
      rw [← h1inv]
      exact loewner_inv_antitone (hAexPos.smul h1) hA'Pos hSandLo
    have hAexInvHi : LoewnerLe Aex⁻¹ ((4 / lam) • (1 : Matrix _ _ ℝ)) := by
      have hlamInv : ((lam / 4) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
          (4 / lam) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        refine inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, Matrix.one_mul,
          show (4 / lam) * (lam / 4) = 1 by field_simp [hlam.ne'], one_smul]
      rw [← hlamInv]
      exact loewner_inv_antitone (PosDef.one.smul (by positivity)) hAexPos hAexLoLam
    have hδNorm : δ ⬝ᵥ δ ≤ (n : ℝ) * εc ^ 2 := by
      calc δ ⬝ᵥ δ = ∑ i : Fin n, (cex i - c' i) ^ 2 := by simp [dotProduct, δ, sq]
        _ ≤ ∑ _i : Fin n, εc ^ 2 := Finset.sum_le_sum fun i _ => by
            have h := hErrc i
            rw [← abs_neg, neg_sub] at h
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg hεc])
        _ = (n : ℝ) * εc ^ 2 := by simp
    have hδQuad : δ ⬝ᵥ (Aex⁻¹ *ᵥ δ) ≤ (4 * (n : ℝ) / lam) * εc ^ 2 := by
      calc δ ⬝ᵥ (Aex⁻¹ *ᵥ δ) ≤ (4 / lam) * (δ ⬝ᵥ δ) := by
            simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hAexInvHi δ
        _ ≤ (4 / lam) * ((n : ℝ) * εc ^ 2) := mul_le_mul_of_nonneg_left hδNorm (by positivity)
        _ = (4 * (n : ℝ) / lam) * εc ^ 2 := by ring
    have hYoung := quadForm_add_le hAexPos.inv.posSemidef u δ (t := η / 2) (by positivity)
    have hinv2 : (η / 2)⁻¹ = 2 * (4 * (n : ℝ) * ((n : ℝ) + 1)) := by
      rw [hηDef]; field_simp
    have hQuadEx : (x - c') ⬝ᵥ (Aex⁻¹ *ᵥ (x - c')) ≤ 1 + 3 / 4 * η := by
      rw [hsplit]
      have hU : (1 + η / 2) * (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) ≤ 1 + η / 2 := by
        have := mul_le_mul_of_nonneg_left hxEx (by positivity : 0 ≤ 1 + η / 2)
        linarith
      have hD : (1 + (η / 2)⁻¹) * (δ ⬝ᵥ (Aex⁻¹ *ᵥ δ)) ≤ η / 4 := by
        rw [hinv2]
        have hmul := mul_le_mul_of_nonneg_left hδQuad (by positivity :
          0 ≤ 1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1)))
        have hassoc : (1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1))) * ((4 * (n : ℝ) / lam) * εc ^ 2) =
            (1 + 2 * (4 * (n : ℝ) * ((n : ℝ) + 1))) * (4 * (n : ℝ) / lam) * εc ^ 2 := by ring
        linarith only [hmul, hassoc, hThrc]
      linarith
    calc (x - c') ⬝ᵥ (A'⁻¹ *ᵥ (x - c'))
        ≤ (1 + 3 / 4 * η)⁻¹ * ((x - c') ⬝ᵥ (Aex⁻¹ *ᵥ (x - c'))) := by
          simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using hInvLe (x - c')
      _ ≤ (1 + 3 / 4 * η)⁻¹ * (1 + 3 / 4 * η) := mul_le_mul_of_nonneg_left hQuadEx (by positivity)
      _ = 1 := inv_mul_cancel₀ h1.ne'
  have hVol : volume (ellipsoid A' c') <
      ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) * volume (ellipsoid A c) := by
    have h15 : 0 < 1 + 5 / 4 * η := by positivity
    have htrans : volume (ellipsoid ((1 + 5 / 4 * η) • Aex) c') =
        volume (ellipsoid ((1 + 5 / 4 * η) • Aex) cex) := by
      rw [volume_ellipsoid (hAexPos.smul h15), volume_ellipsoid (hAexPos.smul h15)]
    have hVol1 : volume (ellipsoid A' c') ≤
        ENNReal.ofReal ((Real.sqrt (1 + 5 / 4 * η)) ^ n) * volume (ellipsoid Aex cex) := by
      calc volume (ellipsoid A' c')
          ≤ volume (ellipsoid ((1 + 5 / 4 * η) • Aex) c') :=
            volume_ellipsoid_mono_of_loewner hA'Pos (hAexPos.smul h15) hSandHi c'
        _ = volume (ellipsoid ((1 + 5 / 4 * η) • Aex) cex) := htrans
        _ = ENNReal.ofReal ((Real.sqrt (1 + 5 / 4 * η)) ^ n) * volume (ellipsoid Aex cex) :=
            volume_ellipsoid_smul hAexPos h15 cex
    have hsqrtLe : Real.sqrt (1 + 5 / 4 * η) ≤ Real.exp (5 / 8 * η) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (5 / 8 * η) = 5 / 4 * η := by push_cast; ring
      rw [harg]
      linarith [Real.add_one_le_exp (5 / 4 * η)]
    have hpowLe : (Real.sqrt (1 + 5 / 4 * η)) ^ n ≤ Real.exp (1 / (4 * ((n : ℝ) + 1))) := by
      calc (Real.sqrt (1 + 5 / 4 * η)) ^ n
          ≤ (Real.exp (5 / 8 * η)) ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtLe n
        _ = Real.exp ((n : ℝ) * (5 / 8 * η)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / (4 * ((n : ℝ) + 1))) := by
            refine Real.exp_le_exp.mpr ?_
            have hEq : (n : ℝ) * (5 / 8 * η) = 5 / (32 * ((n : ℝ) + 1)) := by
              rw [hηDef]; field_simp; ring
            rw [hEq]
            have hpos : 0 < (n : ℝ) + 1 := by positivity
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hCut := volume_ellipsoid_centralCut_lt hA ha c
    rw [Fintype.card_fin] at hCut
    have hVol2 : volume (ellipsoid A' c') <
        ENNReal.ofReal ((Real.sqrt (1 + 5 / 4 * η)) ^ n) *
          (ENNReal.ofReal (Real.exp (-1 / (2 * ((n : ℝ) + 1)))) * volume (ellipsoid A c)) := by
      refine hVol1.trans_lt ?_
      rw [mul_comm (ENNReal.ofReal _), mul_comm (ENNReal.ofReal _)]
      exact ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr (pow_pos (Real.sqrt_pos.mpr h15) n)).ne'
        ENNReal.ofReal_ne_top hCut
    refine hVol2.trans_le ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) n)]
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal ?_
    calc (Real.sqrt (1 + 5 / 4 * η)) ^ n * Real.exp (-1 / (2 * ((n : ℝ) + 1)))
        ≤ Real.exp (1 / (4 * ((n : ℝ) + 1))) * Real.exp (-1 / (2 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hpowLe (Real.exp_pos _).le
      _ = Real.exp (-1 / (4 * ((n : ℝ) + 1))) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
  exact ⟨hA'Pos, hA'LoLam, hA'HiLam, hCont, hVol⟩

/-! ### Perturbed Polytope `P_ε` and Exact Ball Sandwich -/

/-- The perturbed bounded polytope
`P_ε(C) = {x ∈ ℝ^n | A x ≤ b + 2^(-q) 1 ∧ x ⬝ᵥ x ≤ R^2}`. -/
@[expose] def perturbedPolytope (C : List LinearInequality) : Set (Fin (lpDim C) → ℝ) :=
  let n := lpDim C
  let S := lpBitSize C
  let Qpow : ℝ := ((2 ^ lpQExp S : ℕ) : ℝ)
  let R : ℝ := ((2 ^ lpRExp S : ℕ) : ℝ)
  {x | (∀ i : Fin C.length,
          ((matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (rhs C i : ℝ) + Qpow⁻¹) ∧
        x ⬝ᵥ x ≤ R ^ 2}

/-- If `C ∉ LPFeasibility`, no real vector satisfies even the `2^(-q)`-perturbed constraints. -/
theorem no_perturbed_sol_of_not_mem {C : List LinearInequality}
    (hnot : C ∉ LPFeasibility) (x : Fin (lpDim C) → ℝ) :
    ∃ i : Fin C.length,
      (rhs C i : ℝ) + (((2 ^ lpQExp (lpBitSize C) : ℕ) : ℝ))⁻¹ <
        ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x) i := by
  by_contra h
  push Not at h
  have hS1 : 1 ≤ lpBitSize C := one_le_lpBitSize C
  have hlenS : C.length < lpBitSize C := length_lt_lpBitSize C
  have hdimS : lpDim C ≤ lpBitSize C := lpDim_le_lpBitSize C
  have hMatBnd := abs_matrix_le_lpBitSize C (lpDim C)
  have hRhsBnd := abs_rhs_le_lpBitSize C
  generalize hS_eq : lpBitSize C = S at h hS1 hlenS hdimS hMatBnd hRhsBnd
  have hnoQ : ¬∃ xQ : Fin (lpDim C) → ℚ,
      (matrix C (lpDim C)).map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤ fun i => (rhs C i : ℚ) := fun hx =>
    hnot ((mem_iff_exists_mulVec_le fun _ hc => coeffs_length_le_lpDim hc).mpr hx)
  obtain ⟨y, hy, hyA, hyb, hyN⟩ :=
    exists_int_farkas_certificate hMatBnd hRhsBnd hnoQ
  simp only [Fintype.card_fin] at hyN
  have hN : C.length.factorial * ((lpDim C + 1) * (2 ^ S + 1) ^ 2 + 1) ^ C.length ≤ 2 ^ lpE S :=
    factorial_mul_pow_le_two_pow hS1 (by omega) (by omega)
  have hyLe : ∀ i : Fin C.length, (y i : ℝ) ≤ ((2 ^ lpE S : ℕ) : ℝ) := fun i => by
    have h1 : y i ≤ ((2 ^ lpE S : ℕ) : ℤ) := (hyN i).trans (Int.ofNat_le.mpr hN)
    exact_mod_cast h1
  let yR : Fin C.length → ℝ := fun i => (y i : ℝ)
  have hyRnn : ∀ i, 0 ≤ yR i := fun i => Int.cast_nonneg (by simpa using hy i)
  have h0 : yR ⬝ᵥ ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    have hzero : yR ᵥ* (matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have hj := congrFun hyA j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply] at hj ⊢
      have : ((∑ i : Fin C.length, y i * matrix C (lpDim C) i j : ℤ) : ℝ) = 0 := by
        exact_mod_cast hj
      simpa only [Int.cast_sum, Int.cast_mul] using this
    rw [hzero, zero_dotProduct]
  have hle : yR ⬝ᵥ ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
      ((y ⬝ᵥ rhs C : ℤ) : ℝ) + (∑ i : Fin C.length, yR i) * (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹ := by
    have h1 : yR ⬝ᵥ ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
        ∑ i : Fin C.length, yR i * ((rhs C i : ℝ) + (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hyRnn i)
    have h2 : ∑ i : Fin C.length, yR i * ((rhs C i : ℝ) + (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹) =
        ((y ⬝ᵥ rhs C : ℤ) : ℝ) + (∑ i : Fin C.length, yR i) * (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      simp only [dotProduct, yR, Int.cast_sum, Int.cast_mul]
    exact h1.trans_eq h2
  have hyb1 : ((y ⬝ᵥ rhs C : ℤ) : ℝ) ≤ -1 := by
    have : y ⬝ᵥ rhs C ≤ -1 := by omega
    exact_mod_cast this
  have hysum : ∑ i : Fin C.length, yR i ≤ ((2 ^ (lpE S + S) : ℕ) : ℝ) := by
    calc ∑ i : Fin C.length, yR i
        ≤ ∑ _i : Fin C.length, ((2 ^ lpE S : ℕ) : ℝ) := Finset.sum_le_sum fun i _ => hyLe i
      _ = (C.length : ℝ) * ((2 ^ lpE S : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((2 ^ S : ℕ) : ℝ) * ((2 ^ lpE S : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact Nat.cast_le.mpr (hlenS.le.trans Nat.lt_two_pow_self.le)
      _ = ((2 ^ (lpE S + S) : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, mul_comm, ← pow_add]
  have hQpos : (0 : ℝ) < ((2 ^ lpQExp S : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hfrac : (∑ i : Fin C.length, yR i) * (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
    have hqeq : ((2 ^ lpQExp S : ℕ) : ℝ) = 2 * ((2 ^ (lpE S + S) : ℕ) : ℝ) := by
      have : 2 ^ lpQExp S = 2 * 2 ^ (lpE S + S) := by dsimp [lpQExp]; rw [pow_succ']
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    rw [← div_eq_mul_inv, div_le_iff₀ hQpos, hqeq]
    linarith
  linarith

/-- If `C ∈ LPFeasibility`, then `perturbedPolytope C` contains a Euclidean ball of radius
`r = 2^(-lpSmallRExp S)` and lies inside `ellipsoid (R^2 • 1) 0`. -/
theorem perturbedPolytope_ball_sandwich {C : List LinearInequality}
    (hmem : C ∈ LPFeasibility) :
    let S := lpBitSize C
    let r : ℝ := (((2 ^ lpSmallRExp S : ℕ) : ℝ))⁻¹
    let R : ℝ := ((2 ^ lpRExp S : ℕ) : ℝ)
    (∃ x₀ : Fin (lpDim C) → ℝ,
      ellipsoid ((r ^ 2) • (1 : Matrix _ _ ℝ)) x₀ ⊆ perturbedPolytope C) ∧
      perturbedPolytope C ⊆ ellipsoid ((R ^ 2) • (1 : Matrix _ _ ℝ)) 0 := by
  have hS1 : 1 ≤ lpBitSize C := one_le_lpBitSize C
  have hlenS : C.length < lpBitSize C := length_lt_lpBitSize C
  have hdimS : lpDim C ≤ lpBitSize C := lpDim_le_lpBitSize C
  have hMatBnd := abs_matrix_le_lpBitSize C (lpDim C)
  have hRhsBnd := abs_rhs_le_lpBitSize C
  dsimp only [perturbedPolytope]
  generalize hS_eq : lpBitSize C = S at hS1 hlenS hdimS hMatBnd hRhsBnd ⊢
  set r : ℝ := (((2 ^ lpSmallRExp S : ℕ) : ℝ))⁻¹
  set R : ℝ := ((2 ^ lpRExp S : ℕ) : ℝ)
  have hrPos : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos _))
  have hRPos : 0 < R := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  constructor
  · obtain ⟨xQ, hxQ⟩ := (mem_iff_exists_mulVec_le fun _ hc => coeffs_length_le_lpDim hc).mp hmem
    obtain ⟨d0, p, hd0, hAp, _, hpN⟩ := exists_int_mulVec_le hMatBnd hRhsBnd hxQ
    simp only [Fintype.card_fin] at hpN
    have hN : (2 * lpDim C + C.length).factorial *
        (C.length * (2 ^ S + 1) ^ 2 + 1) ^ (2 * lpDim C + C.length) ≤ 2 ^ lpE S :=
      factorial_mul_pow_le_two_pow hS1 (by omega) (by omega)
    let x₀ : Fin (lpDim C) → ℝ := fun j => (p j : ℝ) / (d0 : ℝ)
    have hd0R : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ d0 by omega)
    have hx₀Bound : ∀ j : Fin (lpDim C), |x₀ j| ≤ ((2 ^ lpE S : ℕ) : ℝ) := fun j => by
      dsimp [x₀]
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (d0 : ℝ)), div_le_iff₀ (by linarith)]
      have hpj : |(p j : ℝ)| ≤ ((2 ^ lpE S : ℕ) : ℝ) := by
        have h1 : |p j| ≤ ((2 ^ lpE S : ℕ) : ℤ) := (hpN j).trans (Int.ofNat_le.mpr hN)
        exact_mod_cast h1
      have hnn : (0 : ℝ) ≤ ((2 ^ lpE S : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hpj, hd0R, hnn]
    have hx₀Feas : ∀ i : Fin C.length,
        ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i ≤ (rhs C i : ℝ) := fun i => by
      have hi := hAp i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      have hiR : (∑ j : Fin (lpDim C), (matrix C (lpDim C) i j : ℝ) * (p j : ℝ)) ≤
          (d0 : ℝ) * (rhs C i : ℝ) := by
        have : ((∑ j : Fin (lpDim C), matrix C (lpDim C) i j * p j : ℤ) : ℝ) ≤
            ((d0 * rhs C i : ℤ) : ℝ) := by exact_mod_cast hi
        simpa only [Int.cast_sum, Int.cast_mul] using this
      simp only [mulVec, dotProduct, map_apply, x₀]
      have hsum : ∑ j : Fin (lpDim C), (matrix C (lpDim C) i j : ℝ) * ((p j : ℝ) / (d0 : ℝ)) =
          (∑ j : Fin (lpDim C), (matrix C (lpDim C) i j : ℝ) * (p j : ℝ)) / (d0 : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, div_le_iff₀ (by linarith)]
      linarith
    refine ⟨x₀, fun x hx => ?_⟩
    rw [ellipsoid_sq_smul_one hrPos.ne'] at hx
    have hdiff : ∀ j : Fin (lpDim C), |x j - x₀ j| ≤ r := fun j => by
      have hsq : (x j - x₀ j) ^ 2 ≤ r ^ 2 := by
        have hle : (x j - x₀ j) * (x j - x₀ j) ≤ (x - x₀) ⬝ᵥ (x - x₀) :=
          Finset.single_le_sum (f := fun k => (x k - x₀ k) * (x k - x₀ k))
            (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
        rw [sq]; exact hle.trans hx
      have := sq_le_sq.mp hsq
      rwa [abs_of_nonneg hrPos.le] at this
    refine ⟨fun i => ?_, ?_⟩
    · have hsplit : ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x) i =
          ((matrix C (lpDim C)).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i +
            ∑ j : Fin (lpDim C), (matrix C (lpDim C) i j : ℝ) * (x j - x₀ j) := by
        simp only [mulVec, dotProduct, map_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hdev : ∑ j : Fin (lpDim C), (matrix C (lpDim C) i j : ℝ) * (x j - x₀ j) ≤
          (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹ := by
        calc ∑ j : Fin (lpDim C), (matrix C (lpDim C) i j : ℝ) * (x j - x₀ j)
            ≤ ∑ j : Fin (lpDim C), |(matrix C (lpDim C) i j : ℝ) * (x j - x₀ j)| :=
              Finset.sum_le_sum fun j _ => le_abs_self _
          _ ≤ ∑ _j : Fin (lpDim C), ((2 ^ S : ℕ) : ℝ) * r := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              have hAij : |(matrix C (lpDim C) i j : ℝ)| ≤ ((2 ^ S : ℕ) : ℝ) := by
                exact_mod_cast hMatBnd i j
              exact mul_le_mul hAij (hdiff j) (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (lpDim C : ℝ) * ((2 ^ S : ℕ) : ℝ) * r := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          _ ≤ ((2 ^ S : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) * r := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hrPos.le
              exact Nat.cast_le.mpr (hdimS.trans Nat.lt_two_pow_self.le)
          _ ≤ (((2 ^ lpQExp S : ℕ) : ℝ))⁻¹ := by
              have hpow : (2 ^ S) * (2 ^ S) * (2 ^ lpQExp S) ≤ 2 ^ lpSmallRExp S := by
                dsimp [lpSmallRExp]
                rw [← pow_add, ← pow_add]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              have hpowR : ((2 ^ S : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) * ((2 ^ lpQExp S : ℕ) : ℝ) ≤
                  ((2 ^ lpSmallRExp S : ℕ) : ℝ) := by exact_mod_cast hpow
              have hrDenPos : (0 : ℝ) < ((2 ^ lpSmallRExp S : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.two_pow_pos _)
              have hqPos : (0 : ℝ) < ((2 ^ lpQExp S : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.two_pow_pos _)
              dsimp [r]
              rw [← div_eq_mul_inv, div_le_iff₀ hrDenPos, inv_mul_eq_div, le_div_iff₀ hqPos]
              exact hpowR
      linarith [hx₀Feas i]
    · have hrLe1 : r ≤ 1 :=
        inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Nat.one_le_two_pow)
      have hxAbs : ∀ j : Fin (lpDim C), |x j| ≤ ((2 ^ (lpE S + 1) : ℕ) : ℝ) := fun j => by
        have h1 : |x j| ≤ |x₀ j| + |x j - x₀ j| := by
          have := abs_add_le (x₀ j) (x j - x₀ j)
          simpa using this
        have h2 : ((2 ^ lpE S : ℕ) : ℝ) + 1 ≤ ((2 ^ (lpE S + 1) : ℕ) : ℝ) := by
          have : 2 ^ lpE S + 1 ≤ 2 ^ (lpE S + 1) := by
            have := Nat.one_le_two_pow (n := lpE S)
            rw [pow_succ]; omega
          exact_mod_cast this
        linarith [hx₀Bound j, hdiff j]
      calc x ⬝ᵥ x = ∑ j : Fin (lpDim C), (x j) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _j : Fin (lpDim C), ((2 ^ (lpE S + 1) : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hxAbs j) 2
        _ = (lpDim C : ℝ) * ((2 ^ (lpE S + 1) : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((2 ^ S : ℕ) : ℝ) * ((2 ^ (lpE S + 1) : ℕ) : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact Nat.cast_le.mpr (hdimS.trans Nat.lt_two_pow_self.le)
        _ ≤ R ^ 2 := by
            have hnat : 2 ^ S * (2 ^ (lpE S + 1)) ^ 2 ≤ (2 ^ lpRExp S) ^ 2 := by
              dsimp [lpRExp]
              rw [← pow_mul, ← pow_mul, ← pow_add]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
            dsimp [R]
            exact_mod_cast hnat
  · intro x hx
    rw [ellipsoid_sq_smul_one hRPos.ne']
    simpa only [Set.mem_ofPred_eq, sub_zero] using hx.2

end Papers.arxiv_1804_10985

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Galvin, "An elementary proof of an
   isoperimetric inequality for paths with finite $p$-variation", arXiv:1801.00303v1,
   https://arxiv.org/abs/1801.00303. Original paper copyright (c) 2016-2018 George Galvin
   (August 2016 manuscript, submitted 2017-12-31), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Planar Euclidean Carrier, Strict Partitions, and Polygonal Interpolation

Canonical planar Euclidean carrier `EuclideanSpace ℝ (Fin 2)` with complex isometry and Lebesgue
double-integral bridges, strict partitions `StrictPartition T` of `[0, T]`, interior node erasure,
neighbor index selectors, polygonal interpolation `StrictPartition.interp`, and uniform partitions
`uniformStrictPartition`, formalized from George Galvin, *An elementary proof of an isoperimetric
inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1801_00303.planeVec`, `Papers.arxiv_1801_00303.planeEquivComplex`,
  `Papers.arxiv_1801_00303.measurePreserving_planeEquivComplex`,
  `Papers.arxiv_1801_00303.measurePreserving_planeVecProd`,
  `Papers.arxiv_1801_00303.integral_plane_eq_double_integral`,
  `Papers.arxiv_1801_00303.lintegral_plane_eq_double_lintegral`: coordinate constructors, linear
  isometry equivalence with `ℂ`, Lebesgue measure preservation, and Fubini/Tonelli double-integral
  bridges on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_1801_00303.StrictPartition`,
  `Papers.arxiv_1801_00303.StrictPartition.eraseInterior`,
  `Papers.arxiv_1801_00303.StrictPartition.leftIdx`,
  `Papers.arxiv_1801_00303.StrictPartition.midIdx`,
  `Papers.arxiv_1801_00303.StrictPartition.rightIdx`,
  `Papers.arxiv_1801_00303.StrictPartition.interp`,
  `Papers.arxiv_1801_00303.uniformStrictPartition`: strict partitions of `[0, T]`, interior node
  removal, consecutive vertex indices, polygonal interpolation, and uniform grids on `[0, 1]`.

## Source correspondence

Corresponds to Definitions 2.1, 2.2, and 3.1 of `arXiv:1801.00303v1`:
- Definition 2.1 (`GalvinWindingNumber.tex` lines 81–83): `StrictPartition`.
- Definition 2.2 (`GalvinWindingNumber.tex` lines 86–92): `StrictPartition.interp`,
  `StrictPartition.interp_eq_of_mem_Icc`.
- Definition 3.1 (`GalvinWindingNumber.tex` lines 379–381): `uniformStrictPartition`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1801_00303

/-! ### 1. Planar Euclidean carrier, complex isometry, and Lebesgue measure bridges -/

/-- Constructs the planar Euclidean vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Explicit unfolding of `planeVec`. -/
theorem planeVec_def (x y : ℝ) : planeVec x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `planeVec x y`. -/
@[simp, grind =] theorem planeVec_zero (x y : ℝ) : planeVec x y 0 = x := by rfl

/-- Second coordinate of `planeVec x y`. -/
@[simp, grind =] theorem planeVec_one (x y : ℝ) : planeVec x y 1 = y := by rfl

/-- Origin identity `planeVec 0 0 = 0`. -/
@[simp, grind =]
theorem planeVec_zero_zero : planeVec 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Coordinatewise addition of planar vectors. -/
@[simp, grind =]
theorem planeVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planeVec x₁ y₁ + planeVec x₂ y₂ = planeVec (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise subtraction of planar vectors. -/
@[simp, grind =]
theorem planeVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planeVec x₁ y₁ - planeVec x₂ y₂ = planeVec (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise negation of a planar vector. -/
@[simp, grind =]
theorem planeVec_neg (x y : ℝ) : -planeVec x y = planeVec (-x) (-y) := by
  ext i; fin_cases i <;> rfl

/-- Scalar multiplication on `planeVec`. -/
@[simp, grind =]
theorem planeVec_smul (c x y : ℝ) : c • planeVec x y = planeVec (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

/-- Injectivity characterization of `planeVec`. -/
@[simp]
theorem planeVec_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planeVec x₁ y₁ = planeVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
  · simpa only [planeVec_zero] using congr_fun (congrArg WithLp.ofLp h) 0
  · simpa only [planeVec_one] using congr_fun (congrArg WithLp.ofLp h) 1

/-- Every vector `v : EuclideanSpace ℝ (Fin 2)` equals `planeVec (v 0) (v 1)`. -/
theorem planeVec_coords (v : EuclideanSpace ℝ (Fin 2)) : v = planeVec (v 0) (v 1) := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `planeVec x y`. -/
theorem norm_planeVec_sq (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [planeVec_zero, planeVec_one, Real.norm_eq_abs, sq_abs]

/-- Euclidean $L^2$ norm of `planeVec x y`. -/
theorem norm_planeVec (x y : ℝ) : ‖planeVec x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [planeVec_zero, planeVec_one, Real.norm_eq_abs, sq_abs]

/-- Canonical `ℝ`-linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending
`planeVec x y` to `x + y * I`. -/
noncomputable def planeEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Explicit unfolding of `planeEquivComplex`. -/
theorem planeEquivComplex_def :
    planeEquivComplex = Complex.orthonormalBasisOneI.repr.symm := by rfl

/-- Formula for `planeEquivComplex v` in terms of coordinates `v 0` and `v 1`. -/
theorem planeEquivComplex_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeEquivComplex v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

/-- Image of `planeVec x y` under `planeEquivComplex`. -/
@[simp, grind =]
theorem planeEquivComplex_planeVec (x y : ℝ) :
    planeEquivComplex (planeVec x y) = (x : ℂ) + (y : ℂ) * Complex.I := by
  rw [planeEquivComplex_apply, planeVec_zero, planeVec_one]

/-- Real part of `planeEquivComplex v`. -/
@[simp, grind =]
theorem planeEquivComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (planeEquivComplex v).re = v 0 := by
  rw [planeEquivComplex_apply]; simp

/-- Imaginary part of `planeEquivComplex v`. -/
@[simp, grind =]
theorem planeEquivComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (planeEquivComplex v).im = v 1 := by
  rw [planeEquivComplex_apply]; simp

/-- Inverse of `planeEquivComplex` expressed via `planeVec`. -/
@[simp, grind =]
theorem planeEquivComplex_symm_apply (z : ℂ) :
    planeEquivComplex.symm z = planeVec z.re z.im := by
  apply planeEquivComplex.injective
  rw [LinearIsometryEquiv.apply_symm_apply, planeEquivComplex_planeVec, Complex.re_add_im]

/-- Continuity of `(x, y) ↦ planeVec x y` from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planeVec_uncurry : Continuous (fun p : ℝ × ℝ ↦ planeVec p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ planeVec p.1 p.2) =
      fun p ↦ planeEquivComplex.symm ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    funext p; rw [planeEquivComplex_symm_apply]; simp
  rw [heq]; fun_prop

/-- `planeEquivComplex` preserves two-dimensional Lebesgue measure `volume`. -/
theorem measurePreserving_planeEquivComplex :
    MeasurePreserving planeEquivComplex volume volume :=
  planeEquivComplex.measurePreserving

private noncomputable def planeVecMeasurableEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  Complex.measurableEquivRealProd.symm.trans
    planeEquivComplex.symm.toHomeomorph.toMeasurableEquiv

private lemma planeVecMeasurableEquiv_apply (p : ℝ × ℝ) :
    planeVecMeasurableEquiv p = planeVec p.1 p.2 := by
  simp [planeVecMeasurableEquiv]

private lemma measurePreserving_planeVecMeasurableEquiv :
    MeasurePreserving planeVecMeasurableEquiv volume volume :=
  planeEquivComplex.symm.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm

/-- The coordinate map `(x, y) ↦ planeVec x y` from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`
preserves Lebesgue measure `volume`. -/
theorem measurePreserving_planeVecProd :
    MeasurePreserving (fun p : ℝ × ℝ ↦ planeVec p.1 p.2) volume volume := by
  simpa only [show (planeVecMeasurableEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ planeVec p.1 p.2 from funext planeVecMeasurableEquiv_apply] using
    measurePreserving_planeVecMeasurableEquiv

/-- Pullback integrability characterization along `(x, y) ↦ planeVec x y`. -/
@[simp]
theorem integrable_planeVecProd_iff {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} :
    Integrable (fun p : ℝ × ℝ ↦ f (planeVec p.1 p.2)) volume ↔ Integrable f volume := by
  simpa only [Function.comp_def, planeVecMeasurableEquiv_apply] using
    measurePreserving_planeVecMeasurableEquiv.integrable_comp_emb
      planeVecMeasurableEquiv.measurableEmbedding (g := f)

/-- Fubini double-integral identity for the Lebesgue integral on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_plane_eq_double_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f volume) :
    ∫ z : EuclideanSpace ℝ (Fin 2), f z = ∫ x : ℝ, ∫ y : ℝ, f (planeVec x y) := by
  have hcomp : ∫ z, f z = ∫ p : ℝ × ℝ, f (planeVec p.1 p.2) := by
    simpa only [planeVecMeasurableEquiv_apply] using
      (measurePreserving_planeVecMeasurableEquiv.integral_comp
        planeVecMeasurableEquiv.measurableEmbedding f).symm
  have hint : Integrable (fun p : ℝ × ℝ ↦ f (planeVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_planeVecProd_iff.mpr hf
  rw [hcomp, Measure.volume_eq_prod, integral_prod _ hint]

/-- Tonelli double-lintegral identity on `EuclideanSpace ℝ (Fin 2)` for `AEMeasurable` functions. -/
theorem lintegral_plane_eq_double_lintegral {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 2), f z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (planeVec x y) := by
  have hcomp : ∫⁻ z, f z = ∫⁻ p : ℝ × ℝ, f (planeVec p.1 p.2) := by
    simpa only [planeVecMeasurableEquiv_apply] using
      (measurePreserving_planeVecMeasurableEquiv.lintegral_comp_emb
        planeVecMeasurableEquiv.measurableEmbedding f).symm
  have hae : AEMeasurable (fun p : ℝ × ℝ ↦ f (planeVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hf.comp_quasiMeasurePreserving measurePreserving_planeVecProd.quasiMeasurePreserving
  rw [hcomp, Measure.volume_eq_prod, lintegral_prod _ hae]

/-! ### 2. Strict partitions, interior node removal, polygonal interpolation, and uniform grids -/

/-- A strict partition `P = (t_0 < t_1 < … < t_r)` of `[0, T]` with `0 < r`, `t_0 = 0`, and
`t_r = T`. -/
@[ext]
structure StrictPartition (T : ℝ) where
  /-- Number of subintervals in the strict partition. -/
  r : ℕ
  /-- Every strict partition has at least one subinterval (`0 < r`). -/
  hr : 0 < r
  /-- Strictly increasing node family `t_0 < t_1 < … < t_r`. -/
  pts : Fin (r + 1) → ℝ
  /-- Strict monotonicity of `pts`. -/
  strictMono : StrictMono pts
  /-- Left endpoint condition `pts 0 = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint condition `pts (Fin.last r) = T`. -/
  pts_last : pts (Fin.last r) = T

namespace StrictPartition

attribute [simp, grind =] pts_zero pts_last

section Structure
variable {T : ℝ}

/-- Extensionality of `StrictPartition T` via equality of cell counts and cast node values. -/
theorem ext_of_pts {P Q : StrictPartition T} (hr : P.r = Q.r)
    (hpts : ∀ i : Fin (P.r + 1), P.pts i = Q.pts (i.cast (congrArg (· + 1) hr))) : P = Q := by
  cases P with | mk rP hrP ptsP smP zP lP =>
  cases Q with | mk rQ hrQ ptsQ smQ zQ lQ =>
  dsimp only at hr hpts; subst hr; congr; funext i; exact hpts i

/-- Existence of a `StrictPartition T` implies `0 < T`. -/
theorem pos_T (P : StrictPartition T) : 0 < T := by
  have hlt : (0 : Fin (P.r + 1)) < Fin.last P.r := Fin.pos_iff_ne_zero.mpr (by simp [P.hr.ne'])
  simpa only [P.pts_zero, P.pts_last] using P.strictMono hlt

/-- Existence of a `StrictPartition T` implies `0 ≤ T`. -/
theorem nonneg_T (P : StrictPartition T) : 0 ≤ T := P.pos_T.le

/-- The trivial one-cell strict partition `(0 < T)` of `[0, T]` when `0 < T`. -/
@[expose]
def single (hT : 0 < T) : StrictPartition T where
  r := 1
  hr := zero_lt_one
  pts := ![0, T]
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  pts_zero := rfl
  pts_last := rfl

/-- Cell count of `StrictPartition.single`. -/
@[simp, grind =] theorem single_r (hT : 0 < T) : (single hT).r = 1 := rfl

/-- Underlying `IntervalSubdivision 0 T` of a `StrictPartition T`. -/
@[expose]
def toIntervalSubdivision (P : StrictPartition T) : IntervalSubdivision 0 T where
  n := P.r
  hn := P.hr
  pts := P.pts
  monotone := P.strictMono.monotone
  pts_zero := P.pts_zero
  pts_last := P.pts_last

/-- Explicit unfolding of `StrictPartition.toIntervalSubdivision`. -/
theorem toIntervalSubdivision_def (P : StrictPartition T) :
    P.toIntervalSubdivision =
      ⟨P.r, P.hr, P.pts, P.strictMono.monotone, P.pts_zero, P.pts_last⟩ := rfl

/-- Cell count of `P.toIntervalSubdivision`. -/
@[simp, grind =]
theorem toIntervalSubdivision_n (P : StrictPartition T) : P.toIntervalSubdivision.n = P.r := rfl

/-- Node map of `P.toIntervalSubdivision`. -/
@[simp, grind =]
theorem toIntervalSubdivision_pts (P : StrictPartition T) :
    P.toIntervalSubdivision.pts = P.pts := rfl

/-- Every node of `P : StrictPartition T` lies in `Set.Icc 0 T`. -/
theorem pts_mem_Icc (P : StrictPartition T) (i : Fin (P.r + 1)) : P.pts i ∈ Icc 0 T :=
  P.toIntervalSubdivision.pts_mem_Icc i

/-- Consecutive nodes of a strict partition satisfy `P.pts i.castSucc < P.pts i.succ`. -/
theorem pts_castSucc_lt_succ (P : StrictPartition T) (i : Fin P.r) :
    P.pts i.castSucc < P.pts i.succ :=
  P.strictMono i.castSucc_lt_succ

/-- Every subinterval length `P.pts i.succ - P.pts i.castSucc` of a strict partition is positive. -/
theorem sub_pos_pts (P : StrictPartition T) (i : Fin P.r) :
    0 < P.pts i.succ - P.pts i.castSucc :=
  sub_pos.mpr (P.pts_castSucc_lt_succ i)

/-- Removes the `(j + 1)`-th node (an interior partition point, for `j : Fin (P.r - 1)` when
`2 ≤ P.r`) from `P : StrictPartition T`, yielding a strict partition with `P.r - 1` cells. -/
@[expose]
def eraseInterior (P : StrictPartition T) (h2 : 2 ≤ P.r) (j : Fin (P.r - 1)) :
    StrictPartition T where
  r := P.r - 1
  hr := by omega
  pts i := P.pts ((⟨(j : ℕ) + 1, by omega⟩ : Fin (P.r + 1)).succAbove (i.cast (by omega)))
  strictMono a b hab := P.strictMono (Fin.succAbove_lt_succAbove_iff.mpr (by simpa using hab))
  pts_zero := by
    let idx : Fin (P.r + 1) := ⟨(j : ℕ) + 1, by omega⟩
    let z₀ : Fin P.r := (0 : Fin ((P.r - 1) + 1)).cast (by omega)
    have hlt : z₀.castSucc < idx := Fin.lt_def.mpr (Nat.succ_pos j)
    change P.pts (idx.succAbove z₀) = 0
    rw [Fin.succAbove_of_castSucc_lt idx z₀ hlt]
    exact P.pts_zero
  pts_last := by
    let idx : Fin (P.r + 1) := ⟨(j : ℕ) + 1, by omega⟩
    let l : Fin P.r := (Fin.last (P.r - 1)).cast (by omega)
    have hle : idx ≤ l.castSucc := Fin.le_def.mpr (by dsimp [idx, l]; omega)
    change P.pts (idx.succAbove l) = T
    rw [Fin.succAbove_of_le_castSucc idx l hle]
    have hl : l.succ = Fin.last P.r := Fin.ext (by dsimp [l]; omega)
    rw [hl, P.pts_last]

/-- Explicit unfolding of `StrictPartition.eraseInterior`. -/
theorem eraseInterior_def (P : StrictPartition T) (h2 : 2 ≤ P.r) (j : Fin (P.r - 1)) :
    (P.eraseInterior h2 j).pts = fun i : Fin ((P.r - 1) + 1) ↦
      P.pts ((⟨(j : ℕ) + 1, by omega⟩ : Fin (P.r + 1)).succAbove (i.cast (by omega))) := rfl

/-- Cell count after erasing one interior partition point. -/
@[simp, grind =]
theorem eraseInterior_r (P : StrictPartition T) (h2 : 2 ≤ P.r) (j : Fin (P.r - 1)) :
    (P.eraseInterior h2 j).r = P.r - 1 := rfl

/-- Nodes at index `i ≤ j` are unchanged when erasing interior node `j + 1`. -/
@[simp, grind =]
theorem eraseInterior_pts_of_le (P : StrictPartition T) (h2 : 2 ≤ P.r) (j : Fin (P.r - 1))
    (i : Fin ((P.r - 1) + 1)) (hi : (i : ℕ) ≤ (j : ℕ)) :
    (P.eraseInterior h2 j).pts i = P.pts ⟨i, by omega⟩ := by
  let idx : Fin (P.r + 1) := ⟨(j : ℕ) + 1, by omega⟩
  let i' : Fin P.r := i.cast (by omega)
  have hlt : i'.castSucc < idx := Fin.lt_def.mpr (by dsimp [i', idx]; omega)
  change P.pts (idx.succAbove i') = P.pts ⟨i, by omega⟩
  rw [Fin.succAbove_of_castSucc_lt idx i' hlt]; rfl

/-- Nodes at index `j < i` shift up by `1` when erasing interior node `j + 1`. -/
@[simp, grind =]
theorem eraseInterior_pts_of_gt (P : StrictPartition T) (h2 : 2 ≤ P.r) (j : Fin (P.r - 1))
    (i : Fin ((P.r - 1) + 1)) (hi : (j : ℕ) < (i : ℕ)) :
    (P.eraseInterior h2 j).pts i = P.pts ⟨(i : ℕ) + 1, by omega⟩ := by
  let idx : Fin (P.r + 1) := ⟨(j : ℕ) + 1, by omega⟩
  let i' : Fin P.r := i.cast (by omega)
  have hle : idx ≤ i'.castSucc := Fin.le_def.mpr (by dsimp [i', idx]; omega)
  change P.pts (idx.succAbove i') = P.pts ⟨(i : ℕ) + 1, by omega⟩
  rw [Fin.succAbove_of_le_castSucc idx i' hle]; rfl

/-- Left neighbor index `⟨j, _⟩ : Fin (P.r + 1)` of the `(j + 1)`-th interior node. -/
@[expose]
def leftIdx (P : StrictPartition T) (j : Fin (P.r - 1)) : Fin (P.r + 1) :=
  ⟨j, by omega⟩

/-- Middle (erased) interior node index `⟨j + 1, _⟩ : Fin (P.r + 1)`. -/
@[expose]
def midIdx (P : StrictPartition T) (j : Fin (P.r - 1)) : Fin (P.r + 1) :=
  ⟨(j : ℕ) + 1, by omega⟩

/-- Right neighbor index `⟨j + 2, _⟩ : Fin (P.r + 1)` of the `(j + 1)`-th interior node. -/
@[expose]
def rightIdx (P : StrictPartition T) (j : Fin (P.r - 1)) : Fin (P.r + 1) :=
  ⟨(j : ℕ) + 2, by omega⟩

/-- Natural number value of `P.leftIdx j`. -/
@[simp, grind =]
theorem val_leftIdx (P : StrictPartition T) (j : Fin (P.r - 1)) : (P.leftIdx j : ℕ) = j := rfl

/-- Natural number value of `P.midIdx j`. -/
@[simp, grind =]
theorem val_midIdx (P : StrictPartition T) (j : Fin (P.r - 1)) :
    (P.midIdx j : ℕ) = (j : ℕ) + 1 := rfl

/-- Natural number value of `P.rightIdx j`. -/
@[simp, grind =]
theorem val_rightIdx (P : StrictPartition T) (j : Fin (P.r - 1)) :
    (P.rightIdx j : ℕ) = (j : ℕ) + 2 := rfl

/-- Strict ordering `P.pts (P.leftIdx j) < P.pts (P.midIdx j)` of partition nodes. -/
theorem pts_leftIdx_lt_midIdx (P : StrictPartition T) (j : Fin (P.r - 1)) :
    P.pts (P.leftIdx j) < P.pts (P.midIdx j) :=
  P.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j))

/-- Strict ordering `P.pts (P.midIdx j) < P.pts (P.rightIdx j)` of partition nodes. -/
theorem pts_midIdx_lt_rightIdx (P : StrictPartition T) (j : Fin (P.r - 1)) :
    P.pts (P.midIdx j) < P.pts (P.rightIdx j) :=
  P.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self ((j : ℕ) + 1)))

/-- Strict ordering `P.pts (P.leftIdx j) < P.pts (P.rightIdx j)` of partition nodes. -/
theorem pts_leftIdx_lt_rightIdx (P : StrictPartition T) (j : Fin (P.r - 1)) :
    P.pts (P.leftIdx j) < P.pts (P.rightIdx j) :=
  (P.pts_leftIdx_lt_midIdx j).trans (P.pts_midIdx_lt_rightIdx j)

/-! ### Polygonal interpolation over strict partitions -/

/-- Polygonal (piecewise linear) interpolation `γ^P : ℝ → EuclideanSpace ℝ (Fin 2)` of `γ` along a
strict partition `P : StrictPartition T`. -/
noncomputable def interp (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  P.toIntervalSubdivision.piecewiseLinear γ

/-- Explicit unfolding of `StrictPartition.interp`. -/
theorem interp_def (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    P.interp γ = P.toIntervalSubdivision.piecewiseLinear γ := by rfl

/-- Nodal agreement of `P.interp γ` with `γ`. -/
@[simp, grind =]
theorem interp_pts (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (i : Fin (P.r + 1)) : P.interp γ (P.pts i) = γ (P.pts i) :=
  P.toIntervalSubdivision.piecewiseLinear_pts γ i

/-- Left endpoint agreement `P.interp γ 0 = γ 0`. -/
@[simp, grind =]
theorem interp_zero (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    P.interp γ 0 = γ 0 :=
  P.toIntervalSubdivision.piecewiseLinear_left γ

/-- Right endpoint agreement `P.interp γ T = γ T`. -/
@[simp, grind =]
theorem interp_right (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    P.interp γ T = γ T :=
  P.toIntervalSubdivision.piecewiseLinear_right γ

/-- For `t ≤ 0`, `P.interp γ t` equals `γ 0`. -/
theorem interp_of_le_zero (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ≤ 0) : P.interp γ t = γ 0 :=
  P.toIntervalSubdivision.piecewiseLinear_of_le_left γ ht

/-- For `T ≤ t`, `P.interp γ t` equals `γ T`. -/
theorem interp_of_right_le (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : T ≤ t) : P.interp γ t = γ T :=
  P.toIntervalSubdivision.piecewiseLinear_of_right_le γ ht

/-- Global continuity of the polygonal interpolant `P.interp γ` on `ℝ`. -/
theorem continuous_interp (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Continuous (P.interp γ) :=
  P.toIntervalSubdivision.continuous_piecewiseLinear γ

/-- Continuity of `P.interp γ` on `Set.Icc 0 T`. -/
theorem continuousOn_interp (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (P.interp γ) (Icc 0 T) :=
  P.toIntervalSubdivision.continuousOn_piecewiseLinear γ

/-- Explicit affine formula for `P.interp γ t` on `[P.pts i.castSucc, P.pts i.succ]`. -/
theorem interp_eq_of_mem_Icc (P : StrictPartition T) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (i : Fin P.r) {t : ℝ} (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    P.interp γ t =
      γ (P.pts i.castSucc) +
        ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
          (γ (P.pts i.succ) - γ (P.pts i.castSucc)) := by
  rw [interp_def, P.toIntervalSubdivision.piecewiseLinear_eq_lineMap γ i ht,
    AffineMap.lineMap_apply_module', add_comm]
  rfl

/-- Compatibility of `StrictPartition.interp` with `planeEquivComplex`. -/
theorem planeEquivComplex_comp_interp (P : StrictPartition T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    planeEquivComplex ∘ P.interp γ =
      P.toIntervalSubdivision.piecewiseLinear (planeEquivComplex ∘ γ) :=
  (P.toIntervalSubdivision.piecewiseLinear_comp_linearMap
    planeEquivComplex.toLinearEquiv.toLinearMap γ).symm

end Structure

end StrictPartition

/-- The uniform strict partition `(0, 1/n, 2/n, …, 1)` of `[0, 1]` for `0 < n`. -/
@[expose]
noncomputable def uniformStrictPartition (n : ℕ) (hn : 0 < n) : StrictPartition 1 where
  r := n
  hr := hn
  pts i := (i : ℝ) / (n : ℝ)
  strictMono i j hij :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn)
  pts_zero := by simp
  pts_last := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Fin.val_last, div_self hn0]

/-- Explicit unfolding of `uniformStrictPartition`. -/
theorem uniformStrictPartition_def (n : ℕ) (hn : 0 < n) :
    (uniformStrictPartition n hn).pts = fun i : Fin (n + 1) ↦ (i : ℝ) / (n : ℝ) := rfl

/-- Cell count of `uniformStrictPartition`. -/
@[simp, grind =]
theorem uniformStrictPartition_r (n : ℕ) (hn : 0 < n) : (uniformStrictPartition n hn).r = n := rfl

/-- Node `i` of `uniformStrictPartition n hn`. -/
@[simp, grind =]
theorem uniformStrictPartition_pts (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (uniformStrictPartition n hn).pts i = (i : ℝ) / (n : ℝ) := rfl

/-- `uniformStrictPartition n hn` induces `IntervalSubdivision.uniform zero_le_one n hn`. -/
@[simp]
theorem uniformStrictPartition_toIntervalSubdivision (n : ℕ) (hn : 0 < n) :
    (uniformStrictPartition n hn).toIntervalSubdivision =
      IntervalSubdivision.uniform zero_le_one n hn := by
  refine IntervalSubdivision.ext_of_pts rfl fun i ↦ ?_
  change (i : ℝ) / (n : ℝ) = 0 + (i : ℝ) * ((1 - 0) / (n : ℝ))
  ring

/-- Polygonal interpolation over `uniformStrictPartition n hn` coincides with piecewise linear
interpolation over `IntervalSubdivision.uniform zero_le_one n hn`. -/
theorem uniformStrictPartition_interp (n : ℕ) (hn : 0 < n)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (uniformStrictPartition n hn).interp γ =
      (IntervalSubdivision.uniform zero_le_one n hn).piecewiseLinear γ := by
  rw [StrictPartition.interp_def, uniformStrictPartition_toIntervalSubdivision]

end Papers.arxiv_1801_00303

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1808_02346.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Orthogonal Haar Measure and the Reynolds Averaging Operator

This module formalizes the normalized Haar probability measure on the orthogonal group $O(n)$,
its orbit pushforward to the uniform measure on the unit sphere $S^{n-1} \subset \mathbb{R}^n$,
the orthogonal Reynolds averaging operator $R(K)$ on kernels on $S^{n-1}$, continuity of $R(K)$
and $R(f \otimes f^*)$, and membership of $R(f \otimes f^*)$ in the spherical cut polytope
$\mathrm{CUT}_\square(S^{n-1})$ for measurable functions $f \colon S^{n-1} \to \{-1, 1\}$.

## Main declarations

* `orthoHaar`: normalized Haar probability measure on the orthogonal group $O(n)$.
* `map_orthoHaar_apply_sphere`: pushing `orthoHaar n` forward along the orbit map $T \mapsto T x$
  of any unit vector $x \in S^{n-1}$ yields the uniform sphere measure for $n \ge 1$.
* `reynoldsOp`, `reynoldsOp_def`, `reynoldsOp_ortho_invariant`, `continuous_reynoldsOp`,
  `outerSelf`, `continuous_reynoldsOp_outerSelf`: the orthogonal Reynolds averaging operator, its
  orthogonal invariance, continuity on continuous kernels, and continuity on rank-one outer
  products $f \otimes f^*$ of bounded measurable functions $f \colon S^{n-1} \to \mathbb{R}$.
* `mem_sphereCutPolytope_reynoldsOp_outerSelf`: for $n \ge 1$ and measurable
  $f \colon S^{n-1} \to \{-1, 1\}$, $R(f \otimes f^*) \in \mathrm{CUT}_\square(S^{n-1})$.

## Source correspondence

* Section 2 (`oliveira2020.tex`, `arXiv:1808.02346v3`, *Discrete Analysis* 2020:10,
  lines 402–413): the Reynolds operator $R(K)$ and continuity of $R(K)$ and $R(f \otimes f^*)$.
* Section 3 (`oliveira2020.tex`, lines 784–791): membership of $R(f \otimes f^*)$ in
  $\mathrm{CUT}_\square(S^{n-1})$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1808_02346

/-! ### Normalized Haar measure on $O(n)$ and its orbit pushforward -/

/-- Normalized Haar probability measure on the orthogonal group $O(n)$. -/
@[expose] def orthoHaar (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)

instance instIsProbabilityMeasureOrthoHaar (n : ℕ) :
    IsProbabilityMeasure (orthoHaar n) :=
  TauCeti.isProbabilityMeasure_haarProb (Matrix.orthogonalGroup (Fin n) ℝ)

instance instIsHaarMeasureOrthoHaar (n : ℕ) :
    (orthoHaar n).IsHaarMeasure :=
  TauCeti.isHaarMeasure_haarProb (Matrix.orthogonalGroup (Fin n) ℝ)

instance instIsMulRightInvariantOrthoHaar (n : ℕ) :
    (orthoHaar n).IsMulRightInvariant :=
  TauCeti.isMulRightInvariant_haarProb (Matrix.orthogonalGroup (Fin n) ℝ)

instance instIsInvInvariantOrthoHaar (n : ℕ) :
    (orthoHaar n).IsInvInvariant :=
  TauCeti.isInvInvariant_haarProb (Matrix.orthogonalGroup (Fin n) ℝ)

private theorem orthoHaar_eq_smul_orthogonalGroupMeasure (n : ℕ) :
    orthoHaar n =
      ((TauCeti.orthogonalGroupMeasure n univ)⁻¹ • TauCeti.orthogonalGroupMeasure n) := by
  let ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
    (TauCeti.orthogonalGroupMeasure n univ)⁻¹ • TauCeti.orthogonalGroupMeasure n
  have hHaar : ν.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (NeZero.ne _))
  have hProb : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (orthoHaar n) ν

/-- Pushing `orthoHaar n` forward along the orbit map `T ↦ T x` of any unit vector `x ∈ S^{n-1}`
yields the uniform probability measure on `S^{n-1}` whenever `1 ≤ n`. -/
theorem map_orthoHaar_apply_sphere {n : ℕ} (hn : 1 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (orthoHaar n).map
        (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
          (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let eLast : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩
  have hSphereNeZero :
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hMeasLast : Measurable (TauCeti.orthogonalGroupLastColumn m) :=
    (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
  have hBase : (orthoHaar (m + 1)).map (TauCeti.orthogonalGroupLastColumn m) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [orthoHaar_eq_smul_orthogonalGroupMeasure (m + 1),
      Measure.map_smul (hf := hMeasLast.aemeasurable),
      TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m,
      TauCeti.orthogonalGroupMeasure_univ_succ m,
      TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
      ENNReal.mul_inv (Or.inl hSphereNeZero) (Or.inr (NeZero.ne _)),
      mul_assoc, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _), mul_one]
  obtain ⟨U, hUx⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) eLast x
  obtain ⟨T₀, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U
  have hOrb :
      (fun T : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x) =
      TauCeti.orthogonalGroupLastColumn m ∘ (· * T₀) := by
    funext T
    apply Subtype.ext
    have hUx' : Matrix.UnitaryGroup.toLinearIsometryEquiv T₀ eLast = (x : _) := by
      simpa using congrArg Subtype.val hUx
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    rw [← hUx']
  rw [hOrb, ← Measure.map_map hMeasLast (measurable_mul_const T₀),
    map_mul_right_eq_self (orthoHaar (m + 1)) T₀, hBase]

/-! ### The orthogonal Reynolds operator -/

/-- The orthogonal Reynolds operator averaging a kernel on $S^{n-1} \times S^{n-1}$ over
$O(n)$ with respect to normalized Haar measure. -/
@[expose] def reynoldsOp (n : ℕ)
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
    K ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x)
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv y) ∂orthoHaar n

/-- Definitional unfolding of `reynoldsOp`. -/
theorem reynoldsOp_def (n : ℕ)
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reynoldsOp n K x y =
      ∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
        K ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x)
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv y) ∂orthoHaar n :=
  rfl

/-- The Reynolds operator produces an orthogonally invariant kernel. -/
theorem reynoldsOp_ortho_invariant (n : ℕ)
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reynoldsOp n K (U.unitSphereEquiv x) (U.unitSphereEquiv y) = reynoldsOp n K x y := by
  obtain ⟨T₀, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U
  simp only [reynoldsOp_def]
  have hEq :
      (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
        K ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv
            ((Matrix.UnitaryGroup.toLinearIsometryEquiv T₀).unitSphereEquiv x))
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv
            ((Matrix.UnitaryGroup.toLinearIsometryEquiv T₀).unitSphereEquiv y))) =
      fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
        K ((Matrix.UnitaryGroup.toLinearIsometryEquiv (T * T₀)).unitSphereEquiv x)
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv (T * T₀)).unitSphereEquiv y) := by
    funext T
    congr 1 <;>
      · apply Subtype.ext
        simp
  rw [hEq, integral_mul_right_eq_self
    (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      K ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x)
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv y)) T₀]

private theorem continuous_unitSphereEquiv_action (n : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1).unitSphereEquiv p.2) :=
  Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere

/-- If $K$ is continuous on $S^{n-1} \times S^{n-1}$, then so is `reynoldsOp n K`. -/
theorem continuous_reynoldsOp (n : ℕ)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK : Continuous (Function.uncurry K)) :
    Continuous (Function.uncurry (reynoldsOp n K)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hCompactS : CompactSpace S :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hJoint : Continuous
      (fun q : (S × S) × Matrix.orthogonalGroup (Fin n) ℝ ↦
        K ((Matrix.UnitaryGroup.toLinearIsometryEquiv q.2).unitSphereEquiv q.1.1)
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv q.2).unitSphereEquiv q.1.2)) := by
    refine hK.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_unitSphereEquiv_action n).comp
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    · exact (continuous_unitSphereEquiv_action n).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  refine continuous_of_dominated
    (F := fun (p : S × S) (T : Matrix.orthogonalGroup (Fin n) ℝ) ↦
      K ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv p.1)
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv p.2))
    (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · intro p
    exact (hJoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun T ↦
      hC (((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv p.1),
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv p.2)) (mem_univ _)
  · exact Filter.Eventually.of_forall fun T ↦
      hJoint.comp (continuous_id.prodMk continuous_const)

/-- Rank-one outer product kernel $(f \otimes f^*)(x, y) = f(x) f(y)$. -/
@[expose] def outerSelf {α : Type*} (f : α → ℝ) (x y : α) : ℝ :=
  f x * f y

private theorem integrable_outerSelf_orbit {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Integrable
      (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
        outerSelf f
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x)
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv y))
      (orthoHaar n) := by
  have hActX : Measurable (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x) :=
    ((continuous_unitSphereEquiv_action n).comp
      (continuous_id.prodMk continuous_const)).measurable
  have hActY : Measurable (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv y) :=
    ((continuous_unitSphereEquiv_action n).comp
      (continuous_id.prodMk continuous_const)).measurable
  refine Integrable.of_bound
    (((hf.comp hActX).mul (hf.comp hActY)).aestronglyMeasurable) (B * B) ?_
  refine Filter.Eventually.of_forall fun T ↦ ?_
  simp only [outerSelf, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb _) (hb _) (abs_nonneg _) (le_trans (abs_nonneg _) (hb x))

private theorem integral_sq_orbit_eq_sphere {n : ℕ} (hn : 1 ≤ n)
    {h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hh : Measurable h) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
        (h ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x)) ^ 2
          ∂orthoHaar n) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (h u) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hAct : Measurable (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x) :=
    ((continuous_unitSphereEquiv_action n).comp
      (continuous_id.prodMk continuous_const)).measurable
  rw [← map_orthoHaar_apply_sphere hn x,
    integral_map hAct.aemeasurable (hh.pow_const 2).aestronglyMeasurable]

private theorem integral_abs_mul_le_sqrt_mul_sqrt {n : ℕ}
    {a b : Matrix.orthogonalGroup (Fin n) ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    {Ba Bb : ℝ} (hBa : ∀ T, |a T| ≤ Ba) (hBb : ∀ T, |b T| ≤ Bb) :
    (∫ T, |a T * b T| ∂orthoHaar n) ≤
      Real.sqrt (∫ T, (a T) ^ 2 ∂orthoHaar n) *
        Real.sqrt (∫ T, (b T) ^ 2 ∂orthoHaar n) := by
  have hBa0 : 0 ≤ Ba := le_trans (abs_nonneg _) (hBa 1)
  have ha2 : Integrable (fun T ↦ (a T) ^ 2) (orthoHaar n) :=
    Integrable.of_bound (ha.pow_const 2).aestronglyMeasurable (Ba ^ 2)
      (.of_forall fun T ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (a T), hBa T]) (hBa T))
  have hb2 : Integrable (fun T ↦ (b T) ^ 2) (orthoHaar n) :=
    Integrable.of_bound (hb.pow_const 2).aestronglyMeasurable (Bb ^ 2)
      (.of_forall fun T ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (b T), hBb T]) (hBb T))
  have hab : Integrable (fun T ↦ |a T * b T|) (orthoHaar n) :=
    Integrable.of_bound (continuous_abs.measurable.comp (ha.mul hb)).aestronglyMeasurable (Ba * Bb)
      (.of_forall fun T ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul (hBa T) (hBb T) (abs_nonneg _) hBa0)
  set A := ∫ T, (a T) ^ 2 ∂orthoHaar n
  set B := ∫ T, (b T) ^ 2 ∂orthoHaar n
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA | hA
  · have hae : (fun T ↦ (a T) ^ 2) =ᵐ[orthoHaar n] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ha2).mp hA.symm
    have hab0 : (fun T ↦ |a T * b T|) =ᵐ[orthoHaar n] 0 := by
      filter_upwards [hae] with T hT
      simp [sq_eq_zero_iff.mp hT]
    rw [integral_congr_ae hab0]
    simp [← hA]
  rcases eq_or_lt_of_le hB0 with hB | hB
  · have hbe : (fun T ↦ (b T) ^ 2) =ᵐ[orthoHaar n] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hb2).mp hB.symm
    have hab0 : (fun T ↦ |a T * b T|) =ᵐ[orthoHaar n] 0 := by
      filter_upwards [hbe] with T hT
      simp [sq_eq_zero_iff.mp hT]
    rw [integral_congr_ae hab0]
    simp [← hB]
  set t := Real.sqrt B / Real.sqrt A
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hA)
  have hPt : ∀ T, 2 * |a T * b T| ≤ t * (a T) ^ 2 + t⁻¹ * (b T) ^ 2 := by
    intro T
    have hsq : 0 ≤ (Real.sqrt t * |a T| - Real.sqrt t⁻¹ * |b T|) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt t * |a T|) ^ 2 = t * (a T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le, sq_abs]
    have h2 : (Real.sqrt t⁻¹ * |b T|) ^ 2 = t⁻¹ * (b T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ht.le), sq_abs]
    have h3 : Real.sqrt t * |a T| * (Real.sqrt t⁻¹ * |b T|) = |a T * b T| := by
      calc Real.sqrt t * |a T| * (Real.sqrt t⁻¹ * |b T|)
          = (Real.sqrt t * Real.sqrt t⁻¹) * (|a T| * |b T|) := by ring
        _ = Real.sqrt (t * t⁻¹) * |a T * b T| := by rw [← Real.sqrt_mul ht.le, abs_mul]
        _ = |a T * b T| := by rw [mul_inv_cancel₀ ht.ne', Real.sqrt_one, one_mul]
    nlinarith
  have hInt :
      (∫ T, 2 * |a T * b T| ∂orthoHaar n) ≤
        ∫ T, (t * (a T) ^ 2 + t⁻¹ * (b T) ^ 2) ∂orthoHaar n :=
    integral_mono (hab.const_mul 2) ((ha2.const_mul t).add (hb2.const_mul t⁻¹)) hPt
  rw [integral_const_mul, integral_add (ha2.const_mul t) (hb2.const_mul t⁻¹),
    integral_const_mul, integral_const_mul] at hInt
  have hId : t * A + t⁻¹ * B = 2 * (Real.sqrt A * Real.sqrt B) := by
    have hA' : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hB' : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0
    have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB0
    simp only [t, inv_div]
    field_simp
    nlinarith
  linarith

private theorem reynoldsOp_outerSelf_sub_bound {n : ℕ} (hn : 1 ≤ n)
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Measurable f) (hg : Continuous g)
    (hbf : ∀ x, |f x| ≤ 1) {Bg : ℝ} (hbg : ∀ x, |g x| ≤ Bg)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |reynoldsOp n (outerSelf f) x y - reynoldsOp n (outerSelf g) x y| ≤
      (1 + Bg) *
        Real.sqrt (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (f u - g u) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let orb (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (T : Matrix.orthogonalGroup (Fin n) ℝ) :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv z
  have hAct : ∀ z, Measurable (orb z) := fun z ↦
    ((continuous_unitSphereEquiv_action n).comp
      (continuous_id.prodMk continuous_const)).measurable
  have hIntF := integrable_outerSelf_orbit hf hbf x y
  have hIntG := integrable_outerSelf_orbit hg.measurable hbg x y
  have hDiff :
      reynoldsOp n (outerSelf f) x y - reynoldsOp n (outerSelf g) x y =
        ∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
          ((f (orb x T) - g (orb x T)) * f (orb y T) +
            g (orb x T) * (f (orb y T) - g (orb y T))) ∂orthoHaar n := by
    rw [reynoldsOp_def, reynoldsOp_def, ← integral_sub hIntF hIntG]
    refine integral_congr_ae (.of_forall fun T ↦ ?_)
    simp only [outerSelf]
    ring
  have hBg0 : 0 ≤ Bg := le_trans (abs_nonneg _) (hbg x)
  have hTerm1 : Integrable (fun T ↦ |(f (orb x T) - g (orb x T)) * f (orb y T)|)
      (orthoHaar n) := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp
        (((hf.sub hg.measurable).comp (hAct x)).mul (hf.comp (hAct y)))).aestronglyMeasurable
      ((1 + Bg) * 1) (.of_forall fun T ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hbf _) (hbg _))) (hbf _)
      (abs_nonneg _) (by positivity)
  have hTerm2 : Integrable (fun T ↦ |g (orb x T) * (f (orb y T) - g (orb y T))|)
      (orthoHaar n) := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp
        ((hg.measurable.comp (hAct x)).mul
          ((hf.sub hg.measurable).comp (hAct y)))).aestronglyMeasurable
      (Bg * (1 + Bg)) (.of_forall fun T ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul (hbg _) ((abs_sub _ _).trans (add_le_add (hbf _) (hbg _)))
      (abs_nonneg _) hBg0
  have hSubMeas : Measurable (fun u ↦ f u - g u) := hf.sub hg.measurable
  have hCS1 := integral_abs_mul_le_sqrt_mul_sqrt
    (hSubMeas.comp (hAct x)) (hf.comp (hAct y))
    (fun T ↦ (abs_sub _ _).trans (add_le_add (hbf _) (hbg _))) (fun T ↦ hbf _)
  have hCS2 := integral_abs_mul_le_sqrt_mul_sqrt
    (hg.measurable.comp (hAct x)) (hSubMeas.comp (hAct y))
    (fun T ↦ hbg _) (fun T ↦ (abs_sub _ _).trans (add_le_add (hbf _) (hbg _)))
  dsimp only [Function.comp_apply] at hCS1 hCS2
  rw [integral_sq_orbit_eq_sphere hn hSubMeas x,
    integral_sq_orbit_eq_sphere hn hf y] at hCS1
  rw [integral_sq_orbit_eq_sphere hn hg.measurable x,
    integral_sq_orbit_eq_sphere hn hSubMeas y] at hCS2
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  have hSqF : (∫ u, (f u) ^ 2 ∂σ) ≤ 1 := by
    calc (∫ u, (f u) ^ 2 ∂σ)
        ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ) ∂σ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const 1) (.of_forall fun u ↦ ?_)
          nlinarith [abs_le.mp (hbf u)]
      _ = 1 := by simp [σ]
  have hSqG : (∫ u, (g u) ^ 2 ∂σ) ≤ Bg ^ 2 := by
    calc (∫ u, (g u) ^ 2 ∂σ)
        ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (Bg ^ 2 : ℝ) ∂σ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (.of_forall fun u ↦ ?_)
          nlinarith [abs_le.mp (hbg u)]
      _ = Bg ^ 2 := by simp [σ]
  have hSqrtF : Real.sqrt (∫ u, (f u) ^ 2 ∂σ) ≤ 1 := by simpa using Real.sqrt_le_sqrt hSqF
  have hSqrtG : Real.sqrt (∫ u, (g u) ^ 2 ∂σ) ≤ Bg := by
    simpa [Real.sqrt_sq hBg0] using Real.sqrt_le_sqrt hSqG
  set D := Real.sqrt (∫ u, (f u - g u) ^ 2 ∂σ)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  calc |reynoldsOp n (outerSelf f) x y - reynoldsOp n (outerSelf g) x y|
      ≤ ∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
          |(f (orb x T) - g (orb x T)) * f (orb y T) +
            g (orb x T) * (f (orb y T) - g (orb y T))| ∂orthoHaar n := by
        rw [hDiff]
        exact abs_integral_le_integral_abs
    _ ≤ ∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
          (|(f (orb x T) - g (orb x T)) * f (orb y T)| +
            |g (orb x T) * (f (orb y T) - g (orb y T))|) ∂orthoHaar n := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (hTerm1.add hTerm2) (.of_forall fun T ↦ abs_add_le _ _)
    _ = (∫ T, |(f (orb x T) - g (orb x T)) * f (orb y T)| ∂orthoHaar n) +
          (∫ T, |g (orb x T) * (f (orb y T) - g (orb y T))| ∂orthoHaar n) :=
        integral_add hTerm1 hTerm2
    _ ≤ D * Real.sqrt (∫ u, (f u) ^ 2 ∂σ) + Real.sqrt (∫ u, (g u) ^ 2 ∂σ) * D :=
        add_le_add hCS1 hCS2
    _ ≤ D * 1 + Bg * D := by gcongr
    _ = (1 + Bg) * D := by ring

/-- If $f : S^{n-1} \to \mathbb{R}$ is measurable and bounded by $1$ (in particular, if
$f \in L^2(S^{n-1})$ with values in $\{-1, 1\}$), then `reynoldsOp n (outerSelf f)` is
continuous on $S^{n-1} \times S^{n-1}$ whenever $1 \le n$. -/
theorem continuous_reynoldsOp_outerSelf {n : ℕ} (hn : 1 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Continuous (Function.uncurry (reynoldsOp n (outerSelf f))) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  have hMem : MemLp f (ENNReal.ofReal 2) σ := by
    rw [ENNReal.ofReal_ofNat]
    exact MemLp.of_bound hf.aestronglyMeasurable 1 (.of_forall hb)
  have hApprox : ∀ k : ℕ, ∃ g : BoundedContinuousFunction S ℝ,
      (∫ u, ‖f u - g u‖ ^ (2 : ℝ) ∂σ) ≤ ((1 : ℝ) / (k + 1)) ^ 2 := by
    intro k
    have hk : 0 < ((1 : ℝ) / (k + 1)) ^ 2 := by positivity
    obtain ⟨g, hg, _⟩ := hMem.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two hk
    exact ⟨g, hg⟩
  choose g hg using hApprox
  let gClamp (k : ℕ) (u : S) : ℝ := max (-1) (min 1 (g k u))
  have hgClampCont : ∀ k, Continuous (gClamp k) := fun k ↦
    continuous_const.max (continuous_const.min (g k).continuous)
  have hgClampBd : ∀ k u, |gClamp k u| ≤ 1 := fun k u ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgClampSub : ∀ k u, (f u - gClamp k u) ^ 2 ≤ (f u - g k u) ^ 2 := by
    intro k u
    obtain ⟨hf1, hf2⟩ := abs_le.mp (hb u)
    have hAbs : |f u - gClamp k u| ≤ |f u - g k u| := by
      simp only [gClamp]
      by_cases h1 : 1 ≤ g k u
      · rw [min_eq_left h1, max_eq_right (by norm_num),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · push Not at h1
        rw [min_eq_right h1.le]
        by_cases h2 : g k u ≤ -1
        · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · push Not at h2
          rw [max_eq_right h2.le]
    rw [← sq_abs (f u - gClamp k u), ← sq_abs (f u - g k u)]
    exact sq_le_sq' (by linarith [abs_nonneg (f u - gClamp k u)]) hAbs
  have hUnif : TendstoUniformly
      (fun k : ℕ ↦ Function.uncurry (reynoldsOp n (outerSelf (gClamp k))))
      (Function.uncurry (reynoldsOp n (outerSelf f))) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk p ↦ ?_⟩
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hIntLe :
        (∫ u, (f u - gClamp k u) ^ 2 ∂σ) ≤ ∫ u, (f u - g k u) ^ 2 ∂σ := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (Integrable.of_bound ((hf.sub (g k).continuous.measurable).pow_const 2).aestronglyMeasurable
          ((1 + ‖g k‖) ^ 2) (.of_forall fun u ↦ ?_)) (.of_forall (hgClampSub k))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hbd : |f u - g k u| ≤ 1 + ‖g k‖ :=
        (abs_sub _ _).trans (add_le_add (hb u) ((g k).norm_coe_le_norm u))
      exact sq_le_sq' (by linarith [abs_nonneg (f u - g k u)]) hbd
    have hIntBound : (∫ u, (f u - g k u) ^ 2 ∂σ) ≤ ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
      simpa [Real.norm_eq_abs] using hg k
    have hSqrt : Real.sqrt (∫ u, (f u - gClamp k u) ^ 2 ∂σ) ≤ 1 / ((k : ℝ) + 1) := by
      calc Real.sqrt (∫ u, (f u - gClamp k u) ^ 2 ∂σ)
          ≤ Real.sqrt (((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) :=
            Real.sqrt_le_sqrt (hIntLe.trans hIntBound)
        _ = 1 / ((k : ℝ) + 1) := Real.sqrt_sq (by positivity)
    have hEst := reynoldsOp_outerSelf_sub_bound hn hf (hgClampCont k) hb (hgClampBd k) p.1 p.2
    dsimp only [Function.uncurry]
    rw [Real.dist_eq]
    have h2 : (1 + (1 : ℝ)) * (1 / ((k : ℝ) + 1)) < ε := by
      have hk' : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hK' : 2 / ε < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hε] at hK'
      calc (1 + (1 : ℝ)) * (1 / ((k : ℝ) + 1))
          = 2 / ((k : ℝ) + 1) := by ring
        _ < ε := (div_lt_iff₀ hk1).mpr (by linarith)
    exact hEst.trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hSqrt (by norm_num)) h2)
  refine hUnif.continuous (.of_forall fun k ↦ ?_)
  refine continuous_reynoldsOp n ?_
  unfold Function.uncurry outerSelf
  exact ((hgClampCont k).comp continuous_fst).mul ((hgClampCont k).comp continuous_snd)

/-- For $n \ge 1$ and any measurable function $f \colon S^{n-1} \to \{-1, 1\}$, the Reynolds
average $R(f \otimes f^*)$ belongs to the spherical cut polytope $\mathrm{CUT}_\square(S^{n-1})$. -/
theorem mem_sphereCutPolytope_reynoldsOp_outerSelf {n : ℕ} (hn : 1 ≤ n)
    {f : UnitSphere n → ℝ} (hf : Measurable f) (hf_sign : ∀ x, f x = 1 ∨ f x = -1) :
    reynoldsOp n (outerSelf f) ∈ sphereCutPolytope n := by
  have hb : ∀ x, |f x| ≤ 1 := by
    intro x
    rcases hf_sign x with h | h <;> simp [h]
  refine ⟨continuous_reynoldsOp_outerSelf hn hf hb, fun m x _ ↦ ?_⟩
  let orb (z : UnitSphere n) (T : Matrix.orthogonalGroup (Fin n) ℝ) : UnitSphere n :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv z
  have hAct : ∀ z, Measurable (orb z) := fun z ↦
    ((continuous_unitSphereEquiv_action n).comp
      (continuous_id.prodMk continuous_const)).measurable
  let toMat : (Fin m × Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun M ↦ Matrix.of fun i j ↦ M (i, j)
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
  let S_cut : Set (Fin m × Fin m → ℝ) := toMat ⁻¹' cutPolytope (Fin m)
  let Ψ : Matrix.orthogonalGroup (Fin n) ℝ → (Fin m × Fin m → ℝ) := fun T p ↦
    f (orb (x p.1) T) * f (orb (x p.2) T)
  have hΨ_mem : ∀ T, Ψ T ∈ S_cut := by
    intro T
    change toMat (Ψ T) ∈ cutPolytope (Fin m)
    let b : Fin m → Bool := fun i ↦ decide (f (orb (x i) T) = 1)
    have hb_eq : ∀ i, (if b i then (1 : ℝ) else -1) = f (orb (x i) T) := by
      intro i
      rcases hf_sign (orb (x i) T) with h1 | hm1
      · simp [b, h1]
      · simp only [b, hm1, decide_eq_true_eq]
        norm_num
    have hMat : toMat (Ψ T) = cutMatrix b := by
      ext i j
      dsimp only [toMat, LinearMap.coe_mk, AddHom.coe_mk, Ψ, Matrix.of_apply]
      rw [← hb_eq i, ← hb_eq j]
      rfl
    rw [hMat]
    exact subset_convexHull ℝ _ ⟨b, rfl⟩
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun p ↦ (hf.comp (hAct (x p.1))).mul (hf.comp (hAct (x p.2)))
  have hΨ_int : Integrable Ψ (orthoHaar n) := by
    refine Integrable.of_bound hΨ_meas.aestronglyMeasurable 1 (.of_forall fun T ↦ ?_)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    simp only [Ψ, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (f (orb (x p.1) T)), abs_nonneg (f (orb (x p.2) T)),
      hb (orb (x p.1) T), hb (orb (x p.2) T)]
  have hInt_mem : (∫ T, Ψ T ∂orthoHaar n) ∈ S_cut :=
    Convex.integral_mem
      ((convex_cutPolytope (Fin m)).linear_preimage toMat)
      ((isCompact_cutPolytope (Fin m)).isClosed.preimage toMat.continuous_of_finiteDimensional)
      (.of_forall hΨ_mem) hΨ_int
  have hInt_eq :
      toMat (∫ T, Ψ T ∂orthoHaar n) =
        Matrix.of (fun i j ↦ reynoldsOp n (outerSelf f) (x i) (x j)) := by
    ext i j
    have hEval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin m ↦ ℝ)
      (i, j)).integral_comp_comm hΨ_int
    simpa [toMat, Ψ, reynoldsOp_def, outerSelf, orb] using hEval.symm
  rw [← hInt_eq]
  exact hInt_mem

end Papers.arxiv_1808_02346

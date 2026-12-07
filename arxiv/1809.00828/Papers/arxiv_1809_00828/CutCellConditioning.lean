module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_1809_00828.BlockAdditiveSchwarz
public import Papers.arxiv_1809_00828.FiniteCellWeakForm

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Element Volume Fractions, `Q_p` Cut-Cell Conditioning, and Remark 1 Jacobi Failure

Section 3.1 (Eq. (4)–(5)) and Remark 1 of Jomo et al.
(`arXiv:1809.00828v2`; `preconditioning/preconditioning.tex`, lines 25–43):

- **Volume fraction**: `elemVolumeFraction`, `meshMinVolumeFraction` + API.
- **`Q_p` scaling**: `cutBox`, `qpMonomial`, `integral_qpMonomial_grad_sq_cutBox`,
  `fcmEnergy_qpMonomial_le_cutCell`, `minEigenvalue_le_cutCell_scaling`,
  `spectralCond_ge_cutCell_scaling`, `spectralCond_fcmStiffness_ge_cutCell_scaling`,
  `exists_fcmStiffness_cutCell_scaling_witness`.
- **Remark 1**: `cutCellBasis1D`, `cutCellStiffness2x2`, `fcmStiffness_cutCellBasis1D_eq`,
  `posDef_cutCellStiffness2x2`, `cutCellJacobiScaled`, `spectralCond_cutCellJacobiScaled_ge`,
  `cutCell_singleBlock_schwarz_eq_one`.
-/

public section
namespace Papers.arxiv_1809_00828
open MeasureTheory
open Matrix (pcgPrecondMatrix pcgPrecondMatrix_def posDef_pcgPrecondMatrix)
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Element Volume Fraction and Tensor-Product `Q_p` Cut-Cell Conditioning -/
section VolumeFraction
variable {E ι_T : Type*} [MeasurableSpace E] (μ : Measure E)
/-- **Element volume fraction (Eq. (5))**: `η_T = μ(T ∩ Ω_phys) / μ(T)`. -/
noncomputable def elemVolumeFraction (Ω_phys T : Set E) : ℝ :=
  (μ (T ∩ Ω_phys)).toReal / (μ T).toReal
/-- Definitional expansion of `elemVolumeFraction`. -/
theorem elemVolumeFraction_def (Ω_phys T : Set E) :
    elemVolumeFraction μ Ω_phys T = (μ (T ∩ Ω_phys)).toReal / (μ T).toReal := by rfl
/-- Nonnegativity `0 ≤ η_T`. -/
theorem elemVolumeFraction_nonneg (Ω_phys T : Set E) : 0 ≤ elemVolumeFraction μ Ω_phys T :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Upper bound `η_T ≤ 1` when `μ T ≠ 0` and `μ T ≠ ⊤`. -/
theorem elemVolumeFraction_le_one (Ω_phys T : Set E) (hT0 : μ T ≠ 0) (hT : μ T ≠ ⊤) :
    elemVolumeFraction μ Ω_phys T ≤ 1 :=
  (div_le_one (ENNReal.toReal_pos hT0 hT)).mpr
    (ENNReal.toReal_mono hT (measure_mono Set.inter_subset_left))
/-- For an exterior element (`Disjoint T Ω_phys`), `η_T = 0`. -/
theorem elemVolumeFraction_eq_zero_of_disjoint {Ω_phys T : Set E} (hd : Disjoint T Ω_phys) :
    elemVolumeFraction μ Ω_phys T = 0 := by simp [elemVolumeFraction_def, hd.inter_eq]
/-- For an uncut interior element (`T ⊆ Ω_phys`, `μ T ≠ 0`, `μ T ≠ ⊤`), `η_T = 1`. -/
theorem elemVolumeFraction_eq_one_of_subset {Ω_phys T : Set E} (hsub : T ⊆ Ω_phys) (h0 : μ T ≠ 0)
    (htop : μ T ≠ ⊤) : elemVolumeFraction μ Ω_phys T = 1 := by
  rw [elemVolumeFraction_def, Set.inter_eq_left.mpr hsub,
    div_self (ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩)]
variable [Fintype ι_T] [Nonempty ι_T] (Ω_phys : Set E) (T : ι_T → Set E)
/-- **Minimum mesh volume fraction (Section 3.1, Eq. (5))**: `η = min_{T ∈ 𝒯} η_T`. -/
noncomputable def meshMinVolumeFraction : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun t ↦ elemVolumeFraction μ Ω_phys (T t)
/-- Definitional expansion of `meshMinVolumeFraction`. -/
theorem meshMinVolumeFraction_def : meshMinVolumeFraction μ Ω_phys T =
    Finset.univ.inf' Finset.univ_nonempty fun t ↦ elemVolumeFraction μ Ω_phys (T t) := by rfl
/-- `η ≤ η_T` for every element `T t`. -/
theorem meshMinVolumeFraction_le (t : ι_T) :
    meshMinVolumeFraction μ Ω_phys T ≤ elemVolumeFraction μ Ω_phys (T t) :=
  Finset.inf'_le _ (Finset.mem_univ t)
/-- `0 ≤ η`. -/
theorem meshMinVolumeFraction_nonneg : 0 ≤ meshMinVolumeFraction μ Ω_phys T :=
  (Finset.le_inf'_iff _ _).mpr fun t _ ↦ elemVolumeFraction_nonneg μ Ω_phys (T t)
/-- `η ≤ 1` when every element has positive finite measure. -/
theorem meshMinVolumeFraction_le_one (hT0 : ∀ t, μ (T t) ≠ 0) (hT : ∀ t, μ (T t) ≠ ⊤) :
    meshMinVolumeFraction μ Ω_phys T ≤ 1 :=
  let ⟨t₀⟩ := ‹Nonempty ι_T›
  (meshMinVolumeFraction_le μ Ω_phys T t₀).trans (elemVolumeFraction_le_one _ _ _ (hT0 t₀) (hT t₀))
/-- Attainment of `meshMinVolumeFraction` at some element `t₀`. -/
theorem exists_eq_meshMinVolumeFraction :
    ∃ t₀ : ι_T, elemVolumeFraction μ Ω_phys (T t₀) = meshMinVolumeFraction μ Ω_phys T :=
  let ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun t ↦ elemVolumeFraction μ Ω_phys (T t))
  ⟨t₀, ht₀.symm⟩
end VolumeFraction

section CutCellQpConditioning
private def boxIcc (d : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc a b}
private lemma boxIcc_eq_preimage (d : ℕ) (a b : ℝ) :
    boxIcc d a b = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b) := by
  ext x; simp [boxIcc, Pi.le_def, forall_and]
private lemma measurableSet_boxIcc (d : ℕ) (a b : ℝ) : MeasurableSet (boxIcc d a b) :=
  boxIcc_eq_preimage d a b ▸ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.continuous_ofLp 2 _).measurable
private lemma isCompact_boxIcc (d : ℕ) (a b : ℝ) : IsCompact (boxIcc d a b) := by
  have himg : boxIcc d a b = (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b) := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun k _ ↦ hx k, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ fun k ↦ hy k trivial⟩
  exact himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
private lemma volume_boxIcc (d : ℕ) (a b : ℝ) :
    volume (boxIcc d a b) = (ENNReal.ofReal (b - a)) ^ d := by
  rw [boxIcc_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]
/-- Shape-regular `d`-dimensional cut cube `[0, h]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def cutBox (d : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ k : Fin d, x k ∈ Set.Icc 0 h}
/-- Definitional expansion of `cutBox`. -/
theorem cutBox_def (d : ℕ) (h : ℝ) :
    cutBox d h = {x | ∀ k : Fin d, x k ∈ Set.Icc 0 h} := by rfl
private lemma measurableSet_cutBox (d : ℕ) (h : ℝ) : MeasurableSet (cutBox d h) :=
  measurableSet_boxIcc d 0 h
private lemma measurePreserving_cutBox (d : ℕ) (h : ℝ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (volume.restrict (cutBox d h))
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) h)) := by
  have hmp := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage
    (s := Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) h)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  rwa [← boxIcc_eq_preimage, MeasureTheory.volume_pi, Measure.restrict_pi_pi] at hmp
/-- Volume of `cutBox d h`: `(ENNReal.ofReal h) ^ d`. -/
theorem volume_cutBox (d : ℕ) (h : ℝ) : volume (cutBox d h) = (ENNReal.ofReal h) ^ d := by
  change volume (boxIcc d 0 h) = _; rw [volume_boxIcc, sub_zero]
/-- The scaled cube `[0, η^(1/d)]^d` inside `[0, 1]^d` has volume fraction `η`. -/
theorem elemVolumeFraction_cutBox {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    elemVolumeFraction volume (cutBox d (η ^ (1 / (d : ℝ)))) (cutBox d 1) = η := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [elemVolumeFraction_def, show cutBox d 1 ∩ cutBox d (η ^ (1 / (d : ℝ))) =
    cutBox d (η ^ (1 / (d : ℝ))) from Set.inter_eq_right.mpr fun _ hx k ↦
      ⟨(hx k).1, (hx k).2.trans (Real.rpow_le_one hη0.le hη1 (by positivity))⟩,
    volume_cutBox, volume_cutBox, ENNReal.ofReal_one, one_pow, ENNReal.toReal_one, div_one,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hη0.le _), show (η ^ (1 / (d : ℝ))) ^ d = η by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le, one_div, inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one], ENNReal.toReal_ofReal hη0.le]
/-- Tensor-product degree-`p` monomial `u(x) = ∏ k : Fin d, (x k) ^ p`. -/
def qpMonomial (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ k : Fin d, (x k) ^ p
/-- Definitional expansion of `qpMonomial`. -/
theorem qpMonomial_def (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    qpMonomial d p x = ∏ k : Fin d, (x k) ^ p := by rfl
/-- Differentiability of `qpMonomial d p` on `EuclideanSpace ℝ (Fin d)`. -/
theorem differentiable_qpMonomial (d p : ℕ) : Differentiable ℝ (qpMonomial d p) := fun x ↦ by
  let π := fun k : Fin d ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) k
  rw [show qpMonomial d p = fun y ↦ ∏ k ∈ Finset.univ, (π k y) ^ p from funext (qpMonomial_def d p)]
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun k y ↦ (π k y) ^ p) (x := x)
    fun k _ ↦ ((π k).hasFDerivAt (x := x)).pow p).differentiableAt
/-- Exact partial derivative `∂_j (qpMonomial d p)` along coordinate `j`. -/
theorem fderiv_qpMonomial_single (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j (1 : ℝ)) =
      (p : ℝ) * (x j) ^ (p - 1) * ∏ m ∈ Finset.univ.erase j, (x m) ^ p := by
  let π := fun k : Fin d ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) k
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun k y ↦ (π k y) ^ p) (x := x)
    fun k _ ↦ ((π k).hasFDerivAt (x := x)).pow p
  rw [show fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j (1 : ℝ)) =
      (∑ k : Fin d, (∏ m ∈ Finset.univ.erase k, (π m x) ^ p) •
        ((p • (π k x) ^ (p - 1)) • π k)) (EuclideanSpace.single j (1 : ℝ)) by
    convert DFunLike.congr_fun hp.fderiv (EuclideanSpace.single j (1 : ℝ)); rfl]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    nsmul_eq_mul, π, PiLp.proj_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp only [↓reduceIte, mul_one]; ring
private lemma intervalIntegral_pow_zero_to (h : ℝ) (hh : 0 ≤ h) (k : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) h, t ^ k = h ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero]
private lemma qpMonomial_grad_sq_eq (d p : ℕ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j (1 : ℝ))) ^ 2 =
      (p : ℝ) ^ 2 * ∏ m : Fin d, (if m = j then (x m) ^ (2 * p - 2) else (x m) ^ (2 * p)) := by
  rw [fderiv_qpMonomial_single, mul_pow, mul_pow,
    ← Finset.prod_pow (s := Finset.univ.erase j) (f := fun m ↦ (x m) ^ p) (n := 2), ← pow_mul,
    show (p - 1) * 2 = 2 * p - 2 by omega, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show ∏ m ∈ Finset.univ.erase j, ((x m) ^ p) ^ 2 =
      ∏ m ∈ Finset.univ.erase j, if m = j then (x m) ^ (2 * p - 2) else (x m) ^ (2 * p) from
    Finset.prod_congr rfl fun m hm ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hm), ← pow_mul,
        mul_comm p 2], mul_assoc]
private lemma integrable_qpMonomial_grad_sq_cutBox (d p : ℕ) (h_c : ℝ) (j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ (qpMonomial d p) x
      (EuclideanSpace.single j (1 : ℝ))) ^ 2) (volume.restrict (cutBox d h_c)) := by
  simp_rw [qpMonomial_grad_sq_eq]
  let g : Fin d → ℝ → ℝ := fun m t ↦ if m = j then t ^ (2 * p - 2) else t ^ (2 * p)
  have hf : Integrable (fun y : Fin d → ℝ ↦ (p : ℝ) ^ 2 * ∏ m : Fin d, g m (y m))
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) h_c)) :=
    (Integrable.fintype_prod (f := g) fun m ↦ by
      dsimp [g]
      split_ifs <;> exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc).const_mul _
  exact ((measurePreserving_cutBox d h_c).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hf
/-- **Exact `H¹`-seminorm squared of `qpMonomial d p` on `[0, η^(1/d)]^d`**. -/
theorem integral_qpMonomial_grad_sq_cutBox {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {η : ℝ} (hη : 0 < η) :
    let h_c := η ^ (1 / (d : ℝ))
    ∫ x in cutBox d h_c,
        ∑ j : Fin d, (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j (1 : ℝ))) ^ 2 =
      ((d : ℝ) * (p : ℝ) ^ 2 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))) *
        η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) := by
  intro h_c; have hh_nn : 0 ≤ h_c := Real.rpow_nonneg hη.le _
  have hp1 : 2 * (p : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
  have hp2 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hj_eq : ∀ j : Fin d,
      ∫ x in cutBox d h_c, (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j 1)) ^ 2 =
        ((p : ℝ) ^ 2 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))) *
          η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) := fun j ↦ by
    simp_rw [qpMonomial_grad_sq_eq]
    have hmap := (measurePreserving_cutBox d h_c).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (fun y : Fin d → ℝ ↦
        (p : ℝ) ^ 2 * ∏ m : Fin d, (if m = j then (y m) ^ (2 * p - 2) else (y m) ^ (2 * p)))
    change ∫ x in cutBox d h_c, _ = _ at hmap
    rw [hmap, integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
      (fun m t ↦ if m = j then t ^ (2 * p - 2) else t ^ (2 * p)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      show (∫ t in Set.Icc (0 : ℝ) h_c, if j = j then t ^ (2 * p - 2) else t ^ (2 * p)) =
        h_c ^ (2 * p - 1) / (2 * (p : ℝ) - 1) by
        simp only [↓reduceIte, intervalIntegral_pow_zero_to h_c hh_nn]
        rw [show 2 * p - 2 + 1 = 2 * p - 1 by omega, Nat.cast_sub (by omega : 2 ≤ 2 * p)]
        push_cast; ring,
      Finset.prod_congr rfl fun m hm ↦ show (∫ t in Set.Icc (0 : ℝ) h_c,
        if m = j then t ^ (2 * p - 2) else t ^ (2 * p)) = h_c ^ (2 * p + 1) / (2 * (p : ℝ) + 1) by
        simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hm)]
        rw [intervalIntegral_pow_zero_to h_c hh_nn]; push_cast; ring,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, div_pow,
      ← pow_mul, ← show h_c ^ (2 * p - 1) * h_c ^ ((2 * p + 1) * (d - 1)) =
        η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]
      congr 1; push_cast [show 1 ≤ 2 * p by omega, hd]; field_simp [hd_pos.ne']; ring]
    field_simp [hp1, pow_ne_zero (d - 1) hp2]
  rw [integral_finsetSum _ fun j _ ↦ integrable_qpMonomial_grad_sq_cutBox d p h_c j]
  simp_rw [hj_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
private lemma deformationMatrix_qpMonomial_smul {d p : ℕ}
    (e₀ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    Matrix.deformationMatrix (fun y ↦ qpMonomial d p y • e₀) x r s =
      (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single s (1 : ℝ))) * e₀ r := by
  have hfd : fderiv ℝ (fun y ↦ qpMonomial d p y • e₀) x =
      (fderiv ℝ (qpMonomial d p) x).smulRight e₀ := by
    convert ((differentiable_qpMonomial d p x).hasFDerivAt.smul_const e₀).fderiv
  have hv : (Matrix.deformationMatrix (fun y ↦ qpMonomial d p y • e₀) x).toEuclideanLin
      (EuclideanSpace.single s 1) =
      (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single s 1)) • e₀ := by
    rw [Matrix.deformationMatrix_mulVec, hfd]; rfl
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply] using
    congr_fun (congrArg WithLp.ofLp hv) r
/-- Upper bound on the FCM strain energy of `x ↦ qpMonomial d p x • e₀` on
`cutBox d (η ^ (1 / d))`: `a(u_p, u_p) ≤ α_max * C_max * C_{d,p} * η^(2p + 1 - 2/d)`. -/
theorem fcmEnergy_qpMonomial_le_cutCell {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {η : ℝ} (hη : 0 < η) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d))
    {α_max C_max : ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (hα_le : ∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))), α x ≤ α_max) (hC_max : 0 ≤ C_max)
    (hC_le : ∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))), ∀ (M : Matrix (Fin d) (Fin d) ℝ),
      M.IsSymm → ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ ≤ C_max * ‖M‖ ^ 2)
    (e₀ : EuclideanSpace ℝ (Fin d)) (he₀ : ‖e₀‖ ≤ 1)
    (hint : Integrable (fun x ↦ α x * ⟪fcmStrain (fun y ↦ qpMonomial d p y • e₀) x,
      Elasticity.applyMatrix (C x) (fcmStrain (fun y ↦ qpMonomial d p y • e₀) x)⟫_ℝ)
      (volume.restrict (cutBox d (η ^ (1 / (d : ℝ)))))) :
    fcmBilinearEval (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))))) 0 α 0 C
        (fun y ↦ qpMonomial d p y • e₀) (fun y ↦ qpMonomial d p y • e₀) ≤
      α_max * C_max * ((d : ℝ) * (p : ℝ) ^ 2 /
          ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))) *
        η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) := by
  let h_c := η ^ (1 / (d : ℝ)); let u := fun y : EuclideanSpace ℝ (Fin d) ↦ qpMonomial d p y • e₀
  rw [fcmBilinearEval_def, integral_zero_measure, add_zero]
  have hα_max : 0 ≤ α_max := (hα_nn 0).trans (hα_le 0 fun _ ↦ ⟨le_rfl, Real.rpow_nonneg hη.le _⟩)
  have hnorm_le : ∀ x, ‖fcmStrain u x‖ ^ 2 ≤
      ∑ j : Fin d, (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j (1 : ℝ))) ^ 2 := fun x ↦ by
    have hfr := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation
      (Matrix.deformationMatrix u x)
    refine (show ‖fcmStrain u x‖ ^ 2 ≤ ‖Matrix.deformationMatrix u x‖ ^ 2 by
      rw [fcmStrain_def]
      linarith [sq_nonneg ‖Matrix.infinitesimalRotation (Matrix.deformationMatrix u x)‖]).trans ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp only [u]
    simp_rw [← sq, deformationMatrix_qpMonomial_smul, mul_pow, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff₀ (norm_nonneg _)).mpr he₀)
  have h_ae : ∀ᵐ x ∂(volume.restrict (cutBox d h_c)),
      α x * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ ≤ (α_max * C_max) *
        ∑ j : Fin d, (fderiv ℝ (qpMonomial d p) x (EuclideanSpace.single j 1)) ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_cutBox d h_c)] with x hx
    by_cases he : 0 ≤ ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ
    · have h1 : α x * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ ≤
          α_max * (C_max * ‖fcmStrain u x‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (hα_le x hx) he).trans
          (mul_le_mul_of_nonneg_left (hC_le x hx _ (isSymm_fcmStrain u x)) hα_max)
      rw [← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hnorm_le x) (mul_nonneg hα_max hC_max))
    · exact (mul_nonpos_of_nonneg_of_nonpos (hα_nn x) (le_of_not_ge he)).trans
        (mul_nonneg (mul_nonneg hα_max hC_max) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine (integral_mono_ae hint ((integrable_finsetSum _ fun j _ ↦
    integrable_qpMonomial_grad_sq_cutBox d p h_c j).const_mul _) h_ae).trans_eq ?_
  rw [integral_const_mul, integral_qpMonomial_grad_sq_cutBox hd hp hη]; ring
private lemma qp_exp_nonneg {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) :
    0 ≤ 2 * (p : ℝ) + 1 - 2 / (d : ℝ) := by
  have hd_r : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hp_r : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h2d : 2 / (d : ℝ) ≤ 2 := div_le_self zero_le_two hd_r; linarith
/-- **Cut-cell minimum eigenvalue bound (Section 3.1, Eq. (4))**:
`0 < λ_min(A) ≤ C_cut * η ^ (2p + 1 - 2/d) ≤ C_cut`. -/
theorem minEigenvalue_le_cutCell_scaling {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {c_cut : I → ℝ} (hc_unit : dotProduct c_cut c_cut = 1)
    {C_cut : ℝ} (hC : 0 < C_cut) {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hray : dotProduct c_cut (A *ᵥ c_cut) ≤ C_cut * η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ))) :
    0 < hA.isHermitian.isSymm.minEigenvalue ∧
      hA.isHermitian.isSymm.minEigenvalue ≤ C_cut * η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) ∧
      C_cut * η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) ≤ C_cut := by
  refine ⟨hA.isSymm_minEigenvalue_pos, ?_,
    mul_le_of_le_one_right hC.le (Real.rpow_le_one hη0.le hη1 (qp_exp_nonneg hd hp))⟩
  have h := hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le c_cut
  rw [hc_unit, mul_one] at h; exact h.trans hray
/-- **Cut-cell conditioning bound (Section 3.1, Eq. (4))**:
`0 < c₀ / C_cut ≤ (c₀ / C_cut) * η ^ (-(2p + 1 - 2/d)) ≤ κ(A)`. -/
theorem spectralCond_ge_cutCell_scaling {I : Type*} [Fintype I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {c_cut c_full : I → ℝ} (hcut : dotProduct c_cut c_cut = 1)
    (hfull : dotProduct c_full c_full = 1) {C_cut c₀ : ℝ} (hC : 0 < C_cut) (hc₀ : 0 < c₀)
    {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hray_cut : dotProduct c_cut (A *ᵥ c_cut) ≤ C_cut * η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)))
    (hray_full : c₀ ≤ dotProduct c_full (A *ᵥ c_full)) :
    0 < (c₀ / C_cut) * η ^ (-(2 * (p : ℝ) + 1 - 2 / (d : ℝ))) ∧
      c₀ / C_cut ≤ (c₀ / C_cut) * η ^ (-(2 * (p : ℝ) + 1 - 2 / (d : ℝ))) ∧
      (c₀ / C_cut) * η ^ (-(2 * (p : ℝ) + 1 - 2 / (d : ℝ))) ≤ hA.spectralCond := by
  obtain ⟨hmin_pos, hmin_le, _⟩ :=
    minEigenvalue_le_cutCell_scaling hA hcut hC hd hp hη0 hη1 hray_cut
  have hmax : c₀ ≤ hA.isHermitian.isSymm.maxEigenvalue := by
    have h := hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul c_full
    rw [hfull, mul_one] at h; exact hray_full.trans h
  refine ⟨mul_pos (div_pos hc₀ hC) (Real.rpow_pos_of_pos hη0 _), ?_, ?_⟩
  · rw [Real.rpow_neg hη0.le]
    exact le_mul_of_one_le_right (div_pos hc₀ hC).le
      ((one_le_inv₀ (Real.rpow_pos_of_pos hη0 _)).mpr
        (Real.rpow_le_one hη0.le hη1 (qp_exp_nonneg hd hp)))
  · rw [Matrix.PosDef.spectralCond_def, Real.rpow_neg hη0.le,
      show c₀ / C_cut * (η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)))⁻¹ =
        c₀ / (C_cut * η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ))) by ring]
    exact div_le_div₀ hA.maxEigenvalue_pos.le hmax hmin_pos hmin_le
private lemma fcmStrain_eq_zero_of_eventuallyEq_zero {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : v =ᶠ[nhds x] 0) : fcmStrain v x = 0 := by
  have hfd : fderiv ℝ v x = 0 := hv.fderiv_eq.trans (by simp)
  ext r s; simp [fcmStrain_apply, Matrix.deformationMatrix_def, hfd]
private lemma fcmStrain_eq_of_mem_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfg : ∀ y ∈ U, f y = g y) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fcmStrain f x = fcmStrain g x := by
  have hfeq : f =ᶠ[nhds x] g := Filter.eventually_of_mem (hU.mem_nhds hx) hfg
  simp only [fcmStrain_def, Matrix.deformationMatrix_def, hfeq.fderiv_eq]
private lemma fcmStrain_eq_ae_cutBox (d : ℕ) (h_c : ℝ)
    (v u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h_eq : ∀ x ∈ cutBox d h_c, v x = u₀ x) :
    ∀ᵐ x ∂(volume.restrict (cutBox d h_c)), fcmStrain v x = fcmStrain u₀ x := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ k : Fin d, x k ∈ Set.Ioo (0 : ℝ) h_c}
  have hU_pre : U = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) h_c) := by
    ext x; simp [U]
  have hU_open : IsOpen U := hU_pre ▸ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 _)
  have hU_sub : U ⊆ cutBox d h_c := fun _ hx k ↦ Set.Ioo_subset_Icc_self (hx k)
  have hvol_U : volume U = (ENNReal.ofReal h_c) ^ d := by
    rw [hU_pre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
      MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Ioo]
  have hU_ae : ∀ᵐ x ∂(volume.restrict (cutBox d h_c)), x ∈ U := by
    rw [ae_iff]; change (volume.restrict (cutBox d h_c)) Uᶜ = 0
    rw [Measure.restrict_apply hU_open.measurableSet.compl, Set.inter_comm, ← Set.sdiff_eq,
      measure_sdiff hU_sub hU_open.measurableSet.nullMeasurableSet
        (by rw [hvol_U]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      volume_cutBox, hvol_U, tsub_self]
  filter_upwards [hU_ae] with x hx
  exact fcmStrain_eq_of_mem_open hU_open (fun y hy ↦ h_eq y (hU_sub hy)) hx
/-- **FCM stiffness cut-cell conditioning theorem (Section 3.1, Eq. (4)–(5))**: wiring
`fcmStiffnessMatrix` on `volume.restrict Ω_phys` to `elemVolumeFraction_cutBox`,
`fcmEnergy_qpMonomial_le_cutCell`, and `spectralCond_ge_cutCell_scaling`. -/
theorem spectralCond_fcmStiffness_ge_cutCell_scaling {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Ω_phys : Set (EuclideanSpace ℝ (Fin d)))
    (hcut_dom : Ω_phys ∩ cutBox d 1 = cutBox d (η ^ (1 / (d : ℝ))))
    (μD : Measure (EuclideanSpace ℝ (Fin d))) (α : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d))
    (Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂(volume.restrict Ω_phys), DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) (volume.restrict Ω_phys))
    (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD)
    (hA : (fcmStiffnessMatrix (volume.restrict Ω_phys) μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).PosDef)
    {α_max C_max : ℝ} (hα_max : 0 < α_max) (hα_nn : ∀ x, 0 ≤ α x)
    (hα_le : ∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))), α x ≤ α_max) (hC_max : 0 < C_max)
    (hC_le : ∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))), ∀ (M : Matrix (Fin d) (Fin d) ℝ),
      M.IsSymm → ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ ≤ C_max * ‖M‖ ^ 2)
    (i_cut : I) (e₀ : EuclideanSpace ℝ (Fin d)) (he₀ : ‖e₀‖ ≤ 1)
    (hΦ_cut : ∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))), Φ i_cut x = qpMonomial d p x • e₀)
    (hΦ_out : ∀ x ∈ Ω_phys \ cutBox d (η ^ (1 / (d : ℝ))),
      Φ i_cut x = 0 ∧ fcmStrain (Φ i_cut) x = 0)
    (hΦ_dir_ae : ∀ᵐ x ∂μD, Φ i_cut x = 0)
    {c_full : I → ℝ} (hc_full : dotProduct c_full c_full = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hray_full : c₀ ≤ dotProduct c_full
      ((fcmStiffnessMatrix (volume.restrict Ω_phys) μD α β C Φ hΦ_diff hΦ_vol hΦ_dir) *ᵥ
        c_full)) :
    let C_cut := α_max * C_max * ((d : ℝ) * (p : ℝ) ^ 2 /
      ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1)))
    elemVolumeFraction volume Ω_phys (cutBox d 1) = η ∧ 0 < C_cut ∧
      (c₀ / C_cut) * η ^ (-(2 * (p : ℝ) + 1 - 2 / (d : ℝ))) ≤ hA.spectralCond := by
  let h_c := η ^ (1 / (d : ℝ)); let u₀ := fun y : EuclideanSpace ℝ (Fin d) ↦ qpMonomial d p y • e₀
  let A := fcmStiffnessMatrix (volume.restrict Ω_phys) μD α β C Φ hΦ_diff hΦ_vol hΦ_dir
  have hcut_sub : cutBox d h_c ⊆ Ω_phys := fun _ hx ↦ (hcut_dom ▸ hx).1
  have hvol_frac : elemVolumeFraction volume Ω_phys (cutBox d 1) = η := by
    have hvf := elemVolumeFraction_cutBox hd hη0 hη1
    rw [elemVolumeFraction_def, show cutBox d 1 ∩ cutBox d h_c = cutBox d h_c from
      Set.inter_eq_right.mpr fun _ hx k ↦
        ⟨(hx k).1, (hx k).2.trans (Real.rpow_le_one hη0.le hη1 (by positivity))⟩] at hvf
    rwa [elemVolumeFraction_def, Set.inter_comm, hcut_dom]
  have hrestrict_cut : (volume.restrict Ω_phys).restrict (cutBox d h_c) =
      volume.restrict (cutBox d h_c) := by
    rw [Measure.restrict_restrict (measurableSet_cutBox d h_c), Set.inter_eq_left.mpr hcut_sub]
  have hstrain_ae : ∀ᵐ x ∂(volume.restrict (cutBox d h_c)),
      fcmStrain (Φ i_cut) x = fcmStrain u₀ x := fcmStrain_eq_ae_cutBox d h_c _ u₀ hΦ_cut
  have hint_Φ : Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i_cut) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ i_cut) x)⟫_ℝ)
      (volume.restrict (cutBox d h_c)) := by
    rw [← hrestrict_cut]; exact (hΦ_vol i_cut i_cut).integrableOn
  have hint_u₀ := hint_Φ.congr (by filter_upwards [hstrain_ae] with x hx; rw [hx])
  have hA_cut_eq : A i_cut i_cut =
      fcmBilinearEval (volume.restrict (cutBox d h_c)) 0 α 0 C u₀ u₀ := by
    have hdir0 : ∫ x, β * ⟪Φ i_cut x, Φ i_cut x⟫_ℝ ∂μD = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hΦ_dir_ae] with x hx; simp [hx])
    have hcompl0 : ∫ x in (cutBox d h_c)ᶜ, α x * ⟪fcmStrain (Φ i_cut) x,
        Elasticity.applyMatrix (C x) (fcmStrain (Φ i_cut) x)⟫_ℝ ∂(volume.restrict Ω_phys) = 0 := by
      rw [Measure.restrict_restrict (measurableSet_cutBox d h_c).compl]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hΦ_out x ⟨hx.2, hx.1⟩).2]
    dsimp only [A]; rw [fcmStiffnessMatrix_apply, fcmBilinearEval_def, hdir0, add_zero,
      ← integral_add_compl (measurableSet_cutBox d h_c) (hΦ_vol i_cut i_cut), hcompl0, add_zero,
      hrestrict_cut, fcmBilinearEval_def, integral_zero_measure, add_zero]
    exact integral_congr_ae (by filter_upwards [hstrain_ae] with x hx; rw [hx])
  have hray_cut : dotProduct (Pi.single i_cut (1 : ℝ)) (A *ᵥ Pi.single i_cut 1) ≤
      (α_max * C_max * ((d : ℝ) * (p : ℝ) ^ 2 /
        ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1)))) *
        η ^ (2 * (p : ℝ) + 1 - 2 / (d : ℝ)) := by
    rw [show dotProduct (Pi.single i_cut (1 : ℝ)) (A *ᵥ Pi.single i_cut 1) = A i_cut i_cut by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply], hA_cut_eq]
    exact fcmEnergy_qpMonomial_le_cutCell hd hp hη0 α C hα_nn hα_le hC_max.le hC_le e₀ he₀ hint_u₀
  have hp1 : 0 < 2 * (p : ℝ) - 1 := by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC_cut : 0 < α_max * C_max * ((d : ℝ) * (p : ℝ) ^ 2 /
      ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))) := by positivity
  have hsing : dotProduct (Pi.single i_cut (1 : ℝ)) (Pi.single i_cut (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  exact ⟨hvol_frac, hC_cut, (spectralCond_ge_cutCell_scaling hA hsing hc_full hC_cut hc₀
    hd hp hη0 hη1 hray_cut hray_full).2.2⟩
private noncomputable def cutCellWitnessE0 {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private noncomputable def cutCellWitnessPhi (d p : ℕ) (hd : 1 ≤ d) :
    Fin 2 → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := fun i x ↦
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ := cutCellWitnessE0 hd
  if i = 0 then (if x k₀ < 3 / 2 then qpMonomial d p x • e₀ else 0)
  else (if 3 / 2 < x k₀ then (x k₀) • e₀ else 0)

private lemma cutCellWitnessE0_norm {d : ℕ} (hd : 1 ≤ d) : ‖cutCellWitnessE0 hd‖ = 1 := by
  have he₀_sq : ‖cutCellWitnessE0 hd‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [cutCellWitnessE0, PiLp.single_apply]
  nlinarith [norm_nonneg (cutCellWitnessE0 hd), he₀_sq]

private lemma cutCellWitnessPhi_props (d p : ℕ) (hd : 1 ≤ d) :
    let fullBox : Set (EuclideanSpace ℝ (Fin d)) := boxIcc d 2 3
    let Φ := cutCellWitnessPhi d p hd
    let e₀ := cutCellWitnessE0 hd
    (∀ x ∈ cutBox d 1, Φ 0 x = qpMonomial d p x • e₀) ∧
      (∀ x ∈ fullBox, Φ 0 x = 0 ∧ fcmStrain (Φ 0) x = 0) ∧
      (∀ x ∈ cutBox d 1, Φ 1 x = 0 ∧ fcmStrain (Φ 1) x = 0) ∧
      (∀ x ∈ fullBox, Φ 1 x = (x ⟨0, hd⟩) • e₀ ∧ ‖fcmStrain (Φ 1) x‖ = 1) := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ := cutCellWitnessE0 hd
  let u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ qpMonomial d p y • e₀
  let u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (y k₀) • e₀
  let Φ := cutCellWitnessPhi d p hd
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | x k₀ < 3 / 2}
  let U₁ : Set (EuclideanSpace ℝ (Fin d)) := {x | 3 / 2 < x k₀}
  have hU₀ : IsOpen U₀ := isOpen_lt (PiLp.continuous_apply 2 _ k₀) continuous_const
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k₀)
  have hU₀_0 : ∀ x ∈ U₀, Φ 0 x = u₀ x := fun x hx ↦ by
    have hlt : x.ofLp k₀ < 3 / 2 := hx; simp [Φ, cutCellWitnessPhi, u₀, e₀, k₀, hlt]
  have hU₀_1 : ∀ x ∈ U₀, Φ 1 x = 0 := fun x hx ↦ by
    have hlt : x.ofLp k₀ < 3 / 2 := hx; simp [Φ, cutCellWitnessPhi, k₀, not_lt.mpr hlt.le]
  have hU₁_0 : ∀ x ∈ U₁, Φ 0 x = 0 := fun x hx ↦ by
    have hlt : 3 / 2 < x.ofLp k₀ := hx; simp [Φ, cutCellWitnessPhi, k₀, not_lt.mpr hlt.le]
  have hU₁_1 : ∀ x ∈ U₁, Φ 1 x = u₁ x := fun x hx ↦ by
    have hlt : 3 / 2 < x.ofLp k₀ := hx; simp [Φ, cutCellWitnessPhi, u₁, e₀, k₀, hlt]
  let M₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦ if r = k₀ ∧ s = k₀ then 1 else 0
  have hM₁n : ‖M₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single
      k₀ (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [M₁, hr]) (fun hk ↦ absurd
      (Finset.mem_univ k₀) hk), Finset.sum_eq_single k₀ (fun s _ hs ↦ by simp [M₁, hs])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp [M₁]
  have hM₁_norm : ‖M₁‖ = 1 := by nlinarith [norm_nonneg M₁, hM₁n]
  have hsub_cut1 : cutBox d 1 ⊆ U₀ := fun _ hx ↦ lt_of_le_of_lt (hx k₀).2 (by norm_num)
  have hsub₁ : boxIcc d 2 3 ⊆ U₁ := fun _ hx ↦ lt_of_lt_of_le (by norm_num) (hx k₀).1
  have hs_full1_U₁ : ∀ x ∈ U₁, fcmStrain (Φ 1) x = M₁ := fun x hx ↦ by
    have hf : Matrix.deformationMatrix u₁ x = M₁ := by
      rw [show u₁ = fun y ↦ M₁.toEuclideanLin y + 0 by ext y r; by_cases hr : r = k₀ <;>
        simp [u₁, M₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e₀, cutCellWitnessE0, k₀,
          hr]]
      exact Matrix.deformationMatrix_affine M₁ 0 x
    rw [fcmStrain_eq_of_mem_open hU₁ hU₁_1 hx]; ext r s; rw [fcmStrain_apply, hf]
    dsimp [M₁]; by_cases hr : r = k₀ <;> by_cases hs : s = k₀ <;> simp [hr, hs]; norm_num
  exact ⟨fun x hx ↦ hU₀_0 x (hsub_cut1 hx),
    fun x hx ↦ ⟨hU₁_0 x (hsub₁ hx), fcmStrain_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (hU₁.mem_nhds (hsub₁ hx)) hU₁_0)⟩,
    fun x hx ↦ ⟨hU₀_1 x (hsub_cut1 hx), fcmStrain_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (hU₀.mem_nhds (hsub_cut1 hx)) hU₀_1)⟩,
    fun x hx ↦ ⟨hU₁_1 x (hsub₁ hx), by rw [hs_full1_U₁ x (hsub₁ hx), hM₁_norm]⟩⟩

private lemma cutCellWitnessPhi_at_eta {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (hΦ_diff : ∀ i, ∀ᵐ x ∂(volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3)),
        DifferentiableAt ℝ (cutCellWitnessPhi d p hd i) x)
      (hΦ_vol : ∀ i j, Integrable (fun x ↦ (1 : ℝ) * ⟪fcmStrain (cutCellWitnessPhi d p hd i) x,
        Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1)
          (fcmStrain (cutCellWitnessPhi d p hd j) x)⟫_ℝ)
        (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3)))
      (hΦ_dir : ∀ i j, Integrable (fun x ↦ (0 : ℝ) *
        ⟪cutCellWitnessPhi d p hd i x, cutCellWitnessPhi d p hd j x⟫_ℝ) (0 : Measure _))
      (hA : (fcmStiffnessMatrix (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3))
        0 (fun _ ↦ 1) 0 (fun _ ↦ Elasticity.isotropicElasticity 1 1)
        (cutCellWitnessPhi d p hd) hΦ_diff hΦ_vol hΦ_dir).PosDef),
      (∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))),
        cutCellWitnessPhi d p hd 0 x = qpMonomial d p x • cutCellWitnessE0 hd) ∧
      (∀ x ∈ (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3) \ cutBox d (η ^ (1 / (d : ℝ))),
        cutCellWitnessPhi d p hd 0 x = 0 ∧ fcmStrain (cutCellWitnessPhi d p hd 0) x = 0) ∧
      (1 : ℝ) ≤ dotProduct (Pi.single (1 : Fin 2) (1 : ℝ))
        ((fcmStiffnessMatrix (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3))
          0 (fun _ ↦ 1) 0 (fun _ ↦ Elasticity.isotropicElasticity 1 1)
          (cutCellWitnessPhi d p hd) hΦ_diff hΦ_vol hΦ_dir) *ᵥ Pi.single (1 : Fin 2) 1) ∧
      (fcmStiffnessMatrix (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3))
        0 (fun _ ↦ 1) 0 (fun _ ↦ Elasticity.isotropicElasticity 1 1)
        (cutCellWitnessPhi d p hd) hΦ_diff hΦ_vol hΦ_dir) 1 1 ≤ 3 ∧
      elemVolumeFraction volume (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3) (cutBox d 1) = η ∧
      meshMinVolumeFraction volume (cutBox d (η ^ (1 / (d : ℝ))) ∪ boxIcc d 2 3)
        ![cutBox d 1, boxIcc d 2 3] = η ∧
      0 < (1 : ℝ) * max (d : ℝ) 2 * ((d : ℝ) * (p : ℝ) ^ 2 /
        ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))) ∧
      (1 / ((1 : ℝ) * max (d : ℝ) 2 * ((d : ℝ) * (p : ℝ) ^ 2 /
        ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))))) *
          η ^ (-(2 * (p : ℝ) + 1 - 2 / (d : ℝ))) ≤ hA.spectralCond := by
  let fullBox : Set (EuclideanSpace ℝ (Fin d)) := boxIcc d 2 3
  let h_c := η ^ (1 / (d : ℝ))
  let Ω_phys : Set (EuclideanSpace ℝ (Fin d)) := cutBox d h_c ∪ fullBox
  let T : Fin 2 → Set (EuclideanSpace ℝ (Fin d)) := ![cutBox d 1, fullBox]
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω_phys
  let C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d) :=
    fun _ ↦ Elasticity.isotropicElasticity 1 1
  let k₀ : Fin d := ⟨0, hd⟩
  have : Nonempty (Fin d) := ⟨k₀⟩
  let e₀ := cutCellWitnessE0 hd
  have he₀ : ‖e₀‖ ≤ 1 := (cutCellWitnessE0_norm hd).le
  let u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ qpMonomial d p y • e₀
  let u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (y k₀) • e₀
  let Φ := cutCellWitnessPhi d p hd
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | x k₀ < 3 / 2}
  let U₁ : Set (EuclideanSpace ℝ (Fin d)) := {x | 3 / 2 < x k₀}
  have hU₀ : IsOpen U₀ := isOpen_lt (PiLp.continuous_apply 2 _ k₀) continuous_const
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k₀)
  have hU₀_0 : ∀ x ∈ U₀, Φ 0 x = u₀ x := fun x hx ↦ by
    have hlt : x.ofLp k₀ < 3 / 2 := hx; simp [Φ, cutCellWitnessPhi, u₀, e₀, k₀, hlt]
  have hU₀_1 : ∀ x ∈ U₀, Φ 1 x = 0 := fun x hx ↦ by
    have hlt : x.ofLp k₀ < 3 / 2 := hx; simp [Φ, cutCellWitnessPhi, k₀, not_lt.mpr hlt.le]
  have hU₁_0 : ∀ x ∈ U₁, Φ 0 x = 0 := fun x hx ↦ by
    have hlt : 3 / 2 < x.ofLp k₀ := hx; simp [Φ, cutCellWitnessPhi, k₀, not_lt.mpr hlt.le]
  have hU₁_1 : ∀ x ∈ U₁, Φ 1 x = u₁ x := fun x hx ↦ by
    have hlt : 3 / 2 < x.ofLp k₀ := hx; simp [Φ, cutCellWitnessPhi, u₁, e₀, k₀, hlt]
  let M₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦ if r = k₀ ∧ s = k₀ then 1 else 0
  have hM₁s : M₁.IsSymm := by ext r s; simp [M₁, and_comm]
  have hM₁n : ‖M₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single
      k₀ (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [M₁, hr]) (fun hk ↦ absurd
      (Finset.mem_univ k₀) hk), Finset.sum_eq_single k₀ (fun s _ hs ↦ by simp [M₁, hs])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp [M₁]
  have hsub₁ : fullBox ⊆ U₁ := fun _ hx ↦ lt_of_lt_of_le (by norm_num) (hx k₀).1
  have hs_full1_U₁ : ∀ x ∈ U₁, fcmStrain (Φ 1) x = M₁ := fun x hx ↦ by
    have hf : Matrix.deformationMatrix u₁ x = M₁ := by
      rw [show u₁ = fun y ↦ M₁.toEuclideanLin y + 0 by ext y r; by_cases hr : r = k₀ <;>
        simp [u₁, M₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e₀, cutCellWitnessE0, k₀,
          hr]]
      exact Matrix.deformationMatrix_affine M₁ 0 x
    rw [fcmStrain_eq_of_mem_open hU₁ hU₁_1 hx]; ext r s; rw [fcmStrain_apply, hf]
    dsimp [M₁]; by_cases hr : r = k₀ <;> by_cases hs : s = k₀ <;> simp [hr, hs]; norm_num
  have hhc1 : h_c ≤ 1 := Real.rpow_le_one hη0.le hη1 (by positivity)
  have hsub₀ : cutBox d h_c ⊆ U₀ :=
    fun _ hx ↦ lt_of_le_of_lt ((hx k₀).2.trans hhc1) (by norm_num)
  have hdisj : Disjoint (cutBox d h_c) fullBox := Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    have : _ < (3 / 2 : ℝ) := hsub₀ h0; have : (3 / 2 : ℝ) < _ := hsub₁ h1; linarith
  have hfm : MeasurableSet fullBox := measurableSet_boxIcc d 2 3
  have hfv : volume fullBox = 1 := by
    rw [show fullBox = boxIcc d 2 3 from rfl, volume_boxIcc]; norm_num
  have hΩ_inter : Ω_phys ∩ cutBox d 1 = cutBox d h_c := by
    ext x; refine ⟨?_, fun hx ↦ ⟨Or.inl hx, fun k ↦ ⟨(hx k).1, (hx k).2.trans hhc1⟩⟩⟩
    rintro ⟨h0 | h1, hb⟩
    · exact h0
    · exfalso; linarith [(h1 k₀).1, (hb k₀).2]
  have hΦ_diff : ∀ i : Fin 2, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x := fun i ↦
    ae_restrict_of_forall_mem ((measurableSet_cutBox d h_c).union hfm) fun x hx ↦ by
      rcases hx with hx0 | hx1
      · have hm := hU₀.mem_nhds (hsub₀ hx0); fin_cases i
        · exact ((differentiable_qpMonomial d p).smul_const e₀ x).congr_of_eventuallyEq
            (Filter.eventually_of_mem hm hU₀_0)
        · exact (differentiableAt_const _).congr_of_eventuallyEq
            (Filter.eventually_of_mem hm hU₀_1)
      · have hm := hU₁.mem_nhds (hsub₁ hx1); fin_cases i
        · exact (differentiableAt_const _).congr_of_eventuallyEq
            (Filter.eventually_of_mem hm hU₁_0)
        · exact ((PiLp.proj (𝕜 := ℝ) 2 _ k₀).differentiable.smul_const e₀ x).congr_of_eventuallyEq
            (Filter.eventually_of_mem hm hU₁_1)
  have hs_cut0 : ∀ x ∈ cutBox d h_c, fcmStrain (Φ 0) x = fcmStrain u₀ x :=
    fun _ hx ↦ fcmStrain_eq_of_mem_open hU₀ hU₀_0 (hsub₀ hx)
  have hs_cut1 : ∀ x ∈ cutBox d h_c, fcmStrain (Φ 1) x = 0 := fun _ hx ↦
    fcmStrain_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (hU₀.mem_nhds (hsub₀ hx)) hU₀_1)
  have hs_full0 : ∀ x ∈ fullBox, fcmStrain (Φ 0) x = 0 := fun _ hx ↦
    fcmStrain_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (hU₁.mem_nhds (hsub₁ hx)) hU₁_0)
  have hs_full1 : ∀ x ∈ fullBox, fcmStrain (Φ 1) x = M₁ := fun x hx ↦ hs_full1_U₁ x (hsub₁ hx)
  have hcont_u₀ : Continuous (fun x ↦ (1 : ℝ) * ⟪fcmStrain u₀ x,
      Elasticity.applyMatrix (C x) (fcmStrain u₀ x)⟫_ℝ) := by
    have hsc : ∀ r s : Fin d, Continuous (fun x ↦ fcmStrain u₀ x r s) := fun r s ↦ by
      dsimp only [u₀]
      simp_rw [fcmStrain_apply, deformationMatrix_qpMonomial_smul, fderiv_qpMonomial_single]
      fun_prop
    simp_rw [one_mul, Matrix.frobenius_real_inner_eq_sum_mul, Elasticity.applyMatrix_apply]
    fun_prop
  have hzc : ∀ i j : Fin 2, ¬(i = 0 ∧ j = 0) → ∀ x ∈ cutBox d h_c,
      ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ = 0 :=
    fun i j h x hx ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hs_cut1 x hx, Elasticity.applyMatrix_zero_right]
  have hzf : ∀ i j : Fin 2, ¬(i = 1 ∧ j = 1) → ∀ x ∈ fullBox,
      ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ = 0 :=
    fun i j h x hx ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hs_full0 x hx, Elasticity.applyMatrix_zero_right]
  have hΦ_vol : ∀ i j : Fin 2, Integrable (fun x ↦ (1 : ℝ) * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ := fun i j ↦
    IntegrableOn.union
      (if h : i = 0 ∧ j = 0 then (hcont_u₀.continuousOn.integrableOn_compact
        (isCompact_boxIcc d 0 h_c)).congr_fun
          (fun x hx ↦ by simp [h.1, h.2, hs_cut0 x hx]) (measurableSet_cutBox d h_c)
      else (integrableOn_zero (μ := volume) (s := cutBox d h_c)).congr_fun
        (fun x hx ↦ by simp [hzc i j h x hx]) (measurableSet_cutBox d h_c))
      (if h : i = 1 ∧ j = 1 then
        have hc : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦
            (1 : ℝ) * ⟪M₁, Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1) M₁⟫_ℝ :=
          continuous_const
        (hc.continuousOn.integrableOn_compact (isCompact_boxIcc d 2 3)).congr_fun
          (fun x hx ↦ by change x ∈ fullBox at hx; simp [h.1, h.2, C, hs_full1 x hx]) hfm
      else (integrableOn_zero (μ := volume) (s := fullBox)).congr_fun
        (fun x hx ↦ by change x ∈ fullBox at hx; simp [hzf i j h x hx]) hfm)
  have hΦ_dir : ∀ i j : Fin 2, Integrable (fun x ↦ (0 : ℝ) * ⟪Φ i x, Φ j x⟫_ℝ)
      (0 : Measure _) := fun _ _ ↦ integrable_zero_measure
  let A := fcmStiffnessMatrix μΩ 0 (fun _ ↦ 1) 0 C Φ hΦ_diff hΦ_vol hΦ_dir
  have hcoer : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      ‖M‖ ^ 2 ≤ ⟪M, Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1) M⟫_ℝ :=
    fun M hM ↦ by
      have hc := (coercive_isotropicElasticity (ι := Fin d) one_pos one_pos hM).2
      have h1 : (1 : ℝ) ≤ min ((Fintype.card (Fin d) : ℝ) * 1) (2 * 1) := by
        simp only [Fintype.card_fin, mul_one, le_min_iff]
        exact ⟨Nat.one_le_cast.mpr hd, by norm_num⟩
      exact (le_mul_of_one_le_left (sq_nonneg _) h1).trans hc
  have hA_split : ∀ i j : Fin 2, A i j = (∫ x in cutBox d h_c, ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) +
      ∫ x in fullBox, ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ :=
    fun i j ↦ by
      dsimp only [A]
      rw [fcmStiffnessMatrix_apply, fcmBilinearEval_def, integral_zero_measure, add_zero]
      have hi : IntegrableOn (fun x ↦ ⟪fcmStrain (Φ i) x,
          Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) Ω_phys volume := by
        have h' := hΦ_vol i j; simp only [one_mul] at h'; exact h'
      have hu := setIntegral_union hdisj hfm
        (hi.mono_set Set.subset_union_left) (hi.mono_set Set.subset_union_right)
      simpa only [one_mul] using (show (∫ x in Ω_phys, ⟪fcmStrain (Φ i) x,
        Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) = _ from hu)
  have hA_off : A 0 1 = 0 ∧ A 1 0 = 0 := ⟨by
    rw [hA_split, setIntegral_eq_zero_of_forall_eq_zero (hzc 0 1 (by decide)),
      setIntegral_eq_zero_of_forall_eq_zero (hzf 0 1 (by decide)), add_zero], by
    rw [hA_split, setIntegral_eq_zero_of_forall_eq_zero (hzc 1 0 (by decide)),
      setIntegral_eq_zero_of_forall_eq_zero (hzf 1 0 (by decide)), add_zero]⟩
  have hA11_eq : A 1 1 =
      ⟪M₁, Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1) M₁⟫_ℝ := by
    have hfe : ∫ x in fullBox, ⟪fcmStrain (Φ 1) x,
        Elasticity.applyMatrix (C x) (fcmStrain (Φ 1) x)⟫_ℝ =
        ∫ _ in fullBox, ⟪M₁, Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1) M₁⟫_ℝ :=
      setIntegral_congr_fun hfm fun x hx ↦ by dsimp [C]; rw [hs_full1 x hx]
    rw [hA_split, setIntegral_eq_zero_of_forall_eq_zero (hzc 1 1 (by decide)), zero_add, hfe,
      setIntegral_const, smul_eq_mul, Measure.real_def, hfv, ENNReal.toReal_one, one_mul]
  have hA11 : 1 ≤ A 1 1 := hA11_eq ▸ (by simpa [hM₁n] using hcoer M₁ hM₁s)
  have hA11_le : A 1 1 ≤ 3 := by
    have hM₁_tr : M₁.trace = 1 := by
      rw [Matrix.trace, Finset.sum_eq_single k₀ (fun i _ hi ↦ by simp [M₁, hi])
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
      simp [M₁]
    have hdev : ‖Elasticity.deviatoric M₁‖ ^ 2 ≤ 1 := by
      have hpy := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric M₁
      rw [hM₁n, hM₁_tr] at hpy
      have hnonneg : 0 ≤ (Fintype.card (Fin d) : ℝ)⁻¹ * (1 : ℝ) ^ 2 := by positivity
      linarith
    have hA11_val : A 1 1 = 1 + 2 * ‖Elasticity.deviatoric M₁‖ ^ 2 := by
      rw [hA11_eq, inner_applyMatrix_isotropicElasticity_of_isSymm 1 1 hM₁s,
        Fintype.card_fin, hM₁_tr]
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      field_simp [hd_ne]
    linarith
  have hA00 : 0 < A 0 0 := by
    let f := fun x ↦ ⟪fcmStrain (Φ 0) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ 0) x)⟫_ℝ
    have hint_cut : IntegrableOn f (cutBox d h_c) volume :=
      (show IntegrableOn f Ω_phys volume by
        have h' := hΦ_vol 0 0; simp only [one_mul] at h'; exact h').mono_set Set.subset_union_left
    have hnn : 0 ≤ᵐ[volume.restrict (cutBox d h_c)] f :=
      Filter.Eventually.of_forall fun _ ↦ (sq_nonneg _).trans (hcoer _ (isSymm_fcmStrain _ _))
    have hhc_pos : 0 < h_c := Real.rpow_pos_of_pos hη0 _
    have hsub_supp : boxIcc d (h_c / 2) h_c ⊆ Function.support f ∩ cutBox d h_c := fun x hx ↦ by
      change ∀ k, x k ∈ Set.Icc (h_c / 2) h_c at hx
      have hxb : x ∈ cutBox d h_c := fun k ↦ ⟨by linarith [(hx k).1], (hx k).2⟩
      have hpos : 0 < fcmStrain u₀ x k₀ k₀ := by
        dsimp only [u₀]
        rw [fcmStrain_apply, deformationMatrix_qpMonomial_smul, fderiv_qpMonomial_single]
        have h2 : ∀ a : ℝ, (1 / 2 : ℝ) * (a + a) = a := fun a ↦ by ring
        simp only [e₀, cutCellWitnessE0, k₀, PiLp.single_apply, ↓reduceIte, mul_one, h2]
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
        exact mul_pos (mul_pos hp_pos (pow_pos (by linarith [(hx k₀).1]) _))
          (Finset.prod_pos fun m _ ↦ pow_pos (by linarith [(hx m).1]) _)
      have hne : fcmStrain (Φ 0) x ≠ 0 := fun h0 ↦ by
        rw [hs_cut0 x hxb] at h0
        exact hpos.ne' (congrFun (congrFun h0 k₀) k₀)
      exact ⟨(lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hne))
        (hcoer _ (isSymm_fcmStrain _ _))).ne', hxb⟩
    have hsupp_pos : 0 < volume (Function.support f ∩ cutBox d h_c) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
      rw [volume_boxIcc, show h_c - h_c / 2 = h_c / 2 by ring]
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) d
    rw [hA_split, setIntegral_eq_zero_of_forall_eq_zero (hzf 0 0 (by decide)), add_zero]
    exact (setIntegral_pos_iff_support_of_nonneg_ae hnn hint_cut).mpr hsupp_pos
  have hA : A.PosDef := by
    rw [show A = Matrix.diagonal ![A 0 0, A 1 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA_off.1, hA_off.2]]
    exact Matrix.PosDef.diagonal fun i ↦ by
      fin_cases i <;> [simpa using hA00; simpa using lt_of_lt_of_le one_pos hA11]
  have hC_le : ∀ x ∈ cutBox d h_c, ∀ (M : Matrix (Fin d) (Fin d) ℝ), M.IsSymm →
      ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ ≤ max (d : ℝ) 2 * ‖M‖ ^ 2 := fun _ _ M hM ↦ by
    dsimp [C]; rw [inner_applyMatrix_isotropicElasticity_of_isSymm 1 1 hM]
    conv_rhs => rw [Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric]
    rw [mul_add]; simp only [Fintype.card_fin, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left (d : ℝ) 2)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right (le_max_right (d : ℝ) 2) (sq_nonneg _))
  have hΦ_out : ∀ x ∈ Ω_phys \ cutBox d h_c, Φ 0 x = 0 ∧ fcmStrain (Φ 0) x = 0 := fun x hx ↦
    let hxf : x ∈ fullBox := (hx.1).resolve_left hx.2
    ⟨hU₁_0 x (hsub₁ hxf), fcmStrain_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (hU₁.mem_nhds (hsub₁ hxf)) hU₁_0)⟩
  have hc_full : dotProduct (Pi.single (1 : Fin 2) (1 : ℝ)) (Pi.single (1 : Fin 2) 1) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hray_full : (1 : ℝ) ≤
      dotProduct (Pi.single (1 : Fin 2) (1 : ℝ)) (A *ᵥ Pi.single (1 : Fin 2) 1) := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hA11
  obtain ⟨hfrac_cut, hC_cut_pos, hcond_ge⟩ := spectralCond_fcmStiffness_ge_cutCell_scaling hd hp
    hη0 hη1 Ω_phys hΩ_inter 0 (fun _ ↦ 1) 0 C Φ hΦ_diff hΦ_vol hΦ_dir hA one_pos
    (fun _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) (by positivity) hC_le 0 e₀ he₀
    (fun x hx ↦ hU₀_0 x (hsub₀ hx)) hΦ_out (by simp) hc_full one_pos hray_full
  have hmin_frac : meshMinVolumeFraction volume Ω_phys T = η := by
    have hff : elemVolumeFraction volume Ω_phys fullBox = 1 :=
      elemVolumeFraction_eq_one_of_subset volume Set.subset_union_right
        (by rw [hfv]; exact one_ne_zero)
        (by rw [hfv]; exact ENNReal.one_ne_top)
    rw [meshMinVolumeFraction_def]
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by dsimp [T]; exact hfrac_cut))
      ((Finset.le_inf'_iff _ _).mpr fun t _ ↦ by
        fin_cases t <;> dsimp [T]
        · exact hfrac_cut.ge
        · change η ≤ elemVolumeFraction volume Ω_phys fullBox; exact hη1.trans hff.symm.le)
  exact ⟨hΦ_diff, hΦ_vol, hΦ_dir, hA, fun x hx ↦ hU₀_0 x (hsub₀ hx), hΦ_out, hray_full,
    hA11_le, hfrac_cut, hmin_frac, hC_cut_pos, hcond_ge⟩

/-- Concrete `η`-independent 2-DOF FCM witness `(Φ, e₀)` exhibiting all non-vacuity
properties of `spectralCond_fcmStiffness_ge_cutCell_scaling` and the scaling lower bound
`κ(A) ≥ (1 / C_cut) * η ^ (-(2p + 1 - 2/d))` uniformly across `0 < η ≤ 1`. -/
theorem exists_fcmStiffness_cutCell_scaling_witness {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) :
    ∃ (Φ : Fin 2 → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      (e₀ : EuclideanSpace ℝ (Fin d)),
      ‖e₀‖ = 1 ∧
      (∀ x ∈ cutBox d 1, Φ 0 x = qpMonomial d p x • e₀) ∧
      (∀ x ∈ {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3},
        Φ 0 x = 0 ∧ fcmStrain (Φ 0) x = 0) ∧
      (∀ x ∈ cutBox d 1, Φ 1 x = 0 ∧ fcmStrain (Φ 1) x = 0) ∧
      (∀ x ∈ {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3},
        Φ 1 x = (x ⟨0, hd⟩) • e₀ ∧ ‖fcmStrain (Φ 1) x‖ = 1) ∧
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        ∃ (hΦ_diff : ∀ i, ∀ᵐ x ∂(volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪
              {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3})),
            DifferentiableAt ℝ (Φ i) x)
          (hΦ_vol : ∀ i j, Integrable (fun x ↦ (1 : ℝ) * ⟪fcmStrain (Φ i) x,
            Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1)
              (fcmStrain (Φ j) x)⟫_ℝ)
            (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪
              {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3})))
          (hΦ_dir : ∀ i j, Integrable (fun x ↦ (0 : ℝ) * ⟪Φ i x, Φ j x⟫_ℝ) (0 : Measure _))
          (hA : (fcmStiffnessMatrix (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪
            {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3}))
            0 (fun _ ↦ 1) 0 (fun _ ↦ Elasticity.isotropicElasticity 1 1)
            Φ hΦ_diff hΦ_vol hΦ_dir).PosDef),
          (∀ x ∈ cutBox d (η ^ (1 / (d : ℝ))), Φ 0 x = qpMonomial d p x • e₀) ∧
          (∀ x ∈ (cutBox d (η ^ (1 / (d : ℝ))) ∪
              {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3}) \
              cutBox d (η ^ (1 / (d : ℝ))), Φ 0 x = 0 ∧ fcmStrain (Φ 0) x = 0) ∧
          (1 : ℝ) ≤ dotProduct (Pi.single (1 : Fin 2) (1 : ℝ))
            ((fcmStiffnessMatrix (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪
              {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3}))
              0 (fun _ ↦ 1) 0 (fun _ ↦ Elasticity.isotropicElasticity 1 1)
              Φ hΦ_diff hΦ_vol hΦ_dir) *ᵥ Pi.single (1 : Fin 2) 1) ∧
          (fcmStiffnessMatrix (volume.restrict (cutBox d (η ^ (1 / (d : ℝ))) ∪
            {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3}))
            0 (fun _ ↦ 1) 0 (fun _ ↦ Elasticity.isotropicElasticity 1 1)
            Φ hΦ_diff hΦ_vol hΦ_dir) 1 1 ≤ 3 ∧
          elemVolumeFraction volume (cutBox d (η ^ (1 / (d : ℝ))) ∪
            {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3})
            (cutBox d 1) = η ∧
          meshMinVolumeFraction volume (cutBox d (η ^ (1 / (d : ℝ))) ∪
            {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3})
            ![cutBox d 1,
              {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, y k ∈ Set.Icc (2 : ℝ) 3}] = η ∧
          0 < (1 : ℝ) * max (d : ℝ) 2 * ((d : ℝ) * (p : ℝ) ^ 2 /
            ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))) ∧
          (1 / ((1 : ℝ) * max (d : ℝ) 2 * ((d : ℝ) * (p : ℝ) ^ 2 /
            ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1) ^ (d - 1))))) *
              η ^ (-(2 * (p : ℝ) + 1 - 2 / (d : ℝ))) ≤ hA.spectralCond :=
  let hp_props := cutCellWitnessPhi_props d p hd
  ⟨cutCellWitnessPhi d p hd, cutCellWitnessE0 hd, cutCellWitnessE0_norm hd,
    hp_props.1, hp_props.2.1, hp_props.2.2.1, hp_props.2.2.2,
    fun {_} hη0 hη1 ↦ cutCellWitnessPhi_at_eta hd hp hη0 hη1⟩
end CutCellQpConditioning

/-! ### 2. Remark 1: Failure of Jacobi Scaling vs. Element-Block Schwarz on a `2 × 2` Cut Cell -/
section Remark1JacobiFailure
/-- One-dimensional `2`-DOF cut-cell basis `φ₀(x) = x`, `φ₁(x) = x + x^2 / 2`. -/
noncomputable def cutCellBasis1D (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := match i with
  | 0 => (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  | 1 => (x 0 + (x 0) ^ 2 / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
/-- Definitional expansion of `cutCellBasis1D`. -/
theorem cutCellBasis1D_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    cutCellBasis1D i x = match i with
      | 0 => (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      | 1 => (x 0 + (x 0) ^ 2 / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  fin_cases i <;> rfl
/-- Linear mode `cutCellBasis1D 0 x = (x 0) • e₀`. -/
@[simp] theorem cutCellBasis1D_zero (x : EuclideanSpace ℝ (Fin 1)) :
    cutCellBasis1D 0 x = (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [cutCellBasis1D_def]
/-- Quadratic mode `cutCellBasis1D 1 x = (x 0 + (x 0) ^ 2 / 2) • e₀`. -/
@[simp] theorem cutCellBasis1D_one (x : EuclideanSpace ℝ (Fin 1)) :
    cutCellBasis1D 1 x = (x 0 + (x 0) ^ 2 / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [cutCellBasis1D_def]
/-- Explicit `2 × 2` cut-cell stiffness matrix on `[0, η]`. -/
noncomputable def cutCellStiffness2x2 (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![η, η + η ^ 2 / 2], ![η + η ^ 2 / 2, η + η ^ 2 + η ^ 3 / 3]]
/-- Definitional expansion of `cutCellStiffness2x2`. -/
theorem cutCellStiffness2x2_def (η : ℝ) : cutCellStiffness2x2 η =
    Matrix.of ![![η, η + η ^ 2 / 2], ![η + η ^ 2 / 2, η + η ^ 2 + η ^ 3 / 3]] := by rfl
/-- Exact symmetry of `cutCellStiffness2x2 η`. -/
theorem isSymm_cutCellStiffness2x2 (η : ℝ) : (cutCellStiffness2x2 η).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Exact equality between `cutCellStiffness2x2 η` and the 1D FCM stiffness matrix of
`cutCellBasis1D` on `cutBox 1 η` with `Elasticity.isotropicElasticity 1 1`. -/
theorem fcmStiffness_cutCellBasis1D_eq {η : ℝ} (hη : 0 ≤ η) :
    let μΩ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (cutBox 1 η)
    let C : EuclideanSpace ℝ (Fin 1) → Elasticity.FourthOrderTensor (Fin 1) :=
      fun _ ↦ Elasticity.isotropicElasticity 1 1
    ∃ (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (cutCellBasis1D i) x)
      (hΦ_vol : ∀ i j, Integrable (fun x ↦ (1 : ℝ) * ⟪fcmStrain (cutCellBasis1D i) x,
        Elasticity.applyMatrix (C x) (fcmStrain (cutCellBasis1D j) x)⟫_ℝ) μΩ)
      (hΦ_dir : ∀ i j, Integrable (fun x ↦ (0 : ℝ) * ⟪cutCellBasis1D i x, cutCellBasis1D j x⟫_ℝ)
        (0 : Measure _)),
      fcmStiffnessMatrix μΩ 0 (fun _ ↦ 1) 0 C cutCellBasis1D hΦ_diff hΦ_vol hΦ_dir =
        cutCellStiffness2x2 η := by
  intro μΩ C; let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hd0 : ∀ x, HasFDerivAt (cutCellBasis1D 0) (P.smulRight e₀) x := fun x ↦ by
    convert (P.hasFDerivAt (x := x)).smul_const e₀; ext y; simp [P, e₀]
  have hd1 : ∀ x, HasFDerivAt (cutCellBasis1D 1) (((1 + x 0) • P).smulRight e₀) x := fun x ↦ by
    convert ((P.hasFDerivAt (x := x)).add
      (((P.hasFDerivAt (x := x)).pow 2).mul_const (2 : ℝ)⁻¹)).smul_const e₀
    · ext y; simp [cutCellBasis1D, P, e₀, div_eq_mul_inv]
    · ext v; simp [P]; ring
  have hΦ_diff : ∀ i : Fin 2, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (cutCellBasis1D i) x := fun i ↦
    Filter.Eventually.of_forall fun x ↦ by
      fin_cases i <;> [exact (hd0 x).differentiableAt; exact (hd1 x).differentiableAt]
  have hstrain : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
      fcmStrain (cutCellBasis1D i) x =
        Matrix.of fun _ _ ↦ if i = 0 then (1 : ℝ) else 1 + x 0 := fun i x ↦ by
    have hf : Matrix.deformationMatrix (cutCellBasis1D i) x =
        Matrix.of fun _ _ ↦ if i = 0 then (1 : ℝ) else 1 + x 0 := by
      apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro r; apply PiLp.ext; intro k
      fin_cases k; rw [Matrix.deformationMatrix_mulVec]; fin_cases i <;> dsimp
      · rw [(hd0 x).fderiv]; simp [P, e₀, Matrix.mulVec, dotProduct]
      · rw [(hd1 x).fderiv]; simp [P, e₀, Matrix.mulVec, dotProduct]
    ext r s; fin_cases r; fin_cases s; simp [fcmStrain_apply, hf]; ring
  have hiso1 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 1) M = M := fun M ↦ by
    have hM : M.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
    ext i j; fin_cases i; fin_cases j
    rw [Elasticity.isotropicElasticity_def, Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hM]
    simp [Elasticity.deviatoric_def, Matrix.trace]
  have hint_fn : ∀ f : ℝ → ℝ, Continuous f →
      Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) μΩ := fun f hf ↦ by
    have hprod : Integrable (fun y : Fin 1 → ℝ ↦ ∏ m : Fin 1, f (y m))
        (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) η)) :=
      Integrable.fintype_prod fun _ ↦ hf.continuousOn.integrableOn_Icc
    simpa only [Function.comp_def, Fin.prod_univ_one] using
      ((measurePreserving_cutBox 1 η).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding).mpr hprod
  have hp : ∀ k : ℕ, ∫ x in cutBox 1 η, (x 0) ^ k = η ^ (k + 1) / ((k : ℝ) + 1) := fun k ↦ by
    have hmap := (measurePreserving_cutBox 1 η).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 1 → ℝ ↦ ∏ m : Fin 1, (y m) ^ k)
    rw [MeasureTheory.integral_fintype_prod_eq_prod (fun (_ : Fin 1) (t : ℝ) ↦ t ^ k)] at hmap
    simp_rw [Fin.prod_univ_one] at hmap; exact hmap.trans (intervalIntegral_pow_zero_to η hη k)
  have hent (a b c : ℝ) {g : EuclideanSpace ℝ (Fin 1) → ℝ}
      (hg : ∀ x, g x = a + b * x 0 + c * (x 0) ^ 2) :
      ∫ x in cutBox 1 η, g x = a * η + b * (η ^ 2 / 2) + c * (η ^ 3 / 3) := by
    have hk : ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ k) μΩ :=
      fun k ↦ hint_fn (fun t ↦ t ^ k) (by fun_prop)
    have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ b * (x 0) ^ 1 + c * (x 0) ^ 2) μΩ :=
      ((hk 1).const_mul b).add ((hk 2).const_mul c)
    simp_rw [hg]; change ∫ x, (a + b * x 0 + c * (x 0) ^ 2) ∂μΩ = _
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ a + b * x 0 + c * (x 0) ^ 2) =
      fun x ↦ a * (x 0) ^ 0 + (b * (x 0) ^ 1 + c * (x 0) ^ 2) by ext; ring,
      integral_add ((hk 0).const_mul a) h12,
      integral_add ((hk 1).const_mul b) ((hk 2).const_mul c),
      integral_const_mul, integral_const_mul, integral_const_mul, hp 0, hp 1, hp 2]; ring
  have hΦ_vol : ∀ i j, Integrable (fun x ↦ (1 : ℝ) * ⟪fcmStrain (cutCellBasis1D i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (cutCellBasis1D j) x)⟫_ℝ) μΩ := fun i j ↦ by
    dsimp only [C]; simp_rw [hstrain, hiso1, one_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_one, Matrix.of_apply]
    exact hint_fn (fun t ↦ (if i = 0 then 1 else 1 + t) * (if j = 0 then 1 else 1 + t))
      (by split_ifs <;> fun_prop)
  refine ⟨hΦ_diff, hΦ_vol, fun _ _ ↦ integrable_zero_measure, ?_⟩
  ext i j; rw [fcmStiffnessMatrix_apply, fcmBilinearEval_def, integral_zero_measure, add_zero]
  dsimp only [C, μΩ]; simp_rw [hstrain, hiso1, one_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Fin.sum_univ_one, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> dsimp [cutCellStiffness2x2]
  · rw [hent 1 0 0 fun _ ↦ by ring]; ring
  · rw [hent 1 1 0 fun _ ↦ by ring]; ring
  · rw [hent 1 1 0 fun _ ↦ by ring]; ring
  · rw [hent 1 2 1 fun _ ↦ by ring]; ring
/-- Positive definiteness of `cutCellStiffness2x2 η` for every `η > 0`. -/
theorem posDef_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) : (cutCellStiffness2x2 η).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_cutCellStiffness2x2 η)) fun c hc ↦ ?_
  rw [star_trivial, show dotProduct c (cutCellStiffness2x2 η *ᵥ c) =
      η * (c 0 + c 1 * (1 + η / 2)) ^ 2 + (η ^ 3 / 12) * c 1 ^ 2 by
    simp [cutCellStiffness2x2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (by ext i; fin_cases i <;> [exact h0; exact hc1])
    simp [hc1, mul_pos hη (sq_pos_of_ne_zero hc0)]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hη.le (sq_nonneg _))
      (mul_pos (div_pos (pow_pos hη 3) (by norm_num)) (sq_pos_of_ne_zero hc1))
/-- Jacobi-scaled cut-cell stiffness matrix `D^{-1/2} A D^{-1/2}` (`D = diag(A)`). -/
noncomputable def cutCellJacobiScaled (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Dinv := Matrix.diagonal fun i : Fin 2 ↦ (Real.sqrt (cutCellStiffness2x2 η i i))⁻¹
  Dinv * cutCellStiffness2x2 η * Dinv
/-- Definitional expansion of `cutCellJacobiScaled`. -/
theorem cutCellJacobiScaled_def (η : ℝ) : cutCellJacobiScaled η =
    (Matrix.diagonal fun i : Fin 2 ↦ (Real.sqrt (cutCellStiffness2x2 η i i))⁻¹) *
      cutCellStiffness2x2 η *
      (Matrix.diagonal fun i : Fin 2 ↦ (Real.sqrt (cutCellStiffness2x2 η i i))⁻¹) := by rfl
/-- Unit diagonal `(D^{-1/2} A D^{-1/2})_{ii} = 1` for `η > 0`. -/
theorem cutCellJacobiScaled_diag {η : ℝ} (hη : 0 < η) (i : Fin 2) :
    cutCellJacobiScaled η i i = 1 := by
  have hd : 0 < cutCellStiffness2x2 η i i := (posDef_cutCellStiffness2x2 hη).diag_pos
  have he : cutCellJacobiScaled η i i = (Real.sqrt (cutCellStiffness2x2 η i i))⁻¹ *
      (cutCellStiffness2x2 η i i * (Real.sqrt (cutCellStiffness2x2 η i i))⁻¹) := by
    fin_cases i <;>
      simp [cutCellJacobiScaled_def, Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
  rw [he, mul_left_comm, ← mul_inv, Real.mul_self_sqrt hd.le, mul_inv_cancel₀ hd.ne']
/-- Exact off-diagonal correlation `(D^{-1/2} A D^{-1/2})_{01} = (1 + η/2) / √(1 + η + η^2/3)`. -/
theorem cutCellJacobiScaled_offDiag {η : ℝ} (hη : 0 < η) :
    cutCellJacobiScaled η 0 1 = (1 + η / 2) / Real.sqrt (1 + η + η ^ 2 / 3) := by
  have hA00 : cutCellStiffness2x2 η 0 0 = η := rfl
  have hA11 : cutCellStiffness2x2 η 1 1 = η * (1 + η + η ^ 2 / 3) := by
    simp [cutCellStiffness2x2]; ring
  have hA01 : cutCellStiffness2x2 η 0 1 = η * (1 + η / 2) := by simp [cutCellStiffness2x2]; ring
  simp only [cutCellJacobiScaled_def, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    hA00, hA11, hA01, Fin.isValue, ↓reduceIte, zero_ne_one, zero_mul, mul_zero, add_zero, zero_add]
  rw [Real.sqrt_mul hη.le, mul_inv,
    show (Real.sqrt η)⁻¹ * (η * (1 + η / 2)) *
        ((Real.sqrt η)⁻¹ * (Real.sqrt (1 + η + η ^ 2 / 3))⁻¹) =
      ((Real.sqrt η)⁻¹ * (Real.sqrt η)⁻¹) * η *
        ((1 + η / 2) / Real.sqrt (1 + η + η ^ 2 / 3)) by ring,
    ← mul_inv, Real.mul_self_sqrt hη.le, inv_mul_cancel₀ hη.ne', one_mul]
/-- As `η → 0⁺`, the off-diagonal correlation `(D^{-1/2} A D^{-1/2})_{01} → 1`. -/
theorem tendsto_cutCellJacobiScaled_offDiag :
    Filter.Tendsto (fun η ↦ cutCellJacobiScaled η 0 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hc : ContinuousAt (fun η : ℝ ↦ (1 + η / 2) / Real.sqrt (1 + η + η ^ 2 / 3)) 0 := by
    fun_prop (disch := norm_num)
  exact ((show Filter.Tendsto (fun η : ℝ ↦ (1 + η / 2) / Real.sqrt (1 + η + η ^ 2 / 3))
    (nhds 0) (nhds 1) by simpa using hc.tendsto).mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun _ hη ↦ (cutCellJacobiScaled_offDiag hη).symm)
/-- Positive definiteness of `cutCellJacobiScaled η` for `η > 0`. -/
theorem posDef_cutCellJacobiScaled {η : ℝ} (hη : 0 < η) : (cutCellJacobiScaled η).PosDef := by
  let Dinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ (Real.sqrt (cutCellStiffness2x2 η i i))⁻¹
  have hinj : Function.Injective Dinv.vecMul := fun _ _ hxy ↦ by
    ext i; exact mul_right_cancel₀ (inv_ne_zero
      (Real.sqrt_pos.mpr (posDef_cutCellStiffness2x2 hη).diag_pos).ne')
      (by simpa only [Dinv, Matrix.vecMul_diagonal] using congr_fun hxy i)
  simpa only [cutCellJacobiScaled_def, Dinv, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.diagonal_transpose] using (posDef_cutCellStiffness2x2 hη).mul_mul_conjTranspose_same hinj
/-- **Remark 1 (failure of Jacobi diagonal scaling)**: for `η > 0`,
`κ₂(D^{-1/2} A D^{-1/2}) ≥ 12 * η^(-2)`. -/
theorem spectralCond_cutCellJacobiScaled_ge {η : ℝ} (hη0 : 0 < η) :
    12 * η ^ (-2 : ℝ) ≤ (posDef_cutCellJacobiScaled hη0).spectralCond := by
  let hAJ := posDef_cutCellJacobiScaled hη0; have hsym := hAJ.isHermitian.isSymm
  have hd0 := cutCellJacobiScaled_diag hη0 0; have hd1 := cutCellJacobiScaled_diag hη0 1
  have hoff := cutCellJacobiScaled_offDiag hη0
  have hden : 0 < Real.sqrt (1 + η + η ^ 2 / 3) := Real.sqrt_pos.mpr (by positivity)
  have hoff_pos : 0 < cutCellJacobiScaled η 0 1 := by rw [hoff]; positivity
  have hoff_lt : cutCellJacobiScaled η 0 1 < 1 := by
    rw [hoff, div_lt_one hden]; exact (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
  have h10 : cutCellJacobiScaled η 1 0 = cutCellJacobiScaled η 0 1 := (hsym.apply 1 0).symm
  have hmax : 1 ≤ hsym.maxEigenvalue := by
    let vp : Fin 2 → ℝ := ![1, 1]; have hle := hsym.dotProduct_mulVec_le_maxEigenvalue_mul vp
    rw [show dotProduct vp vp = 2 by simp [vp, dotProduct, Fin.sum_univ_two]; norm_num,
      show dotProduct vp (cutCellJacobiScaled η *ᵥ vp) = 2 * (1 + cutCellJacobiScaled η 0 1) by
        simp [vp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hd0, hd1, h10]; ring] at hle
    linarith
  have hmin : hsym.minEigenvalue ≤ η ^ 2 / 12 := by
    let vm : Fin 2 → ℝ := ![1, -1]
    have h1sq : 1 - (cutCellJacobiScaled η 0 1) ^ 2 = (η ^ 2 / 12) / (1 + η + η ^ 2 / 3) := by
      rw [hoff, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : 1 + η + η ^ 2 / 3 ≠ 0)]; ring
    have h1s : 1 - cutCellJacobiScaled η 0 1 ≤ η ^ 2 / 12 := by
      rw [show 1 - cutCellJacobiScaled η 0 1 =
          (1 - (cutCellJacobiScaled η 0 1) ^ 2) / (1 + cutCellJacobiScaled η 0 1) by
        field_simp [(by linarith : 1 + cutCellJacobiScaled η 0 1 ≠ 0)]; ring,
        h1sq, div_le_iff₀ (by linarith)]
      exact (div_le_self (by positivity) (by linarith [sq_nonneg η])).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    have hle := hsym.minEigenvalue_mul_dotProduct_le vm
    rw [show dotProduct vm vm = 2 by simp [vm, dotProduct, Fin.sum_univ_two]; norm_num,
      show dotProduct vm (cutCellJacobiScaled η *ᵥ vm) = 2 * (1 - cutCellJacobiScaled η 0 1) by
        simp [vm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hd0, hd1, h10]; ring] at hle
    linarith
  have hdiv : 1 / (η ^ 2 / 12) ≤ hAJ.spectralCond := by
    rw [Matrix.PosDef.spectralCond_def]
    exact div_le_div₀ hAJ.maxEigenvalue_pos.le hmax hAJ.isSymm_minEigenvalue_pos hmin
  rw [show η ^ (-2 : ℝ) = (η ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη0.le, Real.rpow_natCast]]
  linarith [show 1 / (η ^ 2 / 12) = 12 * (η ^ 2)⁻¹ by ring]
/-- **Remark 1 (element-block Schwarz optimality)**: a single element block achieves `S * A = 1`
and condition number `1` on `cutCellStiffness2x2 η`. -/
theorem cutCell_singleBlock_schwarz_eq_one {η : ℝ} (hη : 0 < η) :
    blockSchwarzPrecond (cutCellStiffness2x2 η) (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 2))) *
        cutCellStiffness2x2 η = 1 ∧
      (posDef_pcgPrecondMatrix (posDef_cutCellStiffness2x2 hη)
        (posDef_blockSchwarzPrecond (posDef_cutCellStiffness2x2 hη)
          (ℬ := fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 2)))
          (fun _ ↦ ⟨0, Finset.mem_univ _⟩))).spectralCond = 1 := by
  let A := cutCellStiffness2x2 η
  let ℬ : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
  have hA : A.PosDef := posDef_cutCellStiffness2x2 hη
  have hcov : ∀ i : Fin 2, ∃ b : Fin 1, i ∈ ℬ b := fun _ ↦ ⟨0, Finset.mem_univ _⟩
  change blockSchwarzPrecond A ℬ * A = 1 ∧ (posDef_pcgPrecondMatrix hA
    (posDef_blockSchwarzPrecond hA hcov)).spectralCond = 1
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hS : blockSchwarzPrecond A ℬ = A⁻¹ := by
    rw [show blockSchwarzPrecond A ℬ =
      blockSchwarzPrecond A (fun _ : Unit ↦ (Finset.univ : Finset (Fin 2))) by
      rw [blockSchwarzPrecond_eq_sum, blockSchwarzPrecond_eq_sum, Fin.sum_univ_one,
        Fintype.sum_unique], blockSchwarzPrecond_univ]
  let R := CFC.sqrt A⁻¹
  have hR : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hR_det : IsUnit R.det := by
    rw [hA.inv.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.inv.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hA.inv.det_pos).ne'.isUnit
  have hP_eq : pcgPrecondMatrix A (blockSchwarzPrecond A ℬ) = 1 := by
    rw [pcgPrecondMatrix_def, hS]
    conv_lhs => rw [← Matrix.mul_one (R * A * R), ← Matrix.mul_nonsing_inv R hR_det]
    rw [show R * A * R * (R * R⁻¹) = R * (A * (R * R)) * R⁻¹ by simp only [Matrix.mul_assoc],
      hR, Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hR_det]
  refine ⟨by rw [hS]; exact Matrix.nonsing_inv_mul A hA_det,
    le_antisymm ?_ (Matrix.PosDef.one_le_spectralCond _)⟩
  simpa using (posDef_pcgPrecondMatrix hA
    (posDef_blockSchwarzPrecond hA hcov)).spectralCond_le_of_rayleigh_bounds one_pos
    (fun _ ↦ by rw [hP_eq, Matrix.one_mulVec, one_mul])
    (fun _ ↦ by rw [hP_eq, Matrix.one_mulVec, one_mul])
end Remark1JacobiFailure

end Papers.arxiv_1809_00828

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

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_1809_00828.FiniteCellWeakForm
public import Papers.arxiv_1809_00828.MultiLevelHpDefs
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import PaperLib.Algebra.BigOperators.ProdSubProd
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev–Korn Bridge for Multi-Level $hp$ Finite Cell Discretizations

Connects Section 2.2 $C^0$ MLHP bases with `TauCeti.PDE` Sobolev/Korn/trace APIs, stiffness
coercivity, and curved cut-domain witnesses (Section 2.1 Eq. (1),
Section 2.2, Remark 2 of `arXiv:1809.00828v1`).
-/

public section
namespace Papers.arxiv_1809_00828

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open TauCeti (W1p Wkp)
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

/-! ### 1. Lipschitz Regularity and a.e. Differentiability of Section 2.2 $C^0$ MLHP Bases -/
section BasisLipschitz

private lemma ae_differentiableAt_of_lipschitzWith {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x :=
  ((hf.locallyLipschitz.locallyLipschitzOn (s := univ)).ae_differentiableAt_of_mem
    (μ := volume) isOpen_univ).mono fun _ hx ↦ hx (mem_univ _)

/-- Every 1D dyadic hat function `hatBasis1D r v` is globally `2 ^ r`-Lipschitz. -/
theorem lipschitzWith_hatBasis1D (r v : ℕ) : LipschitzWith ((2 : ℝ≥0) ^ r) (hatBasis1D r v) := by
  have hlin : LipschitzWith ((2 : ℝ≥0) ^ r) (fun x : ℝ ↦ (2 : ℝ) ^ r * x - v) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, show (2 : ℝ) ^ r * x - v - ((2 : ℝ) ^ r * y - v) =
        (2 : ℝ) ^ r * (x - y) by ring, abs_mul, abs_of_nonneg (by positivity)]; simp
  rw [show hatBasis1D r v = hat1D ∘ fun x : ℝ ↦ (2 : ℝ) ^ r * x - v from
    funext (hatBasis1D_def r v)]
  simpa [one_mul] using lipschitzWith_hat1D.comp hlin

/-- Every 1D integrated-Legendre bubble function `bubbleBasis1D T deg` is globally Lipschitz. -/
theorem lipschitzWith_bubbleBasis1D {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (bubbleBasis1D T deg) := by
  let a := leftCoord T.level T.idx; let b := rightCoord T.level T.idx
  have hab := (leftCoord_lt_rightCoord T.level T.idx).le
  have haff : cellAffineMap T = fun x ↦ (2 * x - (a + b)) / (b - a) := funext (cellAffineMap_def T)
  let p : ℝ → ℝ := fun x ↦ (Quadrature.integratedLegendre (deg + 1)).eval (cellAffineMap T x)
  have hdp : ∀ x, HasDerivAt p ((Quadrature.integratedLegendre (deg + 1)).derivative.eval
      (cellAffineMap T x) * (2 / (b - a))) x := fun x ↦ (Polynomial.hasDerivAt _ _).comp x <| by
    rw [haff]; convert (((hasDerivAt_id x).const_mul 2).sub_const (a + b)).div_const (b - a)
      using 1
    · dsimp only [a, b]; rfl
    · ring
  have hcont : Continuous (deriv p) := by
    rw [show deriv p = fun x ↦ (Quadrature.integratedLegendre (deg + 1)).derivative.eval
        (cellAffineMap T x) * (2 / (b - a)) from funext fun x ↦ (hdp x).deriv, haff]
    exact ((Polynomial.continuous _).comp (((continuous_const.mul continuous_id).sub
      continuous_const).div_const _)).mul continuous_const
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  rw [show bubbleBasis1D T deg = (fun t : Icc a b ↦ p t.1) ∘ projIcc a b hab by
    ext x; by_cases hx : x ∈ Icc a b
    · rw [Function.comp_apply, projIcc_of_mem _ hx, bubbleBasis1D_of_mem_Icc deg hx]
    · rw [bubbleBasis1D_of_not_mem_Icc deg hx, Function.comp_apply]
      rcases not_and_or.mp hx with hlt | hgt
      · rw [projIcc_of_le_left _ (not_le.mp hlt).le]; dsimp only [p, a]
        rw [cellAffineMap_leftCoord, Quadrature.eval_neg_one_integratedLegendre]
      · rw [projIcc_of_right_le _ (not_le.mp hgt).le]; dsimp only [p, b]
        rw [cellAffineMap_rightCoord, Quadrature.eval_one_integratedLegendre]; simp]
  exact ⟨⟨M, hM0⟩ * 1, (lipschitzOnWith_iff_restrict.mp (Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ ↦ (hdp x).differentiableAt) (fun x hx ↦ by exact_mod_cast hM x hx)
    (convex_Icc a b))).comp (LipschitzWith.projIcc hab)⟩

/-- Every 1D multi-level `hp` basis function `basis1D φ` is globally Lipschitz. -/
theorem lipschitzWith_basis1D {N₀ p : ℕ} (φ : BasisId1D N₀ p) :
    ∃ K : ℝ≥0, LipschitzWith K (basis1D φ) := by
  cases φ with
  | linear r v => exact ⟨_, by simpa [basis1D_linear] using lipschitzWith_hatBasis1D r v⟩
  | bubble T deg => simpa [basis1D_bubble] using lipschitzWith_bubbleBasis1D T deg

/-- Every `d`-dimensional tensor-product `C^0` MLHP basis function `basis Φ` is Lipschitz. -/
theorem lipschitzWith_basis {d N₀ p : ℕ} (Φ : BasisId d N₀ p) :
    ∃ K : ℝ≥0, LipschitzWith K (basis Φ) := by
  choose K1 hK1 using fun k : Fin d ↦ lipschitzWith_basis1D (Φ k)
  have hbound : ∀ k : Fin d, ∃ B : ℝ, ∀ t : ℝ, |basis1D (Φ k) t| ≤ B := fun k ↦ by
    cases hk : Φ k with
    | linear r v => exact ⟨1, fun t ↦ by
        rw [basis1D_linear, hatBasis1D_def, abs_of_nonneg (hat1D_nonneg _)]
        exact hat1D_le_one _⟩
    | bubble T deg =>
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (lipschitzWith_bubbleBasis1D T deg.val).choose_spec.continuous.continuousOn
      refine ⟨max B 0, fun t ↦ ?_⟩
      by_cases ht : t ∈ Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx)
      · rw [basis1D_bubble]
        exact le_trans (by simpa [Real.norm_eq_abs] using hB t ht) (le_max_left _ _)
      · rw [basis1D_bubble, bubbleBasis1D_of_not_mem_Icc _ ht, abs_zero]; exact le_max_right _ _
  choose B1 hB1 using hbound; let C : ℝ := 1 + ∑ k : Fin d, max (B1 k) 0
  have hC : 0 ≤ C := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ le_max_right (B1 k) 0]
  have hBC : ∀ k : Fin d, ∀ t : ℝ, |basis1D (Φ k) t| ≤ C := fun k t ↦ (hB1 k t).trans <|
    (le_max_left _ _).trans <| (Finset.single_le_sum (fun j _ ↦ le_max_right (B1 j) 0)
      (Finset.mem_univ k)).trans (by linarith)
  let K0 : ℝ≥0 := ⟨C ^ (d - 1), pow_nonneg hC _⟩
  refine ⟨K0 * ∑ k : Fin d, K1 k, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, basis_def, basis_def]
  have hsum : ∑ k : Fin d, |basis1D (Φ k) (x k) - basis1D (Φ k) (y k)| ≤
      (∑ k : Fin d, (K1 k : ℝ)) * dist x y := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Real.dist_eq]; exact ((hK1 k).dist_le_mul (x k) (y k)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y k) (K1 k).2)
  refine (Finset.abs_prod_sub_prod_le (Finset.univ : Finset (Fin d))
    (f := fun k ↦ basis1D (Φ k) (x k)) (g := fun k ↦ basis1D (Φ k) (y k)) hC
    (fun k _ ↦ hBC k (x k)) (fun k _ ↦ hBC k (y k))).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, NNReal.coe_mul, NNReal.coe_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (pow_nonneg hC (d - 1))

/-- Euclidean-space version of `lipschitzWith_basis`. -/
theorem lipschitzWith_basisEuclid {d N₀ p : ℕ} (Φ : BasisId d N₀ p) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : EuclideanSpace ℝ (Fin d) ↦ basis Φ x) :=
  let ⟨K, hK⟩ := lipschitzWith_basis Φ
  ⟨K * 1, hK.comp (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d ↦ ℝ))⟩

/-- Every `d`-dimensional `C^0` MLHP basis function is locally Lipschitz on any `S ⊆ ℝ^d`. -/
theorem locallyLipschitzOn_basis {d N₀ p : ℕ} (Φ : BasisId d N₀ p)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    LocallyLipschitzOn S (fun x : EuclideanSpace ℝ (Fin d) ↦ basis Φ x) :=
  (lipschitzWith_basisEuclid Φ).choose_spec.locallyLipschitz.locallyLipschitzOn

/-- Every 1D hat function `hatBasis1D r v` is differentiable `volume`-a.e. on `S ⊆ ℝ`. -/
theorem ae_differentiableAt_hatBasis1D (r v : ℕ) (S : Set ℝ) :
    ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ (hatBasis1D r v) x :=
  ae_restrict_of_ae <| ae_differentiableAt_of_lipschitzWith (lipschitzWith_hatBasis1D r v)

/-- Every 1D bubble function `bubbleBasis1D T deg` is differentiable `volume`-a.e. on `S ⊆ ℝ`. -/
theorem ae_differentiableAt_bubbleBasis1D {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) (S : Set ℝ) :
    ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ (bubbleBasis1D T deg) x :=
  ae_restrict_of_ae <|
    ae_differentiableAt_of_lipschitzWith (lipschitzWith_bubbleBasis1D T deg).choose_spec

/-- Every `d`-dimensional `C^0` MLHP basis function `basis Φ` is differentiable a.e. on `S`. -/
theorem ae_differentiableAt_basis {d N₀ p : ℕ} (Φ : BasisId d N₀ p) (S : Set (Fin d → ℝ)) :
    ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ (basis Φ) x :=
  ae_restrict_of_ae <| ae_differentiableAt_of_lipschitzWith (lipschitzWith_basis Φ).choose_spec

/-- Euclidean-space version of `ae_differentiableAt_basis`. -/
theorem ae_differentiableAt_basisEuclid {d N₀ p : ℕ} (Φ : BasisId d N₀ p)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ∀ᵐ x ∂volume.restrict S,
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ basis Φ y) x :=
  ae_restrict_of_ae <|
    ae_differentiableAt_of_lipschitzWith (lipschitzWith_basisEuclid Φ).choose_spec

end BasisLipschitz

/-! ### 2. Sobolev $H^1(\Omega; \mathbb{R}^d)$ Embedding and Penalty Korn Inequality -/
section SobolevBridge

private lemma lp_pi_norm_sq_eq_integral {E I : Type*} [MeasurableSpace E] [Fintype I]
    {μ : Measure E} {f : I → Lp ℝ 2 μ} {g : I → E → ℝ} (hfg : ∀ i, (f i : E → ℝ) =ᵐ[μ] g i) :
    ‖WithLp.toLp 2 f‖ ^ 2 = ∫ x, ∑ i : I, (g i x) ^ 2 ∂μ := by
  have hsq : ∀ i : I, (fun x ↦ ‖(f i : E → ℝ) x‖ ^ 2) =ᵐ[μ] fun x ↦ (g i x) ^ 2 :=
    fun i ↦ (hfg i).mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [fun i : I ↦
    (Lp.integral_norm_sq_eq_norm_sq (f i)).symm.trans (integral_congr_ae (hsq i))]
  exact (integral_finsetSum Finset.univ fun i _ ↦
    (Lp.memLp (f i)).norm.integrable_sq.congr (hsq i)).symm

private lemma lp_euclid_norm_sq_eq_integral {E : Type*} {d : ℕ} [MeasurableSpace E]
    {μ : Measure E} {f : Fin d → Lp ℝ 2 μ} {u : E → EuclideanSpace ℝ (Fin d)}
    (hfu : ∀ k : Fin d, (f k : E → ℝ) =ᵐ[μ] fun x ↦ u x k) :
    ‖WithLp.toLp 2 f‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ :=
  (lp_pi_norm_sq_eq_integral hfu).trans <| integral_congr_ae (.of_forall fun x ↦ by
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs])

private lemma deformationMatrix_entry_eq {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    Matrix.deformationMatrix u x i j = (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply] using congrArg
    (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i)
    (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single j (1 : ℝ)))

private lemma measurable_fcmStrain_entry {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Measurable (fun x ↦ fcmStrain u x i j) := by
  have hd : ∀ a b : Fin d, Measurable (fun x ↦ Matrix.deformationMatrix u x a b) := fun a b ↦ by
    simp_rw [deformationMatrix_entry_eq u _ a b]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).measurable.comp
      (measurable_fderiv_apply_const ℝ u (EuclideanSpace.single b (1 : ℝ)))
  simp_rw [fcmStrain_apply]; exact measurable_const.mul ((hd i j).add (hd j i))

private lemma abs_fcmStrain_le_of_lipschitz {d : ℕ} {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : LipschitzWith K u)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : |fcmStrain u x i j| ≤ K := by
  have hd : ∀ a b : Fin d, |Matrix.deformationMatrix u x a b| ≤ K := fun a b ↦ by
    rw [deformationMatrix_entry_eq, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ a).trans (((fderiv ℝ u x).le_opNorm _).trans ?_)
    rw [show ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 by simp, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hu
  rw [fcmStrain_apply, abs_mul, abs_of_nonneg (by positivity)]
  linarith [abs_add_le (Matrix.deformationMatrix u x i j) (Matrix.deformationMatrix u x j i),
    hd i j, hd j i]

private lemma integrable_norm_fcmStrain_sq_of_lipschitz {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : LipschitzWith K u) :
    Integrable (fun x ↦ ‖fcmStrain u x‖ ^ 2) (volume.restrict (Ω : Set _)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  rw [show (fun x ↦ ‖fcmStrain u x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      (fcmStrain u x i j) ^ 2 from funext fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    Integrable.of_bound ((measurable_fcmStrain_entry u i j).pow_const 2).aestronglyMeasurable
      ((K : ℝ) ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) K.2).mpr (abs_fcmStrain_le_of_lipschitz hu x i j))

/-- **Lipschitz-to-Sobolev embedding**: every globally Lipschitz `u : ℝ^d → ℝ^d` on bounded open
`Ω ⊆ ℝ^d` defines `u_sob : SobolevH1Vec Ω` matching `u`, `fcmStrain u`, and `L²(Γ_D)` traces. -/
theorem exists_sobolevH1Vec_of_lipschitz {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : LipschitzWith K u) :
    ∃ u_sob : SobolevH1Vec Ω,
      (∀ k : Fin d, W1p.value (u_sob k) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ u x k) ∧
      ‖sobolevH1VecValueL u_sob‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖u x‖ ^ 2 ∂volume ∧
      ‖sobolevSymmStrainL u_sob‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖fcmStrain u x‖ ^ 2 ∂volume ∧
      ∀ (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
          (ΓD : Set (EuclideanSpace ℝ (Fin d))),
        ‖vecPartialBoundaryTraceL hd hΩ ΓD u_sob‖ ^ 2 =
          ∫ x in ΓD, ‖u x‖ ^ 2 ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hcomp : ∀ k : Fin d, ∃ w : W1p volume Ω 2,
      W1p.value w =ᵐ[volume.restrict (Ω : Set _)] (fun x ↦ u x k) ∧
      W1p.gradient w =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (fun y ↦ u y k) x) := fun k ↦ by
    have huk : LipschitzWith K (fun x ↦ u x k) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (u x - u y) k).trans
        (by rw [← dist_eq_norm]; exact hu.dist_le_mul x y)
    refine W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (MemLp.of_bound huk.continuous.aestronglyMeasurable (‖u 0‖ + (K : ℝ) * max R 0) ?_)
      (MemLp.of_bound (measurable_fderiv ℝ _).aestronglyMeasurable K
        (.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ huk))
      (huk.locallyLipschitz.locallyLipschitzOn (s := (Ω : Set _))).hasWeakFDerivOn_fderiv
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    calc ‖u x k‖ ≤ ‖u x‖ := PiLp.norm_apply_le (u x) k
      _ ≤ ‖u 0‖ + ‖u x - u 0‖ := by simpa [add_sub_cancel] using norm_add_le (u 0) (u x - u 0)
      _ ≤ ‖u 0‖ + (K : ℝ) * max R 0 := by
          gcongr; exact le_trans (by simpa [dist_eq_norm] using hu.dist_le_mul x 0)
            (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp (hR hx)).trans
              (le_max_left R 0)) K.2)
  choose w hw_val hw_grad using hcomp; let u_sob : SobolevH1Vec Ω := WithLp.toLp 2 w
  have hstr_ae : ∀ i j : Fin d, (sobolevSymmStrainL u_sob i j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] fun x ↦ fcmStrain u x i j := fun i j ↦ by
    have hij : ∀ a b : Fin d, (w1pPartialDerivL b (u_sob a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ Matrix.deformationMatrix u x a b := fun a b ↦ by
      filter_upwards [w1pPartialDerivL_apply_ae b (u_sob a), hw_grad a,
        ae_restrict_of_ae (ae_differentiableAt_of_lipschitzWith hu)] with x hx1 hx2 hxd
      rw [hx1, hx2, InnerProductSpace.toDual_symm_apply]
      exact (hxd.fderiv_piLp_apply a _).trans (deformationMatrix_entry_eq u x a b).symm
    rw [sobolevSymmStrainL_apply]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (w1pPartialDerivL j (u_sob i) +
        w1pPartialDerivL i (u_sob j)),
      Lp.coeFn_add (w1pPartialDerivL j (u_sob i)) (w1pPartialDerivL i (u_sob j)),
      hij i j, hij j i] with x h1 h2 ha hb
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul, ha, hb, fcmStrain_apply]
  refine ⟨u_sob, hw_val, ?_, ?_, fun hd hΩ ΓD ↦ ?_⟩
  · rw [show sobolevH1VecValueL u_sob = WithLp.toLp 2 (fun k ↦ W1p.value (u_sob k)) from
      PiLp.ext fun k ↦ sobolevH1VecValueL_apply u_sob k]
    exact lp_euclid_norm_sq_eq_integral hw_val
  · have hrow : ∀ i : Fin d, ‖sobolevSymmStrainL u_sob i‖ ^ 2 =
        ∫ x in (Ω : Set _), ∑ j : Fin d, (fcmStrain u x i j) ^ 2 ∂volume := fun i ↦ by
      rw [show sobolevSymmStrainL u_sob i = WithLp.toLp 2 (fun j ↦ sobolevSymmStrainL u_sob i j)
        from rfl]; exact lp_pi_norm_sq_eq_integral (hstr_ae i)
    rw [PiLp.norm_sq_eq_of_L2]; simp_rw [hrow]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((Lp.memLp (sobolevSymmStrainL u_sob i j)).norm.integrable_sq).congr <|
        (hstr_ae i j).mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [sq])
  · rw [show vecPartialBoundaryTraceL hd hΩ ΓD u_sob = WithLp.toLp 2 (fun k ↦
      vecPartialBoundaryTraceL hd hΩ ΓD u_sob k) from PiLp.ext fun _ ↦ rfl]
    exact lp_euclid_norm_sq_eq_integral fun k ↦ by
      rw [vecPartialBoundaryTraceL_apply]
      exact (partialBoundaryTraceL_ae_eq hd hΩ ΓD (u_sob k)).trans (ae_restrict_of_ae
        (frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp hu.continuous).continuousOn
          (hw_val k)))

private lemma prod_norm_sq_bound {a b c n : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (h : c * n ≤ max a b) :
    c ^ 2 / 2 * n ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have hm : (max a b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rcases le_total a b with hab | hab <;> simp [hab] <;> nlinarith [sq_nonneg a, sq_nonneg b]
  linarith [(pow_le_pow_left₀ (mul_nonneg hc hn) h 2).trans hm,
    show (c * n) ^ 2 = c ^ 2 * n ^ 2 by ring]

/-- **Penalty Korn Inequality on Connected Bounded Lipschitz Domains**: for `Ω ⊆ ℝ^d` (`0 < d`)
and `Γ_D ⊆ ∂Ω` (`σ_∂(Γ_D) > 0`), `∃ C > 0`, `C ‖u‖_{H¹}² ≤ ‖ε(u)‖_{L²}² + ‖γ_{Γ_D}(u)‖_{L²}²`. -/
theorem korn_penalty_inequality {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH1Vec Ω, C * ‖u‖ ^ 2 ≤
      ‖sobolevSymmStrainL u‖ ^ 2 + ‖vecPartialBoundaryTraceL hd hΩ ΓD u‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hKorn₂⟩ := korn_second_inequality hd hΩ
  obtain ⟨w_cl, hw_cl, hKorn_cl⟩ :=
    korn_first_clamped_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  have hcomp_val : IsCompactOperator (sobolevH1VecValueL (Ω := Ω)) := by
    rw [show (sobolevH1VecValueL (Ω := Ω) : SobolevH1Vec Ω → _) = (sobolevHkVecCastLEL (Ω := Ω)
        (Nat.zero_le 1) : SobolevHkVec Ω 1 → SobolevHkVec Ω 0) from funext fun u ↦ PiLp.ext
        fun i ↦ by
      have h1 := sobolevHkVecCastLEL_apply (Ω := Ω) (Nat.zero_le 1) u i
      rw [wkpCastLEL_succ (le_refl 0), wkpCastLEL_refl, ContinuousLinearMap.id_comp,
        Wkp.lowerOrderL_apply, Wkp.lowerOrder_zero] at h1
      rw [sobolevH1VecValueL_apply]; exact h1.symm]
    exact isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain hd hΩ zero_lt_one
  let T := (sobolevSymmStrainL (Ω := Ω)).prod (vecPartialBoundaryTraceL hd hΩ ΓD)
  let c₂ : ℝ := √(C₂⁻¹); have hc₂ : 0 < c₂ := Real.sqrt_pos.mpr (inv_pos.mpr hC₂)
  have hbound : ∀ u : SobolevH1Vec Ω,
      ‖u‖ ≤ c₂ * ‖T u‖ + ‖(c₂ • sobolevH1VecValueL (Ω := Ω)) u‖ := fun u ↦ by
    let nu := ‖u‖; let nTu := ‖T u‖; let nVu := ‖sobolevH1VecValueL u‖
    have hsq : C₂ * nu ^ 2 ≤ nTu ^ 2 + nVu ^ 2 :=
      (hKorn₂ u).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) le_rfl)
    have hinv : nu ^ 2 ≤ c₂ ^ 2 * (nTu ^ 2 + nVu ^ 2) := by
      rw [Real.sq_sqrt (inv_nonneg.mpr hC₂.le)]; exact (le_inv_mul_iff₀ hC₂).mpr hsq
    have hrt : nu ≤ c₂ * (nTu + nVu) := le_of_sq_le_sq (hinv.trans <| (mul_le_mul_of_nonneg_left
      (by nlinarith [show 0 ≤ 2 * nTu * nVu by positivity]) (sq_nonneg c₂)).trans_eq
      (mul_pow c₂ (nTu + nVu) 2).symm) (by positivity)
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc₂.le]
    exact hrt.trans_eq (mul_add c₂ nTu nVu)
  have hdisj : Disjoint (LinearMap.ker T.toLinearMap) (⊤ : Submodule ℝ (SobolevH1Vec Ω)) := by
    rw [Submodule.disjoint_def]; intro u hu _
    have hTu : T u = 0 := LinearMap.mem_ker.mp hu
    have hmem : u ∈ mixedDirichletSubmodule hd hΩ ΓD :=
      (mem_mixedDirichletSubmodule_iff hd hΩ ΓD u).mpr (by simpa [T] using congrArg Prod.snd hTu)
    have hk := hKorn_cl ⟨u, hmem⟩
    rw [show sobolevSymmStrainL u = 0 by simpa [T] using congrArg Prod.fst hTu,
      norm_zero, zero_pow two_ne_zero] at hk
    have h0 : ‖(⟨u, hmem⟩ : MixedDirichletH1Vec hd hΩ ΓD)‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hk hw_cl) (sq_nonneg _)
    exact congrArg Subtype.val (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  obtain ⟨c, hc, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    T (hcomp_val.smul c₂) hbound isClosed_univ hdisj
  exact ⟨c ^ 2 / 2, by positivity,
    fun u ↦ prod_norm_sq_bound hc.le (norm_nonneg u) (hlin u Submodule.mem_top)⟩

end SobolevBridge

/-! ### 3. Callback-Free Positive Definiteness of the FCM Stiffness Matrix -/
section StiffnessCoercivity

private lemma hasMajorSymm_isotropic {d : ℕ} (κ μ : ℝ) :
    Elasticity.HasMajorSymm (Elasticity.isotropicElasticity (ι := Fin d) κ μ) := by
  rw [Elasticity.isotropicElasticity_def]; exact Elasticity.hasMajorSymm_isotropicTensor _ _

private lemma lipschitzWith_sum_smul {d : ℕ} {I : Type*} [Fintype I]
    {Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} {K_lip : I → ℝ≥0}
    (hΦ_lip : ∀ i, LipschitzWith (K_lip i) (Φ i)) (c : I → ℝ) :
    LipschitzWith (∑ i : I, ‖c i‖₊ * K_lip i) (∑ i : I, c i • Φ i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, show (∑ i : I, c i • Φ i) x - (∑ i : I, c i • Φ i) y =
      ∑ i : I, c i • (Φ i x - Φ i y) by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib]]
  calc ‖∑ i : I, c i • (Φ i x - Φ i y)‖ ≤ ∑ i : I, ‖c i • (Φ i x - Φ i y)‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, (‖c i‖₊ : ℝ) * K_lip i * dist x y := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using (hΦ_lip i).dist_le_mul x y) (abs_nonneg _)
    _ = ((∑ i : I, ‖c i‖₊ * K_lip i : ℝ≥0) : ℝ) * dist x y := by push_cast; rw [Finset.sum_mul]

private lemma fcmStiffness_quad_eq {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (μΩ μD : Measure (EuclideanSpace ℝ (Fin d))) (α : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d))
    (Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
    (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD) (c : I → ℝ) :
    dotProduct c (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ c) =
      fcmBilinearEval μΩ μD α β C (∑ i : I, c i • Φ i) (∑ i : I, c i • Φ i) := by
  rw [fcmStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness, show
    (∑ i : I, c i • (fun j : I ↦ (Pi.single i (1 : ℝ) : I → ℝ) j)) = c from by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j (fun _ _ h ↦ by
        simp [Pi.single_eq_of_ne h.symm]) (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp]
  simp only [LinearMap.flip_apply, fcmBilinearForm_apply]

private lemma integral_vol_lower_bound {d : ℕ} {I : Type*} [Fintype I]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {μΩ : Measure (EuclideanSpace ℝ (Fin d))} (hμΩ_ge : volume.restrict (Ω : Set _) ≤ μΩ)
    {α : EuclideanSpace ℝ (Fin d) → ℝ} (hα_nn : ∀ x, 0 ≤ α x) {α_min : ℝ} (hαp : 0 < α_min)
    (hα_ge : ∀ x ∈ (Ω : Set _), α_min ≤ α x)
    {C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d)} {c_E : ℝ} (hcE : 0 < c_E)
    (hC_coer : ∀ x (M : Matrix (Fin d) (Fin d) ℝ), M.IsSymm →
      c_E * ‖M‖ ^ 2 ≤ ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ)
    {Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} {K_lip : I → ℝ≥0}
    (hΦ_lip : ∀ i, LipschitzWith (K_lip i) (Φ i))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ) (c : I → ℝ) :
    (α_min * c_E) * ∫ x in (Ω : Set _), ‖fcmStrain (∑ i : I, c i • Φ i) x‖ ^ 2 ∂volume ≤
      ∫ x, α x * ⟪fcmStrain (∑ i : I, c i • Φ i) x,
        Elasticity.applyMatrix (C x) (fcmStrain (∑ i : I, c i • Φ i) x)⟫_ℝ ∂μΩ := by
  let u := ∑ i : I, c i • Φ i
  have hvol_int : Integrable (fun x ↦ α x * ⟪fcmStrain u x,
      Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ) μΩ := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
      fun j _ ↦ (hΦ_vol i j).const_mul (c i * c j)).congr ?_
    filter_upwards [ae_all_iff.mpr hΦ_diff] with x hx
    have hlin : Elasticity.applyMatrix (C x) (∑ j : I, c j • fcmStrain (Φ j) x) =
        ∑ j : I, c j • Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x) := by
      classical
      induction (Finset.univ : Finset I) using Finset.induction_on with
      | empty => simp [Elasticity.applyMatrix_zero_right]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Elasticity.applyMatrix_add_right, Elasticity.applyMatrix_smul_right, ih]
    rw [fcmStrain_sum Finset.univ (fun i _ ↦ hx i), hlin, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_comm]
    ring
  rw [← integral_const_mul]
  refine (integral_mono_ae ((integrable_norm_fcmStrain_sq_of_lipschitz hb
      (lipschitzWith_sum_smul hΦ_lip c)).const_mul _) (hvol_int.mono_measure hμΩ_ge) ?_).trans
    (integral_mono_measure hμΩ_ge (.of_forall fun x ↦ mul_nonneg (hα_nn x)
      ((mul_nonneg hcE.le (sq_nonneg _)).trans (hC_coer x _ (isSymm_fcmStrain u x)))) hvol_int)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have h1 := hC_coer x _ (isSymm_fcmStrain u x)
  calc (α_min * c_E) * ‖fcmStrain u x‖ ^ 2 = α_min * (c_E * ‖fcmStrain u x‖ ^ 2) := by ring
    _ ≤ α_min * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ :=
        mul_le_mul_of_nonneg_left h1 hαp.le
    _ ≤ α x * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ :=
        mul_le_mul_of_nonneg_right (hα_ge x hx) ((mul_nonneg hcE.le (sq_nonneg _)).trans h1)

private lemma sobolev_ne_zero_of_li {d : ℕ} {I : Type*} [Fintype I]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    (hli_Ω : ∀ c : I → ℝ, (∑ i : I, c i • Φ i) =ᵐ[volume.restrict (Ω : Set _)] 0 → c = 0)
    {c : I → ℝ} (hc : c ≠ 0) {u_sob : SobolevH1Vec Ω}
    (hu_val : ∀ k : Fin d, W1p.value (u_sob k) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (∑ i : I, c i • Φ i) x k) : u_sob ≠ 0 := fun h0 ↦ hc <| hli_Ω c <|
  (ae_all_iff.mpr fun k ↦ by
    have hk0 : u_sob k = 0 := by simpa using congrArg (fun z : SobolevH1Vec Ω ↦ z k) h0
    exact (hu_val k).symm.trans (by
      rw [← W1p.valueL_apply, hk0, map_zero]; exact Lp.coeFn_zero _ _ _)).mono fun _ hx ↦
    PiLp.ext fun k ↦ hx k

/-- **Callback-free Finite Cell Stiffness Positive Definiteness** on a connected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with `Γ_D ⊆ ∂Ω` (`σ_∂(Γ_D) > 0`) and `μΩ ≥ volume|_Ω`. -/
theorem posDef_fcmStiffness {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμΩ_ge : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ μΩ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα_nonneg : ∀ x, 0 ≤ α x) {α_min : ℝ} (hα_pos : 0 < α_min)
    (hα_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), α_min ≤ α x) {β : ℝ} (hβ : 0 < β)
    (C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d))
    (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x)) {c_E : ℝ} (hcE : 0 < c_E)
    (hC_coer : ∀ x (M : Matrix (Fin d) (Fin d) ℝ), M.IsSymm →
      c_E * ‖M‖ ^ 2 ≤ ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ)
    (Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) (K_lip : I → ℝ≥0)
    (hΦ_lip : ∀ i, LipschitzWith (K_lip i) (Φ i))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
    (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD))
    (hli_Ω : ∀ c : I → ℝ,
      (∑ i : I, c i • Φ i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 → c = 0) :
    (fcmStiffnessMatrix μΩ
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD)
      α β C Φ hΦ_diff hΦ_vol hΦ_dir).PosDef := by
  let μD := (euclideanSurfaceMeasure (Ω : Set _)).restrict ΓD
  obtain ⟨C_K, hCK, hKorn⟩ := korn_penalty_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  have hb := (isBoundedLipschitzDomain_iff.mp hΩ).1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_fcmStiffness μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir hC_maj)) fun c hc ↦ ?_
  rw [star_trivial, fcmStiffness_quad_eq, fcmBilinearEval_def]
  obtain ⟨u_sob, hu_val, _, hu_str, hu_tr⟩ :=
    exists_sobolevH1Vec_of_lipschitz hb (lipschitzWith_sum_smul hΦ_lip c)
  have hk_pos := (mul_pos hCK (sq_pos_of_pos (norm_pos_iff.mpr
    (sobolev_ne_zero_of_li hli_Ω hc hu_val)))).trans_le (hKorn u_sob)
  have hvol_dom := integral_vol_lower_bound hb hμΩ_ge hα_nonneg hα_pos hα_ge hcE
    hC_coer hΦ_lip hΦ_diff hΦ_vol c
  rw [← hu_str] at hvol_dom
  have hdir_dom : β * ‖vecPartialBoundaryTraceL hd hΩ ΓD u_sob‖ ^ 2 =
      ∫ x, β * ⟪(∑ i : I, c i • Φ i) x, (∑ i : I, c i • Φ i) x⟫_ℝ ∂μD := by
    dsimp only [μD]
    rw [hu_tr hd hΩ ΓD, ← integral_const_mul]; simp only [real_inner_self_eq_norm_sq]
  refine (mul_pos (lt_min (mul_pos hα_pos hcE) hβ) hk_pos).trans_le ?_; rw [mul_add, ← hdir_dom]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hvol_dom)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- **Clamped `MixedDirichletH1Vec` Stiffness Positive Definiteness** for isotropic elasticity
(`κ > 0`, `μ > 0`) on `Ω` via `TauCeti.PDE.isCoercive_clampedElasticBilin`. -/
theorem posDef_fcmStiffness_clamped_of_isCoercive {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμΩ_ge : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ μΩ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα_nonneg : ∀ x, 0 ≤ α x) {α_min : ℝ} (hα_pos : 0 < α_min)
    (hα_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), α_min ≤ α x)
    {β κ μ : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hμ : 0 < μ)
    (Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) (K_lip : I → ℝ≥0)
    (hΦ_lip : ∀ i, LipschitzWith (K_lip i) (Φ i))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (Elasticity.isotropicElasticity κ μ) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
    (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD))
    (hΓD_zero : ∀ i, ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD), Φ i x = 0)
    (hli_Ω : ∀ c : I → ℝ,
      (∑ i : I, c i • Φ i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 → c = 0) :
    (fcmStiffnessMatrix μΩ
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD)
      α β (fun _ ↦ Elasticity.isotropicElasticity κ μ) Φ hΦ_diff hΦ_vol hΦ_dir).PosDef := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μD := (euclideanSurfaceMeasure (Ω : Set _)).restrict ΓD
  let lam : ℝ := κ - 2 / (d : ℝ) * μ; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbulk : 0 < 2 * μ + (d : ℝ) * lam := by
    rw [show 2 * μ + (d : ℝ) * lam = (d : ℝ) * κ by simp only [lam]; field_simp [hd_pos.ne']; ring]
    exact mul_pos hd_pos hκ
  obtain ⟨c_iso, hc_iso, h_iso⟩ := isCoercive_clampedElasticBilin (Ω := Ω) hd hΩ hconn
    hΓD_meas hΓD_sub hΓD_pos hμ hbulk
  have hb := (isBoundedLipschitzDomain_iff.mp hΩ).1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_fcmStiffness μΩ μD α β _ Φ hΦ_diff hΦ_vol hΦ_dir
      (fun _ ↦ hasMajorSymm_isotropic κ μ))) fun c hc ↦ ?_
  rw [star_trivial, fcmStiffness_quad_eq, fcmBilinearEval_def]
  obtain ⟨u_sob, hu_val, _, hu_str, hu_tr⟩ :=
    exists_sobolevH1Vec_of_lipschitz hb (lipschitzWith_sum_smul hΦ_lip c)
  have hu_mem := (mem_mixedDirichletSubmodule_iff hd hΩ ΓD u_sob).mpr <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| (hu_tr hd hΩ ΓD).trans <| integral_eq_zero_of_ae <|
      by filter_upwards [ae_all_iff.mpr hΓD_zero] with x hx; simp [Finset.sum_apply, hx]
  have hu_ne : (⟨u_sob, hu_mem⟩ : MixedDirichletH1Vec hd hΩ ΓD) ≠ 0 :=
    fun h0 ↦ sobolev_ne_zero_of_li hli_Ω hc hu_val (congrArg Subtype.val h0)
  have hstrain_pos : 0 < ‖sobolevSymmStrainL u_sob‖ ^ 2 := by
    have h1 := (mul_pos (mul_pos hc_iso (norm_pos_iff.mpr hu_ne))
      (norm_pos_iff.mpr hu_ne)).trans_le (h_iso ⟨u_sob, hu_mem⟩)
    rw [clampedElasticBilin_apply, isotropicElasticBilin_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    change 0 < 2 * μ * ‖sobolevSymmStrainL u_sob‖ ^ 2 + lam * ‖sobolevDivL u_sob‖ ^ 2 at h1
    have hd_dim := norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u_sob
    rcases le_or_gt 0 lam with hlam | hlam
    · exact (mul_pos_iff_of_pos_left hbulk).mp
        (h1.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hd_dim hlam]))
    · have hnp := mul_nonpos_of_nonpos_of_nonneg hlam.le (sq_nonneg ‖sobolevDivL u_sob‖)
      exact (mul_pos_iff_of_pos_left (mul_pos two_pos hμ)).mp (h1.trans_le (by nlinarith))
  have hcoer := fun (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm) ↦
    coercive_isotropicElasticity (ι := Fin d) hκ hμ hM
  have hcE0 := (hcoer 0 Matrix.isSymm_zero).1
  have hvol_dom := integral_vol_lower_bound hb hμΩ_ge hα_nonneg hα_pos hα_ge hcE0
    (fun _ M hM ↦ (hcoer M hM).2) hΦ_lip hΦ_diff hΦ_vol c
  rw [← hu_str] at hvol_dom
  exact add_pos_of_pos_of_nonneg ((mul_pos (mul_pos hα_pos hcE0) hstrain_pos).trans_le hvol_dom)
    (integral_nonneg fun _ ↦ mul_nonneg hβ real_inner_self_nonneg)

/-- **Separated-Boundary Penalty Coercivity** under `IsSeparatedBoundaryPartition`. -/
theorem posDef_fcmStiffness_of_separatedBoundaryPartition {d k : ℕ} {γ : ℝ}
    {I : Type*} [Fintype I] [DecidableEq I] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition k γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμΩ_ge : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ μΩ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα_nonneg : ∀ x, 0 ≤ α x) {α_min : ℝ} (hα_pos : 0 < α_min)
    (hα_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), α_min ≤ α x) {β : ℝ} (hβ : 0 < β)
    (C : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d))
    (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x)) {c_E : ℝ} (hcE : 0 < c_E)
    (hC_coer : ∀ x (M : Matrix (Fin d) (Fin d) ℝ), M.IsSymm →
      c_E * ‖M‖ ^ 2 ≤ ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ)
    (Φ : I → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) (K_lip : I → ℝ≥0)
    (hΦ_lip : ∀ i, LipschitzWith (K_lip i) (Φ i))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
    (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD))
    (hli_Ω : ∀ c : I → ℝ,
      (∑ i : I, c i • Φ i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 → c = 0) :
    (fcmStiffnessMatrix μΩ
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD)
      α β C Φ hΦ_diff hΦ_vol hΦ_dir).PosDef :=
  posDef_fcmStiffness (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
    hP.isBoundedLipschitzDomain hconn hP.isClosed_dirichlet.measurableSet
    hP.dirichlet_subset_frontier hΓD_pos μΩ hμΩ_ge α hα_nonneg hα_pos hα_ge hβ C hC_maj hcE
    hC_coer Φ K_lip hΦ_lip hΦ_diff hΦ_vol hΦ_dir hli_Ω

end StiffnessCoercivity

/-! ### 4. Curved Cut-Domain $C^0$ MLHP Sobolev Witnesses -/
section CurvedCutWitnesses

/-- Multi-level `hp` linear hat identifier on `[0, 2]^2`, kinked at `x₀ = 1` for `k = 0`. -/
def cutBoxLinearId (k : Fin 2) : BasisId 2 2 2 :=
  fun j ↦ if j = 0 then (if k = 0 then .linear 0 1 else .linear 0 0) else .linear 0 1

/-- Vector-valued `C^0` MLHP basis modes on `[0, 2]^2` formed from `cutBoxLinearId`. -/
noncomputable def cutBoxPhi : Fin 2 → (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  | 0 => fun x ↦ (basis (cutBoxLinearId 0) x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  | 1 => fun x ↦ (basis (cutBoxLinearId 1) x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Exterior quadratic bubble mode on `[0, 1/4]^2`, disjoint from `closure (B((1, 1), 3/4))`. -/
def cutBoxExtBubbleId : BasisId 2 2 2 := fun _ ↦ .bubble ⟨0, [false, false]⟩ ⟨0, by decide⟩

private lemma fcmStrain_eq_of_eventuallyEq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[nhds x] v) : fcmStrain u x = fcmStrain v x := by
  ext i j; simp [fcmStrain_apply, deformationMatrix_entry_eq, h.fderiv_eq]

private lemma box2_isCompact : IsCompact {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Icc (0 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) 2} := by
  rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) 2} =
      WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 2) by
    ext x; simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, forall_true_left,
      Fin.forall_fin_two]]
  exact (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma ball_subset_box2 : ball (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ) ⊆
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) 2} := by
  intro x hx; rw [mem_ball, dist_eq_norm] at hx
  have hc : ∀ k : Fin 2, |x k - 1| < 3 / 4 := fun k ↦ by
    have hk := PiLp.norm_apply_le (x - !₂[(1 : ℝ), 1]) k
    have hs : (x - !₂[(1 : ℝ), 1]).ofLp k = x.ofLp k - 1 := by fin_cases k <;> simp
    rw [Real.norm_eq_abs, hs] at hk; exact hk.trans_lt hx
  exact ⟨⟨by linarith [(abs_lt.mp (hc 0)).1], by linarith [(abs_lt.mp (hc 0)).2]⟩,
    ⟨by linarith [(abs_lt.mp (hc 1)).1], by linarith [(abs_lt.mp (hc 1)).2]⟩⟩

private lemma lipschitzWith_smul_single {d : ℕ} {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith K f) (k : Fin d) :
    LipschitzWith K (fun x ↦ f x • EuclideanSpace.single k (1 : ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, show f x • EuclideanSpace.single k (1 : ℝ) -
        f y • EuclideanSpace.single k (1 : ℝ) = (f x - f y) • EuclideanSpace.single k (1 : ℝ) by
      rw [sub_smul], norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      ← Real.dist_eq]
    exact hf.dist_le_mul x y

private lemma cutBoxPhi_lip :
    ∃ K : Fin 2 → ℝ≥0, ∀ i : Fin 2, LipschitzWith (K i) (cutBoxPhi i) := by
  obtain ⟨K0, h0⟩ := lipschitzWith_basisEuclid (cutBoxLinearId 0)
  obtain ⟨K1, h1⟩ := lipschitzWith_basisEuclid (cutBoxLinearId 1)
  refine ⟨![K0, K1], fun i ↦ ?_⟩
  fin_cases i <;> [simpa [cutBoxPhi] using lipschitzWith_smul_single h0 0;
    simpa [cutBoxPhi] using lipschitzWith_smul_single h1 1]

private lemma integrable_strain_sq_pair {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} (hα_m : Measurable α)
    (hα_b : ∃ M : ℝ, ∀ x, |α x| ≤ M) (C : Elasticity.FourthOrderTensor (Fin d))
    {K₁ K₂ : ℝ≥0} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₁ : LipschitzWith K₁ u₁) (hu₂ : LipschitzWith K₂ u₂) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ α x * ⟪fcmStrain u₁ x, Elasticity.applyMatrix C (fcmStrain u₂ x)⟫_ℝ) μ := by
  obtain ⟨M, hM⟩ := hα_b
  have hm : Measurable
      (fun x ↦ α x * ⟪fcmStrain u₁ x, Elasticity.applyMatrix C (fcmStrain u₂ x)⟫_ℝ) := by
    simp_rw [Matrix.frobenius_real_inner_eq_sum_mul, Elasticity.applyMatrix_apply]
    exact hα_m.mul <| Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_fcmStrain_entry u₁ i j).mul <| Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (measurable_fcmStrain_entry u₂ k l)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (max M 0 * ((∑ i, ∑ j, ∑ k, ∑ l, |C i j k l|) * (K₁ : ℝ) * K₂)) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine mul_le_mul ((hM x).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
  calc |∑ i, ∑ j, fcmStrain u₁ x i j * Elasticity.applyMatrix C (fcmStrain u₂ x) i j|
      ≤ ∑ i, ∑ j, (K₁ : ℝ) * (∑ k, ∑ l, |C i j k l| * (K₂ : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, Elasticity.applyMatrix_apply]
            exact mul_le_mul (abs_fcmStrain_le_of_lipschitz hu₁ x i j)
              ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦ by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left
                    (abs_fcmStrain_le_of_lipschitz hu₂ x k l) (abs_nonneg _)) (abs_nonneg _) K₁.2
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma integrable_weighted_inner {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : ∀ᵐ x ∂μ, x ∈ S) (hSc : IsCompact S)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_m : Measurable w) (hw_b : ∃ Mw, ∀ x, |w x| ≤ Mw)
    {u g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : Continuous u)
    (hg_m : Measurable g) (hg_b : ∃ Mg, ∀ x ∈ S, ‖g x‖ ≤ Mg) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ w x * ⟪u x, g x⟫_ℝ) μ := by
  obtain ⟨Mw, hMw⟩ := hw_b; obtain ⟨Mg, hMg⟩ := hg_b
  obtain ⟨Mu, hMu⟩ := hSc.exists_bound_of_continuousOn hu.continuousOn
  refine Integrable.of_bound (hw_m.mul (continuous_inner.measurable.comp
    (hu.measurable.prodMk hg_m))).aestronglyMeasurable (max Mw 0 * (max Mu 0 * max Mg 0)) ?_
  filter_upwards [hS] with x hx; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hMw x).trans (le_max_left _ _)) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((hMu x hx).trans (le_max_left _ _)) ((hMg x hx).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))) (abs_nonneg _) (le_max_right _ _)

private lemma cutBoxPhi_li_ball (c : Fin 2 → ℝ)
    (hc : (∑ i : Fin 2, c i • cutBoxPhi i) =ᵐ[volume.restrict (ball (!₂[(1 : ℝ), 1]) (3 / 4))] 0) :
    c = 0 := by
  have hz : ∀ x ∈ ball (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ), (∑ i : Fin 2, c i • cutBoxPhi i) x = 0 :=
    fun x hx ↦ Measure.eqOn_open_of_ae_eq hc isOpen_ball
      (lipschitzWith_sum_smul cutBoxPhi_lip.choose_spec c).continuous.continuousOn
      continuousOn_const hx
  have h10 : basis (cutBoxLinearId 0) !₂[(1 : ℝ), 1] = 1 := by
    simp [cutBoxLinearId, basis_def, Fin.prod_univ_two, basis1D_linear, hatBasis1D_def]
  have h11 : basis (cutBoxLinearId 1) !₂[(1 / 2 : ℝ), 1] = 1 / 2 := by
    simp [cutBoxLinearId, basis_def, Fin.prod_univ_two, basis1D_linear, hatBasis1D_def,
      hat1D_def]; norm_num
  have hc0 : c 0 = 0 := by
    simpa [cutBoxPhi, Fin.sum_univ_two, h10] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) (hz _ (mem_ball_self (by norm_num)))
  have hbx : !₂[(1 / 2 : ℝ), 1] ∈ ball (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ) := by
    rw [mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2, Real.sqrt_lt' (by norm_num)]
    norm_num [Fin.sum_univ_two]
  have hc1 : c 1 = 0 := by
    have h02 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) (hz _ hbx)
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, cutBoxPhi, hc0, zero_smul,
      zero_add, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
      PiLp.zero_apply, h11] at h02
    linarith
  ext i; fin_cases i <;> [exact hc0; exact hc1]

private lemma cutBoxExtBubble_eq_zero_of_not_left_lt (x : EuclideanSpace ℝ (Fin 2))
    (hx : 1 / 4 < x.ofLp 0 ∨ 1 / 4 < x.ofLp 1) : basis cutBoxExtBubbleId x = 0 := by
  have hr : rightCoord (⟨0, [false, false]⟩ : LeafCell1D 2).level
      (⟨0, [false, false]⟩ : LeafCell1D 2).idx = 1 / 4 := by
    rw [rightCoord_def, LeafCell1D.level_mk, LeafCell1D.idx_def]; norm_num
  have hnot : ∀ k : Fin 2, 1 / 4 < x.ofLp k →
      x.ofLp k ∉ Icc (leftCoord (⟨0, [false, false]⟩ : LeafCell1D 2).level
        (⟨0, [false, false]⟩ : LeafCell1D 2).idx)
        (rightCoord (⟨0, [false, false]⟩ : LeafCell1D 2).level
          (⟨0, [false, false]⟩ : LeafCell1D 2).idx) := fun k hk hmem ↦ by linarith [hmem.2]
  rcases hx with h | h <;> simp [basis_def, cutBoxExtBubbleId, Fin.prod_univ_two, basis1D_bubble,
    bubbleBasis1D_of_not_mem_Icc 0 (hnot _ h)]

private lemma closedBall_left_or_right_gt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ)) :
    1 / 4 < x.ofLp 0 ∨ 1 / 4 < x.ofLp 1 := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) ((dist_eq_norm _ _).symm.trans_le
    (mem_closedBall.mp hx)) 2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hn
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs] at hn
  by_contra hle; push Not at hle
  linarith [show (3 / 4 : ℝ) ^ 2 ≤ (x.ofLp 0 - 1) ^ 2 by nlinarith [hle.1],
    show (3 / 4 : ℝ) ^ 2 ≤ (x.ofLp 1 - 1) ^ 2 by nlinarith [hle.2],
    show (0 : ℝ) < (3 / 4) ^ 2 by norm_num]

private lemma cutBox_domain_props :
    let Ω_phys : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball (!₂[(1 : ℝ), 1]) (3 / 4), isOpen_ball⟩
    IsBoundedLipschitzDomain (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsConnected (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))) ∧
    0 < euclideanSurfaceMeasure (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    IsFiniteMeasure (volume.restrict {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) 2}) ∧
    IsFiniteMeasure ((euclideanSurfaceMeasure (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))).restrict
      (frontier (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))).restrict
      (frontier (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))))),
      x ∈ closedBall (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ) := by
  intro Ω_phys
  have hΩ_lip := (isBoundedCkHolderDomain_ball (le_refl 2) (le_refl 1) (le_refl 0)
    zero_le_one (by norm_num : (0 : ℝ) < 3 / 4) (!₂[(1 : ℝ), 1])).isBoundedLipschitzDomain
  refine ⟨hΩ_lip, (convex_ball _ _).isConnected (nonempty_ball.mpr (by norm_num)),
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ_lip
      (nonempty_ball.mpr (by norm_num)),
    ⟨by rw [Measure.restrict_apply_univ]; exact box2_isCompact.measure_lt_top⟩,
    ⟨by rw [Measure.restrict_apply_univ]
        exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ_lip⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
  exact sphere_subset_closedBall (frontier_ball_subset_sphere hx)

private lemma cutBoxPhi_posDef_of_dom {κ μ α_min β : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hαp : 0 < α_min) (hβ : 0 < β) (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μΩ]
    (hμΩ_ge : volume.restrict (ball (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ)) ≤ μΩ) (hμΩ_le : μΩ ≤ volume)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (hα_m : Measurable α) (hα_b : ∃ M, ∀ x, |α x| ≤ M)
    (hα_nn : ∀ x, 0 ≤ α x) (hα_ge : ∀ x ∈ ball (!₂[(1 : ℝ), 1]) (3 / 4 : ℝ), α_min ≤ α x) :
    let Ω_phys : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball (!₂[(1 : ℝ), 1]) (3 / 4), isOpen_ball⟩
    let μD := (euclideanSurfaceMeasure (Ω_phys : Set _)).restrict (frontier (Ω_phys : Set _))
    let C : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2) :=
      fun _ ↦ Elasticity.isotropicElasticity κ μ
    ∃ (hΦ_diff : ∀ i : Fin 2, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (cutBoxPhi i) x)
      (hΦ_vol : ∀ i j : Fin 2, Integrable (fun x ↦ α x * ⟪fcmStrain (cutBoxPhi i) x,
        Elasticity.applyMatrix (C x) (fcmStrain (cutBoxPhi j) x)⟫_ℝ) μΩ)
      (hΦ_dir : ∀ i j : Fin 2, Integrable (fun x ↦ β * ⟪cutBoxPhi i x, cutBoxPhi j x⟫_ℝ) μD),
      (fcmStiffnessMatrix μΩ μD α β C cutBoxPhi hΦ_diff hΦ_vol hΦ_dir).PosDef := by
  intro Ω_phys μD C
  obtain ⟨hΩ_lip, hconn, hΓD_pos, _, hfinD, hμD_cb⟩ := cutBox_domain_props
  obtain ⟨K, hK⟩ := cutBoxPhi_lip
  have hΦ_diff : ∀ i : Fin 2, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (cutBoxPhi i) x := fun i ↦
    ae_mono hμΩ_le (ae_differentiableAt_of_lipschitzWith (hK i))
  have hΦ_vol : ∀ i j : Fin 2, Integrable (fun x ↦ α x * ⟪fcmStrain (cutBoxPhi i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (cutBoxPhi j) x)⟫_ℝ) μΩ := fun i j ↦
    integrable_strain_sq_pair hα_m hα_b _ (hK i) (hK j)
  have hΦ_dir : ∀ i j : Fin 2, Integrable (fun x ↦ β * ⟪cutBoxPhi i x, cutBoxPhi j x⟫_ℝ) μD :=
    fun i j ↦ integrable_weighted_inner hμD_cb (isCompact_closedBall _ _) measurable_const
      ⟨β, fun _ ↦ (abs_of_nonneg hβ.le).le⟩ (hK i).continuous (hK j).continuous.measurable
      ((isCompact_closedBall _ _).exists_bound_of_continuousOn (hK j).continuous.continuousOn)
  have hcoer := fun (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsSymm) ↦
    coercive_isotropicElasticity (ι := Fin 2) hκ hμ hM
  refine ⟨hΦ_diff, hΦ_vol, hΦ_dir, posDef_fcmStiffness zero_lt_two hΩ_lip hconn
    measurableSet_frontier (le_refl _) hΓD_pos μΩ hμΩ_ge α hα_nn hαp hα_ge hβ C
    (fun _ ↦ hasMajorSymm_isotropic κ μ) (hcoer 0 Matrix.isSymm_zero).1
    (fun _ M hM ↦ (hcoer M hM).2) cutBoxPhi K hK hΦ_diff hΦ_vol hΦ_dir cutBoxPhi_li_ball⟩

/-- **Curved Cut-Domain `C^0` MLHP Stiffness Witness** on `Ω_comp = [0, 2]^2` with
`Ω_phys = B((1, 1), 3/4)` and fictitious weight `α_fict > 0`. -/
theorem exists_posDef_cut_fcmStiffness_mlhp_witness {κ μ α_fict β : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hαf : 0 < α_fict) (hβ : 0 < β) :
    let Ω_comp : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc (0 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) 2}
    let Ω_phys : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball (!₂[(1 : ℝ), 1]) (3 / 4), isOpen_ball⟩
    let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω_comp
    let μD : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (euclideanSurfaceMeasure (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        (frontier (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))))
    let α : EuclideanSpace ℝ (Fin 2) → ℝ :=
      indicator (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 1) +
        indicator (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))ᶜ (fun _ ↦ α_fict)
    let C : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2) :=
      fun _ ↦ Elasticity.isotropicElasticity κ μ
    ∃ (hΦ_diff : ∀ i : Fin 2, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (cutBoxPhi i) x)
      (hΦ_vol : ∀ i j : Fin 2, Integrable (fun x ↦ α x * ⟪fcmStrain (cutBoxPhi i) x,
        Elasticity.applyMatrix (C x) (fcmStrain (cutBoxPhi j) x)⟫_ℝ) μΩ)
      (hΦ_dir : ∀ i j : Fin 2, Integrable (fun x ↦ β * ⟪cutBoxPhi i x, cutBoxPhi j x⟫_ℝ) μD),
      (fcmStiffnessMatrix μΩ μD α β C cutBoxPhi hΦ_diff hΦ_vol hΦ_dir).PosDef := by
  intro Ω_comp Ω_phys μΩ μD α C
  have hfinΩ := cutBox_domain_props.2.2.2.1
  refine cutBoxPhi_posDef_of_dom hκ hμ (lt_min zero_lt_one hαf) hβ μΩ
    (Measure.restrict_mono ball_subset_box2 le_rfl) Measure.restrict_le_self α
    ((measurable_const.indicator isOpen_ball.measurableSet).add
      (measurable_const.indicator isOpen_ball.measurableSet.compl))
    ⟨max 1 α_fict, fun x ↦ by by_cases hx : x ∈ (Ω_phys : Set _) <;> simp [α, hx, abs_of_pos, hαf]⟩
    (fun x ↦ by by_cases hx : x ∈ (Ω_phys : Set _) <;> simp [α, hx, hαf.le]) fun x hx ↦ ?_
  have hx' : x ∈ (Ω_phys : Set _) := hx
  exact (min_le_left 1 α_fict).trans_eq (by simp [α, hx'])

/-- **Curved Cut-Domain Remark 2 Exterior-Range Witness**: adjoining exterior bubble
`cutBoxExtBubbleId` on `[0, 1/4]^2` yields `A * e₂ = 0`, `b₂ = 0`, and `b ∈ range A`. -/
theorem exists_mlhp_remark2_exterior_range_witness {κ μ β : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hβ : 0 < β)
    (b_body f_trac g_dir : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hb_meas : Measurable b_body) (hf_meas : Measurable f_trac) (hg_meas : Measurable g_dir)
    (hb_bdd : ∃ M : ℝ, ∀ x, ‖b_body x‖ ≤ M) (hf_bdd : ∃ M : ℝ, ∀ x, ‖f_trac x‖ ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ x, ‖g_dir x‖ ≤ M) :
    let Ω_comp : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc (0 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) 2}
    let Ω_phys : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball (!₂[(1 : ℝ), 1]) (3 / 4), isOpen_ball⟩
    let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω_comp
    let μN : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (euclideanSurfaceMeasure (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))).restrict ∅
    let μD : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (euclideanSurfaceMeasure (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        (frontier (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))))
    let α : EuclideanSpace ℝ (Fin 2) → ℝ :=
      indicator (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 1)
    let C : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2) :=
      fun _ ↦ Elasticity.isotropicElasticity κ μ
    let Φ : Fin 3 → (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun i x ↦ match i with
        | 0 => cutBoxPhi 0 x | 1 => cutBoxPhi 1 x
        | 2 => (basis cutBoxExtBubbleId x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ∃ (hΦ_diff : ∀ i : Fin 3, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
      (hΦ_vol : ∀ i j : Fin 3, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
        Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
      (hΦ_dir : ∀ i j : Fin 3, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD),
      fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ Pi.single (2 : Fin 3) 1 = 0 ∧
      fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ 2 = 0 ∧
      WithLp.toLp 2 (fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ) ∈
        LinearMap.range
          (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).toEuclideanLin := by
  intro Ω_comp Ω_phys μΩ μN μD α C Φ
  obtain ⟨_, _, _, hfinΩ, hfinD, hμD_cb⟩ := cutBox_domain_props
  obtain ⟨K2, hK2⟩ := cutBoxPhi_lip; obtain ⟨Kb, hKb⟩ := lipschitzWith_basisEuclid cutBoxExtBubbleId
  let K3 : Fin 3 → ℝ≥0 := ![K2 0, K2 1, Kb]
  have hK3 : ∀ i : Fin 3, LipschitzWith (K3 i) (Φ i) := fun i ↦ by
    fin_cases i <;> [exact hK2 0; exact hK2 1; exact lipschitzWith_smul_single hKb 0]
  have hΦ_diff : ∀ i : Fin 3, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x :=
    fun i ↦ ae_restrict_of_ae (ae_differentiableAt_of_lipschitzWith (hK3 i))
  have hα_meas : Measurable α := measurable_const.indicator isOpen_ball.measurableSet
  have hα_bdd : ∃ M : ℝ, ∀ x, |α x| ≤ M :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ (Ω_phys : Set _) <;> simp [α, hx]⟩
  have hΦ_vol : ∀ i j : Fin 3, Integrable (fun x ↦ α x * ⟪fcmStrain (Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ :=
    fun i j ↦ integrable_strain_sq_pair hα_meas hα_bdd _ (hK3 i) (hK3 j)
  have hΦ_dir : ∀ i j : Fin 3, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD := fun i j ↦
    integrable_weighted_inner hμD_cb (isCompact_closedBall _ _) measurable_const
      ⟨β, fun _ ↦ (abs_of_nonneg hβ.le).le⟩ (hK3 i).continuous (hK3 j).continuous.measurable
      ((isCompact_closedBall _ _).exists_bound_of_continuousOn (hK3 j).continuous.continuousOn)
  let S_phys : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (!₂[(1 : ℝ), 1]) (3 / 4)
  have hΦ2_S : ∀ x ∈ S_phys, Φ 2 x = 0 := fun x hx ↦ by
    simp [Φ, cutBoxExtBubble_eq_zero_of_not_left_lt x (closedBall_left_or_right_gt hx)]
  have hε2_S : ∀ x ∈ S_phys, fcmStrain (Φ 2) x = 0 := fun x hx ↦
    (fcmStrain_eq_of_eventuallyEq (v := 0) (eventually_of_mem (((isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).union (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).mem_nhds
      (closedBall_left_or_right_gt hx)) fun y hy ↦ by
      simp [Φ, cutBoxExtBubble_eq_zero_of_not_left_lt y hy])).trans (by
      ext i j; simp [fcmStrain_apply, deformationMatrix_entry_eq])
  have hα_out : ∀ x ∉ S_phys, α x = 0 :=
    fun x hx ↦ indicator_of_notMem (fun h ↦ hx (ball_subset_closedBall h)) _
  have hμN0 : μN = 0 := Measure.restrict_empty
  have hμD_c : μD S_physᶜ = 0 := by
    rw [Measure.restrict_apply' measurableSet_frontier, show S_physᶜ ∩ frontier (Ω_phys : Set _) = ∅
      from eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦
        h1 (sphere_subset_closedBall (frontier_ball_subset_sphere h2)), measure_empty]
  have hμN_le : μN ≤ μD := Measure.restrict_mono (empty_subset _) le_rfl
  have hfinN : IsFiniteMeasure μN := isFiniteMeasure_of_le μD hμN_le
  have hΦ_trac : ∀ i : Fin 3, Integrable (fun x ↦ ⟪Φ i x, f_trac x⟫_ℝ) μN := fun i ↦ by
    simpa only [one_mul] using integrable_weighted_inner (w := fun _ ↦ (1 : ℝ))
      (ae_mono hμN_le hμD_cb) (isCompact_closedBall _ _) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ (hK3 i).continuous hf_meas (hf_bdd.imp fun M hM x _ ↦ hM x)
  have hfin_phys : IsFiniteMeasure (volume.restrict (Ω_phys : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  obtain ⟨_, _, _, hpos2⟩ := cutBoxPhi_posDef_of_dom hκ hμ zero_lt_one hβ
    (volume.restrict (Ω_phys : Set _)) le_rfl Measure.restrict_le_self (fun _ ↦ 1) measurable_const
    ⟨1, fun _ ↦ by norm_num⟩ (fun _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  refine ⟨hΦ_diff, hΦ_vol, hΦ_dir,
    fcmStiffness_mulVec_single_eq_zero_of_exterior μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir
      S_phys hα_out hμD_c 2 hΦ2_S hε2_S,
    fcmLoadVec_eq_zero_of_exterior μΩ μN μD α β b_body f_trac g_dir Φ
      S_phys hα_out (by simp [hμN0]) hμD_c 2 hΦ2_S,
    fcmLoadVec_mem_range_of_zero_energy_vanishes μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir μN b_body
      f_trac g_dir (fun _ ↦ hasMajorSymm_isotropic κ μ) (fun i ↦ integrable_weighted_inner
        (ae_restrict_mem box2_isCompact.measurableSet) box2_isCompact hα_meas hα_bdd
        (hK3 i).continuous hb_meas (hb_bdd.imp fun M hM x _ ↦ hM x))
      hΦ_trac (fun i ↦ integrable_weighted_inner hμD_cb (isCompact_closedBall _ _) measurable_const
        ⟨β, fun _ ↦ (abs_of_nonneg hβ.le).le⟩ (hK3 i).continuous hg_meas
        (hg_bdd.imp fun M hM x _ ↦ hM x)) S_phys hα_out fun z hz ↦ ?_⟩
  let z2 : Fin 2 → ℝ := ![z 0, z 1]
  have hz2_eq : ∀ x ∈ S_phys, (∑ i : Fin 3, z i • Φ i) x = (∑ i : Fin 2, z2 i • cutBoxPhi i) x :=
    fun x hx ↦ by simp [Fin.sum_univ_three, Fin.sum_univ_two, z2, Φ, hΦ2_S x hx]
  have hstr_eq : ∀ x ∈ (Ω_phys : Set _),
      fcmStrain (∑ i : Fin 3, z i • Φ i) x = fcmStrain (∑ i : Fin 2, z2 i • cutBoxPhi i) x :=
    fun x hx ↦ fcmStrain_eq_of_eventuallyEq <| eventually_of_mem (isOpen_ball.mem_nhds hx)
      fun y hy ↦ hz2_eq y (ball_subset_closedBall hy)
  have hvol_eq : (∫ x, α x * ⟪fcmStrain (∑ i : Fin 3, z i • Φ i) x, Elasticity.applyMatrix (C x)
      (fcmStrain (∑ i : Fin 3, z i • Φ i) x)⟫_ℝ ∂μΩ) = ∫ x in (Ω_phys : Set _), 1 * ⟪fcmStrain
        (∑ i : Fin 2, z2 i • cutBoxPhi i) x, Elasticity.applyMatrix (C x)
        (fcmStrain (∑ i : Fin 2, z2 i • cutBoxPhi i) x)⟫_ℝ ∂volume := by
    have hΩm : MeasurableSet (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))) :=
      Ω_phys.isOpen.measurableSet
    have hind : (fun x ↦ α x * ⟪fcmStrain (∑ i : Fin 3, z i • Φ i) x, Elasticity.applyMatrix (C x)
          (fcmStrain (∑ i : Fin 3, z i • Φ i) x)⟫_ℝ) =
        (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun x ↦ 1 *
          ⟪fcmStrain (∑ i : Fin 3, z i • Φ i) x, Elasticity.applyMatrix (C x)
            (fcmStrain (∑ i : Fin 3, z i • Φ i) x)⟫_ℝ) :=
      funext fun x ↦ by by_cases hx : x ∈ (Ω_phys : Set _) <;> simp [α, hx]
    rw [hind, integral_indicator hΩm, Measure.restrict_restrict hΩm, show
      (Ω_phys : Set (EuclideanSpace ℝ (Fin 2))) ∩ Ω_comp = Ω_phys from inter_eq_left.mpr
        ball_subset_box2]
    exact setIntegral_congr_fun hΩm fun x hx ↦ by simp only [hstr_eq x hx]
  have hz2_0 : z2 = 0 := by
    by_contra hne
    have hpos := hpos2.dotProduct_mulVec_pos hne
    rw [star_trivial, fcmStiffness_quad_eq, fcmBilinearEval_def] at hpos
    have hdir_eq : (∫ x, β * ⟪(∑ i : Fin 3, z i • Φ i) x, (∑ i : Fin 3, z i • Φ i) x⟫_ℝ ∂μD) =
        ∫ x, β * ⟪(∑ i : Fin 2, z2 i • cutBoxPhi i) x,
          (∑ i : Fin 2, z2 i • cutBoxPhi i) x⟫_ℝ ∂μD :=
      integral_congr_ae <| hμD_cb.mono fun x hx ↦ by dsimp only; rw [hz2_eq x hx]
    rw [fcmBilinearEval_def] at hz; linarith [hvol_eq, hdir_eq, hz, hpos]
  have hS0 : ∀ x ∈ S_phys, (∑ i : Fin 3, z i • Φ i) x = 0 :=
    fun x hx ↦ by rw [hz2_eq x hx, hz2_0]; simp
  exact ⟨.of_forall fun x hx ↦ hS0 x hx, by rw [hμN0]; simp, hμD_cb.mono fun x hx ↦ hS0 x hx⟩

end CurvedCutWitnesses
end Papers.arxiv_1809_00828

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Hypercontractivity
public import PaperLib.Probability.RoughPath.GaussianLift
public import Papers.arxiv_1803_11039.Regularity
public import Papers.arxiv_1803_11039.SamplePathRegularity

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import PaperLib.Probability.RoughPath.TwoDimVariation
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.GarsiaRodemichRumsey
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_1803_11039.LevyAreaFourthMoment
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Stationary Fractional Ornstein–Uhlenbeck Lévy Area Estimates

This module formalizes Section 3.1.3 (`fOU_ActaMS.tex:790–967`) and Section 3.2
(`fOU_ActaMS.tex:1077–1085`)
of Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and Parameter Estimation for fOU Processes
via Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`), proved under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 3.1.3, Lemma 3.9:
  `hypercontractivity_wienerChaos`.
* Stationary fOU `IsGaussianRoughProcess` and canonical lift:
  `isGaussianProcess_fouStationaryCont`, `integral_mul_fouStationaryCont_diagonal_offDiag`,
  `isGaussianRoughProcess_fouStationaryCont_diagonal`.
* Rough path bridge between `fouStepTwo` and the canonical Gaussian lift:
  `tendsto_dyadicAnchoredStratMatrix_fouStationaryCont_L2`,
  `ae_fouStepTwo_fouStationaryCont_eq`, `ae_fouRoughIntegralX_fouStepTwo_eq`.
* `dyadicTwoDimFullTrapSum` bridge, Eq. (3.23), $H = 1 / 2$ linear
  second-moment bound, and Section 3.2 (`fOU_ActaMS.tex:1083–1085`):
  `tendsto_dyadicTwoDimFullTrapSum_sub_fullSum`, `integral_sq_fouRoughIntegralX_stationary_le`,
  `integral_sq_fouRoughIntegralX_stationary_half_le`,
  `integral_sq_fouRoughIntegralX_stationary_ge_one_le`.
* `arXiv:1803.11039v3`, Section 3.1.3, Proposition 3.10:
  `exists_holder_fouRoughIntegralX_stationary_offDiag`,
  `exists_holder_fouRoughIntegralX_fouStepTwo_offDiag`.

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal Matrix.Norms.Frobenius NNReal Real Topology

/-! ### 1. Lemma 3.9: Wiener Chaos Hypercontractivity -/

section Hypercontractivity

/-- **Lemma 3.9 (Friz–Victoir Lemma 15.21)**: for any `q : ℕ`,
`Z ∈ C^q(P)`, and `p ≥ 2` (in particular `p > 2`),
`(𝔼 |Z|^2)^{1/2} ≤ (𝔼 |Z|^p)^{1/p} ≤ (q + 1) (p - 1)^{q/2} (𝔼 |Z|^2)^{1/2}`. -/
theorem hypercontractivity_wienerChaos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {Z : Ω → ℝ} (hZ : InWienerChaos P q Z) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤
        ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
          (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) :=
  hZ.hypercontractivity hp

end Hypercontractivity

/-! ### 2. `IsGaussianRoughProcess` and Canonical Lift for Stationary fOU -/

section StationaryGaussianRoughProcess

private lemma isGaussianProcess_fouStationary1D_pi {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (σ : ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    IsGaussianProcess
      (fun (t : ℝ) (ω : Ω) (i : Fin d) ↦ fouStationary1DCont (hB.coord i) σ (hlam i) t ω) P := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  let f : Fin d → Ω → (I → ℝ) := fun i ω t ↦ fouStationary1DCont (hB.coord i) σ (hlam i) t.1 ω
  have hf_gauss : ∀ i : Fin d, HasGaussianLaw (f i) P := fun i ↦
    (isGaussianProcess_fouStationary1DCont (hB.coord i) σ (hlam i)).hasGaussianLaw I
  have hf_indep : iIndepFun f P := by
    let Y : Fin d → Ω → (ℝ → ℝ) := fun i ω r ↦ B r ω i
    have hY_indep : iIndepFun Y P := hB.iIndepFun_coords
    let RS : ℕ → ℕ → Fin d → ℝ → (ℝ → ℝ) → ℝ := fun k n i t b ↦
      σ * b t - σ * lam i * ((((k : ℝ) + 1) / (n : ℝ)) *
        ∑ j ∈ Finset.range n,
          Real.exp (-lam i * (((k : ℝ) + 1) - (j : ℝ) * (((k : ℝ) + 1) / (n : ℝ)))) *
            b (t - ((k : ℝ) + 1) + (j : ℝ) * (((k : ℝ) + 1) / (n : ℝ))))
    have hRS_meas : ∀ k n (i : Fin d) (t : ℝ), Measurable (RS k n i t) := fun k n i t ↦ by
      dsimp only [RS]; fun_prop
    let g : Fin d → (ℝ → ℝ) → (I → ℝ) := fun i b t ↦
      Filter.liminf (fun k : ℕ ↦ Filter.liminf (fun n : ℕ ↦ RS k n i t.1 b) atTop) atTop
    have hg_meas : ∀ i : Fin d, Measurable (g i) := fun i ↦
      measurable_pi_iff.mpr fun t ↦
        Measurable.liminf fun k ↦ Measurable.liminf fun n ↦ hRS_meas k n i t.1
    have hcomp_indep : iIndepFun (fun i ↦ g i ∘ Y i) P := hY_indep.comp g hg_meas
    refine hcomp_indep.congr fun i ↦ ?_
    filter_upwards [ae_fouStationary1DCont_eq (hB.coord i) σ (hlam i),
      (hB.coord i).ae_integrableOn_exp_mul_Iic (hlam i)] with ω hcont hint
    ext t
    have hRS_tend (k : ℕ) : Tendsto (fun n ↦ RS k n i t.1 (Y i ω)) atTop
        (𝓝 (σ * B t.1 ω i - σ * lam i *
          ∫ s in (t.1 - ((k : ℝ) + 1))..t.1, Real.exp (-lam i * (t.1 - s)) * B s ω i)) := by
      have hc : Continuous (fun s ↦ Real.exp (-lam i * (t.1 - s)) * B s ω i) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).mul
          ((hB.coord i).continuous_paths ω)
      have hr := tendsto_riemannSum_left_Icc (by linarith : t.1 - ((k : ℝ) + 1) ≤ t.1)
        hc.continuousOn
      have hRS_eq : (fun n : ℕ ↦ RS k n i t.1 (Y i ω)) = fun n : ℕ ↦
          σ * B t.1 ω i - σ * lam i *
            (((t.1 - (t.1 - ((k : ℝ) + 1))) / (n : ℝ)) *
              ∑ j ∈ Finset.range n,
                Real.exp (-lam i * (t.1 - ((t.1 - ((k : ℝ) + 1)) +
                  (j : ℝ) * ((t.1 - (t.1 - ((k : ℝ) + 1))) / (n : ℝ))))) *
                B ((t.1 - ((k : ℝ) + 1)) +
                  (j : ℝ) * ((t.1 - (t.1 - ((k : ℝ) + 1))) / (n : ℝ))) ω i) := by
        ext n; dsimp only [RS, Y]
        rw [show t.1 - (t.1 - ((k : ℝ) + 1)) = (k : ℝ) + 1 by ring]
        congr 2; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; congr 1; ring
      rw [hRS_eq]
      exact tendsto_const_nhds.sub (hr.const_mul (σ * lam i))
    have hk_tend : Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ RS k n i t.1 (Y i ω)) atTop)
        atTop (𝓝 (f i ω t)) := by
      simp_rw [fun k ↦ (hRS_tend k).liminf_eq]
      rw [show f i ω t = σ * B t.1 ω i - σ * lam i *
          ∫ s in Iic t.1, Real.exp (-lam i * (t.1 - s)) * B s ω i from hcont t.1]
      exact tendsto_const_nhds.sub ((intervalIntegral_tendsto_integral_Iic t.1 (hint t.1)
        (tendsto_atTop_atBot.mpr fun b ↦ ⟨⌈t.1 - b⌉₊, fun k hk ↦ by
          linarith [Nat.le_ceil (t.1 - b), (Nat.cast_le (α := ℝ)).mpr hk]⟩)).const_mul
        (σ * lam i))
    exact hk_tend.liminf_eq
  let e : (Fin d → I → ℝ) ≃L[ℝ] (I → Fin d → ℝ) :=
    { toFun := fun x t i ↦ x i t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y i t ↦ y t i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
        (continuous_apply _).comp (continuous_apply _)
      continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
        (continuous_apply _).comp (continuous_apply _) }
  exact (hf_indep.hasGaussianLaw hf_gauss).map e.toContinuousLinearMap

/-- **Gaussian process law for `fouStationaryCont`**: for any positive-definite drift matrix `Γ`
and volatility `σ : ℝ`, `fouStationaryCont hB Γ hΓ σ` is a Gaussian process on `ℝ`. -/
theorem isGaussianProcess_fouStationaryCont {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : Γ.PosDef) (σ : ℝ) :
    IsGaussianProcess (fouStationaryCont hB Γ hΓ σ) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun t ω ↦ U.mulVec (B t ω)
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  let X' : ℝ → Ω → (Fin d → ℝ) :=
    fun t ω i ↦ fouStationary1DCont (hB'.coord i) σ (hlam i) t ω
  have hX'_gp : IsGaussianProcess X' P := isGaussianProcess_fouStationary1D_pi hB' σ hlam
  have hUX_gp : IsGaussianProcess (fun t ω ↦ Uᵀ.mulVec (X' t ω)) P :=
    hX'_gp.comp_left fun _ ↦ (Matrix.mulVecLin Uᵀ).toContinuousLinearMap
  refine hUX_gp.congr fun t ↦ ?_
  have hdiag_pos : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam
  filter_upwards [ae_fouStationaryCont_eq hB Γ hΓ σ,
    ae_fouStationaryCont_eq hB' (Matrix.diagonal lam) hdiag_pos σ,
    ae_fouStationaryCont_diagonal_apply hB' hlam hdiag_pos σ] with ω hω hω' hdiag'
  have hX'_eq : X' t ω = fouStationary (Matrix.diagonal lam) (σ • 1) B' t ω := by
    ext i
    rw [show X' t ω i = fouStationary1DCont (hB'.coord i) σ (hlam i) t ω from rfl,
      ← hdiag' t i, hω' t]
  rw [hω t, hX'_eq, ← hdiag, ← mulVec_fouStationary_orthogonal Γ σ B hU t ω,
    Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]

/-- **Off-diagonal orthogonality for diagonal `fouStationaryCont`**: for `i ≠ j`,
`𝔼[Xbar_s^i Xbar_t^j] = 0`. -/
theorem integral_mul_fouStationaryCont_diagonal_offDiag {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    (s t : ℝ) {i j : Fin d} (hij : i ≠ j) :
    ∫ ω, fouStationaryCont hB (Matrix.diagonal lam) hΓ σ s ω i *
      fouStationaryCont hB (Matrix.diagonal lam) hΓ σ t ω j ∂P = 0 := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Y : Fin d → Ω → (ℝ → ℝ) := fun k ω r ↦ B r ω k
  have hY_indep : iIndepFun Y P := hB.iIndepFun_coords
  let RS : ℕ → ℕ → Fin d → ℝ → (ℝ → ℝ) → ℝ := fun k n q u b ↦
    σ * b u - σ * lam q * ((((k : ℝ) + 1) / (n : ℝ)) *
      ∑ m ∈ Finset.range n,
        Real.exp (-lam q * (((k : ℝ) + 1) - (m : ℝ) * (((k : ℝ) + 1) / (n : ℝ)))) *
          b (u - ((k : ℝ) + 1) + (m : ℝ) * (((k : ℝ) + 1) / (n : ℝ))))
  have hRS_meas : ∀ k n (q : Fin d) (u : ℝ), Measurable (RS k n q u) := fun k n q u ↦ by
    dsimp only [RS]; fun_prop
  let g : Fin d → ℝ → (ℝ → ℝ) → ℝ := fun q u b ↦
    Filter.liminf (fun k : ℕ ↦ Filter.liminf (fun n : ℕ ↦ RS k n q u b) atTop) atTop
  have hg_meas : ∀ (q : Fin d) (u : ℝ), Measurable (g q u) := fun q u ↦
    Measurable.liminf fun k ↦ Measurable.liminf fun n ↦ hRS_meas k n q u
  have hg_eq : ∀ (q : Fin d) (u : ℝ),
      (fun ω ↦ g q u (Y q ω)) =ᵐ[P] fun ω ↦ fouStationary1DCont (hB.coord q) σ (hlam q) u ω :=
    fun q u ↦ by
      filter_upwards [ae_fouStationary1DCont_eq (hB.coord q) σ (hlam q),
        (hB.coord q).ae_integrableOn_exp_mul_Iic (hlam q)] with ω hcont hint
      have hRS_tend (k : ℕ) : Tendsto (fun n ↦ RS k n q u (Y q ω)) atTop
          (𝓝 (σ * B u ω q - σ * lam q *
            ∫ r in (u - ((k : ℝ) + 1))..u, Real.exp (-lam q * (u - r)) * B r ω q)) := by
        have hc : Continuous (fun r ↦ Real.exp (-lam q * (u - r)) * B r ω q) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul
            ((hB.coord q).continuous_paths ω)
        have hr := tendsto_riemannSum_left_Icc (by linarith : u - ((k : ℝ) + 1) ≤ u)
          hc.continuousOn
        have hRS_eq : (fun n : ℕ ↦ RS k n q u (Y q ω)) = fun n : ℕ ↦
            σ * B u ω q - σ * lam q *
              (((u - (u - ((k : ℝ) + 1))) / (n : ℝ)) *
                ∑ m ∈ Finset.range n,
                  Real.exp (-lam q * (u - ((u - ((k : ℝ) + 1)) +
                    (m : ℝ) * ((u - (u - ((k : ℝ) + 1))) / (n : ℝ))))) *
                  B ((u - ((k : ℝ) + 1)) +
                    (m : ℝ) * ((u - (u - ((k : ℝ) + 1))) / (n : ℝ))) ω q) := by
          ext n; dsimp only [RS, Y]
          rw [show u - (u - ((k : ℝ) + 1)) = (k : ℝ) + 1 by ring]
          congr 2; congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          congr 2; congr 1; ring
        rw [hRS_eq]
        exact tendsto_const_nhds.sub (hr.const_mul (σ * lam q))
      have hk_tend : Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ RS k n q u (Y q ω)) atTop)
          atTop (𝓝 (fouStationary1DCont (hB.coord q) σ (hlam q) u ω)) := by
        simp_rw [fun k ↦ (hRS_tend k).liminf_eq]
        rw [hcont u]
        exact tendsto_const_nhds.sub ((intervalIntegral_tendsto_integral_Iic u (hint u)
          (tendsto_atTop_atBot.mpr fun b ↦ ⟨⌈u - b⌉₊, fun k hk ↦ by
            linarith [Nat.le_ceil (u - b), (Nat.cast_le (α := ℝ)).mpr hk]⟩)).const_mul
          (σ * lam q))
      exact hk_tend.liminf_eq
  have hind_1d : (fun ω ↦ fouStationary1DCont (hB.coord i) σ (hlam i) s ω) ⟂ᵢ[P]
      fun ω ↦ fouStationary1DCont (hB.coord j) σ (hlam j) t ω := by
    have hind_g : (fun ω ↦ g i s (Y i ω)) ⟂ᵢ[P] fun ω ↦ g j t (Y j ω) :=
      (hY_indep.indepFun hij).comp (hg_meas i s) (hg_meas j t)
    exact hind_g.congr (hg_eq i s) (hg_eq j t)
  have hae_mul : (fun ω ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ s ω i *
      fouStationaryCont hB (Matrix.diagonal lam) hΓ σ t ω j) =ᵐ[P]
      fun ω ↦ fouStationary1DCont (hB.coord i) σ (hlam i) s ω *
        fouStationary1DCont (hB.coord j) σ (hlam j) t ω := by
    filter_upwards [ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ] with ω hω
    rw [hω s i, hω t j]
  rw [integral_congr_ae hae_mul, hind_1d.integral_fun_mul_eq_mul_integral
    ((measurable_fouStationary1DCont (hB.coord i) σ (hlam i) s).aestronglyMeasurable)
    ((measurable_fouStationary1DCont (hB.coord j) σ (hlam j) t).aestronglyMeasurable),
    integral_fouStationary1DCont (hB.coord i) σ (hlam i) s,
    integral_fouStationary1DCont (hB.coord j) σ (hlam j) t, mul_zero]

private lemma le_fold_max_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f ∧ ∀ i ∈ s, f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ⟨le_max_of_le_right ih.1, fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih.2 i his)⟩

/-- **Gaussian rough process structure for stationary diagonal fOU** (`1 / 3 < H ≤ 1 / 2`). -/
theorem isGaussianRoughProcess_fouStationaryCont_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) :
    IsGaussianRoughProcess d H (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hH0 : 0 < H := by linarith
  have hgp := isGaussianProcess_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  have hmean : ∀ (t : ℝ) (i : Fin d),
      ∫ ω, fouStationaryCont hB (Matrix.diagonal lam) hΓ σ t ω i ∂P = 0 := fun t i ↦ by
    have hae : (fun ω ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ t ω i) =ᵐ[P]
        fun ω ↦ fouStationary1DCont (hB.coord i) σ (hlam i) t ω :=
      (ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ).mono fun _ hω ↦ hω t i
    rw [integral_congr_ae hae]
    exact integral_fouStationary1DCont (hB.coord i) σ (hlam i) t
  have hcov_fn : ∀ (i : Fin d),
      (fun uv : ℝ × ℝ ↦
        ∫ ω, fouStationaryCont hB (Matrix.diagonal lam) hΓ σ uv.1 ω i *
          fouStationaryCont hB (Matrix.diagonal lam) hΓ σ uv.2 ω i ∂P) =
      fun uv : ℝ × ℝ ↦
        ∫ ω, fouStationary1D σ (lam i) (fun r ω' ↦ B r ω' i) uv.1 ω *
          fouStationary1D σ (lam i) (fun r ω' ↦ B r ω' i) uv.2 ω ∂P := fun i ↦ by
    ext uv
    refine integral_congr_ae ?_
    filter_upwards [ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ,
      ae_fouStationary1DCont_eq (hB.coord i) σ (hlam i)] with ω h1 h2
    rw [h1 uv.1 i, h1 uv.2 i, h2 uv.1, h2 uv.2]
  have hinc_fn : ∀ (i : Fin d) (u v : ℝ),
      ∫ ω, (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ v ω i -
        fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω i) ^ 2 ∂P =
      ∫ ω, (fouStationary1D σ (lam i) (fun r ω' ↦ B r ω' i) v ω -
        fouStationary1D σ (lam i) (fun r ω' ↦ B r ω' i) u ω) ^ 2 ∂P := fun i u v ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ,
      ae_fouStationary1DCont_eq (hB.coord i) σ (hlam i)] with ω h1 h2
    rw [h1 v i, h1 u i, h2 v, h2 u]
  refine ⟨hH3, hH1, hgp, measurable_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ,
    continuous_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ, hmean,
    fun s t {i j} hij ↦ integral_mul_fouStationaryCont_diagonal_offDiag hB hlam hΓ σ s t hij,
    fun T _ ↦ ?_⟩
  rcases hH1.lt_or_eq with hHlt | rfl
  · choose C_inc hC_inc0 hC_inc using fun i : Fin d ↦
      integral_sub_sq_fouStationary1D_le_of_le_half hH0 hHlt.le (hB.coord i) σ (hlam i)
    choose C_var hC_var0 hC_var using fun i : Fin d ↦
      twoDimPVar_fouStationary1D_rpow_le hH0 hHlt σ (hlam i)
    let C : ℝ := Finset.univ.fold max 0 fun i : Fin d ↦ max (C_inc i) (C_var i)
    have hC_ge : ∀ i : Fin d, max (C_inc i) (C_var i) ≤ C := fun i ↦
      (le_fold_max_of_mem Finset.univ
        (fun j : Fin d ↦ max (C_inc j) (C_var j))).2 i (Finset.mem_univ i)
    have hC0 : 0 ≤ C :=
      (le_fold_max_of_mem Finset.univ (fun j : Fin d ↦ max (C_inc j) (C_var j))).1
    refine ⟨C, hC0, fun i u _ v _ huv ↦ ?_, fun i ↦ ⟨?_, fun s _ t _ hst ↦ ?_⟩⟩
    · rw [hinc_fn, ← abs_of_nonneg (sub_nonneg.mpr huv)]
      exact (hC_inc i u v).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (hC_ge i)) (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [hcov_fn i]
      exact hasFiniteTwoDimPVar_fouStationary1D hH0 hHlt (hB.coord i) σ (hlam i) 0 T
    · rw [hcov_fn i]
      exact (hC_var i (hB.coord i) hst).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (hC_ge i)) (sub_nonneg.mpr hst))
  · refine ⟨6 * σ ^ 2, by positivity, fun i u _ v _ huv ↦ ?_, fun i ↦ ⟨?_, fun s _ t _ hst ↦ ?_⟩⟩
    · rw [hinc_fn, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← abs_of_nonneg (sub_nonneg.mpr huv)]
      exact (integral_sub_sq_fouStationary1D_half_le (hB.coord i) σ (hlam i) u v).trans
        (by nlinarith [sq_nonneg σ, abs_nonneg (v - u)])
    · rw [hcov_fn i, show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num]
      exact hasFiniteTwoDimPVar_fouStationary1D_half (hB.coord i) σ (hlam i) 0 T
    · rw [hcov_fn i, show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
      exact twoDimPVar_fouStationary1D_half_le (hB.coord i) σ (hlam i) hst

end StationaryGaussianRoughProcess

/-! ### 3. Rough Path Bridge Between `fouStepTwo` and Canonical Gaussian Lift -/

section RoughPathBridge

/-- Local Frobenius `ENormedAddCommMonoid` instance on `d × d` real matrices. -/
noncomputable local instance instStationaryFrobeniusENormedAddCommMonoid {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusNormedAddCommGroup

/-- Local low-priority Frobenius `ContinuousENorm` instance on `d × d` real matrices. -/
noncomputable local instance (priority := low) instStationaryFrobeniusContinuousENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instStationaryFrobeniusENormedAddCommMonoid (d := d)).toContinuousENorm

noncomputable local instance instStationaryFrobeniusCompleteSpace {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))

noncomputable local instance instStationaryMatrixPseudoMetrizableSpace {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

noncomputable local instance instStationaryMatrixIsNormableSpace {d : ℕ} :
    IsNormableSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (IsNormableSpace ℝ (Fin d → Fin d → ℝ))

private noncomputable def matEntryCLM {d : ℕ} (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma intervalIntegral_matrix_apply {d : ℕ} {a b : ℝ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℝ} (hf : IntervalIntegrable f volume a b) (i j : Fin d) :
    (∫ r in a..b, f r) i j = ∫ r in a..b, f r i j :=
  ((matEntryCLM i j).intervalIntegral_comp_comm hf).symm

private lemma tendsto_dyadicTrap_sub_integral_mul {s t : ℝ} (hst : s ≤ t)
    {f g D : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hD : ∀ u : ℝ, HasDerivAt D (-g u) u) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 ^ N),
      (((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2) *
        (D (dyadicPt s t N (k + 1)) - D (dyadicPt s t N k)))
      atTop (𝓝 (-(∫ u in s..t, (f u - f s) * g u))) := by
  rcases hst.eq_or_lt with rfl | hlt
  · have h0 : ∀ N : ℕ, (∑ k ∈ Finset.range (2 ^ N),
        (((f (dyadicPt s s N k) - f s) + (f (dyadicPt s s N (k + 1)) - f s)) / 2) *
          (D (dyadicPt s s N (k + 1)) - D (dyadicPt s s N k))) = 0 := fun N ↦ by
      simp [dyadicPt_def]
    simp only [h0, intervalIntegral.integral_same, neg_zero, tendsto_const_nhds]
  have hD_sub : ∀ a c : ℝ, D c - D a = -(∫ u in a..c, g u) := fun a c ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := c)
      (fun u _ ↦ hD u) (hg.neg.intervalIntegrable a c)
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  obtain ⟨C_g, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc s t))
  let M : ℝ := max C_g 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right C_g 0]
  have hts_pos : 0 < t - s := sub_pos.mpr hlt
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' : ℝ := ε / (2 * M * (t - s))
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) ε' hε'_pos
  have hstep_tend : Tendsto (fun N : ℕ ↦ (t - s) / (2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).congr fun n ↦ by rw [_root_.one_div_pow, inv_eq_one_div]).const_mul (t - s)
  filter_upwards [(tendsto_order.mp hstep_tend).2 δ hδ_pos] with N hN
  have hsplit : (∫ u in s..t, (f u - f s) * g u) = ∑ k ∈ Finset.range (2 ^ N),
      ∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), (f u - f s) * g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ N)
      (f := fun u ↦ (f u - f s) * g u) (a := fun k ↦ dyadicPt s t N k)
      fun k _ ↦ ((hf.sub continuous_const).mul hg).intervalIntegrable (μ := volume) _ _
    simpa only [dyadicPt_zero, dyadicPt_two_pow] using h.symm
  have hdiff : (∑ k ∈ Finset.range (2 ^ N),
      (((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2) *
        (D (dyadicPt s t N (k + 1)) - D (dyadicPt s t N k))) -
      (-(∫ u in s..t, (f u - f s) * g u)) =
      ∑ k ∈ Finset.range (2 ^ N),
        ∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)),
          ((f u - f s) -
            (((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2)) * g u := by
    rw [sub_neg_eq_add, hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let c_k : ℝ := ((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2
    have hadd := intervalIntegral.integral_add
      ((hg.const_mul c_k).neg.intervalIntegrable (μ := volume)
        (dyadicPt s t N k) (dyadicPt s t N (k + 1)))
      (((hf.sub (continuous_const (y := f s))).mul hg).intervalIntegrable (μ := volume)
        (dyadicPt s t N k) (dyadicPt s t N (k + 1)))
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply] at hadd
    rw [hD_sub, mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    dsimp only [c_k] at hadd ⊢
    rw [← hadd]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [Real.dist_eq, hdiff]
  have hterm : ∀ k ∈ Finset.range (2 ^ N),
      |∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)),
        ((f u - f s) -
          (((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2)) * g u| ≤
      (ε' * M) * (dyadicPt s t N (k + 1) - dyadicPt s t N k) := fun k hk ↦ by
    have hk_lt : k < 2 ^ N := Finset.mem_range.mp hk
    let a_k := dyadicPt s t N k; let b_k := dyadicPt s t N (k + 1)
    have ha_mem : a_k ∈ Icc s t := dyadicPt_mem_Icc hst N hk_lt.le
    have hb_mem : b_k ∈ Icc s t := dyadicPt_mem_Icc hst N hk_lt
    have hab : a_k ≤ b_k := monotone_dyadicPt hst N (Nat.le_succ k)
    have hba : b_k - a_k = (t - s) / (2 : ℝ) ^ N := dyadicPt_succ_sub s t N k
    have hbd_u : ∀ u ∈ Ioc a_k b_k,
        ‖((f u - f s) - (((f a_k - f s) + (f b_k - f s)) / 2)) * g u‖ ≤ ε' * M := fun u hu ↦ by
      have hu_mem : u ∈ Icc s t := ⟨ha_mem.1.trans hu.1.le, hu.2.trans hb_mem.2⟩
      have hua : dist u a_k < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]; linarith [hu.2, hba, hN]
      have hub : dist u b_k < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1, hba,
          hN]
      have hf1 : |f u - f a_k| < ε' := by
        simpa only [Real.dist_eq] using huc u hu_mem a_k ha_mem hua
      have hf2 : |f u - f b_k| < ε' := by
        simpa only [Real.dist_eq] using huc u hu_mem b_k hb_mem hub
      have hmid : |(f u - f s) - (((f a_k - f s) + (f b_k - f s)) / 2)| ≤ ε' := by
        rw [show (f u - f s) - (((f a_k - f s) + (f b_k - f s)) / 2) =
          ((f u - f a_k) + (f u - f b_k)) / 2 by ring, abs_div,
          abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        linarith [abs_add_le (f u - f a_k) (f u - f b_k)]
      have hg_bd : |g u| ≤ M := by
        have h1 := hCg u hu_mem; rw [Real.norm_eq_abs] at h1
        dsimp only [M]; linarith [le_max_left C_g 0]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hmid hg_bd (abs_nonneg _) hε'_pos.le
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := a_k) (b := b_k)
      fun u hu ↦ hbd_u u (by rwa [uIoc_of_le hab] at hu)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hni
  calc |∑ k ∈ Finset.range (2 ^ N), _|
      ≤ ∑ k ∈ Finset.range (2 ^ N), |∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ N), (ε' * M) * (dyadicPt s t N (k + 1) - dyadicPt s t N k) :=
        Finset.sum_le_sum hterm
    _ = (ε' * M) * (t - s) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub, dyadicPt_two_pow, dyadicPt_zero]
    _ = ε / 2 := by dsimp only [ε']; field_simp [hM_pos.ne', hts_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_dyadicAnchoredStratMatrix_fouProcess_pointwise {d : ℕ}
    (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) {s t : ℝ} (hst : s ≤ t) (i j : Fin d) :
    let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
    let x : ℝ → (Fin d → ℝ) := fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()
    Tendsto (fun N : ℕ ↦
      dyadicAnchoredStratMatrix d x s t N i j - σ ^ 2 * dyadicAnchoredStratMatrix d b s t N i j)
      atTop
      (𝓝 (fouStepTwo Γ S x₀ b 𝔹 (s, t) i j - σ ^ 2 * 𝔹 (s, t) i j)) := by
  intro S x
  let D : ℝ → (Fin d → ℝ) := fun r ↦ x r - S.mulVec (b r)
  let g : ℝ → (Fin d → ℝ) := fun r ↦ Γ.mulVec (x r)
  have hx_cont : Continuous x := continuous_fouProcess Γ S x₀ hb
  have hg_cont : Continuous g := continuous_pi fun q ↦ by
    simp only [g, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul ((continuous_apply r).comp hx_cont)
  have hD_cont : Continuous D := hx_cont.sub
    ((Matrix.mulVecLin S).toContinuousLinearMap.continuous.comp hb)
  have hD_deriv : ∀ (q : Fin d) (u : ℝ), HasDerivAt (fun r ↦ D r q) (-g u q) u := fun q u ↦
    hasDerivAt_fouProcess_sub_mulVec Γ S x₀ hb u q
  have hT2 := tendsto_dyadicTrap_sub_integral_mul hst ((continuous_apply i).comp hb)
    ((continuous_apply j).comp hg_cont) (hD_deriv j)
  have hT2_swap := tendsto_dyadicTrap_sub_integral_mul hst ((continuous_apply j).comp hb)
    ((continuous_apply i).comp hg_cont) (hD_deriv i)
  have hT3 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 ^ N),
      (((D (dyadicPt s t N k) i - D s i) + (D (dyadicPt s t N (k + 1)) i - D s i)) / 2) *
        (b (dyadicPt s t N (k + 1)) j - b (dyadicPt s t N k) j))
      atTop (𝓝 ((D t i - D s i) * (b t j - b s j) + ∫ u in s..t, g u i * (b u j - b s j))) := by
    simp_rw [dyadicTrap_summation_by_parts (fun r ↦ D r i) (fun r ↦ b r j) s t]
    have hmul_comm : (∫ u in s..t, (b u j - b s j) * g u i) =
        ∫ u in s..t, g u i * (b u j - b s j) :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    rw [← hmul_comm, ← sub_neg_eq_add]
    exact tendsto_const_nhds.sub hT2_swap
  have hT4 := tendsto_dyadicTrap_sub_integral_mul hst ((continuous_apply i).comp hD_cont)
    ((continuous_apply j).comp hg_cont) (hD_deriv j)
  have hlim_eq : fouStepTwo Γ S x₀ b 𝔹 (s, t) i j - σ ^ 2 * 𝔹 (s, t) i j =
      σ * (-(∫ u in s..t, (b u i - b s i) * g u j)) +
      σ * ((D t i - D s i) * (b t j - b s j) + ∫ u in s..t, g u i * (b u j - b s j)) +
      (-(∫ u in s..t, (D u i - D s i) * g u j)) := by
    have hS1 : (S * 𝔹 (s, t) * Sᵀ) i j = σ ^ 2 * 𝔹 (s, t) i j := by
      simp [S, sq, mul_assoc]
    have hS2 : (S * fouCrossBD Γ S x₀ b (s, t)) i j =
        σ * (-(∫ u in s..t, (b u i - b s i) * g u j)) := by
      have hc : Continuous fun u ↦ matrixOuterProd (Fin d) (b u - b s) (g u) :=
        (matrixOuterProdCLM d).continuous₂.comp
          ((hb.sub (continuous_const (y := b s))).prodMk hg_cont)
      have hint_eq := intervalIntegral_matrix_apply (hc.intervalIntegrable (μ := volume) s t) i j
      simp only [S, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
        fouCrossBD_apply, Matrix.neg_apply]
      change σ * -((∫ u in s..t, matrixOuterProd (Fin d) (b u - b s) (g u)) i j) = _
      rw [hint_eq]
      simp only [matrixOuterProd_apply, Pi.sub_apply]
    have hS3 : (fouCrossDB Γ S x₀ b (s, t) * Sᵀ) i j =
        σ * ((D t i - D s i) * (b t j - b s j) + ∫ u in s..t, g u i * (b u j - b s j)) := by
      have hc : Continuous fun u ↦ matrixOuterProd (Fin d) (g u) (b u - b s) :=
        (matrixOuterProdCLM d).continuous₂.comp
          (hg_cont.prodMk (hb.sub (continuous_const (y := b s))))
      have hint_eq := intervalIntegral_matrix_apply (hc.intervalIntegrable (μ := volume) s t) i j
      simp only [S, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_apply, smul_eq_mul, fouCrossDB_apply, Matrix.add_apply]
      change σ * (matrixOuterProd (Fin d) (D t - D s) (b t - b s) i j +
        (∫ u in s..t, matrixOuterProd (Fin d) (g u) (b u - b s)) i j) = _
      rw [hint_eq]
      simp only [matrixOuterProd_apply, Pi.sub_apply]
    have hS4 : fouCrossDD Γ S x₀ b (s, t) i j = -(∫ u in s..t, (D u i - D s i) * g u j) := by
      have hc : Continuous fun u ↦ matrixOuterProd (Fin d) (D u - D s) (g u) :=
        (matrixOuterProdCLM d).continuous₂.comp
          ((hD_cont.sub (continuous_const (y := D s))).prodMk hg_cont)
      have hint_eq := intervalIntegral_matrix_apply (hc.intervalIntegrable (μ := volume) s t) i j
      simp only [fouCrossDD_apply, Matrix.neg_apply]
      change -((∫ u in s..t, matrixOuterProd (Fin d) (D u - D s) (g u)) i j) = _
      rw [hint_eq]
      simp only [matrixOuterProd_apply, Pi.sub_apply]
    rw [fouStepTwo_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, hS1, hS2, hS3, hS4]
    ring
  rw [hlim_eq]
  exact (((hT2.const_mul σ).add (hT3.const_mul σ)).add hT4).congr fun N ↦
    (dyadicAnchoredStratMatrix_fouProcess_sub_smul_sq Γ σ x₀ b s t N i j).symm

/-- **Dyadic Stratonovich $L^2(P)$ convergence to `fouStepTwo`** (`arXiv:1803.11039v3`,
Section 3.1.3): for `0 ≤ s ≤ t`, `dyadicAnchoredStratMatrix d (Xbar · ω) s t N i j` converges in
`L^2(P)` to `fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) i j`. -/
theorem tendsto_dyadicAnchoredStratMatrix_fouStationaryCont_L2 {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin d) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
      dyadicAnchoredStratMatrix d
        (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω) s t N i j -
      fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω) (s, t) i j) 2 P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Γ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
  let Xbar := fouStationaryCont hB Γ hΓ σ
  let f_X : ℕ → Ω → ℝ := fun N ω ↦ dyadicAnchoredStratMatrix d (Xbar · ω) s t N i j
  let f_B : ℕ → Ω → ℝ := fun N ω ↦ σ ^ 2 * dyadicAnchoredStratMatrix d (B · ω) s t N i j
  let L_X : Ω → ℝ := fun ω ↦ fouStepTwo Γ S (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) i j
  let L_B : Ω → ℝ := fun ω ↦ σ ^ 2 * 𝔹 (s, t) ω i j
  let diff : ℕ → Ω → ℝ := fun N ω ↦ (f_X N ω - f_B N ω) - (L_X ω - L_B ω)
  have hX_meas : ∀ u : ℝ, Measurable (Xbar u) := measurable_fouStationaryCont hB Γ hΓ σ
  have hX_eq_proc : ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u →
      Xbar u ω = fouProcess Γ S (Xbar 0 ω) (fun r _ ↦ B r ω) u () := by
    have hint0_ae : ∀ᵐ ω ∂P,
        IntegrableOn (fun r ↦ (Γ * NormedSpace.exp (r • Γ) * S).mulVec (B r ω)) (Iic 0) := by
      filter_upwards [hB.ae_integrableOn_fouStationary_Iic hΓ σ] with ω hω
      dsimp only [Γ, S]
      exact (hω 0).congr_fun (fun r _ ↦ by dsimp only; simp only [zero_sub, neg_neg])
        measurableSet_Iic
    filter_upwards [ae_fouStationaryCont_eq hB Γ hΓ σ, hint0_ae] with ω hstat hint0 u hu
    dsimp only [Xbar, Γ, S]; rw [hstat u, hstat 0]
    exact fouStationary_eq_fouProcess_of_nonneg (Matrix.diagonal lam) (σ • 1)
      (hB.continuous_paths ω) (hB.eval_zero ω) hint0 hu
  have hpt_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ f_X N ω - f_B N ω + L_B ω) atTop (𝓝 (L_X ω)) := by
    filter_upwards [hX_eq_proc] with ω hω
    have hfX_eq : ∀ N : ℕ, f_X N ω =
        dyadicAnchoredStratMatrix d (fun r ↦ fouProcess Γ S (Xbar 0 ω) (fun u _ ↦ B u ω) r ())
          s t N i j := fun N ↦ by
      simp only [f_X, dyadicAnchoredStratMatrix_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < 2 ^ N := Finset.mem_range.mp hk
      rw [hω _ (hs.trans (dyadicPt_mem_Icc hst N hk_lt.le).1),
        hω _ (hs.trans (dyadicPt_mem_Icc hst N hk_lt).1), hω _ hs]
    have hpt := tendsto_dyadicAnchoredStratMatrix_fouProcess_pointwise Γ σ (Xbar 0 ω)
      (hB.continuous_paths ω) (𝔹 · ω) hst i j
    have heq : (fun N : ℕ ↦ f_X N ω - f_B N ω + L_B ω) = fun N : ℕ ↦
        (dyadicAnchoredStratMatrix d (fun r ↦ fouProcess Γ S (Xbar 0 ω) (fun u _ ↦ B u ω) r ())
          s t N i j - σ ^ 2 * dyadicAnchoredStratMatrix d (B · ω) s t N i j) + L_B ω :=
      funext fun N ↦ by dsimp only [f_B, L_B]; rw [hfX_eq N]
    rw [heq]; dsimp only [L_X, L_B, S]
    have hpt' := hpt.add (tendsto_const_nhds (x := σ ^ 2 * 𝔹 (s, t) ω i j))
    rwa [sub_add_cancel] at hpt'
  have hdiff_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ diff N ω) atTop (𝓝 0) := by
    filter_upwards [hpt_lim] with ω hω
    have heq : (fun N ↦ diff N ω) = fun N ↦ (f_X N ω - f_B N ω + L_B ω) - L_X ω :=
      funext fun N ↦ by dsimp only [diff]; ring
    rw [heq]; simpa only [sub_self] using hω.sub (tendsto_const_nhds (x := L_X ω))
  obtain ⟨C_rem, hC_rem0, hf_sub_4⟩ :=
    integral_pow_four_fouStationaryCont_sub_smul_le (by linarith) hB hlam hΓ σ hs hst i j
  have hB_m (r : ℝ) (q : Fin d) : Measurable (fun ω ↦ B r ω q) :=
    (measurable_pi_apply q).comp (hB.measurable_eval r)
  have hX_m (r : ℝ) (q : Fin d) : Measurable (fun ω ↦ Xbar r ω q) :=
    (measurable_pi_apply q).comp (hX_meas r)
  have hfX_m : ∀ N : ℕ, Measurable (f_X N) := fun N ↦ by
    simp only [f_X, dyadicAnchoredStratMatrix_apply]
    exact Finset.measurable_sum (Finset.range (2 ^ N)) fun k _ ↦
      (((hX_m _ i).sub (hX_m _ i)).add ((hX_m _ i).sub (hX_m _ i)) |>.div_const 2).mul
        ((hX_m _ j).sub (hX_m _ j))
  have hfB_m : ∀ N : ℕ, Measurable (f_B N) := fun N ↦ by
    simp only [f_B, dyadicAnchoredStratMatrix_apply]
    exact (Finset.measurable_sum (Finset.range (2 ^ N)) fun k _ ↦
      (((hB_m _ i).sub (hB_m _ i)).add ((hB_m _ i).sub (hB_m _ i)) |>.div_const 2).mul
        ((hB_m _ j).sub (hB_m _ j))).const_mul _
  have hLB_m : Measurable L_B :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (h𝔹.measurable_eval (s,
      t)))).const_mul _
  have hLX_m : AEStronglyMeasurable L_X P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (((hfX_m N).sub (hfB_m N)).add hLB_m).aestronglyMeasurable) hpt_lim
  obtain ⟨hlim_i, hlim_bd⟩ := integral_pow_four_lim_le_of_ae_tendsto
    (fun N ↦ (hfX_m N).sub (hfB_m N)) (hLX_m.sub hLB_m.aestronglyMeasurable)
    (by filter_upwards [hpt_lim] with ω hω
        exact (hω.sub (tendsto_const_nhds (x := L_B ω))).congr
          (fun N ↦ add_sub_cancel_right _ _))
    (by positivity) hf_sub_4
  let mkL : Ω → ℝ := (hLX_m.sub hLB_m.aestronglyMeasurable).mk (fun ω ↦ L_X ω - L_B ω)
  have hmk_m : Measurable mkL :=
    (hLX_m.sub hLB_m.aestronglyMeasurable).stronglyMeasurable_mk.measurable
  have hmk_ae : mkL =ᵐ[P] fun ω ↦ L_X ω - L_B ω :=
    (hLX_m.sub hLB_m.aestronglyMeasurable).ae_eq_mk.symm
  let g_diff : ℕ → Ω → ℝ := fun N ω ↦ (f_X N ω - f_B N ω) - mkL ω
  have hg_meas : ∀ N : ℕ, Measurable (g_diff N) := fun N ↦ ((hfX_m N).sub (hfB_m N)).sub hmk_m
  have hg_ae_eq : ∀ N : ℕ, g_diff N =ᵐ[P] diff N := by
    intro N; filter_upwards [hmk_ae] with ω hω; dsimp only [g_diff, diff]; rw [hω]
  have hdiff_4 : ∀ N : ℕ, Integrable (fun ω ↦ (g_diff N ω) ^ 4) P ∧
      ∫ ω, (g_diff N ω) ^ 4 ∂P ≤ (2 * C_rem) ^ 4 := fun N ↦ by
    have hpt : ∀ ω : Ω, (g_diff N ω) ^ 4 ≤ (2 : ℝ) ^ 3 * ((f_X N ω - f_B N ω) ^ 4 + (mkL ω) ^ 4) :=
      fun ω ↦ by
        have h1 : (g_diff N ω) ^ 2 ≤ 2 * ((f_X N ω - f_B N ω) ^ 2 + (mkL ω) ^ 2) := by
          dsimp only [g_diff]; nlinarith [sq_nonneg ((f_X N ω - f_B N ω) + mkL ω)]
        calc (g_diff N ω) ^ 4 = ((g_diff N ω) ^ 2) ^ 2 := by ring
          _ ≤ (2 * ((f_X N ω - f_B N ω) ^ 2 + (mkL ω) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ ≤ (2 : ℝ) ^ 3 * ((f_X N ω - f_B N ω) ^ 4 + (mkL ω) ^ 4) := by
              nlinarith [sq_nonneg ((f_X N ω - f_B N ω) ^ 2 - (mkL ω) ^ 2)]
    have hmk_i : Integrable (fun ω ↦ (mkL ω) ^ 4) P :=
      hlim_i.congr (hmk_ae.symm.mono fun ω (hω : L_X ω - L_B ω = mkL ω) ↦ by
        simp only [Pi.sub_apply, hω])
    have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ 3 * ((f_X N ω - f_B N ω) ^ 4 + (mkL ω) ^ 4)) P :=
      ((hf_sub_4 N).1.add hmk_i).const_mul ((2 : ℝ) ^ 3)
    have hi := hdom.mono' ((hg_meas N).pow_const 4).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
    refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
    have hmk_bd : ∫ ω, (mkL ω) ^ 4 ∂P ≤ C_rem ^ 4 := by
      rw [integral_congr_ae (hmk_ae.mono fun ω (hω : mkL ω = L_X ω - L_B ω) ↦
        show mkL ω ^ 4 = (L_X - L_B) ω ^ 4 by simp only [Pi.sub_apply, hω])]
      exact hlim_bd
    rw [integral_const_mul]
    change (2 : ℝ) ^ 3 * ∫ ω, ((f_X N ω - f_B N ω) ^ 4 + (mkL ω) ^ 4) ∂P ≤ _
    rw [integral_add (hf_sub_4 N).1 hmk_i]
    calc (2 : ℝ) ^ 3 * (∫ ω, (f_X N ω - f_B N ω) ^ 4 ∂P + ∫ ω, (mkL ω) ^ 4 ∂P)
        ≤ (2 : ℝ) ^ 3 * (C_rem ^ 4 + C_rem ^ 4) := by gcongr; exact (hf_sub_4 N).2
      _ = (2 * C_rem) ^ 4 := by ring
  have hg_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ g_diff N ω) atTop (𝓝 0) := by
    filter_upwards [hdiff_ae, hmk_ae] with ω hω hmk
    have heq : (fun N ↦ g_diff N ω) = fun N ↦ diff N ω := funext fun N ↦ by
      dsimp only [g_diff, diff]; rw [hmk]
    rwa [heq]
  have hdiff_L2 : Tendsto (fun N ↦ eLpNorm (diff N) 2 P) atTop (𝓝 0) :=
    (tendsto_eLpNorm_two_of_ae_tendsto_of_integral_pow_four_le hg_meas hg_ae (by positivity)
      hdiff_4).congr fun N ↦ eLpNorm_congr_ae (hg_ae_eq N)
  have hB_L2 : Tendsto (fun N ↦ eLpNorm (fun ω ↦ f_B N ω - L_B ω) 2 P) atTop (𝓝 0) := by
    have hsm : ∀ N : ℕ, (fun ω ↦ f_B N ω - L_B ω) =
        (σ ^ 2) • fun ω ↦ dyadicAnchoredStratMatrix d (B · ω) s t N i j - 𝔹 (s, t) ω i j :=
      fun N ↦ funext fun ω ↦ by dsimp only [f_B, L_B, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hsm, eLpNorm_const_smul]
    simpa only [ENNReal.smul_def, smul_eq_mul, mul_zero] using
      ENNReal.Tendsto.const_mul (h𝔹.tendsto_dyadic_L2 hs hst i j) (Or.inr eNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hdiff_L2.add hB_L2) (fun _ ↦ zero_le) fun N ↦ ?_
  have hsplit : (fun ω ↦ f_X N ω - L_X ω) = (fun ω ↦ diff N ω) + (fun ω ↦ f_B N ω - L_B ω) :=
    funext fun ω ↦ by dsimp only [diff, Pi.add_apply]; ring
  rw [hsplit]
  exact eLpNorm_add_le one_le_two

private lemma continuous_intervalIntegral_prod {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, φ u) := by
  have heq : (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, φ u) =
      fun st : ℝ × ℝ ↦ (∫ u in (0 : ℝ)..st.2, φ u) - (∫ u in (0 : ℝ)..st.1, φ u) :=
    funext fun st ↦ eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 st.1) (hφ.intervalIntegrable st.1 st.2))
  rw [heq]
  have hprim := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hφ.intervalIntegrable a b) 0
  exact (hprim.comp continuous_snd).sub (hprim.comp continuous_fst)

private lemma continuous_neg_integral_outerProd_sub {d : ℕ} {f g : ℝ → (Fin d → ℝ)}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun st : ℝ × ℝ ↦
      -(∫ u in st.1..st.2, matrixOuterProd (Fin d) (f u - f st.1) (g u))) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hm := (matrixOuterProdCLM d).continuous₂
  have heq : (fun st : ℝ × ℝ ↦
      (-(∫ u in st.1..st.2, matrixOuterProd (Fin d) (f u - f st.1) (g u))) i j) = fun st ↦
      -((∫ u in st.1..st.2, f u i * g u j) - f st.1 i * ∫ u in st.1..st.2, g u j) :=
    funext fun st ↦ by
      have hc : Continuous fun u ↦ matrixOuterProd (Fin d) (f u - f st.1) (g u) :=
        hm.comp ((hf.sub (continuous_const (y := f st.1))).prodMk hg)
      have hint_eq := intervalIntegral_matrix_apply (hc.intervalIntegrable (μ := volume) st.1 st.2)
        i j
      have hf_c : Continuous fun u ↦ f u i := (continuous_apply i).comp hf
      have hg_cj : Continuous fun u ↦ g u j := (continuous_apply j).comp hg
      simp only [Matrix.neg_apply, hint_eq, matrixOuterProd_apply, Pi.sub_apply]
      congr 1
      have hsp : (fun u ↦ (f u i - f st.1 i) * g u j) =
          fun u ↦ f u i * g u j - f st.1 i * g u j := funext fun _ ↦ sub_mul _ _ _
      have hsub := intervalIntegral.integral_sub
        ((hf_c.mul hg_cj).intervalIntegrable (μ := volume) st.1 st.2)
        (((continuous_const (y := f st.1 i)).mul hg_cj).intervalIntegrable (μ := volume)
          st.1 st.2)
      simp only [Pi.mul_apply] at hsub
      rw [hsp, hsub, intervalIntegral.integral_const_mul]
  rw [heq]
  exact ((continuous_intervalIntegral_prod (((continuous_apply i).comp hf).mul
    ((continuous_apply j).comp hg))).sub
    (((continuous_apply i).comp (hf.comp continuous_fst)).mul
      (continuous_intervalIntegral_prod ((continuous_apply j).comp hg)))).neg

private lemma continuous_fouStepTwo {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} (h𝔹 : Continuous 𝔹) :
    Continuous (fouStepTwo Γ S x₀ b 𝔹) := by
  let x : ℝ → (Fin d → ℝ) := fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()
  let D : ℝ → (Fin d → ℝ) := fun r ↦ x r - S.mulVec (b r)
  let g : ℝ → (Fin d → ℝ) := fun r ↦ Γ.mulVec (x r)
  have hx_c : Continuous x := continuous_fouProcess Γ S x₀ hb
  have hD_c : Continuous D :=
    hx_c.sub ((Matrix.mulVecLin S).toContinuousLinearMap.continuous.comp hb)
  have hg_c : Continuous g := (Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp hx_c
  have hm := (matrixOuterProdCLM d).continuous₂
  have hBD_c : Continuous (fouCrossBD Γ S x₀ b) := by
    simpa only [fouCrossBD_def] using continuous_neg_integral_outerProd_sub hb hg_c
  have hDB_c : Continuous (fouCrossDB Γ S x₀ b) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heq : (fun st : ℝ × ℝ ↦ fouCrossDB Γ S x₀ b st i j) = fun st ↦
        (D st.2 i - D st.1 i) * (b st.2 j - b st.1 j) +
          ((∫ u in st.1..st.2, g u i * b u j) - (∫ u in st.1..st.2, g u i) * b st.1 j) :=
      funext fun st ↦ by
        have hc : Continuous fun u ↦ matrixOuterProd (Fin d) (g u) (b u - b st.1) :=
          hm.comp (hg_c.prodMk (hb.sub (continuous_const (y := b st.1))))
        have hint_eq := intervalIntegral_matrix_apply
          (hc.intervalIntegrable (μ := volume) st.1 st.2) i j
        have hg_ci : Continuous fun u ↦ g u i := (continuous_apply i).comp hg_c
        have hb_cj : Continuous fun u ↦ b u j := (continuous_apply j).comp hb
        simp only [fouCrossDB_apply, Matrix.add_apply]
        change matrixOuterProd (Fin d) (D st.2 - D st.1) (b st.2 - b st.1) i j +
          (∫ u in st.1..st.2, matrixOuterProd (Fin d) (g u) (b u - b st.1)) i j = _
        rw [hint_eq]
        simp only [matrixOuterProd_apply, Pi.sub_apply]
        congr 1
        have hsp : (fun u ↦ g u i * (b u j - b st.1 j)) =
            fun u ↦ g u i * b u j - g u i * b st.1 j := funext fun _ ↦ mul_sub _ _ _
        have hsub := intervalIntegral.integral_sub
          ((hg_ci.mul hb_cj).intervalIntegrable (μ := volume) st.1 st.2)
          ((hg_ci.mul (continuous_const (y := b st.1 j))).intervalIntegrable (μ := volume)
            st.1 st.2)
        simp only [Pi.mul_apply] at hsub
        rw [hsp, hsub, intervalIntegral.integral_mul_const]
    rw [heq]
    exact ((((continuous_apply i).comp (hD_c.comp continuous_snd)).sub
        ((continuous_apply i).comp (hD_c.comp continuous_fst))).mul
      (((continuous_apply j).comp (hb.comp continuous_snd)).sub
        ((continuous_apply j).comp (hb.comp continuous_fst)))).add
      ((continuous_intervalIntegral_prod (((continuous_apply i).comp hg_c).mul
        ((continuous_apply j).comp hb))).sub
        ((continuous_intervalIntegral_prod ((continuous_apply i).comp hg_c)).mul
          ((continuous_apply j).comp (hb.comp continuous_fst))))
  have hDD_c : Continuous (fouCrossDD Γ S x₀ b) := by
    simpa only [fouCrossDD_def] using continuous_neg_integral_outerProd_sub hD_c hg_c
  rw [fouStepTwo_def]
  exact (((continuous_const.mul h𝔹).mul continuous_const).add (continuous_const.mul hBD_c)).add
    (hDB_c.mul continuous_const) |>.add hDD_c

/-- **Almost-sure identification of `fouStepTwo` with the canonical Gaussian lift**
(`arXiv:1803.11039v3`, Section 3.1.3): for `P`-almost every `ω` and all `0 ≤ s ≤ t`,
`fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) = 𝕏bar (s, t) ω`. -/
theorem ae_fouStepTwo_fouStationaryCont_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {𝕏bar : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (h𝕏bar : IsGaussianRoughPathLift d H
      (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ) 𝕏bar P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω) (s, t) =
        𝕏bar (s, t) ω := by
  let Γ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
  let Xbar := fouStationaryCont hB Γ hΓ σ
  have hpt : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P,
      fouStepTwo Γ S (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) = 𝕏bar (s, t) ω := fun {s t} hs hst ↦ by
    have hij : ∀ i j : Fin d, ∀ᵐ ω ∂P,
        fouStepTwo Γ S (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) i j = 𝕏bar (s, t) ω i j := fun i j ↦ by
      let f₁ : Ω → ℝ := fun ω ↦ fouStepTwo Γ S (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) i j
      let f₂ : Ω → ℝ := fun ω ↦ 𝕏bar (s, t) ω i j
      let g : ℕ → Ω → ℝ := fun N ω ↦ dyadicAnchoredStratMatrix d (Xbar · ω) s t N i j
      have hdiff_zero : eLpNorm (fun ω ↦ f₁ ω - f₂ ω) 2 P = 0 := by
        have htend : Tendsto (fun N ↦ eLpNorm (fun ω ↦ g N ω - f₁ ω) 2 P +
              eLpNorm (fun ω ↦ g N ω - f₂ ω) 2 P) atTop (𝓝 0) := by
          simpa only [f₁, f₂, g, zero_add] using
            (tendsto_dyadicAnchoredStratMatrix_fouStationaryCont_L2 hH3 hH1 hB h𝔹 hlam hΓ σ hs hst
              i j).add (h𝕏bar.tendsto_dyadic_L2 hs hst i j)
        refine le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)) zero_le
        rw [show (fun ω ↦ f₁ ω - f₂ ω) = (fun ω ↦ f₁ ω - g N ω) + (fun ω ↦ g N ω - f₂ ω) by
          ext ω; simp]
        exact (eLpNorm_add_le (μ := P) (p := 2) one_le_two).trans_eq
          (by rw [show (fun ω ↦ f₁ ω - g N ω) = f₁ - g N from rfl, eLpNorm_sub_comm f₁ (g N)]; rfl)
      filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hdiff_zero] with ω hω
      exact sub_eq_zero.mp hω
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hij i j] with ω hω
    exact Matrix.ext fun i j ↦ hω i j
  have hdyad : ∀ᵐ ω ∂P, ∀ (n k₁ k₂ : ℕ), k₁ ≤ k₂ →
      fouStepTwo Γ S (Xbar 0 ω) (B · ω) (𝔹 · ω)
        ((k₁ : ℝ) / (2 : ℝ) ^ n, (k₂ : ℝ) / (2 : ℝ) ^ n) =
        𝕏bar ((k₁ : ℝ) / (2 : ℝ) ^ n, (k₂ : ℝ) / (2 : ℝ) ^ n) ω := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦ ?_
    by_cases hk : k₁ ≤ k₂
    · have hs0 : (0 : ℝ) ≤ (k₁ : ℝ) / (2 : ℝ) ^ n := by positivity
      have hst0 : (k₁ : ℝ) / (2 : ℝ) ^ n ≤ (k₂ : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
      filter_upwards [hpt hs0 hst0] with ω hω _
      exact hω
    · exact .of_forall fun _ h ↦ absurd h hk
  filter_upwards [hdyad] with ω hω s t hs hst
  let s_n : ℕ → ℝ := fun n ↦ (⌊s * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n
  let t_n : ℕ → ℝ := fun n ↦ ((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  have ht_tend : Tendsto t_n atTop (𝓝 t) := by
    have h1 : t_n = fun n ↦ (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n :=
      funext fun n ↦ by dsimp only [t_n]; push_cast; ring
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).congr fun n ↦ by rw [_root_.one_div_pow]
    rw [h1]; simpa only [add_zero] using (tendsto_floor_div_two_pow (hs.trans hst)).add h2
  have hp : Tendsto (fun n ↦ (s_n n, t_n n)) atTop (𝓝 (s, t)) :=
    (tendsto_floor_div_two_pow hs).prodMk_nhds ht_tend
  have hc1 : Continuous (fouStepTwo Γ S (Xbar 0 ω) (B · ω) (𝔹 · ω)) :=
    continuous_fouStepTwo Γ S (Xbar 0 ω) (hB.continuous_paths ω) (h𝔹.continuous_eval ω)
  have hc2 : Continuous (𝕏bar · ω) := h𝕏bar.continuous_eval ω
  exact tendsto_nhds_unique ((hc1.tendsto (s, t)).comp hp)
    (((hc2.tendsto (s, t)).comp hp).congr fun n ↦
      (hω n ⌊s * (2 : ℝ) ^ n⌋₊ (⌊t * (2 : ℝ) ^ n⌋₊ + 1)
        (Nat.le_succ_of_le (Nat.floor_mono
          (mul_le_mul_of_nonneg_right hst (by positivity))))).symm)

/-- **Almost-sure rough integral identity for stationary diagonal fOU** (`arXiv:1803.11039v3`,
Section 3.1.3): for `P`-almost every `ω` and all `0 ≤ s ≤ t`,
`fouRoughIntegralX (Xbar · ω) (fouStepTwo ...) s t =
  Xbar_s(ω) ⊗ (Xbar_t(ω) - Xbar_s(ω)) + 𝕏bar_{s,t}(ω)`. -/
theorem ae_fouRoughIntegralX_fouStepTwo_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {𝕏bar : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (h𝕏bar : IsGaussianRoughPathLift d H
      (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ) 𝕏bar P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      fouRoughIntegralX (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω)) s t =
        matrixOuterProd (Fin d)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ s ω)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ t ω -
            fouStationaryCont hB (Matrix.diagonal lam) hΓ σ s ω) +
          𝕏bar (s, t) ω := by
  filter_upwards [ae_fouStepTwo_fouStationaryCont_eq hH3 hH1 hB h𝔹 hlam hΓ σ h𝕏bar] with ω hω s t hs
    hst
  rw [fouRoughIntegralX_apply, hω s t hs hst]

end RoughPathBridge

end Papers.arxiv_1803_11039

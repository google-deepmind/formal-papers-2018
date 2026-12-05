module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09991.BVPoincare
public import Papers.arxiv_1804_09991.HeatStructureTensorConvergence
public import Papers.arxiv_1804_09991.JointModelConvergence
public import Papers.arxiv_1804_09991.XRayOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Coupled Joint Sinogram Inpainting and Tomography Model (Theorem 3.1)

This module formalizes the genuine coupled joint energy functional (`Section 3`,
eq. (3.1)) and proves **Theorem 3.1** (`master.tex:241–251, 619–629`)
of `arXiv:1804.09991v2` (`Tovey et al., 2018`) with the structure-tensor direction field
`A_{ℛ u} = heatDirectionTensor c₁ c₂ ρ σ (xraySinogramL1CLM P.Ω P.hΩ_bdd u)` coupled directly to
the X-ray transform of `u` and with zero external operator or coercivity assumptions:

1. `Papers.arxiv_1804_09991.coupledJointEnergy`: the genuine coupled functional `E(u, v)` on
   `L²(Ω) × L²(ℝ²)`.
2. `Papers.arxiv_1804_09991.hilbert_weak_tendsto_bounded`: norm boundedness of weakly convergent
   sequences in a real Hilbert space via Banach–Steinhaus.
3. `Papers.arxiv_1804_09991.norm_xray_one_pos`: strict positivity `0 < ‖(ℛ 1_Ω)|_{Ω'}‖_{L²(Ω')}`
   whenever at least one ray in `Ω'` intersects `Ω`.
4. `Papers.arxiv_1804_09991.coupledJointEnergy_sublevel_isWeaklySeqCompact`: Theorem 3.1, Part I
   (sublevel coercivity in `L²(Ω) × L²(ℝ²)` via 2D `BV(ℝ²) ↪ L²(ℝ²)` and convex `BV(Ω) ↪ L²(Ω)`
   Poincaré inequalities, plus weak sequential precompactness).
5. `Papers.arxiv_1804_09991.coupledJointEnergy_le_liminf_of_weak`: Theorem 3.1, Part II (weak
   lower semicontinuity of `coupledJointEnergy` on `L²(Ω) × L²(ℝ²)`).
6. `Papers.arxiv_1804_09991.theorem_3_1_coupledJointEnergy`: combined Theorem 3.1.
7. `Papers.arxiv_1804_09991.coupledJointEnergy_theorem31_nonvacuous`: intended-domain non-vacuity
   witness on the Section 5.1 weights (`paperWeight₁`, `paperWeight₂`) and parameters.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_1804_09991

open Bornology Filter MeasureTheory Metric Set TestFunction TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Coupled Joint Energy Functional -/

section CoupledEnergy

/-- **Genuine coupled joint energy functional `E(u, v)`** (`Section 3`, eq. (3.1) of
`arXiv:1804.09991v2`): evaluates `jointEnergy` at the Gaussian heat-kernel direction tensor
`A_{ℛ u} = heatDirectionTensor c₁ c₂ ρ σ (xraySinogramL1CLM P.Ω P.hΩ_bdd u)`. -/
noncomputable def coupledJointEnergy (P : JointModelParams)
    (c₁ c₂ : ℝ → ℝ → ℝ) (ρ σ : ℝ)
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) : ℝ≥0∞ :=
  jointEnergy P
    (heatDirectionTensor c₁ c₂ ρ σ (xraySinogramL1CLM P.Ω P.hΩ_bdd u))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Definitional unfolding of `coupledJointEnergy`. -/
theorem coupledJointEnergy_def (P : JointModelParams)
    (c₁ c₂ : ℝ → ℝ → ℝ) (ρ σ : ℝ)
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    coupledJointEnergy P c₁ c₂ ρ σ u v =
      jointEnergy P
        (heatDirectionTensor c₁ c₂ ρ σ (xraySinogramL1CLM P.Ω P.hΩ_bdd u))
        (u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (v : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  rw [coupledJointEnergy]

end CoupledEnergy

/-! ### 2. Functional-Analytic and Geometric Helpers -/

section Helpers

/-- Any weakly convergent sequence in a real Hilbert space is norm-bounded
(uniform boundedness principle / Banach–Steinhaus). -/
theorem hilbert_weak_tendsto_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℕ → H} {x₀ : H}
    (hweak : ∀ w : H, Tendsto (fun n ↦ inner ℝ w (x n)) atTop (𝓝 (inner ℝ w x₀))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ‖x n‖ ≤ R := by
  let f : ℕ → H →L[ℝ] ℝ := fun n ↦ (InnerProductSpace.toDual ℝ H (x n) : H →L[ℝ] ℝ)
  have hpt : ∀ w : H, ∃ C : ℝ, ∀ n, ‖f n w‖ ≤ C := by
    intro w
    have ht : Tendsto (fun n ↦ f n w) atTop (𝓝 (inner ℝ w x₀)) := by
      simpa only [f, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hweak w
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto (fun n ↦ f n w) ht)
    exact ⟨C, fun n ↦ hC (f n w) ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right C 0, fun n ↦ ?_⟩
  have hfn : ‖f n‖ = ‖x n‖ := LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ H) (x n)
  exact (hfn ▸ hC n).trans (le_max_left C 0)

private lemma norm_sq_ray_aux (ϑ s t : ℝ) :
    ‖s • unitDirPerp ϑ + t • unitDir ϑ‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_unitDirPerp_unitDir,
    norm_smul, norm_smul, norm_unitDirPerp, norm_unitDir]
  simp only [mul_zero, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma integrable_ray_indicator_of_bdd_open
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (ϑ s : ℝ) :
    Integrable
      (fun t : ℝ ↦ U.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
        (s • unitDirPerp ϑ + t • unitDir ϑ)) volume := by
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : U ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hcont_ray : Continuous fun t : ℝ ↦ s • unitDirPerp ϑ + t • unitDir ϑ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmeas : Measurable fun t : ℝ ↦
      U.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • unitDirPerp ϑ + t • unitDir ϑ) :=
    (measurable_const.indicator hU_open.measurableSet).comp hcont_ray.measurable
  refine ((integrableOn_const (s := Icc (-R) R) (hs := measure_Icc_lt_top.ne)
    (C := (1 : ℝ))).integrable_indicator measurableSet_Icc).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (-R) R
  · simp only [Set.indicator_of_mem ht]
    by_cases hmem : s • unitDirPerp ϑ + t • unitDir ϑ ∈ U
    · simp [hmem]
    · simp [hmem]
  · simp only [Set.indicator_of_notMem ht]
    have hgt : R < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnot : s • unitDirPerp ϑ + t • unitDir ϑ ∉ U := by
      intro hmem
      have hcb := hsub hmem
      rw [mem_closedBall_zero_iff] at hcb
      have hsq : ‖s • unitDirPerp ϑ + t • unitDir ϑ‖ ^ 2 ≤ R ^ 2 := by
        nlinarith [norm_nonneg (s • unitDirPerp ϑ + t • unitDir ϑ)]
      rw [norm_sq_ray_aux] at hsq
      nlinarith [sq_abs t, sq_nonneg s]
    simp [hnot]

private lemma unitDirPerp_eq (ϑ : ℝ) :
    unitDirPerp ϑ = !₂[-Real.sin ϑ, Real.cos ϑ] :=
  rfl

private lemma xraySinogram_eq_of_mem (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ sinoStrip) :
    xraySinogram u y = xrayTransform2D u (y 0) (y 1) := by
  classical
  change (if y ∈ sinoStrip then xrayTransform2D u (y 0) (y 1) else 0) =
    xrayTransform2D u (y 0) (y 1)
  exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

private lemma jointEnergy_eq (P : JointModelParams)
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    jointEnergy P A u v = by
      classical
      exact ENNReal.ofReal (1 / 2) *
          ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
            ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u) (y 0) (y 1) -
              v y‖ₑ ^ 2 ∂volume +
        ENNReal.ofReal (P.α₂ / 2) *
          ∫⁻ y in P.Ω',
            ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u) (y 0) (y 1) -
              P.b y‖ₑ ^ 2 ∂volume +
        ENNReal.ofReal (P.α₃ / 2) *
          ∫⁻ y in P.Ω', ‖v y - P.b y‖ₑ ^ 2 ∂volume +
        ENNReal.ofReal P.β₁ * TauCeti.totalVariationOn volume P.Ω u +
        ENNReal.ofReal P.β₂ * dtvOn volume ⊤ A v +
        if ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u x then 0 else ⊤ :=
  rfl

/-- Strict positivity `0 < ‖(ℛ 1_Ω)|_{Ω'}‖_{L²(Ω')}` whenever there exists at least one ray in
the visible sinogram domain `Ω'` passing through a point `x₀ ∈ Ω`. -/
theorem norm_xray_one_pos (P : JointModelParams)
    (hΩ'_hit : ∃ y ∈ (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ x₀ ∈ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))), y 1 = inner ℝ x₀ (unitDirPerp (y 0)))
    (oneΩ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
    (honeΩ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω,
      (oneΩ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1) :
    0 < ‖(restrictL2CLM P.Ω').comp (xraySinogramL2CLM P.Ω P.hΩ_bdd) oneΩ‖ := by
  obtain ⟨y, hyΩ', x₀, hx₀Ω, hy_eq⟩ := hΩ'_hit
  obtain ⟨r, hr, hball_x₀⟩ := Metric.isOpen_iff.1 P.Ω.isOpen x₀ hx₀Ω
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ |z 1 - (x₀ 0 * (-Real.sin (z 0)) + x₀ 1 * Real.cos (z 0))|
  have hf_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      f z = |z 1 - inner ℝ x₀ (unitDirPerp (z 0))| := fun z ↦ by
    dsimp only [f]
    congr 2
    rw [unitDirPerp_eq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    ring
  have hf_cont : Continuous f := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (h1.sub ((continuous_const.mul (Real.continuous_sin.comp h0).neg).add
      (continuous_const.mul (Real.continuous_cos.comp h0)))).abs
  have hopen_U : IsOpen ({z : EuclideanSpace ℝ (Fin 2) | f z < r} ∩ (P.Ω' : Set _)) :=
    (isOpen_lt hf_cont continuous_const).inter P.Ω'.isOpen
  have hyU : y ∈ {z : EuclideanSpace ℝ (Fin 2) | f z < r} ∩ (P.Ω' : Set _) := by
    refine ⟨?_, hyΩ'⟩
    rw [Set.mem_ofPred_eq, hf_eq, hy_eq, sub_self, abs_zero]
    exact hr
  obtain ⟨δ, hδ, hball_y⟩ := Metric.isOpen_iff.1 hopen_U y hyU
  have hind_ae : (P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (oneΩ : _ → ℝ) =ᵐ[volume]
      (P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator 1 := by
    filter_upwards [(ae_restrict_iff' P.Ω.isOpen.measurableSet).1 honeΩ] with x hx
    by_cases hxΩ : x ∈ (P.Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · simp only [Set.indicator_of_mem hxΩ, Pi.one_apply]; exact hx hxΩ
    · simp [hxΩ]
  let T := (restrictL2CLM P.Ω').comp (xraySinogramL2CLM P.Ω P.hΩ_bdd)
  have hT_ae : (T oneΩ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict P.Ω']
      xraySinogram ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator 1) := by
    have h1 := restrictL2CLM_ae_eq P.Ω' (xraySinogramL2CLM P.Ω P.hΩ_bdd oneΩ)
    have h2 := ae_restrict_of_ae (s := (P.Ω' : Set _)) (xraySinogramL2CLM_ae_eq P.Ω P.hΩ_bdd oneΩ)
    have h3 := ae_restrict_of_ae (s := (P.Ω' : Set _)) (xraySinogram_congr_ae hind_ae)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact hz1.trans (hz2.trans hz3)
  have hpos_on : ∀ z ∈ Metric.ball y δ,
      0 < xraySinogram ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator 1) z := by
    intro z hz
    have hz_mem := hball_y hz
    have hz_strip : z ∈ sinoStrip := P.hΩ'_sub hz_mem.2
    have hz_f : f z < r := hz_mem.1
    have hz_lt : |z 1 - inner ℝ x₀ (unitDirPerp (z 0))| < r := by
      rwa [hf_eq] at hz_f
    rw [xraySinogram_eq_of_mem _ hz_strip]
    have hball_pos := xrayTransform2D_indicator_ball_pos x₀ hr (z 0) (z 1) hz_lt
    have hmono : xrayTransform2D ((Metric.ball x₀ r).indicator 1) (z 0) (z 1) ≤
        xrayTransform2D ((P.Ω : Set _).indicator 1) (z 0) (z 1) := by
      rw [xrayTransform2D_apply, xrayTransform2D_apply]
      refine integral_mono
        (integrable_ray_indicator_of_bdd_open Metric.isOpen_ball Metric.isBounded_ball (z 0) (z 1))
        (integrable_ray_indicator_of_bdd_open P.Ω.isOpen P.hΩ_bdd (z 0) (z 1)) fun t ↦ ?_
      exact Set.indicator_le_indicator_of_subset hball_x₀ (fun _ ↦ zero_le_one) _
    exact hball_pos.trans_le hmono
  refine norm_pos_iff.2 fun hT0 ↦ ?_
  have hzero_ae : xraySinogram ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator 1)
      =ᵐ[volume.restrict P.Ω'] 0 :=
    hT_ae.symm.trans (by rw [hT0]; exact Lp.coeFn_zero _ _ _)
  have hzero_ball : ∀ᵐ z ∂(volume.restrict (Metric.ball y δ)),
      xraySinogram ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator 1) z = 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun z hz ↦ (hball_y hz).2) hzero_ae
  have hpos_ball : ∀ᵐ z ∂(volume.restrict (Metric.ball y δ)),
      0 < xraySinogram ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator 1) z :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
      (Filter.Eventually.of_forall hpos_on)
  have hfalse_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball y δ)), False := by
    filter_upwards [hzero_ball, hpos_ball] with z hz0 hzpos
    linarith
  have hvol0 : (volume.restrict (Metric.ball y δ)) Set.univ = 0 := by
    simpa [ae_iff] using hfalse_ae
  rw [Measure.restrict_apply_univ] at hvol0
  exact (measure_ball_pos volume y hδ).ne' hvol0

private noncomputable def oneOnOpen (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) :=
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top⟩
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

private lemma oneOnOpen_ae_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
      (oneOnOpen Ω hΩ_bdd : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top⟩
  exact (memLp_const (1 : ℝ)).coeFn_toLp

private lemma jointEnergy_xray_data_le (P : JointModelParams)
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ENNReal.ofReal (P.α₂ / 2) *
      ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u) (y 0) (y 1) -
          P.b y‖ₑ ^ 2 ∂volume ≤ jointEnergy P A u v := by
  rw [jointEnergy_eq]
  exact le_add_of_le_left (le_add_of_le_left (le_add_of_le_left (le_add_of_le_left le_add_self)))

private lemma xray_data_lintegral_eq_lp2 (P : JointModelParams)
    (hb : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω'))
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)) :
    ∫⁻ y in P.Ω',
      ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u : _ → ℝ))
          (y 0) (y 1) - P.b y‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal
        (‖(restrictL2CLM P.Ω').comp (xraySinogramL2CLM P.Ω P.hΩ_bdd) u - hb.toLp P.b‖ ^ 2) := by
  rw [ofReal_lp2_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
      ((restrictL2CLM P.Ω').comp (xraySinogramL2CLM P.Ω P.hΩ_bdd) u) (hb.toLp P.b),
    restrictL2CLM_ae_eq P.Ω' (xraySinogramL2CLM P.Ω P.hΩ_bdd u),
    ae_restrict_of_ae (xraySinogramL2CLM_ae_eq P.Ω P.hΩ_bdd u),
    hb.coeFn_toLp, ae_restrict_mem P.Ω'.isOpen.measurableSet] with y hsub hres hsino hb_eq hyΩ'
  have hxs := xraySinogram_eq_of_mem ((P.Ω : Set _).indicator (u : _ → ℝ)) (P.hΩ'_sub hyΩ')
  rw [hsub]
  simp only [Pi.sub_apply, ContinuousLinearMap.comp_apply, hres, hsino, hxs, hb_eq]

private lemma weighted_consistency_lintegral_eq_lp2 (P : JointModelParams)
    {Cα₁ : ℝ} (hCα₁ : ∀ y, P.α₁ y ≤ Cα₁)
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u : _ → ℝ))
            (y 0) (y 1) - (v : _ → ℝ) y‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal
        (‖weightedSinoCLM P.α₁ P.hα₁_nonneg P.hα₁_meas hCα₁
            (xraySinogramL2CLM P.Ω P.hΩ_bdd u - v)‖ ^ 2) := by
  rw [ofReal_lp2_norm_sq, ← lintegral_indicator measurableSet_sinoStrip]
  refine lintegral_congr_ae ?_
  filter_upwards [weightedSinoCLM_ae_eq P.α₁ P.hα₁_nonneg P.hα₁_meas hCα₁
      (xraySinogramL2CLM P.Ω P.hΩ_bdd u - v),
    Lp.coeFn_sub (xraySinogramL2CLM P.Ω P.hΩ_bdd u) v,
    xraySinogramL2CLM_ae_eq P.Ω P.hΩ_bdd u] with y hw hsub hsino
  by_cases hyS : y ∈ sinoStrip
  · have hxs := xraySinogram_eq_of_mem ((P.Ω : Set _).indicator (u : _ → ℝ)) hyS
    rw [Set.indicator_of_mem hyS, hw, Set.indicator_of_mem hyS, hsub, Pi.sub_apply, hsino, hxs,
      eNorm_mul, mul_pow, ← ofReal_norm (Real.sqrt (P.α₁ y)),
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (P.hα₁_nonneg y)]
  · rw [Set.indicator_of_notMem hyS, hw, Set.indicator_of_notMem hyS]
    simp

private lemma res_data_lintegral_eq_lp2 (P : JointModelParams)
    (hb : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω'))
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∫⁻ y in P.Ω', ‖(v : EuclideanSpace ℝ (Fin 2) → ℝ) y - P.b y‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (‖restrictL2CLM P.Ω' v - hb.toLp P.b‖ ^ 2) := by
  rw [ofReal_lp2_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (restrictL2CLM P.Ω' v) (hb.toLp P.b),
    restrictL2CLM_ae_eq P.Ω' v, hb.coeFn_toLp] with y hsub hres hb_eq
  rw [hsub]
  simp only [Pi.sub_apply, hres, hb_eq]

end Helpers

/-! ### 3. Theorem 3.1: Sublevel Coercivity, Weak Compactness & Weak Lower Semicontinuity -/

section Theorem31

/-- **Theorem 3.1, Part I (`master.tex:241–251, 619–637`)**:
sublevel coercivity and weak sequential compactness for the genuine coupled joint energy
`coupledJointEnergy` on `L²(Ω) × L²(ℝ²)`. -/
theorem coupledJointEnergy_sublevel_isWeaklySeqCompact (P : JointModelParams)
    (hΩ_ne : (P.Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_conv : Convex ℝ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ'_hit : ∃ y ∈ (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ x₀ ∈ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))), y 1 = inner ℝ x₀ (unitDirPerp (y 0)))
    (hb : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω'))
    {c₁ c₂ : ℝ → ℝ → ℝ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ S : ℝ, c₁ 0 S = c₂ 0 S)
    (hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0)
    (hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hc₁_pos : ∀ Δ S : ℝ, 0 ≤ S → c_min ≤ c₁ Δ S)
    (hc₂_pos : ∀ Δ S : ℝ, 0 ≤ S → c_min ≤ c₂ Δ S)
    {u : ℕ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)}
    {v : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hsub : ∀ n, coupledJointEnergy P c₁ c₂ ρ σ (u n) (v n) ≤ ENNReal.ofReal C₀) :
    (∀ n, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω,
      0 ≤ (u n : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
    (∃ Ru Rv : ℝ, 0 ≤ Ru ∧ 0 ≤ Rv ∧ (∀ n, ‖u n‖ ≤ Ru) ∧ (∀ n, ‖v n‖ ≤ Rv)) ∧
    ∃ (u₀ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
      (v₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω),
        Tendsto (fun k ↦ inner ℝ w (u (φ k))) atTop (𝓝 (inner ℝ w u₀))) ∧
      (∀ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        Tendsto (fun k ↦ inner ℝ w (v (φ k))) atTop (𝓝 (inner ℝ w v₀))) := by
  let A : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ heatDirectionTensor c₁ c₂ ρ σ (xraySinogramL1CLM P.Ω P.hΩ_bdd (u n))
  have hnonneg : ∀ n,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω,
        0 ≤ (u n : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    intro n
    by_contra hneg
    have htop : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal C₀ :=
      (jointEnergy_nonneg_indicator_le P (A n) (u n : _ → ℝ) (v n : _ → ℝ) hneg).trans (hsub n)
    exact not_lt_of_ge htop ENNReal.ofReal_lt_top
  have htv_u : ∀ n,
      TauCeti.totalVariationOn volume P.Ω (u n : _ → ℝ) ≤ ENNReal.ofReal (C₀ / P.β₁) := by
    intro n
    have hterm : ENNReal.ofReal P.β₁ * TauCeti.totalVariationOn volume P.Ω (u n : _ → ℝ) ≤
        ENNReal.ofReal C₀ :=
      (jointEnergy_tv_le P (A n) (u n : _ → ℝ) (v n : _ → ℝ)).trans (hsub n)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 P.hβ₁.le)]
    have hinv := mul_le_mul_left hterm (ENNReal.ofReal P.β₁⁻¹)
    rw [mul_right_comm, mul_comm (ENNReal.ofReal P.β₁),
      ← ENNReal.ofReal_mul (inv_nonneg.2 P.hβ₁.le),
      inv_mul_cancel₀ P.hβ₁.ne', ENNReal.ofReal_one, one_mul] at hinv
    rwa [mul_comm (ENNReal.ofReal C₀)] at hinv
  have htv_v : ∀ n, TauCeti.totalVariationOn volume ⊤ (v n : _ → ℝ) ≤
      ENNReal.ofReal (C₀ / (P.β₂ * c_min)) := by
    intro n
    have hterm : ENNReal.ofReal P.β₂ * dtvOn volume ⊤ (A n) (v n : _ → ℝ) ≤ ENNReal.ofReal C₀ :=
      (jointEnergy_dtv_le P (A n) (u n : _ → ℝ) (v n : _ → ℝ)).trans (hsub n)
    have hdtv_le : dtvOn volume ⊤ (A n) (v n : _ → ℝ) ≤ ENNReal.ofReal (C₀ / P.β₂) := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 P.hβ₂.le)]
      have hinv := mul_le_mul_left hterm (ENNReal.ofReal P.β₂⁻¹)
      rw [mul_right_comm, mul_comm (ENNReal.ofReal P.β₂),
        ← ENNReal.ofReal_mul (inv_nonneg.2 P.hβ₂.le),
        inv_mul_cancel₀ P.hβ₂.ne', ENNReal.ofReal_one, one_mul] at hinv
      rwa [mul_comm (ENNReal.ofReal C₀)] at hinv
    have hdtv_coerc : ENNReal.ofReal c_min * TauCeti.totalVariationOn volume ⊤ (v n : _ → ℝ) ≤
        dtvOn volume ⊤ (A n) (v n : _ → ℝ) :=
      mul_totalVariationOn_le_dtvOn
        (fun x ↦ heatDirectionTensor_isSymm c₁ c₂ ρ σ _ x)
        (fun i j ↦ contDiff_one_heatDirectionTensor_space hρ hσ _ hc₁ hc₂ hmatch hodd₁ hodd₂ i j)
        hc_min
        (fun x g ↦ by
          rw [heatDirectionTensor_def]
          exact mul_norm_le_dtvIntegrand_directionTensor hc_min.le
            (hc₁_pos _ _ (symmTrace_heatStructureTensor_nonneg ρ hσ _ x))
            (hc₂_pos _ _ (symmTrace_heatStructureTensor_nonneg ρ hσ _ x)) g)
        ((Lp.memLp (v n)).locallyIntegrable (by norm_num))
    have hinv := mul_le_mul_left (hdtv_coerc.trans hdtv_le) (ENNReal.ofReal c_min⁻¹)
    rw [mul_right_comm, mul_comm (ENNReal.ofReal c_min),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hc_min.le),
      inv_mul_cancel₀ hc_min.ne', ENNReal.ofReal_one, one_mul] at hinv
    have hdiv_eq : ENNReal.ofReal (C₀ / P.β₂) * ENNReal.ofReal c_min⁻¹ =
        ENNReal.ofReal (C₀ / (P.β₂ * c_min)) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hC₀ P.hβ₂.le)]
      congr 1; ring
    rwa [hdiv_eq] at hinv
  let Csob : ℝ :=
    (eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 : ℝ)
  have hCsob_nn : 0 ≤ Csob := NNReal.coe_nonneg _
  let Rv : ℝ := Csob * (C₀ / (P.β₂ * c_min))
  have hRv_nn : 0 ≤ Rv := mul_nonneg hCsob_nn (div_nonneg hC₀ (mul_nonneg P.hβ₂.le hc_min.le))
  have hv_bdd : ∀ n, ‖v n‖ ≤ Rv := fun n ↦ by
    have hemb : eLpNorm (v n : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume ≤ ENNReal.ofReal Rv := by
      calc eLpNorm (v n : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume
          ≤ eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 *
              TauCeti.totalVariationOn volume ⊤ (v n : _ → ℝ) :=
            eLpNorm_two_le_totalVariationOn_of_memLp (Lp.memLp (v n))
        _ ≤ ENNReal.ofReal Csob * ENNReal.ofReal (C₀ / (P.β₂ * c_min)) := by
            rw [ENNReal.ofReal_coe_nnreal]; exact mul_le_mul_right (htv_v n) _
        _ = ENNReal.ofReal Rv := (ENNReal.ofReal_mul hCsob_nn).symm
    rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal hRv_nn hemb
  -- Uniform L²(Ω) bound on u n via convex BV Poincaré + visible X-ray data fidelity
  obtain ⟨C_P, hC_P_nn, hPoinc⟩ := exists_bv_poincare_l2_of_convex P.Ω hΩ_ne hΩ_conv P.hΩ_bdd
  let oneΩ := oneOnOpen P.Ω P.hΩ_bdd
  let T_xray := (restrictL2CLM P.Ω').comp (xraySinogramL2CLM P.Ω P.hΩ_bdd)
  let b_Ω' : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω') := hb.toLp P.b
  have hTone_pos : 0 < ‖T_xray oneΩ‖ :=
    norm_xray_one_pos P hΩ'_hit oneΩ (oneOnOpen_ae_eq P.Ω P.hΩ_bdd)
  have hdata : ∀ n, ‖T_xray (u n)‖ ≤ Real.sqrt (2 * C₀ / P.α₂) + ‖b_Ω'‖ := fun n ↦ by
    have hterm := (jointEnergy_xray_data_le P (A n) (u n : _ → ℝ) (v n : _ → ℝ)).trans (hsub n)
    rw [xray_data_lintegral_eq_lp2 P hb (u n),
      ← ENNReal.ofReal_mul (div_nonneg P.hα₂.le zero_le_two)] at hterm
    have hreal : (P.α₂ / 2) * ‖T_xray (u n) - b_Ω'‖ ^ 2 ≤ C₀ :=
      (ENNReal.ofReal_le_ofReal_iff hC₀).1 hterm
    have hsq : ‖T_xray (u n) - b_Ω'‖ ^ 2 ≤ 2 * C₀ / P.α₂ := by
      have hα2 : 0 < P.α₂ := P.hα₂
      rw [le_div_iff₀ hα2]; linarith
    have hdiff : ‖T_xray (u n) - b_Ω'‖ ≤ Real.sqrt (2 * C₀ / P.α₂) := by
      rw [← Real.sqrt_sq (norm_nonneg (T_xray (u n) - b_Ω'))]
      exact Real.sqrt_le_sqrt hsq
    calc ‖T_xray (u n)‖ = ‖(T_xray (u n) - b_Ω') + b_Ω'‖ := by abel_nf
      _ ≤ ‖T_xray (u n) - b_Ω'‖ + ‖b_Ω'‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * C₀ / P.α₂) + ‖b_Ω'‖ := add_le_add hdiff le_rfl
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω) :=
    ⟨by
      simpa using
        (measure_mono subset_closure).trans_lt P.hΩ_bdd.isCompact_closure.measure_lt_top⟩
  let M_osc : ℝ := C_P * (C₀ / P.β₁)
  have hM_osc_nn : 0 ≤ M_osc := mul_nonneg hC_P_nn (div_nonneg hC₀ P.hβ₁.le)
  let M_mean : ℝ := (Real.sqrt (2 * C₀ / P.α₂) + ‖b_Ω'‖ + ‖T_xray‖ * M_osc) / ‖T_xray oneΩ‖
  have hM_mean_nn : 0 ≤ M_mean := by
    refine div_nonneg ?_ hTone_pos.le
    have : 0 ≤ Real.sqrt (2 * C₀ / P.α₂) := Real.sqrt_nonneg _
    have : 0 ≤ ‖b_Ω'‖ := norm_nonneg _
    have : 0 ≤ ‖T_xray‖ * M_osc := mul_nonneg (norm_nonneg _) hM_osc_nn
    linarith
  let Ru : ℝ := M_osc + M_mean * ‖oneΩ‖
  have hRu_nn : 0 ≤ Ru := add_nonneg hM_osc_nn (mul_nonneg hM_mean_nn (norm_nonneg _))
  have hu_bdd : ∀ n, ‖u n‖ ≤ Ru := fun n ↦ by
    let m : ℝ := ⨍ x in (P.Ω : Set (EuclideanSpace ℝ (Fin 2))), (u n : _ → ℝ) x ∂volume
    have hu_int : IntegrableOn (u n : _ → ℝ) P.Ω volume :=
      (Lp.memLp (u n)).integrable one_le_two
    have hae_sub : ((u n - m • oneΩ : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict P.Ω] fun x ↦ (u n : _ → ℝ) x - m := by
      filter_upwards [Lp.coeFn_sub (u n) (m • oneΩ), Lp.coeFn_smul m oneΩ,
        oneOnOpen_ae_eq P.Ω P.hΩ_bdd] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
      dsimp only [oneΩ]
      rw [h3, mul_one]
    have hosc : ‖u n - m • oneΩ‖ ≤ M_osc := by
      have hel : eLpNorm ((u n - m • oneΩ : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin 2) → ℝ) 2
          (volume.restrict P.Ω) ≤ ENNReal.ofReal M_osc := by
        rw [eLpNorm_congr_ae hae_sub]
        calc eLpNorm (fun x ↦ (u n : _ → ℝ) x - m) 2 (volume.restrict P.Ω)
            ≤ ENNReal.ofReal C_P * TauCeti.totalVariationOn volume P.Ω (u n : _ → ℝ) :=
              hPoinc hu_int
          _ ≤ ENNReal.ofReal C_P * ENNReal.ofReal (C₀ / P.β₁) :=
              mul_le_mul_right (htv_u n) _
          _ = ENNReal.ofReal M_osc := (ENNReal.ofReal_mul hC_P_nn).symm
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal hM_osc_nn hel
    have hmean : |m| ≤ M_mean := by
      have hT_eq : T_xray (m • oneΩ) = T_xray (u n) - T_xray (u n - m • oneΩ) := by
        rw [← map_sub]; congr 1; abel
      have hmul_le : |m| * ‖T_xray oneΩ‖ ≤
          Real.sqrt (2 * C₀ / P.α₂) + ‖b_Ω'‖ + ‖T_xray‖ * M_osc := by
        calc |m| * ‖T_xray oneΩ‖
            = ‖m • T_xray oneΩ‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖T_xray (m • oneΩ)‖ := by rw [map_smul]
          _ = ‖T_xray (u n) - T_xray (u n - m • oneΩ)‖ := by rw [hT_eq]
          _ ≤ ‖T_xray (u n)‖ + ‖T_xray (u n - m • oneΩ)‖ := norm_sub_le _ _
          _ ≤ (Real.sqrt (2 * C₀ / P.α₂) + ‖b_Ω'‖) + ‖T_xray‖ * ‖u n - m • oneΩ‖ :=
              add_le_add (hdata n) (T_xray.le_opNorm _)
          _ ≤ Real.sqrt (2 * C₀ / P.α₂) + ‖b_Ω'‖ + ‖T_xray‖ * M_osc := by
              gcongr
      exact (le_div_iff₀ hTone_pos).2 hmul_le
    calc ‖u n‖ = ‖(u n - m • oneΩ) + m • oneΩ‖ := by abel_nf
      _ ≤ ‖u n - m • oneΩ‖ + ‖m • oneΩ‖ := norm_add_le _ _
      _ = ‖u n - m • oneΩ‖ + |m| * ‖oneΩ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M_osc + M_mean * ‖oneΩ‖ :=
          add_le_add hosc (mul_le_mul_of_nonneg_right hmean (norm_nonneg _))
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨u₀, φ₁, hφ₁, hlim_u⟩ := hilbert_bounded_has_weak_subseq hu_bdd
  obtain ⟨v₀, φ₂, hφ₂, hlim_v⟩ :=
    hilbert_bounded_has_weak_subseq (z := fun k ↦ v (φ₁ k)) (fun k ↦ hv_bdd (φ₁ k))
  refine ⟨hnonneg, ⟨Ru, Rv, hRu_nn, hRv_nn, hu_bdd, hv_bdd⟩,
    u₀, v₀, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_, hlim_v⟩
  intro w
  exact (hlim_u w).comp hφ₂.tendsto_atTop

/-- **Theorem 3.1, Part II (`master.tex:241–251, 639–665`)**:
sequential weak lower semicontinuity of the genuine coupled joint energy `coupledJointEnergy`
on `L²(Ω) × L²(ℝ²)`, with zero assumed norm bounds or operator/convergence hypotheses. -/
theorem coupledJointEnergy_le_liminf_of_weak (P : JointModelParams)
    (hb : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω'))
    {c₁ c₂ : ℝ → ℝ → ℝ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ S : ℝ, c₁ 0 S = c₂ 0 S)
    (hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0)
    (hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0)
    {u : ℕ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)}
    {u₀ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)}
    {v : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {v₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    (hweak_u : ∀ w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω),
      Tendsto (fun n ↦ inner ℝ w (u n)) atTop (𝓝 (inner ℝ w u₀)))
    (hweak_v : ∀ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun n ↦ inner ℝ w (v n)) atTop (𝓝 (inner ℝ w v₀))) :
    coupledJointEnergy P c₁ c₂ ρ σ u₀ v₀ ≤
      liminf (fun n ↦ coupledJointEnergy P c₁ c₂ ρ σ (u n) (v n)) atTop := by
  obtain ⟨Ru, _, hRu⟩ := hilbert_weak_tendsto_bounded hweak_u
  obtain ⟨Rv, hRv_nn, hRv⟩ := hilbert_weak_tendsto_bounded hweak_v
  let T_xray2 := xraySinogramL2CLM P.Ω P.hΩ_bdd
  let T_xray1 := xraySinogramL1CLM P.Ω P.hΩ_bdd
  let T_res := restrictL2CLM P.Ω'
  let T_xray := T_res.comp T_xray2
  obtain ⟨Cα₁, hCα₁⟩ := P.hα₁_bdd
  let T_w := weightedSinoCLM P.α₁ P.hα₁_nonneg P.hα₁_meas hCα₁
  let b_Ω' : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω') := hb.toLp P.b
  let A : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ heatDirectionTensor c₁ c₂ ρ σ (T_xray1 (u n))
  let A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    heatDirectionTensor c₁ c₂ ρ σ (T_xray1 u₀)
  have hdtv_lim : dtvOn volume ⊤ A₀ (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) ≤
      liminf (fun n ↦ dtvOn volume ⊤ (A n) (v n : EuclideanSpace ℝ (Fin 2) → ℝ)) atTop := by
    have hA_cd : ∀ n (i j : Fin 2), ContDiff ℝ 1 (fun y ↦ A n y j i) := fun n i j ↦
      contDiff_one_heatDirectionTensor_space hρ hσ (T_xray1 (u n)) hc₁ hc₂ hmatch hodd₁ hodd₂ j i
    have hA₀_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ A₀ y j i) := fun i j ↦
      contDiff_one_heatDirectionTensor_space hρ hσ (T_xray1 u₀) hc₁ hc₂ hmatch hodd₁ hodd₂ j i
    have hw_ae : ∀ n, (T_xray1 (u n) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        (T_xray2 (u n) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun n ↦
      (xraySinogramL1CLM_ae_eq P.Ω P.hΩ_bdd (u n)).trans
        (xraySinogramL2CLM_ae_eq P.Ω P.hΩ_bdd (u n)).symm
    have hw₀_ae : (T_xray1 u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        (T_xray2 u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (xraySinogramL1CLM_ae_eq P.Ω P.hΩ_bdd u₀).trans
        (xraySinogramL2CLM_ae_eq P.Ω P.hΩ_bdd u₀).symm
    have hw_bdd : ∀ n, ‖T_xray2 (u n)‖ ≤ ‖T_xray2‖ * Ru := fun n ↦
      (T_xray2.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hRu n) (norm_nonneg _))
    have hw1_bdd : ∀ n, ‖T_xray1 (u n)‖ ≤ ‖T_xray1‖ * Ru := fun n ↦
      (T_xray1.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hRu n) (norm_nonneg _))
    have hw_weak : ∀ g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        Tendsto (fun n ↦ inner ℝ g (T_xray2 (u n))) atTop (𝓝 (inner ℝ g (T_xray2 u₀))) :=
      fun g ↦ continuousLinearMap_tendsto_inner_of_weak T_xray2 g hweak_u
    refine dtvOn_le_liminf_of_tendsto_weightedDiv_L2 hRv_nn hRv ?_
      (fun n φ ↦ continuous_weightedDiv_of_contDiff (hA_cd n) φ)
      (fun φ ↦ continuous_weightedDiv_of_contDiff hA₀_cd φ) hweak_v
    intro φ
    have hc1_conv : ∀ i j : Fin 2,
        TendstoUniformlyOn (fun n y ↦ A n y j i) (fun y ↦ A₀ y j i) atTop (tsupport φ) ∧
        TendstoUniformlyOn (fun n y ↦ fderiv ℝ (fun z ↦ A n z j i) y)
          (fun y ↦ fderiv ℝ (fun z ↦ A₀ z j i) y) atTop (tsupport φ) := fun i j ↦
      tendstoUniformlyOn_heatDirectionTensor_C1_of_weak_L2 hρ hσ hc₁ hc₂ hmatch hodd₁ hodd₂
        hw_ae hw₀_ae hw_bdd hw1_bdd hw_weak φ.hasCompactSupport.isCompact j i
    exact tendstoUniformlyOn_weightedDiv_of_tendstoUniformlyOn_C1
      (fun n i j ↦ (hA_cd n i j).differentiable one_ne_zero)
      (fun i j ↦ (hA₀_cd i j).differentiable one_ne_zero) φ
      (fun i j ↦ (hc1_conv i j).1) (fun i j ↦ (hc1_conv i j).2)
  have hq1_lim : ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u₀ : _ → ℝ))
            (y 0) (y 1) - (v₀ : _ → ℝ) y‖ₑ ^ 2 ∂volume ≤
      liminf (fun n ↦ ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u n : _ → ℝ))
            (y 0) (y 1) - (v n : _ → ℝ) y‖ₑ ^ 2 ∂volume) atTop := by
    let z : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
      fun n ↦ T_w (T_xray2 (u n) - v n)
    let z₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := T_w (T_xray2 u₀ - v₀)
    have hinner : Tendsto (fun n ↦ inner ℝ z₀ (z n)) atTop (𝓝 (‖z₀‖ ^ 2)) := by
      have hid_n : ∀ n, inner ℝ z₀ (z n) =
          inner ℝ z₀ ((T_w.comp T_xray2) (u n)) - inner ℝ z₀ (T_w (v n)) := fun n ↦ by
        simp only [z, map_sub, inner_sub_right, ContinuousLinearMap.comp_apply]
      have hid_0 : inner ℝ z₀ ((T_w.comp T_xray2) u₀) - inner ℝ z₀ (T_w v₀) = ‖z₀‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq z₀]
        simp only [z₀, map_sub, inner_sub_right, ContinuousLinearMap.comp_apply]
      have hlim := (continuousLinearMap_tendsto_inner_of_weak (T_w.comp T_xray2) z₀ hweak_u).sub
        (continuousLinearMap_tendsto_inner_of_weak T_w z₀ hweak_v)
      simpa only [hid_n, hid_0] using hlim
    rw [weighted_consistency_lintegral_eq_lp2 P hCα₁ u₀ v₀]
    simp_rw [weighted_consistency_lintegral_eq_lp2 P hCα₁]
    exact ofReal_norm_sq_le_liminf_of_tendsto_inner hinner
  have hq2_lim : ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u₀ : _ → ℝ))
            (y 0) (y 1) - P.b y‖ₑ ^ 2 ∂volume ≤
      liminf (fun n ↦ ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u n : _ → ℝ))
            (y 0) (y 1) - P.b y‖ₑ ^ 2 ∂volume) atTop := by
    rw [xray_data_lintegral_eq_lp2 P hb u₀]
    simp_rw [xray_data_lintegral_eq_lp2 P hb]
    exact ofReal_bounded_linear_norm_sq_sub_le_liminf_of_weak T_xray b_Ω' hweak_u
  have hq3_lim : ∫⁻ y in P.Ω', ‖(v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) y - P.b y‖ₑ ^ 2 ∂volume ≤
      liminf (fun n ↦ ∫⁻ y in P.Ω',
        ‖(v n : EuclideanSpace ℝ (Fin 2) → ℝ) y - P.b y‖ₑ ^ 2 ∂volume) atTop := by
    rw [res_data_lintegral_eq_lp2 P hb v₀]
    simp_rw [res_data_lintegral_eq_lp2 P hb]
    exact ofReal_bounded_linear_norm_sq_sub_le_liminf_of_weak T_res b_Ω' hweak_v
  exact jointEnergy_le_liminf P
    (weak_limit_nonneg_of_frequently_nonneg (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl hweak_u)
    (weak_limit_totalVariationOn_le_liminf (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl hweak_u)
    hdtv_lim hq1_lim hq2_lim hq3_lim

/-- **Theorem 3.1 (`master.tex:241–251, 619–629`)**:
for any bounded open convex nonempty reconstruction domain `Ω ⊂ ℝ²`, visible sinogram domain
`Ω' ⊆ [0, π) × ℝ` intersected by at least one ray through `Ω`, data `b ∈ L²(Ω')`, Gaussian scales
`ρ > 0`, `σ ≥ 0`, and `C²` weights `c₁, c₂` satisfying `c₁(0, S) = c₂(0, S)`,
`∂_Δ c₁(0, S) = ∂_Δ c₂(0, S) = 0`, and `c₁(Δ, S), c₂(Δ, S) ≥ c_min > 0` for `S ≥ 0`:
1. every bounded sublevel set of `coupledJointEnergy` enforces `u ≥ 0` a.e. on `Ω`, is uniformly
   bounded in `L²(Ω) × L²(ℝ²)`, and is weakly sequentially precompact in `L²(Ω) × L²(ℝ²)`;
2. `coupledJointEnergy` is sequentially weakly lower semicontinuous on `L²(Ω) × L²(ℝ²)`. -/
theorem theorem_3_1_coupledJointEnergy (P : JointModelParams)
    (hΩ_ne : (P.Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_conv : Convex ℝ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ'_hit : ∃ y ∈ (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ x₀ ∈ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))), y 1 = inner ℝ x₀ (unitDirPerp (y 0)))
    (hb : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω'))
    {c₁ c₂ : ℝ → ℝ → ℝ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ S : ℝ, c₁ 0 S = c₂ 0 S)
    (hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0)
    (hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hc₁_pos : ∀ Δ S : ℝ, 0 ≤ S → c_min ≤ c₁ Δ S)
    (hc₂_pos : ∀ Δ S : ℝ, 0 ≤ S → c_min ≤ c₂ Δ S) :
    (∀ {u : ℕ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)}
       {v : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
       {C₀ : ℝ}, 0 ≤ C₀ →
       (∀ n, coupledJointEnergy P c₁ c₂ ρ σ (u n) (v n) ≤ ENNReal.ofReal C₀) →
       (∀ n, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω,
         0 ≤ (u n : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
       (∃ Ru Rv : ℝ, 0 ≤ Ru ∧ 0 ≤ Rv ∧ (∀ n, ‖u n‖ ≤ Ru) ∧ (∀ n, ‖v n‖ ≤ Rv)) ∧
       ∃ (u₀ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
         (v₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (φ : ℕ → ℕ),
         StrictMono φ ∧
         (∀ w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω),
           Tendsto (fun k ↦ inner ℝ w (u (φ k))) atTop (𝓝 (inner ℝ w u₀))) ∧
         (∀ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
           Tendsto (fun k ↦ inner ℝ w (v (φ k))) atTop (𝓝 (inner ℝ w v₀)))) ∧
    (∀ {u : ℕ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)}
       {u₀ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω)}
       {v : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
       {v₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))},
       (∀ w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω),
         Tendsto (fun n ↦ inner ℝ w (u n)) atTop (𝓝 (inner ℝ w u₀))) →
       (∀ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
         Tendsto (fun n ↦ inner ℝ w (v n)) atTop (𝓝 (inner ℝ w v₀))) →
       coupledJointEnergy P c₁ c₂ ρ σ u₀ v₀ ≤
         liminf (fun n ↦ coupledJointEnergy P c₁ c₂ ρ σ (u n) (v n)) atTop) :=
  ⟨fun hC₀ hsub ↦
      coupledJointEnergy_sublevel_isWeaklySeqCompact P hΩ_ne hΩ_conv hΩ'_hit hb hρ hσ hc₁ hc₂
        hmatch hodd₁ hodd₂ hc_min hc₁_pos hc₂_pos hC₀ hsub,
   fun hweak_u hweak_v ↦
      coupledJointEnergy_le_liminf_of_weak P hb hρ hσ hc₁ hc₂ hmatch hodd₁ hodd₂ hweak_u hweak_v⟩

end Theorem31

/-! ### 4. Intended-Domain Non-Vacuity Witness (Section 5.1 Parameters) -/

section NonVacuity

private lemma contDiff_tanh_aux : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
  have heq : Real.tanh =
      fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
  rw [heq]
  have hexp_neg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_neg
  exact (Real.contDiff_exp.sub hexp_neg).div (Real.contDiff_exp.add hexp_neg) fun x ↦ by
    linarith [Real.exp_pos x, Real.exp_pos (-x)]

private lemma totalVariationOn_one_eq_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω))
    (hu : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
      (u : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1) :
    TauCeti.totalVariationOn volume Ω (u : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
  have h1 : TauCeti.totalVariationOn volume Ω (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = 0 := by
    have h0 : TauCeti.totalVariationOn volume Ω (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) =
      0 := by
      rw [TauCeti.totalVariationOn_def]
      simp
    have hadd := (TauCeti.totalVariationOn_add_const (μ := volume) (Ω := Ω)
      (u := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (1 : ℝ)).trans h0
    simpa only [zero_add] using hadd
  refine le_antisymm ?_ bot_le
  rw [← h1, TauCeti.totalVariationOn_def, iSup₂_le_iff]
  intro φ hφ
  have hsupp : Function.support (divergenceCLM φ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    by_contra hxΩ
    have hxK : x ∉ tsupport φ := fun hm ↦ hxΩ (φ.tsupport_subset hm)
    have hev : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hxK
    have hdiv : divergenceCLM φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      simp [divergenceCLM_apply, hy.fderiv_eq]
    exact hx hdiv.self_of_nhds
  have hint_eq : ∫ x, divergenceCLM φ x * (u : _ → ℝ) x =
      ∫ x, divergenceCLM φ x * (1 : ℝ) := by
    have hset : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ∫ x, divergenceCLM φ x * f x = ∫ x in Ω, divergenceCLM φ x * f x := fun f ↦ by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      congr 1 with x
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [hxΩ]
      · have hd0 : divergenceCLM φ x = 0 := by
          by_contra hne; exact hxΩ (hsupp hne)
        simp [hxΩ, hd0]
    rw [hset (u : _ → ℝ), hset (fun _ ↦ 1)]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx]
  rw [hint_eq, TauCeti.totalVariationOn_def]
  exact le_iSup₂ (f := fun (ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (_ : ∀ x, ‖ψ x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x, divergenceCLM ψ x * (1 : ℝ))) φ hφ

/-- **Intended-domain non-vacuity witness for `theorem_3_1_coupledJointEnergy`**:
the concrete Section 5.1 configuration (`Ω = ball 0 1`, `Ω' = (0, 1) × (-1/2, 1/2) ⊆ sinoStrip`,
`α₁ = (1/4) 1_{Ω'^c}`, `α₂ = 1`, `α₃ = 10⁻¹`, `β₁ = 3 · 10⁻⁵`, `β₂ = 3 · 10³`, `b = 1`,
`c₁ = paperWeight₁ (10¹⁰)`, `c₂ = paperWeight₂`, `ρ = 1`, `σ = 8`, `c_min = 10⁻⁶`) jointly
satisfies every hypothesis of `theorem_3_1_coupledJointEnergy` and admits a nonzero pair
`(u, v) ∈ L²(Ω) × L²(ℝ²)` with strictly positive finite coupled energy `0 < E(u, v) < ⊤`. -/
theorem coupledJointEnergy_theorem31_nonvacuous :
    ∃ (P : JointModelParams)
      (_ : (P.Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (_ : Convex ℝ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (_ : ∃ y ∈ (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ x₀ ∈ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))), y 1 = inner ℝ x₀ (unitDirPerp (y 0)))
      (_ : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω'))
      (c₁ c₂ : ℝ → ℝ → ℝ) (ρ σ c_min : ℝ),
      0 < ρ ∧ 0 ≤ σ ∧
      ContDiff ℝ 2 (Function.uncurry c₁) ∧ ContDiff ℝ 2 (Function.uncurry c₂) ∧
      (∀ S : ℝ, c₁ 0 S = c₂ 0 S) ∧
      (∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0) ∧
      (∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0) ∧
      0 < c_min ∧
      (∀ Δ S : ℝ, 0 ≤ S → c_min ≤ c₁ Δ S) ∧
      (∀ Δ S : ℝ, 0 ≤ S → c_min ≤ c₂ Δ S) ∧
      ∃ (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω))
        (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
        u ≠ 0 ∧ 0 < coupledJointEnergy P c₁ c₂ ρ σ u v ∧
          coupledJointEnergy P c₁ c₂ ρ σ u v < ⊤ := by
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ω'₀ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)},
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))⟩
  have hΩ'₀_sub : (Ω'₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ sinoStrip := fun y hy ↦ by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    exact ⟨hy.1.1.le, hy.1.2.trans hpi⟩
  let P : JointModelParams :=
    { Ω := Ω₀
      hΩ_bdd := Metric.isBounded_ball
      Ω' := Ω'₀
      hΩ'_sub := hΩ'₀_sub
      α₁ := ((Ω'₀ : Set (EuclideanSpace ℝ (Fin 2)))ᶜ).indicator (fun _ ↦ (1 / 4 : ℝ))
      hα₁_nonneg := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) y
      hα₁_meas := measurable_const.indicator Ω'₀.isOpen.measurableSet.compl
      hα₁_bdd := ⟨1 / 4, fun y ↦ by
        by_cases hy : y ∈ (Ω'₀ : Set (EuclideanSpace ℝ (Fin 2)))ᶜ
        · simp [hy]
        · simp [hy]⟩
      α₂ := 1
      hα₂ := zero_lt_one
      α₃ := 10⁻¹
      hα₃ := by norm_num
      β₁ := 3 * (10 : ℝ) ^ (-5 : ℤ)
      hβ₁ := by positivity
      β₂ := 3 * (10 : ℝ) ^ (3 : ℕ)
      hβ₂ := by positivity
      b := fun _ ↦ (1 : ℝ) }
  have hΩ_ne : (P.Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hΩ_conv : Convex ℝ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hy₀_mem : (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ (P.Ω' : Set _) := by
    change (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 ∈ Ioo (0 : ℝ) 1 ∧
      (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Ioo]
    constructor <;> constructor <;> norm_num
  have hΩ'_hit : ∃ y ∈ (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ x₀ ∈ (P.Ω : Set (EuclideanSpace ℝ (Fin 2))), y 1 = inner ℝ x₀ (unitDirPerp (y 0)) :=
    ⟨!₂[1 / 2, 0], hy₀_mem, 0, Metric.mem_ball_self zero_lt_one, by simp⟩
  have hΩ'_bdd : Bornology.IsBounded (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
    intro y hy
    rw [mem_closedBall_zero_iff]
    have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : y 0 ∈ Ioo (0 : ℝ) 1 := hy.1
      have h1 : y 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hy.2
      nlinarith [h0.1, h0.2, h1.1, h1.2]
    nlinarith [norm_nonneg y]
  have hΩ'_fin : volume (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ'_bdd.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω') :=
    ⟨by simpa using hΩ'_fin⟩
  have hb : MemLp P.b 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω') :=
    memLp_const (1 : ℝ)
  let β₃ : ℝ := (10 : ℝ) ^ (10 : ℕ)
  have hβ₃ : 0 ≤ β₃ := by positivity
  have hc₁ : ContDiff ℝ 2 (Function.uncurry (paperWeight₁ β₃)) := by
    have hden : ∀ p : ℝ × ℝ, 1 + β₃ * p.1 ^ 2 ≠ 0 := fun p ↦ by positivity
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (paperWeight₁ β₃)) :=
      contDiff_const.add
        ((contDiff_tanh_aux.comp contDiff_snd).div
          (contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))) hden)
    exact hcd.of_le (by simp)
  have hc₂ : ContDiff ℝ 2 (Function.uncurry paperWeight₂) :=
    (contDiff_const.add (contDiff_tanh_aux.comp contDiff_snd)).of_le (by simp)
  have hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ paperWeight₁ β₃ δ S) 0 = 0 := fun S ↦ by
    have hden : ∀ δ : ℝ, 1 + β₃ * δ ^ 2 ≠ 0 := fun δ ↦ by positivity
    have hsq : HasDerivAt (fun δ : ℝ ↦ δ ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
      · ext δ; simp [sq]
      · norm_num
    have hden_d : HasDerivAt (fun δ : ℝ ↦ 1 + β₃ * δ ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hsq.const_mul β₃) using 1
      ring
    have hquot_d : HasDerivAt (fun δ : ℝ ↦ Real.tanh S / (1 + β₃ * δ ^ 2)) 0 0 := by
      convert (hden_d.inv (hden 0)).const_mul (Real.tanh S) using 1
      · ext δ; simp [div_eq_mul_inv]
      · ring
    have htot : HasDerivAt (fun δ : ℝ ↦ paperWeight₁ β₃ δ S) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) ((10 : ℝ) ^ (-6 : ℤ))).add hquot_d using 1
      · ext δ; simp [paperWeight₁_def]
      · ring
    exact htot.deriv
  have hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ paperWeight₂ δ S) 0 = 0 := fun S ↦ by
    simp [paperWeight₂_def]
  let u := oneOnOpen P.Ω P.hΩ_bdd
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hae0 : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (P.Ω : Set _)] 0 := by
      rw [hu0]; exact Lp.coeFn_zero _ _ _
    have hfalse : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω), False := by
      filter_upwards [oneOnOpen_ae_eq P.Ω P.hΩ_bdd, hae0] with x hx1 hx0
      rw [hx1] at hx0
      exact one_ne_zero hx0
    have hvol0 : ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict P.Ω) Set.univ = 0 := by
      simpa [ae_iff] using hfalse
    rw [Measure.restrict_apply_univ] at hvol0
    exact (P.Ω.isOpen.measure_pos volume hΩ_ne).ne' hvol0
  have hE_pos : 0 < coupledJointEnergy P (paperWeight₁ β₃) paperWeight₂ 1 8 u 0 := by
    have hterm_le : ENNReal.ofReal (P.α₃ / 2) *
        ∫⁻ y in P.Ω', ‖((0 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin 2) → ℝ) y - P.b y‖ₑ ^ 2
          ∂volume ≤ coupledJointEnergy P (paperWeight₁ β₃) paperWeight₂ 1 8 u 0 := by
      rw [coupledJointEnergy_def, jointEnergy_eq]
      exact le_add_of_le_left (le_add_of_le_left (le_add_of_le_left le_add_self))
    have hint_eq : ∫⁻ y in P.Ω',
          ‖((0 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin 2) → ℝ) y - P.b y‖ₑ ^ 2 ∂volume =
        volume (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hae : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ‖((0 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin 2) → ℝ) y - P.b y‖ₑ ^ 2)
          =ᵐ[volume.restrict P.Ω'] fun _ ↦ (1 : ℝ≥0∞) := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure _))] with y hy
        rw [hy]
        simp [P]
      rw [lintegral_congr_ae hae, lintegral_const, one_mul, Measure.restrict_apply_univ]
    have hα3_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (P.α₃ / 2) :=
      ENNReal.ofReal_pos.2 (by dsimp [P]; norm_num)
    have hvol_pos : (0 : ℝ≥0∞) < volume (P.Ω' : Set (EuclideanSpace ℝ (Fin 2))) :=
      P.Ω'.isOpen.measure_pos volume ⟨!₂[1 / 2, 0], hy₀_mem⟩
    rw [hint_eq] at hterm_le
    exact (ENNReal.mul_pos hα3_pos.ne' hvol_pos.ne').trans_le hterm_le
  have hE_lt_top : coupledJointEnergy P (paperWeight₁ β₃) paperWeight₂ 1 8 u 0 < ⊤ := by
    classical
    rw [coupledJointEnergy_def, jointEnergy_eq]
    obtain ⟨Cα₁, hCα₁⟩ := P.hα₁_bdd
    have h1 : ENNReal.ofReal (1 / 2) *
        ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
          ‖xrayTransform2D ((P.Ω : Set _).indicator (u : _ → ℝ)) (y 0) (y 1) -
            ((0 : Lp ℝ 2 volume) : _ → ℝ) y‖ₑ ^ 2 ∂volume < ⊤ := by
      rw [weighted_consistency_lintegral_eq_lp2 P hCα₁ u 0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h2 : ENNReal.ofReal (P.α₂ / 2) *
        ∫⁻ y in P.Ω',
          ‖xrayTransform2D ((P.Ω : Set _).indicator (u : _ → ℝ)) (y 0) (y 1) - P.b y‖ₑ ^ 2
            ∂volume < ⊤ := by
      rw [xray_data_lintegral_eq_lp2 P hb u]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h3 : ENNReal.ofReal (P.α₃ / 2) *
        ∫⁻ y in P.Ω', ‖((0 : Lp ℝ 2 volume) : _ → ℝ) y - P.b y‖ₑ ^ 2 ∂volume < ⊤ := by
      rw [res_data_lintegral_eq_lp2 P hb 0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h4 : ENNReal.ofReal P.β₁ *
        TauCeti.totalVariationOn volume P.Ω (u : _ → ℝ) < ⊤ := by
      rw [totalVariationOn_one_eq_zero P.Ω u (oneOnOpen_ae_eq P.Ω P.hΩ_bdd), mul_zero]
      exact ENNReal.zero_lt_top
    have h5 : ENNReal.ofReal P.β₂ *
        dtvOn volume ⊤ (heatDirectionTensor (paperWeight₁ β₃) paperWeight₂ 1 8
          (xraySinogramL1CLM P.Ω P.hΩ_bdd u)) ((0 : Lp ℝ 2 volume) : _ → ℝ) < ⊤ := by
      let A₀ := heatDirectionTensor (paperWeight₁ β₃) paperWeight₂ 1 8
        (xraySinogramL1CLM P.Ω P.hΩ_bdd u)
      have hdtv0 : dtvOn volume ⊤ A₀ ((0 : Lp ℝ 2 volume) : _ → ℝ) = 0 := by
        refine le_antisymm (dtvOn_le_iff.2 fun φ _ ↦ ?_) bot_le
        have hzero : ∫ x, weightedDiv A₀ φ x * ((0 : Lp ℝ 2 volume) : _ → ℝ) x = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure _)] with x hx
          rw [hx, Pi.zero_apply, mul_zero]
        rw [hzero, ENNReal.ofReal_zero]
      change ENNReal.ofReal P.β₂ * dtvOn volume ⊤ A₀ ((0 : Lp ℝ 2 volume) : _ → ℝ) < ⊤
      rw [hdtv0, mul_zero]
      exact ENNReal.zero_lt_top
    have h6 : (if ∀ᵐ x ∂volume.restrict (P.Ω : Set _),
        0 ≤ (u : _ → ℝ) x then (0 : ℝ≥0∞) else ⊤) < ⊤ := by
      have hunn : ∀ᵐ x ∂volume.restrict (P.Ω : Set _), 0 ≤ (u : _ → ℝ) x :=
        (oneOnOpen_ae_eq P.Ω P.hΩ_bdd).mono fun x hx ↦ by rw [hx]; exact zero_le_one
      simp [hunn]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨P, hΩ_ne, hΩ_conv, hΩ'_hit, hb, paperWeight₁ β₃, paperWeight₂, 1, 8, (10 : ℝ) ^ (-6 : ℤ),
    zero_lt_one, by norm_num, hc₁, hc₂, paperWeight₁_eq_paperWeight₂_at_zero β₃, hodd₁, hodd₂,
    by positivity, fun Δ S hS ↦ paperWeight₁_ge_pos hβ₃ hS,
    fun Δ S hS ↦ paperWeight₂_ge_pos hS Δ, u, 0, hu_ne, hE_pos, hE_lt_top⟩

end NonVacuity

end Papers.arxiv_1804_09991

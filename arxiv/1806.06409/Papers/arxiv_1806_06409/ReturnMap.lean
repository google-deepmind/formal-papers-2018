module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo J. Díaz, Sebastián A. Pérez,
   "Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles",
   arXiv:1806.06409v1, https://arxiv.org/abs/1806.06409, DOI:
   https://doi.org/10.1142/S0218127419300064. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_06409.SojournAndScheme

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Four-Step Return Map Decomposition and Renormalised Coordinates

Formalization of Section 7 of Díaz–Pérez, *Hénon-like families and blender-horseshoes at
non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`): asymptotic spectral decay and
sojourn-product bounds, the four-step return map decomposition (Steps **A**–**D**), Lemma 7.1,
the exact chart-renormalised return map `Ψ_k⁻¹ ∘ ℛ_k(f_{ῡ_k(μ)}) ∘ Ψ_k = breveMap`, and its
decomposition `breveMap = leadingMap + hotMap`.

## Main declarations

* `RenormScheme.exists_prod_bounds`, `RenormScheme.lamP_σP_σQ_bound`,
  `RenormScheme.lamP_σP_σQ_tendsto_zero`, `RenormScheme.lamP_σPk_σQ_tendsto_zero`,
  `RenormScheme.lamP_σPk_σQ_tendsto_zero_deg1`, `RenormScheme.lamP_σQ_tendsto_zero`:
  sojourn-product bounds and spectral decay estimates (Eq. (8.3), with Note 3 sign convention).
* `RenormScheme.stepA`, `RenormScheme.stepALin`, `RenormScheme.norm_stepALin_le`,
  `RenormScheme.localLinearQ_iterate_psiE3`, `RenormScheme.stepA_orbit_eq`: Step **A** (`n_k`
  iterates near `Q`).
* `RenormScheme.hatH`, `RenormScheme.stepB`, `RenormScheme.chartP_trans1_add_nuBar_eq_stepB`,
  `RenormScheme.stepB_orbit_eq`: Step **B** (transition `Q → P` along `X` with exact subtraction
  of `H̃_i(x_k(0))`).
* `RenormScheme.stepC`, `RenormScheme.localLinearP_iterate_stepB`,
  `RenormScheme.hatH_bound_on_ball`, `RenormScheme.lemma_pausa`, `RenormScheme.stepC_orbit_eq`:
  Step **C** (`m_k` iterates near `P`) and Lemma 7.1.
* `RenormScheme.stepD`, `RenormScheme.breveMap`, `RenormScheme.leadingMap`,
  `RenormScheme.hotStar`, `RenormScheme.hotStar2`, `RenormScheme.hotStar3`, `RenormScheme.hotMap`,
  `RenormScheme.breveMap_eq_leading_add_hot`, `RenormScheme.stepD_orbit_eq`,
  `RenormScheme.returnDiffeo_psiM_eq`: Step **D** (transition `P → Q` along `Y`), renormalised
  return coordinates `breveMap`, and decomposition `breveMap = leadingMap + hotMap`.

## Source correspondence

* `lamP_σP_σQ_bound`, `lamP_σP_σQ_tendsto_zero`, `lamP_σPk_σQ_tendsto_zero`: Section 8 (Eq. (8.3),
  with Formalization Notes, Note 3 sign convention).
* `stepA`, `stepA_orbit_eq`: Section 7.2 Step **A** (Eqs. (7.3)–(7.5)).
* `hatH`, `stepB`, `stepB_orbit_eq`: Section 7.2 Step **B** (Eqs. (7.7)–(7.8), with Formalization
  Notes, Note 2 exact subtraction).
* `stepC`, `hatH_bound_on_ball`, `lemma_pausa`, `stepC_orbit_eq`: Section 7.2 Step **C**
  (Eq. (7.9), Lemma 7.1, Eq. (7.12)).
* `stepD`, `breveMap`, `leadingMap`, `hotMap`, `breveMap_eq_leading_add_hot`,
  `returnDiffeo_psiM_eq`: Section 7.2 Step **D** (Eq. (7.14)), Section 7.3 (Eqs. (7.15)–(7.17)),
  and Section 8 (`X̆'_k`).
-/

public section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace RenormScheme

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
  {c : NonTransverseCycle f} {s : UnfoldingSetup c} {ξ : ℝ} (R : RenormScheme c s ξ)

/-! ### Private Euclidean & Calculus Helpers -/

private lemma coord_abs_le_norm3 (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ :=
  Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i

private lemma norm_sq_eq_coords3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← vec3_eta p, norm_vec3_sq]; rfl

private lemma abs_le_norm_vec2 (a b : ℝ) : |a| ≤ ‖vec2 a b‖ ∧ |b| ≤ ‖vec2 a b‖ := by
  have h := norm_vec2_sq a b
  exact ⟨by nlinarith [sq_abs a, norm_nonneg (vec2 a b), sq_nonneg b],
    by nlinarith [sq_abs b, norm_nonneg (vec2 a b), sq_nonneg a]⟩

private lemma norm_vec2_localLinearQ (lam σ φ : ℝ) (hlam : 0 ≤ lam) (v : E3) :
    ‖vec2 ((localLinearQ lam σ φ v) 0) ((localLinearQ lam σ φ v) 2)‖ =
      lam * ‖vec2 (v 0) (v 2)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hlam (norm_nonneg _)), mul_pow,
    norm_vec2_sq, norm_vec2_sq, localLinearQ_apply]
  simp only [vec3_apply_zero, vec3_apply_two]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * φ)]

private lemma norm_vec2_localLinearP (lam σ φ : ℝ) (hσ : 0 ≤ σ) (v : E3) :
    ‖vec2 ((localLinearP lam σ φ v) 1) ((localLinearP lam σ φ v) 2)‖ =
      σ * ‖vec2 (v 1) (v 2)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hσ (norm_nonneg _)), mul_pow,
    norm_vec2_sq, norm_vec2_sq, localLinearP_apply]
  simp only [vec3_apply_one, vec3_apply_two]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * φ)]

private lemma c2_fderiv_linear_bound {g : E3 → ℝ} {U : Set E3}
    (hU : IsOpen U) (h0 : (0 : E3) ∈ U) (hg : ContDiffOn ℝ 2 g U) (hfd0 : fderiv ℝ g 0 = 0) :
    ∃ δ > 0, ∃ M > 0, closedBall (0 : E3) δ ⊆ U ∧
      ∀ u ∈ closedBall (0 : E3) δ, ‖fderiv ℝ g u‖ ≤ M * ‖u‖ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hcb_sub : closedBall (0 : E3) (δ / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hsub
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have h2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U :=
    (hfd_c1.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  obtain ⟨u₀, _, hu₀⟩ := (isCompact_closedBall (0 : E3) (δ / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by positivity)⟩ (h2_cont.norm.mono hcb_sub)
  let M := max (‖fderiv ℝ (fderiv ℝ g) u₀‖) 1
  refine ⟨δ / 2, half_pos hδ, M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hcb_sub,
    fun u hu ↦ ?_⟩
  have hdiff : ∀ x ∈ closedBall (0 : E3) (δ / 2), DifferentiableAt ℝ (fderiv ℝ g) x := fun x hx ↦
    (hfd_c1.contDiffAt (hU.mem_nhds (hcb_sub hx))).differentiableAt (by norm_num)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ g) hdiff
    (fun x hx ↦ (hu₀ hx).trans (le_max_left _ 1)) (convex_closedBall 0 (δ / 2))
    (mem_closedBall_self (by positivity)) hu
  simpa [hfd0] using hmvt

/-! ### Part 1: Asymptotic Decay & Product Bounds -/

/-- Trigonometric unit-circle identity `c̃_k² + s̃_k² = 1`. -/
lemma cTilde_sq_add_sTilde_sq (k : ℕ) : R.cTilde k ^ 2 + R.sTilde k ^ 2 = 1 := by
  rw [R.cTilde_eq k, R.sTilde_eq k]; exact Real.cos_sq_add_sin_sq _

/-- Trigonometric unit-circle identity `c_k² + s_k² = 1`. -/
lemma cQ_sq_add_sQ_sq (k : ℕ) : R.cQ k ^ 2 + R.sQ k ^ 2 = 1 := by
  rw [R.cQ_eq k, R.sQ_eq k]; exact Real.cos_sq_add_sin_sq _

/-- Absolute value bound `|c̃_k| ≤ 1`. -/
lemma abs_cTilde_le_one (k : ℕ) : |R.cTilde k| ≤ 1 := by
  rw [R.cTilde_eq k]; exact Real.abs_cos_le_one _

/-- Absolute value bound `|s̃_k| ≤ 1`. -/
lemma abs_sTilde_le_one (k : ℕ) : |R.sTilde k| ≤ 1 := by
  rw [R.sTilde_eq k]; exact Real.abs_sin_le_one _

/-- Absolute value bound `|c_k| ≤ 1`. -/
lemma abs_cQ_le_one (k : ℕ) : |R.cQ k| ≤ 1 := by
  rw [R.cQ_eq k]; exact Real.abs_cos_le_one _

/-- Absolute value bound `|s_k| ≤ 1`. -/
lemma abs_sQ_le_one (k : ℕ) : |R.sQ k| ≤ 1 := by
  rw [R.sQ_eq k]; exact Real.abs_sin_le_one _

private lemma abs_rotQ_le (k : ℕ) {p : E3} {B' : ℝ} (hp : ‖p‖ ≤ B') :
    |R.cQ k * p 0 - R.sQ k * p 2| ≤ 2 * B' ∧ |R.sQ k * p 0 + R.cQ k * p 2| ≤ 2 * B' := by
  have h0 : |p 0| ≤ B' := (coord_abs_le_norm3 p 0).trans hp
  have h2 : |p 2| ≤ B' := (coord_abs_le_norm3 p 2).trans hp
  have hc := R.abs_cQ_le_one k; have hs := R.abs_sQ_le_one k
  constructor
  · calc |R.cQ k * p 0 - R.sQ k * p 2| ≤ |R.cQ k| * |p 0| + |R.sQ k| * |p 2| := by
          simpa [abs_mul] using abs_sub (R.cQ k * p 0) (R.sQ k * p 2)
      _ ≤ 1 * B' + 1 * B' := by gcongr
      _ = 2 * B' := by ring
  · calc |R.sQ k * p 0 + R.cQ k * p 2| ≤ |R.sQ k| * |p 0| + |R.cQ k| * |p 2| := by
          simpa [abs_mul] using abs_add_le (R.sQ k * p 0) (R.cQ k * p 2)
      _ ≤ 1 * B' + 1 * B' := by gcongr
      _ = 2 * B' := by ring

/-- Basic geometric decay `σ_Q^{-n_k} → 0`. -/
lemma σQ_inv_pow_tendsto : Tendsto (fun k ↦ c.σQ⁻¹ ^ R.n k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le)
    ((inv_lt_one₀ (zero_lt_one.trans c.σQ_gt_one)).mpr c.σQ_gt_one)).comp R.hn_top

/-- Basic geometric decay `λ_Q^{n_k} → 0`. -/
lemma lamQ_pow_tendsto : Tendsto (fun k ↦ c.lamQ ^ R.n k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one c.lamQ_pos.le c.lamQ_lt_one).comp R.hn_top

/-- Basic geometric decay `λ_P^{m_k} → 0`. -/
lemma lamP_pow_tendsto : Tendsto (fun k ↦ c.lamP ^ R.m k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one c.lamP_pos.le c.lamP_lt_one).comp R.hm_top

/-- Two-sided eventual bounds on the neutral sojourn product `σ_{P,k}^{m_k} λ_Q^{n_k}` and its
inverse `(σ_{P,k}^{-1})^{m_k} (λ_Q^{-1})^{n_k}` (Section 7.2). -/
theorem exists_prod_bounds :
    ∃ K₀ > 0, ∀ᶠ k in atTop,
      K₀⁻¹ ≤ (R.σPk k) ^ R.m k * c.lamQ ^ R.n k ∧
      (R.σPk k) ^ R.m k * c.lamQ ^ R.n k ≤ K₀ ∧
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ⁻¹ ^ R.n k ≤ K₀ := by
  let L := (tauConst c.qCoeffs c.pCoeffs)⁻¹ * ξ
  have hL : 0 < L := mul_pos (inv_pos.mpr c.tauConst_pos) R.hξ
  let K₀ := max (2 * L) (2 / L)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hprod : Tendsto (fun k ↦ (R.σPk k) ^ R.m k * c.lamQ ^ R.n k) atTop (𝓝 L) := by
    simpa only [R.σPk_def] using R.hProd
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hprod.eventually (Ioo_mem_nhds (by linarith : L / 2 < L)
    (by linarith : L < 2 * L))] with k hk
  have hlo : K₀⁻¹ ≤ (R.σPk k) ^ R.m k * c.lamQ ^ R.n k :=
    (inv_anti₀ (by positivity) (le_max_right (2 * L) (2 / L))).trans
      ((by rw [inv_div] : (2 / L)⁻¹ ≤ L / 2).trans hk.1.le)
  have hinv : (R.σPk k)⁻¹ ^ R.m k * c.lamQ⁻¹ ^ R.n k ≤ K₀ := by
    rw [show (R.σPk k)⁻¹ ^ R.m k * c.lamQ⁻¹ ^ R.n k =
      ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k)⁻¹ by rw [mul_inv, inv_pow, inv_pow]]
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hK₀) hlo
  exact ⟨hlo, hk.2.le.trans (le_max_left _ _), hinv⟩

/-- Quantitative spectral decay inequality (Eq. (8.3), Formalization Notes, Note 3):
`λ_P^{m_k} σ_P^{2 m_k} σ_Q^{2 n_k} ≤ (λ_P^{1/2} σ_P)^{-2(1 + η̃)} ((λ_P^{1/2} σ_P)^η σ_Q)^{2 n_k}`.
-/
theorem lamP_σP_σQ_bound (k : ℕ) :
    c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) ≤
      (c.lamP ^ ((1 : ℝ) / 2) * c.σP) ^
        (-(2 * (1 + Real.log (tauConst c.qCoeffs c.pCoeffs * ξ⁻¹) / Real.log c.σP))) *
      (((c.lamP ^ ((1 : ℝ) / 2) * c.σP) ^ (spectralExponent c.σP c.lamQ) * c.σQ) ^ R.n k) ^ 2 := by
  set a := c.lamP ^ ((1 : ℝ) / 2) * c.σP
  set η := spectralExponent c.σP c.lamQ
  set ηTilde := Real.log (tauConst c.qCoeffs c.pCoeffs * ξ⁻¹) / Real.log c.σP
  have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos c.lamP_pos _) (zero_lt_one.trans c.σP_gt_one)
  have hη_pos : 0 < η := spectralExponent_pos c.σP_gt_one c.lamQ_pos c.lamQ_lt_one
  have ha_lt : a < 1 := by
    have haη_lt : a ^ η < 1 :=
      (lt_mul_of_one_lt_right (Real.rpow_pos_of_pos ha_pos η) c.σQ_gt_one).trans
        c.hSpectral.2.2.2.2.2.2.2
    by_contra hge; push Not at hge
    linarith [Real.one_le_rpow hge hη_pos.le]
  have hrpow : a ^ (R.m k : ℝ) ≤ a ^ ((R.n k : ℝ) * η - (1 + ηTilde)) :=
    Real.rpow_le_rpow_of_exponent_ge ha_pos ha_lt.le (by linarith [(abs_lt.mp (R.hDioph k)).1])
  have hsq : a ^ 2 = c.lamP * c.σP ^ 2 := by
    dsimp [a]; rw [mul_pow, ← Real.rpow_natCast (c.lamP ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul c.lamP_pos.le]; norm_num
  have hlhs : c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) =
      (a ^ (R.m k : ℝ) * c.σQ ^ R.n k) ^ 2 := by
    calc c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k)
        = (c.lamP * c.σP ^ 2) ^ R.m k * (c.σQ ^ R.n k) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (R.n k) 2]
      _ = (a ^ 2) ^ R.m k * (c.σQ ^ R.n k) ^ 2 := by rw [hsq]
      _ = (a ^ (R.m k : ℝ) * c.σQ ^ R.n k) ^ 2 := by
          rw [Real.rpow_natCast, mul_pow (a ^ R.m k), ← pow_mul a 2, ← pow_mul a (R.m k),
            mul_comm 2 (R.m k)]
  have hrhs_base : a ^ ((R.n k : ℝ) * η - (1 + ηTilde)) =
      a ^ (-(1 + ηTilde)) * (a ^ η) ^ R.n k := by
    rw [sub_eq_add_neg, Real.rpow_add ha_pos, mul_comm, mul_comm ((R.n k : ℝ)) η,
      Real.rpow_mul ha_pos.le, Real.rpow_natCast]
  have hrhs : (a ^ (-(1 + ηTilde)) * ((a ^ η) ^ R.n k * c.σQ ^ R.n k)) ^ 2 =
      a ^ (-(2 * (1 + ηTilde))) * ((a ^ η * c.σQ) ^ R.n k) ^ 2 := by
    rw [mul_pow, ← mul_pow (a ^ η) c.σQ (R.n k), ← Real.rpow_natCast (a ^ (-(1 + ηTilde))) 2,
      ← Real.rpow_mul ha_pos.le]; congr 2; ring
  rw [hlhs, ← hrhs]
  have hmul : a ^ (R.m k : ℝ) * c.σQ ^ R.n k ≤
      a ^ (-(1 + ηTilde)) * ((a ^ η) ^ R.n k * c.σQ ^ R.n k) := by
    rw [← mul_assoc, ← hrhs_base]
    exact mul_le_mul_of_nonneg_right hrpow (pow_nonneg (zero_lt_one.trans c.σQ_gt_one).le _)
  exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_pos_of_pos ha_pos _).le
    (pow_nonneg (zero_lt_one.trans c.σQ_gt_one).le _)) hmul 2

/-- Spectral decay `λ_P^{m_k} σ_P^{2 m_k} σ_Q^{2 n_k} → 0` (`e.porto`). -/
theorem lamP_σP_σQ_tendsto_zero :
    Tendsto (fun k ↦ c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k)) atTop (𝓝 0) := by
  set a := c.lamP ^ ((1 : ℝ) / 2) * c.σP
  set η := spectralExponent c.σP c.lamQ
  set C := a ^ (-(2 * (1 + Real.log (tauConst c.qCoeffs c.pCoeffs * ξ⁻¹) / Real.log c.σP)))
  have ht : Tendsto (fun k ↦ C * ((a ^ η * c.σQ) ^ R.n k) ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one c.hSpectral.2.2.2.2.2.2.1.le
      c.hSpectral.2.2.2.2.2.2.2).comp R.hn_top
    simpa only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (h1.pow 2).const_mul C
  exact squeeze_zero
    (fun k ↦ by positivity [c.lamP_pos, zero_lt_one.trans c.σP_gt_one,
      zero_lt_one.trans c.σQ_gt_one]) R.lamP_σP_σQ_bound ht

/-- Scaled spectral decay `λ_P^{m_k} σ_{P,k}^{2 m_k} σ_Q^{2 n_k} → 0`. -/
theorem lamP_σPk_σQ_tendsto_zero :
    Tendsto (fun k ↦ c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k))
      atTop (𝓝 0) := by
  refine squeeze_zero
    (fun k ↦ by positivity [c.lamP_pos, R.σPk_pos k, zero_lt_one.trans c.σQ_gt_one])
    (fun k ↦ ?_) (by simpa using R.lamP_σP_σQ_tendsto_zero.const_mul (c.σP ^ 2))
  have hσPk : (R.σPk k) ^ (2 * R.m k) =
      c.σP ^ (2 * R.m k) * Real.exp (2 * ((R.m k : ℝ) * R.δ k)) := by
    rw [R.σPk_def, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hexp_le : Real.exp (2 * ((R.m k : ℝ) * R.δ k)) ≤ c.σP ^ 2 := by
    calc Real.exp (2 * ((R.m k : ℝ) * R.δ k))
        ≤ Real.exp (2 * Real.log c.σP) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (R.hδ_mul_bound k)).2])
      _ = c.σP ^ 2 := by
          rw [show (2 : ℝ) * Real.log c.σP = ((2 : ℕ) : ℝ) * Real.log c.σP by norm_num,
            Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans c.σP_gt_one)]
  rw [hσPk]
  have hnn : 0 ≤ c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) := by
    positivity [c.lamP_pos, zero_lt_one.trans c.σP_gt_one, zero_lt_one.trans c.σQ_gt_one]
  calc c.lamP ^ R.m k * (c.σP ^ (2 * R.m k) * Real.exp (2 * ((R.m k : ℝ) * R.δ k))) *
        c.σQ ^ (2 * R.n k)
      = Real.exp (2 * ((R.m k : ℝ) * R.δ k)) *
        (c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k)) := by ring
    _ ≤ c.σP ^ 2 * (c.lamP ^ R.m k * c.σP ^ (2 * R.m k) * c.σQ ^ (2 * R.n k)) :=
        mul_le_mul_of_nonneg_right hexp_le hnn

/-- Degree-one spectral decay `λ_P^{m_k} σ_{P,k}^{m_k} σ_Q^{n_k} → 0`. -/
theorem lamP_σPk_σQ_tendsto_zero_deg1 :
    Tendsto (fun k ↦ c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k) atTop (𝓝 0) := by
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦ by
      positivity [c.lamP_pos, R.σPk_pos k, zero_lt_one.trans c.σQ_gt_one])
    ?_ R.lamP_σPk_σQ_tendsto_zero
  filter_upwards [R.eventually_one_lt_σPk] with k hk
  have h1 : (R.σPk k) ^ R.m k ≤ (R.σPk k) ^ (2 * R.m k) := pow_le_pow_right₀ hk.le (by omega)
  have h2 : c.σQ ^ R.n k ≤ c.σQ ^ (2 * R.n k) := pow_le_pow_right₀ c.σQ_gt_one.le (by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg c.lamP_pos.le _)) h2
    (pow_nonneg (zero_lt_one.trans c.σQ_gt_one).le _)
    (mul_nonneg (pow_nonneg c.lamP_pos.le _) (pow_nonneg (R.σPk_pos k).le _))

/-- Spectral decay `λ_P^{m_k} σ_Q^{n_k} → 0`. -/
theorem lamP_σQ_tendsto_zero :
    Tendsto (fun k ↦ c.lamP ^ R.m k * c.σQ ^ R.n k) atTop (𝓝 0) := by
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦ by
      positivity [c.lamP_pos, zero_lt_one.trans c.σQ_gt_one])
    ?_ R.lamP_σPk_σQ_tendsto_zero_deg1
  filter_upwards [R.eventually_one_lt_σPk] with k hk
  have h1 : 1 ≤ (R.σPk k) ^ R.m k := one_le_pow₀ hk.le
  calc c.lamP ^ R.m k * c.σQ ^ R.n k = c.lamP ^ R.m k * 1 * c.σQ ^ R.n k := by ring
    _ ≤ c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg c.lamP_pos.le _))
          (pow_nonneg (zero_lt_one.trans c.σQ_gt_one).le _)

/-- Squared spectral decay `λ_P^{m_k} σ_Q^{2 n_k} → 0`. -/
theorem lamP_σQ_sq_tendsto_zero :
    Tendsto (fun k ↦ c.lamP ^ R.m k * c.σQ ^ (2 * R.n k)) atTop (𝓝 0) := by
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦ by
      positivity [c.lamP_pos, zero_lt_one.trans c.σQ_gt_one])
    ?_ R.lamP_σPk_σQ_tendsto_zero
  filter_upwards [R.eventually_one_lt_σPk] with k hk
  have h1 : 1 ≤ (R.σPk k) ^ (2 * R.m k) := one_le_pow₀ hk.le
  calc c.lamP ^ R.m k * c.σQ ^ (2 * R.n k) = c.lamP ^ R.m k * 1 * c.σQ ^ (2 * R.n k) := by ring
    _ ≤ c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg c.lamP_pos.le _))
          (pow_nonneg (zero_lt_one.trans c.σQ_gt_one).le _)

/-! ### Part 2: Step A — `n_k` Iterations Near `Q` (`e.locdin1bis`) -/

/-- Step **A** coordinate offset `x_k(p) = (x_k, y_k, z_k)` (`e.locdin1bis`) so that
`f_{ῡ_k}^{n_k}(Ψ_k(p)) = chartQ.symm (stepA k p + ptX)`. -/
noncomputable def stepA (k : ℕ) (p : E3) : E3 :=
  vec3
    ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * (R.cQ k * p 0 - R.sQ k * p 2) +
      c.lamQ ^ R.n k * (R.cQ k - R.sQ k))
    ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * p 1)
    ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * (R.sQ k * p 0 + R.cQ k * p 2) +
      c.lamQ ^ R.n k * (R.cQ k + R.sQ k))

lemma stepA_def (k : ℕ) :
    R.stepA k = fun p ↦ vec3 (R.stepA k p 0) (R.stepA k p 1) (R.stepA k p 2) :=
  funext fun _ ↦ (vec3_eta _).symm

@[simp] lemma stepA_apply_zero (k : ℕ) (p : E3) :
    R.stepA k p 0 =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * (R.cQ k * p 0 - R.sQ k * p 2) +
        c.lamQ ^ R.n k * (R.cQ k - R.sQ k) := by rfl

@[simp] lemma stepA_apply_one (k : ℕ) (p : E3) :
    R.stepA k p 1 = (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * p 1 := by rfl

@[simp] lemma stepA_apply_two (k : ℕ) (p : E3) :
    R.stepA k p 2 =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * (R.sQ k * p 0 + R.cQ k * p 2) +
        c.lamQ ^ R.n k * (R.cQ k + R.sQ k) := by rfl

/-- Linear part of the affine Step **A** map `stepA k`. -/
noncomputable def stepALin (k : ℕ) : E3 →L[ℝ] E3 :=
  let a := (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k
  let b := (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k
  linearMap3 (a * R.cQ k) 0 (-a * R.sQ k) 0 b 0 (a * R.sQ k) 0 (a * R.cQ k)

lemma stepALin_def (k : ℕ) : R.stepALin k =
    linearMap3
      ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cQ k) 0
      (-((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k) * R.sQ k)
      0 ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k) 0
      ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sQ k) 0
      ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cQ k) := by rfl

@[simp] lemma stepALin_apply_zero (k : ℕ) (p : E3) :
    R.stepALin k p 0 =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * (R.cQ k * p 0 - R.sQ k * p 2) := by
  simp only [stepALin, linearMap3_apply, vec3_apply_zero]; ring

@[simp] lemma stepALin_apply_one (k : ℕ) (p : E3) :
    R.stepALin k p 1 = (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * p 1 := by
  simp only [stepALin, linearMap3_apply, vec3_apply_one]; ring

@[simp] lemma stepALin_apply_two (k : ℕ) (p : E3) :
    R.stepALin k p 2 =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * (R.sQ k * p 0 + R.cQ k * p 2) := by
  simp only [stepALin, linearMap3_apply, vec3_apply_two]; ring

/-- At the origin, `stepA k 0` equals the reference point `x_k(0) = R.x0 k`. -/
@[simp] lemma stepA_zero (k : ℕ) : R.stepA k 0 = R.x0 k := by
  apply vec3_ext <;> simp [R.x0_def]

/-- Affine decomposition `stepA k p = R.x0 k + R.stepALin k p`. -/
lemma stepA_eq_affine (k : ℕ) (p : E3) : R.stepA k p = R.x0 k + R.stepALin k p := by
  apply vec3_ext <;> simp [R.x0_def] <;> ring

/-- Exact Euclidean norm of the reference point `x_k(0)`. -/
lemma norm_x0 (k : ℕ) : ‖R.x0 k‖ = Real.sqrt 2 * c.lamQ ^ R.n k := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (pow_nonneg c.lamQ_pos.le _)),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_eq_coords3]
  simp only [R.x0_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  nlinarith [R.cQ_sq_add_sQ_sq k]

/-- Eventual operator-norm bound `‖stepALin k‖ ≤ C σ_{P,k}^{-m_k} λ_Q^{n_k} σ_Q^{-n_k}`. -/
theorem norm_stepALin_le :
    ∃ C > 0, ∀ᶠ k in atTop,
      ‖R.stepALin k‖ ≤ C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := by
  obtain ⟨K₀, hK₀, hbd⟩ := R.exists_prod_bounds
  let C := max 1 K₀
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbd] with k hk
  set a := (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k
  set b := (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k
  have ha_nn : 0 ≤ a := by
    positivity [R.σPk_pos k, c.lamQ_pos, zero_lt_one.trans c.σQ_gt_one]
  have hb_nn : 0 ≤ b := by positivity [R.σPk_pos k, zero_lt_one.trans c.σQ_gt_one]
  have hb_le : b ≤ C * a := by
    have hmul : b = ((R.σPk k)⁻¹ ^ R.m k * c.lamQ⁻¹ ^ R.n k) * a := by
      dsimp [a, b]; simp only [two_mul, pow_add, inv_pow]
      field_simp [pow_ne_zero _ c.lamQ_pos.ne', pow_ne_zero _ (R.σPk_pos k).ne',
        pow_ne_zero _ (zero_lt_one.trans c.σQ_gt_one).ne']
    rw [hmul]; exact mul_le_mul_of_nonneg_right (hk.2.2.trans (le_max_right 1 K₀)) ha_nn
  have hCa_nn : 0 ≤ C * a := mul_nonneg hC.le ha_nn
  rw [show C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k = C * a by dsimp [a]; ring]
  refine ContinuousLinearMap.opNorm_le_bound _ hCa_nn fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCa_nn (norm_nonneg v)), mul_pow,
    norm_sq_eq_coords3 (R.stepALin k v), norm_sq_eq_coords3 v]
  simp only [stepALin_apply_zero, stepALin_apply_one, stepALin_apply_two]
  have ha2 : a ^ 2 ≤ (C * a) ^ 2 :=
    pow_le_pow_left₀ ha_nn (le_mul_of_one_le_left ha_nn (le_max_left 1 K₀)) 2
  have hb2 : b ^ 2 ≤ (C * a) ^ 2 := pow_le_pow_left₀ hb_nn hb_le 2
  have h02 : (a * (R.cQ k * v 0 - R.sQ k * v 2)) ^ 2 + (b * v 1) ^ 2 +
      (a * (R.sQ k * v 0 + R.cQ k * v 2)) ^ 2 = a ^ 2 * (v 0 ^ 2 + v 2 ^ 2) + b ^ 2 * v 1 ^ 2 := by
    nlinarith [R.cQ_sq_add_sQ_sq k, mul_pow b (v 1) 2]
  change (a * (R.cQ k * v 0 - R.sQ k * v 2)) ^ 2 + (b * v 1) ^ 2 +
      (a * (R.sQ k * v 0 + R.cQ k * v 2)) ^ 2 ≤ (C * a) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  rw [h02]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Uniform convergence `stepA k p → 0` on every closed ball `closedBall 0 B`. -/
theorem stepA_tendsto_zero_uniform (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B, ‖R.stepA k p‖ < ε := by
  obtain ⟨C, hC, hLin⟩ := R.norm_stepALin_le
  let B' := max B 1
  have hx0 : Tendsto (fun k ↦ ‖R.x0 k‖) atTop (𝓝 0) := by simpa using R.x0_tendsto.norm
  have hcoeff : Tendsto (fun k ↦ C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * B')
      atTop (𝓝 0) := by
    simpa [mul_assoc] using
      (((R.σPk_inv_pow_tendsto.mul R.lamQ_pow_tendsto).mul
        R.σQ_inv_pow_tendsto).const_mul C).mul_const B'
  filter_upwards [hLin, hx0.eventually (Iio_mem_nhds (half_pos hε)),
    hcoeff.eventually (Iio_mem_nhds (half_pos hε))] with k hkL hkx hkc p hp
  have hpB : ‖p‖ ≤ B' := (mem_closedBall_zero_iff.mp hp).trans (le_max_left B 1)
  have hnn : 0 ≤ C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := by
    positivity [hC, R.σPk_pos k, c.lamQ_pos, zero_lt_one.trans c.σQ_gt_one]
  have hmul : ‖R.stepALin k‖ * ‖p‖ ≤
      (C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k) * B' :=
    mul_le_mul hkL hpB (norm_nonneg p) hnn
  rw [R.stepA_eq_affine]
  linarith [norm_add_le (R.x0 k) (R.stepALin k p), ContinuousLinearMap.le_opNorm (R.stepALin k) p]

/-- Exact linear-model formula for `n_k` iterates near `Q` applied to `psiE3 k p`. -/
theorem localLinearQ_iterate_psiE3 (k : ℕ) (p : E3) :
    (localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[R.n k] (R.psiE3 k p) = R.stepA k p + ptX := by
  have hQne : c.σQ ^ R.n k ≠ 0 := pow_ne_zero _ (zero_lt_one.trans c.σQ_gt_one).ne'
  rw [localLinearQ_iterate, localLinearQ_apply]
  have hang : 2 * Real.pi * ((R.n k : ℝ) * (c.φQ + R.betaQ k)) =
      2 * Real.pi * R.n k * (c.φQ + R.betaQ k) := by ring
  rw [hang, ← R.cQ_def k, ← R.sQ_def k]
  apply vec3_ext <;> simp only [PiLp.add_apply, R.psiE3_def, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two, stepA_apply_zero, stepA_apply_one, stepA_apply_two, ptX_zero, ptX_one,
    ptX_two, add_zero, inv_pow, two_mul, pow_add]
  · ring
  · field_simp [hQne]; ring
  · ring

/-- **Step A Orbit Theorem**: for every `B > 0` and `μ : ℝ`, eventually on `closedBall 0 B`,
`f_{ῡ_k(μ)}^{n_k}(Ψ_k(p)) = chartQ.symm (stepA k p + ptX)`. -/
theorem stepA_orbit_eq (B : ℝ) (μ : ℝ) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[R.n k] (R.psiM k p) =
        c.chartQ.symm (R.stepA k p + ptX) := by
  let B' := max B 1
  obtain ⟨W, _, hKW, hev_psi⟩ :=
    R.eventually_psiM_eq_on_nhds_compact (isCompact_closedBall (0 : E3) B)
  let e1 := min (s.r₁InQ - 1) 1; have he1 : 0 < e1 := lt_min (by linarith [s.hr₁InQ]) zero_lt_one
  let e2 := (s.r₂InQ - c.lamQ * Real.sqrt 2) / c.lamQ
  have he2 : 0 < e2 := div_pos (by linarith [s.hr₂InQ]) c.lamQ_pos
  have hε : 0 < min e2 1 := lt_min he2 zero_lt_one
  have hcoeff1 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * B') atTop (𝓝 0) := by
    simpa using (R.σPk_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto).mul_const B'
  have hcoeff2 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * B')
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k)) atTop (𝓝 0) := by
      simpa [two_mul, pow_add] using R.σPk_inv_pow_tendsto.mul R.σPk_inv_pow_tendsto
    simpa using (h1.mul R.σQ_inv_pow_tendsto).mul_const B'
  filter_upwards [hev_psi, hcoeff1.eventually (Iio_mem_nhds (half_pos hε)),
    hcoeff2.eventually (Iio_mem_nhds he1)] with k hk_psi hk1 hk2 p hp
  have hpB : ‖p‖ ≤ B' := (mem_closedBall_zero_iff.mp hp).trans (le_max_left B 1)
  have hQ_pos : 0 < c.σQ := zero_lt_one.trans c.σQ_gt_one
  rw [(hk_psi p (hKW hp)).2, ← R.localLinearQ_iterate_psiE3 k p]
  refine R.family_iterate_chartQ k μ c.φP c.φQ fun j hj ↦ ?_
  set u := (localLinearQ c.lamQ c.σQ (c.φQ + R.betaQ k))^[j] (R.psiE3 k p)
  have hu_eq : u = localLinearQ (c.lamQ ^ j) (c.σQ ^ j) (j * (c.φQ + R.betaQ k)) (R.psiE3 k p) :=
    localLinearQ_iterate _ _ _ j _
  have hy_bound : ∀ t ≤ R.n k,
      |c.σQ ^ t * R.psiE3 k p 1| ≤ 1 + (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * B' := by
    intro t ht
    have hpow : c.σQ ^ t * c.σQ⁻¹ ^ R.n k ≤ 1 := by
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos hQ_pos _), one_mul]
      exact pow_le_pow_right₀ c.σQ_gt_one.le ht
    have hmul : c.σQ ^ t * R.psiE3 k p 1 =
        c.σQ ^ t * c.σQ⁻¹ ^ R.n k +
        (c.σQ ^ t * c.σQ⁻¹ ^ R.n k) * ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * p 1) := by
      simp only [R.psiE3_def, vec3_apply_one, two_mul, pow_add]; ring
    have hnn1 : 0 ≤ c.σQ ^ t * c.σQ⁻¹ ^ R.n k := by positivity
    have hnn2 : 0 ≤ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k := by positivity [R.σPk_pos k]
    rw [hmul]
    calc _ ≤ |c.σQ ^ t * c.σQ⁻¹ ^ R.n k| +
            |(c.σQ ^ t * c.σQ⁻¹ ^ R.n k) * ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * p 1)| :=
          abs_add_le _ _
      _ = c.σQ ^ t * c.σQ⁻¹ ^ R.n k +
            (c.σQ ^ t * c.σQ⁻¹ ^ R.n k) * ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * |p 1|) := by
          rw [abs_of_nonneg hnn1, abs_mul, abs_of_nonneg hnn1, abs_mul, abs_of_nonneg hnn2]
      _ ≤ 1 + 1 * ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * B') := by
          gcongr; exact (coord_abs_le_norm3 p 1).trans hpB
      _ = 1 + (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * B' := by ring
  have hxz0 : ‖vec2 (R.psiE3 k p 0) (R.psiE3 k p 2)‖ ≤ Real.sqrt 2 + min e2 1 := by
    have hdiff : vec2 (R.psiE3 k p 0) (R.psiE3 k p 2) - vec2 1 1 =
        vec2 ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 0)
          ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 2) := by
      ext i; fin_cases i <;> simp [R.psiE3_def, vec2_apply_zero, vec2_apply_one]
    have hnn : 0 ≤ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k := by positivity [R.σPk_pos k]
    have hd_le : ‖vec2 (R.psiE3 k p 0) (R.psiE3 k p 2) - vec2 1 1‖ ≤ min e2 1 := by
      rw [hdiff, ← sq_le_sq₀ (norm_nonneg _) hε.le, norm_vec2_sq]
      have hcoord : ∀ i : Fin 3, |(R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p i| ≤ min e2 1 / 2 := by
        intro i; rw [abs_mul, abs_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left ((coord_abs_le_norm3 p i).trans hpB) hnn).trans hk1.le
      nlinarith [sq_abs ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 0),
        sq_abs ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * p 2),
        pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2,
        pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2]
    have h11 : ‖vec2 1 1‖ = Real.sqrt 2 := by rw [norm_vec2]; norm_num
    have htri := norm_add_le (vec2 1 1) (vec2 (R.psiE3 k p 0) (R.psiE3 k p 2) - vec2 1 1)
    rw [add_sub_cancel, h11] at htri; linarith
  have hxz_u : ‖vec2 (u 0) (u 2)‖ = c.lamQ ^ j * ‖vec2 (R.psiE3 k p 0) (R.psiE3 k p 2)‖ := by
    rw [hu_eq]; exact norm_vec2_localLinearQ _ _ _ (pow_nonneg c.lamQ_pos.le j) _
  have hxz_u_le : ‖vec2 (u 0) (u 2)‖ ≤ Real.sqrt 2 + 1 := by
    rw [hxz_u]
    calc c.lamQ ^ j * ‖vec2 (R.psiE3 k p 0) (R.psiE3 k p 2)‖
        ≤ 1 * (Real.sqrt 2 + min e2 1) :=
          mul_le_mul (pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le) hxz0 (norm_nonneg _) zero_le_one
      _ ≤ Real.sqrt 2 + 1 := by linarith [min_le_right e2 1]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact abs_lt.mp (lt_of_le_of_lt ((abs_le_norm_vec2 (u 0) (u 2)).1.trans hxz_u_le)
        (by linarith))
    · have hu1 : u 1 = c.σQ ^ j * R.psiE3 k p 1 := by rw [hu_eq, localLinearQ_apply]; rfl
      change u 1 ∈ Ioo (-10 : ℝ) 10; rw [hu1]
      exact abs_lt.mp (lt_of_le_of_lt (hy_bound j hj.le)
        (by linarith [hk2, min_le_right (s.r₁InQ - 1) 1]))
    · exact abs_lt.mp (lt_of_le_of_lt ((abs_le_norm_vec2 (u 0) (u 2)).2.trans hxz_u_le)
        (by linarith))
  · have h1 : (localLinearQ c.lamQ c.σQ c.φQ u) 1 = c.σQ ^ (j + 1) * R.psiE3 k p 1 := by
      rw [hu_eq, localLinearQ_apply, localLinearQ_apply]; simp [pow_succ']; ring
    rw [h1]; exact (hy_bound (j + 1) hj).trans (by linarith [hk2, min_le_left (s.r₁InQ - 1) 1])
  · rw [norm_vec2_localLinearQ _ _ _ c.lamQ_pos.le, hxz_u]
    have hlam_nn : 0 ≤ c.lamQ := c.lamQ_pos.le
    have hlam_le : c.lamQ ^ j ≤ 1 := pow_le_one₀ hlam_nn c.lamQ_lt_one.le
    calc c.lamQ * (c.lamQ ^ j * ‖vec2 (R.psiE3 k p 0) (R.psiE3 k p 2)‖)
        ≤ c.lamQ * (1 * (Real.sqrt 2 + min e2 1)) := by gcongr
      _ ≤ c.lamQ * (Real.sqrt 2 + e2) := by rw [one_mul]; gcongr; exact min_le_left e2 1
      _ = s.r₂InQ := by dsimp [e2]; field_simp [c.lamQ_pos.ne']; ring

/-! ### Part 3: Step B — Transition `Q → P` Along `X` (`e.falta`) -/

/-- Exact subtracted higher-order remainder `Ĥ_i(x_k(p)) = H̃_i(x_k(p)) - H̃_i(x_k(0))`
(Eq. (7.8), with Formalization Notes, Note 2 exact subtraction). -/
noncomputable def hatH (k : ℕ) (i : Fin 3) (p : E3) : ℝ :=
  c.Htilde i (R.stepA k p) - c.Htilde i (R.x0 k)

lemma hatH_def (k : ℕ) (i : Fin 3) :
    R.hatH k i = fun p ↦ c.Htilde i (R.stepA k p) - c.Htilde i (R.x0 k) := by rfl

@[simp] lemma hatH_zero (k : ℕ) (i : Fin 3) : R.hatH k i 0 = 0 := by
  simp [hatH]

/-- Step **B** local coordinates `(1 + x̃_k, ỹ_k, z̃_k)` (`e.falta`) in `chartP` after
`f_{ῡ_k}^{N₁}`. -/
noncomputable def stepB (k : ℕ) (p : E3) : E3 :=
  vec3
    (1 + (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
        (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
          c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
      (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.α₂ * p 1 +
      c.Htilde 0 (R.stepA k p))
    ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.β₂ * p 1 +
      (R.σPk k)⁻¹ ^ R.m k * (R.cTilde k + R.sTilde k) + R.hatH k 1 p)
    ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * c.qCoeffs.γ₃ *
        (R.sQ k * p 0 + R.cQ k * p 2) +
      (R.σPk k)⁻¹ ^ R.m k * (R.cTilde k - R.sTilde k) + R.hatH k 2 p)

lemma stepB_def (k : ℕ) :
    R.stepB k = fun p ↦ vec3 (R.stepB k p 0) (R.stepB k p 1) (R.stepB k p 2) :=
  funext fun _ ↦ (vec3_eta _).symm

@[simp] lemma stepB_apply_zero (k : ℕ) (p : E3) :
    R.stepB k p 0 =
      1 + (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
          (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
            c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
        (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.α₂ * p 1 +
        c.Htilde 0 (R.stepA k p) := by rfl

@[simp] lemma stepB_apply_one (k : ℕ) (p : E3) :
    R.stepB k p 1 =
      (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.β₂ * p 1 +
        (R.σPk k)⁻¹ ^ R.m k * (R.cTilde k + R.sTilde k) + R.hatH k 1 p := by rfl

@[simp] lemma stepB_apply_two (k : ℕ) (p : E3) :
    R.stepB k p 2 =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * c.qCoeffs.γ₃ *
          (R.sQ k * p 0 + R.cQ k * p 2) +
        (R.σPk k)⁻¹ ^ R.m k * (R.cTilde k - R.sTilde k) + R.hatH k 2 p := by rfl

/-- Exact algebraic match between the shifted `Q → P` transition and `stepB k p`. -/
theorem chartP_trans1_add_nuBar_eq_stepB {k : ℕ} {p : E3} (hUX : R.stepA k p ∈ c.UX) :
    c.chartP (f^[c.N₁] (c.chartQ.symm (R.stepA k p + ptX))) + R.nuBar k = R.stepB k p := by
  rw [(c.hTrans1 (R.stepA k p) hUX).2]
  apply vec3_ext <;> simp only [PiLp.add_apply, R.nuBar_def, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two, stepA_apply_zero, stepA_apply_one, stepA_apply_two, stepB_apply_zero,
    stepB_apply_one, stepB_apply_two, hatH_def] <;> ring

/-- **Step B Orbit Theorem**: for every `B > 0` and `μ : ℝ`, eventually on `closedBall 0 B`,
`f_{ῡ_k(μ)}^{N₁}(chartQ.symm (stepA k p + ptX)) = chartP.symm (stepB k p)`. -/
theorem stepB_orbit_eq (B : ℝ) (μ : ℝ) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₁] (c.chartQ.symm (R.stepA k p + ptX)) =
        c.chartP.symm (R.stepB k p) := by
  obtain ⟨VX, hVX_sub, hVX_open, hVX_zero, hX_un, hX_sc⟩ := s.exists_nhds_transitionX
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVX_open 0 hVX_zero
  have hnu_norm : Tendsto (fun k ↦ ‖R.nuBar k‖) atTop (𝓝 0) := by simpa using R.nuBar_tendsto.norm
  filter_upwards [R.stepA_tendsto_zero_uniform B hδ,
    hnu_norm.eventually (Iio_mem_nhds s.hδX_pos)] with k hkA hkNu p hp
  have hVX : R.stepA k p ∈ VX := hball (mem_ball_zero_iff.mpr (hkA p hp))
  have hmem_eq : (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₁]
        (c.chartQ.symm (R.stepA k p + ptX)) ∈ c.chartP.source ∧
      c.chartP ((R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₁]
        (c.chartQ.symm (R.stepA k p + ptX))) =
        c.chartP (f^[c.N₁] (c.chartQ.symm (R.stepA k p + ptX))) + R.nuBar k := by
    rw [R.family_def]
    cases hsc : R.scaled
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [paramNu_upsilon] using hX_un (R.upsilon k (μ, c.φP, c.φQ))
        (by simpa only [paramNu_upsilon] using hkNu) (R.stepA k p) hVX
    · simp only [↓reduceIte]
      simpa only [paramNu_upsilon] using hX_sc (R.upsilon k (μ, c.φP, c.φQ))
        (by simpa only [paramNu_upsilon] using hkNu) (R.stepA k p) hVX
  rw [← R.chartP_trans1_add_nuBar_eq_stepB (hVX_sub hVX), ← hmem_eq.2,
    c.chartP.left_inv hmem_eq.1]

/-! ### Part 4: Step C — `m_k` Iterations Near `P` & Lemma 7.1 (`l.pausa`) -/

/-- Step **C** coordinate offset `(x̂_k, ŷ_k, ẑ_k)` (`e.ite3`) so that
`f_{ῡ_k}^{m_k}(chartP.symm (stepB k p)) = chartP.symm (stepC k p + ptY)`. -/
noncomputable def stepC (k : ℕ) (p : E3) : E3 :=
  vec3
    (c.lamP ^ R.m k * R.stepB k p 0)
    ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.β₂ * p 1 -
      c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ *
        (R.sQ k * p 0 + R.cQ k * p 2) +
      (R.σPk k) ^ R.m k * (R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p))
    ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.β₂ * p 1 +
      c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ *
        (R.sQ k * p 0 + R.cQ k * p 2) +
      (R.σPk k) ^ R.m k * (R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p))

lemma stepC_def (k : ℕ) :
    R.stepC k = fun p ↦ vec3 (R.stepC k p 0) (R.stepC k p 1) (R.stepC k p 2) :=
  funext fun _ ↦ (vec3_eta _).symm

@[simp] lemma stepC_apply_zero (k : ℕ) (p : E3) :
    R.stepC k p 0 = c.lamP ^ R.m k * R.stepB k p 0 := by rfl

@[simp] lemma stepC_apply_one (k : ℕ) (p : E3) :
    R.stepC k p 1 =
      (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.β₂ * p 1 -
        c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ *
          (R.sQ k * p 0 + R.cQ k * p 2) +
        (R.σPk k) ^ R.m k * (R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p) := by rfl

@[simp] lemma stepC_apply_two (k : ℕ) (p : E3) :
    R.stepC k p 2 =
      (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.β₂ * p 1 +
        c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ *
          (R.sQ k * p 0 + R.cQ k * p 2) +
        (R.σPk k) ^ R.m k * (R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p) := by rfl

/-- Exact linear-model formula for `m_k` iterates near `P` applied to `stepB k p`. -/
theorem localLinearP_iterate_stepB (k : ℕ) (p : E3) :
    (localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[R.m k] (R.stepB k p) =
      R.stepC k p + ptY := by
  have hPne : (R.σPk k) ^ R.m k ≠ 0 := pow_ne_zero _ (R.σPk_pos k).ne'
  have hQne : c.σQ ^ R.n k ≠ 0 := pow_ne_zero _ (zero_lt_one.trans c.σQ_gt_one).ne'
  have hcs : R.cTilde k ^ 2 + R.sTilde k ^ 2 = 1 := R.cTilde_sq_add_sTilde_sq k
  rw [localLinearP_iterate, localLinearP_apply]
  have hang : 2 * Real.pi * ((R.m k : ℝ) * (c.φP + R.alphaP k)) =
      2 * Real.pi * R.m k * (c.φP + R.alphaP k) := by ring
  rw [hang, ← R.cTilde_def k, ← R.sTilde_def k]
  apply vec3_ext <;> simp only [PiLp.add_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    stepB_apply_one, stepB_apply_two, stepC_apply_zero, stepC_apply_one, stepC_apply_two,
    ptY_zero, ptY_one, ptY_two, add_zero, inv_pow, two_mul, pow_add]
  · field_simp [hPne, hQne]
    linear_combination (R.σPk k ^ R.m k * c.σQ ^ R.n k) * hcs
  · field_simp [hPne, hQne]
    linear_combination (R.σPk k ^ R.m k * c.σQ ^ R.n k) * hcs

/-- Mean-value bound on the subtracted remainder `Ĥ_i(x_k(p))` (`e.symbolnewhightter`), valid for
all `C^r` cycles with `r ≥ 2`. -/
theorem hatH_bound_on_ball (hr : 2 ≤ r) (B : ℝ) :
    ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B, ∀ i : Fin 3,
      |R.hatH k i p| ≤ C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k := by
  have h2le : (2 : WithTop ℕ∞) ≤ (r : ℕ∞) := WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hr)
  have hbd_i : ∀ i : Fin 3, ∃ δ > 0, ∃ M > 0, closedBall (0 : E3) δ ⊆ c.UX ∧
      ∀ u ∈ closedBall (0 : E3) δ, ‖fderiv ℝ (c.Htilde i) u‖ ≤ M * ‖u‖ := fun i ↦
    c2_fderiv_linear_bound c.hUX_open c.hUX_zero
      ((c.hHtilde_smooth i).of_le h2le) (c.hHtilde_ord i).2
  obtain ⟨δ₀, hδ₀, M₀, hM₀, hsub₀, hfd₀⟩ := hbd_i 0
  obtain ⟨δ₁, hδ₁, M₁, hM₁, _, hfd₁⟩ := hbd_i 1
  obtain ⟨δ₂, hδ₂, M₂, hM₂, _, hfd₂⟩ := hbd_i 2
  let δ := min δ₀ (min δ₁ δ₂); let M := max M₀ (max M₁ M₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hM : 0 < M := lt_of_lt_of_le hM₀ (le_max_left _ _)
  have hsub : closedBall (0 : E3) δ ⊆ c.UX :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₀
  have hfd : ∀ i : Fin 3, ∀ u ∈ closedBall (0 : E3) δ, ‖fderiv ℝ (c.Htilde i) u‖ ≤ M * ‖u‖ := by
    intro i u hu; fin_cases i
    · exact (hfd₀ u (closedBall_subset_closedBall (min_le_left _ _) hu)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
    · exact (hfd₁ u (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
        hu)).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg u))
    · exact (hfd₂ u (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
        hu)).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg u))
  obtain ⟨C₁, hC₁, hLin⟩ := R.norm_stepALin_le
  let B' := max B 1; have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let C₂ := Real.sqrt 2 + C₁ * B'
  have hC₂ : 0 < C₂ := add_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos hC₁ hB')
  let C := M * C₂ * C₁ * B'
  have hlamC₂ : Tendsto (fun k ↦ C₂ * c.lamQ ^ R.n k) atTop (𝓝 0) := by
    simpa using R.lamQ_pow_tendsto.const_mul C₂
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hLin, R.eventually_one_lt_σPk, hlamC₂.eventually (Iio_mem_nhds hδ)] with
    k hkL hkσ hkδ p hp i
  have hpB : ‖p‖ ≤ B' := (mem_closedBall_zero_iff.mp hp).trans (le_max_left B 1)
  have hinv_le : (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k ≤ 1 := by
    have h1 : (R.σPk k)⁻¹ ^ R.m k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (R.σPk_pos k).le) ((inv_le_one₀ (R.σPk_pos k)).mpr hkσ.le)
    have h2 : c.σQ⁻¹ ^ R.n k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le)
        ((inv_le_one₀ (zero_lt_one.trans c.σQ_gt_one)).mpr c.σQ_gt_one.le)
    calc (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity [zero_lt_one.trans c.σQ_gt_one]) zero_le_one
      _ = 1 := one_mul 1
  have hLin_le : ‖R.stepALin k‖ ≤ C₁ * c.lamQ ^ R.n k := by
    calc ‖R.stepALin k‖ ≤ C₁ * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := hkL
      _ = (C₁ * c.lamQ ^ R.n k) * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by ring
      _ ≤ (C₁ * c.lamQ ^ R.n k) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hC₁.le (pow_nonneg c.lamQ_pos.le _))
      _ = C₁ * c.lamQ ^ R.n k := mul_one _
  let rk := C₂ * c.lamQ ^ R.n k
  have hrk_nn : 0 ≤ rk := mul_nonneg hC₂.le (pow_nonneg c.lamQ_pos.le _)
  have hx0_mem : R.x0 k ∈ closedBall (0 : E3) rk := by
    rw [mem_closedBall_zero_iff, R.norm_x0]; dsimp [rk, C₂]
    nlinarith [pow_nonneg c.lamQ_pos.le (R.n k), mul_nonneg hC₁.le hB'.le]
  have hA_mem : R.stepA k p ∈ closedBall (0 : E3) rk := by
    rw [mem_closedBall_zero_iff, R.stepA_eq_affine]
    have h1 := norm_add_le (R.x0 k) (R.stepALin k p)
    have h2 := ContinuousLinearMap.le_opNorm (R.stepALin k) p
    have h3 : ‖R.stepALin k‖ * ‖p‖ ≤ (C₁ * c.lamQ ^ R.n k) * B' :=
      mul_le_mul hLin_le hpB (norm_nonneg p) (mul_nonneg hC₁.le (pow_nonneg c.lamQ_pos.le _))
    rw [R.norm_x0] at h1; dsimp [rk, C₂]; linarith
  have hdiff : ∀ u ∈ closedBall (0 : E3) rk, DifferentiableAt ℝ (c.Htilde i) u := fun u hu ↦
    ((c.hHtilde_smooth i).contDiffAt (c.hUX_open.mem_nhds
      (hsub (closedBall_subset_closedBall hkδ.le hu)))).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun u hu ↦ (hfd i u (closedBall_subset_closedBall hkδ.le hu)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hM.le))
    (convex_closedBall 0 rk) hx0_mem hA_mem
  have hsub_eq : R.stepA k p - R.x0 k = R.stepALin k p := by
    rw [R.stepA_eq_affine, add_sub_cancel_left]
  have hnn_L : 0 ≤ C₁ * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := by
    positivity [hC₁, R.σPk_pos k, c.lamQ_pos, zero_lt_one.trans c.σQ_gt_one]
  rw [hatH, ← Real.norm_eq_abs]
  calc ‖c.Htilde i (R.stepA k p) - c.Htilde i (R.x0 k)‖
      ≤ (M * rk) * ‖R.stepALin k p‖ := hsub_eq ▸ hmvt
    _ ≤ (M * rk) * (‖R.stepALin k‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (mul_nonneg hM.le hrk_nn)
    _ ≤ (M * rk) * ((C₁ * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k) * B') :=
        mul_le_mul_of_nonneg_left (mul_le_mul hkL hpB (norm_nonneg p) hnn_L)
          (mul_nonneg hM.le hrk_nn)
    _ = C * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k := by
        dsimp [C, rk]; rw [two_mul, pow_add]; ring

private lemma stepB_zero_tendsto_one_uniform (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B, |R.stepB k p 0 - 1| < ε := by
  let B' := max B 1
  obtain ⟨δ, hδ, hH⟩ := Metric.continuousAt_iff.mp
    ((c.hHtilde_smooth 0).continuousOn.continuousAt (c.hUX_open.mem_nhds c.hUX_zero))
    (ε / 3) (by positivity)
  have h1 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
      ((|c.qCoeffs.α₁| + |c.qCoeffs.α₃|) * (2 * B'))) atTop (𝓝 0) := by
    simpa [mul_assoc] using ((R.σPk_inv_pow_tendsto.mul R.lamQ_pow_tendsto).mul
      R.σQ_inv_pow_tendsto).mul_const ((|c.qCoeffs.α₁| + |c.qCoeffs.α₃|) * (2 * B'))
  have h2 : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k *
      (|c.qCoeffs.α₂| * B')) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (R.σPk k)⁻¹ ^ (2 * R.m k)) atTop (𝓝 0) := by
      simpa [two_mul, pow_add] using R.σPk_inv_pow_tendsto.mul R.σPk_inv_pow_tendsto
    simpa [mul_assoc] using (hsq.mul R.σQ_inv_pow_tendsto).mul_const (|c.qCoeffs.α₂| * B')
  filter_upwards [R.stepA_tendsto_zero_uniform B hδ,
    h1.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    h2.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))] with k hkA hk1 hk2 p hp
  have hpB : ‖p‖ ≤ B' := (mem_closedBall_zero_iff.mp hp).trans (le_max_left B 1)
  have hHval : |c.Htilde 0 (R.stepA k p)| < ε / 3 := by
    simpa [(c.hHtilde_ord 0).1, Real.dist_eq] using
      hH (by simpa [dist_zero_right] using hkA p hp)
  have hnn1 : 0 ≤ (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := by
    positivity [R.σPk_pos k, c.lamQ_pos, zero_lt_one.trans c.σQ_gt_one]
  have hnn2 : 0 ≤ (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k := by
    positivity [R.σPk_pos k, zero_lt_one.trans c.σQ_gt_one]
  obtain ⟨hu1, hu2⟩ := R.abs_rotQ_le k hpB
  have ht1 : |(R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
      (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
        c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2))| < ε / 3 := by
    rw [abs_mul, abs_of_nonneg hnn1]
    have hin : |c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
        c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)| ≤
        (|c.qCoeffs.α₁| + |c.qCoeffs.α₃|) * (2 * B') := by
      have htri := abs_add_le (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2))
        (c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2))
      rw [abs_mul, abs_mul] at htri
      nlinarith [mul_le_mul_of_nonneg_left hu1 (abs_nonneg c.qCoeffs.α₁),
        mul_le_mul_of_nonneg_left hu2 (abs_nonneg c.qCoeffs.α₃)]
    exact (mul_le_mul_of_nonneg_left hin hnn1).trans_lt hk1
  have ht2 : |(R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.α₂ * p 1| < ε / 3 := by
    rw [mul_assoc _ c.qCoeffs.α₂, abs_mul, abs_of_nonneg hnn2, abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((coord_abs_le_norm3 p 1).trans hpB) (abs_nonneg _)) hnn2).trans_lt
      hk2
  rw [show R.stepB k p 0 - 1 =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
        (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
          c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
      (R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.α₂ * p 1 +
      c.Htilde 0 (R.stepA k p) by simp only [stepB_apply_zero]; ring]
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_lt (by linarith)

/-- **Lemma 7.1 (`l.pausa`)**: on every closed ball `closedBall 0 B` (hence on every compact
`K ⊆ ℝ³`), assuming `r ≥ 2`, `x̂_k = O(λ_P^{m_k})`, `ŷ_k = O(σ_{P,k}^{-m_k} σ_Q^{-n_k})`, and
`ẑ_k = O(σ_{P,k}^{-m_k} σ_Q^{-n_k})`. -/
theorem lemma_pausa (hr : 2 ≤ r) (B : ℝ) :
    ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      |R.stepC k p 0| ≤ C * c.lamP ^ R.m k ∧
      |R.stepC k p 1| ≤ C * (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k ∧
      |R.stepC k p 2| ≤ C * (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k := by
  obtain ⟨K₀, hK₀, hprod⟩ := R.exists_prod_bounds
  obtain ⟨C_H, hCH, hhatH⟩ := R.hatH_bound_on_ball hr B
  let B' := max B 1
  let C := max 2 (|c.qCoeffs.β₂| * B' + K₀ * |c.qCoeffs.γ₃| * (2 * B') + 2 * C_H * K₀)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  filter_upwards [R.stepB_zero_tendsto_one_uniform B zero_lt_one, hprod, hhatH] with
    k hkB hkP hkH p hp
  have hpB : ‖p‖ ≤ B' := (mem_closedBall_zero_iff.mp hp).trans (le_max_left B 1)
  have hPpos : 0 < (R.σPk k) ^ R.m k := pow_pos (R.σPk_pos k) _
  have hQinv_nn : 0 ≤ c.σQ⁻¹ ^ R.n k := by positivity [zero_lt_one.trans c.σQ_gt_one]
  have hlamQ_nn : 0 ≤ c.lamQ ^ R.n k := pow_nonneg c.lamQ_pos.le _
  have hnn : 0 ≤ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k := by
    positivity [R.σPk_pos k, zero_lt_one.trans c.σQ_gt_one]
  have hlamQ_le : c.lamQ ^ R.n k ≤ K₀ * (R.σPk k)⁻¹ ^ R.m k := by
    rw [show c.lamQ ^ R.n k = ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k) * (R.σPk k)⁻¹ ^ R.m k by
      rw [inv_pow]; field_simp [hPpos.ne']]
    exact mul_le_mul_of_nonneg_right hkP.2.1 (pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _)
  have hu2 : |R.sQ k * p 0 + R.cQ k * p 2| ≤ 2 * B' := (R.abs_rotQ_le k hpB).2
  have hH_scaled : ∀ i : Fin 3,
      (R.σPk k) ^ R.m k * |R.hatH k i p| ≤ C_H * K₀ * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by
    intro i
    have hlam1 : c.lamQ ^ R.n k ≤ 1 := pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le
    calc (R.σPk k) ^ R.m k * |R.hatH k i p|
        ≤ (R.σPk k) ^ R.m k *
          (C_H * (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k) :=
          mul_le_mul_of_nonneg_left (hkH p hp i) hPpos.le
      _ = C_H * c.lamQ ^ R.n k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := by
          rw [two_mul, pow_add, inv_pow]; field_simp [hPpos.ne']
      _ ≤ C_H * 1 * (K₀ * (R.σPk k)⁻¹ ^ R.m k) * c.σQ⁻¹ ^ R.n k := by gcongr
      _ = C_H * K₀ * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by ring
  have h12 : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |(R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * a * c.qCoeffs.β₂ * p 1| +
        |c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)| +
        |(R.σPk k) ^ R.m k * (a * R.hatH k 1 p)| +
        |(R.σPk k) ^ R.m k * (b * R.hatH k 2 p)| ≤
        C * (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k := by
    intro a b ha hb
    have t1 : |(R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * a * c.qCoeffs.β₂ * p 1| ≤
        (|c.qCoeffs.β₂| * B') * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by
      have heq : |(R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * a * c.qCoeffs.β₂ * p 1| =
          (|a| * |c.qCoeffs.β₂| * |p 1|) * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by
        simp only [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _),
          abs_of_nonneg hQinv_nn]; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ hnn
      have hp1 : |p 1| ≤ B' := (coord_abs_le_norm3 p 1).trans hpB
      calc |a| * |c.qCoeffs.β₂| * |p 1| ≤ 1 * |c.qCoeffs.β₂| * B' := by gcongr
        _ = |c.qCoeffs.β₂| * B' := by ring
    have t2 : |c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b * c.qCoeffs.γ₃ *
        (R.sQ k * p 0 + R.cQ k * p 2)| ≤
        (K₀ * |c.qCoeffs.γ₃| * (2 * B')) * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by
      have heq : |c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b * c.qCoeffs.γ₃ *
          (R.sQ k * p 0 + R.cQ k * p 2)| =
          c.lamQ ^ R.n k * (|b| * |c.qCoeffs.γ₃| * |R.sQ k * p 0 + R.cQ k * p 2|) *
            c.σQ⁻¹ ^ R.n k := by
        simp only [abs_mul, abs_of_nonneg hlamQ_nn, abs_of_nonneg hQinv_nn]; ring
      rw [heq]
      have hKnn : 0 ≤ K₀ * (R.σPk k)⁻¹ ^ R.m k := by positivity [R.σPk_pos k]
      calc c.lamQ ^ R.n k * (|b| * |c.qCoeffs.γ₃| * |R.sQ k * p 0 + R.cQ k * p 2|) *
            c.σQ⁻¹ ^ R.n k
          ≤ (K₀ * (R.σPk k)⁻¹ ^ R.m k) * (1 * |c.qCoeffs.γ₃| * (2 * B')) * c.σQ⁻¹ ^ R.n k := by
            gcongr
        _ = (K₀ * |c.qCoeffs.γ₃| * (2 * B')) * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by ring
    have t3 : |(R.σPk k) ^ R.m k * (a * R.hatH k 1 p)| ≤
        C_H * K₀ * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hPpos.le]
      exact (mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        hPpos.le).trans (hH_scaled 1)
    have t4 : |(R.σPk k) ^ R.m k * (b * R.hatH k 2 p)| ≤
        C_H * K₀ * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hPpos.le]
      exact (mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        hPpos.le).trans (hH_scaled 2)
    have hsum : (|c.qCoeffs.β₂| * B' + K₀ * |c.qCoeffs.γ₃| * (2 * B') + 2 * C_H * K₀) *
        ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) ≤ C * (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k := by
      rw [mul_assoc C]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
    linarith
  have habs_sub_add : ∀ x y z w : ℝ, |x - y + (z - w)| ≤ |x| + |y| + |z| + |w| := fun x y z w ↦ by
    linarith [abs_add_le (x - y) (z - w), abs_sub x y, abs_sub z w]
  have habs_add_add : ∀ x y z w : ℝ, |x + y + (z + w)| ≤ |x| + |y| + |z| + |w| := fun x y z w ↦ by
    linarith [abs_add_le (x + y) (z + w), abs_add_le x y, abs_add_le z w]
  refine ⟨?_, ?_, ?_⟩
  · rw [stepC_apply_zero, abs_mul, abs_of_nonneg (pow_nonneg c.lamP_pos.le _), mul_comm]
    have hB2 : |R.stepB k p 0| ≤ 2 := by
      rcases abs_lt.mp (hkB p hp) with ⟨h1, h2⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right (hB2.trans (le_max_left _ _)) (pow_nonneg c.lamP_pos.le _)
  · rw [stepC_apply_one, mul_sub]
    exact (habs_sub_add _ _ _ _).trans
      (h12 (R.cTilde k) (R.sTilde k) (R.abs_cTilde_le_one k) (R.abs_sTilde_le_one k))
  · rw [stepC_apply_two, mul_add ((R.σPk k) ^ R.m k)]
    exact (habs_add_add _ _ _ _).trans
      (h12 (R.sTilde k) (R.cTilde k) (R.abs_sTilde_le_one k) (R.abs_cTilde_le_one k))

/-- Uniform convergence `stepC k p → 0` on every closed ball `closedBall 0 B` (assuming `r ≥ 2`). -/
theorem stepC_tendsto_zero_uniform (hr : 2 ≤ r) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B, ‖R.stepC k p‖ < ε := by
  obtain ⟨C, _, hpausa⟩ := R.lemma_pausa hr B
  have ht0 : Tendsto (fun k ↦ C * c.lamP ^ R.m k) atTop (𝓝 0) := by
    simpa using R.lamP_pow_tendsto.const_mul C
  have ht1 : Tendsto (fun k ↦ C * (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) atTop (𝓝 0) := by
    simpa [mul_assoc] using (R.σPk_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto).const_mul C
  filter_upwards [hpausa, ht0.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    ht1.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))] with k hkp hk0 hk1 p hp
  obtain ⟨h0, h1, h2⟩ := hkp p hp
  have hd0 : |R.stepC k p 0| < ε / 3 := h0.trans_lt hk0
  have hd1 : |R.stepC k p 1| < ε / 3 := h1.trans_lt hk1
  have hd2 : |R.stepC k p 2| < ε / 3 := h2.trans_lt hk1
  nlinarith [norm_sq_eq_coords3 (R.stepC k p), norm_nonneg (R.stepC k p),
    sq_abs (R.stepC k p 0), sq_abs (R.stepC k p 1), sq_abs (R.stepC k p 2),
    pow_le_pow_left₀ (abs_nonneg _) hd0.le 2, pow_le_pow_left₀ (abs_nonneg _) hd1.le 2,
    pow_le_pow_left₀ (abs_nonneg _) hd2.le 2]

/-- **Step C Orbit Theorem**: assuming `r ≥ 2`, for every `B > 0` and `μ : ℝ`, eventually on
`closedBall 0 B`, `f_{ῡ_k(μ)}^{m_k}(chartP.symm (stepB k p)) = chartP.symm (stepC k p + ptY)`. -/
theorem stepC_orbit_eq (hr : 2 ≤ r) (B : ℝ) (μ : ℝ) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[R.m k] (c.chartP.symm (R.stepB k p)) =
        c.chartP.symm (R.stepC k p + ptY) := by
  let e1 := min ((s.r₁InP - c.lamP) / c.lamP) 1
  have he1 : 0 < e1 := lt_min (div_pos (by linarith [s.hr₁InP]) c.lamP_pos) zero_lt_one
  let mid := (Real.sqrt 2 + s.r₂InP) / 2
  have hmid : Real.sqrt 2 < mid := by dsimp [mid]; linarith [s.hr₂InP]
  have hmid_lt : mid < s.r₂InP := by dsimp [mid]; linarith [s.hr₂InP]
  have hmid_pos : 0 < mid := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hmid
  let e2 := min (mid - Real.sqrt 2) 1
  have he2 : 0 < e2 := lt_min (by linarith) zero_lt_one
  have hexp_inv : Tendsto (fun k ↦ (Real.exp (R.δ k))⁻¹) atTop (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp R.hδ_tendsto).inv₀ (by norm_num)
  have hδ_norm : Tendsto (fun k ↦ |R.δ k|) atTop (𝓝 0) := by simpa using R.hδ_tendsto.abs
  filter_upwards [R.eventually_one_lt_σPk, hδ_norm.eventually (Iio_mem_nhds s.hδScale_pos),
    R.stepB_zero_tendsto_one_uniform B he1, R.stepC_tendsto_zero_uniform hr B he2,
    hexp_inv.eventually (Iio_mem_nhds ((one_lt_div hmid_pos).mpr hmid_lt))] with
    k hkσ hkδ hkB hkC hkexp p hp
  rw [← R.localLinearP_iterate_stepB k p]
  refine R.family_iterate_chartP k μ c.φP c.φQ hkδ fun j hj ↦ ?_
  set u := (localLinearP c.lamP (R.σPk k) (c.φP + R.alphaP k))^[j] (R.stepB k p)
  have hu_eq : u =
      localLinearP (c.lamP ^ j) ((R.σPk k) ^ j) (j * (c.φP + R.alphaP k)) (R.stepB k p) :=
    localLinearP_iterate _ _ _ j _
  have hB0_le : |R.stepB k p 0| ≤ 1 + e1 := by
    rcases abs_lt.mp (hkB p hp) with ⟨h1, h2⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC_vec : ‖vec2 (R.stepC k p 1 + 1) (R.stepC k p 2 + 1)‖ ≤ mid := by
    have hdiff : vec2 (R.stepC k p 1 + 1) (R.stepC k p 2 + 1) - vec2 1 1 =
        vec2 (R.stepC k p 1) (R.stepC k p 2) := by
      ext i; fin_cases i <;> simp [vec2_apply_zero, vec2_apply_one]
    have hd_le : ‖vec2 (R.stepC k p 1) (R.stepC k p 2)‖ ≤ ‖R.stepC k p‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sq, norm_sq_eq_coords3]
      nlinarith [sq_nonneg (R.stepC k p 0)]
    have htri := norm_add_le (vec2 1 1) (vec2 (R.stepC k p 1 + 1) (R.stepC k p 2 + 1) - vec2 1 1)
    rw [add_sub_cancel, hdiff, show ‖vec2 1 1‖ = Real.sqrt 2 by rw [norm_vec2]; norm_num] at htri
    linarith [hkC p hp, min_le_left (mid - Real.sqrt 2) 1]
  have hB12 : (R.σPk k) ^ R.m k * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖ =
      ‖vec2 (R.stepC k p 1 + 1) (R.stepC k p 2 + 1)‖ := by
    have hmk := R.localLinearP_iterate_stepB k p
    rw [localLinearP_iterate] at hmk
    have h1 := congrArg (fun v : E3 ↦ v 1) hmk
    have h2 := congrArg (fun v : E3 ↦ v 2) hmk
    simp only [PiLp.add_apply, ptY_one, ptY_two] at h1 h2
    rw [← h1, ← h2]
    exact (norm_vec2_localLinearP _ _ _ (pow_nonneg (R.σPk_pos k).le _) _).symm
  have hu12 : ‖vec2 (u 1) (u 2)‖ = (R.σPk k) ^ j * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖ := by
    rw [hu_eq]; exact norm_vec2_localLinearP _ _ _ (pow_nonneg (R.σPk_pos k).le _) _
  have hu12_le : ‖vec2 (u 1) (u 2)‖ ≤ mid := by
    rw [hu12]
    calc (R.σPk k) ^ j * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖
        ≤ (R.σPk k) ^ R.m k * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hkσ.le hj.le) (norm_nonneg _)
      _ = ‖vec2 (R.stepC k p 1 + 1) (R.stepC k p 2 + 1)‖ := hB12
      _ ≤ mid := hC_vec
  have hmid_lt9 : mid < 9 := by
    have : Real.sqrt 2 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [mid]; linarith [s.hr₂P, s.hr₂OutP]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · have hu0 : |u 0| ≤ 2 := by
        rw [hu_eq, localLinearP_apply, vec3_apply_zero, abs_mul,
          abs_of_nonneg (pow_nonneg c.lamP_pos.le _)]
        calc c.lamP ^ j * |R.stepB k p 0| ≤ 1 * (1 + e1) :=
              mul_le_mul (pow_le_one₀ c.lamP_pos.le c.lamP_lt_one.le) hB0_le (abs_nonneg _)
                zero_le_one
          _ ≤ 2 := by linarith [min_le_right ((s.r₁InP - c.lamP) / c.lamP) 1]
      exact abs_lt.mp (lt_of_le_of_lt hu0 (by norm_num))
    · exact abs_lt.mp (lt_of_le_of_lt ((abs_le_norm_vec2 (u 1) (u 2)).1.trans hu12_le)
        (by linarith))
    · exact abs_lt.mp (lt_of_le_of_lt ((abs_le_norm_vec2 (u 1) (u 2)).2.trans hu12_le)
        (by linarith))
  · have h0 : (localLinearP c.lamP c.σP c.φP u) 0 = c.lamP ^ (j + 1) * R.stepB k p 0 := by
      rw [hu_eq, localLinearP_apply, localLinearP_apply]; simp [pow_succ']; ring
    rw [h0, abs_mul, abs_of_nonneg (pow_nonneg c.lamP_pos.le _)]
    have hpow : c.lamP ^ (j + 1) ≤ c.lamP := by
      rw [pow_succ']
      exact mul_le_of_le_one_right c.lamP_pos.le (pow_le_one₀ c.lamP_pos.le c.lamP_lt_one.le)
    calc c.lamP ^ (j + 1) * |R.stepB k p 0|
        ≤ c.lamP * (1 + (s.r₁InP - c.lamP) / c.lamP) :=
          mul_le_mul hpow (hB0_le.trans (by linarith [min_le_left ((s.r₁InP - c.lamP) / c.lamP) 1]))
            (abs_nonneg _) c.lamP_pos.le
      _ = s.r₁InP := by field_simp [c.lamP_pos.ne']; ring
  · rw [norm_vec2_localLinearP _ _ _ (zero_lt_one.trans c.σP_gt_one).le, hu12]
    have hratio_eq : c.σP * (R.σPk k) ^ j = (Real.exp (R.δ k))⁻¹ * (R.σPk k) ^ (j + 1) := by
      rw [pow_succ', R.σPk_def]; field_simp [(Real.exp_pos (R.δ k)).ne']
    have hdiv_nn : 0 ≤ s.r₂InP / mid := div_nonneg s.r₂InP_pos.le hmid_pos.le
    calc c.σP * ((R.σPk k) ^ j * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖)
        = (Real.exp (R.δ k))⁻¹ * ((R.σPk k) ^ (j + 1) * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖) :=
          by rw [← mul_assoc, hratio_eq, mul_assoc]
      _ ≤ (Real.exp (R.δ k))⁻¹ * ((R.σPk k) ^ R.m k * ‖vec2 (R.stepB k p 1) (R.stepB k p 2)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hkσ.le hj) (norm_nonneg _))
            (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (Real.exp (R.δ k))⁻¹ * ‖vec2 (R.stepC k p 1 + 1) (R.stepC k p 2 + 1)‖ := by rw [hB12]
      _ ≤ (s.r₂InP / mid) * mid := by gcongr
      _ = s.r₂InP := div_mul_cancel₀ _ hmid_pos.ne'

/-! ### Part 5: Step D, Renormalised Return Map `breveMap`, and `leadingMap + hotMap` -/

/-- Step **D** local coordinates `(1 + ẍ_k, ÿ_k, 1 + z̈_k)` (`e.ddotk`) in `chartQ` after
`f_{ῡ_k(μ)}^{N₂}`. -/
noncomputable def stepD (k : ℕ) (μ : ℝ) (p : E3) : E3 :=
  transition2Map c.pCoeffs c.Hmap (R.stepC k p + ptY) +
    if R.scaled then paramMuYZ (R.upsilon k (μ, c.φP, c.φQ)) else R.muBar k μ

lemma stepD_def (k : ℕ) (μ : ℝ) : R.stepD k μ = fun p ↦
    transition2Map c.pCoeffs c.Hmap (R.stepC k p + ptY) +
      if R.scaled then paramMuYZ (R.upsilon k (μ, c.φP, c.φQ)) else R.muBar k μ := by rfl

/-- Exact chart-renormalised return map `Ψ_k⁻¹ ∘ ℛ_k(f_{ῡ_k(μ)}) ∘ Ψ_k` (`e.finalbreve1`–
`e.finalbreve3`). -/
noncomputable def breveMap (k : ℕ) (μ : ℝ) (p : E3) : E3 :=
  R.psiE3Inv k (R.stepD k μ p)

lemma breveMap_def (k : ℕ) (μ : ℝ) : R.breveMap k μ = fun p ↦ R.psiE3Inv k (R.stepD k μ p) := by
  rfl

/-- Leading polynomial part `X̆'_k(p)` of the renormalised return map (Section 8, `e.finalbreve1`–
`e.finalbreve3` minus higher-order terms). -/
noncomputable def leadingMap (k : ℕ) (μ : ℝ) (p : E3) : E3 :=
  vec3
    (c.pCoeffs.a₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
        (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
          c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
      c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k * c.qCoeffs.α₂ * p 1 +
      (R.cTilde k * c.pCoeffs.a₂ + R.sTilde k * c.pCoeffs.a₃) * c.qCoeffs.β₂ * p 1 +
      (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
        (R.cTilde k * c.pCoeffs.a₃ - R.sTilde k * c.pCoeffs.a₂) * (R.sQ k * p 0 + R.cQ k * p 2))
    (μ +
      c.pCoeffs.b₁ * c.lamP ^ R.m k * c.σQ ^ R.n k * c.qCoeffs.α₂ * p 1 +
      c.pCoeffs.b₁ * c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.σQ ^ R.n k *
        (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
          c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
      (R.cTilde k ^ 2 * c.pCoeffs.b₂ + R.sTilde k ^ 2 * c.pCoeffs.b₃ +
        R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.β₂ ^ 2 * p 1 ^ 2 +
      (R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k) *
        (R.sTilde k ^ 2 * c.pCoeffs.b₂ + R.cTilde k ^ 2 * c.pCoeffs.b₃ -
          R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.γ₃ ^ 2 *
        (R.sQ k * p 0 + R.cQ k * p 2) ^ 2 +
      (R.σPk k) ^ R.m k * c.lamQ ^ R.n k *
        (2 * R.cTilde k * R.sTilde k * (c.pCoeffs.b₃ - c.pCoeffs.b₂) +
          (R.cTilde k ^ 2 - R.sTilde k ^ 2) * c.pCoeffs.b₄) * c.qCoeffs.β₂ * c.qCoeffs.γ₃ *
        (R.sQ k * p 0 * p 1 + R.cQ k * p 1 * p 2))
    (c.pCoeffs.c₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
        (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
          c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
      c.pCoeffs.c₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k * c.qCoeffs.α₂ * p 1 +
      (R.cTilde k * c.pCoeffs.c₂ + R.sTilde k * c.pCoeffs.c₃) * c.qCoeffs.β₂ * p 1 +
      (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
        (R.cTilde k * c.pCoeffs.c₃ - R.sTilde k * c.pCoeffs.c₂) * (R.sQ k * p 0 + R.cQ k * p 2))

@[simp] lemma leadingMap_apply_zero (k : ℕ) (μ : ℝ) (p : E3) :
    R.leadingMap k μ p 0 =
      c.pCoeffs.a₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
          (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
            c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
        c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k * c.qCoeffs.α₂ * p 1 +
        (R.cTilde k * c.pCoeffs.a₂ + R.sTilde k * c.pCoeffs.a₃) * c.qCoeffs.β₂ * p 1 +
        (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
          (R.cTilde k * c.pCoeffs.a₃ - R.sTilde k * c.pCoeffs.a₂) *
          (R.sQ k * p 0 + R.cQ k * p 2) := by rfl

@[simp] lemma leadingMap_apply_one (k : ℕ) (μ : ℝ) (p : E3) :
    R.leadingMap k μ p 1 =
      μ +
        c.pCoeffs.b₁ * c.lamP ^ R.m k * c.σQ ^ R.n k * c.qCoeffs.α₂ * p 1 +
        c.pCoeffs.b₁ * c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.σQ ^ R.n k *
          (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
            c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
        (R.cTilde k ^ 2 * c.pCoeffs.b₂ + R.sTilde k ^ 2 * c.pCoeffs.b₃ +
          R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.β₂ ^ 2 * p 1 ^ 2 +
        (R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k) *
          (R.sTilde k ^ 2 * c.pCoeffs.b₂ + R.cTilde k ^ 2 * c.pCoeffs.b₃ -
            R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.γ₃ ^ 2 *
          (R.sQ k * p 0 + R.cQ k * p 2) ^ 2 +
        (R.σPk k) ^ R.m k * c.lamQ ^ R.n k *
          (2 * R.cTilde k * R.sTilde k * (c.pCoeffs.b₃ - c.pCoeffs.b₂) +
            (R.cTilde k ^ 2 - R.sTilde k ^ 2) * c.pCoeffs.b₄) * c.qCoeffs.β₂ * c.qCoeffs.γ₃ *
          (R.sQ k * p 0 * p 1 + R.cQ k * p 1 * p 2) := by rfl

@[simp] lemma leadingMap_apply_two (k : ℕ) (μ : ℝ) (p : E3) :
    R.leadingMap k μ p 2 =
      c.pCoeffs.c₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
          (c.qCoeffs.α₁ * (R.cQ k * p 0 - R.sQ k * p 2) +
            c.qCoeffs.α₃ * (R.sQ k * p 0 + R.cQ k * p 2)) +
        c.pCoeffs.c₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k * c.qCoeffs.α₂ * p 1 +
        (R.cTilde k * c.pCoeffs.c₂ + R.sTilde k * c.pCoeffs.c₃) * c.qCoeffs.β₂ * p 1 +
        (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
          (R.cTilde k * c.pCoeffs.c₃ - R.sTilde k * c.pCoeffs.c₂) *
          (R.sQ k * p 0 + R.cQ k * p 2) := by rfl

lemma leadingMap_def (k : ℕ) (μ : ℝ) :
    R.leadingMap k μ = fun p ↦
      vec3 (R.leadingMap k μ p 0) (R.leadingMap k μ p 1) (R.leadingMap k μ p 2) :=
  funext fun _ ↦ (vec3_eta _).symm

/-- First higher-order remainder `h.o.t.*_k(p)` in Step **D** (Section 7.2). -/
noncomputable def hotStar (k : ℕ) (p : E3) : ℝ :=
  c.pCoeffs.a₁ * c.lamP ^ R.m k * c.Htilde 0 (R.stepA k p) +
    c.pCoeffs.a₂ * (R.σPk k) ^ R.m k * (R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p) +
    c.pCoeffs.a₃ * (R.σPk k) ^ R.m k * (R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p) +
    c.Hmap 0 (R.stepC k p)

lemma hotStar_def (k : ℕ) : R.hotStar k = fun p ↦
    c.pCoeffs.a₁ * c.lamP ^ R.m k * c.Htilde 0 (R.stepA k p) +
      c.pCoeffs.a₂ * (R.σPk k) ^ R.m k * (R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p) +
      c.pCoeffs.a₃ * (R.σPk k) ^ R.m k * (R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p) +
      c.Hmap 0 (R.stepC k p) := by rfl

/-- Second higher-order remainder `h.o.t.**_k(p)` in Step **D** (Section 7.2). -/
noncomputable def hotStar2 (k : ℕ) (p : E3) : ℝ :=
  let h1 := R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p
  let h2 := R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p
  let L1 := (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.β₂ * p 1 -
    c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)
  let L2 := (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.β₂ * p 1 +
    c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)
  c.pCoeffs.b₁ * c.lamP ^ R.m k * c.Htilde 0 (R.stepA k p) +
    c.pCoeffs.b₂ * ((R.σPk k) ^ (2 * R.m k) * h1 ^ 2 + 2 * (R.σPk k) ^ R.m k * h1 * L1) +
    c.pCoeffs.b₃ * ((R.σPk k) ^ (2 * R.m k) * h2 ^ 2 + 2 * (R.σPk k) ^ R.m k * h2 * L2) +
    c.pCoeffs.b₄ * ((R.σPk k) ^ (2 * R.m k) * h1 * h2 +
      (R.σPk k) ^ R.m k * h1 * L2 + (R.σPk k) ^ R.m k * h2 * L1) +
    c.Hmap 1 (R.stepC k p)

lemma hotStar2_def (k : ℕ) : R.hotStar2 k = fun p ↦
    let h1 := R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p
    let h2 := R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p
    let L1 := (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.β₂ * p 1 -
      c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)
    let L2 := (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.β₂ * p 1 +
      c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * (R.sQ k * p 0 + R.cQ k * p 2)
    c.pCoeffs.b₁ * c.lamP ^ R.m k * c.Htilde 0 (R.stepA k p) +
      c.pCoeffs.b₂ * ((R.σPk k) ^ (2 * R.m k) * h1 ^ 2 + 2 * (R.σPk k) ^ R.m k * h1 * L1) +
      c.pCoeffs.b₃ * ((R.σPk k) ^ (2 * R.m k) * h2 ^ 2 + 2 * (R.σPk k) ^ R.m k * h2 * L2) +
      c.pCoeffs.b₄ * ((R.σPk k) ^ (2 * R.m k) * h1 * h2 +
        (R.σPk k) ^ R.m k * h1 * L2 + (R.σPk k) ^ R.m k * h2 * L1) +
      c.Hmap 1 (R.stepC k p) := by rfl

/-- Third higher-order remainder `h.o.t.***_k(p)` in Step **D** (Section 7.2). -/
noncomputable def hotStar3 (k : ℕ) (p : E3) : ℝ :=
  c.pCoeffs.c₁ * c.lamP ^ R.m k * c.Htilde 0 (R.stepA k p) +
    c.pCoeffs.c₂ * (R.σPk k) ^ R.m k * (R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p) +
    c.pCoeffs.c₃ * (R.σPk k) ^ R.m k * (R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p) +
    c.Hmap 2 (R.stepC k p)

lemma hotStar3_def (k : ℕ) : R.hotStar3 k = fun p ↦
    c.pCoeffs.c₁ * c.lamP ^ R.m k * c.Htilde 0 (R.stepA k p) +
      c.pCoeffs.c₂ * (R.σPk k) ^ R.m k * (R.cTilde k * R.hatH k 1 p - R.sTilde k * R.hatH k 2 p) +
      c.pCoeffs.c₃ * (R.σPk k) ^ R.m k * (R.sTilde k * R.hatH k 1 p + R.cTilde k * R.hatH k 2 p) +
      c.Hmap 2 (R.stepC k p) := by rfl

/-- Rescaled higher-order remainder `(σ_{P,k}^{m_k} σ_Q^{n_k} h.o.t.*_k,
σ_{P,k}^{2m_k} σ_Q^{2n_k} h.o.t.**_k, σ_{P,k}^{m_k} σ_Q^{n_k} h.o.t.***_k)` (including the
`scaled`-only vanishing constant `a₁ λ_P^{m_k} σ_{P,k}^{m_k} σ_Q^{n_k}` in coordinate `0`). -/
noncomputable def hotMap (k : ℕ) (_μ : ℝ) (p : E3) : E3 :=
  vec3
    ((if R.scaled then c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k else 0) +
      (R.σPk k) ^ R.m k * c.σQ ^ R.n k * R.hotStar k p)
    ((R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * R.hotStar2 k p)
    ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * R.hotStar3 k p)

lemma hotMap_def (k : ℕ) (μ : ℝ) :
    R.hotMap k μ = fun p ↦ vec3 (R.hotMap k μ p 0) (R.hotMap k μ p 1) (R.hotMap k μ p 2) :=
  funext fun _ ↦ (vec3_eta _).symm

@[simp] lemma hotMap_apply_zero (k : ℕ) (μ : ℝ) (p : E3) :
    R.hotMap k μ p 0 =
      (if R.scaled then c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k else 0) +
        (R.σPk k) ^ R.m k * c.σQ ^ R.n k * R.hotStar k p := by rfl

@[simp] lemma hotMap_apply_one (k : ℕ) (μ : ℝ) (p : E3) :
    R.hotMap k μ p 1 = (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * R.hotStar2 k p := by rfl

@[simp] lemma hotMap_apply_two (k : ℕ) (μ : ℝ) (p : E3) :
    R.hotMap k μ p 2 = (R.σPk k) ^ R.m k * c.σQ ^ R.n k * R.hotStar3 k p := by rfl

private lemma transition2Map_add_ptY (p : TransitionCoeffsPQ) (H : Fin 3 → E3 → ℝ) (w : E3) :
    transition2Map p H (w + ptY) =
      vec3 (1 + p.a₁ * w 0 + p.a₂ * w 1 + p.a₃ * w 2 + H 0 w)
        (p.b₁ * w 0 + p.b₂ * w 1 ^ 2 + p.b₃ * w 2 ^ 2 + p.b₄ * w 1 * w 2 + H 1 w)
        (1 + p.c₁ * w 0 + p.c₂ * w 1 + p.c₃ * w 2 + H 2 w) := by
  change vec3 _ _ _ = _
  simp only [add_sub_cancel_right]

/-- Exact algebraic decomposition `breveMap k μ p = leadingMap k μ p + hotMap k μ p`
(`e.finalbreve1`–`e.finalbreve3`). -/
theorem breveMap_eq_leading_add_hot (k : ℕ) (μ : ℝ) (p : E3) :
    R.breveMap k μ p = R.leadingMap k μ p + R.hotMap k μ p := by
  have hPne : (R.σPk k) ^ R.m k ≠ 0 := pow_ne_zero _ (R.σPk_pos k).ne'
  have hQne : c.σQ ^ R.n k ≠ 0 := pow_ne_zero _ (zero_lt_one.trans c.σQ_gt_one).ne'
  apply vec3_ext
  · simp only [R.breveMap_def, R.psiE3Inv_def, R.stepD_def, PiLp.add_apply, transition2Map_add_ptY,
      paramMuYZ_upsilon, R.muBar_def, vec3_apply_zero, leadingMap_apply_zero, hotMap_apply_zero,
      R.hotStar_def, stepC_apply_zero, stepC_apply_one, stepC_apply_two, stepB_apply_zero, inv_pow,
      two_mul, pow_add]
    cases R.scaled <;> simp only [Bool.false_eq_true, ↓reduceIte, vec3_apply_zero] <;>
      field_simp [hPne, hQne] <;> ring
  · simp only [R.breveMap_def, R.psiE3Inv_def, R.stepD_def, PiLp.add_apply, transition2Map_add_ptY,
      paramMuYZ_upsilon, R.muBar_def, vec3_apply_one, leadingMap_apply_one, hotMap_apply_one,
      R.hotStar2_def, stepC_apply_zero, stepC_apply_one, stepC_apply_two, stepB_apply_zero, inv_pow,
      two_mul, pow_add]
    cases R.scaled <;> simp only [Bool.false_eq_true, ↓reduceIte, vec3_apply_one] <;>
      field_simp [hPne, hQne] <;> ring
  · simp only [R.breveMap_def, R.psiE3Inv_def, R.stepD_def, PiLp.add_apply, transition2Map_add_ptY,
      paramMuYZ_upsilon, R.muBar_def, vec3_apply_two, leadingMap_apply_two, hotMap_apply_two,
      R.hotStar3_def, stepC_apply_zero, stepC_apply_one, stepC_apply_two, stepB_apply_zero, inv_pow,
      two_mul, pow_add]
    cases R.scaled <;> simp only [Bool.false_eq_true, ↓reduceIte, vec3_apply_two] <;>
      field_simp [hPne, hQne] <;> ring

private lemma paramMuYZ_upsilon_tendsto (μ : ℝ) :
    Tendsto (fun k ↦ paramMuYZ (R.upsilon k (μ, c.φP, c.φQ))) atTop (𝓝 0) := by
  have heq : (fun k ↦ paramMuYZ (R.upsilon k (μ, c.φP, c.φQ))) =
      fun k ↦ (R.muBar k μ 1) • vec3 0 1 0 + (R.muBar k μ 2) • vec3 0 0 1 := by
    funext k; rw [paramMuYZ_upsilon]; apply vec3_ext <;> simp
  rw [heq]
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto 0).comp
    (R.muBar_tendsto μ)
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto 0).comp
    (R.muBar_tendsto μ)
  simpa using (h1.smul_const (vec3 0 1 0)).add (h2.smul_const (vec3 0 0 1))

/-- **Step D Orbit Theorem**: assuming `r ≥ 2`, for every `B > 0` and `μ : ℝ`, eventually on
`closedBall 0 B`, `f_{ῡ_k(μ)}^{N₂}(chartP.symm (stepC k p + ptY)) = chartQ.symm (stepD k μ p)`. -/
theorem stepD_orbit_eq (hr : 2 ≤ r) (B : ℝ) (μ : ℝ) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₂] (c.chartP.symm (R.stepC k p + ptY)) =
        c.chartQ.symm (R.stepD k μ p) := by
  obtain ⟨VY, hVY_sub, hVY_open, hVY_zero, hY_un, hY_sc⟩ := s.exists_nhds_transitionY
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVY_open 0 hVY_zero
  have hmu_norm : Tendsto (fun k ↦ ‖R.muBar k μ‖) atTop (𝓝 0) := by
    simpa using (R.muBar_tendsto μ).norm
  have hmuYZ_norm : Tendsto (fun k ↦ ‖paramMuYZ (R.upsilon k (μ, c.φP, c.φQ))‖) atTop (𝓝 0) := by
    simpa using (R.paramMuYZ_upsilon_tendsto μ).norm
  filter_upwards [R.stepC_tendsto_zero_uniform hr B hδ,
    hmu_norm.eventually (Iio_mem_nhds s.hδY_pos),
    hmuYZ_norm.eventually (Iio_mem_nhds s.hδY_pos)] with k hkC hkMu hkMuYZ p hp
  have hVY : R.stepC k p ∈ VY := hball (mem_ball_zero_iff.mpr (hkC p hp))
  have htrans : c.chartQ (f^[c.N₂] (c.chartP.symm (R.stepC k p + ptY))) =
      transition2Map c.pCoeffs c.Hmap (R.stepC k p + ptY) := by
    rw [transition2Map_add_ptY]; exact (c.hTrans2 (R.stepC k p) (hVY_sub hVY)).2
  have hmem_eq : (R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₂]
        (c.chartP.symm (R.stepC k p + ptY)) ∈ c.chartQ.source ∧
      c.chartQ ((R.family (R.upsilon k (μ, c.φP, c.φQ)))^[c.N₂]
        (c.chartP.symm (R.stepC k p + ptY))) = R.stepD k μ p := by
    rw [R.family_def, R.stepD_def]
    cases hsc : R.scaled
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := hY_un (R.upsilon k (μ, c.φP, c.φQ))
        (by simpa only [paramMu_upsilon] using hkMu) (R.stepC k p) hVY
      simpa only [paramMu_upsilon, htrans] using h
    · simp only [↓reduceIte]
      have h := hY_sc (R.upsilon k (μ, c.φP, c.φQ)) hkMuYZ (R.stepC k p) hVY
      simpa only [htrans] using h
  rw [← hmem_eq.2, c.chartQ.left_inv hmem_eq.1]

/-- Uniform convergence `stepD k μ p → ptYTilde = (1, 0, 1)` on every closed ball `closedBall 0 B`.
-/
theorem stepD_tendsto_ptYTilde_uniform (hr : 2 ≤ r) (B : ℝ) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B, dist (R.stepD k μ p) ptYTilde < ε := by
  have hcontH : ∀ i : Fin 3, ContinuousAt (c.Hmap i) 0 := fun i ↦
    (c.hHmap_smooth i).continuousOn.continuousAt (c.hUY_open.mem_nhds c.hUY_zero)
  have hcontT : ContinuousAt (fun w : E3 ↦ transition2Map c.pCoeffs c.Hmap (w + ptY)) 0 := by
    have heq : (fun w : E3 ↦ transition2Map c.pCoeffs c.Hmap (w + ptY)) = fun w ↦
        (1 + c.pCoeffs.a₁ * w 0 + c.pCoeffs.a₂ * w 1 + c.pCoeffs.a₃ * w 2 + c.Hmap 0 w) •
          vec3 1 0 0 +
        (c.pCoeffs.b₁ * w 0 + c.pCoeffs.b₂ * w 1 ^ 2 + c.pCoeffs.b₃ * w 2 ^ 2 +
          c.pCoeffs.b₄ * w 1 * w 2 + c.Hmap 1 w) • vec3 0 1 0 +
        (1 + c.pCoeffs.c₁ * w 0 + c.pCoeffs.c₂ * w 1 + c.pCoeffs.c₃ * w 2 + c.Hmap 2 w) •
          vec3 0 0 1 := by
      funext w; rw [transition2Map_add_ptY]; apply vec3_ext <;> simp
    rw [heq]
    have hc (i : Fin 3) : ContinuousAt (fun w : E3 ↦ w i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
    have hc0 : ContinuousAt (fun w : E3 ↦
        1 + c.pCoeffs.a₁ * w 0 + c.pCoeffs.a₂ * w 1 + c.pCoeffs.a₃ * w 2 + c.Hmap 0 w) 0 :=
      ((((continuousAt_const.add (continuousAt_const.mul (hc 0))).add
        (continuousAt_const.mul (hc 1))).add (continuousAt_const.mul (hc 2))).add (hcontH 0))
    have hc1 : ContinuousAt (fun w : E3 ↦
        c.pCoeffs.b₁ * w 0 + c.pCoeffs.b₂ * w 1 ^ 2 + c.pCoeffs.b₃ * w 2 ^ 2 +
          c.pCoeffs.b₄ * w 1 * w 2 + c.Hmap 1 w) 0 :=
      ((((continuousAt_const.mul (hc 0)).add (continuousAt_const.mul ((hc 1).pow 2))).add
        (continuousAt_const.mul ((hc 2).pow 2))).add
        ((continuousAt_const.mul (hc 1)).mul (hc 2))).add (hcontH 1)
    have hc2 : ContinuousAt (fun w : E3 ↦
        1 + c.pCoeffs.c₁ * w 0 + c.pCoeffs.c₂ * w 1 + c.pCoeffs.c₃ * w 2 + c.Hmap 2 w) 0 :=
      ((((continuousAt_const.add (continuousAt_const.mul (hc 0))).add
        (continuousAt_const.mul (hc 1))).add (continuousAt_const.mul (hc 2))).add (hcontH 2))
    exact ((hc0.smul continuousAt_const).add (hc1.smul continuousAt_const)).add
      (hc2.smul continuousAt_const)
  have hT0 : transition2Map c.pCoeffs c.Hmap (0 + ptY) = ptYTilde := by
    rw [transition2Map_add_ptY]
    apply vec3_ext <;> simp [c.hHmap_ord0.1, c.hHmap_ord1.1.1, c.hHmap_ord2.1]
  obtain ⟨δ, hδ, hTball⟩ := Metric.continuousAt_iff.mp hcontT (ε / 2) (half_pos hε)
  have hshift : Tendsto
      (fun k ↦ ‖if R.scaled then paramMuYZ (R.upsilon k (μ, c.φP, c.φQ)) else R.muBar k μ‖)
      atTop (𝓝 0) := by
    cases hsc : R.scaled
    · simp only [Bool.false_eq_true, ↓reduceIte]; simpa using (R.muBar_tendsto μ).norm
    · simp only [↓reduceIte]; simpa using (R.paramMuYZ_upsilon_tendsto μ).norm
  filter_upwards [R.stepC_tendsto_zero_uniform hr B hδ,
    hshift.eventually (Iio_mem_nhds (half_pos hε))] with k hkC hkS p hp
  have hdistC : dist (R.stepC k p) 0 < δ := by rw [dist_zero_right]; exact hkC p hp
  have h1 : ‖transition2Map c.pCoeffs c.Hmap (R.stepC k p + ptY) - ptYTilde‖ < ε / 2 := by
    have h := hTball hdistC
    rwa [hT0, dist_eq_norm] at h
  rw [dist_eq_norm, R.stepD_def, add_sub_right_comm]
  linarith [norm_add_le (transition2Map c.pCoeffs c.Hmap (R.stepC k p + ptY) - ptYTilde)
    (if R.scaled then paramMuYZ (R.upsilon k (μ, c.φP, c.φQ)) else R.muBar k μ)]

/-- **Full Renormalised Return Map Theorem (Section 7)**: assuming `r ≥ 2`, for every compact set
`K ⊆ ℝ³` and every `μ : ℝ`, there exists an open neighborhood `W` of `K` such that eventually for
all `p ∈ W`, `stepA k p ∈ c.UX`, `stepC k p ∈ c.UY`, and
`(R.returnDiffeo k μ) (R.psiM k p) = R.psiM k (R.breveMap k μ p)`. -/
theorem returnDiffeo_psiM_eq (hr : 2 ≤ r) {K : Set E3} (hK : IsCompact K) (μ : ℝ) :
    ∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧ ∀ᶠ k in atTop, ∀ p ∈ W,
      R.stepA k p ∈ c.UX ∧ R.stepC k p ∈ c.UY ∧
      R.returnDiffeo k μ (R.psiM k p) = R.psiM k (R.breveMap k μ p) := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  obtain ⟨δX, hδX, hballX⟩ := Metric.isOpen_iff.mp c.hUX_open 0 c.hUX_zero
  obtain ⟨δY, hδY, hballY⟩ := Metric.isOpen_iff.mp c.hUY_open 0 c.hUY_zero
  refine ⟨ball 0 B', isOpen_ball, fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0]), ?_⟩
  filter_upwards [R.stepA_tendsto_zero_uniform B' hδX, R.stepC_tendsto_zero_uniform hr B' hδY,
    R.stepA_orbit_eq B' μ, R.stepB_orbit_eq B' μ, R.stepC_orbit_eq hr B' μ,
    R.stepD_orbit_eq hr B' μ, R.stepD_tendsto_ptYTilde_uniform hr B' μ zero_lt_one] with
    k hkAX hkCY hkA hkB hkC hkD hkDbox p hp
  have hpcb : p ∈ closedBall (0 : E3) B' := ball_subset_closedBall hp
  refine ⟨hballX (mem_ball_zero_iff.mpr (hkAX p hpcb)),
    hballY (mem_ball_zero_iff.mpr (hkCY p hpcb)), ?_⟩
  have hiter : R.returnDiffeo k μ (R.psiM k p) = c.chartQ.symm (R.stepD k μ p) := by
    rw [congrFun (R.returnDiffeo_coe k μ) (R.psiM k p)]
    have hsplit : c.N₂ + R.m k + c.N₁ + R.n k = c.N₂ + (R.m k + (c.N₁ + R.n k)) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, hkA p hpcb, hkB p hpcb, hkC p hpcb, hkD p hpcb]
  have hbox : ∀ i : Fin 3, R.stepD k μ p i ∈ Icc (-4 : ℝ) 4 := fun i ↦ by
    have hi : |R.stepD k μ p i - ptYTilde i| < 1 :=
      (coord_abs_le_norm3 (R.stepD k μ p - ptYTilde) i).trans_lt
        (dist_eq_norm (R.stepD k μ p) ptYTilde ▸ hkDbox p hpcb)
    have h0 : |ptYTilde i| ≤ 1 := by fin_cases i <;> simp
    rcases abs_lt.mp hi with ⟨h1, h2⟩; rcases abs_le.mp h0 with ⟨h3, h4⟩
    exact ⟨by linarith, by linarith⟩
  rw [hiter, R.psiM_def, R.breveMap_def]; dsimp only
  rw [R.psiE3_psiE3Inv, sat3_eq_self hbox]

end RenormScheme

end Papers.arxiv_1806_06409

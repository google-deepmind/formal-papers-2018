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

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.Approximation
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.Analysis.BoundedVariation.Sobolev.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding

/-!
# 2D BV-to-L² Sobolev and Poincaré Coercivity Inequalities

This module establishes the two-dimensional bounded-variation coercivity estimates used in
Section 3 (Theorem 3.1) of Tovey et al. (arXiv:1804.09991v2):

1. `Papers.arxiv_1804_09991.eLpNorm_two_le_totalVariationOn_of_memLp`: the full-space
   embedding `BV(ℝ²) ∩ L²(ℝ²) ↪ L²(ℝ²)` without any `L¹(ℝ²)` hypothesis, proved by
   soft-thresholding `v_ε(x) = max (v x - ε) 0 + min (v x + ε) 0`, applying
   `TauCeti.eLpNorm_le_totalVariationOn`, and passing to the limit via Fatou's lemma.
2. `Papers.arxiv_1804_09991.exists_bv_poincare_l2_of_convex`: the Sobolev–Poincaré inequality
   `‖u - ⨍_Ω u‖_{L²(Ω)} ≤ C · |Du|(Ω)` on any nonempty bounded convex open domain `Ω ⊆ ℝ²`,
   proved via uniform Lipschitz regularity of bounded open convex planar domains, the critical
   `W^{1,1}(Ω) ↪ L²(Ω)` Sobolev embedding on smooth strict BV approximations, Fatou's lemma, and
   the `L¹` BV Poincaré inequality.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_1804_09991

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Part 1: Full-space 2D `BV ↪ L²` for `L²(ℝ²)` functions -/

/-- Soft-thresholding shrinkage operator `r ↦ max (r - ε) 0 + min (r + ε) 0`. -/
private def softThreshold (ε r : ℝ) : ℝ :=
  max (r - ε) 0 + min (r + ε) 0

/-- For `ε ≥ 0`, soft-thresholding is `1`-Lipschitz. -/
private lemma lipschitzWith_one_softThreshold {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith 1 (softThreshold ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  dsimp only [softThreshold]
  have h1 : ∀ a b : ℝ, max (a - ε) 0 + min (a + ε) 0 - (max (b - ε) 0 + min (b + ε) 0) ≤
      |a - b| := fun a b ↦ by
    simp only [max_def, min_def]
    split_ifs <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact ⟨by have := h1 y x; rw [abs_sub_comm] at this; linarith, h1 x y⟩

/-- Pointwise quadratic domination `|softThreshold ε r| ≤ |r|² / ε` for `ε > 0`. -/
private lemma abs_softThreshold_le_sq_div {ε r : ℝ} (hε : 0 < ε) :
    |softThreshold ε r| ≤ |r| ^ 2 / ε := by
  dsimp only [softThreshold]
  by_cases h : |r| ≤ ε
  · have h1 : r - ε ≤ 0 := by linarith [(abs_le.mp h).2]
    have h2 : 0 ≤ r + ε := by linarith [(abs_le.mp h).1]
    rw [max_eq_right h1, min_eq_right h2, add_zero, abs_zero]
    positivity
  · have hlt : ε < |r| := not_le.mp h
    have habs : |max (r - ε) 0 + min (r + ε) 0| ≤ |r| := by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr] at hlt ⊢
        rw [max_eq_left (by linarith), min_eq_right (by linarith), add_zero,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos hr] at hlt ⊢
        rw [max_eq_right (by linarith), min_eq_left (by linarith), zero_add,
          abs_of_nonpos (by linarith)]
        linarith
    have hsq : |r| ≤ |r| ^ 2 / ε := by rw [le_div_iff₀ hε]; nlinarith [abs_nonneg r]
    exact habs.trans hsq

/-- For `v ∈ L²(μ)` and `ε > 0`, the soft-thresholded function `softThreshold ε ∘ v` is
integrable. -/
private lemma integrable_softThreshold_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℝ} (hv : MemLp v 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ softThreshold ε (v x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ softThreshold ε (v x)) μ :=
    (lipschitzWith_one_softThreshold hε.le).continuous.comp_aestronglyMeasurable
      hv.aestronglyMeasurable
  have hdom : Integrable (fun x ↦ |v x| ^ 2 / ε) μ := by
    simpa only [sq_abs] using hv.integrable_sq.div_const ε
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_softThreshold_le_sq_div hε

/-- Pointwise convergence `softThreshold (1 / (k + 1)) r → r` as `k → ∞`. -/
private lemma tendsto_softThreshold_one_div (r : ℝ) :
    Tendsto (fun k : ℕ ↦ softThreshold (1 / ((k : ℝ) + 1)) r) atTop (𝓝 r) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (tendsto_const_nhds (x := r).sub h0).max (tendsto_const_nhds (x := (0 : ℝ)))
  have h2 := (tendsto_const_nhds (x := r).add h0).min (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [softThreshold, sub_zero, add_zero, max_add_min] using h1.add h2

/-- Full-space two-dimensional `BV ↪ L²` Sobolev inequality for `L²(ℝ²)` functions: every
`v ∈ L²(ℝ²)` satisfies `‖v‖_{L²(ℝ²)} ≤ C · |Dv|(ℝ²)` without any `L¹(ℝ²)` integrability
assumption. -/
theorem eLpNorm_two_le_totalVariationOn_of_memLp
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : MemLp v 2 volume) :
    eLpNorm v 2 volume ≤
      eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 *
        TauCeti.totalVariationOn volume ⊤ v := by
  let vseq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ softThreshold (1 / ((k : ℝ) + 1)) (v x)
  have hconj : NNReal.HolderConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (2 : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin, NNReal.holderConjugate_iff]; norm_num
  have hloc : LocallyIntegrableOn v (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) volume :=
    (hv.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hbound : ∀ k : ℕ, eLpNorm (vseq k) 2 volume ≤
      eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 *
        TauCeti.totalVariationOn volume ⊤ v := fun k ↦ by
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have htv : TauCeti.totalVariationOn volume ⊤ (vseq k) ≤
        TauCeti.totalVariationOn volume ⊤ v := by
      simpa only [vseq, Function.comp_def, ENNReal.coe_one, one_mul] using
        TauCeti.totalVariationOn_comp_lipschitz_le hloc (lipschitzWith_one_softThreshold hε.le)
    have hsob : eLpNorm (vseq k) 2 volume ≤
        eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 *
          TauCeti.totalVariationOn volume ⊤ (vseq k) := by
      simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using
        TauCeti.eLpNorm_le_totalVariationOn (integrable_softThreshold_comp hv hε) hconj
    exact hsob.trans (mul_le_mul_right htv _)
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (vseq k) volume := fun k ↦
    (integrable_softThreshold_comp hv (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).1
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun k ↦ vseq k x) atTop (𝓝 (v x)) :=
    Filter.Eventually.of_forall fun x ↦ tendsto_softThreshold_one_div (v x)
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas v hv.aestronglyMeasurable hae).trans
    (liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbound).frequently)

/-! ### Part 2: Planar Convex Lipschitz Regularity and `BV(Ω) ↪ L²(Ω)` Poincaré Inequality -/

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)`. -/
private def euclideanTwoEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun y := WithLp.toLp 2 ![y.fst, y.snd]
  left_inv x := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  right_inv y := by apply WithLp.ofLp_injective 2; ext <;> rfl
  map_add' x y := by apply WithLp.ofLp_injective 2; ext <;> rfl
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext <;> rfl
  norm_map' x := by
    change ‖(WithLp.toLp 2 (x 0, x 1) : WithLp 2 (ℝ × ℝ))‖ = ‖x‖
    have hsq : ‖(WithLp.toLp 2 (x 0, x 1) : WithLp 2 (ℝ × ℝ))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (x 0, x 1) : WithLp 2 (ℝ × ℝ)), norm_nonneg x]

/-- Local Lipschitz chart at a frontier point of an open convex set in `WithLp 2 (ℝ × ℝ)`
satisfying `ball x₀ r ⊆ Ω ⊆ ball x₀ R`. -/
private lemma convex_isLipschitzDomainAtWith_two
    {Ω : Set (WithLp 2 (ℝ × ℝ))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x₀ p : WithLp 2 (ℝ × ℝ)} {r R : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ Ω)
    (hΩR : Ω ⊆ ball x₀ R) (hp : p ∈ frontier Ω) :
    Ω.IsLipschitzDomainAtWith (E := ℝ) ((3 * R / r).toNNReal) p := by
  have hx₀Ω : x₀ ∈ Ω := hball (mem_ball_self hr)
  have hRpos : 0 < R := pos_of_mem_ball (hΩR hx₀Ω)
  have hp_not_Ω : p ∉ Ω := by rw [hopen.frontier_eq] at hp; exact hp.2
  have hp_cl : p ∈ closure Ω := frontier_subset_closure hp
  set ρ : ℝ := ‖x₀ - p‖
  have hρ_ge : r ≤ ρ := by
    by_contra hlt
    exact hp_not_Ω (hball (by simpa [dist_eq_norm, norm_sub_rev, ρ] using not_le.1 hlt))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr hρ_ge
  have hρ_le : ρ ≤ R := by
    have hp_cb : p ∈ closedBall x₀ R := closure_ball_subset_closedBall (closure_mono hΩR hp_cl)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, ρ] using hp_cb
  set v : WithLp 2 (ℝ × ℝ) := ρ⁻¹ • (x₀ - p)
  set u₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), inv_mul_cancel₀ hρ_pos.ne']
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [u₁]
  let Q : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) := (ℝ ∙ (v - u₁))ᗮ.reflection
  have hQv : Q v = u₁ := Submodule.reflection_sub (hv_norm.trans hu₁_norm.symm)
  let e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
    (AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × ℝ)) (-p)).trans Q.toAffineIsometryEquiv
  have hep : e p = 0 := by simp [e]
  have hex₀ : e x₀ = WithLp.toLp 2 (ρ, 0) := by
    have hx₀p : x₀ - p = ρ • v := by simp [v, smul_smul, hρ_pos.ne']
    have h1 : e x₀ = Q (x₀ - p) := by simp [e, sub_eq_neg_add]
    rw [h1, hx₀p, map_smul, hQv]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [u₁]) (by simp [u₁])
  set U : Set (WithLp 2 (ℝ × ℝ)) := e '' Ω
  have hU_open : IsOpen U := e.toHomeomorph.isOpenMap Ω hopen
  have hU_conv : Convex ℝ U := hconv.affine_image e.toAffineEquiv.toAffineMap
  have h0_not_U : (0 : WithLp 2 (ℝ × ℝ)) ∉ U := by
    rintro ⟨z, hz, hez⟩; exact hp_not_Ω (e.injective (hez.trans hep.symm) ▸ hz)
  have h0_cl_U : (0 : WithLp 2 (ℝ × ℝ)) ∈ closure U := by
    simpa [hep] using image_closure_subset_closure_image e.continuous ⟨p, hp_cl, rfl⟩
  have htop_mem : ∀ y : ℝ, ‖y‖ < r → WithLp.toLp 2 (ρ, y) ∈ U := fun y hy ↦ by
    refine ⟨e.symm (WithLp.toLp 2 (ρ, y)), hball ?_, e.apply_symm_apply _⟩
    rw [mem_ball, ← e.dist_map, e.apply_symm_apply, hex₀, dist_eq_norm]
    have hsub : WithLp.toLp 2 (ρ, y) - WithLp.toLp 2 (ρ, (0 : ℝ)) = WithLp.toLp 2 (0, y) :=
      WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    rw [hsub]
    have hnorm : ‖(WithLp.toLp 2 (0, y) : WithLp 2 (ℝ × ℝ))‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
    rwa [hnorm]
  have haxis_pos : ∀ s : ℝ, WithLp.toLp 2 (s, (0 : ℝ)) ∈ U → 0 < s := fun s hs ↦ by
    by_contra hs_not_pos
    have hs_le : s ≤ 0 := not_lt.1 hs_not_pos
    have hden : 0 < ρ - s := by linarith
    have hcomb := hU_conv hs (htop_mem 0 (by simpa using hr)) (div_nonneg hρ_pos.le hden.le)
      (div_nonneg (neg_nonneg.2 hs_le) hden.le) (by field_simp [hden.ne']; ring)
    have hzero : (ρ / (ρ - s)) • (WithLp.toLp 2 (s, (0 : ℝ)) : WithLp 2 (ℝ × ℝ)) +
        (-s / (ρ - s)) • WithLp.toLp 2 (ρ, (0 : ℝ)) = 0 :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (by change (ρ / (ρ - s)) * s + (-s / (ρ - s)) * ρ = 0; field_simp [hden.ne']; ring)
        (by change (ρ / (ρ - s)) * 0 + (-s / (ρ - s)) * 0 = 0; ring)
    exact h0_not_U (hzero ▸ hcomb)
  have hlb : ∀ {t y : ℝ}, ‖y‖ < r / 2 → WithLp.toLp 2 (t, y) ∈ U → -(ρ / 2) < t := by
    intro t y hy hty
    have hw : ‖(-2 : ℝ) * y‖ < r := by
      rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]; linarith
    have hcomb := hU_conv hty (htop_mem ((-2) * y) hw) (by positivity : (0 : ℝ) ≤ 2 / 3)
      (by positivity : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    have heq : (2 / 3 : ℝ) • (WithLp.toLp 2 (t, y) : WithLp 2 (ℝ × ℝ)) +
        (1 / 3 : ℝ) • WithLp.toLp 2 (ρ, (-2) * y) = WithLp.toLp 2 ((2 * t + ρ) / 3, 0) :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (by change (2 / 3 : ℝ) * t + (1 / 3 : ℝ) * ρ = (2 * t + ρ) / 3; ring)
        (by change (2 / 3 : ℝ) * y + (1 / 3 : ℝ) * ((-2) * y) = 0; ring)
    linarith [haxis_pos ((2 * t + ρ) / 3) (heq ▸ hcomb)]
  set S : ℝ → Set ℝ := fun y ↦ {t : ℝ | WithLp.toLp 2 (t, y) ∈ U}
  set φ₀ : ℝ → ℝ := fun y ↦ sInf (S y)
  have hb_pos : 0 < r / 2 := half_pos hr
  have hS_ne : ∀ {y : ℝ}, ‖y‖ < r / 2 → (S y).Nonempty := fun hy ↦ ⟨ρ, htop_mem _ (by linarith)⟩
  have hS_bdd : ∀ {y : ℝ}, ‖y‖ < r / 2 → BddBelow (S y) := fun hy ↦
    ⟨-(ρ / 2), fun _ ht ↦ (hlb hy ht).le⟩
  have hφ₀_bounds : ∀ {y : ℝ}, ‖y‖ < r / 2 → -(ρ / 2) ≤ φ₀ y ∧ φ₀ y ≤ ρ := fun hy ↦
    ⟨le_csInf (hS_ne hy) fun _ ht ↦ (hlb hy ht).le, csInf_le (hS_bdd hy) (htop_mem _ (by linarith))⟩
  have hφ₀_zero : φ₀ 0 = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      set δ : ℝ := min (r / 2) (min (ε / 2) (ε * r / (4 * ρ)))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨z, hzU, hz0⟩ := Metric.mem_closure_iff.1 h0_cl_U δ hδ_pos
      have hz_norm : ‖z‖ < δ := by simpa using hz0
      have hzfst : |z.fst| < δ := by
        have hsq : z.fst ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ‖z.snd‖]
        exact (abs_le_of_sq_le_sq hsq (norm_nonneg z)).trans_lt hz_norm
      have hzsnd : ‖z.snd‖ < δ := by
        have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖]
        exact (le_of_sq_le_sq hsq (norm_nonneg z)).trans_lt hz_norm
      by_cases hy0 : z.snd = 0
      · have hz_eq : z = WithLp.toLp 2 (z.fst, 0) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp [hy0])
        have hle : φ₀ 0 ≤ z.fst :=
          csInf_le (hS_bdd (by simpa using hb_pos))
            (by change WithLp.toLp 2 (z.fst, 0) ∈ U; rwa [← hz_eq])
        have hlt : z.fst < ε / 2 := (le_abs_self z.fst).trans_lt
          (hzfst.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        linarith
      · set θ : ℝ := 2 * ‖z.snd‖ / r
        have hθ_pos : 0 < θ := div_pos (mul_pos two_pos (norm_pos_iff.2 hy0)) hr
        set w' : ℝ := -(r / (2 * ‖z.snd‖)) * z.snd
        have hw' : ‖w'‖ < r := by
          rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * ‖z.snd‖))]
          have : r / (2 * ‖z.snd‖) * ‖z.snd‖ = r / 2 := by field_simp [norm_ne_zero_iff.2 hy0]
          rw [this]; linarith
        have hden : 0 < 1 + θ := by linarith
        have hz_pair : z = WithLp.toLp 2 (z.fst, z.snd) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
        have hcomb := hU_conv (hz_pair ▸ hzU) (htop_mem w' hw')
          (by positivity : 0 ≤ 1 / (1 + θ)) (by positivity : 0 ≤ θ / (1 + θ))
          (by field_simp [hden.ne'])
        set s₀ : ℝ := (z.fst + θ * ρ) / (1 + θ)
        have heq : (1 / (1 + θ)) • (WithLp.toLp 2 (z.fst, z.snd) : WithLp 2 (ℝ × ℝ)) +
            (θ / (1 + θ)) • WithLp.toLp 2 (ρ, w') = WithLp.toLp 2 (s₀, 0) :=
          WithLp.ofLp_injective 2 <| Prod.ext
            (by change (1 / (1 + θ)) * z.fst + (θ / (1 + θ)) * ρ = (z.fst + θ * ρ) / (1 + θ); ring)
            (by
              change (1 / (1 + θ)) * z.snd + (θ / (1 + θ)) * (-(r / (2 * ‖z.snd‖)) * z.snd) = 0
              have hθw : θ * (r / (2 * ‖z.snd‖)) = 1 := by
                simp only [θ]; field_simp [hr.ne', norm_ne_zero_iff.2 hy0]
              calc (1 / (1 + θ)) * z.snd + (θ / (1 + θ)) * (-(r / (2 * ‖z.snd‖)) * z.snd)
                  = (1 - θ * (r / (2 * ‖z.snd‖))) / (1 + θ) * z.snd := by ring
                _ = 0 := by rw [hθw, sub_self, zero_div, zero_mul])
        have hle : φ₀ 0 ≤ s₀ :=
          csInf_le (hS_bdd (by simpa using hb_pos))
            (by change WithLp.toLp 2 (s₀, 0) ∈ U; rwa [← heq])
        have hzfst_lt : z.fst < ε / 2 := (le_abs_self z.fst).trans_lt
          (hzfst.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have hθρ_lt : θ * ρ < ε / 2 := by
          have hzsnd_lt : ‖z.snd‖ < ε * r / (4 * ρ) :=
            hzsnd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          calc θ * ρ = 2 * ‖z.snd‖ / r * ρ := rfl
            _ < 2 * (ε * r / (4 * ρ)) / r * ρ := by gcongr
            _ = ε / 2 := by field_simp [hr.ne', hρ_pos.ne']; ring
        have hs₀_lt : s₀ < ε := by rw [div_lt_iff₀ hden]; nlinarith
        exact hle.trans_lt hs₀_lt
    · exact le_csInf (hS_ne (by simpa using hb_pos)) fun t ht ↦ (haxis_pos t ht).le
  have hgraph : ∀ z ∈ normalCylinder ρ (r / 2), (e.symm z ∈ Ω ↔ φ₀ z.snd < z.fst) := by
    intro z hz
    rw [mem_normalCylinder] at hz
    obtain ⟨-, hz_lt, hy_lt⟩ := hz
    have hsymm : e.symm z ∈ Ω ↔ z ∈ U :=
      ⟨fun h ↦ ⟨e.symm z, h, e.apply_symm_apply z⟩, fun ⟨x, hx, hx'⟩ ↦ by simpa [← hx'] using hx⟩
    rw [hsymm]
    constructor
    · intro hzU
      obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.1 hU_open z hzU
      have hmem : z.fst - ε / 2 ∈ S z.snd := by
        refine hballU ?_
        rw [mem_ball, dist_eq_norm]
        have hsub : WithLp.toLp 2 (z.fst - ε / 2, z.snd) - z = WithLp.toLp 2 (-(ε / 2), 0) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
        rw [hsub]
        have hnorm : ‖(WithLp.toLp 2 (-(ε / 2), (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ = ε / 2 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, abs_of_pos hε]
        rw [hnorm]; linarith
      exact (csInf_le (hS_bdd hy_lt) hmem).trans_lt (by linarith)
    · intro hlt
      obtain ⟨t₁, ht₁S, ht₁_lt⟩ := exists_lt_of_csInf_lt (hS_ne hy_lt) hlt
      have hden : 0 < ρ - t₁ := by linarith
      set lam : ℝ := (z.fst - t₁) / (ρ - t₁)
      have hlam1 : 0 ≤ 1 - lam := by
        have : 1 - lam = (ρ - z.fst) / (ρ - t₁) := by simp only [lam]; field_simp [hden.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.2 hz_lt.le) hden.le
      have hcomb := hU_conv ht₁S (htop_mem z.snd (by linarith)) hlam1
        (div_nonneg (sub_nonneg.2 ht₁_lt.le) hden.le) (sub_add_cancel 1 lam)
      have heq : (1 - lam) • (WithLp.toLp 2 (t₁, z.snd) : WithLp 2 (ℝ × ℝ)) +
          lam • WithLp.toLp 2 (ρ, z.snd) = z :=
        WithLp.ofLp_injective 2 <| Prod.ext
          (by change (1 - (z.fst - t₁) / (ρ - t₁)) * t₁ + (z.fst - t₁) / (ρ - t₁) * ρ = z.fst
              field_simp [hden.ne']; ring)
          (by change (1 - lam) * z.snd + lam * z.snd = z.snd; ring)
      exact heq ▸ hcomb
  set Lreal : ℝ := 3 * R / r
  have hLreal_nn : 0 ≤ Lreal := by positivity
  set Lnn : ℝ≥0 := Lreal.toNNReal
  have hLipOn : LipschitzOnWith Lnn φ₀ (ball 0 (r / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    simp only [mem_ball_zero_iff] at hy₁ hy₂
    by_cases h12 : y₁ = y₂
    · simp [h12]
    have hstep : ∀ {w₁ w₂ : ℝ}, ‖w₁‖ < r / 2 → ‖w₂‖ < r / 2 → w₁ ≠ w₂ →
        φ₀ w₂ - φ₀ w₁ ≤ Lreal * ‖w₂ - w₁‖ := by
      intro w₁ w₂ hw₁ hw₂ hne
      set δ : ℝ := ‖w₂ - w₁‖
      have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
      set z : ℝ := w₂ + (r / 2 / δ) * (w₂ - w₁)
      have hz_norm : ‖z‖ < r := by
        have hpos_coeff : 0 ≤ r / 2 / δ := by positivity
        calc ‖z‖ ≤ ‖w₂‖ + ‖(r / 2 / δ) * (w₂ - w₁)‖ := norm_add_le _ _
          _ = ‖w₂‖ + (r / 2 / δ) * δ := by rw [norm_mul, Real.norm_of_nonneg hpos_coeff]
          _ = ‖w₂‖ + r / 2 := by rw [div_mul_cancel₀ _ hδ.ne']
          _ < r / 2 + r / 2 := by linarith
          _ = r := by ring
      have hden : 0 < δ + r / 2 := by positivity
      set μ : ℝ := δ / (δ + r / 2)
      have h1m_eq : 1 - μ = (r / 2) / (δ + r / 2) := by
        simp only [μ]; field_simp [hden.ne']; ring
      have h1m_pos : 0 < 1 - μ := by rw [h1m_eq]; positivity
      have hle_t : ∀ t₁ ∈ S w₁, φ₀ w₂ ≤ (1 - μ) * t₁ + μ * ρ := fun t₁ ht₁ ↦ by
        have hcomb := hU_conv ht₁ (htop_mem z hz_norm) h1m_pos.le (by positivity)
          (sub_add_cancel 1 μ)
        have heq : (1 - μ) • (WithLp.toLp 2 (t₁, w₁) : WithLp 2 (ℝ × ℝ)) +
            μ • WithLp.toLp 2 (ρ, z) = WithLp.toLp 2 ((1 - μ) * t₁ + μ * ρ, w₂) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by rfl) (by
            change (1 - μ) * w₁ + μ * (w₂ + (r / 2 / δ) * (w₂ - w₁)) = w₂
            have hprod : μ * (r / 2 / δ) = 1 - μ := by
              rw [h1m_eq]; simp only [μ]; field_simp [hden.ne', hδ.ne']
            calc (1 - μ) * w₁ + μ * (w₂ + (r / 2 / δ) * (w₂ - w₁))
                = (1 - μ) * w₁ + μ * w₂ + (μ * (r / 2 / δ)) * (w₂ - w₁) := by ring
              _ = (1 - μ) * w₁ + μ * w₂ + (1 - μ) * (w₂ - w₁) := by rw [hprod]
              _ = w₂ := by ring)
        have hmem2 : WithLp.toLp 2 ((1 - μ) * t₁ + μ * ρ, w₂) ∈ U := heq ▸ hcomb
        exact csInf_le (hS_bdd hw₂) hmem2
      have hφ_le : (φ₀ w₂ - μ * ρ) / (1 - μ) ≤ φ₀ w₁ :=
        le_csInf (hS_ne hw₁) fun t₁ ht₁ ↦ by rw [div_le_iff₀ h1m_pos]; linarith [hle_t t₁ ht₁]
      have hineq : φ₀ w₂ - φ₀ w₁ ≤ μ * (ρ - φ₀ w₁) := by
        have := (div_le_iff₀ h1m_pos).1 hφ_le; linarith
      have hρ_sub : 0 ≤ ρ - φ₀ w₁ := sub_nonneg.2 (hφ₀_bounds hw₁).2
      have hρ_le : ρ - φ₀ w₁ ≤ (3 / 2) * R := by linarith [(hφ₀_bounds hw₁).1]
      have hμ_le : μ ≤ δ / (r / 2) := by simp only [μ]; gcongr; linarith
      calc φ₀ w₂ - φ₀ w₁ ≤ μ * (ρ - φ₀ w₁) := hineq
        _ ≤ (δ / (r / 2)) * ((3 / 2) * R) := mul_le_mul hμ_le hρ_le hρ_sub (by positivity)
        _ = Lreal * ‖w₂ - w₁‖ := by simp only [Lreal, δ]; ring
    rw [Real.dist_eq, dist_eq_norm, abs_le, Real.coe_toNNReal Lreal hLreal_nn]
    have h21 : φ₀ y₂ - φ₀ y₁ ≤ Lreal * ‖y₂ - y₁‖ := hstep hy₁ hy₂ h12
    have h12' : φ₀ y₁ - φ₀ y₂ ≤ Lreal * ‖y₁ - y₂‖ := hstep hy₂ hy₁ (Ne.symm h12)
    rw [norm_sub_rev] at h21
    exact ⟨by linarith, h12'⟩
  obtain ⟨ψ, -, hchart⟩ :=
    exists_isLipschitzChartWith_of_lipschitzOnWith hρ_pos hb_pos hφ₀_zero hLipOn hgraph
  exact (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, ψ, ρ, r / 2, hep, hchart⟩

/-- Every nonempty bounded open convex subset of `WithLp 2 (ℝ × ℝ)` is a uniform Lipschitz
domain. -/
private lemma convex_exists_isLipschitzDomainWith_two
    {Ω : Set (WithLp 2 (ℝ × ℝ))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) :
    ∃ L : ℝ≥0, Ω.IsLipschitzDomainWith L := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hx₀
  obtain ⟨R, hΩR⟩ := hb.subset_ball x₀
  exact ⟨(3 * R / r).toNNReal, (Set.isLipschitzDomainWith_iff ..).2
    ⟨hopen, fun _ hp ↦ convex_isLipschitzDomainAtWith_two hopen hconv hr hball hΩR hp⟩⟩

/-- Critical `BV(Ω') ↪ L²(Ω')` bound on a bounded Lipschitz open domain `Ω' ⊆ WithLp 2 (ℝ × ℝ)`. -/
private lemma exists_bv_l2_le_of_isLipschitzDomainWith_two
    (Ω' : Opens (WithLp 2 (ℝ × ℝ))) {L : ℝ≥0}
    (hLip : (Ω' : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × ℝ)))) :
    ∃ C₀ : ℝ≥0, ∀ w : WithLp 2 (ℝ × ℝ) → ℝ, IntegrableOn w Ω' volume →
      eLpNorm w 2 (volume.restrict Ω') ≤
        (C₀ : ℝ≥0∞) * (eLpNorm w 1 (volume.restrict Ω') +
          TauCeti.totalVariationOn volume Ω' w) := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hexp : (2 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
    rw [hdim, Nat.cast_ofNat, inv_one, ← two_mul,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  obtain ⟨C₀, hC₀⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (p := 1) (pstar := 2) (q := 2) (by norm_num) hexp hLip hb le_rfl
  refine ⟨C₀ + 1, fun w hw ↦ ?_⟩
  rcases eq_or_ne (TauCeti.totalVariationOn volume Ω' w) ∞ with htop | hfin
  · have hpos : (0 : ℝ≥0∞) < ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (show (0 : ℝ≥0) < C₀ + 1 by positivity)
    rw [htop, add_top, ENNReal.mul_top hpos.ne']; exact le_top
  obtain ⟨f, hf_smooth, hf_l1, hf_grad⟩ :=
    hw.locallyIntegrableOn.exists_contDiffOn_tendsto_setLIntegral_enorm_fderiv
  have hmeas_f : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω') := fun n ↦
    (hf_smooth n).continuousOn.aestronglyMeasurable Ω'.isOpen.measurableSet
  have hdiff_l1 : Tendsto (fun n ↦ eLpNorm (f n - w) 1 (volume.restrict Ω')) atTop (𝓝 0) :=
    hf_l1.congr fun n ↦
      (eLpNorm_one_eq_lintegral_eNorm ((hmeas_f n).sub hw.aestronglyMeasurable)).symm
  obtain ⟨ns, hns_mono, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hdiff_l1).exists_seq_tendsto_ae
  have hsub_l1 : Tendsto (fun k ↦ eLpNorm (f (ns k) - w) 1 (volume.restrict Ω')) atTop (𝓝 0) :=
    hdiff_l1.comp hns_mono.tendsto_atTop
  have hsub_grad :
      Tendsto (fun k ↦ ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume) atTop
        (𝓝 (TauCeti.totalVariationOn volume Ω' w)) :=
    hf_grad.comp hns_mono.tendsto_atTop
  have hev_diff : ∀ᶠ k in atTop, eLpNorm (f (ns k) - w) 1 (volume.restrict Ω') < ∞ :=
    hsub_l1.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hev_grad : ∀ᶠ k in atTop, ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume < ∞ :=
    hsub_grad.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hfin))
  have hev_bound : ∀ᶠ k in atTop, eLpNorm (f (ns k)) 2 (volume.restrict Ω') ≤
      ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm (f (ns k) - w) 1 (volume.restrict Ω') + eLpNorm w 1 (volume.restrict Ω') +
          ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume) := by
    filter_upwards [hev_diff, hev_grad] with k hk_diff hk_grad
    have hc1 : ContDiffOn ℝ 1 (f (ns k)) Ω' := (hf_smooth (ns k)).of_le (by norm_num)
    have hfk_mem : MemLp (f (ns k)) 1 (volume.restrict Ω') := by
      have hdiff_mem : MemLp (f (ns k) - w) 1 (volume.restrict Ω') := hk_diff
      simpa only [sub_add_cancel] using hdiff_mem.add (memLp_one_iff_integrable.mpr hw)
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (f (ns k))) (volume.restrict Ω') :=
      (hc1.continuousOn_fderiv_of_isOpen Ω'.isOpen le_rfl).aestronglyMeasurable
        Ω'.isOpen.measurableSet
    have hD_mem : MemLp (fderiv ℝ (f (ns k))) 1 (volume.restrict Ω') := by
      change eLpNorm (fderiv ℝ (f (ns k))) 1 (volume.restrict Ω') < ∞
      rwa [eLpNorm_one_eq_lintegral_eNorm hD_meas]
    obtain ⟨U, hU_val, hU_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hfk_mem hD_mem
        hc1.hasWeakFDerivOn_fderiv
    have hU_enorm : ‖U‖ₑ ≤ eLpNorm (f (ns k)) 1 (volume.restrict Ω') +
        ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume := by
      simpa only [eLpNorm_one_eq_lintegral_eNorm hD_meas] using
        TauCeti.W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hU_val hU_grad
    have htri : eLpNorm (f (ns k)) 1 (volume.restrict Ω') ≤
        eLpNorm (f (ns k) - w) 1 (volume.restrict Ω') + eLpNorm w 1 (volume.restrict Ω') := by
      simpa only [sub_add_cancel] using
        eLpNorm_add_le (f := f (ns k) - w) (g := w) (p := 1) (μ := volume.restrict Ω') le_rfl
    have hC₀_le : (C₀ : ℝ≥0∞) ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (le_add_of_nonneg_right zero_le_one : C₀ ≤ C₀ + 1)
    calc eLpNorm (f (ns k)) 2 (volume.restrict Ω')
        = eLpNorm (W1p.value U) 2 (volume.restrict Ω') := eLpNorm_congr_ae hU_val.symm
      _ ≤ (C₀ : ℝ≥0∞) * ‖U‖ₑ := hC₀ U
      _ ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) *
            (eLpNorm (f (ns k)) 1 (volume.restrict Ω') +
              ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume) :=
          mul_le_mul' hC₀_le hU_enorm
      _ ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) *
            (eLpNorm (f (ns k) - w) 1 (volume.restrict Ω') + eLpNorm w 1 (volume.restrict Ω') +
              ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume) := by gcongr
  have hrhs_tendsto :
      Tendsto (fun k ↦ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm (f (ns k) - w) 1 (volume.restrict Ω') + eLpNorm w 1 (volume.restrict Ω') +
            ∫⁻ x in Ω', ‖fderiv ℝ (f (ns k)) x‖ₑ ∂volume))
        atTop (𝓝 (((C₀ + 1 : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm w 1 (volume.restrict Ω') + TauCeti.totalVariationOn volume Ω' w))) := by
    have hsum := (hsub_l1.add (tendsto_const_nhds (x := eLpNorm w 1 (volume.restrict Ω')))).add
      hsub_grad
    rw [zero_add] at hsum
    exact ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.coe_ne_top)
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ hmeas_f (ns k)) w
    hw.aestronglyMeasurable hae).trans
    (hrhs_tendsto.liminf_eq ▸ liminf_le_liminf hev_bound)

/-- Two-dimensional Sobolev–Poincaré inequality `BV(Ω) ↪ L²(Ω)` on any nonempty bounded convex
open domain `Ω ⊆ ℝ²`: there exists a constant `C ≥ 0` depending only on `Ω` such that every
`u ∈ L¹(Ω)` satisfies `‖u - ⨍_Ω u‖_{L²(Ω)} ≤ C · |Du|(Ω)`. -/
theorem exists_bv_poincare_l2_of_convex
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ}, IntegrableOn u Ω volume →
        eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂volume) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C * TauCeti.totalVariationOn volume Ω u := by
  let e := euclideanTwoEquiv
  let Ω' : Opens (WithLp 2 (ℝ × ℝ)) := ⟨e '' (Ω : Set _), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × ℝ))) :=
    e.isometry.lipschitzWith.isBounded_image hΩ_bdd
  obtain ⟨L, hLip⟩ := convex_exists_isLipschitzDomainWith_two Ω'.isOpen
    (hΩ_conv.linear_image e.toLinearMap) (hΩ_ne.image e) hΩ'_bdd
  obtain ⟨C₀, hC₀⟩ := exists_bv_l2_le_of_isLipschitzDomainWith_two Ω' hLip hΩ'_bdd
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  let C_P : ℝ := μ.real (Metric.ball 0 1) *
    Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) / μ.real (Ω : Set _)
  have hC_P_nn : 0 ≤ C_P :=
    div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg Metric.diam_nonneg _)) measureReal_nonneg
  refine ⟨(C₀ : ℝ) * (C_P + 1), mul_nonneg C₀.coe_nonneg (by linarith), fun {u} hu ↦ ?_⟩
  have hΩ_fin : μ (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ :=
    (measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top
  have hΩ_ne_zero : μ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
    (Ω.isOpen.measure_pos μ hΩ_ne).ne'
  set c : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 2))), u y ∂μ
  set w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x - c
  have hw_int : IntegrableOn w Ω μ := hu.sub (integrableOn_const (hs := hΩ_fin.ne))
  have he_symm_mp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hpre : e.symm ⁻¹' (Ω : Set _) = (Ω' : Set _) := by
    ext y; change e.symm y ∈ (Ω : Set _) ↔ y ∈ e '' (Ω : Set _)
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, fun ⟨_, hx,
      hxy⟩ ↦ by simpa [← hxy] using hx⟩
  have hmp_res : MeasurePreserving e.symm (volume.restrict Ω') (μ.restrict Ω) := by
    have := he_symm_mp.restrict_preimage Ω.isOpen.measurableSet; rwa [hpre] at this
  have hw'_int : IntegrableOn (w ∘ e.symm) Ω' volume :=
    (hmp_res.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr hw_int
  have hw_l2_eq := (eLpNorm_comp_measurePreserving (p :=
    2) hw_int.aestronglyMeasurable hmp_res).symm
  have hw_l1_eq := (eLpNorm_comp_measurePreserving (p :=
    1) hw_int.aestronglyMeasurable hmp_res).symm
  have hw'_tv_eq : TauCeti.totalVariationOn volume Ω' (w ∘ e.symm) =
      TauCeti.totalVariationOn μ Ω w :=
    e.symm.totalVariationOn_comp he_symm_mp
      (fun y ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx) (fun x hx ↦ ⟨x, hx, rfl⟩)
  have hw_tv : TauCeti.totalVariationOn μ Ω w = TauCeti.totalVariationOn μ Ω u := by
    simpa only [w, sub_eq_add_neg] using
      TauCeti.totalVariationOn_add_const (μ := μ) (Ω := Ω) (u := u) (-c)
  have hw_l1 : eLpNorm w 1 (μ.restrict Ω) ≤
    ENNReal.ofReal C_P * TauCeti.totalVariationOn μ Ω u := by
    rw [eLpNorm_one_eq_lintegral_eNorm hw_int.aestronglyMeasurable]
    exact TauCeti.setLIntegral_enorm_sub_setAverage_le_mul_totalVariationOn_of_convex
      hΩ_conv hΩ_bdd hu.locallyIntegrableOn Set.Subset.rfl hΩ_ne_zero
  have hC_eq : ENNReal.ofReal ((C₀ : ℝ) * (C_P + 1)) = (C₀ : ℝ≥0∞) * (ENNReal.ofReal C_P + 1) := by
    rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_add hC_P_nn zero_le_one, ENNReal.ofReal_one]
  calc eLpNorm w 2 (μ.restrict Ω)
      = eLpNorm (w ∘ e.symm) 2 (volume.restrict Ω') := hw_l2_eq
    _ ≤ (C₀ : ℝ≥0∞) * (eLpNorm (w ∘ e.symm) 1 (volume.restrict Ω') +
          TauCeti.totalVariationOn volume Ω' (w ∘ e.symm)) := hC₀ (w ∘ e.symm) hw'_int
    _ = (C₀ : ℝ≥0∞) * (eLpNorm w 1 (μ.restrict Ω) + TauCeti.totalVariationOn μ Ω u) := by
        rw [← hw_l1_eq, hw'_tv_eq, hw_tv]
    _ ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal C_P * TauCeti.totalVariationOn μ Ω u +
          TauCeti.totalVariationOn μ Ω u) := by gcongr
    _ = (C₀ : ℝ≥0∞) * (ENNReal.ofReal C_P + 1) * TauCeti.totalVariationOn μ Ω u := by
        rw [mul_assoc]; congr 1; ring
    _ = ENNReal.ofReal ((C₀ : ℝ) * (C_P + 1)) * TauCeti.totalVariationOn μ Ω u := by rw [hC_eq]

end Papers.arxiv_1804_09991

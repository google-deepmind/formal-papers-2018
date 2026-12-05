module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Criterion of reality
   of zeros in a polynomial sequence satisfying a three-term recurrence relation",
   arXiv:1812.08601, https://arxiv.org/abs/1812.08601. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_08601.LocalNormalForm

import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Real Preimage Curve $\widetilde{\Gamma_Q}$, Lemma 4, and Jordan-Oval Boundary Surjectivity

This module formalizes Lemma 4 of Innocent Ndikubwayo, "Criterion of reality of zeros in a
polynomial sequence satisfying a three-term recurrence relation" (`arXiv:1812.08601`),
including the sharp component dichotomy and exact real-critical-point characterization of
$\overline{\widetilde{\Gamma_Q} \setminus \mathbb{R}P^1} \cap \mathbb{R}P^1$, explicit
counterexamples documenting the subtle discrepancy in part (c) at even-order real critical points
and non-real critical points on $\widetilde{\Gamma_Q}$, and the Jordan-oval interior mapping
lemma used in the necessity proof of Theorem 5(b).

## Main declarations

* `Papers.arxiv_1812_08601.RP1_subset_tildeGammaQ`,
  `Papers.arxiv_1812_08601.conjCP1_image_tildeGammaQ`,
  `Papers.arxiv_1812_08601.exists_real_chart_normalForm_ratMapReal`,
  `Papers.arxiv_1812_08601.closure_tildeGammaQ_diff_RP1_inter_RP1_eq`,
  `Papers.arxiv_1812_08601.tildeGammaQ_component_dichotomy`
* `Papers.arxiv_1812_08601.lemma4c_even_order_swap_counterexample`,
  `Papers.arxiv_1812_08601.lemma4c_figure1_nonreal_critical_on_tildeGammaQ`
* `Papers.arxiv_1812_08601.exists_nonreal_gammaQReal_of_isJordanCurve_disjoint_RP1`
-/

namespace Papers.arxiv_1812_08601

open Complex Filter Function OnePoint Polynomial Set Topology
open scoped Manifold

public section

section LemmaFour

open TauCeti.RiemannSurface

/-- Real-preserving rational maps map `RP1` into `RP1`, so `RP1 ⊆ tildeGammaQ Q₁ Q₂`. -/
theorem RP1_subset_tildeGammaQ (Q₁ Q₂ : ℝ[X]) : RP1 ⊆ tildeGammaQ Q₁ Q₂ :=
  fun _ hp ↦ (mem_tildeGammaQ_iff Q₁ Q₂ _).mpr (ratMapReal_mem_RP1_of_mem_RP1 (Q₁ ^ 2) Q₂ hp)

/-- `tildeGammaQ Q₁ Q₂` is invariant under complex conjugation `conjCP1`. -/
theorem conjCP1_image_tildeGammaQ (Q₁ Q₂ : ℝ[X]) :
    conjCP1 '' tildeGammaQ Q₁ Q₂ = tildeGammaQ Q₁ Q₂ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_tildeGammaQ_iff] at hq ⊢
    rw [ratMapReal_conjCP1, mem_RP1_iff_conjCP1_eq, conjCP1_conjCP1]
    exact ((mem_RP1_iff_conjCP1_eq _).mp hq).symm
  · intro hp
    rw [mem_tildeGammaQ_iff] at hp
    refine ⟨conjCP1 p, ?_, conjCP1_conjCP1 p⟩
    rw [mem_tildeGammaQ_iff, ratMapReal_conjCP1, mem_RP1_iff_conjCP1_eq, conjCP1_conjCP1]
    exact ((mem_RP1_iff_conjCP1_eq _).mp hp).symm

/-- Non-critical points of a non-constant real rational map `P / Q` in `RP1` are isolated from
the non-real locus `(ratMapReal P Q ⁻¹' RP1) \ RP1`. -/
theorem not_mem_closure_realPreimage_diff_RP1_of_not_isCriticalPoint {P Q : ℝ[X]}
    (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P.map (algebraMap ℝ ℂ) ≠ C c * Q.map (algebraMap ℝ ℂ))
    {p : CP1} (hp : p ∈ RP1)
    (hcrit : ¬ IsCriticalPoint (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) p) :
    p ∉ closure ((ratMapReal P Q ⁻¹' RP1) \ RP1) := by
  have hQℂ : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ
  have hcopℂ : IsCoprime (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) :=
    hcop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  let F := ratFiniteMap (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) hcopℂ hQℂ hnc
  have hloc_pos : 0 < localMultiplicity (ratMero (P.map (algebraMap ℝ ℂ))
      (Q.map (algebraMap ℝ ℂ))) p := by
    have hF_loc : localMultiplicity F p =
        localMultiplicity (ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))) p :=
      localMultiplicity_congr (Filter.Eventually.of_forall fun y ↦ by
        rw [coe_ratFiniteMap, ratMap_eq_ratMero _ hQℂ])
    rw [← hF_loc]
    exact localMultiplicity_pos (f := F) p
  have hloc1 : localMultiplicity (ratMero (P.map (algebraMap ℝ ℂ))
      (Q.map (algebraMap ℝ ℂ))) p = 1 := by
    rw [isCriticalPoint_iff_one_lt_localMultiplicity _ hQℂ] at hcrit
    omega
  obtain ⟨U, hU_nhds, hU_inj⟩ :=
    (localMultiplicity_eq_one_iff
      (Filter.Eventually.of_forall fun y ↦
        (ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))).mdifferentiable y)).mp hloc1
  let V : Set CP1 := U ∩ conjCP1 ⁻¹' U
  have hV_nhds : V ∈ 𝓝 p := by
    refine Filter.inter_mem hU_nhds ?_
    have hp_conj : conjCP1 p = p := (mem_RP1_iff_conjCP1_eq p).mp hp
    have htend : Tendsto conjCP1 (𝓝 p) (𝓝 p) := by
      simpa [hp_conj] using (conjCP1.continuous.continuousAt (x := p)).tendsto
    exact htend hU_nhds
  intro hcl
  obtain ⟨q, hqV, hqpre, hqnot⟩ := (mem_closure_iff_nhds.mp hcl) V hV_nhds
  have hf_eq : ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) (conjCP1 q) =
      ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) q := by
    rw [← ratMap_eq_ratMero _ hQℂ, ← ratMapReal_def, ratMapReal_conjCP1,
      (mem_RP1_iff_conjCP1_eq _).mp hqpre]
  have hqc : conjCP1 q = q := hU_inj hqV.2 hqV.1 hf_eq
  exact hqnot ((mem_RP1_iff_conjCP1_eq q).mpr hqc)

private theorem chart_conj_comm (e : OpenPartialHomeomorph CP1 ℂ)
    (he : e = OnePoint.affineChart ∨ e = OnePoint.invChart) :
    (∀ p ∈ e.source, conjCP1 p ∈ e.source ∧ e (conjCP1 p) = starRingEnd ℂ (e p)) ∧
    (∀ w ∈ e.target, starRingEnd ℂ w ∈ e.target ∧
      e.symm (starRingEnd ℂ w) = conjCP1 (e.symm w)) := by
  rcases he with rfl | rfl
  · constructor
    · intro p hp
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hp)
      simp
    · intro w _
      simp
  · constructor
    · intro p hp
      induction p using OnePoint.rec with
      | infty => simp
      | coe z =>
        have hz : z ≠ 0 := by simpa using hp
        simp [hz]
    · intro w _
      by_cases hw : w = 0
      · subst hw
        simp
      · have hwc : starRingEnd ℂ w ≠ 0 := by simpa using hw
        simp [OnePoint.invChart_symm_of_ne_zero hw, OnePoint.invChart_symm_of_ne_zero hwc]

/-- Chart-level real normal form for a non-constant real rational map `P / Q` at any real point
`p ∈ RP1` (finite or `∞`), yielding conjugation-equivariant local coordinate chart `e_dom` at `p`,
target chart `e_tgt` at `f p`, and local form `e_tgt (f (e_dom.symm z)) - y₀ = s * (φ z)^m`
where `m = localMultiplicity (ratMero P Q) p`. -/
theorem exists_real_chart_normalForm_ratMapReal {P Q : ℝ[X]} (hcop : IsCoprime P Q)
    (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P.map (algebraMap ℝ ℂ) ≠ C c * Q.map (algebraMap ℝ ℂ))
    {p : CP1} (hp : p ∈ RP1) :
    ∃ (e_dom e_tgt : OpenPartialHomeomorph CP1 ℂ) (x₀ y₀ s : ℝ) (U : Set ℂ) (r : ℝ)
      (φ : OpenPartialHomeomorph ℂ ℂ),
      (e_dom = OnePoint.affineChart ∨ e_dom = OnePoint.invChart) ∧
      (e_tgt = OnePoint.affineChart ∨ e_tgt = OnePoint.invChart) ∧
      p ∈ e_dom.source ∧ ratMapReal P Q p ∈ e_tgt.source ∧
      e_dom p = (x₀ : ℂ) ∧ e_tgt (ratMapReal P Q p) = (y₀ : ℂ) ∧
      (s = 1 ∨ s = -1) ∧ IsOpen U ∧ (x₀ : ℂ) ∈ U ∧ 0 < r ∧
      U ⊆ e_dom.target ∧ (∀ z ∈ U, ratMapReal P Q (e_dom.symm z) ∈ e_tgt.source) ∧
      (∀ z ∈ U, starRingEnd ℂ z ∈ U) ∧
      φ.source = U ∧ φ.target = Metric.ball (0 : ℂ) r ∧ φ (x₀ : ℂ) = 0 ∧
      (∀ z ∈ U, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z)) ∧
      (∀ z ∈ U, (φ z).im = 0 ↔ z.im = 0) ∧
      ∀ z ∈ U, e_tgt (ratMapReal P Q (e_dom.symm z)) - (y₀ : ℂ) =
        (s : ℂ) * (φ z) ^ (localMultiplicity (ratMero (P.map (algebraMap ℝ ℂ))
          (Q.map (algebraMap ℝ ℂ))) p) := by
  have hQℂ : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ
  have hcopℂ : IsCoprime (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) :=
    hcop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  let F := ratFiniteMap (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) hcopℂ hQℂ hnc
  let f := ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))
  have hf_eq : ∀ q, ratMapReal P Q q = f q := fun q ↦ by
    rw [ratMapReal_def, ratMap_eq_ratMero _ hQℂ]
  have hchoose : ∀ q ∈ RP1, ∃ (e : OpenPartialHomeomorph CP1 ℂ) (t : ℝ),
      (e = OnePoint.affineChart ∨ e = OnePoint.invChart) ∧ q ∈ e.source ∧ e q = (t : ℂ) := by
    intro q hq
    rcases (mem_RP1_iff q).mp hq with rfl | ⟨t, rfl⟩
    · exact ⟨OnePoint.invChart, 0, Or.inr rfl, by simp, by simp⟩
    · exact ⟨OnePoint.affineChart, t, Or.inl rfl, by simp, by simp⟩
  obtain ⟨e_dom, x₀, he_dom, hp_src, hep⟩ := hchoose p hp
  obtain ⟨e_tgt, y₀, he_tgt, hfp_src, hefp⟩ :=
    hchoose (ratMapReal P Q p) (ratMapReal_mem_RP1_of_mem_RP1 P Q hp)
  have he_dom_atlas : e_dom ∈ atlas ℂ CP1 :=
    he_dom.elim (fun h ↦ h ▸ Or.inl rfl) (fun h ↦ h ▸ Or.inr rfl)
  have he_tgt_atlas' : e_tgt ∈ atlas ℂ CP1 :=
    he_tgt.elim (fun h ↦ h ▸ Or.inl rfl) (fun h ↦ h ▸ Or.inr rfl)
  let g : ℂ → ℂ := fun z ↦ e_tgt (f (e_dom.symm z)) - (y₀ : ℂ)
  have hx₀_tgt : (x₀ : ℂ) ∈ e_dom.target := hep ▸ e_dom.map_source hp_src
  have hsymm_x₀ : e_dom.symm (x₀ : ℂ) = p := by rw [← hep, e_dom.left_inv hp_src]
  have hg_ana : AnalyticAt ℂ g (x₀ : ℂ) := by
    have hmd : ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_tgt ∘ f) q := by
      have hsrc_ev : ∀ᶠ q in 𝓝 p, f q ∈ e_tgt.source :=
        f.continuous.continuousAt.eventually (e_tgt.open_source.mem_nhds (by rwa [← hf_eq]))
      filter_upwards [hsrc_ev] with q hq
      exact (mdifferentiableAt_atlas (I := 𝓘(ℂ)) he_tgt_atlas' hq).comp q (f.mdifferentiable q)
    have hcomp : ∀ᶠ w in 𝓝 (x₀ : ℂ), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_tgt ∘ f) (e_dom.symm w) := by
      have htend : Tendsto e_dom.symm (𝓝 (x₀ : ℂ)) (𝓝 p) := by
        simpa [hsymm_x₀] using (e_dom.continuousAt_symm hx₀_tgt).tendsto
      exact htend.eventually hmd
    have hdiff : ∀ᶠ w in 𝓝 (x₀ : ℂ), DifferentiableAt ℂ (fun u ↦ e_tgt (f (e_dom.symm u))) w := by
      filter_upwards [hcomp, e_dom.open_target.mem_nhds hx₀_tgt] with w hw hwt
      have hsymm := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) he_dom_atlas hwt
      exact mdifferentiableAt_iff_differentiableAt.mp (hw.comp w hsymm)
    exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff).sub analyticAt_const
  have hg0 : g (x₀ : ℂ) = 0 := by
    simp only [g, hsymm_x₀, ← hf_eq, hefp, sub_self]
  have hloc_eq : localMultiplicity f p = analyticOrderNatAt g (x₀ : ℂ) := by
    have hchart := localMultiplicity_eq_analyticOrderNatAt (f := f) (x := p)
      (e := e_dom) (e' := e_tgt)
      (IsManifold.subset_maximalAtlas he_dom_atlas)
      (IsManifold.subset_maximalAtlas he_tgt_atlas')
      hp_src (by rwa [← hf_eq])
      (Filter.Eventually.of_forall fun q ↦ f.mdifferentiable q)
    simpa only [hep, ← hf_eq, hefp, g] using hchart
  have hloc_pos : 0 < localMultiplicity f p := by
    have hF_loc : localMultiplicity F p = localMultiplicity f p :=
      localMultiplicity_congr (Filter.Eventually.of_forall fun q ↦ by
        rw [coe_ratFiniteMap, ratMap_eq_ratMero _ hQℂ])
    rw [← hF_loc]
    exact localMultiplicity_pos (f := F) p
  have hg_nc : ¬ EventuallyConst g (𝓝 (x₀ : ℂ)) := by
    intro hc
    obtain ⟨c, hceq⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hc
    have hc0 : c = 0 := (hceq.self_of_nhds).symm.trans hg0
    have h0 : analyticOrderNatAt g (x₀ : ℂ) = 0 := by
      rw [analyticOrderNatAt]
      have htop : analyticOrderAt g (x₀ : ℂ) = ⊤ :=
        analyticOrderAt_eq_top.mpr (by
          filter_upwards [hceq] with w hw
          rw [hw, hc0])
      simp [htop]
    omega
  have hg_conj : ∀ᶠ z in 𝓝 (x₀ : ℂ), g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
    have hdom_ev : ∀ᶠ z in 𝓝 (x₀ : ℂ), z ∈ e_dom.target := e_dom.open_target.mem_nhds hx₀_tgt
    have htgt_ev : ∀ᶠ z in 𝓝 (x₀ : ℂ), f (e_dom.symm z) ∈ e_tgt.source := by
      have htend : Tendsto (f ∘ e_dom.symm) (𝓝 (x₀ : ℂ)) (𝓝 (f p)) := by
        have h1 : Tendsto e_dom.symm (𝓝 (x₀ : ℂ)) (𝓝 p) := by
          simpa [hsymm_x₀] using (e_dom.continuousAt_symm hx₀_tgt).tendsto
        exact f.continuous.continuousAt.tendsto.comp h1
      exact htend.eventually (e_tgt.open_source.mem_nhds (by rwa [← hf_eq]))
    filter_upwards [hdom_ev, htgt_ev] with z hzd hzt
    have h1 := (chart_conj_comm e_dom he_dom).2 z hzd
    have h2 := (chart_conj_comm e_tgt he_tgt).1 (f (e_dom.symm z)) hzt
    have h2' := h2.2
    rw [← hf_eq] at h2'
    simp only [g, h1.2, ← hf_eq, ratMapReal_conjCP1, h2', map_sub, Complex.conj_ofReal]
  obtain ⟨s, U₀, r₀, φ₀, hs, hU₀o, hx₀U₀, hr₀, hU₀c, hsrc₀, htgt₀, hφ0, hφc, hφim, hg_eq₀⟩ :=
    exists_real_local_pow_normalForm hg_ana hg0 hg_nc hg_conj
  have hmem_dom : U₀ ∩ e_dom.target ∩ (fun z ↦ f (e_dom.symm z)) ⁻¹' e_tgt.source ∈ 𝓝 (x₀ : ℂ) := by
    have hopen3 : IsOpen (e_dom.target ∩ (fun z ↦ f (e_dom.symm z)) ⁻¹' e_tgt.source) := by
      have hcont : ContinuousOn (fun z ↦ f (e_dom.symm z)) e_dom.target :=
        f.continuous.comp_continuousOn e_dom.continuousOn_symm
      exact hcont.isOpen_inter_preimage e_dom.open_target e_tgt.open_source
    have h3 : (x₀ : ℂ) ∈ e_dom.target ∩ (fun z ↦ f (e_dom.symm z)) ⁻¹' e_tgt.source :=
      ⟨hx₀_tgt, by simpa [hsymm_x₀, ← hf_eq] using hfp_src⟩
    have := Filter.inter_mem (hU₀o.mem_nhds hx₀U₀) (hopen3.mem_nhds h3)
    simpa only [Set.inter_assoc] using this
  have htgt_nhds : φ₀ '' (U₀ ∩ e_dom.target ∩ (fun z ↦ f (e_dom.symm z)) ⁻¹' e_tgt.source) ∈
      𝓝 (0 : ℂ) := by
    have hmem := φ₀.image_mem_nhds (hsrc₀ ▸ hx₀U₀) hmem_dom
    rwa [hφ0] at hmem
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp htgt_nhds
  set r := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁_pos
  let φ : OpenPartialHomeomorph ℂ ℂ := φ₀.restr (φ₀.source ∩ φ₀ ⁻¹' Metric.ball 0 r)
  have hopen_s : IsOpen (φ₀.source ∩ φ₀ ⁻¹' Metric.ball 0 r) :=
    φ₀.isOpen_inter_preimage Metric.isOpen_ball
  have hφ_src : φ.source = U₀ ∩ φ₀ ⁻¹' Metric.ball 0 r := by
    change φ₀.source ∩ interior (φ₀.source ∩ φ₀ ⁻¹' Metric.ball 0 r) = _
    rw [hopen_s.interior_eq, hsrc₀]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have hφ_tgt : φ.target = Metric.ball 0 r := by
    ext y
    change y ∈ φ₀.target ∩ φ₀.symm ⁻¹' interior (φ₀.source ∩ φ₀ ⁻¹' Metric.ball 0 r) ↔ _
    rw [hopen_s.interior_eq]
    constructor
    · rintro ⟨hy_tgt, _, hy_ball⟩
      simpa only [Set.mem_preimage, φ₀.right_inv hy_tgt] using hy_ball
    · intro hy
      have hy0 : y ∈ φ₀.target := htgt₀ ▸ Metric.ball_subset_ball (min_le_left _ _) hy
      exact ⟨hy0, φ₀.map_target hy0, by simpa only [Set.mem_preimage, φ₀.right_inv hy0] using hy⟩
  have hφ_sub : φ.source ⊆ U₀ ∩ e_dom.target ∩ (fun z ↦ f (e_dom.symm z)) ⁻¹' e_tgt.source := by
    intro z hz
    rw [hφ_src] at hz
    have hball1 : φ₀ z ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_right _ _) hz.2
    obtain ⟨w, hw, hwe⟩ := hr₁_sub hball1
    have hzw : z = w := φ₀.injOn (hsrc₀ ▸ hz.1) (hsrc₀ ▸ hw.1.1) hwe.symm
    exact hzw ▸ hw
  have hφ_conj_src : ∀ z ∈ φ.source, starRingEnd ℂ z ∈ φ.source := by
    intro z hz
    rw [hφ_src] at hz ⊢
    refine ⟨hU₀c z hz.1, ?_⟩
    simp only [Set.mem_preimage, hφc z hz.1, Metric.mem_ball, dist_zero_right, Complex.norm_conj]
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  refine ⟨e_dom, e_tgt, x₀, y₀, s, φ.source, r, φ, he_dom, he_tgt, hp_src, hfp_src, hep, hefp,
    hs, φ.open_source, ?_, hr_pos, fun z hz ↦ (hφ_sub hz).1.2, fun z hz ↦ by
      rw [hf_eq]
      exact (hφ_sub hz).2,
    hφ_conj_src, rfl, hφ_tgt, hφ0, fun z hz ↦ hφc z (hφ_sub hz).1.1,
    fun z hz ↦ hφim z (hφ_sub hz).1.1, fun z hz ↦ ?_⟩
  · rw [hφ_src]
    exact ⟨hx₀U₀, by simp [hφ0, hr_pos]⟩
  · rw [hf_eq, hloc_eq]
    exact hg_eq₀ z (hφ_sub hz).1.1

/-- Every real critical point of a non-constant coprime real rational map `P / Q` lies in the
closure of the non-real locus `(ratMapReal P Q ⁻¹' RP1) \ RP1`. -/
theorem mem_closure_realPreimage_diff_RP1_of_isCriticalPoint {P Q : ℝ[X]} (hcop : IsCoprime P Q)
    (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P.map (algebraMap ℝ ℂ) ≠ C c * Q.map (algebraMap ℝ ℂ))
    {p : CP1} (hp : p ∈ RP1)
    (hcrit : IsCriticalPoint (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) p) :
    p ∈ closure ((ratMapReal P Q ⁻¹' RP1) \ RP1) := by
  have hQℂ : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ
  obtain ⟨e_dom, e_tgt, x₀, y₀, s, U, r, φ, he_dom, he_tgt, hp_src, _, hep, _, _, _, hx₀U, hr,
    hU_dom, hU_tgt, _, hsrc, htgt, hφ0, _, hφim, hgeq⟩ :=
    exists_real_chart_normalForm_ratMapReal hcop hQ hnc hp
  set m := localMultiplicity (ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))) p
  have hm2 : 2 ≤ m := (isCriticalPoint_iff_one_lt_localMultiplicity _ hQℂ p).mp hcrit
  rw [mem_closure_iff]
  intro W hWo hpW
  have hpreW : IsOpen (U ∩ e_dom.symm ⁻¹' W) := by
    have hcont : ContinuousOn e_dom.symm U := e_dom.continuousOn_symm.mono hU_dom
    exact hcont.isOpen_inter_preimage (hsrc ▸ φ.open_source) hWo
  have hx₀W : (x₀ : ℂ) ∈ U ∩ e_dom.symm ⁻¹' W := by
    refine ⟨hx₀U, ?_⟩
    simp only [Set.mem_preimage, ← hep, e_dom.left_inv hp_src, hpW]
  have hnhds0 : φ '' (U ∩ e_dom.symm ⁻¹' W) ∈ 𝓝 (0 : ℂ) := by
    have hmem := φ.image_mem_nhds (hsrc ▸ hx₀U) (hpreW.mem_nhds hx₀W)
    rwa [hφ0] at hmem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds0
  set ρ : ℝ := min (r / 2) (δ / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ_lt_δ : ρ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let u : ℂ := (ρ : ℂ) * Complex.exp (((1 : ℝ) * Real.pi / (m : ℝ) : ℝ) * Complex.I)
  have hu_ballδ : u ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ_lt_δ
  obtain ⟨z, ⟨hzU, hzW⟩, hφz⟩ := hδ_sub hu_ballδ
  have hθ_pos : 0 < (1 : ℝ) * Real.pi / (m : ℝ) := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ_lt : (1 : ℝ) * Real.pi / (m : ℝ) < Real.pi := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hm']
    have hm2' : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
    nlinarith [Real.pi_pos]
  have hu_im : u.im ≠ 0 := by
    simp only [u, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_ne_zero hρ_pos.ne' (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hz_im : z.im ≠ 0 := fun h0 ↦ hu_im (hφz ▸ (hφim z hzU).mpr h0)
  let q : CP1 := e_dom.symm z
  have hq_not_RP1 : q ∉ RP1 := by
    intro hqRP
    have hconj_q : conjCP1 q = q := (mem_RP1_iff_conjCP1_eq q).mp hqRP
    have h1 := (chart_conj_comm e_dom he_dom).2 z (hU_dom hzU)
    have hzc : starRingEnd ℂ z = z := by
      have heq := congrArg e_dom h1.2
      rw [hconj_q, e_dom.right_inv (hU_dom hzU), e_dom.right_inv h1.1] at heq
      exact heq
    exact hz_im (Complex.conj_eq_iff_im.mp hzc)
  have hq_pre : ratMapReal P Q q ∈ RP1 := by
    have hu_pow : u ^ m = (-((ρ ^ m : ℝ) : ℂ)) := by
      simp only [u, mul_pow, ← Complex.exp_nat_mul]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (m : ℂ) * ((((1 : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          Real.pi * Complex.I := by
        push_cast
        field_simp [hm0]
      rw [harg, Complex.exp_pi_mul_I]
      push_cast
      ring
    have heq := hgeq z hzU
    rw [hφz, hu_pow] at heq
    have hval_im : (e_tgt (ratMapReal P Q q)).im = 0 := by
      have hre : e_tgt (ratMapReal P Q q) = (((y₀ - s * ρ ^ m : ℝ) : ℂ)) := by
        have h1 : e_tgt (ratMapReal P Q q) = (y₀ : ℂ) + (s : ℂ) * (-((ρ ^ m : ℝ) : ℂ)) :=
          eq_add_of_sub_eq' heq
        rw [h1]
        push_cast
        ring
      rw [hre, Complex.ofReal_im]
    have h2 := (chart_conj_comm e_tgt he_tgt).1 (ratMapReal P Q q) (hU_tgt z hzU)
    have hconj_eq : e_tgt (conjCP1 (ratMapReal P Q q)) = e_tgt (ratMapReal P Q q) := by
      rw [h2.2, Complex.conj_eq_iff_im.mpr hval_im]
    exact (mem_RP1_iff_conjCP1_eq _).mpr (e_tgt.injOn h2.1 (hU_tgt z hzU) hconj_eq)
  exact ⟨q, hzW, hq_pre, hq_not_RP1⟩

/-- Exact characterization of the intersection of the closure of the non-real locus of
$\widetilde{\Gamma_Q}$ with $\mathbb{R}P^1$: it equals the exact set of real critical points
of $f = Q_1^2 / Q_2$ in $\mathbb{R}P^1$ (including $\infty$). -/
theorem closure_tildeGammaQ_diff_RP1_inter_RP1_eq {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) :
    closure (tildeGammaQ Q₁ Q₂ \ RP1) ∩ RP1 =
      {p : CP1 | p ∈ RP1 ∧
        IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, tildeGammaQ_def]
  constructor
  · rintro ⟨hcl, hp⟩
    refine ⟨hp, ?_⟩
    by_contra hncrit
    exact not_mem_closure_realPreimage_diff_RP1_of_not_isCriticalPoint (hcop.pow_left (m := 2))
      hQ₂ hnc hp hncrit hcl
  · rintro ⟨hp, hcrit⟩
    exact ⟨mem_closure_realPreimage_diff_RP1_of_isCriticalPoint (hcop.pow_left (m := 2))
      hQ₂ hnc hp hcrit, hp⟩

/-- Sharp structural dichotomy for connected components of `tildeGammaQ Q₁ Q₂ \ RP1`:
every connected component `C` lies wholly in `HPlus` or wholly in `HMinus`, is disjoint from its
complex conjugate `conjCP1 '' C` (which is also a connected component of `tildeGammaQ \ RP1`), and
either `Disjoint (closure C) RP1` or `(closure C ∩ RP1).Nonempty` with every point of
`closure C ∩ RP1` a real critical point of `f`. -/
theorem tildeGammaQ_component_dichotomy {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    {p : CP1} (hp : p ∈ tildeGammaQ Q₁ Q₂ \ RP1) :
    let C := connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) p
    (C ⊆ HPlus ∨ C ⊆ HMinus) ∧
    Disjoint C (conjCP1 '' C) ∧
    conjCP1 '' C = connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p) ∧
    (Disjoint (closure C) RP1 ∨
      ((closure C ∩ RP1).Nonempty ∧
        ∀ q ∈ closure C ∩ RP1,
          IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) q)) := by
  intro C
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hp
  have hC_sub : C ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := connectedComponentIn_subset _ _
  have hC_half : C ⊆ HPlus ∨ C ⊆ HMinus := by
    have hsub : C ⊆ HPlus ∪ HMinus := by
      rw [HPlus_union_HMinus_eq_compl_RP1]
      exact fun q hq ↦ (hC_sub hq).2
    by_cases hne : (C ∩ HPlus).Nonempty
    · left
      have hdisj2 : Disjoint HPlus HMinus := disjoint_HPlus_HMinus
      have hempty : C ∩ HMinus = ∅ := by
        by_contra hne2
        have hne2' : (C ∩ HMinus).Nonempty := Set.nonempty_iff_ne_empty.mpr hne2
        obtain ⟨q, hqC, hq1, hq2⟩ :=
          hC_conn.isPreconnected HPlus HMinus isOpen_HPlus isOpen_HMinus hsub hne hne2'
        exact Set.disjoint_left.mp hdisj2 hq1 hq2
      intro q hq
      rcases hsub hq with h1 | h2
      · exact h1
      · exact (Set.eq_empty_iff_forall_notMem.mp hempty q ⟨hq, h2⟩).elim
    · right
      intro q hq
      rcases hsub hq with h1 | h2
      · exact (hne ⟨q, hq, h1⟩).elim
      · exact h2
  have hdisj_conj : Disjoint C (conjCP1 '' C) := by
    rcases hC_half with hplus | hminus
    · exact disjoint_HPlus_HMinus.mono hplus (conjCP1_image_HPlus ▸ Set.image_mono hplus)
    · exact disjoint_HPlus_HMinus.symm.mono hminus (conjCP1_image_HMinus ▸ Set.image_mono hminus)
  have hset_inv : conjCP1 '' (tildeGammaQ Q₁ Q₂ \ RP1) = tildeGammaQ Q₁ Q₂ \ RP1 := by
    ext q
    constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← conjCP1_image_tildeGammaQ Q₁ Q₂]
        exact ⟨r, hr1, rfl⟩
      · intro hcr
        have hr_eq : conjCP1 (conjCP1 r) = conjCP1 r := (mem_RP1_iff_conjCP1_eq _).mp hcr
        rw [conjCP1_conjCP1] at hr_eq
        exact hr2 ((mem_RP1_iff_conjCP1_eq r).mpr hr_eq.symm)
    · rintro ⟨hq1, hq2⟩
      refine ⟨conjCP1 q, ⟨?_, ?_⟩, conjCP1_conjCP1 q⟩
      · rw [← conjCP1_image_tildeGammaQ Q₁ Q₂]
        exact ⟨q, hq1, rfl⟩
      · intro hcr
        have hq_eq := (mem_RP1_iff_conjCP1_eq _).mp hcr
        rw [conjCP1_conjCP1] at hq_eq
        exact hq2 ((mem_RP1_iff_conjCP1_eq q).mpr hq_eq.symm)
  have hconj_comp :
      conjCP1 '' C = connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p) := by
    apply Set.Subset.antisymm
    · have hconn' : IsPreconnected (conjCP1 '' C) :=
        hC_conn.isPreconnected.image _ conjCP1.continuous.continuousOn
      have hsub' : conjCP1 '' C ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := by
        rw [← hset_inv]
        exact Set.image_mono hC_sub
      have hmem' : conjCP1 p ∈ conjCP1 '' C := ⟨p, mem_connectedComponentIn hp, rfl⟩
      exact hconn'.subset_connectedComponentIn hmem' hsub'
    · intro q hq
      have hcp : conjCP1 p ∈ tildeGammaQ Q₁ Q₂ \ RP1 := hset_inv ▸ ⟨p, hp, rfl⟩
      have hconn_c : IsConnected (connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p)) :=
        isConnected_connectedComponentIn_iff.mpr hcp
      have hsub_c0 :
          connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p) ⊆
            tildeGammaQ Q₁ Q₂ \ RP1 := connectedComponentIn_subset _ _
      have hsub_c :
          conjCP1 '' connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p) ⊆
            tildeGammaQ Q₁ Q₂ \ RP1 :=
        (Set.image_mono hsub_c0).trans_eq hset_inv
      have hp_mem : p ∈ conjCP1 '' connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p) :=
        ⟨conjCP1 p, mem_connectedComponentIn hcp, conjCP1_conjCP1 p⟩
      have hback :
          conjCP1 '' connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (conjCP1 p) ⊆ C :=
        (hconn_c.isPreconnected.image _ conjCP1.continuous.continuousOn).subset_connectedComponentIn
          hp_mem hsub_c
      exact ⟨conjCP1 q, hback ⟨q, hq, rfl⟩, conjCP1_conjCP1 q⟩
  refine ⟨hC_half, hdisj_conj, hconj_comp, ?_⟩
  by_cases hinter : (closure C ∩ RP1).Nonempty
  · right
    refine ⟨hinter, fun q ⟨hqcl, hqRP⟩ ↦ ?_⟩
    have hq_mem : q ∈ closure (tildeGammaQ Q₁ Q₂ \ RP1) ∩ RP1 :=
      ⟨closure_mono hC_sub hqcl, hqRP⟩
    rw [closure_tildeGammaQ_diff_RP1_inter_RP1_eq hcop hQ₂ hnc] at hq_mem
    exact hq_mem.2
  · left
    rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp hinter

/-- Counterexample to self-conjugacy of individual smooth crossing ovals:
for `Q₁(x) = 1`, `Q₂(x) = x^3 - 1`, `x = 0` is a real critical point of even order `2`, and the
smooth Jordan curve `L₁ = {t * exp(i π / 3) | t ∈ ℝ} ∪ {∞}` lies in `tildeGammaQ Q₁ Q₂` and
crosses `RP1` at `0` and `∞`, yet `conjCP1 '' L₁ ≠ L₁`. -/
theorem lemma4c_even_order_swap_counterexample :
    let Q₁ : ℝ[X] := 1
    let Q₂ : ℝ[X] := X ^ 3 - 1
    let ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    let L₁ : Set CP1 := insert ∞ (((↑) : ℂ → CP1) '' Set.range fun t : ℝ ↦ (t : ℂ) * ω)
    IsCoprime Q₁ Q₂ ∧
    criticalOrder ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) ((0 : ℂ) : CP1) = 2 ∧
    TauCeti.IsJordanCurve L₁ ∧
    L₁ ⊆ tildeGammaQ Q₁ Q₂ ∧
    ((0 : ℂ) : CP1) ∈ L₁ ∩ RP1 ∧
    conjCP1 '' L₁ ≠ L₁ := by
  intro Q₁ Q₂ ω L₁
  have hcop : IsCoprime Q₁ Q₂ := isCoprime_one_left
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) := by
    simpa [Q₁] using isCoprime_one_left
  have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [Q₂] at he
  have hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) := by
    intro c hc
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) hc
    have h1 := congrArg (Polynomial.eval (1 : ℂ)) hc
    simp [Q₁, Q₂] at h0 h1
  have hord : criticalOrder ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))
      ((0 : ℂ) : CP1) = 2 := by
    rw [criticalOrder_coe_eq_rootMultiplicity_wronskian _ _ hcopℂ hQ₂ℂ hnc 0]
    have hW : Polynomial.wronskian ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) =
        C (3 : ℂ) * X ^ 2 := by
      simp only [Q₁, Q₂, one_pow, Polynomial.map_one, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.wronskian, derivative_one, zero_mul, sub_zero,
        derivative_sub, derivative_pow, derivative_X, mul_one, one_mul, Nat.cast_ofNat,
        map_ofNat]
    rw [hW, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) (pow_ne_zero 2 Polynomial.X_ne_zero)),
      Polynomial.rootMultiplicity_C, zero_add]
    have hX : (X : ℂ[X]) ^ 2 = (X - C (0 : ℂ)) ^ 2 := by simp
    rw [hX, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω_pow3 : ω ^ 3 = -1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hline_iso : Isometry (fun t : ℝ ↦ (t : ℂ) * ω) := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [Complex.dist_eq, Real.dist_eq, ← sub_mul, norm_mul, hω_norm, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hJC : TauCeti.IsJordanCurve L₁ :=
    TauCeti.isJordanCurve_insert_infty_range_of_isProperMap
      hline_iso.isClosedEmbedding.isProperMap hline_iso.injective
  have hL₁_sub : L₁ ⊆ tildeGammaQ Q₁ Q₂ := by
    intro p hp
    rcases hp with rfl | ⟨z, ⟨t, rfl⟩, rfl⟩
    · exact RP1_subset_tildeGammaQ Q₁ Q₂ infty_mem_RP1
    · rw [mem_tildeGammaQ_iff, ratMapReal_def]
      by_cases hQ0 : (Q₂.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * ω) = 0
      · rw [ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ0]
        exact infty_mem_RP1
      · rw [ratMap_coe_of_eval_ne_zero _ _ hQ0, coe_mem_RP1_iff]
        have hQval : (Q₂.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * ω) = (((-t ^ 3 - 1 : ℝ) : ℂ)) := by
          simp only [Q₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one, eval_sub, eval_pow, eval_X, eval_one, mul_pow, hω_pow3]
          push_cast
          ring
        have hPval : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).eval ((t : ℂ) * ω) = 1 := by
          simp [Q₁]
        rw [hPval, hQval]
        have hdiv : (1 : ℂ) / (((-t ^ 3 - 1 : ℝ) : ℂ)) = (((1 / (-t ^ 3 - 1) : ℝ) : ℂ)) := by
          push_cast
          rfl
        rw [hdiv, Complex.ofReal_im]
  have h0_mem : ((0 : ℂ) : CP1) ∈ L₁ ∩ RP1 := by
    refine ⟨Set.mem_insert_of_mem ∞ ⟨(0 : ℂ), ⟨0, by simp⟩, rfl⟩, ?_⟩
    simp
  have hnot_inv : conjCP1 '' L₁ ≠ L₁ := by
    intro heq
    have hω_in : (ω : CP1) ∈ L₁ :=
      Set.mem_insert_of_mem ∞ ⟨ω, ⟨1, by simp⟩, rfl⟩
    have hconj_in : conjCP1 (ω : CP1) ∈ L₁ := heq ▸ ⟨(ω : CP1), hω_in, rfl⟩
    rw [conjCP1_coe] at hconj_in
    rcases hconj_in with hinf | ⟨z, ⟨t, ht⟩, hz⟩
    · exact OnePoint.coe_ne_infty _ hinf
    · have hstar : (t : ℂ) * ω = starRingEnd ℂ ω := by
        dsimp only at ht
        rw [ht]
        exact OnePoint.coe_injective hz
      have hprod : (t : ℂ) * ω ^ 2 = 1 := by
        have hmul := congrArg (· * ω) hstar
        have hsw : starRingEnd ℂ ω * ω = 1 := by
          rw [mul_comm, Complex.mul_conj', hω_norm]
          simp
        simpa only [mul_assoc, sq, hsw] using hmul
      have hω2_im : (ω ^ 2).im ≠ 0 := by
        have hω2 : ω ^ 2 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
          simp only [ω, ← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hω2, Complex.exp_ofReal_mul_I_im]
        exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
      have him := congrArg Complex.im hprod
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.one_im] at him
      have ht0 : t = 0 := (mul_eq_zero.mp him).resolve_right hω2_im
      rw [ht0, Complex.ofReal_zero, zero_mul] at hprod
      exact zero_ne_one hprod
  exact ⟨hcop, hord, hJC, hL₁_sub, h0_mem, hnot_inv⟩

/-- Non-real critical point example: for `Q₁(x) = x^2 + 1`, `Q₂(x) = x^2 + 6`,
`z = i` is a non-real critical point of `f = Q₁^2 / Q₂` lying on `tildeGammaQ Q₁ Q₂ \ RP1`. -/
theorem lemma4c_figure1_nonreal_critical_on_tildeGammaQ :
    let Q₁ : ℝ[X] := X ^ 2 + 1
    let Q₂ : ℝ[X] := X ^ 2 + 6
    IsCoprime Q₁ Q₂ ∧
    (Complex.I : CP1) ∈ tildeGammaQ Q₁ Q₂ \ RP1 ∧
    IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ))
      (Q₂.map (algebraMap ℝ ℂ)) (Complex.I : CP1) := by
  intro Q₁ Q₂
  have hcop : IsCoprime Q₁ Q₂ := ⟨C (-1 / 5 : ℝ), C (1 / 5 : ℝ), by
    simp only [Q₁, Q₂]
    ext n
    rcases n with _ | _ | _ | n <;> simp [Polynomial.coeff_one] <;> norm_num⟩
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [Q₂] at he
  have hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) := by
    intro c hc
    have hdeg := congrArg Polynomial.natDegree hc
    have hdeg1 : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree = 4 := by
      have h1 : Q₁.natDegree = 2 := by
        simp [Q₁, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
        Polynomial.natDegree_pow, h1]
    have hdeg2 : (C c * Q₂.map (algebraMap ℝ ℂ)).natDegree ≤ 2 := by
      have h2 : (Q₂.map (algebraMap ℝ ℂ)).natDegree = 2 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        simp [Q₂, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      exact (Polynomial.natDegree_C_mul_le c _).trans h2.le
    omega
  have hQI : (Q₂.map (algebraMap ℝ ℂ)).eval Complex.I ≠ 0 := by
    simp [Q₂]
    norm_num
  have hmem : (Complex.I : CP1) ∈ tildeGammaQ Q₁ Q₂ \ RP1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_tildeGammaQ_iff, ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQI,
        coe_mem_RP1_iff]
      simp [Q₁]
    · simp
  have hcrit : IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))
      (Complex.I : CP1) := by
    rw [isCriticalPoint_coe_iff_isRoot_wronskian _ _ hcopℂ hQ₂ℂ hnc Complex.I]
    simp only [Polynomial.IsRoot.def, Polynomial.wronskian, Q₁, Q₂, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
      derivative_pow, derivative_add, derivative_X, derivative_one, derivative_ofNat,
      eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat, Complex.I_sq]
    norm_num
  exact ⟨hcop, hmem, hcrit⟩

end LemmaFour

section JordanOvalBoundary

open TauCeti.RiemannSurface

/-- If a Jordan curve `γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1` exists for a non-constant coprime real
rational map `Q₁^2 / Q₂`, then its filled hull lies strictly off `RP1` and maps surjectively
onto `RP1`; hence every value `w ∈ RP1` is attained at some non-real `z : ℂ`. -/
theorem forall_mem_RP1_exists_nonreal_ratMapReal_eq_of_isJordanCurve_disjoint_RP1 {Q₁ Q₂ : ℝ[X]}
    (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    {γ : Set CP1} (hγ : TauCeti.IsJordanCurve γ) (hsub : γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) :
    ∀ w ∈ RP1, ∃ z : ℂ, z.im ≠ 0 ∧ ratMapReal (Q₁ ^ 2) Q₂ (z : CP1) = w := by
  classical
  have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ₂
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  let F := ratFiniteMap ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) hcopℂ hQ₂ℂ hnc
  let f := ratMero ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))
  have hF_eq : ∀ p, F p = ratMapReal (Q₁ ^ 2) Q₂ p := fun p ↦ by
    rw [coe_ratFiniteMap, ratMapReal_def]
  have hF_eq_f : (F : CP1 → CP1) = f := funext fun p ↦ by
    rw [coe_ratFiniteMap, ratMap_eq_ratMero _ hQ₂ℂ]
  have hF_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F : CP1 → CP1) := by
    rw [hF_eq_f]
    exact f.mdifferentiable
  have hF_cont : Continuous (F : CP1 → CP1) := by
    rw [hF_eq_f]
    exact f.continuous
  have hinf_not : (∞ : CP1) ∉ γ := fun h ↦ (hsub h).2 infty_mem_RP1
  let C : Set ℂ := ((↑) : ℂ → CP1) ⁻¹' γ
  have himgC : ((↑) : ℂ → CP1) '' C = γ := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact ⟨by rintro ⟨z, _, hz⟩; exact (OnePoint.coe_ne_infty z hz).elim,
        fun h ↦ (hinf_not h).elim⟩
    | coe z => simp [C]
  have hC_comp : IsCompact C := by
    have hγ_comp : IsCompact γ := hγ.isCompact
    have hcont : ContinuousOn OnePoint.affineChart γ :=
      OnePoint.affineChart.continuousOn.mono fun p hp ↦ by
        simp only [OnePoint.affineChart_source, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hinf
        exact hinf_not (hinf ▸ hp)
    have hC_eq : C = OnePoint.affineChart '' γ := by
      ext z
      constructor
      · intro hz
        exact ⟨(z : CP1), hz, OnePoint.affineChart_coe z⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hinf_not (h ▸ hp))
        simpa [C] using hp
    rw [hC_eq]
    exact hγ_comp.image_of_continuousOn hcont
  have hC_JC : TauCeti.IsJordanCurve C :=
    TauCeti.IsJordanCurve.of_image hC_comp OnePoint.continuous_coe.continuousOn
      OnePoint.coe_injective.injOn (himgC.symm ▸ hγ)
  let U : Set ℂ := TauCeti.jordanInside C
  have hU_open : IsOpen U := hC_JC.isOpen_jordanInside
  have hU_ne : U.Nonempty := hC_JC.jordanInside_nonempty
  have hU_bdd : Bornology.IsBounded U := hC_JC.isBounded_jordanInside
  have hfill_comp : IsCompact (TauCeti.filledHull C) := hC_JC.isCompact_filledHull
  -- The real line is connected, unbounded, and disjoint from `C`, hence lies in `jordanOutside C`.
  have hR_disj_C : Disjoint {z : ℂ | z.im = 0} C := by
    rw [Set.disjoint_left]
    intro z hzR hzC
    exact (hsub hzC).2 ((coe_mem_RP1_iff z).mpr hzR)
  have hR_not_bdd : ¬ Bornology.IsBounded {z : ℂ | z.im = 0} := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
    let z : ℂ := ((max M 0 + 1 : ℝ) : ℂ)
    have hzR : z.im = 0 := Complex.ofReal_im _
    have hle : ‖z‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hzR
    have hnorm : ‖z‖ = max M 0 + 1 := by
      simp only [z, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < max M 0 + 1)]
    linarith [le_max_left M 0]
  have hR_ex_out : ∃ r₀ ∈ {z : ℂ | z.im = 0}, r₀ ∈ TauCeti.jordanOutside C := by
    by_contra! hall
    apply hR_not_bdd
    refine hU_bdd.subset fun z hzR ↦ ?_
    have hz_not_C : z ∉ C := Set.disjoint_left.mp hR_disj_C hzR
    have hz_not_out : z ∉ TauCeti.jordanOutside C := hall z hzR
    have hz_in : z ∈ U ∪ TauCeti.jordanOutside C := by
      rw [TauCeti.jordanInside_union_jordanOutside]
      exact hz_not_C
    exact hz_in.resolve_right hz_not_out
  obtain ⟨r₀, hr₀R, hr₀_out⟩ := hR_ex_out
  have hR_conn : IsPreconnected {z : ℂ | z.im = 0} := by
    have heq : {z : ℂ | z.im = 0} = Set.range ((↑) : ℝ → ℂ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun him ↦ ⟨z.re, Complex.ext rfl him.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ Complex.ofReal_im x⟩
    rw [heq]
    exact isPreconnected_range Complex.continuous_ofReal
  have hR_sub_out : {z : ℂ | z.im = 0} ⊆ TauCeti.jordanOutside C := by
    rw [← hC_JC.connectedComponentIn_compl_eq_jordanOutside hr₀_out]
    exact hR_conn.subset_connectedComponentIn hr₀R (Set.disjoint_left.mp hR_disj_C)
  have hfill_im_ne : ∀ z ∈ TauCeti.filledHull C, z.im ≠ 0 := by
    intro z hzf him
    exact (TauCeti.mem_jordanOutside_iff.mp (hR_sub_out him)) hzf
  -- Lift `U` to `CP1`.
  let U_CP1 : Set CP1 := ((↑) : ℂ → CP1) '' U
  let clU_CP1 : Set CP1 := ((↑) : ℂ → CP1) '' TauCeti.filledHull C
  have hU_CP1_open : IsOpen U_CP1 := OnePoint.isOpenEmbedding_coe.isOpenMap _ hU_open
  have hclU_CP1_comp : IsCompact clU_CP1 := hfill_comp.image OnePoint.continuous_coe
  have hU_sub_cl : U_CP1 ⊆ clU_CP1 := Set.image_mono (TauCeti.jordanInside_subset_filledHull C)
  have hclU_eq_union : clU_CP1 = U_CP1 ∪ γ := by
    rw [← himgC, ← Set.image_union, TauCeti.jordanInside_union_self]
  -- `F` is an open map, so `F '' U_CP1` contains a point outside `RP1`.
  have hF_open : IsOpenMap (F : CP1 → CP1) :=
    isOpenMap_of_forall_not_eventuallyConst hF_mdiff fun x ↦ by
      have hpos := localMultiplicity_pos (f := F) x
      intro hc
      have h0 : localMultiplicity (F : CP1 → CP1) x = 0 :=
        localMultiplicity_eq_zero_of_eventuallyConst hc
      omega
  have hFU_open : IsOpen (F '' U_CP1) := hF_open U_CP1 hU_CP1_open
  have hFU_ne : (F '' U_CP1).Nonempty := (hU_ne.image _).image _
  have h_exists_off : ∃ x₀ ∈ U_CP1, F x₀ ∉ RP1 := by
    by_contra! hall
    obtain ⟨y, hy⟩ := hFU_ne
    have hyRP : y ∈ RP1 := by
      obtain ⟨x, hxU, rfl⟩ := hy
      exact hall x hxU
    have hy_cl : y ∈ closure HPlus := by
      rw [closure_HPlus_eq]
      exact Or.inr hyRP
    obtain ⟨w, hwFU, hwH⟩ := (mem_closure_iff.mp hy_cl) (F '' U_CP1) hFU_open hy
    obtain ⟨x, hxU, rfl⟩ := hwFU
    have hnot : F x ∉ RP1 := by
      rw [← Set.mem_compl_iff, ← HPlus_union_HMinus_eq_compl_RP1]
      exact Or.inl hwH
    exact hnot (hall x hxU)
  obtain ⟨x₀, hx₀U, hx₀_off⟩ := h_exists_off
  have hx₀_not_tG : x₀ ∉ tildeGammaQ Q₁ Q₂ := by
    rw [mem_tildeGammaQ_iff, ← hF_eq]
    exact hx₀_off
  let S : Set CP1 := U_CP1 \ tildeGammaQ Q₁ Q₂
  have htG_closed : IsClosed (tildeGammaQ Q₁ Q₂) := by
    have heq : tildeGammaQ Q₁ Q₂ = F ⁻¹' RP1 := by
      ext p
      rw [mem_tildeGammaQ_iff, ← hF_eq, Set.mem_preimage]
    rw [heq]
    exact isClosed_RP1.preimage hF_cont
  have hS_open : IsOpen S := hU_CP1_open.sdiff htG_closed
  have hx₀S : x₀ ∈ S := ⟨hx₀U, hx₀_not_tG⟩
  let V : Set CP1 := connectedComponentIn S x₀
  have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx₀S
  have hV_sub_S : V ⊆ S := connectedComponentIn_subset S x₀
  have hV_open : IsOpen V := by
    -- `V` is a connected component of an open subset of `OnePoint ℂ` (locally connected on `ℂ`).
    have hS_pre : IsOpen (((↑) : ℂ → CP1) ⁻¹' S) := hS_open.preimage OnePoint.continuous_coe
    have hV_sub_coe : V ⊆ Set.range ((↑) : ℂ → CP1) := fun p hp ↦ by
      obtain ⟨z, _, rfl⟩ := (hV_sub_S hp).1
      exact ⟨z, rfl⟩
    let Vℂ : Set ℂ := ((↑) : ℂ → CP1) ⁻¹' V
    have hV_eq : V = ((↑) : ℂ → CP1) '' Vℂ := by
      ext p
      constructor
      · intro hp
        obtain ⟨z, rfl⟩ := hV_sub_coe hp
        exact ⟨z, hp, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hz
    have hVℂ_open : IsOpen Vℂ := by
      rw [isOpen_iff_mem_nhds]
      intro z hzV
      have hzS : z ∈ ((↑) : ℂ → CP1) ⁻¹' S := hV_sub_S hzV
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_pre z hzS
      refine Filter.mem_of_superset (Metric.ball_mem_nhds z hε) fun w hw ↦ ?_
      have hconn_b : IsPreconnected (((↑) : ℂ → CP1) '' Metric.ball z ε) :=
        (convex_ball z ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have hsub_b : ((↑) : ℂ → CP1) '' Metric.ball z ε ⊆ S := by
        rintro p ⟨u, hu, rfl⟩
        exact hball hu
      have hz_in : (z : CP1) ∈ ((↑) : ℂ → CP1) '' Metric.ball z ε :=
        ⟨z, Metric.mem_ball_self hε, rfl⟩
      have hunion : IsPreconnected (V ∪ ((↑) : ℂ → CP1) '' Metric.ball z ε) :=
        hV_conn.isPreconnected.union' ⟨(z : CP1), hzV, hz_in⟩ hconn_b
      have hsub_u : V ∪ ((↑) : ℂ → CP1) '' Metric.ball z ε ⊆ S :=
        Set.union_subset hV_sub_S hsub_b
      exact hunion.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx₀S)) hsub_u
        (Or.inr ⟨w, hw, rfl⟩)
    rw [hV_eq]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVℂ_open
  -- `F '' V` lies in the half-plane `H` containing `F x₀` and is clopen in `H`, so `F '' V = H`.
  have hFx₀_half : F x₀ ∈ HPlus ∨ F x₀ ∈ HMinus := by
    have : F x₀ ∈ RP1ᶜ := hx₀_off
    rwa [← HPlus_union_HMinus_eq_compl_RP1] at this
  have hcover_RP1 : ∀ H H' : Set CP1, IsOpen H → IsOpen H' → IsConnected H → Disjoint H H' →
      H ∪ H' = RP1ᶜ → closure H = H ∪ RP1 → F x₀ ∈ H → RP1 ⊆ F '' clU_CP1 := by
    intro H H' hHo hH'o hHc hdisj hunion hHcl hFx₀H
    have hFV_sub_compl : F '' V ⊆ RP1ᶜ := by
      rintro y ⟨v, hv, rfl⟩
      have hv_not := (hV_sub_S hv).2
      rw [mem_tildeGammaQ_iff, ← hF_eq] at hv_not
      exact hv_not
    have hFV_sub_H : F '' V ⊆ H := by
      have hFV_conn : IsPreconnected (F '' V) :=
        hV_conn.isPreconnected.image F hF_cont.continuousOn
      have hne1 : (F '' V ∩ H).Nonempty :=
        ⟨F x₀, ⟨x₀, mem_connectedComponentIn hx₀S, rfl⟩, hFx₀H⟩
      have hempty : F '' V ∩ H' = ∅ := by
        by_contra hne2
        obtain ⟨y, _, hy1, hy2⟩ := hFV_conn H H' hHo hH'o (hunion.symm ▸ hFV_sub_compl) hne1
          (Set.nonempty_iff_ne_empty.mpr hne2)
        exact Set.disjoint_left.mp hdisj hy1 hy2
      intro y hy
      have hyu : y ∈ H ∪ H' := hunion.symm ▸ hFV_sub_compl hy
      rcases hyu with h1 | h2
      · exact h1
      · exact (Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, h2⟩).elim
    have hFV_open : IsOpen (F '' V) := hF_open V hV_open
    have hH_sub_FV : H ⊆ F '' V := by
      -- `F '' V` is clopen and nonempty in the connected space `H`.
      have hH_diff_open : IsOpen (H \ (F '' V)) := by
        have hFV_cl_closed : IsClosed (F '' closure V) :=
          ((hclU_CP1_comp.of_isClosed_subset isClosed_closure (closure_minimal
            (hV_sub_S.trans (Set.sdiff_subset.trans hU_sub_cl)) hclU_CP1_comp.isClosed)).image
            hF_cont).isClosed
        have hinter_eq : H ∩ F '' closure V = F '' V := by
          apply Set.Subset.antisymm
          · rintro y ⟨hyH, v, hvcl, rfl⟩
            have hv_not_tG : v ∉ tildeGammaQ Q₁ Q₂ := by
              rw [mem_tildeGammaQ_iff, ← hF_eq]
              have : F v ∈ RP1ᶜ := hunion ▸ Or.inl hyH
              exact this
            have hv_clU : v ∈ clU_CP1 :=
              closure_minimal (hV_sub_S.trans (Set.sdiff_subset.trans hU_sub_cl))
                hclU_CP1_comp.isClosed hvcl
            have hv_not_γ : v ∉ γ := fun hvγ ↦ hv_not_tG (hsub hvγ).1
            have hv_U : v ∈ U_CP1 := (hclU_eq_union ▸ hv_clU).resolve_right hv_not_γ
            have hv_S : v ∈ S := ⟨hv_U, hv_not_tG⟩
            have hv_V : v ∈ V := by
              have hclV_conn : IsPreconnected (insert v V) :=
                hV_conn.isPreconnected.subset_closure (Set.subset_insert v V)
                  (Set.insert_subset hvcl subset_closure)
              have hsub_ins : insert v V ⊆ S := Set.insert_subset hv_S hV_sub_S
              exact hclV_conn.subset_connectedComponentIn
                (Set.mem_insert_of_mem v (mem_connectedComponentIn hx₀S)) hsub_ins
                (Set.mem_insert v V)
            exact ⟨v, hv_V, rfl⟩
          · exact fun y hy ↦ ⟨hFV_sub_H hy, Set.image_mono subset_closure hy⟩
        have hdiff_eq : H \ (F '' V) = H ∩ (F '' closure V)ᶜ := by
          ext y
          constructor
          · rintro ⟨hyH, hynot⟩
            exact ⟨hyH, fun hycl ↦ hynot (hinter_eq ▸ ⟨hyH, hycl⟩)⟩
          · rintro ⟨hyH, hynot⟩
            exact ⟨hyH, fun hyFV ↦ hynot (Set.image_mono subset_closure hyFV)⟩
        rw [hdiff_eq]
        exact hHo.inter hFV_cl_closed.isOpen_compl
      by_contra hnot_sub
      obtain ⟨y₀, hy₀H, hy₀not⟩ := Set.not_subset.mp hnot_sub
      have hne1 : (H ∩ F '' V).Nonempty :=
        ⟨F x₀, hFx₀H, ⟨x₀, mem_connectedComponentIn hx₀S, rfl⟩⟩
      have hne2 : (H ∩ (H \ F '' V)).Nonempty := ⟨y₀, hy₀H, hy₀H, hy₀not⟩
      have hcov : H ⊆ F '' V ∪ (H \ F '' V) := fun y hy ↦ by
        by_cases h : y ∈ F '' V
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      obtain ⟨y, _, hy1, _, hy2⟩ := hHc.isPreconnected (F '' V) (H \ F '' V) hFV_open
        hH_diff_open hcov hne1 hne2
      exact hy2 hy1
    have hFclU_closed : IsClosed (F '' clU_CP1) := (hclU_CP1_comp.image hF_cont).isClosed
    have hclH_sub : closure H ⊆ F '' clU_CP1 :=
      closure_minimal (hH_sub_FV.trans (Set.image_mono
        (hV_sub_S.trans (Set.sdiff_subset.trans hU_sub_cl)))) hFclU_closed
    rw [hHcl] at hclH_sub
    exact Set.subset_union_right.trans hclH_sub
  have hRP1_cov : RP1 ⊆ F '' clU_CP1 := by
    rcases hFx₀_half with h1 | h2
    · exact hcover_RP1 HPlus HMinus isOpen_HPlus isOpen_HMinus isConnected_HPlus
        disjoint_HPlus_HMinus HPlus_union_HMinus_eq_compl_RP1 closure_HPlus_eq h1
    · exact hcover_RP1 HMinus HPlus isOpen_HMinus isOpen_HPlus isConnected_HMinus
        disjoint_HPlus_HMinus.symm (Set.union_comm HMinus HPlus ▸ HPlus_union_HMinus_eq_compl_RP1)
        closure_HMinus_eq h2
  intro w hw
  obtain ⟨p, ⟨z, hz_fill, rfl⟩, hFp⟩ := hRP1_cov hw
  exact ⟨z, hfill_im_ne z hz_fill, by rw [← hF_eq, hFp]⟩

/-- If a Jordan curve `γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1` exists for a non-constant coprime real
rational map `Q₁^2 / Q₂`, then `gammaQReal Q₁ Q₂` contains non-real points. -/
theorem exists_nonreal_gammaQReal_of_isJordanCurve_disjoint_RP1 {Q₁ Q₂ : ℝ[X]}
    (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    {γ : Set CP1} (hγ : TauCeti.IsJordanCurve γ) (hsub : γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z ∈ gammaQReal Q₁ Q₂ := by
  obtain ⟨z, him, hval⟩ :=
    forall_mem_RP1_exists_nonreal_ratMapReal_eq_of_isJordanCurve_disjoint_RP1 hcop hQ₂ hnc hγ hsub
      (((1 : ℝ) : ℂ) : CP1) (coe_real_mem_RP1 1)
  refine ⟨z, him, ?_⟩
  rw [mem_gammaQReal_iff_ratMapReal_mem_IccCP1 hcop z, hval, coe_mem_IccCP1_iff]
  norm_num

/-- If every complex zero of `Q₁` is real, then no Jordan curve `γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1`
can exist for a non-constant coprime real rational map `Q₁^2 / Q₂`. -/
theorem not_exists_isJordanCurve_disjoint_RP1_of_all_roots_Q1_real {Q₁ Q₂ : ℝ[X]}
    (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hQ₁_real : ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) :
    ¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := by
  rintro ⟨γ, hγ, hsub⟩
  obtain ⟨z, him, hval⟩ :=
    forall_mem_RP1_exists_nonreal_ratMapReal_eq_of_isJordanCurve_disjoint_RP1 hcop hQ₂ hnc hγ hsub
      (((0 : ℝ) : ℂ) : CP1) (coe_real_mem_RP1 0)
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  by_cases hQ₂z : (Q₂.map (algebraMap ℝ ℂ)).eval z = 0
  · rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ₂z] at hval
    exact OnePoint.coe_ne_infty _ hval.symm
  · rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂z, OnePoint.coe_eq_coe,
      Complex.ofReal_zero, div_eq_zero_iff] at hval
    have hQ₁sq : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).eval z = 0 := hval.resolve_right hQ₂z
    rw [Polynomial.map_pow, Polynomial.eval_pow, sq_eq_zero_iff] at hQ₁sq
    exact him (hQ₁_real z hQ₁sq)

end JordanOvalBoundary

end

end Papers.arxiv_1812_08601


module

public import Papers.arxiv_1802_05560.Hypersurface

import PaperLib.Geometry.Euclidean.SignedDistance.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Sphere.Connected

/-!
# Local Parametric-to-Implicit Equivalence, Transition Maps, and Sphere Models

Formalization of the local parametric-to-implicit defining function theorem via the inverse
function theorem, $C^k$ smoothness of chart transition maps (Remark 1), and concrete
real-analytic unit sphere models and non-vacuity / non-tautology witnesses for
`arXiv:1802.05560v1` Section 1.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.exists_implicit_locally_of_isParametricHypersurface`: every
  parametric $C^k$-hypersurface ($k \ge 1$, $n \ge 1$) is locally an implicit $C^k$-hypersurface
  around each of its points.
- `Papers.arxiv_1802_05560.contDiffAt_transition_of_parametric_charts`: smoothness of transition
  maps $\Theta_i^{-1} \circ \Theta_j$ between overlapping regular parametric charts.
- `Papers.arxiv_1802_05560.sphere_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.sphere_isParametricHypersurface`,
  `Papers.arxiv_1802_05560.exists_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.exists_not_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.exists_isParametricHypersurface`,
  `Papers.arxiv_1802_05560.exists_not_isParametricHypersurface`: unit sphere models and
  non-vacuity witnesses.

## Source correspondence

- Remark 1: `Papers.arxiv_1802_05560.contDiffAt_transition_of_parametric_charts`.
- Lemma 1 (repaired parametric-to-implicit direction):
  `Papers.arxiv_1802_05560.exists_implicit_locally_of_isParametricHypersurface`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Local parametric-to-implicit defining functions and transition maps -/

/-- **Local parametric-to-implicit direction**: every parametric $C^k$-hypersurface ($k \ge 1$,
$n \ge 1$) is locally an implicit $C^k$-hypersurface around each of its points. -/
theorem exists_implicit_locally_of_isParametricHypersurface {n : ℕ} (hn : 1 ≤ n)
    {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hpar : IsParametricHypersurface n k S) :
    ∀ x₀ ∈ S, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ IsImplicitHypersurface n k (S ∩ U) := by
  obtain ⟨M, dom, Θ, hdom, hcd, hinj, hcov, hemb⟩ := hpar
  intro x₀ hx₀
  have hx₀' : x₀ ∈ ⋃ j, Θ j '' dom j := hcov ▸ hx₀
  obtain ⟨j, p₀, hp₀, rfl⟩ := mem_iUnion.mp hx₀'
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let D : E' →L[ℝ] E := fderiv ℝ (Θ j) p₀
  let R : Submodule ℝ E := LinearMap.range D.toLinearMap
  have hR_ne_top : R ≠ ⊤ := by
    intro htop
    have hfr : Module.finrank ℝ R = n - 1 := by
      rw [LinearMap.finrank_range_of_inj (hinj j p₀ hp₀), finrank_euclideanSpace_fin]
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  have hR_orth_ne_bot : Rᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
    exact hR_ne_top
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_orth_ne_bot
  let n₀ : E := (‖v₀‖)⁻¹ • v₀
  have hn₀_mem : n₀ ∈ Rᗮ := Submodule.smul_mem _ _ hv₀_mem
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hn₀_inner : ⟪n₀, n₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn₀_norm, one_pow]
  have hD_orth : ∀ u : E', ⟪D u, n₀⟫ = 0 := by
    intro u
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' R n₀).mp hn₀_mem (D u) ⟨u, rfl⟩
  let DF : (E' × ℝ) →L[ℝ] E :=
    D.comp (ContinuousLinearMap.fst ℝ E' ℝ) +
      (ContinuousLinearMap.snd ℝ E' ℝ).smulRight n₀
  have hDF_inj : Function.Injective DF := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, s⟩ hus
    have h1 : ⟪D u + s • n₀, n₀⟫ = 0 := by
      have : DF (u, s) = D u + s • n₀ := rfl
      rw [← this, hus, inner_zero_left]
    rw [inner_add_left, hD_orth u, zero_add, real_inner_smul_left, hn₀_inner, mul_one] at h1
    subst h1
    have hDu : D u = 0 := by
      have : DF (u, 0) = D u := by simp [DF]
      rw [← this, hus]
    have hu : u = 0 := hinj j p₀ hp₀ (by simpa using hDu)
    exact Prod.ext hu rfl
  have hDF_bij : Function.Bijective DF.toLinearMap := by
    refine ⟨hDF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hDF_inj⟩
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  let DF_eq : (E' × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective DF.toLinearMap hDF_bij).toContinuousLinearEquiv
  let F : E' × ℝ → E := fun z ↦ Θ j z.1 + z.2 • n₀
  have hk_ne : k ≠ 0 := (one_pos.trans_le hk).ne'
  have hF_cdOn : ContDiffOn ℝ k F (dom j ×ˢ univ) := by
    have h1 : ContDiffOn ℝ k (fun z : E' × ℝ ↦ Θ j z.1) (dom j ×ˢ univ) :=
      (hcd j).comp contDiff_fst.contDiffOn (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ k (fun z : E' × ℝ ↦ z.2 • n₀) (dom j ×ˢ univ) :=
      (contDiff_snd.smul contDiff_const).contDiffOn
    exact h1.add h2
  have hF_cdAt : ContDiffAt ℝ k F (p₀, 0) :=
    hF_cdOn.contDiffAt (((hdom j).1.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ 0⟩)
  have hΘ_fd : HasFDerivAt (Θ j) D p₀ :=
    (((hcd j) p₀ hp₀).contDiffAt ((hdom j).1.mem_nhds hp₀)).differentiableAt hk_ne |>.hasFDerivAt
  have hF_fd : HasFDerivAt F (DF_eq : (E' × ℝ) →L[ℝ] E) (p₀, 0) := by
    have h1 : HasFDerivAt (fun z : E' × ℝ ↦ Θ j z.1)
        (D.comp (ContinuousLinearMap.fst ℝ E' ℝ)) (p₀, 0) :=
      hΘ_fd.comp (p₀, 0) (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E' × ℝ ↦ z.2 • n₀)
        ((ContinuousLinearMap.snd ℝ E' ℝ).smulRight n₀) (p₀, 0) :=
      (ContinuousLinearMap.snd ℝ E' ℝ).hasFDerivAt.smul_const n₀
    exact h1.add h2
  let Φ : OpenPartialHomeomorph (E' × ℝ) E := hF_cdAt.toOpenPartialHomeomorph F hF_fd hk_ne
  let Ψ : E → ℝ := fun y ↦ (Φ.symm y).2
  have hΦ_src : (p₀, (0 : ℝ)) ∈ Φ.source :=
    hF_cdAt.mem_toOpenPartialHomeomorph_source hF_fd hk_ne
  have hΦ_x₀ : Θ j p₀ ∈ Φ.target := by
    simpa [Φ, F] using Φ.map_source hΦ_src
  have hΦ_symm_x₀ : Φ.symm (Θ j p₀) = (p₀, 0) := by
    have h1 : Φ (p₀, 0) = Θ j p₀ := by simp [Φ, F]
    rw [← h1]
    exact Φ.left_inv hΦ_src
  have hF_fderiv_cont : ContinuousOn (fderiv ℝ F) (dom j ×ˢ univ) := by
    have h1 : ContDiffOn ℝ 1 F (dom j ×ˢ univ) := hF_cdOn.of_le hk
    exact (h1.continuousOn_fderivWithin ((hdom j).1.prod isOpen_univ).uniqueDiffOn le_rfl).congr
      fun z hz ↦ (fderivWithin_of_isOpen ((hdom j).1.prod isOpen_univ) hz).symm
  let Z : Set (E' × ℝ) := {z ∈ dom j ×ˢ univ | (fderiv ℝ F z).IsInvertible}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hmem : dom j ×ˢ univ ∈ 𝓝 z := ((hdom j).1.prod isOpen_univ).mem_nhds hz.1
    have hcontAt : ContinuousAt (fderiv ℝ F) z := hF_fderiv_cont.continuousAt hmem
    have hev : ∀ᶠ w in 𝓝 z, (fderiv ℝ F w).IsInvertible :=
      hcontAt.eventually hz.2.eventually_nhds
    exact Filter.inter_mem hmem hev
  have hz₀_Z : (p₀, 0) ∈ Z := ⟨⟨hp₀, mem_univ 0⟩, ⟨DF_eq, hF_fd.fderiv.symm⟩⟩
  let V : Set E := Φ.target ∩ Φ.symm ⁻¹' Z
  have hV_open : IsOpen V :=
    Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target hZ_open
  have hx₀_V : Θ j p₀ ∈ V := ⟨hΦ_x₀, by simpa only [mem_preimage, hΦ_symm_x₀] using hz₀_Z⟩
  have hΦ_symm_cd : ContDiffOn ℝ k Φ.symm V := by
    rw [hV_open.contDiffOn_iff]
    intro y hy
    have hy_Z : Φ.symm y ∈ Z := hy.2
    obtain ⟨e_y, he_y⟩ := hy_Z.2
    have hFy_cd : ContDiffAt ℝ k F (Φ.symm y) :=
      hF_cdOn.contDiffAt (((hdom j).1.prod isOpen_univ).mem_nhds hy_Z.1)
    have hFy_fd : HasFDerivAt F (e_y : (E' × ℝ) →L[ℝ] E) (Φ.symm y) := by
      have hdiff := hFy_cd.differentiableAt hk_ne
      rw [he_y]
      exact hdiff.hasFDerivAt
    exact Φ.contDiffAt_symm hy.1 hFy_fd hFy_cd
  have hΨ_cd : ContDiffOn ℝ k Ψ V := contDiff_snd.contDiffOn.comp hΦ_symm_cd (fun _ _ ↦ mem_univ _)
  have hΨ_grad_cont : ContinuousOn (gradient Ψ) V := by
    have h1 : ContDiffOn ℝ 1 Ψ V := hΨ_cd.of_le hk
    have hfd : ContinuousOn (fderiv ℝ Ψ) V :=
      (h1.continuousOn_fderivWithin hV_open.uniqueDiffOn le_rfl).congr
        fun y hy ↦ (fderivWithin_of_isOpen hV_open hy).symm
    let L := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp : gradient Ψ = L ∘ fderiv ℝ Ψ := by
      ext y i
      rfl
    rw [hcomp]
    exact L.continuous.comp_continuousOn hfd
  have hΨ_grad_x₀ : gradient Ψ (Θ j p₀) ≠ 0 := by
    have hΦ_symm_fd : HasFDerivAt Φ.symm (DF_eq.symm : E →L[ℝ] E' × ℝ) (Θ j p₀) := by
      have hF_strict : HasStrictFDerivAt Φ (DF_eq : (E' × ℝ) →L[ℝ] E) (Φ.symm (Θ j p₀)) := by
        rw [hΦ_symm_x₀]
        exact hF_cdAt.hasStrictFDerivAt hF_fd hk_ne
      exact (OpenPartialHomeomorph.hasStrictFDerivAt_symm Φ hΦ_x₀ hF_strict).hasFDerivAt
    have hΨ_fd : HasFDerivAt Ψ ((ContinuousLinearMap.snd ℝ E' ℝ).comp
        (DF_eq.symm : E →L[ℝ] E' × ℝ)) (Θ j p₀) :=
      (ContinuousLinearMap.snd ℝ E' ℝ).hasFDerivAt.comp (Θ j p₀) hΦ_symm_fd
    intro h0
    have h1 : fderiv ℝ Ψ (Θ j p₀) n₀ = 0 := by
      rw [← toDual_gradient, h0, map_zero, zero_apply]
    rw [hΨ_fd.fderiv] at h1
    have h2 : DF_eq.symm n₀ = (0, 1) :=
      DF_eq.symm_apply_eq.mpr (by simp [DF_eq, DF])
    simp [h2] at h1
  let V_grad : Set E := {y ∈ V | gradient Ψ y ≠ 0}
  have hV_grad_open : IsOpen V_grad := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hmem : V ∈ 𝓝 y := hV_open.mem_nhds hy.1
    exact Filter.inter_mem hmem ((hΨ_grad_cont.continuousAt hmem).eventually_ne hy.2)
  have hx₀_V_grad : Θ j p₀ ∈ V_grad := ⟨hx₀_V, hΨ_grad_x₀⟩
  obtain ⟨W₁, hW₁_open, hW₁_pre⟩ := isOpen_induced_iff.mp (hemb j).1
  have hSW₁ : S ∩ W₁ = Θ j '' dom j := by
    ext y
    constructor
    · rintro ⟨hyS, hyW₁⟩
      have hmemS : (⟨y, hyS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' W₁ := hyW₁
      rwa [hW₁_pre] at hmemS
    · intro hy
      have hyS : y ∈ S := hcov ▸ mem_iUnion.mpr ⟨j, hy⟩
      have hmem : (⟨y, hyS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' (Θ j '' dom j) := hy
      rw [← hW₁_pre] at hmem
      exact ⟨hyS, hmem⟩
  have hS_x₀_W₁ : Θ j p₀ ∈ W₁ := by
    have : Θ j p₀ ∈ S ∩ W₁ := hSW₁.symm ▸ ⟨p₀, hp₀, rfl⟩
    exact this.2
  have hΦ_src_open : IsOpen ((Subtype.val : dom j → E') ⁻¹' {p | (p, (0 : ℝ)) ∈ Φ.source}) := by
    have hcont : Continuous (fun p : E' ↦ (p, (0 : ℝ))) := continuous_id.prodMk continuous_const
    exact (Φ.open_source.preimage hcont).preimage continuous_subtype_val
  obtain ⟨W₂, hW₂_open, hW₂_pre⟩ :=
    (hemb j).2.isOpen_iff.mp hΦ_src_open
  have hp₀_W₂ : Θ j p₀ ∈ W₂ := by
    have hp₀_src : (p₀, (0 : ℝ)) ∈ Φ.source := by
      simpa [F] using hF_cdAt.mem_toOpenPartialHomeomorph_source hF_fd hk_ne
    have h1 : (⟨p₀, hp₀⟩ : dom j) ∈ (Set.domRestrict (dom j) (Θ j)) ⁻¹' W₂ := by
      rw [hW₂_pre]
      exact hp₀_src
    exact h1
  let W_all : Set E := V_grad ∩ (W₁ ∩ W₂)
  have hW_all_open : IsOpen W_all := hV_grad_open.inter (hW₁_open.inter hW₂_open)
  have hx₀_W_all : Θ j p₀ ∈ W_all := ⟨hx₀_V_grad, hS_x₀_W₁, hp₀_W₂⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_all_open (Θ j p₀) hx₀_W_all
  let U : Set E := Metric.ball (Θ j p₀) δ
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, U, Ψ, Metric.isOpen_ball,
    (convex_ball (Θ j p₀) δ).isPreconnected, ⟨Θ j p₀, Metric.mem_ball_self hδ_pos⟩,
    Metric.isBounded_ball, hΨ_cd.mono (fun y hy ↦ (hδ_sub hy).1.1),
    fun y hy ↦ (hδ_sub hy).1.2, ?_⟩
  ext y
  constructor
  · rintro ⟨hyS, hyU⟩
    refine ⟨hyU, ?_⟩
    have hyW₁ : y ∈ W₁ := (hδ_sub hyU).2.1
    have hyW₂ : y ∈ W₂ := (hδ_sub hyU).2.2
    have hy_chart : y ∈ Θ j '' dom j := hSW₁ ▸ ⟨hyS, hyW₁⟩
    obtain ⟨p, hp, rfl⟩ := hy_chart
    have hp_src : (p, (0 : ℝ)) ∈ Φ.source := by
      have hmem : (⟨p, hp⟩ : dom j) ∈ (Set.domRestrict (dom j) (Θ j)) ⁻¹' W₂ := hyW₂
      rw [hW₂_pre] at hmem
      exact hmem
    have hF_eq : Φ (p, 0) = Θ j p := by simp [Φ, F]
    dsimp only [Ψ]
    rw [← hF_eq, Φ.left_inv hp_src]
  · rintro ⟨hyU, hyΨ⟩
    have hy_tgt : y ∈ Φ.target := (hδ_sub hyU).1.1.1
    have hy_Z : Φ.symm y ∈ Z := (hδ_sub hyU).1.1.2
    have hright : Φ (Φ.symm y) = y := Φ.right_inv hy_tgt
    have hF_eq : F (Φ.symm y) = y := hright
    have hp_mem : (Φ.symm y).1 ∈ dom j := hy_Z.1.1
    have hy_chart : y ∈ Θ j '' dom j := by
      refine ⟨(Φ.symm y).1, hp_mem, ?_⟩
      have hsnd : (Φ.symm y).2 = 0 := hyΨ
      have : F (Φ.symm y) = Θ j (Φ.symm y).1 := by simp [F, hsnd]
      rw [← this, hF_eq]
    exact ⟨hcov ▸ mem_iUnion.mpr ⟨j, hy_chart⟩, hyU⟩

/-- Smoothness of transition maps between overlapping regular parametric $C^k$-charts ($k \ge 1$,
$n \ge 1$) via the inverse function theorem: if $\Theta_i(p_i) = \Theta_j(p_j)$ and each
chart is a topological embedding onto an open subset of $S$, then there is a local $C^k$
transition map $\tau$ near $p_j$ satisfying $\Theta_i(\tau(q)) = \Theta_j(q)$. -/
theorem contDiffAt_transition_of_parametric_charts {n : ℕ} (hn : 1 ≤ n) {k : WithTop ℕ∞}
    (hk : (1 : WithTop ℕ∞) ≤ k) {S : Set (EuclideanSpace ℝ (Fin n))}
    {domᵢ domⱼ : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {Θᵢ Θⱼ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hdomᵢ : IsOpen domᵢ) (hdomⱼ : IsOpen domⱼ)
    (hcdᵢ : ContDiffOn ℝ k Θᵢ domᵢ) (hcdⱼ : ContDiffOn ℝ k Θⱼ domⱼ)
    (hinjᵢ : ∀ p ∈ domᵢ, Function.Injective (fderiv ℝ Θᵢ p))
    (hsubⱼ : Θⱼ '' domⱼ ⊆ S)
    (hopenᵢ : IsOpen ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θᵢ '' domᵢ)))
    (hembᵢ : Topology.IsEmbedding (Set.domRestrict domᵢ Θᵢ))
    {pᵢ pⱼ : EuclideanSpace ℝ (Fin (n - 1))} (hpᵢ : pᵢ ∈ domᵢ) (hpⱼ : pⱼ ∈ domⱼ)
    (heq : Θᵢ pᵢ = Θⱼ pⱼ) :
    ∃ (τ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))),
      ContDiffAt ℝ k τ pⱼ ∧ τ pⱼ = pᵢ ∧
      (∀ᶠ q in 𝓝 pⱼ, τ q ∈ domᵢ ∧ Θᵢ (τ q) = Θⱼ q) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let D : E' →L[ℝ] E := fderiv ℝ Θᵢ pᵢ
  let R : Submodule ℝ E := LinearMap.range D.toLinearMap
  have hR_ne_top : R ≠ ⊤ := by
    intro htop
    have hfr : Module.finrank ℝ R = n - 1 := by
      rw [LinearMap.finrank_range_of_inj (hinjᵢ pᵢ hpᵢ), finrank_euclideanSpace_fin]
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  have hR_orth_ne_bot : Rᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
    exact hR_ne_top
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_orth_ne_bot
  let n₀ : E := (‖v₀‖)⁻¹ • v₀
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hn₀_inner : ⟪n₀, n₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn₀_norm, one_pow]
  have hD_orth : ∀ u : E', ⟪D u, n₀⟫ = 0 := by
    intro u
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' R n₀).mp (Submodule.smul_mem _ _ hv₀_mem) (D u) ⟨u, rfl⟩
  let DF : (E' × ℝ) →L[ℝ] E :=
    D.comp (ContinuousLinearMap.fst ℝ E' ℝ) +
      (ContinuousLinearMap.snd ℝ E' ℝ).smulRight n₀
  have hDF_inj : Function.Injective DF := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, s⟩ hus
    have h1 : ⟪D u + s • n₀, n₀⟫ = 0 := by
      have : DF (u, s) = D u + s • n₀ := rfl
      rw [← this, hus, inner_zero_left]
    rw [inner_add_left, hD_orth u, zero_add, real_inner_smul_left, hn₀_inner, mul_one] at h1
    subst h1
    have hDu : D u = 0 := by
      have : DF (u, 0) = D u := by simp [DF]
      rw [← this, hus]
    exact Prod.ext (hinjᵢ pᵢ hpᵢ (by simpa using hDu)) rfl
  have hDF_bij : Function.Bijective DF.toLinearMap := by
    refine ⟨hDF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hDF_inj⟩
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  let DF_eq : (E' × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective DF.toLinearMap hDF_bij).toContinuousLinearEquiv
  let F : E' × ℝ → E := fun z ↦ Θᵢ z.1 + z.2 • n₀
  have hk_ne : k ≠ 0 := (one_pos.trans_le hk).ne'
  have hF_cdOn : ContDiffOn ℝ k F (domᵢ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ k (fun z : E' × ℝ ↦ Θᵢ z.1) (domᵢ ×ˢ univ) :=
      hcdᵢ.comp contDiff_fst.contDiffOn (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ k (fun z : E' × ℝ ↦ z.2 • n₀) (domᵢ ×ˢ univ) :=
      (contDiff_snd.smul contDiff_const).contDiffOn
    exact h1.add h2
  have hF_cdAt : ContDiffAt ℝ k F (pᵢ, 0) :=
    hF_cdOn.contDiffAt ((hdomᵢ.prod isOpen_univ).mem_nhds ⟨hpᵢ, mem_univ 0⟩)
  have hΘᵢ_fd : HasFDerivAt Θᵢ D pᵢ :=
    ((hcdᵢ pᵢ hpᵢ).contDiffAt (hdomᵢ.mem_nhds hpᵢ)).differentiableAt hk_ne |>.hasFDerivAt
  have hF_fd : HasFDerivAt F (DF_eq : (E' × ℝ) →L[ℝ] E) (pᵢ, 0) :=
    (hΘᵢ_fd.comp (pᵢ, 0) (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt).add
      ((ContinuousLinearMap.snd ℝ E' ℝ).hasFDerivAt.smul_const n₀)
  let Φ : OpenPartialHomeomorph (E' × ℝ) E := hF_cdAt.toOpenPartialHomeomorph F hF_fd hk_ne
  have hΦ_src : (pᵢ, (0 : ℝ)) ∈ Φ.source :=
    hF_cdAt.mem_toOpenPartialHomeomorph_source hF_fd hk_ne
  have hΦ_x₀ : Θᵢ pᵢ ∈ Φ.target := by simpa [Φ, F] using Φ.map_source hΦ_src
  have hΦ_symm_x₀ : Φ.symm (Θᵢ pᵢ) = (pᵢ, 0) := by
    have h1 : Φ (pᵢ, 0) = Θᵢ pᵢ := by simp [Φ, F]
    rw [← h1]
    exact Φ.left_inv hΦ_src
  have hΦ_symm_cdAt : ContDiffAt ℝ k Φ.symm (Θᵢ pᵢ) := by
    have hF_fd' : HasFDerivAt F (DF_eq : (E' × ℝ) →L[ℝ] E) (Φ.symm (Θᵢ pᵢ)) := by
      rwa [hΦ_symm_x₀]
    have hF_cdAt' : ContDiffAt ℝ k F (Φ.symm (Θᵢ pᵢ)) := by rwa [hΦ_symm_x₀]
    exact Φ.contDiffAt_symm hΦ_x₀ hF_fd' hF_cdAt'
  let τ : E' → E' := fun q ↦ (Φ.symm (Θⱼ q)).1
  have hΘⱼ_cdAt : ContDiffAt ℝ k Θⱼ pⱼ := (hcdⱼ pⱼ hpⱼ).contDiffAt (hdomⱼ.mem_nhds hpⱼ)
  have hΦ_symm_cdAt' : ContDiffAt ℝ k Φ.symm (Θⱼ pⱼ) := by rwa [← heq]
  have hτ_cdAt : ContDiffAt ℝ k τ pⱼ :=
    (contDiff_fst.contDiffAt.comp (Θⱼ pⱼ) hΦ_symm_cdAt').comp pⱼ hΘⱼ_cdAt
  have hτ_at : τ pⱼ = pᵢ := by simp [τ, ← heq, hΦ_symm_x₀]
  obtain ⟨W₁, hW₁_open, hW₁_pre⟩ := isOpen_induced_iff.mp hopenᵢ
  have hΦ_src_open : IsOpen ((Subtype.val : domᵢ → E') ⁻¹' {p | (p, (0 : ℝ)) ∈ Φ.source}) := by
    have hcont : Continuous (fun p : E' ↦ (p, (0 : ℝ))) := continuous_id.prodMk continuous_const
    exact (Φ.open_source.preimage hcont).preimage continuous_subtype_val
  obtain ⟨W₂, hW₂_open, hW₂_pre⟩ := hembᵢ.isOpen_iff.mp hΦ_src_open
  have hW₁_mem : Θⱼ pⱼ ∈ W₁ := by
    have hmemS : Θⱼ pⱼ ∈ S := hsubⱼ ⟨pⱼ, hpⱼ, rfl⟩
    have : (⟨Θⱼ pⱼ, hmemS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' W₁ := by
      rw [hW₁_pre]
      exact ⟨pᵢ, hpᵢ, heq⟩
    exact this
  have hW₂_mem : Θⱼ pⱼ ∈ W₂ := by
    rw [← heq]
    have h1 : (⟨pᵢ, hpᵢ⟩ : domᵢ) ∈ (Set.domRestrict domᵢ Θᵢ) ⁻¹' W₂ := by
      rw [hW₂_pre]
      exact hΦ_src
    exact h1
  have hev_domⱼ : ∀ᶠ q in 𝓝 pⱼ, q ∈ domⱼ := hdomⱼ.mem_nhds hpⱼ
  have hev_W₁ : ∀ᶠ q in 𝓝 pⱼ, Θⱼ q ∈ W₁ :=
    (hΘⱼ_cdAt.continuousAt).eventually (hW₁_open.mem_nhds hW₁_mem)
  have hev_W₂ : ∀ᶠ q in 𝓝 pⱼ, Θⱼ q ∈ W₂ :=
    (hΘⱼ_cdAt.continuousAt).eventually (hW₂_open.mem_nhds hW₂_mem)
  refine ⟨τ, hτ_cdAt, hτ_at, ?_⟩
  filter_upwards [hev_domⱼ, hev_W₁, hev_W₂] with q hq_dom hq_W₁ hq_W₂
  have hqS : Θⱼ q ∈ S := hsubⱼ ⟨q, hq_dom, rfl⟩
  have hq_im : Θⱼ q ∈ Θᵢ '' domᵢ := by
    have h1 : (⟨Θⱼ q, hqS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' W₁ := hq_W₁
    rwa [hW₁_pre] at h1
  obtain ⟨r, hr_dom, hr_eq⟩ := hq_im
  have hr_src : (r, (0 : ℝ)) ∈ Φ.source := by
    have h1 : (⟨r, hr_dom⟩ : domᵢ) ∈ (Set.domRestrict domᵢ Θᵢ) ⁻¹' W₂ := by
      simpa [Set.domRestrict, hr_eq] using hq_W₂
    rw [hW₂_pre] at h1
    exact h1
  have hτ_eq : τ q = r := by
    have hFr : Φ (r, 0) = Θⱼ q := by simpa [Φ, F] using hr_eq
    dsimp only [τ]
    rw [← hFr, Φ.left_inv hr_src]
  rw [hτ_eq]
  exact ⟨hr_dom, hr_eq⟩

/-! ### Concrete unit sphere models and witnesses -/

/-- For $n \ge 2$, the unit sphere $S^{n-1} \subset \mathbb{R}^n$ is a real-analytic implicit
hypersurface. -/
theorem sphere_isImplicitHypersurface {n : ℕ} (hn : 2 ≤ n) :
    IsImplicitHypersurface n ⊤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ω : Set E := {x : E | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 2}
  let Ψ : E → ℝ := sphereSignedDist 1
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsph_conn : IsConnected (Metric.sphere (0 : E) 1) := by
    rw [isConnected_iff_connectedSpace]
    exact TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n)
  have hΩ_pre : IsPreconnected Ω := by
    obtain ⟨y₀, hy₀⟩ := hsph_conn.nonempty
    have hy₀_mem : y₀ ∈ Ω := by
      rw [Metric.mem_sphere, dist_zero_right] at hy₀
      exact ⟨by linarith, by linarith⟩
    refine isPreconnected_of_forall y₀ fun x hx ↦ ?_
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [hx.1])
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let y : E := (‖x‖)⁻¹ • x
    have hy_sph : y ∈ Metric.sphere (0 : E) 1 := by
      simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    let seg : Set E := (fun t : ℝ ↦ t • y) '' Ioo (1 / 2 : ℝ) (3 / 2)
    have hseg_sub : seg ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      have ht_pos : 0 < t := by linarith [ht.1]
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_sph
      rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, hy_norm, mul_one]
      exact ht
    have hsph_sub : Metric.sphere (0 : E) 1 ⊆ Ω := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact ⟨by linarith, by linarith⟩
    refine ⟨Metric.sphere (0 : E) 1 ∪ seg, union_subset hsph_sub hseg_sub,
      Or.inl hy₀, Or.inr ⟨‖x‖, hx, ?_⟩, ?_⟩
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    · refine hsph_conn.isPreconnected.union'
        ⟨y, hy_sph, 1, ⟨by norm_num, by norm_num⟩, one_smul ℝ y⟩
        (isPreconnected_Ioo.image _ (continuous_id.smul continuous_const).continuousOn)
  have h0_fin : 0 < n := by omega
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨stdBasisVec ⟨0, h0_fin⟩, ?_⟩
    dsimp only [Ω]
    rw [mem_ofPred_eq, norm_stdBasisVec]
    norm_num
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_ball (x := (0 : E)) (r := 3 / 2)).subset fun x hx ↦ ?_
    simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hΨ_cd : ContDiffOn ℝ ⊤ Ψ Ω := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [hx.1])
    exact ((contDiffAt_norm ℝ hx_ne).sub contDiffAt_const).contDiffWithinAt
  have hΨ_grad : ∀ t ∈ Ω, gradient Ψ t ≠ 0 := by
    intro t ht
    have ht_ne : t ≠ 0 := norm_pos_iff.mp (by linarith [ht.1])
    intro h0
    have hnorm1 : ‖gradient Ψ t‖ = 1 :=
      (isEikonalOn_sphereSignedDist (d := n) 1).2 t (by simpa using ht_ne)
    rw [h0, norm_zero] at hnorm1
    norm_num at hnorm1
  refine ⟨Ω, Ψ, hΩ_open, hΩ_pre, hΩ_ne, hΩ_bdd, hΨ_cd, hΨ_grad, ?_⟩
  ext x
  simp only [mem_sep_iff, mem_sphere_zero_iff_norm, Ψ, sphereSignedDist_apply, sub_eq_zero, Ω]
  constructor
  · intro hx
    exact ⟨⟨by linarith, by linarith⟩, hx⟩
  · exact fun hx ↦ hx.2

/-- For $n \ge 2$, the unit sphere $S^{n-1} \subset \mathbb{R}^n$ is a real-analytic parametric
hypersurface. -/
theorem sphere_isParametricHypersurface {n : ℕ} (hn : 2 ≤ n) :
    IsParametricHypersurface n ⊤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isParametricHypersurface_of_isCompact_isImplicitHypersurface (by omega) le_top
    (isCompact_sphere 0 1) (sphere_isImplicitHypersurface hn)

/-- Non-vacuity witness: the unit circle in $\mathbb{R}^2$ is an implicit $C^\omega$-hypersurface.
-/
theorem exists_isImplicitHypersurface :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsImplicitHypersurface 2 ⊤ S :=
  ⟨Metric.sphere 0 1, sphere_isImplicitHypersurface le_rfl⟩

/-- Non-tautology witness: $\mathbb{R}^2$ is not an implicit hypersurface. -/
theorem exists_not_isImplicitHypersurface :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsImplicitHypersurface 2 ⊤ S := by
  refine ⟨univ, ?_⟩
  rintro ⟨Ω, Ψ, _, _, _, hΩ_bdd, _, _, hS⟩
  have huniv_sub : (univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω := by
    intro x hx
    rw [hS] at hx
    exact hx.1
  have huniv_bdd : Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hΩ_bdd.subset huniv_sub
  obtain ⟨r, hr⟩ := huniv_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) := (|r| + 1) • stdBasisVec 0
  have hx := hr (mem_univ x)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_stdBasisVec,
    mul_one, abs_of_pos (by positivity : 0 < |r| + 1)] at hx
  linarith [le_abs_self r]

/-- Non-vacuity witness: the unit circle in $\mathbb{R}^2$ is a parametric
$C^\omega$-hypersurface. -/
theorem exists_isParametricHypersurface :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsParametricHypersurface 2 ⊤ S :=
  ⟨Metric.sphere 0 1, sphere_isParametricHypersurface le_rfl⟩

/-- Non-tautology witness: the singleton $\{0\} \subset \mathbb{R}^2$ is not a parametric
hypersurface. -/
theorem exists_not_isParametricHypersurface :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsParametricHypersurface 2 ⊤ S := by
  refine ⟨{(0 : EuclideanSpace ℝ (Fin 2))}, ?_⟩
  rintro ⟨M, dom, Θ, hdom, _, hinj, hcov, _⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋃ j, Θ j '' dom j := hcov ▸ rfl
  obtain ⟨j, p, hp, _⟩ := mem_iUnion.mp h0
  have hev : Θ j =ᶠ[𝓝 p] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [(hdom j).1.mem_nhds hp] with q hq
    have hq_mem : Θ j q ∈ ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) :=
      hcov.symm ▸ mem_iUnion.mpr ⟨j, q, hq, rfl⟩
    exact hq_mem
  have hfd0 : fderiv ℝ (Θ j) p = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hinj_p := hinj j p hp
  rw [hfd0] at hinj_p
  have heq : (stdBasisVec (0 : Fin (2 - 1))) = 0 :=
    hinj_p (by simp)
  have hnorm := congrArg norm heq
  simp at hnorm

end Papers.arxiv_1802_05560

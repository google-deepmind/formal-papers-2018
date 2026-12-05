module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1802_05560.Hypersurface
public import Papers.arxiv_1802_05560.ProperExtension

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Papers.arxiv_1802_05560.GunterCalculus

/-!
# Normal Tubular Neighborhoods, Parallel Level Sets, and Uniqueness

Formalization of the normal tubular neighborhood $\Omega_{\mathcal{S},\varepsilon}$ (eq. (17)),
parallel level sets $\mathcal{S}_t$ (Theorem 1), and uniqueness of proper extensions (eq. (16))
and eikonal solutions (eq. (2)) via ODE integral curves from Section 3 of `arXiv:1802.05560v1`.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.normalTube`, `Papers.arxiv_1802_05560.normalTube_def`,
  `Papers.arxiv_1802_05560.mem_normalTube_iff`,
  `Papers.arxiv_1802_05560.subset_normalTube`: normal tubular neighborhood
  $\{x + t\nu(x) \mid x \in S,\; |t| < \varepsilon\}$.
- `Papers.arxiv_1802_05560.normalTubeMap`, `Papers.arxiv_1802_05560.normalTubeMap_def`,
  `Papers.arxiv_1802_05560.normalTubeMap_zero`,
  `Papers.arxiv_1802_05560.normalTubeMap_mem_normalTube`: normal ray map
  $(x, t) \mapsto x + t\nu(x)$.
- `Papers.arxiv_1802_05560.parallel_levelSet_eq_and_normal_of_eikonalBVP`: identification of
  parallel level sets $S_t = \{x + t\nu(x) \mid x \in S\}$ and orthogonality of $\nu(x)$ to
  $S_t$.
- `Papers.arxiv_1802_05560.properExtension_eq_on_normalTube`,
  `Papers.arxiv_1802_05560.eikonalBVP_eqOn_normalTube`: uniqueness of proper extensions and
  eikonal solutions on `normalTube S ν ε`.

## Source correspondence

- eq. (17): `Papers.arxiv_1802_05560.normalTube`.
- eq. (16), Theorem 1 (uniqueness and parallel level sets):
  `Papers.arxiv_1802_05560.parallel_levelSet_eq_and_normal_of_eikonalBVP`,
  `Papers.arxiv_1802_05560.properExtension_eq_on_normalTube`,
  `Papers.arxiv_1802_05560.eikonalBVP_eqOn_normalTube`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Normal tubular neighborhood and parallel level sets -/

section TubularNeighborhood

/-- The $\varepsilon$-normal tubular neighborhood
$\Omega_{\mathcal{S},\varepsilon} = \{x + t\nu(x) \mid x \in S,\; |t| < \varepsilon\}$. -/
def normalTube {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ x ∈ S, ∃ t : ℝ, |t| < ε ∧ z = x + t • ν x}

/-- Unfolding lemma for `normalTube`. -/
lemma normalTube_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    normalTube S ν ε = {z | ∃ x ∈ S, ∃ t : ℝ, |t| < ε ∧ z = x + t • ν x} :=
  rfl

@[simp, grind =]
lemma mem_normalTube_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ normalTube S ν ε ↔ ∃ x ∈ S, ∃ t : ℝ, |t| < ε ∧ z = x + t • ν x :=
  Iff.rfl

/-- When $\varepsilon > 0$, the base set $S$ is contained in `normalTube S ν ε`. -/
lemma subset_normalTube {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    S ⊆ normalTube S ν ε :=
  fun x hx ↦ ⟨x, hx, 0, by simpa using hε, by simp⟩

/-- The normal ray map $(x, t) \mapsto x + t\nu(x)$. -/
def normalTubeMap {n : ℕ} (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + t • ν x

/-- Unfolding lemma for `normalTubeMap`. -/
lemma normalTubeMap_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    normalTubeMap ν x t = x + t • ν x :=
  rfl

@[simp, grind =]
lemma normalTubeMap_zero {n : ℕ} (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : normalTubeMap ν x 0 = x := by
  simp [normalTubeMap_def]

/-- Any normal ray point $x + t\nu(x)$ with $x \in S$ and $|t| < \varepsilon$ belongs to
`normalTube S ν ε`. -/
lemma normalTubeMap_mem_normalTube {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) {t : ℝ} (ht : |t| < ε) :
    normalTubeMap ν x t ∈ normalTube S ν ε :=
  ⟨x, hx, t, ht, rfl⟩

/-- **Parallel level set identity (Theorem 1)**: for any $C^k$ ($k \ge 2$, $n \ge 1$) implicit
hypersurface $S = \{x \in \Omega \mid \Psi(x) = 0\}$ equipped with an eikonal solution $\Phi_S$
satisfying $\Phi_S(x + s\nu(x)) = s$ and $\nabla\Phi_S(x + s\nu(x)) = \nu(x)$ on
`normalTube S ν ε`, each level set $\{y \in \mathrm{normalTube}\,S\,\nu\,\varepsilon \mid
\Phi_S(y) = t\}$ ($|t| < \varepsilon$) equals $\{x + t\nu(x) \mid x \in S\}$ and has $\nu(x)$
orthogonal to tangent curves and tangent subspaces at $x + t\nu(x)$. -/
theorem parallel_levelSet_eq_and_normal_of_eikonalBVP {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ_S : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hopen : IsOpen (normalTube {t ∈ Ω | Ψ t = 0} (implicitNormal Ψ) ε))
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    (hcd : ContDiffOn ℝ 2 Φ_S (normalTube {t ∈ Ω | Ψ t = 0} (implicitNormal Ψ) ε))
    (hval : ∀ x ∈ {t ∈ Ω | Ψ t = 0}, ∀ s : ℝ, |s| < ε →
      Φ_S (x + s • implicitNormal Ψ x) = s ∧
        gradient Φ_S (x + s • implicitNormal Ψ x) = implicitNormal Ψ x)
    {t : ℝ} (ht : |t| < ε) :
    let S := {x ∈ Ω | Ψ x = 0}
    let ν := implicitNormal Ψ
    let S_t := {y ∈ normalTube S ν ε | Φ_S y = t}
    S_t = (fun x ↦ x + t • ν x) '' S ∧
      (∀ x ∈ S, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s₀ : ℝ),
        (∀ᶠ s in 𝓝 s₀, γ s ∈ S_t) → γ s₀ = x + t • ν x → DifferentiableAt ℝ γ s₀ →
        ⟪ν x, deriv γ s₀⟫ = 0) ∧
      (∀ (m : ℕ) (dom : Set (EuclideanSpace ℝ (Fin m)))
        (Θ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)),
        IsOpen dom → p ∈ dom → Θ '' dom ⊆ S → DifferentiableAt ℝ Θ p → ContDiffAt ℝ 1 (ν ∘ Θ) p →
        ∀ u : EuclideanSpace ℝ (Fin m),
          ⟪ν (Θ p), fderiv ℝ (fun q ↦ Θ q + t • ν (Θ q)) p u⟫ = 0) := by
  intro S ν S_t
  refine ⟨?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, s, hs, rfl⟩, hyΦ⟩
      rw [(hval x hx s hs).1] at hyΦ
      subst hyΦ
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, t, ht, rfl⟩, (hval x hx t ht).1⟩
  · intro x hx γ s₀ hγ_mem hγ0 hγ_diff
    have hz : x + t • ν x ∈ normalTube S ν ε := ⟨x, hx, t, ht, rfl⟩
    have hΦ_cd1 : ContDiffAt ℝ 1 Φ_S (x + t • ν x) :=
      ((hcd _ hz).contDiffAt (hopen.mem_nhds hz)).of_le (by norm_num)
    have h_orth := implicitNormal_orthogonal_tangent_curve (Ω := normalTube S ν ε)
      (Ψ := fun y ↦ Φ_S y - t)
      (Filter.Eventually.mono hγ_mem fun s hs ↦ ⟨hs.1, sub_eq_zero.mpr hs.2⟩)
      (by rw [hγ0]; exact hΦ_cd1.sub contDiffAt_const) hγ_diff
    have hgrad_sub : gradient (fun y ↦ Φ_S y - t) (x + t • ν x) = ν x := by
      have hfd : fderiv ℝ (fun y ↦ Φ_S y - t) (x + t • ν x) = fderiv ℝ Φ_S (x + t • ν x) :=
        ((hΦ_cd1.differentiableAt one_ne_zero).hasFDerivAt.sub_const t).fderiv
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, hfd, ← toDual_gradient, (hval x hx t ht).2]
    have himp_eq : implicitNormal (fun y ↦ Φ_S y - t) (γ s₀) = ν x := by
      rw [hγ0, implicitNormal_def, hgrad_sub,
        show ‖ν x‖ = 1 from norm_implicitNormal_eq_one (hgrad x hx.1), inv_one, one_smul]
    rwa [himp_eq] at h_orth
  · intro m dom Θ p hdom hp hsub hΘ_diff hνΘ_diff u
    have hpS : Θ p ∈ S := hsub ⟨p, hp, rfl⟩
    have hz : Θ p + t • ν (Θ p) ∈ normalTube S ν ε := ⟨Θ p, hpS, t, ht, rfl⟩
    have hΦ_cd1 : ContDiffAt ℝ 1 Φ_S (Θ p + t • ν (Θ p)) :=
      ((hcd _ hz).contDiffAt (hopen.mem_nhds hz)).of_le (by norm_num)
    have h_const : (fun q ↦ Φ_S (Θ q + t • ν (Θ q))) =ᶠ[𝓝 p] fun _ ↦ t := by
      filter_upwards [hdom.mem_nhds hp] with q hq
      exact (hval (Θ q) (hsub ⟨q, hq, rfl⟩) t ht).1
    have h_diff : DifferentiableAt ℝ (fun q ↦ Θ q + t • ν (Θ q)) p :=
      hΘ_diff.add ((hνΘ_diff.differentiableAt one_ne_zero).const_smul t)
    have hchain : HasFDerivAt (fun q ↦ Φ_S (Θ q + t • ν (Θ q)))
        ((fderiv ℝ Φ_S (Θ p + t • ν (Θ p))).comp
          (fderiv ℝ (fun q ↦ Θ q + t • ν (Θ q)) p)) p :=
      (hΦ_cd1.differentiableAt one_ne_zero).hasFDerivAt.comp p h_diff.hasFDerivAt
    have hfd0 : fderiv ℝ (fun q ↦ Φ_S (Θ q + t • ν (Θ q))) p = 0 := by
      rw [h_const.fderiv_eq, fderiv_const_apply]
    have hval0 : fderiv ℝ Φ_S (Θ p + t • ν (Θ p))
        (fderiv ℝ (fun q ↦ Θ q + t • ν (Θ q)) p u) = 0 := by
      have h1 := DFunLike.congr_fun hchain.fderiv u
      rw [hfd0, zero_apply] at h1
      exact h1.symm
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, (hval (Θ p) hpS t ht).2] at hval0
    exact hval0

end TubularNeighborhood

/-! ### Uniqueness of proper extensions and eikonal solutions -/

section Uniqueness

/-- **Theorem 1 (Uniqueness of proper extension, eq. (16))**:
if $\mathcal{N}$ is a proper extension of $\nu$ on an open set $W \supseteq
\mathrm{normalTube}\,S\,\nu\,\varepsilon$, then $\mathcal{N}(x + t\nu(x)) = \nu(x)$ for all
$x \in S$ and $|t| < \varepsilon$. -/
theorem properExtension_eq_on_normalTube {n : ℕ} {S W : Set (EuclideanSpace ℝ (Fin n))}
    {ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hNW : normalTube S ν ε ⊆ W) (hprop : IsProperExtensionOn S W ν N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) {t : ℝ} (ht : |t| < ε) :
    N (x + t • ν x) = ν x := by
  let A : Set (Set.Ioo (-ε) ε) := {s | N (x + (s : ℝ) • ν x) = ν x}
  have hmem_W (s : Set.Ioo (-ε) ε) : x + (s : ℝ) • ν x ∈ W :=
    hNW ⟨x, hx, s, abs_lt.mpr s.2, rfl⟩
  have hcont : Continuous fun s : Set.Ioo (-ε) ε ↦ x + (s : ℝ) • ν x :=
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hN_cont : Continuous fun s : Set.Ioo (-ε) ε ↦ N (x + (s : ℝ) • ν x) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hsW : x + (s : ℝ) • ν x ∈ W := hmem_W s
    have hNat : ContinuousAt N (x + (s : ℝ) • ν x) :=
      ((hprop.1.2.2.1 _ hsW).continuousWithinAt.continuousAt (hprop.1.1.mem_nhds hsW))
    exact ContinuousAt.comp (g := N) (f := fun r : Set.Ioo (-ε) ε ↦ x + (r : ℝ) • ν x)
      hNat hcont.continuousAt
  have hA_closed : IsClosed A := isClosed_eq hN_cont continuous_const
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hsA
    let x₀ : EuclideanSpace ℝ (Fin n) := x + (s : ℝ) • ν x
    have hx₀W : x₀ ∈ W := hmem_W s
    have hNC1 : ContDiffAt ℝ 1 N x₀ :=
      (hprop.1.2.2.1 x₀ hx₀W).contDiffAt (hprop.1.1.mem_nhds hx₀W)
    obtain ⟨γ, hγ0, δ, hδ_pos, hγ_ode⟩ :=
      hNC1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    have hγ_cont_W : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ W := by
      have hdiff0 : DifferentiableAt ℝ γ 0 :=
        (hγ_ode 0 ⟨by linarith, by linarith⟩).differentiableAt
      exact hdiff0.continuousAt.eventually (by rw [hγ0]; exact hprop.1.1.mem_nhds hx₀W)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hγ_cont_W
    let δ' := min δ ρ
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hρ_pos
    have hγ_deriv : ∀ u ∈ Ioo (-δ') δ', HasDerivAt γ (N (γ u)) u ∧ γ u ∈ W := by
      intro u hu
      have hu1 : u ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith [hu.1, min_le_left δ ρ],
        by linarith [hu.2, min_le_left δ ρ]⟩
      have hu2 : dist u 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hu.1, min_le_right δ ρ], by linarith [hu.2, min_le_right δ ρ]⟩
      exact ⟨hγ_ode u hu1, hρ_sub hu2⟩
    have hγ'_deriv : ∀ u ∈ Ioo (-δ') δ',
        HasDerivAt (fun τ ↦ N (γ τ)) 0 u := by
      intro u hu
      have hγu := hγ_deriv u hu
      have hNu : DifferentiableAt ℝ N (γ u) :=
        ((hprop.1.2.2.1 (γ u) hγu.2).contDiffAt (hprop.1.1.mem_nhds hγu.2)).differentiableAt
          one_ne_zero
      have hcomp := hNu.hasFDerivAt.comp_hasDerivAt u hγu.1
      rwa [fderiv_self_eq_zero_of_isProperExtensionOn hprop hγu.2] at hcomp
    have hconst_N : ∀ u ∈ Ioo (-δ') δ', N (γ u) = ν x := by
      intro u hu
      have hdiff_on : DifferentiableOn ℝ (fun τ ↦ N (γ τ)) (Ioo (-δ') δ') :=
        fun v hv ↦ (hγ'_deriv v hv).differentiableAt.differentiableWithinAt
      have heq := (convex_Ioo (-δ') δ').is_const_of_fderivWithin_eq_zero hdiff_on
        (fun v hv ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hv, (hγ'_deriv v hv).hasFDerivAt.fderiv]
          simp)
        hu (⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩ : (0 : ℝ) ∈ Ioo (-δ') δ')
      rw [heq, hγ0]
      exact hsA
    have hline_deriv : ∀ u ∈ Ioo (-δ') δ', HasDerivAt (fun τ ↦ γ τ - (x₀ + τ • ν x)) 0 u := by
      intro u hu
      have hγu := (hγ_deriv u hu).1
      rw [hconst_N u hu] at hγu
      have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • ν x) (ν x) u := by
        simpa using ((hasDerivAt_id' u).smul_const (ν x)).const_add x₀
      simpa [sub_self] using hγu.fun_sub hline
    have hγ_eq_line : ∀ u ∈ Ioo (-δ') δ', γ u = x₀ + u • ν x := by
      intro u hu
      have hdiff_on : DifferentiableOn ℝ (fun τ ↦ γ τ - (x₀ + τ • ν x)) (Ioo (-δ') δ') :=
        fun v hv ↦ (hline_deriv v hv).differentiableAt.differentiableWithinAt
      have heq := (convex_Ioo (-δ') δ').is_const_of_fderivWithin_eq_zero hdiff_on
        (fun v hv ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hv, (hline_deriv v hv).hasFDerivAt.fderiv]
          simp)
        hu (⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩ : (0 : ℝ) ∈ Ioo (-δ') δ')
      have h0 : γ 0 - (x₀ + (0 : ℝ) • ν x) = 0 := by simp [hγ0]
      rw [h0] at heq
      exact sub_eq_zero.mp heq
    have hball_mem : Metric.ball s δ' ⊆ A := by
      intro r hr
      have hr_dist : |(r : ℝ) - (s : ℝ)| < δ' := by
        simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hr
      have hu : (r : ℝ) - (s : ℝ) ∈ Ioo (-δ') δ' := abs_lt.mp hr_dist
      have hN_eq := hconst_N ((r : ℝ) - (s : ℝ)) hu
      have hγ_eq := hγ_eq_line ((r : ℝ) - (s : ℝ)) hu
      have hvec : x₀ + ((r : ℝ) - (s : ℝ)) • ν x = x + (r : ℝ) • ν x := by
        dsimp [x₀]; rw [add_assoc, ← add_smul]; ring_nf
      change N (x + (r : ℝ) • ν x) = ν x
      rw [← hvec, ← hγ_eq]
      exact hN_eq
    exact mem_nhds_iff.mpr ⟨Metric.ball s δ', hball_mem, Metric.isOpen_ball,
      Metric.mem_ball_self hδ'_pos⟩
  have hclopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have h0A : (⟨0, by constructor <;> linarith⟩ : Set.Ioo (-ε) ε) ∈ A := by
    change N (x + (0 : ℝ) • ν x) = ν x
    simp [hprop.1.2.2.2.2 hx]
  have hpre : PreconnectedSpace (Set.Ioo (-ε) ε) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  rcases isClopen_iff.mp hclopen with h_empty | h_univ
  · exfalso; rw [h_empty] at h0A; exact h0A
  · have ht_mem : (⟨t, abs_lt.mp ht⟩ : Set.Ioo (-ε) ε) ∈ A := by rw [h_univ]; trivial
    exact ht_mem

/-- **Theorem 1 (Uniqueness for eq. (2))**: any two $C^2$ solutions $\Phi_1, \Phi_2$ of
the eikonal boundary value problem on an open set $W \supseteq
\mathrm{normalTube}\,S\,\nu\,\varepsilon$ coincide everywhere on `normalTube S ν ε`. -/
theorem eikonalBVP_eqOn_normalTube {n : ℕ} {S W : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hNW : normalTube S ν ε ⊆ W) (hΦ₁ : IsEikonalBVP S W ν Φ₁) (hΦ₂ : IsEikonalBVP S W ν Φ₂) :
    Set.EqOn Φ₁ Φ₂ (normalTube S ν ε) := by
  intro z hz
  obtain ⟨x, hx, t, ht, rfl⟩ := hz
  have hP₁ := gradient_isProperExtensionOn_of_isEikonalBVP hΦ₁
  have hP₂ := gradient_isProperExtensionOn_of_isEikonalBVP hΦ₂
  let g : ℝ → ℝ := fun τ ↦ Φ₁ (x + τ • ν x) - Φ₂ (x + τ • ν x)
  have hg_deriv : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt g 0 τ := by
    intro τ hτ
    have hτW : x + τ • ν x ∈ W := hNW ⟨x, hx, τ, abs_lt.mpr hτ, rfl⟩
    have h1 : HasGradientAt Φ₁ (gradient Φ₁ (x + τ • ν x)) (x + τ • ν x) :=
      ((hΦ₁.2.2.1 _ hτW).contDiffAt (hΦ₁.1.mem_nhds hτW)).differentiableAt
        (by norm_num) |>.hasGradientAt
    have h2 : HasGradientAt Φ₂ (gradient Φ₂ (x + τ • ν x)) (x + τ • ν x) :=
      ((hΦ₂.2.2.1 _ hτW).contDiffAt (hΦ₂.1.mem_nhds hτW)).differentiableAt
        (by norm_num) |>.hasGradientAt
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • ν x) (ν x) τ := by
      simpa using ((hasDerivAt_id' τ).smul_const (ν x)).const_add x
    have hc1 := h1.hasFDerivAt.comp_hasDerivAt τ hline
    have hc2 := h2.hasFDerivAt.comp_hasDerivAt τ hline
    have hg1 : gradient Φ₁ (x + τ • ν x) = ν x :=
      properExtension_eq_on_normalTube hε hNW hP₁ hx (abs_lt.mpr hτ)
    have hg2 : gradient Φ₂ (x + τ • ν x) = ν x :=
      properExtension_eq_on_normalTube hε hNW hP₂ hx (abs_lt.mpr hτ)
    have hsub := hc1.sub hc2
    simp only [InnerProductSpace.toDual_apply_apply, hg1, hg2, sub_self] at hsub
    exact hsub
  have hg_diff : DifferentiableOn ℝ g (Ioo (-ε) ε) :=
    fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt
  have hconst := (convex_Ioo (-ε) ε).is_const_of_fderivWithin_eq_zero hg_diff
    (fun τ hτ ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioo hτ, (hg_deriv τ hτ).hasFDerivAt.fderiv]
      simp)
    (abs_lt.mp ht) (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-ε) ε)
  have hg0 : g 0 = 0 := by simp [g, hΦ₁.2.2.2.2.1 hx, hΦ₂.2.2.2.2.1 hx]
  exact sub_eq_zero.mp (hconst.trans hg0)

end Uniqueness

end Papers.arxiv_1802_05560

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1802_05560.Hypersurface
public import Papers.arxiv_1802_05560.ProperExtension
public import Papers.arxiv_1802_05560.TubularUniqueness

import Mathlib.Analysis.InnerProductSpace.Basic
import Papers.arxiv_1802_05560.ParametricImplicit
import Papers.arxiv_1802_05560.TubularCharts

/-!
# Existence and Uniqueness of Proper Extensions and Eikonal Solutions

Formalization of the main existence and uniqueness theorems of Section 3 of `arXiv:1802.05560v1`:

1. **Global compact existence and uniqueness (Theorem 1, eqs. (16), (18), (19))**: for every
   compact implicit $C^k$-hypersurface $S \subset \mathbb{R}^n$ with $k \ge 2$ and $n \ge 1$,
   there exists $\varepsilon > 0$ such that the normal tubular map $(x, t) \mapsto x + t\nu(x)$
   maps $S \times (-\varepsilon, \varepsilon)$ bijectively onto an open neighborhood
   `normalTube S ν ε` of $S$, the signed-distance coordinate
   $\Phi_{\mathcal{S}}(x + t\nu(x)) = t$ is $C^k$-smooth on `normalTube S ν ε` and solves the
   eikonal boundary value problem uniquely, and $\mathcal{N} = \nabla\Phi_{\mathcal{S}}$ is the
   unique $C^{k-1}$ proper extension of $\nu$.
2. **Repaired local existence (Theorem 1 without compactness)**: without assuming compactness,
   every $C^k$ ($k \ge 2$, $n \ge 1$) implicit hypersurface admits a local eikonal solution and
   proper extension on a tubular neighborhood around each point $x_0 \in S$.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.exists_eikonalBVP_of_isCompact_isImplicitHypersurface`: global
  existence and uniqueness of the $C^k$ signed-distance eikonal solution on a compact $C^k$
  ($k \ge 2$) implicit hypersurface.
- `Papers.arxiv_1802_05560.exists_unique_properExtension_of_isCompact_isImplicitHypersurface`:
  global existence and uniqueness of the $C^{k-1}$ proper extension $\mathcal{N}(x + t\nu(x)) =
  \nu(x)$ on a compact $C^k$ ($k \ge 2$) implicit hypersurface.
- `Papers.arxiv_1802_05560.exists_local_eikonalBVP_of_isImplicitHypersurface`: local existence
  of an eikonal solution and proper extension around any point of a (possibly non-compact) $C^k$
  ($k \ge 2$) implicit hypersurface.
- `Papers.arxiv_1802_05560.exists_unitCircle_eikonalBVP_and_properExtension`: joint-satisfiability
  witness for the eikonal BVP and proper extension theorems on the unit circle $S^1$.

## Source correspondence

- Theorem 1, eqs. (16), (18), (19) (existence for compact $C^k$, $k \ge 2$, and local repair):
  `Papers.arxiv_1802_05560.exists_eikonalBVP_of_isCompact_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.exists_unique_properExtension_of_isCompact_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.exists_local_eikonalBVP_of_isImplicitHypersurface`.

## Formalization notes

- Theorem 1 in `arXiv:1802.05560v1` omits two hypotheses needed for its statement as written:
  (1) $k \ge 2$ (Definition 3 permits $k = 1$, for which the unit normal need not be $C^1$ and
  need not admit any $C^1$ proper extension; see `Sharpness.lean`), and (2) compactness of
  $\mathcal{S}$ (or passing to a neighborhood of a single point $x_0 \in \mathcal{S}$) to obtain
  a uniform tubular radius $\varepsilon > 0$ on which normal rays do not self-intersect so that
  $\Phi_{\mathcal{S}}$ is well-defined on $\Omega_{\mathcal{S},\varepsilon}$ (see
  `NoncompactSharpness.lean` and `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Global compact and local existence of eikonal solutions and proper extensions -/

section Existence

/-- **Theorem 1 (Global existence and uniqueness of eikonal BVP, eqs. (18), (19))**: for any
compact $C^k$ ($k \ge 2$, $n \ge 1$) implicit hypersurface $S = \{t \in \Omega \mid \Psi(t) = 0\}$,
there exists $\varepsilon > 0$ such that:
1. `normalTube S (implicitNormal Ψ) ε` is an open neighborhood of $S$;
2. $(x, t) \mapsto x + t\,\nu(x)$ is injective on $S \times (-\varepsilon, \varepsilon)$;
3. there exists a $C^k$-smooth signed-distance coordinate $\Phi_S$ on
   `normalTube S (implicitNormal Ψ) ε` satisfying $\Phi_S(x + t\nu(x)) = t$,
   $\nabla\Phi_S(x + t\nu(x)) = \nu(x)$, and `IsEikonalBVP S (normalTube S ν ε) ν Φ_S`, which is
   unique on `normalTube S (implicitNormal Ψ) ε`. -/
theorem exists_eikonalBVP_of_isCompact_isImplicitHypersurface {n : ℕ} (hn : 1 ≤ n)
    {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    (hcomp : IsCompact {t ∈ Ω | Ψ t = 0}) :
    let S := {t ∈ Ω | Ψ t = 0}
    let ν := implicitNormal Ψ
    ∃ ε > 0,
      IsOpen (normalTube S ν ε) ∧
      S ⊆ normalTube S ν ε ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ s t : ℝ, |s| < ε → |t| < ε →
        x + s • ν x = y + t • ν y → x = y ∧ s = t) ∧
      ∃ Φ_S : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ k Φ_S (normalTube S ν ε) ∧
        IsEikonalBVP S (normalTube S ν ε) ν Φ_S ∧
        (∀ x ∈ S, ∀ t : ℝ, |t| < ε →
          Φ_S (x + t • ν x) = t ∧ gradient Φ_S (x + t • ν x) = ν x) ∧
        (∀ Φ' : EuclideanSpace ℝ (Fin n) → ℝ,
          IsEikonalBVP S (normalTube S ν ε) ν Φ' → Set.EqOn Φ' Φ_S (normalTube S ν ε)) := by
  intro S ν
  by_cases hS_empty : S = ∅
  · refine ⟨1, zero_lt_one, ?_, ?_, ?_, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩
    · have : normalTube S ν 1 = ∅ := by ext z; simp [hS_empty]
      rw [this]; exact isOpen_empty
    · simp [hS_empty]
    · intro x hx; rw [hS_empty] at hx; exact hx.elim
    · have : normalTube S ν 1 = ∅ := by ext z; simp [hS_empty]
      rw [this]; exact contDiffOn_empty (f := fun _ ↦ (0 : ℝ))
    · have hW : normalTube S ν 1 = ∅ := by ext z; simp [hS_empty]
      refine ⟨by rw [hW]; exact isOpen_empty, by simp [hS_empty],
        by rw [hW]; exact contDiffOn_empty (f := fun _ ↦ (0 : ℝ)),
        ?_, fun x hx ↦ by rw [hS_empty] at hx; exact hx.elim,
        fun x hx ↦ by rw [hS_empty] at hx; exact hx.elim⟩
      intro x hx; rw [hW] at hx; exact hx.elim
    · intro x hx; rw [hS_empty] at hx; exact hx.elim
    · intro Φ' _ z hz
      obtain ⟨x, hx, _⟩ := hz
      rw [hS_empty] at hx; exact hx.elim
  have hS_ne : S.Nonempty := nonempty_iff_ne_empty.mpr hS_empty
  choose ω_pt Θ_pt ε_pt V_pt φ_pt hω_pt hΘ_pt hsub_pt hmem_pt hopen_pt hΘinj_pt hε_pt hV_pt
    hVeq_pt hφcd_pt hφprop_pt using
    fun x : ↥S ↦ local_tubular_chart_of_implicit hn hk hΩ hΨ hgrad x.2
  have hW_pt : ∀ x : ↥S, ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' W =
        (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ_pt x '' ω_pt x) :=
    fun x ↦ isOpen_induced_iff.mp (hopen_pt x)
  choose W_pt hW_open hW_pre using hW_pt
  have hSW_eq : ∀ x : ↥S, S ∩ W_pt x = Θ_pt x '' ω_pt x := by
    intro x
    ext y
    constructor
    · rintro ⟨hyS, hyW⟩
      have h1 : (⟨y, hyS⟩ : ↥S) ∈ (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' W_pt x := hyW
      rwa [hW_pre x] at h1
    · intro hy
      refine ⟨hsub_pt x hy, ?_⟩
      have h1 : (⟨y, hsub_pt x hy⟩ : ↥S) ∈
          (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ_pt x '' ω_pt x) := hy
      rw [← hW_pre x] at h1
      exact h1
  have hcompact_sub : IsCompact (univ : Set ↥S) := isCompact_iff_isCompact_univ.mp hcomp
  obtain ⟨t_fin, ht_cov⟩ := hcompact_sub.elim_finite_subcover
    (fun x : ↥S ↦ (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' W_pt x)
    (fun x ↦ (hW_open x).preimage continuous_subtype_val)
    (fun x _ ↦ by
      refine mem_iUnion.mpr ⟨x, ?_⟩
      change x.1 ∈ W_pt x
      have h1 : x.1 ∈ S ∩ W_pt x := (hSW_eq x).symm ▸ hmem_pt x
      exact h1.2)
  have ht_ne : t_fin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hcov := ht_cov (mem_univ (⟨x₀, hx₀⟩ : ↥S))
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨x, hx_t, _⟩ := hcov
    exact ⟨x, hx_t⟩
  have hS_cov : S ⊆ ⋃ x ∈ t_fin, W_pt x := by
    intro y hyS
    have hcov := ht_cov (mem_univ (⟨y, hyS⟩ : ↥S))
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨x, hx_t, hxW⟩ := hcov
    exact mem_iUnion₂.mpr ⟨x, hx_t, hxW⟩
  obtain ⟨δ, hδ_pos, hδ_leb⟩ := lebesgue_number_lemma_of_metric hcomp
    (fun x : ↥t_fin ↦ hW_open x.1)
    (by
      intro y hy
      obtain ⟨x, hx_t, hxW⟩ := mem_iUnion₂.mp (hS_cov hy)
      exact mem_iUnion.mpr ⟨⟨x, hx_t⟩, hxW⟩)
  let ε_min : ℝ := t_fin.inf' ht_ne ε_pt
  have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hε_pt x
  let ε : ℝ := min (δ / 3) ε_min
  have hε_pos : 0 < ε := lt_min (by positivity) hε_min_pos
  have hε_le_pt : ∀ x ∈ t_fin, ε ≤ ε_pt x :=
    fun x hx ↦ (min_le_right _ _).trans (Finset.inf'_le ε_pt hx)
  have h_loc_inj : ∀ (x₀ : ↥S) (p₁ p₂ : EuclideanSpace ℝ (Fin (n - 1))) (s₁ s₂ : ℝ),
      p₁ ∈ ω_pt x₀ → p₂ ∈ ω_pt x₀ → |s₁| < ε_pt x₀ → |s₂| < ε_pt x₀ →
      Θ_pt x₀ p₁ + s₁ • ν (Θ_pt x₀ p₁) = Θ_pt x₀ p₂ + s₂ • ν (Θ_pt x₀ p₂) →
      p₁ = p₂ ∧ s₁ = s₂ := by
    intro x₀ p₁ p₂ s₁ s₂ hp₁ hp₂ hs₁ hs₂ heq
    have hs₁' : s₁ ∈ Ioo (-(ε_pt x₀)) (ε_pt x₀) := abs_lt.mp hs₁
    have hs₂' : s₂ ∈ Ioo (-(ε_pt x₀)) (ε_pt x₀) := abs_lt.mp hs₂
    have hφ1 := (hφprop_pt x₀ p₁ hp₁ s₁ hs₁').1
    have hφ2 := (hφprop_pt x₀ p₂ hp₂ s₂ hs₂').1
    have hs_eq : s₁ = s₂ := by rw [← hφ1, heq, hφ2]
    subst hs_eq
    have hg1 := (hφprop_pt x₀ p₁ hp₁ s₁ hs₁').2
    have hg2 := (hφprop_pt x₀ p₂ hp₂ s₁ hs₂').2
    have hΘ_eq : Θ_pt x₀ p₁ = Θ_pt x₀ p₂ := by
      have h1 : Θ_pt x₀ p₁ = (Θ_pt x₀ p₁ + s₁ • ν (Θ_pt x₀ p₁)) -
          s₁ • gradient (φ_pt x₀) (Θ_pt x₀ p₁ + s₁ • ν (Θ_pt x₀ p₁)) := by
        rw [hg1]; abel
      have h2 : Θ_pt x₀ p₂ = (Θ_pt x₀ p₂ + s₁ • ν (Θ_pt x₀ p₂)) -
          s₁ • gradient (φ_pt x₀) (Θ_pt x₀ p₂ + s₁ • ν (Θ_pt x₀ p₂)) := by
        rw [hg2]; abel
      rw [h1, heq, ← h2]
    exact ⟨hΘinj_pt x₀ hp₁ hp₂ hΘ_eq, rfl⟩
  have h_glob_inj : ∀ x ∈ S, ∀ y ∈ S, ∀ s t : ℝ, |s| < ε → |t| < ε →
      x + s • ν x = y + t • ν y → x = y ∧ s = t := by
    intro x hx y hy s t hs ht heq
    have hnx : ‖ν x‖ = 1 := norm_implicitNormal_eq_one (hgrad x hx.1)
    have hny : ‖ν y‖ = 1 := norm_implicitNormal_eq_one (hgrad y hy.1)
    have hdist_xy : dist x y < δ := by
      have hdiff : x - y = t • ν y - s • ν x := by
        have h0 := congrArg (· - y - s • ν x) heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h0
      calc dist x y = ‖x - y‖ := dist_eq_norm x y
        _ = ‖t • ν y - s • ν x‖ := by rw [hdiff]
        _ ≤ ‖t • ν y‖ + ‖s • ν x‖ := norm_sub_le _ _
        _ = |t| + |s| := by simp [norm_smul, Real.norm_eq_abs, hnx, hny]
        _ < ε + ε := add_lt_add ht hs
        _ ≤ δ / 3 + δ / 3 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ < δ := by linarith
    obtain ⟨⟨x₀, hx₀_t⟩, hx₀_leb⟩ := hδ_leb x hx
    have hxW : x ∈ W_pt x₀ := hx₀_leb (Metric.mem_ball_self hδ_pos)
    have hyW : y ∈ W_pt x₀ := hx₀_leb (by rwa [Metric.mem_ball, dist_comm])
    have hx_im : x ∈ Θ_pt x₀ '' ω_pt x₀ := hSW_eq x₀ ▸ ⟨hx, hxW⟩
    have hy_im : y ∈ Θ_pt x₀ '' ω_pt x₀ := hSW_eq x₀ ▸ ⟨hy, hyW⟩
    obtain ⟨p₁, hp₁, rfl⟩ := hx_im
    obtain ⟨p₂, hp₂, rfl⟩ := hy_im
    have hs₀ : |s| < ε_pt x₀ := lt_of_lt_of_le hs (hε_le_pt x₀ hx₀_t)
    have ht₀ : |t| < ε_pt x₀ := lt_of_lt_of_le ht (hε_le_pt x₀ hx₀_t)
    obtain ⟨hp_eq, hst⟩ := h_loc_inj x₀ p₁ p₂ s t hp₁ hp₂ hs₀ ht₀ heq
    exact ⟨congrArg (Θ_pt x₀) hp_eq, hst⟩
  let V_tube (x₀ : ↥S) : Set (EuclideanSpace ℝ (Fin n)) :=
    V_pt x₀ ∩ {z | |φ_pt x₀ z| < ε}
  have hV_tube_open (x₀ : ↥S) : IsOpen (V_tube x₀) := by
    have hcont : ContinuousOn (φ_pt x₀) (V_pt x₀) := (hφcd_pt x₀).continuousOn
    have h1 : IsOpen (V_pt x₀ ∩ (fun x ↦ |φ_pt x₀ x|) ⁻¹' Iio ε) :=
      hcont.abs.isOpen_inter_preimage (hV_pt x₀) (isOpen_Iio (a := ε))
    exact h1
  have hV_tube_eq (x₀ : ↥S) (hx₀_t : x₀ ∈ t_fin) :
      V_tube x₀ = {z | ∃ p ∈ ω_pt x₀, ∃ t : ℝ, |t| < ε ∧
        z = Θ_pt x₀ p + t • ν (Θ_pt x₀ p)} := by
    ext z
    constructor
    · rintro ⟨hzV, hzφ⟩
      rw [hVeq_pt x₀] at hzV
      obtain ⟨p, hp, t, ht, rfl⟩ := hzV
      have ht_eq : φ_pt x₀ (Θ_pt x₀ p + t • implicitNormal Ψ (Θ_pt x₀ p)) = t :=
        (hφprop_pt x₀ p hp t ht).1
      have hlt : |t| < ε := by
        have hzφ' : |φ_pt x₀ (Θ_pt x₀ p + t • implicitNormal Ψ (Θ_pt x₀ p))| < ε := hzφ
        rwa [ht_eq] at hzφ'
      exact ⟨p, hp, t, hlt, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      have ht₀ : t ∈ Ioo (-(ε_pt x₀)) (ε_pt x₀) :=
        abs_lt.mp (lt_of_lt_of_le ht (hε_le_pt x₀ hx₀_t))
      refine ⟨?_, ?_⟩
      · rw [hVeq_pt x₀]; exact ⟨p, hp, t, ht₀, rfl⟩
      · change |φ_pt x₀ (Θ_pt x₀ p + t • implicitNormal Ψ (Θ_pt x₀ p))| < ε
        rw [(hφprop_pt x₀ p hp t ht₀).1]; exact ht
  have htube_eq_union : normalTube S ν ε = ⋃ x₀ ∈ t_fin, V_tube x₀ := by
    ext z
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      have hx_cov := hS_cov hx
      obtain ⟨x₀, hx₀_t, hxW⟩ := mem_iUnion₂.mp hx_cov
      have hx_im : x ∈ Θ_pt x₀ '' ω_pt x₀ := hSW_eq x₀ ▸ ⟨hx, hxW⟩
      obtain ⟨p, hp, rfl⟩ := hx_im
      refine mem_iUnion₂.mpr ⟨x₀, hx₀_t, ?_⟩
      rw [hV_tube_eq x₀ hx₀_t]
      exact ⟨p, hp, t, ht, rfl⟩
    · intro hz
      obtain ⟨x₀, hx₀_t, hzV⟩ := mem_iUnion₂.mp hz
      rw [hV_tube_eq x₀ hx₀_t] at hzV
      obtain ⟨p, hp, t, ht, rfl⟩ := hzV
      exact ⟨Θ_pt x₀ p, hsub_pt x₀ ⟨p, hp, rfl⟩, t, ht, rfl⟩
  have htube_open : IsOpen (normalTube S ν ε) := by
    rw [htube_eq_union]
    exact isOpen_biUnion fun x₀ _ ↦ hV_tube_open x₀
  classical
  let Φ_S : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    if hz : z ∈ normalTube S ν ε then hz.choose_spec.2.choose else 0
  have hΦ_S_eq_on_tube : ∀ x ∈ S, ∀ t : ℝ, |t| < ε → Φ_S (x + t • ν x) = t := by
    intro x hx t ht
    have hz : x + t • ν x ∈ normalTube S ν ε := ⟨x, hx, t, ht, rfl⟩
    dsimp only [Φ_S]
    rw [dite_eq_iff.mpr (Or.inl ⟨hz, rfl⟩)]
    obtain ⟨hx', h⟩ := hz.choose_spec
    obtain ⟨ht', heq⟩ := h.choose_spec
    exact (h_glob_inj _ hx' x hx _ t ht' ht heq.symm).2
  have hΦ_S_eq_local (x₀ : ↥S) (hx₀_t : x₀ ∈ t_fin) :
      Set.EqOn Φ_S (φ_pt x₀) (V_tube x₀) := by
    intro z hz
    rw [hV_tube_eq x₀ hx₀_t] at hz
    obtain ⟨p, hp, t, ht, rfl⟩ := hz
    have ht₀ : t ∈ Ioo (-(ε_pt x₀)) (ε_pt x₀) :=
      abs_lt.mp (lt_of_lt_of_le ht (hε_le_pt x₀ hx₀_t))
    rw [hΦ_S_eq_on_tube (Θ_pt x₀ p) (hsub_pt x₀ ⟨p, hp, rfl⟩) t ht,
      (hφprop_pt x₀ p hp t ht₀).1]
  have hΦ_S_cd : ContDiffOn ℝ k Φ_S (normalTube S ν ε) := by
    rw [htube_open.contDiffOn_iff]
    intro z hz
    rw [htube_eq_union] at hz
    obtain ⟨x₀, hx₀_t, hzV⟩ := mem_iUnion₂.mp hz
    have hcd_loc : ContDiffAt ℝ k (φ_pt x₀) z :=
      (hφcd_pt x₀ z hzV.1).contDiffAt ((hV_pt x₀).mem_nhds hzV.1)
    have hev : Φ_S =ᶠ[𝓝 z] φ_pt x₀ :=
      Filter.eventuallyEq_of_mem ((hV_tube_open x₀).mem_nhds hzV) (hΦ_S_eq_local x₀ hx₀_t)
    exact hcd_loc.congr_of_eventuallyEq hev
  have hΦ_S_grad : ∀ x ∈ S, ∀ t : ℝ, |t| < ε →
      gradient Φ_S (x + t • ν x) = ν x := by
    intro x hx t ht
    have hx_cov := hS_cov hx
    obtain ⟨x₀, hx₀_t, hxW⟩ := mem_iUnion₂.mp hx_cov
    have hx_im : x ∈ Θ_pt x₀ '' ω_pt x₀ := hSW_eq x₀ ▸ ⟨hx, hxW⟩
    obtain ⟨p, hp, rfl⟩ := hx_im
    have hzV : Θ_pt x₀ p + t • ν (Θ_pt x₀ p) ∈ V_tube x₀ := by
      rw [hV_tube_eq x₀ hx₀_t]; exact ⟨p, hp, t, ht, rfl⟩
    have hev : Φ_S =ᶠ[𝓝 (Θ_pt x₀ p + t • ν (Θ_pt x₀ p))] φ_pt x₀ :=
      Filter.eventuallyEq_of_mem ((hV_tube_open x₀).mem_nhds hzV) (hΦ_S_eq_local x₀ hx₀_t)
    have hfd_eq : fderiv ℝ Φ_S (Θ_pt x₀ p + t • ν (Θ_pt x₀ p)) =
        fderiv ℝ (φ_pt x₀) (Θ_pt x₀ p + t • ν (Θ_pt x₀ p)) := hev.fderiv_eq
    have hgrad_eq : gradient Φ_S (Θ_pt x₀ p + t • ν (Θ_pt x₀ p)) =
        gradient (φ_pt x₀) (Θ_pt x₀ p + t • ν (Θ_pt x₀ p)) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, toDual_gradient, hfd_eq]
    have ht₀ : t ∈ Ioo (-(ε_pt x₀)) (ε_pt x₀) :=
      abs_lt.mp (lt_of_lt_of_le ht (hε_le_pt x₀ hx₀_t))
    rw [hgrad_eq, (hφprop_pt x₀ p hp t ht₀).2]
  have hΦ_S_bvp : IsEikonalBVP S (normalTube S ν ε) ν Φ_S := by
    refine ⟨htube_open, subset_normalTube S ν hε_pos, hΦ_S_cd.of_le hk, ?_, ?_, ?_⟩
    · rintro z ⟨x, hx, t, ht, rfl⟩
      rw [hΦ_S_grad x hx t ht]
      exact norm_implicitNormal_eq_one (hgrad x hx.1)
    · intro x hx
      simpa using hΦ_S_eq_on_tube x hx 0 (by simpa using hε_pos)
    · intro x hx
      simpa using hΦ_S_grad x hx 0 (by simpa using hε_pos)
  refine ⟨ε, hε_pos, htube_open, subset_normalTube S ν hε_pos, h_glob_inj,
    Φ_S, hΦ_S_cd, hΦ_S_bvp, fun x hx t ht ↦ ⟨hΦ_S_eq_on_tube x hx t ht, hΦ_S_grad x hx t ht⟩,
    fun Φ' hΦ' ↦ eikonalBVP_eqOn_normalTube hε_pos Subset.rfl hΦ' hΦ_S_bvp⟩

/-- **Theorem 1 (Global existence and uniqueness of proper extension, eqs. (16), (19))**: for any
compact $C^k$ ($k \ge 2$, $n \ge 1$) implicit hypersurface $S = \{t \in \Omega \mid \Psi(t) = 0\}$,
there exists $\varepsilon > 0$ such that $\mathcal{N}(x + t\nu(x)) = \nu(x)$ defines a unique
$C^{k-1}$ proper extension of $\nu$ on the open tubular neighborhood
`normalTube S (implicitNormal Ψ) ε`. -/
theorem exists_unique_properExtension_of_isCompact_isImplicitHypersurface {n : ℕ} (hn : 1 ≤ n)
    {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    (hcomp : IsCompact {t ∈ Ω | Ψ t = 0}) :
    let S := {t ∈ Ω | Ψ t = 0}
    let ν := implicitNormal Ψ
    ∃ ε > 0,
      IsOpen (normalTube S ν ε) ∧
      ∃ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ (k - 1) N (normalTube S ν ε) ∧
        IsProperExtensionOn S (normalTube S ν ε) ν N ∧
        (∀ x ∈ S, ∀ t : ℝ, |t| < ε → N (x + t • ν x) = ν x) ∧
        (∀ N' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsProperExtensionOn S (normalTube S ν ε) ν N' → Set.EqOn N' N (normalTube S ν ε)) := by
  intro S ν
  obtain ⟨ε, hε, htube_open, _, _, Φ_S, hΦ_cd, hΦ_bvp, hΦ_val, _⟩ :=
    exists_eikonalBVP_of_isCompact_isImplicitHypersurface hn hk hΩ hΨ hgrad hcomp
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient Φ_S
  have hN_cd : ContDiffOn ℝ (k - 1) N (normalTube S ν ε) := by
    let L := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp_grad : gradient Φ_S = L ∘ fderiv ℝ Φ_S := by ext y i; rfl
    intro z hz
    have hΦz : ContDiffAt ℝ k Φ_S z := (hΦ_cd z hz).contDiffAt (htube_open.mem_nhds hz)
    have hsub : (k - 1) + 1 ≤ k := by
      induction k using WithTop.recTopCoe with
      | top => change ⊤ - ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ⊤; exact le_top
      | coe a =>
        induction a using ENat.recTopCoe with
        | top =>
          change ((⊤ : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) +
            ((1 : ℕ∞) : WithTop ℕ∞) ≤ _
          rw [← WithTop.coe_sub, ← WithTop.coe_add]; simp
        | coe m =>
          have hm : 2 ≤ m := by
            have hk' : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((m : ℕ∞) : WithTop ℕ∞) := hk
            rw [WithTop.coe_le_coe] at hk'
            exact_mod_cast hk'
          change ((m : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) +
            ((1 : ℕ∞) : WithTop ℕ∞) ≤ _
          rw [← WithTop.coe_sub, ← WithTop.coe_add, WithTop.coe_le_coe]
          norm_cast; omega
    change ContDiffWithinAt ℝ (k - 1) (gradient Φ_S) (normalTube S ν ε) z
    rw [hcomp_grad]
    exact (L.contDiff.contDiffAt.comp z (hΦz.fderiv_right hsub)).contDiffWithinAt
  refine ⟨ε, hε, htube_open, N, hN_cd, gradient_isProperExtensionOn_of_isEikonalBVP hΦ_bvp,
    fun x hx t ht ↦ (hΦ_val x hx t ht).2, ?_⟩
  rintro N' hN' z ⟨x, hx, t, ht, rfl⟩
  rw [properExtension_eq_on_normalTube hε Subset.rfl hN' hx ht]
  exact (hΦ_val x hx t ht).2.symm

/-- **Repaired local existence (Theorem 1 without compactness)**: for any $C^k$ ($k \ge 2$,
$n \ge 1$) implicit hypersurface $S = \{t \in \Omega \mid \Psi(t) = 0\}$ and any point $x_0 \in S$,
there is an open neighborhood $U$ of $x_0$, an open neighborhood $V_0$ of $S \cap U$, a $C^k$
eikonal solution $\Phi_0$ on $V_0$, and a unique $C^{k-1}$ proper extension $\mathcal{N}_0 =
\nabla\Phi_0$ of $\nu|_{S \cap U}$ on $V_0$. -/
theorem exists_local_eikonalBVP_of_isImplicitHypersurface {n : ℕ} (hn : 1 ≤ n) {k : WithTop ℕ∞}
    (hk : (2 : WithTop ℕ∞) ≤ k) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ {t ∈ Ω | Ψ t = 0}) :
    let S := {t ∈ Ω | Ψ t = 0}
    let ν := implicitNormal Ψ
    ∃ (U V₀ : Set (EuclideanSpace ℝ (Fin n))) (ε₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₀ ∧ IsOpen V₀ ∧
      V₀ = normalTube (S ∩ U) ν ε₀ ∧
      ContDiffOn ℝ k φ₀ V₀ ∧
      IsEikonalBVP (S ∩ U) V₀ ν φ₀ ∧
      IsProperExtensionOn (S ∩ U) V₀ ν (gradient φ₀) ∧
      (∀ x ∈ S ∩ U, ∀ t : ℝ, |t| < ε₀ →
        φ₀ (x + t • ν x) = t ∧ gradient φ₀ (x + t • ν x) = ν x) := by
  intro S ν
  obtain ⟨ω₀, Θ₀, ε₀, V₀, φ₀, _, _, hsub₀, hx₀_im, hopen₀, _, hε₀_pos, hV₀_open, hV₀_eq,
    hφ₀_cd, hφ₀_prop⟩ := local_tubular_chart_of_implicit hn hk hΩ hΨ hgrad hx₀
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen₀
  have hSU_eq : S ∩ U = Θ₀ '' ω₀ := by
    ext y
    constructor
    · rintro ⟨hyS, hyU⟩
      have h1 : (⟨y, hyS⟩ : ↥S) ∈ (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' U := hyU
      rwa [hU_pre] at h1
    · intro hy
      refine ⟨hsub₀ hy, ?_⟩
      have h1 : (⟨y, hsub₀ hy⟩ : ↥S) ∈
          (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω₀) := hy
      rw [← hU_pre] at h1
      exact h1
  have hx₀_U : x₀ ∈ U := by
    have : x₀ ∈ S ∩ U := hSU_eq.symm ▸ hx₀_im
    exact this.2
  have hV₀_tube : V₀ = normalTube (S ∩ U) ν ε₀ := by
    rw [hV₀_eq, hSU_eq]
    ext z
    simp only [mem_ofPred_eq, mem_Ioo, mem_normalTube_iff, mem_image]
    constructor
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact ⟨Θ₀ p, ⟨p, hp, rfl⟩, t, abs_lt.mpr ht, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, rfl⟩
      exact ⟨p, hp, t, abs_lt.mp ht, rfl⟩
  have hφ₀_val : ∀ x ∈ S ∩ U, ∀ t : ℝ, |t| < ε₀ →
      φ₀ (x + t • ν x) = t ∧ gradient φ₀ (x + t • ν x) = ν x := by
    intro x hx t ht
    rw [hSU_eq] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hφ₀_prop p hp t (abs_lt.mp ht)
  have hφ₀_bvp : IsEikonalBVP (S ∩ U) V₀ ν φ₀ := by
    refine ⟨hV₀_open, hV₀_tube ▸ subset_normalTube (S ∩ U) ν hε₀_pos, hφ₀_cd.of_le hk, ?_, ?_, ?_⟩
    · intro z hz
      rw [hV₀_tube] at hz
      obtain ⟨x, hx, t, ht, rfl⟩ := hz
      rw [(hφ₀_val x hx t ht).2]
      exact norm_implicitNormal_eq_one (hgrad x hx.1.1)
    · intro x hx
      simpa using (hφ₀_val x hx 0 (by simpa using hε₀_pos)).1
    · intro x hx
      simpa using (hφ₀_val x hx 0 (by simpa using hε₀_pos)).2
  exact ⟨U, V₀, ε₀, φ₀, hU_open, hx₀_U, hε₀_pos, hV₀_open, hV₀_tube, hφ₀_cd, hφ₀_bvp,
    gradient_isProperExtensionOn_of_isEikonalBVP hφ₀_bvp, hφ₀_val⟩

/-- Joint-satisfiability witness: on the unit circle $S^1 \subset \mathbb{R}^2$, the hypotheses
of `exists_eikonalBVP_of_isCompact_isImplicitHypersurface` and
`exists_unique_properExtension_of_isCompact_isImplicitHypersurface` hold jointly, yielding a
$C^\omega$ eikonal solution and $C^\omega$ proper extension on an open normal tube around $S^1$. -/
theorem exists_unitCircle_eikonalBVP_and_properExtension :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε : ℝ) (Φ_S : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      let ν := implicitNormal Ψ
      S = {t ∈ Ω | Ψ t = 0} ∧
      0 < ε ∧
      IsOpen (normalTube S ν ε) ∧
      ContDiffOn ℝ ⊤ Φ_S (normalTube S ν ε) ∧
      IsEikonalBVP S (normalTube S ν ε) ν Φ_S ∧
      ContDiffOn ℝ ⊤ N (normalTube S ν ε) ∧
      IsProperExtensionOn S (normalTube S ν ε) ν N := by
  obtain ⟨Ω, Ψ, hΩ, _, _, _, hΨ, hgrad, hS⟩ := sphere_isImplicitHypersurface (n := 2) le_rfl
  have hcomp : IsCompact {t ∈ Ω | Ψ t = 0} := by
    rw [← hS]
    exact isCompact_sphere 0 1
  obtain ⟨ε, hε, htube_open, _, _, Φ_S, hΦ_cd, hΦ_bvp, hΦ_val, _⟩ :=
    exists_eikonalBVP_of_isCompact_isImplicitHypersurface (n := 2) (by omega)
      (k := (⊤ : WithTop ℕ∞)) le_top hΩ hΨ hgrad hcomp
  let N := gradient Φ_S
  have hN_cd : ContDiffOn ℝ ⊤ N (normalTube {t ∈ Ω | Ψ t = 0} (implicitNormal Ψ) ε) := by
    let L := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp_grad : gradient Φ_S = L ∘ fderiv ℝ Φ_S := by ext y i; rfl
    intro z hz
    have hΦz : ContDiffAt ℝ ⊤ Φ_S z := (hΦ_cd z hz).contDiffAt (htube_open.mem_nhds hz)
    change ContDiffWithinAt ℝ ⊤ (gradient Φ_S) _ z
    rw [hcomp_grad]
    exact (L.contDiff.contDiffAt.comp z (hΦz.fderiv_right le_top)).contDiffWithinAt
  have hN_prop : IsProperExtensionOn {t ∈ Ω | Ψ t = 0}
      (normalTube {t ∈ Ω | Ψ t = 0} (implicitNormal Ψ) ε) (implicitNormal Ψ) N :=
    gradient_isProperExtensionOn_of_isEikonalBVP hΦ_bvp
  refine ⟨Ω, Ψ, ε, Φ_S, N, hS, hε, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← hS] using htube_open
  · simpa only [← hS] using hΦ_cd
  · simpa only [← hS] using hΦ_bvp
  · simpa only [← hS] using hN_cd
  · simpa only [← hS] using hN_prop

end Existence

end Papers.arxiv_1802_05560

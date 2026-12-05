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

public import PaperLib.Dynamics.Hyperbolic.BlenderBox
public import PaperLib.Dynamics.Hyperbolic.BlenderHorseshoe
public import PaperLib.Dynamics.Hyperbolic.HenonBlender
public import Papers.arxiv_1806_06409.Convergence
public import Papers.arxiv_1806_06409.Existence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

/-!
# Blender-Horseshoes and Corollary 1 (`r.hayblenders`, `c.c1`)

Formalization of Remark 2.2 and Corollary 1 of Díaz–Pérez, *Hénon-like families and
blender-horseshoes at non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`),
together with joint non-vacuity on the 3-sphere `S³` combining Lemma 9.1 (`Existence.lean`) with
Corollary 1.

## Main declarations

* `HasBlenderHorseshoeIn`: genuine embedded strict cu-blender-horseshoe for an iterate `g^[N]`
  inside a prescribed open neighborhood `U ⊆ M`, conjugate to the two-sided Bernoulli 2-shift with
  two fixed points and the `uu`-curve superposition blending property.
* `RenormScheme.exists_open_blender_nhds`: for every renormalisation scheme whose limit
  coefficients satisfy `SatisfiesBlenderRestrictions (1 / 100000) ξ μ`, eventually every `k` admits
  a `DiffeomorphWeakWhitney`-open set `𝒰_k` around `f_{ῡ_k}` inside any `C^r`-neighborhood of `f`
  such that every `g ∈ 𝒰_k` satisfies `HasBlenderHorseshoeIn g U`.
* `remark_hayblenders`: Remark 2.2 (`r.hayblenders`), `C^r`-approximation by diffeomorphisms with
  blender-horseshoes arbitrarily close to `Ỹ`.
* `corollary_one`, `corollary_one_irrational`: Corollary 1 (`c.c1`), existence of `C^r`-open sets
  `𝒰_k` arbitrarily `C^r`-close to `f` whose members all exhibit strict cu-blender-horseshoes
  arbitrarily close to `Ỹ`.
* `exists_nonTransverseCycle_with_blender_horseshoes`: joint non-vacuity on `S³`, combining
  `exists_nonTransverseCycle_blender` with `corollary_one_irrational`.

## Source correspondence

* Remark 2.2, Corollary 1, and the Section 2.2 / Section 9 bridge (Lemma 9.1) of Díaz–Pérez
  (`arXiv:1806.06409v1`).
-/

public section

open Set Function Filter Metric
open scoped ContDiff Manifold Topology TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E8" => EuclideanSpace ℝ (Fin 8)

/-! ### Part 1: Embedded Strict cu-Blender-Horseshoes on a 3-Manifold -/

section BlenderPredicate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {r : ℕ}

/-- A `C^r`-diffeomorphism `g` on `M` has a strict `cu`-blender-horseshoe inside `U ⊆ M` if some
positive iterate `g^[N]` is smoothly conjugate via an injective `C^r` local-diffeomorphism
coordinate embedding `Φ : ℝ³ → M` (mapping `henonCuBlenderBox.box` into `U`) to a strict
`cu`-blender map `G` on `henonCuBlenderBox` whose maximal invariant set is topologically conjugate
to the two-sided 2-shift, has two distinct fixed points in the two slabs, and satisfies the
`uu`-curve superposition blending property. -/
def HasBlenderHorseshoeIn (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) (U : Set M) : Prop :=
  ∃ (N : ℕ) (Φ : E3 → M) (G : E3 → E3),
    0 < N ∧
    ContMDiff modelE3 modelE3 (r : ℕ∞) Φ ∧
    IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) Φ ∧
    Injective Φ ∧
    Φ '' Dynamics.henonCuBlenderBox.box ⊆ U ∧
    (∃ V : Set E3, IsOpen V ∧ Dynamics.henonCuBlenderBox.box ⊆ V ∧
      ∀ p ∈ V, g^[N] (Φ p) = Φ (G p)) ∧
    Dynamics.IsStrictCuBlenderMap Dynamics.henonCuBlenderBox G ∧
    (∃ h : Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G ≃ₜ (ℤ → Bool),
      (∀ x : Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G,
        (x : E3) ∈ Dynamics.henonCuBlenderBox.slab (h x 0)) ∧
      (∀ s : ℤ → Bool, G (h.symm s) = h.symm (fun n ↦ s (n + 1)))) ∧
    (∃ p₀ p₁ : E3,
      p₀ ∈ Dynamics.henonCuBlenderBox.slab false ∧
      p₁ ∈ Dynamics.henonCuBlenderBox.slab true ∧
      p₀ ≠ p₁ ∧
      p₀ ∈ Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G ∧
      p₁ ∈ Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G ∧
      G p₀ = p₀ ∧ G p₁ = p₁) ∧
    (∀ γ : ℝ → E3, Dynamics.InSuperposition Dynamics.henonCuBlenderBox γ →
      ∃ y ∈ Icc Dynamics.henonCuBlenderBox.yLo Dynamics.henonCuBlenderBox.yHi,
        γ y ∈ Dynamics.henonCuBlenderBox.localStableSet G)

lemma hasBlenderHorseshoeIn_iff (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) (U : Set M) :
    HasBlenderHorseshoeIn g U ↔
      ∃ (N : ℕ) (Φ : E3 → M) (G : E3 → E3),
        0 < N ∧
        ContMDiff modelE3 modelE3 (r : ℕ∞) Φ ∧
        IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) Φ ∧
        Injective Φ ∧
        Φ '' Dynamics.henonCuBlenderBox.box ⊆ U ∧
        (∃ V : Set E3, IsOpen V ∧ Dynamics.henonCuBlenderBox.box ⊆ V ∧
          ∀ p ∈ V, g^[N] (Φ p) = Φ (G p)) ∧
        Dynamics.IsStrictCuBlenderMap Dynamics.henonCuBlenderBox G ∧
        (∃ h : Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G ≃ₜ (ℤ → Bool),
          (∀ x : Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G,
            (x : E3) ∈ Dynamics.henonCuBlenderBox.slab (h x 0)) ∧
          (∀ s : ℤ → Bool, G (h.symm s) = h.symm (fun n ↦ s (n + 1)))) ∧
        (∃ p₀ p₁ : E3,
          p₀ ∈ Dynamics.henonCuBlenderBox.slab false ∧
          p₁ ∈ Dynamics.henonCuBlenderBox.slab true ∧
          p₀ ≠ p₁ ∧
          p₀ ∈ Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G ∧
          p₁ ∈ Dynamics.maximalInvariantSet Dynamics.henonCuBlenderBox G ∧
          G p₀ = p₀ ∧ G p₁ = p₁) ∧
        (∀ γ : ℝ → E3, Dynamics.InSuperposition Dynamics.henonCuBlenderBox γ →
          ∃ y ∈ Icc Dynamics.henonCuBlenderBox.yLo Dynamics.henonCuBlenderBox.yHi,
            γ y ∈ Dynamics.henonCuBlenderBox.localStableSet G) :=
  Iff.rfl

end BlenderPredicate

/-! ### Part 2: Linear Conjugacy to `PaperLib.Dynamics.centerUnstableHenon` -/

private lemma centerUnstableHenon_eq_henonG (ξ μ κ₁ κ₂ : ℝ) :
    Dynamics.centerUnstableHenon ξ μ κ₁ κ₂ = henonG ξ μ κ₁ κ₂ := by
  funext p
  apply vec3_ext <;> simp

private lemma thetaSpatial_conj_endomorphismE {ξ μ : ℝ} {ec : EndomorphismCoeffs}
    (hc : ec.s1 * ec.s2 * ec.s5 ≠ 0) :
    (fun p ↦ (thetaSpatial ec hc).symm (endomorphismE ξ (ec.s2⁻¹ * μ) ec (thetaSpatial ec hc p))) =
      Dynamics.centerUnstableHenon ξ μ
        (ec.s1 ^ 2 * ec.s3 * ec.s2⁻¹) (ec.s1 * ec.s4 * ec.s2⁻¹) := by
  funext p
  rw [centerUnstableHenon_eq_henonG, ← thetaSpatial_semiconj ξ μ ec hc p,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma contDiff_henonG (ξ μ κ₁ κ₂ : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (Dynamics.centerUnstableHenon ξ μ κ₁ κ₂) := by
  rw [centerUnstableHenon_eq_henonG]
  have heq : henonG ξ μ κ₁ κ₂ = fun p ↦ (p 1) • vec3 1 0 0 +
      (μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) • vec3 0 1 0 +
      (ξ * p 2 + p 1) • vec3 0 0 1 :=
    funext fun p ↦ by apply vec3_ext <;> simp
  rw [heq]
  have c1 : ContDiff ℝ (1 : ℕ∞) (fun p : E3 ↦ p 1) := contDiff_coord 1
  have c2 : ContDiff ℝ (1 : ℕ∞) (fun p : E3 ↦ p 2) := contDiff_coord 2
  have h1 : ContDiff ℝ (1 : ℕ∞) (fun p : E3 ↦ μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) := by
    fun_prop
  have h2 : ContDiff ℝ (1 : ℕ∞) (fun p : E3 ↦ ξ * p 2 + p 1) := by fun_prop
  exact ((c1.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma fderiv_conj_cle {φ : E3 → E3} {p : E3} (L : E3 ≃L[ℝ] E3)
    (hφ : DifferentiableAt ℝ φ (L p)) :
    fderiv ℝ (fun x ↦ L.symm (φ (L x))) p =
      (L.symm : E3 →L[ℝ] E3).comp ((fderiv ℝ φ (L p)).comp (L : E3 →L[ℝ] E3)) :=
  ((L.symm.hasFDerivAt.comp (L p) hφ.hasFDerivAt).comp p L.hasFDerivAt).fderiv

/-! ### Part 3: Openness of `C¹`-Balls in `DiffeomorphWeakWhitney` -/

section OpenC1Ball

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M]

private lemma isOpen_satBox : IsOpen {q : E3 | ∀ i : Fin 3, q i ∈ Ioo (-4 : ℝ) 4} := by
  have heq : {q : E3 | ∀ i : Fin 3, q i ∈ Ioo (-4 : ℝ) 4} =
      ⋂ i : Fin 3, (fun q : E3 ↦ q i) ⁻¹' Ioo (-4 : ℝ) 4 := by
    ext q; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma contDiff_psiE3Inv [T2Space M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
    {c : NonTransverseCycle f} {s : UnfoldingSetup c} {ξ : ℝ}
    (R : RenormScheme c s ξ) (k : ℕ) : ContDiff ℝ ∞ (R.psiE3Inv k) := by
  rw [R.psiE3Inv_def]
  have c0 : ContDiff ℝ ∞ (fun q : E3 ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have c1 : ContDiff ℝ ∞ (fun q : E3 ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have c2 : ContDiff ℝ ∞ (fun q : E3 ↦ q 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hfn : (fun q : E3 ↦ vec3 ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 0 - 1))
      ((R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * (q 1 - c.σQ⁻¹ ^ R.n k))
      ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 2 - 1))) =
      fun q ↦ ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 0 - 1)) • vec3 1 0 0 +
        ((R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * (q 1 - c.σQ⁻¹ ^ R.n k)) • vec3 0 1 0 +
        ((R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 2 - 1)) • vec3 0 0 1 := by
    funext q; apply vec3_ext <;> simp
  rw [hfn]
  have h0 : ContDiff ℝ ∞ (fun q : E3 ↦ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 0 - 1)) :=
    contDiff_const.mul (c0.sub contDiff_const)
  have h1 : ContDiff ℝ ∞
      (fun q : E3 ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * (q 1 - c.σQ⁻¹ ^ R.n k)) :=
    contDiff_const.mul (c1.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun q : E3 ↦ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * (q 2 - 1)) :=
    contDiff_const.mul (c2.sub contDiff_const)
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

/-- For a fixed diffeomorphism `g₀`, positive iterate `N`, `C^r` coordinate embedding `Φ`, and
`C¹` target map `H` on a compact set `K ⊆ ℝ³`: if `g₀^[N] ∘ Φ` maps `K` into an open subset
`O_both ⊆ (extChartAt modelE3 y).source` and the coordinate readout `T ∘ extChartAt y ∘ g₀^[N] ∘ Φ`
lies strictly within `δ` of `H` in `C¹(K)`, then there exists a `DiffeomorphWeakWhitney`-open
neighborhood `𝒰` of `g₀` such that every `g ∈ 𝒰` maps `K` into `O_both` and has its coordinate
readout `C¹`-within `δ` of `H` on `K`. -/
private theorem exists_open_diffeo_c1_ball (hr : 1 ≤ r)
    (N : ℕ) (Φ : E3 → M) (hΦ : ContMDiff modelE3 modelE3 (r : ℕ∞) Φ)
    (y : M) (O_both : Set M) (hO_open : IsOpen O_both)
    (hO_sub : O_both ⊆ (extChartAt modelE3 y).source)
    (T : E3 → E3)
    (hT : ContDiffOn ℝ (1 : ℕ∞) T
      ((extChartAt modelE3 y).target ∩ (extChartAt modelE3 y).symm ⁻¹' O_both))
    (H : E3 → E3) (hH : ContDiff ℝ (1 : ℕ∞) H)
    {K : Set E3} (hK : IsCompact K)
    (g₀ : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M)
    (hg₀_mem : ∀ p ∈ K, g₀^[N] (Φ p) ∈ O_both)
    {δ : ℝ}
    (hg₀_c0 : ∀ p ∈ K, ‖T (extChartAt modelE3 y (g₀^[N] (Φ p))) - H p‖ < δ)
    (hg₀_c1 : ∀ p ∈ K,
      ‖fderiv ℝ (fun q ↦ T (extChartAt modelE3 y (g₀^[N] (Φ q)))) p - fderiv ℝ H p‖ < δ) :
    ∃ 𝒰 : Set (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M),
      IsOpen 𝒰 ∧ g₀ ∈ 𝒰 ∧
      ∀ g ∈ 𝒰,
        (∀ p ∈ K, g^[N] (Φ p) ∈ O_both) ∧
        ContDiffOn ℝ 1 (fun q ↦ T (extChartAt modelE3 y (g^[N] (Φ q))))
          ((fun q ↦ g^[N] (Φ q)) ⁻¹' O_both) ∧
        (∀ p ∈ K, ‖T (extChartAt modelE3 y (g^[N] (Φ p))) - H p‖ < δ) ∧
        (∀ p ∈ K,
          ‖fderiv ℝ (fun q ↦ T (extChartAt modelE3 y (g^[N] (Φ q)))) p - fderiv ℝ H p‖ < δ) := by
  let e := extChartAt modelE3 y
  let O_ext : Set E3 := e.target ∩ e.symm ⁻¹' O_both
  have hO_ext_open : IsOpen O_ext := by
    have hcont : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm y
    exact hcont.isOpen_inter_preimage (isOpen_extChartAt_target y) hO_open
  let Φ_md : C^(r : ℕ∞)⟮modelE3, E3; modelE3, M⟯ := ⟨Φ, hΦ⟩
  let iterN : (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) → C^(r : ℕ∞)⟮modelE3, E3; modelE3, M⟯ :=
    fun g ↦ (g ^ N).toContMDiffMap.comp Φ_md
  have hiterN_apply (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) (q : E3) :
      iterN g q = g^[N] (Φ q) := by
    change (g ^ N) (Φ q) = g^[N] (Φ q)
    rw [Diffeomorph.coe_pow]
  have hiterN_cont : Continuous iterN := by
    have : ContinuousMul (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) := Diffeomorph.continuousMul
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((Diffeomorph.continuous_toContMDiffMap.comp (continuous_pow N)).prodMk continuous_const)
  have hu_cd (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) :
      ContDiffOn ℝ (1 : ℕ∞) (fun q ↦ e (g^[N] (Φ q))) ((fun q ↦ g^[N] (Φ q)) ⁻¹' O_both) := by
    have hm1 : ContMDiffOn modelE3 modelE3 (1 : ℕ∞) (fun q ↦ g^[N] (Φ q))
        ((fun q ↦ g^[N] (Φ q)) ⁻¹' O_both) := by
      have hmd : ContMDiff modelE3 modelE3 (r : ℕ∞) (fun q ↦ g^[N] (Φ q)) := by
        simpa only [← hiterN_apply g] using (iterN g).contMDiff
      exact (hmd.of_le (by exact_mod_cast hr)).contMDiffOn
    have hm2 : ContMDiffOn modelE3 modelE3 (1 : ℕ∞) e e.source := by
      dsimp only [e]
      rw [extChartAt_source]
      exact (contMDiffOn_extChartAt (I := modelE3) (n := (r : ℕ∞)) (x := y)).of_le
        (show (1 : WithTop ℕ∞) ≤ (r : ℕ∞) by exact_mod_cast hr)
    exact (hm2.comp hm1 (fun _ hq ↦ hO_sub hq)).contDiffOn
  have hG_cd (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) :
      ContDiffOn ℝ (1 : ℕ∞) (fun q ↦ T (e (g^[N] (Φ q))))
        ((fun q ↦ g^[N] (Φ q)) ⁻¹' O_both) := by
    refine hT.comp (hu_cd g) fun q hq ↦ ⟨e.map_source (hO_sub hq), ?_⟩
    change e.symm (e (g^[N] (Φ q))) ∈ O_both
    rwa [e.left_inv (hO_sub hq)]
  have hchain (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) {q : E3} (hq : g^[N] (Φ q) ∈ O_both) :
      fderiv ℝ (fun x ↦ T (e (g^[N] (Φ x)))) q =
        (fderiv ℝ T (e (g^[N] (Φ q)))).comp (fderiv ℝ (fun x ↦ e (g^[N] (Φ x))) q) := by
    have hV_open : IsOpen ((fun x ↦ g^[N] (Φ x)) ⁻¹' O_both) :=
      hO_open.preimage ((g.continuous.iterate N).comp hΦ.continuous)
    have hu_diff : DifferentiableAt ℝ (fun x ↦ e (g^[N] (Φ x))) q :=
      ((hu_cd g).contDiffAt (hV_open.mem_nhds hq)).differentiableAt one_ne_zero
    have hz_mem : e (g^[N] (Φ q)) ∈ O_ext :=
      ⟨e.map_source (hO_sub hq), by
        change e.symm (e (g^[N] (Φ q))) ∈ O_both; rwa [e.left_inv (hO_sub hq)]⟩
    have hT_diff : DifferentiableAt ℝ T (e (g^[N] (Φ q))) :=
      (hT.contDiffAt (hO_ext_open.mem_nhds hz_mem)).differentiableAt one_ne_zero
    exact (hT_diff.hasFDerivAt.comp q hu_diff.hasFDerivAt).fderiv
  -- Continuity of `T`, `fderiv ℝ T`, `H`, `fderiv ℝ H`, and the base jets `u₀`, `D u₀`.
  let u₀ : E3 → E3 := fun q ↦ e (g₀^[N] (Φ q))
  have hV₀_open : IsOpen ((fun q ↦ g₀^[N] (Φ q)) ⁻¹' O_both) :=
    hO_open.preimage ((g₀.continuous.iterate N).comp hΦ.continuous)
  have hT_cont : ContinuousOn T O_ext := hT.continuousOn
  have hdT_cont : ContinuousOn (fderiv ℝ T) O_ext := fun z hz ↦
    ((hT.contDiffAt (hO_ext_open.mem_nhds hz)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hH_cont : Continuous H := hH.continuous
  have hdH_cont : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  let curry0 := continuousMultilinearCurryFin0 ℝ E3 E3
  let curry1 := continuousMultilinearCurryFin1 ℝ E3 E3
  -- For each `p ∈ K`, pick a ball `ball p ρ_p` and open jet targets `V0_p`, `V1_p`.
  have hloc : ∀ p ∈ K, ∃ (ρ : ℝ) (V0 : Set E3) (V1 : Set (E3 [×1]→L[ℝ] E3)),
      0 < ρ ∧ IsOpen V0 ∧ V0 ⊆ O_ext ∧ IsOpen V1 ∧
      (∀ q ∈ closedBall p ρ, g₀^[N] (Φ q) ∈ O_both ∧ u₀ q ∈ V0 ∧ iteratedFDeriv ℝ 1 u₀ q ∈ V1) ∧
      (∀ q ∈ closedBall p ρ, ∀ z ∈ V0, ∀ L ∈ V1,
        ‖T z - H q‖ < δ ∧ ‖(fderiv ℝ T z).comp (curry1 L) - fderiv ℝ H q‖ < δ) := by
    intro p hp
    have hp_V0 : g₀^[N] (Φ p) ∈ O_both := hg₀_mem p hp
    have hz_mem : u₀ p ∈ O_ext :=
      ⟨e.map_source (hO_sub hp_V0), by
        change e.symm (e (g₀^[N] (Φ p))) ∈ O_both; rwa [e.left_inv (hO_sub hp_V0)]⟩
    have hT_at : ContinuousAt T (u₀ p) := hT_cont.continuousAt (hO_ext_open.mem_nhds hz_mem)
    have hdT_at : ContinuousAt (fderiv ℝ T) (u₀ p) :=
      hdT_cont.continuousAt (hO_ext_open.mem_nhds hz_mem)
    have hH_at : ContinuousAt H p := hH_cont.continuousAt
    have hdH_at : ContinuousAt (fderiv ℝ H) p := hdH_cont.continuousAt
    let z₀ : E3 := u₀ p
    let L₀ : E3 [×1]→L[ℝ] E3 := iteratedFDeriv ℝ 1 u₀ p
    have hc0_val : ‖T z₀ - H p‖ < δ := hg₀_c0 p hp
    have hc1_val : ‖(fderiv ℝ T z₀).comp (curry1 L₀) - fderiv ℝ H p‖ < δ := by
      have hcurr : curry1 L₀ = fderiv ℝ u₀ p := by
        ext v; simp [curry1, L₀, iteratedFDeriv_one_apply]
      rw [hcurr, ← hchain g₀ hp_V0]
      exact hg₀_c1 p hp
    -- Split the strict `< δ` margins directly using continuity of `T`, `fderiv T`, `H`, `fderiv H`.
    let ε0 : ℝ := (δ - ‖T z₀ - H p‖) / 2
    have hε0 : 0 < ε0 := half_pos (sub_pos.mpr hc0_val)
    let ε1 : ℝ := (δ - ‖(fderiv ℝ T z₀).comp (curry1 L₀) - fderiv ℝ H p‖) / 3
    have hε1 : 0 < ε1 := by dsimp [ε1]; linarith
    obtain ⟨δT0, hδT0, hT0_bd⟩ := Metric.continuousAt_iff.mp hT_at ε0 hε0
    obtain ⟨δH0, hδH0, hH0_bd⟩ := Metric.continuousAt_iff.mp hH_at ε0 hε0
    obtain ⟨δH1, hδH1, hH1_bd⟩ := Metric.continuousAt_iff.mp hdH_at ε1 hε1
    let M1 : ℝ := ‖fderiv ℝ T z₀‖ + ‖curry1 L₀‖ + 1
    have hM1 : 0 < M1 := by positivity
    let η1 : ℝ := min 1 (ε1 / (2 * M1))
    have hη1 : 0 < η1 := lt_min zero_lt_one (div_pos hε1 (by positivity))
    obtain ⟨δT1, hδT1, hT1_bd⟩ := Metric.continuousAt_iff.mp hdT_at η1 hη1
    let V0 : Set E3 := O_ext ∩ ball z₀ (min δT0 δT1)
    have hV0_open : IsOpen V0 := hO_ext_open.inter isOpen_ball
    have hV0_mem : z₀ ∈ V0 := ⟨hz_mem, mem_ball_self (lt_min hδT0 hδT1)⟩
    let V1 : Set (E3 [×1]→L[ℝ] E3) := curry1 ⁻¹' ball (curry1 L₀) η1
    have hV1_open : IsOpen V1 := isOpen_ball.preimage curry1.continuous
    have hV1_mem : L₀ ∈ V1 := mem_ball_self hη1
    have hu₀_cont : ContinuousAt u₀ p :=
      ((hu_cd g₀).contDiffAt (hV₀_open.mem_nhds hp_V0)).continuousAt
    have hdu₀_cont : ContinuousAt (iteratedFDeriv ℝ 1 u₀) p :=
      ((hu_cd g₀).contDiffAt (hV₀_open.mem_nhds hp_V0)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_rfl)
    have hA_nhds : ball p (min δH0 δH1) ∩ ((fun q ↦ g₀^[N] (Φ q)) ⁻¹' O_both) ∩
        (u₀ ⁻¹' V0) ∩ ((iteratedFDeriv ℝ 1 u₀) ⁻¹' V1) ∈ 𝓝 p :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
        (ball_mem_nhds p (lt_min hδH0 hδH1)) (hV₀_open.mem_nhds hp_V0))
        (hu₀_cont.preimage_mem_nhds (hV0_open.mem_nhds hV0_mem)))
        (hdu₀_cont.preimage_mem_nhds (hV1_open.mem_nhds hV1_mem))
    obtain ⟨ρ', hρ', hball⟩ := Metric.mem_nhds_iff.mp hA_nhds
    refine ⟨ρ' / 2, V0, V1, half_pos hρ', hV0_open, inter_subset_left, hV1_open, ?_, ?_⟩
    · intro q hq
      have hq' := hball (mem_ball.mpr ((mem_closedBall.mp hq).trans_lt (half_lt_self hρ')))
      exact ⟨hq'.1.1.2, hq'.1.2, hq'.2⟩
    · intro q hq z hz L hL
      have hq' := hball (mem_ball.mpr ((mem_closedBall.mp hq).trans_lt (half_lt_self hρ')))
      have hq_H : dist q p < min δH0 δH1 := mem_ball.mp hq'.1.1.1
      have hz_d : dist z z₀ < min δT0 δT1 := mem_ball.mp hz.2
      have hL_d : ‖curry1 L - curry1 L₀‖ < η1 := by
        simpa [dist_eq_norm] using mem_ball.mp hL
      have hT0 : ‖T z - T z₀‖ < ε0 := by
        simpa [dist_eq_norm] using hT0_bd (hz_d.trans_le (min_le_left _ _))
      have hH0 : ‖H q - H p‖ < ε0 := by
        simpa [dist_eq_norm] using hH0_bd (hq_H.trans_le (min_le_left _ _))
      have hT1 : ‖fderiv ℝ T z - fderiv ℝ T z₀‖ < η1 := by
        simpa [dist_eq_norm] using hT1_bd (hz_d.trans_le (min_le_right _ _))
      have hH1 : ‖fderiv ℝ H q - fderiv ℝ H p‖ < ε1 := by
        simpa [dist_eq_norm] using hH1_bd (hq_H.trans_le (min_le_right _ _))
      refine ⟨?_, ?_⟩
      · have hsplit : T z - H q = (T z - T z₀) + (T z₀ - H p) - (H q - H p) := by abel
        rw [hsplit]
        have htri := (norm_sub_le ((T z - T z₀) + (T z₀ - H p)) (H q - H p)).trans
          (add_le_add (norm_add_le (T z - T z₀) (T z₀ - H p)) le_rfl)
        dsimp [ε0] at hT0 hH0; linarith
      · let dT := fderiv ℝ T z - fderiv ℝ T z₀
        let dL := curry1 L - curry1 L₀
        have hsplit : (fderiv ℝ T z).comp (curry1 L) - fderiv ℝ H q =
            ((fderiv ℝ T z₀).comp (curry1 L₀) - fderiv ℝ H p) - (fderiv ℝ H q - fderiv ℝ H p) +
            (dT.comp (curry1 L₀) + (fderiv ℝ T z₀).comp dL + dT.comp dL) := by
          ext v; simp [dT, dL]; abel
        rw [hsplit]
        have htri1 := norm_add_le
          (((fderiv ℝ T z₀).comp (curry1 L₀) - fderiv ℝ H p) - (fderiv ℝ H q - fderiv ℝ H p))
          (dT.comp (curry1 L₀) + (fderiv ℝ T z₀).comp dL + dT.comp dL)
        have htri2 := norm_sub_le ((fderiv ℝ T z₀).comp (curry1 L₀) - fderiv ℝ H p)
          (fderiv ℝ H q - fderiv ℝ H p)
        have htri3 :=
          (norm_add_le (dT.comp (curry1 L₀) + (fderiv ℝ T z₀).comp dL) (dT.comp dL)).trans
            (add_le_add (norm_add_le _ _) le_rfl)
        have hb1 : ‖dT.comp (curry1 L₀)‖ ≤ η1 * ‖curry1 L₀‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right hT1.le (norm_nonneg _))
        have hb2 : ‖(fderiv ℝ T z₀).comp dL‖ ≤ ‖fderiv ℝ T z₀‖ * η1 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hL_d.le (norm_nonneg _))
        have hb3 : ‖dT.comp dL‖ ≤ η1 * η1 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hT1.le hL_d.le (norm_nonneg _) hη1.le)
        have hη_le1 : η1 ≤ 1 := min_le_left _ _
        have hη_leM : η1 * M1 ≤ ε1 / 2 := by
          calc η1 * M1 ≤ (ε1 / (2 * M1)) * M1 :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hM1.le
            _ = ε1 / 2 := by field_simp [hM1.ne']
        have hsum_le : η1 * ‖curry1 L₀‖ + ‖fderiv ℝ T z₀‖ * η1 + η1 * η1 ≤ ε1 := by
          have hsq : η1 * η1 ≤ η1 * 1 := mul_le_mul_of_nonneg_left hη_le1 hη1.le
          have hlin : η1 * ‖curry1 L₀‖ + ‖fderiv ℝ T z₀‖ * η1 + η1 * 1 = η1 * M1 := by
            dsimp [M1]; ring
          linarith
        dsimp [ε1] at hH1 hsum_le; linarith
  choose ρ V0 V1 hρ hV0_open hV0_sub hV1_open hg₀_loc hbd_loc using hloc
  -- Extract a finite subcover of compact `K`.
  have hcov : K ⊆ ⋃ p : K, ball (p : E3) (ρ p p.2) := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hρ p hp)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun p : K ↦ ball (p : E3) (ρ p p.2))
    (fun _ ↦ isOpen_ball) hcov
  -- Define compact target slices in `(extChartAt modelE3 (0 : E3)).target` (= univ).
  let Ksub (p : K) : Set (extChartAt modelE3 (0 : E3)).target :=
    Subtype.val ⁻¹' (K ∩ closedBall (p : E3) (ρ p p.2))
  have hKsub_comp (p : K) : IsCompact (Ksub p) := by
    have hcomp : IsCompact (K ∩ closedBall (p : E3) (ρ p p.2)) :=
      hK.inter_right isClosed_closedBall
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hcomp (by simp)
  let jetSet (p : K) : Set C^(r : ℕ∞)⟮modelE3, E3; modelE3, M⟯ :=
    ContMDiffMap.chartJetSet (I := modelE3) (J := modelE3) (n := (r : ℕ∞)) (0 : E3) y 0
      (Ksub p) (curry0 ⁻¹' V0 p p.2) ∩
    ContMDiffMap.chartJetSet (I := modelE3) (J := modelE3) (n := (r : ℕ∞)) (0 : E3) y 1
      (Ksub p) (V1 p p.2)
  let 𝒰 : Set (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) := ⋂ p ∈ F, iterN ⁻¹' jetSet p
  have hjet_open (p : K) : IsOpen (jetSet p) :=
    (ContMDiffMap.isOpen_chartJetSet (0 : E3) y 0 (by simp) (hKsub_comp p)
      ((hV0_open p p.2).preimage curry0.continuous)).inter
      (ContMDiffMap.isOpen_chartJetSet (0 : E3) y 1 (by exact_mod_cast hr) (hKsub_comp p)
        (hV1_open p p.2))
  have h𝒰_open : IsOpen 𝒰 :=
    isOpen_biInter_finset fun p _ ↦ (hjet_open p).preimage hiterN_cont
  -- Helper rewriting chartJetSet derivative on `E3` back to ordinary `iteratedFDeriv`.
  have hjet_eq (g : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) (m : ℕ)
      (z : (extChartAt modelE3 (0 : E3)).target) :
      iteratedFDerivWithin ℝ m (e ∘ iterN g ∘ (extChartAt modelE3 (0 : E3)).symm)
          (extChartAt modelE3 (0 : E3)).target z =
        iteratedFDeriv ℝ m (fun q ↦ e (g^[N] (Φ q))) z := by
    rcases z with ⟨z₀, _⟩
    dsimp only
    have hfn : (e ∘ iterN g ∘ (extChartAt modelE3 (0 : E3)).symm) = fun q ↦ e (g^[N] (Φ q)) := by
      funext q
      simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, hiterN_apply]
    have ht : (extChartAt modelE3 (0 : E3)).target = univ := by simp
    rw [hfn, ht, iteratedFDerivWithin_univ]
  have hg₀_mem_𝒰 : g₀ ∈ 𝒰 := by
    refine mem_iInter₂.mpr fun p _ ↦ ⟨?_, ?_⟩
    · rw [ContMDiffMap.mem_chartJetSet]
      intro z hz
      have hloc_z := hg₀_loc p p.2 z.1 hz.2
      refine ⟨?_, ?_⟩
      · simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          id_eq, hiterN_apply] using hO_sub hloc_z.1
      · rw [hjet_eq g₀ 0 z]
        change curry0 (iteratedFDeriv ℝ 0 u₀ z.1) ∈ V0 p p.2
        simpa [curry0, iteratedFDeriv_zero_apply] using hloc_z.2.1
    · rw [ContMDiffMap.mem_chartJetSet]
      intro z hz
      have hloc_z := hg₀_loc p p.2 z.1 hz.2
      refine ⟨?_, ?_⟩
      · simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          id_eq, hiterN_apply] using hO_sub hloc_z.1
      · rw [hjet_eq g₀ 1 z]
        exact hloc_z.2.2
  refine ⟨𝒰, h𝒰_open, hg₀_mem_𝒰, fun g hg ↦ ?_⟩
  have hmem_all : ∀ q ∈ K, ∃ p ∈ F, q ∈ closedBall (p : E3) (ρ p p.2) ∧
      g^[N] (Φ q) ∈ O_both ∧ e (g^[N] (Φ q)) ∈ V0 p p.2 ∧
      iteratedFDeriv ℝ 1 (fun x ↦ e (g^[N] (Φ x))) q ∈ V1 p p.2 := by
    intro q hq
    rcases mem_iUnion₂.mp (hF hq) with ⟨p, hpF, hq_ball⟩
    have hq_cb : q ∈ closedBall (p : E3) (ρ p p.2) := ball_subset_closedBall hq_ball
    have hg_p := mem_iInter₂.mp hg p hpF
    let zq : (extChartAt modelE3 (0 : E3)).target := ⟨q, by simp⟩
    have hzq : zq ∈ Ksub p := ⟨hq, hq_cb⟩
    have h0 := (ContMDiffMap.mem_chartJetSet.mp hg_p.1) zq hzq
    have h1 := (ContMDiffMap.mem_chartJetSet.mp hg_p.2) zq hzq
    have hsrc : g^[N] (Φ q) ∈ e.source := by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        id_eq, hiterN_apply] using h0.1
    have hv0 : e (g^[N] (Φ q)) ∈ V0 p p.2 := by
      have h0' := h0.2
      rw [hjet_eq g 0 zq] at h0'
      simpa [curry0, iteratedFDeriv_zero_apply] using h0'
    have hv1 : iteratedFDeriv ℝ 1 (fun x ↦ e (g^[N] (Φ x))) q ∈ V1 p p.2 := by
      have h1' := h1.2
      rwa [hjet_eq g 1 zq] at h1'
    have hob : g^[N] (Φ q) ∈ O_both := by
      have hsymm : e.symm (e (g^[N] (Φ q))) ∈ O_both := (hV0_sub p p.2 hv0).2
      rwa [e.left_inv hsrc] at hsymm
    exact ⟨p, hpF, hq_cb, hob, hv0, hv1⟩
  refine ⟨fun q hq ↦ (hmem_all q hq).choose_spec.2.2.1, hG_cd g, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hmem_all q hq with ⟨p, _, hq_cb, _, hv0, hv1⟩
    exact (hbd_loc p p.2 q hq_cb _ hv0 _ hv1).1
  · rcases hmem_all q hq with ⟨p, _, hq_cb, hob, hv0, hv1⟩
    rw [hchain g hob]
    have hcurr : curry1 (iteratedFDeriv ℝ 1 (fun x ↦ e (g^[N] (Φ x))) q) =
        fderiv ℝ (fun x ↦ e (g^[N] (Φ x))) q := by
      ext v; simp [curry1, iteratedFDeriv_one_apply]
    rw [← hcurr]
    exact (hbd_loc p p.2 q hq_cb _ hv0 _ hv1).2

end OpenC1Ball

/-! ### Part 4: Open Neighborhoods of Blender-Horseshoes along a Renormalisation Scheme -/

namespace RenormScheme

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
  {c : NonTransverseCycle f} {s : UnfoldingSetup c} {ξ : ℝ} (R : RenormScheme c s ξ)

/-- Along any renormalisation scheme whose limit coefficients satisfy
`SatisfiesBlenderRestrictions (1 / 100000) ξ μ`, for every neighborhood `U` of `Ỹ` and every
`C^r`-neighborhood `𝒲` of `f`, eventually for every `k` there is a `DiffeomorphWeakWhitney`-open
neighborhood `𝒰_k ⊆ 𝒲` of `f_{ῡ_k}` whose every member has a strict `cu`-blender-horseshoe in
`U`. -/
theorem exists_open_blender_nhds (hr : 2 ≤ r) {μ : ℝ}
    (hRest : SatisfiesBlenderRestrictions (1 / 100000) ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs))
    {U : Set M} (hU : U ∈ 𝓝 c.pointYTilde)
    {𝒲 : Set (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M)} (h𝒲 : 𝒲 ∈ 𝓝 f) :
    let ec := limitCoeffs ξ c.qCoeffs c.pCoeffs
    ∀ᶠ k in atTop, ∃ 𝒰 : Set (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M),
      IsOpen 𝒰 ∧
      R.family (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) ∈ 𝒰 ∧
      𝒰 ⊆ 𝒲 ∧
      ∀ g ∈ 𝒰, HasBlenderHorseshoeIn g U := by
  intro ec
  have hRest' := (satisfiesBlenderRestrictions_iff _ _ _ _).mp hRest
  rcases hRest' with ⟨hprod, hO⟩
  rcases mem_blenderOpenSet.mp hO with ⟨hξ, hμ, hκ₁, hκ₂⟩
  let κ₁ := ec.s1 ^ 2 * ec.s3 * ec.s2⁻¹
  let κ₂ := ec.s1 * ec.s4 * ec.s2⁻¹
  let μE := ec.s2⁻¹ * μ
  let θ : E3 ≃L[ℝ] E3 := thetaSpatial ec hprod
  let H : E3 → E3 := Dynamics.centerUnstableHenon ξ μ κ₁ κ₂
  obtain ⟨δ, hδ, hbl⟩ := Dynamics.exists_c1_blender_near_centerUnstableHenon hξ hμ hκ₁ hκ₂
  -- Compact box `K_box` and its linear image `K_E = θ '' K_box`.
  let K_box : Set E3 := Dynamics.henonCuBlenderBox.box
  have hK_box : IsCompact K_box := Dynamics.henonCuBlenderBox.isCompact_box
  let K_E : Set E3 := θ '' K_box
  have hK_E : IsCompact K_E := hK_box.image θ.continuous
  obtain ⟨B, hB⟩ := hK_E.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKE_sub : K_E ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  -- Tolerance for `C¹`-closeness of `breveMap k μE` to `endomorphismE ξ μE ec` on `K_E`.
  let Mθ : ℝ := max ‖(θ.symm : E3 →L[ℝ] E3)‖ 1 * max ‖(θ : E3 →L[ℝ] E3)‖ 1
  have hMθ_pos : 0 < Mθ := by positivity
  have hθsymm_le : ‖(θ.symm : E3 →L[ℝ] E3)‖ ≤ Mθ := by
    have h1 : ‖(θ.symm : E3 →L[ℝ] E3)‖ ≤ max ‖(θ.symm : E3 →L[ℝ] E3)‖ 1 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max ‖(θ : E3 →L[ℝ] E3)‖ 1 := le_max_right _ _
    nlinarith [norm_nonneg (θ.symm : E3 →L[ℝ] E3)]
  have hθprod_le : ‖(θ.symm : E3 →L[ℝ] E3)‖ * ‖(θ : E3 →L[ℝ] E3)‖ ≤ Mθ :=
    mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)
  -- `C¹`-convergence of `breveMap k μE` to `endomorphismE ξ μE ec` on `K_E`.
  have hbreve_cd : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (R.breveMap k μE) (ball (0 : E3) B') := by
    filter_upwards [R.contDiffOn_stepC B', R.contDiffOn_Hmap_stepC hr B' 0,
      R.contDiffOn_Hmap_stepC hr B' 1, R.contDiffOn_Hmap_stepC hr B' 2] with k hC hH0 hH1 hH2
    have hci (i : Fin 3) : ContDiffOn ℝ (r : ℕ∞) (fun p ↦ R.stepC k p i) (ball (0 : E3) B') :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hC (mapsTo_univ _ _)
    have hstepD_cd : ContDiffOn ℝ (r : ℕ∞) (R.stepD k μE) (ball (0 : E3) B') := by
      have hfn : R.stepD k μE = fun p ↦
          (1 + c.pCoeffs.a₁ * R.stepC k p 0 + c.pCoeffs.a₂ * R.stepC k p 1 +
            c.pCoeffs.a₃ * R.stepC k p 2 + c.Hmap 0 (R.stepC k p)) • vec3 1 0 0 +
          (c.pCoeffs.b₁ * R.stepC k p 0 + c.pCoeffs.b₂ * R.stepC k p 1 ^ 2 +
            c.pCoeffs.b₃ * R.stepC k p 2 ^ 2 +
            c.pCoeffs.b₄ * R.stepC k p 1 * R.stepC k p 2 + c.Hmap 1 (R.stepC k p)) • vec3 0 1 0 +
          (1 + c.pCoeffs.c₁ * R.stepC k p 0 + c.pCoeffs.c₂ * R.stepC k p 1 +
            c.pCoeffs.c₃ * R.stepC k p 2 + c.Hmap 2 (R.stepC k p)) • vec3 0 0 1 +
          (if R.scaled then paramMuYZ (R.upsilon k (μE, c.φP, c.φQ)) else R.muBar k μE) := by
        funext p
        rw [R.stepD_def]
        dsimp only
        have htr : transition2Map c.pCoeffs c.Hmap (R.stepC k p + ptY) =
            vec3 (1 + c.pCoeffs.a₁ * R.stepC k p 0 + c.pCoeffs.a₂ * R.stepC k p 1 +
                c.pCoeffs.a₃ * R.stepC k p 2 + c.Hmap 0 (R.stepC k p))
              (c.pCoeffs.b₁ * R.stepC k p 0 + c.pCoeffs.b₂ * R.stepC k p 1 ^ 2 +
                c.pCoeffs.b₃ * R.stepC k p 2 ^ 2 +
                c.pCoeffs.b₄ * R.stepC k p 1 * R.stepC k p 2 + c.Hmap 1 (R.stepC k p))
              (1 + c.pCoeffs.c₁ * R.stepC k p 0 + c.pCoeffs.c₂ * R.stepC k p 1 +
                c.pCoeffs.c₃ * R.stepC k p 2 + c.Hmap 2 (R.stepC k p)) := by
          change vec3 _ _ _ = _
          simp only [add_sub_cancel_right]
        rw [htr]
        apply vec3_ext <;> simp
      rw [hfn]
      have h0 : ContDiffOn ℝ (r : ℕ∞) (fun p ↦ 1 + c.pCoeffs.a₁ * R.stepC k p 0 +
          c.pCoeffs.a₂ * R.stepC k p 1 + c.pCoeffs.a₃ * R.stepC k p 2 + c.Hmap 0 (R.stepC k p))
          (ball (0 : E3) B') :=
        ((((contDiffOn_const.add (contDiffOn_const.mul (hci 0))).add
          (contDiffOn_const.mul (hci 1))).add (contDiffOn_const.mul (hci 2))).add hH0)
      have h1 : ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.pCoeffs.b₁ * R.stepC k p 0 +
          c.pCoeffs.b₂ * R.stepC k p 1 ^ 2 + c.pCoeffs.b₃ * R.stepC k p 2 ^ 2 +
          c.pCoeffs.b₄ * R.stepC k p 1 * R.stepC k p 2 + c.Hmap 1 (R.stepC k p))
          (ball (0 : E3) B') :=
        ((((contDiffOn_const.mul (hci 0)).add (contDiffOn_const.mul ((hci 1).pow 2))).add
          (contDiffOn_const.mul ((hci 2).pow 2))).add
          ((contDiffOn_const.mul (hci 1)).mul (hci 2))).add hH1
      have h2 : ContDiffOn ℝ (r : ℕ∞) (fun p ↦ 1 + c.pCoeffs.c₁ * R.stepC k p 0 +
          c.pCoeffs.c₂ * R.stepC k p 1 + c.pCoeffs.c₃ * R.stepC k p 2 + c.Hmap 2 (R.stepC k p))
          (ball (0 : E3) B') :=
        ((((contDiffOn_const.add (contDiffOn_const.mul (hci 0))).add
          (contDiffOn_const.mul (hci 1))).add (contDiffOn_const.mul (hci 2))).add hH2)
      exact (((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add
        (h2.smul contDiffOn_const)).add contDiffOn_const
    have hbr : ContDiffOn ℝ (r : ℕ∞) (R.breveMap k μE) (ball (0 : E3) B') := by
      rw [R.breveMap_def k μE]
      exact ((contDiff_psiE3Inv R k).of_le (by simp)).comp_contDiffOn hstepD_cd
    exact hbr.of_le (by exact_mod_cast (by omega : 1 ≤ r))
  have hc1_ev := (R.proposition_teo1 hr μE hK_E).to_c1_ball (by omega : 1 ≤ r) isOpen_ball hKE_sub
    hbreve_cd ((contDiff_endomorphismE (r := r) (ξ := ξ) μE ec).contDiffOn.of_le
      (by exact_mod_cast (by omega : 1 ≤ r))) (div_pos hδ hMθ_pos)
  -- Open target `O_both ⊆ (chartQ⁻¹(satBox)) ∩ (extChartAt modelE3 Ỹ).source`.
  let satBox : Set E3 := {q : E3 | ∀ i : Fin 3, q i ∈ Ioo (-4 : ℝ) 4}
  let O_sat : Set M := c.chartQ.source ∩ c.chartQ ⁻¹' satBox
  have hO_sat_open : IsOpen O_sat := c.chartQ.isOpen_inter_preimage isOpen_satBox
  let e := extChartAt modelE3 c.pointYTilde
  let O_both : Set M := O_sat ∩ e.source
  have hO_both_open : IsOpen O_both := hO_sat_open.inter (isOpen_extChartAt_source c.pointYTilde)
  have hYT_mem_Oboth : c.pointYTilde ∈ O_both := by
    refine ⟨⟨c.pointYTilde_mem, ?_⟩, mem_extChartAt_source c.pointYTilde⟩
    intro i; rw [c.chartQ_pointYTilde]; fin_cases i <;> simp <;> norm_num
  -- Eventually `g₀^[N](Φ_k p) ∈ O_both` on `K_box`, `Φ_k '' K_box ⊆ U`, and `g₀ ∈ interior 𝒲`.
  obtain ⟨W_ret, hW_ret_open, hKE_ret, hev_ret⟩ := R.returnDiffeo_psiM_eq hr hK_E μE
  have hcomp_img : ∀ᶠ k in atTop, R.psiM k '' K_E ⊆ U :=
    R.psiM_image_eventually_subset hK_E hU
  have hcomp_ret_img : ∀ᶠ k in atTop, ∀ p ∈ K_E, R.psiM k (R.breveMap k μE p) ∈ O_both := by
    -- `breveMap k μE` stays inside a fixed ball on `K_E`, so `psiM k` maps it into `O_both`.
    obtain ⟨MH, hMH⟩ := hK_E.exists_bound_of_continuousOn
      (contDiff_endomorphismE (r := r) (ξ := ξ) μE ec).continuous.continuousOn
    let K_img : Set E3 := closedBall (0 : E3) (max MH 0 + δ / Mθ + 1)
    have hpsi_O : ∀ᶠ k in atTop, R.psiM k '' K_img ⊆ O_both :=
      R.psiM_image_eventually_subset
        (isCompact_closedBall (0 : E3) (max MH 0 + δ / Mθ + 1))
        (hO_both_open.mem_nhds hYT_mem_Oboth)
    filter_upwards [hc1_ev, hpsi_O] with k ⟨hk0, _⟩ hkO p hp
    have hnorm_b : ‖R.breveMap k μE p‖ ≤ max MH 0 + δ / Mθ + 1 := by
      have h1 := hk0 p hp
      have h2 := hMH p hp
      have htri := norm_add_le (R.breveMap k μE p - endomorphismE ξ μE ec p)
        (endomorphismE ξ μE ec p)
      rw [sub_add_cancel] at htri
      linarith [le_max_left MH 0]
    exact hkO ⟨R.breveMap k μE p, mem_closedBall_zero_iff.mpr hnorm_b, rfl⟩
  obtain ⟨𝒲₀, h𝒲₀_sub, h𝒲₀_open, h𝒲₀_mem⟩ := mem_nhds_iff.mp h𝒲
  have hfam_ev : ∀ᶠ k in atTop, R.family (R.upsilon k (μE, c.φP, c.φQ)) ∈ 𝒲₀ :=
    (R.family_upsilon_tendsto μE c.φP c.φQ).eventually (h𝒲₀_open.mem_nhds h𝒲₀_mem)
  filter_upwards [hc1_ev, hbreve_cd, hev_ret, hcomp_img, hcomp_ret_img, hfam_ev] with
    k ⟨hk0, hk1⟩ hcd_k hret_k himg_k hretO_k hfam_k
  -- Fix `k` and set up the coordinate embedding `Φ_k = psiM k ∘ θ` and readout `T_k`.
  let N : ℕ := c.N₂ + R.m k + c.N₁ + R.n k
  let g₀ : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M := R.family (R.upsilon k (μE, c.φP, c.φQ))
  let Φ : E3 → M := fun p ↦ R.psiM k (θ p)
  have hΦ_md : ContMDiff modelE3 modelE3 (r : ℕ∞) Φ :=
    (R.contMDiff_psiM k).comp (θ.contDiff (n := (r : ℕ∞))).contMDiff
  have hΦ_locDiffeo : IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) Φ := by
    let eθ : E3 ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ E3 :=
      { toFun := θ
        invFun := θ.symm
        left_inv := θ.symm_apply_apply
        right_inv := θ.apply_symm_apply
        contMDiff_toFun := (θ.contDiff (n := (r : ℕ∞))).contMDiff
        contMDiff_invFun := (θ.symm.contDiff (n := (r : ℕ∞))).contMDiff }
    intro p
    exact IsLocalDiffeomorphAt.comp (hf := eθ.isLocalDiffeomorph p)
      (hg := R.isLocalDiffeomorph_psiM k (θ p))
  have hΦ_inj : Injective Φ := (R.psiM_injective k).comp θ.injective
  have hΦ_img : Φ '' K_box ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩; exact himg_k ⟨θ p, ⟨p, hp, rfl⟩, rfl⟩
  let T : E3 → E3 := fun z ↦ θ.symm (R.psiE3Inv k (c.chartQ (e.symm z)))
  have hT_cd : ContDiffOn ℝ (1 : ℕ∞) T (e.target ∩ e.symm ⁻¹' O_both) := by
    have h1 : ContMDiffOn modelE3 modelE3 (1 : ℕ∞) e.symm (e.target ∩ e.symm ⁻¹' O_both) :=
      ((contMDiffOn_extChartAt_symm (I := modelE3) (n := (r : ℕ∞)) (x := c.pointYTilde)).of_le
        (show (1 : WithTop ℕ∞) ≤ (r : ℕ∞) by exact_mod_cast (by omega : 1 ≤ r))).mono
        inter_subset_left
    have h2 : ContMDiffOn modelE3 modelE3 (1 : ℕ∞) c.chartQ c.chartQ.source :=
      (contMDiffOn_of_mem_maximalAtlas c.chartQ_mem).of_le
        (show (1 : WithTop ℕ∞) ≤ (r : ℕ∞) by exact_mod_cast (by omega : 1 ≤ r))
    have h12 : ContDiffOn ℝ (1 : ℕ∞) (fun z ↦ c.chartQ (e.symm z))
        (e.target ∩ e.symm ⁻¹' O_both) :=
      (h2.comp h1 fun _ hz ↦ hz.2.1.1).contDiffOn
    exact ((θ.symm.contDiff (n := (1 : ℕ∞))).comp
      ((contDiff_psiE3Inv R k).of_le (by simp))).comp_contDiffOn h12
  -- Key readout identity: whenever `z ∈ O_both`, `Φ (T (e z)) = z`.
  have hΦT_id : ∀ z ∈ O_both, Φ (T (e z)) = z := by
    intro z hz
    have he_inv : e.symm (e z) = z := e.left_inv hz.2
    have hsat : ∀ i : Fin 3, c.chartQ z i ∈ Icc (-4 : ℝ) 4 := fun i ↦
      ⟨(hz.1.2 i).1.le, (hz.1.2 i).2.le⟩
    dsimp only [Φ, T]
    rw [he_inv, ContinuousLinearEquiv.apply_symm_apply, R.psiM_def]
    dsimp only
    rw [R.psiE3_psiE3Inv, sat3_eq_self hsat, c.chartQ.left_inv hz.1.1]
  -- At `g₀`, on the open neighborhood `W_g0 := θ ⁻¹' W_ret ∩ (fun q ↦ g₀^[N] (Φ q)) ⁻¹' O_both`,
  -- the readout agrees identically with `q ↦ θ.symm (R.breveMap k μE (θ q))`.
  have hg₀_eq_W : ∀ q ∈ θ ⁻¹' W_ret, g₀^[N] (Φ q) = R.psiM k (R.breveMap k μE (θ q)) := by
    intro q hq
    have h := (hret_k (θ q) hq).2.2
    rw [congrFun (R.returnDiffeo_coe k μE) (R.psiM k (θ q))] at h
    exact h
  have hg₀_mem_Oboth : ∀ p ∈ K_box, g₀^[N] (Φ p) ∈ O_both := fun p hp ↦ by
    rw [hg₀_eq_W p (hKE_ret ⟨p, hp, rfl⟩)]
    exact hretO_k (θ p) ⟨p, hp, rfl⟩
  have hg₀_readout : ∀ q ∈ θ ⁻¹' W_ret ∩ (fun x ↦ g₀^[N] (Φ x)) ⁻¹' O_both,
      T (e (g₀^[N] (Φ q))) = θ.symm (R.breveMap k μE (θ q)) := fun q ⟨hqW, hqO⟩ ↦ by
    apply hΦ_inj
    rw [hΦT_id _ hqO]
    change g₀^[N] (Φ q) = Φ (θ.symm (R.breveMap k μE (θ q)))
    rw [hg₀_eq_W q hqW]
    simp [Φ]
  have hg₀_c0 : ∀ p ∈ K_box, ‖T (e (g₀^[N] (Φ p))) - H p‖ < δ := fun p hp ↦ by
    rw [hg₀_readout p ⟨hKE_ret ⟨p, hp, rfl⟩, hg₀_mem_Oboth p hp⟩]
    dsimp only [H, κ₁, κ₂]
    rw [← thetaSpatial_conj_endomorphismE hprod]
    dsimp only
    rw [← map_sub]
    calc ‖θ.symm (R.breveMap k μE (θ p) - endomorphismE ξ μE ec (θ p))‖
        ≤ ‖(θ.symm : E3 →L[ℝ] E3)‖ * ‖R.breveMap k μE (θ p) - endomorphismE ξ μE ec (θ p)‖ :=
          (θ.symm : E3 →L[ℝ] E3).le_opNorm _
      _ ≤ Mθ * ‖R.breveMap k μE (θ p) - endomorphismE ξ μE ec (θ p)‖ :=
          mul_le_mul_of_nonneg_right hθsymm_le (norm_nonneg _)
      _ < Mθ * (δ / Mθ) := mul_lt_mul_of_pos_left (hk0 (θ p) ⟨p, hp, rfl⟩) hMθ_pos
      _ = δ := mul_div_cancel₀ δ hMθ_pos.ne'
  have hg₀_c1 : ∀ p ∈ K_box,
      ‖fderiv ℝ (fun q ↦ T (e (g₀^[N] (Φ q)))) p - fderiv ℝ H p‖ < δ := fun p hp ↦ by
    have hW_open : IsOpen (θ ⁻¹' W_ret ∩ (fun x ↦ g₀^[N] (Φ x)) ⁻¹' O_both) :=
      (hW_ret_open.preimage θ.continuous).inter
        (hO_both_open.preimage ((g₀.continuous.iterate N).comp hΦ_md.continuous))
    have hEq_ev : (fun q ↦ T (e (g₀^[N] (Φ q)))) =ᶠ[𝓝 p]
        fun q ↦ θ.symm (R.breveMap k μE (θ q)) :=
      Filter.eventually_of_mem (hW_open.mem_nhds ⟨hKE_ret ⟨p, hp, rfl⟩, hg₀_mem_Oboth p hp⟩)
        hg₀_readout
    rw [hEq_ev.fderiv_eq]
    dsimp only [H, κ₁, κ₂]
    rw [← thetaSpatial_conj_endomorphismE hprod]
    have hd_b : DifferentiableAt ℝ (R.breveMap k μE) (θ p) :=
      (hcd_k.contDiffAt (isOpen_ball.mem_nhds (hKE_sub ⟨p, hp, rfl⟩))).differentiableAt one_ne_zero
    have hd_e : DifferentiableAt ℝ (endomorphismE ξ μE ec) (θ p) :=
      ((contDiff_endomorphismE (r := r) (ξ := ξ) μE ec).of_le
        (by exact_mod_cast (by omega : 1 ≤ r))).contDiffAt.differentiableAt one_ne_zero
    rw [fderiv_conj_cle θ hd_b, fderiv_conj_cle θ hd_e]
    have hsub : (θ.symm : E3 →L[ℝ] E3).comp ((fderiv ℝ (R.breveMap k μE) (θ p)).comp
          (θ : E3 →L[ℝ] E3)) -
        (θ.symm : E3 →L[ℝ] E3).comp ((fderiv ℝ (endomorphismE ξ μE ec) (θ p)).comp
          (θ : E3 →L[ℝ] E3)) =
        (θ.symm : E3 →L[ℝ] E3).comp ((fderiv ℝ (R.breveMap k μE) (θ p) -
          fderiv ℝ (endomorphismE ξ μE ec) (θ p)).comp (θ : E3 →L[ℝ] E3)) := by
      ext v; simp
    rw [hsub]
    have h1 := ContinuousLinearMap.opNorm_comp_le (θ.symm : E3 →L[ℝ] E3)
      ((fderiv ℝ (R.breveMap k μE) (θ p) - fderiv ℝ (endomorphismE ξ μE ec) (θ p)).comp
        (θ : E3 →L[ℝ] E3))
    have h2 := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (R.breveMap k μE) (θ p) - fderiv ℝ (endomorphismE ξ μE ec) (θ p))
      (θ : E3 →L[ℝ] E3)
    have h3 : ‖(θ.symm : E3 →L[ℝ] E3).comp ((fderiv ℝ (R.breveMap k μE) (θ p) -
        fderiv ℝ (endomorphismE ξ μE ec) (θ p)).comp (θ : E3 →L[ℝ] E3))‖ ≤
        (‖(θ.symm : E3 →L[ℝ] E3)‖ * ‖(θ : E3 →L[ℝ] E3)‖) *
          ‖fderiv ℝ (R.breveMap k μE) (θ p) - fderiv ℝ (endomorphismE ξ μE ec) (θ p)‖ := by
      calc _ ≤ ‖(θ.symm : E3 →L[ℝ] E3)‖ *
            (‖fderiv ℝ (R.breveMap k μE) (θ p) - fderiv ℝ (endomorphismE ξ μE ec) (θ p)‖ *
              ‖(θ : E3 →L[ℝ] E3)‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = _ := by ring
    calc _ ≤ Mθ * ‖fderiv ℝ (R.breveMap k μE) (θ p) - fderiv ℝ (endomorphismE ξ μE ec) (θ p)‖ :=
          h3.trans (mul_le_mul_of_nonneg_right hθprod_le (norm_nonneg _))
      _ < Mθ * (δ / Mθ) := mul_lt_mul_of_pos_left (hk1 (θ p) ⟨p, hp, rfl⟩) hMθ_pos
      _ = δ := mul_div_cancel₀ δ hMθ_pos.ne'
  -- Obtain a `DiffeomorphWeakWhitney`-open ball around `g₀` and intersect with `𝒲₀`.
  obtain ⟨𝒰₀, h𝒰₀_open, hg₀_in, h𝒰₀_prop⟩ := exists_open_diffeo_c1_ball (by omega : 1 ≤ r)
    N Φ hΦ_md c.pointYTilde O_both hO_both_open inter_subset_right T hT_cd H
    (contDiff_henonG ξ μ κ₁ κ₂) hK_box g₀ hg₀_mem_Oboth hg₀_c0 hg₀_c1
  refine ⟨𝒰₀ ∩ 𝒲₀, h𝒰₀_open.inter h𝒲₀_open, ⟨hg₀_in, hfam_k⟩,
    inter_subset_right.trans h𝒲₀_sub, fun g ⟨hg_𝒰₀, _⟩ ↦ ?_⟩
  rcases h𝒰₀_prop g hg_𝒰₀ with ⟨hg_Oboth, hg_cd, hg_c0, hg_c1⟩
  let G_g : E3 → E3 := fun q ↦ T (e (g^[N] (Φ q)))
  let V_g : Set E3 := (fun q ↦ g^[N] (Φ q)) ⁻¹' O_both
  have hVg_open : IsOpen V_g :=
    hO_both_open.preimage ((g.continuous.iterate N).comp hΦ_md.continuous)
  have hG_conj : ∀ q ∈ V_g, g^[N] (Φ q) = Φ (G_g q) := fun q hq ↦ (hΦT_id _ hq).symm
  have hG_inj : InjOn G_g K_box := fun p hp q hq heq ↦ by
    have h1 : g^[N] (Φ p) = g^[N] (Φ q) := by
      rw [hG_conj p (hg_Oboth p hp), hG_conj q (hg_Oboth q hq), heq]
    exact hΦ_inj ((g.injective.iterate N) h1)
  have hres := hbl G_g ⟨V_g, hVg_open, hg_Oboth, hg_cd⟩ hg_c0 hg_c1
  have hN_pos : 0 < N := by have := c.hN₁; omega
  exact ⟨N, Φ, G_g, hN_pos, hΦ_md, hΦ_locDiffeo, hΦ_inj, hΦ_img,
    ⟨V_g, hVg_open, hg_Oboth, hG_conj⟩,
    hres.1, hres.2.2.2.2 hG_inj, hres.2.2.1, hres.2.2.2.1⟩

end RenormScheme

/-! ### Part 5: Remark 2.2 (`r.hayblenders`), Corollary 1 (`c.c1`), and `S³` Non-Vacuity -/

section MainCorollaries

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}

private lemma xi_pos_of_blenderRestrictions {ε ξ μ : ℝ} {ec : EndomorphismCoeffs}
    (hRest : SatisfiesBlenderRestrictions ε ξ μ ec) : 0 < ξ := by
  have hξ := (mem_blenderOpenSet.mp ((satisfiesBlenderRestrictions_iff _ _ _ _).mp hRest).2).1
  linarith [hξ.1]

/-- **Remark 2.2**: if the limit coefficients `ς̄(ξ, f)` satisfy the blender restrictions
Eq. (2.3) (in the conjugated form `SatisfiesBlenderRestrictions`), then `f` is `C^r`-approximated
in `DiffeomorphWeakWhitney` by diffeomorphisms having strict `cu`-blender-horseshoes in every
prescribed neighborhood of `Ỹ`. -/
theorem remark_hayblenders (hr : 2 ≤ r) (c : NonTransverseCycle f) {ξ μ : ℝ}
    (hRest : SatisfiesBlenderRestrictions (1 / 100000) ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) :
    ∀ U ∈ 𝓝 c.pointYTilde, ∀ 𝒲 ∈ 𝓝 f, ∃ g ∈ 𝒲, HasBlenderHorseshoeIn g U := by
  obtain ⟨s⟩ := exists_unfoldingSetup c
  let R := RenormScheme.ofAny c s (xi_pos_of_blenderRestrictions hRest)
  intro U hU 𝒲 h𝒲
  obtain ⟨k, 𝒰, _, hmem, hsub, hbl⟩ := (R.exists_open_blender_nhds hr hRest hU h𝒲).exists
  exact ⟨R.family (R.upsilon k ((limitCoeffs ξ c.qCoeffs c.pCoeffs).s2⁻¹ * μ, c.φP, c.φQ)),
    hsub hmem, hbl _ hmem⟩

/-- **Corollary 1 (`c.c1`)**: for every `C^r`-diffeomorphism `f` (`r ≥ 2`) on a compact 3-manifold
with a non-transverse heterodimensional cycle satisfying Conditions **(A)**–**(C)** and limit
coefficients `ς̄(ξ, f)` satisfying the blender restrictions `SatisfiesBlenderRestrictions`, there
exists an 8-parameter `C^r`-continuous unfolding family `F` with `F 0 = f` and a renormalisation
scheme `(m_k, n_k, Ψ_k, ῡ_k)` such that for every neighborhood `U` of `Ỹ` and every
`C^r`-neighborhood `𝒲` of `f`, eventually for all `k` large enough:
1. `F (ῡ_k(ς₂⁻¹ μ, φ_P, φ_Q))` lies in `𝒲` and has a strict `cu`-blender-horseshoe in `U`;
2. there exists a `C^r`-open set `𝒰_k ⊆ 𝒲` (in `DiffeomorphWeakWhitney`) containing
   `F (ῡ_k(ς₂⁻¹ μ, φ_P, φ_Q))` such that every `g ∈ 𝒰_k` has a strict `cu`-blender-horseshoe
   in `U`. -/
theorem corollary_one (hr : 2 ≤ r) (c : NonTransverseCycle f) {ξ μ : ℝ}
    (hRest : SatisfiesBlenderRestrictions (1 / 100000) ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) :
    let ec := limitCoeffs ξ c.qCoeffs c.pCoeffs
    ∃ (F : E8 → (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M)) (N₁ N₂ : ℕ)
      (m n : ℕ → ℕ) (Ψ : ℕ → E3 → M) (υ : ℕ → ℝ × ℝ × ℝ → E8)
      (Rmap : ℕ → E3 → E3),
      Continuous F ∧ F 0 = f ∧
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
      (∀ k, ContMDiff modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
      (∀ k, IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
      (∀ k, Injective (Ψ k)) ∧
      (∀ k, ContDiff ℝ ∞ (υ k)) ∧
      (∀ K : Set E3, IsCompact K → ∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧
        ∀ᶠ k in atTop, ∀ p ∈ W,
          (F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ)))^[N₂ + m k + N₁ + n k] (Ψ k p) = Ψ k (Rmap k p)) ∧
      TendstoCrOnCompacts r Rmap (endomorphismE ξ (ec.s2⁻¹ * μ) ec) ∧
      (∀ U ∈ 𝓝 c.pointYTilde, ∀ 𝒲 ∈ 𝓝 f, ∀ᶠ k in atTop,
        F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ)) ∈ 𝒲 ∧
        HasBlenderHorseshoeIn (F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ))) U ∧
        ∃ 𝒰 : Set (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M),
          IsOpen 𝒰 ∧
          F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ)) ∈ 𝒰 ∧
          𝒰 ⊆ 𝒲 ∧
          ∀ g ∈ 𝒰, HasBlenderHorseshoeIn g U) := by
  intro ec
  have hξ_pos : 0 < ξ := xi_pos_of_blenderRestrictions hRest
  obtain ⟨s⟩ := exists_unfoldingSetup c
  let R := RenormScheme.ofAny c s hξ_pos
  refine ⟨s.unfoldingFamilyScaled, c.N₁, c.N₂, R.m, R.n, R.psiM, R.upsilon,
    fun k ↦ R.breveMap k (ec.s2⁻¹ * μ),
    s.continuous_unfoldingFamilyScaled, s.unfoldingFamilyScaled_zero,
    R.hm_top, R.hn_top, R.contMDiff_psiM, R.isLocalDiffeomorph_psiM, R.psiM_injective,
    R.contDiff_upsilon,
    fun K hK ↦ ?_, R.proposition_teo1_onCompacts hr (ec.s2⁻¹ * μ), fun U hU 𝒲 h𝒲 ↦ ?_⟩
  · obtain ⟨W, hW, hKW, hev⟩ := R.returnDiffeo_psiM_eq hr hK (ec.s2⁻¹ * μ)
    refine ⟨W, hW, hKW, hev.mono fun k hk p hp ↦ ?_⟩
    have hret := (hk p hp).2.2
    rw [congrFun (R.returnDiffeo_coe k (ec.s2⁻¹ * μ)) (R.psiM k p)] at hret
    have hfam : R.family (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) =
        s.unfoldingFamilyScaled (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) := by
      rw [R.family_def, show R.scaled = true from RenormScheme.ofAny_scaled c s hξ_pos]; simp
    rwa [hfam] at hret
  · filter_upwards [R.exists_open_blender_nhds hr hRest hU h𝒲] with k ⟨𝒰, h𝒰, hmem, hsub, hbl⟩
    have hfam : R.family (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) =
        s.unfoldingFamilyScaled (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) := by
      rw [R.family_def, show R.scaled = true from RenormScheme.ofAny_scaled c s hξ_pos]; simp
    rw [hfam] at hmem
    exact ⟨hsub hmem, hbl _ hmem, 𝒰, h𝒰, hmem, hsub, hbl⟩

/-- **Corollary 1 (`c.c1`, unscaled irrational-exponent case)**: when the spectral exponent
`η = log(λ_Q⁻¹) / log(σ_P)` is irrational, Corollary 1 holds for the exact unscaled Section 5
unfolding family `s.unfoldingFamily` (`scaled = false`). -/
theorem corollary_one_irrational (hr : 2 ≤ r) (c : NonTransverseCycle f)
    (hIrr : Irrational (spectralExponent c.σP c.lamQ)) {ξ μ : ℝ}
    (hRest : SatisfiesBlenderRestrictions (1 / 100000) ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) :
    let ec := limitCoeffs ξ c.qCoeffs c.pCoeffs
    ∃ (F : E8 → (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M)) (N₁ N₂ : ℕ)
      (m n : ℕ → ℕ) (Ψ : ℕ → E3 → M) (υ : ℕ → ℝ × ℝ × ℝ → E8)
      (Rmap : ℕ → E3 → E3),
      Continuous F ∧ F 0 = f ∧
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
      (∀ k, ContMDiff modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
      (∀ k, IsLocalDiffeomorph modelE3 modelE3 (r : ℕ∞) (Ψ k)) ∧
      (∀ k, Injective (Ψ k)) ∧
      (∀ k, ContDiff ℝ ∞ (υ k)) ∧
      (∀ K : Set E3, IsCompact K → ∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧
        ∀ᶠ k in atTop, ∀ p ∈ W,
          (F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ)))^[N₂ + m k + N₁ + n k] (Ψ k p) = Ψ k (Rmap k p)) ∧
      TendstoCrOnCompacts r Rmap (endomorphismE ξ (ec.s2⁻¹ * μ) ec) ∧
      (∀ U ∈ 𝓝 c.pointYTilde, ∀ 𝒲 ∈ 𝓝 f, ∀ᶠ k in atTop,
        F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ)) ∈ 𝒲 ∧
        HasBlenderHorseshoeIn (F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ))) U ∧
        ∃ 𝒰 : Set (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M),
          IsOpen 𝒰 ∧
          F (υ k (ec.s2⁻¹ * μ, c.φP, c.φQ)) ∈ 𝒰 ∧
          𝒰 ⊆ 𝒲 ∧
          ∀ g ∈ 𝒰, HasBlenderHorseshoeIn g U) := by
  intro ec
  have hξ_pos : 0 < ξ := xi_pos_of_blenderRestrictions hRest
  obtain ⟨s⟩ := exists_unfoldingSetup c
  let R := RenormScheme.ofIrrational c s hIrr hξ_pos
  refine ⟨s.unfoldingFamily, c.N₁, c.N₂, R.m, R.n, R.psiM, R.upsilon,
    fun k ↦ R.breveMap k (ec.s2⁻¹ * μ),
    s.continuous_unfoldingFamily, s.unfoldingFamily_zero,
    R.hm_top, R.hn_top, R.contMDiff_psiM, R.isLocalDiffeomorph_psiM, R.psiM_injective,
    R.contDiff_upsilon,
    fun K hK ↦ ?_, R.proposition_teo1_onCompacts hr (ec.s2⁻¹ * μ), fun U hU 𝒲 h𝒲 ↦ ?_⟩
  · obtain ⟨W, hW, hKW, hev⟩ := R.returnDiffeo_psiM_eq hr hK (ec.s2⁻¹ * μ)
    refine ⟨W, hW, hKW, hev.mono fun k hk p hp ↦ ?_⟩
    have hret := (hk p hp).2.2
    rw [congrFun (R.returnDiffeo_coe k (ec.s2⁻¹ * μ)) (R.psiM k p)] at hret
    have hfam : R.family (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) =
        s.unfoldingFamily (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) := by
      rw [R.family_def, show R.scaled = false from RenormScheme.ofIrrational_scaled c s hIrr hξ_pos]
      simp
    rwa [hfam] at hret
  · filter_upwards [R.exists_open_blender_nhds hr hRest hU h𝒲] with k ⟨𝒰, h𝒰, hmem, hsub, hbl⟩
    have hfam : R.family (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) =
        s.unfoldingFamily (R.upsilon k (ec.s2⁻¹ * μ, c.φP, c.φQ)) := by
      rw [R.family_def, show R.scaled = false from RenormScheme.ofIrrational_scaled c s hIrr hξ_pos]
      simp
    rw [hfam] at hmem
    exact ⟨hsub hmem, hbl _ hmem, 𝒰, h𝒰, hmem, hsub, hbl⟩

end MainCorollaries

/-! ### Part 6: Joint Non-Vacuity on the 3-Sphere `S³` -/

/-- **Joint Non-Vacuity on `S³`**: for every `r ≥ 2`, there exists a `C^r`-diffeomorphism `f` on
the 3-sphere `S³` (`sphere3`) carrying a non-transverse heterodimensional cycle satisfying
Conditions **(A)**–**(C)** and irrational spectral exponent such that for every neighborhood `U` of
the heterodimensional tangency `c.pointYTilde` and every `C^r`-neighborhood `𝒲` of `f`, there
exists a nonempty `DiffeomorphWeakWhitney`-open subset `𝒰 ⊆ 𝒲` whose every diffeomorphism `g ∈ 𝒰`
exhibits a strict `cu`-blender-horseshoe inside `U`. -/
theorem exists_nonTransverseCycle_with_blender_horseshoes {r : ℕ} (hr : 2 ≤ r) :
    ∃ (f : sphere3 ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ sphere3) (c : NonTransverseCycle f),
      Irrational (spectralExponent c.σP c.lamQ) ∧
      ∀ U ∈ 𝓝 c.pointYTilde, ∀ 𝒲 ∈ 𝓝 f,
        ∃ 𝒰 : Set (sphere3 ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ sphere3),
          IsOpen 𝒰 ∧ 𝒰.Nonempty ∧ 𝒰 ⊆ 𝒲 ∧ ∀ g ∈ 𝒰, HasBlenderHorseshoeIn g U := by
  obtain ⟨f, c, hIrr, hRest⟩ := exists_nonTransverseCycle_blender (r := r)
  have hR : SatisfiesBlenderRestrictions (1 / 100000) (1185 / 1000) (-19 / 2)
      (limitCoeffs (1185 / 1000) c.qCoeffs c.pCoeffs) :=
    hRest (1 / 100000) (by norm_num) (1185 / 1000) (by norm_num) (-19 / 2) (by norm_num)
  obtain ⟨F, _, _, _, _, _, υ, _, _, _, _, _, _, _, _, _, _, _, hcor⟩ :=
    corollary_one_irrational hr c hIrr hR
  refine ⟨f, c, hIrr, fun U hU 𝒲 h𝒲 ↦ ?_⟩
  obtain ⟨k, _, _, 𝒰, h𝒰, hmem, hsub, hbl⟩ := (hcor U hU 𝒲 h𝒲).exists
  exact ⟨𝒰, h𝒰, ⟨_, hmem⟩, hsub, hbl⟩

end Papers.arxiv_1806_06409

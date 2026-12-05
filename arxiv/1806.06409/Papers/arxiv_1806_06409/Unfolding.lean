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

public import Papers.arxiv_1806_06409.Defs
public import Papers.arxiv_1806_06409.Perturbations

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Eight-Parameter Unfolding Families `𝔉`

Formalization of Section 5 and Remarks 5.1, 6.5, and 6.6 of Díaz–Pérez, *Hénon-like families and
blender-horseshoes at non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`): disjoint
cylindrical rotation and translation supports, the eight-parameter unfolding family `𝔉` and its
radially scaled variant, continuity in `DiffeomorphWeakWhitney`, fixed-point persistence, exact
local iterates near `P` and `Q`, and semi-local transition shifts near `X` and `Y`.

## Main declarations

* `UnfoldingSetup`, `exists_unfoldingSetup`: disjoint geometric supports avoiding `B_ρ(X̃)`,
  `B_ρ(Ỹ)`, and all intermediate transition iterates along the heteroclinic orbits.
* `UnfoldingSetup.unfoldingFamily`, `UnfoldingSetup.unfoldingFamilyScaled`: the Section 5
  eight-parameter unfolding family `(μ̄, ν̄, α, β)` and its radially scaled unconditional variant.
* `UnfoldingSetup.unfoldingFamily_zero`, `UnfoldingSetup.continuous_unfoldingFamily`,
  `UnfoldingSetup.unfoldingFamily_P`, `UnfoldingSetup.unfoldingFamily_Q`,
  `UnfoldingSetup.unfoldingFamily_iterate_chartP`, `UnfoldingSetup.unfoldingFamily_iterate_chartQ`,
  `UnfoldingSetup.exists_nhds_transitionX`, `UnfoldingSetup.exists_nhds_transitionY`:
  Remark 5.1 and Remarks 6.5–6.6.

## Source correspondence

* Section 5 (Eqs. (5.1)–(5.2), Sections 5.1–5.2, Remark 5.1).
* Section 6.3, Remarks 6.5–6.6.

## Implementation notes

* Disjoint cylindrical rotation supports replace the overlapping cubes `[-8, 8]³` specified in
  Section 5 (see `Errata.lean` and `README.md`, Formalization Notes, Note 4).
-/

public section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology NNReal TauCeti.DiffeomorphWeakWhitney

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E8" => EuclideanSpace ℝ (Fin 8)

/-! ### Auxiliary Helpers -/

private lemma exists_strict_lower_bound_finset (S : Finset ℕ) (P : ℕ → Prop) (g : ℕ → ℝ)
    {a b : ℝ} (hab : a < b) (hg : ∀ j ∈ S, P j → a < g j) :
    ∃ M, a < M ∧ M ≤ b ∧ ∀ j ∈ S, P j → M ≤ g j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨b, hab, le_rfl, fun _ h _ ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert j S _ ih =>
    obtain ⟨M, haM, hMb, hMS⟩ := ih (fun i hi hp ↦ hg i (Finset.mem_insert_of_mem hi) hp)
    by_cases hp : P j
    · refine ⟨min M (g j), lt_min haM (hg j (Finset.mem_insert_self _ _) hp),
        (min_le_left _ _).trans hMb, fun i hi hpi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hMS i hi' hpi)
    · refine ⟨M, haM, hMb, fun i hi hpi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact (hp hpi).elim
      · exact hMS i hi' hpi

private lemma mapsTo_of_inj_eq_self {α : Type*} {K : Set α} {φ : α → α}
    (hinj : Injective φ) (hφ : ∀ p ∉ K, φ p = p) : MapsTo φ K K := fun p hp ↦ by
  by_contra hnot; exact hnot ((hinj (hφ (φ p) hnot)).symm ▸ hp)

private lemma coord_abs_le_norm3 (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ :=
  Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i

private lemma coord_abs_le_norm2 (a b : ℝ) : |a| ≤ ‖vec2 a b‖ ∧ |b| ≤ ‖vec2 a b‖ := by
  have h := norm_vec2_sq a b
  exact ⟨by nlinarith [sq_abs a, norm_nonneg (vec2 a b), sq_nonneg b],
    by nlinarith [sq_abs b, norm_nonneg (vec2 a b), sq_nonneg a]⟩

private lemma norm_vec2_sub_le_norm3 (p q : E3) :
    ‖vec2 (p 0) (p 2) - vec2 (q 0) (q 2)‖ ≤ ‖p - q‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have heq : vec2 (p 0) (p 2) - vec2 (q 0) (q 2) = vec2 (p 0 - q 0) (p 2 - q 2) := by
    ext i; fin_cases i <;> simp [vec2_apply_zero, vec2_apply_one]
  have h2 : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
    rw [← vec3_eta (p - q), norm_vec3_sq]; rfl
  rw [heq, norm_vec2_sq, h2]; nlinarith [sq_nonneg (p 1 - q 1)]

private lemma ball_subset_chartCube_of_unit {z : E3} (hz : ∀ i : Fin 3, |z i| ≤ 1)
    {ρ : ℝ} (hρ : ρ < 1) : closedBall z ρ ⊆ chartCube := fun p hp i ↦ by
  have hi : |p i - z i| ≤ ρ := by
    simpa only [PiLp.sub_apply] using
      (coord_abs_le_norm3 (p - z) i).trans (mem_closedBall_iff_norm.mp hp)
  rcases abs_le.mp hi with ⟨h1, h2⟩; rcases abs_le.mp (hz i) with ⟨h3, h4⟩
  exact ⟨by linarith, by linarith⟩

private lemma contDiff_vec3_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ : E → ℝ} {n : WithTop ℕ∞}
    (h₀ : ContDiff ℝ n g₀) (h₁ : ContDiff ℝ n g₁) (h₂ : ContDiff ℝ n g₂) :
    ContDiff ℝ n (fun x ↦ vec3 (g₀ x) (g₁ x) (g₂ x)) := by
  have heq : (fun x ↦ vec3 (g₀ x) (g₁ x) (g₂ x)) =
      fun x ↦ g₀ x • vec3 1 0 0 + g₁ x • vec3 0 1 0 + g₂ x • vec3 0 0 1 := by
    funext x; apply vec3_ext <;> simp
  rw [heq]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private lemma mkParam8_coord (μ ν : E3) (α β : ℝ) (i : Fin 8) :
    mkParam8 μ ν α β i = match i with
      | 0 => μ 0 | 1 => μ 1 | 2 => μ 2 | 3 => ν 0 | 4 => ν 1 | 5 => ν 2 | 6 => α | 7 => β := by
  fin_cases i
  · simpa [paramMu_apply] using congrArg (fun u : E3 ↦ u 0) (paramMu_mkParam8 μ ν α β)
  · simpa [paramMu_apply] using congrArg (fun u : E3 ↦ u 1) (paramMu_mkParam8 μ ν α β)
  · simpa [paramMu_apply] using congrArg (fun u : E3 ↦ u 2) (paramMu_mkParam8 μ ν α β)
  · simpa [paramNu_apply] using congrArg (fun u : E3 ↦ u 0) (paramNu_mkParam8 μ ν α β)
  · simpa [paramNu_apply] using congrArg (fun u : E3 ↦ u 1) (paramNu_mkParam8 μ ν α β)
  · simpa [paramNu_apply] using congrArg (fun u : E3 ↦ u 2) (paramNu_mkParam8 μ ν α β)
  · exact (paramAlpha_apply _).symm.trans (paramAlpha_mkParam8 μ ν α β)
  · exact (paramBeta_apply _).symm.trans (paramBeta_mkParam8 μ ν α β)

private lemma contDiff_mkParam8_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : E → E3} {α β : E → ℝ} {n : WithTop ℕ∞}
    (hμ : ContDiff ℝ n μ) (hν : ContDiff ℝ n ν) (hα : ContDiff ℝ n α) (hβ : ContDiff ℝ n β) :
    ContDiff ℝ n (fun x ↦ mkParam8 (μ x) (ν x) (α x) (β x)) := by
  let e : Fin 8 → E8 := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have heq : (fun x ↦ mkParam8 (μ x) (ν x) (α x) (β x)) =
      fun x ↦ μ x 0 • e 0 + μ x 1 • e 1 + μ x 2 • e 2 + ν x 0 • e 3 +
        ν x 1 • e 4 + ν x 2 • e 5 + α x • e 6 + β x • e 7 := by
    funext x; ext i; fin_cases i <;> simp [e, mkParam8_coord]
  rw [heq]
  have hc (g : E → E3) (i : Fin 3) (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun x ↦ g x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg
  exact (((((((hc μ 0 hμ).smul contDiff_const).add ((hc μ 1 hμ).smul contDiff_const)).add
    ((hc μ 2 hμ).smul contDiff_const)).add ((hc ν 0 hν).smul contDiff_const)).add
    ((hc ν 1 hν).smul contDiff_const)).add ((hc ν 2 hν).smul contDiff_const)).add
    (hα.smul contDiff_const) |>.add (hβ.smul contDiff_const)

private lemma tendsto_vec3_iff {ι : Type*} {l : Filter ι} {u : ι → E3} {v : E3} :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun k ↦ u k 0) l (𝓝 (v 0)) ∧
      Tendsto (fun k ↦ u k 1) l (𝓝 (v 1)) ∧ Tendsto (fun k ↦ u k 2) l (𝓝 (v 2)) := by
  refine ⟨fun h ↦ ⟨((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto v).comp h,
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.tendsto v).comp h,
    ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.tendsto v).comp h⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  have hu : u = fun k ↦ u k 0 • vec3 1 0 0 + u k 1 • vec3 0 1 0 + u k 2 • vec3 0 0 1 := by
    funext k; apply vec3_ext <;> simp
  have hv : v = v 0 • vec3 1 0 0 + v 1 • vec3 0 1 0 + v 2 • vec3 0 0 1 := by
    apply vec3_ext <;> simp
  rw [hu, hv]; exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

private lemma contDiff_rotX_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {v : E → E3} (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ rotX (θ x) (v x)) := by
  have hc := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv
  have hcos := Real.contDiff_cos.comp ((contDiff_const (c := 2 * Real.pi)).mul hθ)
  have hsin := Real.contDiff_sin.comp ((contDiff_const (c := 2 * Real.pi)).mul hθ)
  simp only [rotX_apply]
  exact contDiff_vec3_loc (hc 0) ((hcos.mul (hc 1)).sub (hsin.mul (hc 2)))
    ((hsin.mul (hc 1)).add (hcos.mul (hc 2)))

private lemma contDiff_rotY_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {v : E → E3} (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ rotY (θ x) (v x)) := by
  have hc := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv
  have hcos := Real.contDiff_cos.comp ((contDiff_const (c := 2 * Real.pi)).mul hθ)
  have hsin := Real.contDiff_sin.comp ((contDiff_const (c := 2 * Real.pi)).mul hθ)
  simp only [rotY_apply]
  exact contDiff_vec3_loc ((hcos.mul (hc 0)).sub (hsin.mul (hc 2))) (hc 1)
    ((hsin.mul (hc 0)).add (hcos.mul (hc 2)))

private noncomputable def rotCylPDiffeo (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3 :=
  have hinv (t : ℝ) (p : E3) :
      rotX (-t * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂
        (rotX (t * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p))
        (rotX (t * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p) = p := by
    rw [cylBumpP_rotX]
    simpa [ContinuousLinearMap.comp_apply, neg_mul] using
      congrArg (fun L ↦ L p) (rotX_comp_rotX (-t * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p)
        (t * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p))
  have hcd (t : ℝ) : ContMDiff modelE3 modelE3 ∞
      (fun p ↦ rotX (t * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p) :=
    (contDiff_rotX_loc ((contDiff_const (c := t)).mul (contDiff_cylBumpP hr₁ h₁ hr₂ h₂))
      contDiff_id).contMDiff
  { toFun := fun p ↦ rotX (θ * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p
    invFun := fun p ↦ rotX (-θ * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p
    left_inv := hinv θ
    right_inv := fun p ↦ by have h := hinv (-θ) p; rwa [neg_neg] at h
    contMDiff_toFun := hcd θ, contMDiff_invFun := hcd (-θ) }

private noncomputable def rotCylQDiffeo (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3 :=
  have hinv (t : ℝ) (p : E3) :
      rotY (-t * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂
        (rotY (t * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p))
        (rotY (t * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p) = p := by
    rw [cylBumpQ_rotY]
    simpa [ContinuousLinearMap.comp_apply, neg_mul] using
      congrArg (fun L ↦ L p) (rotY_comp_rotY (-t * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p)
        (t * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p))
  have hcd (t : ℝ) : ContMDiff modelE3 modelE3 ∞
      (fun p ↦ rotY (t * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p) :=
    (contDiff_rotY_loc ((contDiff_const (c := t)).mul (contDiff_cylBumpQ hr₁ h₁ hr₂ h₂))
      contDiff_id).contMDiff
  { toFun := fun p ↦ rotY (θ * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p
    invFun := fun p ↦ rotY (-θ * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p
    left_inv := hinv θ
    right_inv := fun p ↦ by have h := hinv (-θ) p; rwa [neg_neg] at h
    contMDiff_toFun := hcd θ, contMDiff_invFun := hcd (-θ) }

private lemma iterate_chart_step {M : Type*} [TopologicalSpace M] {g : M → M}
    {e : OpenPartialHomeomorph M E3} {L : E3 → E3} (P : E3 → Prop)
    (hstep : ∀ u, P u → g (e.symm u) = e.symm (L u)) (k : ℕ)
    {w : E3} (hstay : ∀ j < k, P (L^[j] w)) : g^[k] (e.symm w) = e.symm (L^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun j hj ↦ hstay j (Nat.lt_succ_of_lt hj))]
    exact hstep _ (hstay k (Nat.lt_succ_self k))

private lemma iterate_eq_of_pre {M : Type*} {f g : M → M} {S : Set M} {z : M}
    (hfg : ∀ x, f x ∉ S → g x = f x) : ∀ {k : ℕ}, (∀ j, 0 < j → j ≤ k → f^[j] z ∉ S) →
      g^[k] z = f^[k] z
  | 0, _ => rfl
  | k + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_eq_of_pre hfg (fun j hj1 hj2 ↦ h j hj1 (hj2.trans (Nat.le_succ k)))]
    exact hfg (f^[k] z) (by
      rw [← Function.iterate_succ_apply' f k z]
      exact h (k + 1) (Nat.succ_pos k) le_rfl)

private lemma isCompact_cyl_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (i₀ i₁ i₂ : Fin 3) (hperm : ∀ p : E3, p i₀ ^ 2 + p i₁ ^ 2 + p i₂ ^ 2 = ‖p‖ ^ 2) :
    IsCompact {p : E3 | |p i₀| ≤ a ∧ ‖vec2 (p i₁) (p i₂)‖ ≤ b} := by
  have hc : Continuous (fun p : E3 ↦ vec2 (p i₁) (p i₂)) := by
    have heq : (fun p : E3 ↦ vec2 (p i₁) (p i₂)) = fun p ↦ p i₁ • vec2 1 0 + p i₂ • vec2 0 1 := by
      funext p; ext i; fin_cases i <;> simp [vec2_apply_zero, vec2_apply_one]
    rw [heq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) i₁).continuous.smul continuous_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) i₂).continuous.smul continuous_const)
  have hcl : IsClosed {p : E3 | |p i₀| ≤ a ∧ ‖vec2 (p i₁) (p i₂)‖ ≤ b} :=
    (isClosed_Iic.preimage (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous)).inter
      (isClosed_Iic.preimage (continuous_norm.comp hc))
  refine (isCompact_closedBall (0 : E3) (a + b)).of_isClosed_subset hcl fun p hp ↦ ?_
  rw [mem_closedBall_zero_iff]
  have h1 : p i₀ ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.1 2
  have h2 : p i₁ ^ 2 + p i₂ ^ 2 ≤ b ^ 2 := by
    rw [← norm_vec2_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hp.2 2
  nlinarith [hperm p, norm_nonneg p]

/-! ### Part 1: Section 5 — Unfolding Family `𝔉` -/

/-- Geometric radii and compactly supported Euclidean perturbation families implementing Section 5
(`𝔉`) and its radially scaled variant around a non-transverse heterodimensional cycle `c`. -/
structure UnfoldingSetup {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace E3 M] {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M]
    {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M} (c : NonTransverseCycle f) where
  /-- Inner `x`-radius of the `P`-rotation cylinder (`λ_P < r₁InP`). -/
  r₁InP : ℝ
  /-- Outer `x`-radius of the `P`-rotation cylinder (`r₁InP < r₁OutP < 1`). -/
  r₁OutP : ℝ
  /-- Inner `(y, z)`-radius of the `P`-rotation cylinder (`√2 < r₂InP`). -/
  r₂InP : ℝ
  /-- Outer `(y, z)`-radius of the `P`-rotation cylinder (`r₂InP < r₂OutP < 9`). -/
  r₂OutP : ℝ
  /-- Inner `y`-radius of the `Q`-rotation cylinder (`1 < r₁InQ`). -/
  r₁InQ : ℝ
  /-- Outer `y`-radius of the `Q`-rotation cylinder (`r₁InQ < r₁OutQ < 9`). -/
  r₁OutQ : ℝ
  /-- Inner `(x, z)`-radius of the `Q`-rotation cylinder (`λ_Q √2 < r₂InQ`). -/
  r₂InQ : ℝ
  /-- Outer `(x, z)`-radius of the `Q`-rotation cylinder (`r₂InQ < r₂OutQ < √2`). -/
  r₂OutQ : ℝ
  /-- Radius `ρ > 0` of the translation support balls around `X̃` and `Ỹ`. -/
  ρ : ℝ
  hr₁InP : c.lamP < r₁InP
  hr₁P : r₁InP < r₁OutP
  hr₁OutP : r₁OutP < 1
  hr₂InP : Real.sqrt 2 < r₂InP
  hr₂P : r₂InP < r₂OutP
  hr₂OutP : r₂OutP < 9
  hAvoidP : ∀ j, 0 < j → j < c.N₂ → f^[j] c.pointY ∈ c.chartP.source →
    r₂OutP < ‖vec2 ((c.chartP (f^[j] c.pointY)) 1) ((c.chartP (f^[j] c.pointY)) 2)‖
  hr₁InQ : 1 < r₁InQ
  hr₁Q : r₁InQ < r₁OutQ
  hr₁OutQ : r₁OutQ < 9
  hAvoidQ : ∀ j, 0 < j → j < c.N₁ → f^[j] c.pointX ∈ c.chartQ.source →
    r₁OutQ < |(c.chartQ (f^[j] c.pointX)) 1|
  hr₂InQ : c.lamQ * Real.sqrt 2 < r₂InQ
  hr₂Q : r₂InQ < r₂OutQ
  hr₂OutQ : r₂OutQ < Real.sqrt 2
  hρ_pos : 0 < ρ
  hρ_lt_P : ρ < (1 - r₁OutP) / 2
  hρ_lt_Q : ρ < (Real.sqrt 2 - r₂OutQ) / 2
  hAvoidBallX : ∀ j, 0 < j → j < c.N₂ → f^[j] c.pointY ∉ c.chartP.symm '' closedBall ptXTilde ρ
  hAvoidBallY : ∀ j, 0 < j → j < c.N₁ → f^[j] c.pointX ∉ c.chartQ.symm '' closedBall ptYTilde ρ
  /-- Exact-translation norm threshold `δX > 0` for `transX`. -/
  δX : ℝ
  hδX_pos : 0 < δX
  /-- Smooth Euclidean translation-like diffeomorphism family supported in `B_ρ(X̃)`. -/
  transX : E3 → E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3
  htransX_cd : ContDiff ℝ ∞ (fun q : E3 × E3 ↦ transX q.1 q.2)
  htransX_zero : transX 0 = Diffeomorph.refl modelE3 E3 ∞
  htransX_out : ∀ w, ∀ p ∉ ball ptXTilde ρ, transX w p = p
  htransX_in : ∀ w, ‖w‖ < δX → ∀ p ∈ closedBall ptXTilde (ρ / 2), transX w p = p + w
  /-- Exact-translation norm threshold `δY > 0` for `transY`. -/
  δY : ℝ
  hδY_pos : 0 < δY
  /-- Smooth Euclidean translation-like diffeomorphism family supported in `B_ρ(Ỹ)`. -/
  transY : E3 → E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3
  htransY_cd : ContDiff ℝ ∞ (fun q : E3 × E3 ↦ transY q.1 q.2)
  htransY_zero : transY 0 = Diffeomorph.refl modelE3 E3 ∞
  htransY_out : ∀ w, ∀ p ∉ ball ptYTilde ρ, transY w p = p
  htransY_in : ∀ w, ‖w‖ < δY → ∀ p ∈ closedBall ptYTilde (ρ / 2), transY w p = p + w
  /-- Exact-scaling threshold `δScale > 0` for `scaleP`. -/
  δScale : ℝ
  hδScale_pos : 0 < δScale
  /-- Smooth cylindrical radial scaling diffeomorphism family supported in the `P`-cylinder. -/
  scaleP : ℝ → E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3
  hscaleP_cd : ContDiff ℝ ∞ (fun q : ℝ × E3 ↦ scaleP q.1 q.2)
  hscaleP_zero : scaleP 0 = Diffeomorph.refl modelE3 E3 ∞
  hscaleP_out : ∀ δ p, (r₁OutP ≤ |p 0| ∨ r₂OutP ≤ ‖vec2 (p 1) (p 2)‖) → scaleP δ p = p
  hscaleP_in : ∀ δ, |δ| < δScale → ∀ p,
    scaleP δ p = cylScaleP r₁InP r₁OutP r₂InP r₂OutP (c.lamP_pos.trans hr₁InP) hr₁P
      ((Real.sqrt_pos.mpr (by norm_num)).trans hr₂InP) hr₂P δ p

/-- Every non-transverse heterodimensional cycle admits a Section 5 `UnfoldingSetup`. -/
theorem exists_unfoldingSetup {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace E3 M] {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M]
    {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M} (c : NonTransverseCycle f) :
    Nonempty (UnfoldingSetup c) := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt9 : Real.sqrt 2 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let r₁InP := (2 * c.lamP + 1) / 3; let r₁OutP := (c.lamP + 2) / 3
  have hr₁InP : c.lamP < r₁InP := by dsimp [r₁InP]; linarith [c.lamP_lt_one]
  have hr₁P : r₁InP < r₁OutP := by dsimp [r₁InP, r₁OutP]; linarith [c.lamP_lt_one]
  have hr₁OutP : r₁OutP < 1 := by dsimp [r₁OutP]; linarith [c.lamP_lt_one]
  obtain ⟨MP, hMP_gt, hMP_le, hMP_bd⟩ := exists_strict_lower_bound_finset (Finset.Ioo 0 c.N₂)
    (fun j ↦ f^[j] c.pointY ∈ c.chartP.source)
    (fun j ↦ ‖vec2 ((c.chartP (f^[j] c.pointY)) 1) ((c.chartP (f^[j] c.pointY)) 2)‖)
    hsqrt2_lt9 (fun j hj hm ↦ by
      rw [Finset.mem_Ioo] at hj; rw [norm_vec2]; exact c.hAvoidP_Y j hj.1 hj.2 hm)
  let r₂InP := (2 * Real.sqrt 2 + MP) / 3; let r₂OutP := (Real.sqrt 2 + 2 * MP) / 3
  have hr₂InP : Real.sqrt 2 < r₂InP := by dsimp [r₂InP]; linarith
  have hr₂P : r₂InP < r₂OutP := by dsimp [r₂InP, r₂OutP]; linarith
  have hr₂OutP : r₂OutP < 9 := by dsimp [r₂OutP]; linarith
  obtain ⟨MQ, hMQ_gt, hMQ_le, hMQ_bd⟩ := exists_strict_lower_bound_finset (Finset.Ioo 0 c.N₁)
    (fun j ↦ f^[j] c.pointX ∈ c.chartQ.source)
    (fun j ↦ |(c.chartQ (f^[j] c.pointX)) 1|) (by norm_num : (1 : ℝ) < 9)
    (fun j hj hm ↦ c.hAvoidQ_X j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2 hm)
  let r₁InQ := (2 + MQ) / 3; let r₁OutQ := (1 + 2 * MQ) / 3
  have hr₁InQ : 1 < r₁InQ := by dsimp [r₁InQ]; linarith
  have hr₁Q : r₁InQ < r₁OutQ := by dsimp [r₁InQ, r₁OutQ]; linarith
  have hr₁OutQ : r₁OutQ < 9 := by dsimp [r₁OutQ]; linarith
  have hlamQ_sqrt : c.lamQ * Real.sqrt 2 < Real.sqrt 2 := by nlinarith [c.lamQ_lt_one]
  let r₂InQ := (2 * (c.lamQ * Real.sqrt 2) + Real.sqrt 2) / 3
  let r₂OutQ := (c.lamQ * Real.sqrt 2 + 2 * Real.sqrt 2) / 3
  have hr₂InQ : c.lamQ * Real.sqrt 2 < r₂InQ := by dsimp [r₂InQ]; linarith
  have hr₂Q : r₂InQ < r₂OutQ := by dsimp [r₂InQ, r₂OutQ]; linarith
  have hr₂OutQ : r₂OutQ < Real.sqrt 2 := by dsimp [r₂OutQ]; linarith
  have hB0 : 0 < min ((1 - r₁OutP) / 2) ((Real.sqrt 2 - r₂OutQ) / 2) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨MX, hMX_pos, hMX_le, hMX_bd⟩ := exists_strict_lower_bound_finset (Finset.Ioo 0 c.N₂)
    (fun j ↦ f^[j] c.pointY ∈ c.chartP.source)
    (fun j ↦ dist (c.chartP (f^[j] c.pointY)) ptXTilde) hB0 (fun j _ hm ↦ dist_pos.mpr fun h ↦
      c.f_iter_Y_ne_XTilde j
        (c.chartP.injOn hm c.pointXTilde_mem (h.trans c.chartP_pointXTilde.symm)))
  obtain ⟨MY, hMY_pos, hMY_le, hMY_bd⟩ := exists_strict_lower_bound_finset (Finset.Ioo 0 c.N₁)
    (fun j ↦ f^[j] c.pointX ∈ c.chartQ.source)
    (fun j ↦ dist (c.chartQ (f^[j] c.pointX)) ptYTilde) hMX_pos (fun j _ hm ↦ dist_pos.mpr fun h ↦
      c.f_iter_X_ne_YTilde j
        (c.chartQ.injOn hm c.pointYTilde_mem (h.trans c.chartQ_pointYTilde.symm)))
  let ρ := MY / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt_MY : ρ < MY := by dsimp [ρ]; linarith
  have hρ_lt_B0 : ρ < min ((1 - r₁OutP) / 2) ((Real.sqrt 2 - r₂OutQ) / 2) :=
    lt_of_lt_of_le (lt_of_lt_of_le hρ_lt_MY hMY_le) hMX_le
  have hρ1 : ρ < 1 :=
    lt_trans (lt_of_lt_of_le hρ_lt_B0 (min_le_left _ _)) (by linarith [c.lamP_pos])
  obtain ⟨δX, hδX_pos, transX, htransX_cd, htransX_zero, htransX_out, htransX_in, _⟩ :=
    exists_translationDiffeo ptXTilde hρ_pos
  obtain ⟨δY, hδY_pos, transY, htransY_cd, htransY_zero, htransY_out, htransY_in, _⟩ :=
    exists_translationDiffeo ptYTilde hρ_pos
  obtain ⟨δScale, hδScale_pos, scaleP, hscaleP_cd, hscaleP_zero, hscaleP_out, hscaleP_in⟩ :=
    exists_cylScalePDiffeo r₁InP r₁OutP r₂InP r₂OutP (c.lamP_pos.trans hr₁InP) hr₁P
      (hsqrt2_pos.trans hr₂InP) hr₂P
  refine ⟨{
    r₁InP, r₁OutP, r₂InP, r₂OutP, r₁InQ, r₁OutQ, r₂InQ, r₂OutQ, ρ
    hr₁InP, hr₁P, hr₁OutP, hr₂InP, hr₂P, hr₂OutP
    hAvoidP := fun j h1 h2 hm ↦ by
      have := hMP_bd j (Finset.mem_Ioo.mpr ⟨h1, h2⟩) hm; dsimp [r₂OutP]; linarith
    hr₁InQ, hr₁Q, hr₁OutQ
    hAvoidQ := fun j h1 h2 hm ↦ by
      have := hMQ_bd j (Finset.mem_Ioo.mpr ⟨h1, h2⟩) hm; dsimp [r₁OutQ]; linarith
    hr₂InQ, hr₂Q, hr₂OutQ, hρ_pos
    hρ_lt_P := lt_of_lt_of_le hρ_lt_B0 (min_le_left _ _)
    hρ_lt_Q := lt_of_lt_of_le hρ_lt_B0 (min_le_right _ _)
    hAvoidBallX := fun j h1 h2 ⟨p, hp, hpeq⟩ ↦ by
      have hpt : p ∈ c.chartP.target := c.chartP_target.symm ▸
        ball_subset_chartCube_of_unit (fun i ↦ by fin_cases i <;> simp) hρ1 hp
      have hm : f^[j] c.pointY ∈ c.chartP.source := hpeq ▸ c.chartP.map_target hpt
      have hd : dist (c.chartP (f^[j] c.pointY)) ptXTilde ≤ ρ := by
        rw [← hpeq, c.chartP.right_inv hpt]; exact mem_closedBall.mp hp
      linarith [hMX_bd j (Finset.mem_Ioo.mpr ⟨h1, h2⟩) hm, hMY_le, hρ_lt_MY]
    hAvoidBallY := fun j h1 h2 ⟨p, hp, hpeq⟩ ↦ by
      have hpt : p ∈ c.chartQ.target := c.chartQ_target.symm ▸
        ball_subset_chartCube_of_unit (fun i ↦ by fin_cases i <;> simp) hρ1 hp
      have hm : f^[j] c.pointX ∈ c.chartQ.source := hpeq ▸ c.chartQ.map_target hpt
      have hd : dist (c.chartQ (f^[j] c.pointX)) ptYTilde ≤ ρ := by
        rw [← hpeq, c.chartQ.right_inv hpt]; exact mem_closedBall.mp hp
      linarith [hMY_bd j (Finset.mem_Ioo.mpr ⟨h1, h2⟩) hm, hρ_lt_MY]
    δX, hδX_pos, transX, htransX_cd, htransX_zero, htransX_out, htransX_in
    δY, hδY_pos, transY, htransY_cd, htransY_zero, htransY_out, htransY_in
    δScale, hδScale_pos, scaleP, hscaleP_cd, hscaleP_zero, hscaleP_out, hscaleP_in
  }⟩

namespace UnfoldingSetup

section UnfoldingAPI

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
  {c : NonTransverseCycle f} (s : UnfoldingSetup c)

lemma r₁InP_pos : 0 < s.r₁InP := c.lamP_pos.trans s.hr₁InP
lemma r₂InP_pos : 0 < s.r₂InP := (Real.sqrt_pos.mpr (by norm_num)).trans s.hr₂InP
lemma r₁InQ_pos : 0 < s.r₁InQ := zero_lt_one.trans s.hr₁InQ
lemma r₂InQ_pos : 0 < s.r₂InQ :=
  (mul_pos c.lamQ_pos (Real.sqrt_pos.mpr (by norm_num))).trans s.hr₂InQ

/-- Outer compact `P`-rotation cylinder in `chartP` coordinates. -/
def cylP : Set E3 := {p | |p 0| ≤ s.r₁OutP ∧ ‖vec2 (p 1) (p 2)‖ ≤ s.r₂OutP}
/-- Outer compact `Q`-rotation cylinder in `chartQ` coordinates. -/
def cylQ : Set E3 := {p | |p 1| ≤ s.r₁OutQ ∧ ‖vec2 (p 0) (p 2)‖ ≤ s.r₂OutQ}
/-- Compact closed ball `closedBall ptXTilde ρ` in `chartP` coordinates. -/
noncomputable def ballX : Set E3 := closedBall ptXTilde s.ρ
/-- Compact closed ball `closedBall ptYTilde ρ` in `chartQ` coordinates. -/
noncomputable def ballY : Set E3 := closedBall ptYTilde s.ρ

lemma isCompact_cylP : IsCompact s.cylP :=
  isCompact_cyl_aux (s.r₁InP_pos.trans s.hr₁P) (s.r₂InP_pos.trans s.hr₂P) 0 1 2
    fun p ↦ by rw [← vec3_eta p, norm_vec3_sq]; rfl

lemma isCompact_cylQ : IsCompact s.cylQ :=
  isCompact_cyl_aux (s.r₁InQ_pos.trans s.hr₁Q) (s.r₂InQ_pos.trans s.hr₂Q) 1 0 2
    fun p ↦ by
      have h : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [← vec3_eta p, norm_vec3_sq]; rfl
      linarith

lemma cylP_subset_chartCube : s.cylP ⊆ chartCube := fun p hp i ↦ by
  have h12 := coord_abs_le_norm2 (p 1) (p 2)
  fin_cases i
  · exact abs_lt.mp (lt_of_le_of_lt hp.1 (by linarith [s.hr₁OutP]))
  · exact abs_lt.mp (lt_of_le_of_lt (h12.1.trans hp.2) (by linarith [s.hr₂OutP]))
  · exact abs_lt.mp (lt_of_le_of_lt (h12.2.trans hp.2) (by linarith [s.hr₂OutP]))

lemma cylQ_subset_chartCube : s.cylQ ⊆ chartCube := fun p hp i ↦ by
  have h02 := coord_abs_le_norm2 (p 0) (p 2)
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  fin_cases i
  · exact abs_lt.mp (lt_of_le_of_lt (h02.1.trans hp.2) (by linarith [s.hr₂OutQ]))
  · exact abs_lt.mp (lt_of_le_of_lt hp.1 (by linarith [s.hr₁OutQ]))
  · exact abs_lt.mp (lt_of_le_of_lt (h02.2.trans hp.2) (by linarith [s.hr₂OutQ]))

lemma ballX_subset_chartCube : s.ballX ⊆ chartCube :=
  ball_subset_chartCube_of_unit (fun i ↦ by fin_cases i <;> simp)
    (lt_trans s.hρ_lt_P (by linarith [s.r₁InP_pos, s.hr₁P]))

lemma ballY_subset_chartCube : s.ballY ⊆ chartCube :=
  ball_subset_chartCube_of_unit (fun i ↦ by fin_cases i <;> simp)
    (lt_trans s.hρ_lt_P (by linarith [s.r₁InP_pos, s.hr₁P]))

lemma disjoint_cylP_ballX : Disjoint s.cylP s.ballX := Set.disjoint_left.mpr fun p hpC hpB ↦ by
  have h0 : |p 0 - 1| ≤ s.ρ := by
    simpa only [PiLp.sub_apply, ptXTilde_zero] using
      (coord_abs_le_norm3 (p - ptXTilde) 0).trans (mem_closedBall_iff_norm.mp hpB)
  have hp0 : 1 - s.ρ ≤ |p 0| := le_trans (by linarith [(abs_le.mp h0).1]) (le_abs_self (p 0))
  linarith [hpC.1, s.hρ_lt_P, s.hr₁OutP]

lemma disjoint_cylQ_ballY : Disjoint s.cylQ s.ballY := Set.disjoint_left.mpr fun p hpC hpB ↦ by
  have hdist : ‖vec2 (p 0) (p 2) - vec2 1 1‖ ≤ s.ρ := by
    simpa only [ptYTilde_zero, ptYTilde_two] using
      (norm_vec2_sub_le_norm3 p ptYTilde).trans (mem_closedBall_iff_norm.mp hpB)
  have hnorm11 : ‖vec2 1 1‖ = Real.sqrt 2 := by rw [norm_vec2]; norm_num
  have htri : ‖vec2 1 1‖ ≤ ‖vec2 (p 0) (p 2)‖ + ‖vec2 1 1 - vec2 (p 0) (p 2)‖ := by
    simpa [add_sub_cancel] using norm_add_le (vec2 (p 0) (p 2)) (vec2 1 1 - vec2 (p 0) (p 2))
  rw [hnorm11, norm_sub_rev] at htri; linarith [hpC.2, s.hρ_lt_Q, s.hr₂OutQ]

private lemma isCompact_ballX : IsCompact s.ballX := isCompact_closedBall ptXTilde s.ρ
private lemma isCompact_ballY : IsCompact s.ballY := isCompact_closedBall ptYTilde s.ρ
private lemma cylP_target : s.cylP ⊆ c.chartP.target :=
  c.chartP_target.symm ▸ s.cylP_subset_chartCube
private lemma cylQ_target : s.cylQ ⊆ c.chartQ.target :=
  c.chartQ_target.symm ▸ s.cylQ_subset_chartCube
private lemma ballX_target : s.ballX ⊆ c.chartP.target :=
  c.chartP_target.symm ▸ s.ballX_subset_chartCube
private lemma ballY_target : s.ballY ⊆ c.chartQ.target :=
  c.chartQ_target.symm ▸ s.ballY_subset_chartCube

private lemma rotCylP_out (α : ℝ) : ∀ p ∉ s.cylP,
    rotCylPDiffeo s.r₁InP s.r₁OutP s.r₂InP s.r₂OutP s.r₁InP_pos s.hr₁P s.r₂InP_pos s.hr₂P α p =
      p := fun p hp ↦ by
  have hor : s.r₁OutP ≤ |p 0| ∨ s.r₂OutP ≤ ‖vec2 (p 1) (p 2)‖ := by
    by_contra h; push Not at h; exact hp ⟨h.1.le, h.2.le⟩
  change rotX (α * cylBumpP _ _ _ _ _ _ _ _ p) p = p; simp [cylBumpP_eq_zero hor]

private lemma rotCylQ_out (β : ℝ) : ∀ p ∉ s.cylQ,
    rotCylQDiffeo s.r₂InQ s.r₂OutQ s.r₁InQ s.r₁OutQ s.r₂InQ_pos s.hr₂Q s.r₁InQ_pos s.hr₁Q β p =
      p := fun p hp ↦ by
  have hor : s.r₂OutQ ≤ ‖vec2 (p 0) (p 2)‖ ∨ s.r₁OutQ ≤ |p 1| := by
    by_contra h; push Not at h; exact hp ⟨h.2.le, h.1.le⟩
  change rotY (β * cylBumpQ _ _ _ _ _ _ _ _ p) p = p; simp [cylBumpQ_eq_zero hor]

private lemma scaleP_out (δ : ℝ) : ∀ p ∉ s.cylP, s.scaleP δ p = p := fun p hp ↦
  s.hscaleP_out δ p (by by_contra h; push Not at h; exact hp ⟨h.1.le, h.2.le⟩)
private lemma transX_out (ν : E3) : ∀ p ∉ s.ballX, s.transX ν p = p :=
  fun p hp ↦ s.htransX_out ν p (fun h ↦ hp (ball_subset_closedBall h))
private lemma transY_out (μ : E3) : ∀ p ∉ s.ballY, s.transY μ p = p :=
  fun p hp ↦ s.htransY_out μ p (fun h ↦ hp (ball_subset_closedBall h))

/-- Global `P`-rotating perturbation `Γ^P_α` supported in `chartP⁻¹(cylP)`. -/
noncomputable def gammaP (α : ℝ) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  diffeoThroughChart c.chartP c.chartP_mem s.cylP s.isCompact_cylP s.cylP_target
    (rotCylPDiffeo s.r₁InP s.r₁OutP s.r₂InP s.r₂OutP s.r₁InP_pos s.hr₁P s.r₂InP_pos s.hr₂P α)
    (s.rotCylP_out α)

/-- Global `Q`-rotating perturbation `Γ^Q_β` supported in `chartQ⁻¹(cylQ)`. -/
noncomputable def gammaQ (β : ℝ) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  diffeoThroughChart c.chartQ c.chartQ_mem s.cylQ s.isCompact_cylQ s.cylQ_target
    (rotCylQDiffeo s.r₂InQ s.r₂OutQ s.r₁InQ s.r₁OutQ s.r₂InQ_pos s.hr₂Q s.r₁InQ_pos s.hr₁Q β)
    (s.rotCylQ_out β)

/-- Global quasi-transverse translation perturbation `Γ^qt_ν` supported in `chartP⁻¹(ballX)`. -/
noncomputable def gammaQt (ν : E3) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  diffeoThroughChart c.chartP c.chartP_mem s.ballX s.isCompact_ballX s.ballX_target
    (s.transX ν) (s.transX_out ν)

/-- Global heterodimensional tangency translation perturbation `Γ^ht_μ` in `chartQ⁻¹(ballY)`. -/
noncomputable def gammaHt (μ : E3) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  diffeoThroughChart c.chartQ c.chartQ_mem s.ballY s.isCompact_ballY s.ballY_target
    (s.transY μ) (s.transY_out μ)

/-- Global `P`-radial scaling perturbation `Γ^{P,scale}_δ` supported in `chartP⁻¹(cylP)`. -/
noncomputable def gammaScaleP (δ : ℝ) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  diffeoThroughChart c.chartP c.chartP_mem s.cylP s.isCompact_cylP s.cylP_target
    (s.scaleP δ) (s.scaleP_out δ)

private lemma gammaP_eq_self (α : ℝ) {z : M} (hz : z ∉ c.chartP.symm '' s.cylP) :
    s.gammaP α z = z := diffeoThroughChart_eq_self hz
private lemma gammaQ_eq_self (β : ℝ) {z : M} (hz : z ∉ c.chartQ.symm '' s.cylQ) :
    s.gammaQ β z = z := diffeoThroughChart_eq_self hz
private lemma gammaQt_eq_self (ν : E3) {z : M} (hz : z ∉ c.chartP.symm '' s.ballX) :
    s.gammaQt ν z = z := diffeoThroughChart_eq_self hz
private lemma gammaHt_eq_self (μ : E3) {z : M} (hz : z ∉ c.chartQ.symm '' s.ballY) :
    s.gammaHt μ z = z := diffeoThroughChart_eq_self hz
private lemma gammaScaleP_eq_self (δ : ℝ) {z : M} (hz : z ∉ c.chartP.symm '' s.cylP) :
    s.gammaScaleP δ z = z := diffeoThroughChart_eq_self hz

@[simp] lemma gammaP_zero : s.gammaP 0 = 1 :=
  (diffeoThroughChart_refl (Diffeomorph.ext fun p ↦ by
    change rotX (0 * cylBumpP _ _ _ _ _ _ _ _ p) p = p; simp)).trans Diffeomorph.one_def.symm
@[simp] lemma gammaQ_zero : s.gammaQ 0 = 1 :=
  (diffeoThroughChart_refl (Diffeomorph.ext fun p ↦ by
    change rotY (0 * cylBumpQ _ _ _ _ _ _ _ _ p) p = p; simp)).trans Diffeomorph.one_def.symm
@[simp] lemma gammaQt_zero : s.gammaQt 0 = 1 :=
  (diffeoThroughChart_refl s.htransX_zero).trans Diffeomorph.one_def.symm
@[simp] lemma gammaHt_zero : s.gammaHt 0 = 1 :=
  (diffeoThroughChart_refl s.htransY_zero).trans Diffeomorph.one_def.symm
@[simp] lemma gammaScaleP_zero : s.gammaScaleP 0 = 1 :=
  (diffeoThroughChart_refl s.hscaleP_zero).trans Diffeomorph.one_def.symm

lemma continuous_gammaP : Continuous s.gammaP :=
  continuous_diffeoThroughChart_weakWhitney c.chartP_mem s.isCompact_cylP s.cylP_target _
    (contDiff_rotX_loc (contDiff_fst.mul
      ((contDiff_cylBumpP s.r₁InP_pos s.hr₁P s.r₂InP_pos s.hr₂P).comp contDiff_snd)) contDiff_snd)
    s.rotCylP_out

lemma continuous_gammaQ : Continuous s.gammaQ :=
  continuous_diffeoThroughChart_weakWhitney c.chartQ_mem s.isCompact_cylQ s.cylQ_target _
    (contDiff_rotY_loc (contDiff_fst.mul
      ((contDiff_cylBumpQ s.r₂InQ_pos s.hr₂Q s.r₁InQ_pos s.hr₁Q).comp contDiff_snd)) contDiff_snd)
    s.rotCylQ_out

lemma continuous_gammaQt : Continuous s.gammaQt :=
  continuous_diffeoThroughChart_weakWhitney c.chartP_mem s.isCompact_ballX s.ballX_target
    _ s.htransX_cd s.transX_out

lemma continuous_gammaHt : Continuous s.gammaHt :=
  continuous_diffeoThroughChart_weakWhitney c.chartQ_mem s.isCompact_ballY s.ballY_target
    _ s.htransY_cd s.transY_out

lemma continuous_gammaScaleP : Continuous s.gammaScaleP :=
  continuous_diffeoThroughChart_weakWhitney c.chartP_mem s.isCompact_cylP s.cylP_target
    _ s.hscaleP_cd s.scaleP_out

/-- Section 5 eight-parameter unfolding family `f_{ῡ} = Γ_{ῡ} ∘ f`. -/
noncomputable def unfoldingFamily (v : E8) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  s.gammaP (paramAlpha v) * s.gammaQ (paramBeta v) * s.gammaQt (paramNu v) *
    s.gammaHt (paramMu v) * f

/-- Radially scaled eight-parameter unfolding family using `paramScale v` and `paramMuYZ v`. -/
noncomputable def unfoldingFamilyScaled (v : E8) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  s.gammaScaleP (paramScale v) * s.gammaP (paramAlpha v) * s.gammaQ (paramBeta v) *
    s.gammaQt (paramNu v) * s.gammaHt (paramMuYZ v) * f

lemma unfoldingFamily_def (v : E8) :
    s.unfoldingFamily v = s.gammaP (paramAlpha v) * s.gammaQ (paramBeta v) *
      s.gammaQt (paramNu v) * s.gammaHt (paramMu v) * f := by rfl

lemma unfoldingFamilyScaled_def (v : E8) :
    s.unfoldingFamilyScaled v = s.gammaScaleP (paramScale v) * s.gammaP (paramAlpha v) *
      s.gammaQ (paramBeta v) * s.gammaQt (paramNu v) * s.gammaHt (paramMuYZ v) * f := by rfl

@[simp] lemma unfoldingFamily_zero : s.unfoldingFamily 0 = f := by simp [unfoldingFamily]
@[simp] lemma unfoldingFamilyScaled_zero : s.unfoldingFamilyScaled 0 = f := by
  simp [unfoldingFamilyScaled]

theorem continuous_unfoldingFamily : Continuous s.unfoldingFamily := by
  have : ContinuousMul (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) := Diffeomorph.continuousMul
  exact ((((s.continuous_gammaP.comp contDiff_paramAlpha.continuous).mul
    (s.continuous_gammaQ.comp contDiff_paramBeta.continuous)).mul
    (s.continuous_gammaQt.comp contDiff_paramNu.continuous)).mul
    (s.continuous_gammaHt.comp contDiff_paramMu.continuous)).mul continuous_const

theorem continuous_unfoldingFamilyScaled : Continuous s.unfoldingFamilyScaled := by
  have : ContinuousMul (M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) := Diffeomorph.continuousMul
  exact (((((s.continuous_gammaScaleP.comp contDiff_paramScale.continuous).mul
    (s.continuous_gammaP.comp contDiff_paramAlpha.continuous)).mul
    (s.continuous_gammaQ.comp contDiff_paramBeta.continuous)).mul
    (s.continuous_gammaQt.comp contDiff_paramNu.continuous)).mul
    (s.continuous_gammaHt.comp contDiff_paramMuYZ.continuous)).mul continuous_const

private lemma disjoint_img_cylP_ballX :
    Disjoint (c.chartP.symm '' s.cylP) (c.chartP.symm '' s.ballX) :=
  Set.disjoint_left.mpr fun _ ⟨p, hp, hpeq⟩ ⟨q, hq, hqeq⟩ ↦
    Set.disjoint_left.mp s.disjoint_cylP_ballX hp
      ((c.chartP.symm.injOn (by simpa using s.cylP_target hp) (by simpa using s.ballX_target hq)
        (hpeq.trans hqeq.symm)) ▸ hq)

private lemma disjoint_img_cylQ_ballY :
    Disjoint (c.chartQ.symm '' s.cylQ) (c.chartQ.symm '' s.ballY) :=
  Set.disjoint_left.mpr fun _ ⟨p, hp, hpeq⟩ ⟨q, hq, hqeq⟩ ↦
    Set.disjoint_left.mp s.disjoint_cylQ_ballY hp
      ((c.chartQ.symm.injOn (by simpa using s.cylQ_target hp) (by simpa using s.ballY_target hq)
        (hpeq.trans hqeq.symm)) ▸ hq)

private lemma disjoint_cylP_ballY : Disjoint (c.chartP.symm '' s.cylP) (c.chartQ.symm '' s.ballY) :=
  c.disjoint_charts.mono (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartP.map_target (s.cylP_target hp))
    (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartQ.map_target (s.ballY_target hp))
private lemma disjoint_cylP_cylQ : Disjoint (c.chartP.symm '' s.cylP) (c.chartQ.symm '' s.cylQ) :=
  c.disjoint_charts.mono (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartP.map_target (s.cylP_target hp))
    (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartQ.map_target (s.cylQ_target hp))
private lemma disjoint_ballX_cylQ : Disjoint (c.chartP.symm '' s.ballX) (c.chartQ.symm '' s.cylQ) :=
  c.disjoint_charts.mono (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartP.map_target (s.ballX_target hp))
    (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartQ.map_target (s.cylQ_target hp))
private lemma disjoint_ballX_ballY :
    Disjoint (c.chartP.symm '' s.ballX) (c.chartQ.symm '' s.ballY) :=
  c.disjoint_charts.mono (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartP.map_target (s.ballX_target hp))
    (fun _ ⟨_, hp, h⟩ ↦ h ▸ c.chartQ.map_target (s.ballY_target hp))

private lemma gammaQ_mapsTo (β : ℝ) :
    MapsTo (s.gammaQ β) (c.chartQ.symm '' s.cylQ) (c.chartQ.symm '' s.cylQ) :=
  mapsTo_of_inj_eq_self (φ := ⇑(s.gammaQ β)) (s.gammaQ β).injective (fun _ h ↦ s.gammaQ_eq_self β h)
private lemma gammaQt_mapsTo (ν : E3) :
    MapsTo (s.gammaQt ν) (c.chartP.symm '' s.ballX) (c.chartP.symm '' s.ballX) :=
  mapsTo_of_inj_eq_self (φ := ⇑(s.gammaQt ν)) (s.gammaQt ν).injective
    (fun _ h ↦ s.gammaQt_eq_self ν h)
private lemma gammaHt_mapsTo (μ : E3) :
    MapsTo (s.gammaHt μ) (c.chartQ.symm '' s.ballY) (c.chartQ.symm '' s.ballY) :=
  mapsTo_of_inj_eq_self (φ := ⇑(s.gammaHt μ)) (s.gammaHt μ).injective
    (fun _ h ↦ s.gammaHt_eq_self μ h)

private lemma core_eq_gammaP (α β : ℝ) (ν μ : E3) {z : M} (hz : f z ∈ c.chartP.symm '' s.cylP) :
    (s.gammaP α * s.gammaQ β * s.gammaQt ν * s.gammaHt μ * f) z = s.gammaP α (f z) := by
  simp only [Diffeomorph.mul_apply]
  rw [s.gammaHt_eq_self _ (Set.disjoint_left.mp s.disjoint_cylP_ballY hz),
    s.gammaQt_eq_self _ (Set.disjoint_left.mp s.disjoint_img_cylP_ballX hz),
    s.gammaQ_eq_self _ (Set.disjoint_left.mp s.disjoint_cylP_cylQ hz)]

private lemma core_eq_gammaQ (α β : ℝ) (ν μ : E3) {z : M} (hz : f z ∈ c.chartQ.symm '' s.cylQ) :
    (s.gammaP α * s.gammaQ β * s.gammaQt ν * s.gammaHt μ * f) z = s.gammaQ β (f z) := by
  simp only [Diffeomorph.mul_apply]
  rw [s.gammaHt_eq_self _ (Set.disjoint_left.mp s.disjoint_img_cylQ_ballY hz),
    s.gammaQt_eq_self _ (Set.disjoint_right.mp s.disjoint_ballX_cylQ hz),
    s.gammaP_eq_self _ (Set.disjoint_right.mp s.disjoint_cylP_cylQ (s.gammaQ_mapsTo β hz))]

private lemma core_eq_gammaQt (α β : ℝ) (ν μ : E3) {z : M} (hz : f z ∈ c.chartP.symm '' s.ballX) :
    (s.gammaP α * s.gammaQ β * s.gammaQt ν * s.gammaHt μ * f) z = s.gammaQt ν (f z) := by
  have hQt := s.gammaQt_mapsTo ν hz
  simp only [Diffeomorph.mul_apply]
  rw [s.gammaHt_eq_self _ (Set.disjoint_left.mp s.disjoint_ballX_ballY hz),
    s.gammaQ_eq_self _ (Set.disjoint_left.mp s.disjoint_ballX_cylQ hQt),
    s.gammaP_eq_self _ (Set.disjoint_right.mp s.disjoint_img_cylP_ballX hQt)]

private lemma core_eq_gammaHt (α β : ℝ) (ν μ : E3) {z : M} (hz : f z ∈ c.chartQ.symm '' s.ballY) :
    (s.gammaP α * s.gammaQ β * s.gammaQt ν * s.gammaHt μ * f) z = s.gammaHt μ (f z) := by
  have hHt := s.gammaHt_mapsTo μ hz
  simp only [Diffeomorph.mul_apply]
  rw [s.gammaQt_eq_self _ (Set.disjoint_right.mp s.disjoint_ballX_ballY hHt),
    s.gammaQ_eq_self _ (Set.disjoint_right.mp s.disjoint_img_cylQ_ballY hHt),
    s.gammaP_eq_self _ (Set.disjoint_right.mp s.disjoint_cylP_ballY hHt)]

private lemma core_eq_f (α β : ℝ) (ν μ : E3) {z : M}
    (hP : f z ∉ c.chartP.symm '' s.cylP) (hQ : f z ∉ c.chartQ.symm '' s.cylQ)
    (hX : f z ∉ c.chartP.symm '' s.ballX) (hY : f z ∉ c.chartQ.symm '' s.ballY) :
    (s.gammaP α * s.gammaQ β * s.gammaQt ν * s.gammaHt μ * f) z = f z := by
  simp only [Diffeomorph.mul_apply]
  rw [s.gammaHt_eq_self _ hY, s.gammaQt_eq_self _ hX, s.gammaQ_eq_self _ hQ, s.gammaP_eq_self _ hP]

private lemma scaled_eq_mul (v : E8) (z : M) :
    s.unfoldingFamilyScaled v z = s.gammaScaleP (paramScale v)
      ((s.gammaP (paramAlpha v) * s.gammaQ (paramBeta v) * s.gammaQt (paramNu v) *
        s.gammaHt (paramMuYZ v) * f) z) := by
  simp only [unfoldingFamilyScaled, Diffeomorph.mul_apply]

private lemma rotX_mem_cylP {α : ℝ} {w' : E3} (hx : |w' 0| ≤ s.r₁InP)
    (hyz : ‖vec2 (w' 1) (w' 2)‖ ≤ s.r₂InP) : rotX α w' ∈ s.cylP := by
  refine ⟨by simpa [rotX_apply] using hx.trans s.hr₁P.le, ?_⟩
  have hn : ‖vec2 (rotX α w' 1) (rotX α w' 2)‖ = ‖vec2 (w' 1) (w' 2)‖ := by
    rw [norm_vec2, norm_vec2, rotX_apply]; simp only [vec3_apply_one, vec3_apply_two]
    congr 1; nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α)]
  exact hn ▸ hyz.trans s.hr₂P.le

private lemma rotY_mem_cylQ {β : ℝ} {w' : E3} (hy : |w' 1| ≤ s.r₁InQ)
    (hxz : ‖vec2 (w' 0) (w' 2)‖ ≤ s.r₂InQ) : rotY β w' ∈ s.cylQ := by
  refine ⟨by simpa [rotY_apply] using hy.trans s.hr₁Q.le, ?_⟩
  have hn : ‖vec2 (rotY β w' 0) (rotY β w' 2)‖ = ‖vec2 (w' 0) (w' 2)‖ := by
    rw [norm_vec2, norm_vec2, rotY_apply]; simp only [vec3_apply_zero, vec3_apply_two]
    congr 1; nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * β)]
  exact hn ▸ hxz.trans s.hr₂Q.le

/-- Exact local action inside the inner `P`- and `Q`-cylinders (Remark 5.1). -/
lemma unfoldingFamily_chartP_symm (v : E8) {w : E3} (hw : w ∈ chartCube)
    (hx : |(localLinearP c.lamP c.σP c.φP w) 0| ≤ s.r₁InP)
    (hyz : ‖vec2 ((localLinearP c.lamP c.σP c.φP w) 1)
      ((localLinearP c.lamP c.σP c.φP w) 2)‖ ≤ s.r₂InP) :
    s.unfoldingFamily v (c.chartP.symm w) =
      c.chartP.symm (localLinearP c.lamP c.σP (c.φP + paramAlpha v) w) := by
  let w' := localLinearP c.lamP c.σP c.φP w
  have hw'_cyl : w' ∈ s.cylP := ⟨hx.trans s.hr₁P.le, hyz.trans s.hr₂P.le⟩
  have hf : f (c.chartP.symm w) = c.chartP.symm w' := c.hfP w hw (s.cylP_subset_chartCube hw'_cyl)
  rw [unfoldingFamily, s.core_eq_gammaP _ _ _ _ (hf ▸ ⟨w', hw'_cyl, rfl⟩), hf,
    gammaP, diffeoThroughChart_apply_symm (s.cylP_target hw'_cyl)]
  change c.chartP.symm (rotX (paramAlpha v * cylBumpP _ _ _ _ _ _ _ _ w') w') = _
  rw [cylBumpP_eq_one hx hyz, mul_one, rotX_localLinearP]

lemma unfoldingFamily_chartP (v : E8) {w : E3} (hw : w ∈ chartCube)
    (hx : |(localLinearP c.lamP c.σP c.φP w) 0| ≤ s.r₁InP)
    (hyz : ‖vec2 ((localLinearP c.lamP c.σP c.φP w) 1)
      ((localLinearP c.lamP c.σP c.φP w) 2)‖ ≤ s.r₂InP) :
    c.chartP (s.unfoldingFamily v (c.chartP.symm w)) =
      localLinearP c.lamP c.σP (c.φP + paramAlpha v) w := by
  rw [s.unfoldingFamily_chartP_symm v hw hx hyz, ← rotX_localLinearP]
  exact c.chartP.right_inv (s.cylP_target (s.rotX_mem_cylP hx hyz))

lemma unfoldingFamilyScaled_chartP_symm (v : E8) (hδ : |paramScale v| < s.δScale)
    {w : E3} (hw : w ∈ chartCube)
    (hx : |(localLinearP c.lamP c.σP c.φP w) 0| ≤ s.r₁InP)
    (hyz : ‖vec2 ((localLinearP c.lamP c.σP c.φP w) 1)
      ((localLinearP c.lamP c.σP c.φP w) 2)‖ ≤ s.r₂InP) :
    s.unfoldingFamilyScaled v (c.chartP.symm w) =
      c.chartP.symm
        (localLinearP c.lamP (c.σP * Real.exp (paramScale v)) (c.φP + paramAlpha v) w) := by
  let w' := localLinearP c.lamP c.σP c.φP w
  have hw'_cyl : w' ∈ s.cylP := ⟨hx.trans s.hr₁P.le, hyz.trans s.hr₂P.le⟩
  have hf : f (c.chartP.symm w) = c.chartP.symm w' := c.hfP w hw (s.cylP_subset_chartCube hw'_cyl)
  rw [s.scaled_eq_mul, s.core_eq_gammaP _ _ _ _ (hf ▸ ⟨w', hw'_cyl, rfl⟩), hf,
    gammaP, diffeoThroughChart_apply_symm (s.cylP_target hw'_cyl)]
  have hrot : rotCylPDiffeo s.r₁InP s.r₁OutP s.r₂InP s.r₂OutP s.r₁InP_pos s.hr₁P s.r₂InP_pos s.hr₂P
      (paramAlpha v) w' = rotX (paramAlpha v) w' := by
    change rotX (paramAlpha v * cylBumpP _ _ _ _ _ _ _ _ w') w' = _
    rw [cylBumpP_eq_one hx hyz, mul_one]
  rw [hrot, gammaScaleP, diffeoThroughChart_apply_symm (s.cylP_target (s.rotX_mem_cylP hx hyz)),
    s.hscaleP_in (paramScale v) hδ, cylScaleP_rotX_localLinearP hx hyz]

lemma unfoldingFamilyScaled_chartP (v : E8) (hδ : |paramScale v| < s.δScale)
    {w : E3} (hw : w ∈ chartCube)
    (hx : |(localLinearP c.lamP c.σP c.φP w) 0| ≤ s.r₁InP)
    (hyz : ‖vec2 ((localLinearP c.lamP c.σP c.φP w) 1)
      ((localLinearP c.lamP c.σP c.φP w) 2)‖ ≤ s.r₂InP) :
    c.chartP (s.unfoldingFamilyScaled v (c.chartP.symm w)) =
      localLinearP c.lamP (c.σP * Real.exp (paramScale v)) (c.φP + paramAlpha v) w := by
  rw [s.unfoldingFamilyScaled_chartP_symm v hδ hw hx hyz]
  have hmaps := mapsTo_of_inj_eq_self (φ := ⇑(s.scaleP (paramScale v)))
    (s.scaleP (paramScale v)).injective (s.scaleP_out (paramScale v))
    (s.rotX_mem_cylP (α := paramAlpha v) hx hyz)
  rw [s.hscaleP_in (paramScale v) hδ, cylScaleP_rotX_localLinearP hx hyz] at hmaps
  exact c.chartP.right_inv (s.cylP_target hmaps)

lemma unfoldingFamily_chartQ_symm (v : E8) {w : E3} (hw : w ∈ chartCube)
    (hy : |(localLinearQ c.lamQ c.σQ c.φQ w) 1| ≤ s.r₁InQ)
    (hxz : ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ w) 0)
      ((localLinearQ c.lamQ c.σQ c.φQ w) 2)‖ ≤ s.r₂InQ) :
    s.unfoldingFamily v (c.chartQ.symm w) =
      c.chartQ.symm (localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v) w) := by
  let w' := localLinearQ c.lamQ c.σQ c.φQ w
  have hw'_cyl : w' ∈ s.cylQ := ⟨hy.trans s.hr₁Q.le, hxz.trans s.hr₂Q.le⟩
  have hf : f (c.chartQ.symm w) = c.chartQ.symm w' := c.hfQ w hw (s.cylQ_subset_chartCube hw'_cyl)
  rw [unfoldingFamily, s.core_eq_gammaQ _ _ _ _ (hf ▸ ⟨w', hw'_cyl, rfl⟩), hf,
    gammaQ, diffeoThroughChart_apply_symm (s.cylQ_target hw'_cyl)]
  change c.chartQ.symm (rotY (paramBeta v * cylBumpQ _ _ _ _ _ _ _ _ w') w') = _
  rw [cylBumpQ_eq_one hxz hy, mul_one, rotY_localLinearQ]

lemma unfoldingFamilyScaled_chartQ_symm (v : E8) {w : E3} (hw : w ∈ chartCube)
    (hy : |(localLinearQ c.lamQ c.σQ c.φQ w) 1| ≤ s.r₁InQ)
    (hxz : ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ w) 0)
      ((localLinearQ c.lamQ c.σQ c.φQ w) 2)‖ ≤ s.r₂InQ) :
    s.unfoldingFamilyScaled v (c.chartQ.symm w) =
      c.chartQ.symm (localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v) w) := by
  let w' := localLinearQ c.lamQ c.σQ c.φQ w
  have hw'_cyl : w' ∈ s.cylQ := ⟨hy.trans s.hr₁Q.le, hxz.trans s.hr₂Q.le⟩
  have hf : f (c.chartQ.symm w) = c.chartQ.symm w' := c.hfQ w hw (s.cylQ_subset_chartCube hw'_cyl)
  have hz : f (c.chartQ.symm w) ∈ c.chartQ.symm '' s.cylQ := hf ▸ ⟨w', hw'_cyl, rfl⟩
  rw [s.scaled_eq_mul, s.core_eq_gammaQ _ _ _ _ hz,
    s.gammaScaleP_eq_self _ (Set.disjoint_right.mp s.disjoint_cylP_cylQ (s.gammaQ_mapsTo _ hz)),
    ← s.core_eq_gammaQ (paramAlpha v) (paramBeta v) (paramNu v) (paramMu v) hz]
  exact s.unfoldingFamily_chartQ_symm v hw hy hxz

lemma unfoldingFamily_chartQ (v : E8) {w : E3} (hw : w ∈ chartCube)
    (hy : |(localLinearQ c.lamQ c.σQ c.φQ w) 1| ≤ s.r₁InQ)
    (hxz : ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ w) 0)
      ((localLinearQ c.lamQ c.σQ c.φQ w) 2)‖ ≤ s.r₂InQ) :
    c.chartQ (s.unfoldingFamily v (c.chartQ.symm w)) =
      localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v) w := by
  rw [s.unfoldingFamily_chartQ_symm v hw hy hxz, ← rotY_localLinearQ]
  exact c.chartQ.right_inv (s.cylQ_target (s.rotY_mem_cylQ hy hxz))

lemma unfoldingFamilyScaled_chartQ (v : E8) {w : E3} (hw : w ∈ chartCube)
    (hy : |(localLinearQ c.lamQ c.σQ c.φQ w) 1| ≤ s.r₁InQ)
    (hxz : ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ w) 0)
      ((localLinearQ c.lamQ c.σQ c.φQ w) 2)‖ ≤ s.r₂InQ) :
    c.chartQ (s.unfoldingFamilyScaled v (c.chartQ.symm w)) =
      localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v) w := by
  rw [s.unfoldingFamilyScaled_chartQ_symm v hw hy hxz, ← s.unfoldingFamily_chartQ_symm v hw hy hxz]
  exact s.unfoldingFamily_chartQ v hw hy hxz

private lemma norm_vec2_zero : ‖vec2 0 0‖ = 0 := by rw [norm_vec2]; simp

/-- Fixed points `P` and `Q` persist across both unfolding families (Remark 5.1). -/
lemma unfoldingFamily_P (v : E8) : s.unfoldingFamily v c.P = c.P := by
  have hP0 : c.chartP.symm 0 = c.P := by rw [← c.chartP_P, c.chartP.left_inv c.P_mem]
  simpa [hP0] using s.unfoldingFamily_chartP_symm v zero_mem_chartCube
    (by simp [s.r₁InP_pos.le]) (by simp [norm_vec2_zero, s.r₂InP_pos.le])

lemma unfoldingFamily_Q (v : E8) : s.unfoldingFamily v c.Q = c.Q := by
  have hQ0 : c.chartQ.symm 0 = c.Q := by rw [← c.chartQ_Q, c.chartQ.left_inv c.Q_mem]
  simpa [hQ0] using s.unfoldingFamily_chartQ_symm v zero_mem_chartCube
    (by simp [s.r₁InQ_pos.le]) (by simp [norm_vec2_zero, s.r₂InQ_pos.le])

lemma unfoldingFamilyScaled_P (v : E8) (hδ : |paramScale v| < s.δScale) :
    s.unfoldingFamilyScaled v c.P = c.P := by
  have hP0 : c.chartP.symm 0 = c.P := by rw [← c.chartP_P, c.chartP.left_inv c.P_mem]
  simpa [hP0] using s.unfoldingFamilyScaled_chartP_symm v hδ zero_mem_chartCube
    (by simp [s.r₁InP_pos.le]) (by simp [norm_vec2_zero, s.r₂InP_pos.le])

lemma unfoldingFamilyScaled_Q (v : E8) : s.unfoldingFamilyScaled v c.Q = c.Q := by
  have hQ0 : c.chartQ.symm 0 = c.Q := by rw [← c.chartQ_Q, c.chartQ.left_inv c.Q_mem]
  simpa [hQ0] using s.unfoldingFamilyScaled_chartQ_symm v zero_mem_chartCube
    (by simp [s.r₁InQ_pos.le]) (by simp [norm_vec2_zero, s.r₂InQ_pos.le])

/-- Exact `m`-th and `n`-th iterate formulas near `P` and `Q` (Remark 6.6). -/
lemma unfoldingFamily_iterate_chartP (v : E8) (m : ℕ) {w : E3}
    (hstay : ∀ j < m,
      (localLinearP c.lamP c.σP (c.φP + paramAlpha v))^[j] w ∈ chartCube ∧
      |(localLinearP c.lamP c.σP c.φP
        ((localLinearP c.lamP c.σP (c.φP + paramAlpha v))^[j] w)) 0| ≤ s.r₁InP ∧
      ‖vec2 ((localLinearP c.lamP c.σP c.φP
        ((localLinearP c.lamP c.σP (c.φP + paramAlpha v))^[j] w)) 1)
        ((localLinearP c.lamP c.σP c.φP
          ((localLinearP c.lamP c.σP (c.φP + paramAlpha v))^[j] w)) 2)‖ ≤ s.r₂InP) :
    (s.unfoldingFamily v)^[m] (c.chartP.symm w) =
      c.chartP.symm ((localLinearP c.lamP c.σP (c.φP + paramAlpha v))^[m] w) :=
  iterate_chart_step (fun u ↦ u ∈ chartCube ∧ |(localLinearP c.lamP c.σP c.φP u) 0| ≤ s.r₁InP ∧
      ‖vec2 ((localLinearP c.lamP c.σP c.φP u) 1) ((localLinearP c.lamP c.σP c.φP u) 2)‖ ≤ s.r₂InP)
    (fun _ h ↦ s.unfoldingFamily_chartP_symm v h.1 h.2.1 h.2.2) m hstay

lemma unfoldingFamilyScaled_iterate_chartP (v : E8) (hδ : |paramScale v| < s.δScale)
    (m : ℕ) {w : E3}
    (hstay : ∀ j < m,
      (localLinearP c.lamP (c.σP * Real.exp (paramScale v))
        (c.φP + paramAlpha v))^[j] w ∈ chartCube ∧
      |(localLinearP c.lamP c.σP c.φP
        ((localLinearP c.lamP (c.σP * Real.exp (paramScale v))
          (c.φP + paramAlpha v))^[j] w)) 0| ≤ s.r₁InP ∧
      ‖vec2 ((localLinearP c.lamP c.σP c.φP
        ((localLinearP c.lamP (c.σP * Real.exp (paramScale v))
          (c.φP + paramAlpha v))^[j] w)) 1)
        ((localLinearP c.lamP c.σP c.φP
          ((localLinearP c.lamP (c.σP * Real.exp (paramScale v))
            (c.φP + paramAlpha v))^[j] w)) 2)‖ ≤ s.r₂InP) :
    (s.unfoldingFamilyScaled v)^[m] (c.chartP.symm w) =
      c.chartP.symm
        ((localLinearP c.lamP (c.σP * Real.exp (paramScale v)) (c.φP + paramAlpha v))^[m] w) :=
  iterate_chart_step (fun u ↦ u ∈ chartCube ∧ |(localLinearP c.lamP c.σP c.φP u) 0| ≤ s.r₁InP ∧
      ‖vec2 ((localLinearP c.lamP c.σP c.φP u) 1) ((localLinearP c.lamP c.σP c.φP u) 2)‖ ≤ s.r₂InP)
    (fun _ h ↦ s.unfoldingFamilyScaled_chartP_symm v hδ h.1 h.2.1 h.2.2) m hstay

lemma unfoldingFamily_iterate_chartQ (v : E8) (n : ℕ) {w : E3}
    (hstay : ∀ j < n,
      (localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w ∈ chartCube ∧
      |(localLinearQ c.lamQ c.σQ c.φQ
        ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w)) 1| ≤ s.r₁InQ ∧
      ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ
        ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w)) 0)
        ((localLinearQ c.lamQ c.σQ c.φQ
          ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w)) 2)‖ ≤ s.r₂InQ) :
    (s.unfoldingFamily v)^[n] (c.chartQ.symm w) =
      c.chartQ.symm ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[n] w) :=
  iterate_chart_step (fun u ↦ u ∈ chartCube ∧ |(localLinearQ c.lamQ c.σQ c.φQ u) 1| ≤ s.r₁InQ ∧
      ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ u) 0) ((localLinearQ c.lamQ c.σQ c.φQ u) 2)‖ ≤ s.r₂InQ)
    (fun _ h ↦ s.unfoldingFamily_chartQ_symm v h.1 h.2.1 h.2.2) n hstay

lemma unfoldingFamilyScaled_iterate_chartQ (v : E8) (n : ℕ) {w : E3}
    (hstay : ∀ j < n,
      (localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w ∈ chartCube ∧
      |(localLinearQ c.lamQ c.σQ c.φQ
        ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w)) 1| ≤ s.r₁InQ ∧
      ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ
        ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w)) 0)
        ((localLinearQ c.lamQ c.σQ c.φQ
          ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[j] w)) 2)‖ ≤ s.r₂InQ) :
    (s.unfoldingFamilyScaled v)^[n] (c.chartQ.symm w) =
      c.chartQ.symm ((localLinearQ c.lamQ c.σQ (c.φQ + paramBeta v))^[n] w) :=
  iterate_chart_step (fun u ↦ u ∈ chartCube ∧ |(localLinearQ c.lamQ c.σQ c.φQ u) 1| ≤ s.r₁InQ ∧
      ‖vec2 ((localLinearQ c.lamQ c.σQ c.φQ u) 0) ((localLinearQ c.lamQ c.σQ c.φQ u) 2)‖ ≤ s.r₂InQ)
    (fun _ h ↦ s.unfoldingFamilyScaled_chartQ_symm v h.1 h.2.1 h.2.2) n hstay

private noncomputable def allSupports : Set M :=
  (c.chartP.symm '' s.cylP) ∪ (c.chartQ.symm '' s.cylQ) ∪
    (c.chartP.symm '' s.ballX) ∪ (c.chartQ.symm '' s.ballY)

private lemma isClosed_allSupports : IsClosed s.allSupports :=
  (((s.isCompact_cylP.image_of_continuousOn
      (c.chartP.continuousOn_symm.mono s.cylP_target)).isClosed.union
    (s.isCompact_cylQ.image_of_continuousOn
      (c.chartQ.continuousOn_symm.mono s.cylQ_target)).isClosed).union
    (s.isCompact_ballX.image_of_continuousOn
      (c.chartP.continuousOn_symm.mono s.ballX_target)).isClosed).union
    (s.isCompact_ballY.image_of_continuousOn
      (c.chartQ.continuousOn_symm.mono s.ballY_target)).isClosed

private lemma eq_f_of_notMem_allSupports (v : E8) {z : M} (hz : f z ∉ s.allSupports) :
    s.unfoldingFamily v z = f z ∧ s.unfoldingFamilyScaled v z = f z := by
  simp only [allSupports, mem_union, not_or] at hz
  have h1 := s.core_eq_f (paramAlpha v) (paramBeta v) (paramNu v) (paramMu v)
    hz.1.1.1 hz.1.1.2 hz.1.2 hz.2
  have h2 := s.core_eq_f (paramAlpha v) (paramBeta v) (paramNu v) (paramMuYZ v)
    hz.1.1.1 hz.1.1.2 hz.1.2 hz.2
  exact ⟨h1, by rw [s.scaled_eq_mul, h2, s.gammaScaleP_eq_self _ hz.1.1.1]⟩

private lemma iter_X_notMem_allSupports {j : ℕ} (hj1 : 0 < j) (hj2 : j < c.N₁) :
    f^[j] c.pointX ∉ s.allSupports := by
  have hnotP := c.hFirstHitP j hj1 hj2
  have h2 : f^[j] c.pointX ∉ c.chartQ.symm '' s.cylQ := fun ⟨p, hp, hpeq⟩ ↦ by
    have hm : f^[j] c.pointX ∈ c.chartQ.source := hpeq ▸ c.chartQ.map_target (s.cylQ_target hp)
    have hch : c.chartQ (f^[j] c.pointX) = p := by
      rw [← hpeq, c.chartQ.right_inv (s.cylQ_target hp)]
    linarith [hch ▸ s.hAvoidQ j hj1 hj2 hm, hp.1]
  simp only [allSupports, mem_union, not_or]
  exact ⟨⟨⟨fun ⟨p, hp, h⟩ ↦ hnotP (h ▸ c.chartP.map_target (s.cylP_target hp)), h2⟩,
    fun ⟨p, hp, h⟩ ↦ hnotP (h ▸ c.chartP.map_target (s.ballX_target hp))⟩, s.hAvoidBallY j hj1 hj2⟩

private lemma iter_Y_notMem_allSupports {j : ℕ} (hj1 : 0 < j) (hj2 : j < c.N₂) :
    f^[j] c.pointY ∉ s.allSupports := by
  have hnotQ := c.hFirstHitQ j hj1 hj2
  have h1 : f^[j] c.pointY ∉ c.chartP.symm '' s.cylP := fun ⟨p, hp, hpeq⟩ ↦ by
    have hm : f^[j] c.pointY ∈ c.chartP.source := hpeq ▸ c.chartP.map_target (s.cylP_target hp)
    have hch : c.chartP (f^[j] c.pointY) = p := by
      rw [← hpeq, c.chartP.right_inv (s.cylP_target hp)]
    linarith [hch ▸ s.hAvoidP j hj1 hj2 hm, hp.2]
  simp only [allSupports, mem_union, not_or]
  exact ⟨⟨⟨h1, fun ⟨p, hp, h⟩ ↦ hnotQ (h ▸ c.chartQ.map_target (s.cylQ_target hp))⟩,
    s.hAvoidBallX j hj1 hj2⟩, fun ⟨p, hp, h⟩ ↦ hnotQ (h ▸ c.chartQ.map_target (s.ballY_target hp))⟩

private lemma exists_nhds_avoid_and_hit {e₁ e₂ : OpenPartialHomeomorph M E3} {pt₁ pt₂ : E3}
    {N : ℕ} {U : Set E3} (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U)
    (hU_sub : ∀ w ∈ U, w + pt₁ ∈ e₁.target)
    (hTrans : ∀ w ∈ U, f^[N] (e₁.symm (w + pt₁)) ∈ e₂.source)
    (hHit : e₂ (f^[N] (e₁.symm pt₁)) = pt₂)
    (hAvoid : ∀ j, 0 < j → j < N → f^[j] (e₁.symm pt₁) ∉ s.allSupports) :
    ∃ V ⊆ U, IsOpen V ∧ (0 : E3) ∈ V ∧
      ∀ w ∈ V, e₂ (f^[N] (e₁.symm (w + pt₁))) ∈ ball pt₂ (s.ρ / 2) ∧
        ∀ j, 0 < j → j < N → f^[j] (e₁.symm (w + pt₁)) ∉ s.allSupports := by
  have hbase : ContinuousOn (fun w : E3 ↦ e₁.symm (w + pt₁)) U :=
    e₁.continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn hU_sub
  let V₁ : Set E3 := U ∩ (fun w ↦ e₂ (f^[N] (e₁.symm (w + pt₁)))) ⁻¹' ball pt₂ (s.ρ / 2)
  have hV₁ : IsOpen V₁ :=
    (e₂.continuousOn.comp ((f.continuous.iterate N).comp_continuousOn hbase)
      hTrans).isOpen_inter_preimage hU_open isOpen_ball
  let V₂ : Set E3 :=
    ⋂ j ∈ Finset.Ioo 0 N, U ∩ (fun w ↦ f^[j] (e₁.symm (w + pt₁))) ⁻¹' s.allSupportsᶜ
  have hV₂ : IsOpen V₂ := isOpen_biInter_finset fun j _ ↦
    ((f.continuous.iterate j).comp_continuousOn hbase).isOpen_inter_preimage hU_open
      s.isClosed_allSupports.isOpen_compl
  refine ⟨V₁ ∩ V₂, fun _ hw ↦ hw.1.1, hV₁.inter hV₂, ?_, fun w hw ↦ ⟨hw.1.2, fun j hj1 hj2 ↦ ?_⟩⟩
  · refine ⟨⟨hU_zero, ?_⟩, ?_⟩
    · change e₂ (f^[N] (e₁.symm (0 + pt₁))) ∈ ball pt₂ (s.ρ / 2)
      rw [zero_add, hHit]; exact mem_ball_self (by positivity [s.hρ_pos])
    · simp only [V₂, mem_iInter, Finset.mem_Ioo, mem_inter_iff, mem_preimage, mem_compl_iff]
      exact fun j hj ↦ ⟨hU_zero, by rw [zero_add]; exact hAvoid j hj.1 hj.2⟩
  · have hm := hw.2
    simp only [V₂, mem_iInter, Finset.mem_Ioo, mem_inter_iff, mem_preimage, mem_compl_iff] at hm
    exact (hm j ⟨hj1, hj2⟩).2

/-- Exact semi-local transition formula near `X` for both unfolding families (Remark 5.1). -/
theorem exists_nhds_transitionX :
    ∃ VX ⊆ c.UX, IsOpen VX ∧ (0 : E3) ∈ VX ∧
      (∀ v, ‖paramNu v‖ < s.δX → ∀ w ∈ VX,
        (s.unfoldingFamily v)^[c.N₁] (c.chartQ.symm (w + ptX)) ∈ c.chartP.source ∧
        c.chartP ((s.unfoldingFamily v)^[c.N₁] (c.chartQ.symm (w + ptX))) =
          c.chartP (f^[c.N₁] (c.chartQ.symm (w + ptX))) + paramNu v) ∧
      (∀ v, ‖paramNu v‖ < s.δX → ∀ w ∈ VX,
        (s.unfoldingFamilyScaled v)^[c.N₁] (c.chartQ.symm (w + ptX)) ∈ c.chartP.source ∧
        c.chartP ((s.unfoldingFamilyScaled v)^[c.N₁] (c.chartQ.symm (w + ptX))) =
          c.chartP (f^[c.N₁] (c.chartQ.symm (w + ptX))) + paramNu v) := by
  obtain ⟨VX, hVX_sub, hVX_open, hVX_zero, hVX⟩ := s.exists_nhds_avoid_and_hit c.hUX_open
    c.hUX_zero (fun w hw ↦ c.chartQ_target.symm ▸ c.hUX_sub w hw) (fun w hw ↦ (c.hTrans1 w hw).1)
    (by change c.chartP (f^[c.N₁] c.pointX) = ptXTilde; rw [c.f_iter_N1_X, c.chartP_pointXTilde])
    (fun j h1 h2 ↦ s.iter_X_notMem_allSupports h1 h2)
  have hstep : ∀ (v : E8) (g : M → M), (∀ z, f z ∉ s.allSupports → g z = f z) →
      (∀ z, f z ∈ c.chartP.symm '' s.ballX → g z = s.gammaQt (paramNu v) (f z)) →
      ‖paramNu v‖ < s.δX → ∀ w ∈ VX, g^[c.N₁] (c.chartQ.symm (w + ptX)) ∈ c.chartP.source ∧
        c.chartP (g^[c.N₁] (c.chartQ.symm (w + ptX))) =
          c.chartP (f^[c.N₁] (c.chartQ.symm (w + ptX))) + paramNu v := by
    intro v g hg_out hg_in hv w hw
    let z₀ := c.chartQ.symm (w + ptX)
    have hpre : g^[c.N₁ - 1] z₀ = f^[c.N₁ - 1] z₀ :=
      iterate_eq_of_pre hg_out fun j hj1 hj2 ↦ (hVX w hw).2 j hj1 (by omega)
    have hN' : c.N₁ = (c.N₁ - 1) + 1 := (Nat.sub_add_cancel c.hN₁).symm
    let p := c.chartP (f^[c.N₁] z₀)
    have hp_cb : p ∈ closedBall ptXTilde (s.ρ / 2) := ball_subset_closedBall (hVX w hw).1
    have hp_K : p ∈ s.ballX := closedBall_subset_closedBall (by linarith [s.hρ_pos]) hp_cb
    have hz_eq : f (f^[c.N₁ - 1] z₀) = c.chartP.symm p := by
      rw [← Function.iterate_succ_apply' f (c.N₁ - 1) z₀, Nat.succ_eq_add_one, ← hN']
      exact (c.chartP.left_inv (c.hTrans1 w (hVX_sub hw)).1).symm
    have hlast : g^[c.N₁] z₀ = c.chartP.symm (p + paramNu v) := by
      conv_lhs => rw [hN', Function.iterate_succ_apply', hpre]
      rw [hg_in _ (hz_eq ▸ ⟨p, hp_K, rfl⟩), hz_eq, gammaQt,
        diffeoThroughChart_apply_symm (s.ballX_target hp_K), s.htransX_in _ hv p hp_cb]
    have hmaps := mapsTo_of_inj_eq_self (φ := ⇑(s.transX (paramNu v)))
      (s.transX (paramNu v)).injective (s.transX_out (paramNu v)) hp_K
    rw [s.htransX_in _ hv p hp_cb] at hmaps
    rw [hlast]
    exact ⟨c.chartP.map_target (s.ballX_target hmaps), c.chartP.right_inv (s.ballX_target hmaps)⟩
  refine ⟨VX, hVX_sub, hVX_open, hVX_zero,
    fun v ↦ hstep v (s.unfoldingFamily v) (fun _ h ↦ (s.eq_f_of_notMem_allSupports v h).1)
      (fun _ h ↦ s.core_eq_gammaQt _ _ _ _ h),
    fun v ↦ hstep v (s.unfoldingFamilyScaled v) (fun _ h ↦ (s.eq_f_of_notMem_allSupports v h).2)
      (fun _ h ↦ by
        rw [s.scaled_eq_mul, s.core_eq_gammaQt _ _ _ _ h,
          s.gammaScaleP_eq_self _ (Set.disjoint_right.mp s.disjoint_img_cylP_ballX
            (s.gammaQt_mapsTo _ h))])⟩

/-- Exact semi-local transition formula near `Y` for both unfolding families (Remark 5.1). -/
theorem exists_nhds_transitionY :
    ∃ VY ⊆ c.UY, IsOpen VY ∧ (0 : E3) ∈ VY ∧
      (∀ v, ‖paramMu v‖ < s.δY → ∀ w ∈ VY,
        (s.unfoldingFamily v)^[c.N₂] (c.chartP.symm (w + ptY)) ∈ c.chartQ.source ∧
        c.chartQ ((s.unfoldingFamily v)^[c.N₂] (c.chartP.symm (w + ptY))) =
          c.chartQ (f^[c.N₂] (c.chartP.symm (w + ptY))) + paramMu v) ∧
      (∀ v, ‖paramMuYZ v‖ < s.δY → ∀ w ∈ VY,
        (s.unfoldingFamilyScaled v)^[c.N₂] (c.chartP.symm (w + ptY)) ∈ c.chartQ.source ∧
        c.chartQ ((s.unfoldingFamilyScaled v)^[c.N₂] (c.chartP.symm (w + ptY))) =
          c.chartQ (f^[c.N₂] (c.chartP.symm (w + ptY))) + paramMuYZ v) := by
  obtain ⟨VY, hVY_sub, hVY_open, hVY_zero, hVY⟩ := s.exists_nhds_avoid_and_hit c.hUY_open
    c.hUY_zero (fun w hw ↦ c.chartP_target.symm ▸ c.hUY_sub w hw) (fun w hw ↦ (c.hTrans2 w hw).1)
    (by change c.chartQ (f^[c.N₂] c.pointY) = ptYTilde; rw [c.f_iter_N2_Y, c.chartQ_pointYTilde])
    (fun j h1 h2 ↦ s.iter_Y_notMem_allSupports h1 h2)
  have hstep : ∀ (sh : E3) (g : M → M), (∀ z, f z ∉ s.allSupports → g z = f z) →
      (∀ z, f z ∈ c.chartQ.symm '' s.ballY → g z = s.gammaHt sh (f z)) →
      ‖sh‖ < s.δY → ∀ w ∈ VY, g^[c.N₂] (c.chartP.symm (w + ptY)) ∈ c.chartQ.source ∧
        c.chartQ (g^[c.N₂] (c.chartP.symm (w + ptY))) =
          c.chartQ (f^[c.N₂] (c.chartP.symm (w + ptY))) + sh := by
    intro sh g hg_out hg_in hv w hw
    let z₀ := c.chartP.symm (w + ptY)
    have hpre : g^[c.N₂ - 1] z₀ = f^[c.N₂ - 1] z₀ :=
      iterate_eq_of_pre hg_out fun j hj1 hj2 ↦ (hVY w hw).2 j hj1 (by omega)
    have hN' : c.N₂ = (c.N₂ - 1) + 1 := (Nat.sub_add_cancel c.hN₂).symm
    let p := c.chartQ (f^[c.N₂] z₀)
    have hp_cb : p ∈ closedBall ptYTilde (s.ρ / 2) := ball_subset_closedBall (hVY w hw).1
    have hp_K : p ∈ s.ballY := closedBall_subset_closedBall (by linarith [s.hρ_pos]) hp_cb
    have hz_eq : f (f^[c.N₂ - 1] z₀) = c.chartQ.symm p := by
      rw [← Function.iterate_succ_apply' f (c.N₂ - 1) z₀, Nat.succ_eq_add_one, ← hN']
      exact (c.chartQ.left_inv (c.hTrans2 w (hVY_sub hw)).1).symm
    have hlast : g^[c.N₂] z₀ = c.chartQ.symm (p + sh) := by
      conv_lhs => rw [hN', Function.iterate_succ_apply', hpre]
      rw [hg_in _ (hz_eq ▸ ⟨p, hp_K, rfl⟩), hz_eq, gammaHt,
        diffeoThroughChart_apply_symm (s.ballY_target hp_K), s.htransY_in _ hv p hp_cb]
    have hmaps := mapsTo_of_inj_eq_self (φ := ⇑(s.transY sh))
      (s.transY sh).injective (s.transY_out sh) hp_K
    rw [s.htransY_in _ hv p hp_cb] at hmaps
    rw [hlast]
    exact ⟨c.chartQ.map_target (s.ballY_target hmaps), c.chartQ.right_inv (s.ballY_target hmaps)⟩
  refine ⟨VY, hVY_sub, hVY_open, hVY_zero,
    fun v ↦ hstep (paramMu v) (s.unfoldingFamily v) (fun _ h ↦ (s.eq_f_of_notMem_allSupports v h).1)
      (fun _ h ↦ s.core_eq_gammaHt _ _ _ _ h),
    fun v ↦ hstep (paramMuYZ v) (s.unfoldingFamilyScaled v)
      (fun _ h ↦ (s.eq_f_of_notMem_allSupports v h).2)
      (fun _ h ↦ by
        rw [s.scaled_eq_mul, s.core_eq_gammaHt _ _ _ _ h,
          s.gammaScaleP_eq_self _ (Set.disjoint_right.mp s.disjoint_cylP_ballY
            (s.gammaHt_mapsTo _ h))])⟩

end UnfoldingAPI

end UnfoldingSetup

end Papers.arxiv_1806_06409

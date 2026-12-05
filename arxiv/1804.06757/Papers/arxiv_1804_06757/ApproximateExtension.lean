module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "McShane-Whitney extensions
   in constructive analysis", arXiv:1804.06757 (v5), https://arxiv.org/abs/1804.06757, DOI:
   https://doi.org/10.23638/LMCS-16(1:18)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_1804_06757.NormedSpaces

/-!
# Approximate McShane-Whitney Theorem and Seminorm Analytic Hahn-Banach Extensions

Formalization of Subsection 3.2 (`\label{s:aprrox}`, `\label{thm: aprox}`, lines 1564--1705) and
Section 4 (`\label{S:open}`, lines 1835--1866) of Iosif Petrakis,
*"McShane-Whitney extensions in constructive analysis"* (`arXiv:1804.06757v5`), proved under
standard Lean axioms: coercivity radius `approxRadius`, norm and objective coercivity bounds
`\label{eq: eq1}`--`\label{eq: eq2}`, compactness of the closed ball `K_r` in a finite-dimensional
subspace `A`, constructive sup/inf equality with the global McShane--Whitney envelopes, shift
reduction `h(a) = g(a) - g(0)`, the approximate McShane--Whitney theorem, and Section 4's seminorm
`p`-Lipschitz spaces, `p`-McShane--Whitney theorem, and literal (`g ≤ p`, `g ≥ p`) and dual
(`-p ≤ g`) analytic Hahn--Banach theorems with a concrete non-vacuity witness on `ℝ × ℝ`.

## Source correspondence (`Papers.arxiv_1804_06757`)

* `\label{thm: aprox}` & `\label{eq: eq1}`--`\label{eq: eq2}` (Thm. 3.5 & proof, lines
  1576--1705) — `approxLowerObj`, `approxUpperObj`, `approxLowerObj_le_approxUpperObj`,
  `approxRadius`, `norm_sub_one_add_mul_norm_sub_le`,
  `approxLowerObj_le_at_zero_of_approxRadius_le`,
  `at_zero_le_approxUpperObj_of_approxRadius_le`, `isCompact_closedBall_approxRadius`,
  `isBishopCompact_closedBall_approxRadius`, `exists_isConstructiveSup_closedBall_approxLowerObj`,
  `exists_isConstructiveInf_closedBall_approxUpperObj`,
  `isConstructiveSup_mwLowerExt_of_map_zero`, `isConstructiveInf_mwUpperExt_of_map_zero`,
  `sSup_closedBall_eq_mwLowerExt`, `sInf_closedBall_eq_mwUpperExt`, `mwLowerExt_eq_shift_zero`,
  `mwUpperExt_eq_shift_zero`, `isConstructiveSup_approx_mwLowerExt`,
  `isConstructiveInf_approx_mwUpperExt`, `approxMcShaneWhitney_mwExt`,
  `approxMcShaneWhitney_extension`.
* `\label{S:open}` (Section 4, lines 1836--1862) — `IsSeminormLipschitzWith`,
  `IsSeminormLipschitzOn`, `seminormLipWithSet`, `seminormLipSet`, `seminormLipSet_eq_iUnion`,
  `seminormMWLowerExt`, `seminormMWUpperExt`, `IsSeminormMWPair`, `isSeminormMWPair_iff_nonempty`,
  `seminormMcShaneWhitney_extension`, `isSeminormLipschitzOn_one_of_le_seminorm`,
  `seminormMWLowerExt_hahnBanach_of_le`, `seminormMWUpperExt_hahnBanach_of_ge_literal`,
  `seminormHahnBanach_mw_literal`, `seminormMWUpperExt_hahnBanach_of_neg_le`,
  `seminormHahnBanach_mw_dual`, `sndAbsSeminorm`, `prodFirstAxis_seminormHahnBanach_witness`.
-/

public section
namespace Papers.arxiv_1804_06757
open Metric Set
open scoped Pointwise

/-! ### Subsection 3.2: Approximate McShane-Whitney theorem for normed spaces -/
section ApproximateMcShaneWhitney
section CoercivityBounds
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- Lower approximate McShane--Whitney objective
`φ_{ε, x}(a) = g(a) - (1 + ε) * σ * ‖(a : X) - x‖` on a subspace `A` of `X`. -/
noncomputable def approxLowerObj (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X) (a : A) : ℝ :=
  g a - (1 + ε) * σ * ‖(a : X) - x‖
/-- Upper approximate McShane--Whitney objective
`θ_{ε, x}(b) = g(b) + (1 + ε) * σ * ‖x - (b : X)‖` on a subspace `A` of `X`. -/
noncomputable def approxUpperObj (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X) (b : A) : ℝ :=
  g b + (1 + ε) * σ * ‖x - (b : X)‖
lemma approxLowerObj_def (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X) :
    approxLowerObj A σ ε g x = fun a : A ↦ g a - (1 + ε) * σ * ‖(a : X) - x‖ := by rfl
@[simp, grind =] lemma approxLowerObj_apply (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X)
    (a : A) : approxLowerObj A σ ε g x a = g a - (1 + ε) * σ * ‖(a : X) - x‖ := by rfl
lemma approxUpperObj_def (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X) :
    approxUpperObj A σ ε g x = fun b : A ↦ g b + (1 + ε) * σ * ‖x - (b : X)‖ := by rfl
@[simp, grind =] lemma approxUpperObj_apply (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X)
    (b : A) : approxUpperObj A σ ε g x b = g b + (1 + ε) * σ * ‖x - (b : X)‖ := by rfl
lemma approxLowerObj_eq_mwTerm (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X) (a : A) :
    approxLowerObj A σ ε g x a = g a - ((1 + ε) * σ) * dist x a := by
  rw [approxLowerObj_apply, dist_eq_norm, norm_sub_rev]
lemma approxUpperObj_eq_mwTerm (A : Submodule ℝ X) (σ ε : ℝ) (g : A → ℝ) (x : X) (b : A) :
    approxUpperObj A σ ε g x b = g b + ((1 + ε) * σ) * dist x b := by
  rw [approxUpperObj_apply, dist_eq_norm]
/-- Separation inequality `φ_{ε, x}(a) ≤ θ_{ε, x}(b)` for `g ∈ Lip(A, σ)` and `ε ≥ 0`. -/
theorem approxLowerObj_le_approxUpperObj (A : Submodule ℝ X) {σ ε : ℝ} (hε : 0 ≤ ε) {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) (x : X) (a b : A) :
    approxLowerObj A σ ε g x a ≤ approxUpperObj A σ ε g x b := by
  have hd := hg.dist_le_mul a b
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at hd
  have htri : ‖(a : X) - (b : X)‖ ≤ ‖(a : X) - x‖ + ‖x - (b : X)‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle (a : X) x (b : X)
  have hmul : σ * ‖(a : X) - (b : X)‖ ≤ σ * ‖(a : X) - x‖ + σ * ‖x - (b : X)‖ := by
    nlinarith [hg.nonneg]
  have hextra : 0 ≤ ε * σ * (‖(a : X) - x‖ + ‖x - (b : X)‖) :=
    mul_nonneg (mul_nonneg hε hg.nonneg) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [approxLowerObj_apply, approxUpperObj_apply]
  linarith [(abs_le.mp hd).2]
/-- Coercivity radius `r = (2 * (1 + ε) / ε) * ‖x‖` outside which the `(1 + ε)`-penalized
McShane--Whitney objectives are dominated by their value at `0`. -/
noncomputable def approxRadius (ε : ℝ) (x : X) : ℝ := 2 * (1 + ε) / ε * ‖x‖
omit [NormedSpace ℝ X] in
lemma approxRadius_def (ε : ℝ) : approxRadius (X := X) ε = fun x : X ↦ 2 * (1 + ε) / ε * ‖x‖ := by
  rfl
omit [NormedSpace ℝ X] in
@[simp, grind =] lemma approxRadius_apply (ε : ℝ) (x : X) :
    approxRadius ε x = 2 * (1 + ε) / ε * ‖x‖ := by rfl
omit [NormedSpace ℝ X] in
lemma approxRadius_nonneg {ε : ℝ} (hε : 0 < ε) (x : X) : 0 ≤ approxRadius ε x := by
  rw [approxRadius_apply]; positivity
omit [NormedSpace ℝ X] in
lemma approxRadius_pos {ε : ℝ} (hε : 0 < ε) {x : X} (hx : 0 < ‖x‖) : 0 < approxRadius ε x := by
  rw [approxRadius_apply]; positivity
omit [NormedSpace ℝ X] in
/-- Coercivity norm inequality: for `0 < ε` and `approxRadius ε x ≤ ‖a‖`,
`‖a‖ - (1 + ε) * ‖a - x‖ ≤ -(1 + ε) * ‖x‖`. -/
theorem norm_sub_one_add_mul_norm_sub_le {ε : ℝ} (hε : 0 < ε) {x a : X}
    (ha : approxRadius ε x ≤ ‖a‖) :
    ‖a‖ - (1 + ε) * ‖a - x‖ ≤ -(1 + ε) * ‖x‖ := by
  have hrev : ‖a‖ - ‖x‖ ≤ ‖a - x‖ := norm_sub_norm_le a x
  have h1 : ‖a‖ - (1 + ε) * ‖a - x‖ ≤ (1 + ε) * ‖x‖ - ε * ‖a‖ := by nlinarith
  have h2 : 2 * (1 + ε) * ‖x‖ ≤ ε * ‖a‖ := by
    rw [approxRadius_apply, div_mul_eq_mul_div, div_le_iff₀ hε] at ha; linarith
  linarith
/-- Lower objective coercivity outside `approxRadius ε x`: when `g 0 = 0`, `g ∈ Lip(A, σ)` with
`0 < σ` and `0 < ε`, every `a : A` with `approxRadius ε x ≤ ‖a‖` satisfies
`approxLowerObj A σ ε g x a ≤ -(1 + ε) * σ * ‖x‖ = approxLowerObj A σ ε g x 0`. -/
theorem approxLowerObj_le_at_zero_of_approxRadius_le (A : Submodule ℝ X) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (hg0 : g 0 = 0) (x : X) {a : A}
    (ha : approxRadius ε x ≤ ‖a‖) :
    approxLowerObj A σ ε g x a ≤ -(1 + ε) * σ * ‖x‖ ∧
      approxLowerObj A σ ε g x 0 = -(1 + ε) * σ * ‖x‖ := by
  have ha_norm : approxRadius ε x ≤ ‖(a : X)‖ := by simpa only [Submodule.norm_coe] using ha
  have hmul := mul_le_mul_of_nonneg_left (norm_sub_one_add_mul_norm_sub_le hε ha_norm) hσ.le
  have hga : g a ≤ σ * ‖(a : X)‖ := by
    have hd := hg.dist_le_mul a 0
    rw [hg0, Real.dist_eq, sub_zero, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at hd
    exact (le_abs_self _).trans hd
  refine ⟨by rw [approxLowerObj_apply]; linarith, ?_⟩
  rw [approxLowerObj_apply, hg0, Submodule.coe_zero, zero_sub, zero_sub, norm_neg]; ring
/-- Upper objective coercivity outside `approxRadius ε x`: when `g 0 = 0`, `g ∈ Lip(A, σ)` with
`0 < σ` and `0 < ε`, every `a : A` with `approxRadius ε x ≤ ‖a‖` satisfies
`(1 + ε) * σ * ‖x‖ ≤ approxUpperObj A σ ε g x a` and
`approxUpperObj A σ ε g x 0 = (1 + ε) * σ * ‖x‖`. -/
theorem at_zero_le_approxUpperObj_of_approxRadius_le (A : Submodule ℝ X) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (hg0 : g 0 = 0) (x : X) {a : A}
    (ha : approxRadius ε x ≤ ‖a‖) :
    (1 + ε) * σ * ‖x‖ ≤ approxUpperObj A σ ε g x a ∧
      approxUpperObj A σ ε g x 0 = (1 + ε) * σ * ‖x‖ := by
  have ha_norm : approxRadius ε x ≤ ‖(a : X)‖ := by simpa only [Submodule.norm_coe] using ha
  have hnorm_ineq := norm_sub_one_add_mul_norm_sub_le hε ha_norm
  have hrev : (1 + ε) * ‖x‖ ≤ -‖(a : X)‖ + (1 + ε) * ‖x - (a : X)‖ := by
    rw [norm_sub_rev x (a : X)]; linarith
  have hmul := mul_le_mul_of_nonneg_left hrev hσ.le
  have hga : -σ * ‖(a : X)‖ ≤ g a := by
    have hd := hg.dist_le_mul a 0
    rw [hg0, Real.dist_eq, sub_zero, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at hd
    linarith [(abs_le.mp hd).1]
  exact ⟨by rw [approxUpperObj_apply]; linarith,
    by rw [approxUpperObj_apply, hg0, Submodule.coe_zero, sub_zero, zero_add]⟩
end CoercivityBounds

section FiniteDimensionalBallReduction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- In any finite-dimensional subspace `A` of `X`, `closedBall (0 : A) (approxRadius ε x)` is
compact. -/
theorem isCompact_closedBall_approxRadius (A : Submodule ℝ X) [FiniteDimensional ℝ A] (ε : ℝ)
    (x : X) : IsCompact (closedBall (0 : A) (approxRadius ε x)) :=
  isCompact_closedBall (0 : A) (approxRadius ε x)
/-- `closedBall (0 : A) (approxRadius ε x)` is Bishop-compact in any finite-dimensional `A`. -/
theorem isBishopCompact_closedBall_approxRadius (A : Submodule ℝ X) [FiniteDimensional ℝ A]
    (ε : ℝ) (x : X) : IsBishopCompact (closedBall (0 : A) (approxRadius ε x)) :=
  isBishopCompact_iff_isCompact.mpr (isCompact_closedBall_approxRadius A ε x)
lemma zero_mem_closedBall_approxRadius (A : Submodule ℝ X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    (0 : A) ∈ closedBall (0 : A) (approxRadius ε x) :=
  mem_closedBall_self (approxRadius_nonneg hε x)
private lemma isRealLipschitzWith_scaled_dist (A : Submodule ℝ X) {σ ε : ℝ} (hσ : 0 ≤ σ)
    (hε : 0 < ε) (x : X) :
    IsRealLipschitzWith ((1 + ε) * σ) (fun a : A ↦ ((1 + ε) * σ) * dist x a) := by
  have hdf := isRealLipschitzWith_distFrom x; rw [distFrom_def] at hdf
  have hdx : IsRealLipschitzWith 1 (fun a : A ↦ dist x a) :=
    isRealLipschitzOnWith_iff_restrict.mp (hdf.isRealLipschitzOnWith (A : Set X))
  have hpos : 0 ≤ (1 + ε) * σ := mul_nonneg (by linarith) hσ
  have hsm := hdx.smul ((1 + ε) * σ)
  rwa [abs_of_nonneg hpos, mul_one] at hsm
private lemma uniformContinuous_approxLowerObj (A : Submodule ℝ X) {σ ε : ℝ} (hε : 0 < ε)
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    UniformContinuous (approxLowerObj A σ ε g x) := by
  rw [funext (approxLowerObj_eq_mwTerm A σ ε g x)]
  exact (hg.sub (isRealLipschitzWith_scaled_dist A hg.nonneg hε x)).uniformContinuous
private lemma uniformContinuous_approxUpperObj (A : Submodule ℝ X) {σ ε : ℝ} (hε : 0 < ε)
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    UniformContinuous (approxUpperObj A σ ε g x) := by
  rw [funext (approxUpperObj_eq_mwTerm A σ ε g x)]
  exact (hg.add (isRealLipschitzWith_scaled_dist A hg.nonneg hε x)).uniformContinuous
/-- Existence of the constructive supremum `s_{ε, x}` of `approxLowerObj A σ ε g x` on the totally
bounded closed ball `K_r = closedBall (0 : A) (approxRadius ε x)`. -/
theorem exists_isConstructiveSup_closedBall_approxLowerObj (A : Submodule ℝ X)
    [FiniteDimensional ℝ A] {σ ε : ℝ} (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g)
    (x : X) :
    ∃ s : ℝ, IsConstructiveSup
      (approxLowerObj A σ ε g x '' closedBall (0 : A) (approxRadius ε x)) s := by
  have htb := (isBishopCompact_closedBall_approxRadius A ε x).totallyBounded.image
    (uniformContinuous_approxLowerObj A hε hg x)
  exact exists_isConstructiveSup_of_nonempty_of_bddAbove
    ⟨_, 0, zero_mem_closedBall_approxRadius A hε x, rfl⟩ htb.isBounded.bddAbove
/-- Existence of the constructive infimum `ι_{ε, x}` of `approxUpperObj A σ ε g x` on the totally
bounded closed ball `K_r = closedBall (0 : A) (approxRadius ε x)`. -/
theorem exists_isConstructiveInf_closedBall_approxUpperObj (A : Submodule ℝ X)
    [FiniteDimensional ℝ A] {σ ε : ℝ} (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g)
    (x : X) :
    ∃ i : ℝ, IsConstructiveInf
      (approxUpperObj A σ ε g x '' closedBall (0 : A) (approxRadius ε x)) i := by
  have htb := (isBishopCompact_closedBall_approxRadius A ε x).totallyBounded.image
    (uniformContinuous_approxUpperObj A hε hg x)
  exact exists_isConstructiveInf_of_nonempty_of_bddBelow
    ⟨_, 0, zero_mem_closedBall_approxRadius A hε x, rfl⟩ htb.isBounded.bddBelow
private lemma range_subset_closure_closedBall_union (A : Submodule ℝ X) (r : ℝ) {ψ : A → ℝ}
    (hψ : Continuous ψ) :
    Set.range ψ ⊆ closure (ψ '' (closedBall (0 : A) r ∪ {a : A | r ≤ ‖a‖})) := by
  have hd : Dense (closedBall (0 : A) r ∪ {a : A | r ≤ ‖a‖}) := fun a ↦ subset_closure <|
    (le_total ‖a‖ r).imp (by simp [mem_closedBall, dist_zero_right]) id
  rw [← Set.image_univ, ← hd.closure_eq]; exact image_closure_subset_closure_image hψ
/-- When `g 0 = 0`, the constructive supremum on `closedBall (0 : A) (approxRadius ε x)`
equals the constructive supremum of the lower McShane--Whitney set over all of `A`. -/
theorem isConstructiveSup_mwLowerExt_of_map_zero (A : Submodule ℝ X) [FiniteDimensional ℝ A]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g)
    (hg0 : g 0 = 0) (x : X) :
    IsConstructiveSup (Set.range fun a : A ↦ g a - ((1 + ε) * σ) * dist x a)
      (sSup (approxLowerObj A σ ε g x '' closedBall (0 : A) (approxRadius ε x))) := by
  let K := closedBall (0 : A) (approxRadius ε x); let L := {a : A | approxRadius ε x ≤ ‖a‖}
  let φ := approxLowerObj A σ ε g x
  obtain ⟨s, hs⟩ := exists_isConstructiveSup_closedBall_approxLowerObj A hε hg x
  rw [hs.csSup_eq]
  have hs0 : φ 0 ≤ s := hs.le_of_mem ⟨0, zero_mem_closedBall_approxRadius A hε x, rfl⟩
  have hs_union : IsConstructiveSup (φ '' (K ∪ L)) s := by
    refine isConstructiveSup_iff.mpr ⟨?_, fun δ hδ ↦ ?_⟩
    · rintro _ ⟨a, haK | haL, rfl⟩
      · exact hs.le_of_mem ⟨a, haK, rfl⟩
      · obtain ⟨hle, h0eq⟩ := approxLowerObj_le_at_zero_of_approxRadius_le A hσ hε hg hg0 x haL
        linarith
    · obtain ⟨_, ⟨a, haK, rfl⟩, hlt⟩ := hs.exists_gt_sub hδ
      exact ⟨φ a, ⟨a, Or.inl haK, rfl⟩, hlt⟩
  have hsup_range := hs_union.of_subset_of_subset_closure (Set.image_subset_range φ (K ∪ L))
    (range_subset_closure_closedBall_union A (approxRadius ε x)
      (uniformContinuous_approxLowerObj A hε hg x).continuous)
  dsimp only [φ] at hsup_range
  rwa [funext (approxLowerObj_eq_mwTerm A σ ε g x)] at hsup_range
/-- When `g 0 = 0`, `sSup` on `closedBall (0 : A) (approxRadius ε x)` equals `mwLowerExt`. -/
theorem sSup_closedBall_eq_mwLowerExt (A : Submodule ℝ X) [FiniteDimensional ℝ A] {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (hg0 : g 0 = 0)
    (x : X) :
    sSup (approxLowerObj A σ ε g x '' closedBall (0 : A) (approxRadius ε x)) =
      mwLowerExt (A : Set X) ((1 + ε) * σ) g x := by
  rw [mwLowerExt_apply]
  exact (isConstructiveSup_mwLowerExt_of_map_zero A hσ hε hg hg0 x).csSup_eq.symm
/-- When `g 0 = 0`, the constructive infimum `ι_{ε, x}` on `closedBall (0 : A) (approxRadius ε x)`
is also the constructive infimum of the upper McShane--Whitney set over all of `A`. -/
theorem isConstructiveInf_mwUpperExt_of_map_zero (A : Submodule ℝ X) [FiniteDimensional ℝ A]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g)
    (hg0 : g 0 = 0) (x : X) :
    IsConstructiveInf (Set.range fun a : A ↦ g a + ((1 + ε) * σ) * dist x a)
      (sInf (approxUpperObj A σ ε g x '' closedBall (0 : A) (approxRadius ε x))) := by
  let K := closedBall (0 : A) (approxRadius ε x); let L := {a : A | approxRadius ε x ≤ ‖a‖}
  let θ := approxUpperObj A σ ε g x
  obtain ⟨i, hi⟩ := exists_isConstructiveInf_closedBall_approxUpperObj A hε hg x
  rw [hi.csInf_eq]
  have hi0 : i ≤ θ 0 := hi.le_of_mem ⟨0, zero_mem_closedBall_approxRadius A hε x, rfl⟩
  have hi_union : IsConstructiveInf (θ '' (K ∪ L)) i := by
    refine isConstructiveInf_iff.mpr ⟨?_, fun δ hδ ↦ ?_⟩
    · rintro _ ⟨a, haK | haL, rfl⟩
      · exact hi.le_of_mem ⟨a, haK, rfl⟩
      · obtain ⟨hge, h0eq⟩ := at_zero_le_approxUpperObj_of_approxRadius_le A hσ hε hg hg0 x haL
        linarith
    · obtain ⟨_, ⟨a, haK, rfl⟩, hlt⟩ := hi.exists_lt_add hδ
      exact ⟨θ a, ⟨a, Or.inl haK, rfl⟩, hlt⟩
  have hinf_range := hi_union.of_subset_of_subset_closure (Set.image_subset_range θ (K ∪ L))
    (range_subset_closure_closedBall_union A (approxRadius ε x)
      (uniformContinuous_approxUpperObj A hε hg x).continuous)
  dsimp only [θ] at hinf_range
  rwa [funext (approxUpperObj_eq_mwTerm A σ ε g x)] at hinf_range
/-- When `g 0 = 0`, `sInf` on `closedBall (0 : A) (approxRadius ε x)` equals `mwUpperExt`. -/
theorem sInf_closedBall_eq_mwUpperExt (A : Submodule ℝ X) [FiniteDimensional ℝ A] {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (hg0 : g 0 = 0)
    (x : X) :
    sInf (approxUpperObj A σ ε g x '' closedBall (0 : A) (approxRadius ε x)) =
      mwUpperExt (A : Set X) ((1 + ε) * σ) g x := by
  rw [mwUpperExt_apply]
  exact (isConstructiveInf_mwUpperExt_of_map_zero A hσ hε hg hg0 x).csInf_eq.symm
/-- Constructive supremum for the shifted general case `h(a) = g(a) - g(0)` on `A`. -/
theorem isConstructiveSup_approx_mwLowerExt (A : Submodule ℝ X) [FiniteDimensional ℝ A]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    IsConstructiveSup (Set.range fun a : A ↦ g a - ((1 + ε) * σ) * dist x a)
      (mwLowerExt (A : Set X) ((1 + ε) * σ) (fun a : A ↦ g a - g 0) x + g 0) := by
  let h : A → ℝ := fun a ↦ g a - g 0
  have hh_lip : IsRealLipschitzWith σ h := isRealLipschitzWith_iff.mpr ⟨hg.nonneg, fun a b ↦ by
    simpa only [h, Real.dist_eq, sub_sub_sub_cancel_right] using hg.dist_le_mul a b⟩
  have hh0 : h 0 = 0 := sub_self (g 0)
  have hsup_h := isConstructiveSup_mwLowerExt_of_map_zero A hσ hε hh_lip hh0 x
  rw [sSup_closedBall_eq_mwLowerExt A hσ hε hh_lip hh0 x, ← Set.image_univ] at hsup_h
  have hshift := (isConstructiveSup_image_add_const_iff (g 0)).mpr hsup_h
  rw [Set.image_univ] at hshift
  have hfun : (fun a : A ↦ (h a - ((1 + ε) * σ) * dist x a) + g 0) =
      fun a : A ↦ g a - ((1 + ε) * σ) * dist x a := funext fun _ ↦ by dsimp only [h]; ring
  rwa [hfun] at hshift
/-- Shift identity `g*_ε(x) = h*_ε(x) + g(0)` reducing general `g` to `h(a) = g(a) - g(0)`. -/
theorem mwLowerExt_eq_shift_zero (A : Submodule ℝ X) [FiniteDimensional ℝ A] {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    mwLowerExt (A : Set X) ((1 + ε) * σ) g x =
      mwLowerExt (A : Set X) ((1 + ε) * σ) (fun a : A ↦ g a - g 0) x + g 0 := by
  rw [mwLowerExt_apply]; exact (isConstructiveSup_approx_mwLowerExt A hσ hε hg x).csSup_eq
/-- Constructive infimum for the shifted general case `h(a) = g(a) - g(0)` on `A`. -/
theorem isConstructiveInf_approx_mwUpperExt (A : Submodule ℝ X) [FiniteDimensional ℝ A]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    IsConstructiveInf (Set.range fun a : A ↦ g a + ((1 + ε) * σ) * dist x a)
      (mwUpperExt (A : Set X) ((1 + ε) * σ) (fun a : A ↦ g a - g 0) x + g 0) := by
  let h : A → ℝ := fun a ↦ g a - g 0
  have hh_lip : IsRealLipschitzWith σ h := isRealLipschitzWith_iff.mpr ⟨hg.nonneg, fun a b ↦ by
    simpa only [h, Real.dist_eq, sub_sub_sub_cancel_right] using hg.dist_le_mul a b⟩
  have hh0 : h 0 = 0 := sub_self (g 0)
  have hinf_h := isConstructiveInf_mwUpperExt_of_map_zero A hσ hε hh_lip hh0 x
  rw [sInf_closedBall_eq_mwUpperExt A hσ hε hh_lip hh0 x, ← Set.image_univ] at hinf_h
  have hshift := (isConstructiveInf_image_add_const_iff (g 0)).mpr hinf_h
  rw [Set.image_univ] at hshift
  have hfun : (fun a : A ↦ (h a + ((1 + ε) * σ) * dist x a) + g 0) =
      fun a : A ↦ g a + ((1 + ε) * σ) * dist x a := funext fun _ ↦ by dsimp only [h]; ring
  rwa [hfun] at hshift
/-- Shift identity `*g_ε(x) = *h_ε(x) + g(0)` reducing general `g` to `h(a) = g(a) - g(0)`. -/
theorem mwUpperExt_eq_shift_zero (A : Submodule ℝ X) [FiniteDimensional ℝ A] {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    mwUpperExt (A : Set X) ((1 + ε) * σ) g x =
      mwUpperExt (A : Set X) ((1 + ε) * σ) (fun a : A ↦ g a - g 0) x + g 0 := by
  rw [mwUpperExt_apply]; exact (isConstructiveInf_approx_mwUpperExt A hσ hε hg x).csInf_eq
/-- Explicit envelope form of the approximate McShane--Whitney theorem on normed spaces (proved
via the compact finite-dimensional ball reduction and `h(a) = g(a) - g(0)` shift). -/
theorem approxMcShaneWhitney_mwExt (A : Submodule ℝ X) [FiniteDimensional ℝ A] {σ : ℝ}
    (hσ : 0 < σ) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {ε : ℝ} (hε : 0 < ε) :
    let τ := (1 + ε) * σ
    let gLower := mwLowerExt (A : Set X) τ g
    let gUpper := mwUpperExt (A : Set X) τ g
    IsRealLipschitzWith τ gLower ∧ IsRealLipschitzWith τ gUpper ∧
      (∀ a : A, gLower a = g a) ∧ (∀ a : A, gUpper a = g a) ∧
      (∀ f : X → ℝ, IsRealLipschitzWith τ f → (∀ a : A, f a = g a) →
        ∀ x : X, gLower x ≤ f x ∧ f x ≤ gUpper x) ∧
      (∀ h₁ h₂ : X → ℝ, IsRealLipschitzWith τ h₁ → IsRealLipschitzWith τ h₂ →
        (∀ a : A, h₁ a = g a) → (∀ a : A, h₂ a = g a) →
        (∀ f : X → ℝ, IsRealLipschitzWith τ f → (∀ a : A, f a = g a) →
          ∀ x : X, h₁ x ≤ f x ∧ f x ≤ h₂ x) →
        h₁ = gLower ∧ h₂ = gUpper) := by
  dsimp only
  have hgτ : IsRealLipschitzWith ((1 + ε) * σ) g := hg.mono (by nlinarith)
  have hl : ∀ x : X, IsLUB (Set.range fun a : A ↦ g a - ((1 + ε) * σ) * dist x a)
      (mwLowerExt (A : Set X) ((1 + ε) * σ) g x) := fun x ↦ by
    rw [mwLowerExt_eq_shift_zero A hσ hε hg x]
    exact (isConstructiveSup_approx_mwLowerExt A hσ hε hg x).isLUB
  have hu : ∀ x : X, IsGLB (Set.range fun a : A ↦ g a + ((1 + ε) * σ) * dist x a)
      (mwUpperExt (A : Set X) ((1 + ε) * σ) g x) := fun x ↦ by
    rw [mwUpperExt_eq_shift_zero A hσ hε hg x]
    exact (isConstructiveInf_approx_mwUpperExt A hσ hε hg x).isGLB
  exact mcShaneWhitney_extension_of_isLUB_of_isGLB hgτ hl hu
/-- Approximate McShane--Whitney theorem on normed spaces: for any finite-dimensional subspace `A`
of `X`, `σ > 0`, `g ∈ Lip(A, σ)`, and `ε > 0`, there exist unique extremal
`((1 + ε) * σ)`-Lipschitz extensions `gLower, gUpper : X → ℝ` of `g` bracketing all
`((1 + ε) * σ)`-Lipschitz extensions of `g`. -/
theorem approxMcShaneWhitney_extension (A : Submodule ℝ X) [FiniteDimensional ℝ A] {σ : ℝ}
    (hσ : 0 < σ) {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ gLower gUpper : X → ℝ,
      IsRealLipschitzWith ((1 + ε) * σ) gLower ∧ IsRealLipschitzWith ((1 + ε) * σ) gUpper ∧
      (∀ a : A, gLower a = g a) ∧ (∀ a : A, gUpper a = g a) ∧
      (∀ f : X → ℝ, IsRealLipschitzWith ((1 + ε) * σ) f → (∀ a : A, f a = g a) →
        ∀ x : X, gLower x ≤ f x ∧ f x ≤ gUpper x) ∧
      (∀ h₁ h₂ : X → ℝ,
        IsRealLipschitzWith ((1 + ε) * σ) h₁ → IsRealLipschitzWith ((1 + ε) * σ) h₂ →
        (∀ a : A, h₁ a = g a) → (∀ a : A, h₂ a = g a) →
        (∀ f : X → ℝ, IsRealLipschitzWith ((1 + ε) * σ) f → (∀ a : A, f a = g a) →
          ∀ x : X, h₁ x ≤ f x ∧ f x ≤ h₂ x) →
        h₁ = gLower ∧ h₂ = gUpper) :=
  ⟨mwLowerExt (A : Set X) ((1 + ε) * σ) g, mwUpperExt (A : Set X) ((1 + ε) * σ) g,
    approxMcShaneWhitney_mwExt A hσ hg hε⟩
end FiniteDimensionalBallReduction
end ApproximateMcShaneWhitney

/-! ### Section 4: Seminorm `p`-Lipschitz functions and `p`-McShane-Whitney Hahn-Banach theorem -/
section SeminormMcShaneWhitney
section VectorSpaceSeminorm
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
/-- Global `(p, σ)`-Lipschitz predicate for `f : X → ℝ` with respect to `p : Seminorm ℝ X`. -/
def IsSeminormLipschitzWith (p : Seminorm ℝ X) (σ : ℝ) (f : X → ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x y : X, |f x - f y| ≤ σ * p (x - y)
/-- Subtype `(p, σ)`-Lipschitz predicate for `g : A → ℝ` on `A ⊆ X`. -/
def IsSeminormLipschitzOn (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ) : Prop :=
  0 ≤ σ ∧ ∀ a b : A, |g a - g b| ≤ σ * p (a.1 - b.1)
/-- The set `p-Lip(X, σ)` of real-valued `(p, σ)`-Lipschitz functions on `X`. -/
def seminormLipWithSet (p : Seminorm ℝ X) (σ : ℝ) : Set (X → ℝ) :=
  {f : X → ℝ | IsSeminormLipschitzWith p σ f}
/-- The set `p-Lip(X) = ⋃_{σ ≥ 0} p-Lip(X, σ)` of real-valued `p`-Lipschitz functions on `X`. -/
def seminormLipSet (p : Seminorm ℝ X) : Set (X → ℝ) :=
  {f : X → ℝ | ∃ σ : ℝ, IsSeminormLipschitzWith p σ f}
/-- Lower `p`-McShane--Whitney extension `g*(x) = sup {g(a) - σ * p(x - a) | a ∈ A}`. -/
noncomputable def seminormMWLowerExt (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ)
    (x : X) : ℝ := sSup (Set.range fun a : A ↦ g a - σ * p (x - a.1))
/-- Upper `p`-McShane--Whitney extension `*g(x) = inf {g(a) + σ * p(x - a) | a ∈ A}`. -/
noncomputable def seminormMWUpperExt (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ)
    (x : X) : ℝ := sInf (Set.range fun a : A ↦ g a + σ * p (x - a.1))
/-- Constructive `p`-McShane--Whitney pair predicate on `(X, A)` for `p : Seminorm ℝ X`. -/
def IsSeminormMWPair (p : Seminorm ℝ X) (A : Set X) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsSeminormLipschitzOn p A σ g → ∀ x : X,
    (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * p (x - a.1)) s) ∧
    (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * p (x - a.1)) i)
lemma isSeminormLipschitzWith_def (p : Seminorm ℝ X) (σ : ℝ) (f : X → ℝ) :
    IsSeminormLipschitzWith p σ f = (0 ≤ σ ∧ ∀ x y : X, |f x - f y| ≤ σ * p (x - y)) := by rfl
@[simp, grind =] lemma isSeminormLipschitzWith_iff {p : Seminorm ℝ X} {σ : ℝ} {f : X → ℝ} :
    IsSeminormLipschitzWith p σ f ↔ 0 ≤ σ ∧ ∀ x y : X, |f x - f y| ≤ σ * p (x - y) := Iff.rfl
lemma isSeminormLipschitzOn_def (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ) :
    IsSeminormLipschitzOn p A σ g = (0 ≤ σ ∧ ∀ a b : A, |g a - g b| ≤ σ * p (a.1 - b.1)) := by rfl
@[simp, grind =] lemma isSeminormLipschitzOn_iff {p : Seminorm ℝ X} {A : Set X} {σ : ℝ}
    {g : A → ℝ} :
    IsSeminormLipschitzOn p A σ g ↔ 0 ≤ σ ∧ ∀ a b : A, |g a - g b| ≤ σ * p (a.1 - b.1) := Iff.rfl
lemma seminormLipWithSet_def (p : Seminorm ℝ X) (σ : ℝ) :
    seminormLipWithSet p σ = {f : X → ℝ | IsSeminormLipschitzWith p σ f} := by rfl
@[simp, grind =] lemma mem_seminormLipWithSet_iff {p : Seminorm ℝ X} {σ : ℝ} {f : X → ℝ} :
    f ∈ seminormLipWithSet p σ ↔ IsSeminormLipschitzWith p σ f := Iff.rfl
lemma seminormLipSet_def (p : Seminorm ℝ X) :
    seminormLipSet p = {f : X → ℝ | ∃ σ : ℝ, IsSeminormLipschitzWith p σ f} := by rfl
@[simp, grind =] lemma mem_seminormLipSet_iff {p : Seminorm ℝ X} {f : X → ℝ} :
    f ∈ seminormLipSet p ↔ ∃ σ : ℝ, IsSeminormLipschitzWith p σ f := Iff.rfl
/-- Union representation `p-Lip(X) = ⋃_{σ ≥ 0} p-Lip(X, σ)`. -/
theorem seminormLipSet_eq_iUnion (p : Seminorm ℝ X) :
    seminormLipSet p = ⋃ σ ≥ (0 : ℝ), seminormLipWithSet p σ := by
  ext f
  simp only [mem_seminormLipSet_iff, Set.mem_iUnion, mem_seminormLipWithSet_iff, exists_prop]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ.1, hσ⟩, fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩⟩
lemma seminormMWLowerExt_def (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ) :
    seminormMWLowerExt p A σ g =
      fun x : X ↦ sSup (Set.range fun a : A ↦ g a - σ * p (x - a.1)) := by rfl
@[simp, grind =] lemma seminormMWLowerExt_apply (p : Seminorm ℝ X) (A : Set X) (σ : ℝ)
    (g : A → ℝ) (x : X) :
    seminormMWLowerExt p A σ g x = sSup (Set.range fun a : A ↦ g a - σ * p (x - a.1)) := by rfl
lemma seminormMWUpperExt_def (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ) :
    seminormMWUpperExt p A σ g =
      fun x : X ↦ sInf (Set.range fun a : A ↦ g a + σ * p (x - a.1)) := by rfl
@[simp, grind =] lemma seminormMWUpperExt_apply (p : Seminorm ℝ X) (A : Set X) (σ : ℝ)
    (g : A → ℝ) (x : X) :
    seminormMWUpperExt p A σ g x = sInf (Set.range fun a : A ↦ g a + σ * p (x - a.1)) := by rfl
lemma isSeminormMWPair_def (p : Seminorm ℝ X) (A : Set X) :
    IsSeminormMWPair p A = ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsSeminormLipschitzOn p A σ g → ∀ x : X,
      (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * p (x - a.1)) s) ∧
      (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * p (x - a.1)) i) := by rfl
@[simp, grind =] lemma isSeminormMWPair_iff {p : Seminorm ℝ X} {A : Set X} :
    IsSeminormMWPair p A ↔ ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsSeminormLipschitzOn p A σ g → ∀ x : X,
      (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * p (x - a.1)) s) ∧
      (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * p (x - a.1)) i) := Iff.rfl

private def SeminormedCarrier (_p : Seminorm ℝ X) : Type _ := X
private noncomputable instance instSeminormedAddCommGroupCarrier (p : Seminorm ℝ X) :
    SeminormedAddCommGroup (SeminormedCarrier p) :=
  AddGroupSeminorm.toSeminormedAddCommGroup (E := X) p.toAddGroupSeminorm
private instance instNormedSpaceCarrier (p : Seminorm ℝ X) :
    NormedSpace ℝ (SeminormedCarrier p) :=
  { (‹Module ℝ X› : Module ℝ X) with norm_smul_le := fun c x ↦ (p.smul' c x).le }
private def toCarrier (p : Seminorm ℝ X) (x : X) : SeminormedCarrier p := x
private def ofCarrier {p : Seminorm ℝ X} (x : SeminormedCarrier p) : X := x
private def toCarrierSet (p : Seminorm ℝ X) (A : Set X) : Set (SeminormedCarrier p) := A
private def toCarrierFun (p : Seminorm ℝ X) (f : X → ℝ) : SeminormedCarrier p → ℝ :=
  fun x ↦ f (ofCarrier x)
private def toCarrierSubFun (p : Seminorm ℝ X) {A : Set X} (g : A → ℝ) :
    toCarrierSet p A → ℝ := fun a ↦ g ⟨ofCarrier a.1, a.2⟩
private def ofCarrierSubFun {p : Seminorm ℝ X} {A : Set X} (g : toCarrierSet p A → ℝ) :
    A → ℝ := fun a ↦ g ⟨toCarrier p a.1, a.2⟩
private lemma carrier_dist_eq (p : Seminorm ℝ X) (x y : SeminormedCarrier p) :
    dist x y = p (ofCarrier x - ofCarrier y) := dist_eq_norm x y
private lemma carrier_range_lower_eq (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ)
    (x : SeminormedCarrier p) :
    (Set.range fun a : toCarrierSet p A ↦ toCarrierSubFun p g a - σ * dist x a.1) =
      Set.range fun a : A ↦ g a - σ * p (ofCarrier x - a.1) := by
  ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨a, hr⟩ ↦ ⟨⟨ofCarrier a.1, a.2⟩, ?_⟩, fun ⟨a, hr⟩ ↦ ⟨⟨toCarrier p a.1, a.2⟩, ?_⟩⟩
  · rw [← hr, carrier_dist_eq p x a.1]; rfl
  · rw [← hr, carrier_dist_eq p x (toCarrier p a.1)]; rfl
private lemma carrier_range_upper_eq (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ)
    (x : SeminormedCarrier p) :
    (Set.range fun a : toCarrierSet p A ↦ toCarrierSubFun p g a + σ * dist x a.1) =
      Set.range fun a : A ↦ g a + σ * p (ofCarrier x - a.1) := by
  ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨a, hr⟩ ↦ ⟨⟨ofCarrier a.1, a.2⟩, ?_⟩, fun ⟨a, hr⟩ ↦ ⟨⟨toCarrier p a.1, a.2⟩, ?_⟩⟩
  · rw [← hr, carrier_dist_eq p x a.1]; rfl
  · rw [← hr, carrier_dist_eq p x (toCarrier p a.1)]; rfl
private lemma seminormMWLowerExt_eq_carrier (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ) :
    toCarrierFun p (seminormMWLowerExt p A σ g) =
      mwLowerExt (toCarrierSet p A) σ (toCarrierSubFun p g) :=
  funext fun x ↦ by
    change seminormMWLowerExt p A σ g (ofCarrier x) =
      mwLowerExt (toCarrierSet p A) σ (toCarrierSubFun p g) x
    rw [seminormMWLowerExt_apply, mwLowerExt_apply, carrier_range_lower_eq]
private lemma seminormMWUpperExt_eq_carrier (p : Seminorm ℝ X) (A : Set X) (σ : ℝ) (g : A → ℝ) :
    toCarrierFun p (seminormMWUpperExt p A σ g) =
      mwUpperExt (toCarrierSet p A) σ (toCarrierSubFun p g) :=
  funext fun x ↦ by
    change seminormMWUpperExt p A σ g (ofCarrier x) =
      mwUpperExt (toCarrierSet p A) σ (toCarrierSubFun p g) x
    rw [seminormMWUpperExt_apply, mwUpperExt_apply, carrier_range_upper_eq]
private lemma isSeminormLipschitzWith_iff_carrier {p : Seminorm ℝ X} {σ : ℝ} {f : X → ℝ} :
    IsSeminormLipschitzWith p σ f ↔ IsRealLipschitzWith σ (toCarrierFun p f) := by
  rw [isSeminormLipschitzWith_iff, isRealLipschitzWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [Real.dist_eq, carrier_dist_eq p x y]; exact h (ofCarrier x) (ofCarrier y)
  · have hxy := h (toCarrier p x) (toCarrier p y)
    rwa [Real.dist_eq, carrier_dist_eq p (toCarrier p x) (toCarrier p y)] at hxy
private lemma isSeminormLipschitzOn_iff_carrier {p : Seminorm ℝ X} {A : Set X} {σ : ℝ}
    {g : A → ℝ} :
    IsSeminormLipschitzOn p A σ g ↔ IsRealLipschitzWith σ (toCarrierSubFun p g) := by
  rw [isSeminormLipschitzOn_iff, isRealLipschitzWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rw [Real.dist_eq, Subtype.dist_eq, carrier_dist_eq p a.1 b.1]
    exact h ⟨ofCarrier a.1, a.2⟩ ⟨ofCarrier b.1, b.2⟩
  · have hab := h ⟨toCarrier p a.1, a.2⟩ ⟨toCarrier p b.1, b.2⟩
    rwa [Real.dist_eq, Subtype.dist_eq,
      carrier_dist_eq p (toCarrier p a.1) (toCarrier p b.1)] at hab
private lemma isSeminormMWPair_iff_carrier {p : Seminorm ℝ X} {A : Set X} :
    IsSeminormMWPair p A ↔ IsMcShaneWhitneyPair (toCarrierSet p A) := by
  rw [isSeminormMWPair_iff, isMcShaneWhitneyPair_iff]
  refine ⟨fun h σ hσ g hg x ↦ ?_, fun h σ hσ g hg x ↦ ?_⟩
  · have hg' : IsSeminormLipschitzOn p A σ (ofCarrierSubFun g) :=
      isSeminormLipschitzOn_iff_carrier.mpr hg
    rw [show g = toCarrierSubFun p (ofCarrierSubFun g) from rfl,
      carrier_range_lower_eq p A σ (ofCarrierSubFun g) x,
      carrier_range_upper_eq p A σ (ofCarrierSubFun g) x]
    exact h σ hσ (ofCarrierSubFun g) hg' (ofCarrier x)
  · have hx := h σ hσ (toCarrierSubFun p g) (isSeminormLipschitzOn_iff_carrier.mp hg)
      (toCarrier p x)
    rwa [carrier_range_lower_eq p A σ g (toCarrier p x),
      carrier_range_upper_eq p A σ g (toCarrier p x)] at hx
/-- Under standard Lean axioms, `(X, A)` is a `p`-McShane--Whitney pair iff `A` is nonempty. -/
theorem isSeminormMWPair_iff_nonempty {p : Seminorm ℝ X} {A : Set X} :
    IsSeminormMWPair p A ↔ A.Nonempty := by
  have : Nonempty (SeminormedCarrier p) := ⟨toCarrier p 0⟩
  rw [isSeminormMWPair_iff_carrier, isMcShaneWhitneyPair_iff_nonempty]; rfl
/-- McShane--Whitney extension theorem for `p`-Lipschitz functions: if `(X, A)` is a
`p`-McShane--Whitney pair and `g ∈ p-Lip(A, σ)`, then
`(seminormMWLowerExt p A σ g, seminormMWUpperExt p A σ g)` is the unique pair of
`(p, σ)`-Lipschitz extensions of `g` bracketing all `(p, σ)`-Lipschitz extensions of `g`. -/
theorem seminormMcShaneWhitney_extension {p : Seminorm ℝ X} {A : Set X}
    (hMW : IsSeminormMWPair p A) {σ : ℝ} {g : A → ℝ} (hg : IsSeminormLipschitzOn p A σ g) :
    IsSeminormLipschitzWith p σ (seminormMWLowerExt p A σ g) ∧
      IsSeminormLipschitzWith p σ (seminormMWUpperExt p A σ g) ∧
      (∀ a : A, seminormMWLowerExt p A σ g a = g a) ∧
      (∀ a : A, seminormMWUpperExt p A σ g a = g a) ∧
      (∀ f : X → ℝ, IsSeminormLipschitzWith p σ f → (∀ a : A, f a = g a) →
        ∀ x : X, seminormMWLowerExt p A σ g x ≤ f x ∧ f x ≤ seminormMWUpperExt p A σ g x) ∧
      (∀ h₁ h₂ : X → ℝ,
        IsSeminormLipschitzWith p σ h₁ → IsSeminormLipschitzWith p σ h₂ →
        (∀ a : A, h₁ a = g a) → (∀ a : A, h₂ a = g a) →
        (∀ f : X → ℝ, IsSeminormLipschitzWith p σ f → (∀ a : A, f a = g a) →
          ∀ x : X, h₁ x ≤ f x ∧ f x ≤ h₂ x) →
        h₁ = seminormMWLowerExt p A σ g ∧ h₂ = seminormMWUpperExt p A σ g) := by
  have hMWc := isSeminormMWPair_iff_carrier.mp hMW
  have hgc := isSeminormLipschitzOn_iff_carrier.mp hg
  obtain ⟨hl_lip, hu_lip, hl_coe, hu_coe, hbr, huniq⟩ := mcShaneWhitney_extension hMWc hgc
  rw [← seminormMWLowerExt_eq_carrier] at hl_lip hl_coe hbr huniq
  rw [← seminormMWUpperExt_eq_carrier] at hu_lip hu_coe hbr huniq
  refine ⟨isSeminormLipschitzWith_iff_carrier.mpr hl_lip,
    isSeminormLipschitzWith_iff_carrier.mpr hu_lip,
    fun a ↦ hl_coe ⟨toCarrier p a.1, a.2⟩, fun a ↦ hu_coe ⟨toCarrier p a.1, a.2⟩,
    fun f hf hext x ↦ hbr (toCarrierFun p f) (isSeminormLipschitzWith_iff_carrier.mp hf)
      (fun a ↦ hext ⟨ofCarrier a.1, a.2⟩) (toCarrier p x),
    fun h₁ h₂ hh₁ hh₂ he₁ he₂ hb ↦ huniq (toCarrierFun p h₁) (toCarrierFun p h₂)
      (isSeminormLipschitzWith_iff_carrier.mp hh₁)
      (isSeminormLipschitzWith_iff_carrier.mp hh₂)
      (fun a ↦ he₁ ⟨ofCarrier a.1, a.2⟩) (fun a ↦ he₂ ⟨ofCarrier a.1, a.2⟩)
      fun f hf hext x ↦ hb (fun y ↦ f (toCarrier p y))
        (isSeminormLipschitzWith_iff_carrier.mpr hf)
        (fun a ↦ hext ⟨toCarrier p a.1, a.2⟩) (ofCarrier x)⟩
/-- Any linear functional `g : A →ₗ[ℝ] ℝ` dominated by `p` (`∀ a : A, g a ≤ p a`) satisfies
`∀ a : A, -p a ≤ g a` and belongs to `p-Lip(A, 1)`. -/
theorem isSeminormLipschitzOn_one_of_le_seminorm (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (g : A →ₗ[ℝ] ℝ) (hle : ∀ a : A, g a ≤ p a.1) :
    (∀ a : A, -p a.1 ≤ g a) ∧ IsSeminormLipschitzOn p (A : Set X) 1 g := by
  have hneg : ∀ a : A, -p a.1 ≤ g a := fun a ↦ by
    have h := hle (-a); rw [map_neg, Submodule.coe_neg, map_neg_eq_map] at h; linarith
  refine ⟨hneg, zero_le_one, fun a b ↦ ?_⟩
  let a' : A := a; let b' : A := b
  rw [one_mul, abs_le]
  have h1 : g a' - g b' ≤ p (a'.1 - b'.1) := by
    have hsub := hle (a' - b'); rwa [map_sub, Submodule.coe_sub] at hsub
  have h2 : g b' - g a' ≤ p (a'.1 - b'.1) := by
    have hb := hle (b' - a')
    rwa [map_sub, Submodule.coe_sub, ← neg_sub a'.1 b'.1, map_neg_eq_map] at hb
  exact ⟨by linarith, h1⟩
private def carrierSubmodule (p : Seminorm ℝ X) (A : Submodule ℝ X) :
    Submodule ℝ (SeminormedCarrier p) where
  carrier := A.carrier; add_mem' := A.add_mem'; zero_mem' := A.zero_mem'; smul_mem' := A.smul_mem'
private def carrierLinearMap (p : Seminorm ℝ X) (A : Submodule ℝ X) (g : A →ₗ[ℝ] ℝ) :
    carrierSubmodule p A →ₗ[ℝ] ℝ where
  toFun a := g ⟨ofCarrier a.1, a.2⟩; map_add' := g.map_add'; map_smul' := g.map_smul'
private lemma isSuperlinearMap_toCarrierFun {p : Seminorm ℝ X} {f : X → ℝ} :
    IsSuperlinearMap (toCarrierFun p f) ↔ IsSuperlinearMap f := Iff.rfl
private lemma isSublinearMap_toCarrierFun {p : Seminorm ℝ X} {f : X → ℝ} :
    IsSublinearMap (toCarrierFun p f) ↔ IsSublinearMap f := Iff.rfl
private lemma seminormMWLowerExt_isSuperlinearMap (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) {σ : ℝ} (g : A →ₗ[ℝ] ℝ)
    (hg : IsSeminormLipschitzOn p (A : Set X) σ g) :
    IsSuperlinearMap (seminormMWLowerExt p (A : Set X) σ g) := by
  let S : Set (SeminormedCarrier p) := carrierSubmodule p A
  have hsup : IsSuperlinearMap (mwLowerExt S σ (carrierLinearMap p A g)) :=
    mwLowerExt_isSuperlinearMap (carrierSubmodule p A) (isSeminormMWPair_iff_carrier.mp hMW)
      (carrierLinearMap p A g) (isSeminormLipschitzOn_iff_carrier.mp hg)
  have heq : mwLowerExt S σ (carrierLinearMap p A g) =
      toCarrierFun p (seminormMWLowerExt p (A : Set X) σ g) :=
    (seminormMWLowerExt_eq_carrier p (A : Set X) σ g).symm
  exact isSuperlinearMap_toCarrierFun.mp (heq ▸ hsup)
private lemma seminormMWUpperExt_isSublinearMap (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) {σ : ℝ} (g : A →ₗ[ℝ] ℝ)
    (hg : IsSeminormLipschitzOn p (A : Set X) σ g) :
    IsSublinearMap (seminormMWUpperExt p (A : Set X) σ g) := by
  let S : Set (SeminormedCarrier p) := carrierSubmodule p A
  have hsub : IsSublinearMap (mwUpperExt S σ (carrierLinearMap p A g)) :=
    mwUpperExt_isSublinearMap (carrierSubmodule p A) (isSeminormMWPair_iff_carrier.mp hMW)
      (carrierLinearMap p A g) (isSeminormLipschitzOn_iff_carrier.mp hg)
  have heq : mwUpperExt S σ (carrierLinearMap p A g) =
      toCarrierFun p (seminormMWUpperExt p (A : Set X) σ g) :=
    (seminormMWUpperExt_eq_carrier p (A : Set X) σ g).symm
  exact isSublinearMap_toCarrierFun.mp (heq ▸ hsub)
private lemma seminorm_apply_le_add_sub (p : Seminorm ℝ X) (x y : X) :
    p y ≤ p x + p (x - y) := by
  calc p y = p (x + -(x - y)) := by abel_nf
    _ ≤ p x + p (-(x - y)) := map_add_le_add p x _
    _ = p x + p (x - y) := by rw [map_neg_eq_map]
/-- First part of the McShane--Whitney analytic Hahn--Banach theorem for seminorms: if `(X, A)` is
a `p`-McShane--Whitney pair and `g : A →ₗ[ℝ] ℝ` satisfies `∀ a : A, g a ≤ p a`, then
`seminormMWLowerExt p A 1 g` is a superlinear `(p, 1)`-Lipschitz extension of `g` bounded above by
`p`. -/
theorem seminormMWLowerExt_hahnBanach_of_le (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) (g : A →ₗ[ℝ] ℝ) (hle : ∀ a : A, g a ≤ p a.1) :
    let gLower := seminormMWLowerExt p (A : Set X) 1 g
    IsSuperlinearMap gLower ∧ (∀ a : A, gLower a = g a) ∧
      IsSeminormLipschitzWith p 1 gLower ∧ (∀ x : X, gLower x ≤ p x) := by
  dsimp only
  have hg_lip := (isSeminormLipschitzOn_one_of_le_seminorm p A g hle).2
  obtain ⟨hl_lip, -, hl_coe, -, -, -⟩ := seminormMcShaneWhitney_extension hMW hg_lip
  refine ⟨seminormMWLowerExt_isSuperlinearMap p A hMW g hg_lip, hl_coe, hl_lip, fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := (isSeminormMWPair_iff.mp hMW 1 zero_lt_one g hg_lip x).1
  rw [seminormMWLowerExt_apply, hs.csSup_eq]
  refine hs.le_iff.mpr ?_; rintro _ ⟨a, rfl⟩
  linarith [hle a, seminorm_apply_le_add_sub p x a.1]
/-- Literal second part of the McShane--Whitney analytic Hahn--Banach theorem for seminorms: if
`(X, A)` is a `p`-McShane--Whitney pair and `g : A →ₗ[ℝ] ℝ` satisfies `∀ a : A, p a ≤ g a` (which
forces `g = 0` and `p|_A = 0`), then `seminormMWUpperExt p A 1 g` is a sublinear
`(p, 1)`-Lipschitz extension of `g` satisfying `∀ x : X, p x ≤ seminormMWUpperExt p A 1 g x`. -/
theorem seminormMWUpperExt_hahnBanach_of_ge_literal (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) (g : A →ₗ[ℝ] ℝ) (hge : ∀ a : A, p a.1 ≤ g a) :
    let gUpper := seminormMWUpperExt p (A : Set X) 1 g
    IsSublinearMap gUpper ∧ (∀ a : A, gUpper a = g a) ∧
      IsSeminormLipschitzWith p 1 gUpper ∧ (∀ x : X, p x ≤ gUpper x) ∧
      (∀ a : A, g a = 0 ∧ p a.1 = 0) := by
  dsimp only
  have hzero : ∀ a : A, g a = 0 ∧ p a.1 = 0 := fun a ↦ by
    have h1 := apply_nonneg p a.1; have h2 := hge a
    have h3 : p a.1 ≤ -g a := by
      simpa only [map_neg, Submodule.coe_neg, map_neg_eq_map] using hge (-a)
    exact ⟨by linarith, by linarith⟩
  have hg_lip : IsSeminormLipschitzOn p (A : Set X) 1 g := ⟨zero_le_one, fun a b ↦ by
    rw [(hzero a).1, (hzero b).1, sub_self, abs_zero, one_mul]; exact apply_nonneg p _⟩
  obtain ⟨-, hu_lip, -, hu_coe, -, -⟩ := seminormMcShaneWhitney_extension hMW hg_lip
  refine ⟨seminormMWUpperExt_isSublinearMap p A hMW g hg_lip, hu_coe, hu_lip, fun x ↦ ?_, hzero⟩
  obtain ⟨i, hi⟩ := (isSeminormMWPair_iff.mp hMW 1 zero_lt_one g hg_lip x).2
  rw [seminormMWUpperExt_apply, hi.csInf_eq]
  refine hi.ge_iff.mpr ?_; rintro _ ⟨a, rfl⟩
  have htri : p x ≤ p (x - a.1) + p a.1 := by
    simpa only [sub_add_cancel] using map_add_le_add p (x - a.1) a.1
  linarith [(hzero a).1, (hzero a).2]
/-- Literal italicized McShane--Whitney analytic Hahn--Banach theorem for seminorms: both the
`∀ a ∈ A, g(a) ≤ p(a)` superlinear extension clause and the `∀ a ∈ A, g(a) ≥ p(a)` sublinear
extension clause hold. -/
theorem seminormHahnBanach_mw_literal (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) (g : A →ₗ[ℝ] ℝ) :
    ((∀ a : A, g a ≤ p a.1) →
      ∃ gLower : X → ℝ, IsSuperlinearMap gLower ∧ (∀ a : A, gLower a = g a) ∧
        gLower ∈ seminormLipWithSet p 1 ∧ ∀ x : X, gLower x ≤ p x) ∧
    ((∀ a : A, p a.1 ≤ g a) →
      ∃ gUpper : X → ℝ, IsSublinearMap gUpper ∧ (∀ a : A, gUpper a = g a) ∧
        gUpper ∈ seminormLipWithSet p 1 ∧ ∀ x : X, p x ≤ gUpper x) := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · obtain ⟨hsup, hcoe, hlip, hb⟩ := seminormMWLowerExt_hahnBanach_of_le p A hMW g hle
    exact ⟨seminormMWLowerExt p (A : Set X) 1 g, hsup, hcoe, hlip, hb⟩
  · obtain ⟨hsub, hcoe, hlip, hb, -⟩ := seminormMWUpperExt_hahnBanach_of_ge_literal p A hMW g hge
    exact ⟨seminormMWUpperExt p (A : Set X) 1 g, hsub, hcoe, hlip, hb⟩
/-- Non-degenerate dual sublinear McShane--Whitney Hahn--Banach theorem for seminorms: if `(X, A)`
is a `p`-McShane--Whitney pair and `g : A →ₗ[ℝ] ℝ` satisfies `∀ a : A, -p a ≤ g a` (equivalently
`∀ a : A, g a ≤ p a`), then `seminormMWUpperExt p A 1 g` is a sublinear `(p, 1)`-Lipschitz
extension of `g` satisfying `-p x ≤ seminormMWUpperExt p A 1 g x ≤ p x` for all `x : X`. -/
theorem seminormMWUpperExt_hahnBanach_of_neg_le (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) (g : A →ₗ[ℝ] ℝ) (hge : ∀ a : A, -p a.1 ≤ g a) :
    let gUpper := seminormMWUpperExt p (A : Set X) 1 g
    IsSublinearMap gUpper ∧ (∀ a : A, gUpper a = g a) ∧
      IsSeminormLipschitzWith p 1 gUpper ∧ (∀ x : X, -p x ≤ gUpper x ∧ gUpper x ≤ p x) := by
  dsimp only
  have hle : ∀ a : A, g a ≤ p a.1 := fun a ↦ by
    have h := hge (-a); rw [map_neg, Submodule.coe_neg, map_neg_eq_map] at h; linarith
  have hg_lip := (isSeminormLipschitzOn_one_of_le_seminorm p A g hle).2
  obtain ⟨-, hu_lip, -, hu_coe, -, -⟩ := seminormMcShaneWhitney_extension hMW hg_lip
  refine ⟨seminormMWUpperExt_isSublinearMap p A hMW g hg_lip, hu_coe, hu_lip, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := (isSeminormMWPair_iff.mp hMW 1 zero_lt_one g hg_lip x).2
  rw [seminormMWUpperExt_apply, hi.csInf_eq]
  refine ⟨hi.ge_iff.mpr ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; linarith [hge a, seminorm_apply_le_add_sub p x a.1]
  · have h0 : i ≤ g 0 + 1 * p (x - (0 : A).1) := hi.le_of_mem ⟨0, rfl⟩
    rwa [map_zero, Submodule.coe_zero, sub_zero, one_mul, zero_add] at h0
/-- Symmetric dual McShane--Whitney Hahn--Banach sandwich for seminorms: under
`∀ a : A, g a ≤ p a`, `(seminormMWLowerExt p A 1 g, seminormMWUpperExt p A 1 g)` is a pair of
superlinear and sublinear `(p, 1)`-Lipschitz extensions of `g` satisfying
`-p x ≤ g*(x) ≤ *g(x) ≤ p x` for all `x : X`. -/
theorem seminormHahnBanach_mw_dual (p : Seminorm ℝ X) (A : Submodule ℝ X)
    (hMW : IsSeminormMWPair p (A : Set X)) (g : A →ₗ[ℝ] ℝ) (hle : ∀ a : A, g a ≤ p a.1) :
    let gLower := seminormMWLowerExt p (A : Set X) 1 g
    let gUpper := seminormMWUpperExt p (A : Set X) 1 g
    IsSuperlinearMap gLower ∧ IsSublinearMap gUpper ∧
      (∀ a : A, gLower a = g a ∧ gUpper a = g a) ∧
      IsSeminormLipschitzWith p 1 gLower ∧ IsSeminormLipschitzWith p 1 gUpper ∧
      (∀ x : X, -p x ≤ gLower x ∧ gLower x ≤ gUpper x ∧ gUpper x ≤ p x) := by
  dsimp only
  obtain ⟨hneg, hg_lip⟩ := isSeminormLipschitzOn_one_of_le_seminorm p A g hle
  obtain ⟨hsup, hl_coe, hl_lip, _⟩ := seminormMWLowerExt_hahnBanach_of_le p A hMW g hle
  obtain ⟨hsub, hu_coe, hu_lip, hu_b⟩ := seminormMWUpperExt_hahnBanach_of_neg_le p A hMW g hneg
  obtain ⟨-, -, -, -, hbr, -⟩ := seminormMcShaneWhitney_extension hMW hg_lip
  refine ⟨hsup, hsub, fun a ↦ ⟨hl_coe a, hu_coe a⟩, hl_lip, hu_lip, fun x ↦ ?_⟩
  have hlu := (hbr _ hu_lip hu_coe x).1
  have hl0 : -p x ≤ seminormMWLowerExt p (A : Set X) 1 g x := by
    obtain ⟨s, hs⟩ := (isSeminormMWPair_iff.mp hMW 1 zero_lt_one g hg_lip x).1
    rw [seminormMWLowerExt_apply, hs.csSup_eq]
    have h0 : g 0 - 1 * p (x - (0 : A).1) ≤ s := hs.le_of_mem ⟨0, rfl⟩
    rwa [map_zero, Submodule.coe_zero, sub_zero, one_mul, zero_sub] at h0
  exact ⟨hl0, hlu, (hu_b x).2⟩

end VectorSpaceSeminorm

/-! ### Non-vacuity witness for seminorm Hahn-Banach extensions on `ℝ × ℝ` -/
/-- Second-coordinate seminorm `p(x, y) = |y|` on `ℝ × ℝ`. -/
def sndAbsSeminorm : Seminorm ℝ (ℝ × ℝ) :=
  Seminorm.of (fun q : ℝ × ℝ ↦ |q.2|) (fun q₁ q₂ ↦ abs_add_le q₁.2 q₂.2)
    (fun c q ↦ by rw [Prod.smul_snd, smul_eq_mul, abs_mul, Real.norm_eq_abs])

lemma sndAbsSeminorm_def :
    sndAbsSeminorm = Seminorm.of (fun q : ℝ × ℝ ↦ |q.2|) (fun q₁ q₂ ↦ abs_add_le q₁.2 q₂.2)
      (fun c q ↦ by rw [Prod.smul_snd, smul_eq_mul, abs_mul, Real.norm_eq_abs]) := by rfl
@[simp, grind =] lemma sndAbsSeminorm_apply (q : ℝ × ℝ) : sndAbsSeminorm q = |q.2| := by rfl
/-- Concrete non-vacuity witness on `ℝ × ℝ` with `sndAbsSeminorm` and `A = ℝ × {0}` showing that
both branches (`g ≤ p` and `p ≤ g`) of `seminormHahnBanach_mw_literal` are jointly inhabited on a
nonzero subspace for a nonzero seminorm. -/
theorem prodFirstAxis_seminormHahnBanach_witness :
    let A : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
    sndAbsSeminorm (0, 1) = 1 ∧ ((1 : ℝ), (0 : ℝ)) ∈ A ∧
    IsSeminormMWPair sndAbsSeminorm (A : Set (ℝ × ℝ)) ∧
    (∀ a : A, (0 : A →ₗ[ℝ] ℝ) a ≤ sndAbsSeminorm a.1) ∧
    (∀ a : A, sndAbsSeminorm a.1 ≤ (0 : A →ₗ[ℝ] ℝ) a) ∧
    seminormMWUpperExt sndAbsSeminorm (A : Set (ℝ × ℝ)) 1 (0 : A →ₗ[ℝ] ℝ) (0, 1) = 1 ∧
    seminormMWLowerExt sndAbsSeminorm (A : Set (ℝ × ℝ)) 1 (0 : A →ₗ[ℝ] ℝ) (0, 1) = -1 := by
  dsimp only
  let A : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  have hp01 : sndAbsSeminorm (0, 1) = 1 := by simp
  have hMW : IsSeminormMWPair sndAbsSeminorm (A : Set (ℝ × ℝ)) :=
    isSeminormMWPair_iff_nonempty.mpr ⟨0, A.zero_mem⟩
  have hle : ∀ a : A, (0 : A →ₗ[ℝ] ℝ) a ≤ sndAbsSeminorm a.1 := fun _ ↦ apply_nonneg _ _
  have hge : ∀ a : A, sndAbsSeminorm a.1 ≤ (0 : A →ₗ[ℝ] ℝ) a := fun a ↦ by
    have ha2 : a.1.2 = 0 := LinearMap.mem_ker.mp a.2; simp [ha2]
  obtain ⟨-, -, -, hu_ge, -⟩ :=
    seminormMWUpperExt_hahnBanach_of_ge_literal sndAbsSeminorm A hMW 0 hge
  obtain ⟨-, -, -, -, -, hdual⟩ := seminormHahnBanach_mw_dual sndAbsSeminorm A hMW 0 hle
  have hu_val :
      seminormMWUpperExt sndAbsSeminorm (A : Set (ℝ × ℝ)) 1 (0 : A →ₗ[ℝ] ℝ) (0, 1) = 1 :=
    le_antisymm ((hdual (0, 1)).2.2.trans_eq hp01) (by have h := hu_ge (0, 1); rwa [hp01] at h)
  have hl_le :
      seminormMWLowerExt sndAbsSeminorm (A : Set (ℝ × ℝ)) 1 (0 : A →ₗ[ℝ] ℝ) (0, 1) ≤ -1 := by
    have hg0_lip := (isSeminormLipschitzOn_one_of_le_seminorm sndAbsSeminorm A 0 hle).2
    obtain ⟨s, hs⟩ := (isSeminormMWPair_iff.mp hMW 1 zero_lt_one (0 : A →ₗ[ℝ] ℝ) hg0_lip (0, 1)).1
    rw [seminormMWLowerExt_apply, hs.csSup_eq]; refine hs.le_iff.mpr ?_
    rintro _ ⟨a, rfl⟩; simp [show a.1.2 = 0 from LinearMap.mem_ker.mp a.2]
  exact ⟨hp01, LinearMap.mem_ker.mpr rfl, hMW, hle, hge, hu_val,
    le_antisymm hl_le (by have h := (hdual (0, 1)).1; rw [hp01] at h; exact h)⟩
end SeminormMcShaneWhitney
end Papers.arxiv_1804_06757

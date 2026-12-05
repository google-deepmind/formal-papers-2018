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

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Uniform `C^r` Convergence and Composition Estimates on Compact Sets

Self-contained `C^r` (`r ≥ 2`) uniform-convergence-on-compact-sets machinery used in Section 8
(`Convergence.lean`) of Díaz–Pérez, *Hénon-like families and blender-horseshoes at non-transverse
heterodimensional cycles* (`arXiv:1806.06409v1`).

## Main declarations

* `TendstoCrOnCompact`, `TendstoCrOnCompacts`: uniform `C^r` convergence on compact subsets of
  `ℝ³`, together with closure under local congruence, addition, scalar multiplication, coordinate
  projections, multiplication, and `C¹` closeness (`TendstoCrOnCompact.to_c1_ball`).
* `iteratedFDeriv_comp_affine_orderTwo`: uniform `C^r` bounds for `H (b_k + L_k x)` and
  `H (b_k + L_k x) - H (b_k)` when `H` vanishes to order at least two at `0`.
* `iteratedFDeriv_comp_orderTwo_bound`: uniform `O(s_k²)` `C^r` bound for `H ∘ g_k` when `H`
  vanishes to order at least two at `0` and `g_k` has uniform `C^r` scale `s_k → 0`.
* `tendstoCrOnCompact_tangency_comp`: uniform `C^r` convergence of `A_k⁻² * H (u_k + v_k)` to `0`
  for every `r ≥ 2` (including `r = 2`) when `H` satisfies `IsTangencyRemainderAtZero H`, `u_k`
  lies along the `x`-axis at scale `B_k = o(A_k)`, and `v_k` lies in the `(y, z)`-plane at scale
  `A_k → 0`.
-/

public section

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Uniform `C^r` Convergence on Compact Sets -/

/-- Uniform `C^r` convergence of `φ k` to `ψ` on a compact set `K ⊆ ℝ³`: `ψ` and eventually all
`φ k` are `C^r` on an open neighborhood `W ⊇ K`, and every `j`-th Fréchet derivative (`j ≤ r`)
of `φ k - ψ` tends to `0` uniformly on `K`. -/
def TendstoCrOnCompact (r : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℕ → E3 → F) (ψ : E3 → F) (K : Set E3) : Prop :=
  (∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ (r : ℕ∞) ψ W ∧
    ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ k) W) ∧
  ∀ j ≤ r, ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (fun x ↦ φ k x - ψ x) p‖ < ε

/-- Uniform `C^r` convergence of `φ k` to `ψ` on all compact subsets of `ℝ³`. -/
def TendstoCrOnCompacts (r : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℕ → E3 → F) (ψ : E3 → F) : Prop :=
  ∀ K : Set E3, IsCompact K → TendstoCrOnCompact r φ ψ K

lemma tendstoCrOnCompact_iff (r : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℕ → E3 → F) (ψ : E3 → F) (K : Set E3) :
    TendstoCrOnCompact r φ ψ K ↔
      (∃ W : Set E3, IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ (r : ℕ∞) ψ W ∧
        ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ k) W) ∧
      ∀ j ≤ r, ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ j (fun x ↦ φ k x - ψ x) p‖ < ε := Iff.rfl

lemma tendstoCrOnCompacts_iff (r : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℕ → E3 → F) (ψ : E3 → F) :
    TendstoCrOnCompacts r φ ψ ↔ ∀ K : Set E3, IsCompact K → TendstoCrOnCompact r φ ψ K := Iff.rfl

section BasicCr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_eq_of_eqOn_open {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set E3} (hW : IsOpen W) {f g : E3 → G} (heq : ∀ x ∈ W, f x = g x) {p : E3} (hp : p ∈ W)
    (j : ℕ) : iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p :=
  ((Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨W, hW.mem_nhds hp, heq⟩).iteratedFDeriv ℝ j).self_of_nhds

private lemma iteratedFDeriv_zero_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (j : ℕ) (p : E3) : iteratedFDeriv ℝ j (fun _ : E3 ↦ (0 : G)) p = 0 := by
  rcases j with _ | j <;> [ (ext; simp); simp ]

lemma TendstoCrOnCompact.congr_eventually_nhds {r : ℕ} {φ₁ φ₂ : ℕ → E3 → F} {ψ : E3 → F}
    {K W : Set E3} (hW : IsOpen W) (hKW : K ⊆ W)
    (heq : ∀ᶠ k in atTop, ∀ p ∈ W, φ₁ k p = φ₂ k p) :
    TendstoCrOnCompact r φ₁ ψ K ↔ TendstoCrOnCompact r φ₂ ψ K := by
  have hdir : ∀ {α β : ℕ → E3 → F}, (∀ᶠ k in atTop, ∀ p ∈ W, α k p = β k p) →
      TendstoCrOnCompact r α ψ K → TendstoCrOnCompact r β ψ K := fun hEq h ↦ by
    rcases h with ⟨⟨W₁, hW₁, hKW₁, hψ₁, hα₁⟩, hderiv⟩
    refine ⟨⟨W ∩ W₁, hW.inter hW₁, subset_inter hKW hKW₁, hψ₁.mono inter_subset_right, ?_⟩,
      fun j hj ε hε ↦ ?_⟩
    · filter_upwards [hα₁, hEq] with k hk hke
      exact (hk.mono inter_subset_right).congr fun x hx ↦ (hke x hx.1).symm
    · filter_upwards [hderiv j hj ε hε, hEq] with k hk hke p hp
      rw [iteratedFDeriv_eq_of_eqOn_open hW
        (fun x hx ↦ congrArg (· - ψ x) (hke x hx).symm) (hKW hp) j]; exact hk p hp
  exact ⟨hdir heq, hdir (heq.mono fun _ hk p hp ↦ (hk p hp).symm)⟩

lemma TendstoCrOnCompact.zero {r : ℕ} (K : Set E3) :
    TendstoCrOnCompact r (fun _ _ ↦ (0 : F)) (fun _ ↦ (0 : F)) K :=
  ⟨⟨univ, isOpen_univ, subset_univ K, contDiffOn_const,
      Eventually.of_forall fun _ ↦ contDiffOn_const⟩,
    fun j _ ε hε ↦ Filter.Eventually.of_forall fun _ p _ ↦ by
      have h0 : (fun _ : E3 ↦ (0 : F) - 0) = fun _ ↦ (0 : F) := by funext; simp
      rw [h0, iteratedFDeriv_zero_const]; simpa using hε⟩

lemma TendstoCrOnCompact.add {r : ℕ} {φ₁ φ₂ : ℕ → E3 → F} {ψ₁ ψ₂ : E3 → F} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hφ₁ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ₁ k) W)
    (hφ₂ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ₂ k) W)
    (hψ₁ : ContDiffOn ℝ (r : ℕ∞) ψ₁ W) (hψ₂ : ContDiffOn ℝ (r : ℕ∞) ψ₂ W)
    (h1 : TendstoCrOnCompact r φ₁ ψ₁ K) (h2 : TendstoCrOnCompact r φ₂ ψ₂ K) :
    TendstoCrOnCompact r (fun k x ↦ φ₁ k x + φ₂ k x) (fun x ↦ ψ₁ x + ψ₂ x) K := by
  refine ⟨⟨W, hW, hKW, hψ₁.add hψ₂, (hφ₁.and hφ₂).mono fun _ ⟨c1, c2⟩ ↦ c1.add c2⟩,
    fun j hj ε hε ↦ ?_⟩
  filter_upwards [h1.2 j hj (ε / 2) (half_pos hε), h2.2 j hj (ε / 2) (half_pos hε),
    hφ₁, hφ₂] with k hk1 hk2 hcd1 hcd2 p hp
  have hd1 : ContDiffAt ℝ j (fun x ↦ φ₁ k x - ψ₁ x) p :=
    ((hcd1.sub hψ₁).contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
  have hd2 : ContDiffAt ℝ j (fun x ↦ φ₂ k x - ψ₂ x) p :=
    ((hcd2.sub hψ₂).contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
  have hfn : (fun x ↦ φ₁ k x + φ₂ k x - (ψ₁ x + ψ₂ x)) =
      (fun x ↦ φ₁ k x - ψ₁ x) + (fun x ↦ φ₂ k x - ψ₂ x) := by funext x; simp [Pi.add_apply]; abel
  rw [hfn, iteratedFDeriv_add_apply hd1 hd2]
  exact (norm_add_le _ _).trans_lt (by linarith [hk1 p hp, hk2 p hp])

lemma TendstoCrOnCompact.const_smul {r : ℕ} {φ : ℕ → E3 → F} {ψ : E3 → F} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hφ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ k) W)
    (hψ : ContDiffOn ℝ (r : ℕ∞) ψ W) (c : ℝ) (h : TendstoCrOnCompact r φ ψ K) :
    TendstoCrOnCompact r (fun k x ↦ c • φ k x) (fun x ↦ c • ψ x) K := by
  refine ⟨⟨W, hW, hKW, contDiffOn_const.smul hψ, hφ.mono fun _ hc ↦ contDiffOn_const.smul hc⟩,
    fun j hj ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; exact Filter.Eventually.of_forall fun k p _ ↦ by
      rw [show (fun x : E3 ↦ (0 : ℝ) • φ k x - (0 : ℝ) • ψ x) = fun _ ↦ (0 : F) by funext; simp,
        iteratedFDeriv_zero_const]; simpa using hε
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    filter_upwards [h.2 j hj (ε / |c|) (div_pos hε hcpos), hφ] with k hk hcd p hp
    have hd : ContDiffAt ℝ j (fun x ↦ φ k x - ψ x) p :=
      ((hcd.sub hψ).contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
    rw [show (fun x ↦ c • φ k x - c • ψ x) = c • (fun x ↦ φ k x - ψ x) by
      funext x; simp [Pi.smul_apply, smul_sub], iteratedFDeriv_const_smul_apply hd, norm_smul,
      Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_left (hk p hp) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')

lemma TendstoCrOnCompact.sub {r : ℕ} {φ₁ φ₂ : ℕ → E3 → F} {ψ₁ ψ₂ : E3 → F} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hφ₁ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ₁ k) W)
    (hφ₂ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ₂ k) W)
    (hψ₁ : ContDiffOn ℝ (r : ℕ∞) ψ₁ W) (hψ₂ : ContDiffOn ℝ (r : ℕ∞) ψ₂ W)
    (h1 : TendstoCrOnCompact r φ₁ ψ₁ K) (h2 : TendstoCrOnCompact r φ₂ ψ₂ K) :
    TendstoCrOnCompact r (fun k x ↦ φ₁ k x - φ₂ k x) (fun x ↦ ψ₁ x - ψ₂ x) K := by
  have h := h1.add hW hKW hφ₁ (hφ₂.mono fun k hk ↦ contDiffOn_const.smul hk) hψ₁
    (contDiffOn_const.smul hψ₂) (h2.const_smul hW hKW hφ₂ hψ₂ (-1))
  simpa [sub_eq_add_neg] using h

lemma TendstoCrOnCompact.add_zero {r : ℕ} {φ ρ : ℕ → E3 → F} {ψ : E3 → F} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hφ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ k) W)
    (hρ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (ρ k) W)
    (hψ : ContDiffOn ℝ (r : ℕ∞) ψ W)
    (h1 : TendstoCrOnCompact r φ ψ K) (h2 : TendstoCrOnCompact r ρ (fun _ ↦ 0) K) :
    TendstoCrOnCompact r (fun k x ↦ φ k x + ρ k x) ψ K := by
  have h := h1.add hW hKW hφ hρ hψ contDiffOn_const h2
  rwa [show (fun x ↦ ψ x + (0 : F)) = ψ by funext x; exact _root_.add_zero (ψ x)] at h

/-- Coordinatewise characterization of `TendstoCrOnCompact` for `ℝ³`-valued maps. -/
theorem TendstoCrOnCompact.vec3_iff {r : ℕ} {φ : ℕ → E3 → E3} {ψ : E3 → E3} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (hφ : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ k) W)
    (hψ : ContDiffOn ℝ (r : ℕ∞) ψ W) :
    TendstoCrOnCompact r φ ψ K ↔
      TendstoCrOnCompact r (fun k x ↦ φ k x 0) (fun x ↦ ψ x 0) K ∧
      TendstoCrOnCompact r (fun k x ↦ φ k x 1) (fun x ↦ ψ x 1) K ∧
      TendstoCrOnCompact r (fun k x ↦ φ k x 2) (fun x ↦ ψ x 2) K := by
  have hproj (i : Fin 3) : ‖(EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  constructor
  · intro h
    have hcoord (i : Fin 3) :
        TendstoCrOnCompact r (fun k x ↦ φ k x i) (fun x ↦ ψ x i) K := by
      refine ⟨⟨W, hW, hKW,
        (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hψ,
        hφ.mono fun _ hc ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hc⟩,
        fun j hj ε hε ↦ ?_⟩
      filter_upwards [h.2 j hj ε hε, hφ] with k hk hcd p hp
      have hd : ContDiffAt ℝ j (fun x ↦ φ k x - ψ x) p :=
        ((hcd.sub hψ).contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
      have hfn : (fun x ↦ φ k x i - ψ x i) =
          (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) ∘ (fun x ↦ φ k x - ψ x) := rfl
      rw [hfn]
      have hle := (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
        hd (by exact_mod_cast le_rfl)
      exact (hle.trans (mul_le_of_le_one_left (norm_nonneg _) (hproj i))).trans_lt (hk p hp)
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨W, hW, hKW, hψ, hφ⟩, fun j hj ε hε ↦ ?_⟩
    let e0 : E3 := vec3 1 0 0; let e1 : E3 := vec3 0 1 0; let e2 : E3 := vec3 0 0 1
    have hnorm_e : ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ ‖e2‖ = 1 :=
      ⟨by nlinarith [show ‖e0‖ ^ 2 = 1 by simp [e0, norm_vec3_sq], norm_nonneg e0],
       by nlinarith [show ‖e1‖ ^ 2 = 1 by simp [e1, norm_vec3_sq], norm_nonneg e1],
       by nlinarith [show ‖e2‖ ^ 2 = 1 by simp [e2, norm_vec3_sq], norm_nonneg e2]⟩
    filter_upwards [h0.2 j hj (ε / 3) (by positivity), h1.2 j hj (ε / 3) (by positivity),
      h2.2 j hj (ε / 3) (by positivity), hφ] with k hk0 hk1 hk2 hcd p hp
    have hd : ∀ i : Fin 3, ContDiffAt ℝ j (fun x ↦ φ k x i - ψ x i) p := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p
        (((hcd.sub hψ).contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)))
    let sm (v : E3) : ℝ →L[ℝ] E3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    have hsm_norm (v : E3) (hv : ‖v‖ = 1) : ‖sm v‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp [sm, norm_smul, hv]
    let f0 : E3 → E3 := sm e0 ∘ fun x ↦ φ k x 0 - ψ x 0
    let f1 : E3 → E3 := sm e1 ∘ fun x ↦ φ k x 1 - ψ x 1
    let f2 : E3 → E3 := sm e2 ∘ fun x ↦ φ k x 2 - ψ x 2
    have hfn : (fun x ↦ φ k x - ψ x) = (f0 + f1) + f2 := by
      funext x; apply vec3_ext <;> simp [f0, f1, f2, sm, e0, e1, e2]
    have hc0 : ContDiffAt ℝ j f0 p := (sm e0).contDiff.contDiffAt.comp p (hd 0)
    have hc1 : ContDiffAt ℝ j f1 p := (sm e1).contDiff.contDiffAt.comp p (hd 1)
    have hc2 : ContDiffAt ℝ j f2 p := (sm e2).contDiff.contDiffAt.comp p (hd 2)
    have hc01 : ContDiffAt ℝ j (f0 + f1) p := hc0.add hc1
    rw [hfn, iteratedFDeriv_add_apply hc01 hc2, iteratedFDeriv_add_apply hc0 hc1]
    have hb : ∀ {v : E3} {i : Fin 3}, ‖v‖ = 1 →
        ‖iteratedFDeriv ℝ j (fun x ↦ φ k x i - ψ x i) p‖ < ε / 3 →
        ‖iteratedFDeriv ℝ j (sm v ∘ fun x ↦ φ k x i - ψ x i) p‖ < ε / 3 := fun hv hki ↦
      ((sm _).norm_iteratedFDeriv_comp_left (hd _) (by exact_mod_cast le_rfl)).trans_lt <|
        (mul_le_of_le_one_left (norm_nonneg _) (hsm_norm _ hv)).trans_lt hki
    linarith [(norm_add_le (iteratedFDeriv ℝ j f0 p + iteratedFDeriv ℝ j f1 p)
      (iteratedFDeriv ℝ j f2 p)).trans (add_le_add (norm_add_le _ _) le_rfl),
      hb hnorm_e.1 (hk0 p hp), hb hnorm_e.2.1 (hk1 p hp), hb hnorm_e.2.2 (hk2 p hp)]

/-- Uniform `C^r` convergence (`1 ≤ r`) implies eventual `C¹`-closeness on `K` (used to invoke
`PaperLib.Dynamics.IsStrictCuBlenderMap.exists_c1_ball` in Corollary 1). -/
theorem TendstoCrOnCompact.to_c1_ball {r : ℕ} (hr : 1 ≤ r) {φ : ℕ → E3 → E3} {ψ : E3 → E3}
    {K W : Set E3} (hW : IsOpen W) (hKW : K ⊆ W)
    (hφ : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (φ k) W) (hψ : ContDiffOn ℝ 1 ψ W)
    (h : TendstoCrOnCompact r φ ψ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, (∀ p ∈ K, ‖φ k p - ψ p‖ < δ) ∧
      (∀ p ∈ K, ‖fderiv ℝ (φ k) p - fderiv ℝ ψ p‖ < δ) := by
  filter_upwards [h.2 0 (Nat.zero_le r) δ hδ, h.2 1 hr δ hδ, hφ] with k hk0 hk1 hcd
  refine ⟨fun p hp ↦ by simpa [norm_iteratedFDeriv_zero] using hk0 p hp, fun p hp ↦ ?_⟩
  have hd1 := (hcd.contDiffAt (hW.mem_nhds (hKW hp))).differentiableAt one_ne_zero
  have hd2 := (hψ.contDiffAt (hW.mem_nhds (hKW hp))).differentiableAt one_ne_zero
  have h1 := hk1 p hp
  rw [norm_iteratedFDeriv_one, show (fun x ↦ φ k x - ψ x) = φ k - ψ from rfl,
    fderiv_sub hd1 hd2] at h1; exact h1

/-- If `c k → c₀` in `ℝ` and `g` is `C^r`, then `c k • g → c₀ • g` in `C^r` on any compact `K`. -/
theorem TendstoCrOnCompact.smul_tendsto {r : ℕ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) {g : E3 → F} (hg : ContDiff ℝ (r : ℕ∞) g)
    {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r (fun k x ↦ c k • g x) (fun x ↦ c₀ • g x) K := by
  refine ⟨⟨univ, isOpen_univ, subset_univ K, contDiffOn_const.smul hg.contDiffOn,
    Eventually.of_forall fun _ ↦ contDiffOn_const.smul hg.contDiffOn⟩, fun j hj ε hε ↦ ?_⟩
  obtain ⟨A, hA0, hAb⟩ := hg.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ hK (subset_univ K) (n := r)
  have hApos : 0 < A + 1 := by linarith
  have hdiff : Tendsto (fun k ↦ |c k - c₀|) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hc
  filter_upwards [hdiff.eventually (Iio_mem_nhds (div_pos hε hApos))] with k hk p hp
  have hfn : (fun x ↦ c k • g x - c₀ • g x) = (c k - c₀) • g := by
    funext x; simp [Pi.smul_apply, sub_smul]
  rw [hfn, iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by exact_mod_cast hj)),
    norm_smul, Real.norm_eq_abs]
  calc |c k - c₀| * ‖iteratedFDeriv ℝ j g p‖
      ≤ |c k - c₀| * (A + 1) :=
        mul_le_mul_of_nonneg_left ((hAb j hj p hp).trans (by linarith)) (abs_nonneg _)
    _ < (ε / (A + 1)) * (A + 1) := mul_lt_mul_of_pos_right hk hApos
    _ = ε := div_mul_cancel₀ ε hApos.ne'

/-- If `c k → 0` in `ℝ` and `g` is `C^r`, then `c k • g → 0` in `C^r` on any compact `K`. -/
theorem TendstoCrOnCompact.smul_tendsto_zero {r : ℕ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) {g : E3 → F} (hg : ContDiff ℝ (r : ℕ∞) g)
    {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r (fun k x ↦ c k • g x) (fun _ ↦ 0) K := by
  simpa only [zero_smul] using TendstoCrOnCompact.smul_tendsto hc hg hK

/-- Product rule for `C^r` convergence to `0`: if `a k` has uniformly bounded `≤ r` derivatives on
`K` and `b k → 0` in `C^r` on `K`, then `a k * b k → 0` in `C^r` on `K`. -/
theorem TendstoCrOnCompact.mul_zero_of_bdd {r : ℕ} {a b : ℕ → E3 → ℝ} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W)
    (ha_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (a k) W)
    (hb_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (b k) W)
    (ha_bdd : ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (a k) p‖ ≤ M)
    (hb : TendstoCrOnCompact r b (fun _ ↦ 0) K) :
    TendstoCrOnCompact r (fun k x ↦ a k x * b k x) (fun _ ↦ 0) K := by
  refine ⟨⟨W, hW, hKW, contDiffOn_const, (ha_cd.and hb_cd).mono fun _ ⟨ca, cb⟩ ↦ ca.mul cb⟩,
    fun j hj ε hε ↦ ?_⟩
  have hall : ∃ M > 0, ∀ᶠ k in atTop, ∀ i ≤ j, ∀ p ∈ K, ‖iteratedFDeriv ℝ i (a k) p‖ ≤ M := by
    choose M hMpos hMb using fun i : Fin (j + 1) ↦ ha_bdd i.1 (Nat.le_of_lt_succ i.2 |>.trans hj)
    refine ⟨(Finset.univ.sup' Finset.univ_nonempty M) + 1, by
      have h0 : 0 < M ⟨0, Nat.zero_lt_succ j⟩ := hMpos _
      linarith [Finset.le_sup' M (Finset.mem_univ (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1)))], ?_⟩
    filter_upwards [Filter.eventually_all.mpr hMb] with k hk i hi p hp
    have hle := Finset.le_sup' M (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1)))
    exact (hk ⟨i, Nat.lt_succ_of_le hi⟩ p hp).trans (by linarith)
  obtain ⟨M, hMpos, hMa⟩ := hall
  let S : ℝ := (2 : ℝ) ^ j * M + 1
  have hSpos : 0 < S := by positivity
  have hb_all : ∀ᶠ k in atTop, ∀ i ≤ j, ∀ p ∈ K, ‖iteratedFDeriv ℝ i (b k) p‖ < ε / S := by
    have hev : ∀ᶠ k in atTop, ∀ i : Fin (j + 1), ∀ p ∈ K,
        ‖iteratedFDeriv ℝ i.1 (b k) p‖ < ε / S :=
      Filter.eventually_all.mpr fun i ↦ by
        simpa only [sub_zero] using
          hb.2 i.1 ((Nat.le_of_lt_succ i.2).trans hj) (ε / S) (div_pos hε hSpos)
    filter_upwards [hev] with k hk i hi p hp
    exact hk ⟨i, Nat.lt_succ_of_le hi⟩ p hp
  filter_upwards [ha_cd, hb_cd, hMa, hb_all] with k hca hcb hka hkb p hp
  simp only [sub_zero]
  have hle := norm_iteratedFDerivWithin_mul_le hca hcb hW.uniqueDiffOn (hKW hp) (n := j)
    (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hW (hKW hp)] at hle
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i (a k) W p‖ * ‖iteratedFDerivWithin ℝ (j - i) (b k) W p‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * (ε / S) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW (hKW hp),
      iteratedFDerivWithin_of_isOpen (j - i) hW (hKW hp)]
    have hnn : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hka i hij p hp) hnn)
      (hkb (j - i) (Nat.sub_le j i) p hp).le (norm_nonneg _) (mul_nonneg hnn hMpos.le)
  have hbin : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * (ε / S) =
      (2 : ℝ) ^ j * M * (ε / S) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2; exact_mod_cast Nat.sum_range_choose j
  have hlt : (2 : ℝ) ^ j * M * (ε / S) < ε :=
    (mul_lt_mul_of_pos_right (by dsimp [S]; linarith) (div_pos hε hSpos)).trans_eq
      (mul_div_cancel₀ ε hSpos.ne')
  exact (hle.trans (hsum.trans_eq hbin)).trans_lt hlt

end BasicCr

/-! ### 2. Auxiliary `C^r` Composition and MVT Estimates -/

section CompHelpers

private lemma mvt_norm_sub_le_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E3 → G} {R M : ℝ}
    (hdiff : ∀ x ∈ ball (0 : E3) R, DifferentiableAt ℝ Φ x)
    (hbd : ∀ x ∈ ball (0 : E3) R, ‖fderiv ℝ Φ x‖ ≤ M)
    {x y : E3} (hx : x ∈ ball (0 : E3) R) (hy : y ∈ ball (0 : E3) R) :
    ‖Φ x - Φ y‖ ≤ M * ‖x - y‖ :=
  (convex_ball (0 : E3) R).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hy hx

private lemma orderTwo_local_bounds {H : E3 → ℝ} {U : Set E3} {r : ℕ} (hr : 2 ≤ r)
    (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U) (hH : ContDiffOn ℝ (r : ℕ∞) H U)
    (hOrd : IsOrderTwoAtZero H) :
    ∃ R > 0, ∃ M > 0, ball (0 : E3) R ⊆ U ∧
      (∀ i ≤ r, ∀ x ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i H x‖ ≤ M) ∧
      (∀ x ∈ ball (0 : E3) R, ‖fderiv ℝ H x‖ ≤ M * ‖x‖) ∧
      (∀ x ∈ ball (0 : E3) R, |H x| ≤ M * ‖x‖ ^ 2) := by
  have hH_at : ContDiffAt ℝ (r : ℕ∞) H 0 := hH.contDiffAt (hU_open.mem_nhds hU_zero)
  obtain ⟨R₁, hR₁, hballU⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hU_zero)
  obtain ⟨R₂, hR₂, A, hA⟩ :=
    (hH_at.of_le (by exact_mod_cast le_rfl)).exists_ball_bound_iteratedFDeriv
  let R := min R₁ R₂; have hR : 0 < R := lt_min hR₁ hR₂
  let M := max A 0 + 1; have hM : 0 < M := by dsimp [M]; linarith [le_max_right A 0]
  have hsub : ball (0 : E3) R ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hballU
  have hbd : ∀ i ≤ r, ∀ x ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i H x‖ ≤ M := fun i hi x hx ↦
    (hA i hi x (ball_subset_ball (min_le_right _ _) hx)).trans (by linarith [le_max_left A 0])
  have hfd_diff : ∀ x ∈ ball (0 : E3) R, DifferentiableAt ℝ (fderiv ℝ H) x := fun x hx ↦
    ((hH.contDiffAt (hU_open.mem_nhds (hsub hx))).fderiv_right (m := (1 : ℕ∞))
      (by exact_mod_cast hr)).differentiableAt one_ne_zero
  have hfd_le : ∀ x ∈ ball (0 : E3) R, ‖fderiv ℝ H x‖ ≤ M * ‖x‖ := fun x hx ↦ by
    have h2 : ∀ y ∈ ball (0 : E3) R, ‖fderiv ℝ (fderiv ℝ H) y‖ ≤ M := fun y hy ↦ by
      have heq := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := H) (n := 1) (x := y)
      rw [norm_iteratedFDeriv_one] at heq; rw [heq]; exact hbd 2 hr y hy
    simpa [hOrd.2] using mvt_norm_sub_le_ball hfd_diff h2 hx (mem_ball_self hR)
  have hval_le : ∀ x ∈ ball (0 : E3) R, |H x| ≤ M * ‖x‖ ^ 2 := fun x hx ↦ by
    have hdiff : ∀ y ∈ ball (0 : E3) R, DifferentiableAt ℝ H y := fun y hy ↦
      (hH.contDiffAt (hU_open.mem_nhds (hsub hy))).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))
    have hseg : ∀ y ∈ segment ℝ (0 : E3) x, ‖fderiv ℝ H y‖ ≤ M * ‖x‖ := fun y hy ↦ by
      rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [smul_zero, zero_add]
      have hty : t • x ∈ ball (0 : E3) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
        exact (mul_le_of_le_one_left (norm_nonneg x) ht1).trans_lt (mem_ball_zero_iff.mp hx)
      calc ‖fderiv ℝ H (t • x)‖ ≤ M * ‖t • x‖ := hfd_le _ hty
        _ = M * (t * ‖x‖) := by rw [norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg x) ht1) hM.le
    have hconv := (convex_segment (0 : E3) x).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hdiff y ((convex_ball (0 : E3) R).segment_subset (mem_ball_self hR) hx hy))
      hseg (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
    rw [hOrd.1, sub_zero, sub_zero, Real.norm_eq_abs] at hconv
    linarith [show M * ‖x‖ * ‖x‖ = M * ‖x‖ ^ 2 by ring]
  exact ⟨R, hR, M, hM, hsub, hbd, hfd_le, hval_le⟩

private lemma norm_iteratedFDeriv_clm_comp_le_open {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {W : Set E3} (hW : IsOpen W) {p : E3} (hp : p ∈ W)
    {A : E3 → E3 →L[ℝ] G} {B : E3 → E3 →L[ℝ] E3} {n : ℕ}
    (hA : ContDiffOn ℝ (n : ℕ∞) A W) (hB : ContDiffOn ℝ (n : ℕ∞) B W) :
    ‖iteratedFDeriv ℝ n (fun x ↦ (A x).comp (B x)) p‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (n - i) B p‖ := by
  have hle :=
    (ContinuousLinearMap.compL ℝ E3 E3 G).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hA hB hW.uniqueDiffOn hp (by exact_mod_cast le_rfl)
      (ContinuousLinearMap.norm_compL_le ℝ E3 E3 G)
  rw [iteratedFDerivWithin_of_isOpen n hW hp] at hle
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen i hW hp, iteratedFDerivWithin_of_isOpen (n - i) hW hp]

private lemma norm_iteratedFDeriv_comp_succ_le_open {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {W U : Set E3} (hW : IsOpen W) (hU : IsOpen U) {p : E3} (hp : p ∈ W)
    {Φ : E3 → G} {g : E3 → E3} {l : ℕ}
    (hg_maps : MapsTo g W U)
    (hΦ : ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) Φ U)
    (hg : ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) g W) :
    ‖iteratedFDeriv ℝ (l + 1) (fun x ↦ Φ (g x)) p‖ ≤
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ Φ (g x)) p‖ *
        ‖iteratedFDeriv ℝ (l - i + 1) g p‖ := by
  have hne : (((l + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have heq_fderiv : ∀ x ∈ W,
      fderiv ℝ (fun y ↦ Φ (g y)) x = (fderiv ℝ Φ (g x)).comp (fderiv ℝ g x) :=
    fun x hx ↦ ((hΦ.contDiffAt (hU.mem_nhds (hg_maps hx))).differentiableAt hne
      |>.hasFDerivAt.comp x
      ((hg.contDiffAt (hW.mem_nhds hx)).differentiableAt hne).hasFDerivAt).fderiv
  have hnorm1 : ‖iteratedFDeriv ℝ (l + 1) (fun x ↦ Φ (g x)) p‖ =
      ‖iteratedFDeriv ℝ l (fun x ↦ (fderiv ℝ Φ (g x)).comp (fderiv ℝ g x)) p‖ := by
    rw [← norm_iteratedFDeriv_fderiv]
    exact congrArg norm (iteratedFDeriv_eq_of_eqOn_open hW heq_fderiv hp l)
  have hΦ' : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ Φ) U := fun u hu ↦
    ((hΦ.contDiffAt (hU.mem_nhds hu)).fderiv_right (m := (l : ℕ∞))
      (by exact_mod_cast le_rfl)).contDiffWithinAt
  have hA : ContDiffOn ℝ (l : ℕ∞) (fun x ↦ fderiv ℝ Φ (g x)) W :=
    hΦ'.comp (hg.of_le (by exact_mod_cast Nat.le_succ l)) hg_maps
  have hB : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ g) W := fun x hx ↦
    ((hg.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := (l : ℕ∞))
      (by exact_mod_cast le_rfl)).contDiffWithinAt
  rw [hnorm1]
  refine (norm_iteratedFDeriv_clm_comp_le_open hW hp hA hB).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_iteratedFDeriv_fderiv]

private lemma norm_iteratedFDeriv_comp_scale_aux :
    ∀ (m : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {W U : Set E3}, IsOpen W → IsOpen U → ∀ {Φ : E3 → G} {g : ℕ → E3 → E3}
      {s : ℕ → ℝ}, (∀ k, 0 ≤ s k) → Tendsto s atTop (𝓝 0) →
      ∀ {R M : ℝ}, 0 < R → 0 < M → ball (0 : E3) R ⊆ U →
      ContDiffOn ℝ (m : ℕ∞) Φ U →
      (∀ i ≤ m, ∀ u ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i Φ u‖ ≤ M) →
      (∀ᶠ k in atTop, ContDiffOn ℝ (m : ℕ∞) (g k) W) →
      (∀ i ≤ m, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ i (g k) p‖ ≤ C * s k) →
      1 ≤ m → ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
        ‖iteratedFDeriv ℝ m (fun x ↦ Φ (g k x)) p‖ ≤ C * s k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ _ W U hW hU Φ g s hs0 hs_lim R M hR hM hball hΦ hΦ_bd hg_cd hg_scale hm1
    rcases m with _ | l
    · omega
    obtain ⟨C0, hC0, hC0_ev⟩ := hg_scale 0 (Nat.zero_le _)
    have hmaps_ball : ∀ᶠ k in atTop, ∀ p ∈ W, g k p ∈ ball (0 : E3) R := by
      filter_upwards [hC0_ev, hs_lim.eventually (Iio_mem_nhds (div_pos hR hC0))] with k hk hs p hp
      rw [mem_ball_zero_iff]
      have h0 : ‖g k p‖ ≤ C0 * s k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
      exact h0.trans_lt ((mul_lt_mul_of_pos_left hs hC0).trans_eq (mul_div_cancel₀ R hC0.ne'))
    have hΦ' : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ Φ) U := fun u hu ↦
      ((hΦ.contDiffAt (hU.mem_nhds hu)).fderiv_right (m := (l : ℕ∞))
        (by exact_mod_cast le_rfl)).contDiffWithinAt
    have hΦ'_bd : ∀ i ≤ l, ∀ u ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) u‖ ≤ M :=
      fun i hi u hu ↦ by
        rw [norm_iteratedFDeriv_fderiv]
        exact hΦ_bd (i + 1) (Nat.succ_le_succ hi) u hu
    have hA_bdd : ∀ i : Fin (l + 1), ∃ D > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
        ‖iteratedFDeriv ℝ i.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ ≤ D := by
      intro ⟨i, hi⟩
      rcases i with _ | i'
      · refine ⟨M, hM, ?_⟩
        filter_upwards [hmaps_ball] with k hk p hp
        simpa [norm_iteratedFDeriv_zero] using hΦ'_bd 0 (Nat.zero_le l) (g k p) (hk p hp)
      · have hile : i' + 1 ≤ l := Nat.le_of_lt_succ hi
        obtain ⟨D, hD, hDev⟩ := ih (i' + 1) hi hW hU hs0 hs_lim hR hM hball
          (hΦ'.of_le (by exact_mod_cast hile))
          (fun a ha ↦ hΦ'_bd a (ha.trans hile))
          (hg_cd.mono fun k hk ↦ hk.of_le (by exact_mod_cast (hile.trans (Nat.le_succ l))))
          (fun a ha ↦ hg_scale a (ha.trans (hile.trans (Nat.le_succ l))))
          (Nat.succ_pos i')
        refine ⟨D, hD, ?_⟩
        filter_upwards [hDev, hs_lim.eventually (Iio_mem_nhds one_pos)] with k hk hs p hp
        exact (hk p hp).trans (mul_le_of_le_one_right hD.le hs.le)
    choose DA hDApos hDAev using hA_bdd
    choose DB hDBpos hDBev using fun i : Fin (l + 1) ↦ hg_scale (l - i.1 + 1) (by omega)
    let C : ℝ := (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DA i * DB i) + 1
    have hCpos : 0 < C := by
      have hnn : 0 ≤ ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DA i * DB i :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDApos i).le) (hDBpos i).le
      dsimp [C]; linarith
    refine ⟨C, hCpos, ?_⟩
    filter_upwards [hg_cd, hmaps_ball, Filter.eventually_all.mpr hDAev,
      Filter.eventually_all.mpr hDBev] with k hcd hmb hka hkb p hp
    have hcomp := norm_iteratedFDeriv_comp_succ_le_open hW hU hp
      (fun x hx ↦ hball (hmb x hx)) hΦ hcd
    refine hcomp.trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (l.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ Φ (g k x)) p‖ *
      ‖iteratedFDeriv ℝ (l - i + 1) (g k) p‖)]
    have hsum : ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) *
        ‖iteratedFDeriv ℝ i.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ *
        ‖iteratedFDeriv ℝ (l - i.1 + 1) (g k) p‖ ≤
        (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DA i * DB i) * s k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn : 0 ≤ (l.choose i.1 : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (hka i p hp) hnn) (hkb i p hp)
        (norm_nonneg _) (mul_nonneg hnn (hDApos i).le)
      linarith [show (l.choose i.1 : ℝ) * DA i * (DB i * s k) =
        (l.choose i.1 : ℝ) * DA i * DB i * s k by ring]
    exact hsum.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hs0 k))

end CompHelpers

/-! ### 3. Affine and General Order-2 Composition Bounds -/

section OrderTwoComp

/-- Uniform `C^r` bounds for an order-2 function `H` composed with affine maps `x ↦ b k + L k x`,
both directly and with the constant term `H (b k)` subtracted. -/
theorem iteratedFDeriv_comp_affine_orderTwo {r : ℕ} (hr : 2 ≤ r) {U : Set E3}
    (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U) {H : E3 → ℝ}
    (hH : ContDiffOn ℝ (r : ℕ∞) H U) (hOrd : IsOrderTwoAtZero H)
    {K : Set E3} (hK : IsCompact K)
    {b : ℕ → E3} {L : ℕ → (E3 →L[ℝ] E3)} {s t : ℕ → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (ht0 : ∀ k, 0 ≤ t k)
    (hs_lim : Tendsto s atTop (𝓝 0)) (ht_lim : Tendsto t atTop (𝓝 0))
    {Cb CL Cr : ℝ} (hCb : 0 < Cb) (hCL : 0 < CL) (hCr : 0 < Cr)
    (hb_bd : ∀ᶠ k in atTop, ‖b k‖ ≤ Cb * s k)
    (hL_bd : ∀ᶠ k in atTop, ‖L k‖ ≤ CL * t k)
    (ht_le : ∀ᶠ k in atTop, t k ≤ Cr * s k) :
    (∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ H (b k + L k x)) p‖ ≤
        M * (if j = 0 then s k ^ 2 else if j = 1 then s k * t k else t k ^ j)) ∧
    (∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ H (b k + L k x) - H (b k)) p‖ ≤ M * (s k * t k)) := by
  obtain ⟨R, hR, M0, hM0, hballU, hHbd, hHfd, hHval⟩ :=
    orderTwo_local_bounds hr hU_open hU_zero hH hOrd
  obtain ⟨BK, hBK⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B := max BK 0 + 1
  have hBpos : 0 < B := by dsimp [B]; linarith [le_max_right BK 0]
  have hpB : ∀ p ∈ K, ‖p‖ ≤ B := fun p hp ↦ by
    have h1 := mem_closedBall_zero_iff.mp (hBK hp)
    dsimp [B]; linarith [le_max_left BK 0]
  let Cs := Cb + CL * Cr * B
  have hCs : 0 < Cs := by positivity
  have hmaps : ∀ᶠ k in atTop, b k ∈ ball (0 : E3) R ∧ ‖b k‖ ≤ Cs * s k ∧
      ∀ p ∈ K, b k + L k p ∈ ball (0 : E3) R ∧ ‖b k + L k p‖ ≤ Cs * s k := by
    filter_upwards [hb_bd, hL_bd, ht_le,
      hs_lim.eventually (Iio_mem_nhds (div_pos hR hCs))] with k hbk hLk htk hs
    have hCb_le : Cb ≤ Cs := by dsimp [Cs]; linarith [show 0 ≤ CL * Cr * B by positivity]
    have hbn_le : ‖b k‖ ≤ Cs * s k := hbk.trans (mul_le_mul_of_nonneg_right hCb_le (hs0 k))
    have hbn : ‖b k‖ < R :=
      hbn_le.trans_lt ((mul_lt_mul_of_pos_left hs hCs).trans_eq (mul_div_cancel₀ R hCs.ne'))
    refine ⟨mem_ball_zero_iff.mpr hbn, hbn_le, fun p hp ↦ ?_⟩
    have hnorm : ‖b k + L k p‖ ≤ Cs * s k := by
      have hLp : ‖L k p‖ ≤ CL * t k * B :=
        ((L k).le_opNorm p).trans
          (mul_le_mul hLk (hpB p hp) (norm_nonneg p) (mul_nonneg hCL.le (ht0 k)))
      have hLp2 : CL * t k * B ≤ CL * Cr * B * s k := by
        have := mul_le_mul_of_nonneg_left htk (mul_nonneg hCL.le hBpos.le)
        linarith
      exact (norm_add_le _ _).trans (by dsimp [Cs]; linarith)
    exact ⟨mem_ball_zero_iff.mpr (hnorm.trans_lt
      ((mul_lt_mul_of_pos_left hs hCs).trans_eq (mul_div_cancel₀ R hCs.ne'))), hnorm⟩
  have hderiv_affine : ∀ (k j : ℕ) (p : E3), j ≤ r → b k + L k p ∈ ball (0 : E3) R →
      ‖iteratedFDeriv ℝ j (fun x ↦ H (b k + L k x)) p‖ ≤
        ‖iteratedFDeriv ℝ j H (b k + L k p)‖ * ‖L k‖ ^ j := by
    intro k j p hj hmem
    have hU_shift : IsOpen ((fun y ↦ b k + y) ⁻¹' U) :=
      hU_open.preimage (continuous_const.add continuous_id)
    have hpre : IsOpen ((L k) ⁻¹' ((fun y ↦ b k + y) ⁻¹' U)) := hU_shift.preimage (L k).continuous
    have hH_shift : ContDiffOn ℝ (j : ℕ∞) (fun y ↦ H (b k + y)) ((fun y ↦ b k + y) ⁻¹' U) :=
      (hH.of_le (by exact_mod_cast hj)).comp (contDiffOn_const.add contDiffOn_id)
        (mapsTo_preimage _ _)
    have hshift : iteratedFDeriv ℝ j (fun x ↦ H (b k + L k x)) p =
        (iteratedFDeriv ℝ j (fun y ↦ H (b k + y)) (L k p)).compContinuousLinearMap fun _ ↦ L k := by
      have heq := (L k).iteratedFDerivWithin_comp_right hH_shift hU_shift.uniqueDiffOn
        hpre.uniqueDiffOn (hballU hmem) (by exact_mod_cast le_rfl)
      rw [iteratedFDerivWithin_of_isOpen j hpre (hballU hmem),
        iteratedFDerivWithin_of_isOpen j hU_shift (hballU hmem)] at heq
      exact heq
    have htrans : iteratedFDeriv ℝ j (fun y ↦ H (b k + y)) (L k p) =
        iteratedFDeriv ℝ j H (b k + L k p) := by
      simpa using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) j (b k) (L k p)
    rw [hshift, htrans]
    simpa using (iteratedFDeriv ℝ j H (b k + L k p)).norm_compContinuousLinearMap_le (fun _ ↦ L k)
  have hpart1 : ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ H (b k + L k x)) p‖ ≤
        M * (if j = 0 then s k ^ 2 else if j = 1 then s k * t k else t k ^ j) := by
    intro j hj
    rcases j with _ | j
    · refine ⟨M0 * Cs ^ 2, by positivity, ?_⟩
      filter_upwards [hmaps] with k hk p hp
      simp only [↓reduceIte, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h1 := hHval _ (hk.2.2 p hp).1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hk.2.2 p hp).2 2
      nlinarith
    · rcases j with _ | j
      · refine ⟨M0 * Cs * CL, by positivity, ?_⟩
        filter_upwards [hmaps, hL_bd] with k hk hLk p hp
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have h1 := hderiv_affine k 1 p hj (hk.2.2 p hp).1
        conv_rhs at h1 => rw [norm_iteratedFDeriv_one, pow_one]
        have h2 := (hHfd _ (hk.2.2 p hp).1).trans (mul_le_mul_of_nonneg_left (hk.2.2 p hp).2 hM0.le)
        calc ‖iteratedFDeriv ℝ 1 (fun x ↦ H (b k + L k x)) p‖
            ≤ ‖fderiv ℝ H (b k + L k p)‖ * ‖L k‖ := h1
          _ ≤ (M0 * (Cs * s k)) * (CL * t k) :=
              mul_le_mul h2 hLk (norm_nonneg _) (mul_nonneg hM0.le (mul_nonneg hCs.le (hs0 k)))
          _ = M0 * Cs * CL * (s k * t k) := by ring
      · refine ⟨M0 * CL ^ (j + 2), by positivity, ?_⟩
        filter_upwards [hmaps, hL_bd] with k hk hLk p hp
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show j + 1 + 1 ≠ 1 by omega]
        have h1 := hderiv_affine k (j + 2) p hj (hk.2.2 p hp).1
        have h2 := hHbd (j + 2) hj _ (hk.2.2 p hp).1
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hLk (j + 2)
        rw [mul_pow] at h3
        calc ‖iteratedFDeriv ℝ (j + 2) (fun x ↦ H (b k + L k x)) p‖
            ≤ ‖iteratedFDeriv ℝ (j + 2) H (b k + L k p)‖ * ‖L k‖ ^ (j + 2) := h1
          _ ≤ M0 * (CL ^ (j + 2) * t k ^ (j + 2)) :=
              mul_le_mul h2 h3 (pow_nonneg (norm_nonneg _) _) hM0.le
          _ = M0 * CL ^ (j + 2) * t k ^ (j + 2) := by ring
  refine ⟨hpart1, fun j hj ↦ ?_⟩
  rcases j with _ | j
  · refine ⟨M0 * Cs * CL * B, by positivity, ?_⟩
    filter_upwards [hmaps, hL_bd] with k hk hLk p hp
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hdiff : ∀ y ∈ ball (0 : E3) R, DifferentiableAt ℝ H y := fun y hy ↦
      (hH.contDiffAt (hU_open.mem_nhds (hballU hy))).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))
    have hseg : ∀ y ∈ segment ℝ (b k) (b k + L k p), ‖fderiv ℝ H y‖ ≤ M0 * (Cs * s k) := by
      intro y hy
      have hyb : y ∈ ball (0 : E3) R :=
        (convex_ball (0 : E3) R).segment_subset hk.1 (hk.2.2 p hp).1 hy
      rw [segment_eq_image] at hy
      rcases hy with ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hny : ‖(1 - u) • b k + u • (b k + L k p)‖ ≤ Cs * s k := by
        calc ‖(1 - u) • b k + u • (b k + L k p)‖
            ≤ ‖(1 - u) • b k‖ + ‖u • (b k + L k p)‖ := norm_add_le _ _
          _ = (1 - u) * ‖b k‖ + u * ‖b k + L k p‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
          _ ≤ (1 - u) * (Cs * s k) + u * (Cs * s k) := by nlinarith [hk.2.1, (hk.2.2 p hp).2]
          _ = Cs * s k := by ring
      exact (hHfd _ hyb).trans (mul_le_mul_of_nonneg_left hny hM0.le)
    have hmvt := (convex_segment (b k) (b k + L k p)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hdiff y ((convex_ball (0 : E3) R).segment_subset hk.1 (hk.2.2 p hp).1 hy))
      hseg (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    have hLp : ‖L k p‖ ≤ CL * t k * B :=
      ((L k).le_opNorm p).trans
        (mul_le_mul hLk (hpB p hp) (norm_nonneg p) (mul_nonneg hCL.le (ht0 k)))
    calc |H (b k + L k p) - H (b k)| ≤ M0 * (Cs * s k) * ‖L k p‖ := hmvt
      _ ≤ M0 * (Cs * s k) * (CL * t k * B) :=
          mul_le_mul_of_nonneg_left hLp (mul_nonneg hM0.le (mul_nonneg hCs.le (hs0 k)))
      _ = M0 * Cs * CL * B * (s k * t k) := by ring
  · obtain ⟨M1, hM1, h1ev⟩ := hpart1 (j + 1) hj
    have hsub_const (k : ℕ) (p : E3) (hmem : b k + L k p ∈ ball (0 : E3) R) :
        iteratedFDeriv ℝ (j + 1) (fun x ↦ H (b k + L k x) - H (b k)) p =
          iteratedFDeriv ℝ (j + 1) (fun x ↦ H (b k + L k x)) p := by
      have hcd : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞) (fun x ↦ H (b k + L k x)) p :=
        ((hH.contDiffAt (hU_open.mem_nhds (hballU hmem))).of_le (by exact_mod_cast hj)).comp p
          (contDiff_const.add (L k).contDiff).contDiffAt
      change iteratedFDeriv ℝ (j + 1) ((fun x ↦ H (b k + L k x)) - fun _ ↦ H (b k)) p = _
      simp [iteratedFDeriv_sub_apply hcd contDiffAt_const, iteratedFDeriv_succ_const]
    rcases j with _ | j
    · refine ⟨M1, hM1, ?_⟩
      filter_upwards [hmaps, h1ev] with k hk h1 p hp
      rw [hsub_const k p (hk.2.2 p hp).1]
      simpa using h1 p hp
    · refine ⟨M1 * Cr, by positivity, ?_⟩
      filter_upwards [hmaps, h1ev, ht_le, ht_lim.eventually (Iio_mem_nhds one_pos)] with
          k hk h1 htk ht1 p hp
      rw [hsub_const k p (hk.2.2 p hp).1]
      have h1' : ‖iteratedFDeriv ℝ (j + 2) (fun x ↦ H (b k + L k x)) p‖ ≤ M1 * t k ^ (j + 2) := by
        simpa [show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 1 by omega] using h1 p hp
      have hpow : t k ^ (j + 2) ≤ Cr * (s k * t k) := by
        have hle1 : t k ^ j ≤ 1 := pow_le_one₀ (ht0 k) ht1.le
        have h2 : t k ^ j * (t k * t k) ≤ 1 * (t k * t k) :=
          mul_le_mul_of_nonneg_right hle1 (mul_nonneg (ht0 k) (ht0 k))
        nlinarith [htk, ht0 k, show t k ^ (j + 2) = t k ^ j * (t k * t k) by ring]
      exact h1'.trans (by nlinarith)

/-- General order-2 `C^r` composition bound: if `H` is `C^r` (`2 ≤ r`), `IsOrderTwoAtZero H`,
and `g k` has uniform `C^r` scale `s k → 0` on open `W ⊇ K`, then `H ∘ g k` has uniform `C^r`
bound `O(s k ^ 2)` on `K`. -/
theorem iteratedFDeriv_comp_orderTwo_bound {r : ℕ} (hr : 2 ≤ r) {U : Set E3}
    (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U) {H : E3 → ℝ}
    (hH : ContDiffOn ℝ (r : ℕ∞) H U) (hOrd : IsOrderTwoAtZero H)
    {K W : Set E3} (hW : IsOpen W) (hKW : K ⊆ W)
    {g : ℕ → E3 → E3} {s : ℕ → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (hs_lim : Tendsto s atTop (𝓝 0))
    (hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (g k) W)
    (hg_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (g k) p‖ ≤ C * s k) :
    ∀ j ≤ r, ∃ M > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ H (g k x)) p‖ ≤ M * s k ^ 2 := by
  obtain ⟨R, hR, M0, hM0, hballU, hHbd, hHfd, hHval⟩ :=
    orderTwo_local_bounds hr hU_open hU_zero hH hOrd
  obtain ⟨C0, hC0, hC0_ev⟩ := hg_scale 0 (Nat.zero_le r)
  have hmaps_ball : ∀ᶠ k in atTop, ∀ p ∈ W, g k p ∈ ball (0 : E3) R := by
    filter_upwards [hC0_ev, hs_lim.eventually (Iio_mem_nhds (div_pos hR hC0))] with k hk hs p hp
    rw [mem_ball_zero_iff]
    have h0 : ‖g k p‖ ≤ C0 * s k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
    exact h0.trans_lt ((mul_lt_mul_of_pos_left hs hC0).trans_eq (mul_div_cancel₀ R hC0.ne'))
  intro j hj
  rcases j with _ | l
  · refine ⟨M0 * C0 ^ 2, by positivity, ?_⟩
    filter_upwards [hmaps_ball, hC0_ev] with k hmb hk0 p hp
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 : ‖g k p‖ ≤ C0 * s k := by simpa [norm_iteratedFDeriv_zero] using hk0 p (hKW hp)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h0 2
    exact (hHval _ (hmb p (hKW hp))).trans (by nlinarith)
  · have hH' : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ H) U := fun u hu ↦
      ((hH.contDiffAt (hU_open.mem_nhds hu)).fderiv_right (m := (l : ℕ∞))
        (by exact_mod_cast hj)).contDiffWithinAt
    have hH'_bd : ∀ i ≤ l, ∀ u ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i (fderiv ℝ H) u‖ ≤ M0 :=
      fun i hi u hu ↦ by
        rw [norm_iteratedFDeriv_fderiv]
        exact hHbd (i + 1) ((Nat.succ_le_succ hi).trans hj) u hu
    have hA_scale : ∀ i : Fin (l + 1), ∃ DA > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
        ‖iteratedFDeriv ℝ i.1 (fun x ↦ fderiv ℝ H (g k x)) p‖ ≤ DA * s k := by
      intro ⟨i, hi⟩
      rcases i with _ | i'
      · refine ⟨M0 * C0, by positivity, ?_⟩
        filter_upwards [hmaps_ball, hC0_ev] with k hmb hk0 p hp
        rw [norm_iteratedFDeriv_zero]
        have h0 : ‖g k p‖ ≤ C0 * s k := by simpa [norm_iteratedFDeriv_zero] using hk0 p hp
        exact (hHfd _ (hmb p hp)).trans (by nlinarith)
      · have hile : i' + 1 ≤ l := Nat.le_of_lt_succ hi
        exact norm_iteratedFDeriv_comp_scale_aux (i' + 1) hW hU_open hs0 hs_lim hR hM0 hballU
          (hH'.of_le (by exact_mod_cast hile))
          (fun a ha ↦ hH'_bd a (ha.trans hile))
          (hg_cd.mono fun k hk ↦ hk.of_le (by exact_mod_cast (hile.trans (Nat.le_of_succ_le hj))))
          (fun a ha ↦ hg_scale a (ha.trans (hile.trans (Nat.le_of_succ_le hj))))
          (Nat.succ_pos i')
    choose DA hDApos hDAev using hA_scale
    choose DB hDBpos hDBev using fun i : Fin (l + 1) ↦ hg_scale (l - i.1 + 1) (by omega)
    let C : ℝ := (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DA i * DB i) + 1
    have hCpos : 0 < C := by
      have : 0 ≤ ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DA i * DB i := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDApos i).le) (hDBpos i).le
      dsimp [C]; linarith
    refine ⟨C, hCpos, ?_⟩
    filter_upwards [hg_cd, hmaps_ball, Filter.eventually_all.mpr hDAev,
      Filter.eventually_all.mpr hDBev] with k hcd hmb hka hkb p hp
    refine (norm_iteratedFDeriv_comp_succ_le_open hW hU_open (hKW hp)
      (fun x hx ↦ hballU (hmb x hx)) (hH.of_le (by exact_mod_cast hj))
      (hcd.of_le (by exact_mod_cast hj))).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (l.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ H (g k x)) p‖ *
      ‖iteratedFDeriv ℝ (l - i + 1) (g k) p‖)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg (s k)))
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ (l.choose i.1 : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (hka i p (hKW hp)) hnn)
      (hkb i p (hKW hp)) (norm_nonneg _) (mul_nonneg hnn (mul_nonneg (hDApos i).le (hs0 k)))
    linarith [show (l.choose i.1 : ℝ) * (DA i * s k) * (DB i * s k) =
      (l.choose i.1 : ℝ) * DA i * DB i * s k ^ 2 by ring]

end OrderTwoComp

/-! ### 4. Tangency-Remainder `C^r` Composition Convergence (All `r ≥ 2`) -/

section TangencyComp

private noncomputable def projYZ : E3 →L[ℝ] E3 := linearMap3 0 0 0 0 1 0 0 0 1
private lemma projYZ_apply (v : E3) : projYZ v = vec3 0 (v 1) (v 2) := by
  apply vec3_ext <;> simp [projYZ, linearMap3_apply]
private lemma projYZ_eq_self {v : E3} (hv : v 0 = 0) : projYZ v = v := by
  apply vec3_ext <;> simp [projYZ_apply, hv]
private lemma norm_projYZ_le_one : ‖projYZ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), projYZ_apply, norm_vec3_sq]
    conv_rhs => rw [← vec3_eta v]
    rw [norm_vec3_sq]; nlinarith [sq_nonneg (v 0)]

private lemma tangency_phi_deriv_zero {H : E3 → ℝ} {U : Set E3} {r : ℕ} (hr : 2 ≤ r)
    (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U) (hH : ContDiffOn ℝ (r : ℕ∞) H U)
    (hTan : IsTangencyRemainderAtZero H) :
    (fderiv ℝ (fun w ↦ (fderiv ℝ H w).comp projYZ) 0).comp projYZ = 0 := by
  let Lpost := (ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip projYZ
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ H) 0 :=
    ((hH.contDiffAt (hU_open.mem_nhds hU_zero)).fderiv_right (m := (1 : ℕ∞))
      (by exact_mod_cast hr)).differentiableAt one_ne_zero
  rw [show fderiv ℝ (fun w ↦ (fderiv ℝ H w).comp projYZ) 0 = Lpost.comp (fderiv ℝ (fderiv ℝ H) 0)
    from (Lpost.hasFDerivAt.comp 0 hfd_diff.hasFDerivAt).fderiv]
  ext v w
  simp only [ContinuousLinearMap.comp_apply, zero_apply, Lpost,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have h2 := hTan.2 (projYZ v) (projYZ w) (by simp [projYZ_apply]) (by simp [projYZ_apply])
  rw [show fderiv ℝ (fderiv ℝ H) 0 (projYZ v) (projYZ w) =
    iteratedFDeriv ℝ 2 H 0 ![projYZ v, projYZ w] by rw [iteratedFDeriv_two_apply]; rfl, h2]

private lemma tangency_phi_small_val {H : E3 → ℝ} {U : Set E3} {r : ℕ} (hr : 2 ≤ r)
    (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U) (hH : ContDiffOn ℝ (r : ℕ∞) H U)
    (hTan : IsTangencyRemainderAtZero H) {R : ℝ} (hR : 0 < R) (hballU : ball (0 : E3) R ⊆ U)
    (hΦ_cd : ContDiffOn ℝ ((r - 1 : ℕ) : ℕ∞) (fun w ↦ (fderiv ℝ H w).comp projYZ) U) :
    (∀ δ > 0, ∃ r' > 0, r' ≤ R ∧
      ∀ w ∈ ball (0 : E3) r', ‖(fderiv ℝ (fun y ↦ (fderiv ℝ H y).comp projYZ) w).comp projYZ‖ < δ) ∧
    (∀ δ > 0, ∃ r' > 0, r' ≤ R ∧
      ∀ w ∈ ball (0 : E3) r', w 0 = 0 → ‖(fderiv ℝ H w).comp projYZ‖ ≤ δ * ‖w‖) := by
  let Φ : E3 → (E3 →L[ℝ] ℝ) := fun w ↦ (fderiv ℝ H w).comp projYZ
  have hΦ_zero : Φ 0 = 0 := by simp [Φ, hTan.1.2]
  have hΦ_deriv0 : (fderiv ℝ Φ 0).comp projYZ = 0 :=
    tangency_phi_deriv_zero hr hU_open hU_zero hH hTan
  have hΦ_small_deriv : ∀ δ > 0, ∃ r' > 0, r' ≤ R ∧
      ∀ w ∈ ball (0 : E3) r', ‖(fderiv ℝ Φ w).comp projYZ‖ < δ := by
    intro δ hδ
    have hcont : ContinuousAt (fderiv ℝ Φ) 0 := ((hΦ_cd.contDiffAt (hU_open.mem_nhds hU_zero)).of_le
      (by exact_mod_cast (by omega : 1 ≤ r - 1))).continuousAt_fderiv one_ne_zero
    have hlim : Tendsto (fun w ↦ ‖fderiv ℝ Φ w - fderiv ℝ Φ 0‖) (𝓝 0) (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hcont.tendsto
    obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (hlim.eventually (Iio_mem_nhds hδ))
    refine ⟨min r' R, lt_min hr' hR, min_le_right _ _, fun w hw ↦ ?_⟩
    have hdiff : (fderiv ℝ Φ w).comp projYZ = (fderiv ℝ Φ w - fderiv ℝ Φ 0).comp projYZ := by
      rw [ContinuousLinearMap.sub_comp, hΦ_deriv0, sub_zero]
    rw [hdiff]
    exact ((fderiv ℝ Φ w - fderiv ℝ Φ 0).opNorm_comp_le projYZ).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) norm_projYZ_le_one).trans_lt
        (hball' (ball_subset_ball (min_le_left _ _) hw))
  refine ⟨hΦ_small_deriv, fun δ hδ ↦ ?_⟩
  obtain ⟨r', hr', hr'R, hbd'⟩ := hΦ_small_deriv δ hδ
  refine ⟨r', hr', hr'R, fun w hw hw0 ↦ ?_⟩
  let γ : ℝ → E3 →L[ℝ] ℝ := fun t ↦ Φ (t • w)
  have htw : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ ball (0 : E3) r' := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
  have hγ_hf : ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt γ ((fderiv ℝ Φ (t • w)).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w))
        t := fun t ht ↦ by
    have hΦ_at : DifferentiableAt ℝ Φ (t • w) :=
      ((hΦ_cd.contDiffAt (hU_open.mem_nhds (hballU (ball_subset_ball hr'R (htw t ht))))).of_le
        (by exact_mod_cast (by omega : 1 ≤ r - 1))).differentiableAt one_ne_zero
    exact hΦ_at.hasFDerivAt.comp t ((hasFDerivAt_id t).smul_const w)
  have hγ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ γ t‖ ≤ δ * ‖w‖ := fun t ht ↦ by
    rw [(hγ_hf t ht).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, map_smul, norm_smul]
    have hfw : ‖fderiv ℝ Φ (t • w) w‖ ≤ δ * ‖w‖ := by
      rw [show fderiv ℝ Φ (t • w) w = ((fderiv ℝ Φ (t • w)).comp projYZ) w by
        simp [projYZ_eq_self hw0]]
      exact (((fderiv ℝ Φ (t • w)).comp projYZ).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hbd' _ (htw t ht)).le (norm_nonneg w))
    calc ‖s‖ * ‖fderiv ℝ Φ (t • w) w‖ ≤ ‖s‖ * (δ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hfw (norm_nonneg s)
      _ = δ * ‖w‖ * ‖s‖ := by ring
  simpa [γ, hΦ_zero] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht ↦ (hγ_hf t ht).differentiableAt) hγ_bd
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)

private lemma tangency_phi_comp_oA {r : ℕ} (hr : 2 ≤ r) {U W : Set E3}
    (hU_open : IsOpen U) (hW : IsOpen W) {H : E3 → ℝ}
    (hH : ContDiffOn ℝ (r : ℕ∞) H U)
    {R M0 : ℝ} (hR : 0 < R) (hM0 : 0 < M0) (hballU : ball (0 : E3) R ⊆ U)
    (hHbd : ∀ i ≤ r, ∀ x ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i H x‖ ≤ M0)
    (hΦ_cd : ContDiffOn ℝ ((r - 1 : ℕ) : ℕ∞) (fun w ↦ (fderiv ℝ H w).comp projYZ) U)
    (hΦ_small_deriv : ∀ δ > 0, ∃ r' > 0, r' ≤ R ∧
      ∀ w ∈ ball (0 : E3) r', ‖(fderiv ℝ (fun y ↦ (fderiv ℝ H y).comp projYZ) w).comp projYZ‖ < δ)
    (hΦ_small_val : ∀ δ > 0, ∃ r' > 0, r' ≤ R ∧
      ∀ w ∈ ball (0 : E3) r', w 0 = 0 → ‖(fderiv ℝ H w).comp projYZ‖ ≤ δ * ‖w‖)
    {u v : ℕ → E3 → E3} {A B : ℕ → ℝ}
    (hApos : ∀ k, 0 < A k) (hB0 : ∀ k, 0 ≤ B k)
    (hA_lim : Tendsto A atTop (𝓝 0))
    (hBA_lim : Tendsto (fun k ↦ B k / A k) atTop (𝓝 0))
    (hu_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (u k) W)
    (hv_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (v k) W)
    (hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun x ↦ u k x + v k x) W)
    (hv_yz : ∀ k p, v k p 0 = 0)
    (hu_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (u k) p‖ ≤ C * B k)
    (hv_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (v k) p‖ ≤ C * A k)
    (hg_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
      ‖iteratedFDeriv ℝ j (fun x ↦ u k x + v k x) p‖ ≤ C * A k)
    (hmaps_g : ∀ᶠ k in atTop, ∀ p ∈ W, u k p + v k p ∈ ball (0 : E3) R)
    (hmaps_v : ∀ᶠ k in atTop, ∀ p ∈ W, v k p ∈ ball (0 : E3) R) :
    ∀ i ≤ r - 1, ∀ δ > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
      ‖iteratedFDeriv ℝ i (fun x ↦ (fderiv ℝ H (u k x + v k x)).comp projYZ) p‖ ≤ δ * A k := by
  let g : ℕ → E3 → E3 := fun k x ↦ u k x + v k x
  let Φ : E3 → (E3 →L[ℝ] ℝ) := fun w ↦ (fderiv ℝ H w).comp projYZ
  obtain ⟨Cg0, hCg0, hCg0_ev⟩ := hg_scale 0 (Nat.zero_le r)
  obtain ⟨Cv0, hCv0, hCv0_ev⟩ := hv_scale 0 (Nat.zero_le r)
  obtain ⟨Cu0, hCu0, hCu0_ev⟩ := hu_scale 0 (Nat.zero_le r)
  intro i hi
  rcases i with _ | m
  · intro δ hδ
    obtain ⟨r', hr', _, hval'⟩ := hΦ_small_val (δ / (2 * Cv0)) (by positivity)
    have hmaps_vr' : ∀ᶠ k in atTop, ∀ p ∈ W, v k p ∈ ball (0 : E3) r' := by
      filter_upwards [hCv0_ev, hA_lim.eventually (Iio_mem_nhds (div_pos hr' hCv0))] with
          k hk hA p hp
      rw [mem_ball_zero_iff]
      have h0 : ‖v k p‖ ≤ Cv0 * A k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
      exact h0.trans_lt ((mul_lt_mul_of_pos_left hA hCv0).trans_eq (mul_div_cancel₀ r' hCv0.ne'))
    have hΦ_lip : ∀ x y : E3, x ∈ ball (0 : E3) R → y ∈ ball (0 : E3) R →
        ‖Φ x - Φ y‖ ≤ M0 * ‖x - y‖ := fun x y hx hy ↦ by
      have hdiff : ∀ z ∈ ball (0 : E3) R, DifferentiableAt ℝ Φ z := fun z hz ↦
        ((hΦ_cd.contDiffAt (hU_open.mem_nhds (hballU hz))).of_le
          (by exact_mod_cast (by omega : 1 ≤ r - 1))).differentiableAt one_ne_zero
      have hbd : ∀ z ∈ ball (0 : E3) R, ‖fderiv ℝ Φ z‖ ≤ M0 := fun z hz ↦ by
        let Lpost := (ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip projYZ
        have hLpost : ‖Lpost‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
          simpa [Lpost] using (T.opNorm_comp_le projYZ).trans
            (mul_le_of_le_one_right (norm_nonneg T) norm_projYZ_le_one)
        have hfd_diff : DifferentiableAt ℝ (fderiv ℝ H) z :=
          ((hH.contDiffAt (hU_open.mem_nhds (hballU hz))).fderiv_right (m := (1 : ℕ∞))
            (by exact_mod_cast hr)).differentiableAt one_ne_zero
        have hfeq : fderiv ℝ Φ z = Lpost.comp (fderiv ℝ (fderiv ℝ H) z) :=
          (Lpost.hasFDerivAt.comp z hfd_diff.hasFDerivAt).fderiv
        rw [hfeq]
        have h2 : ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ M0 := by
          have heq := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := H) (n := 1) (x := z)
          rw [norm_iteratedFDeriv_one] at heq; rw [heq]; exact hHbd 2 hr z hz
        exact (Lpost.opNorm_comp_le _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hLpost).trans h2)
      exact mvt_norm_sub_le_ball hdiff hbd hx hy
    filter_upwards [hmaps_g, hmaps_v, hmaps_vr', hCu0_ev, hCv0_ev,
      hBA_lim.eventually (Iio_mem_nhds (div_pos (half_pos hδ) (mul_pos hM0 hCu0)))] with
        k hmg hmv hmvr hku hkv hba p hp
    rw [norm_iteratedFDeriv_zero]
    have h1 : ‖Φ (g k p) - Φ (v k p)‖ ≤ M0 * (Cu0 * B k) := by
      have hlip := hΦ_lip (g k p) (v k p) (hmg p hp) (hmv p hp)
      have hu0 : ‖u k p‖ ≤ Cu0 * B k := by simpa [norm_iteratedFDeriv_zero] using hku p hp
      rw [show g k p - v k p = u k p from add_sub_cancel_right _ _] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hu0 hM0.le)
    have h2 : ‖Φ (v k p)‖ ≤ (δ / 2) * A k := by
      have hv0 : ‖v k p‖ ≤ Cv0 * A k := by simpa [norm_iteratedFDeriv_zero] using hkv p hp
      calc ‖Φ (v k p)‖ ≤ (δ / (2 * Cv0)) * (Cv0 * A k) :=
            (hval' (v k p) (hmvr p hp) (hv_yz k p)).trans
              (mul_le_mul_of_nonneg_left hv0 (by positivity))
        _ = (δ / 2) * A k := by field_simp [hCv0.ne']
    have h1' : M0 * (Cu0 * B k) ≤ (δ / 2) * A k := by
      have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ (hApos k)).mp hba) (mul_pos hM0 hCu0)
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hM0 hCu0).ne'] at hlt
      linarith
    calc ‖Φ (g k p)‖ = ‖(Φ (g k p) - Φ (v k p)) + Φ (v k p)‖ := by abel_nf
      _ ≤ ‖Φ (g k p) - Φ (v k p)‖ + ‖Φ (v k p)‖ := norm_add_le _ _
      _ ≤ (δ / 2) * A k + (δ / 2) * A k := add_le_add (h1.trans h1') h2
      _ = δ * A k := by ring
  · intro δ hδ
    have hm_le : m + 1 ≤ r - 1 := hi
    have hΦ'_cd : ContDiffOn ℝ (m : ℕ∞) (fderiv ℝ Φ) U := fun w hw ↦
      ((hΦ_cd.contDiffAt (hU_open.mem_nhds hw)).fderiv_right (m := (m : ℕ∞))
        (by exact_mod_cast hm_le)).contDiffWithinAt
    have hΦ'_bd : ∀ a ≤ m, ∀ w ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ a (fderiv ℝ Φ) w‖ ≤ M0 := by
      intro a ha w hw
      let Lpost := (ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip projYZ
      have hLpost : ‖Lpost‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
        simpa [Lpost] using (T.opNorm_comp_le projYZ).trans
          (mul_le_of_le_one_right (norm_nonneg T) norm_projYZ_le_one)
      have hcd_fH : ContDiffAt ℝ ((a + 1 : ℕ) : ℕ∞) (fderiv ℝ H) w :=
        (hH.contDiffAt (hU_open.mem_nhds (hballU hw))).fderiv_right
          (m := ((a + 1 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega : a + 2 ≤ r))
      rw [norm_iteratedFDeriv_fderiv]
      have hle := Lpost.norm_iteratedFDeriv_comp_left hcd_fH (n := a + 1) (by exact_mod_cast le_rfl)
      have h2 : ‖iteratedFDeriv ℝ (a + 1) (fderiv ℝ H) w‖ ≤ M0 := by
        rw [norm_iteratedFDeriv_fderiv]
        exact hHbd (a + 2) (by omega) w hw
      exact (hle.trans (mul_le_of_le_one_left (norm_nonneg _) hLpost)).trans h2
    have hΦ'_comp_bdd : ∀ a : Fin (m + 1), ∃ D > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
        ‖iteratedFDeriv ℝ a.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ ≤
          D * (if a.1 = 0 then 1 else A k) := by
      intro ⟨a, ha⟩
      rcases a with _ | a'
      · refine ⟨M0, hM0, ?_⟩
        filter_upwards [hmaps_g] with k hmg p hp
        simpa [norm_iteratedFDeriv_zero] using hΦ'_bd 0 (Nat.zero_le m) (g k p) (hmg p hp)
      · have hale : a' + 1 ≤ m := Nat.le_of_lt_succ ha
        obtain ⟨D, hD, hDev⟩ := norm_iteratedFDeriv_comp_scale_aux (a' + 1) hW hU_open
          (fun k ↦ (hApos k).le) hA_lim hR hM0 hballU
          (hΦ'_cd.of_le (by exact_mod_cast hale))
          (fun t ht ↦ hΦ'_bd t (ht.trans hale))
          (hg_cd.mono fun k hk ↦ hk.of_le (by exact_mod_cast (by omega : a' + 1 ≤ r)))
          (fun t ht ↦ hg_scale t (by omega)) (Nat.succ_pos a')
        exact ⟨D, hD, hDev.mono fun k hk p hp ↦ by simpa using hk p hp⟩
    choose DΦ hDΦpos hDΦev using hΦ'_comp_bdd
    choose Du hDupos hDuev using fun a : Fin (m + 1) ↦ hu_scale (m - a.1 + 1) (by omega)
    choose Dv hDvpos hDvev using fun a : Fin (m + 1) ↦ hv_scale (m - a.1 + 1) (by omega)
    let Dv0 := Dv ⟨0, Nat.zero_lt_succ m⟩
    have hDv0pos : 0 < Dv0 := hDvpos ⟨0, Nat.zero_lt_succ m⟩
    obtain ⟨r', hr', _, hsmall⟩ := hΦ_small_deriv (δ / (3 * Dv0)) (by positivity)
    have hmaps_gr' : ∀ᶠ k in atTop, ∀ p ∈ W, g k p ∈ ball (0 : E3) r' := by
      filter_upwards [hCg0_ev, hA_lim.eventually (Iio_mem_nhds (div_pos hr' hCg0))] with
          k hk hA p hp
      rw [mem_ball_zero_iff]
      have h0 : ‖g k p‖ ≤ Cg0 * A k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
      exact h0.trans_lt ((mul_lt_mul_of_pos_left hA hCg0).trans_eq (mul_div_cancel₀ r' hCg0.ne'))
    let Su : ℝ := (∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Du a) + 1
    let Sv : ℝ := (∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Dv a) + 1
    have hSupos : 0 < Su := by
      have hnn : 0 ≤ ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Du a :=
        Finset.sum_nonneg fun a _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDΦpos a).le) (hDupos a).le
      dsimp [Su]; linarith
    have hSvpos : 0 < Sv := by
      have hnn : 0 ≤ ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Dv a :=
        Finset.sum_nonneg fun a _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDΦpos a).le) (hDvpos a).le
      dsimp [Sv]; linarith
    filter_upwards [hu_cd, hv_cd, hg_cd, hmaps_g, hmaps_gr',
      Filter.eventually_all.mpr hDΦev, Filter.eventually_all.mpr hDuev,
      Filter.eventually_all.mpr hDvev,
      hA_lim.eventually (Iio_mem_nhds (lt_min one_pos (by positivity : 0 < δ / (3 * Sv)))),
      hBA_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / (3 * Su)))] with
        k hcu hcv hcg hmg hmgr hkd hku hkv hAsmall hBAsmall p hp
    have hA1 : A k < 1 := lt_of_lt_of_le hAsmall (min_le_left _ _)
    have hASv : A k < δ / (3 * Sv) := lt_of_lt_of_le hAsmall (min_le_right _ _)
    have hfd_eq : ∀ x ∈ W, fderiv ℝ (fun y ↦ Φ (g k y)) x =
        (fderiv ℝ Φ (g k x)).comp (fderiv ℝ (u k) x) +
        ((fderiv ℝ Φ (g k x)).comp projYZ).comp (fderiv ℝ (v k) x) := fun x hx ↦ by
      have hdΦ := (hΦ_cd.contDiffAt (hU_open.mem_nhds (hballU (hmg x hx)))).differentiableAt
        (by exact_mod_cast (by omega : r - 1 ≠ 0))
      have hdu := (hcu.contDiffAt (hW.mem_nhds hx)).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))
      have hdv := (hcv.contDiffAt (hW.mem_nhds hx)).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))
      have hv_proj : v k = projYZ ∘ v k := by
        funext y; exact (projYZ_eq_self (hv_yz k y)).symm
      have hfv : fderiv ℝ (v k) x = projYZ.comp (fderiv ℝ (v k) x) := by
        conv_lhs => rw [hv_proj]
        exact (projYZ.hasFDerivAt.comp x hdv.hasFDerivAt).fderiv
      have hfg := (hdΦ.hasFDerivAt.comp x (hdu.hasFDerivAt.add hdv.hasFDerivAt)).fderiv
      simp only [Function.comp_def, Pi.add_apply, ContinuousLinearMap.comp_add] at hfg
      change fderiv ℝ (fun y ↦ Φ (g k y)) x =
        (fderiv ℝ Φ (g k x)).comp (fderiv ℝ (u k) x) +
        (fderiv ℝ Φ (g k x)).comp (fderiv ℝ (v k) x) at hfg
      rw [hfg, ContinuousLinearMap.comp_assoc, ← hfv]
    have hnorm_split : ‖iteratedFDeriv ℝ (m + 1) (fun x ↦ Φ (g k x)) p‖ =
        ‖iteratedFDeriv ℝ m ((fun x ↦ (fderiv ℝ Φ (g k x)).comp (fderiv ℝ (u k) x)) +
          (fun x ↦ ((fderiv ℝ Φ (g k x)).comp projYZ).comp (fderiv ℝ (v k) x))) p‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
      exact congrArg norm (iteratedFDeriv_eq_of_eqOn_open hW hfd_eq hp m)
    have hA_cd : ContDiffOn ℝ (m : ℕ∞) (fun x ↦ fderiv ℝ Φ (g k x)) W :=
      hΦ'_cd.comp (hcg.of_le (by exact_mod_cast (by omega : m ≤ r)))
        (fun x hx ↦ hballU (hmg x hx))
    have hA_yz_cd : ContDiffOn ℝ (m : ℕ∞) (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) W :=
      ((ContinuousLinearMap.compL ℝ E3 E3 (E3 →L[ℝ] ℝ)).flip projYZ).contDiff.contDiffOn.comp
        hA_cd (mapsTo_univ _ _)
    have hfu_cd : ContDiffOn ℝ (m : ℕ∞) (fderiv ℝ (u k)) W := fun x hx ↦
      ((hcu.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := (m : ℕ∞))
        (by exact_mod_cast (by omega : m + 1 ≤ r))).contDiffWithinAt
    have hfv_cd : ContDiffOn ℝ (m : ℕ∞) (fderiv ℝ (v k)) W := fun x hx ↦
      ((hcv.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := (m : ℕ∞))
        (by exact_mod_cast (by omega : m + 1 ≤ r))).contDiffWithinAt
    let compL1 := ContinuousLinearMap.compL ℝ E3 E3 (E3 →L[ℝ] ℝ)
    have hcd1 : ContDiffAt ℝ (m : ℕ∞)
        (fun x ↦ (fderiv ℝ Φ (g k x)).comp (fderiv ℝ (u k) x)) p :=
      ((compL1.contDiff.contDiffAt.comp p (hA_cd.contDiffAt (hW.mem_nhds hp))).clm_apply
        (hfu_cd.contDiffAt (hW.mem_nhds hp)))
    have hcd2 : ContDiffAt ℝ (m : ℕ∞)
        (fun x ↦ ((fderiv ℝ Φ (g k x)).comp projYZ).comp (fderiv ℝ (v k) x)) p :=
      ((compL1.contDiff.contDiffAt.comp p (hA_yz_cd.contDiffAt (hW.mem_nhds hp))).clm_apply
        (hfv_cd.contDiffAt (hW.mem_nhds hp)))
    rw [hnorm_split, iteratedFDeriv_add_apply hcd1 hcd2]
    have hterm1 : ‖iteratedFDeriv ℝ m
        (fun x ↦ (fderiv ℝ Φ (g k x)).comp (fderiv ℝ (u k) x)) p‖ ≤ (δ / 3) * A k := by
      have hle := norm_iteratedFDeriv_clm_comp_le_open hW hp hA_cd hfu_cd
      rw [← Fin.sum_univ_eq_sum_range (fun a ↦ (m.choose a : ℝ) *
        ‖iteratedFDeriv ℝ a (fun x ↦ fderiv ℝ Φ (g k x)) p‖ *
        ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ (u k)) p‖)] at hle
      have hsum : ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) *
          ‖iteratedFDeriv ℝ a.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ *
          ‖iteratedFDeriv ℝ (m - a.1) (fderiv ℝ (u k)) p‖ ≤ Su * B k := by
        have hs1 : ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) *
            ‖iteratedFDeriv ℝ a.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ *
            ‖iteratedFDeriv ℝ (m - a.1) (fderiv ℝ (u k)) p‖ ≤
            (∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Du a) * B k := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h1 : ‖iteratedFDeriv ℝ a.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ ≤ DΦ a := by
            have hraw := hkd a p hp
            split_ifs at hraw
            · simpa using hraw
            · exact hraw.trans (mul_le_of_le_one_right (hDΦpos a).le hA1.le)
          have h2 : ‖iteratedFDeriv ℝ (m - a.1) (fderiv ℝ (u k)) p‖ ≤ Du a * B k := by
            rw [norm_iteratedFDeriv_fderiv]; exact hku a p hp
          have hnn : 0 ≤ (m.choose a.1 : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn) h2 (norm_nonneg _)
            (mul_nonneg hnn (hDΦpos a).le)
          linarith [show (m.choose a.1 : ℝ) * DΦ a * (Du a * B k) =
            (m.choose a.1 : ℝ) * DΦ a * Du a * B k by ring]
        exact hs1.trans (mul_le_mul_of_nonneg_right (by dsimp [Su]; linarith) (hB0 k))
      have hSB : Su * B k ≤ (δ / 3) * A k := by
        have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (hApos k)).mp hBAsmall) hSupos
        rw [← mul_assoc, show Su * (δ / (3 * Su)) = δ / 3 by field_simp [hSupos.ne']] at h2
        linarith
      exact hle.trans (hsum.trans hSB)
    have hterm2 : ‖iteratedFDeriv ℝ m
        (fun x ↦ ((fderiv ℝ Φ (g k x)).comp projYZ).comp (fderiv ℝ (v k) x)) p‖ ≤
        (2 * δ / 3) * A k := by
      have hle := norm_iteratedFDeriv_clm_comp_le_open hW hp hA_yz_cd hfv_cd
      rw [← Fin.sum_univ_eq_sum_range (fun a ↦ (m.choose a : ℝ) *
        ‖iteratedFDeriv ℝ a (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) p‖ *
        ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ (v k)) p‖)] at hle
      let Lpre := (ContinuousLinearMap.compL ℝ E3 E3 (E3 →L[ℝ] ℝ)).flip projYZ
      have hLpre : ‖Lpre‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
        simpa [Lpre] using (T.opNorm_comp_le projYZ).trans
          (mul_le_of_le_one_right (norm_nonneg T) norm_projYZ_le_one)
      have hsum : ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) *
          ‖iteratedFDeriv ℝ a.1 (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) p‖ *
          ‖iteratedFDeriv ℝ (m - a.1) (fderiv ℝ (v k)) p‖ ≤
          (δ / 3) * A k + (δ / 3) * A k := by
        rw [Fin.sum_univ_succ]
        have h0_term : (m.choose 0 : ℝ) *
            ‖iteratedFDeriv ℝ 0 (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) p‖ *
            ‖iteratedFDeriv ℝ (m - 0) (fderiv ℝ (v k)) p‖ ≤ (δ / 3) * A k := by
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
            Nat.sub_zero]
          have h2 : ‖iteratedFDeriv ℝ m (fderiv ℝ (v k)) p‖ ≤ Dv0 * A k := by
            rw [norm_iteratedFDeriv_fderiv]; exact hkv ⟨0, Nat.zero_lt_succ m⟩ p hp
          calc ‖(fderiv ℝ Φ (g k p)).comp projYZ‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ (v k)) p‖
              ≤ (δ / (3 * Dv0)) * (Dv0 * A k) :=
                mul_le_mul (hsmall _ (hmgr p hp)).le h2 (norm_nonneg _) (by positivity)
            _ = (δ / 3) * A k := by field_simp [hDv0pos.ne']
        have htail : ∑ a : Fin m, (m.choose a.succ.1 : ℝ) *
            ‖iteratedFDeriv ℝ a.succ.1 (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) p‖ *
            ‖iteratedFDeriv ℝ (m - a.succ.1) (fderiv ℝ (v k)) p‖ ≤ (δ / 3) * A k := by
          have hs1 : ∑ a : Fin m, (m.choose a.succ.1 : ℝ) *
              ‖iteratedFDeriv ℝ a.succ.1 (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) p‖ *
              ‖iteratedFDeriv ℝ (m - a.succ.1) (fderiv ℝ (v k)) p‖ ≤
              (∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Dv a) * A k ^ 2 := by
            have hsub_le : ∑ a : Fin m, (m.choose a.succ.1 : ℝ) * DΦ a.succ * Dv a.succ ≤
                ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * DΦ a * Dv a := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero]
              linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (m.choose 0)) (hDΦpos 0).le)
                (hDvpos 0).le]
            refine le_trans ?_ (mul_le_mul_of_nonneg_right hsub_le (sq_nonneg (A k)))
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have h1 : ‖iteratedFDeriv ℝ a.succ.1 (fun x ↦ (fderiv ℝ Φ (g k x)).comp projYZ) p‖ ≤
                DΦ a.succ * A k := by
              have hcd_a : ContDiffAt ℝ (a.succ.1 : ℕ∞) (fun x ↦ fderiv ℝ Φ (g k x)) p :=
                (hA_cd.contDiffAt (hW.mem_nhds hp)).of_le
                  (by exact_mod_cast (Nat.le_of_lt_succ a.succ.2))
              have hpre := Lpre.norm_iteratedFDeriv_comp_left hcd_a (n := a.succ.1)
                (by exact_mod_cast le_rfl)
              have hraw : ‖iteratedFDeriv ℝ a.succ.1 (fun x ↦ fderiv ℝ Φ (g k x)) p‖ ≤
                  DΦ a.succ * A k := by simpa using hkd a.succ p hp
              exact (hpre.trans (mul_le_of_le_one_left (norm_nonneg _) hLpre)).trans hraw
            have h2 : ‖iteratedFDeriv ℝ (m - a.succ.1) (fderiv ℝ (v k)) p‖ ≤ Dv a.succ * A k := by
              rw [norm_iteratedFDeriv_fderiv]; exact hkv a.succ p hp
            have hnn : 0 ≤ (m.choose a.succ.1 : ℝ) := Nat.cast_nonneg _
            have hmul := mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn) h2 (norm_nonneg _)
              (mul_nonneg hnn (mul_nonneg (hDΦpos a.succ).le (hApos k).le))
            linarith [show (m.choose a.succ.1 : ℝ) * (DΦ a.succ * A k) * (Dv a.succ * A k) =
              (m.choose a.succ.1 : ℝ) * DΦ a.succ * Dv a.succ * A k ^ 2 by ring]
          have hSvA : Sv * A k ^ 2 ≤ (δ / 3) * A k := by
            have h1 : Sv * A k < δ / 3 := by
              have := mul_lt_mul_of_pos_left hASv hSvpos
              rwa [show Sv * (δ / (3 * Sv)) = δ / 3 by field_simp [hSvpos.ne']] at this
            nlinarith [hApos k]
          exact hs1.trans ((mul_le_mul_of_nonneg_right (by dsimp [Sv]; linarith)
            (sq_nonneg (A k))).trans hSvA)
        exact add_le_add h0_term htail
      exact hle.trans (hsum.trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith)

/-- Tangency-remainder `C^r` convergence (for every `r ≥ 2`, including `r = 2`): if `H` satisfies
`IsTangencyRemainderAtZero H`, `u k` lies on the `x`-axis at `C^r` scale `B k = o(A k)`, and
`v k` lies in the `(y, z)`-plane at `C^r` scale `A k → 0`, then `A_k⁻² * H(u_k + v_k) → 0`
in `C^r` on `K`. -/
theorem tendstoCrOnCompact_tangency_comp {r : ℕ} (hr : 2 ≤ r) {U : Set E3}
    (hU_open : IsOpen U) (hU_zero : (0 : E3) ∈ U) {H : E3 → ℝ}
    (hH : ContDiffOn ℝ (r : ℕ∞) H U) (hTan : IsTangencyRemainderAtZero H)
    {K W : Set E3} (hW : IsOpen W) (hKW : K ⊆ W)
    {u v : ℕ → E3 → E3} {A B : ℕ → ℝ}
    (hApos : ∀ k, 0 < A k) (hB0 : ∀ k, 0 ≤ B k)
    (hA_lim : Tendsto A atTop (𝓝 0))
    (hBA_lim : Tendsto (fun k ↦ B k / A k) atTop (𝓝 0))
    (hu_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (u k) W)
    (hv_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (v k) W)
    (hv_yz : ∀ k p, v k p 0 = 0)
    (hu_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (u k) p‖ ≤ C * B k)
    (hv_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (v k) p‖ ≤ C * A k) :
    TendstoCrOnCompact r (fun k x ↦ (A k)⁻¹ ^ 2 * H (u k x + v k x)) (fun _ ↦ 0) K := by
  obtain ⟨R, hR, M0, hM0, hballU, hHbd, hHfd, _⟩ :=
    orderTwo_local_bounds hr hU_open hU_zero hH hTan.1
  let g : ℕ → E3 → E3 := fun k x ↦ u k x + v k x
  have hBA_le : ∀ᶠ k in atTop, B k ≤ A k := by
    filter_upwards [hBA_lim.eventually (Iio_mem_nhds one_pos)] with k hk
    exact ((div_lt_one (hApos k)).mp hk).le
  have hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (g k) W := by
    filter_upwards [hu_cd, hv_cd] with k hcu hcv; exact hcu.add hcv
  have hg_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
      ‖iteratedFDeriv ℝ j (g k) p‖ ≤ C * A k := by
    intro j hj
    obtain ⟨Cu, hCu, hu_ev⟩ := hu_scale j hj
    obtain ⟨Cv, hCv, hv_ev⟩ := hv_scale j hj
    refine ⟨Cu + Cv, by positivity, ?_⟩
    filter_upwards [hu_cd, hv_cd, hu_ev, hv_ev, hBA_le] with k hcu hcv hku hkv hba p hp
    have hd1 : ContDiffAt ℝ (j : ℕ∞) (u k) p :=
      (hcu.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
    have hd2 : ContDiffAt ℝ (j : ℕ∞) (v k) p :=
      (hcv.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
    change ‖iteratedFDeriv ℝ j (u k + v k) p‖ ≤ _
    rw [iteratedFDeriv_add_apply hd1 hd2]
    exact (norm_add_le _ _).trans (by nlinarith [hku p hp, hkv p hp])
  obtain ⟨Cg0, hCg0, hCg0_ev⟩ := hg_scale 0 (Nat.zero_le r)
  obtain ⟨Cv0, hCv0, hCv0_ev⟩ := hv_scale 0 (Nat.zero_le r)
  obtain ⟨Cu0, hCu0, hCu0_ev⟩ := hu_scale 0 (Nat.zero_le r)
  have hmaps_g : ∀ᶠ k in atTop, ∀ p ∈ W, g k p ∈ ball (0 : E3) R := by
    filter_upwards [hCg0_ev, hA_lim.eventually (Iio_mem_nhds (div_pos hR hCg0))] with k hk hA p hp
    rw [mem_ball_zero_iff]
    have h0 : ‖g k p‖ ≤ Cg0 * A k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
    exact h0.trans_lt ((mul_lt_mul_of_pos_left hA hCg0).trans_eq (mul_div_cancel₀ R hCg0.ne'))
  have hmaps_v : ∀ᶠ k in atTop, ∀ p ∈ W, v k p ∈ ball (0 : E3) R := by
    filter_upwards [hCv0_ev, hA_lim.eventually (Iio_mem_nhds (div_pos hR hCv0))] with k hk hA p hp
    rw [mem_ball_zero_iff]
    have h0 : ‖v k p‖ ≤ Cv0 * A k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
    exact h0.trans_lt ((mul_lt_mul_of_pos_left hA hCv0).trans_eq (mul_div_cancel₀ R hCv0.ne'))
  let Φ : E3 → (E3 →L[ℝ] ℝ) := fun w ↦ (fderiv ℝ H w).comp projYZ
  have hΦ_cd : ContDiffOn ℝ ((r - 1 : ℕ) : ℕ∞) Φ U := by
    let Lpost := (ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip projYZ
    have hH' : ContDiffOn ℝ ((r - 1 : ℕ) : ℕ∞) (fderiv ℝ H) U := fun w hw ↦
      ((hH.contDiffAt (hU_open.mem_nhds hw)).fderiv_right (m := ((r - 1 : ℕ) : ℕ∞))
        (by exact_mod_cast (by omega : r - 1 + 1 ≤ r))).contDiffWithinAt
    exact Lpost.contDiff.contDiffOn.comp hH' (mapsTo_univ _ _)
  obtain ⟨hΦ_small_deriv, hΦ_small_val⟩ :=
    tangency_phi_small_val hr hU_open hU_zero hH hTan hR hballU hΦ_cd
  have hΦ_comp_oA := tangency_phi_comp_oA hr hU_open hW hH hR hM0 hballU hHbd hΦ_cd
    hΦ_small_deriv hΦ_small_val hApos hB0 hA_lim hBA_lim hu_cd hv_cd hg_cd hv_yz
    hu_scale hv_scale hg_scale hmaps_g hmaps_v
  refine ⟨⟨W, hW, hKW, contDiffOn_const, ?_⟩, fun j hj ε hε ↦ ?_⟩
  · filter_upwards [hg_cd, hmaps_g] with k hcg hmg
    exact contDiffOn_const.mul (hH.comp hcg fun p hp ↦ hballU (hmg p hp))
  rcases j with _ | l
  · obtain ⟨r', hr', hr'R, hval'⟩ := hΦ_small_val (ε / (2 * Cv0 ^ 2)) (by positivity)
    have hmaps_vr' : ∀ᶠ k in atTop, ∀ p ∈ W, v k p ∈ ball (0 : E3) r' := by
      filter_upwards [hCv0_ev, hA_lim.eventually (Iio_mem_nhds (div_pos hr' hCv0))] with
          k hk hA p hp
      rw [mem_ball_zero_iff]
      have h0 : ‖v k p‖ ≤ Cv0 * A k := by simpa [norm_iteratedFDeriv_zero] using hk p hp
      exact h0.trans_lt ((mul_lt_mul_of_pos_left hA hCv0).trans_eq (mul_div_cancel₀ r' hCv0.ne'))
    have hH_v : ∀ w ∈ ball (0 : E3) r', w 0 = 0 → |H w| ≤ (ε / (2 * Cv0 ^ 2)) * ‖w‖ ^ 2 := by
      intro w hw hw0
      let γ : ℝ → ℝ := fun t ↦ H (t • w)
      have htw_mem : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ ball (0 : E3) r' := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
      have hγ_hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt γ
          ((fderiv ℝ H (t • w)).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w)) t := by
        intro t ht
        have hHat := (hH.contDiffAt (hU_open.mem_nhds
          (hballU (ball_subset_ball hr'R (htw_mem t ht))))).differentiableAt
          (by exact_mod_cast (by omega : r ≠ 0))
        exact hHat.hasFDerivAt.comp t ((hasFDerivAt_id t).smul_const w)
      have hγ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ γ t‖ ≤ (ε / (2 * Cv0 ^ 2)) * ‖w‖ ^ 2 := by
        intro t ht; rw [(hγ_hf t ht).fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, map_smul, norm_smul]
        rw [show fderiv ℝ H (t • w) w = Φ (t • w) w by simp [Φ, projYZ_eq_self hw0]]
        have h1 := hval' (t • w) (htw_mem t ht) (by simp [hw0])
        have h2 : ‖t • w‖ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg w) ht.2
        have h3 : ‖Φ (t • w) w‖ ≤ (ε / (2 * Cv0 ^ 2)) * ‖w‖ ^ 2 :=
          calc ‖Φ (t • w) w‖ ≤ ‖Φ (t • w)‖ * ‖w‖ := (Φ (t • w)).le_opNorm w
            _ ≤ ((ε / (2 * Cv0 ^ 2)) * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right
                  (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (norm_nonneg w)
            _ = (ε / (2 * Cv0 ^ 2)) * ‖w‖ ^ 2 := by ring
        calc ‖s‖ * ‖Φ (t • w) w‖ ≤ ‖s‖ * ((ε / (2 * Cv0 ^ 2)) * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg s)
          _ = (ε / (2 * Cv0 ^ 2)) * ‖w‖ ^ 2 * ‖s‖ := by ring
      simpa [γ, hTan.1.1, Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
          (fun t ht ↦ (hγ_hf t ht).differentiableAt) hγ_bd
          (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    let C1 : ℝ := M0 * (Cg0 + Cv0) * Cu0 + 1
    have hC1 : 0 < C1 := by positivity
    filter_upwards [hmaps_g, hmaps_v, hmaps_vr', hCg0_ev, hCv0_ev, hCu0_ev,
      hBA_lim.eventually (Iio_mem_nhds (div_pos (half_pos hε) hC1))] with
        k hmg hmv hmvr hkg hkv hku hba p hp
    simp only [sub_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (sq_nonneg (A k)⁻¹)]
    have hdiff_H : ∀ y ∈ ball (0 : E3) R, DifferentiableAt ℝ H y := fun y hy ↦
      (hH.contDiffAt (hU_open.mem_nhds (hballU hy))).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))
    have hseg : ∀ y ∈ segment ℝ (v k p) (g k p), ‖fderiv ℝ H y‖ ≤ M0 * ((Cg0 + Cv0) * A k) := by
      intro y hy
      have hyb := (convex_ball (0 : E3) R).segment_subset (hmv p (hKW hp)) (hmg p (hKW hp)) hy
      rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hgv : ‖g k p‖ ≤ Cg0 * A k := by simpa [norm_iteratedFDeriv_zero] using hkg p (hKW hp)
      have hvv : ‖v k p‖ ≤ Cv0 * A k := by simpa [norm_iteratedFDeriv_zero] using hkv p (hKW hp)
      have hny : ‖(1 - t) • v k p + t • g k p‖ ≤ (Cg0 + Cv0) * A k := by
        calc ‖(1 - t) • v k p + t • g k p‖ ≤ ‖(1 - t) • v k p‖ + ‖t • g k p‖ := norm_add_le _ _
          _ = (1 - t) * ‖v k p‖ + t * ‖g k p‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ ≤ 1 * (Cv0 * A k) + 1 * (Cg0 * A k) := by
              nlinarith [norm_nonneg (v k p), norm_nonneg (g k p)]
          _ = (Cg0 + Cv0) * A k := by ring
      exact (hHfd _ hyb).trans (mul_le_mul_of_nonneg_left hny hM0.le)
    have hmvt := (convex_segment (v k p) (g k p)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hdiff_H y ((convex_ball (0 : E3) R).segment_subset
        (hmv p (hKW hp)) (hmg p (hKW hp)) hy))
      hseg (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs, show g k p - v k p = u k p from add_sub_cancel_right _ _] at hmvt
    have hu0 : ‖u k p‖ ≤ Cu0 * B k := by simpa [norm_iteratedFDeriv_zero] using hku p (hKW hp)
    have hv0 : ‖v k p‖ ≤ Cv0 * A k := by simpa [norm_iteratedFDeriv_zero] using hkv p (hKW hp)
    have h1 : |H (g k p) - H (v k p)| < (ε / 2) * A k ^ 2 := by
      have hba' : C1 * B k < (ε / 2) * A k := by
        have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (hApos k)).mp hba) hC1
        rwa [← mul_assoc, mul_div_cancel₀ _ hC1.ne'] at this
      have hstep : |H (g k p) - H (v k p)| ≤ M0 * (Cg0 + Cv0) * Cu0 * (A k * B k) :=
        hmvt.trans ((mul_le_mul_of_nonneg_left hu0
          (mul_nonneg hM0.le (mul_nonneg (by positivity) (hApos k).le))).trans_eq (by ring))
      have hC1_le : M0 * (Cg0 + Cv0) * Cu0 ≤ C1 := by dsimp [C1]; linarith
      nlinarith [hApos k, hB0 k]
    have h2 : |H (v k p)| ≤ (ε / 2) * A k ^ 2 :=
      calc |H (v k p)| ≤ (ε / (2 * Cv0 ^ 2)) * (Cv0 * A k) ^ 2 :=
            (hH_v (v k p) (hmvr p (hKW hp)) (hv_yz k p)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv0 2) (by positivity))
        _ = (ε / 2) * A k ^ 2 := by field_simp [hCv0.ne']
    have htot : |H (u k p + v k p)| < ε * A k ^ 2 := by
      have htri : |H (g k p)| ≤ |H (g k p) - H (v k p)| + |H (v k p)| := by
        simpa [sub_add_cancel] using abs_add_le (H (g k p) - H (v k p)) (H (v k p))
      linarith
    have hAk : 0 < A k := hApos k
    calc (A k)⁻¹ ^ 2 * |H (u k p + v k p)|
        < (A k)⁻¹ ^ 2 * (ε * A k ^ 2) := mul_lt_mul_of_pos_left htot (by positivity)
      _ = ε := by field_simp [hAk.ne']
  · have hl_le : l ≤ r - 1 := by omega
    have hH'_cd : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ H) U := fun w hw ↦
      ((hH.contDiffAt (hU_open.mem_nhds hw)).fderiv_right (m := (l : ℕ∞))
        (by exact_mod_cast hj)).contDiffWithinAt
    have hH'_bd : ∀ i ≤ l, ∀ w ∈ ball (0 : E3) R, ‖iteratedFDeriv ℝ i (fderiv ℝ H) w‖ ≤ M0 :=
      fun i hi w hw ↦ by
        rw [norm_iteratedFDeriv_fderiv]; exact hHbd (i + 1) ((Nat.succ_le_succ hi).trans hj) w hw
    have hDH_scale : ∀ i : Fin (l + 1), ∃ D > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
        ‖iteratedFDeriv ℝ i.1 (fun x ↦ fderiv ℝ H (g k x)) p‖ ≤ D * A k := by
      intro ⟨i, hi⟩
      rcases i with _ | i'
      · refine ⟨M0 * Cg0, by positivity, ?_⟩
        filter_upwards [hmaps_g, hCg0_ev] with k hmg hkg p hp
        rw [norm_iteratedFDeriv_zero]
        have h0 : ‖g k p‖ ≤ Cg0 * A k := by simpa [norm_iteratedFDeriv_zero] using hkg p hp
        exact (hHfd _ (hmg p hp)).trans (by nlinarith)
      · have hile : i' + 1 ≤ l := Nat.le_of_lt_succ hi
        exact norm_iteratedFDeriv_comp_scale_aux (i' + 1) hW hU_open (fun k ↦ (hApos k).le)
          hA_lim hR hM0 hballU (hH'_cd.of_le (by exact_mod_cast hile))
          (fun a ha ↦ hH'_bd a (ha.trans hile))
          (hg_cd.mono fun k hk ↦ hk.of_le (by exact_mod_cast (by omega : i' + 1 ≤ r)))
          (fun a ha ↦ hg_scale a (by omega)) (Nat.succ_pos i')
    choose DH hDHpos hDHev using hDH_scale
    choose Du hDupos hDuev using fun i : Fin (l + 1) ↦ hu_scale (l - i.1 + 1) (by omega)
    choose Dv hDvpos hDvev using fun i : Fin (l + 1) ↦ hv_scale (l - i.1 + 1) (by omega)
    let Su : ℝ := (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DH i * Du i) + 1
    let Sv : ℝ := (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i) + 1
    have hSupos : 0 < Su := by
      have : 0 ≤ ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DH i * Du i := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDHpos i).le) (hDupos i).le
      dsimp [Su]; linarith
    have hSvpos : 0 < Sv := by
      have : 0 ≤ ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hDvpos i).le
      dsimp [Sv]; linarith
    have hΦ_all : ∀ᶠ k in atTop, ∀ i : Fin (l + 1), ∀ p ∈ W,
        ‖iteratedFDeriv ℝ i.1 (fun x ↦ Φ (g k x)) p‖ ≤ (ε / (2 * Sv)) * A k :=
      Filter.eventually_all.mpr fun i ↦
        hΦ_comp_oA i.1 (by omega) (ε / (2 * Sv)) (by positivity)
    filter_upwards [hu_cd, hv_cd, hg_cd, hmaps_g, Filter.eventually_all.mpr hDHev,
      Filter.eventually_all.mpr hDuev, Filter.eventually_all.mpr hDvev, hΦ_all,
      hBA_lim.eventually (Iio_mem_nhds (div_pos (half_pos hε) hSupos))] with
        k hcu hcv hcg hmg hkd hku hkv hkΦ hba p hp
    simp only [sub_zero]
    have hcd_comp : ContDiffAt ℝ ((l + 1 : ℕ) : ℕ∞) (fun x ↦ H (g k x)) p :=
      ((hH.contDiffAt (hU_open.mem_nhds (hballU (hmg p (hKW hp))))).of_le
        (by exact_mod_cast hj)).comp p
        ((hcg.contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj))
    change ‖iteratedFDeriv ℝ (l + 1) ((A k)⁻¹ ^ 2 • fun x ↦ H (g k x)) p‖ < ε
    rw [iteratedFDeriv_const_smul_apply hcd_comp, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (A k)⁻¹)]
    have hfd_eq : ∀ x ∈ W, fderiv ℝ (fun y ↦ H (g k y)) x =
        (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x) +
        (Φ (g k x)).comp (fderiv ℝ (v k) x) := fun x hx ↦ by
      have hr0 : ((r : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hdH := (hH.contDiffAt (hU_open.mem_nhds (hballU (hmg x hx)))).differentiableAt hr0
      have hdu := (hcu.contDiffAt (hW.mem_nhds hx)).differentiableAt hr0
      have hdv := (hcv.contDiffAt (hW.mem_nhds hx)).differentiableAt hr0
      have hfv : fderiv ℝ (v k) x = projYZ.comp (fderiv ℝ (v k) x) := by
        conv_lhs =>
          rw [show v k = projYZ ∘ v k from funext fun y ↦ (projYZ_eq_self (hv_yz k y)).symm]
        exact (projYZ.hasFDerivAt.comp x hdv.hasFDerivAt).fderiv
      have hfg := (hdH.hasFDerivAt.comp x (hdu.hasFDerivAt.add hdv.hasFDerivAt)).fderiv
      simp only [Function.comp_def, ContinuousLinearMap.comp_add] at hfg
      change fderiv ℝ (fun y ↦ H (g k y)) x =
        (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x) +
        (fderiv ℝ H (g k x)).comp (fderiv ℝ (v k) x) at hfg
      rw [hfg]; dsimp only [Φ]; rw [ContinuousLinearMap.comp_assoc, ← hfv]
    have hnorm_split : ‖iteratedFDeriv ℝ (l + 1) (fun x ↦ H (g k x)) p‖ =
        ‖iteratedFDeriv ℝ l ((fun x ↦ (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x)) +
          (fun x ↦ (Φ (g k x)).comp (fderiv ℝ (v k) x))) p‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
      exact congrArg norm (iteratedFDeriv_eq_of_eqOn_open hW hfd_eq (hKW hp) l)
    have hDH_cd : ContDiffOn ℝ (l : ℕ∞) (fun x ↦ fderiv ℝ H (g k x)) W :=
      hH'_cd.comp (hcg.of_le (by exact_mod_cast (by omega : l ≤ r)))
        (fun x hx ↦ hballU (hmg x hx))
    have hΦg_cd : ContDiffOn ℝ (l : ℕ∞) (fun x ↦ Φ (g k x)) W :=
      (hΦ_cd.of_le (by exact_mod_cast hl_le)).comp
        (hcg.of_le (by exact_mod_cast (by omega : l ≤ r))) (fun x hx ↦ hballU (hmg x hx))
    have hfu_cd : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ (u k)) W := fun x hx ↦
      ((hcu.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := (l : ℕ∞))
        (by exact_mod_cast hj)).contDiffWithinAt
    have hfv_cd : ContDiffOn ℝ (l : ℕ∞) (fderiv ℝ (v k)) W := fun x hx ↦
      ((hcv.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := (l : ℕ∞))
        (by exact_mod_cast hj)).contDiffWithinAt
    let compL0 := ContinuousLinearMap.compL ℝ E3 E3 ℝ
    have hcd1 : ContDiffAt ℝ (l : ℕ∞) (fun x ↦ (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x)) p :=
      (compL0.contDiff.contDiffAt.comp p (hDH_cd.contDiffAt (hW.mem_nhds (hKW hp)))).clm_apply
        (hfu_cd.contDiffAt (hW.mem_nhds (hKW hp)))
    have hcd2 : ContDiffAt ℝ (l : ℕ∞) (fun x ↦ (Φ (g k x)).comp (fderiv ℝ (v k) x)) p :=
      (compL0.contDiff.contDiffAt.comp p (hΦg_cd.contDiffAt (hW.mem_nhds (hKW hp)))).clm_apply
        (hfv_cd.contDiffAt (hW.mem_nhds (hKW hp)))
    rw [hnorm_split, iteratedFDeriv_add_apply hcd1 hcd2]
    have ht1 : ‖iteratedFDeriv ℝ l (fun x ↦ (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x)) p‖ <
        (ε / 2) * A k ^ 2 := by
      have hle := norm_iteratedFDeriv_clm_comp_le_open hW (hKW hp) hDH_cd hfu_cd
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (l.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ H (g k x)) p‖ *
        ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ (u k)) p‖)] at hle
      have hsum : ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) *
          ‖iteratedFDeriv ℝ i.1 (fun x ↦ fderiv ℝ H (g k x)) p‖ *
          ‖iteratedFDeriv ℝ (l - i.1) (fderiv ℝ (u k)) p‖ ≤ Su * (A k * B k) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (show ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * DH i * Du i ≤ Su by dsimp [Su]; linarith)
          (mul_nonneg (hApos k).le (hB0 k)))
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 : ‖iteratedFDeriv ℝ (l - i.1) (fderiv ℝ (u k)) p‖ ≤ Du i * B k := by
          rw [norm_iteratedFDeriv_fderiv]; exact hku i p (hKW hp)
        have hnn : 0 ≤ (l.choose i.1 : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (hkd i p (hKW hp)) hnn) h2
          (norm_nonneg _) (mul_nonneg hnn (mul_nonneg (hDHpos i).le (hApos k).le))
        linarith [show (l.choose i.1 : ℝ) * (DH i * A k) * (Du i * B k) =
          (l.choose i.1 : ℝ) * DH i * Du i * (A k * B k) by ring]
      have hba' : Su * B k < (ε / 2) * A k := by
        have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (hApos k)).mp hba) hSupos
        rwa [← mul_assoc, mul_div_cancel₀ _ hSupos.ne'] at this
      exact (hle.trans hsum).trans_lt (by nlinarith [hApos k])
    have ht2 : ‖iteratedFDeriv ℝ l (fun x ↦ (Φ (g k x)).comp (fderiv ℝ (v k) x)) p‖ ≤
        (ε / 2) * A k ^ 2 := by
      have hle := norm_iteratedFDeriv_clm_comp_le_open hW (hKW hp) hΦg_cd hfv_cd
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (l.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x ↦ Φ (g k x)) p‖ *
        ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ (v k)) p‖)] at hle
      have hsum : ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) *
          ‖iteratedFDeriv ℝ i.1 (fun x ↦ Φ (g k x)) p‖ *
          ‖iteratedFDeriv ℝ (l - i.1) (fderiv ℝ (v k)) p‖ ≤
          (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i) * ((ε / (2 * Sv)) * A k ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 : ‖iteratedFDeriv ℝ (l - i.1) (fderiv ℝ (v k)) p‖ ≤ Dv i * A k := by
          rw [norm_iteratedFDeriv_fderiv]; exact hkv i p (hKW hp)
        have hnn : 0 ≤ (l.choose i.1 : ℝ) := Nat.cast_nonneg _
        have hAk0 : 0 ≤ A k := (hApos k).le
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (hkΦ i p (hKW hp)) hnn) h2
          (norm_nonneg _) (mul_nonneg hnn (by positivity))
        linarith [show (l.choose i.1 : ℝ) * (ε / (2 * Sv) * A k) * (Dv i * A k) =
          (l.choose i.1 : ℝ) * Dv i * (ε / (2 * Sv) * A k ^ 2) by ring]
      have hSv_le : (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i) * (ε / (2 * Sv)) ≤ ε / 2 := by
        have hle1 : ∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i ≤ Sv := by dsimp [Sv]; linarith
        calc (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i) * (ε / (2 * Sv))
            ≤ Sv * (ε / (2 * Sv)) := mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = ε / 2 := by field_simp [hSvpos.ne']
      refine hle.trans (hsum.trans ?_)
      rw [show (∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i) * (ε / (2 * Sv) * A k ^ 2) =
          ((∑ i : Fin (l + 1), (l.choose i.1 : ℝ) * Dv i) * (ε / (2 * Sv))) * A k ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hSv_le (sq_nonneg (A k))
    have hAk : 0 < A k := hApos k
    have htot : ‖iteratedFDeriv ℝ l (fun x ↦ (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x)) p +
        iteratedFDeriv ℝ l (fun x ↦ (Φ (g k x)).comp (fderiv ℝ (v k) x)) p‖ < ε * A k ^ 2 :=
      (norm_add_le _ _).trans_lt (by linarith)
    calc (A k)⁻¹ ^ 2 *
          ‖iteratedFDeriv ℝ l (fun x ↦ (fderiv ℝ H (g k x)).comp (fderiv ℝ (u k) x)) p +
            iteratedFDeriv ℝ l (fun x ↦ (Φ (g k x)).comp (fderiv ℝ (v k) x)) p‖
        < (A k)⁻¹ ^ 2 * (ε * A k ^ 2) := mul_lt_mul_of_pos_left htot (by positivity)
      _ = ε := by field_simp [hAk.ne']

end TangencyComp

end Papers.arxiv_1806_06409

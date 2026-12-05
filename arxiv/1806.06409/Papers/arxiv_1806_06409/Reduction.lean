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

public import Papers.arxiv_1806_06409.CrBounds
public import Papers.arxiv_1806_06409.ReturnMap

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading Convergence and Reduction Estimates (Section 8: Lemma 8.2 & Claim 8.4)

Establishes `C^r` convergence of the leading polynomial part `leadingMap k μ` (Lemma 8.2,
`l.buenaventura`) and `C^r` vanishing of the four core rescaled remainder families (Claim 8.4,
`cl.reduction`) on compact subsets of `ℝ³` for every `r ≥ 2`.

## Main declarations

* `RenormScheme.lemma_buenaventura`: Lemma 8.2 (`l.buenaventura`), `C^r` convergence of
  `leadingMap k μ` to `E_{ξ, μ, ς̄(ξ, f)}`.
* `RenormScheme.claim_reduction_a`, `claim_reduction_b`, `claim_reduction_c`, `claim_reduction_d`,
  `claim_reduction`: Claim 8.4 (`cl.reduction`), `C^r` vanishing of the four remainder families.

## Source correspondence

* Section 8 (Lemma 8.2, Claim 8.4) of Díaz–Pérez (`arXiv:1806.06409v1`).
-/

public section

open Set Function Filter Metric
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1806_06409

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private `C^r` Helpers for Polynomials, Coordinates, and Scaling -/

lemma contDiff_coord {r : ℕ} (i : Fin 3) : ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).of_le le_top

private lemma contDiff_mul_coords {r : ℕ} (i j : Fin 3) :
    ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p i * p j) :=
  (contDiff_coord i).mul (contDiff_coord j)

private lemma contDiff_sq_coord {r : ℕ} (i : Fin 3) :
    ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p i ^ 2) :=
  (contDiff_coord i).pow 2

private lemma tendstoCr_add_univ {r : ℕ} {φ₁ φ₂ : ℕ → E3 → ℝ} {ψ₁ ψ₂ : E3 → ℝ} {K : Set E3}
    (hφ₁ : ∀ k, ContDiff ℝ (r : ℕ∞) (φ₁ k)) (hφ₂ : ∀ k, ContDiff ℝ (r : ℕ∞) (φ₂ k))
    (hψ₁ : ContDiff ℝ (r : ℕ∞) ψ₁) (hψ₂ : ContDiff ℝ (r : ℕ∞) ψ₂)
    (h1 : TendstoCrOnCompact r φ₁ ψ₁ K) (h2 : TendstoCrOnCompact r φ₂ ψ₂ K) :
    TendstoCrOnCompact r (fun k x ↦ φ₁ k x + φ₂ k x) (fun x ↦ ψ₁ x + ψ₂ x) K :=
  h1.add isOpen_univ (subset_univ K) (Eventually.of_forall fun k ↦ (hφ₁ k).contDiffOn)
    (Eventually.of_forall fun k ↦ (hφ₂ k).contDiffOn) hψ₁.contDiffOn hψ₂.contDiffOn h2

private lemma tendstoCr_scale_zero {r : ℕ} {φ : ℕ → E3 → ℝ} {K W : Set E3} (hW : IsOpen W)
    (hKW : K ⊆ W) (hφ_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (φ k) W) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0))
    (hbd : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (φ k) p‖ ≤ C * s k) :
    TendstoCrOnCompact r φ (fun _ ↦ 0) K := by
  rw [tendstoCrOnCompact_iff]
  refine ⟨⟨W, hW, hKW, contDiffOn_const, hφ_cd⟩, fun j hj ε hε ↦ ?_⟩
  obtain ⟨C, hC, hev⟩ := hbd j hj
  filter_upwards [hev, hs.eventually (Iio_mem_nhds (div_pos hε hC))] with k hk hs' p hp
  rw [show (fun x ↦ φ k x - (0 : ℝ)) = φ k by funext x; simp]
  calc ‖iteratedFDeriv ℝ j (φ k) p‖ ≤ C * s k := hk p hp
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hs' hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

lemma norm_iteratedFDeriv_const_mul_scale {r : ℕ} {a : ℕ → ℝ} {s : ℕ → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) {g : E3 → ℝ} (hg : ContDiff ℝ (r : ℕ∞) g) {B : ℝ}
    {Ca : ℝ} (hCa : 0 < Ca) (ha : ∀ᶠ k in atTop, |a k| ≤ Ca * s k) :
    ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (fun x ↦ a k * g x) p‖ ≤ C * s k := by
  intro j hj
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E3) B).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
  let M : ℝ := max Mg 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right Mg 0]
  refine ⟨Ca * M, by positivity, ?_⟩
  filter_upwards [ha] with k hak p hp
  change ‖iteratedFDeriv ℝ j (a k • g) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by exact_mod_cast hj)),
    norm_smul, Real.norm_eq_abs]
  calc |a k| * ‖iteratedFDeriv ℝ j g p‖
      ≤ (Ca * s k) * M := mul_le_mul hak
        ((hMg p (ball_subset_closedBall hp)).trans (by dsimp [M]; linarith [le_max_left Mg 0]))
        (norm_nonneg _) (mul_nonneg hCa.le (hs0 k))
    _ = Ca * M * s k := by ring

lemma norm_iteratedFDeriv_add_scale {r : ℕ} {f g : ℕ → E3 → ℝ} {W : Set E3} (hW : IsOpen W)
    {s : ℕ → ℝ}
    (hf_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f k) W)
    (hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (g k) W)
    (hf : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (f k) p‖ ≤ C * s k)
    (hg : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (g k) p‖ ≤ C * s k) :
    ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
      ‖iteratedFDeriv ℝ j (fun x ↦ f k x + g k x) p‖ ≤ C * s k := by
  intro j hj
  obtain ⟨Cf, hCf, hfev⟩ := hf j hj
  obtain ⟨Cg, hCg, hgev⟩ := hg j hj
  refine ⟨Cf + Cg, by positivity, ?_⟩
  filter_upwards [hf_cd, hg_cd, hfev, hgev] with k hcf hcg hkf hkg p hp
  have hdf : ContDiffAt ℝ j (f k) p :=
    (hcf.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  have hdg : ContDiffAt ℝ j (g k) p :=
    (hcg.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (f k + g k) p‖ ≤ _
  rw [iteratedFDeriv_add_apply hdf hdg]
  exact (norm_add_le _ _).trans (by linarith [hkf p hp, hkg p hp])

private lemma norm_iteratedFDeriv_sub_scale {r : ℕ} {f g : ℕ → E3 → ℝ} {W : Set E3} (hW : IsOpen W)
    {s : ℕ → ℝ}
    (hf_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f k) W)
    (hg_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (g k) W)
    (hf : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (f k) p‖ ≤ C * s k)
    (hg : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (g k) p‖ ≤ C * s k) :
    ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
      ‖iteratedFDeriv ℝ j (fun x ↦ f k x - g k x) p‖ ≤ C * s k := by
  intro j hj
  obtain ⟨Cf, hCf, hfev⟩ := hf j hj
  obtain ⟨Cg, hCg, hgev⟩ := hg j hj
  refine ⟨Cf + Cg, by positivity, ?_⟩
  filter_upwards [hf_cd, hg_cd, hfev, hgev] with k hcf hcg hkf hkg p hp
  have hdf : ContDiffAt ℝ j (f k) p :=
    (hcf.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  have hdg : ContDiffAt ℝ j (g k) p :=
    (hcg.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (f k - g k) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply hdf hdg]
  exact (norm_sub_le _ _).trans (by linarith [hkf p hp, hkg p hp])

private lemma norm_iteratedFDeriv_vec3_scale {r : ℕ} {f₀ f₁ f₂ : ℕ → E3 → ℝ} {W : Set E3}
    (hW : IsOpen W) {s : ℕ → ℝ}
    (h0_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f₀ k) W)
    (h1_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f₁ k) W)
    (h2_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f₂ k) W)
    (h0 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (f₀ k) p‖ ≤ C * s k)
    (h1 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (f₁ k) p‖ ≤ C * s k)
    (h2 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W, ‖iteratedFDeriv ℝ j (f₂ k) p‖ ≤ C * s k) :
    ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ W,
      ‖iteratedFDeriv ℝ j (fun x ↦ vec3 (f₀ k x) (f₁ k x) (f₂ k x)) p‖ ≤ C * s k := by
  intro j hj
  obtain ⟨C0, hC0, he0⟩ := h0 j hj
  obtain ⟨C1, hC1, he1⟩ := h1 j hj
  obtain ⟨C2, hC2, he2⟩ := h2 j hj
  let e0 : E3 := vec3 1 0 0; let e1 : E3 := vec3 0 1 0; let e2 : E3 := vec3 0 0 1
  let sm : E3 → (ℝ →L[ℝ] E3) := fun e ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
  have hsm (e : E3) (he : ‖e‖ ≤ 1) : ‖sm e‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
      simp only [sm, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg t) he
  have hne : ‖e0‖ ≤ 1 ∧ ‖e1‖ ≤ 1 ∧ ‖e2‖ ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_vec3_sq] <;> norm_num
  refine ⟨C0 + C1 + C2, by positivity, ?_⟩
  filter_upwards [h0_cd, h1_cd, h2_cd, he0, he1, he2] with k hc0 hc1 hc2 hk0 hk1 hk2 p hp
  have hd0 : ContDiffAt ℝ j (f₀ k) p :=
    (hc0.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  have hd1 : ContDiffAt ℝ j (f₁ k) p :=
    (hc1.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  have hd2 : ContDiffAt ℝ j (f₂ k) p :=
    (hc2.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
  let g0 : E3 → E3 := sm e0 ∘ f₀ k
  let g1 : E3 → E3 := sm e1 ∘ f₁ k
  let g2 : E3 → E3 := sm e2 ∘ f₂ k
  have hfn : (fun x ↦ vec3 (f₀ k x) (f₁ k x) (f₂ k x)) = (g0 + g1) + g2 := by
    funext x; apply vec3_ext <;> simp [g0, g1, g2, sm, e0, e1, e2]
  have hcg0 : ContDiffAt ℝ j g0 p := (sm e0).contDiff.contDiffAt.comp p hd0
  have hcg1 : ContDiffAt ℝ j g1 p := (sm e1).contDiff.contDiffAt.comp p hd1
  have hcg2 : ContDiffAt ℝ j g2 p := (sm e2).contDiff.contDiffAt.comp p hd2
  have hcg01 : ContDiffAt ℝ j (g0 + g1) p := hcg0.add hcg1
  rw [hfn, iteratedFDeriv_add_apply hcg01 hcg2, iteratedFDeriv_add_apply hcg0 hcg1]
  have b0 : ‖iteratedFDeriv ℝ j g0 p‖ ≤ C0 * s k :=
    ((sm e0).norm_iteratedFDeriv_comp_left hd0 (by exact_mod_cast le_rfl)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hsm e0 hne.1)).trans (hk0 p hp))
  have b1 : ‖iteratedFDeriv ℝ j g1 p‖ ≤ C1 * s k :=
    ((sm e1).norm_iteratedFDeriv_comp_left hd1 (by exact_mod_cast le_rfl)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hsm e1 hne.2.1)).trans (hk1 p hp))
  have b2 : ‖iteratedFDeriv ℝ j g2 p‖ ≤ C2 * s k :=
    ((sm e2).norm_iteratedFDeriv_comp_left hd2 (by exact_mod_cast le_rfl)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hsm e2 hne.2.2)).trans (hk2 p hp))
  have htri := (norm_add_le (iteratedFDeriv ℝ j g0 p + iteratedFDeriv ℝ j g1 p)
    (iteratedFDeriv ℝ j g2 p)).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

lemma contDiffOn_vec3 {r : ℕ} {f₀ f₁ f₂ : E3 → ℝ} {W : Set E3}
    (h0 : ContDiffOn ℝ (r : ℕ∞) f₀ W) (h1 : ContDiffOn ℝ (r : ℕ∞) f₁ W)
    (h2 : ContDiffOn ℝ (r : ℕ∞) f₂ W) :
    ContDiffOn ℝ (r : ℕ∞) (fun x ↦ vec3 (f₀ x) (f₁ x) (f₂ x)) W := by
  have heq : (fun x ↦ vec3 (f₀ x) (f₁ x) (f₂ x)) =
      fun x ↦ f₀ x • vec3 1 0 0 + f₁ x • vec3 0 1 0 + f₂ x • vec3 0 0 1 := by
    funext x; apply vec3_ext <;> simp
  rw [heq]
  exact ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add (h2.smul contDiffOn_const)

private lemma contDiff_vec3 {r : ℕ} {f₀ f₁ f₂ : E3 → ℝ}
    (h0 : ContDiff ℝ (r : ℕ∞) f₀) (h1 : ContDiff ℝ (r : ℕ∞) f₁) (h2 : ContDiff ℝ (r : ℕ∞) f₂) :
    ContDiff ℝ (r : ℕ∞) (fun x ↦ vec3 (f₀ x) (f₁ x) (f₂ x)) :=
  contDiffOn_univ.mp (contDiffOn_vec3 h0.contDiffOn h1.contDiffOn h2.contDiffOn)

lemma tendstoCr_scale_of_tendsto_zero {r : ℕ} {a : ℕ → ℝ} {f : ℕ → E3 → ℝ} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W) (ha : Tendsto a atTop (𝓝 0))
    (hf_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f k) W)
    (hf_bdd : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (f k) p‖ ≤ C) :
    TendstoCrOnCompact r (fun k p ↦ a k * f k p) (fun _ ↦ 0) K := by
  refine tendstoCr_scale_zero hW hKW (hf_cd.mono fun _ hc ↦ contDiffOn_const.mul hc)
    (s := fun k ↦ |a k|) (by simpa using ha.abs) fun j hj ↦ ?_
  obtain ⟨C, hC, hev⟩ := hf_bdd j hj
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf_cd, hev] with k hcd hk p hp
  have hd : ContDiffAt ℝ j (f k) p :=
    (hcd.contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (a k • f k) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hk p hp) (abs_nonneg _)

lemma tendstoCr_bdd_mul_zero {r : ℕ} {a : ℕ → ℝ} {f : ℕ → E3 → ℝ} {K W : Set E3}
    (hW : IsOpen W) (hKW : K ⊆ W) {M : ℝ} (hM : 0 < M) (ha : ∀ᶠ k in atTop, |a k| ≤ M)
    (hf_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (f k) W)
    (hf : TendstoCrOnCompact r f (fun _ ↦ 0) K) :
    TendstoCrOnCompact r (fun k p ↦ a k * f k p) (fun _ ↦ 0) K := by
  rw [tendstoCrOnCompact_iff]
  refine ⟨⟨W, hW, hKW, contDiffOn_const, hf_cd.mono fun _ hc ↦ contDiffOn_const.mul hc⟩,
    fun j hj ε hε ↦ ?_⟩
  filter_upwards [ha, hf_cd, ((tendstoCrOnCompact_iff _ _ _ _).mp hf).2 j hj (ε / M)
    (div_pos hε hM)] with k hak hcd hkf p hp
  have hd : ContDiffAt ℝ j (f k) p :=
    (hcd.contDiffAt (hW.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
  rw [show (fun x ↦ a k * f k x - 0) = a k • f k by funext x; simp,
    iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs]
  have hf' : ‖iteratedFDeriv ℝ j (f k) p‖ < ε / M := by
    simpa only [show (fun x ↦ f k x - 0) = f k by funext x; simp] using hkf p hp
  calc |a k| * ‖iteratedFDeriv ℝ j (f k) p‖
      ≤ M * ‖iteratedFDeriv ℝ j (f k) p‖ := mul_le_mul_of_nonneg_right hak (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hf' hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendstoCr_quad_poly {r : ℕ} {K : Set E3} (hK : IsCompact K)
    {a0 ax ay az axx ayy azz axy axz ayz : ℕ → ℝ}
    {b0 bx by_ bz bxx byy bzz bxy bxz byz : ℝ}
    (h0 : Tendsto a0 atTop (𝓝 b0)) (hx : Tendsto ax atTop (𝓝 bx))
    (hy : Tendsto ay atTop (𝓝 by_)) (hz : Tendsto az atTop (𝓝 bz))
    (hxx : Tendsto axx atTop (𝓝 bxx)) (hyy : Tendsto ayy atTop (𝓝 byy))
    (hzz : Tendsto azz atTop (𝓝 bzz)) (hxy : Tendsto axy atTop (𝓝 bxy))
    (hxz : Tendsto axz atTop (𝓝 bxz)) (hyz : Tendsto ayz atTop (𝓝 byz)) :
    TendstoCrOnCompact r
      (fun k (p : E3) ↦ a0 k + ax k * p 0 + ay k * p 1 + az k * p 2 +
        axx k * p 0 ^ 2 + ayy k * p 1 ^ 2 + azz k * p 2 ^ 2 +
        axy k * (p 0 * p 1) + axz k * (p 0 * p 2) + ayz k * (p 1 * p 2))
      (fun p : E3 ↦ b0 + bx * p 0 + by_ * p 1 + bz * p 2 +
        bxx * p 0 ^ 2 + byy * p 1 ^ 2 + bzz * p 2 ^ 2 +
        bxy * (p 0 * p 1) + bxz * (p 0 * p 2) + byz * (p 1 * p 2)) K := by
  have mk {c : ℕ → ℝ} {c₀ : ℝ} {g : E3 → ℝ} (hc : Tendsto c atTop (𝓝 c₀))
      (hg : ContDiff ℝ (r : ℕ∞) g) :
      TendstoCrOnCompact r (fun k p ↦ c k * g p) (fun p ↦ c₀ * g p) K :=
    TendstoCrOnCompact.smul_tendsto hc hg hK
  have c1 : ContDiff ℝ (r : ℕ∞) (fun _ : E3 ↦ (1 : ℝ)) := contDiff_const
  have t0 : TendstoCrOnCompact r (fun k (_ : E3) ↦ a0 k) (fun _ ↦ b0) K := by
    simpa only [mul_one] using mk h0 c1
  have tx := mk hx (contDiff_coord 0); have ty := mk hy (contDiff_coord 1)
  have tz := mk hz (contDiff_coord 2)
  have txx := mk hxx (contDiff_sq_coord 0); have tyy := mk hyy (contDiff_sq_coord 1)
  have tzz := mk hzz (contDiff_sq_coord 2)
  have txy := mk hxy (contDiff_mul_coords 0 1); have txz := mk hxz (contDiff_mul_coords 0 2)
  have tyz := mk hyz (contDiff_mul_coords 1 2)
  have cd_const (c : ℝ) : ContDiff ℝ (r : ℕ∞) (fun _ : E3 ↦ c) := contDiff_const
  have cd_smul (c : ℝ) {g : E3 → ℝ} (hg : ContDiff ℝ (r : ℕ∞) g) :
      ContDiff ℝ (r : ℕ∞) (fun p ↦ c * g p) := contDiff_const.mul hg
  have s1 := tendstoCr_add_univ (fun k ↦ cd_const (a0 k))
    (fun k ↦ cd_smul (ax k) (contDiff_coord 0)) (cd_const b0) (cd_smul bx (contDiff_coord 0)) t0 tx
  have s2 := tendstoCr_add_univ
    (fun k ↦ (cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0)))
    (fun k ↦ cd_smul (ay k) (contDiff_coord 1))
    ((cd_const b0).add (cd_smul bx (contDiff_coord 0))) (cd_smul by_ (contDiff_coord 1)) s1 ty
  have s3 := tendstoCr_add_univ
    (fun k ↦ ((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1)))
    (fun k ↦ cd_smul (az k) (contDiff_coord 2))
    (((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add (cd_smul by_ (contDiff_coord 1)))
    (cd_smul bz (contDiff_coord 2)) s2 tz
  have s4 := tendstoCr_add_univ
    (fun k ↦ (((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1))).add (cd_smul (az k) (contDiff_coord 2)))
    (fun k ↦ cd_smul (axx k) (contDiff_sq_coord 0))
    ((((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add
      (cd_smul by_ (contDiff_coord 1))).add (cd_smul bz (contDiff_coord 2)))
    (cd_smul bxx (contDiff_sq_coord 0)) s3 txx
  have s5 := tendstoCr_add_univ
    (fun k ↦ ((((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1))).add (cd_smul (az k) (contDiff_coord 2))).add
      (cd_smul (axx k) (contDiff_sq_coord 0)))
    (fun k ↦ cd_smul (ayy k) (contDiff_sq_coord 1))
    (((((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add
      (cd_smul by_ (contDiff_coord 1))).add (cd_smul bz (contDiff_coord 2))).add
      (cd_smul bxx (contDiff_sq_coord 0)))
    (cd_smul byy (contDiff_sq_coord 1)) s4 tyy
  have s6 := tendstoCr_add_univ
    (fun k ↦ (((((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1))).add (cd_smul (az k) (contDiff_coord 2))).add
      (cd_smul (axx k) (contDiff_sq_coord 0))).add (cd_smul (ayy k) (contDiff_sq_coord 1)))
    (fun k ↦ cd_smul (azz k) (contDiff_sq_coord 2))
    ((((((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add
      (cd_smul by_ (contDiff_coord 1))).add (cd_smul bz (contDiff_coord 2))).add
      (cd_smul bxx (contDiff_sq_coord 0))).add (cd_smul byy (contDiff_sq_coord 1)))
    (cd_smul bzz (contDiff_sq_coord 2)) s5 tzz
  have s7 := tendstoCr_add_univ
    (fun k ↦ ((((((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1))).add (cd_smul (az k) (contDiff_coord 2))).add
      (cd_smul (axx k) (contDiff_sq_coord 0))).add (cd_smul (ayy k) (contDiff_sq_coord 1))).add
      (cd_smul (azz k) (contDiff_sq_coord 2)))
    (fun k ↦ cd_smul (axy k) (contDiff_mul_coords 0 1))
    (((((((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add
      (cd_smul by_ (contDiff_coord 1))).add (cd_smul bz (contDiff_coord 2))).add
      (cd_smul bxx (contDiff_sq_coord 0))).add (cd_smul byy (contDiff_sq_coord 1))).add
      (cd_smul bzz (contDiff_sq_coord 2)))
    (cd_smul bxy (contDiff_mul_coords 0 1)) s6 txy
  have s8 := tendstoCr_add_univ
    (fun k ↦ (((((((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1))).add (cd_smul (az k) (contDiff_coord 2))).add
      (cd_smul (axx k) (contDiff_sq_coord 0))).add (cd_smul (ayy k) (contDiff_sq_coord 1))).add
      (cd_smul (azz k) (contDiff_sq_coord 2))).add (cd_smul (axy k) (contDiff_mul_coords 0 1)))
    (fun k ↦ cd_smul (axz k) (contDiff_mul_coords 0 2))
    ((((((((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add
      (cd_smul by_ (contDiff_coord 1))).add (cd_smul bz (contDiff_coord 2))).add
      (cd_smul bxx (contDiff_sq_coord 0))).add (cd_smul byy (contDiff_sq_coord 1))).add
      (cd_smul bzz (contDiff_sq_coord 2))).add (cd_smul bxy (contDiff_mul_coords 0 1)))
    (cd_smul bxz (contDiff_mul_coords 0 2)) s7 txz
  exact tendstoCr_add_univ
    (fun k ↦ ((((((((cd_const (a0 k)).add (cd_smul (ax k) (contDiff_coord 0))).add
      (cd_smul (ay k) (contDiff_coord 1))).add (cd_smul (az k) (contDiff_coord 2))).add
      (cd_smul (axx k) (contDiff_sq_coord 0))).add (cd_smul (ayy k) (contDiff_sq_coord 1))).add
      (cd_smul (azz k) (contDiff_sq_coord 2))).add (cd_smul (axy k) (contDiff_mul_coords 0 1))).add
      (cd_smul (axz k) (contDiff_mul_coords 0 2)))
    (fun k ↦ cd_smul (ayz k) (contDiff_mul_coords 1 2))
    (((((((((cd_const b0).add (cd_smul bx (contDiff_coord 0))).add
      (cd_smul by_ (contDiff_coord 1))).add (cd_smul bz (contDiff_coord 2))).add
      (cd_smul bxx (contDiff_sq_coord 0))).add (cd_smul byy (contDiff_sq_coord 1))).add
      (cd_smul bzz (contDiff_sq_coord 2))).add (cd_smul bxy (contDiff_mul_coords 0 1))).add
      (cd_smul bxz (contDiff_mul_coords 0 2)))
    (cd_smul byz (contDiff_mul_coords 1 2)) s8 tyz

private lemma tendstoCr_lin_poly {r : ℕ} {K : Set E3} (hK : IsCompact K)
    {ax ay az : ℕ → ℝ} {bx by_ bz : ℝ}
    (hx : Tendsto ax atTop (𝓝 bx)) (hy : Tendsto ay atTop (𝓝 by_))
    (hz : Tendsto az atTop (𝓝 bz)) :
    TendstoCrOnCompact r
      (fun k (p : E3) ↦ ax k * p 0 + ay k * p 1 + az k * p 2)
      (fun p : E3 ↦ bx * p 0 + by_ * p 1 + bz * p 2) K := by
  have hz0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h := tendstoCr_quad_poly (r := r) hK hz0 hx hy hz hz0 hz0 hz0 hz0 hz0 hz0
  simpa only [zero_add, zero_mul, add_zero] using h

namespace RenormScheme

section Convergence

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E3 M]
  {r : ℕ} [IsManifold modelE3 (r : ℕ∞) M] {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}
  {c : NonTransverseCycle f} {s : UnfoldingSetup c} {ξ : ℝ} (R : RenormScheme c s ξ)

/-! ### Part 1: Lemma 8.2 (`l.buenaventura`) — Convergence of `leadingMap` -/

lemma contDiff_leadingMap (k : ℕ) (μ : ℝ) : ContDiff ℝ (r : ℕ∞) (R.leadingMap k μ) := by
  rw [R.leadingMap_def]
  have c0 : ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p 0) := contDiff_coord 0
  have c1 : ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p 1) := contDiff_coord 1
  have c2 : ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p 2) := contDiff_coord 2
  refine contDiff_vec3 ?_ ?_ ?_
  · simp only [leadingMap_apply_zero]; fun_prop
  · simp only [leadingMap_apply_one]; fun_prop
  · simp only [leadingMap_apply_two]; fun_prop

lemma contDiff_endomorphismE (μ : ℝ) (ec : EndomorphismCoeffs) :
    ContDiff ℝ (r : ℕ∞) (endomorphismE ξ μ ec) := by
  have heq : endomorphismE ξ μ ec = fun p ↦ vec3 (ξ * p 0 + ec.s1 * p 1)
      (μ + ec.s2 * p 1 ^ 2 + ec.s3 * p 0 ^ 2 + ec.s4 * p 0 * p 1) (ec.s5 * p 1) :=
    funext fun p ↦ by apply vec3_ext <;> simp
  rw [heq]
  have c0 : ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p 0) := contDiff_coord 0
  have c1 : ContDiff ℝ (r : ℕ∞) (fun p : E3 ↦ p 1) := contDiff_coord 1
  refine contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

private lemma prod_tendsto_limit :
    Tendsto (fun k ↦ (R.σPk k) ^ R.m k * c.lamQ ^ R.n k) atTop
      (𝓝 ((tauConst c.qCoeffs c.pCoeffs)⁻¹ * ξ)) := by
  simpa [R.σPk_def] using R.hProd

/-- **Lemma 8.2 (`l.buenaventura`)**: the leading polynomial part `leadingMap k μ` converges in
`C^r` on every compact set `K ⊆ ℝ³` to the limit endomorphism
`E_{ξ, μ, ς̄(ξ, f)}`. -/
theorem lemma_buenaventura (μ : ℝ) {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r (fun k p ↦ R.leadingMap k μ p)
      (endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)) K := by
  rw [TendstoCrOnCompact.vec3_iff isOpen_univ (subset_univ K)
    (Eventually.of_forall fun k ↦ (R.contDiff_leadingMap k μ).contDiffOn)
    (contDiff_endomorphismE (r := r) (ξ := ξ) μ _).contDiffOn]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htau_ne : tauConst c.qCoeffs c.pCoeffs ≠ 0 := c.tauConst_pos.ne'
  have ha32_ne : c.pCoeffs.a₃ - c.pCoeffs.a₂ ≠ 0 := by
    intro h0; have := c.tauConst_pos; simp [tauConst_def, h0] at this
  have hg3_ne : c.qCoeffs.γ₃ ≠ 0 := by
    intro h0; have := c.tauConst_pos; simp [tauConst_def, h0] at this
  have hP := R.prod_tendsto_limit
  have hcT := R.cTilde_tendsto; have hsT := R.sTilde_tendsto
  have hcQ := R.cQ_tendsto; have hsQ := R.sQ_tendsto
  have hlP := R.lamP_pow_tendsto; have hlQ := R.lamQ_pow_tendsto
  have hsPinv := R.σPk_inv_pow_tendsto
  have hP2 : Tendsto (fun k ↦ (R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k)) atTop
      (𝓝 (((tauConst c.qCoeffs c.pCoeffs)⁻¹ * ξ) ^ 2)) := by
    have heq : (fun k ↦ (R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k)) =
        fun k ↦ ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k) ^ 2 := by
      funext k; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (R.m k) 2, mul_comm (R.n k) 2]
    rw [heq]; exact hP.pow 2
  refine ⟨?_, ?_, ?_⟩
  · -- Coordinate 0: `ξ * p 0 + s1 * p 1`
    have heqL (k : ℕ) (p : E3) : R.leadingMap k μ p 0 =
        (c.pCoeffs.a₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
            (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k) +
          (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
            (R.cTilde k * c.pCoeffs.a₃ - R.sTilde k * c.pCoeffs.a₂) * R.sQ k) * p 0 +
        (c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k * c.qCoeffs.α₂ +
          (R.cTilde k * c.pCoeffs.a₂ + R.sTilde k * c.pCoeffs.a₃) * c.qCoeffs.β₂) * p 1 +
        (c.pCoeffs.a₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
            ((-c.qCoeffs.α₁) * R.sQ k + c.qCoeffs.α₃ * R.cQ k) +
          (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
            (R.cTilde k * c.pCoeffs.a₃ - R.sTilde k * c.pCoeffs.a₂) * R.cQ k) * p 2 := by
      simp only [leadingMap_apply_zero]; ring
    have heqR (p : E3) : endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs) p 0 =
        ξ * p 0 + (limitCoeffs ξ c.qCoeffs c.pCoeffs).s1 * p 1 + 0 * p 2 := by simp
    simp_rw [heqL, heqR]
    refine tendstoCr_lin_poly hK ?_ ?_ ?_
    · have ht1 : Tendsto (fun k ↦ c.pCoeffs.a₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
          (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k)) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul hlP).mul hlQ).mul
          ((tendsto_const_nhds.mul hcQ).add (tendsto_const_nhds.mul hsQ)))
      have ht2 := (((hP.mul_const c.qCoeffs.γ₃).mul
        ((hcT.mul_const c.pCoeffs.a₃).sub (hsT.mul_const c.pCoeffs.a₂))).mul hsQ)
      convert ht1.add ht2 using 1
      simp only [tauConst_def, zero_add, mul_one]; field_simp [hsq2_ne, ha32_ne, hg3_ne]
    · have ht1 : Tendsto (fun k ↦ c.pCoeffs.a₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k *
          c.qCoeffs.α₂) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul hlP).mul hsPinv).mul_const c.qCoeffs.α₂)
      have ht2 := ((hcT.mul_const c.pCoeffs.a₂).add (hsT.mul_const c.pCoeffs.a₃)).mul_const
        c.qCoeffs.β₂
      convert ht1.add ht2 using 1
      simp only [limitCoeffs_s1, zero_add]; field_simp [hsq2_ne]
    · have ht1 : Tendsto (fun k ↦ c.pCoeffs.a₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
          ((-c.qCoeffs.α₁) * R.sQ k + c.qCoeffs.α₃ * R.cQ k)) atTop (𝓝 0) := by
        simpa [neg_mul] using (((tendsto_const_nhds.mul hlP).mul hlQ).mul
          (((tendsto_const_nhds.mul hsQ).neg).add (tendsto_const_nhds.mul hcQ)))
      have ht2 : Tendsto (fun k ↦ (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
          (R.cTilde k * c.pCoeffs.a₃ - R.sTilde k * c.pCoeffs.a₂) * R.cQ k) atTop (𝓝 0) := by
        simpa using (((hP.mul_const c.qCoeffs.γ₃).mul
          ((hcT.mul_const c.pCoeffs.a₃).sub (hsT.mul_const c.pCoeffs.a₂))).mul hcQ)
      simpa using ht1.add ht2
  · -- Coordinate 1: `μ + s2 * p 1 ^ 2 + s3 * p 0 ^ 2 + s4 * p 0 * p 1`
    have heqL (k : ℕ) (p : E3) : R.leadingMap k μ p 1 =
        μ +
        (c.pCoeffs.b₁ * (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k) * c.lamQ ^ R.n k *
          (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k)) * p 0 +
        (c.pCoeffs.b₁ * (c.lamP ^ R.m k * c.σQ ^ R.n k) * c.qCoeffs.α₂) * p 1 +
        (c.pCoeffs.b₁ * (c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k) * c.lamQ ^ R.n k *
          ((-c.qCoeffs.α₁) * R.sQ k + c.qCoeffs.α₃ * R.cQ k)) * p 2 +
        ((R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k) *
          (R.sTilde k ^ 2 * c.pCoeffs.b₂ + R.cTilde k ^ 2 * c.pCoeffs.b₃ -
            R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.γ₃ ^ 2 * R.sQ k ^ 2) * p 0 ^ 2 +
        ((R.cTilde k ^ 2 * c.pCoeffs.b₂ + R.sTilde k ^ 2 * c.pCoeffs.b₃ +
          R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.β₂ ^ 2) * p 1 ^ 2 +
        ((R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k) *
          (R.sTilde k ^ 2 * c.pCoeffs.b₂ + R.cTilde k ^ 2 * c.pCoeffs.b₃ -
            R.cTilde k * R.sTilde k * c.pCoeffs.b₄) * c.qCoeffs.γ₃ ^ 2 * R.cQ k ^ 2) * p 2 ^ 2 +
        ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k *
          (2 * R.cTilde k * R.sTilde k * (c.pCoeffs.b₃ - c.pCoeffs.b₂) +
            (R.cTilde k ^ 2 - R.sTilde k ^ 2) * c.pCoeffs.b₄) *
          c.qCoeffs.β₂ * c.qCoeffs.γ₃ * R.sQ k) * (p 0 * p 1) +
        (2 * ((R.σPk k) ^ (2 * R.m k) * c.lamQ ^ (2 * R.n k)) *
          (R.sTilde k ^ 2 * c.pCoeffs.b₂ + R.cTilde k ^ 2 * c.pCoeffs.b₃ -
            R.cTilde k * R.sTilde k * c.pCoeffs.b₄) *
          c.qCoeffs.γ₃ ^ 2 * R.sQ k * R.cQ k) * (p 0 * p 2) +
        ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k *
          (2 * R.cTilde k * R.sTilde k * (c.pCoeffs.b₃ - c.pCoeffs.b₂) +
            (R.cTilde k ^ 2 - R.sTilde k ^ 2) * c.pCoeffs.b₄) *
          c.qCoeffs.β₂ * c.qCoeffs.γ₃ * R.cQ k) * (p 1 * p 2) := by
      simp only [leadingMap_apply_one]; ring
    have heqR (p : E3) : endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs) p 1 =
        μ + 0 * p 0 + 0 * p 1 + 0 * p 2 +
        (limitCoeffs ξ c.qCoeffs c.pCoeffs).s3 * p 0 ^ 2 +
        (limitCoeffs ξ c.qCoeffs c.pCoeffs).s2 * p 1 ^ 2 + 0 * p 2 ^ 2 +
        (limitCoeffs ξ c.qCoeffs c.pCoeffs).s4 * (p 0 * p 1) +
        0 * (p 0 * p 2) + 0 * (p 1 * p 2) := by simp; ring
    simp_rw [heqL, heqR]
    have hdeg1 := R.lamP_σPk_σQ_tendsto_zero_deg1
    have hlinQ := R.lamP_σQ_tendsto_zero
    have hquadB := (((hsT.pow 2).mul_const c.pCoeffs.b₂).add
      ((hcT.pow 2).mul_const c.pCoeffs.b₃)).sub ((hcT.mul hsT).mul_const c.pCoeffs.b₄)
    have hcrossB := ((((tendsto_const_nhds (x := (2 : ℝ))).mul hcT).mul hsT).mul_const
      (c.pCoeffs.b₃ - c.pCoeffs.b₂)).add
      (((hcT.pow 2).sub (hsT.pow 2)).mul_const c.pCoeffs.b₄)
    refine tendstoCr_quad_poly hK tendsto_const_nhds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa using (((tendsto_const_nhds.mul hdeg1).mul hlQ).mul
        ((tendsto_const_nhds.mul hcQ).add (tendsto_const_nhds.mul hsQ)))
    · simpa using ((tendsto_const_nhds.mul hlinQ).mul_const c.qCoeffs.α₂)
    · simpa [neg_mul] using (((tendsto_const_nhds.mul hdeg1).mul hlQ).mul
        (((tendsto_const_nhds.mul hsQ).neg).add (tendsto_const_nhds.mul hcQ)))
    · convert ((hP2.mul hquadB).mul_const (c.qCoeffs.γ₃ ^ 2)).mul (hsQ.pow 2) using 2
      simp only [limitCoeffs_s3, tauConst_def, one_pow, mul_one]
      have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [one_div, inv_pow, hsq2_sq, one_div]
      have hsq' : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [← sq]; exact hsq
      rw [hsq, hsq']; field_simp [hsq2_ne, ha32_ne, hg3_ne]
      rw [hsq2_sq]
    · convert ((((hcT.pow 2).mul_const c.pCoeffs.b₂).add
        ((hsT.pow 2).mul_const c.pCoeffs.b₃)).add
        ((hcT.mul hsT).mul_const c.pCoeffs.b₄)).mul_const (c.qCoeffs.β₂ ^ 2) using 2
      simp only [limitCoeffs_s2]
      have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [one_div, inv_pow, hsq2_sq, one_div]
      have hsq' : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by rw [← sq]; exact hsq
      rw [hsq, hsq']; ring
    · simpa using ((hP2.mul hquadB).mul_const (c.qCoeffs.γ₃ ^ 2)).mul (hcQ.pow 2)
    · convert (((hP.mul hcrossB).mul_const c.qCoeffs.β₂).mul_const c.qCoeffs.γ₃).mul hsQ using 2
      simp only [limitCoeffs_s4, tauConst_def, mul_one, sub_self, zero_mul, add_zero]
      have hsq' : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [← sq, one_div, inv_pow, hsq2_sq, one_div]
      rw [mul_assoc (2 : ℝ), hsq']; field_simp [hsq2_ne, ha32_ne, hg3_ne]
    · simpa using ((((tendsto_const_nhds.mul hP2).mul hquadB).mul_const (c.qCoeffs.γ₃ ^ 2)).mul
        hsQ).mul hcQ
    · simpa using (((hP.mul hcrossB).mul_const c.qCoeffs.β₂).mul_const c.qCoeffs.γ₃).mul hcQ
  · -- Coordinate 2: `s5 * p 1` (uses `c.pCoeffs.hc : c₂ = c₃`)
    have heqL (k : ℕ) (p : E3) : R.leadingMap k μ p 2 =
        (c.pCoeffs.c₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
            (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k) +
          (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
            (R.cTilde k * c.pCoeffs.c₃ - R.sTilde k * c.pCoeffs.c₂) * R.sQ k) * p 0 +
        (c.pCoeffs.c₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k * c.qCoeffs.α₂ +
          (R.cTilde k * c.pCoeffs.c₂ + R.sTilde k * c.pCoeffs.c₃) * c.qCoeffs.β₂) * p 1 +
        (c.pCoeffs.c₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
            ((-c.qCoeffs.α₁) * R.sQ k + c.qCoeffs.α₃ * R.cQ k) +
          (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
            (R.cTilde k * c.pCoeffs.c₃ - R.sTilde k * c.pCoeffs.c₂) * R.cQ k) * p 2 := by
      simp only [leadingMap_apply_two]; ring
    have heqR (p : E3) : endomorphismE ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs) p 2 =
        0 * p 0 + (limitCoeffs ξ c.qCoeffs c.pCoeffs).s5 * p 1 + 0 * p 2 := by simp
    simp_rw [heqL, heqR]
    refine tendstoCr_lin_poly hK ?_ ?_ ?_
    · have ht1 : Tendsto (fun k ↦ c.pCoeffs.c₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
          (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k)) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul hlP).mul hlQ).mul
          ((tendsto_const_nhds.mul hcQ).add (tendsto_const_nhds.mul hsQ)))
      have ht2 := (((hP.mul_const c.qCoeffs.γ₃).mul
        ((hcT.mul_const c.pCoeffs.c₃).sub (hsT.mul_const c.pCoeffs.c₂))).mul hsQ)
      convert ht1.add ht2 using 1
      simp only [c.pCoeffs.hc, sub_self, mul_zero, zero_mul, add_zero]
    · have ht1 : Tendsto (fun k ↦ c.pCoeffs.c₁ * c.lamP ^ R.m k * (R.σPk k)⁻¹ ^ R.m k *
          c.qCoeffs.α₂) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul hlP).mul hsPinv).mul_const c.qCoeffs.α₂)
      have ht2 := ((hcT.mul_const c.pCoeffs.c₂).add (hsT.mul_const c.pCoeffs.c₃)).mul_const
        c.qCoeffs.β₂
      convert ht1.add ht2 using 1
      simp only [limitCoeffs_s5, zero_add]; field_simp [hsq2_ne]
    · have ht1 : Tendsto (fun k ↦ c.pCoeffs.c₁ * c.lamP ^ R.m k * c.lamQ ^ R.n k *
          ((-c.qCoeffs.α₁) * R.sQ k + c.qCoeffs.α₃ * R.cQ k)) atTop (𝓝 0) := by
        simpa [neg_mul] using (((tendsto_const_nhds.mul hlP).mul hlQ).mul
          (((tendsto_const_nhds.mul hsQ).neg).add (tendsto_const_nhds.mul hcQ)))
      have ht2 : Tendsto (fun k ↦ (R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.qCoeffs.γ₃ *
          (R.cTilde k * c.pCoeffs.c₃ - R.sTilde k * c.pCoeffs.c₂) * R.cQ k) atTop (𝓝 0) := by
        simpa using (((hP.mul_const c.qCoeffs.γ₃).mul
          ((hcT.mul_const c.pCoeffs.c₃).sub (hsT.mul_const c.pCoeffs.c₂))).mul hcQ)
      simpa using ht1.add ht2

/-! ### Part 2: `C^r` Scale Bounds on `stepA`, `hatH`, `stepC` and Claim 8.4 (`cl.reduction`) -/

lemma stepA_bounds_for_orderTwo (hr : 2 ≤ r) (B : ℝ) (i : Fin 3) :
    (∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      ‖iteratedFDeriv ℝ j (fun x ↦ c.Htilde i (R.stepA k x)) p‖ ≤ C * c.lamQ ^ (2 * R.n k)) ∧
    (∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ closedBall (0 : E3) B,
      ‖iteratedFDeriv ℝ j (R.hatH k i) p‖ ≤
        C * ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k)) := by
  let sSeq : ℕ → ℝ := fun k ↦ c.lamQ ^ R.n k
  let tSeq : ℕ → ℝ := fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k
  have hs0 : ∀ k, 0 ≤ sSeq k := fun k ↦ pow_nonneg c.lamQ_pos.le _
  have ht0 : ∀ k, 0 ≤ tSeq k := fun k ↦
    mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _)
      (pow_nonneg c.lamQ_pos.le _))
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)
  have hs_lim : Tendsto sSeq atTop (𝓝 0) := R.lamQ_pow_tendsto
  have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
    simpa [tSeq] using (R.σPk_inv_pow_tendsto.mul R.lamQ_pow_tendsto).mul R.σQ_inv_pow_tendsto
  obtain ⟨CL, hCL, hLbd⟩ := R.norm_stepALin_le
  have ht_le : ∀ᶠ k in atTop, tSeq k ≤ 1 * sSeq k := by
    filter_upwards [R.eventually_one_lt_σPk] with k hkσ
    have h1 : (R.σPk k)⁻¹ ^ R.m k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (R.σPk_pos k).le) ((inv_le_one₀ (R.σPk_pos k)).mpr hkσ.le)
    have h2 : c.σQ⁻¹ ^ R.n k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le)
        ((inv_le_one₀ (zero_lt_one.trans c.σQ_gt_one)).mpr c.σQ_gt_one.le)
    have hnn : 0 ≤ c.σQ⁻¹ ^ R.n k :=
      pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) (R.n k)
    have h12 : (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k ≤ 1 := by nlinarith
    dsimp [tSeq, sSeq]
    rw [one_mul, show (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k =
      ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) * c.lamQ ^ R.n k by ring]
    exact mul_le_of_le_one_left (pow_nonneg c.lamQ_pos.le _) h12
  have hmain := iteratedFDeriv_comp_affine_orderTwo hr c.hUX_open c.hUX_zero
    (c.hHtilde_smooth i) (c.hHtilde_ord i) (isCompact_closedBall (0 : E3) B)
    (b := R.x0) (L := R.stepALin) (s := sSeq) (t := tSeq) hs0 ht0 hs_lim ht_lim
    (Cb := Real.sqrt 2) (CL := CL) (Cr := 1) (Real.sqrt_pos.mpr (by norm_num)) hCL zero_lt_one
    (Eventually.of_forall fun k ↦ (R.norm_x0 k).le)
    (hLbd.mono fun k hk ↦ by simpa [tSeq, mul_assoc] using hk) ht_le
  have hst (k : ℕ) : sSeq k * tSeq k =
      (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k := by
    dsimp [sSeq, tSeq]; rw [two_mul, pow_add]; ring
  have hss (k : ℕ) : sSeq k ^ 2 = c.lamQ ^ (2 * R.n k) := by
    dsimp [sSeq]; rw [two_mul, pow_add, sq]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨C, hC, hev⟩ := hmain.1 j hj
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev, ht_le, ht_lim.eventually (Iio_mem_nhds one_pos)] with k hk htle ht1 p hp
    have h1 := hk p hp
    have heq_s : (fun x ↦ c.Htilde i (R.x0 k + R.stepALin k x)) =
        fun x ↦ c.Htilde i (R.stepA k x) := funext fun x ↦ by rw [R.stepA_eq_affine]
    rw [heq_s] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← hss k]
    rcases j with _ | _ | j''
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sq]
      exact mul_le_mul_of_nonneg_left (by simpa using htle) (hs0 k)
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.succ_inj, Nat.add_eq_zero_iff]
      have hpow : tSeq k ^ (j'' + 2) ≤ tSeq k ^ 2 := by
        rw [pow_add]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (ht0 k) ht1.le)
      exact hpow.trans (pow_le_pow_left₀ (ht0 k) (by simpa using htle) 2)
  · obtain ⟨C, hC, hev⟩ := hmain.2 j hj
    refine ⟨C, hC, hev.mono fun k hk p hp ↦ ?_⟩
    simpa only [R.hatH_def, R.stepA_eq_affine, hst] using hk p hp

lemma contDiffOn_Htilde_stepA (B : ℝ) (i : Fin 3) :
    ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun x ↦ c.Htilde i (R.stepA k x)) (ball (0 : E3) B) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp c.hUX_open 0 c.hUX_zero
  filter_upwards [R.stepA_tendsto_zero_uniform B hδ] with k hk
  have hcdA : ContDiffOn ℝ (r : ℕ∞) (R.stepA k) (ball (0 : E3) B) := by
    have : R.stepA k = fun x ↦ R.x0 k + R.stepALin k x := funext (R.stepA_eq_affine k)
    rw [this]; exact (contDiff_const.add (R.stepALin k).contDiff).contDiffOn.of_le le_top
  exact (c.hHtilde_smooth i).comp hcdA fun p hp ↦
    hball (mem_ball_zero_iff.mpr (hk p (ball_subset_closedBall hp)))

lemma contDiffOn_hatH (B : ℝ) (i : Fin 3) :
    ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (R.hatH k i) (ball (0 : E3) B) := by
  filter_upwards [R.contDiffOn_Htilde_stepA B i] with k hk
  rw [R.hatH_def]; exact hk.sub contDiffOn_const

lemma contDiffOn_stepC (B : ℝ) :
    ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (R.stepC k) (ball (0 : E3) B) := by
  filter_upwards [R.contDiffOn_Htilde_stepA B 0, R.contDiffOn_hatH B 1,
    R.contDiffOn_hatH B 2] with k hH0 hh1 hh2
  rw [R.stepC_def]
  have c0 : ContDiffOn ℝ (r : ℕ∞) (fun p : E3 ↦ p 0) (ball (0 : E3) B) :=
    (contDiff_coord 0).contDiffOn
  have c1 : ContDiffOn ℝ (r : ℕ∞) (fun p : E3 ↦ p 1) (ball (0 : E3) B) :=
    (contDiff_coord 1).contDiffOn
  have c2 : ContDiffOn ℝ (r : ℕ∞) (fun p : E3 ↦ p 2) (ball (0 : E3) B) :=
    (contDiff_coord 2).contDiffOn
  refine contDiffOn_vec3 ?_ ?_ ?_
  · simp only [stepC_apply_zero, stepB_apply_zero]
    exact contDiffOn_const.mul ((((contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_const.mul ((contDiffOn_const.mul c0).sub (contDiffOn_const.mul c2))).add
        (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))))).add
      (contDiffOn_const.mul c1)).add hH0))
  · simp only [stepC_apply_one]
    exact ((contDiffOn_const.mul c1).sub
      (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))).add
      (contDiffOn_const.mul ((contDiffOn_const.mul hh1).sub (contDiffOn_const.mul hh2)))
  · simp only [stepC_apply_two]
    exact ((contDiffOn_const.mul c1).add
      (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))).add
      (contDiffOn_const.mul ((contDiffOn_const.mul hh1).add (contDiffOn_const.mul hh2)))

private lemma stepC_split_scales (hr : 2 ≤ r) (B : ℝ) :
    let u : ℕ → E3 → E3 := fun k p ↦ vec3 (R.stepC k p 0) 0 0
    let v : ℕ → E3 → E3 := fun k p ↦ vec3 0 (R.stepC k p 1) (R.stepC k p 2)
    let A : ℕ → ℝ := fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k
    let Bsc : ℕ → ℝ := fun k ↦ c.lamP ^ R.m k
    (∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (u k) (ball (0 : E3) B)) ∧
    (∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (v k) (ball (0 : E3) B)) ∧
    (∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (u k) p‖ ≤ C * Bsc k) ∧
    (∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (v k) p‖ ≤ C * A k) := by
  intro u v A Bsc
  have hApos : ∀ k, 0 < A k := fun k ↦ mul_pos (pow_pos (inv_pos.mpr (R.σPk_pos k)) _)
    (pow_pos (inv_pos.mpr (zero_lt_one.trans c.σQ_gt_one)) _)
  have hBpos : ∀ k, 0 < Bsc k := fun k ↦ pow_pos c.lamP_pos _
  have hW : IsOpen (ball (0 : E3) B) := isOpen_ball
  have hstepC_cd := R.contDiffOn_stepC B
  have hcd_i (i : Fin 3) :
      ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ R.stepC k p i) (ball (0 : E3) B) :=
    hstepC_cd.mono fun k hk ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hk
      (mapsTo_univ _ _)
  have hu_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (u k) (ball (0 : E3) B) :=
    (hcd_i 0).mono fun k hk ↦ contDiffOn_vec3 hk contDiffOn_const contDiffOn_const
  have hv_cd : ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (v k) (ball (0 : E3) B) := by
    filter_upwards [hcd_i 1, hcd_i 2] with k h1 h2
    exact contDiffOn_vec3 contDiffOn_const h1 h2
  have hzero_scale (sSeq : ℕ → ℝ) (hs : ∀ k, 0 ≤ sSeq k) :
      ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
        ‖iteratedFDeriv ℝ j (fun _ : E3 ↦ (0 : ℝ)) p‖ ≤ C * sSeq k := fun j _ ↦
    ⟨1, zero_lt_one, Eventually.of_forall fun k p _ ↦ by
      have : iteratedFDeriv ℝ j (fun _ : E3 ↦ (0 : ℝ)) p = 0 := by
        rcases j with _ | j
        · ext; simp
        · simp
      rw [this, norm_zero]; exact mul_nonneg zero_le_one (hs k)⟩
  -- Scale bound for coordinate 0 of `stepC`: `O(lamP^m_k)`
  have hstepC0_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (fun p ↦ R.stepC k p 0) p‖ ≤ C * Bsc k := by
    -- Write `stepC k p 0 = lamP^m_k * stepB k p 0` and bound `stepB k · 0` by `O(1)`.
    have h1_cd :
        ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ R.stepB k p 0) (ball (0 : E3) B) := by
      filter_upwards [R.contDiffOn_Htilde_stepA B 0] with k hH0
      simp only [stepB_apply_zero]
      have c0 := (contDiff_coord (r := r) 0).contDiffOn (s := ball (0 : E3) B)
      have c1 := (contDiff_coord (r := r) 1).contDiffOn (s := ball (0 : E3) B)
      have c2 := (contDiff_coord (r := r) 2).contDiffOn (s := ball (0 : E3) B)
      exact (((contDiffOn_const.add (contDiffOn_const.mul
        ((contDiffOn_const.mul ((contDiffOn_const.mul c0).sub (contDiffOn_const.mul c2))).add
          (contDiffOn_const.mul ((contDiffOn_const.mul c0).add (contDiffOn_const.mul c2)))))).add
        (contDiffOn_const.mul c1)).add hH0)
    have hB0_bdd : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
        ‖iteratedFDeriv ℝ j (fun p ↦ R.stepB k p 0) p‖ ≤ C * 1 := by
      have h1_ev : ∀ᶠ k in atTop,
          |(R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k| ≤ 1 * 1 := by
        filter_upwards [R.eventually_one_lt_σPk] with k hkσ
        have h1 : (R.σPk k)⁻¹ ^ R.m k ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr (R.σPk_pos k).le) ((inv_le_one₀ (R.σPk_pos k)).mpr hkσ.le)
        have h2 : c.lamQ ^ R.n k ≤ 1 := pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le
        have h3 : c.σQ⁻¹ ^ R.n k ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le)
            ((inv_le_one₀ (zero_lt_one.trans c.σQ_gt_one)).mpr c.σQ_gt_one.le)
        rw [abs_of_nonneg (by positivity [R.σPk_pos k, c.lamQ_pos, zero_lt_one.trans c.σQ_gt_one])]
        have hnn1 : 0 ≤ (R.σPk k)⁻¹ ^ R.m k := pow_nonneg (inv_nonneg.mpr (R.σPk_pos k).le) _
        have hnn2 : 0 ≤ c.lamQ ^ R.n k := pow_nonneg c.lamQ_pos.le _
        have hnn3 : 0 ≤ c.σQ⁻¹ ^ R.n k :=
          pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _
        calc (R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k ≤ 1 * 1 * 1 := by gcongr
          _ = 1 * 1 := by ring
      have h2_ev : ∀ᶠ k in atTop, |(R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k| ≤ 1 * 1 := by
        filter_upwards [R.eventually_one_lt_σPk] with k hkσ
        have h1 : (R.σPk k)⁻¹ ^ (2 * R.m k) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr (R.σPk_pos k).le) ((inv_le_one₀ (R.σPk_pos k)).mpr hkσ.le)
        have h3 : c.σQ⁻¹ ^ R.n k ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le)
            ((inv_le_one₀ (zero_lt_one.trans c.σQ_gt_one)).mpr c.σQ_gt_one.le)
        have hnn3 : 0 ≤ c.σQ⁻¹ ^ R.n k :=
          pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _
        rw [abs_of_nonneg (by positivity [R.σPk_pos k, zero_lt_one.trans c.σQ_gt_one])]
        exact mul_le_mul h1 h3 hnn3 zero_le_one
      have hlin_c : ∀ j ≤ r, ∃ C > (0 : ℝ), ∀ᶠ (_ : ℕ) in atTop, ∀ p ∈ ball (0 : E3) B,
          ‖iteratedFDeriv ℝ j (fun _ : E3 ↦ (1 : ℝ)) p‖ ≤ C * 1 := by
        intro j _
        refine ⟨1, zero_lt_one, Eventually.of_forall fun _ p _ ↦ ?_⟩
        rcases j with _ | j
        · simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_succ_const]
      have hterm0 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
          ‖iteratedFDeriv ℝ j (fun p : E3 ↦
            ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
              (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k)) * p 0) p‖ ≤ C * 1 := by
        refine norm_iteratedFDeriv_const_mul_scale (fun _ ↦ zero_le_one) (contDiff_coord 0)
          (B := B) (Ca := |c.qCoeffs.α₁| + |c.qCoeffs.α₃| + 1) (by positivity) ?_
        filter_upwards [h1_ev] with k hk
        rw [abs_mul]
        have htr : |c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k| ≤
            |c.qCoeffs.α₁| + |c.qCoeffs.α₃| := by
          calc _ ≤ |c.qCoeffs.α₁ * R.cQ k| + |c.qCoeffs.α₃ * R.sQ k| := abs_add_le _ _
            _ = |c.qCoeffs.α₁| * |R.cQ k| + |c.qCoeffs.α₃| * |R.sQ k| := by rw [abs_mul, abs_mul]
            _ ≤ |c.qCoeffs.α₁| * 1 + |c.qCoeffs.α₃| * 1 := by
                gcongr
                · exact R.abs_cQ_le_one k
                · exact R.abs_sQ_le_one k
            _ = _ := by ring
        exact (mul_le_mul hk htr (abs_nonneg _) (by positivity)).trans (by linarith)
      have hterm2 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
          ‖iteratedFDeriv ℝ j (fun p : E3 ↦
            ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
              (-c.qCoeffs.α₁ * R.sQ k + c.qCoeffs.α₃ * R.cQ k)) * p 2) p‖ ≤ C * 1 := by
        refine norm_iteratedFDeriv_const_mul_scale (fun _ ↦ zero_le_one) (contDiff_coord 2)
          (B := B) (Ca := |c.qCoeffs.α₁| + |c.qCoeffs.α₃| + 1) (by positivity) ?_
        filter_upwards [h1_ev] with k hk
        rw [abs_mul]
        have htr : |-c.qCoeffs.α₁ * R.sQ k + c.qCoeffs.α₃ * R.cQ k| ≤
            |c.qCoeffs.α₁| + |c.qCoeffs.α₃| := by
          calc _ ≤ |-c.qCoeffs.α₁ * R.sQ k| + |c.qCoeffs.α₃ * R.cQ k| := abs_add_le _ _
            _ = |c.qCoeffs.α₁| * |R.sQ k| + |c.qCoeffs.α₃| * |R.cQ k| := by
                rw [abs_mul, abs_neg, abs_mul]
            _ ≤ |c.qCoeffs.α₁| * 1 + |c.qCoeffs.α₃| * 1 := by
                gcongr
                · exact R.abs_sQ_le_one k
                · exact R.abs_cQ_le_one k
            _ = _ := by ring
        exact (mul_le_mul hk htr (abs_nonneg _) (by positivity)).trans (by linarith)
      have hterm1 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
          ‖iteratedFDeriv ℝ j (fun p : E3 ↦
            ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.α₂) * p 1) p‖ ≤ C * 1 := by
        refine norm_iteratedFDeriv_const_mul_scale (fun _ ↦ zero_le_one) (contDiff_coord 1)
          (B := B) (Ca := |c.qCoeffs.α₂| + 1) (by positivity) ?_
        filter_upwards [h2_ev] with k hk
        rw [abs_mul]
        exact (mul_le_mul hk le_rfl (abs_nonneg _) (by positivity)).trans (by linarith)
      have hH0_bd : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
          ‖iteratedFDeriv ℝ j (fun p ↦ c.Htilde 0 (R.stepA k p)) p‖ ≤ C * 1 := fun j hj ↦ by
        obtain ⟨C, hC, hev⟩ := (R.stepA_bounds_for_orderTwo hr B 0).1 j hj
        refine ⟨C, hC, hev.mono fun k hk p hp ↦ (hk p (ball_subset_closedBall hp)).trans ?_⟩
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le) hC.le
      have hsum1 := norm_iteratedFDeriv_add_scale hW
        (Eventually.of_forall fun _ ↦ contDiffOn_const)
        (Eventually.of_forall fun k ↦ (contDiff_const.mul (contDiff_coord 0)).contDiffOn)
        hlin_c hterm0
      have hsum2 := norm_iteratedFDeriv_add_scale hW
        (Eventually.of_forall fun k ↦ (contDiff_const.add
          (contDiff_const.mul (contDiff_coord 0))).contDiffOn)
        (Eventually.of_forall fun k ↦ (contDiff_const.mul (contDiff_coord 2)).contDiffOn)
        hsum1 hterm2
      have hsum3 := norm_iteratedFDeriv_add_scale hW
        (Eventually.of_forall fun k ↦ ((contDiff_const.add
          (contDiff_const.mul (contDiff_coord 0))).add
          (contDiff_const.mul (contDiff_coord 2))).contDiffOn)
        (Eventually.of_forall fun k ↦ (contDiff_const.mul (contDiff_coord 1)).contDiffOn)
        hsum2 hterm1
      have hsum4 := norm_iteratedFDeriv_add_scale hW
        (Eventually.of_forall fun k ↦ (((contDiff_const.add
          (contDiff_const.mul (contDiff_coord 0))).add
          (contDiff_const.mul (contDiff_coord 2))).add
          (contDiff_const.mul (contDiff_coord 1))).contDiffOn)
        (R.contDiffOn_Htilde_stepA B 0) hsum3 hH0_bd
      intro j hj
      obtain ⟨C, hC, hev⟩ := hsum4 j hj
      refine ⟨C, hC, hev.mono fun k hk p hp ↦ ?_⟩
      have heq_f : (fun p ↦ R.stepB k p 0) = fun p ↦
          1 + ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
              (c.qCoeffs.α₁ * R.cQ k + c.qCoeffs.α₃ * R.sQ k)) * p 0 +
            ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k *
              (-c.qCoeffs.α₁ * R.sQ k + c.qCoeffs.α₃ * R.cQ k)) * p 2 +
            ((R.σPk k)⁻¹ ^ (2 * R.m k) * c.σQ⁻¹ ^ R.n k * c.qCoeffs.α₂) * p 1 +
            c.Htilde 0 (R.stepA k p) := funext fun x ↦ by simp only [stepB_apply_zero]; ring
      rw [heq_f]; exact hk p hp
    intro j hj
    obtain ⟨C, hC, hev⟩ := hB0_bdd j hj
    refine ⟨C, hC, ?_⟩
    filter_upwards [h1_cd, hev] with k hcd hk p hp
    have heq_c : (fun p ↦ R.stepC k p 0) = Bsc k • fun p ↦ R.stepB k p 0 :=
      funext fun x ↦ by simp [Bsc, stepC_apply_zero]
    rw [heq_c, iteratedFDeriv_const_smul_apply
      ((hcd.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)), norm_smul,
      Real.norm_eq_abs, abs_of_pos (hBpos k), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hk p hp) (hBpos k).le
  -- Scale bound for coordinates 1 and 2 of `stepC`: `O(σPk⁻¹^m_k * σ_Q⁻¹^n_k)`
  obtain ⟨K₀, hK₀, hprod_bd⟩ := R.exists_prod_bounds
  have hhat_A (i : Fin 3) : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (fun p ↦ (R.σPk k) ^ R.m k * R.hatH k i p) p‖ ≤ C * A k := by
    intro j hj
    obtain ⟨C, hC, hev⟩ := (R.stepA_bounds_for_orderTwo hr B i).2 j hj
    refine ⟨C * K₀, by positivity, ?_⟩
    filter_upwards [R.contDiffOn_hatH B i, hev, hprod_bd] with k hcd hk ⟨_, hP_ub, _⟩ p hp
    have hd : ContDiffAt ℝ j (R.hatH k i) p :=
      (hcd.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
    change ‖iteratedFDeriv ℝ j ((R.σPk k) ^ R.m k • R.hatH k i) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos (R.σPk_pos k) _)]
    have h1 := hk p (ball_subset_closedBall hp)
    have hPpos := pow_pos (R.σPk_pos k) (R.m k)
    have hlam_le : c.lamQ ^ R.n k ≤ K₀ * (R.σPk k)⁻¹ ^ R.m k := by
      rw [inv_pow]; exact (le_mul_inv_iff₀ hPpos).mpr (by linarith)
    calc (R.σPk k) ^ R.m k * ‖iteratedFDeriv ℝ j (R.hatH k i) p‖
        ≤ (R.σPk k) ^ R.m k *
          (C * ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k)) :=
          mul_le_mul_of_nonneg_left h1 hPpos.le
      _ = C * c.lamQ ^ R.n k * c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k := by
          rw [two_mul, pow_add, inv_pow]; field_simp [hPpos.ne']
      _ ≤ C * 1 * (K₀ * (R.σPk k)⁻¹ ^ R.m k) * c.σQ⁻¹ ^ R.n k := by
          gcongr
          · exact pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _
          · exact pow_nonneg c.lamQ_pos.le _
          · exact pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le
      _ = C * K₀ * A k := by dsimp [A]; ring
  have hcomb_A (a b : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1)
      (sgn : ℝ) (hsgn : |sgn| = 1) :
      ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
        ‖iteratedFDeriv ℝ j (fun p ↦
          ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * a k * c.qCoeffs.β₂) * p 1 +
          (sgn * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b k * c.qCoeffs.γ₃ * R.sQ k)) * p 0 +
          (sgn * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b k * c.qCoeffs.γ₃ * R.cQ k)) * p 2 +
          a k * ((R.σPk k) ^ R.m k * R.hatH k 1 p) +
          (sgn * b k) * ((R.σPk k) ^ R.m k * R.hatH k 2 p)) p‖ ≤ C * A k := by
    have hlam_A : ∀ᶠ k in atTop, c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k ≤ K₀ * A k := by
      filter_upwards [hprod_bd] with k ⟨_, hP_ub, _⟩
      have hPpos := pow_pos (R.σPk_pos k) (R.m k)
      have hlam_le : c.lamQ ^ R.n k ≤ K₀ * (R.σPk k)⁻¹ ^ R.m k := by
        rw [inv_pow]; exact (le_mul_inv_iff₀ hPpos).mpr (by linarith)
      dsimp [A]
      calc c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k
          ≤ (K₀ * (R.σPk k)⁻¹ ^ R.m k) * c.σQ⁻¹ ^ R.n k :=
            mul_le_mul_of_nonneg_right hlam_le
              (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)
        _ = K₀ * ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k) := by ring
    have ht1 := norm_iteratedFDeriv_const_mul_scale (fun k ↦ (hApos k).le)
      (contDiff_coord (r := r) 1)
      (B := B) (a := fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * a k * c.qCoeffs.β₂)
      (Ca := |c.qCoeffs.β₂| + 1) (by positivity) (Eventually.of_forall fun k ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (hApos k)]
        have h1 : |a k| * |c.qCoeffs.β₂| ≤ |c.qCoeffs.β₂| + 1 := by
          nlinarith [ha k, abs_nonneg c.qCoeffs.β₂]
        nlinarith [hApos k])
    have ht0 := norm_iteratedFDeriv_const_mul_scale (fun k ↦ (hApos k).le)
      (contDiff_coord (r := r) 0)
      (B := B) (a := fun k ↦ sgn * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b k * c.qCoeffs.γ₃ * R.sQ k))
      (Ca := K₀ * (|c.qCoeffs.γ₃| + 1)) (by positivity) (hlam_A.mono fun k hk ↦ by
        simp only [abs_mul, hsgn, one_mul, abs_of_nonneg (mul_nonneg (pow_nonneg c.lamQ_pos.le _)
          (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _))]
        have h1 : |b k| * |c.qCoeffs.γ₃| * |R.sQ k| ≤ |c.qCoeffs.γ₃| + 1 := by
          have := hb k; have := R.abs_sQ_le_one k
          calc |b k| * |c.qCoeffs.γ₃| * |R.sQ k| ≤ 1 * |c.qCoeffs.γ₃| * 1 := by gcongr
            _ ≤ |c.qCoeffs.γ₃| + 1 := by linarith
        have hnn : 0 ≤ c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k :=
          mul_nonneg (pow_nonneg c.lamQ_pos.le _)
            (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _)
        calc c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * |b k| * |c.qCoeffs.γ₃| * |R.sQ k|
            = (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k) * (|b k| * |c.qCoeffs.γ₃| * |R.sQ k|) := by ring
          _ ≤ (K₀ * A k) * (|c.qCoeffs.γ₃| + 1) :=
              mul_le_mul hk h1 (by positivity) (mul_nonneg hK₀.le (hApos k).le)
          _ = K₀ * (|c.qCoeffs.γ₃| + 1) * A k := by ring)
    have ht2 := norm_iteratedFDeriv_const_mul_scale (fun k ↦ (hApos k).le)
      (contDiff_coord (r := r) 2)
      (B := B) (a := fun k ↦ sgn * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * b k * c.qCoeffs.γ₃ * R.cQ k))
      (Ca := K₀ * (|c.qCoeffs.γ₃| + 1)) (by positivity) (hlam_A.mono fun k hk ↦ by
        simp only [abs_mul, hsgn, one_mul, abs_of_nonneg (mul_nonneg (pow_nonneg c.lamQ_pos.le _)
          (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans c.σQ_gt_one).le) _))]
        have h1 : |b k| * |c.qCoeffs.γ₃| * |R.cQ k| ≤ |c.qCoeffs.γ₃| + 1 := by
          have := hb k; have := R.abs_cQ_le_one k
          calc |b k| * |c.qCoeffs.γ₃| * |R.cQ k| ≤ 1 * |c.qCoeffs.γ₃| * 1 := by gcongr
            _ ≤ |c.qCoeffs.γ₃| + 1 := by linarith
        calc c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * |b k| * |c.qCoeffs.γ₃| * |R.cQ k|
            = (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k) * (|b k| * |c.qCoeffs.γ₃| * |R.cQ k|) := by ring
          _ ≤ (K₀ * A k) * (|c.qCoeffs.γ₃| + 1) :=
              mul_le_mul hk h1 (by positivity) (mul_nonneg hK₀.le (hApos k).le)
          _ = K₀ * (|c.qCoeffs.γ₃| + 1) * A k := by ring)
    have hhat1 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
        ‖iteratedFDeriv ℝ j (fun p ↦ a k * ((R.σPk k) ^ R.m k * R.hatH k 1 p)) p‖ ≤ C * A k := by
      intro j hj; obtain ⟨C, hC, hev⟩ := hhat_A 1 j hj
      refine ⟨C, hC, ?_⟩
      filter_upwards [R.contDiffOn_hatH B 1, hev] with k hcd hk p hp
      have hd : ContDiffAt ℝ j (fun p ↦ (R.σPk k) ^ R.m k * R.hatH k 1 p) p :=
        ((contDiffOn_const.mul hcd).contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (a k • fun p ↦ (R.σPk k) ^ R.m k * R.hatH k 1 p) p‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha k)).trans (hk p hp)
    have hhat2 : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
        ‖iteratedFDeriv ℝ j (fun p ↦ (sgn * b k) * ((R.σPk k) ^ R.m k * R.hatH k 2 p)) p‖ ≤
          C * A k := by
      intro j hj; obtain ⟨C, hC, hev⟩ := hhat_A 2 j hj
      refine ⟨C, hC, ?_⟩
      filter_upwards [R.contDiffOn_hatH B 2, hev] with k hcd hk p hp
      have hd : ContDiffAt ℝ j (fun p ↦ (R.σPk k) ^ R.m k * R.hatH k 2 p) p :=
        ((contDiffOn_const.mul hcd).contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j ((sgn * b k) • fun p ↦ (R.σPk k) ^ R.m k * R.hatH k 2 p) p‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb k)).trans (hk p hp)
    have hs1 := norm_iteratedFDeriv_add_scale hW
      (Eventually.of_forall fun _ ↦ (contDiff_const.mul (contDiff_coord 1)).contDiffOn)
      (Eventually.of_forall fun _ ↦ (contDiff_const.mul (contDiff_coord 0)).contDiffOn) ht1 ht0
    have hs2 := norm_iteratedFDeriv_add_scale hW
      (Eventually.of_forall fun _ ↦ ((contDiff_const.mul (contDiff_coord 1)).add
        (contDiff_const.mul (contDiff_coord 0))).contDiffOn)
      (Eventually.of_forall fun _ ↦ (contDiff_const.mul (contDiff_coord 2)).contDiffOn) hs1 ht2
    have hs3 := norm_iteratedFDeriv_add_scale hW
      (Eventually.of_forall fun _ ↦ (((contDiff_const.mul (contDiff_coord 1)).add
        (contDiff_const.mul (contDiff_coord 0))).add
        (contDiff_const.mul (contDiff_coord 2))).contDiffOn)
      ((R.contDiffOn_hatH B 1).mono fun k hk ↦ contDiffOn_const.mul (contDiffOn_const.mul hk))
      hs2 hhat1
    exact norm_iteratedFDeriv_add_scale hW
      ((R.contDiffOn_hatH B 1).mono fun k hk ↦
        ((((contDiff_const.mul (contDiff_coord 1)).add
          (contDiff_const.mul (contDiff_coord 0))).add
          (contDiff_const.mul (contDiff_coord 2))).contDiffOn).add
          (contDiffOn_const.mul (contDiffOn_const.mul hk)))
      ((R.contDiffOn_hatH B 2).mono fun k hk ↦ contDiffOn_const.mul (contDiffOn_const.mul hk))
      hs3 hhat2
  have hstepC1_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (fun p ↦ R.stepC k p 1) p‖ ≤ C * A k := by
    have h := hcomb_A R.cTilde R.sTilde R.abs_cTilde_le_one R.abs_sTilde_le_one (-1) (by norm_num)
    intro j hj; obtain ⟨C, hC, hev⟩ := h j hj
    refine ⟨C, hC, hev.mono fun k hk p hp ↦ ?_⟩
    have heq : (fun p ↦ R.stepC k p 1) = fun p ↦
        ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.β₂) * p 1 +
        (-1 * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * R.sQ k)) * p 0 +
        (-1 * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.γ₃ * R.cQ k)) * p 2 +
        R.cTilde k * ((R.σPk k) ^ R.m k * R.hatH k 1 p) +
        (-1 * R.sTilde k) * ((R.σPk k) ^ R.m k * R.hatH k 2 p) :=
      funext fun x ↦ by simp only [stepC_apply_one]; ring
    rw [heq]; exact hk p hp
  have hstepC2_scale : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B,
      ‖iteratedFDeriv ℝ j (fun p ↦ R.stepC k p 2) p‖ ≤ C * A k := by
    have h := hcomb_A R.sTilde R.cTilde R.abs_sTilde_le_one R.abs_cTilde_le_one 1 (by norm_num)
    intro j hj; obtain ⟨C, hC, hev⟩ := h j hj
    refine ⟨C, hC, hev.mono fun k hk p hp ↦ ?_⟩
    have heq : (fun p ↦ R.stepC k p 2) = fun p ↦
        ((R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k * R.sTilde k * c.qCoeffs.β₂) * p 1 +
        (1 * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * R.sQ k)) * p 0 +
        (1 * (c.lamQ ^ R.n k * c.σQ⁻¹ ^ R.n k * R.cTilde k * c.qCoeffs.γ₃ * R.cQ k)) * p 2 +
        R.sTilde k * ((R.σPk k) ^ R.m k * R.hatH k 1 p) +
        (1 * R.cTilde k) * ((R.σPk k) ^ R.m k * R.hatH k 2 p) :=
      funext fun x ↦ by simp only [stepC_apply_two]; ring
    rw [heq]; exact hk p hp
  refine ⟨hu_cd, hv_cd, ?_, ?_⟩
  · exact norm_iteratedFDeriv_vec3_scale hW (hcd_i 0)
      (Eventually.of_forall fun _ ↦ contDiffOn_const)
      (Eventually.of_forall fun _ ↦ contDiffOn_const)
      hstepC0_scale (hzero_scale Bsc fun k ↦ (hBpos k).le) (hzero_scale Bsc fun k ↦ (hBpos k).le)
  · exact norm_iteratedFDeriv_vec3_scale hW
      (Eventually.of_forall fun _ ↦ contDiffOn_const) (hcd_i 1) (hcd_i 2)
      (hzero_scale A fun k ↦ (hApos k).le) hstepC1_scale hstepC2_scale

/-- **Claim 8.4(a) (`cl.reduction`)**: `λ_P^{m_k} σ_{P,k}^{2m_k} σ_Q^{2n_k} H̃_i(x_k) → 0`
in `C^r` on every compact set `K ⊆ ℝ³`. -/
theorem claim_reduction_a (hr : 2 ≤ r) {K : Set E3} (hK : IsCompact K) (i : Fin 3) :
    TendstoCrOnCompact r
      (fun k p ↦ c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) *
        c.Htilde i (R.stepA k p))
      (fun _ ↦ 0) K := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKW : K ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  refine tendstoCr_scale_of_tendsto_zero isOpen_ball hKW R.lamP_σPk_σQ_tendsto_zero
    (R.contDiffOn_Htilde_stepA B' i) fun j hj ↦ ?_
  obtain ⟨C, hC, hev⟩ := (R.stepA_bounds_for_orderTwo hr B' i).1 j hj
  refine ⟨C, hC, hev.mono fun k hk p hp ↦ (hk p (ball_subset_closedBall (hKW hp))).trans ?_⟩
  exact mul_le_of_le_one_right hC.le (pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le)

/-- **Claim 8.4(b) (`cl.reduction`)**: `σ_{P,k}^{2m_k} σ_Q^{n_k} Ĥ_i(x_k) → 0`
in `C^r` on every compact set `K ⊆ ℝ³`. -/
theorem claim_reduction_b (hr : 2 ≤ r) {K : Set E3} (hK : IsCompact K) (i : Fin 3) :
    TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k * R.hatH k i p)
      (fun _ ↦ 0) K := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKW : K ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  have hscale_lim : Tendsto (fun k ↦ ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k) * c.lamQ ^ R.n k)
      atTop (𝓝 0) := by
    simpa using R.prod_tendsto_limit.mul R.lamQ_pow_tendsto
  refine tendstoCr_scale_zero isOpen_ball hKW
    ((R.contDiffOn_hatH B' i).mono fun _ hc ↦ contDiffOn_const.mul hc) hscale_lim fun j hj ↦ ?_
  obtain ⟨C, hC, hev⟩ := (R.stepA_bounds_for_orderTwo hr B' i).2 j hj
  refine ⟨C, hC, ?_⟩
  filter_upwards [R.contDiffOn_hatH B' i, hev] with k hcd hk p hp
  have hd : ContDiffAt ℝ j (R.hatH k i) p :=
    (hcd.contDiffAt (isOpen_ball.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (((R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k) • R.hatH k i) p‖ ≤ _
  have hPpos := pow_pos (R.σPk_pos k) (R.m k)
  have hQpos := pow_pos (zero_lt_one.trans c.σQ_gt_one) (R.n k)
  rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (pow_pos (R.σPk_pos k) _) hQpos)]
  calc (R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k * ‖iteratedFDeriv ℝ j (R.hatH k i) p‖
      ≤ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k *
        (C * ((R.σPk k)⁻¹ ^ R.m k * c.lamQ ^ (2 * R.n k) * c.σQ⁻¹ ^ R.n k)) :=
        mul_le_mul_of_nonneg_left (hk p (ball_subset_closedBall (hKW hp)))
          (mul_nonneg (pow_nonneg (R.σPk_pos k).le _) hQpos.le)
    _ = C * ((R.σPk k) ^ R.m k * c.lamQ ^ R.n k * c.lamQ ^ R.n k) := by
        rw [two_mul, pow_add, two_mul, pow_add, inv_pow, inv_pow]
        field_simp [hPpos.ne', hQpos.ne']

/-- **Claim 8.4(c) (`cl.reduction`)**: `σ_{P,k}^{m_k} σ_Q^{n_k} H_i(x̂_k) → 0`
in `C^r` on every compact set `K ⊆ ℝ³` for `i = 0` and `i = 2`. -/
theorem claim_reduction_c (hr : 2 ≤ r) {K : Set E3} (hK : IsCompact K)
    {i : Fin 3} (hOrd : IsOrderTwoAtZero (c.Hmap i)) :
    TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap i (R.stepC k p))
      (fun _ ↦ 0) K := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKW : K ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  obtain ⟨hu_cd, hv_cd, hu_sc, hv_sc⟩ := R.stepC_split_scales hr B'
  let A : ℕ → ℝ := fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k
  have hApos : ∀ k, 0 < A k := fun k ↦ mul_pos (pow_pos (inv_pos.mpr (R.σPk_pos k)) _)
    (pow_pos (inv_pos.mpr (zero_lt_one.trans c.σQ_gt_one)) _)
  have hA_lim : Tendsto A atTop (𝓝 0) := by
    simpa [A] using R.σPk_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto
  have hBA_le : ∀ᶠ k in atTop, c.lamP ^ R.m k ≤ A k := by
    filter_upwards [R.lamP_σPk_σQ_tendsto_zero_deg1.eventually (Iio_mem_nhds one_pos)] with k hk
    have hPpos := pow_pos (R.σPk_pos k) (R.m k)
    have hQpos := pow_pos (zero_lt_one.trans c.σQ_gt_one) (R.n k)
    have hmul : c.lamP ^ R.m k * ((R.σPk k) ^ R.m k * c.σQ ^ R.n k) < 1 := by
      simpa only [mul_assoc] using hk
    have hle : c.lamP ^ R.m k ≤ ((R.σPk k) ^ R.m k * c.σQ ^ R.n k)⁻¹ := by
      rw [← one_div, le_div_iff₀ (mul_pos hPpos hQpos)]; exact hmul.le
    simpa [A, mul_inv, inv_pow, mul_comm] using hle
  have hstepC_sc : ∀ j ≤ r, ∃ C > 0, ∀ᶠ k in atTop, ∀ p ∈ ball (0 : E3) B',
      ‖iteratedFDeriv ℝ j (R.stepC k) p‖ ≤ C * A k := by
    intro j hj
    obtain ⟨Cu, hCu, huev⟩ := hu_sc j hj
    obtain ⟨Cv, hCv, hvev⟩ := hv_sc j hj
    refine ⟨Cu + Cv, by positivity, ?_⟩
    filter_upwards [hu_cd, hv_cd, huev, hvev, hBA_le] with k hcu hcv hku hkv hba p hp
    have hdu : ContDiffAt ℝ j (fun p ↦ vec3 (R.stepC k p 0) 0 0) p :=
      (hcu.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by exact_mod_cast hj)
    have hdv : ContDiffAt ℝ j (fun p ↦ vec3 0 (R.stepC k p 1) (R.stepC k p 2)) p :=
      (hcv.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by exact_mod_cast hj)
    have hsplit : R.stepC k = (fun p ↦ vec3 (R.stepC k p 0) 0 0) +
        (fun p ↦ vec3 0 (R.stepC k p 1) (R.stepC k p 2)) :=
      funext fun x ↦ by apply vec3_ext <;> simp
    rw [hsplit, iteratedFDeriv_add_apply hdu hdv]
    exact (norm_add_le _ _).trans (by nlinarith [hku p hp, hkv p hp])
  have hH_bd := iteratedFDeriv_comp_orderTwo_bound hr c.hUY_open c.hUY_zero
    (c.hHmap_smooth i) hOrd isOpen_ball hKW (fun k ↦ (hApos k).le) hA_lim
    (R.contDiffOn_stepC B') hstepC_sc
  obtain ⟨δY, hδY, hballY⟩ := Metric.isOpen_iff.mp c.hUY_open 0 c.hUY_zero
  have hH_cd : ∀ᶠ k in atTop,
      ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.Hmap i (R.stepC k p)) (ball (0 : E3) B') := by
    filter_upwards [R.contDiffOn_stepC B', R.stepC_tendsto_zero_uniform hr B' hδY] with k hcd hsm
    exact (c.hHmap_smooth i).comp hcd fun p hp ↦
      hballY (mem_ball_zero_iff.mpr (hsm p (ball_subset_closedBall hp)))
  refine tendstoCr_scale_zero isOpen_ball hKW
    (hH_cd.mono fun _ hc ↦ contDiffOn_const.mul hc) hA_lim fun j hj ↦ ?_
  obtain ⟨C, hC, hev⟩ := hH_bd j hj
  refine ⟨C, hC, ?_⟩
  filter_upwards [hH_cd, hev] with k hcd hk p hp
  have hd : ContDiffAt ℝ j (fun p ↦ c.Hmap i (R.stepC k p)) p :=
    (hcd.contDiffAt (isOpen_ball.mem_nhds (hKW hp))).of_le (by exact_mod_cast hj)
  have hPpos := pow_pos (R.σPk_pos k) (R.m k)
  have hQpos := pow_pos (zero_lt_one.trans c.σQ_gt_one) (R.n k)
  change ‖iteratedFDeriv ℝ j (((R.σPk k) ^ R.m k * c.σQ ^ R.n k) •
    fun p ↦ c.Hmap i (R.stepC k p)) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hPpos hQpos)]
  calc (R.σPk k) ^ R.m k * c.σQ ^ R.n k * ‖iteratedFDeriv ℝ j (fun p ↦ c.Hmap i (R.stepC k p)) p‖
      ≤ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * (C * A k ^ 2) :=
        mul_le_mul_of_nonneg_left (hk p hp) (mul_nonneg hPpos.le hQpos.le)
    _ = C * A k := by
        dsimp [A]; rw [sq, inv_pow, inv_pow]; field_simp [hPpos.ne', hQpos.ne']

/-- **Claim 8.4(d) (`cl.reduction`)**: `σ_{P,k}^{2m_k} σ_Q^{2n_k} H_1(x̂_k) → 0`
in `C^r` on every compact set `K ⊆ ℝ³` (for every `r ≥ 2`, including `r = 2`). -/
theorem claim_reduction_d (hr : 2 ≤ r) {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Hmap 1 (R.stepC k p))
      (fun _ ↦ 0) K := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let B' := max B 0 + 1
  have hKW : K ⊆ ball (0 : E3) B' := fun p hp ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hB hp), le_max_left B 0])
  obtain ⟨hu_cd, hv_cd, hu_sc, hv_sc⟩ := R.stepC_split_scales hr B'
  let A : ℕ → ℝ := fun k ↦ (R.σPk k)⁻¹ ^ R.m k * c.σQ⁻¹ ^ R.n k
  let Bsc : ℕ → ℝ := fun k ↦ c.lamP ^ R.m k
  have hApos : ∀ k, 0 < A k := fun k ↦ mul_pos (pow_pos (inv_pos.mpr (R.σPk_pos k)) _)
    (pow_pos (inv_pos.mpr (zero_lt_one.trans c.σQ_gt_one)) _)
  have hB0 : ∀ k, 0 ≤ Bsc k := fun k ↦ pow_nonneg c.lamP_pos.le _
  have hA_lim : Tendsto A atTop (𝓝 0) := by
    simpa [A] using R.σPk_inv_pow_tendsto.mul R.σQ_inv_pow_tendsto
  have hBA_lim : Tendsto (fun k ↦ Bsc k / A k) atTop (𝓝 0) := by
    have heq : (fun k ↦ Bsc k / A k) =
        fun k ↦ c.lamP ^ R.m k * (R.σPk k) ^ R.m k * c.σQ ^ R.n k := by
      funext k; dsimp [A, Bsc]; rw [inv_pow, inv_pow, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
      ring
    rw [heq]; exact R.lamP_σPk_σQ_tendsto_zero_deg1
  have htan := tendstoCrOnCompact_tangency_comp hr c.hUY_open c.hUY_zero
    (c.hHmap_smooth 1) c.hHmap_ord1 isOpen_ball hKW hApos hB0 hA_lim hBA_lim
    hu_cd hv_cd (fun _ _ ↦ by simp) hu_sc hv_sc
  have heq : (fun k p ↦ (A k)⁻¹ ^ 2 * c.Hmap 1
        (vec3 (R.stepC k p 0) 0 0 + vec3 0 (R.stepC k p 1) (R.stepC k p 2))) =
      fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Hmap 1 (R.stepC k p) := by
    funext k p
    have hsum :
        vec3 (R.stepC k p 0) 0 0 + vec3 0 (R.stepC k p 1) (R.stepC k p 2) = R.stepC k p := by
      apply vec3_ext <;> simp
    have hcoeff : (A k)⁻¹ ^ 2 = (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) := by
      dsimp [A]
      rw [mul_inv, inv_pow, inv_pow, inv_inv, inv_inv, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm (R.m k) 2, mul_comm (R.n k) 2]
    rw [hsum, hcoeff]
  rwa [heq] at htan

/-- **Claim 8.4 (`cl.reduction`)**: bundled `C^r` convergence to `0` on compact sets `K` of all
four remainder families (a)–(d). -/
theorem claim_reduction (hr : 2 ≤ r) {K : Set E3} (hK : IsCompact K) :
    TendstoCrOnCompact r
      (fun k p ↦ c.lamP ^ R.m k * (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) *
        c.Htilde 0 (R.stepA k p)) (fun _ ↦ 0) K ∧
    (∀ i : Fin 3, TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ R.n k * R.hatH k i p) (fun _ ↦ 0) K) ∧
    TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap 0 (R.stepC k p)) (fun _ ↦ 0) K ∧
    TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ R.m k * c.σQ ^ R.n k * c.Hmap 2 (R.stepC k p)) (fun _ ↦ 0) K ∧
    TendstoCrOnCompact r
      (fun k p ↦ (R.σPk k) ^ (2 * R.m k) * c.σQ ^ (2 * R.n k) * c.Hmap 1 (R.stepC k p))
      (fun _ ↦ 0) K :=
  ⟨R.claim_reduction_a hr hK 0, fun i ↦ R.claim_reduction_b hr hK i,
    R.claim_reduction_c hr hK c.hHmap_ord0, R.claim_reduction_c hr hK c.hHmap_ord2,
    R.claim_reduction_d hr hK⟩


lemma contDiffOn_Hmap_stepC (hr : 2 ≤ r) (B : ℝ) (i : Fin 3) :
    ∀ᶠ k in atTop, ContDiffOn ℝ (r : ℕ∞) (fun p ↦ c.Hmap i (R.stepC k p)) (ball (0 : E3) B) := by
  obtain ⟨δY, hδY, hballY⟩ := Metric.isOpen_iff.mp c.hUY_open 0 c.hUY_zero
  filter_upwards [R.contDiffOn_stepC B, R.stepC_tendsto_zero_uniform hr B hδY] with k hcd hsm
  exact (c.hHmap_smooth i).comp hcd fun p hp ↦
    hballY (mem_ball_zero_iff.mpr (hsm p (ball_subset_closedBall hp)))

end Convergence

end RenormScheme

end Papers.arxiv_1806_06409

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01170.L2UnitalSpace
public import Papers.arxiv_1811_01170.RadonPietsch

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Unital Positive Mappings from `C(X)` to `(H, e)` (Section 4.3)

Formalization of Section 4.3 (`\label{subsecCHe}`, `\label{lemCRT0}`, `\label{lemCRT1}`,
`\label{remCRT1}`, `\label{corCHe1}`, and the concluding amplification remark at lines 3170–3177)
of Anar Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170`, `arXiv:1811.01170v2`).

## Main declarations

* `IsHSupportOn`, `IsHSupportOnOfType`, `IsMaximalHSupportOn`,
  `IsMaximalHSupportOn.tsum_norm_sq_off_le_one`, `IsMaximalHSupportOn.isHSupportOnOfType_two`:
  `H`-supports on `(X, μ)`, type-`p` supports, and maximal `H`-supports (lines 2898–2920).
* `IsPositiveContinuousMap`, `IsUnitalPositiveContinuousMap`, `continuousSupportOp`,
  `typeTwoSupportExt`, `lemCRT0`: Lemma `\label{lemCRT0}` (lines 2922–2973).
* `tendsto_integral_finset_continuousSupportOp`, `lemCRT1`, `lemCRT1_measure_unique`,
  `lemCRT1_support_unique`: Proposition `\label{lemCRT1}` (lines 2979–3055).
* `pettisIntegral`, `existsUnique_pettisIntegral`, `exists_borelPartition_riemannSum_approx`,
  `pettisIntegral_mem_closed_cone_of_continuous`, `remCRT1`: Remark `\label{remCRT1}` (3057–3074).
* `tsum_sq_inner_le_integral_norm_sq`, `summingENorm_one_continuousSupportOp_le`,
  `IsHSupportOn.isUnitalHSupportIn`, `corCHe1_of_isHSupportOn`, `corCHe1`,
  `continuousMapRadonAdjoint`, `continuousMap_amplification_subset_minQuantization`:
  Theorem `\label{corCHe1}` and amplification remark `T^{(∞)}(M(C(X))_+) ⊆ min c` (3080–3177).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal InnerProductSpace lp Matrix MatrixOrder Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Finite-Sum, `L²`, and `C(X, ℂ)` Helpers -/

section Helpers

private lemma summable_and_tsum_le_of_finset_sum_off {ι : Type*} (i₀ : ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ} (hfin : ∀ s : Finset ι, i₀ ∉ s → ∑ i ∈ s, g i ≤ B) :
    Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1) ∧ (∑' x : {i : ι // i ≠ i₀}, g x.1) ≤ B := by
  have hsub : ∀ t : Finset {i : ι // i ≠ i₀}, ∑ x ∈ t, g x.1 ≤ B := fun t ↦ by
    let s : Finset ι := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hi₀ : i₀ ∉ s := fun hm ↦ by obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm; exact x.2 hx
    simpa [s] using hfin s hi₀
  have hsum := summable_of_sum_le (fun x : {i : ι // i ≠ i₀} ↦ hg x.1) hsub
  exact ⟨hsum, hsum.tsum_le_of_sum_le hsub⟩
private lemma finset_sum_off_le_of_summable_tsum_le {ι : Type*} (i₀ : ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ} (hsum : Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1))
    (hle : (∑' x : {i : ι // i ≠ i₀}, g x.1) ≤ B) (s : Finset ι) (hi₀ : i₀ ∉ s) :
    ∑ i ∈ s, g i ≤ B := by
  let emb : {i : ι // i ∈ s} ↪ {i : ι // i ≠ i₀} :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ hi₀ (h ▸ x.2)⟩,
      fun _ _ h ↦ by injection h with h'; exact Subtype.ext h'⟩
  have heq : ∑ i ∈ s, g i = ∑ x ∈ s.attach.map emb, g x.1 := by
    rw [Finset.sum_map]; exact (Finset.sum_attach s g).symm
  exact heq ▸ (hsum.sum_le_tsum (s.attach.map emb) fun x _ ↦ hg x.1).trans hle
private lemma summable_and_tsum_le_full_of_off {ι : Type*} (i₀ : ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ} (hsum : Summable (fun x : {i : ι // i ≠ i₀} ↦ g x.1))
    (hle : (∑' x : {i : ι // i ≠ i₀}, g x.1) ≤ B) :
    Summable g ∧ (∑' i : ι, g i) ≤ g i₀ + B := by
  classical
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, g i ≤ g i₀ + B := fun s ↦ by
    have hoff := finset_sum_off_le_of_summable_tsum_le i₀ hg hsum hle (s.erase i₀)
      (Finset.notMem_erase i₀ s)
    by_cases hmem : i₀ ∈ s
    · rw [← Finset.add_sum_erase s g hmem]; linarith
    · rw [Finset.erase_eq_of_notMem hmem] at hoff; linarith [hg i₀]
  have hs := summable_of_sum_le hg hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
private lemma norm_sq_lp_eq_integral_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w : Lp ℂ 2 μ) : ‖w‖ ^ 2 = ∫ t, ‖(w : X → ℂ) t‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner w w)]
  exact integral_congr_ae (ae_of_all _ fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) ((w : X → ℂ) t))
private lemma realPart_continuousMap_apply {X : Type*} [TopologicalSpace X]
    (v : C(X, ℂ)) (t : X) : (realPart v) t = ((v t).re : ℂ) := by
  rw [realPart_apply]; change ((2 : ℝ)⁻¹ : ℝ) • (v t + star (v t)) = ((v t).re : ℂ)
  rw [← Complex.coe_smul]; apply Complex.ext <;> simp; ring
private lemma imaginaryPart_continuousMap_apply {X : Type*} [TopologicalSpace X]
    (v : C(X, ℂ)) (t : X) : (imaginaryPart v) t = ((v t).im : ℂ) := by
  rw [imaginaryPart_apply]
  change ((2 : ℝ)⁻¹ : ℝ) • ((-Complex.I) • (v t - star (v t))) = ((v t).im : ℂ)
  rw [← Complex.coe_smul]; apply Complex.ext <;> simp; ring
private lemma integral_norm_continuousMap_le_norm_toLp {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (v : C(X, ℂ)) : ∫ t, ‖v t‖ ∂μ ≤ ‖ContinuousMap.toLp 2 μ ℂ v‖ := by
  have hcont : AEStronglyMeasurable (v : X → ℂ) μ := v.continuous.aestronglyMeasurable
  have h_eq : ENNReal.ofReal (∫ t, ‖v t‖ ∂μ) = eLpNorm (v : X → ℂ) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_norm_eq_lintegral_eNorm (v.integrable μ)]
    exact hcont
  have hLp_le : eLpNorm (v : X → ℂ) 1 μ ≤ eLpNorm (v : X → ℂ) 2 μ := by
    simpa [measure_univ] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2) (by norm_num) hcont
  have hmemLp : MemLp (v : X → ℂ) 2 μ :=
    MemLp.of_bound hcont ‖v‖ (ae_of_all _ fun t ↦ v.norm_coe_le_norm t)
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), h_eq]
  exact (ENNReal.toReal_mono hmemLp.eLpNorm_lt_top.ne hLp_le).trans_eq
    (by rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v).symm, ← Lp.norm_def])
end Helpers

/-! ### 2. `H`-Supports on `X`, Type `p`, and Maximal `H`-Supports (Lines 2898–2920) -/

section HSupportOnDefs
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- An `H`-support on `(X, μ)` indexed by `(ι, i₀)` is a family `k : ι → Lp ℂ 2 μ` representing
real-valued Borel functions in `ball L∞(X, μ)_h` such that `k i₀ = l2Unit μ`, `k f ⊥ l2Unit μ`
for `f ≠ i₀`, and `∑_{f ≠ i₀} (v, k_f)² ≤ (v, k_{i₀})²` for all `v ∈ C(X)_+` (lines 2901–2910).
Under Mathlib's inner product convention, Dosi's `(v, k_f)` is `⟪k f, toLp v⟫_ℂ`. -/
def IsHSupportOn (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι) (k : ι → Lp ℂ 2 μ) : Prop :=
  (∀ f : ι, star (k f) = k f) ∧ (∀ f : ι, ∀ᵐ t ∂μ, ‖(k f : X → ℂ) t‖ ≤ 1) ∧
  k i₀ = l2Unit μ ∧ (∀ f : ι, f ≠ i₀ → ⟪l2Unit μ, k f⟫_ℂ = 0) ∧
  ∀ v ∈ continuousPosCone X,
    Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ∧
    (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
      (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2
theorem isHSupportOn_def (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι) (k : ι → Lp ℂ 2 μ) :
    IsHSupportOn μ i₀ k = ((∀ f : ι, star (k f) = k f) ∧
      (∀ f : ι, ∀ᵐ t ∂μ, ‖(k f : X → ℂ) t‖ ≤ 1) ∧ k i₀ = l2Unit μ ∧
      (∀ f : ι, f ≠ i₀ → ⟪l2Unit μ, k f⟫_ℂ = 0) ∧ ∀ v ∈ continuousPosCone X,
        Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ∧
        (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
          (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) := rfl

/-- An `H`-support `k` on `(X, μ)` is of type `p` (`p = 1, 2`) if `∑_f ‖k_f‖₂^p < ∞`
(lines 2910–2913). -/
def IsHSupportOnOfType (p : ℕ) (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι)
    (k : ι → Lp ℂ 2 μ) : Prop := IsHSupportOn μ i₀ k ∧ Summable fun f : ι ↦ ‖k f‖ ^ p
theorem isHSupportOnOfType_def (p : ℕ) (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι)
    (k : ι → Lp ℂ 2 μ) :
    IsHSupportOnOfType p μ i₀ k = (IsHSupportOn μ i₀ k ∧ Summable fun f : ι ↦ ‖k f‖ ^ p) := rfl

/-- A maximal `H`-support on `(X, μ)` is an `H`-support `k` satisfying `∑_{f ∈ s} |k_f|² ≤ 1`
`μ`-a.e. for every finite subset `s ⊆ ι \ {i₀}` (lines 2913–2915). -/
def IsMaximalHSupportOn (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι) (k : ι → Lp ℂ 2 μ) : Prop :=
  IsHSupportOn μ i₀ k ∧ ∀ s : Finset ι, i₀ ∉ s → ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 ≤ 1
theorem isMaximalHSupportOn_def (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι) (k : ι → Lp ℂ 2 μ) :
    IsMaximalHSupportOn μ i₀ k = (IsHSupportOn μ i₀ k ∧
      ∀ s : Finset ι, i₀ ∉ s → ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 ≤ 1) := rfl

section FiniteMeasureAPI
variable {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι} {k : ι → Lp ℂ 2 μ}

@[simp] theorem isHSupportOn_iff : IsHSupportOn μ i₀ k ↔
    (∀ f : ι, star (k f) = k f) ∧ (∀ f : ι, ∀ᵐ t ∂μ, ‖(k f : X → ℂ) t‖ ≤ 1) ∧
    k i₀ = l2Unit μ ∧ (∀ f : ι, f ≠ i₀ → ⟪l2Unit μ, k f⟫_ℂ = 0) ∧ ∀ v ∈ continuousPosCone X,
      Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ∧
      (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
        (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := Iff.rfl
/-- Finite-subsum characterization of `IsHSupportOn`. -/
theorem isHSupportOn_iff_finset_sum : IsHSupportOn μ i₀ k ↔
    (∀ f : ι, star (k f) = k f) ∧ (∀ f : ι, ∀ᵐ t ∂μ, ‖(k f : X → ℂ) t‖ ≤ 1) ∧
    k i₀ = l2Unit μ ∧ (∀ f : ι, f ≠ i₀ → ⟪l2Unit μ, k f⟫_ℂ = 0) ∧
    ∀ v ∈ continuousPosCone X, ∀ s : Finset ι, i₀ ∉ s →
      (∑ f ∈ s, (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
        (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun v hv ↦ finset_sum_off_le_of_summable_tsum_le i₀
    (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _)
    (h5 v hv).1 (h5 v hv).2⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun v hv ↦ summable_and_tsum_le_of_finset_sum_off i₀
    (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _)
    (h5 v hv)⟩⟩
namespace IsHSupportOn
theorem star_eq (hk : IsHSupportOn μ i₀ k) (f : ι) : star (k f) = k f := hk.1 f
theorem ae_norm_le_one (hk : IsHSupportOn μ i₀ k) (f : ι) : ∀ᵐ t ∂μ, ‖(k f : X → ℂ) t‖ ≤ 1 :=
  hk.2.1 f
theorem unit_eq (hk : IsHSupportOn μ i₀ k) : k i₀ = l2Unit μ := hk.2.2.1
theorem inner_unit_eq_zero (hk : IsHSupportOn μ i₀ k) {f : ι} (hf : f ≠ i₀) :
    ⟪l2Unit μ, k f⟫_ℂ = 0 := hk.2.2.2.1 f hf
theorem summable_sq (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)} (hv : v ∈ continuousPosCone X) :
    Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) :=
  (hk.2.2.2.2 v hv).1
theorem tsum_sq_le (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)} (hv : v ∈ continuousPosCone X) :
    (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
      (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := (hk.2.2.2.2 v hv).2
theorem finset_sum_sq_le (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)} (hv : v ∈ continuousPosCone X)
    (s : Finset ι) (hi₀ : i₀ ∉ s) :
    (∑ f ∈ s, (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
      (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 :=
  (isHSupportOn_iff_finset_sum.mp hk).2.2.2.2 v hv s hi₀
theorem inner_unit_index_eq_integral (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    ⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = ∫ t, v t ∂μ := by
  rw [hk.unit_eq, inner_l2Unit_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v)
theorem inner_unit_index_nonneg (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)}
    (hv : v ∈ continuousPosCone X) : 0 ≤ (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re := by
  rw [hk.inner_unit_index_eq_integral v, ← RCLike.re_eq_complex_re, ← integral_re (v.integrable μ)]
  exact integral_nonneg fun t ↦ (Complex.nonneg_iff.mp (mem_continuousPosCone_iff.mp hv t)).1
end IsHSupportOn

@[simp] theorem isHSupportOnOfType_iff {p : ℕ} :
    IsHSupportOnOfType p μ i₀ k ↔ IsHSupportOn μ i₀ k ∧ Summable fun f : ι ↦ ‖k f‖ ^ p := Iff.rfl
theorem isHSupportOnOfType_iff_off_unit {p : ℕ} : IsHSupportOnOfType p μ i₀ k ↔
    IsHSupportOn μ i₀ k ∧ Summable fun f : {f : ι // f ≠ i₀} ↦ ‖k f.1‖ ^ p :=
  and_congr_right fun _ ↦ ⟨fun h ↦ h.subtype _, fun h ↦
    (summable_and_tsum_le_full_of_off i₀ (fun _ ↦ pow_nonneg (norm_nonneg _) p) h le_rfl).1⟩
/-- Every `H`-support on `X` of type `1` is also of type `2` (`ℓ¹ ⊆ ℓ²`). -/
theorem IsHSupportOnOfType.two_of_one (hk : IsHSupportOnOfType 1 μ i₀ k) :
    IsHSupportOnOfType 2 μ i₀ k := by
  have h1 : Summable fun f : ι ↦ ‖k f‖ := by simpa using hk.2
  refine ⟨hk.1, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun f ↦ ?_)
    (h1.mul_left (∑' j : ι, ‖k j‖))⟩
  rw [sq]; exact mul_le_mul_of_nonneg_right (h1.le_tsum f fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

@[simp] theorem isMaximalHSupportOn_iff : IsMaximalHSupportOn μ i₀ k ↔ IsHSupportOn μ i₀ k ∧
    ∀ s : Finset ι, i₀ ∉ s → ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 ≤ 1 := Iff.rfl
theorem isMaximalHSupportOn_iff_re_sq : IsMaximalHSupportOn μ i₀ k ↔ IsHSupportOn μ i₀ k ∧
    ∀ s : Finset ι, i₀ ∉ s → ∀ᵐ t ∂μ, ∑ f ∈ s, ((k f : X → ℂ) t).re ^ 2 ≤ 1 := by
  rw [isMaximalHSupportOn_iff]; refine and_congr_right fun hk ↦ forall₂_congr fun s _ ↦ ?_
  have him : ∀ᵐ t ∂μ, ∀ f ∈ s, ((k f : X → ℂ) t).im = 0 :=
    (ae_ball_iff s.countable_toSet).mpr fun f _ ↦ (lp_star_eq_iff_ae_im_eq_zero (k f)).mp (hk.1 f)
  have heq : ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 = ∑ f ∈ s, ((k f : X → ℂ) t).re ^ 2 :=
    him.mono fun t ht ↦ Finset.sum_congr rfl fun f hf ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ht f hf]; ring
  exact ⟨fun h ↦ (heq.and h).mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2,
    fun h ↦ (heq.and h).mono fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2⟩
end FiniteMeasureAPI

section ProbMeasureAPI
variable {μ : Measure X} [IsProbabilityMeasure μ] {i₀ : ι} {k : ι → Lp ℂ 2 μ}

theorem IsHSupportOn.norm_le_one (hk : IsHSupportOn μ i₀ k) (f : ι) : ‖k f‖ ≤ 1 := by
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_lp_eq_integral_norm_sq, one_pow]
  exact (integral_mono_ae ((Lp.memLp (k f)).integrable_norm_pow (by norm_num)) (integrable_const 1)
    ((hk.ae_norm_le_one f).mono fun _ ht ↦ by
      simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr ht)).trans_eq (by simp)

/-- Every maximal `H`-support on `X` is automatically of type `2` with `∑'_{f ≠ i₀} ‖k_f‖₂² ≤ 1`
(lines 2915–2920). -/
theorem IsMaximalHSupportOn.tsum_norm_sq_off_le_one (hk : IsMaximalHSupportOn μ i₀ k) :
    Summable (fun f : {f : ι // f ≠ i₀} ↦ ‖k f.1‖ ^ 2) ∧
      (∑' f : {f : ι // f ≠ i₀}, ‖k f.1‖ ^ 2) ≤ 1 := by
  refine summable_and_tsum_le_of_finset_sum_off i₀ (g := fun f : ι ↦ ‖k f‖ ^ 2)
    (fun _ ↦ sq_nonneg _) fun s hi₀ ↦ ?_
  have hint : ∀ f ∈ s, Integrable (fun t ↦ ‖(k f : X → ℂ) t‖ ^ 2) μ := fun f _ ↦
    (Lp.memLp (k f)).integrable_norm_pow (by norm_num)
  rw [Finset.sum_congr rfl fun f _ ↦ norm_sq_lp_eq_integral_norm_sq (k f),
    ← integral_finsetSum s hint]
  exact (integral_mono_ae (integrable_finsetSum s hint) (integrable_const 1)
    (hk.2 s hi₀)).trans_eq (by simp)
theorem IsMaximalHSupportOn.isHSupportOnOfType_two (hk : IsMaximalHSupportOn μ i₀ k) :
    IsHSupportOnOfType 2 μ i₀ k :=
  isHSupportOnOfType_iff_off_unit.mpr ⟨hk.1, hk.tsum_norm_sq_off_le_one.1⟩
end ProbMeasureAPI
end HSupportOnDefs

/-! ### 3. Unital Positive Maps `C(X) → (H, e)` and Lemma `lemCRT0` (Lines 2922–2973) -/

section PositiveContinuousMaps
variable {X H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]

/-- Positive linear map predicate `T(C(X)_+) ⊆ hilbertCone e` (line 2925). -/
def IsPositiveContinuousMap (e : H) (T : C(X, ℂ) →ₗ[ℂ] H) : Prop :=
  ∀ v ∈ continuousPosCone X, T v ∈ hilbertCone e
theorem isPositiveContinuousMap_def (e : H) (T : C(X, ℂ) →ₗ[ℂ] H) :
    IsPositiveContinuousMap e T = (∀ v ∈ continuousPosCone X, T v ∈ hilbertCone e) := rfl
@[simp] theorem isPositiveContinuousMap_iff {e : H} {T : C(X, ℂ) →ₗ[ℂ] H} :
    IsPositiveContinuousMap e T ↔ ∀ v ∈ continuousPosCone X, T v ∈ hilbertCone e := Iff.rfl

/-- Unital positive linear map predicate `T(C(X)_+) ⊆ hilbertCone e` and `T 1 = e` (line 2925). -/
def IsUnitalPositiveContinuousMap (e : H) (T : C(X, ℂ) →ₗ[ℂ] H) : Prop :=
  IsPositiveContinuousMap e T ∧ T 1 = e
theorem isUnitalPositiveContinuousMap_def (e : H) (T : C(X, ℂ) →ₗ[ℂ] H) :
    IsUnitalPositiveContinuousMap e T = (IsPositiveContinuousMap e T ∧ T 1 = e) := rfl
@[simp] theorem isUnitalPositiveContinuousMap_iff {e : H} {T : C(X, ℂ) →ₗ[ℂ] H} :
    IsUnitalPositiveContinuousMap e T ↔ IsPositiveContinuousMap e T ∧ T 1 = e := Iff.rfl

/-- Every positive linear map `T : C(X, ℂ) →ₗ[ℂ] H` on compact `X` is `*`-preserving. -/
theorem IsPositiveContinuousMap.map_star [CompactSpace X] [StarModule ℂ H]
    {e : H} {T : C(X, ℂ) →ₗ[ℂ] H} (hT : IsPositiveContinuousMap e T) (v : C(X, ℂ)) :
    star (T v) = T (star v) := by
  have hherm : ∀ x : C(X, ℂ), star x = x → star (T x) = T x := fun x hx ↦ by
    obtain ⟨a, ha, d, hd, rfl⟩ := (isUnitalCone_continuousPosCone X).sub_span_hermitian hx
    rw [map_sub, star_sub, (hT a ha).1, (hT d hd).1]
  have hstar_v : star v = realPart v - Complex.I • imaginaryPart v := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart v]
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I,
      mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace v),
      mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace v),
      neg_smul, ← sub_eq_add_neg]
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart v]
  rw [hstar_v, map_add, map_sub, map_smul, star_add, star_smul, Complex.star_def, Complex.conj_I,
    hherm _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace v)),
    hherm _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace v)),
    neg_smul, ← sub_eq_add_neg]
end PositiveContinuousMaps

section LemmaCRT0
variable {X H ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem memℓp_inner_of_continuousPosCone {μ : Measure X} [IsFiniteMeasure μ]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)}
    (hv : v ∈ continuousPosCone X) :
    Memℓp (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ) 2 ∧
      (∑' f : ι, ‖⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ‖ ^ 2) ≤
        2 * (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := by
  have hnorm_sq : ∀ f : ι, ‖⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ‖ ^ 2 =
      (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := fun f ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, inner_real_of_hermitian
      (by rw [← toLp_map_star, (isUnitalCone_continuousPosCone X).star_eq hv]) (hk.star_eq f)]; ring
  obtain ⟨hs_full, hle_full⟩ := summable_and_tsum_le_full_of_off i₀
    (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _)
    (hk.summable_sq hv) (hk.tsum_sq_le hv)
  simp_rw [← hnorm_sq] at hs_full hle_full; rw [hnorm_sq i₀] at hle_full
  exact ⟨(memℓp_gen_iff (by norm_num)).mpr (by simpa using hs_full), by linarith⟩

/-- For any `H`-support `k` on `(X, μ)` and any `v ∈ C(X, ℂ)`, `f ↦ ⟪k f, toLp v⟫_ℂ ∈ ℓ²(ι, ℂ)`. -/
theorem IsHSupportOn.memℓp_inner {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    Memℓp (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ) 2 := by
  have hherm : ∀ x : C(X, ℂ), star x = x →
      Memℓp (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ x⟫_ℂ) 2 := fun x hx ↦ by
    obtain ⟨a, ha, d, hd, rfl⟩ := (isUnitalCone_continuousPosCone X).sub_span_hermitian hx
    have hsub : (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ (a - d)⟫_ℂ) =
        (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ a⟫_ℂ) -
          fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ d⟫_ℂ := by
      ext f; simp [map_sub, inner_sub_right]
    exact hsub ▸ (memℓp_inner_of_continuousPosCone hk ha).1.sub
      (memℓp_inner_of_continuousPosCone hk hd).1
  have hsplit : (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ) =
      (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ (realPart v)⟫_ℂ) +
        Complex.I • fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ (imaginaryPart v)⟫_ℂ := by
    ext f; conv_lhs => rw [← realPart_add_I_smul_imaginaryPart v]
    simp [map_add, map_smul, inner_add_right, inner_smul_right]
  exact hsplit ▸ (hherm _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace v))).add
    ((hherm _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace v))).const_smul
      Complex.I)

/-- Coordinate linear map `C(X, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ)` sending `v` to `f ↦ ⟪k f, toLp v⟫_ℂ`. -/
def continuousSupportCoeffLinear {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) : C(X, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) where
  toFun v := ⟨fun f ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ, hk.memℓp_inner v⟩
  map_add' x y := lp.ext (funext fun f ↦ by
    change ⟪k f, ContinuousMap.toLp 2 μ ℂ (x + y)⟫_ℂ =
      ⟪k f, ContinuousMap.toLp 2 μ ℂ x⟫_ℂ + ⟪k f, ContinuousMap.toLp 2 μ ℂ y⟫_ℂ
    rw [map_add, inner_add_right])
  map_smul' c x := lp.ext (funext fun f ↦ by
    change ⟪k f, ContinuousMap.toLp 2 μ ℂ (c • x)⟫_ℂ = c • ⟪k f, ContinuousMap.toLp 2 μ ℂ x⟫_ℂ
    rw [map_smul, inner_smul_right, smul_eq_mul])

@[simp] theorem continuousSupportCoeffLinear_apply {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) (f : ι) :
    (continuousSupportCoeffLinear hk v : ι → ℂ) f = ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ := rfl

private lemma norm_continuousSupportCoeffLinear_le_of_hermitian {μ : Measure X}
    [IsProbabilityMeasure μ] {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {v : C(X, ℂ)} (hv : star v = v) : ‖continuousSupportCoeffLinear hk v‖ ≤ ‖v‖ := by
  have hball : ∀ w : C(X, ℂ), star w = w → ‖w‖ ≤ 1 → ‖continuousSupportCoeffLinear hk w‖ ≤ 1 :=
    fun w hw hw_norm ↦ by
      have him : ∀ t : X, (w t).im = 0 := fun t ↦ Complex.conj_eq_iff_im.mp
        (by simpa [Complex.star_def] using congrArg (fun g : C(X, ℂ) ↦ g t) hw)
      have hbd : ∀ t : X, |(w t).re| ≤ 1 := fun t ↦
        ((Complex.abs_re_le_norm (w t)).trans (w.norm_coe_le_norm t)).trans hw_norm
      have h1p : (1 : C(X, ℂ)) + w ∈ continuousPosCone X := fun t ↦ by
        simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, Complex.nonneg_iff,
          Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, him t, add_zero, and_true]
        linarith [(abs_le.mp (hbd t)).1]
      have h1m : (1 : C(X, ℂ)) - w ∈ continuousPosCone X := fun t ↦ by
        simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Complex.nonneg_iff,
          Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, him t, sub_zero, and_true]
        linarith [(abs_le.mp (hbd t)).2]
      have hoff_add : ∀ f : {f : ι // f ≠ i₀},
          (⟪k f.1, ContinuousMap.toLp 2 μ ℂ (1 + w)⟫_ℂ).re ^ 2 =
            (⟪k f.1, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re ^ 2 := fun f ↦ by
        rw [map_add, toLp_one_eq_l2Unit, inner_add_right, ← inner_conj_symm (k f.1),
          hk.inner_unit_eq_zero f.2, map_zero, zero_add]
      have hoff_sub : ∀ f : {f : ι // f ≠ i₀},
          (⟪k f.1, ContinuousMap.toLp 2 μ ℂ (1 - w)⟫_ℂ).re ^ 2 =
            (⟪k f.1, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re ^ 2 := fun f ↦ by
        rw [map_sub, toLp_one_eq_l2Unit, inner_sub_right, ← inner_conj_symm (k f.1),
          hk.inner_unit_eq_zero f.2, map_zero, zero_sub, Complex.neg_re, neg_sq]
      have hi₀_add : (⟪k i₀, ContinuousMap.toLp 2 μ ℂ (1 + w)⟫_ℂ).re =
          1 + (⟪k i₀, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re := by
        rw [map_add, toLp_one_eq_l2Unit, inner_add_right, hk.unit_eq,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob]; simp
      have hi₀_sub : (⟪k i₀, ContinuousMap.toLp 2 μ ℂ (1 - w)⟫_ℂ).re =
          1 - (⟪k i₀, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re := by
        rw [map_sub, toLp_one_eq_l2Unit, inner_sub_right, hk.unit_eq,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob]; simp
      set x : ℝ := (⟪k i₀, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re
      have hx_abs : |x| ≤ 1 := by
        have h1 := hk.inner_unit_index_nonneg h1p; have h2 := hk.inner_unit_index_nonneg h1m
        rw [hi₀_add] at h1; rw [hi₀_sub] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hle_abs : (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re ^ 2) ≤
          (1 - |x|) ^ 2 := by
        rcases le_total 0 x with hx | hx
        · have h := hk.tsum_sq_le h1m; simp_rw [hoff_sub] at h; rw [hi₀_sub] at h
          rwa [abs_of_nonneg hx]
        · have h := hk.tsum_sq_le h1p; simp_rw [hoff_add] at h; rw [hi₀_add] at h
          rwa [abs_of_nonpos hx, sub_neg_eq_add]
      have hnorm_sq : ∀ f : ι, ‖⟪k f, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ‖ ^ 2 =
          (⟪k f, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re ^ 2 := fun f ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          inner_real_of_hermitian (by rw [← toLp_map_star, hw]) (hk.star_eq f)]; ring
      obtain ⟨_, hfull⟩ := summable_and_tsum_le_full_of_off i₀
        (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ w⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _)
        ((hk.summable_sq h1p).congr hoff_add) hle_abs
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (continuousSupportCoeffLinear hk w)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, continuousSupportCoeffLinear_apply] at hlp
      rw [hlp, one_pow]; simp_rw [hnorm_sq]
      exact hfull.trans (by rw [← sq_abs x]; nlinarith [abs_nonneg x])
  by_cases h0 : ‖v‖ = 0
  · simp [norm_eq_zero.mp h0]
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm h0)
    have hbd := hball ((‖v‖⁻¹ : ℝ) • v) (by rw [star_smul, star_trivial, hv])
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
    have hLw : ‖continuousSupportCoeffLinear hk ((‖v‖⁻¹ : ℝ) • v)‖ =
        ‖v‖⁻¹ * ‖continuousSupportCoeffLinear hk v‖ := by
      rw [show (‖v‖⁻¹ : ℝ) • v = ((‖v‖⁻¹ : ℝ) : ℂ) • v from (Complex.coe_smul _ _).symm,
        map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rwa [hLw, inv_mul_le_iff₀ hpos, mul_one] at hbd

theorem norm_continuousSupportCoeffLinear_le {μ : Measure X} [IsProbabilityMeasure μ]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    ‖continuousSupportCoeffLinear hk v‖ ≤ 2 * ‖v‖ := by
  set L := continuousSupportCoeffLinear hk
  have h1 := (norm_continuousSupportCoeffLinear_le_of_hermitian hk
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace v))).trans <|
    (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun t ↦ by
      rw [realPart_continuousMap_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (v t)).trans (v.norm_coe_le_norm t)
  have h2 := (norm_continuousSupportCoeffLinear_le_of_hermitian hk
    (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace v))).trans <|
    (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun t ↦ by
      rw [imaginaryPart_continuousMap_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (v t)).trans (v.norm_coe_le_norm t)
  calc ‖L v‖ = ‖L (realPart v) + Complex.I • L (imaginaryPart v)‖ := by
        conv_lhs => rw [← realPart_add_I_smul_imaginaryPart v, map_add, map_smul]
    _ ≤ ‖L (realPart v)‖ + ‖Complex.I • L (imaginaryPart v)‖ := norm_add_le _ _
    _ = ‖L (realPart v)‖ + ‖L (imaginaryPart v)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 2 * ‖v‖ := by linarith

/-- Bounded linear operator `T : C(X, ℂ) →L[ℂ] H`, `T v = ∑_f (v, k_f) b_f` induced by an
`H`-support `k` on `(X, μ)` and a Hilbert basis `b` of `H` (Lemma `\label{lemCRT0}`, 2923–2960). -/
def continuousSupportOp (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsProbabilityMeasure μ]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) : C(X, ℂ) →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp <|
    (continuousSupportCoeffLinear hk).mkContinuous 2 (norm_continuousSupportCoeffLinear_le hk)

section SupportOpAPI
variable (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsProbabilityMeasure μ]
  {i₀ : ι} {k : ι → Lp ℂ 2 μ}

theorem hasSum_continuousSupportOp (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    HasSum (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f)
      (continuousSupportOp b hk v) := b.hasSum_repr_symm (continuousSupportCoeffLinear hk v)
theorem continuousSupportOp_apply (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    continuousSupportOp b hk v = ∑' f : ι, ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f :=
  (hasSum_continuousSupportOp b hk v).tsum_eq.symm
@[simp] theorem inner_basis_continuousSupportOp (hk : IsHSupportOn μ i₀ k) (f : ι) (v : C(X, ℂ)) :
    ⟪b f, continuousSupportOp b hk v⟫_ℂ = ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ := by
  rw [← b.repr_apply_apply]
  change (b.repr (b.repr.symm (continuousSupportCoeffLinear hk v))) f = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl
theorem norm_continuousSupportOp_sq (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    ‖continuousSupportOp b hk v‖ ^ 2 = ∑' f : ι, ‖⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ‖ ^ 2 := by
  change ‖b.repr.symm (continuousSupportCoeffLinear hk v)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (continuousSupportCoeffLinear hk v)
theorem norm_continuousSupportOp_le_of_hermitian (hk : IsHSupportOn μ i₀ k)
    {v : C(X, ℂ)} (hv : star v = v) : ‖continuousSupportOp b hk v‖ ≤ ‖v‖ := by
  change ‖b.repr.symm (continuousSupportCoeffLinear hk v)‖ ≤ ‖v‖
  rw [LinearIsometryEquiv.norm_map]; exact norm_continuousSupportCoeffLinear_le_of_hermitian hk hv
theorem norm_continuousSupportOp_le (hk : IsHSupportOn μ i₀ k) :
    ‖continuousSupportOp b hk‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦
    (LinearIsometryEquiv.norm_map b.repr.symm _).trans_le
      (norm_continuousSupportCoeffLinear_le hk v)
theorem continuousSupportOp_one {e : H} (hi₀ : b i₀ = e) (hk : IsHSupportOn μ i₀ k) :
    continuousSupportOp b hk (1 : C(X, ℂ)) = e := by
  refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_continuousSupportOp,
    toLp_one_eq_l2Unit, ← hi₀]
  by_cases hf : f = i₀
  · subst hf; rw [hk.unit_eq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 f]
  · rw [← inner_conj_symm, hk.inner_unit_eq_zero hf, map_zero, b.orthonormal.2 hf]

section StarTarget
variable [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
theorem continuousSupportOp_star (hb_star : ∀ f : ι, star (b f) = b f)
    (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    continuousSupportOp b hk (star v) = star (continuousSupportOp b hk v) := by
  refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_hermitianBasis_star b hb_star,
    inner_basis_continuousSupportOp, inner_basis_continuousSupportOp, toLp_map_star,
    inner_star_right, hk.star_eq f]
theorem continuousSupportOp_mem_hilbertCone (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} (hi₀ : b i₀ = e) (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)}
    (hv : v ∈ continuousPosCone X) : continuousSupportOp b hk v ∈ hilbertCone e := by
  rw [mem_hilbertCone_iff]
  refine ⟨by rw [← continuousSupportOp_star b hb_star hk v,
    (isUnitalCone_continuousPosCone X).star_eq hv], ?_⟩
  rw [← hi₀, inner_basis_continuousSupportOp]
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (hk.inner_unit_index_nonneg hv))).mp ?_
  rw [norm_continuousSupportOp_sq, mul_pow, Real.sq_sqrt zero_le_two]
  exact (memℓp_inner_of_continuousPosCone hk hv).2
theorem isUnitalPositiveContinuousMap_continuousSupportOp (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} (hi₀ : b i₀ = e) (hk : IsHSupportOn μ i₀ k) :
    IsUnitalPositiveContinuousMap e (continuousSupportOp b hk).toLinearMap :=
  ⟨fun _ hv ↦ continuousSupportOp_mem_hilbertCone b hb_star hi₀ hk hv,
    continuousSupportOp_one b hi₀ hk⟩
end StarTarget
end SupportOpAPI

section TypeExtension
theorem memℓp_inner_of_type_two {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOnOfType 2 μ i₀ k) (η : Lp ℂ 2 μ) :
    Memℓp (fun f : ι ↦ ⟪k f, η⟫_ℂ) 2 ∧
      (∑' f : ι, ‖⟪k f, η⟫_ℂ‖ ^ 2) ≤ (∑' f : ι, ‖k f‖ ^ 2) * ‖η‖ ^ 2 := by
  have hpt : ∀ f : ι, ‖⟪k f, η⟫_ℂ‖ ^ 2 ≤ ‖k f‖ ^ 2 * ‖η‖ ^ 2 := fun f ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (k f) η) 2
  have hsum : Summable fun f : ι ↦ ‖⟪k f, η⟫_ℂ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hk.2.mul_right (‖η‖ ^ 2))
  exact ⟨(memℓp_gen_iff (by norm_num)).mpr (by simpa using hsum),
    (hsum.tsum_le_tsum hpt (hk.2.mul_right (‖η‖ ^ 2))).trans_eq tsum_mul_right⟩

/-- Direct `L²`-extension `T_k : L²(X, μ) →L[ℂ] H`, `T_k η = ∑_f ⟪k_f, η⟫_ℂ • b_f` for a type-`2`
`H`-support `k` on `(X, μ)` (lines 2961–2969). -/
def typeTwoSupportExt (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsFiniteMeasure μ]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOnOfType 2 μ i₀ k) : Lp ℂ 2 μ →L[ℂ] H :=
  let L : Lp ℂ 2 μ →ₗ[ℂ] ℓ²(ι, ℂ) :=
    { toFun η := ⟨fun f ↦ ⟪k f, η⟫_ℂ, (memℓp_inner_of_type_two hk η).1⟩
      map_add' x y := lp.ext (funext fun f ↦ inner_add_right (k f) x y)
      map_smul' c x := lp.ext (funext fun f ↦ inner_smul_right (k f) x c) }
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp <|
    L.mkContinuous (Real.sqrt (∑' f : ι, ‖k f‖ ^ 2)) fun η ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (L η)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      rw [hlp, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact (memℓp_inner_of_type_two hk η).2

variable (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι} {k : ι → Lp ℂ 2 μ}

theorem hasSum_typeTwoSupportExt (hk : IsHSupportOnOfType 2 μ i₀ k) (η : Lp ℂ 2 μ) :
    HasSum (fun f : ι ↦ ⟪k f, η⟫_ℂ • b f) (typeTwoSupportExt b hk η) :=
  b.hasSum_repr_symm ⟨fun f ↦ ⟪k f, η⟫_ℂ, (memℓp_inner_of_type_two hk η).1⟩
@[simp] theorem inner_basis_typeTwoSupportExt (hk : IsHSupportOnOfType 2 μ i₀ k) (f : ι)
    (η : Lp ℂ 2 μ) : ⟪b f, typeTwoSupportExt b hk η⟫_ℂ = ⟪k f, η⟫_ℂ := by
  rw [← b.repr_apply_apply]
  change (b.repr (b.repr.symm ⟨fun j ↦ ⟪k j, η⟫_ℂ, (memℓp_inner_of_type_two hk η).1⟩)) f = _
  rw [LinearIsometryEquiv.apply_symm_apply]
theorem typeTwoSupportExt_comp_toLp [IsProbabilityMeasure μ] (hk : IsHSupportOnOfType 2 μ i₀ k) :
    (typeTwoSupportExt b hk).comp (ContinuousMap.toLp 2 μ ℂ) = continuousSupportOp b hk.1 := by
  ext v; refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.comp_apply,
    inner_basis_typeTwoSupportExt, inner_basis_continuousSupportOp]
variable [CompleteSpace H]
@[simp] theorem adjoint_typeTwoSupportExt_basis (hk : IsHSupportOnOfType 2 μ i₀ k) (f : ι) :
    ContinuousLinearMap.adjoint (typeTwoSupportExt b hk) (b f) = k f :=
  ext_inner_right ℂ fun _ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_basis_typeTwoSupportExt]

theorem typeTwoSupportExt_isHilbertSchmidt (hk : IsHSupportOnOfType 2 μ i₀ k) :
    (typeTwoSupportExt b hk).IsHilbertSchmidt ∧
      (typeTwoSupportExt b hk).hilbertSchmidtNorm ^ 2 = ∑' f : ι, ‖k f‖ ^ 2 := by
  have hHS : (typeTwoSupportExt b hk).IsHilbertSchmidt := by
    rw [← ContinuousLinearMap.isHilbertSchmidt_adjoint_iff,
      ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    simpa only [adjoint_typeTwoSupportExt_basis] using hk.2
  refine ⟨hHS, ?_⟩
  rw [← (typeTwoSupportExt b hk).hilbertSchmidtNorm_adjoint,
    ← (((typeTwoSupportExt b hk).isHilbertSchmidt_adjoint_iff).mpr hHS).tsum_norm_sq_apply b]
  simp only [adjoint_typeTwoSupportExt_basis]

theorem typeTwoSupportExt_nuclear_of_type_one (hk : IsHSupportOnOfType 1 μ i₀ k) :
    typeTwoSupportExt b hk.two_of_one ∈ TauCeti.nuclearOperators ℂ (Lp ℂ 2 μ) H ∧
    typeTwoSupportExt b hk.two_of_one ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (Lp ℂ 2 μ) H).finiteSubmodule ∧
    (typeTwoSupportExt b hk.two_of_one).nuclearENorm ≤ ENNReal.ofReal (∑' f : ι, ‖k f‖) := by
  have hsum1 : Summable fun f : ι ↦ ‖k f‖ := by simpa using hk.2
  let φ : ι → StrongDual ℂ (Lp ℂ 2 μ) := fun f ↦ innerSL ℂ (k f)
  have hgauge : (typeTwoSupportExt b hk.two_of_one).nuclearENorm ≤
      ENNReal.ofReal (∑' f : ι, ‖k f‖) :=
    calc (typeTwoSupportExt b hk.two_of_one).nuclearENorm
        = TauCeti.nuclearGauge ℂ (Lp ℂ 2 μ) H (typeTwoSupportExt b hk.two_of_one) :=
          (TauCeti.nuclearGauge_eq_nuclearENorm _).symm
      _ ≤ ∑' f : ι, ‖φ f‖ₑ * ‖b f‖ₑ :=
          TauCeti.nuclearGauge_le_tsum_of_hasSum fun η ↦
            hasSum_typeTwoSupportExt b hk.two_of_one η
      _ = ∑' f : ι, ENNReal.ofReal ‖k f‖ := by
          congr 1; ext f
          rw [← ofReal_norm, ← ofReal_norm, b.orthonormal.1 f, ENNReal.ofReal_one, mul_one,
            innerSL_apply_norm]
      _ = ENNReal.ofReal (∑' f : ι, ‖k f‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum1).symm
  have hmem := TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr
    (hgauge.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hmem, TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp hmem, hgauge⟩

/-- **Lemma `\label{lemCRT0}`** (lines 2922–2973): every `H`-support `k` on `(X, μ)` defines a
unital positive bounded linear map `T = continuousSupportOp b hk : C(X, ℂ) →L[ℂ] H` with
`‖T|_{ball C(X)_h}‖ ≤ 1` and `‖T‖ ≤ 2`; if `k` is of type `2` (resp. type `1`) and `μ` is regular,
`T` extends uniquely to a Hilbert–Schmidt (resp. nuclear/trace-class) operator
`T_k : L²(X, μ) →L[ℂ] H`. -/
theorem lemCRT0 [T2Space X] [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (hb_star : ∀ f : ι, star (b f) = b f) [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} (hi₀ : b i₀ = e) (hk : IsHSupportOn μ i₀ k) :
    IsUnitalPositiveContinuousMap e (continuousSupportOp b hk).toLinearMap ∧
    (∀ v : C(X, ℂ), star v = v → ‖v‖ ≤ 1 → ‖continuousSupportOp b hk v‖ ≤ 1) ∧
    ‖continuousSupportOp b hk‖ ≤ 2 ∧
    (IsHSupportOnOfType 2 μ i₀ k →
      ∃! T_k : Lp ℂ 2 μ →L[ℂ] H,
        T_k.comp (ContinuousMap.toLp 2 μ ℂ) = continuousSupportOp b hk ∧
        T_k.IsHilbertSchmidt ∧ T_k.hilbertSchmidtNorm ^ 2 = ∑' f : ι, ‖k f‖ ^ 2) ∧
    (IsHSupportOnOfType 1 μ i₀ k →
      ∃! T_k : Lp ℂ 2 μ →L[ℂ] H,
        T_k.comp (ContinuousMap.toLp 2 μ ℂ) = continuousSupportOp b hk ∧
        T_k ∈ TauCeti.nuclearOperators ℂ (Lp ℂ 2 μ) H ∧
        T_k.nuclearENorm ≤ ENNReal.ofReal (∑' f : ι, ‖k f‖)) := by
  have hd : DenseRange (ContinuousMap.toLp 2 μ ℂ : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.ofNat_ne_top
  have huniq : ∀ S₁ S₂ : Lp ℂ 2 μ →L[ℂ] H,
      S₁.comp (ContinuousMap.toLp 2 μ ℂ) = continuousSupportOp b hk →
      S₂.comp (ContinuousMap.toLp 2 μ ℂ) = continuousSupportOp b hk → S₁ = S₂ := fun S₁ S₂ h1 h2 ↦
    ContinuousLinearMap.ext fun η ↦
      hd.induction_on η (isClosed_eq S₁.continuous S₂.continuous) fun v ↦
        congrArg (fun f : C(X, ℂ) →L[ℂ] H ↦ f v) (h1.trans h2.symm)
  refine ⟨isUnitalPositiveContinuousMap_continuousSupportOp b hb_star hi₀ hk,
    fun _ hv hv1 ↦ (norm_continuousSupportOp_le_of_hermitian b hk hv).trans hv1,
    norm_continuousSupportOp_le b hk, fun hk2 ↦ ?_, fun hk1 ↦ ?_⟩
  · obtain ⟨hHS, hnorm⟩ := typeTwoSupportExt_isHilbertSchmidt b hk2
    exact ⟨typeTwoSupportExt b hk2, ⟨typeTwoSupportExt_comp_toLp b hk2, hHS, hnorm⟩,
      fun S ⟨hS, _, _⟩ ↦ huniq S _ hS (typeTwoSupportExt_comp_toLp b hk2)⟩
  · obtain ⟨hnuc, _, hgauge⟩ := typeTwoSupportExt_nuclear_of_type_one b hk1
    exact ⟨typeTwoSupportExt b hk1.two_of_one,
      ⟨typeTwoSupportExt_comp_toLp b hk1.two_of_one, hnuc, hgauge⟩,
      fun S ⟨hS, _, _⟩ ↦ huniq S _ hS (typeTwoSupportExt_comp_toLp b hk1.two_of_one)⟩

end TypeExtension

end LemmaCRT0

/-! ### 4. Proposition `lemCRT1`: Representation by an `H`-Support on `X` (Lines 2979–3055) -/

section PropLemCRT1

variable {X H ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Integral limit formula `T v = lim_λ ∫ v(t) (∑_{f ∈ λ} k_f(t) b_f + e) dμ`
(lines 2986–2989, 3033–3041). -/
theorem tendsto_integral_finset_continuousSupportOp [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    {μ : Measure X} [IsProbabilityMeasure μ] {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) (v : C(X, ℂ)) :
    Tendsto
      (fun s : Finset {f : ι // f ≠ i₀} ↦
        ∫ t, v t • (∑ f ∈ s, (k f.1 : X → ℂ) t • b f.1 + e) ∂μ)
      atTop (𝓝 (continuousSupportOp b hk v)) := by
  classical
  have hboch : ∀ s : Finset {f : ι // f ≠ i₀},
      ∫ t, v t • (∑ f ∈ s, (k f.1 : X → ℂ) t • b f.1 + e) ∂μ =
        (∑ f ∈ s, ⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f.1) +
          ⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • e := fun s ↦ by
    have hint : ∀ f : {f : ι // f ≠ i₀}, Integrable (fun t ↦ (v t * (k f.1 : X → ℂ) t) • b f.1) μ :=
      fun f ↦ (((Lp.memLp (k f.1)).integrable one_le_two).bdd_mul v.continuous.aestronglyMeasurable
        (ae_of_all _ fun t ↦ v.norm_coe_le_norm t)).smul_const (b f.1)
    rw [show (fun t ↦ v t • (∑ f ∈ s, (k f.1 : X → ℂ) t • b f.1 + e)) =
        fun t ↦ (∑ f ∈ s, (v t * (k f.1 : X → ℂ) t) • b f.1) + v t • e by
        ext t; simp [smul_add, Finset.smul_sum, smul_smul],
      integral_add (integrable_finsetSum s fun f _ ↦ hint f) ((v.integrable μ).smul_const e),
      integral_finsetSum s fun f _ ↦ hint f, integral_smul_const, hk.inner_unit_index_eq_integral v]
    congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_smul_const]; congr 1; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(lp_star_eq_iff_ae_im_eq_zero (k f.1)).mp (hk.star_eq f.1),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t him hv_ae
    rw [hv_ae, RCLike.inner_apply', Complex.conj_eq_iff_im.mpr him, mul_comm]
  let φ : Finset {f : ι // f ≠ i₀} → Finset ι :=
    fun s ↦ insert i₀ (s.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_atTop.mpr fun t ↦
    ⟨(t.erase i₀).attach.map ⟨fun x ↦ ⟨x.1, Finset.ne_of_mem_erase x.2⟩,
      fun _ _ h ↦ by injection h with h'; exact Subtype.ext h'⟩,
     fun s hs x hx ↦ by
      by_cases hxi : x = i₀
      · subst hxi; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxi⟩,
          hs (Finset.mem_map.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩, Finset.mem_attach _ _, rfl⟩),
          rfl⟩)⟩
  refine ((hasSum_continuousSupportOp b hk v).comp hφ).congr fun s ↦ ?_
  have hni : i₀ ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := fun h ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h; exact x.2 hx
  rw [hboch s]; dsimp only [Function.comp_apply, φ]
  rw [Finset.sum_insert hni, Finset.sum_map, add_comm]; simp [hi₀]

variable [T2Space X]

private lemma measure_eq_of_forall_integral_eq {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁]
    [μ₁.Regular] [IsFiniteMeasure μ₂] [μ₂.Regular]
    (h : ∀ v : C(X, ℂ), ∫ t, v t ∂μ₁ = ∫ t, v t ∂μ₂) : μ₁ = μ₂ := by
  have hrad : measureToRadon μ₁ = measureToRadon μ₂ := sub_eq_zero.mp <|
    isDualPair_radonPairing.2 _ fun v ↦ by
      rw [map_sub, radonPairing_measureToRadon, radonPairing_measureToRadon, h v, sub_self]
  ext A hA
  have hAeq := congrArg (fun ρ : RadonCharge X ↦ (ρ : ComplexMeasure X) A) hrad
  simp only [coe_measureToRadon, MeasureTheory.withDensityᵥ_apply (integrable_const (1 : ℂ)) hA,
    setIntegral_const, RCLike.real_smul_eq_coe_mul, mul_one] at hAeq
  have hreal : μ₁.real A = μ₂.real A := Complex.ofReal_injective hAeq
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ A), ← ENNReal.ofReal_toReal (measure_ne_top μ₂ A),
    ← measureReal_def, ← measureReal_def, hreal]

private lemma measure_representing_state {φ : C(X, ℂ) →ₗ[ℂ] ℂ}
    (hφ : φ ∈ coneStateSpace (1 : C(X, ℂ)) (continuousPosCone X)) :
    ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ.Regular),
      ∀ v : C(X, ℂ), φ v = ∫ t, v t ∂μ := by
  let σ : RadonCharge X := toDualRadonEquiv.symm
    (φ.mkContinuous 1 fun v ↦ by rw [one_mul]; exact coneStateSpace_continuousPosCone_norm_le hφ v)
  have hσ_pair : ∀ v : C(X, ℂ), radonPairing X v σ = φ v := fun v ↦ by
    rw [radonPairing_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  have hσ_mem : σ ∈ pairedStateSpace (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X) :=
    ⟨by rw [hσ_pair, hφ.1], fun v hv ↦ by rw [hσ_pair]; exact hφ.2 v hv⟩
  rw [pairedStateSpace_continuousPosCone_eq] at hσ_mem
  obtain ⟨μ, hprob, hreg, hμ⟩ := hσ_mem
  exact ⟨μ, hprob, hreg, fun v ↦ by rw [← hσ_pair v, hμ, radonPairing_measureToRadon]⟩

private lemma ae_rnDeriv_le_two {μ μ_f : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ_f] [μ.Regular] [μ_f.Regular]
    (hle : ∀ g : C(X, ℝ), 0 ≤ g → ∫ t, g t ∂μ_f ≤ 2 * ∫ t, g t ∂μ) :
    μ_f ≪ μ ∧ ∀ᵐ t ∂μ, (μ_f.rnDeriv μ t).toReal ≤ 2 := by
  have hdiff_nonneg : 0 ≤ (((2 : ℝ) • measureToHermitian μ - measureToHermitian μ_f :
      HermitianCharge X) : SignedMeasure X) := by
    rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro g hg; rw [map_sub, map_smul]
    change 0 ≤ (2 : ℝ) • VectorMeasure.regularSubmodule.toDual X ℝ (measureToHermitian μ) g -
        VectorMeasure.regularSubmodule.toDual X ℝ (measureToHermitian μ_f) g
    rw [VectorMeasure.regularSubmodule.toDual_apply, VectorMeasure.regularSubmodule.toDual_apply,
      coe_measureToHermitian, coe_measureToHermitian, VectorMeasure.integral_mul_toSignedMeasure,
      VectorMeasure.integral_mul_toSignedMeasure, smul_eq_mul, sub_nonneg]
    exact hle g hg
  have hreal_le : ∀ A : Set X, MeasurableSet A → μ_f.real A ≤ 2 * μ.real A := fun A hA ↦ by
    simpa only [zero_apply, Submodule.coe_sub, Submodule.coe_smul, sub_apply, smul_apply,
      coe_measureToHermitian, Measure.toSignedMeasure_apply_measurable hA, smul_eq_mul,
      sub_nonneg] using hdiff_nonneg A hA
  have hac : μ_f ≪ μ := Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
    have h := hreal_le A hA
    rw [measureReal_def, measureReal_def, hμA, ENNReal.toReal_zero, mul_zero] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm h ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top μ_f A)
  refine ⟨hac, ?_⟩
  let m : X → ℝ := fun t ↦ (μ_f.rnDeriv μ t).toReal
  have hm_int : Integrable m μ := by
    simpa [integrableOn_univ, m] using
      Measure.integrableOn_toReal_rnDeriv (ν := μ) (μ := μ_f) (measure_ne_top μ_f Set.univ)
  let A : Set X := {t | 2 < m t}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ_f μ).ennreal_toReal
  have hsetInt : ∫ t in A, m t ∂μ = μ_f.real A := by
    have heq := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := μ)
      (Measure.measurable_rnDeriv μ_f μ)
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top μ_f μ)) (fun _ ↦ (1 : ℝ)) hA
    rw [Measure.withDensity_rnDeriv_eq μ_f μ hac] at heq; simpa [m] using heq.symm
  have hle0 : ∫ t in A, (m t - 2) ∂μ ≤ 0 := by
    rw [integral_sub hm_int.integrableOn (integrable_const 2).integrableOn, hsetInt,
      setIntegral_const, smul_eq_mul, mul_comm]; linarith [hreal_le A hA]
  have hae_A : ∀ᵐ t ∂(μ.restrict A), m t - 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hA).mpr (ae_of_all _ fun _ ht ↦ sub_nonneg.mpr ht.le))
      (hm_int.integrableOn.sub (integrable_const 2).integrableOn)).mp
      (le_antisymm hle0 (setIntegral_nonneg hA fun _ ht ↦ sub_nonneg.mpr ht.le))
  have hμA0 : μ A = 0 := by
    by_contra hne
    have hpos_r : (μ.restrict A) A ≠ 0 := by rwa [Measure.restrict_apply_self]
    have hae_false : ∀ᵐ t ∂(μ.restrict A), False := by
      filter_upwards [hae_A, (ae_restrict_iff' hA).mpr (ae_of_all _ fun _ ht ↦ ht)] with t h1 h2
      have hgt : 2 < m t := h2; linarith
    exact hpos_r (by simpa using ae_iff.mp hae_false)
  filter_upwards [compl_mem_ae_iff.mpr hμA0] with t ht; exact not_lt.mp ht

/-- **Proposition `\label{lemCRT1}`** (lines 2979–3055): every unital positive linear mapping
`T : C(X, ℂ) →ₗ[ℂ] H` is represented by a unique regular Borel probability measure `μ` on `X` and
a unique `H`-support `k : ι → Lp ℂ 2 μ` on `(X, μ)` via `T v = ∑_f ⟪k_f, toLp v⟫_ℂ • b_f`,
together with the Bochner-integral limit formula
`T v = lim_λ ∫ v(t) (∑_{f ∈ λ} k_f(t) b_f + e) dμ`. -/
theorem lemCRT1 [CompleteSpace H] [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {T : C(X, ℂ) →ₗ[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T) :
    ∃! μ : Measure X, ∃ (_ : IsProbabilityMeasure μ) (_ : μ.Regular),
      ∃! k : ι → Lp ℂ 2 μ, ∃ hk : IsHSupportOn μ i₀ k,
        (∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) ∧
        (∀ v : C(X, ℂ), HasSum (fun f : ι ↦ ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f) (T v)) ∧
        (∀ v : C(X, ℂ), Tendsto
          (fun s : Finset {f : ι // f ≠ i₀} ↦
            ∫ t, v t • (∑ f ∈ s, (k f.1 : X → ℂ) t • b f.1 + e) ∂μ)
          atTop (𝓝 (T v))) := by
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  obtain ⟨μ, hprob, hreg, hμ_eq⟩ := measure_representing_state
    (φ := (innerSL ℂ e).toLinearMap.comp T)
    ⟨by change ⟪e, T 1⟫_ℂ = 1; rw [hT.2, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp,
     fun v hv ↦ by
      have hTv := hT.1 v hv; change 0 ≤ ⟪e, T v⟫_ℂ; rw [Complex.nonneg_iff]
      exact ⟨nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hTv.2)
        (Real.sqrt_pos.mpr zero_lt_two), (inner_real_of_hermitian hTv.1 he_star).symm⟩⟩
  have hμ_apply : ∀ v : C(X, ℂ), ⟪e, T v⟫_ℂ = ∫ t, v t ∂μ := fun v ↦ hμ_eq v
  have hk_exists : ∀ f : ι, ∃ kf : Lp ℂ 2 μ,
      star kf = kf ∧ (∀ᵐ t ∂μ, ‖(kf : X → ℂ) t‖ ≤ 1) ∧ (f = i₀ → kf = l2Unit μ) ∧
      (∀ v : C(X, ℂ), ⟪kf, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = ⟪b f, T v⟫_ℂ) := fun f ↦ by
    by_cases hf : f = i₀
    · subst hf
      refine ⟨l2Unit μ, star_l2Unit μ, (coeFn_l2Unit μ).mono fun _ ht ↦ by simp [ht],
        fun _ ↦ rfl, fun v ↦ ?_⟩
      rw [inner_l2Unit_eq_integral,
        integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v), hi₀, hμ_apply v]
    · have hbf_ball : b f ∈ closedUnitBallHermPerp e :=
        ⟨hb_star f, by rw [← hi₀, b.orthonormal.2 (Ne.symm hf)], (b.orthonormal.1 f).le⟩
      have hstate_p : toConj (b f + e) ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
        rw [hilbertCone_pairedStateSpace_eq he_star he_norm]; exact ⟨b f, hbf_ball, rfl⟩
      have hstate_m : toConj (-b f + e) ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
        rw [hilbertCone_pairedStateSpace_eq he_star he_norm]
        exact ⟨-b f, ⟨by rw [star_neg, hb_star f], by rw [inner_neg_right, hbf_ball.2.1, neg_zero],
          by rw [norm_neg]; exact hbf_ball.2.2⟩, rfl⟩
      obtain ⟨μ_f, hprob_f, hreg_f, hμf_eq⟩ := measure_representing_state
        (φ := (innerSL ℂ (b f + e)).toLinearMap.comp T)
        ⟨by change ⟪b f + e, T 1⟫_ℂ = 1; rw [hT.2]; exact hstate_p.1,
         fun v hv ↦ by change 0 ≤ ⟪b f + e, T v⟫_ℂ; exact hstate_p.2 (T v) (hT.1 v hv)⟩
      obtain ⟨hac, hle2⟩ := ae_rnDeriv_le_two (μ := μ) (μ_f := μ_f) fun g hg ↦ by
        have hg_pos : g.realToRCLike ℂ ∈ continuousPosCone X := fun t ↦
          Complex.nonneg_iff.mpr ⟨hg t, rfl⟩
        have hsub0 : 0 ≤ (⟪-b f + e, T (g.realToRCLike ℂ)⟫_ℂ).re :=
          (Complex.nonneg_iff.mp (hstate_m.2 _ (hT.1 _ hg_pos))).1
        have hsum_eq : (⟪b f + e, T (g.realToRCLike ℂ)⟫_ℂ).re +
            (⟪-b f + e, T (g.realToRCLike ℂ)⟫_ℂ).re = 2 * (⟪e, T (g.realToRCLike ℂ)⟫_ℂ).re := by
          simp only [inner_add_left, inner_neg_left, Complex.add_re, Complex.neg_re]; ring
        have h1 : (⟪b f + e, T (g.realToRCLike ℂ)⟫_ℂ).re = ∫ t, g t ∂μ_f := by
          rw [show ⟪b f + e, T (g.realToRCLike ℂ)⟫_ℂ = ∫ t, ((g t : ℝ) : ℂ) ∂μ_f from hμf_eq _,
            integral_complex_ofReal, Complex.ofReal_re]
        have h2 : (⟪e, T (g.realToRCLike ℂ)⟫_ℂ).re = ∫ t, g t ∂μ := by
          rw [show ⟪e, T (g.realToRCLike ℂ)⟫_ℂ = ∫ t, ((g t : ℝ) : ℂ) ∂μ from hμ_apply _,
            integral_complex_ofReal, Complex.ofReal_re]
        linarith
      let mf : X → ℝ := fun t ↦ (μ_f.rnDeriv μ t).toReal
      let gf : X → ℂ := fun t ↦ ((mf t - 1 : ℝ) : ℂ)
      have hmf_meas : Measurable mf := (Measure.measurable_rnDeriv μ_f μ).ennreal_toReal
      have hgf_bd : ∀ᵐ t ∂μ, ‖gf t‖ ≤ 1 := hle2.mono fun t ht ↦ by
        dsimp only [gf, mf]; rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ENNReal.toReal_nonneg (a := μ_f.rnDeriv μ t)], by linarith⟩
      have hgf_mem : MemLp gf 2 μ := MemLp.of_bound
        (Complex.continuous_ofReal.measurable.comp
          (hmf_meas.sub measurable_const)).aestronglyMeasurable 1 hgf_bd
      refine ⟨hgf_mem.toLp gf,
        (lp_star_eq_iff_ae_im_eq_zero _).mpr (hgf_mem.coeFn_toLp.mono fun _ ht ↦ by
          rw [ht]; exact Complex.ofReal_im _),
        by filter_upwards [hgf_mem.coeFn_toLp, hgf_bd] with _ h1 h2; rwa [h1],
        fun h ↦ absurd h hf, fun v ↦ ?_⟩
      have hint_v : ∫ t, v t ∂μ_f = ∫ t, mf t • v t ∂μ := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ_f μ hac]
        exact integral_withDensity_eq_integral_toReal_smul
          (Measure.measurable_rnDeriv μ_f μ) (Measure.rnDeriv_lt_top μ_f μ) v
      have hinner_eq : ⟪hgf_mem.toLp gf, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ =
          ∫ t, (mf t • v t - v t) ∂μ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hgf_mem.coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t h1 h2
        rw [h1, h2, RCLike.inner_apply', starRingEnd_apply]; simp [gf, Complex.real_smul, sub_mul]
      have hint_mf : Integrable (fun t ↦ mf t • v t) μ :=
        ((v.integrable μ).bdd_mul (f := fun t ↦ (mf t : ℂ)) (c := 2)
          (Complex.continuous_ofReal.measurable.comp hmf_meas).aestronglyMeasurable
          (hle2.mono fun t ht ↦ by
            simpa [mf, Real.norm_of_nonneg ENNReal.toReal_nonneg] using ht)).congr
          (ae_of_all _ fun _ ↦ Complex.real_smul.symm)
      rw [hinner_eq, integral_sub hint_mf (v.integrable μ), ← hint_v,
        show ∫ t, v t ∂μ_f = ⟪b f + e, T v⟫_ℂ from (hμf_eq v).symm,
        ← hμ_apply v, inner_add_left, add_sub_cancel_right]
  choose k hk_star hk_bd hk_unit hk_inner using hk_exists
  have hk_supp : IsHSupportOn μ i₀ k := by
    rw [isHSupportOn_iff_finset_sum]
    refine ⟨hk_star, hk_bd, hk_unit i₀ rfl, fun f hf ↦ ?_, fun v hv s hi₀_s ↦ ?_⟩
    · rw [← inner_conj_symm, ← toLp_one_eq_l2Unit, hk_inner f 1, hT.2, ← hi₀,
        b.orthonormal.2 hf, map_zero]
    · classical
      have hTv := hT.1 v hv
      have hTv_sq : ‖T v‖ ^ 2 ≤ 2 * (⟪e, T v⟫_ℂ).re ^ 2 :=
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
          (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hTv.2)
            (Real.sqrt_pos.mpr zero_lt_two)))).mpr hTv.2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt zero_le_two])
      have hterm_eq : ∀ f : ι, (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 =
          ‖⟪b f, T v⟫_ℂ‖ ^ 2 := fun f ↦ by
        rw [hk_inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          inner_real_of_hermitian hTv.1 (hb_star f)]; ring
      have hbessel : ∑ f ∈ insert i₀ s, ‖⟪b f, T v⟫_ℂ‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
        have hrepr := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr (T v))
        have hs_repr : Summable fun f : ι ↦ ‖⟪b f, T v⟫_ℂ‖ ^ 2 := by
          simpa [b.repr_apply_apply] using
            (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr (T v)).2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
          b.repr_apply_apply] at hrepr
        exact hrepr ▸ hs_repr.sum_le_tsum (insert i₀ s) fun _ _ ↦ sq_nonneg _
      rw [Finset.sum_insert hi₀_s] at hbessel; simp_rw [hterm_eq]
      have hi₀_norm : ‖⟪b i₀, T v⟫_ℂ‖ ^ 2 = (⟪e, T v⟫_ℂ).re ^ 2 := by
        rw [← hterm_eq i₀, hk_inner, hi₀]
      linarith
  have hT_eq : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk_supp v := fun v ↦
    b.repr.injective <| lp.ext <| funext fun f ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_continuousSupportOp, hk_inner]
  refine ⟨μ, ⟨hprob, hreg, k, ⟨hk_supp, hT_eq,
      fun v ↦ hT_eq v ▸ hasSum_continuousSupportOp b hk_supp v,
      fun v ↦ hT_eq v ▸ tendsto_integral_finset_continuousSupportOp b hi₀ hk_supp v⟩,
    fun k' ⟨hk', hT', _, _⟩ ↦ funext fun f ↦ ext_inner_right ℂ fun η ↦
      (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top).induction_on η
        (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
        fun v ↦ by rw [← inner_basis_continuousSupportOp b hk', ← hT' v, hk_inner]⟩, ?_⟩
  rintro μ' ⟨hprob', hreg', k', ⟨hk', hT', _, _⟩, _⟩
  exact measure_eq_of_forall_integral_eq fun v ↦ by
    rw [← hk'.inner_unit_index_eq_integral v, ← inner_basis_continuousSupportOp b hk' i₀ v,
      ← hT' v, hi₀, hμ_apply v]
/-- Standalone uniqueness of the probability measure `μ` in Proposition `\label{lemCRT1}`. -/
theorem lemCRT1_measure_unique (b : HilbertBasis ι ℂ H) {i₀ : ι} {T : C(X, ℂ) →ₗ[ℂ] H}
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [μ₁.Regular]
    [IsProbabilityMeasure μ₂] [μ₂.Regular]
    {k₁ : ι → Lp ℂ 2 μ₁} {k₂ : ι → Lp ℂ 2 μ₂}
    (hk₁ : IsHSupportOn μ₁ i₀ k₁) (hk₂ : IsHSupportOn μ₂ i₀ k₂)
    (hT₁ : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk₁ v)
    (hT₂ : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk₂ v) : μ₁ = μ₂ :=
  measure_eq_of_forall_integral_eq fun v ↦ by
    rw [← hk₁.inner_unit_index_eq_integral v, ← hk₂.inner_unit_index_eq_integral v,
      ← inner_basis_continuousSupportOp b hk₁ i₀ v, ← hT₁ v, hT₂ v,
      inner_basis_continuousSupportOp b hk₂ i₀ v]
/-- Standalone uniqueness of the `H`-support `k` on `(X, μ)` in Proposition `\label{lemCRT1}`. -/
theorem lemCRT1_support_unique (b : HilbertBasis ι ℂ H)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular] {i₀ : ι}
    {k₁ k₂ : ι → Lp ℂ 2 μ} (hk₁ : IsHSupportOn μ i₀ k₁) (hk₂ : IsHSupportOn μ i₀ k₂)
    (hEq : ∀ v : C(X, ℂ), continuousSupportOp b hk₁ v = continuousSupportOp b hk₂ v) : k₁ = k₂ :=
  funext fun f ↦ ext_inner_right ℂ fun η ↦
    (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top).induction_on η
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
      fun v ↦ by
        rw [← inner_basis_continuousSupportOp b hk₁, hEq v, inner_basis_continuousSupportOp]
end PropLemCRT1

/-! ### 5. Remark `remCRT1`: Weak / Pettis Integral and Riemann Sums (Lines 3057–3074) -/

section RemarkCRT1

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem integrable_inner_of_weakly_measurable {μ : Measure X} {v : X → H}
    (hweak : ∀ η : H, AEStronglyMeasurable (fun t ↦ ⟪η, v t⟫_ℂ) μ)
    (hnorm : Integrable (fun t ↦ ‖v t‖) μ) (η : H) : Integrable (fun t ↦ ⟪v t, η⟫_ℂ) μ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪v t, η⟫_ℂ) μ := by
    rw [show (fun t ↦ ⟪v t, η⟫_ℂ) = fun t ↦ star ⟪η, v t⟫_ℂ from
      funext fun t ↦ (inner_conj_symm (v t) η).symm]
    exact Complex.continuous_conj.comp_aestronglyMeasurable (hweak η)
  exact (hnorm.const_mul ‖η‖).mono' hmeas
    (ae_of_all _ fun t ↦ by rw [mul_comm]; exact norm_inner_le_norm (v t) η)

variable [CompleteSpace H]

/-- Pettis (weak) integral `∫ v(t) dμ ∈ H` of a weakly measurable `v : X → H` with `μ`-integrable
norm, uniquely determined by `⟪η, pettisIntegral μ v⟫_ℂ = ∫ ⟪η, v t⟫_ℂ dμ` (Remark
`\label{remCRT1}`, lines 3058–3067). Returns `0` if the hypotheses fail. -/
def pettisIntegral (μ : Measure X) (v : X → H) : H := by
  classical
  exact if h : (∀ η : H, AEStronglyMeasurable (fun t ↦ ⟪η, v t⟫_ℂ) μ) ∧
      Integrable (fun t ↦ ‖v t‖) μ then
    (InnerProductSpace.toDual ℂ H).symm <| LinearMap.mkContinuous
      { toFun η := ∫ t, ⟪v t, η⟫_ℂ ∂μ
        map_add' η₁ η₂ := by
          simp_rw [inner_add_right]
          exact integral_add (integrable_inner_of_weakly_measurable h.1 h.2 η₁)
            (integrable_inner_of_weakly_measurable h.1 h.2 η₂)
        map_smul' c η := by
          simp_rw [inner_smul_right, RingHom.id_apply]; exact integral_const_mul c _ }
      (∫ t, ‖v t‖ ∂μ)
      fun η ↦ (norm_integral_le_integral_norm _).trans <|
        (integral_mono (integrable_inner_of_weakly_measurable h.1 h.2 η).norm
          (h.2.mul_const ‖η‖) fun t ↦ norm_inner_le_norm (v t) η).trans_eq (integral_mul_const _ _)
  else 0

theorem inner_pettisIntegral_eq {μ : Measure X} {v : X → H}
    (hweak : ∀ η : H, AEStronglyMeasurable (fun t ↦ ⟪η, v t⟫_ℂ) μ)
    (hnorm : Integrable (fun t ↦ ‖v t‖) μ) (η : H) :
    ⟪η, pettisIntegral μ v⟫_ℂ = ∫ t, ⟪η, v t⟫_ℂ ∂μ := by
  have hL : ⟪pettisIntegral μ v, η⟫_ℂ = ∫ t, ⟪v t, η⟫_ℂ ∂μ := by
    unfold pettisIntegral
    rw [dite_eq_left_of_eq_true (eq_true ⟨hweak, hnorm⟩),
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [← inner_conj_symm, hL, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun t ↦ inner_conj_symm η (v t))

/-- Existence and uniqueness of the Pettis integral (Remark `\label{remCRT1}`, lines 3063–3067). -/
theorem existsUnique_pettisIntegral {μ : Measure X} {v : X → H}
    (hweak : ∀ η : H, AEStronglyMeasurable (fun t ↦ ⟪η, v t⟫_ℂ) μ)
    (hnorm : Integrable (fun t ↦ ‖v t‖) μ) :
    ∃! w : H, ∀ η : H, ⟪η, w⟫_ℂ = ∫ t, ⟪η, v t⟫_ℂ ∂μ :=
  ⟨pettisIntegral μ v, inner_pettisIntegral_eq hweak hnorm, fun _ hw ↦
    ext_inner_left ℂ fun η ↦ (hw η).trans (inner_pettisIntegral_eq hweak hnorm η).symm⟩

theorem norm_pettisIntegral_le {μ : Measure X} {v : X → H}
    (hweak : ∀ η : H, AEStronglyMeasurable (fun t ↦ ⟪η, v t⟫_ℂ) μ)
    (hnorm : Integrable (fun t ↦ ‖v t‖) μ) : ‖pettisIntegral μ v‖ ≤ ∫ t, ‖v t‖ ∂μ := by
  unfold pettisIntegral
  rw [dite_eq_left_of_eq_true (eq_true ⟨hweak, hnorm⟩), LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

theorem pettisIntegral_eq_integral {μ : Measure X} {v : X → H} (hv : Integrable v μ) :
    pettisIntegral μ v = ∫ t, v t ∂μ :=
  ext_inner_left ℂ fun η ↦ by
    rw [inner_pettisIntegral_eq (fun ζ ↦
      (innerSL ℂ ζ).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable) hv.norm η,
      integral_inner hv η]

section ContinuousPettis
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

theorem pettisIntegral_continuousMap_eq_integral (μ : Measure X) [IsFiniteMeasure μ]
    (v : C(X, H)) : pettisIntegral μ v = ∫ t, v t ∂μ := pettisIntegral_eq_integral (v.integrable μ)

/-- **Remark `\label{remCRT1}` (Riemann sums over finite Borel partitions, lines 3067–3071)**:
for continuous `v : C(X, H)` and every `ε > 0`, there is a finite Borel partition `{E_i}` of `X`
such that for every finer finite Borel partition `{F_j}` and every choice of sample points
`s_j ∈ F_j` (on nonempty cells), `‖∫ v dμ - ∑_j μ(F_j) • v(s_j)‖ < ε`. -/
theorem exists_borelPartition_riemannSum_approx (μ : Measure X) [IsFiniteMeasure μ]
    (v : C(X, H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (E : Fin N → Set X),
      (∀ i, MeasurableSet (E i)) ∧ (Pairwise fun i j ↦ Disjoint (E i) (E j)) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ (M : ℕ) (F : Fin M → Set X) (s : Fin M → X),
        (∀ j, MeasurableSet (F j)) → (Pairwise fun i j ↦ Disjoint (F i) (F j)) →
        (⋃ j, F j) = Set.univ → (∀ j, ∃ i, F j ⊆ E i) → (∀ j, (F j).Nonempty → s j ∈ F j) →
        ‖pettisIntegral μ v - ∑ j : Fin M, μ.real (F j) • v (s j)‖ < ε := by
  let δ : ℝ := ε / (2 * (μ.real Set.univ + 1))
  have hδ : 0 < δ := by positivity
  let U : X → Set X := fun x ↦ {y : X | ‖v y - v x‖ < δ}
  have hU_open : ∀ x : X, IsOpen (U x) := fun x ↦
    isOpen_lt (v.continuous.sub continuous_const).norm continuous_const
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by simp [U, hδ]⟩
  let eT := t.equivFin; let c : Fin t.card → X := fun i ↦ (eT.symm i).1
  let E : Fin t.card → Set X := fun i ↦ U (c i) \ ⋃ (k : Fin t.card) (_ : k < i), U (c k)
  refine ⟨t.card, E,
    fun i ↦ (hU_open (c i)).measurableSet.diff
      (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ (hU_open (c k)).measurableSet),
    fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
          hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
      · exact Set.disjoint_right.mpr fun _ hxj hxi ↦
          hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩),
    Set.eq_univ_of_forall fun x ↦ by
      have hxU : ∃ n : ℕ, ∃ h : n < t.card, x ∈ U (c ⟨n, h⟩) := by
        obtain ⟨y, hy_t, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
        let i := eT ⟨y, hy_t⟩; exact ⟨i.1, i.2, by simpa [c, i] using hxy⟩
      classical
      obtain ⟨h0, hx0⟩ := Nat.find_spec hxU
      refine Set.mem_iUnion.mpr ⟨⟨Nat.find hxU, h0⟩, hx0, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      exact fun k hk hxk ↦ Nat.find_min hxU hk ⟨k.2, hxk⟩,
    fun M F s hF_meas hF_disj hF_union hF_ref hs ↦ ?_⟩
  rw [pettisIntegral_continuousMap_eq_integral]
  have hsum_int : ∫ x, v x ∂μ = ∑ j : Fin M, ∫ x in F j, v x ∂μ := by
    rw [← setIntegral_univ, ← show (⋃ j ∈ (Finset.univ : Finset (Fin M)), F j) = Set.univ by
      simpa using hF_union]
    exact integral_biUnion_finset Finset.univ (fun j _ ↦ hF_meas j)
      (fun _ _ _ _ hne ↦ hF_disj hne) fun _ _ ↦ (v.integrable μ).integrableOn
  have hterm_le : ∀ j : Fin M, ‖(∫ x in F j, v x ∂μ) - μ.real (F j) • v (s j)‖ ≤
      (2 * δ) * μ.real (F j) := fun j ↦ by
    by_cases hne : (F j).Nonempty
    · obtain ⟨i, hi⟩ := hF_ref j
      rw [show μ.real (F j) • v (s j) = ∫ _ in F j, v (s j) ∂μ from (setIntegral_const _).symm,
        ← integral_sub (v.integrable μ).integrableOn (integrable_const _).integrableOn]
      refine (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on ((v.integrable μ).sub (integrable_const _)).norm.integrableOn
          (integrable_const _).integrableOn (hF_meas j) fun x hx ↦ ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm])
      have h1 : ‖v x - v (c i)‖ < δ := (hi hx).1
      have h2 : ‖v (s j) - v (c i)‖ < δ := (hi (hs j hne)).1
      have htri : ‖v x - v (s j)‖ ≤ ‖v x - v (c i)‖ + ‖v (s j) - v (c i)‖ := by
        rw [show v x - v (s j) = (v x - v (c i)) - (v (s j) - v (c i)) by abel]
        exact norm_sub_le _ _
      change ‖v x - v (s j)‖ ≤ 2 * δ; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  have hmeas_sum : ∑ j : Fin M, μ.real (F j) = μ.real Set.univ := by
    have hu : ∑ j : Fin M, μ (F j) = μ Set.univ := by
      rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ hF_disj hne) (fun j _ ↦ hF_meas j)]
      simp [hF_union]
    simp only [measureReal_def, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), hu]
  have hpos : 0 < μ.real Set.univ + 1 := by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  calc ‖(∫ x, v x ∂μ) - ∑ j : Fin M, μ.real (F j) • v (s j)‖
      = ‖∑ j : Fin M, ((∫ x in F j, v x ∂μ) - μ.real (F j) • v (s j))‖ := by
        rw [hsum_int, Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin M, (2 * δ) * μ.real (F j) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le j)
    _ = ε * (μ.real Set.univ / (μ.real Set.univ + 1)) := by
        rw [← Finset.mul_sum, hmeas_sum]; dsimp only [δ]; field_simp [hpos.ne']
    _ < ε := by
        simpa [mul_one] using mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (lt_add_one _)) hε
/-- **Remark `\label{remCRT1}` (closed cone preservation, lines 3071–3073)**: if `c ⊆ H` is a
closed convex cone and `v : C(X, H)` takes values in `c`, then `pettisIntegral μ v ∈ c`. -/
theorem pettisIntegral_mem_closed_cone_of_continuous (μ : Measure X) [IsFiniteMeasure μ]
    {c : Set H} (hc_closed : IsClosed c) (hc0 : (0 : H) ∈ c)
    (hc_add : ∀ x ∈ c, ∀ y ∈ c, x + y ∈ c) (hc_smul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ c, r • x ∈ c)
    (v : C(X, H)) (hv : ∀ t : X, v t ∈ c) : pettisIntegral μ v ∈ c := by
  rw [← hc_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨N, E, hE_meas, hE_disj, hE_union, happrox⟩ :=
    exists_borelPartition_riemannSum_approx μ v hε
  by_cases hX : Nonempty X
  · classical
    let s : Fin N → X := fun i ↦ if h : (E i).Nonempty then h.choose else hX.some
    refine ⟨∑ i : Fin N, μ.real (E i) • v (s i), ?_, by
      rw [dist_eq_norm]
      exact happrox N E s hE_meas hE_disj hE_union (fun j ↦ ⟨j, Subset.rfl⟩)
        fun i h ↦ by simp [s, h, h.choose_spec]⟩
    have hsum_mem : ∀ t : Finset (Fin N), (∑ i ∈ t, μ.real (E i) • v (s i)) ∈ c := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simpa using hc0
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]; exact hc_add _ (hc_smul _ measureReal_nonneg _ (hv (s a))) _ ih
    exact hsum_mem Finset.univ
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨0, hc0, by
      rwa [pettisIntegral_continuousMap_eq_integral, integral_of_isEmpty, dist_self]⟩
/-- **Remark `\label{remCRT1}`** (combined statement, lines 3057–3074). -/
theorem remCRT1 (μ : Measure X) [IsFiniteMeasure μ] :
    (∀ v : X → H, (∀ η : H, AEStronglyMeasurable (fun t ↦ ⟪η, v t⟫_ℂ) μ) →
      Integrable (fun t ↦ ‖v t‖) μ → ∃! w : H, ∀ η : H, ⟪η, w⟫_ℂ = ∫ t, ⟪η, v t⟫_ℂ ∂μ) ∧
    (∀ (v : C(X, H)) (ε : ℝ), 0 < ε → ∃ (N : ℕ) (E : Fin N → Set X),
      (∀ i, MeasurableSet (E i)) ∧ (Pairwise fun i j ↦ Disjoint (E i) (E j)) ∧
      (⋃ i, E i) = Set.univ ∧ ∀ (M : ℕ) (F : Fin M → Set X) (s : Fin M → X),
        (∀ j, MeasurableSet (F j)) → (Pairwise fun i j ↦ Disjoint (F i) (F j)) →
        (⋃ j, F j) = Set.univ → (∀ j, ∃ i, F j ⊆ E i) → (∀ j, (F j).Nonempty → s j ∈ F j) →
        ‖pettisIntegral μ v - ∑ j : Fin M, μ.real (F j) • v (s j)‖ < ε) ∧
    (∀ (c : Set H), IsClosed c → (0 : H) ∈ c →
      (∀ x ∈ c, ∀ y ∈ c, x + y ∈ c) → (∀ r : ℝ, 0 ≤ r → ∀ x ∈ c, r • x ∈ c) →
      ∀ v : C(X, H), (∀ t : X, v t ∈ c) → pettisIntegral μ v ∈ c) :=
  ⟨fun _ ↦ existsUnique_pettisIntegral, fun v _ ↦ exists_borelPartition_riemannSum_approx μ v,
    fun _ ↦ pettisIntegral_mem_closed_cone_of_continuous μ⟩
end ContinuousPettis
end RemarkCRT1

/-! ### 6. Theorem `corCHe1` and Concluding Amplification Remark (Lines 3080–3177) -/

section TheoremCorCHe1
variable {X H ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Key `L¹` square-sum bound for Hermitian `v ∈ C(X)_h` (lines 3097–3114):
`∑'_{f ≠ i₀} (v, k_f)² ≤ (∫ |v| dμ)²`. -/
theorem tsum_sq_inner_le_integral_norm_sq {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) {v : C(X, ℂ)} (hv : star v = v) :
    Summable (fun f : {f : ι // f ≠ i₀} ↦ (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ∧
      (∑' f : {f : ι // f ≠ i₀}, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) ≤
        (∫ t, ‖v t‖ ∂μ) ^ 2 := by
  have him : ∀ t : X, (v t).im = 0 := fun t ↦ Complex.conj_eq_iff_im.mp
    (by simpa [Complex.star_def] using congrArg (fun g : C(X, ℂ) ↦ g t) hv)
  let vp : C(X, ℂ) := ⟨fun t ↦ ((max (v t).re 0 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((Complex.continuous_re.comp v.continuous).max continuous_const)⟩
  let vm : C(X, ℂ) := ⟨fun t ↦ ((max (-(v t).re) 0 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      ((Complex.continuous_re.comp v.continuous).neg.max continuous_const)⟩
  have hvp_pos : vp ∈ continuousPosCone X := fun _ ↦ Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  have hvm_pos : vm ∈ continuousPosCone X := fun _ ↦ Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  have hv_sub : v = vp - vm := by
    ext t; apply Complex.ext
    · simp only [ContinuousMap.sub_apply, Complex.sub_re, vp, vm, ContinuousMap.coe_mk,
        Complex.ofReal_re]
      rcases le_total 0 (v t).re with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · simp [vp, vm, him t]
  have hvp_add_vm : ∀ t : X, (vp + vm) t = ((‖v t‖ : ℝ) : ℂ) := fun t ↦ by
    rw [show ‖v t‖ = |(v t).re| by
      conv_lhs => rw [show v t = ((v t).re : ℂ) from Complex.ext rfl (him t)]
      rw [Complex.norm_real, Real.norm_eq_abs]]
    apply Complex.ext
    · simp only [ContinuousMap.add_apply, Complex.add_re, vp, vm, ContinuousMap.coe_mk,
        Complex.ofReal_re]
      rcases le_total 0 (v t).re with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    · simp [vp, vm]
  have hsum_int : (⟪k i₀, ContinuousMap.toLp 2 μ ℂ vp⟫_ℂ).re +
      (⟪k i₀, ContinuousMap.toLp 2 μ ℂ vm⟫_ℂ).re = ∫ t, ‖v t‖ ∂μ := by
    rw [← Complex.add_re, ← inner_add_right, ← map_add, hk.inner_unit_index_eq_integral (vp + vm),
      integral_congr_ae (ae_of_all _ hvp_add_vm), integral_complex_ofReal, Complex.ofReal_re]
  refine summable_and_tsum_le_of_finset_sum_off i₀
    (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2)
    (fun _ ↦ sq_nonneg _) fun s hi₀ ↦ ?_
  set a : ι → ℝ := fun f ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ vp⟫_ℂ).re
  set c : ι → ℝ := fun f ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ vm⟫_ℂ).re
  have ha_le : ∑ f ∈ s, a f ^ 2 ≤ a i₀ ^ 2 := hk.finset_sum_sq_le hvp_pos s hi₀
  have hc_le : ∑ f ∈ s, c f ^ 2 ≤ c i₀ ^ 2 := hk.finset_sum_sq_le hvm_pos s hi₀
  have hcs : ∑ f ∈ s, |a f * c f| ≤ a i₀ * c i₀ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun f ↦ |a f|) (fun f ↦ |c f|)
    simp_rw [sq_abs] at h1
    simpa [abs_mul] using (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) (mul_nonneg (hk.inner_unit_index_nonneg hvp_pos)
      (hk.inner_unit_index_nonneg hvm_pos))).mp (h1.trans ((mul_le_mul ha_le hc_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)))
  have hstep1 : ∑ f ∈ s, (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 =
      ∑ f ∈ s, a f ^ 2 + ∑ f ∈ s, c f ^ 2 - 2 * ∑ f ∈ s, a f * c f := by
    have hcongr : ∑ f ∈ s, (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 =
        ∑ f ∈ s, (a f ^ 2 - 2 * (a f * c f) + c f ^ 2) :=
      Finset.sum_congr rfl fun f _ ↦ by
        rw [show (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re = a f - c f by
          rw [hv_sub, map_sub, inner_sub_right, Complex.sub_re]]; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hneg : -(∑ f ∈ s, a f * c f) ≤ ∑ f ∈ s, |a f * c f| := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun _ _ ↦ neg_le_abs _
  rw [hstep1, ← hsum_int]; nlinarith

section SummingAndExtension
variable (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsProbabilityMeasure μ]
  {i₀ : ι} {k : ι → Lp ℂ 2 μ}

/-- `L¹` norm bound on Hermitian elements `‖T v‖ ≤ √2 ∫ |v| dμ` (lines 3115–3123). -/
theorem norm_continuousSupportOp_le_sqrt_two_integral_of_hermitian (hk : IsHSupportOn μ i₀ k)
    {v : C(X, ℂ)} (hv : star v = v) :
    ‖continuousSupportOp b hk v‖ ≤ Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))).mp ?_
  rw [norm_continuousSupportOp_sq, mul_pow, Real.sq_sqrt zero_le_two]
  have hnorm_sq : ∀ f : ι, ‖⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ‖ ^ 2 =
      (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := fun f ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      inner_real_of_hermitian (by rw [← toLp_map_star, hv]) (hk.star_eq f)]; ring
  simp_rw [hnorm_sq]
  obtain ⟨hs_off, hle_off⟩ := tsum_sq_inner_le_integral_norm_sq hk hv
  obtain ⟨_, hfull⟩ := summable_and_tsum_le_full_of_off i₀
    (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2) (fun _ ↦ sq_nonneg _)
    hs_off hle_off
  have hi₀_le : (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 ≤ (∫ t, ‖v t‖ ∂μ) ^ 2 := by
    rw [hk.inner_unit_index_eq_integral v, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)) 2
  linarith

/-- `L¹` norm bound `‖T v‖ ≤ 2√2 ∫ |v| dμ` for all `v ∈ C(X, ℂ)` (lines 3123–3127). -/
theorem norm_continuousSupportOp_le_two_sqrt_two_integral (hk : IsHSupportOn μ i₀ k)
    (v : C(X, ℂ)) : ‖continuousSupportOp b hk v‖ ≤ 2 * Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ := by
  set T := continuousSupportOp b hk
  have h1 := (norm_continuousSupportOp_le_sqrt_two_integral_of_hermitian b hk
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace v))).trans <|
    mul_le_mul_of_nonneg_left (integral_mono ((realPart v).integrable μ).norm (v.integrable μ).norm
      fun t ↦ by
        change ‖(realPart v) t‖ ≤ ‖v t‖
        rw [realPart_continuousMap_apply, Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm (v t)) (Real.sqrt_nonneg _)
  have h2 := (norm_continuousSupportOp_le_sqrt_two_integral_of_hermitian b hk
    (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace v))).trans <|
    mul_le_mul_of_nonneg_left (integral_mono ((imaginaryPart v).integrable μ).norm
      (v.integrable μ).norm fun t ↦ by
        change ‖(imaginaryPart v) t‖ ≤ ‖v t‖
        rw [imaginaryPart_continuousMap_apply, Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_im_le_norm (v t)) (Real.sqrt_nonneg _)
  calc ‖T v‖ = ‖T (realPart v) + Complex.I • T (imaginaryPart v)‖ := by
        conv_lhs => rw [← realPart_add_I_smul_imaginaryPart v, map_add, map_smul]
    _ ≤ ‖T (realPart v)‖ + ‖T (imaginaryPart v)‖ := by
        simpa [norm_smul, Complex.norm_I] using
          norm_add_le (T (realPart v)) (Complex.I • T (imaginaryPart v))
    _ ≤ 2 * Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ := by linarith

/-- `1`-summing bound `π₁(T) ≤ 2√2` via Pietsch domination (lines 3127–3130). -/
theorem summingENorm_one_continuousSupportOp_le (hk : IsHSupportOn μ i₀ k) :
    (continuousSupportOp b hk).summingENorm 1 ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff (by positivity)]
  intro n x
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  have hpt : ∀ t : X, ∑ i : Fin n, ‖(x i) t‖ ≤ TauCeti.weakLpNorm (𝕜 := ℂ) 1 x := fun t ↦ by
    let ev : StrongDual ℂ C(X, ℂ) := ContinuousMap.evalCLM ℂ t
    have h1 := TauCeti.norm_eval_le_weakLpNorm 1 x ev
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at h1
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at h1
    exact h1.trans (mul_le_of_le_one_right (apply_nonneg _ _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [ev] using v.norm_coe_le_norm t))
  have hint_x : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun t ↦ ‖(x i) t‖) μ :=
    fun i _ ↦ ((x i).integrable μ).norm
  calc ∑ i : Fin n, ‖continuousSupportOp b hk (x i)‖
      ≤ ∑ i : Fin n, 2 * Real.sqrt 2 * ∫ t, ‖(x i) t‖ ∂μ :=
        Finset.sum_le_sum fun i _ ↦ norm_continuousSupportOp_le_two_sqrt_two_integral b hk (x i)
    _ = 2 * Real.sqrt 2 * ∫ t, ∑ i : Fin n, ‖(x i) t‖ ∂μ := by
        rw [← Finset.mul_sum, integral_finsetSum Finset.univ hint_x]
    _ ≤ 2 * Real.sqrt 2 * ∫ _ : X, TauCeti.weakLpNorm (𝕜 := ℂ) 1 x ∂μ :=
        mul_le_mul_of_nonneg_left
          (integral_mono (integrable_finsetSum Finset.univ hint_x) (integrable_const _) hpt)
          (by positivity)
    _ = 2 * Real.sqrt 2 * TauCeti.weakLpNorm (𝕜 := ℂ) 1 x := by simp
theorem continuousSupportOp_mem_absolutelySummingOperators (hk : IsHSupportOn μ i₀ k) :
    continuousSupportOp b hk ∈ TauCeti.absolutelySummingOperators ℂ 1 C(X, ℂ) H :=
  TauCeti.mem_absolutelySummingOperators.mpr
    ((summingENorm_one_continuousSupportOp_le b hk).trans_lt ENNReal.ofReal_lt_top)
/-- `L²` domination `‖T v‖ ≤ 2√2 ‖toLp v‖₂` (lines 3132–3135). -/
theorem norm_continuousSupportOp_le_two_sqrt_two_norm_toLp (hk : IsHSupportOn μ i₀ k)
    (v : C(X, ℂ)) :
    ‖continuousSupportOp b hk v‖ ≤ 2 * Real.sqrt 2 * ‖ContinuousMap.toLp 2 μ ℂ v‖ :=
  (norm_continuousSupportOp_le_two_sqrt_two_integral b hk v).trans
    (mul_le_mul_of_nonneg_left (integral_norm_continuousMap_le_norm_toLp μ v) (by positivity))
end SummingAndExtension

/-- Every `H`-support `k` on `(X, μ)` with regular probability measure `μ` is automatically a
unital `H`-support in `(L²(X, μ), u)` (Theorem `\label{corCHe1}`, lines 3142–3168). -/
theorem IsHSupportOn.isUnitalHSupportIn [T2Space X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.Regular] {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) :
    IsUnitalHSupportIn (l2Unit μ) i₀ k := by
  rw [remUHS_of_eq_unit (star_l2Unit μ) norm_l2Unit_of_prob hk.star_eq
    ⟨1, by rintro _ ⟨f, rfl⟩; exact hk.norm_le_one f⟩ hk.unit_eq
    (fun f hf ↦ hk.inner_unit_eq_zero hf)]
  intro η₀ hη₀
  refine summable_and_tsum_le_of_finset_sum_off i₀ (g := fun f : ι ↦ (⟪k f, η₀⟫_ℂ).re ^ 2)
    (fun _ ↦ sq_nonneg _) fun s hi₀ ↦ ?_
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
    ((ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top) η₀)
  choose w hw using hu_mem
  let v : ℕ → C(X, ℂ) := fun n ↦ realPart (w n)
  have hv_toLp : ∀ n : ℕ, ContinuousMap.toLp 2 μ ℂ (v n) = realPart (u n) := fun n ↦ by
    rw [← hw n]; dsimp only [v]
    rw [realPart_apply, realPart_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      map_smul, map_add, toLp_map_star]
  have hcont_re : Continuous (realPart : Lp ℂ 2 μ → Lp ℂ 2 μ) := by
    rw [show (realPart : Lp ℂ 2 μ → Lp ℂ 2 μ) = fun x ↦ ((2 : ℝ)⁻¹ : ℝ) • (x + star x) from
      funext fun x ↦ realPart_apply x]
    exact (continuous_id.add
      (isometry_hilbertStar (H := Lp ℂ 2 μ)).continuous).const_smul ((2 : ℝ)⁻¹ : ℝ)
  have hv_tend : Tendsto (fun n ↦ ContinuousMap.toLp 2 μ ℂ (v n)) atTop (𝓝 η₀) := by
    simp_rw [hv_toLp]
    simpa [Function.comp_def, realPart_of_star_eq hη₀.1] using
      (hcont_re.continuousAt.tendsto).comp hu_tend
  have hstep : ∀ n : ℕ, ∑ f ∈ s, (⟪k f, ContinuousMap.toLp 2 μ ℂ (v n)⟫_ℂ).re ^ 2 ≤
      ‖ContinuousMap.toLp 2 μ ℂ (v n)‖ ^ 2 := fun n ↦ by
    obtain ⟨hs_n, hle_n⟩ := tsum_sq_inner_le_integral_norm_sq hk
      (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace (w n)))
    exact (finset_sum_off_le_of_summable_tsum_le i₀
      (g := fun f : ι ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ (v n)⟫_ℂ).re ^ 2)
      (fun _ ↦ sq_nonneg _) hs_n hle_n s hi₀).trans
      (pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _)
        (integral_norm_continuousMap_le_norm_toLp μ (v n)) 2)
  have hcont_lhs : ∀ t : Finset ι, Continuous (fun η : Lp ℂ 2 μ ↦ ∑ f ∈ t, (⟪k f, η⟫_ℂ).re ^ 2) :=
    fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((Complex.continuous_re.comp (continuous_const.inner continuous_id)).pow 2).add ih
  exact le_of_tendsto_of_tendsto (((hcont_lhs s).continuousAt.tendsto).comp hv_tend)
    (((continuous_norm.pow 2).continuousAt.tendsto).comp hv_tend) (Eventually.of_forall hstep)

theorem supportOp_comp_toLp_eq_continuousSupportOp [T2Space X] (b : HilbertBasis ι ℂ H)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) :
    (supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.isUnitalHSupportIn.1).comp
      (ContinuousMap.toLp 2 μ ℂ) = continuousSupportOp b hk := by
  ext v; refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.comp_apply,
    inner_basis_supportOp, inner_basis_continuousSupportOp]

/-- **Theorem `\label{corCHe1}`** (support form, lines 3080–3168). -/
theorem corCHe1_of_isHSupportOn [T2Space X] [StarAddMonoid H] [StarModule ℂ H]
    [IsHilbertStarSpace H] (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e) {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {T : C(X, ℂ) →L[ℂ] H} (hT : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) :
    (∀ v : C(X, ℂ), star v = v → ‖T v‖ ≤ Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ) ∧
    (∀ v : C(X, ℂ), ‖T v‖ ≤ 2 * Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ) ∧
    T ∈ TauCeti.absolutelySummingOperators ℂ 1 C(X, ℂ) H ∧
    T.summingENorm 1 ≤ ENNReal.ofReal (2 * Real.sqrt 2) ∧
    IsUnitalHSupportIn (l2Unit μ) i₀ k ∧
    ∃! T_k : Lp ℂ 2 μ →L[ℂ] H,
      T_k.comp (ContinuousMap.toLp 2 μ ℂ) = T ∧
      T_k = supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.isUnitalHSupportIn.1 ∧
      IsUnitalPositiveHilbertMap (l2Unit μ) e T_k.toLinearMap := by
  have hTeq : T = continuousSupportOp b hk := ContinuousLinearMap.ext hT
  subst hTeq
  refine ⟨fun _ hv ↦ norm_continuousSupportOp_le_sqrt_two_integral_of_hermitian b hk hv,
    norm_continuousSupportOp_le_two_sqrt_two_integral b hk,
    continuousSupportOp_mem_absolutelySummingOperators b hk,
    summingENorm_one_continuousSupportOp_le b hk, hk.isUnitalHSupportIn, ?_⟩
  let Tk := supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.isUnitalHSupportIn.1
  refine ⟨Tk, ⟨supportOp_comp_toLp_eq_continuousSupportOp b hk, rfl,
    isUnitalPositiveHilbertMap_supportOp b hb_star (star_l2Unit μ) norm_l2Unit_of_prob hi₀
      hk.isUnitalHSupportIn⟩, fun S ⟨hS, _, _⟩ ↦ ContinuousLinearMap.ext fun η ↦
      (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top).induction_on η
        (isClosed_eq S.continuous Tk.continuous) fun v ↦
          congrArg (fun f : C(X, ℂ) →L[ℂ] H ↦ f v)
            (hS.trans (supportOp_comp_toLp_eq_continuousSupportOp b hk).symm)⟩

/-- **Theorem `\label{corCHe1}`** (lines 3080–3168): every unital positive bounded linear map
`T : C(X, ℂ) →L[ℂ] H` on compact Hausdorff `X` is represented by a regular Borel probability
measure `μ` and unital `H`-support `k` on `(X, μ)` and in `(L²(X, μ), u)`, satisfies
`‖T v‖ ≤ √2 ∫ |v| dμ` on `C(X)_h` and `‖T v‖ ≤ 2√2 ∫ |v| dμ` on `C(X)`, is absolutely `1`-summing
with `π₁(T) ≤ 2√2`, and admits a unique bounded linear extension `T_k : (L²(X, μ), u) → (H, e)`
which is a unital positive map of Hilbert spaces. -/
theorem corCHe1 [T2Space X] [CompleteSpace H] [StarAddMonoid H] [StarModule ℂ H]
    [IsHilbertStarSpace H] (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {T : C(X, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap) :
    ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ.Regular)
      (k : ι → Lp ℂ 2 μ) (hk : IsHSupportOn μ i₀ k),
      (∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) ∧
      (∀ v : C(X, ℂ), star v = v → ‖T v‖ ≤ Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ) ∧
      (∀ v : C(X, ℂ), ‖T v‖ ≤ 2 * Real.sqrt 2 * ∫ t, ‖v t‖ ∂μ) ∧
      T ∈ TauCeti.absolutelySummingOperators ℂ 1 C(X, ℂ) H ∧
      T.summingENorm 1 ≤ ENNReal.ofReal (2 * Real.sqrt 2) ∧
      IsUnitalHSupportIn (l2Unit μ) i₀ k ∧
      ∃! T_k : Lp ℂ 2 μ →L[ℂ] H,
        T_k.comp (ContinuousMap.toLp 2 μ ℂ) = T ∧
        T_k = supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.isUnitalHSupportIn.1 ∧
        IsUnitalPositiveHilbertMap (l2Unit μ) e T_k.toLinearMap := by
  obtain ⟨μ, ⟨hprob, hreg, k, ⟨hk, hTeq, _, _⟩, _⟩, _⟩ := lemCRT1 b hb_star hi₀ hT
  exact ⟨μ, hprob, hreg, k, hk, hTeq, corCHe1_of_isHSupportOn b hb_star hi₀ hk hTeq⟩

section AmplificationRemark
variable [T2Space X] [CompleteSpace H]

/-- Paired Radon adjoint `T* : \overline{H} →ₗ[ℂ] ℳ(X)` of a bounded linear map
`T : C(X, ℂ) →L[ℂ] H`, characterized by `⟨v, T* w⟩ = ⟨T v, w⟩` (lines 3170–3172). -/
def continuousMapRadonAdjoint (T : C(X, ℂ) →L[ℂ] H) : ConjHilbert H →ₗ[ℂ] RadonCharge X where
  toFun w := toDualRadonEquiv.symm (((InnerProductSpace.toDual ℂ H) w.ofConj).comp T)
  map_add' w₁ w₂ := toDualRadonEquiv.injective <| ContinuousLinearMap.ext fun v ↦ by
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact inner_add_left w₁.ofConj w₂.ofConj (T v)
  map_smul' c w := toDualRadonEquiv.injective <| ContinuousLinearMap.ext fun v ↦ by
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    change ⟪star c • w.ofConj, T v⟫_ℂ = c * ⟪w.ofConj, T v⟫_ℂ
    rw [inner_smul_left]; simp

theorem continuousMapRadonAdjoint_apply (T : C(X, ℂ) →L[ℂ] H) (w : ConjHilbert H) :
    continuousMapRadonAdjoint T w =
      toDualRadonEquiv.symm (((InnerProductSpace.toDual ℂ H) w.ofConj).comp T) := rfl

theorem radonPairing_continuousMapRadonAdjoint (T : C(X, ℂ) →L[ℂ] H) (v : C(X, ℂ))
    (w : ConjHilbert H) :
    radonPairing X v (continuousMapRadonAdjoint T w) = hilbertPairing (T v) w := by
  rw [radonPairing_apply, continuousMapRadonAdjoint_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hilbertPairing_apply]

/-- For a unital positive map `T : C(X, ℂ) →L[ℂ] H`, the paired adjoint maps `S(c)` into
`S(C(X)_+) = 𝒫(X)` (lines 3170–3172). -/
theorem continuousMapRadonAdjoint_maps_stateSpace [StarAddMonoid H] {e : H}
    {T : C(X, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap) :
    continuousMapRadonAdjoint T '' pairedStateSpace hilbertPairing e (hilbertCone e) ⊆
      pairedStateSpace (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X) := by
  rintro _ ⟨w, hw, rfl⟩; rw [mem_pairedStateSpace_iff] at hw ⊢
  exact ⟨by rw [radonPairing_continuousMapRadonAdjoint, show T 1 = e from hT.2, hw.1],
    fun v hv ↦ by rw [radonPairing_continuousMapRadonAdjoint]; exact hw.2 (T v) (hT.1 v hv)⟩

/-- **Concluding amplification remark** (lines 3170–3177): for any unital positive
`T : C(X, ℂ) →L[ℂ] H`, `T^{(∞)}(M(C(X))_+) = T^{(∞)}(min C(X)_+) ⊆ min c`. -/
theorem continuousMap_amplification_subset_minQuantization [StarAddMonoid H] [StarModule ℂ H]
    {e : H} {T : C(X, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap) :
    QuantumSet.map T.toLinearMap (continuousMatrixPosCone X) ⊆q
      minQuantization hilbertPairing e (hilbertCone e) := by
  rw [propPTT1 (X := X), minQuantization_def, minQuantization_def]
  refine lDualM_right_paired T.toLinearMap (fun v ↦ (hT.1.map_star v).symm)
    (continuousMapRadonAdjoint T)
    (fun v w ↦ (radonPairing_continuousMapRadonAdjoint T v w).symm) ?_
  rintro n _ ⟨y, hy, rfl⟩
  by_cases hn : n = 1
  · subst hn; exact continuousMapRadonAdjoint_maps_stateSpace hT ⟨y 0 0, hy, rfl⟩
  · rw [levelOneQuantumSet_of_ne_one _ hn] at hy; exact hy.elim

theorem continuousMap_map_mem_minQuantization [StarAddMonoid H] [StarModule ℂ H]
    {e : H} {T : C(X, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap)
    {n : ℕ} {v : Matrix (Fin n) (Fin n) C(X, ℂ)} (hv : v ∈ continuousMatrixPosCone X n) :
    v.map T ∈ minQuantization hilbertPairing e (hilbertCone e) n :=
  continuousMap_amplification_subset_minQuantization hT n ⟨v, hv, rfl⟩
end AmplificationRemark
end TheoremCorCHe1
end
end Papers.arxiv_1811_01170

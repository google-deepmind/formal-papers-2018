module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_02867.TreeInvariance
public import Papers.arxiv_1803_02867.DiskDLRProperty

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Correspondence Between Boundary Laws and Translation-Invariant Splitting Gibbs Measures

Bijection between positive Hammerstein fixed points $\varphi \in C^+[0,1]$ of $H_k$ and
translation-invariant splitting Gibbs measures on $\Gamma^k$ ($k \ge 2$, $0 \le \theta < 1$),
under standard Lean axioms, for Golibjon Botirov and Benedikt Jahnel, *Phase transitions for a
model with uncountable spin space on the Cayley tree: the general case* (`arXiv:1803.02867v1`).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint`: every positive Hammerstein
  fixed point $\varphi \in C^+[0,1]$ induces a translation-invariant splitting Gibbs measure
  $\mu_\varphi$.
- `splittingGibbsMeasureOfBoundaryLaw_injective`: injectivity of $\varphi \mapsto \mu_\varphi$
  on positive Hammerstein fixed points for $k \ge 2$ and $0 \le \theta < 1$.
- `exists_positiveFixedPoint_of_isTranslationInvariantSplittingGibbsMeasure`: surjectivity of
  $\varphi \mapsto \mu_\varphi$ onto all translation-invariant splitting Gibbs measures on
  $\Gamma^k$ ($k \ge 2$, $0 \le \theta < 1$).

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (2.2), Eq. (2.3):
  `isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint`.
- Theorem 3.1 (splitting Gibbs correspondence):
  `splittingGibbsMeasureOfBoundaryLaw_injective`,
  `exists_positiveFixedPoint_of_isTranslationInvariantSplittingGibbsMeasure`.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

section SplittingGibbsBijection

/-- Every positive Hammerstein fixed point $\varphi \in C^+[0,1]$ defines a translation-invariant
splitting Gibbs measure $\mu_\varphi$ on $\Gamma^k$. -/
theorem isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) :
    IsTranslationInvariantSplittingGibbsMeasure k n θ
      (splittingGibbsMeasureOfBoundaryLaw k n θ φ) := by
  rw [isTranslationInvariantSplittingGibbsMeasure_iff]
  obtain ⟨hφ_pos, _⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  refine ⟨isDiskDLRGibbsMeasure_splittingGibbsMeasureOfBoundaryLaw hθ0 hθ1 hφ,
    isTreeTranslationInvariant_splittingGibbsMeasureOfBoundaryLaw hθ0 hθ1 hφ,
    φ, hφ_pos, fun m ↦ ?_⟩
  rw [splittingGibbsMeasureOfBoundaryLaw_map_diskFinset hθ0 hθ1 hφ m, boundaryLawDiskMeasure_def]

private lemma isOpenPosMeasure_spinPrior : spinPrior.IsOpenPosMeasure where
  open_pos U hU hU_ne := by
    obtain ⟨x, hxU⟩ := hU_ne
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x.1 hxU
    let a := max (0 : ℝ) (x.1 - ε / 2)
    let b := min (1 : ℝ) (x.1 + ε / 2)
    have hab : a < b := by
      have hx0 : 0 ≤ x.1 := x.2.1
      have hx1 : x.1 ≤ 1 := x.2.2
      simp only [a, b]
      cases le_total 0 (x.1 - ε / 2) with
      | inl h0 =>
        rw [max_eq_right h0]
        cases le_total 1 (x.1 + ε / 2) with
        | inl h1 => rw [min_eq_left h1]; linarith
        | inr h1 => rw [min_eq_right h1]; linarith
      | inr h0 =>
        rw [max_eq_left h0]
        cases le_total 1 (x.1 + ε / 2) with
        | inl h1 => rw [min_eq_left h1]; norm_num
        | inr h1 => rw [min_eq_right h1]; linarith
    have hsub : Set.Icc a b ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set Spin) := by
      intro t ht
      have ht_spin : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩
      have ht_ball : t ∈ Metric.ball x.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right (0 : ℝ) (x.1 - ε / 2), ht.1,
          min_le_right (1 : ℝ) (x.1 + ε / 2), ht.2]
      exact ⟨⟨t, ht_spin⟩, hball ht_ball, rfl⟩
    have hemb : MeasurableEmbedding (Subtype.val : Spin → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [spinPrior_def, hemb.comap_apply]
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Icc a b) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (lt_of_lt_of_le hvol_pos (measure_mono hsub)).ne'

private noncomputable def diskZeroEquiv (k : ℕ) : (diskFinset k 0 → Spin) ≃ᵐ Spin :=
  (MeasurableEquiv.piCongrLeft (fun _ : ({rootVertex k} : Finset (CayleyVertex k)) ↦ Spin)
    (finsetSubtypeEquiv (diskFinset_zero k))).trans
    (MeasurableEquiv.piUnique (fun _ : ({rootVertex k} : Finset (CayleyVertex k)) ↦ Spin))

private lemma measurePreserving_diskZeroEquiv (k : ℕ) :
    MeasurePreserving (diskZeroEquiv k) (volPrior k (diskFinset k 0)) spinPrior := by
  rw [volPrior_def]
  exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ spinPrior)
    (finsetSubtypeEquiv (diskFinset_zero k))).trans
    (MeasureTheory.measurePreserving_piUnique (fun _ ↦ spinPrior))

private lemma diskFinset_zero_rnDeriv_eq {n : ℕ} {θ : ℝ}
    {φ : C(Spin, ℝ)} (hφ_pos : ∀ t : Spin, 0 < φ t) (k : ℕ) :
    ((boundaryLawDiskMeasure k n θ φ 0).map (diskZeroEquiv k)).rnDeriv spinPrior =ᵐ[spinPrior]
      fun t : Spin ↦
        ENNReal.ofReal ((φ t) ^ (k + 1) / subtreePartition k n θ φ (diskFinset k 0)) := by
  let e₀ := diskZeroEquiv k
  have hmp₀ := measurePreserving_diskZeroEquiv k
  have hw₀ :
      ∀ t : Spin,
        subtreeWeight k n θ φ (diskFinset k 0) (e₀.symm t) = (φ t) ^ (k + 1) := by
    intro t
    have hedge₀ : internalEdgeFinset k (diskFinset k 0) = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_internalEdgeFinset_iff, diskFinset_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl rfl hab
      exact (cayleyTree k).irrefl hab
    have hdeg₀ : degIn k (diskFinset k 0) (rootVertex k) = 0 := by
      classical
      rw [degIn_eq_card]
      simp
    rw [subtreeWeight_def]
    have hprod_e :
        (∏ e ∈ (internalEdgeFinset k (diskFinset k 0)).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (e₀.symm t ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (e₀.symm t ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) = 1 :=
      Finset.prod_eq_one fun e _ ↦ by rw [hedge₀] at e; exact absurd e.2 (Finset.notMem_empty _)
    have hprod_v :
        (∏ x ∈ (diskFinset k 0).attach,
            (φ (e₀.symm t x)) ^ boundaryExp k (diskFinset k 0) x.1) = (φ t) ^ (k + 1) := by
      have hcard1 : (diskFinset k 0).attach = {⟨rootVertex k, by simp⟩} := by
        ext x
        simp only [Finset.mem_attach, Finset.mem_singleton, true_iff, Subtype.ext_iff]
        have hx := x.2
        simp only [diskFinset_zero, Finset.mem_singleton] at hx
        exact hx
      rw [hcard1, Finset.prod_singleton, boundaryExp_def, hdeg₀, Nat.sub_zero]
      have ht_eq : e₀.symm t ⟨rootVertex k, by simp⟩ = t := by
        have h1 : e₀ (e₀.symm t) = t := e₀.apply_symm_apply t
        have h2 : e₀ (e₀.symm t) = e₀.symm t ⟨rootVertex k, by simp⟩ := by
          dsimp [e₀, diskZeroEquiv]
          rfl
        exact h2.symm.trans h1
      rw [ht_eq]
    rw [hprod_e, hprod_v, one_mul]
  have hmap_eq :
      (boundaryLawDiskMeasure k n θ φ 0).map e₀ =
        MeasureTheory.gibbsMeasure spinPrior 1
          (fun t : Spin ↦ -Real.log ((φ t) ^ (k + 1))) := by
    ext S hS
    rw [Measure.map_apply e₀.measurable hS,
      boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k 0, subtreeGibbsMeasure_def,
      MeasureTheory.gibbsMeasure_apply' _ _ _ (hS.preimage e₀.measurable),
      MeasureTheory.gibbsMeasure_apply' _ _ _ hS,
      gibbsPartition_subtreeGibbsMeasure hφ_pos, MeasureTheory.gibbsPartition_def]
    have hZ_eq :
        subtreePartition k n θ φ (diskFinset k 0) =
          ∫ t : Spin, Real.exp (-(1 * -Real.log ((φ t) ^ (k + 1)))) ∂spinPrior := by
      rw [subtreePartition_def,
        ← hmp₀.symm.integral_comp' (subtreeWeight k n θ φ (diskFinset k 0))]
      exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only
        change subtreeWeight k n θ φ (diskFinset k 0) (e₀.symm t) = _
        rw [hw₀ t, one_mul, neg_neg, Real.exp_log (pow_pos (hφ_pos t) _)])
    rw [← hZ_eq]
    have hdens :
        Measurable fun t : Spin ↦
          ENNReal.ofReal (Real.exp (-(1 * -Real.log ((φ t) ^ (k + 1)))) /
            subtreePartition k n θ φ (diskFinset k 0)) :=
      ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp
          ((measurable_const.mul ((Real.measurable_log.comp
            ((φ.continuous.pow (k + 1)).measurable)).neg)).neg)).div_const _)
    rw [← hmp₀.map_eq, MeasureTheory.setLIntegral_map hS hdens e₀.measurable]
    refine setLIntegral_congr_fun (hS.preimage e₀.measurable) fun σ _ ↦ ?_
    have hσ_eq : e₀.symm (e₀ σ) = σ := e₀.symm_apply_apply σ
    rw [exp_neg_log_subtreeWeight hφ_pos, one_mul, neg_neg,
      Real.exp_log (pow_pos (hφ_pos (e₀ σ)) _), ← hw₀ (e₀ σ), hσ_eq]
  rw [hmap_eq]
  have hZ_eq2 :
      MeasureTheory.gibbsPartition spinPrior 1 (fun t : Spin ↦ -Real.log ((φ t) ^ (k + 1))) =
        subtreePartition k n θ φ (diskFinset k 0) := by
    rw [MeasureTheory.gibbsPartition_def, subtreePartition_def,
      ← hmp₀.symm.integral_comp' (subtreeWeight k n θ φ (diskFinset k 0))]
    exact integral_congr_ae (.of_forall fun t ↦ by
      dsimp only
      change _ = subtreeWeight k n θ φ (diskFinset k 0) (e₀.symm t)
      rw [hw₀ t, one_mul, neg_neg, Real.exp_log (pow_pos (hφ_pos t) _)])
  filter_upwards [MeasureTheory.rnDeriv_gibbsMeasure_self spinPrior 1
    (fun t : Spin ↦ -Real.log ((φ t) ^ (k + 1)))] with t ht
  rw [ht, hZ_eq2, one_mul, neg_neg, Real.exp_log (pow_pos (hφ_pos t) _)]

/-- **Injectivity of the boundary-law correspondence**: distinct positive fixed points
$\varphi_1 \neq \varphi_2 \in C^+[0,1]$ of $H_k$ yield distinct splitting Gibbs measures
$\mu_{\varphi_1} \neq \mu_{\varphi_2}$ for $k \ge 2$ and $0 \le \theta < 1$. -/
theorem splittingGibbsMeasureOfBoundaryLaw_injective {k n : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ₁ φ₂ : C(Spin, ℝ)}
    (hφ₁ : IsPositiveHammersteinFixedPoint k n θ φ₁)
    (hφ₂ : IsPositiveHammersteinFixedPoint k n θ φ₂)
    (heq : splittingGibbsMeasureOfBoundaryLaw k n θ φ₁ =
      splittingGibbsMeasureOfBoundaryLaw k n θ φ₂) :
    φ₁ = φ₂ := by
  obtain ⟨hφ₁_pos, hφ₁_fix⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ₁).mp hφ₁
  obtain ⟨hφ₂_pos, hφ₂_fix⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ₂).mp hφ₂
  have hdisk0 : boundaryLawDiskMeasure k n θ φ₁ 0 = boundaryLawDiskMeasure k n θ φ₂ 0 := by
    rw [← splittingGibbsMeasureOfBoundaryLaw_map_diskFinset hθ0 hθ1 hφ₁ 0,
      ← splittingGibbsMeasureOfBoundaryLaw_map_diskFinset hθ0 hθ1 hφ₂ 0, heq]
  have hmap0 := congrArg (fun ν ↦ ν.map (diskZeroEquiv k)) hdisk0
  have hae :
      (fun t : Spin ↦
          ENNReal.ofReal ((φ₁ t) ^ (k + 1) / subtreePartition k n θ φ₁ (diskFinset k 0))) =ᵐ[
          spinPrior]
        fun t : Spin ↦
          ENNReal.ofReal ((φ₂ t) ^ (k + 1) / subtreePartition k n θ φ₂ (diskFinset k 0)) :=
    (diskFinset_zero_rnDeriv_eq hφ₁_pos k).symm.trans
      ((congrArg (fun ν ↦ ν.rnDeriv spinPrior) hmap0).eventuallyEq.trans
        (diskFinset_zero_rnDeriv_eq hφ₂_pos k))
  have : spinPrior.IsOpenPosMeasure := isOpenPosMeasure_spinPrior
  have hcont_lhs :
      Continuous fun t : Spin ↦
        ENNReal.ofReal ((φ₁ t) ^ (k + 1) / subtreePartition k n θ φ₁ (diskFinset k 0)) :=
    ENNReal.continuous_ofReal.comp ((φ₁.continuous.pow (k + 1)).div_const _)
  have hcont_rhs :
      Continuous fun t : Spin ↦
        ENNReal.ofReal ((φ₂ t) ^ (k + 1) / subtreePartition k n θ φ₂ (diskFinset k 0)) :=
    ENNReal.continuous_ofReal.comp ((φ₂.continuous.pow (k + 1)).div_const _)
  have hfun_eq := (hcont_lhs.ae_eq_iff_eq spinPrior hcont_rhs).mp hae
  let Z₁ := subtreePartition k n θ φ₁ (diskFinset k 0)
  let Z₂ := subtreePartition k n θ φ₂ (diskFinset k 0)
  have hZ₁_pos : 0 < Z₁ := subtreePartition_pos hθ0 hθ1 hφ₁_pos k (diskFinset k 0)
  have hZ₂_pos : 0 < Z₂ := subtreePartition_pos hθ0 hθ1 hφ₂_pos k (diskFinset k 0)
  let c : ℝ := (Z₁ / Z₂) ^ (((k + 1 : ℝ))⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hZ₁_pos hZ₂_pos) _
  have hc_pow : c ^ (k + 1) = Z₁ / Z₂ := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show c ^ (k + 1) = ((Z₁ / Z₂) ^ (((k + 1 : ℝ))⁻¹)) ^ (k + 1) from rfl,
      ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hZ₁_pos hZ₂_pos).le, hcast,
      inv_mul_cancel₀ hne, Real.rpow_one]
  have hscale : ∀ t : Spin, φ₁ t = c * φ₂ t := by
    intro t
    have hdiv_eq : (φ₁ t) ^ (k + 1) / Z₁ = (φ₂ t) ^ (k + 1) / Z₂ :=
      (ENNReal.ofReal_eq_ofReal_iff
        (div_nonneg (pow_pos (hφ₁_pos t) _).le hZ₁_pos.le)
        (div_nonneg (pow_pos (hφ₂_pos t) _).le hZ₂_pos.le)).mp (congrFun hfun_eq t)
    have hpow_eq : (φ₁ t) ^ (k + 1) = (c * φ₂ t) ^ (k + 1) := by
      rw [mul_pow, hc_pow]
      field_simp [hZ₁_pos.ne', hZ₂_pos.ne'] at hdiv_eq ⊢
      linarith
    exact (pow_left_inj₀ (hφ₁_pos t).le (mul_pos hc_pos (hφ₂_pos t)).le
      (Nat.succ_ne_zero k)).mp hpow_eq
  have hH_scale : ∀ t : Spin, hammersteinOp k n θ φ₁ t = c ^ k * hammersteinOp k n θ φ₂ t := by
    intro t
    simp_rw [hammersteinOp_apply, hscale, mul_pow, mul_left_comm (hammersteinKernel n θ t.1 _),
      integral_const_mul]
  let t₀ : Spin := ⟨0, by norm_num⟩
  have hck : c * φ₂ t₀ = c ^ k * φ₂ t₀ := by
    calc c * φ₂ t₀ = φ₁ t₀ := (hscale t₀).symm
      _ = hammersteinOp k n θ φ₁ t₀ := by rw [hφ₁_fix]
      _ = c ^ k * hammersteinOp k n θ φ₂ t₀ := hH_scale t₀
      _ = c ^ k * φ₂ t₀ := by rw [hφ₂_fix]
  have hc_pow_eq : c ^ 1 = c ^ k := by
    simpa [pow_one] using mul_right_cancel₀ (hφ₂_pos t₀).ne' hck
  have hck_sub : c ^ (k - 1) = 1 := by
    have hk_split : k = 1 + (k - 1) := by omega
    have h1 : c * 1 = c * c ^ (k - 1) := by
      calc c * 1 = c ^ 1 := by ring
        _ = c ^ k := hc_pow_eq
        _ = c ^ (1 + (k - 1)) := by rw [← hk_split]
        _ = c * c ^ (k - 1) := by rw [pow_add, pow_one]
    exact mul_left_cancel₀ hc_pos.ne' h1.symm
  have hc_one : c = 1 :=
    (pow_eq_one_iff_of_nonneg hc_pos.le (by omega : k - 1 ≠ 0)).mp hck_sub
  ext t
  rw [hscale t, hc_one, one_mul]

private lemma hammersteinOp_pos_of_pos {k n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {ψ : C(Spin, ℝ)} (hψ_pos : ∀ t : Spin, 0 < ψ t) (t : Spin) :
    0 < hammersteinOp k n θ ψ t := by
  rw [hammersteinOp_apply, integral_pos_iff_support_of_nonneg]
  · have hsupp :
        Function.support (fun u : Spin ↦ hammersteinKernel n θ t.1 u.1 * (ψ u) ^ k) =
          Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (mul_pos (hammersteinKernel_pos n hθ0 hθ1 t.2 u.2)
        (pow_pos (hψ_pos u) _)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  · intro u
    exact mul_nonneg (hammersteinKernel_pos n hθ0 hθ1 t.2 u.2).le (pow_pos (hψ_pos u) _).le
  · have hcont : Continuous fun u : Spin ↦ hammersteinKernel n θ t.1 u.1 * (ψ u) ^ k := by
      have h1 : Continuous fun u : Spin ↦ (4 : ℝ) * ((t : ℝ) - 1 / 2) * ((u : ℝ) - 1 / 2) :=
        continuous_const.mul (continuous_subtype_val.sub continuous_const)
      exact (continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))).mul
        (ψ.continuous.pow k)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma diskFinset_one_root_rnDeriv_eq {k n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {ψ : C(Spin, ℝ)} (hψ_pos : ∀ t : Spin, 0 < ψ t) :
    let e_root : (diskFinset k 1 → Spin) → Spin := fun σ ↦ σ ⟨rootVertex k, by simp⟩
    ((boundaryLawDiskMeasure k n θ ψ 1).map e_root).rnDeriv spinPrior =ᵐ[spinPrior]
      fun t : Spin ↦
        ENNReal.ofReal ((hammersteinOp k n θ ψ t) ^ (k + 1) /
          subtreePartition k n θ ψ (diskFinset k 1)) := by
  classical
  intro e_root
  let S₀ := successorsFinset k (rootVertex k)
  let V₀ := diskFinset k 0
  let V₁ := diskFinset k 1
  have hV₁_eq : V₁ = V₀ ∪ S₀ := by
    ext y
    simp only [V₁, V₀, S₀, mem_diskFinset_iff, Finset.mem_union, diskFinset_zero,
      Finset.mem_singleton, mem_successorsFinset_iff, SimpleGraph.dist_self, zero_add]
    constructor
    · intro hy
      rcases Nat.of_le_succ hy with h0 | h1
      · exact Or.inl ((isTree_cayleyTree k).connected.dist_eq_zero_iff.mp
          (Nat.eq_zero_of_le_zero h0)).symm
      · exact Or.inr ⟨SimpleGraph.dist_eq_one_iff_adj.mp h1, h1⟩
    · rintro (rfl | ⟨_, h1⟩)
      · rw [SimpleGraph.dist_self]
        exact Nat.zero_le 1
      · omega
  have hdisj : Disjoint V₀ S₀ := by
    rw [Finset.disjoint_left]
    intro y hy₀ hyS
    simp only [V₀, diskFinset_zero, Finset.mem_singleton] at hy₀
    subst hy₀
    exact (cayleyTree k).irrefl ((mem_successorsFinset_iff k _ _).mp hyS).1
  have hweight_V₁ :
      ∀ σ₁ : V₁ → Spin,
        subtreeWeight k n θ ψ V₁ σ₁ =
          ∏ y ∈ S₀.attach,
            (hammersteinKernel n θ (σ₁ ⟨rootVertex k, by simp [V₁]⟩).1
                (σ₁ ⟨y.1, by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2⟩).1 *
              (ψ (σ₁ ⟨y.1, by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2⟩)) ^ k) := by
    intro σ₁
    have hedge_part :
        internalEdgeFinset k V₁ =
          S₀.image (fun y ↦ (rootVertex k, y)) ∪ S₀.image (fun y ↦ (y, rootVertex k)) := by
      ext ⟨a, b⟩
      simp only [mem_internalEdgeFinset_iff, hV₁_eq, V₀, diskFinset_zero, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | haS, rfl | hbS, hab⟩
        · exact absurd hab (cayleyTree k).irrefl
        · exact Or.inl ⟨b, hbS, rfl, rfl⟩
        · exact Or.inr ⟨a, haS, rfl, rfl⟩
        · have ha_d := ((mem_successorsFinset_iff k _ _).mp haS).2
          have hb_d := ((mem_successorsFinset_iff k _ _).mp hbS).2
          have hcases := SimpleGraph.adj_involutionCayleyTree_wordLen_cases (α := Fin (k + 1)) hab
          rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen, ha_d, hb_d] at hcases
          omega
      · rintro (⟨y, hyS, rfl, rfl⟩ | ⟨y, hyS, rfl, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inr hyS, ((mem_successorsFinset_iff k _ _).mp hyS).1⟩
        · exact ⟨Or.inr hyS, Or.inl rfl, ((mem_successorsFinset_iff k _ _).mp hyS).1.symm⟩
    have hedge_disj :
        Disjoint (S₀.image (fun y ↦ (rootVertex k, y)))
          (S₀.image (fun y ↦ (y, rootVertex k))) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨y₂, _, h2⟩
      have hy₁_eq : y₁ = rootVertex k := (Prod.mk.inj h2).2.symm
      rw [hy₁_eq] at hy₁
      exact (cayleyTree k).irrefl ((mem_successorsFinset_iff k _ _).mp hy₁).1
    let fE : CayleyVertex k × CayleyVertex k → ℝ := fun e ↦
      if he : e.1 ∈ V₁ ∧ e.2 ∈ V₁ then
        Real.exp ((1 / 2 : ℝ) * interactionPotential n θ (σ₁ ⟨e.1, he.1⟩) (σ₁ ⟨e.2, he.2⟩))
      else 1
    have h_att_E :
        (∏ e ∈ (internalEdgeFinset k V₁).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (σ₁ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (σ₁ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) =
          ∏ e ∈ internalEdgeFinset k V₁, fE e := by
      rw [← Finset.prod_attach (internalEdgeFinset k V₁) fE]
      exact Finset.prod_congr rfl fun e _ ↦ by
        simp only [fE, (mem_internalEdgeFinset_iff.mp e.2).1,
          (mem_internalEdgeFinset_iff.mp e.2).2.1, and_self, ↓reduceDIte]
    have hprod_e :
        (∏ e ∈ (internalEdgeFinset k V₁).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (σ₁ ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
              (σ₁ ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) =
          ∏ y ∈ S₀.attach,
            hammersteinKernel n θ (σ₁ ⟨rootVertex k, by simp [V₁]⟩).1
              (σ₁ ⟨y.1, by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2⟩).1 := by
      rw [h_att_E, hedge_part, Finset.prod_union hedge_disj,
        Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
        Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
        ← Finset.prod_mul_distrib,
        ← Finset.prod_attach S₀ (fun y ↦ fE (rootVertex k, y) * fE (y, rootVertex k))]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hr_mem : rootVertex k ∈ V₁ := by simp [V₁]
      have hy_mem : y.1 ∈ V₁ := by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2
      simp only [fE, hr_mem, hy_mem, and_self, ↓reduceDIte, ← Real.exp_add]
      have hsymm :
          interactionPotential n θ (σ₁ ⟨y.1, hy_mem⟩) (σ₁ ⟨rootVertex k, hr_mem⟩) =
            interactionPotential n θ (σ₁ ⟨rootVertex k, hr_mem⟩) (σ₁ ⟨y.1, hy_mem⟩) := by
        simp only [interactionPotential_def]
        ring_nf
      rw [hsymm, ← add_mul]
      norm_num
      exact exp_interactionPotential n hθ0 hθ1 _ _
    let fV : CayleyVertex k → ℝ := fun x ↦
      if hx : x ∈ V₁ then (ψ (σ₁ ⟨x, hx⟩)) ^ boundaryExp k V₁ x else 1
    have h_att_V₁ :
        (∏ x ∈ V₁.attach, (ψ (σ₁ x)) ^ boundaryExp k V₁ x.1) = ∏ x ∈ V₁, fV x := by
      rw [← Finset.prod_attach V₁ fV]
      exact Finset.prod_congr rfl fun x _ ↦ by simp [fV, x.2]
    have hprod_v :
        (∏ x ∈ V₁.attach, (ψ (σ₁ x)) ^ boundaryExp k V₁ x.1) =
          ∏ y ∈ S₀.attach,
            (ψ (σ₁ ⟨y.1, by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2⟩)) ^ k := by
      rw [h_att_V₁, show (∏ x ∈ V₁, fV x) = ∏ x ∈ V₀ ∪ S₀, fV x by rw [hV₁_eq],
        Finset.prod_union hdisj, ← Finset.prod_attach S₀ fV]
      have h0 : (∏ x ∈ V₀, fV x) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        simp only [V₀, diskFinset_zero, Finset.mem_singleton] at hx
        subst hx
        have hr_mem : rootVertex k ∈ diskFinset k 1 := by simp
        simp only [fV, V₁, hr_mem, ↓reduceDIte, boundaryExp_diskFinset_eq k 1 hr_mem]
        simp
      rw [h0, one_mul]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hy_mem : y.1 ∈ diskFinset k 1 := by
        change y.1 ∈ V₁; rw [hV₁_eq]; exact Finset.mem_union_right _ y.2
      have hy_dist : (cayleyTree k).dist (rootVertex k) y.1 = 1 := by
        simpa using ((mem_successorsFinset_iff k _ _).mp y.2).2
      have hy_ne : y.1 ≠ rootVertex k := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hy_dist
        omega
      simp only [fV, V₁, hy_mem, ↓reduceDIte, boundaryExp_diskFinset_eq k 1 hy_mem,
        hy_dist, ↓reduceIte, card_successorsFinset_of_ne_root k hy_ne]
    rw [subtreeWeight_def, hprod_e, hprod_v, ← Finset.prod_mul_distrib]
  let e_union' : (V₁ → Spin) ≃ᵐ ((V₀ ∪ S₀ : Finset (CayleyVertex k)) → Spin) :=
    MeasurableEquiv.piCongrLeft (fun _ : (V₀ ∪ S₀ : Finset (CayleyVertex k)) ↦ Spin)
      (finsetSubtypeEquiv hV₁_eq)
  let e_split : (V₁ → Spin) ≃ᵐ Spin × (S₀ → Spin) :=
    (e_union'.trans (splitVolEquiv hdisj)).trans
      ((diskZeroEquiv k).prodCongr (MeasurableEquiv.refl (S₀ → Spin)))
  have hmp_split : MeasurePreserving e_split (volPrior k V₁) (spinPrior.prod (volPrior k S₀)) :=
    ((MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ spinPrior)
      (finsetSubtypeEquiv hV₁_eq)).trans
      (measurePreserving_splitVolEquiv hdisj)).trans
      ((measurePreserving_diskZeroEquiv k).prod (MeasurePreserving.id _))
  have h_root_eq : ∀ σ₁ : V₁ → Spin, (e_split σ₁).1 = e_root σ₁ := fun σ₁ ↦ by
    change diskZeroEquiv k (splitVolEquiv hdisj (e_union' σ₁)).1 = e_root σ₁
    rw [splitVolEquiv_fst]
    rfl
  have h_weight_split :
      ∀ p : Spin × (S₀ → Spin),
        subtreeWeight k n θ ψ V₁ (e_split.symm p) =
          ∏ y : S₀, (hammersteinKernel n θ p.1.1 (p.2 y).1 * (ψ (p.2 y)) ^ k) := by
    intro p
    rw [hweight_V₁]
    have hp1 : (e_split.symm p) ⟨rootVertex k, by simp [V₁]⟩ = p.1 := by
      have := h_root_eq (e_split.symm p)
      rw [e_split.apply_symm_apply] at this
      exact this.symm
    have hp2 :
        ∀ y : S₀,
          (e_split.symm p) ⟨y.1, by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2⟩ =
            p.2 y := by
      intro y
      have h_snd : (e_split (e_split.symm p)).2 y = p.2 y := by rw [e_split.apply_symm_apply]
      have h_snd' : (e_split (e_split.symm p)).2 y =
          (e_split.symm p) ⟨y.1, by rw [hV₁_eq]; exact Finset.mem_union_right _ y.2⟩ := by
        change (splitVolEquiv hdisj (e_union' (e_split.symm p))).2 y = _
        rw [splitVolEquiv_snd]
        rfl
      exact h_snd'.symm.trans h_snd
    rw [← Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [hp1, hp2 y]
  have h_fubini_prod :
      ∀ t : Spin,
        (∫ η : S₀ → Spin,
          (∏ y : S₀, (hammersteinKernel n θ t.1 (η y).1 * (ψ (η y)) ^ k)) ∂volPrior k S₀) =
          (hammersteinOp k n θ ψ t) ^ (k + 1) := by
    intro t
    have h_fintype :=
      MeasureTheory.integral_fintype_prod_eq_prod (ι := S₀) (E := fun _ : S₀ ↦ Spin)
        (μ := fun _ : S₀ ↦ spinPrior)
        (fun (_ : S₀) (u : Spin) ↦ hammersteinKernel n θ t.1 u.1 * (ψ u) ^ k)
    rw [volPrior_def, h_fintype]
    simp_rw [← hammersteinOp_apply]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_successorsFinset_root k]
  have hZ_eq :
      subtreePartition k n θ ψ V₁ =
        ∫ t : Spin, Real.exp (-(1 * -Real.log ((hammersteinOp k n θ ψ t) ^ (k + 1))))
          ∂spinPrior := by
    have hint_p :
        Integrable (fun p : Spin × (S₀ → Spin) ↦ subtreeWeight k n θ ψ V₁ (e_split.symm p))
          (spinPrior.prod (volPrior k S₀)) :=
      (hmp_split.symm.integrable_comp_emb e_split.symm.measurableEmbedding).mpr
        (integrable_subtreeWeight k n hθ0 hθ1 ψ V₁)
    rw [subtreePartition_def, ← hmp_split.symm.integral_comp' (subtreeWeight k n θ ψ V₁),
      MeasureTheory.integral_prod _ hint_p]
    simp_rw [h_weight_split, h_fubini_prod]
    exact integral_congr_ae (.of_forall fun t ↦ by
      dsimp only
      rw [one_mul, neg_neg,
        Real.exp_log (pow_pos (hammersteinOp_pos_of_pos hθ0 hθ1 hψ_pos t) _)])
  have hmap_eq :
      (boundaryLawDiskMeasure k n θ ψ 1).map e_root =
        MeasureTheory.gibbsMeasure spinPrior 1
          (fun t : Spin ↦ -Real.log ((hammersteinOp k n θ ψ t) ^ (k + 1))) := by
    ext S hS
    have he_root_meas : Measurable e_root := measurable_pi_apply _
    rw [Measure.map_apply he_root_meas hS,
      boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hψ_pos k 1, subtreeGibbsMeasure_def,
      MeasureTheory.gibbsMeasure_apply' _ _ _ (hS.preimage he_root_meas),
      MeasureTheory.gibbsMeasure_apply' _ _ _ hS,
      gibbsPartition_subtreeGibbsMeasure hψ_pos, MeasureTheory.gibbsPartition_def, ← hZ_eq]
    have hpre : e_root ⁻¹' S = e_split ⁻¹' (S ×ˢ Set.univ) := by
      ext σ₁
      simp [h_root_eq]
    have hdens_p :
        Measurable fun p : Spin × (S₀ → Spin) ↦
          ENNReal.ofReal
            (Real.exp (-(1 * -Real.log (subtreeWeight k n θ ψ V₁ (e_split.symm p)))) /
              subtreePartition k n θ ψ V₁) :=
      ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp
          ((measurable_const.mul ((Real.measurable_log.comp
            ((continuous_subtreeWeight k n hθ0 hθ1 ψ V₁).measurable.comp
              e_split.symm.measurable)).neg)).neg)).div_const _)
    have hmap_lint :
        (∫⁻ σ₁ in e_split ⁻¹' (S ×ˢ Set.univ),
            ENNReal.ofReal (Real.exp (-(1 * -Real.log (subtreeWeight k n θ ψ V₁ σ₁))) /
              subtreePartition k n θ ψ V₁) ∂volPrior k V₁) =
          ∫⁻ p in S ×ˢ Set.univ,
            ENNReal.ofReal
              (Real.exp (-(1 * -Real.log (subtreeWeight k n θ ψ V₁ (e_split.symm p)))) /
                subtreePartition k n θ ψ V₁) ∂(spinPrior.prod (volPrior k S₀)) := by
      rw [← hmp_split.map_eq, MeasureTheory.setLIntegral_map (hS.prod MeasurableSet.univ)
        hdens_p e_split.measurable]
      refine setLIntegral_congr_fun
        ((hS.prod MeasurableSet.univ).preimage e_split.measurable) fun σ₁ _ ↦ ?_
      simp
    rw [hpre, hmap_lint, ← MeasureTheory.Measure.prod_restrict, Measure.restrict_univ,
      MeasureTheory.lintegral_prod _ hdens_p.aemeasurable]
    refine setLIntegral_congr_fun hS fun t _ ↦ ?_
    have hZ_pos : 0 < subtreePartition k n θ ψ V₁ := subtreePartition_pos hθ0 hθ1 hψ_pos k V₁
    have h_ae :
        (fun η : S₀ → Spin ↦
          ENNReal.ofReal
            (Real.exp
                (-(1 * -Real.log (subtreeWeight k n θ ψ V₁ (e_split.symm (t, η))))) /
              subtreePartition k n θ ψ V₁)) =
        fun η : S₀ → Spin ↦
          ENNReal.ofReal (subtreeWeight k n θ ψ V₁ (e_split.symm (t, η)) /
            subtreePartition k n θ ψ V₁) := by
      funext η
      rw [exp_neg_log_subtreeWeight hψ_pos]
    have hint_slice :
        Integrable (fun η : S₀ → Spin ↦
          subtreeWeight k n θ ψ V₁ (e_split.symm (t, η)) / subtreePartition k n θ ψ V₁)
          (volPrior k S₀) := by
      have hcont_t : Continuous fun η : S₀ → Spin ↦
          subtreeWeight k n θ ψ V₁ (e_split.symm (t, η)) / subtreePartition k n θ ψ V₁ := by
        have hfun : (fun η : S₀ → Spin ↦
            subtreeWeight k n θ ψ V₁ (e_split.symm (t, η)) / subtreePartition k n θ ψ V₁) =
            fun η : S₀ → Spin ↦
              (∏ y : S₀, (hammersteinKernel n θ t.1 (η y).1 * (ψ (η y)) ^ k)) /
                subtreePartition k n θ ψ V₁ := by
          funext η
          rw [h_weight_split]
        rw [hfun]
        refine (continuous_finset_prod' Finset.univ _ fun y _ ↦ ?_).div_const _
        have h1 :
            Continuous fun η : S₀ → Spin ↦
              (4 : ℝ) * ((t : ℝ) - 1 / 2) * ((η y : ℝ) - 1 / 2) :=
          continuous_const.mul ((continuous_subtype_val.comp (continuous_apply y)).sub
            continuous_const)
        exact (continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))).mul
          ((ψ.continuous.comp (continuous_apply y)).pow k)
      exact hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [h_ae, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_slice
      (.of_forall fun η ↦ div_nonneg (subtreeWeight_pos hψ_pos _ _ _).le hZ_pos.le),
      integral_div]
    simp_rw [h_weight_split]
    rw [h_fubini_prod, one_mul, neg_neg,
      Real.exp_log (pow_pos (hammersteinOp_pos_of_pos hθ0 hθ1 hψ_pos t) _)]
  rw [hmap_eq]
  filter_upwards [MeasureTheory.rnDeriv_gibbsMeasure_self spinPrior 1
    (fun t : Spin ↦ -Real.log ((hammersteinOp k n θ ψ t) ^ (k + 1)))] with t ht
  rw [ht, MeasureTheory.gibbsPartition_def, ← hZ_eq, one_mul, neg_neg,
    Real.exp_log (pow_pos (hammersteinOp_pos_of_pos hθ0 hθ1 hψ_pos t) _)]

/-- **Surjectivity of the boundary-law correspondence**: every translation-invariant splitting
Gibbs measure $\mu$ on $\Gamma^k$ ($k \ge 2$, $0 \le \theta < 1$) is represented as
$\mu = \mu_\varphi$ for a positive fixed point $\varphi \in C^+[0,1]$ of $H_k$. -/
theorem exists_positiveFixedPoint_of_isTranslationInvariantSplittingGibbsMeasure {k n : ℕ}
    (hk : 2 ≤ k) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {μ : Measure (Config k)}
    (hμ : IsTranslationInvariantSplittingGibbsMeasure k n θ μ) :
    ∃ φ : C(Spin, ℝ), IsPositiveHammersteinFixedPoint k n θ φ ∧
      μ = splittingGibbsMeasureOfBoundaryLaw k n θ φ := by
  classical
  obtain ⟨_, _, ψ, hψ_pos, hψ_disk⟩ :=
    (isTranslationInvariantSplittingGibbsMeasure_iff k n θ μ).mp hμ
  have hψ_eq :
      ∀ m : ℕ, μ.map (diskFinset k m).restrict = boundaryLawDiskMeasure k n θ ψ m := fun m ↦ by
    rw [hψ_disk m, boundaryLawDiskMeasure_def]
  have hcons01 :
      (boundaryLawDiskMeasure k n θ ψ 1).map
        (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (Nat.zero_le 1))) =
        boundaryLawDiskMeasure k n θ ψ 0 := by
    rw [← hψ_eq 1, ← hψ_eq 0,
      Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _),
      Finset.restrict₂_comp_restrict]
  let e_root : (diskFinset k 1 → Spin) → Spin := fun σ ↦ σ ⟨rootVertex k, by simp⟩
  have hcomp_root :
      (diskZeroEquiv k) ∘
        (Finset.restrict₂ (π := fun _ ↦ Spin) (diskFinset_mono k (Nat.zero_le 1))) = e_root := by
    funext σ
    rfl
  have hmap_root :
      (boundaryLawDiskMeasure k n θ ψ 1).map e_root =
        (boundaryLawDiskMeasure k n θ ψ 0).map (diskZeroEquiv k) := by
    rw [← hcomp_root,
      ← Measure.map_map (diskZeroEquiv k).measurable (Finset.measurable_restrict₂ _), hcons01]
  have hae :
      (fun t : Spin ↦
          ENNReal.ofReal ((hammersteinOp k n θ ψ t) ^ (k + 1) /
            subtreePartition k n θ ψ (diskFinset k 1))) =ᵐ[spinPrior]
        fun t : Spin ↦
          ENNReal.ofReal ((ψ t) ^ (k + 1) / subtreePartition k n θ ψ (diskFinset k 0)) :=
    (diskFinset_one_root_rnDeriv_eq hθ0 hθ1 hψ_pos).symm.trans
      ((congrArg (fun ν ↦ ν.rnDeriv spinPrior) hmap_root).eventuallyEq.trans
        (diskFinset_zero_rnDeriv_eq hψ_pos k))
  have : spinPrior.IsOpenPosMeasure := isOpenPosMeasure_spinPrior
  have hcont_lhs :
      Continuous fun t : Spin ↦
        ENNReal.ofReal ((hammersteinOp k n θ ψ t) ^ (k + 1) /
          subtreePartition k n θ ψ (diskFinset k 1)) :=
    ENNReal.continuous_ofReal.comp
      (((hammersteinOp k n θ ψ).continuous.pow (k + 1)).div_const _)
  have hcont_rhs :
      Continuous fun t : Spin ↦
        ENNReal.ofReal ((ψ t) ^ (k + 1) / subtreePartition k n θ ψ (diskFinset k 0)) :=
    ENNReal.continuous_ofReal.comp ((ψ.continuous.pow (k + 1)).div_const _)
  have hfun_eq := (hcont_lhs.ae_eq_iff_eq spinPrior hcont_rhs).mp hae
  let Z₁ := subtreePartition k n θ ψ (diskFinset k 1)
  let Z₀ := subtreePartition k n θ ψ (diskFinset k 0)
  have hZ₁_pos : 0 < Z₁ := subtreePartition_pos hθ0 hθ1 hψ_pos k (diskFinset k 1)
  have hZ₀_pos : 0 < Z₀ := subtreePartition_pos hθ0 hθ1 hψ_pos k (diskFinset k 0)
  let c : ℝ := (Z₁ / Z₀) ^ (((k + 1 : ℝ))⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hZ₁_pos hZ₀_pos) _
  have hc_pow : c ^ (k + 1) = Z₁ / Z₀ := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show c ^ (k + 1) = ((Z₁ / Z₀) ^ (((k + 1 : ℝ))⁻¹)) ^ (k + 1) from rfl,
      ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hZ₁_pos hZ₀_pos).le, hcast,
      inv_mul_cancel₀ hne, Real.rpow_one]
  have hH_scale : ∀ t : Spin, hammersteinOp k n θ ψ t = c * ψ t := by
    intro t
    have hdiv_eq : (hammersteinOp k n θ ψ t) ^ (k + 1) / Z₁ = (ψ t) ^ (k + 1) / Z₀ :=
      (ENNReal.ofReal_eq_ofReal_iff
        (div_nonneg (pow_pos (hammersteinOp_pos_of_pos hθ0 hθ1 hψ_pos t) _).le hZ₁_pos.le)
        (div_nonneg (pow_pos (hψ_pos t) _).le hZ₀_pos.le)).mp (congrFun hfun_eq t)
    have hpow_eq : (hammersteinOp k n θ ψ t) ^ (k + 1) = (c * ψ t) ^ (k + 1) := by
      rw [mul_pow, hc_pow]
      field_simp [hZ₁_pos.ne', hZ₀_pos.ne'] at hdiv_eq ⊢
      linarith
    exact (pow_left_inj₀ (hammersteinOp_pos_of_pos hθ0 hθ1 hψ_pos t).le
      (mul_pos hc_pos (hψ_pos t)).le (Nat.succ_ne_zero k)).mp hpow_eq
  let α : ℝ := (c ^ (((k : ℝ) - 1)⁻¹))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.rpow_pos_of_pos hc_pos _)
  have hα_pow : α ^ k * c = α := by
    have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hα_sub : α ^ (k - 1) = c⁻¹ := by
      rw [show α ^ (k - 1) = ((c ^ (((k : ℝ) - 1)⁻¹))⁻¹) ^ (k - 1) from rfl,
        inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le, hcast_sub,
        inv_mul_cancel₀ hk_sub_pos.ne', Real.rpow_one]
    have hk_split : k = (k - 1) + 1 := by omega
    calc α ^ k * c = α ^ ((k - 1) + 1) * c := by rw [← hk_split]
      _ = α ^ (k - 1) * α * c := by ring
      _ = c⁻¹ * α * c := by rw [hα_sub]
      _ = α := by field_simp [hc_pos.ne']
  let φ : C(Spin, ℝ) := α • ψ
  have hφ_pos : ∀ t : Spin, 0 < φ t := fun t ↦ mul_pos hα_pos (hψ_pos t)
  have hφ_fix : hammersteinOp k n θ φ = φ := by
    ext t
    simp only [φ, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hammersteinOp_apply,
      mul_pow, mul_left_comm (hammersteinKernel n θ t.1 _), integral_const_mul]
    rw [← hammersteinOp_apply, hH_scale t]
    calc α ^ k * (c * ψ t) = (α ^ k * c) * ψ t := by ring
      _ = α * ψ t := by rw [hα_pow]
  have hφ : IsPositiveHammersteinFixedPoint k n θ φ :=
    (isPositiveHammersteinFixedPoint_iff k n θ φ).mpr ⟨hφ_pos, hφ_fix⟩
  refine ⟨φ, hφ, ?_⟩
  have hdisk_eq :
      ∀ m : ℕ, boundaryLawDiskMeasure k n θ φ m = boundaryLawDiskMeasure k n θ ψ m := by
    intro m
    let W := ((diskFinset k m).filter
      (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach
    let c_const : ℝ := -(∑ x ∈ W, ((successorsFinset k x.1).card : ℝ) * Real.log α)
    have h_ham :
        (fun σ_in : diskFinset k m → Spin ↦
          -(∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
              (1 / 2 : ℝ) * interactionPotential n θ
                (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
                (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) -
            ∑ x ∈ W,
              ((successorsFinset k x.1).card : ℝ) *
                Real.log (φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩))) =
          fun σ_in ↦
            (-(∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
                (1 / 2 : ℝ) * interactionPotential n θ
                  (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
                  (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) -
              ∑ x ∈ W,
                ((successorsFinset k x.1).card : ℝ) *
                  Real.log (ψ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩))) + c_const := by
      funext σ_in
      have hlog_mul :
          ∀ x ∈ W,
            ((successorsFinset k x.1).card : ℝ) *
              Real.log (φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)) =
            ((successorsFinset k x.1).card : ℝ) *
              Real.log (ψ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)) +
            ((successorsFinset k x.1).card : ℝ) * Real.log α := fun x _ ↦ by
        have hφ_eq : φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) =
            α * ψ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) := rfl
        rw [hφ_eq, Real.log_mul hα_pos.ne' (hψ_pos _).ne']
        ring
      rw [Finset.sum_congr rfl hlog_mul, Finset.sum_add_distrib]
      simp only [c_const]
      ring
    rw [boundaryLawDiskMeasure_def, boundaryLawDiskMeasure_def]
    change MeasureTheory.gibbsMeasure (volPrior k (diskFinset k m)) 1 _ =
      MeasureTheory.gibbsMeasure (volPrior k (diskFinset k m)) 1 _
    rw [h_ham, MeasureTheory.gibbsMeasure_add_const]
  exact eq_splittingGibbsMeasureOfBoundaryLaw_of_map_diskFinset hθ0 hθ1 hφ
    (fun m ↦ by rw [hψ_eq m, ← hdisk_eq m])

end SplittingGibbsBijection

end Papers.arxiv_1803_02867

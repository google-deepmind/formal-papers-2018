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

public import Papers.arxiv_1811_01170.SeparableNuclearMorphisms

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Hilbert–Schmidt `H`-Supports in `L²(X, μ)` and Support Vector Fields (Section 4.5)

Formalization of the Hilbert–Schmidt `H`-support characterization (`\label{tCRT23}`), the support
vector field representation, and the nuclearity part of Theorem `\label{thMX1}` from Section 4.5
of Anar Dosi, *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170v1`). See
`Papers.«arxiv-1811.01170».MaximalSupportSeparability` for the separability characterization,
counterexample in `dim H = 3`, `ℓ²` trigonometric example, and Corollary `\label{corCHe2}`.

## Main declarations

* `Papers.«arxiv-1811.01170».IsHilbertSchmidtHSupportInL2`: Hilbert–Schmidt `H`-supports in
  `L²(X, μ)` (`∑_{f ≠ i₀} ‖k_f‖₂² < ∞`).
* `Papers.«arxiv-1811.01170».tCRT23`: Theorem `\label{tCRT23}` (lines 3611–3735): for a
  Hilbert–Schmidt `H`-support `k` in `L²(X, μ)`, there exists `q ∈ I_μ(X)_+` such that
  `T_k ∘ ι + e ⊙ q` is a separable morphism.
* `Papers.«arxiv-1811.01170».supportVectorField`,
  `Papers.«arxiv-1811.01170».supportVectorField_ae_properties`: the `H_h^e`-valued vector field
  `g(t) = ∑'_{f ≠ i₀, k_f ≠ 0} k_f(t).re • b_f`, its a.e. norm bound `‖g(t)‖ ≤ 1`, and its Bochner
  integral representation `T v = (∫ v dμ) • e + ∫ v(t) g(t) dμ(t)`.
* `Papers.«arxiv-1811.01170».thMX1_nuclear_iff`,
  `Papers.«arxiv-1811.01170».thMX1_isNuclearMorphism`: nuclearity part of Theorem `\label{thMX1}`
  (lines 3737–3763).

## Source correspondence

* `main.tex`, Section 4.5 (lines 3607–3763).

## Formalization Notes

None (the literal separability characterization in `\label{thMX1}` and its `dim H = 3`
counterexample and sharp repair are in `Papers.«arxiv-1811.01170».MaximalSupportSeparability`).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory Set Filter Function
open scoped ComplexOrder ENNReal NNReal InnerProductSpace lp Matrix MatrixOrder Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 0. Shared Private Measure and Charge Helpers -/

section SharedHelpers
variable {X : Type*} [MeasurableSpace X]

private lemma integrable_continuous_smul [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure X} [IsFiniteMeasure μ] (v : C(X, ℂ)) {f : X → E}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hbd : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) :
    Integrable (fun t ↦ v t • f t) μ :=
  Integrable.of_bound (v.continuous.aestronglyMeasurable.smul hf) (‖v‖ * max C 0) <|
    hbd.mono fun t ht ↦ (norm_smul (v t) (f t)).le.trans <|
      mul_le_mul (v.norm_coe_le_norm t) (ht.trans (le_max_left _ _)) (norm_nonneg _)
        (norm_nonneg _)

private lemma norm_toDual_hermitian_smul_le [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : HermitianCharge X) (v : C(X, ℂ)) (w : E) :
    ‖toDualRadonEquiv (hermitianToRadon τ) v • w‖ ≤ ‖τ‖ * ‖v‖ * ‖w‖ :=
  (norm_smul _ _).le.trans <| mul_le_mul_of_nonneg_right (by
    simpa [(toDualRadonEquiv (X := X)).norm_map, hermitianToRadon.norm_map] using
      (toDualRadonEquiv (hermitianToRadon τ)).le_opNorm v) (norm_nonneg w)

private lemma indicatorCharge_norm_nonneg [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {A : Set X} (hA : MeasurableSet A) :
    let χ : Lp ℝ 1 μ := indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ)
    ‖withDensityHermitian μ χ‖ = μ.real A ∧ 0 ≤ (withDensityHermitian μ χ : SignedMeasure X) :=
  ⟨by rw [(withDensityHermitian μ).norm_map]; simp [norm_indicatorConstLp],
   withDensityHermitian_nonneg_of_ae_nonneg <| (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hA)
     (hμs := measure_ne_top _ _) (c := (1 : ℝ))).mono fun t ht ↦ by
       rw [ht]; by_cases h : t ∈ A <;> simp [h]⟩

private lemma indicatorCharge_eval [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Set X} (hA : MeasurableSet A) (v : C(X, ℂ)) (w : E) :
    toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ
      (indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ)))) v • w = ∫ t in A, v t • w ∂μ := by
  rw [toDualRadonEquiv_hermitianToRadon_withDensityHermitian, ← integral_smul_const,
    ← integral_indicator hA]
  refine integral_congr_ae <| (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hA)
    (hμs := measure_ne_top _ _) (c := (1 : ℝ))).mono fun t ht ↦ ?_
  change (v t * (((indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ) : X → ℝ) t) : ℂ)) • w = _
  rw [ht]; by_cases h : t ∈ A <;> simp [h]

private lemma simpleFunc_sum_apply {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (F : ι → SimpleFunc X E) (t : X) : (∑ f ∈ s, F f) t = ∑ f ∈ s, F f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end SharedHelpers

/-! ### 1. Hilbert–Schmidt `H`-Supports in `L²(X, μ)` and Theorem `tCRT23` (Lines 3607–3735) -/

section TheoremTCRT23
variable {X H ι : Type*} [MeasurableSpace X]

/-- A *Hilbert–Schmidt `H`-support in `L²(X, μ)`* is a unital `H`-support `k` in `(L²(X, μ), u)`
with `k i₀ = l2Unit μ` and `IsHSupportOfType 2 (l2Unit μ) i₀ k`, i.e., `∑_f ‖k_f‖₂² < ∞`
(lines 3607–3609). -/
def IsHilbertSchmidtHSupportInL2 (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι)
    (k : ι → Lp ℂ 2 μ) : Prop :=
  IsUnitalHSupportIn (l2Unit μ) i₀ k ∧ k i₀ = l2Unit μ ∧ IsHSupportOfType 2 (l2Unit μ) i₀ k

theorem isHilbertSchmidtHSupportInL2_def (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι)
    (k : ι → Lp ℂ 2 μ) :
    IsHilbertSchmidtHSupportInL2 μ i₀ k =
      (IsUnitalHSupportIn (l2Unit μ) i₀ k ∧ k i₀ = l2Unit μ ∧
        IsHSupportOfType 2 (l2Unit μ) i₀ k) := rfl

@[simp] theorem isHilbertSchmidtHSupportInL2_iff {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} :
    IsHilbertSchmidtHSupportInL2 μ i₀ k ↔
      IsUnitalHSupportIn (l2Unit μ) i₀ k ∧ k i₀ = l2Unit μ ∧
        IsHSupportOfType 2 (l2Unit μ) i₀ k := Iff.rfl

private lemma exists_real_simpleFunc_approx_lp {μ : Measure X} [IsFiniteMeasure μ]
    {w : Lp ℂ 2 μ} (hw : star w = w) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : SimpleFunc X ℝ,
      ‖w - (SimpleFunc.memLp_of_isFiniteMeasure (h.map Complex.ofReal) 2 μ).toLp _‖ ≤ ε := by
  have hre : MemLp (fun t ↦ ((w : X → ℂ) t).re) 2 μ := Complex.reCLM.comp_memLp' (Lp.memLp w)
  obtain ⟨h, hh_lt, _⟩ := hre.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨h, ?_⟩
  set hLp : Lp ℂ 2 μ := (SimpleFunc.memLp_of_isFiniteMeasure (h.map Complex.ofReal) 2 μ).toLp _
  have hae : (↑(w - hLp) : X → ℂ) =ᵐ[μ] fun t ↦ ((((w : X → ℂ) t).re - h t : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub w hLp,
      (SimpleFunc.memLp_of_isFiniteMeasure (h.map Complex.ofReal) 2 μ).coeFn_toLp,
      (lp_star_eq_iff_ae_im_eq_zero w).mp hw] with t hs hc hi
    rw [hs, Pi.sub_apply, hc, show (w : X → ℂ) t = (((w : X → ℂ) t).re : ℂ) from Complex.ext rfl hi]
    exact (Complex.ofReal_sub _ _).symm
  have heq : eLpNorm (fun t ↦ ((((w : X → ℂ) t).re - h t : ℝ) : ℂ)) 2 μ =
      eLpNorm ((fun t ↦ ((w : X → ℂ) t).re) - ⇑h) 2 μ :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hre.aestronglyMeasurable.sub h.aestronglyMeasurable))
      (hre.aestronglyMeasurable.sub h.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_real]; rfl)
  rw [Lp.norm_def, eLpNorm_congr_ae hae, heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh_lt.le).trans_eq (ENNReal.toReal_ofReal hε.le)

private lemma norm_sq_finset_sum_real_basis [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ f ∈ s, ((c f : ℝ) : ℂ) • b f‖ ^ 2 = ∑ f ∈ s, (c f) ^ 2 := by
  classical
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, map_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Finset.sum_eq_single f (fun g _ hgf ↦ by rw [hbo g f]; simp [hgf]) (fun h ↦ absurd hf h),
    hbo f f]; simp [sq]

private lemma simpleFunc_sum_fibers_eq_integral {μ : Measure X}
    [IsFiniteMeasure μ] (F : SimpleFunc X H) (φ : H → ℝ) :
    ∑ w ∈ F.range, φ w * μ.real (F ⁻¹' {w}) = ∫ t, φ (F t) ∂μ := by
  have hpart : (fun t ↦ φ (F t)) =
      fun t ↦ ∑ w ∈ F.range, Set.indicator (F ⁻¹' {w}) (fun _ ↦ φ w) t := funext fun t ↦ by
    rw [Finset.sum_eq_single (F t) (fun w _ hne ↦ by simp [Set.indicator_of_notMem, Ne.symm hne])
      (fun hn ↦ absurd (F.mem_range_self t) hn)]; simp
  rw [hpart, integral_finsetSum F.range fun w _ ↦
    (integrable_const _).indicator (F.measurableSet_fiber w)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [integral_indicator_const _ (F.measurableSet_fiber w), smul_eq_mul, mul_comm]

/-- **Theorem `\label{tCRT23}`** (lines 3611–3735): if `k` is a Hilbert–Schmidt `H`-support in
`L²(X, μ)` and `T = T_k ∘ ι : C(X, ℂ) →L[ℂ] H`, then there exists `q ∈ I_μ(X)_+` such that
`T + e ⊙ q` is a separable morphism into `(H, e)`. -/
theorem tCRT23 [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHilbertSchmidtHSupportInL2 μ i₀ k) :
    let T_k := supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.1.1
    let T : C(X, ℂ) →L[ℂ] H := T_k.comp (ContinuousMap.toLp 2 μ ℂ)
    ∃ q ∈ closedIdeal (measureToHermitian μ), 0 ≤ (q : SignedMeasure X) ∧
      IsSeparableContinuousMap e (T + rankOneContinuousMap e (hermitianToRadon q)) := by
  classical
  intro T_k T
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  choose lam hlam_i₀ hlam_tail using fun n : ℕ ↦ show ∃ lam : Finset ι, i₀ ∉ lam ∧
      ∀ t : Finset ι, i₀ ∉ t → Disjoint t lam → ∑ f ∈ t, ‖k f‖ ^ 2 ≤ (4 : ℝ)⁻¹ ^ (n + 2) by
    obtain ⟨s0, hs0⟩ := Metric.tendsto_atTop.mp (hk.2.2.2.subtype (· ≠ i₀)).hasSum
      ((4 : ℝ)⁻¹ ^ (n + 2)) (by positivity)
    refine ⟨s0.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun hm ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; x.2 hx, fun t hi₀_t hdisj ↦ ?_⟩
    let t' : Finset {f : ι // f ≠ i₀} := t.preimage Subtype.val Subtype.val_injective.injOn
    have hdisj' : Disjoint t' s0 := Finset.disjoint_left.mpr fun x hxt hxs ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_preimage.mp hxt) (Finset.mem_map.mpr ⟨x, hxs, rfl⟩)
    have h1 : |∑ a ∈ s0, ‖k a.1‖ ^ 2 - ∑' a : {f : ι // f ≠ i₀}, ‖k a.1‖ ^ 2| <
        (4 : ℝ)⁻¹ ^ (n + 2) := by simpa [Real.dist_eq] using hs0 s0 le_rfl
    have hle := (hk.2.2.2.subtype (· ≠ i₀)).sum_le_tsum (s0 ∪ t') fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_union hdisj'.symm, Finset.sum_preimage Subtype.val t Subtype.val_injective.injOn
      (fun f ↦ ‖k f‖ ^ 2) fun f hf hnr ↦ absurd ⟨⟨f, fun (eq : f = i₀) ↦ hi₀_t (eq ▸ hf)⟩, rfl⟩
        hnr] at hle
    linarith [(abs_lt.mp h1).1]
  choose h hh_zero hh_approx using fun (n : ℕ) (f : ι) ↦ show ∃ h : SimpleFunc X ℝ,
      (f ∉ lam n → h = 0) ∧ (f ∈ lam n →
        ‖k f - (SimpleFunc.memLp_of_isFiniteMeasure (h.map Complex.ofReal) 2 μ).toLp _‖ ≤
          (2 : ℝ)⁻¹ ^ (n + 2) / Real.sqrt ((lam n).card + 1)) by
    by_cases hf : f ∈ lam n
    · obtain ⟨h, hh⟩ := exists_real_simpleFunc_approx_lp (hk.1.1.star_eq f)
        (by positivity : 0 < (2 : ℝ)⁻¹ ^ (n + 2) / Real.sqrt ((lam n).card + 1))
      exact ⟨h, fun hn ↦ absurd hf hn, fun _ ↦ hh⟩
    · exact ⟨0, fun _ ↦ rfl, fun hm ↦ absurd hm hf⟩
  let hLp : ℕ → ι → Lp ℂ 2 μ := fun n f ↦
    (SimpleFunc.memLp_of_isFiniteMeasure ((h n f).map Complex.ofReal) 2 μ).toLp _
  have hhLp_zero : ∀ n f, f ∉ lam n → hLp n f = 0 := fun n f hf ↦ by
    ext1; filter_upwards [(SimpleFunc.memLp_of_isFiniteMeasure
      ((h n f).map Complex.ofReal) 2 μ).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with t h1 h2
    rw [h1, h2]; change ((h n f t : ℝ) : ℂ) = 0; rw [hh_zero n f hf]; simp
  have herr_fin : ∀ (n : ℕ) (s : Finset ι), i₀ ∉ s →
      ∑ f ∈ s, ‖k f - hLp n f‖ ^ 2 ≤ 2 * (4 : ℝ)⁻¹ ^ (n + 2) := fun n s hi₀_s ↦ by
    rw [← Finset.sdiff_union_inter s (lam n), Finset.sum_union (Finset.disjoint_sdiff_inter s _)]
    have hpos : (0 : ℝ) < ((lam n).card + 1 : ℝ) := by positivity
    have h1 : ∑ f ∈ s ∩ lam n, ‖k f - hLp n f‖ ^ 2 ≤ (4 : ℝ)⁻¹ ^ (n + 2) :=
      (Finset.sum_le_sum fun f hf ↦ (pow_le_pow_left₀ (norm_nonneg _)
        (hh_approx n f (Finset.mem_inter.mp hf).2) 2).trans_eq
        (by rw [div_pow, Real.sq_sqrt hpos.le, ← pow_mul, mul_comm (n + 2) 2, pow_mul]; norm_num)
        : ∑ f ∈ s ∩ lam n, _ ≤ ∑ _f ∈ s ∩ lam n, (4 : ℝ)⁻¹ ^ (n + 2) / ((lam n).card + 1 : ℝ)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', mul_comm ((s ∩ lam n).card : ℝ),
              mul_div_assoc]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one hpos).mpr <| by
              exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (Nat.le_succ _)))
    have h2 : ∑ f ∈ s \ lam n, ‖k f - hLp n f‖ ^ 2 ≤ (4 : ℝ)⁻¹ ^ (n + 2) := by
      rw [Finset.sum_congr rfl fun f hf ↦ by
        rw [hhLp_zero n f (Finset.mem_sdiff.mp hf).2, sub_zero]]
      exact hlam_tail n (s \ lam n) (fun hm ↦ hi₀_s (Finset.mem_sdiff.mp hm).1)
        Finset.sdiff_disjoint
    linarith
  let G : ℕ → SimpleFunc X H := fun n ↦ ∑ f ∈ lam n, (h n f).map (fun r : ℝ ↦ (r : ℂ) • b f)
  let D : ℕ → SimpleFunc X H := fun | 0 => G 0 | n + 1 => G (n + 1) - G n
  have hG_apply : ∀ n t, G n t = ∑ f ∈ lam n, ((h n f t : ℝ) : ℂ) • b f := fun n t ↦
    simpleFunc_sum_apply _ _ t
  have hG_perp : ∀ n t, G n t ∈ hilbertHermPerp e := fun n t ↦ by
    rw [hG_apply]; refine ⟨by simp [hb_star], by
      simp only [inner_sum, inner_smul_right]; refine Finset.sum_eq_zero fun f hf ↦ ?_
      rw [← hi₀, hbo i₀ f, ite_eq_right_iff.mpr fun (eq : i₀ = f) ↦ absurd (eq ▸ hf) (hlam_i₀ n),
        mul_zero]⟩
  have hD_perp : ∀ n t, D n t ∈ hilbertHermPerp e := fun n t ↦ by
    cases n with
    | zero => exact hG_perp 0 t
    | succ m => exact (hilbertHermPerp e).sub_mem (hG_perp (m + 1) t) (hG_perp m t)
  have hnorm_sq_diff : ∀ n : ℕ, ∫ t, ‖D (n + 1) t‖ ^ 2 ∂μ ≤ (4 : ℝ)⁻¹ ^ n := fun n ↦ by
    let s : Finset ι := lam (n + 1) ∪ lam n
    have hi₀_s : i₀ ∉ s := fun hm ↦ (Finset.mem_union.mp hm).elim (hlam_i₀ (n + 1)) (hlam_i₀ n)
    have hD_eq : ∀ t, D (n + 1) t = ∑ f ∈ s, ((h (n + 1) f t - h n f t : ℝ) : ℂ) • b f := fun t ↦ by
      have hsub : ∀ m, lam m ⊆ s → G m t = ∑ f ∈ s, ((h m f t : ℝ) : ℂ) • b f := fun m hs ↦
        (hG_apply m t).trans <| Finset.sum_subset hs fun f _ hn ↦ by rw [hh_zero m f hn]; simp
      change G (n + 1) t - G n t = _
      rw [hsub (n + 1) Finset.subset_union_left, hsub n Finset.subset_union_right,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul, Complex.ofReal_sub]
    have hint_sq : ∀ f ∈ s, Integrable (fun t ↦ (h (n + 1) f t - h n f t) ^ 2) μ := fun f _ ↦
      (((h (n + 1) f - h n f).map (· ^ 2)).integrable_of_isFiniteMeasure (μ := μ)).congr
        (ae_of_all _ fun _ ↦ rfl)
    rw [show (fun t ↦ ‖D (n + 1) t‖ ^ 2) = fun t ↦ ∑ f ∈ s, (h (n + 1) f t - h n f t) ^ 2 from
        funext fun t ↦ by rw [hD_eq t]; exact norm_sq_finset_sum_real_basis b s _,
      integral_finsetSum s hint_sq,
      Finset.sum_congr rfl fun f _ ↦ show ∫ t, (h (n + 1) f t - h n f t) ^ 2 ∂μ =
          ‖hLp (n + 1) f - hLp n f‖ ^ 2 by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hLp (n + 1) f) (hLp n f),
          (SimpleFunc.memLp_of_isFiniteMeasure ((h (n + 1) f).map Complex.ofReal) 2 μ).coeFn_toLp,
          (SimpleFunc.memLp_of_isFiniteMeasure ((h n f).map Complex.ofReal) 2 μ).coeFn_toLp]
          with t hsub h1 h2
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), hsub, Pi.sub_apply, h1, h2]
        change (h (n + 1) f t - h n f t) ^ 2 =
          ‖((h (n + 1) f t : ℝ) : ℂ) - ((h n f t : ℝ) : ℂ)‖ ^ 2
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    have h2 : ∑ f ∈ s, ‖hLp (n + 1) f - hLp n f‖ ^ 2 ≤
        2 * ∑ f ∈ s, ‖k f - hLp (n + 1) f‖ ^ 2 + 2 * ∑ f ∈ s, ‖k f - hLp n f‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      rw [show hLp (n + 1) f - hLp n f = (k f - hLp n f) - (k f - hLp (n + 1) f) by abel]
      nlinarith [norm_sub_le (k f - hLp n f) (k f - hLp (n + 1) f),
        sq_nonneg (‖k f - hLp n f‖ - ‖k f - hLp (n + 1) f‖), norm_nonneg (k f - hLp n f),
        norm_nonneg (k f - hLp (n + 1) f), norm_nonneg ((k f - hLp n f) - (k f - hLp (n + 1) f))]
    have hnn : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n := by positivity
    have h3 : 2 * (2 * (4 : ℝ)⁻¹ ^ (n + 3)) + 2 * (2 * (4 : ℝ)⁻¹ ^ (n + 2)) ≤ (4 : ℝ)⁻¹ ^ n := by
      rw [pow_add (4 : ℝ)⁻¹ n 3, pow_add (4 : ℝ)⁻¹ n 2]; norm_num; linarith
    linarith [herr_fin (n + 1) s hi₀_s, herr_fin n s hi₀_s]
  let Idx := Σ n : ℕ, {w : H // w ∈ (D n).range}
  have hidx_summ : Summable fun p : Idx ↦ ‖p.2.1‖ * μ.real ((D p.1) ⁻¹' {p.2.1}) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp_rw [tsum_fintype]; rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (fun n ↦ ?_)
      summable_geometric_two
    rw [Finset.sum_coe_sort (D (n + 1)).range fun w ↦ ‖w‖ * μ.real ((D (n + 1)) ⁻¹' {w})]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (D (n + 1)).range
      (fun w ↦ ‖w‖ * Real.sqrt (μ.real ((D (n + 1)) ⁻¹' {w})))
      (fun w ↦ Real.sqrt (μ.real ((D (n + 1)) ⁻¹' {w})))
    simp_rw [mul_assoc, Real.mul_self_sqrt measureReal_nonneg, mul_pow,
      Real.sq_sqrt measureReal_nonneg] at hcs
    rw [simpleFunc_sum_fibers_eq_integral (μ := μ) (D (n + 1)) (fun w ↦ ‖w‖ ^ 2),
      show ∑ w ∈ (D (n + 1)).range, μ.real ((D (n + 1)) ⁻¹' {w}) = 1 by
        simpa [measureReal_def] using
          simpleFunc_sum_fibers_eq_integral (μ := μ) (D (n + 1)) (fun _ ↦ 1), mul_one] at hcs
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp <|
      hcs.trans <| (hnorm_sq_diff n).trans_eq (by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num)
  let χ : Idx → Lp ℝ 1 μ := fun p ↦
    indicatorConstLp 1 ((D p.1).measurableSet_fiber p.2.1) (measure_ne_top _ _) (1 : ℝ)
  have hχ_nn : ∀ p : Idx, ‖withDensityHermitian μ (χ p)‖ = μ.real ((D p.1) ⁻¹' {p.2.1}) ∧
      0 ≤ (withDensityHermitian μ (χ p) : SignedMeasure X) :=
    fun p ↦ indicatorCharge_norm_nonneg μ ((D p.1).measurableSet_fiber p.2.1)
  have hterm_l1_summ : Summable fun p : Idx ↦ ‖p.2.1‖ • χ p :=
    Summable.of_norm <| hidx_summ.congr fun p ↦ by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), ← (withDensityHermitian μ).norm_map,
        (hχ_nn p).1]
  let q : HermitianCharge X := withDensityHermitian μ (∑' p : Idx, ‖p.2.1‖ • χ p)
  have hhas_q : HasSum (fun p : Idx ↦ ‖p.2.1‖ • withDensityHermitian μ (χ p)) q :=
    (hterm_l1_summ.hasSum.mapL (withDensityHermitian μ).toContinuousLinearMap).congr_fun fun _ ↦ by
      simp [LinearIsometry.toContinuousLinearMap]
  refine ⟨q, withDensityHermitian_mem_closedIdeal μ _,
    hermitianCharge_nonneg_of_hasSum (fun p A hA ↦ mul_nonneg (norm_nonneg _)
      ((hχ_nn p).2 A hA)) hhas_q, ?_⟩
  let p_sep : Unit ⊕ Idx → H := Sum.elim (fun _ ↦ e) fun p ↦ p.2.1 + (‖p.2.1‖ : ℂ) • e
  let q_sep : Unit ⊕ Idx → RadonCharge X := Sum.elim (fun _ ↦ measureToRadon μ)
    fun p ↦ hermitianToRadon (withDensityHermitian μ (χ p))
  refine isSeparableContinuousMap_of_countable_hasSum (p := p_sep) (q := q_sep)
    (fun | .inl _ => (isUnitalCone_hilbertCone he_star he_norm).unit_mem
         | .inr p => let ⟨t0, ht0⟩ := (D p.1).mem_range.mp p.2.2
            by simpa only [p_sep, Sum.elim_inr, Complex.coe_smul] using
              add_smul_unit_mem_hilbertCone he_star he_norm (ht0 ▸ hD_perp p.1 t0) le_rfl)
    (fun | .inl _ => measureToRadon_mem_positiveRadonCharges μ
         | .inr p => (hermitianToRadon_mem_positiveRadonCharges_iff _).mpr (hχ_nn p).2) fun v ↦ ?_
  have hs_v_summ : Summable fun p : Idx ↦
      toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ p))) v • p.2.1 :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦
      (norm_toDual_hermitian_smul_le _ v p.2.1).trans_eq (by rw [(hχ_nn p).1]; ring))
      (hidx_summ.mul_left ‖v‖)
  have htelesc : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ∑ w : {w : H // w ∈ (D n).range},
      toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ ⟨n, w⟩))) v • w.1 =
      ∑ f ∈ lam N, ⟪hLp N f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f := fun N ↦ by
    have hlayer : ∀ n : ℕ, ∑ w : {w : H // w ∈ (D n).range},
        toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ ⟨n, w⟩))) v • w.1 =
        ∫ t, v t • D n t ∂μ := fun n ↦
      (Finset.sum_congr rfl fun w _ ↦
        indicatorCharge_eval μ ((D n).measurableSet_fiber w.1) v w.1).trans <| by
        rw [Finset.sum_coe_sort (D n).range (fun w ↦ ∫ t in (D n) ⁻¹' {w}, v t • w ∂μ),
          Finset.sum_congr rfl (fun w _ ↦ (integral_indicator ((D n).measurableSet_fiber w)).symm),
          ← integral_finsetSum (D n).range fun w _ ↦
            ((v.integrable μ).smul_const w).indicator ((D n).measurableSet_fiber w)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
        rw [Finset.sum_eq_single (D n t) (fun w _ hne ↦ by
          simp [Set.indicator_of_notMem, Ne.symm hne])
          (fun hn ↦ absurd ((D n).mem_range_self t) hn)]; simp
    simp_rw [hlayer]
    rw [← integral_finsetSum (Finset.range (N + 1)) fun n _ ↦
      let ⟨C, hC⟩ := (D n).exists_forall_norm_le
      integrable_continuous_smul v (D n).aestronglyMeasurable (ae_of_all _ hC)]
    have hsum_D : ∀ t, ∑ n ∈ Finset.range (N + 1), v t • D n t = v t • G N t := fun t ↦ by
      rw [← Finset.smul_sum]; congr 1
      induction N with
      | zero => simp [D]
      | succ m ih => rw [Finset.sum_range_succ, ih]; change G m t + (G (m + 1) t - G m t) = _; abel
    simp_rw [hsum_D, hG_apply N, Finset.smul_sum]
    rw [integral_finsetSum (lam N) fun f _ ↦
      let ⟨C, hC⟩ := (h N f).exists_forall_norm_le
      integrable_continuous_smul v ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (h N f).aestronglyMeasurable).smul_const (b f)) (ae_of_all _ fun t ↦ by
          rw [norm_smul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [smul_smul]; rw [integral_smul_const, L2.inner_def]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [(SimpleFunc.memLp_of_isFiniteMeasure
      ((h N f).map Complex.ofReal) 2 μ).coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t h1 h2
    rw [h1, h2, RCLike.inner_apply']
    change v t * ((h N f t : ℝ) : ℂ) = starRingEnd ℂ ((h N f t : ℝ) : ℂ) * v t
    rw [Complex.conj_ofReal, mul_comm]
  have hlim_G : Tendsto (fun N : ℕ ↦ ∑ f ∈ lam N, ⟪hLp N f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f)
      atTop (𝓝 (T v - (∫ t, v t ∂μ) • e)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hnorm_r : ∀ N : ℕ, ‖(T v - (∫ t, v t ∂μ) • e) -
          ∑ f ∈ lam N, ⟪hLp N f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f‖ ^ 2 ≤
        2 * (4 : ℝ)⁻¹ ^ (N + 2) * ‖ContinuousMap.toLp 2 μ ℂ v‖ ^ 2 := fun N ↦ by
      set r := (T v - (∫ t, v t ∂μ) • e) -
        ∑ f ∈ lam N, ⟪hLp N f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • b f
      have hcoord : ∀ f : ι, ⟪b f, r⟫_ℂ =
          if f = i₀ then 0 else ⟪k f - hLp N f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ := fun f ↦ by
        simp only [r, inner_sub_right, inner_smul_right, inner_sum]
        rw [show ⟪b f, T v⟫_ℂ = ⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ from
          inner_basis_supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.1.1 f _]
        by_cases hf : f = i₀
        · subst hf
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hk.2.1, inner_l2Unit_eq_integral,
            integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v),
            ← hi₀, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 f,
            Finset.sum_eq_zero fun g hg ↦ by
              rw [hbo f g, ite_eq_right_iff.mpr fun (eq : f = g) ↦ absurd (eq ▸ hg) (hlam_i₀ N),
                mul_zero]]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf, ← hi₀, hbo f i₀,
            ite_eq_right_iff.mpr fun h ↦ absurd h hf, mul_zero, sub_zero, inner_sub_left]
          congr 1; by_cases hmem : f ∈ lam N
          · rw [Finset.sum_eq_single f (fun g _ hgf ↦ by rw [hbo f g]; simp [Ne.symm hgf])
              (fun hn ↦ absurd hmem hn), hbo f f]; simp
          · rw [Finset.sum_eq_zero fun g hg ↦ by
              rw [hbo f g, ite_eq_right_iff.mpr fun (eq : f = g) ↦ absurd (eq ▸ hg) hmem, mul_zero],
              hhLp_zero N f hmem, inner_zero_left]
      have hlp_r := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr r)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
        HilbertBasis.repr_apply_apply] at hlp_r
      rw [hlp_r]
      refine (by simpa only [HilbertBasis.repr_apply_apply, ENNReal.toReal_ofNat, Real.rpow_two]
        using (lp.memℓp (b.repr r)).summable (by norm_num) : Summable fun f ↦ ‖⟪b f, r⟫_ℂ‖ ^ 2
        ).tsum_le_of_sum_le fun s ↦ (?_ : ∑ f ∈ s, ‖⟪b f, r⟫_ℂ‖ ^ 2 ≤ _).trans
          (mul_le_mul_of_nonneg_right (herr_fin N (s.erase i₀) (Finset.notMem_erase i₀ s))
            (sq_nonneg _))
      rw [← Finset.filter_ne' s i₀, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun f _ ↦ ?_; rw [hcoord f]
      by_cases hf : f = i₀
      · simp [hf]
      · simp only [hf, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    obtain ⟨N0, hN0⟩ := ((tendsto_order.mp (by
      have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_const ((4 : ℝ)⁻¹ ^ 2)).const_mul 2).mul_const
        (‖ContinuousMap.toLp 2 μ ℂ v‖ ^ 2)
      rw [zero_mul, mul_zero, zero_mul] at ht; exact ht.congr fun N ↦ by rw [pow_add] :
      Tendsto (fun N : ℕ ↦ 2 * (4 : ℝ)⁻¹ ^ (N + 2) * ‖ContinuousMap.toLp 2 μ ℂ v‖ ^ 2)
        atTop (𝓝 0))).2 (ε ^ 2) (sq_pos_of_pos hε)).exists_forall_of_atTop
    exact ⟨N0, fun N hN ↦ by
      rw [dist_comm, dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hnorm_r N).trans_lt (hN0 N hN))⟩
  have hhas_sv : HasSum (fun p : Idx ↦
      toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ p))) v • p.2.1)
      (T v - (∫ t, v t ∂μ) • e) := by
    have hsigma : HasSum (fun n : ℕ ↦ ∑ w : {w : H // w ∈ (D n).range},
        toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ ⟨n, w⟩))) v • w.1)
        (∑' p : Idx, toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ p))) v •
          p.2.1) := by
      simpa only [tsum_fintype] using hs_v_summ.hasSum.sigma fun _ ↦ hasSum_fintype _
    have hlim1 := hsigma.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simp_rw [Function.comp_def, htelesc] at hlim1
    exact tendsto_nhds_unique hlim1 hlim_G ▸ hs_v_summ.hasSum
  have hhas_q_e : HasSum (fun p : Idx ↦
      toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ (χ p))) v • ((‖p.2.1‖ : ℂ) • e))
      (toDualRadonEquiv (hermitianToRadon q) v • e) :=
    (hasSum_eval_smul_unit hhas_q v e).congr_fun fun _ ↦ by
      rw [map_smul, ← Complex.coe_smul, map_smul, smul_apply, smul_eq_mul, smul_smul, mul_comm,
        ← smul_smul]
  have hhas_idx : HasSum (fun p : Idx ↦ toDualRadonEquiv (q_sep (.inr p)) v • p_sep (.inr p))
      ((T v - (∫ t, v t ∂μ) • e) + toDualRadonEquiv (hermitianToRadon q) v • e) :=
    (hhas_sv.add hhas_q_e).congr_fun fun _ ↦ by simp [p_sep, q_sep, smul_add]
  exact (show toDualRadonEquiv (measureToRadon μ) v • e +
      ((T v - (∫ t, v t ∂μ) • e) + toDualRadonEquiv (hermitianToRadon q) v • e) =
      (T + rankOneContinuousMap e (hermitianToRadon q)) v by
    simp only [add_apply, rankOneContinuousMap_apply, toDualRadonEquiv_measureToRadon_apply]; abel)
    ▸ HasSum.sum (f := fun x : Unit ⊕ Idx ↦ toDualRadonEquiv (q_sep x) v • p_sep x)
      (hasSum_unique fun _ : Unit ↦ toDualRadonEquiv (measureToRadon μ) v • e) hhas_idx

end TheoremTCRT23

/-! ### 2. Support Vector Field and Nuclearity in Theorem `thMX1` (Lines 3737–3763) -/

section SupportVectorFieldAndThMX1

/-- The a.e. `H_h^e`-valued vector field `g(t) = ∑'_{f ≠ i₀, k f ≠ 0} (k_f(t).re) • b_f`
associated with an `H`-support `k` on `(X, μ)`. -/
def supportVectorField {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {μ : Measure X}
    (i₀ : ι) (k : ι → Lp ℂ 2 μ) (t : X) : H :=
  ∑' f : {f : ι // f ≠ i₀ ∧ k f ≠ 0}, (((k f.1 : X → ℂ) t).re : ℂ) • b f.1

theorem supportVectorField_def {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {μ : Measure X}
    (i₀ : ι) (k : ι → Lp ℂ 2 μ) (t : X) :
    supportVectorField b i₀ k t =
      ∑' f : {f : ι // f ≠ i₀ ∧ k f ≠ 0}, (((k f.1 : X → ℂ) t).re : ℂ) • b f.1 := rfl

section SupportVectorFieldAPI
variable {X H ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem countable_activeSupport {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) :
    Countable {f : ι // f ≠ i₀ ∧ k f ≠ 0} :=
  ((hk.isHSupportOnOfType_two.2.countable_support).mono
    (show {f : ι | f ≠ i₀ ∧ k f ≠ 0} ⊆ Function.support fun f ↦ ‖k f‖ ^ 2 from
      fun _ ⟨_, hne⟩ ↦ by simp [Function.mem_support, hne])).to_subtype

omit [CompleteSpace H] in
private lemma hasSum_real_basis_of_summable_sq (b : HilbertBasis ι ℂ H)
    {J : Set ι} {c : J → ℝ} (hc : Summable fun f : J ↦ (c f) ^ 2) :
    ∃ w : H, HasSum (fun f : J ↦ ((c f : ℝ) : ℂ) • b f.1) w ∧
      ‖w‖ ^ 2 = ∑' f : J, (c f) ^ 2 ∧
      (∀ f : J, ⟪b f.1, w⟫_ℂ = ((c f : ℝ) : ℂ)) ∧ (∀ f : ι, f ∉ J → ⟪b f, w⟫_ℂ = 0) := by
  classical
  let extc : ι → ℂ := fun f ↦ if h : f ∈ J then ((c ⟨f, h⟩ : ℝ) : ℂ) else 0
  have hnorm_ext : (fun f : ι ↦ ‖extc f‖ ^ 2) =
      Function.extend (Subtype.val : J → ι) (fun f : J ↦ (c f) ^ 2) 0 := funext fun f ↦ by
    by_cases hf : f ∈ J
    · rw [Subtype.val_injective.extend_apply (fun f : J ↦ (c f) ^ 2) 0 ⟨f, hf⟩]; simp [extc, hf]
    · rw [Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ ↦ hf (hx ▸ x.2))]; simp [extc, hf]
  have hmem : Memℓp extc 2 := by
    rw [memℓp_gen_iff (by norm_num)]; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hnorm_ext ▸ (summable_extend_zero Subtype.val_injective).mpr hc
  let w : H := b.repr.symm ⟨extc, hmem⟩
  have hcoord : ∀ f : ι, ⟪b f, w⟫_ℂ = extc f := fun f ↦ by
    rw [← b.repr_apply_apply]; change (b.repr (b.repr.symm ⟨extc, hmem⟩)) f = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (⟨extc, hmem⟩ : ℓ²(ι, ℂ))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  refine ⟨w, (hasSum_extend_zero Subtype.val_injective).mp ?_,
    by change ‖b.repr.symm ⟨extc, hmem⟩‖ ^ 2 = _
       rw [LinearIsometryEquiv.norm_map, hlp, hnorm_ext, tsum_extend_zero Subtype.val_injective],
    fun f ↦ by rw [hcoord f.1]; simp [extc, f.2], fun f hf ↦ by rw [hcoord f]; simp [extc, hf]⟩
  exact (show (fun f : ι ↦ extc f • b f) =
      Function.extend (Subtype.val : J → ι) (fun f : J ↦ ((c f : ℝ) : ℂ) • b f.1) 0 from
    funext fun f ↦ by
      by_cases hf : f ∈ J
      · rw [Subtype.val_injective.extend_apply (fun f : J ↦ ((c f : ℝ) : ℂ) • b f.1) 0 ⟨f, hf⟩]
        simp [extc, hf]
      · rw [Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ ↦ hf (hx ▸ x.2))]; simp [extc, hf]) ▸
    b.hasSum_repr_symm ⟨extc, hmem⟩

theorem supportVectorField_ae_properties [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e) {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) :
    let J := {f : ι // f ≠ i₀ ∧ k f ≠ 0}
    let g := supportVectorField b i₀ k
    (∀ᵐ t ∂μ, HasSum (fun f : J ↦ (((k f.1 : X → ℂ) t).re : ℂ) • b f.1) (g t) ∧
      g t ∈ closedUnitBallHermPerp e ∧
      ‖g t‖ ^ 2 = ∑' f : J, ((k f.1 : X → ℂ) t).re ^ 2) ∧
    AEStronglyMeasurable g μ ∧
    (∀ f : ι, f = i₀ → ∀ᵐ t ∂μ, ⟪b f, g t⟫_ℂ = 0) ∧
    (∀ f : ι, f ≠ i₀ → ∀ᵐ t ∂μ, ⟪b f, g t⟫_ℂ = (((k f : X → ℂ) t).re : ℂ)) ∧
    (∀ v : C(X, ℂ), continuousSupportOp b hk v = (∫ t, v t ∂μ) • e + ∫ t, v t • g t ∂μ) := by
  classical
  intro J g
  have : Countable J := countable_activeSupport hk
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat J
  let finJ : ℕ → Finset J := fun n ↦ (Finset.range n).biUnion fun m ↦
    if h : ∃ f : J, emb f = m then {h.choose} else (∅ : Finset J)
  have hfinJ_mem : ∀ (n : ℕ) (f : J), emb f < n → f ∈ finJ n := fun n f hlt ↦ by
    refine Finset.mem_biUnion.mpr ⟨emb f, Finset.mem_range.mpr hlt, ?_⟩
    split_ifs with h
    · exact Finset.mem_singleton.mpr (hemb h.choose_spec.symm)
    · exact absurd ⟨f, rfl⟩ h
  have hfin_le : ∀ n : ℕ, ∀ᵐ t ∂μ, ∑ f ∈ finJ n, ((k f.1 : X → ℂ) t).re ^ 2 ≤ 1 := fun n ↦ by
    let s : Finset ι := (finJ n).map ⟨Subtype.val, Subtype.val_injective⟩
    have hi₀_s : i₀ ∉ s := fun hm ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; x.2.1 hx
    filter_upwards [(isMaximalHSupportOn_iff_re_sq.mp hk.isMaximalHSupportOn).2 s hi₀_s] with t ht
    simpa [s] using ht
  have hae_main : ∀ᵐ t ∂μ, HasSum (fun f : J ↦ (((k f.1 : X → ℂ) t).re : ℂ) • b f.1) (g t) ∧
      g t ∈ closedUnitBallHermPerp e ∧ ‖g t‖ ^ 2 = ∑' f : J, ((k f.1 : X → ℂ) t).re ^ 2 ∧
      (∀ f : J, ⟪b f.1, g t⟫_ℂ = (((k f.1 : X → ℂ) t).re : ℂ)) ∧
      (∀ f : ι, ¬ (f ≠ i₀ ∧ k f ≠ 0) → ⟪b f, g t⟫_ℂ = 0) := by
    filter_upwards [ae_all_iff.mpr hfin_le] with t ht
    have hall : ∀ s : Finset J, ∑ f ∈ s, ((k f.1 : X → ℂ) t).re ^ 2 ≤ 1 := fun s ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (fun f hf ↦ hfinJ_mem _ f
        ((Nat.lt_succ_self (emb f)).trans_le (Finset.le_sup (f := fun f ↦ emb f + 1) hf)))
        fun _ _ _ ↦ sq_nonneg _).trans (ht _)
    have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hall
    obtain ⟨w, hw_has, hw_sq, hw_in, hw_out⟩ :=
      hasSum_real_basis_of_summable_sq b (J := {f : ι | f ≠ i₀ ∧ k f ≠ 0}) hs
    rw [show g t = w from hw_has.tsum_eq]
    have hw_star : star w = w := b.repr.injective <| by
      ext f; rw [b.repr_apply_apply, b.repr_apply_apply, inner_hermitianBasis_star b hb_star]
      by_cases hf : f ≠ i₀ ∧ k f ≠ 0
      · rw [hw_in ⟨f, hf⟩, Complex.star_def, Complex.conj_ofReal]
      · rw [hw_out f hf, star_zero]
    exact ⟨hw_has, ⟨hw_star, by rw [← hi₀]; exact hw_out i₀ (fun h ↦ h.1 rfl),
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [one_pow, hw_sq]; exact hs.tsum_le_of_sum_le hall)⟩,
      hw_sq, hw_in, hw_out⟩
  have hg_asm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
        (finJ n).aestronglyMeasurable_fun_sum fun f _ ↦
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (Complex.continuous_re.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (k f.1)))).smul_const (b f.1)) <|
      hae_main.mono fun t ⟨hhas, _, _, _, _⟩ ↦ hhas.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
        ⟨s.sup (fun f ↦ emb f + 1), fun n hn f hf ↦ hfinJ_mem n f
          ((Nat.lt_succ_self (emb f)).trans_le
            ((Finset.le_sup (f := fun f ↦ emb f + 1) hf).trans hn))⟩)
  have hcoord0 : ∀ f : ι, f = i₀ → ∀ᵐ t ∂μ, ⟪b f, g t⟫_ℂ = 0 := fun f hf ↦
    hf ▸ hae_main.mono fun _ ⟨_, _, _, _, hout⟩ ↦ hout i₀ (fun h ↦ h.1 rfl)
  have hcoord_ne : ∀ f : ι, f ≠ i₀ → ∀ᵐ t ∂μ, ⟪b f, g t⟫_ℂ = (((k f : X → ℂ) t).re : ℂ) :=
    fun f hf ↦ by
      by_cases hk0 : k f = 0
      · filter_upwards [hae_main, hk0 ▸ Lp.coeFn_zero ℂ 2 μ] with t ⟨_, _, _, _, hout⟩ h0
        rw [hout f (fun h ↦ h.2 hk0), h0]; simp
      · exact hae_main.mono fun t ⟨_, _, _, hin, _⟩ ↦ hin ⟨f, hf, hk0⟩
  refine ⟨hae_main.mono fun _ ⟨h1, h2, h3, _, _⟩ ↦ ⟨h1, h2, h3⟩, hg_asm, hcoord0, hcoord_ne,
    fun v ↦ ?_⟩
  have hint_vg : Integrable (fun t ↦ v t • g t) μ :=
    Integrable.of_bound (v.continuous.aestronglyMeasurable.smul hg_asm) ‖v‖ <|
      hae_main.mono fun t ⟨_, hball, _, _, _⟩ ↦ by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hball.2.2).trans (v.norm_coe_le_norm t)
  refine b.repr.injective ?_; ext f
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_continuousSupportOp,
    inner_add_right, inner_smul_right,
    show ⟪b f, ∫ t, v t • g t ∂μ⟫_ℂ = ∫ t, innerSL ℂ (b f) (v t • g t) ∂μ from
      ((innerSL ℂ (b f)).integral_comp_comm hint_vg).symm]
  by_cases hf : f = i₀
  · subst hf
    have hzero : ∫ t, innerSL ℂ (b f) (v t • g t) ∂μ = 0 :=
      (integral_congr_ae <| (hcoord0 f rfl).mono fun t ht ↦ by
        rw [innerSL_apply_apply, inner_smul_right, ht, mul_zero]).trans (integral_zero _ _)
    rw [hk.inner_unit_index_eq_integral v, ← hi₀, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      b.orthonormal.1 f, hzero]; simp
  · rw [← hi₀, hbo f i₀, ite_eq_right_iff.mpr fun h ↦ absurd h hf, mul_zero, zero_add, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hcoord_ne f hf, (lp_star_eq_iff_ae_im_eq_zero (k f)).mp (hk.star_eq f),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t hct him hvt
    rw [innerSL_apply_apply, inner_smul_right, hct, hvt, RCLike.inner_apply',
      show (k f : X → ℂ) t = (((k f : X → ℂ) t).re : ℂ) from Complex.ext rfl him]; simp [mul_comm]

/-- **Theorem `\label{thMX1}` (Part 1, lines 3737–3763)**: for a unital positive map
`T : C(X, ℂ) →L[ℂ] H` with `H`-support `k` on `(X, μ)`, `T` is a nuclear morphism iff `k` is of
type `2` (and in fact every such `T` is automatically a nuclear morphism). -/
theorem thMX1_nuclear_iff [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {T : C(X, ℂ) →L[ℂ] H} (hT : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) :
    IsNuclearMorphism μ T ↔ IsHSupportOnOfType 2 μ i₀ k := by
  have hTeq : T = continuousSupportOp b hk := ContinuousLinearMap.ext hT
  subst hTeq
  refine ⟨fun _ ↦ hk.isHSupportOnOfType_two, fun hk2 ↦ ?_⟩
  obtain ⟨q, hq_id, hq_nn, hsep⟩ := tCRT23 b hb_star hi₀
    ⟨hk.isUnitalHSupportIn, hk.unit_eq, ⟨hk.isUnitalHSupportIn.1, hk2.2⟩⟩
  rw [supportOp_comp_toLp_eq_continuousSupportOp b hk] at hsep
  exact (lemNSO1 (hi₀ ▸ hb_star i₀) (hi₀ ▸ b.orthonormal.1 i₀)
    (isUnitalPositiveContinuousMap_continuousSupportOp b hb_star hi₀ hk)
    (fun v ↦ by rw [← hi₀, inner_basis_continuousSupportOp, hk.inner_unit_index_eq_integral])).2.mpr
    ⟨q, hq_id, hq_nn, hsep⟩

/-- Unconditional nuclearity corollary of Theorem `\label{thMX1}` (Part 1): every unital positive
mapping `T : C(X, ℂ) →L[ℂ] H` with `H`-support `k` on `(X, μ)` is a nuclear morphism. -/
theorem thMX1_isNuclearMorphism [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {T : C(X, ℂ) →L[ℂ] H} (hT : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) :
    IsNuclearMorphism μ T :=
  (thMX1_nuclear_iff b hb_star hi₀ hk hT).mpr hk.isHSupportOnOfType_two

end SupportVectorFieldAPI
end SupportVectorFieldAndThMX1

end
end Papers.arxiv_1811_01170

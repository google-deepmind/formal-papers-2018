module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_07186.OperatorBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Composition and Adjoint Algebra of Partial Integral Operators

Proves that the class of partial integral (PI) operators `piOp hab K` on `ℝ^m × L₂^n([a, b])` is
closed under operator composition and Hilbert-space adjoints, with explicit kernel transformation
formulas (`piCompose` and `piAdjoint`), and provides reusable matrix interval-integral,
continuity, and triangular Fubini identities.

## Main declarations

- `matrixIntervalIntegral`, `continuousOn_param_intervalIntegral`, `intervalIntegral_swap_le`,
  `intervalIntegral_swap_rect`: entrywise matrix interval integrals, continuity of
  parameter-dependent integrals, and Fubini swap identities on triangles and rectangles.
- `piCompose`: kernel composition `(A, B₁, B₂, D, C₁, C₂) × (P, Q₁, Q₂, S, R₁, R₂)`.
- `piOp_comp`: operator composition identity
  `(piOp hab K₁).comp (piOp hab K₂) = piOp hab (piCompose a b K₁ K₂)` (Lemma 4).
- `piAdjoint`: kernel adjoint `(Pᵀ, Q₂ᵀ, Q₁ᵀ, Sᵀ, R₂ᵀ(η, s), R₁ᵀ(η, s))`.
- `inner_piOp_eq`, `inner_piOp_left_eq`: Hilbert-space adjoint identities on
  `ℝ^m × L₂^n([a, b])` (Lemma 5).

## Source correspondence

- Lemma 4 (Eqs. (16)–(17), Appendix C): composition of two PI operators.
- Lemma 5 (Eqs. (20)–(21), Appendix D): adjoint of a PI operator on
  `ℝ^m × L₂^n([a, b])`.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Topology

public section

/-- Entrywise interval integral of a matrix-valued function `M : ℝ → Matrix (Fin p) (Fin q) ℝ`. -/
@[expose] noncomputable def matrixIntervalIntegral (a b : ℝ) {p q : ℕ}
    (M : ℝ → Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ ∫ s in a..b, M s i j

@[simp] theorem matrixIntervalIntegral_apply (a b : ℝ) {p q : ℕ}
    (M : ℝ → Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (j : Fin q) :
    matrixIntervalIntegral a b M i j = ∫ s in a..b, M s i j := rfl

@[simp] theorem matrixIntervalIntegral_zero (a b : ℝ) (p q : ℕ) :
    matrixIntervalIntegral a b (fun _ ↦ (0 : Matrix (Fin p) (Fin q) ℝ)) = 0 := by
  ext i j; simp

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    (t : Finset ι) {a b : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {a b : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [intervalIntegral.integral_add h1 h2, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma continuousOn_finset_sum' {T ι : Type*} [TopologicalSpace T] (s : Finset ι)
    {S : Set T} {f : ι → T → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma stateVec_eq_sum_single {p : ℕ} (v : StateVec p) :
    v = ∑ i : Fin p, v.ofLp i • EuclideanSpace.single i 1 := by
  ext i
  simp [Pi.single_apply]

/-- Applying `(matrixIntervalIntegral a b M).toEuclideanLin` to a vector `x` equals integrating
`s ↦ (M s).toEuclideanLin x` over `a..b` when each entry `s ↦ M s i j` is interval-integrable. -/
theorem matrixIntervalIntegral_toEuclideanLin {a b : ℝ} {p q : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hM : ∀ i j, IntervalIntegrable (fun s ↦ M s i j) volume a b) (x : StateVec q) :
    (matrixIntervalIntegral a b M).toEuclideanLin x =
      ∫ s in a..b, (M s).toEuclideanLin x := by
  have hexp : ∀ s, (M s).toEuclideanLin x =
      ∑ i : Fin p, (∑ j : Fin q, M s i j * x.ofLp j) • EuclideanSpace.single i 1 := by
    intro s
    conv_lhs => rw [stateVec_eq_sum_single ((M s).toEuclideanLin x)]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hint_row : ∀ i : Fin p,
      IntervalIntegrable (fun s ↦ ∑ j : Fin q, M s i j * x.ofLp j) volume a b :=
    fun i ↦ intervalIntegrable_finset_sum Finset.univ fun j _ ↦ (hM i j).mul_const (x.ofLp j)
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum Finset.univ
    (fun i _ ↦ (hint_row i).smul_continuousOn continuousOn_const)]
  conv_lhs => rw [stateVec_eq_sum_single ((matrixIntervalIntegral a b M).toEuclideanLin x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_smul_const]
  congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, matrixIntervalIntegral_apply]
  have hterm : ∀ j : Fin q,
      (∫ s in a..b, M s i j) * x.ofLp j = ∫ s in a..b, M s i j * x.ofLp j :=
    fun j ↦ (intervalIntegral.integral_mul_const (x.ofLp j) (fun s ↦ M s i j)).symm
  simp_rw [hterm]
  exact (intervalIntegral_finset_sum Finset.univ fun j _ ↦ (hM i j).mul_const (x.ofLp j)).symm

/-- Continuity of rectangular matrix product `t ↦ A t * B t` on a set `S`. -/
theorem continuousOn_matrix_mul {T : Type*} [TopologicalSpace T] {p q r : ℕ} {S : Set T}
    {A : T → Matrix (Fin p) (Fin q) ℝ} {B : T → Matrix (Fin q) (Fin r) ℝ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun t ↦ A t * B t) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  refine continuousOn_finset_sum' Finset.univ fun k _ ↦ ?_
  exact ((continuous_apply_apply i k).comp_continuousOn hA).mul
    ((continuous_apply_apply k j).comp_continuousOn hB)

/-- Continuity of a parameter-dependent interval integral `t ↦ ∫ θ in (u t)..(v t), F t θ` on a
compact first-countable set `S` when `a ≤ u t ≤ v t ≤ b` and `F` is jointly continuous on
`S ×ˢ Icc a b`. -/
theorem continuousOn_param_intervalIntegral {T E : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {S : Set T} (hS : IsCompact S) {u v : T → ℝ}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hbounds : ∀ t ∈ S, a ≤ u t ∧ u t ≤ v t ∧ v t ≤ b)
    {F : T → ℝ → E} (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ θ in (u t)..(v t), F t θ) S := by
  intro t₀ ht₀
  refine Filter.tendsto_of_seq_tendsto fun t ht_nhds ↦ ?_
  rw [tendsto_nhdsWithin_iff] at ht_nhds
  obtain ⟨ht_lim, ht_ev⟩ := ht_nhds
  obtain ⟨M, hM⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hF
  set M₀ := max M 0
  set μ := volume.restrict (Ioc a b)
  let G : ℕ → ℝ → E := fun n θ ↦ (Ioc (u (t n)) (v (t n))).indicator (F (t n)) θ
  let G₀ : ℝ → E := fun θ ↦ (Ioc (u t₀) (v t₀)).indicator (F t₀) θ
  have heq : ∀ᶠ n in atTop, (∫ θ in (u (t n))..(v (t n)), F (t n) θ) = ∫ θ, G n θ ∂μ := by
    filter_upwards [ht_ev] with n hn
    obtain ⟨hau, huv, hvb⟩ := hbounds (t n) hn
    rw [intervalIntegral.integral_of_le huv,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have hsub : Ioc (u (t n)) (v (t n)) ⊆ Ioc a b := Ioc_subset_Ioc hau hvb
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro θ hθ
    exact indicator_of_notMem (fun h ↦ hθ (hsub h)) _
  have heq₀ : (∫ θ in (u t₀)..(v t₀), F t₀ θ) = ∫ θ, G₀ θ ∂μ := by
    obtain ⟨hau, huv, hvb⟩ := hbounds t₀ ht₀
    rw [intervalIntegral.integral_of_le huv,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have hsub : Ioc (u t₀) (v t₀) ⊆ Ioc a b := Ioc_subset_Ioc hau hvb
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro θ hθ
    exact indicator_of_notMem (fun h ↦ hθ (hsub h)) _
  change Tendsto (fun n ↦ ∫ θ in (u (t n))..(v (t n)), F (t n) θ) atTop
    (𝓝 (∫ θ in (u t₀)..(v t₀), F t₀ θ))
  rw [heq₀]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₀) ?_ ?_ ?_ ?_
  · filter_upwards [ht_ev] with n hn
    refine ((ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).indicator measurableSet_Ioc
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hθ ↦ ⟨hn, hθ⟩)
  · filter_upwards [ht_ev] with n hn
    refine Eventually.of_forall fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioc (u (t n)) (v (t n))
    · simp only [G, indicator_of_mem hθ]
      obtain ⟨hau, _, hvb⟩ := hbounds (t n) hn
      have hθ_ab : θ ∈ Icc a b := ⟨hau.trans hθ.1.le, hθ.2.trans hvb⟩
      exact (hM (t n, θ) ⟨hn, hθ_ab⟩).trans (le_max_left M 0)
    · simp [G, indicator_of_notMem hθ, M₀]
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · have hnull : μ ({u t₀, v t₀} : Set ℝ) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans
        ((Set.toFinite _).measure_zero volume).le)
    have hae : ∀ᵐ θ ∂μ, θ ∉ ({u t₀, v t₀} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simpa using hnull)
    have ht_nhds' : Tendsto t atTop (𝓝[S] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim ht_ev
    have hu_lim : Tendsto (fun n ↦ u (t n)) atTop (𝓝 (u t₀)) := (hu t₀ ht₀).tendsto.comp ht_nhds'
    have hv_lim : Tendsto (fun n ↦ v (t n)) atTop (𝓝 (v t₀)) := (hv t₀ ht₀).tendsto.comp ht_nhds'
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with θ hθ_ab hθ_ne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hθ_ne
    by_cases hmem : θ ∈ Ioc (u t₀) (v t₀)
    · have hlt1 : u t₀ < θ := hmem.1
      have hlt2 : θ < v t₀ := lt_of_le_of_ne hmem.2 hθ_ne.2
      have hev1 : ∀ᶠ n in atTop, u (t n) < θ := hu_lim.eventually (gt_mem_nhds hlt1)
      have hev2 : ∀ᶠ n in atTop, θ < v (t n) := hv_lim.eventually (lt_mem_nhds hlt2)
      have hF_lim : Tendsto (fun n ↦ F (t n) θ) atTop (𝓝 (F t₀ θ)) := by
        have hpair : Tendsto (fun n ↦ (t n, θ)) atTop (𝓝 (t₀, θ)) :=
          ht_lim.prodMk_nhds tendsto_const_nhds
        change Tendsto (Function.uncurry F ∘ fun n ↦ (t n, θ)) atTop
          (𝓝 (Function.uncurry F (t₀, θ)))
        refine (hF (t₀, θ) ⟨ht₀, Ioc_subset_Icc_self hθ_ab⟩).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair ?_
        filter_upwards [ht_ev] with n hn
        exact ⟨hn, Ioc_subset_Icc_self hθ_ab⟩
      rw [show G₀ θ = F t₀ θ by simp [G₀, indicator_of_mem hmem]]
      refine hF_lim.congr' ?_
      filter_upwards [hev1, hev2] with n hn1 hn2
      have hmem_n : θ ∈ Ioc (u (t n)) (v (t n)) := ⟨hn1, hn2.le⟩
      simp [G, indicator_of_mem hmem_n]
    · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hmem
      rcases hmem with hle | hgt
      · have hlt : θ < u t₀ := lt_of_le_of_ne hle hθ_ne.1
        have hev : ∀ᶠ n in atTop, θ < u (t n) := hu_lim.eventually (lt_mem_nhds hlt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        simp [G, G₀, indicator_of_notMem (fun h : θ ∈ Ioc _ _ ↦ not_lt.mpr hn.le h.1),
          indicator_of_notMem (fun h : θ ∈ Ioc _ _ ↦ not_lt.mpr hle h.1)]
      · have hev : ∀ᶠ n in atTop, v (t n) < θ := hv_lim.eventually (gt_mem_nhds hgt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        simp [G, G₀, indicator_of_notMem (fun h : θ ∈ Ioc _ _ ↦ not_le.mpr hn h.2),
          indicator_of_notMem (fun h : θ ∈ Ioc _ _ ↦ not_le.mpr hgt h.2)]

/-- Continuity of a parameter-dependent matrix interval integral
`t ↦ matrixIntervalIntegral (u t) (v t) (F t)` on a compact set `S`. -/
theorem continuousOn_param_matrixIntervalIntegral {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {p q : ℕ} {a b : ℝ} {S : Set T} (hS : IsCompact S)
    {u v : T → ℝ} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hbounds : ∀ t ∈ S, a ≤ u t ∧ u t ≤ v t ∧ v t ≤ b)
    {F : T → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ matrixIntervalIntegral (u t) (v t) (F t)) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  refine continuousOn_param_intervalIntegral hS hu hv hbounds ?_
  exact (continuous_apply_apply i j).comp_continuousOn hF

/-- Rectangular Fubini theorem for interval integrals on `[u₁, v₁] × [u₂, v₂]`. -/
theorem intervalIntegral_swap_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ≤ v₁) (hu₂ : u₂ ≤ v₂) {Φ : ℝ → ℝ → E}
    (hΦ : IntegrableOn (Function.uncurry Φ) (Icc u₁ v₁ ×ˢ Icc u₂ v₂)) :
    (∫ s in u₁..v₁, ∫ η in u₂..v₂, Φ s η) = ∫ η in u₂..v₂, ∫ s in u₁..v₁, Φ s η := by
  have hΦ' : Integrable (Function.uncurry Φ)
      ((volume.restrict (Ioc u₁ v₁)).prod (volume.restrict (Ioc u₂ v₂))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hΦ.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hu₁, intervalIntegral.integral_of_le hu₂]
  simp_rw [intervalIntegral.integral_of_le hu₂, intervalIntegral.integral_of_le hu₁]
  change (∫ s in Ioc u₁ v₁, ∫ η in Ioc u₂ v₂, Function.uncurry Φ (s, η)) =
    ∫ η in Ioc u₂ v₂, ∫ s in Ioc u₁ v₁, Function.uncurry Φ (s, η)
  rw [← MeasureTheory.integral_prod (Function.uncurry Φ) hΦ',
    MeasureTheory.integral_prod_symm (Function.uncurry Φ) hΦ']

private lemma ioc_ae_eq_ioo (u s : ℝ) : (Ioc u s : Set ℝ) =ᵐ[volume] Ioo u s := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton s)
    simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
    rcases hx.2 with h1 | h2
    · exact absurd hx.1.1 (not_lt.mpr h1)
    · exact le_antisymm hx.1.2 h2
  · rw [Set.sdiff_eq_empty.mpr Ioo_subset_Ioc_self]
    simp

/-- Triangular Fubini theorem `∫_u^v ∫_u^s Φ(s, η) dη ds = ∫_u^v ∫_η^v Φ(s, η) ds dη`. -/
theorem intervalIntegral_swap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ} (huv : u ≤ v) {Φ : ℝ → ℝ → E}
    (hΦ : IntegrableOn (Function.uncurry Φ) (Icc u v ×ˢ Icc u v)) :
    (∫ s in u..v, ∫ η in u..s, Φ s η) = ∫ η in u..v, ∫ s in η..v, Φ s η := by
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let Ψ : ℝ × ℝ → E := S.indicator (Function.uncurry Φ)
  have hΨ_int : Integrable Ψ
      ((volume.restrict (Ioc u v)).prod (volume.restrict (Ioc u v))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hΦ.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hS_meas
  have hL : ∀ s ∈ Ioc u v, (∫ η in u..s, Φ s η) = ∫ η in Ioc u v, Ψ (s, η) := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1.le,
      MeasureTheory.setIntegral_congr_set (ioc_ae_eq_ioo u s),
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1 with η
    by_cases hη : η ∈ Ioo u s
    · have hη_uv : η ∈ Ioc u v := ⟨hη.1, hη.2.le.trans hs.2⟩
      simp [Ψ, S, indicator_of_mem hη, indicator_of_mem hη_uv,
        indicator_of_mem (show (s, η) ∈ S from hη.2)]
    · simp only [mem_Ioo, not_and_or, not_lt] at hη
      rcases hη with hle | hge
      · rw [indicator_of_notMem (fun h : η ∈ Ioo u s ↦ not_lt.mpr hle h.1),
          indicator_of_notMem (fun h : η ∈ Ioc u v ↦ not_lt.mpr hle h.1)]
      · dsimp only [Ψ]
        rw [indicator_of_notMem (fun h : η ∈ Ioo u s ↦ not_lt.mpr hge h.2)]
        by_cases hη_uv : η ∈ Ioc u v
        · rw [indicator_of_mem hη_uv,
            indicator_of_notMem (show (s, η) ∉ S by simp [S]; linarith)]
        · rw [indicator_of_notMem hη_uv]
  have hR : ∀ η ∈ Ioc u v, (∫ s in η..v, Φ s η) = ∫ s in Ioc u v, Ψ (s, η) := by
    intro η hη
    rw [intervalIntegral.integral_of_le hη.2,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1 with s
    by_cases hs : s ∈ Ioc η v
    · have hs_uv : s ∈ Ioc u v := ⟨hη.1.trans hs.1, hs.2⟩
      simp [Ψ, S, indicator_of_mem hs, indicator_of_mem hs_uv,
        indicator_of_mem (show (s, η) ∈ S from hs.1)]
    · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with hle | hgt
      · dsimp only [Ψ]
        rw [indicator_of_notMem (fun h : s ∈ Ioc η v ↦ not_lt.mpr hle h.1)]
        by_cases hs_uv : s ∈ Ioc u v
        · rw [indicator_of_mem hs_uv,
            indicator_of_notMem (show (s, η) ∉ S by simp [S]; linarith)]
        · rw [indicator_of_notMem hs_uv]
      · rw [indicator_of_notMem (fun h : s ∈ Ioc η v ↦ not_le.mpr hgt h.2),
          indicator_of_notMem (fun h : s ∈ Ioc u v ↦ not_le.mpr hgt h.2)]
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hL,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hR,
    ← MeasureTheory.integral_prod Ψ hΨ_int, MeasureTheory.integral_prod_symm Ψ hΨ_int]

private noncomputable def toEuclideanCLMLin' (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] (StateVec q →L[ℝ] StateVec p) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' M₁ M₂ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.add_mulVec M₁ M₂ (WithLp.ofLp x))
  map_smul' c M :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.smul_mulVec c M (WithLp.ofLp x))

private lemma continuous_toEuclideanCLM' {p q : ℕ} :
    Continuous (fun M : Matrix (Fin p) (Fin q) ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) :=
  (toEuclideanCLMLin' p q).continuous_of_finiteDimensional

/-- Joint integrability of `(s, η) ↦ K(s, η) z(η)` on `[a, b] × [a, b]` for continuous matrix
kernels `K` and `z : L2State a b n`. -/
theorem integrableOn_uncurry_matVec_Icc {a b : ℝ} {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntegrableOn (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin (z x.2)) (Icc a b ×ˢ Icc a b) := by
  have hK_op : ContinuousOn
      (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM'.comp_continuousOn hK
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_op
  set C₀ := max C 0
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have hbound : IntegrableOn (fun x : ℝ × ℝ ↦ C₀ * ‖z x.2‖) (Icc a b ×ˢ Icc a b) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (hz_int.norm.comp_snd (volume.restrict (Icc a b))).const_mul C₀
  refine hbound.mono' ?_ ?_
  · have hz_meas : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z x.2)
        (volume.restrict (Icc a b ×ˢ Icc a b)) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      exact (Lp.aestronglyMeasurable z).comp_snd
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hK_op.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).prodMk hz_meas)
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
    calc ‖(K x.1 x.2).toEuclideanLin (z x.2)‖
        ≤ ‖(K x.1 x.2).toEuclideanLin.toContinuousLinearMap‖ * ‖z x.2‖ :=
          (K x.1 x.2).toEuclideanLin.toContinuousLinearMap.le_opNorm (z x.2)
      _ ≤ C₀ * ‖z x.2‖ :=
          mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)

/-- Composition of two partial integral kernel parameter tuples
`(A, B₁, B₂, D, C₁, C₂) × (P, Q₁, Q₂, S, R₁, R₂)` from Lemma 4 (Eq. (17)). -/
@[expose] noncomputable def piCompose (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    PIParams a b m n where
  P := K₁.P * K₂.P + matrixIntervalIntegral a b (fun s ↦ K₁.Q1 s * K₂.Q2 s)
  Q1 := fun s ↦ K₁.P * K₂.Q1 s + K₁.Q1 s * K₂.S s +
    matrixIntervalIntegral s b (fun η ↦ K₁.Q1 η * K₂.R1 η s) +
    matrixIntervalIntegral a s (fun η ↦ K₁.Q1 η * K₂.R2 η s)
  Q2 := fun s ↦ K₁.Q2 s * K₂.P + K₁.S s * K₂.Q2 s +
    matrixIntervalIntegral a s (fun η ↦ K₁.R1 s η * K₂.Q2 η) +
    matrixIntervalIntegral s b (fun η ↦ K₁.R2 s η * K₂.Q2 η)
  S := fun s ↦ K₁.S s * K₂.S s
  R1 := fun s η ↦ K₁.Q2 s * K₂.Q1 η + K₁.S s * K₂.R1 s η + K₁.R1 s η * K₂.S η +
    matrixIntervalIntegral a η (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η) +
    matrixIntervalIntegral η s (fun θ ↦ K₁.R1 s θ * K₂.R1 θ η) +
    matrixIntervalIntegral s b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)
  R2 := fun s η ↦ K₁.Q2 s * K₂.Q1 η + K₁.S s * K₂.R2 s η + K₁.R2 s η * K₂.S η +
    matrixIntervalIntegral a s (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η) +
    matrixIntervalIntegral s η (fun θ ↦ K₁.R2 s θ * K₂.R2 θ η) +
    matrixIntervalIntegral η b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)
  continuousOn_Q1 := by
    refine (((continuousOn_matrix_mul continuousOn_const K₂.continuousOn_Q1).add
      (continuousOn_matrix_mul K₁.continuousOn_Q1 K₂.continuousOn_S)).add ?_).add ?_
    · refine continuousOn_param_matrixIntervalIntegral isCompact_Icc
        continuousOn_id continuousOn_const (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
        (F := fun s η ↦ K₁.Q1 η * K₂.R1 η s) ?_
      exact continuousOn_matrix_mul
        (K₁.continuousOn_Q1.comp continuousOn_snd (fun _ hp ↦ hp.2))
        (K₂.continuousOn_R1.comp (continuous_snd.prodMk continuous_fst).continuousOn
          (fun _ hp ↦ ⟨hp.2, hp.1⟩))
    · refine continuousOn_param_matrixIntervalIntegral isCompact_Icc
        continuousOn_const continuousOn_id (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
        (F := fun s η ↦ K₁.Q1 η * K₂.R2 η s) ?_
      exact continuousOn_matrix_mul
        (K₁.continuousOn_Q1.comp continuousOn_snd (fun _ hp ↦ hp.2))
        (K₂.continuousOn_R2.comp (continuous_snd.prodMk continuous_fst).continuousOn
          (fun _ hp ↦ ⟨hp.2, hp.1⟩))
  continuousOn_Q2 := by
    refine (((continuousOn_matrix_mul K₁.continuousOn_Q2 continuousOn_const).add
      (continuousOn_matrix_mul K₁.continuousOn_S K₂.continuousOn_Q2)).add ?_).add ?_
    · refine continuousOn_param_matrixIntervalIntegral isCompact_Icc
        continuousOn_const continuousOn_id (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
        (F := fun s η ↦ K₁.R1 s η * K₂.Q2 η) ?_
      exact continuousOn_matrix_mul
        (K₁.continuousOn_R1.comp continuousOn_id (fun _ hp ↦ hp))
        (K₂.continuousOn_Q2.comp continuousOn_snd (fun _ hp ↦ hp.2))
    · refine continuousOn_param_matrixIntervalIntegral isCompact_Icc
        continuousOn_id continuousOn_const (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
        (F := fun s η ↦ K₁.R2 s η * K₂.Q2 η) ?_
      exact continuousOn_matrix_mul
        (K₁.continuousOn_R2.comp continuousOn_id (fun _ hp ↦ hp))
        (K₂.continuousOn_Q2.comp continuousOn_snd (fun _ hp ↦ hp.2))
  continuousOn_S := continuousOn_matrix_mul K₁.continuousOn_S K₂.continuousOn_S
  continuousOn_R1 := by
    have hK₁R1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₁.R1 p.1.1 p.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₁.continuousOn_R1.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
    have hK₁R2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₁.R2 p.1.1 p.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₁.continuousOn_R2.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
    have hK₂R1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₂.R1 p.2 p.1.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₂.continuousOn_R1.comp (continuous_snd.prodMk continuous_fst.snd).continuousOn
        (fun _ hp ↦ ⟨hp.2, hp.1.2⟩)
    have hK₂R2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₂.R2 p.2 p.1.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₂.continuousOn_R2.comp (continuous_snd.prodMk continuous_fst.snd).continuousOn
        (fun _ hp ↦ ⟨hp.2, hp.1.2⟩)
    have hI_a_η := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_const continuousOn_snd
      (fun _ hp ↦ ⟨le_rfl, hp.2.1, hp.2.2⟩) (F := fun p θ ↦ K₁.R1 p.1 θ * K₂.R2 θ p.2)
      (continuousOn_matrix_mul hK₁R1 hK₂R2)
    have hI_a_s := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_const continuousOn_fst
      (fun _ hp ↦ ⟨le_rfl, hp.1.1, hp.1.2⟩) (F := fun p θ ↦ K₁.R1 p.1 θ * K₂.R1 θ p.2)
      (continuousOn_matrix_mul hK₁R1 hK₂R1)
    have hI_a_η' := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_const continuousOn_snd
      (fun _ hp ↦ ⟨le_rfl, hp.2.1, hp.2.2⟩) (F := fun p θ ↦ K₁.R1 p.1 θ * K₂.R1 θ p.2)
      (continuousOn_matrix_mul hK₁R1 hK₂R1)
    have hI_η_s : ContinuousOn
        (fun p : ℝ × ℝ ↦ matrixIntervalIntegral p.2 p.1 (fun θ ↦ K₁.R1 p.1 θ * K₂.R1 θ p.2))
        (Icc a b ×ˢ Icc a b) := by
      refine (hI_a_s.sub hI_a_η').congr fun p hp ↦ ?_
      ext i j
      dsimp only [Pi.sub_apply, Matrix.sub_apply, matrixIntervalIntegral_apply]
      have hcont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (K₁.R1 q.1.1 q.2 * K₂.R1 q.2 q.1.2) i j)
          ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
        (continuous_apply_apply i j).comp_continuousOn (continuousOn_matrix_mul hK₁R1 hK₂R1)
      have h1 : IntervalIntegrable (fun θ ↦ (K₁.R1 p.1 θ * K₂.R1 θ p.2) i j) volume a p.2 :=
        ContinuousOn.intervalIntegrable_of_Icc hp.2.1
          (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ hθ ↦ ⟨hp, ⟨hθ.1, hθ.2.trans hp.2.2⟩⟩))
      have h2 : IntervalIntegrable (fun θ ↦ (K₁.R1 p.1 θ * K₂.R1 θ p.2) i j) volume p.2 p.1 := by
        by_cases hηs : p.2 ≤ p.1
        · exact ContinuousOn.intervalIntegrable_of_Icc hηs
            (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun _ hθ ↦ ⟨hp, ⟨hp.2.1.trans hθ.1, hθ.2.trans hp.1.2⟩⟩))
        · push Not at hηs
          exact (ContinuousOn.intervalIntegrable_of_Icc hηs.le
            (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun _ hθ ↦ ⟨hp, ⟨hp.1.1.trans hθ.1, hθ.2.trans hp.2.2⟩⟩))).symm
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
    have hI_s_b := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_fst continuousOn_const
      (fun _ hp ↦ ⟨hp.1.1, hp.1.2, le_rfl⟩) (F := fun p θ ↦ K₁.R2 p.1 θ * K₂.R1 θ p.2)
      (continuousOn_matrix_mul hK₁R2 hK₂R1)
    have hbase : ContinuousOn (fun p : ℝ × ℝ ↦
        K₁.Q2 p.1 * K₂.Q1 p.2 + K₁.S p.1 * K₂.R1 p.1 p.2 + K₁.R1 p.1 p.2 * K₂.S p.2)
        (Icc a b ×ˢ Icc a b) :=
      ((continuousOn_matrix_mul
        (K₁.continuousOn_Q2.comp continuousOn_fst (fun _ h ↦ (mem_prod.mp h).1))
        (K₂.continuousOn_Q1.comp continuousOn_snd (fun _ h ↦ (mem_prod.mp h).2))).add
        (continuousOn_matrix_mul
          (K₁.continuousOn_S.comp continuousOn_fst (fun _ h ↦ (mem_prod.mp h).1))
          K₂.continuousOn_R1)).add
        (continuousOn_matrix_mul
          K₁.continuousOn_R1
          (K₂.continuousOn_S.comp continuousOn_snd (fun _ h ↦ (mem_prod.mp h).2)))
    exact ((hbase.add hI_a_η).add hI_η_s).add hI_s_b
  continuousOn_R2 := by
    have hK₁R1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₁.R1 p.1.1 p.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₁.continuousOn_R1.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
    have hK₁R2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₁.R2 p.1.1 p.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₁.continuousOn_R2.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
    have hK₂R1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₂.R1 p.2 p.1.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₂.continuousOn_R1.comp (continuous_snd.prodMk continuous_fst.snd).continuousOn
        (fun _ hp ↦ ⟨hp.2, hp.1.2⟩)
    have hK₂R2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K₂.R2 p.2 p.1.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      K₂.continuousOn_R2.comp (continuous_snd.prodMk continuous_fst.snd).continuousOn
        (fun _ hp ↦ ⟨hp.2, hp.1.2⟩)
    have hI_a_s := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_const continuousOn_fst
      (fun _ hp ↦ ⟨le_rfl, hp.1.1, hp.1.2⟩) (F := fun p θ ↦ K₁.R1 p.1 θ * K₂.R2 θ p.2)
      (continuousOn_matrix_mul hK₁R1 hK₂R2)
    have hI_a_η := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_const continuousOn_snd
      (fun _ hp ↦ ⟨le_rfl, hp.2.1, hp.2.2⟩) (F := fun p θ ↦ K₁.R2 p.1 θ * K₂.R2 θ p.2)
      (continuousOn_matrix_mul hK₁R2 hK₂R2)
    have hI_a_s' := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_const continuousOn_fst
      (fun _ hp ↦ ⟨le_rfl, hp.1.1, hp.1.2⟩) (F := fun p θ ↦ K₁.R2 p.1 θ * K₂.R2 θ p.2)
      (continuousOn_matrix_mul hK₁R2 hK₂R2)
    have hI_s_η : ContinuousOn
        (fun p : ℝ × ℝ ↦ matrixIntervalIntegral p.1 p.2 (fun θ ↦ K₁.R2 p.1 θ * K₂.R2 θ p.2))
        (Icc a b ×ˢ Icc a b) := by
      refine (hI_a_η.sub hI_a_s').congr fun p hp ↦ ?_
      ext i j
      dsimp only [Pi.sub_apply, Matrix.sub_apply, matrixIntervalIntegral_apply]
      have hcont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (K₁.R2 q.1.1 q.2 * K₂.R2 q.2 q.1.2) i j)
          ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
        (continuous_apply_apply i j).comp_continuousOn (continuousOn_matrix_mul hK₁R2 hK₂R2)
      have h1 : IntervalIntegrable (fun θ ↦ (K₁.R2 p.1 θ * K₂.R2 θ p.2) i j) volume a p.1 :=
        ContinuousOn.intervalIntegrable_of_Icc hp.1.1
          (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ hθ ↦ ⟨hp, ⟨hθ.1, hθ.2.trans hp.1.2⟩⟩))
      have h2 : IntervalIntegrable (fun θ ↦ (K₁.R2 p.1 θ * K₂.R2 θ p.2) i j) volume p.1 p.2 := by
        by_cases hsη : p.1 ≤ p.2
        · exact ContinuousOn.intervalIntegrable_of_Icc hsη
            (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun _ hθ ↦ ⟨hp, ⟨hp.1.1.trans hθ.1, hθ.2.trans hp.2.2⟩⟩))
        · push Not at hsη
          exact (ContinuousOn.intervalIntegrable_of_Icc hsη.le
            (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun _ hθ ↦ ⟨hp, ⟨hp.2.1.trans hθ.1, hθ.2.trans hp.1.2⟩⟩))).symm
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
    have hI_η_b := continuousOn_param_matrixIntervalIntegral
      (isCompact_Icc.prod isCompact_Icc) continuousOn_snd continuousOn_const
      (fun _ hp ↦ ⟨hp.2.1, hp.2.2, le_rfl⟩) (F := fun p θ ↦ K₁.R2 p.1 θ * K₂.R1 θ p.2)
      (continuousOn_matrix_mul hK₁R2 hK₂R1)
    have hbase : ContinuousOn (fun p : ℝ × ℝ ↦
        K₁.Q2 p.1 * K₂.Q1 p.2 + K₁.S p.1 * K₂.R2 p.1 p.2 + K₁.R2 p.1 p.2 * K₂.S p.2)
        (Icc a b ×ˢ Icc a b) :=
      ((continuousOn_matrix_mul
        (K₁.continuousOn_Q2.comp continuousOn_fst (fun _ h ↦ (mem_prod.mp h).1))
        (K₂.continuousOn_Q1.comp continuousOn_snd (fun _ h ↦ (mem_prod.mp h).2))).add
        (continuousOn_matrix_mul
          (K₁.continuousOn_S.comp continuousOn_fst (fun _ h ↦ (mem_prod.mp h).1))
          K₂.continuousOn_R2)).add
        (continuousOn_matrix_mul
          K₁.continuousOn_R2
          (K₂.continuousOn_S.comp continuousOn_snd (fun _ h ↦ (mem_prod.mp h).2)))
    exact ((hbase.add hI_a_s).add hI_s_η).add hI_η_b

@[simp] theorem piCompose_P (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    (piCompose a b K₁ K₂).P =
      K₁.P * K₂.P + matrixIntervalIntegral a b (fun s ↦ K₁.Q1 s * K₂.Q2 s) := rfl

@[simp] theorem piCompose_Q1 (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (piCompose a b K₁ K₂).Q1 s = K₁.P * K₂.Q1 s + K₁.Q1 s * K₂.S s +
      matrixIntervalIntegral s b (fun η ↦ K₁.Q1 η * K₂.R1 η s) +
      matrixIntervalIntegral a s (fun η ↦ K₁.Q1 η * K₂.R2 η s) := rfl

@[simp] theorem piCompose_Q2 (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (piCompose a b K₁ K₂).Q2 s = K₁.Q2 s * K₂.P + K₁.S s * K₂.Q2 s +
      matrixIntervalIntegral a s (fun η ↦ K₁.R1 s η * K₂.Q2 η) +
      matrixIntervalIntegral s b (fun η ↦ K₁.R2 s η * K₂.Q2 η) := rfl

@[simp] theorem piCompose_S (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (piCompose a b K₁ K₂).S s = K₁.S s * K₂.S s := rfl

@[simp] theorem piCompose_R1 (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s η : ℝ) :
    (piCompose a b K₁ K₂).R1 s η = K₁.Q2 s * K₂.Q1 η + K₁.S s * K₂.R1 s η + K₁.R1 s η * K₂.S η +
      matrixIntervalIntegral a η (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η) +
      matrixIntervalIntegral η s (fun θ ↦ K₁.R1 s θ * K₂.R1 θ η) +
      matrixIntervalIntegral s b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η) := rfl

@[simp] theorem piCompose_R2 (a b : ℝ) {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s η : ℝ) :
    (piCompose a b K₁ K₂).R2 s η = K₁.Q2 s * K₂.Q1 η + K₁.S s * K₂.R2 s η + K₁.R2 s η * K₂.S η +
      matrixIntervalIntegral a s (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η) +
      matrixIntervalIntegral s η (fun θ ↦ K₁.R2 s θ * K₂.R2 θ η) +
      matrixIntervalIntegral η b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η) := rfl

/-- Adjoint of a partial integral kernel parameter tuple
`(P, Q₁, Q₂, S, R₁, R₂)* = (Pᵀ, Q₂ᵀ, Q₁ᵀ, Sᵀ, R₂ᵀ(η, s), R₁ᵀ(η, s))`
from Lemma 5 (Eq. (21)). -/
@[expose] def piAdjoint {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) : PIParams a b m n where
  P := K.Pᵀ
  Q1 := fun s ↦ (K.Q2 s)ᵀ
  Q2 := fun s ↦ (K.Q1 s)ᵀ
  S := fun s ↦ (K.S s)ᵀ
  R1 := fun s η ↦ (K.R2 η s)ᵀ
  R2 := fun s η ↦ (K.R1 η s)ᵀ
  continuousOn_Q1 :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn K.continuousOn_Q2
  continuousOn_Q2 :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn K.continuousOn_Q1
  continuousOn_S :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn K.continuousOn_S
  continuousOn_R1 :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn
        (K.continuousOn_R2.comp (continuous_snd.prodMk continuous_fst).continuousOn
          (fun _ hp ↦ ⟨hp.2, hp.1⟩))
  continuousOn_R2 :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn
        (K.continuousOn_R1.comp (continuous_snd.prodMk continuous_fst).continuousOn
          (fun _ hp ↦ ⟨hp.2, hp.1⟩))

@[simp] theorem piAdjoint_P {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) :
    (piAdjoint K).P = K.Pᵀ := rfl

@[simp] theorem piAdjoint_Q1 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s : ℝ) :
    (piAdjoint K).Q1 s = (K.Q2 s)ᵀ := rfl

@[simp] theorem piAdjoint_Q2 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s : ℝ) :
    (piAdjoint K).Q2 s = (K.Q1 s)ᵀ := rfl

@[simp] theorem piAdjoint_S {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s : ℝ) :
    (piAdjoint K).S s = (K.S s)ᵀ := rfl

@[simp] theorem piAdjoint_R1 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s η : ℝ) :
    (piAdjoint K).R1 s η = (K.R2 η s)ᵀ := rfl

@[simp] theorem piAdjoint_R2 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s η : ℝ) :
    (piAdjoint K).R2 s η = (K.R1 η s)ᵀ := rfl

@[simp] theorem piAdjoint_piAdjoint {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) :
    piAdjoint (piAdjoint K) = K := by
  ext <;> simp

@[simp] theorem piAdjoint_add {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    piAdjoint (K₁ + K₂) = piAdjoint K₁ + piAdjoint K₂ := by
  ext i j
  · change (K₁.P + K₂.P)ᵀ _ _ = K₁.Pᵀ _ _ + K₂.Pᵀ _ _; simp
  · change (K₁.Q2 _ + K₂.Q2 _)ᵀ _ _ = (K₁.Q2 _)ᵀ _ _ + (K₂.Q2 _)ᵀ _ _; simp
  · change (K₁.Q1 _ + K₂.Q1 _)ᵀ _ _ = (K₁.Q1 _)ᵀ _ _ + (K₂.Q1 _)ᵀ _ _; simp
  · change (K₁.S _ + K₂.S _)ᵀ _ _ = (K₁.S _)ᵀ _ _ + (K₂.S _)ᵀ _ _; simp
  · change (K₁.R2 _ _ + K₂.R2 _ _)ᵀ _ _ = (K₁.R2 _ _)ᵀ _ _ + (K₂.R2 _ _)ᵀ _ _; simp
  · change (K₁.R1 _ _ + K₂.R1 _ _)ᵀ _ _ = (K₁.R1 _ _)ᵀ _ _ + (K₂.R1 _ _)ᵀ _ _; simp

@[simp] theorem piAdjoint_smul {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) :
    piAdjoint (c • K) = c • piAdjoint K := by
  ext i j
  · change (c • K.P)ᵀ _ _ = c * K.Pᵀ _ _; simp
  · change (c • K.Q2 _)ᵀ _ _ = c * (K.Q2 _)ᵀ _ _; simp
  · change (c • K.Q1 _)ᵀ _ _ = c * (K.Q1 _)ᵀ _ _; simp
  · change (c • K.S _)ᵀ _ _ = c * (K.S _)ᵀ _ _; simp
  · change (c • K.R2 _ _)ᵀ _ _ = c * (K.R2 _ _)ᵀ _ _; simp
  · change (c • K.R1 _ _)ᵀ _ _ = c * (K.R1 _ _)ᵀ _ _; simp

private lemma inner_toEuclideanLin_eq_transpose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : StateVec p) (y : StateVec q) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

end

end Papers.arxiv_1812_07186

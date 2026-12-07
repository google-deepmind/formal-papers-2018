module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_1803_04916.ContinuousModel
public import Papers.arxiv_1803_04916.DiscreteModel

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Model A and Discretized Model B Entropic Uncertainty Relations

Formalizes Sections 3.D and discretized 4.C of Luca Curcuraci, *"On non-commutativity in quantum
theory (II): toy models for non-commutative kinematics"* (`arXiv:1803.04916v2`,
`b2.tex`, CC0 1.0 Universal), under standard Lean axioms:
walk laws and mixtures (`walkStepProb`, `walkStepMixture`, `condVelMixtureTwoLevel`),
fiber entropy on general `[MeasurableSpace Ω]` (`sum_condProb_selection_eq_one`,
`condEntropyRVReal_eq_sum_fiber_negMulLog`, `le_condEntropyRVReal_of_forall_fiber`), Model A
(`modelAEntropyBound`, `modelACondSpaceMeasure`, `modelASpaceNext`,
`condProb_modelA_vel_eq_walkStepMixture`, `condProb_modelA_vel_eq_condVelMixtureTwoLevel`,
`entropic_uncertainty_modelA`, `entropic_uncertainty_modelA_canonical`,
`modelAEntropyBound_const`), Section 3.D Eq. (18) erratum (`literalEq18Bound`,
`literalEq18Bound_lt_modelAEntropyBound` — printed Eq. (18) puts $\min_{i,j}$ inside $\sum_c$,
vanishing for $|s_{i_0} - s_{i_1}| > 2$), and discretized Model B (`modelBCondSpaceMeasure`,
`discretizedModelBEntropyBound`, `entropic_uncertainty_discretizedModelB`,
`discretizedModelBEntropyBound_twoBin_pos`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_1803_04916

/-! ### Section 3.D: Random-Walk Step Entropy and Mixture Decompositions -/

/-- Single-step velocity transition probability mass $\nu_{p, s, a}(c)$. -/
def walkStepProb (p : ℝ) (s a c : ℤ) : ℝ :=
  if a + c = s + 1 then p else if a + c = s - 1 then 1 - p else 0
lemma walkStepProb_def (p : ℝ) (s a c : ℤ) :
    walkStepProb p s a c = if a + c = s + 1 then p else if a + c = s - 1 then 1 - p else 0 := rfl
@[simp, grind =] lemma walkStepProb_add_one (p : ℝ) (s a : ℤ) :
    walkStepProb p s a (s - a + 1) = p := by
  rw [walkStepProb_def]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma walkStepProb_sub_one (p : ℝ) (s a : ℤ) :
    walkStepProb p s a (s - a - 1) = 1 - p := by
  rw [walkStepProb_def]; split_ifs <;> first | rfl | omega
/-- Outside $c = s - a \pm 1$, `walkStepProb p s a c` vanishes. -/
theorem walkStepProb_of_ne (p : ℝ) (s a c : ℤ) (h1 : c ≠ s - a + 1) (h2 : c ≠ s - a - 1) :
    walkStepProb p s a c = 0 := by rw [walkStepProb_def]; split_ifs <;> first | rfl | omega
/-- For $p \in [0, 1]$, `walkStepProb p s a c` is nonnegative. -/
theorem walkStepProb_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s a c : ℤ) :
    0 ≤ walkStepProb p s a c := by rw [walkStepProb_def]; split_ifs <;> linarith
/-- For $p \in [0, 1]$, `walkStepProb p s a c ≤ 1`. -/
theorem walkStepProb_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s a c : ℤ) :
    walkStepProb p s a c ≤ 1 := by rw [walkStepProb_def]; split_ifs <;> linarith

private lemma sum_of_support_two (f : ℤ → ℝ) (S : Finset ℤ) {a b : ℤ} (hne : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (h0 : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c ∈ S, f c = f a + f b := by
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
    ⟨hne.symm, hb⟩), ← add_assoc, Finset.sum_eq_zero fun c hc ↦ h0 c (Finset.mem_erase.mp
    (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1, add_zero]

/-- Over any finite set containing $s - a \pm 1$, `walkStepProb p s a` sums to $1$. -/
theorem sum_walkStepProb_eq_one (p : ℝ) (s a : ℤ) (supportV : Finset ℤ)
    (h_up : s - a + 1 ∈ supportV) (h_down : s - a - 1 ∈ supportV) :
    ∑ c ∈ supportV, walkStepProb p s a c = 1 := by
  rw [sum_of_support_two _ supportV (by omega) h_up h_down (walkStepProb_of_ne p s a),
    walkStepProb_add_one, walkStepProb_sub_one]; ring
/-- Over any finite set containing $s - a \pm 1$, `walkStepProb` entropy equals `binEntropy`. -/
theorem sum_negMulLog_walkStepProb_eq_binEntropy (p : ℝ) (s a : ℤ) (supportV : Finset ℤ)
    (h_up : s - a + 1 ∈ supportV) (h_down : s - a - 1 ∈ supportV) :
    ∑ c ∈ supportV, Real.negMulLog (walkStepProb p s a c) = Real.binEntropy p := by
  rw [sum_of_support_two _ supportV (by omega) h_up h_down (fun c h1 h2 ↦ by
      rw [walkStepProb_of_ne p s a c h1 h2, Real.negMulLog_zero]), walkStepProb_add_one,
    walkStepProb_sub_one, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
/-- For $p \in (0, 1)$, the Shannon entropy of `walkStepProb p s a` is strictly positive. -/
theorem sum_negMulLog_walkStepProb_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (s a : ℤ)
    (supportV : Finset ℤ) (h_up : s - a + 1 ∈ supportV) (h_down : s - a - 1 ∈ supportV) :
    0 < ∑ c ∈ supportV, Real.negMulLog (walkStepProb p s a c) :=
  sum_negMulLog_walkStepProb_eq_binEntropy p s a supportV h_up h_down ▸
    Real.binEntropy_pos hp₀ hp₁
/-- The Shannon entropy of `walkStepProb p s a` vanishes iff $p = 0$ or $p = 1$. -/
theorem sum_negMulLog_walkStepProb_eq_zero_iff (p : ℝ) (s a : ℤ) (supportV : Finset ℤ)
    (h_up : s - a + 1 ∈ supportV) (h_down : s - a - 1 ∈ supportV) :
    (∑ c ∈ supportV, Real.negMulLog (walkStepProb p s a c) = 0) ↔ p = 0 ∨ p = 1 :=
  sum_negMulLog_walkStepProb_eq_binEntropy p s a supportV h_up h_down ▸ Real.binEntropy_eq_zero

/-- Convex mixture $\sum_i \gamma(i) \nu_{p_i, s_i, a}(c)$ of single-step walk distributions. -/
def walkStepMixture {M : ℕ} (p : Fin M → ℝ) (s : Fin M → ℤ) (γ : Fin M → ℝ) (a c : ℤ) : ℝ :=
  ∑ i : Fin M, γ i * walkStepProb (p i) (s i) a c
lemma walkStepMixture_def {M : ℕ} (p : Fin M → ℝ) (s : Fin M → ℤ) (γ : Fin M → ℝ) (a c : ℤ) :
    walkStepMixture p s γ a c = ∑ i : Fin M, γ i * walkStepProb (p i) (s i) a c := rfl
@[simp, grind =] lemma walkStepMixture_apply {M : ℕ} (p : Fin M → ℝ) (s : Fin M → ℤ)
    (γ : Fin M → ℝ) (a c : ℤ) :
    walkStepMixture p s γ a c = ∑ i : Fin M, γ i * walkStepProb (p i) (s i) a c := rfl
/-- Two-level conditional velocity mixture $\sum_i \gamma(i) \sum_j \eta(i, j, c) w(j)$. -/
def condVelMixtureTwoLevel {M : ℕ} (γ w : Fin M → ℝ) (η : Fin M → Fin M → ℤ → ℝ) (c : ℤ) : ℝ :=
  ∑ i : Fin M, γ i * ∑ j : Fin M, η i j c * w j
lemma condVelMixtureTwoLevel_def {M : ℕ} (γ w : Fin M → ℝ) (η : Fin M → Fin M → ℤ → ℝ) (c : ℤ) :
    condVelMixtureTwoLevel γ w η c = ∑ i : Fin M, γ i * ∑ j : Fin M, η i j c * w j := rfl
@[simp, grind =] lemma condVelMixtureTwoLevel_apply {M : ℕ} (γ w : Fin M → ℝ)
    (η : Fin M → Fin M → ℤ → ℝ) (c : ℤ) :
    condVelMixtureTwoLevel γ w η c = ∑ i : Fin M, γ i * ∑ j : Fin M, η i j c * w j := rfl
/-- When $\eta(i, j, c) = \nu_{p_i, s_i, a}(c)$ is independent of $j$ and $\sum_j w(j) = 1$,
`condVelMixtureTwoLevel` reduces to `walkStepMixture`. -/
theorem condVelMixtureTwoLevel_eq_walkStepMixture {M : ℕ} (p : Fin M → ℝ) (s : Fin M → ℤ)
    (γ w : Fin M → ℝ) (η : Fin M → Fin M → ℤ → ℝ) (a c : ℤ) (hw : ∑ j : Fin M, w j = 1)
    (hη : ∀ i j : Fin M, η i j c = walkStepProb (p i) (s i) a c) :
    condVelMixtureTwoLevel γ w η c = walkStepMixture p s γ a c :=
  Finset.sum_congr rfl fun i _ ↦ by simp_rw [hη i, ← Finset.mul_sum, hw, mul_one]

/-! ### Conditional Normalization and Fiber Entropy on General Measurable Spaces -/

private lemma measurable_of_fintype_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
private lemma cond_real_apply_of_measurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (t ∩ s) := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, measureReal_def,
    Measure.restrict_apply' hs, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
private lemma meas_ne0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (h : μ.real s ≠ 0) : μ s ≠ 0 := fun h0 ↦ h (by simp [Measure.real, h0])
private lemma prod_measureReal_fst_preimage {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (f : Ω₁ → α) (a : α) : (P₁.prod P₂).real ((fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' {a}) =
      P₁.real (f ⁻¹' {a}) := by
  rw [show (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' {a} = (f ⁻¹' {a}) ×ˢ Set.univ by ext ω; simp,
    measureReal_prod_prod, probReal_univ, mul_one]
private lemma sum_measureReal_finset_preimage {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → α} (hf : Measurable f) (S : Finset α) (hS : ∀ ω, f ω ∈ S) :
    ∑ a ∈ S, μ.real (f ⁻¹' {a}) = 1 := by
  rw [← measureReal_biUnion_finset (fun a₁ _ a₂ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_iff]; rintro ω ⟨h₁, h₂⟩; exact hne (h₁.symm.trans h₂))
      (fun a _ ↦ hf (measurableSet_singleton a)),
    show (⋃ a ∈ S, f ⁻¹' {a}) = Set.univ by ext ω; simp [hS ω], probReal_univ]
private lemma sum_measureReal_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → α} (hf : Measurable f) : ∑ a : α, μ.real (f ⁻¹' {a}) = 1 :=
  sum_measureReal_finset_preimage μ hf Finset.univ fun _ ↦ Finset.mem_univ _

/-- Conditional probability normalization over measurable time-$N$ selection $I_N$. -/
theorem sum_condProb_selection_eq_one {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P_s : Measure Ω)
    [IsFiniteMeasure P_s] (I_N : Ω → Fin M) (hI : Measurable I_N) (X_N : Ω → ℤ) (a : ℤ)
    (ha : P_s (X_N ⁻¹' {a}) ≠ 0) : ∑ j : Fin M, (P_s[|X_N ⁻¹' {a}]).real (I_N ⁻¹' {j}) = 1 :=
  let _ := ProbabilityTheory.cond_isProbabilityMeasure ha; sum_measureReal_preimage_singleton _ hI
/-- Conditional probability normalization over measurable time-$(N+1)$ selection $I_{N+1}$. -/
theorem sum_condProb_nextSelection_eq_one {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P_s : Measure Ω) [IsFiniteMeasure P_s] (I_succ : Ω → Fin M) (hI : Measurable I_succ)
    (X_N X_succ : Ω → ℤ) (a b : ℤ) (hab : P_s (X_succ ⁻¹' {b} ∩ X_N ⁻¹' {a}) ≠ 0) :
    ∑ i : Fin M, (P_s[|X_succ ⁻¹' {b} ∩ X_N ⁻¹' {a}]).real (I_succ ⁻¹' {i}) = 1 :=
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hab
  sum_measureReal_preimage_singleton _ hI
/-- Joint conditional normalization over measurable $(I_N, X_{N+1})$ given $V_N = c$. -/
theorem sum_condProb_selection_nextPos_eq_one {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P_s : Measure Ω) [IsFiniteMeasure P_s] (I_N : Ω → Fin M) (hI : Measurable I_N)
    (X_N X_succ : Ω → ℤ) (hX_succ_meas : Measurable X_succ) (supportX : Finset ℤ)
    (hX_succ : ∀ ω, X_succ ω ∈ supportX) (c : ℤ)
    (hc : P_s (discreteVelocity X_N X_succ ⁻¹' {c}) ≠ 0) : ∑ j : Fin M, ∑ d ∈ supportX,
      (P_s[|discreteVelocity X_N X_succ ⁻¹' {c}]).real (I_N ⁻¹' {j} ∩ X_succ ⁻¹' {d}) = 1 := by
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hc; rw [← Finset.sum_product']
  simp_rw [show ∀ jd : Fin M × ℤ, I_N ⁻¹' {jd.1} ∩ X_succ ⁻¹' {jd.2} =
    (fun ω ↦ (I_N ω, X_succ ω)) ⁻¹' {jd} from fun ⟨j, d⟩ ↦ by ext ω; simp [Prod.ext_iff]]
  exact sum_measureReal_finset_preimage _ (hI.prodMk hX_succ_meas) (Finset.univ ×ˢ supportX)
    fun ω ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, hX_succ ω⟩

private lemma sum_mul_log_div_eq_mul_sum_negMulLog {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) :
    (∑ i : ι, f i * Real.log (c / f i)) = c * ∑ i : ι, Real.negMulLog (f i / c) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = 0; · simp [hfi]
  · rw [Real.negMulLog, Real.log_div hfi hc.ne', Real.log_div hc.ne' hfi]
    have := hc.ne'; field_simp; ring

/-- Fiber expansion of `condEntropyRVReal U V P` for measurable finite-alphabet maps. -/
theorem condEntropyRVReal_eq_sum_fiber_negMulLog {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : Measurable U) (hV : Measurable V) : condEntropyRVReal U V P = ∑ y : Y,
      P.real (V ⁻¹' {y}) * ∑ x : X, Real.negMulLog ((P[|V ⁻¹' {y}]).real (U ⁻¹' {x})) := by
  rw [condEntropyRVReal_def, condEntropyReal_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  set ρ := P.map fun ω ↦ (U ω, V ω)
  have hpair (x : X) : ρ.real {(x, y)} = P.real (V ⁻¹' {y} ∩ U ⁻¹' {x}) := by
    rw [measureReal_def, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton (x, y)),
      ← Set.singleton_prod_singleton, Set.mk_preimage_prod, ← measureReal_def, Set.inter_comm]
  have hsnd : ρ.snd.real {y} = P.real (V ⁻¹' {y}) := by
    rw [Measure.snd_map_prodMk hU hV, measureReal_def,
      Measure.map_apply hV (measurableSet_singleton y), ← measureReal_def]
  by_cases hy : P.real (V ⁻¹' {y}) = 0
  · rw [hy, zero_mul]; exact Finset.sum_eq_zero fun x _ ↦ by
      simp [hpair x ▸ measureReal_mono_null Set.inter_subset_left hy]
  · rw [sum_mul_log_div_eq_mul_sum_negMulLog (hsnd ▸ lt_of_le_of_ne measureReal_nonneg
        (Ne.symm hy)) (fun x : X ↦ ρ.real {(x, y)}), hsnd]
    exact congrArg _ <| Finset.sum_congr rfl fun x _ ↦ by rw [cond_real_apply_of_measurable P
      (hV (measurableSet_singleton y)), Set.inter_comm, ← hpair x, div_eq_inv_mul]

/-- Uniform fiber lower bound for `condEntropyRVReal U V P` on a probability space. -/
theorem le_condEntropyRVReal_of_forall_fiber {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (D : ℝ) (h_fiber : ∀ y : Y, P.real (V ⁻¹' {y}) ≠ 0 →
      D ≤ ∑ x : X, Real.negMulLog ((P[|V ⁻¹' {y}]).real (U ⁻¹' {x}))) :
    D ≤ condEntropyRVReal U V P := by
  rw [condEntropyRVReal_eq_sum_fiber_negMulLog U V P hU hV, ← one_mul D,
    ← sum_measureReal_preimage_singleton P hV, Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ ↦ if hy : P.real (V ⁻¹' {y}) = 0 then by simp [hy] else
    mul_le_mul_of_nonneg_left (h_fiber y hy) measureReal_nonneg

private lemma entropic_uncertainty_of_le_cond {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : Measurable U) (hV : Measurable V) {D : ℝ} (h_cond : D ≤ condEntropyRVReal U V P) :
    D ≤ condEntropyRVReal U V P ∧ D ≤ shannonEntropyRVReal U P ∧
      D ≤ shannonEntropyRVReal V P + shannonEntropyRVReal U P :=
  have _ : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hV_nn : 0 ≤ shannonEntropyRVReal V P :=
    shannonEntropyRVReal_def V P ▸ shannonEntropyReal_nonneg (P.map V)
  have h_U : D ≤ shannonEntropyRVReal U P :=
    h_cond.trans (condEntropyRVReal_le_shannonEntropyRVReal hU.aemeasurable hV.aemeasurable)
  ⟨h_cond, h_U, by linarith⟩

/-! ### Model A Entropic Uncertainty Bound and Unconditional Product-Space Proof -/

/-- Model A entropic uncertainty lower bound $D = \min_i \mathrm{Real.binEntropy}(p_i)$. -/
noncomputable def modelAEntropyBound (M : ℕ) [NeZero M] (p : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ Real.binEntropy (p i))
lemma modelAEntropyBound_def (M : ℕ) [NeZero M] (p : Fin M → ℝ) : modelAEntropyBound M p =
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ Real.binEntropy (p i)) := rfl
/-- For every walk index $i$, `modelAEntropyBound M p ≤ Real.binEntropy (p i)`. -/
theorem modelAEntropyBound_le (M : ℕ) [NeZero M] (p : Fin M → ℝ) (i : Fin M) :
    modelAEntropyBound M p ≤ Real.binEntropy (p i) :=
  Finset.inf'_le (fun j : Fin M ↦ Real.binEntropy (p j)) (Finset.mem_univ i)
@[simp, grind =] theorem le_modelAEntropyBound_iff (M : ℕ) [NeZero M] (p : Fin M → ℝ) (b : ℝ) :
    b ≤ modelAEntropyBound M p ↔ ∀ i : Fin M, b ≤ Real.binEntropy (p i) := by
  rw [modelAEntropyBound_def, Finset.le_inf'_iff]; simp
/-- When $p_i \in [0, 1]$ for all $i$, `modelAEntropyBound M p` is nonnegative. -/
theorem modelAEntropyBound_nonneg (M : ℕ) [NeZero M] {p : Fin M → ℝ}
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ modelAEntropyBound M p :=
  (le_modelAEntropyBound_iff M p 0).mpr fun i ↦ Real.binEntropy_nonneg (hp i).1 (hp i).2
/-- When $p_i \in (0, 1)$ for all $i$, `modelAEntropyBound M p` is strictly positive. -/
theorem modelAEntropyBound_pos (M : ℕ) [NeZero M] {p : Fin M → ℝ}
    (hp : ∀ i : Fin M, p i ∈ Set.Ioo (0 : ℝ) 1) : 0 < modelAEntropyBound M p := by
  rw [modelAEntropyBound_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ Real.binEntropy_pos (hp i).1 (hp i).2

private lemma sum_mul_negMulLog_le_sum_negMulLog_finset {ι α : Type*} [Fintype ι] (γ : ι → ℝ)
    (ν : ι → α → ℝ) (S : Finset α) (hγ_nonneg : ∀ i : ι, 0 ≤ γ i) (hγ_sum : ∑ i : ι, γ i = 1)
    (hν_nonneg : ∀ (i : ι) (c : α), 0 ≤ ν i c) : ∑ i : ι, γ i * (∑ c ∈ S,
      Real.negMulLog (ν i c)) ≤ ∑ c ∈ S, Real.negMulLog (∑ i : ι, γ i * ν i c) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun c _ ↦ by
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := γ) (p := fun i : ι ↦ ν i c) (fun i _ ↦ hγ_nonneg i) hγ_sum
      (fun i _ ↦ Set.mem_Ici.mpr (hν_nonneg i c))

/-- Concavity of discrete Shannon entropy on convex mixtures of nonnegative distributions. -/
theorem sum_mul_negMulLog_le_sum_negMulLog_mixture {M : ℕ} (γ : Fin M → ℝ) (ν : Fin M → ℤ → ℝ)
    (supportV : Finset ℤ) (hγ_nonneg : ∀ i : Fin M, 0 ≤ γ i) (hγ_sum : ∑ i : Fin M, γ i = 1)
    (hν_nonneg : ∀ (i : Fin M) (c : ℤ), 0 ≤ ν i c) : ∑ i : Fin M, γ i * (∑ c ∈ supportV,
      Real.negMulLog (ν i c)) ≤ ∑ c ∈ supportV, Real.negMulLog (∑ i : Fin M, γ i * ν i c) :=
  sum_mul_negMulLog_le_sum_negMulLog_finset γ ν supportV hγ_nonneg hγ_sum hν_nonneg

/-- Lower bound `modelAEntropyBound M p` on the Shannon entropy of `walkStepMixture p s γ a`. -/
theorem modelAEntropyBound_le_sum_negMulLog_walkStepMixture (M : ℕ) [NeZero M] (p : Fin M → ℝ)
    (s : Fin M → ℤ) (γ : Fin M → ℝ) (supportV : Finset ℤ) (a : ℤ)
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) (hγ_nonneg : ∀ i : Fin M, 0 ≤ γ i)
    (hγ_sum : ∑ i : Fin M, γ i = 1) (h_up : ∀ i : Fin M, s i - a + 1 ∈ supportV)
    (h_down : ∀ i : Fin M, s i - a - 1 ∈ supportV) :
    modelAEntropyBound M p ≤ ∑ c ∈ supportV, Real.negMulLog (walkStepMixture p s γ a c) := by
  have h_bin : (∑ i : Fin M, γ i * ∑ c ∈ supportV, Real.negMulLog (walkStepProb (p i) (s i) a c))
      = ∑ i : Fin M, γ i * Real.binEntropy (p i) := Finset.sum_congr rfl fun i _ ↦ by
    rw [sum_negMulLog_walkStepProb_eq_binEntropy (p i) (s i) a supportV (h_up i) (h_down i)]
  have h_min : modelAEntropyBound M p ≤ ∑ i : Fin M, γ i * Real.binEntropy (p i) := by
    rw [← one_mul (modelAEntropyBound M p), ← hγ_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (modelAEntropyBound_le M p i)
      (hγ_nonneg i)
  exact h_min.trans <| h_bin ▸ sum_mul_negMulLog_le_sum_negMulLog_mixture γ
    (fun i c ↦ walkStepProb (p i) (s i) a c) supportV hγ_nonneg hγ_sum
    (fun i c ↦ walkStepProb_nonneg (hp i).1 (hp i).2 (s i) a c)

/-- Identically distributed specialization of `modelAEntropyBound`. -/
@[simp] theorem modelAEntropyBound_const (M : ℕ) [NeZero M] (p₀ : ℝ) :
    modelAEntropyBound M (fun _ ↦ p₀) = Real.binEntropy p₀ := by
  rw [modelAEntropyBound_def, Finset.inf'_const]
/-- Explicit logarithm formula for the constant-parameter Model A entropy bound. -/
theorem modelAEntropyBound_const_eq_neg_mul_log (M : ℕ) [NeZero M] (p₀ : ℝ) :
    modelAEntropyBound M (fun _ ↦ p₀) = -p₀ * Real.log p₀ - (1 - p₀) * Real.log (1 - p₀) := by
  rw [modelAEntropyBound_const, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]; ring
/-- Positivity of `modelAEntropyBound M (fun _ ↦ p₀)` for $p_0 \in (0, 1)$. -/
theorem modelAEntropyBound_const_pos (M : ℕ) [NeZero M] {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    0 < modelAEntropyBound M (fun _ ↦ p₀) :=
  (modelAEntropyBound_const M p₀).symm ▸ Real.binEntropy_pos hp₀ hp₁
/-- Vanishing criterion for the constant-parameter Model A entropy bound. -/
theorem modelAEntropyBound_const_eq_zero_iff (M : ℕ) [NeZero M] (p₀ : ℝ) :
    modelAEntropyBound M (fun _ ↦ p₀) = 0 ↔ p₀ = 0 ∨ p₀ = 1 :=
  (modelAEntropyBound_const M p₀) ▸ Real.binEntropy_eq_zero

/-- Model A conditioned space product measure on `Ω_I × (Fin M → Bool)`, where walk `i` flips
upward (`true`) with probability `p i`. -/
noncomputable def modelACondSpaceMeasure {M : ℕ} {Ω_I : Type*} [MeasurableSpace Ω_I]
    (p : Fin M → ℝ) (P_I : Measure Ω_I) : Measure (Ω_I × (Fin M → Bool)) :=
  P_I.prod (Measure.pi fun i ↦ bernoulliStepMeasure (1 - p i))
lemma modelACondSpaceMeasure_def {M : ℕ} {Ω_I : Type*} [MeasurableSpace Ω_I] (p : Fin M → ℝ)
    (P_I : Measure Ω_I) : modelACondSpaceMeasure p P_I =
      P_I.prod (Measure.pi fun i ↦ bernoulliStepMeasure (1 - p i)) := rfl
private lemma bernoulliStep_prob_all {M : ℕ} {p : Fin M → ℝ}
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) (i : Fin M) :
    IsProbabilityMeasure (bernoulliStepMeasure (1 - p i)) :=
  isProbabilityMeasure_bernoulliStepMeasure (sub_nonneg.mpr (hp i).2) (sub_le_self 1 (hp i).1)
/-- `modelACondSpaceMeasure p P_I` is a probability measure whenever `P_I` is and
`p i ∈ [0, 1]`. -/
theorem isProbabilityMeasure_modelACondSpaceMeasure {M : ℕ} {Ω_I : Type*} [MeasurableSpace Ω_I]
    {p : Fin M → ℝ} (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1)
    (P_I : Measure Ω_I) [IsProbabilityMeasure P_I] :
    IsProbabilityMeasure (modelACondSpaceMeasure p P_I) :=
  have _ := bernoulliStep_prob_all hp; modelACondSpaceMeasure_def p P_I ▸ inferInstance
/-- Next-step space positions $S_{N+1}(i) = s_i \pm 1$ on `Fin M → Bool`. -/
def modelASpaceNext {M : ℕ} (s : Fin M → ℤ) (ω : Fin M → Bool) (i : Fin M) : ℤ :=
  s i + if ω i then 1 else -1
lemma modelASpaceNext_def {M : ℕ} (s : Fin M → ℤ) (ω : Fin M → Bool) (i : Fin M) :
    modelASpaceNext s ω i = s i + if ω i then 1 else -1 := rfl
@[simp, grind =] lemma modelASpaceNext_apply {M : ℕ} (s : Fin M → ℤ) (ω : Fin M → Bool)
    (i : Fin M) : modelASpaceNext s ω i = s i + if ω i then 1 else -1 := rfl

private lemma measureReal_pi_eval_preimage {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (S : Set α) :
    (Measure.pi μ).real ((fun f : ι → α ↦ f i) ⁻¹' S) = (μ i).real S := by
  classical
  have hset : (fun f : ι → α ↦ f i) ⁻¹' S = Set.univ.pi (fun j ↦ if j = i then S else .univ) :=
    Set.ext fun f ↦ by
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      exact ⟨fun h j ↦ by split_ifs with hj; exacts [hj ▸ h, trivial], fun h ↦ by simpa using h i⟩
  rw [Measure.real, hset, Measure.pi_pi, Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [Measure.real]

private lemma cond_prod_real_eq_sum_selection {ι Ω_I Ω_S Ω_X Ω_V : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω_I]
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X] (P_I : Measure Ω_I)
    [IsProbabilityMeasure P_I] (P_B : Measure Ω_S) [IsProbabilityMeasure P_B] {sel : Ω_I → ι}
    (hsel : Measurable sel) {X_I : Ω_I → Ω_X} (hXI : Measurable X_I) (V_N : Ω_I × Ω_S → Ω_V)
    (a : Ω_X) (v : Ω_V) (B : ι → Set Ω_S) (hB_meas : ∀ i : ι, MeasurableSet (B i))
    (h_inter : V_N ⁻¹' {v} ∩ (fun ω : Ω_I × Ω_S ↦ X_I ω.1) ⁻¹' {a} =
      ⋃ i : ι, (sel ⁻¹' {i} ∩ X_I ⁻¹' {a}) ×ˢ B i) :
    ((P_I.prod P_B)[|(fun ω : Ω_I × Ω_S ↦ X_I ω.1) ⁻¹' {a}]).real (V_N ⁻¹' {v}) =
      ∑ i : ι, (P_I[|X_I ⁻¹' {a}]).real (sel ⁻¹' {i}) * P_B.real (B i) := by
  have hpw : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun i ↦ (sel ⁻¹' {i} ∩ X_I ⁻¹' {a}) ×ˢ B i := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨⟨hi, _⟩, _⟩ ⟨⟨hj, _⟩, _⟩ ↦ hij (hi.symm.trans hj)
  rw [cond_real_apply_of_measurable (P_I.prod P_B) (s := (fun ω : Ω_I × Ω_S ↦ X_I ω.1) ⁻¹' {a})
      ((hXI.comp measurable_fst) (measurableSet_singleton a)), h_inter,
    show (⋃ i : ι, (sel ⁻¹' {i} ∩ X_I ⁻¹' {a}) ×ˢ B i) =
      ⋃ i ∈ Finset.univ, (sel ⁻¹' {i} ∩ X_I ⁻¹' {a}) ×ˢ B i by simp,
    measureReal_biUnion_finset hpw fun i _ ↦ ((hsel (measurableSet_singleton i)).inter
      (hXI (measurableSet_singleton a))).prod (hB_meas i), prod_measureReal_fst_preimage,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [measureReal_prod_prod,
    cond_real_apply_of_measurable P_I (hXI (measurableSet_singleton a)), mul_assoc]

private lemma le_condEntropy_prod_mixture {ι Ω_I Ω_S Ω_X Ω_V : Type*}
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω_I]
    [MeasurableSpace Ω_S] [Fintype Ω_X] [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X]
    [Fintype Ω_V] [MeasurableSpace Ω_V] [MeasurableSingletonClass Ω_V] (P_I : Measure Ω_I)
    [IsProbabilityMeasure P_I] (P_B : Measure Ω_S) [IsProbabilityMeasure P_B] {sel : Ω_I → ι}
    (hsel : Measurable sel) {X_I : Ω_I → Ω_X} (hXI : Measurable X_I) {V_N : Ω_I × Ω_S → Ω_V}
    (hVN : Measurable V_N) (B : Ω_X → ι → Ω_V → Set Ω_S)
    (hB_meas : ∀ a i v, MeasurableSet (B a i v)) (h_inter : ∀ a v, V_N ⁻¹' {v} ∩
      (fun ω : Ω_I × Ω_S ↦ X_I ω.1) ⁻¹' {a} = ⋃ i : ι, (sel ⁻¹' {i} ∩ X_I ⁻¹' {a}) ×ˢ B a i v)
    {D : ℝ} (hD : ∀ a i, D ≤ ∑ v : Ω_V, Real.negMulLog (P_B.real (B a i v))) :
    D ≤ condEntropyRVReal V_N (fun ω : Ω_I × Ω_S ↦ X_I ω.1) (P_I.prod P_B) := by
  let _ := Fintype.ofFinite ι
  refine le_condEntropyRVReal_of_forall_fiber V_N (fun ω ↦ X_I ω.1) (P_I.prod P_B) hVN
    (hXI.comp measurable_fst) D fun a ha ↦ ?_
  simp_rw [fun v ↦ cond_prod_real_eq_sum_selection P_I P_B hsel hXI V_N a v (B a · v)
    (fun i ↦ hB_meas a i v) (h_inter a v)]
  have _ := ProbabilityTheory.cond_isProbabilityMeasure <|
    meas_ne0 ((prod_measureReal_fst_preimage P_I P_B X_I a).symm ▸ ha)
  let γ : ι → ℝ := fun i ↦ (P_I[|X_I ⁻¹' {a}]).real (sel ⁻¹' {i})
  have hγ_sum := sum_measureReal_preimage_singleton (P_I[|X_I ⁻¹' {a}]) hsel
  have h_le : D ≤ ∑ i : ι, γ i * ∑ v : Ω_V, Real.negMulLog (P_B.real (B a i v)) := by
    rw [← one_mul D, ← hγ_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hD a i) measureReal_nonneg
  exact h_le.trans <| sum_mul_negMulLog_le_sum_negMulLog_finset γ (fun i v ↦ P_B.real (B a i v))
    Finset.univ (fun _ ↦ measureReal_nonneg) hγ_sum (fun _ _ ↦ measureReal_nonneg)

private lemma modelA_pi_step_real {M : ℕ} (p : Fin M → ℝ)
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) (s : Fin M → ℤ) (i : Fin M) (a' c : ℤ) :
    (Measure.pi fun k ↦ bernoulliStepMeasure (1 - p k)).real
        {ω_B : Fin M → Bool | modelASpaceNext s ω_B i - a' = c} =
      walkStepProb (p i) (s i) a' c := by
  have _ := bernoulliStep_prob_all hp
  let S : Set Bool := {b | s i + (if b then (1 : ℤ) else -1) - a' = c}
  rw [show {ω_B : Fin M → Bool | modelASpaceNext s ω_B i - a' = c} =
      (fun ω_B : Fin M → Bool ↦ ω_B i) ⁻¹' S from rfl, measureReal_pi_eval_preimage,
    walkStepProb_def]; split_ifs
  · rw [show S = {true} by ext b; cases b <;> simp [S] <;> omega,
      bernoulliStepMeasure_real_singleton_true (sub_le_self 1 (hp i).1)]; ring
  · rw [show S = {false} by ext b; cases b <;> simp [S] <;> omega,
      bernoulliStepMeasure_real_singleton_false (sub_nonneg.mpr (hp i).2)]
  · rw [show S = ∅ by ext b; cases b <;> simp [S] <;> omega, measureReal_empty]

private lemma modelA_vel_inter {M : ℕ} {Ω_I Ω_X Ω_V : Type*} (I_succ : Ω_I → Fin M)
    (X_I : Ω_I → Ω_X) (V_N : Ω_I × (Fin M → Bool) → Ω_V) (valX : Ω_X → ℤ) (valV : Ω_V → ℤ)
    (hvalV : Function.Injective valV) (s : Fin M → ℤ) (y₀ : ℤ) (h_vel : ∀ ω,
      valV (V_N ω) = modelASpaceNext s ω.2 (I_succ ω.1) - (valX (X_I ω.1) + y₀)) (a : Ω_X)
    (v : Ω_V) : V_N ⁻¹' {v} ∩ (fun ω : Ω_I × (Fin M → Bool) ↦ X_I ω.1) ⁻¹' {a} =
      ⋃ i : Fin M, (I_succ ⁻¹' {i} ∩ X_I ⁻¹' {a}) ×ˢ
        {ω_B : Fin M → Bool | modelASpaceNext s ω_B i - (valX a + y₀) = valV v} := by
  ext ⟨ω_I, ω_B⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_prod]
  refine ⟨fun ⟨hv, hxa⟩ ↦ ⟨I_succ ω_I, ⟨rfl, hxa⟩, ?_⟩, fun ⟨i, ⟨hi, hxa⟩, hb⟩ ↦
    ⟨hvalV (by rw [h_vel (ω_I, ω_B), hi, hxa]; exact hb), hxa⟩⟩
  change modelASpaceNext s ω_B (I_succ ω_I) - (valX a + y₀) = valV v
  rw [← hxa, ← h_vel (ω_I, ω_B), hv]

/-- Conditional velocity transition law on `modelACondSpaceMeasure` equals `walkStepMixture`. -/
theorem condProb_modelA_vel_eq_walkStepMixture {M : ℕ} {Ω_I Ω_X Ω_V : Type*} [MeasurableSpace Ω_I]
    [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X] (p : Fin M → ℝ)
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) (P_I : Measure Ω_I) [IsProbabilityMeasure P_I]
    (I_succ : Ω_I → Fin M) (hI_succ : Measurable I_succ) (X_I : Ω_I → Ω_X) (hXI : Measurable X_I)
    (V_N : Ω_I × (Fin M → Bool) → Ω_V) (valX : Ω_X → ℤ) (valV : Ω_V → ℤ)
    (hvalV : Function.Injective valV) (s : Fin M → ℤ) (y₀ : ℤ) (h_vel : ∀ ω,
      valV (V_N ω) = modelASpaceNext s ω.2 (I_succ ω.1) - (valX (X_I ω.1) + y₀)) (a : Ω_X)
    (v : Ω_V) :
    let P_s := modelACondSpaceMeasure p P_I
    let X_N : Ω_I × (Fin M → Bool) → Ω_X := fun ω ↦ X_I ω.1
    (P_s[|X_N ⁻¹' {a}]).real (V_N ⁻¹' {v}) = walkStepMixture p s
      (fun i ↦ (P_I[|X_I ⁻¹' {a}]).real (I_succ ⁻¹' {i})) (valX a + y₀) (valV v) := by
  intro P_s X_N; have _ := bernoulliStep_prob_all hp; dsimp only [P_s, X_N]
  rw [modelACondSpaceMeasure_def, cond_prod_real_eq_sum_selection P_I _ hI_succ hXI V_N a v _
    (fun _ ↦ MeasurableSet.of_discrete) (modelA_vel_inter I_succ X_I V_N valX valV hvalV s y₀
      h_vel a v), walkStepMixture_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [modelA_pi_step_real p hp s i (valX a + y₀) (valV v)]

/-- Two-level conditional velocity mixture expansion on `modelACondSpaceMeasure` with normalized
selection weights for $I_{N+1}$ and $I_N$. -/
theorem condProb_modelA_vel_eq_condVelMixtureTwoLevel {M : ℕ} {Ω_I Ω_X Ω_V : Type*}
    [MeasurableSpace Ω_I] [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X] (p : Fin M → ℝ)
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) (P_I : Measure Ω_I) [IsProbabilityMeasure P_I]
    (I_N I_succ : Ω_I → Fin M) (hI_N : Measurable I_N) (hI_succ : Measurable I_succ)
    (X_I : Ω_I → Ω_X) (hXI : Measurable X_I) (V_N : Ω_I × (Fin M → Bool) → Ω_V) (valX : Ω_X → ℤ)
    (valV : Ω_V → ℤ) (hvalV : Function.Injective valV) (s : Fin M → ℤ) (y₀ : ℤ) (h_vel : ∀ ω,
      valV (V_N ω) = modelASpaceNext s ω.2 (I_succ ω.1) - (valX (X_I ω.1) + y₀)) (a : Ω_X)
    (v : Ω_V) (ha : (modelACondSpaceMeasure p P_I).real ((fun ω ↦ X_I ω.1) ⁻¹' {a}) ≠ 0) :
    let P_s := modelACondSpaceMeasure p P_I
    let X_N : Ω_I × (Fin M → Bool) → Ω_X := fun ω ↦ X_I ω.1
    let γ := fun i : Fin M ↦ (P_I[|X_I ⁻¹' {a}]).real (I_succ ⁻¹' {i})
    let w := fun j : Fin M ↦ (P_s[|X_N ⁻¹' {a}]).real ((fun ω ↦ I_N ω.1) ⁻¹' {j})
    let η := fun (i _j : Fin M) (c : ℤ) ↦ (Measure.pi fun k ↦ bernoulliStepMeasure (1 - p k)).real
        {ω_B : Fin M → Bool | modelASpaceNext s ω_B i - (valX a + y₀) = c}
    ∑ i : Fin M, γ i = 1 ∧ ∑ j : Fin M, w j = 1 ∧
      (P_s[|X_N ⁻¹' {a}]).real (V_N ⁻¹' {v}) = condVelMixtureTwoLevel γ w η (valV v) := by
  intro P_s X_N γ w η
  have _ := isProbabilityMeasure_modelACondSpaceMeasure hp P_I
  have _ := bernoulliStep_prob_all hp
  have _ := ProbabilityTheory.cond_isProbabilityMeasure (meas_ne0 ha)
  have _ := ProbabilityTheory.cond_isProbabilityMeasure <| meas_ne0 <|
    (prod_measureReal_fst_preimage P_I (Measure.pi fun k ↦ bernoulliStepMeasure (1 - p k))
      X_I a).symm ▸ ha
  have hw : ∑ j : Fin M, w j = 1 :=
    sum_measureReal_preimage_singleton (P_s[|X_N ⁻¹' {a}]) (hI_N.comp measurable_fst)
  refine ⟨sum_measureReal_preimage_singleton (P_I[|X_I ⁻¹' {a}]) hI_succ, hw, ?_⟩
  rw [condVelMixtureTwoLevel_eq_walkStepMixture p s γ w η (valX a + y₀) (valV v) hw
    (fun i _ ↦ modelA_pi_step_real p hp s i (valX a + y₀) (valV v))]
  exact condProb_modelA_vel_eq_walkStepMixture p hp P_I I_succ hI_succ X_I hXI V_N valX valV hvalV
    s y₀ h_vel a v

private lemma measurable_modelA_vel {M : ℕ} {Ω_I Ω_X Ω_V : Type*} [MeasurableSpace Ω_I]
    [Finite Ω_X] [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X] [Finite Ω_V]
    [MeasurableSpace Ω_V] {I_succ : Ω_I → Fin M} (hI_succ : Measurable I_succ) {X_I : Ω_I → Ω_X}
    (hXI : Measurable X_I) {V_N : Ω_I × (Fin M → Bool) → Ω_V} (valX : Ω_X → ℤ) (valV : Ω_V → ℤ)
    (hvalV : Function.Injective valV) (s : Fin M → ℤ) (y₀ : ℤ) (h_vel : ∀ ω,
      valV (V_N ω) = modelASpaceNext s ω.2 (I_succ ω.1) - (valX (X_I ω.1) + y₀)) :
    Measurable V_N := by
  have hφ : Measurable (fun ω : Ω_I × (Fin M → Bool) ↦ (I_succ ω.1, valX (X_I ω.1), ω.2)) :=
    (hI_succ.comp measurable_fst).prodMk (((measurable_of_fintype_singleton valX).comp
      hXI |>.comp measurable_fst).prodMk measurable_snd)
  intro S _; rw [show V_N ⁻¹' S = ⋃ v ∈ S, V_N ⁻¹' {v} by ext ω; simp]
  refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ ?_
  rw [show V_N ⁻¹' {v} = (fun ω : Ω_I × (Fin M → Bool) ↦ (I_succ ω.1, valX (X_I ω.1), ω.2)) ⁻¹'
      {q | modelASpaceNext s q.2.2 q.1 - (q.2.1 + y₀) = valV v} from Set.ext fun ω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hvalV.eq_iff, h_vel ω]; rfl]
  exact hφ (Set.to_countable _).measurableSet

/-- Unconditional lower bound on conditional velocity entropy for Model A on
`modelACondSpaceMeasure p P_I`. -/
theorem modelAEntropyBound_le_condEntropyRVReal {M : ℕ} [NeZero M] {Ω_I Ω_X Ω_V : Type*}
    [MeasurableSpace Ω_I] [Fintype Ω_X] [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X]
    [Fintype Ω_V] [MeasurableSpace Ω_V] [MeasurableSingletonClass Ω_V] (p : Fin M → ℝ)
    (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1) (P_I : Measure Ω_I) [IsProbabilityMeasure P_I]
    (I_succ : Ω_I → Fin M) (hI_succ : Measurable I_succ) (X_I : Ω_I → Ω_X) (hXI : Measurable X_I)
    (V_N : Ω_I × (Fin M → Bool) → Ω_V) (valX : Ω_X → ℤ) (valV : Ω_V → ℤ)
    (hvalV : Function.Injective valV) (s : Fin M → ℤ) (y₀ : ℤ)
    (h_up : ∀ (a : Ω_X) (i : Fin M), ∃ v : Ω_V, valV v = s i - (valX a + y₀) + 1)
    (h_down : ∀ (a : Ω_X) (i : Fin M), ∃ v : Ω_V, valV v = s i - (valX a + y₀) - 1)
    (h_vel : ∀ ω, valV (V_N ω) = modelASpaceNext s ω.2 (I_succ ω.1) - (valX (X_I ω.1) + y₀)) :
    modelAEntropyBound M p ≤ condEntropyRVReal V_N (fun ω : Ω_I × (Fin M → Bool) ↦ X_I ω.1)
      (modelACondSpaceMeasure p P_I) := by
  have _ := bernoulliStep_prob_all hp; rw [modelACondSpaceMeasure_def]
  refine le_condEntropy_prod_mixture P_I _ hI_succ hXI
    (measurable_modelA_vel hI_succ hXI valX valV hvalV s y₀ h_vel)
    (fun a i v ↦ {ω_B : Fin M → Bool | modelASpaceNext s ω_B i - (valX a + y₀) = valV v})
    (fun _ _ _ ↦ MeasurableSet.of_discrete)
    (modelA_vel_inter I_succ X_I V_N valX valV hvalV s y₀ h_vel) fun a i ↦ ?_
  obtain ⟨vu, hvu⟩ := h_up a i; obtain ⟨vd, hvd⟩ := h_down a i
  simp_rw [modelA_pi_step_real p hp s i (valX a + y₀)]
  rw [← Finset.sum_image (f := fun c ↦ Real.negMulLog (walkStepProb (p i) (s i) (valX a + y₀) c))
      (fun _ _ _ _ h ↦ hvalV h), sum_negMulLog_walkStepProb_eq_binEntropy (p i) (s i)
      (valX a + y₀) _ (Finset.mem_image.mpr ⟨vu, Finset.mem_univ _, hvu⟩)
      (Finset.mem_image.mpr ⟨vd, Finset.mem_univ _, hvd⟩)]
  exact modelAEntropyBound_le M p i

/-- Unconditional entropic uncertainty relation for Model A on `modelACondSpaceMeasure p P_I`. -/
theorem entropic_uncertainty_modelA {M : ℕ} [NeZero M] {Ω_I Ω_X Ω_V : Type*}
    [MeasurableSpace Ω_I] [Fintype Ω_X] [MeasurableSpace Ω_X] [MeasurableSingletonClass Ω_X]
    [Fintype Ω_V] [MeasurableSpace Ω_V] [MeasurableSingletonClass Ω_V] (p : Fin M → ℝ)
    (hp : ∀ i : Fin M, p i ∈ Set.Ioo (0 : ℝ) 1) (P_I : Measure Ω_I) [IsProbabilityMeasure P_I]
    (I_succ : Ω_I → Fin M) (hI_succ : Measurable I_succ) (X_I : Ω_I → Ω_X) (hXI : Measurable X_I)
    (V_N : Ω_I × (Fin M → Bool) → Ω_V) (valX : Ω_X → ℤ) (valV : Ω_V → ℤ)
    (hvalV : Function.Injective valV) (s : Fin M → ℤ) (y₀ : ℤ)
    (h_up : ∀ (a : Ω_X) (i : Fin M), ∃ v : Ω_V, valV v = s i - (valX a + y₀) + 1)
    (h_down : ∀ (a : Ω_X) (i : Fin M), ∃ v : Ω_V, valV v = s i - (valX a + y₀) - 1)
    (h_vel : ∀ ω, valV (V_N ω) = modelASpaceNext s ω.2 (I_succ ω.1) - (valX (X_I ω.1) + y₀)) :
    let P_s := modelACondSpaceMeasure p P_I
    let X_N : Ω_I × (Fin M → Bool) → Ω_X := fun ω ↦ X_I ω.1
    0 < modelAEntropyBound M p ∧ modelAEntropyBound M p ≤ condEntropyRVReal V_N X_N P_s ∧
      modelAEntropyBound M p ≤ shannonEntropyRVReal V_N P_s ∧
      modelAEntropyBound M p ≤ shannonEntropyRVReal X_N P_s + shannonEntropyRVReal V_N P_s :=
  have hp_Icc : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_modelACondSpaceMeasure hp_Icc P_I
  ⟨modelAEntropyBound_pos M hp, entropic_uncertainty_of_le_cond
    (measurable_modelA_vel hI_succ hXI valX valV hvalV s y₀ h_vel) (hXI.comp measurable_fst)
    (modelAEntropyBound_le_condEntropyRVReal p hp_Icc P_I I_succ hI_succ X_I hXI V_N valX valV
      hvalV s y₀ h_up h_down h_vel)⟩

/-- Canonical finite position support for Model A at configuration `s` with origin `i_O`. -/
abbrev modelAPosSupport {M : ℕ} (s : Fin M → ℤ) (i_O : Fin M) : Type :=
  {a : ℤ // a ∈ Finset.univ.image (fun j : Fin M ↦ s j - s i_O)}
/-- Canonical finite velocity support for Model A at configuration `s`. -/
abbrev modelAVelSupport {M : ℕ} (s : Fin M → ℤ) : Type :=
  {c : ℤ // c ∈ (Finset.univ : Finset (Fin M × Fin M × Bool)).image
    (fun q ↦ s q.1 + (if q.2.2 then (1 : ℤ) else -1) - s q.2.1)}

/-- Canonical Model A entropic uncertainty relation on `discretePosition` and `discreteVelocity`
with `modelAEntropyBound M p > 0` uniform across `P_I`, `I_N`, `I_succ`, `s`, and `i_O`. -/
theorem entropic_uncertainty_modelA_canonical {M : ℕ} [NeZero M] {Ω_I : Type*}
    [MeasurableSpace Ω_I] (p : Fin M → ℝ) (hp : ∀ i : Fin M, p i ∈ Set.Ioo (0 : ℝ) 1)
    (P_I : Measure Ω_I) [IsProbabilityMeasure P_I] (I_N I_succ : Ω_I → Fin M)
    (hI_N : Measurable I_N) (hI_succ : Measurable I_succ) (s : Fin M → ℤ) (i_O : Fin M) :
    let P_s := modelACondSpaceMeasure p P_I
    let X_raw := discretePosition (fun (_ : Fin M → Bool) ↦ s) I_N i_O
    let X_succ := fun ω : Ω_I × (Fin M → Bool) ↦ modelASpaceNext s ω.2 (I_succ ω.1) - s i_O
    let X_N : Ω_I × (Fin M → Bool) → modelAPosSupport s i_O :=
      fun ω ↦ ⟨X_raw ω, Finset.mem_image_of_mem _ (Finset.mem_univ (I_N ω.1))⟩
    let V_N : Ω_I × (Fin M → Bool) → modelAVelSupport s :=
      fun ω ↦ ⟨discreteVelocity X_raw X_succ ω, Finset.mem_image.mpr ⟨(I_succ ω.1, I_N ω.1,
        ω.2 (I_succ ω.1)), Finset.mem_univ _, by simp [discreteVelocity_apply, X_raw, X_succ]⟩⟩
    0 < modelAEntropyBound M p ∧ modelAEntropyBound M p ≤ condEntropyRVReal V_N X_N P_s ∧
      modelAEntropyBound M p ≤ shannonEntropyRVReal V_N P_s ∧
      modelAEntropyBound M p ≤ shannonEntropyRVReal X_N P_s + shannonEntropyRVReal V_N P_s := by
  let X_I : Ω_I → modelAPosSupport s i_O := fun ω_I ↦
    ⟨s (I_N ω_I) - s i_O, Finset.mem_image_of_mem _ (Finset.mem_univ (I_N ω_I))⟩
  have h_step (b : Bool) (a : modelAPosSupport s i_O) (i : Fin M) : ∃ v : modelAVelSupport s,
      v.1 = s i - (a.1 + s i_O) + (if b then 1 else -1) := by
    rcases Finset.mem_image.mp a.2 with ⟨j, _, hj⟩
    exact ⟨⟨s i + (if b then 1 else -1) - s j, Finset.mem_image.mpr ⟨(i, j, b), Finset.mem_univ _,
      rfl⟩⟩, by dsimp only; cases b <;> omega⟩
  exact entropic_uncertainty_modelA p hp P_I I_succ hI_succ X_I
    (((measurable_of_fintype_singleton (fun j : Fin M ↦ s j - s i_O)).comp hI_N).subtype_mk) _
    Subtype.val Subtype.val Subtype.val_injective s (s i_O) (h_step true) (h_step false)
    fun ω ↦ by simp only [discreteVelocity_apply, discretePosition_apply, X_I]; ring

/-- Literal inner-minimum sum
$\sum_c \min_i (-\nu_{p_i, s_i, a}(c) \log \nu_{p_i, s_i, a}(c))$ from Equation (18). -/
noncomputable def literalEq18Bound (M : ℕ) [NeZero M] (p : Fin M → ℝ) (s : Fin M → ℤ)
    (supportV : Finset ℤ) (a : ℤ) : ℝ := ∑ c ∈ supportV, Finset.univ.inf' Finset.univ_nonempty
  (fun i : Fin M ↦ Real.negMulLog (walkStepProb (p i) (s i) a c))
lemma literalEq18Bound_def (M : ℕ) [NeZero M] (p : Fin M → ℝ) (s : Fin M → ℤ)
    (supportV : Finset ℤ) (a : ℤ) : literalEq18Bound M p s supportV a = ∑ c ∈ supportV,
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin M ↦ Real.negMulLog (walkStepProb (p i) (s i) a c)) := rfl

/-- Whenever $|s_{i_0} - s_{i_1}| > 2$ with $p_i \in [0, 1]$, `literalEq18Bound` vanishes. -/
theorem literalEq18Bound_eq_zero_of_separated {M : ℕ} [NeZero M] (p : Fin M → ℝ) (s : Fin M → ℤ)
    (supportV : Finset ℤ) (a : ℤ) (hp : ∀ i : Fin M, p i ∈ Set.Icc (0 : ℝ) 1)
    {i₀ i₁ : Fin M} (hsep : 2 < |s i₀ - s i₁|) : literalEq18Bound M p s supportV a = 0 := by
  rw [lt_abs] at hsep; rw [literalEq18Bound_def]
  refine Finset.sum_eq_zero fun c _ ↦ le_antisymm ?_ (by
    rw [Finset.le_inf'_iff]; exact fun i _ ↦ Real.negMulLog_nonneg
      (walkStepProb_nonneg (hp i).1 (hp i).2 (s i) a c)
      (walkStepProb_le_one (hp i).1 (hp i).2 (s i) a c))
  by_cases hc : c = s i₀ - a + 1 ∨ c = s i₀ - a - 1
  · refine (Finset.inf'_le _ (Finset.mem_univ i₁)).trans ?_
    rw [walkStepProb_of_ne (p i₁) (s i₁) a c (by rcases hsep with h | h <;> rcases hc with
      rfl | rfl <;> omega) (by rcases hsep with h | h <;> rcases hc with rfl | rfl <;> omega),
      Real.negMulLog_zero]
  · push Not at hc; refine (Finset.inf'_le _ (Finset.mem_univ i₀)).trans ?_
    rw [walkStepProb_of_ne (p i₀) (s i₀) a c hc.1 hc.2, Real.negMulLog_zero]

/-- Concrete $M = 2$ discrepancy witness with $s_0 = 0, s_1 = 3$ and $p_0, p_1 \in (0, 1)$. -/
theorem literalEq18Bound_lt_modelAEntropyBound (p : Fin 2 → ℝ)
    (hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) (supportV : Finset ℤ) (a : ℤ) :
    literalEq18Bound 2 p ![0, 3] supportV a = 0 ∧
      literalEq18Bound 2 p ![0, 3] supportV a < modelAEntropyBound 2 p :=
  have h0 := literalEq18Bound_eq_zero_of_separated p ![0, 3] supportV a
    (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩) (i₀ := 0) (i₁ := 1) (by decide)
  ⟨h0, h0.symm ▸ modelAEntropyBound_pos 2 hp⟩

/-! ### Discretized Section 4.C: Model B Product Space and Entropic Uncertainty Relation -/

/-- Model B conditioned space product measure on `Ω_I × (Fin M → ℝ)` with independent Gaussian
space coordinates `gaussianReal (s i) δt`. -/
noncomputable def modelBCondSpaceMeasure {M : ℕ} {Ω_I : Type*} [MeasurableSpace Ω_I]
    (s : Fin M → ℝ) (δt : ℝ≥0) (P_I : Measure Ω_I) : Measure (Ω_I × (Fin M → ℝ)) :=
  P_I.prod (Measure.pi fun i ↦ gaussianReal (s i) δt)
lemma modelBCondSpaceMeasure_def {M : ℕ} {Ω_I : Type*} [MeasurableSpace Ω_I]
    (s : Fin M → ℝ) (δt : ℝ≥0) (P_I : Measure Ω_I) :
    modelBCondSpaceMeasure s δt P_I = P_I.prod (Measure.pi fun i ↦ gaussianReal (s i) δt) := rfl
/-- `modelBCondSpaceMeasure s δt P_I` is a probability measure whenever `P_I` is. -/
theorem isProbabilityMeasure_modelBCondSpaceMeasure {M : ℕ} {Ω_I : Type*} [MeasurableSpace Ω_I]
    (s : Fin M → ℝ) (δt : ℝ≥0) (P_I : Measure Ω_I) [IsProbabilityMeasure P_I] :
    IsProbabilityMeasure (modelBCondSpaceMeasure s δt P_I) :=
  modelBCondSpaceMeasure_def s δt P_I ▸ inferInstance

/-- Discretized Model B bound: minimum Gaussian bin entropy over `Fin M × Fin M`. -/
noncomputable def discretizedModelBEntropyBound (M : ℕ) [NeZero M] (N_V : ℕ) (s : Fin M → ℝ)
    (δt : ℝ≥0) (Γ : Set ℝ) (Θ : Fin N_V → Set ℝ) : ℝ :=
  (Finset.univ : Finset (Fin M × Fin M)).inf' Finset.univ_nonempty fun p ↦
    ∑ j : PartitionOutcome N_V, Real.negMulLog ((gaussianReal (s p.1) δt).real
      {x | partitionBinIndex N_V Θ (Γ.indicator id ((x - s p.2) / (δt : ℝ))) = j})
lemma discretizedModelBEntropyBound_def (M : ℕ) [NeZero M] (N_V : ℕ) (s : Fin M → ℝ)
    (δt : ℝ≥0) (Γ : Set ℝ) (Θ : Fin N_V → Set ℝ) :
    discretizedModelBEntropyBound M N_V s δt Γ Θ = (Finset.univ : Finset (Fin M × Fin M)).inf'
      Finset.univ_nonempty fun p ↦ ∑ j : PartitionOutcome N_V, Real.negMulLog
        ((gaussianReal (s p.1) δt).real
          {x | partitionBinIndex N_V Θ (Γ.indicator id ((x - s p.2) / (δt : ℝ))) = j}) := rfl

private lemma gaussianReal_bin_prob_pos {μ₀ y : ℝ} {δt : ℝ≥0} (hδt : 0 < (δt : ℝ))
    {N_V : ℕ} {Γ : Set ℝ} {Θ : Fin N_V → Set ℝ} (hΓ : MeasurableSet Γ)
    (hΘ_meas : ∀ j : Fin N_V, MeasurableSet (Θ j))
    (hΘ_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (Θ j₁) (Θ j₂))) {k : Fin N_V}
    (hk : 0 < volume (Θ k ∩ Γ)) : 0 < (gaussianReal μ₀ δt).real {x : ℝ | partitionBinIndex N_V Θ
      (Γ.indicator id ((x - y) / (δt : ℝ))) = PartitionOutcome.bin k} := by
  let T : ℝ → ℝ := fun x ↦ (x - y) / (δt : ℝ)
  let v' : ℝ≥0 := δt / NNReal.mk ((δt : ℝ) ^ 2) (sq_nonneg _)
  have hv'_ne : v' ≠ 0 :=
    fun h ↦ ((by dsimp [v']; positivity : (0 : ℝ) < v').ne') (congrArg Subtype.val h)
  have h_pos_pre : 0 < (gaussianReal μ₀ δt) (T ⁻¹' (Θ k ∩ Γ)) := by
    rw [← Measure.map_apply (by fun_prop) ((hΘ_meas k).inter hΓ), show (gaussianReal μ₀ δt).map T
        = gaussianReal ((μ₀ - y) / (δt : ℝ)) v' from by
      change (gaussianReal μ₀ δt).map ((· / (δt : ℝ)) ∘ (· - y)) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const y,
        gaussianReal_map_div_const]]
    exact lt_of_le_of_ne bot_le fun h0 ↦ hk.ne' <|
      gaussianReal_absolutelyContinuous' _ hv'_ne h0.symm
  refine (ENNReal.toReal_pos h_pos_pre.ne' (measure_ne_top _ _)).trans_le (measureReal_mono ?_)
  rintro x ⟨hxΘ, hxΓ⟩; change partitionBinIndex N_V Θ (Γ.indicator id (T x)) = .bin k
  rw [Set.indicator_of_mem hxΓ, id_eq]
  exact partitionBinIndex_eq_bin_of_pairwiseDisjoint hΘ_disj hxΘ

/-- Strict positivity of `discretizedModelBEntropyBound` for `δt > 0` and two non-null bins. -/
theorem discretizedModelBEntropyBound_pos (M : ℕ) [NeZero M] (N_V : ℕ) (s : Fin M → ℝ)
    {δt : ℝ≥0} (hδt : 0 < (δt : ℝ)) {Γ : Set ℝ} {Θ : Fin N_V → Set ℝ} (hΓ : MeasurableSet Γ)
    (hΘ_meas : ∀ j : Fin N_V, MeasurableSet (Θ j))
    (hΘ_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (Θ j₁) (Θ j₂)))
    (hΘ_nondeg : ∃ j₁ j₂ : Fin N_V, j₁ ≠ j₂ ∧ 0 < volume (Θ j₁ ∩ Γ) ∧ 0 < volume (Θ j₂ ∩ Γ)) :
    0 < discretizedModelBEntropyBound M N_V s δt Γ Θ := by
  obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := hΘ_nondeg
  rw [discretizedModelBEntropyBound_def, Finset.lt_inf'_iff]; intro p _
  let f := fun x ↦ partitionBinIndex N_V Θ (Γ.indicator id ((x - s p.2) / (δt : ℝ)))
  let E : PartitionOutcome N_V → Set ℝ := fun j ↦ {x | f x = j}
  have hf : Measurable f := (measurable_partitionBinIndex N_V hΘ_meas).comp
    ((measurable_id.indicator hΓ).comp (by fun_prop))
  have hdisj : Disjoint (E (.bin j₁)) (E (.bin j₂)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ hjne (PartitionOutcome.bin.inj (h1.symm.trans h2))
  have h1_lt : (gaussianReal (s p.1) δt).real (E (.bin j₁)) < 1 := by
    have hsum := (measureReal_union hdisj (hf (measurableSet_singleton _))).symm.trans_le
      (measureReal_le_one (μ := gaussianReal (s p.1) δt))
    linarith [gaussianReal_bin_prob_pos (μ₀ := s p.1) (y := s p.2) hδt hΓ hΘ_meas hΘ_disj hj₂]
  refine (show 0 < Real.negMulLog ((gaussianReal (s p.1) δt).real (E (.bin j₁))) from by
    simpa [Real.negMulLog, neg_mul] using Real.mul_log_neg
      (gaussianReal_bin_prob_pos (μ₀ := s p.1) (y := s p.2) hδt hΓ hΘ_meas hΘ_disj hj₁)
      h1_lt).trans_le <| Finset.single_le_sum
    (f := fun j ↦ Real.negMulLog ((gaussianReal (s p.1) δt).real (E j)))
    (fun _ _ ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) (Finset.mem_univ _)

/-- Unconditional entropic uncertainty relation for discretized Model B on
`modelBCondSpaceMeasure s δt P_I`. -/
theorem entropic_uncertainty_discretizedModelB {M : ℕ} [NeZero M] {Ω_I : Type*}
    [MeasurableSpace Ω_I] (P_I : Measure Ω_I) [IsProbabilityMeasure P_I] (N_X N_V : ℕ)
    (Λ Γ : Set ℝ) (Δ : Fin N_X → Set ℝ) (Θ : Fin N_V → Set ℝ) (hΛ : MeasurableSet Λ)
    (hΔ : ∀ k : Fin N_X, MeasurableSet (Δ k)) (hΓ : MeasurableSet Γ)
    (hΘ_meas : ∀ j : Fin N_V, MeasurableSet (Θ j))
    (hΘ_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (Θ j₁) (Θ j₂)))
    (hΘ_nondeg : ∃ j₁ j₂ : Fin N_V, j₁ ≠ j₂ ∧ 0 < volume (Θ j₁ ∩ Γ) ∧ 0 < volume (Θ j₂ ∩ Γ))
    (s : Fin M → ℝ) (i_O : Fin M) (t : ℝ) {δt : ℝ≥0} (hδt : 0 < (δt : ℝ))
    (I_t I_succ : Ω_I → Fin M) (hI_t : Measurable I_t) (hI_succ : Measurable I_succ) :
    let P_s := modelBCondSpaceMeasure s δt P_I
    let X_t : Ω_I × (Fin M → ℝ) → ℝ := fun ω ↦ s (I_t ω.1) - s i_O
    let X_succ : Ω_I × (Fin M → ℝ) → ℝ := fun ω ↦ ω.2 (I_succ ω.1) - s i_O
    let V_t := continuousMeanVelocity t (t + (δt : ℝ)) X_t X_succ
    let X_disc := discretizedBoundedRV N_X Λ Δ X_t; let V_disc := discretizedBoundedRV N_V Γ Θ V_t
    let D := discretizedModelBEntropyBound M N_V s δt Γ Θ
    0 < D ∧ D ≤ condEntropyRVReal V_disc X_disc P_s ∧ D ≤ shannonEntropyRVReal V_disc P_s ∧
      D ≤ shannonEntropyRVReal X_disc P_s + shannonEntropyRVReal V_disc P_s := by
  intro P_s X_t X_succ V_t X_disc V_disc D
  have _ := isProbabilityMeasure_modelBCondSpaceMeasure s δt P_I
  let X_I := discretizedBoundedRV N_X Λ Δ (fun ω_I ↦ s (I_t ω_I) - s i_O)
  have hXI_meas : Measurable X_I := measurable_discretizedBoundedRV N_X hΛ hΔ
    ((measurable_of_fintype_singleton (fun i : Fin M ↦ s i - s i_O)).comp hI_t)
  have h_eval : Measurable (fun q : (Fin M → ℝ) × Fin M ↦ q.1 q.2) :=
    measurable_from_prod_countable_left fun i ↦ measurable_pi_apply i
  have hV_disc_meas : Measurable V_disc := measurable_discretizedBoundedRV N_V hΓ hΘ_meas
    (measurable_continuousMeanVelocity t (t + (δt : ℝ)) ((measurable_of_fintype_singleton
      (fun i : Fin M ↦ s i - s i_O)).comp (hI_t.comp measurable_fst))
      ((h_eval.comp (measurable_snd.prodMk (hI_succ.comp measurable_fst))).sub_const (s i_O)))
  let E : Fin M × Fin M → PartitionOutcome N_V → Set ℝ := fun p j ↦
    {x : ℝ | partitionBinIndex N_V Θ (Γ.indicator id ((x - s p.2) / (δt : ℝ))) = j}
  let B : PartitionOutcome N_X → Fin M × Fin M → PartitionOutcome N_V → Set (Fin M → ℝ) :=
    fun _ p j ↦ (fun ω_B : Fin M → ℝ ↦ ω_B p.1) ⁻¹' E p j
  have hB_meas (k p j) : MeasurableSet (B k p j) := (measurable_pi_apply p.1) <|
    ((measurable_partitionBinIndex N_V hΘ_meas).comp ((measurable_id.indicator hΓ).comp
      (by fun_prop))) (measurableSet_singleton j)
  have hV_simp (ω) : V_t ω = (ω.2 (I_succ ω.1) - s (I_t ω.1)) / (δt : ℝ) := by
    simp only [V_t, continuousMeanVelocity_def, X_t, X_succ]; ring_nf
  have h_inter (k j) : V_disc ⁻¹' {j} ∩ (fun ω : Ω_I × (Fin M → ℝ) ↦ X_I ω.1) ⁻¹' {k} =
      ⋃ p : Fin M × Fin M, ((fun ω_I ↦ (I_succ ω_I, I_t ω_I)) ⁻¹' {p} ∩ X_I ⁻¹' {k}) ×ˢ
        B k p j := by
    ext ⟨ω_I, ω_B⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_prod, B, E]
    refine ⟨fun ⟨hj, hxk⟩ ↦ ⟨(I_succ ω_I, I_t ω_I), ⟨rfl, hxk⟩, ?_⟩,
      fun ⟨p, ⟨hp, hxk⟩, hb⟩ ↦ ⟨?_, hxk⟩⟩
    · change partitionBinIndex N_V Θ (Γ.indicator id (V_t (ω_I, ω_B))) = j at hj
      rwa [hV_simp (ω_I, ω_B)] at hj
    · have hp1 : I_succ ω_I = p.1 := congrArg Prod.fst hp
      have hp2 : I_t ω_I = p.2 := congrArg Prod.snd hp
      change partitionBinIndex N_V Θ (Γ.indicator id (V_t (ω_I, ω_B))) = j
      rw [hV_simp (ω_I, ω_B)]; dsimp only; rw [hp1, hp2]; exact hb
  refine ⟨discretizedModelBEntropyBound_pos M N_V s hδt hΓ hΘ_meas hΘ_disj hΘ_nondeg,
    entropic_uncertainty_of_le_cond hV_disc_meas (hXI_meas.comp measurable_fst) ?_⟩
  dsimp only [P_s, X_disc]; rw [modelBCondSpaceMeasure_def]
  refine le_condEntropy_prod_mixture P_I _ (hI_succ.prodMk hI_t) hXI_meas hV_disc_meas B hB_meas
    h_inter fun k p ↦ ?_
  simp_rw [show ∀ j, (Measure.pi fun i ↦ gaussianReal (s i) δt).real (B k p j) =
      (gaussianReal (s p.1) δt).real (E p j) from fun j ↦ measureReal_pi_eval_preimage _ p.1 _]
  exact Finset.inf'_le _ (Finset.mem_univ p)

/-- Concrete two-bin non-vacuity witness for discretized Model B on `Γ = Set.Icc (0 : ℝ) 2`. -/
theorem discretizedModelBEntropyBound_twoBin_pos (M : ℕ) [NeZero M] (s : Fin M → ℝ) {δt : ℝ≥0}
    (hδt : 0 < (δt : ℝ)) :
    let Γ : Set ℝ := Set.Icc 0 2
    let Θ : Fin 2 → Set ℝ := fun j ↦ if j = 0 then Set.Ico 0 1 else Set.Icc 1 2
    MeasurableSet Γ ∧ (∀ j : Fin 2, MeasurableSet (Θ j)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (Θ j₁) (Θ j₂)) ∧
      (∃ j₁ j₂ : Fin 2, j₁ ≠ j₂ ∧ 0 < volume (Θ j₁ ∩ Γ) ∧ 0 < volume (Θ j₂ ∩ Γ)) ∧
      0 < discretizedModelBEntropyBound M 2 s δt Γ Θ := by
  intro Γ Θ
  have hΘ_meas : ∀ j : Fin 2, MeasurableSet (Θ j) :=
    fun j ↦ by fin_cases j <;> simp [Θ, measurableSet_Ico, measurableSet_Icc]
  have hΘ_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (Θ j₁) (Θ j₂)) := fun j₁ j₂ hne ↦ by
    fin_cases j₁ <;> fin_cases j₂
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]; intro _ h1 h2; simp only [Θ] at h1 h2; linarith [h1.2, h2.1]
    · rw [Set.disjoint_left]; intro _ h1 h2; simp only [Θ] at h1 h2; linarith [h1.1, h2.2]
    · exact (hne rfl).elim
  have h0 : Θ 0 ∩ Γ = Set.Ico 0 1 := by
    ext x; simp only [Θ, Γ, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, by linarith [h.2]⟩⟩
  have h1 : Θ 1 ∩ Γ = Set.Icc 1 2 := by
    ext x; simp only [Θ, Γ, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [h.1], h.2⟩⟩
  have hΘ_nondeg : ∃ j₁ j₂ : Fin 2, j₁ ≠ j₂ ∧ 0 < volume (Θ j₁ ∩ Γ) ∧
      0 < volume (Θ j₂ ∩ Γ) := ⟨0, 1, by decide,
    by rw [h0, Real.volume_Ico]; norm_num, by rw [h1, Real.volume_Icc]; norm_num⟩
  exact ⟨measurableSet_Icc, hΘ_meas, hΘ_disj, hΘ_nondeg,
    discretizedModelBEntropyBound_pos M 2 s hδt measurableSet_Icc hΘ_meas hΘ_disj hΘ_nondeg⟩

end Papers.arxiv_1803_04916

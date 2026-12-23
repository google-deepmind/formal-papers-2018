/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.NormalCdfApprox

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Step-to-ReLU Conversion and Inverse Function Approximation (Section 3.2)

This module formalizes Lemma 3.1, Lemma 3.2, and Theorem 3.4 (Appendices A.6–A.7) of
`arXiv:1810.11158v1`:

- **Lemma 3.1 (`stepimpliesgiveup`)**: any ReLU/Step network `Φ` of size `N` approximating `f`
  on a finite-measure set `A` can be replaced by a pure ReLU network `Ψ` of size at most `2 N`
  agreeing with `Φ` on a measurable subset `B ⊆ A` with `μ(A \ B) < ζ`.
- **Lemma 3.2 (`inverseapprox`)**: given a strictly increasing function `f : [a, b] → ℝ` with
  slope bounded below by `m > 0` (i.e., `f⁻¹` is `1/m`-Lipschitz) and an `ε`-approximating ReLU
  network of size `N`, binary search yields a pure ReLU network of size `O(t N)` approximating
  `f⁻¹` to within `(b - a) * 2^(-t) + ε / m` off a set of measure `< ζ`. Also includes
  `inverseapprox_v1_counterexample` documenting the `f' ≥ L` vs. `f' ≥ 1 / L` typo in v1.
- **Theorem 3.4 (`inversenormalcdfapprox`)**: `polylog(1/ε)`-node ReLU approximation of `Φ⁻¹`
  on `[Φ(-ln(1/ε)), Φ(ln(1/ε))] \ A` with `volume A < ζ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 1. Lemma 3.1 (`stepimpliesgiveup`): Eliminating Step Activations off a Small Set -/

/-- Exact 2-ReLU ramp approximation `s_δ(x) = (σ(x) - σ(x - δ)) / δ` to the Heaviside step
function, agreeing with `heaviside x` whenever `x ≤ 0` or `δ ≤ x`. -/
def stepRamp (δ x : ℝ) : ℝ :=
  (NeuralNetwork.relu x - NeuralNetwork.relu (x - δ)) / δ

lemma stepRamp_eq_heaviside_of_le_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 0) :
    stepRamp δ x = heaviside x := by
  unfold stepRamp NeuralNetwork.relu heaviside
  rw [max_eq_right hx, max_eq_right (by linarith), sub_self, zero_div]
  simp [not_lt.mpr hx]

lemma stepRamp_eq_heaviside_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    stepRamp δ x = heaviside x := by
  unfold stepRamp NeuralNetwork.relu heaviside
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_sub_cancel,
    div_self hδ.ne']
  simp [lt_of_lt_of_le hδ hx]

/-- Compile a `ReluStepChain` into a pure ReLU `ANNChain` by splitting each hidden layer of width
`k` into width `k + k` computing `(z_i, z_i - δ)` and decoding step-masked units via `stepRamp δ`.
Preserves `inDim`, `outDim`, and `length`, and doubles `hiddenNodes`. -/
def ReluStepChain.toReluChain (δ : ℝ) :
    {m n : ℕ} → ReluStepChain m n → NeuralNetwork.ANNChain m n
  | _, _, ReluStepChain.single L => NeuralNetwork.ANNChain.single L
  | m, _, ReluStepChain.cons (k := k) head mask tail =>
      let head' : NeuralNetwork.AffineLayer m (k + k) :=
        ⟨Matrix.of fun r c ↦ match finSumFinEquiv.symm r with
            | Sum.inl i => head.weight i c
            | Sum.inr i => head.weight i c,
         fun r ↦ match finSumFinEquiv.symm r with
            | Sum.inl i => head.bias i
            | Sum.inr i => head.bias i - δ⟩
      let decode : NeuralNetwork.AffineLayer (k + k) k :=
        ⟨Matrix.of fun i c ↦ match finSumFinEquiv.symm c with
            | Sum.inl j => if i = j then (if mask i then δ⁻¹ else 1) else 0
            | Sum.inr j => if i = j then (if mask i then -δ⁻¹ else 0) else 0,
         0⟩
      NeuralNetwork.ANNChain.cons head' ((tail.toReluChain δ).prependComp decode)

private lemma hiddenNodes_prependComp_eq {m k n : ℕ}
    (c : NeuralNetwork.ANNChain k n) (L : NeuralNetwork.AffineLayer m k) :
    hiddenNodes ⟨m, n, c.prependComp L⟩ = hiddenNodes ⟨k, n, c⟩ := by
  rw [hiddenNodes_def, hiddenNodes_def]
  have hlen : (⟨m, n, c.prependComp L⟩ : NeuralNetwork.ANN).length =
      (⟨k, n, c⟩ : NeuralNetwork.ANN).length := by
    simp [NeuralNetwork.ANN.length]
  rw [hlen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  cases j with
  | zero => omega
  | succ j' => simp [NeuralNetwork.ANN.dimAt]

private lemma hiddenNodes_ann_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    hiddenNodes ⟨m, n, NeuralNetwork.ANNChain.cons head tail⟩ =
      k + hiddenNodes ⟨k, n, tail⟩ := by
  rw [hiddenNodes_def, hiddenNodes_def]
  have hlen : (⟨m, n, NeuralNetwork.ANNChain.cons head tail⟩ : NeuralNetwork.ANN).length =
      tail.length + 1 := rfl
  have htail_pos : 1 ≤ tail.length := tail.one_le_length
  rw [hlen]
  have hico : Finset.Ico 1 (tail.length + 1) =
      insert 1 ((Finset.Ico 1 tail.length).image (· + 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ⟨a, b⟩
      rcases a.eq_or_lt with rfl | hlt
      · left; rfl
      · right; exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, ⟨a, b⟩, rfl⟩) <;> omega
  rw [hico, Finset.sum_insert (by simp),
    Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
  rfl

lemma hiddenNodes_toReluChain (δ : ℝ) :
    ∀ {m n : ℕ} (c : ReluStepChain m n),
      hiddenNodes ⟨m, n, c.toReluChain δ⟩ = 2 * c.hiddenNodes
  | _, _, ReluStepChain.single _ => by
      simp [ReluStepChain.toReluChain, ReluStepChain.hiddenNodes, hiddenNodes_def,
        NeuralNetwork.ANN.length, NeuralNetwork.ANNChain.length]
  | _, _, ReluStepChain.cons (k := k) _ _ tail => by
      simp only [ReluStepChain.toReluChain, ReluStepChain.hiddenNodes]
      rw [hiddenNodes_ann_cons, hiddenNodes_prependComp_eq, hiddenNodes_toReluChain δ tail]
      omega

lemma totalNodes_reluStepChain_eq :
    ∀ {m n : ℕ} (c : ReluStepChain m n),
      c.totalNodes = m + c.hiddenNodes + n
  | _, _, ReluStepChain.single _ => by
      simp [ReluStepChain.totalNodes, ReluStepChain.hiddenNodes]
  | _, _, ReluStepChain.cons _ _ tail => by
      simp only [ReluStepChain.totalNodes, ReluStepChain.hiddenNodes]
      rw [totalNodes_reluStepChain_eq tail]; omega

lemma totalNodes_toReluChain_le (δ : ℝ) {m n : ℕ} (c : ReluStepChain m n) :
    totalNodes ⟨m, n, c.toReluChain δ⟩ ≤ 2 * c.totalNodes := by
  rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim, hiddenNodes_toReluChain,
    totalNodes_reluStepChain_eq]
  dsimp only
  omega

/-- Predicate asserting that at input `x`, no step-masked node anywhere in `c` receives a
pre-activation strictly inside `(0, δ)`. -/
def ReluStepChain.stepSafe (δ : ℝ) :
    {m n : ℕ} → ReluStepChain m n → (Fin m → ℝ) → Prop
  | _, _, ReluStepChain.single _, _ => True
  | _, _, ReluStepChain.cons head mask tail, x =>
      (∀ i, mask i = true → head.eval x i ≤ 0 ∨ δ ≤ head.eval x i) ∧
        tail.stepSafe δ (mixedAct mask (head.eval x))

lemma ReluStepChain.realize_toReluChain_of_stepSafe {δ : ℝ} (hδ : 0 < δ) :
    ∀ {m n : ℕ} (c : ReluStepChain m n) (x : Fin m → ℝ),
      c.stepSafe δ x →
      (c.toReluChain δ).realize NeuralNetwork.relu x = c.realize x
  | _, _, ReluStepChain.single _, _, _ => rfl
  | m, _, ReluStepChain.cons (k := k) head mask tail, x, hsafe => by
      obtain ⟨hlayer, htail⟩ := hsafe
      simp only [ReluStepChain.toReluChain, ReluStepChain.realize,
        NeuralNetwork.ANNChain.realize, NeuralNetwork.ANNChain.realize_prependComp]
      have hdec :
          (⟨Matrix.of fun i c ↦ match finSumFinEquiv.symm c with
              | Sum.inl j => if i = j then (if mask i then δ⁻¹ else 1) else 0
              | Sum.inr j => if i = j then (if mask i then -δ⁻¹ else 0) else 0,
            0⟩ : NeuralNetwork.AffineLayer (k + k) k).eval
            (NeuralNetwork.multidimAct NeuralNetwork.relu
              ((⟨Matrix.of fun r c ↦ match finSumFinEquiv.symm r with
                  | Sum.inl i => head.weight i c
                  | Sum.inr i => head.weight i c,
                 fun r ↦ match finSumFinEquiv.symm r with
                  | Sum.inl i => head.bias i
                  | Sum.inr i => head.bias i - δ⟩ :
                NeuralNetwork.AffineLayer m (k + k)).eval x)) =
          mixedAct mask (head.eval x) := by
        funext i
        simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Pi.zero_apply, add_zero,
          Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [Matrix.of_apply, Equiv.symm_apply_apply, NeuralNetwork.multidimAct,
          Pi.add_apply, Matrix.mulVec, dotProduct]
        have hleft :
            ∑ j : Fin k,
              (if i = j then (if mask i then δ⁻¹ else 1) else 0) *
                NeuralNetwork.relu
                  ((∑ c : Fin m, head.weight j c * x c) + head.bias j) =
              (if mask i then δ⁻¹ else 1) * NeuralNetwork.relu (head.eval x i) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rfl
        have hright :
            ∑ j : Fin k,
              (if i = j then (if mask i then -δ⁻¹ else 0) else 0) *
                NeuralNetwork.relu
                  ((∑ c : Fin m, head.weight j c * x c) + (head.bias j - δ)) =
              (if mask i then -δ⁻¹ else 0) * NeuralNetwork.relu (head.eval x i - δ) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          cases mask i
          · rfl
          · simp only [↓reduceIte]
            congr 2
            unfold NeuralNetwork.AffineLayer.eval
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            ring
        rw [hleft, hright]
        unfold mixedAct
        cases hmi : mask i
        · simp
        · simp only [↓reduceIte]
          have hstep : δ⁻¹ * NeuralNetwork.relu (head.eval x i) +
              -δ⁻¹ * NeuralNetwork.relu (head.eval x i - δ) =
              stepRamp δ (head.eval x i) := by
            unfold stepRamp; ring
          rw [hstep]
          rcases hlayer i hmi with hle | hge
          · exact stepRamp_eq_heaviside_of_le_zero hδ hle
          · exact stepRamp_eq_heaviside_of_ge hδ hge
      rw [hdec]
      exact realize_toReluChain_of_stepSafe hδ tail _ htail

private lemma measurable_heaviside : Measurable heaviside := by
  unfold heaviside
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private lemma measurable_mixedAct {k : ℕ} (mask : Fin k → Bool) :
    Measurable (mixedAct mask) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [mixedAct]
  cases mask i
  · exact NeuralNetwork.continuous_relu.measurable.comp (measurable_pi_apply i)
  · exact measurable_heaviside.comp (measurable_pi_apply i)

private lemma measurable_affineEval {m k : ℕ} (L : NeuralNetwork.AffineLayer m k) :
    Measurable L.eval :=
  (NeuralNetwork.AffineLayer.continuous_eval L).measurable

lemma ReluStepChain.measurableSet_stepSafe (δ : ℝ) :
    ∀ {m n : ℕ} (c : ReluStepChain m n),
      MeasurableSet {x : Fin m → ℝ | c.stepSafe δ x}
  | _, _, ReluStepChain.single _ => MeasurableSet.univ
  | _, _, ReluStepChain.cons (k := k) head mask tail => by
      have hhe : Measurable head.eval := measurable_affineEval head
      have h1 : MeasurableSet {x | ∀ i : Fin k, mask i = true →
          head.eval x i ≤ 0 ∨ δ ≤ head.eval x i} := by
        have heq : {x | ∀ i : Fin k, mask i = true →
            head.eval x i ≤ 0 ∨ δ ≤ head.eval x i} =
            ⋂ i : Fin k, ⋂ _ : mask i = true,
              ({x | head.eval x i ≤ 0} ∪ {x | δ ≤ head.eval x i}) := by
          ext x; simp
        rw [heq]
        refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_
        have hi : Measurable (fun x ↦ head.eval x i) := (measurable_pi_apply i).comp hhe
        exact (measurableSet_le hi measurable_const).union
          (measurableSet_le measurable_const hi)
      have h2 : MeasurableSet {x | tail.stepSafe δ (mixedAct mask (head.eval x))} :=
        (measurableSet_stepSafe δ tail).preimage ((measurable_mixedAct mask).comp hhe)
      exact h1.inter h2

lemma ReluStepChain.stepSafe_mono {δ₁ δ₂ : ℝ} (hle : δ₂ ≤ δ₁) :
    ∀ {m n : ℕ} (c : ReluStepChain m n) {x : Fin m → ℝ},
      c.stepSafe δ₁ x → c.stepSafe δ₂ x
  | _, _, ReluStepChain.single _, _, _ => trivial
  | _, _, ReluStepChain.cons _ _ tail, _, hsafe => by
      obtain ⟨h1, h2⟩ := hsafe
      exact ⟨fun i hi ↦ (h1 i hi).imp id (le_trans hle), stepSafe_mono hle tail h2⟩

lemma ReluStepChain.exists_pos_stepSafe :
    ∀ {m n : ℕ} (c : ReluStepChain m n) (x : Fin m → ℝ),
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ c.stepSafe δ₀ x
  | _, _, ReluStepChain.single _, _ => ⟨1, zero_lt_one, trivial⟩
  | _, _, ReluStepChain.cons (k := k) head mask tail, x => by
      obtain ⟨δ₁, hδ₁, htail⟩ := exists_pos_stepSafe tail (mixedAct mask (head.eval x))
      -- Take `δ₀ = min δ₁ (min of positive step pre-activations in this layer)`
      let posVals : Finset ℝ :=
        (Finset.univ.filter fun i : Fin k ↦ mask i = true ∧ 0 < head.eval x i).image
          (fun i ↦ head.eval x i)
      let vals : Finset ℝ := insert δ₁ posVals
      have hne : vals.Nonempty := ⟨δ₁, Finset.mem_insert_self _ _⟩
      set δ₀ : ℝ := vals.min' hne
      have hδ₀_pos : 0 < δ₀ := by
        have hmem := Finset.min'_mem vals hne
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · dsimp only [δ₀]; rwa [h1]
        · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2
          dsimp only [δ₀]; rw [← heq]
          exact (Finset.mem_filter.mp hi).2.2
      have hδ₀_le₁ : δ₀ ≤ δ₁ := Finset.min'_le vals δ₁ (Finset.mem_insert_self _ _)
      refine ⟨δ₀, hδ₀_pos, ⟨fun i hmi ↦ ?_, stepSafe_mono hδ₀_le₁ tail htail⟩⟩
      rcases le_or_gt (head.eval x i) 0 with hle | hpos
      · exact Or.inl hle
      · right
        apply Finset.min'_le vals (head.eval x i)
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi, hpos⟩, rfl⟩

/-- **Lemma 3.1 (`stepimpliesgiveup`)**: Suppose a ReLU/Step network `Φ` approximates
`f : ℝ^m → ℝ^n` to within `ε ≥ 0` on a measurable set `A` of finite measure `μ A ≠ ⊤`.
Then for every `ζ > 0`, there exists a pure ReLU network `Ψ` with `totalNodes Ψ ≤ 2 * Φ.totalNodes`
and a measurable subset `B ⊆ A` with `μ (A \ B) < ENNReal.ofReal ζ` such that `Ψ` agrees with
`Φ` on `B` and therefore approximates `f` to within `ε` (and hence `2 ε`) uniformly on `B`. -/
theorem stepimpliesgiveup (Φ : ReluStepANN)
    {μ : Measure (Fin Φ.inDim → ℝ)} {A : Set (Fin Φ.inDim → ℝ)}
    (hA_meas : MeasurableSet A) (hA_fin : μ A ≠ ⊤)
    (f : (Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)) {ε ζ : ℝ} (hζ : 0 < ζ)
    (happrox : ∀ x ∈ A, ∀ i : Fin Φ.outDim, |Φ.realize x i - f x i| ≤ ε) :
    ∃ (Ψ : NeuralNetwork.ANN) (B : Set (Fin Φ.inDim → ℝ)),
      B ⊆ A ∧ MeasurableSet B ∧ μ (A \ B) < ENNReal.ofReal ζ ∧
      Ψ.inDim = Φ.inDim ∧ Ψ.outDim = Φ.outDim ∧
      totalNodes Ψ ≤ 2 * Φ.totalNodes ∧
      ∀ (hin : Ψ.inDim = Φ.inDim) (hout : Ψ.outDim = Φ.outDim),
        ∀ x ∈ B, ∀ i : Fin Φ.outDim,
          Ψ.realizeAt NeuralNetwork.relu hin hout x i = Φ.realize x i ∧
          |Ψ.realizeAt NeuralNetwork.relu hin hout x i - f x i| ≤ ε := by
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let Bseq : ℕ → Set (Fin Φ.inDim → ℝ) := fun k ↦
    A ∩ {x | Φ.chain.stepSafe (δ k) x}
  let Eseq : ℕ → Set (Fin Φ.inDim → ℝ) := fun k ↦ A \ Bseq k
  have hB_meas : ∀ k, MeasurableSet (Bseq k) := fun k ↦
    hA_meas.inter (Φ.chain.measurableSet_stepSafe (δ k))
  have hE_meas : ∀ k, MeasurableSet (Eseq k) := fun k ↦ hA_meas.diff (hB_meas k)
  have hE_anti : Antitone Eseq := by
    intro k₁ k₂ hle x hx
    refine ⟨hx.1, fun hx2 ↦ hx.2 ⟨hx.1, ?_⟩⟩
    have hδ_le : δ k₂ ≤ δ k₁ := inv_anti₀ (by positivity) (by gcongr)
    exact Φ.chain.stepSafe_mono hδ_le hx2.2
  have hE_inter : (⋂ k : ℕ, Eseq k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hxA : x ∈ A := (hall 0).1
    obtain ⟨δ₀, hδ₀, hsafe⟩ := Φ.chain.exists_pos_stepSafe x
    set k : ℕ := Nat.ceil δ₀⁻¹
    have hk_le : δ k ≤ δ₀ := by
      have h1 : δ₀⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
      have h2 : δ₀⁻¹ ≤ (k : ℝ) + 1 := by linarith
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) hδ₀).mpr h2
    exact (hall k).2 ⟨hxA, Φ.chain.stepSafe_mono hk_le hsafe⟩
  have htend : Filter.Tendsto (fun k ↦ μ (Eseq k)) Filter.atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ (hE_meas k).nullMeasurableSet) hE_anti
      ⟨0, ne_top_of_le_ne_top hA_fin (measure_mono Set.sdiff_subset)⟩
    rwa [hE_inter, measure_empty] at h
  have hζ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ζ := ENNReal.ofReal_pos.mpr hζ
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hζ_pos)).exists
  let Ψ : NeuralNetwork.ANN := ⟨Φ.inDim, Φ.outDim, Φ.chain.toReluChain (δ k)⟩
  refine ⟨Ψ, Bseq k, Set.inter_subset_left, hB_meas k, hk, rfl, rfl,
    by rw [ReluStepANN.totalNodes_def]; exact totalNodes_toReluChain_le (δ k) Φ.chain, ?_⟩
  intro hin hout x hx i
  have hδk : 0 < δ k := inv_pos.mpr (by positivity)
  have heq_vec : (Φ.chain.toReluChain (δ k)).realize NeuralNetwork.relu x = Φ.chain.realize x :=
    Φ.chain.realize_toReluChain_of_stepSafe hδk x hx.2
  have heq : Ψ.realizeAt NeuralNetwork.relu hin hout x i = Φ.realize x i := by
    rw [Subsingleton.elim hin rfl, Subsingleton.elim hout rfl, ReluStepANN.realize_def]
    exact congrFun heq_vec i
  exact ⟨heq, heq ▸ happrox x hx.1 i⟩

/-! ### 2. Lemma 3.2 (`inverseapprox`): Binary-Search Inversion of a Monotone Function -/

/-- Prepend an affine layer to a `ReluStepChain` without increasing depth or hidden nodes. -/
def ReluStepChain.prependComp :
    {m k n : ℕ} → ReluStepChain k n → NeuralNetwork.AffineLayer m k → ReluStepChain m n
  | _, _, _, ReluStepChain.single L₁, L₂ => ReluStepChain.single (L₁.comp L₂)
  | _, _, _, ReluStepChain.cons head₁ mask tail₁, L₂ =>
      ReluStepChain.cons (head₁.comp L₂) mask tail₁

lemma ReluStepChain.realize_prependComp {m k n : ℕ}
    (c : ReluStepChain k n) (L : NeuralNetwork.AffineLayer m k) (x : Fin m → ℝ) :
    (c.prependComp L).realize x = c.realize (L.eval x) := by
  cases c <;> simp [ReluStepChain.prependComp, ReluStepChain.realize,
    NeuralNetwork.AffineLayer.eval_comp]

lemma ReluStepChain.hiddenNodes_prependComp {m k n : ℕ}
    (c : ReluStepChain k n) (L : NeuralNetwork.AffineLayer m k) :
    (c.prependComp L).hiddenNodes = c.hiddenNodes := by
  cases c <;> rfl

/-- Serial composition of two `ReluStepChain`s, splicing the final affine layer of `c₂` with
the first affine layer of `c₁`. -/
def ReluStepChain.comp {m k n : ℕ} (c₁ : ReluStepChain k n) :
    ReluStepChain m k → ReluStepChain m n
  | ReluStepChain.single L₂ => c₁.prependComp L₂
  | ReluStepChain.cons head₂ mask₂ tail₂ =>
      ReluStepChain.cons head₂ mask₂ (c₁.comp tail₂)

lemma ReluStepChain.realize_comp {m k n : ℕ} (c₁ : ReluStepChain k n) :
    ∀ (c₂ : ReluStepChain m k) (x : Fin m → ℝ),
      (c₁.comp c₂).realize x = c₁.realize (c₂.realize x)
  | ReluStepChain.single L₂, x => realize_prependComp c₁ L₂ x
  | ReluStepChain.cons head₂ mask₂ tail₂, x => by
      simp only [ReluStepChain.comp, ReluStepChain.realize]
      exact realize_comp c₁ tail₂ _

lemma ReluStepChain.hiddenNodes_comp {m k n : ℕ} (c₁ : ReluStepChain k n) :
    ∀ (c₂ : ReluStepChain m k),
      (c₁.comp c₂).hiddenNodes = c₁.hiddenNodes + c₂.hiddenNodes
  | ReluStepChain.single L₂ => by
      simp [ReluStepChain.comp, ReluStepChain.hiddenNodes, hiddenNodes_prependComp]
  | ReluStepChain.cons (k := r) _ _ tail₂ => by
      simp only [ReluStepChain.comp, ReluStepChain.hiddenNodes]
      rw [hiddenNodes_comp c₁ tail₂]; omega

lemma hiddenNodes_ofANNChain_eq :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n),
      (ReluStepChain.ofANNChain c).hiddenNodes = hiddenNodes (⟨m, n, c⟩ : NeuralNetwork.ANN)
  | _, _, NeuralNetwork.ANNChain.single _ => by
      simp [ReluStepChain.ofANNChain, ReluStepChain.hiddenNodes, hiddenNodes_def]
  | _, _, NeuralNetwork.ANNChain.cons head tail => by
      simp only [ReluStepChain.ofANNChain, ReluStepChain.hiddenNodes]
      rw [hiddenNodes_ann_cons, hiddenNodes_ofANNChain_eq tail]

/-- Auxiliary identity: `σ(a) - σ(-a) = a` for ReLU. -/
private lemma relu_sub_relu_neg (a : ℝ) :
    NeuralNetwork.relu a - NeuralNetwork.relu (-a) = a := by
  unfold NeuralNetwork.relu
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Concatenate a 2-vector `(y, x_low)` with an `m`-vector `u`. -/
private def cat2 {m : ℕ} (a b : ℝ) (u : Fin m → ℝ) : Fin (2 + m) → ℝ :=
  fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl i => if i = 0 then a else b
    | Sum.inr j => u j

/-- Lift a pure ReLU chain `c : ANNChain m n` to a chain on `2 + m → 2 + n` that carries two
scalar registers `(a, b)` unchanged alongside `c.realize relu u`, adding 4 ReLU nodes per hidden
layer of `c`. -/
private def carry2Chain :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → NeuralNetwork.ANNChain (2 + m) (2 + n)
  | m, n, NeuralNetwork.ANNChain.single L =>
      let W : Matrix (Fin (2 + n)) (Fin (2 + m)) ℝ := Matrix.of fun r c ↦
        match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
        | Sum.inl i, Sum.inl i' => if i = i' then 1 else 0
        | Sum.inr j, Sum.inr j' => L.weight j j'
        | _, _ => 0
      let B : Fin (2 + n) → ℝ := fun r ↦
        match finSumFinEquiv.symm r with
        | Sum.inl _ => 0
        | Sum.inr j => L.bias j
      NeuralNetwork.ANNChain.single ⟨W, B⟩
  | m, _, NeuralNetwork.ANNChain.cons (k := k) head tail =>
      let W_in : Matrix (Fin (4 + k)) (Fin (2 + m)) ℝ := Matrix.of fun r c ↦
        match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
        | Sum.inl i, Sum.inl i' =>
            if i.val = 0 ∧ i' = 0 then 1
            else if i.val = 1 ∧ i' = 0 then -1
            else if i.val = 2 ∧ i' = 1 then 1
            else if i.val = 3 ∧ i' = 1 then -1
            else 0
        | Sum.inr j, Sum.inr j' => head.weight j j'
        | _, _ => 0
      let B_in : Fin (4 + k) → ℝ := fun r ↦
        match finSumFinEquiv.symm r with
        | Sum.inl _ => 0
        | Sum.inr j => head.bias j
      let W_dec : Matrix (Fin (2 + k)) (Fin (4 + k)) ℝ := Matrix.of fun r c ↦
        match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
        | Sum.inl i, Sum.inl j =>
            if i = 0 ∧ j.val = 0 then 1
            else if i = 0 ∧ j.val = 1 then -1
            else if i = 1 ∧ j.val = 2 then 1
            else if i = 1 ∧ j.val = 3 then -1
            else 0
        | Sum.inr j, Sum.inr j' => if j = j' then 1 else 0
        | _, _ => 0
      NeuralNetwork.ANNChain.cons ⟨W_in, B_in⟩
        ((carry2Chain tail).prependComp ⟨W_dec, 0⟩)

private lemma realize_carry2Chain :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a b : ℝ) (u : Fin m → ℝ),
      (carry2Chain c).realize NeuralNetwork.relu (cat2 a b u) =
        cat2 a b (c.realize NeuralNetwork.relu u)
  | m, n, NeuralNetwork.ANNChain.single L, a, b, u => by
      funext idx
      simp only [carry2Chain, NeuralNetwork.ANNChain.realize, NeuralNetwork.AffineLayer.eval,
        Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      unfold cat2
      cases hidx : finSumFinEquiv.symm idx with
      | inl i =>
        simp only [Matrix.of_apply, hidx, Equiv.symm_apply_apply, zero_mul,
          Finset.sum_const_zero, add_zero]
        fin_cases i <;> simp [Fin.sum_univ_two]
      | inr j =>
        simp only [Matrix.of_apply, hidx, Equiv.symm_apply_apply, zero_mul,
          Finset.sum_const_zero, zero_add]
        rfl
  | m, _, NeuralNetwork.ANNChain.cons (k := k) head tail, a, b, u => by
      simp only [carry2Chain, NeuralNetwork.ANNChain.realize,
        NeuralNetwork.ANNChain.realize_prependComp]
      have hmid :
          (⟨Matrix.of fun r c ↦
              match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
              | Sum.inl i, Sum.inl j =>
                  if i = 0 ∧ j.val = 0 then 1
                  else if i = 0 ∧ j.val = 1 then -1
                  else if i = 1 ∧ j.val = 2 then 1
                  else if i = 1 ∧ j.val = 3 then -1
                  else 0
              | Sum.inr j, Sum.inr j' => if j = j' then 1 else 0
              | _, _ => 0,
            0⟩ : NeuralNetwork.AffineLayer (4 + k) (2 + k)).eval
            (NeuralNetwork.multidimAct NeuralNetwork.relu
              ((⟨Matrix.of fun r c ↦
                  match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
                  | Sum.inl i, Sum.inl i' =>
                      if i.val = 0 ∧ i' = 0 then 1
                      else if i.val = 1 ∧ i' = 0 then -1
                      else if i.val = 2 ∧ i' = 1 then 1
                      else if i.val = 3 ∧ i' = 1 then -1
                      else 0
                  | Sum.inr j, Sum.inr j' => head.weight j j'
                  | _, _ => 0,
                fun r ↦ match finSumFinEquiv.symm r with
                  | Sum.inl _ => 0
                  | Sum.inr j => head.bias j⟩ :
                NeuralNetwork.AffineLayer (2 + m) (4 + k)).eval (cat2 a b u))) =
          cat2 a b (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval u)) := by
        set v_in : Fin (4 + k) → ℝ :=
          (⟨Matrix.of fun r c ↦
              match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
              | Sum.inl i, Sum.inl i' =>
                  if i.val = 0 ∧ i' = 0 then 1
                  else if i.val = 1 ∧ i' = 0 then -1
                  else if i.val = 2 ∧ i' = 1 then 1
                  else if i.val = 3 ∧ i' = 1 then -1
                  else 0
              | Sum.inr j, Sum.inr j' => head.weight j j'
              | _, _ => 0,
            fun r ↦ match finSumFinEquiv.symm r with
              | Sum.inl _ => 0
              | Sum.inr j => head.bias j⟩ :
            NeuralNetwork.AffineLayer (2 + m) (4 + k)).eval (cat2 a b u)
        have hstep_inl : ∀ i : Fin 4, v_in (finSumFinEquiv (Sum.inl i)) =
            if i.val = 0 then a else if i.val = 1 then -a else if i.val = 2 then b else -b := by
          intro i
          dsimp only [v_in]
          simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [Matrix.of_apply, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero,
            add_zero, cat2]
          fin_cases i <;> simp [Fin.sum_univ_two]
        have hstep_inr : ∀ j : Fin k, v_in (finSumFinEquiv (Sum.inr j)) = head.eval u j := by
          intro j
          dsimp only [v_in]
          simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [Matrix.of_apply, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero,
            zero_add, cat2]
        funext idx
        simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Pi.zero_apply, add_zero,
          Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        unfold cat2
        cases hidx : finSumFinEquiv.symm idx with
        | inl i =>
          simp only [Matrix.of_apply, hidx, Equiv.symm_apply_apply, zero_mul,
            Finset.sum_const_zero, add_zero, NeuralNetwork.multidimAct, hstep_inl]
          fin_cases i
          · simp [Fin.sum_univ_four, ← sub_eq_add_neg]
          · simp [Fin.sum_univ_four, ← sub_eq_add_neg]
        | inr j =>
          simp only [Matrix.of_apply, hidx, Equiv.symm_apply_apply, zero_mul,
            Finset.sum_const_zero, zero_add, NeuralNetwork.multidimAct, hstep_inr]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rfl
      rw [hmid]
      exact realize_carry2Chain tail a b _

private lemma hiddenNodes_carry2Chain :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n),
      hiddenNodes ⟨2 + m, 2 + n, carry2Chain c⟩ =
        hiddenNodes ⟨m, n, c⟩ + 4 * c.hiddenLength
  | _, _, NeuralNetwork.ANNChain.single _ => by
      simp [carry2Chain, hiddenNodes_def, NeuralNetwork.ANN.length, NeuralNetwork.ANNChain.length,
        NeuralNetwork.ANNChain.hiddenLength]
  | _, _, NeuralNetwork.ANNChain.cons (k := k) head tail => by
      simp only [carry2Chain]
      rw [hiddenNodes_ann_cons, hiddenNodes_ann_cons, hiddenNodes_prependComp_eq,
        hiddenNodes_carry2Chain tail, NeuralNetwork.ANNChain.hiddenLength_def,
        NeuralNetwork.ANNChain.hiddenLength_def]
      have hlen : (NeuralNetwork.ANNChain.cons head tail).length = tail.length + 1 := rfl
      have hpos : 1 ≤ tail.length := tail.one_le_length
      omega

/-- One binary-search step `![y, x_low] ↦ ![y, x_low + (if y > f̃(x_low + step) then step else 0)]`
implemented as a `ReluStepChain 2 2` using one copy of `c : ANNChain 1 1`. -/
private def bisectStepChain (c : NeuralNetwork.ANNChain 1 1) (stepSize : ℝ) :
    ReluStepChain 2 2 :=
  let prepLayer : NeuralNetwork.AffineLayer 2 (2 + 1) :=
    ⟨Matrix.of fun r col ↦ match finSumFinEquiv.symm r with
        | Sum.inl i => if i = col then 1 else 0
        | Sum.inr _ => if col = 1 then 1 else 0,
     fun r ↦ match finSumFinEquiv.symm r with
        | Sum.inl _ => 0
        | Sum.inr _ => stepSize⟩
  let evalPart : ReluStepChain 2 (2 + 1) :=
    ReluStepChain.ofANNChain ((carry2Chain c).prependComp prepLayer)
  let stepHead : NeuralNetwork.AffineLayer (2 + 1) 5 :=
    ⟨Matrix.of fun r col ↦ match finSumFinEquiv.symm col with
        | Sum.inl i =>
            if r.val = 0 ∧ i = 0 then 1
            else if r.val = 1 ∧ i = 0 then -1
            else if r.val = 2 ∧ i = 1 then 1
            else if r.val = 3 ∧ i = 1 then -1
            else if r.val = 4 ∧ i = 0 then 1
            else 0
        | Sum.inr _ => if r.val = 4 then -1 else 0,
     0⟩
  let stepMask : Fin 5 → Bool := fun r ↦ r.val = 4
  let stepTail : NeuralNetwork.AffineLayer 5 2 :=
    ⟨Matrix.of fun i r ↦
        if i = 0 then
          if r.val = 0 then 1 else if r.val = 1 then -1 else 0
        else
          if r.val = 2 then 1 else if r.val = 3 then -1
          else if r.val = 4 then stepSize else 0,
     0⟩
  let updatePart : ReluStepChain (2 + 1) 2 :=
    ReluStepChain.cons stepHead stepMask (ReluStepChain.single stepTail)
  updatePart.comp evalPart

private lemma realize_bisectStepChain (c : NeuralNetwork.ANNChain 1 1) (stepSize y x_low : ℝ) :
    (bisectStepChain c stepSize).realize ![y, x_low] =
      ![y, x_low + (if c.realize NeuralNetwork.relu ![x_low + stepSize] 0 < y
        then stepSize else 0)] := by
  unfold bisectStepChain
  rw [ReluStepChain.realize_comp, ReluStepChain.realize_ofANNChain,
    NeuralNetwork.ANNChain.realize_prependComp]
  have hprep :
      (⟨Matrix.of fun r col ↦ match finSumFinEquiv.symm r with
          | Sum.inl i => if i = col then 1 else 0
          | Sum.inr _ => if col = 1 then 1 else 0,
        fun r ↦ match finSumFinEquiv.symm r with
          | Sum.inl _ => 0
          | Sum.inr _ => stepSize⟩ : NeuralNetwork.AffineLayer 2 (2 + 1)).eval ![y, x_low] =
      cat2 y x_low ![x_low + stepSize] := by
    funext idx
    simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold cat2
    cases hidx : finSumFinEquiv.symm idx with
    | inl i => fin_cases i <;> simp
    | inr j => fin_cases j; simp
  rw [hprep, realize_carry2Chain]
  set y_mid : ℝ := c.realize NeuralNetwork.relu ![x_low + stepSize] 0
  have hvec : c.realize NeuralNetwork.relu ![x_low + stepSize] = ![y_mid] := by
    funext i; fin_cases i; rfl
  rw [hvec]
  simp only [ReluStepChain.realize]
  set v5 : Fin 5 → ℝ :=
    (⟨Matrix.of fun r col ↦ match finSumFinEquiv.symm col with
        | Sum.inl i =>
            if r.val = 0 ∧ i = 0 then 1
            else if r.val = 1 ∧ i = 0 then -1
            else if r.val = 2 ∧ i = 1 then 1
            else if r.val = 3 ∧ i = 1 then -1
            else if r.val = 4 ∧ i = 0 then 1
            else 0
        | Sum.inr _ => if r.val = 4 then -1 else 0,
      0⟩ : NeuralNetwork.AffineLayer (2 + 1) 5).eval (cat2 y x_low ![y_mid])
  have hpre5 : ∀ r : Fin 5, v5 r =
      if r.val = 0 then y else if r.val = 1 then -y
      else if r.val = 2 then x_low else if r.val = 3 then -x_low
      else y - y_mid := by
    intro r
    dsimp only [v5]
    simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Pi.zero_apply, add_zero,
      Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, cat2, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases r <;> simp [sub_eq_add_neg]
  funext i
  simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply, mixedAct, hpre5]
  fin_cases i
  · simp [← sub_eq_add_neg]
  · simp [heaviside, ← sub_eq_add_neg]

private lemma hiddenNodes_bisectStepChain (c : NeuralNetwork.ANNChain 1 1) (stepSize : ℝ) :
    (bisectStepChain c stepSize).hiddenNodes =
      hiddenNodes ⟨1, 1, c⟩ + 4 * c.hiddenLength + 5 := by
  unfold bisectStepChain
  rw [ReluStepChain.hiddenNodes_comp, hiddenNodes_ofANNChain_eq,
    hiddenNodes_prependComp_eq, hiddenNodes_carry2Chain]
  simp only [ReluStepChain.hiddenNodes]
  omega

/-- Iterated `t`-step binary-search chain on `[a, b]` using `t` copies of `c : ANNChain 1 1`,
mapping `![y, x_low]` after `t` bisection steps with initial width `w`. -/
private def bisectLoopChain (c : NeuralNetwork.ANNChain 1 1) :
    ℕ → ℝ → ReluStepChain 2 2
  | 0, _ => ReluStepChain.single ⟨1, 0⟩
  | t + 1, w => (bisectLoopChain c t (w / 2)).comp (bisectStepChain c (w / 2))

private lemma hiddenNodes_bisectLoopChain (c : NeuralNetwork.ANNChain 1 1) :
    ∀ (t : ℕ) (w : ℝ),
      (bisectLoopChain c t w).hiddenNodes =
        t * (hiddenNodes ⟨1, 1, c⟩ + 4 * c.hiddenLength + 5)
  | 0, _ => by simp [bisectLoopChain, ReluStepChain.hiddenNodes]
  | t + 1, w => by
      simp only [bisectLoopChain]
      rw [ReluStepChain.hiddenNodes_comp, hiddenNodes_bisectLoopChain c t (w / 2),
        hiddenNodes_bisectStepChain]
      ring

private lemma bisectLoopChain_invariant (c : NeuralNetwork.ANNChain 1 1)
    {a b y : ℝ} :
    ∀ (t : ℕ) (x_low w : ℝ), 0 < w →
      a ≤ x_low → x_low + w ≤ b →
      (x_low = a ∨ c.realize NeuralNetwork.relu ![x_low] 0 < y) →
      (x_low + w = b ∨ y ≤ c.realize NeuralNetwork.relu ![x_low + w] 0) →
      let out := (bisectLoopChain c t w).realize ![y, x_low]
      out 0 = y ∧ a ≤ out 1 ∧ out 1 + w / 2 ^ t ≤ b ∧
      (out 1 = a ∨ c.realize NeuralNetwork.relu ![out 1] 0 < y) ∧
      (out 1 + w / 2 ^ t = b ∨
        y ≤ c.realize NeuralNetwork.relu ![out 1 + w / 2 ^ t] 0)
  | 0, x_low, w, _, hlo, hhi, hL, hR => by
      simp only [bisectLoopChain, ReluStepChain.realize, NeuralNetwork.AffineLayer.eval,
        Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, pow_zero, div_one]
      exact ⟨trivial, hlo, hhi, hL, hR⟩
  | t + 1, x_low, w, hw, hlo, hhi, hL, hR => by
      simp only [bisectLoopChain, ReluStepChain.realize_comp, realize_bisectStepChain]
      set x_mid : ℝ := x_low + w / 2
      have hdiv : (w / 2) / 2 ^ t = w / 2 ^ (t + 1) := by
        rw [div_div, pow_succ, mul_comm]
      by_cases hlt : c.realize NeuralNetwork.relu ![x_mid] 0 < y
      · simp only [hlt, ↓reduceIte]
        have hR' : x_mid + w / 2 = b ∨ y ≤ c.realize NeuralNetwork.relu ![x_mid + w / 2] 0 := by
          have heq : x_mid + w / 2 = x_low + w := by dsimp [x_mid]; ring
          rwa [heq]
        have hstep := bisectLoopChain_invariant c (a := a) (b := b) (y := y) t x_mid (w / 2)
          (by linarith) (by dsimp [x_mid]; linarith) (by dsimp [x_mid]; linarith)
          (Or.inr hlt) hR'
        simpa only [hdiv] using hstep
      · simp only [hlt, ↓reduceIte, add_zero]
        have hstep := bisectLoopChain_invariant c (a := a) (b := b) (y := y) t x_low (w / 2)
          (by linarith) hlo (by linarith) hL (Or.inr (le_of_not_gt hlt))
        simpa only [hdiv] using hstep

/-- Complete binary-search `ReluStepANN` inverting `c` on `[a, b]` in `t` steps. -/
private def bisectInverseANN (c : NeuralNetwork.ANNChain 1 1) (a b : ℝ) (t : ℕ) : ReluStepANN :=
  let initLayer : NeuralNetwork.AffineLayer 1 2 :=
    ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, ![0, a]⟩
  let outLayer : NeuralNetwork.AffineLayer 2 1 :=
    ⟨Matrix.of fun _ j ↦ if j = 1 then 1 else 0, ![(b - a) / 2 ^ (t + 1)]⟩
  let fullChain : ReluStepChain 1 1 :=
    (ReluStepChain.single outLayer).comp ((bisectLoopChain c t (b - a)).prependComp initLayer)
  ⟨1, 1, fullChain⟩

/-- Replace any `0`-width hidden layer in a ReLU chain by an equivalent constant `single` layer,
preserving realization while guaranteeing `hiddenLength ≤ hiddenNodes` and not increasing
`hiddenNodes`. -/
def pruneZeroLayers :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → NeuralNetwork.ANNChain m n
  | _, _, NeuralNetwork.ANNChain.single L => NeuralNetwork.ANNChain.single L
  | _, _, NeuralNetwork.ANNChain.cons (k := 0) _ tail =>
      NeuralNetwork.ANNChain.single ⟨0, tail.realize NeuralNetwork.relu Fin.elim0⟩
  | _, _, NeuralNetwork.ANNChain.cons (k := _ + 1) head tail =>
      NeuralNetwork.ANNChain.cons head (pruneZeroLayers tail)

lemma realize_pruneZeroLayers :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (x : Fin m → ℝ),
      (pruneZeroLayers c).realize NeuralNetwork.relu x = c.realize NeuralNetwork.relu x
  | _, _, NeuralNetwork.ANNChain.single _, _ => rfl
  | _, _, NeuralNetwork.ANNChain.cons (k := 0) head tail, x => by
      simp only [pruneZeroLayers, NeuralNetwork.ANNChain.realize, NeuralNetwork.AffineLayer.eval,
        Matrix.zero_mulVec, zero_add]
      congr 1; exact Subsingleton.elim _ _
  | _, _, NeuralNetwork.ANNChain.cons (k := _ + 1) head tail, x => by
      simp only [pruneZeroLayers, NeuralNetwork.ANNChain.realize]
      exact realize_pruneZeroLayers tail _

lemma hiddenNodes_pruneZeroLayers_le :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n),
      hiddenNodes ⟨m, n, pruneZeroLayers c⟩ ≤ hiddenNodes ⟨m, n, c⟩
  | _, _, NeuralNetwork.ANNChain.single _ => le_rfl
  | _, _, NeuralNetwork.ANNChain.cons (k := 0) _ _ => by
      simp [pruneZeroLayers, hiddenNodes_def, NeuralNetwork.ANN.length,
        NeuralNetwork.ANNChain.length]
  | _, _, NeuralNetwork.ANNChain.cons (k := k + 1) _ tail => by
      simp only [pruneZeroLayers]
      rw [hiddenNodes_ann_cons, hiddenNodes_ann_cons]
      exact Nat.add_le_add_left (hiddenNodes_pruneZeroLayers_le tail) (k + 1)

lemma hiddenLength_pruneZeroLayers_le :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n),
      (pruneZeroLayers c).hiddenLength ≤ hiddenNodes ⟨m, n, pruneZeroLayers c⟩
  | _, _, NeuralNetwork.ANNChain.single _ => by
      simp [pruneZeroLayers, NeuralNetwork.ANNChain.hiddenLength]
  | _, _, NeuralNetwork.ANNChain.cons (k := 0) _ _ => by
      simp [pruneZeroLayers, NeuralNetwork.ANNChain.hiddenLength]
  | _, _, NeuralNetwork.ANNChain.cons (k := k + 1) head tail => by
      simp only [pruneZeroLayers]
      rw [hiddenNodes_ann_cons, NeuralNetwork.ANNChain.hiddenLength_def]
      have hih := hiddenLength_pruneZeroLayers_le tail
      have hpos : 1 ≤ (pruneZeroLayers tail).length := (pruneZeroLayers tail).one_le_length
      rw [NeuralNetwork.ANNChain.hiddenLength_def] at hih
      have hlen : (NeuralNetwork.ANNChain.cons head (pruneZeroLayers tail)).length =
          (pruneZeroLayers tail).length + 1 := rfl
      omega

/-- **Lemma 3.2 (`inverseapprox`)**: Let `f : ℝ → ℝ` satisfy the uniform lower-slope bound
`m * (x₂ - x₁) ≤ f x₂ - f x₁` for all `a ≤ x₁ ≤ x₂ ≤ b` (equivalently `f⁻¹` is `1 / m`-Lipschitz,
matching `f' ≥ 1 / L` with `L = 1 / m`). If a ReLU network `Φ_f` of size `N` approximates `f` to
within `ε ≥ 0` on `[a, b]`, then for every `t : ℕ` and `ζ > 0` there exists a pure ReLU network
`Ψ` of size `≤ 12 * (t + 1) * (N + 2)` and a measurable set `B ⊆ [f a, f b]` with
`volume ([f a, f b] \ B) < ENNReal.ofReal ζ` such that for every `x ∈ [a, b]` with `f x ∈ B`,
`|Ψ(f x) - x| ≤ (b - a) * 2⁻¹ ^ t + ε / m`. -/
theorem inverseapprox {f : ℝ → ℝ} {a b m ε ζ : ℝ}
    (hab : a < b) (hm : 0 < m) (hε : 0 ≤ ε) (hζ : 0 < ζ)
    (hslope : ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b, x₁ ≤ x₂ → m * (x₂ - x₁) ≤ f x₂ - f x₁)
    (Φ_f : NeuralNetwork.ANN) (hin_f : Φ_f.inDim = 1) (hout_f : Φ_f.outDim = 1)
    (hf_approx : ∀ x ∈ Set.Icc a b, |realizeScalar Φ_f hin_f hout_f x - f x| ≤ ε)
    (t : ℕ) :
    ∃ (Ψ : NeuralNetwork.ANN) (B : Set ℝ),
      B ⊆ Set.Icc (f a) (f b) ∧ MeasurableSet B ∧
      volume (Set.Icc (f a) (f b) \ B) < ENNReal.ofReal ζ ∧
      Ψ.inDim = 1 ∧ Ψ.outDim = 1 ∧
      totalNodes Ψ ≤ 12 * (t + 1) * (totalNodes Φ_f + 2) ∧
      ∀ (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1) (x : ℝ),
        x ∈ Set.Icc a b → f x ∈ B →
          |realizeScalar Ψ hin hout (f x) - x| ≤ (b - a) * (2⁻¹ : ℝ) ^ t + ε / m := by
  let c₀ : NeuralNetwork.ANNChain 1 1 := Φ_f.chain.cast hin_f hout_f
  let c : NeuralNetwork.ANNChain 1 1 := pruneZeroLayers c₀
  have hc_real : ∀ x : ℝ, c.realize NeuralNetwork.relu ![x] 0 =
      realizeScalar Φ_f hin_f hout_f x := fun x ↦ by
    rw [realize_pruneZeroLayers, realizeScalar_def]
    simp [c₀, NeuralNetwork.ANN.realizeAt, NeuralNetwork.ANN.realize,
      NeuralNetwork.ANNChain.realize_cast, NeuralNetwork.castVec_apply]
  have hc₀_hid : hiddenNodes ⟨1, 1, c₀⟩ = hiddenNodes Φ_f := by
    rw [hiddenNodes_def, hiddenNodes_def]
    have hlen : (⟨1, 1, c₀⟩ : NeuralNetwork.ANN).length = Φ_f.length := by
      simp [c₀, NeuralNetwork.ANN.length]
    rw [hlen]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c₀, NeuralNetwork.ANN.dimAt]
  have hc_hid_le : hiddenNodes ⟨1, 1, c⟩ ≤ hiddenNodes Φ_f :=
    (hiddenNodes_pruneZeroLayers_le c₀).trans_eq hc₀_hid
  have hc_hlen_le : c.hiddenLength ≤ hiddenNodes Φ_f :=
    (hiddenLength_pruneZeroLayers_le c₀).trans hc_hid_le
  -- Build the `t`-step binary-search `ReluStepANN`
  let Φ_step : ReluStepANN := bisectInverseANN c a b t
  -- Bound `Φ_step.totalNodes`
  have hstep_nodes : Φ_step.totalNodes ≤ 6 * (t + 1) * (totalNodes Φ_f + 2) := by
    have htot := totalNodes_reluStepChain_eq Φ_step.chain
    have hhid : Φ_step.chain.hiddenNodes =
        t * (hiddenNodes ⟨1, 1, c⟩ + 4 * c.hiddenLength + 5) := by
      dsimp only [Φ_step, bisectInverseANN]
      rw [ReluStepChain.hiddenNodes_comp, ReluStepChain.hiddenNodes_prependComp,
        hiddenNodes_bisectLoopChain]
      simp [ReluStepChain.hiddenNodes]
    have hΦ_tot : totalNodes Φ_f = 1 + hiddenNodes Φ_f + 1 := by
      rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim, hin_f, hout_f]
    have hstep_tot : Φ_step.totalNodes = 1 + Φ_step.chain.hiddenNodes + 1 := by
      rw [ReluStepANN.totalNodes_def]; exact htot
    rw [hstep_tot, hhid]
    have hinner : hiddenNodes ⟨1, 1, c⟩ + 4 * c.hiddenLength + 5 ≤
        5 * (totalNodes Φ_f + 2) := by omega
    have hmul : t * (hiddenNodes ⟨1, 1, c⟩ + 4 * c.hiddenLength + 5) ≤
        t * (5 * (totalNodes Φ_f + 2)) := Nat.mul_le_mul_left t hinner
    have h5 : t * (5 * (totalNodes Φ_f + 2)) = 5 * (t * (totalNodes Φ_f + 2)) := by ring
    have hexpand : 6 * (t + 1) * (totalNodes Φ_f + 2) =
        6 * (t * (totalNodes Φ_f + 2)) + 6 * (totalNodes Φ_f + 2) := by ring
    omega
  -- Pointwise accuracy of `Φ_step` on `f '' [a, b]`
  have hstep_acc : ∀ x ∈ Set.Icc a b,
      |Φ_step.realize ![f x] (0 : Fin 1) - x| ≤ (b - a) * (2⁻¹ : ℝ) ^ t + ε / m := by
    intro x hx
    have heval : Φ_step.realize ![f x] (0 : Fin 1) =
        ((bisectLoopChain c t (b - a)).realize ![f x, a]) 1 + (b - a) / 2 ^ (t + 1) := by
      dsimp only [Φ_step, bisectInverseANN]
      rw [ReluStepANN.realize_def, ReluStepChain.realize_comp, ReluStepChain.realize_prependComp]
      have hinit : (⟨Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0, ![0, a]⟩ :
          NeuralNetwork.AffineLayer 1 2).eval ![f x] = ![f x, a] := by
        funext i
        simp only [NeuralNetwork.AffineLayer.eval, Pi.add_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
        fin_cases i <;> simp
      rw [hinit]
      simp [ReluStepChain.realize, NeuralNetwork.AffineLayer.eval, Matrix.mulVec, dotProduct]
    rw [heval]
    have hinv := bisectLoopChain_invariant c (a := a) (b := b) (y := f x) t a (b - a)
      (sub_pos.mpr hab) le_rfl (by linarith) (Or.inl rfl)
      (Or.inl (by ring))
    set x_lo := ((bisectLoopChain c t (b - a)).realize ![f x, a]) 1
    set w_t := (b - a) / 2 ^ t
    have ⟨_, hlo_ge, hhi_le, hL, hR⟩ := hinv
    have hx_lo_mem : x_lo ∈ Set.Icc a b := ⟨hlo_ge, by
      have : 0 ≤ w_t := div_nonneg (sub_pos.mpr hab).le (by positivity)
      linarith⟩
    have hx_hi_mem : x_lo + w_t ∈ Set.Icc a b := ⟨by
      have : 0 ≤ w_t := div_nonneg (sub_pos.mpr hab).le (by positivity)
      linarith, hhi_le⟩
    -- Lower bound: `x_lo - ε / m ≤ x`
    have hlow_bd : x_lo - ε / m ≤ x := by
      rcases hL with hxa | hlt
      · dsimp only [x_lo]; rw [hxa]; linarith [hx.1, div_nonneg hε hm.le]
      · rcases le_or_gt x_lo x with hle | hgt
        · linarith [div_nonneg hε hm.le]
        · have h1 := hslope x hx x_lo hx_lo_mem hgt.le
          have h2 := hf_approx x_lo hx_lo_mem
          rw [← hc_real x_lo, abs_le] at h2
          have h3 : m * (x_lo - x) < ε := by linarith
          have h4 : x_lo - x < ε / m := (lt_div_iff₀ hm).mpr (by linarith)
          linarith
    -- Upper bound: `x ≤ x_lo + w_t + ε / m`
    have hhi_bd : x ≤ x_lo + w_t + ε / m := by
      rcases hR with hrb | hle_y
      · rw [hrb]; linarith [hx.2, div_nonneg hε hm.le]
      · rcases le_or_gt x (x_lo + w_t) with hle | hgt
        · linarith [div_nonneg hε hm.le]
        · have h1 := hslope (x_lo + w_t) hx_hi_mem x hx hgt.le
          have h2 := hf_approx (x_lo + w_t) hx_hi_mem
          rw [← hc_real (x_lo + w_t), abs_le] at h2
          have h3 : m * (x - (x_lo + w_t)) ≤ ε := by linarith
          have h4 : x - (x_lo + w_t) ≤ ε / m := (le_div_iff₀ hm).mpr (by linarith)
          linarith
    have hhalf : (b - a) / 2 ^ (t + 1) = w_t / 2 := by
      dsimp only [w_t]; rw [pow_succ, div_div]
    have hw_eq : w_t = (b - a) * (2⁻¹ : ℝ) ^ t := by
      dsimp only [w_t]; rw [inv_pow, div_eq_mul_inv]
    have hw_nn : 0 ≤ w_t := div_nonneg (sub_pos.mpr hab).le (by positivity)
    rw [abs_le]
    constructor <;> linarith
  -- Apply Lemma 3.1 (`stepimpliesgiveup`) to eliminate step activations on `A := [f a, f b]`
  -- pushed into `Fin 1 → ℝ` via the measure-preserving equivalence `e1 : ℝ ≃ᵐ (Fin 1 → ℝ)`.
  let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he1_apply : ∀ y : ℝ, e1 y = ![y] := fun y ↦ by
    funext i; fin_cases i; rfl
  have he1_pres : MeasurePreserving e1 volume volume := by
    have h := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    exact h.symm
  let A_vec : Set (Fin 1 → ℝ) := e1 '' Set.Icc (f a) (f b)
  have hA_meas : MeasurableSet A_vec := e1.measurableSet_image.mpr measurableSet_Icc
  have hA_fin : volume A_vec ≠ ⊤ := by
    have hpre : e1 ⁻¹' A_vec = Set.Icc (f a) (f b) := e1.preimage_image _
    rw [← he1_pres.measure_preimage hA_meas.nullMeasurableSet, hpre, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  -- Apply `stepimpliesgiveup` with target `Φ_step.realize` and error `0` (exact on `B_vec`)
  obtain ⟨Ψ, B_vec, hB_sub, hB_meas, hB_diff, hΨ_in, hΨ_out, hΨ_nodes, hΨ_eq⟩ :=
    stepimpliesgiveup Φ_step hA_meas hA_fin Φ_step.realize hζ
      (ε := 0) (fun x _ i ↦ by rw [sub_self, abs_zero])
  let B : Set ℝ := e1 ⁻¹' B_vec
  have hB_sub_Icc : B ⊆ Set.Icc (f a) (f b) := by
    intro y hy
    have hmem : e1 y ∈ e1 '' Set.Icc (f a) (f b) := hB_sub hy
    exact e1.injective.mem_set_image.mp hmem
  have hB_meas_R : MeasurableSet B := e1.measurable hB_meas
  have hB_diff_R : volume (Set.Icc (f a) (f b) \ B) < ENNReal.ofReal ζ := by
    let B_vec1 : Set (Fin 1 → ℝ) := B_vec
    have hpre : e1 ⁻¹' (A_vec \ B_vec1) = Set.Icc (f a) (f b) \ B := by
      rw [Set.preimage_sdiff, e1.preimage_image]
    rw [← hpre, he1_pres.measure_preimage (hA_meas.diff hB_meas).nullMeasurableSet]
    exact hB_diff
  have h26 : 2 * (6 * (t + 1) * (totalNodes Φ_f + 2)) =
      12 * (t + 1) * (totalNodes Φ_f + 2) := by ring
  refine ⟨Ψ, B, hB_sub_Icc, hB_meas_R, hB_diff_R, hΨ_in, hΨ_out,
    hΨ_nodes.trans ((Nat.mul_le_mul_left 2 hstep_nodes).trans_eq h26), ?_⟩
  intro hin hout x hx hfxB
  have hmem_vec : ![f x] ∈ B_vec := by rw [← he1_apply]; exact hfxB
  have hagree : realizeScalar Ψ hin hout (f x) = Φ_step.realize ![f x] (0 : Fin 1) := by
    rw [realizeScalar_def]
    exact (hΨ_eq hin hout ![f x] hmem_vec (0 : Fin 1)).1
  rw [hagree]
  exact hstep_acc x hx

/-- Derivative-based form of **Lemma 3.2 (`inverseapprox`)**: if `f` is continuous on `[a, b]`
and has derivative `f' x ≥ m > 0` on `(a, b)`, then `f` satisfies the lower-slope hypothesis of
`inverseapprox`. -/
theorem inverseapprox_of_deriv {f f' : ℝ → ℝ} {a b m ε ζ : ℝ}
    (hab : a < b) (hm : 0 < m) (hε : 0 ≤ ε) (hζ : 0 < ζ)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hlow : ∀ x ∈ Set.Ioo a b, m ≤ f' x)
    (Φ_f : NeuralNetwork.ANN) (hin_f : Φ_f.inDim = 1) (hout_f : Φ_f.outDim = 1)
    (hf_approx : ∀ x ∈ Set.Icc a b, |realizeScalar Φ_f hin_f hout_f x - f x| ≤ ε)
    (t : ℕ) :
    ∃ (Ψ : NeuralNetwork.ANN) (B : Set ℝ),
      B ⊆ Set.Icc (f a) (f b) ∧ MeasurableSet B ∧
      volume (Set.Icc (f a) (f b) \ B) < ENNReal.ofReal ζ ∧
      Ψ.inDim = 1 ∧ Ψ.outDim = 1 ∧
      totalNodes Ψ ≤ 12 * (t + 1) * (totalNodes Φ_f + 2) ∧
      ∀ (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1) (x : ℝ),
        x ∈ Set.Icc a b → f x ∈ B →
          |realizeScalar Ψ hin hout (f x) - x| ≤ (b - a) * (2⁻¹ : ℝ) ^ t + ε / m := by
  have hslope : ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b, x₁ ≤ x₂ →
      m * (x₂ - x₁) ≤ f x₂ - f x₁ := by
    intro x₁ hx₁ x₂ hx₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    · have hsub_Icc : Set.Icc x₁ x₂ ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc hx₁.1 hx₂.2
      have hsub_Ioo : Set.Ioo x₁ x₂ ⊆ Set.Ioo a b :=
        Set.Ioo_subset_Ioo hx₁.1 hx₂.2
      obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope f f' hlt (hcont.mono hsub_Icc)
        (fun x hx ↦ hderiv x (hsub_Ioo hx))
      have hmc' : f x₂ - f x₁ = f' c * (x₂ - x₁) := by
        have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        exact ((eq_div_iff hne).mp hmc).symm
      rw [hmc']
      exact mul_le_mul_of_nonneg_right (hlow c (hsub_Ioo hc)) (sub_nonneg.mpr hlt.le)
  exact inverseapprox hab hm hε hζ hslope Φ_f hin_f hout_f hf_approx t

/-- **Counterexample to the literal `f' ≥ L` typo in `arXiv:1810.11158v1` Lemma 3.2**:
for `f(x) = x / 100` on `[0, 100]` (`L = 1 / 100`, so `f'(x) = L` everywhere) and the exact
`ε`-approximator `f̃(x) = x / 100 + ε` (`ε = 1 / 1000`), the inverse error `|f̃⁻¹(y) - f⁻¹(y)|`
is `100 * ε = ε / L`, which is strictly larger than `(b - a) * 2^(-t) + ε * L` for `t = 20`. -/
theorem inverseapprox_v1_counterexample :
    let f : ℝ → ℝ := fun x ↦ x / 100
    let f_tilde : ℝ → ℝ := fun x ↦ x / 100 + 1 / 1000
    let L : ℝ := 1 / 100
    let ε : ℝ := 1 / 1000
    (∀ x : ℝ, HasDerivAt f L x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 100, |f_tilde x - f x| ≤ ε) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, |100 * (y - ε) - 100 * y| > (100 - 0) * (2⁻¹ : ℝ) ^ 20 + ε * L) := by
  refine ⟨fun x ↦ ?_, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const (100 : ℝ)
  · simp only [add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]; exact le_rfl
  · have hdiff : (100 : ℝ) * (y - 1 / 1000) - 100 * y = -(1 / 10) := by ring
    rw [hdiff]; norm_num

/-! ### 3. Theorem 3.4 (`inversenormalcdfapprox`): Approximating `Φ⁻¹` -/

/-- **Theorem 3.4 (`inversenormalcdfapprox`)**: For any accuracy `ε > 0` and mistake measure
`ζ > 0`, there exists a pure ReLU network `Ψ : ℝ → ℝ` with `polylog(1/ε)` total nodes (independent
of `ζ`) and a measurable set `A ⊆ [Φ(-ln(1/ε)), Φ(ln(1/ε))]` of Lebesgue measure `< ζ` such that
`|Ψ(u) - Φ⁻¹(u)| ≤ ε` for every `u ∈ [Φ(-ln(1/ε)), Φ(ln(1/ε))] \ A`. -/
theorem inversenormalcdfapprox {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ (Ψ : NeuralNetwork.ANN) (A : Set ℝ),
      MeasurableSet A ∧ volume A < ENNReal.ofReal ζ ∧
      Ψ.inDim = 1 ∧ Ψ.outDim = 1 ∧
      (totalNodes Ψ : ℝ) ≤ 10 ^ 10 * (Real.log (max (1 / ε) 2) + 4) ^ 14 ∧
      ∀ (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1) (u : ℝ),
        u ∈ Set.Icc (stdNormalCDF (-Real.log (1 / ε))) (stdNormalCDF (Real.log (1 / ε))) →
        u ∉ A →
          |realizeScalar Ψ hin hout u - stdNormalInvCDF u| ≤ ε := by
  set L : ℝ := Real.log (max (1 / ε) 2)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
  have hL_ge : Real.log (1 / ε) ≤ L :=
    Real.log_le_log (by positivity) (le_max_left _ _)
  set R : ℝ := max 1 L
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_geL : L ≤ R := le_max_right _ _
  have hR_le : R ≤ L + 4 := max_le (by linarith) (by linarith)
  -- Lower bound `m = (1 / 3) * exp (-R^2 / 2)` on `Φ'(x)` over `[-R, R]`
  set m : ℝ := (1 / 3 : ℝ) * Real.exp (-(R ^ 2 / 2))
  have hm_pos : 0 < m := by positivity
  -- Target CDF accuracy `ε_cdf = (ε / 2) * m`
  set ε_cdf : ℝ := (ε / 2) * m
  have hε_cdf_pos : 0 < ε_cdf := by positivity
  obtain ⟨Φ_cdf, hin_cdf, hout_cdf, hnodes_cdf, hspec_cdf⟩ := normalcdfapprox hε_cdf_pos
  -- Binary search iterations `t` so `2 * R * 2^(-t) ≤ ε / 2`
  set t : ℕ := Nat.ceil (Real.log (max (4 * R / ε) 2) / Real.log 2)
  have hcont_cdf : ContinuousOn stdNormalCDF (Set.Icc (-R) R) := by
    have h : Continuous stdNormalCDF := by
      rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    exact h.continuousOn
  have hderiv_cdf : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt stdNormalCDF (gaussianPDFReal 0 1 x) x := by
    intro x _
    rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have hlow_cdf : ∀ x ∈ Set.Ioo (-R) R, m ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx_sq : x ^ 2 ≤ R ^ 2 := by
      have : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
      simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
    rw [hpdf]
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    have hexp_ge : Real.exp (-(R ^ 2 / 2)) ≤ Real.exp (-(x ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hinv_ge hexp_ge (Real.exp_pos _).le (by positivity)
  obtain ⟨Ψ, B, hB_sub, hB_meas, hB_diff, hΨ_in, hΨ_out, hΨ_nodes, hΨ_acc⟩ :=
    inverseapprox_of_deriv (by linarith : -R < R) hm_pos hε_cdf_pos.le hζ
      hcont_cdf hderiv_cdf hlow_cdf Φ_cdf hin_cdf hout_cdf
      (fun x _ ↦ (hspec_cdf hin_cdf hout_cdf x).2) t
  let A : Set ℝ := Set.Icc (stdNormalCDF (-R)) (stdNormalCDF R) \ B
  have hA_meas : MeasurableSet A := measurableSet_Icc.diff hB_meas
  refine ⟨Ψ, A, hA_meas, hB_diff, hΨ_in, hΨ_out, ?_, ?_⟩
  · -- Polylog node bound `≤ 10^16 * (L + 4)^14`
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h
    have hlog_εcdf : Real.log (max (1 / ε_cdf) 2) + 4 ≤ (L + 4) ^ 2 := by
      have h1 : 1 / ε_cdf = 6 * (1 / ε) * Real.exp (R ^ 2 / 2) := by
        dsimp only [ε_cdf, m]
        rw [Real.exp_neg]
        field_simp
        ring
      have hle : max (1 / ε_cdf) 2 ≤ 6 * max (1 / ε) 2 * Real.exp (R ^ 2 / 2) := by
        apply max_le
        · rw [h1]; gcongr; exact le_max_left _ _
        · have h2 : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
          have he : (1 : ℝ) ≤ Real.exp (R ^ 2 / 2) := Real.one_le_exp (by positivity)
          nlinarith
      have hlog6 : Real.log 6 ≤ 2 := by
        have h6 : (6 : ℝ) ≤ Real.exp 2 := by
          have := Real.pow_div_factorial_le_exp (2 : ℝ) (by norm_num) 2
          have := Real.add_one_le_exp (2 : ℝ)
          have h3 : (2 : ℝ) ^ 3 / 6 ≤ Real.exp 2 := by
            have := Real.pow_div_factorial_le_exp (2 : ℝ) (by norm_num) 3
            simpa [Nat.factorial] using this
          have hsum : (1 : ℝ) + 2 + 2 ^ 2 / 2 + 2 ^ 3 / 6 ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
            simp [Finset.sum_range_succ, Nat.factorial] at h
            linarith
          linarith
        calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h6
          _ = 2 := Real.log_exp 2
      have hlog_bd : Real.log (max (1 / ε_cdf) 2) ≤ 2 + L + R ^ 2 / 2 := by
        calc Real.log (max (1 / ε_cdf) 2)
            ≤ Real.log (6 * max (1 / ε) 2 * Real.exp (R ^ 2 / 2)) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log 6 + L + R ^ 2 / 2 := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity), Real.log_exp]
          _ ≤ 2 + L + R ^ 2 / 2 := by linarith
      have hR2 : R ^ 2 ≤ (L + 4) ^ 2 := by nlinarith
      have hL4 : 2 + L + 4 ≤ (L + 4) ^ 2 / 2 := by nlinarith
      linarith
    have ht_le : (t : ℝ) + 1 ≤ 4 * (L + 4) := by
      have h1 : (t : ℝ) < Real.log (max (4 * R / ε) 2) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith [le_max_right (4 * R / ε) 2]))
          (by linarith))
      have hdiv : Real.log (max (4 * R / ε) 2) / Real.log 2 ≤
          2 * Real.log (max (4 * R / ε) 2) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ Real.log (max (4 * R / ε) 2) :=
          Real.log_nonneg (by linarith [le_max_right (4 * R / ε) 2])
        nlinarith
      have hmax : max (4 * R / ε) 2 ≤ 4 * R * max (1 / ε) 2 := by
        apply max_le
        · rw [div_eq_mul_inv, ← one_div]; gcongr; exact le_max_left _ _
        · have : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
          nlinarith
      have hlog4R : Real.log (4 * R) ≤ R + 2 := by
        have h4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hR : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < R)]
        rw [Real.log_mul (by norm_num) (by linarith)]; linarith
      have hlog_max : Real.log (max (4 * R / ε) 2) ≤ L + R + 2 := by
        calc Real.log (max (4 * R / ε) 2)
            ≤ Real.log (4 * R * max (1 / ε) 2) := Real.log_le_log (by positivity) hmax
          _ = Real.log (4 * R) + L := by rw [Real.log_mul (by positivity) (by positivity)]
          _ ≤ L + R + 2 := by linarith
      linarith
    have hnodes_r : (totalNodes Ψ : ℝ) ≤ 12 * ((t : ℝ) + 1) * ((totalNodes Φ_cdf : ℝ) + 2) := by
      exact_mod_cast hΨ_nodes
    have hpow6 : (Real.log (max (1 / ε_cdf) 2) + 4) ^ 6 ≤ ((L + 4) ^ 2) ^ 6 :=
      pow_le_pow_left₀ (by
        have := Real.log_nonneg (by linarith [le_max_right (1 / ε_cdf) 2] :
          (1 : ℝ) ≤ max (1 / ε_cdf) 2)
        linarith) hlog_εcdf 6
    have hcdf_bd : (totalNodes Φ_cdf : ℝ) + 2 ≤ 2 * 10 ^ 8 * (L + 4) ^ 12 := by
      have h12 : ((L + 4) ^ 2) ^ 6 = (L + 4) ^ 12 := by ring
      have hge1 : (1 : ℝ) ≤ (L + 4) ^ 12 := one_le_pow₀ (by linarith)
      linarith [hnodes_cdf, hpow6, h12]
    have hprod : 12 * ((t : ℝ) + 1) * ((totalNodes Φ_cdf : ℝ) + 2) ≤
        12 * (4 * (L + 4)) * (2 * 10 ^ 8 * (L + 4) ^ 12) := by
      have h1 : 12 * ((t : ℝ) + 1) ≤ 12 * (4 * (L + 4)) := by linarith
      exact mul_le_mul h1 hcdf_bd (by positivity) (by positivity)
    have hpow13 : (L + 4) ^ 13 ≤ (L + 4) ^ 14 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L + 4) 13]
    have hcoeff : 12 * (4 * (L + 4)) * (2 * 10 ^ 8 * (L + 4) ^ 12) =
        96 * 10 ^ 8 * (L + 4) ^ 13 := by ring
    linarith [hnodes_r, hprod, hcoeff, hpow13]
  · -- Accuracy on `[Φ(-ln(1/ε)), Φ(ln(1/ε))] \ A`
    intro hin hout u hu huA
    have hmono : Monotone stdNormalCDF := by
      rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    have hu_R : u ∈ Set.Icc (stdNormalCDF (-R)) (stdNormalCDF R) :=
      ⟨(hmono (by linarith)).trans hu.1, hu.2.trans (hmono (by linarith))⟩
    have huB : u ∈ B := by
      by_contra hnot
      exact huA ⟨hu_R, hnot⟩
    have hu_pos : 0 < u := lt_of_lt_of_le (by
      rw [stdNormalCDF_eq]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-R)) hu_R.1
    have hu_lt1 : u < 1 := lt_of_le_of_lt hu_R.2 (by
      rw [stdNormalCDF_eq]; exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero R)
    set x := stdNormalInvCDF u
    have hΦx : stdNormalCDF x = u := by
      dsimp only [x]
      rw [stdNormalCDF_eq, stdNormalInvCDF_def,
        TauCeti.Probability.cdf_gaussianReal_zero_one,
        TauCeti.Probability.quantile_gaussianReal_zero_one ⟨hu_pos, hu_lt1⟩]
      have hmul : (Real.sqrt 2 * Real.erfInv (2 * u - 1)) / Real.sqrt 2 =
          Real.erfInv (2 * u - 1) := mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr two_pos).ne'
      rw [hmul, Real.erf_erfInv (by constructor <;> linarith)]
      ring
    have hx_mem : x ∈ Set.Icc (-R) R := by
      have hstrict : StrictMono stdNormalCDF := by
        rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
        exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      exact ⟨hstrict.le_iff_le.mp (hΦx.symm ▸ hu_R.1), hstrict.le_iff_le.mp (hΦx.symm ▸ hu_R.2)⟩
    have hacc := hΨ_acc hin hout x hx_mem (hΦx.symm ▸ huB)
    rw [hΦx] at hacc
    have h2t : 4 * R / ε ≤ (2 : ℝ) ^ t := by
      have h1 : Real.log (max (4 * R / ε) 2) / Real.log 2 ≤ (t : ℝ) := Nat.le_ceil _
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : Real.log (max (4 * R / ε) 2) ≤ (t : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp h1
      have h3 : max (4 * R / ε) 2 ≤ Real.exp ((t : ℝ) * Real.log 2) :=
        (Real.log_le_iff_le_exp (by positivity)).mp h2
      have hexp2 : Real.exp ((t : ℝ) * Real.log 2) = (2 : ℝ) ^ t := by
        rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
      exact (le_max_left _ _).trans (hexp2 ▸ h3)
    have hterm1 : (R - -R) * (2⁻¹ : ℝ) ^ t ≤ ε / 2 := by
      rw [sub_neg_eq_add, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos two_pos t)]
      have : 4 * R ≤ (2 : ℝ) ^ t * ε := (div_le_iff₀ hε).mp h2t
      linarith
    have hterm2 : ε_cdf / m = ε / 2 := by dsimp only [ε_cdf]; field_simp
    linarith


end Papers.arxiv_1810_11158

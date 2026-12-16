/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Power Series, Normal CDF Approximation, and Normal-to-Uniform Transport (Section 3.1)

This module formalizes Section 3.1 and Appendices A.4–A.5 of `arXiv:1810.11158v1`:

- **Theorem 3.1 (`powerseries`)**: uniform `ε`-approximation of `x ↦ (x^0, ..., x^n)` on
  `[-M, M]` by a ReLU network of size `poly(n, ln M, ln(1/ε))`, built on `PaperLib`'s
  Yarotsky multiplication and product networks (`NeuralNetwork.ANN.prodRelu`).
- **Theorem 3.2 (`normalcdfapprox`)**: uniform `ε`-approximation of the standard normal CDF `Φ`
  on all of `ℝ` (with output in `[0, 1]`) by a ReLU network of size `poly(ln(1/ε))`.
- **Theorem 3.3 (`normal_to_uniform`)**: pushing standard univariate normal noise through the
  `polylog(1/ε)`-node ReLU network from Theorem 3.2 yields a distribution within Wasserstein-1
  distance `ε` of `U([0, 1])`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 1. Node-Count Helper from Depth and Maximum Hidden Width -/

lemma totalNodes_le_of_maxHiddenWidth (Φ : NeuralNetwork.ANN) :
    totalNodes Φ ≤ Φ.inDim + Φ.outDim + Φ.hiddenLength * Φ.maxHiddenWidth := by
  rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim, hiddenNodes_def]
  have hsum : ∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i ≤
      Φ.hiddenLength * Φ.maxHiddenWidth := by
    calc ∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i
        ≤ ∑ _i ∈ Finset.Ico 1 Φ.length, Φ.maxHiddenWidth := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
          exact Φ.dimAt_le_maxHiddenWidth h1 h2
      _ = (Finset.Ico 1 Φ.length).card * Φ.maxHiddenWidth := by simp
      _ = Φ.hiddenLength * Φ.maxHiddenWidth := by
          rw [Nat.card_Ico, NeuralNetwork.ANN.hiddenLength_def]
  omega

/-! ### 2. Theorem 3.1 (`powerseries`): Approximating `(x^0, ..., x^n)` on `[-M, M]` -/

/-- ReLU network computing an approximation of `x ↦ x^k` on `[-M, M]` via `ANN.prodRelu k M m`. -/
def monomialANN (k : ℕ) (M : ℝ) (m : ℕ) : NeuralNetwork.ANN :=
  (NeuralNetwork.ANN.prodRelu k M m).comp
    (NeuralNetwork.ANN.matrixANN (Matrix.of fun (_ : Fin k) (_ : Fin 1) ↦ (1 : ℝ)))
    (by rw [NeuralNetwork.ANN.inDim_prodRelu, NeuralNetwork.ANN.outDim_matrixANN])

lemma inDim_monomialANN (k : ℕ) (M : ℝ) (m : ℕ) : (monomialANN k M m).inDim = 1 := by rfl
lemma outDim_monomialANN (k : ℕ) (M : ℝ) (m : ℕ) : (monomialANN k M m).outDim = 1 := by rfl

lemma length_monomialANN_le (k : ℕ) (M : ℝ) (m : ℕ) :
    (monomialANN k M m).length ≤ k * (m + 2) + 1 := by
  unfold monomialANN
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]
  have h1 := (NeuralNetwork.ANN.prodRelu k M m).one_le_length
  have h2 := NeuralNetwork.ANN.length_prodRelu_le k M m
  omega

lemma maxHiddenWidth_monomialANN_le (k : ℕ) (M : ℝ) (m : ℕ) :
    (monomialANN k M m).maxHiddenWidth ≤ 2 * k + 10 := by
  unfold monomialANN
  rw [NeuralNetwork.ANN.maxHiddenWidth_comp, NeuralNetwork.ANN.maxHiddenWidth_matrixANN,
    max_eq_left (Nat.zero_le _)]
  exact NeuralNetwork.ANN.maxHiddenWidth_prodRelu_le k M m

lemma abs_realize_monomialANN_sub_le (k : ℕ) {M : ℝ} (hM : 0 < M) (m : ℕ)
    {x : ℝ} (hx : |x| ≤ M) :
    |(monomialANN k M m).realizeAt NeuralNetwork.relu
        (inDim_monomialANN k M m) (outDim_monomialANN k M m) ![x] 0 - x ^ k| ≤
      M ^ k * (k : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by
  have hreal :
      (monomialANN k M m).realizeAt NeuralNetwork.relu
          (inDim_monomialANN k M m) (outDim_monomialANN k M m) ![x] 0 =
        (NeuralNetwork.ANN.prodRelu k M m).realizeAt NeuralNetwork.relu
          (NeuralNetwork.ANN.inDim_prodRelu k M m) (NeuralNetwork.ANN.outDim_prodRelu k M m)
          (fun _ : Fin k ↦ x) 0 := by
    let Bmat := NeuralNetwork.ANN.matrixANN (Matrix.of fun (_ : Fin k) (_ : Fin 1) ↦ (1 : ℝ))
    have hcomp := congrFun (NeuralNetwork.ANN.realizeAt_comp
      (NeuralNetwork.ANN.prodRelu k M m) Bmat
      (by rw [NeuralNetwork.ANN.inDim_prodRelu, NeuralNetwork.ANN.outDim_matrixANN])
      NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN _)
      (NeuralNetwork.ANN.outDim_matrixANN _)
      (NeuralNetwork.ANN.inDim_prodRelu k M m) (NeuralNetwork.ANN.outDim_prodRelu k M m) ![x]) 0
    have hB : Bmat.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN _)
        (NeuralNetwork.ANN.outDim_matrixANN _) ![x] = fun _ : Fin k ↦ x := by
      funext i
      simp [Bmat, NeuralNetwork.ANN.realizeAt]
    rw [hB] at hcomp
    exact hcomp
  rw [hreal]
  have hprod : ∏ _i : Fin k, x = x ^ k := by simp
  rw [← hprod]
  exact NeuralNetwork.ANN.abs_realizeAt_prodRelu_sub_le k hM m (fun _ ↦ x) (fun _ ↦ hx)

/-- Parallel ReLU network approximating `x ↦ (x^0, x^1, ..., x^n)` on `[-M, M]`. -/
def powerSeriesANN (n : ℕ) (M : ℝ) (m : ℕ) : NeuralNetwork.ANN :=
  let D := n * (m + 2) + 1
  let branches : Fin (n + 1) → NeuralNetwork.ANN := fun k ↦
    (monomialANN k.val M m).extendDepth D
  let par := NeuralNetwork.ANN.parallelize D branches
  let bcast := NeuralNetwork.ANN.matrixANN
    (Matrix.of fun (_ : Fin par.inDim) (_ : Fin 1) ↦ (1 : ℝ))
  par.comp bcast (by rw [NeuralNetwork.ANN.outDim_matrixANN])

lemma inDim_powerSeriesANN (n : ℕ) (M : ℝ) (m : ℕ) : (powerSeriesANN n M m).inDim = 1 := by rfl

lemma outDim_powerSeriesANN (n : ℕ) (M : ℝ) (m : ℕ) :
    (powerSeriesANN n M m).outDim = n + 1 := by
  unfold powerSeriesANN
  dsimp only
  rw [NeuralNetwork.ANN.outDim_comp]
  have hlen : ∀ k : Fin (n + 1), ((monomialANN k.val M m).extendDepth (n * (m + 2) + 1)).length =
      n * (m + 2) + 1 := fun k ↦ by
    apply NeuralNetwork.ANN.length_extendDepth
    have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    exact (length_monomialANN_le k.val M m).trans (by nlinarith)
  rw [NeuralNetwork.ANN.outDim_parallelize hlen]
  simp [outDim_monomialANN]

lemma length_powerSeriesANN (n : ℕ) (M : ℝ) (m : ℕ) :
    (powerSeriesANN n M m).length = n * (m + 2) + 1 := by
  unfold powerSeriesANN
  dsimp only
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN,
    NeuralNetwork.ANN.length_parallelize (by omega)]
  omega

lemma totalNodes_powerSeriesANN_le (n : ℕ) (M : ℝ) (m : ℕ) :
    totalNodes (powerSeriesANN n M m) ≤
      (n + 2) + n * (m + 2) * ((n + 1) * (2 * n + 10)) := by
  let D := n * (m + 2) + 1
  let branches : Fin (n + 1) → NeuralNetwork.ANN := fun k ↦
    (monomialANN k.val M m).extendDepth D
  have hwidth : (powerSeriesANN n M m).maxHiddenWidth ≤ (n + 1) * (2 * n + 10) := by
    rw [NeuralNetwork.ANN.maxHiddenWidth_le_iff]
    intro j hj1 hj2
    have hlen := length_powerSeriesANN n M m
    have hjD : j ≤ D := by omega
    have hdim : (powerSeriesANN n M m).dimAt j =
        ∑ k : Fin (n + 1), (branches k).dimAt j := by
      unfold powerSeriesANN
      dsimp only
      have hcomp_dim := NeuralNetwork.ANN.dimAt_comp_of_le
        (NeuralNetwork.ANN.parallelize D branches)
        (NeuralNetwork.ANN.matrixANN
          (Matrix.of fun (_ : Fin (NeuralNetwork.ANN.parallelize D branches).inDim)
            (_ : Fin 1) ↦ (1 : ℝ)))
        (by rw [NeuralNetwork.ANN.outDim_matrixANN]) (k := j)
        (by rw [NeuralNetwork.ANN.length_matrixANN]; exact hj1)
      rw [NeuralNetwork.ANN.length_matrixANN] at hcomp_dim
      have hsub : j + 1 - 1 = j := by omega
      rw [hcomp_dim, hsub]
      exact NeuralNetwork.ANN.dimAt_parallelize (by omega) branches hjD
    rw [hdim]
    calc ∑ k : Fin (n + 1), (branches k).dimAt j
        ≤ ∑ _k : Fin (n + 1), (2 * n + 10) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hblen : (branches k).length = D := by
            apply NeuralNetwork.ANN.length_extendDepth
            have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
            exact (length_monomialANN_le k.val M m).trans
              (Nat.add_le_add_right (Nat.mul_le_mul_right (m + 2) hk) 1)
          have hj_lt : j < (branches k).length := by omega
          have h1 := (branches k).dimAt_le_maxHiddenWidth hj1 hj_lt
          dsimp only [branches] at h1 ⊢
          have h2 := NeuralNetwork.ANN.maxHiddenWidth_extendDepth_le (monomialANN k.val M m) D
          have h3 := maxHiddenWidth_monomialANN_le k.val M m
          have h4 : (monomialANN k.val M m).outDim = 1 := outDim_monomialANN k.val M m
          have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
          omega
      _ = (n + 1) * (2 * n + 10) := by simp
  have htot := totalNodes_le_of_maxHiddenWidth (powerSeriesANN n M m)
  rw [inDim_powerSeriesANN, outDim_powerSeriesANN, NeuralNetwork.ANN.hiddenLength_def,
    length_powerSeriesANN] at htot
  have hsub : n * (m + 2) + 1 - 1 = n * (m + 2) := by omega
  rw [hsub] at htot
  have hmul : n * (m + 2) * (powerSeriesANN n M m).maxHiddenWidth ≤
      n * (m + 2) * ((n + 1) * (2 * n + 10)) :=
    Nat.mul_le_mul_left _ hwidth
  omega

lemma abs_realize_powerSeriesANN_sub_le (n : ℕ) {M : ℝ} (hM : 0 < M) (m : ℕ)
    {x : ℝ} (hx : |x| ≤ M) (k : Fin (n + 1)) :
    |(powerSeriesANN n M m).realizeAt NeuralNetwork.relu
        (inDim_powerSeriesANN n M m) (outDim_powerSeriesANN n M m) ![x] k - x ^ k.val| ≤
      M ^ k.val * (k.val : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by
  let D := n * (m + 2) + 1
  let branches : Fin (n + 1) → NeuralNetwork.ANN := fun j ↦
    (monomialANN j.val M m).extendDepth D
  have hlen : ∀ j : Fin (n + 1), (branches j).length = D := fun j ↦ by
    apply NeuralNetwork.ANN.length_extendDepth
    have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    exact (length_monomialANN_le j.val M m).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (m + 2) hj) 1)
  have hreal :
      (powerSeriesANN n M m).realizeAt NeuralNetwork.relu
          (inDim_powerSeriesANN n M m) (outDim_powerSeriesANN n M m) ![x] k =
        (monomialANN k.val M m).realizeAt NeuralNetwork.relu
          (inDim_monomialANN k.val M m) (outDim_monomialANN k.val M m) ![x] 0 := by
    let v : (j : Fin (n + 1)) → Fin (branches j).inDim → ℝ := fun _ ↦ ![x]
    have hpar_in : (NeuralNetwork.ANN.matrixANN
          (Matrix.of fun (_ : Fin (NeuralNetwork.ANN.parallelize D branches).inDim)
            (_ : Fin 1) ↦ (1 : ℝ))).realize NeuralNetwork.relu ![x] =
        NeuralNetwork.sigmaConcatVec v := by
      funext idx
      let idx' : Fin (∑ i, (branches i).inDim) := idx
      set p := finSigmaFinEquiv.symm idx'
      have hidx : idx' = finSigmaFinEquiv p := (finSigmaFinEquiv.apply_symm_apply idx').symm
      have hp2 : p.2 = ⟨0, by dsimp [branches, monomialANN]; omega⟩ := Fin.ext (by
        change p.2.val = 0
        have hlt : p.2.val < 1 := p.2.isLt
        omega)
      change (NeuralNetwork.ANN.matrixANN
        (Matrix.of fun (_ : Fin (NeuralNetwork.ANN.parallelize D branches).inDim)
          (_ : Fin 1) ↦ (1 : ℝ))).realize NeuralNetwork.relu ![x] idx =
        NeuralNetwork.sigmaConcatVec v idx'
      rw [hidx, NeuralNetwork.sigmaConcatVec_apply]
      dsimp only [v]
      rw [hp2, NeuralNetwork.ANN.realize_matrixANN]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      change (1 : ℝ) * x = x
      exact one_mul x
    have hpar_out := NeuralNetwork.ANN.realize_parallelize hlen NeuralNetwork.relu v
    let par := NeuralNetwork.ANN.parallelize D branches
    let bcast := NeuralNetwork.ANN.matrixANN
      (Matrix.of fun (_ : Fin par.inDim) (_ : Fin 1) ↦ (1 : ℝ))
    have hpar_inDim : par.inDim = ∑ j, (branches j).inDim := rfl
    have hbcast_outDim : bcast.outDim = ∑ j, (branches j).inDim := hpar_inDim
    have hpar_outDim : par.outDim = n + 1 := by
      rw [NeuralNetwork.ANN.outDim_parallelize hlen]; simp [branches, outDim_monomialANN]
    have hcomp := congrFun (NeuralNetwork.ANN.realizeAt_comp par bcast
      (by rw [NeuralNetwork.ANN.outDim_matrixANN]) NeuralNetwork.relu
      (NeuralNetwork.ANN.inDim_matrixANN _) hbcast_outDim
      hpar_inDim hpar_outDim ![x]) k
    have hcomp' : (powerSeriesANN n M m).realizeAt NeuralNetwork.relu
        (inDim_powerSeriesANN n M m) (outDim_powerSeriesANN n M m) ![x] k =
        par.realizeAt NeuralNetwork.relu hpar_inDim hpar_outDim
          (bcast.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN _)
            hbcast_outDim ![x]) k := hcomp
    rw [hcomp']
    have hbcast : bcast.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN _)
        hbcast_outDim ![x] = NeuralNetwork.sigmaConcatVec v := hpar_in
    rw [hbcast]
    simp only [NeuralNetwork.ANN.realizeAt, NeuralNetwork.castVec_apply]
    change par.realize NeuralNetwork.relu (NeuralNetwork.sigmaConcatVec v)
        (k.cast hpar_outDim.symm) =
      (monomialANN k.val M m).realize NeuralNetwork.relu
        (NeuralNetwork.castVec (inDim_monomialANN k.val M m) ![x])
        ((0 : Fin 1).cast (outDim_monomialANN k.val M m).symm)
    rw [hpar_out, NeuralNetwork.castVec_apply]
    have hk_eq : (k.cast hpar_outDim.symm).cast
          (NeuralNetwork.ANN.outDim_parallelize hlen) =
        finSigmaFinEquiv ⟨k, ⟨0, by dsimp [branches, monomialANN]; omega⟩⟩ := by
      apply Fin.ext
      let idx_sig : Σ j : Fin (n + 1), Fin (branches j).outDim :=
        ⟨k, ⟨0, by dsimp [branches, monomialANN]; omega⟩⟩
      have hval : (finSigmaFinEquiv idx_sig).val = k.val := by
        rw [NeuralNetwork.finSigmaFinEquiv_val_of_const (m := 1)
          (fun j ↦ by simp [branches, outDim_monomialANN])]
        simp [finProdFinEquiv]
      simpa [idx_sig] using hval.symm
    rw [hk_eq, NeuralNetwork.sigmaConcatVec_apply]
    dsimp only [branches, v]
    have hext := congrFun (NeuralNetwork.ANN.realize_extendDepth (monomialANN k.val M m) D ![x])
      (⟨0, by simp [outDim_monomialANN]⟩ : Fin (monomialANN k.val M m).outDim)
    exact hext
  rw [hreal]
  exact abs_realize_monomialANN_sub_le k.val hM m hx

/-- **Theorem 3.1 (`powerseries`)**: For any degree `n`, domain radius `M ≥ 1`, and accuracy
`ε > 0`, there exists a ReLU neural network `Φ : ℝ → ℝ^{n+1}` uniformly approximating
`x ↦ (x^0, x^1, ..., x^n)` to within `ε` on `[-M, M]` in every coordinate, with total node count
`poly(n, ln(max M 2), ln(max (1/ε) 2))`. -/
theorem powerseries (n : ℕ) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 1 ∧ Φ.outDim = n + 1 ∧
      (totalNodes Φ : ℝ) ≤
        64 * ((n : ℝ) + 1) ^ 4 *
          (Real.log (max M 2) + Real.log (max (1 / ε) 2) + 4) ∧
      ∀ (hin : Φ.inDim = 1) (hout : Φ.outDim = n + 1) (x : ℝ),
        |x| ≤ M → ∀ k : Fin (n + 1),
          |Φ.realizeAt NeuralNetwork.relu hin hout ![x] k - x ^ k.val| ≤ ε := by
  have hM_pos : 0 < M := by linarith
  set B : ℝ := 2 * ((n : ℝ) + 1) * M ^ n / ε
  have hB_pos : 0 < B := by positivity
  set m : ℕ := Nat.ceil (Real.log (max B 1) / Real.log 4)
  refine ⟨powerSeriesANN n M m, inDim_powerSeriesANN n M m, outDim_powerSeriesANN n M m, ?_, ?_⟩
  · -- Polynomial node bound
    have htot := totalNodes_powerSeriesANN_le n M m
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h2 : (2 : ℝ) < 4 := by norm_num
      have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have h1 : Real.log (Real.exp 1) < Real.log 4 :=
        Real.log_lt_log (Real.exp_pos 1) hexp
      rw [Real.log_exp] at h1
      linarith
    have hm_le : (m : ℝ) ≤ Real.log (max B 1) + 1 := by
      have h1 : (m : ℝ) < Real.log (max B 1) / Real.log 4 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_right _ _)) (by linarith))
      have h2 : Real.log (max B 1) / Real.log 4 ≤ Real.log (max B 1) :=
        div_le_self (Real.log_nonneg (le_max_right _ _)) hlog4
      linarith
    have hlogB : Real.log (max B 1) ≤
        ((n : ℝ) + 1) * (Real.log (max M 2) + Real.log (max (1 / ε) 2) + 2) := by
      have hM2 : 2 ≤ max M 2 := le_max_right _ _
      have hM_le : M ≤ max M 2 := le_max_left _ _
      have hε2 : 2 ≤ max (1 / ε) 2 := le_max_right _ _
      have hε_le : 1 / ε ≤ max (1 / ε) 2 := le_max_left _ _
      have hlogM_nn : 0 ≤ Real.log (max M 2) := Real.log_nonneg (by linarith)
      have hlogε_nn : 0 ≤ Real.log (max (1 / ε) 2) := Real.log_nonneg (by linarith)
      by_cases hB1 : B ≤ 1
      · rw [max_eq_right hB1, Real.log_one]; positivity
      · rw [max_eq_left (le_of_not_ge hB1)]
        have hB_le : B ≤ 2 * ((n : ℝ) + 1) * (max M 2) ^ n * max (1 / ε) 2 := by
          dsimp only [B]
          rw [div_eq_mul_inv, ← one_div]
          have hpow : M ^ n ≤ (max M 2) ^ n := pow_le_pow_left₀ hM_pos.le hM_le n
          have h1 : 2 * ((n : ℝ) + 1) * M ^ n * (1 / ε) ≤
              2 * ((n : ℝ) + 1) * (max M 2) ^ n * max (1 / ε) 2 := by
            gcongr
          exact h1
        have hlog_le : Real.log B ≤ Real.log (2 * ((n : ℝ) + 1) * (max M 2) ^ n * max (1 / ε) 2) :=
          Real.log_le_log hB_pos hB_le
        have hlog_split : Real.log (2 * ((n : ℝ) + 1) * (max M 2) ^ n * max (1 / ε) 2) =
            Real.log 2 + Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log (max M 2) +
              Real.log (max (1 / ε) 2) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos this
            _ = 1 := Real.log_exp 1
        have hlogn : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          linarith
        nlinarith
    have htot_r : (totalNodes (powerSeriesANN n M m) : ℝ) ≤
        ((n : ℝ) + 2) + (n : ℝ) * ((m : ℝ) + 2) * (((n : ℝ) + 1) * (2 * (n : ℝ) + 10)) := by
      exact_mod_cast htot
    set L := Real.log (max M 2) + Real.log (max (1 / ε) 2)
    have hL_nn : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith [le_max_right M 2]))
      (Real.log_nonneg (by linarith [le_max_right (1 / ε) 2]))
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hm2 : (m : ℝ) + 2 ≤ ((n : ℝ) + 1) * (2 * (L + 4)) := by
      have : (m : ℝ) + 2 ≤ ((n : ℝ) + 1) * (L + 2) + 3 := by linarith
      nlinarith
    have h2n10 : 2 * (n : ℝ) + 10 ≤ 10 * ((n : ℝ) + 1) := by linarith
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) ^ 4 := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have hprod_le : (n : ℝ) * ((m : ℝ) + 2) * (((n : ℝ) + 1) * (2 * (n : ℝ) + 10)) ≤
        20 * ((n : ℝ) + 1) ^ 4 * (L + 4) := by
      have h1 : (n : ℝ) * ((m : ℝ) + 2) ≤ ((n : ℝ) + 1) ^ 2 * (2 * (L + 4)) := by nlinarith
      have h2 : ((n : ℝ) + 1) * (2 * (n : ℝ) + 10) ≤ 10 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      have h3 : (n : ℝ) * ((m : ℝ) + 2) * (((n : ℝ) + 1) * (2 * (n : ℝ) + 10)) ≤
          (((n : ℝ) + 1) ^ 2 * (2 * (L + 4))) * (10 * ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  · -- Uniform error bound
    intro hin hout x hx k
    have herr := abs_realize_powerSeriesANN_sub_le n hM_pos m hx k
    have h4m : B ≤ (4 : ℝ) ^ m := by
      have h1 : Real.log (max B 1) / Real.log 4 ≤ (m : ℝ) := Nat.le_ceil _
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have h2 : Real.log (max B 1) ≤ (m : ℝ) * Real.log 4 := (div_le_iff₀ hlog4_pos).mp h1
      have h3 : max B 1 ≤ Real.exp ((m : ℝ) * Real.log 4) := by
        rw [← Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
        exact h2
      have hexp4 : Real.exp ((m : ℝ) * Real.log 4) = (4 : ℝ) ^ m := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
      exact (le_max_left B 1).trans (hexp4 ▸ h3)
    have hpow_le : M ^ k.val ≤ M ^ n := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp k.isLt)
    have hk_le : (k.val : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast k.isLt.le
    have h4inv : 2 * (4⁻¹ : ℝ) ^ (m + 1) ≤ 1 / ((2 : ℝ) * (4 : ℝ) ^ m) := by
      rw [inv_pow, pow_succ]
      field_simp
      norm_num
    have hfinal : M ^ k.val * (k.val : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) ≤ ε := by
      calc M ^ k.val * (k.val : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1))
          ≤ M ^ n * ((n : ℝ) + 1) * (1 / (2 * (4 : ℝ) ^ m)) := by
            gcongr
        _ ≤ M ^ n * ((n : ℝ) + 1) * (1 / (2 * B)) := by
            gcongr
        _ = ε / 4 := by
            dsimp only [B]; field_simp; ring
        _ ≤ ε := by linarith
    exact herr.trans hfinal

/-! ### 3. Maclaurin Truncation and Tail Bounds for the Standard Normal CDF `Φ` -/

/-- Exact Taylor remainder bound for `exp (-u)` on `u ≥ 0`:
`|exp (-u) - ∑_{k=0}^N (-u)^k / k!| ≤ u^(N+1) / (N+1)!`. -/
theorem abs_exp_neg_sub_taylor_le :
    ∀ (N : ℕ) {u : ℝ}, 0 ≤ u →
      |Real.exp (-u) - ∑ k ∈ Finset.range (N + 1), (-u) ^ k / (k.factorial : ℝ)| ≤
        u ^ (N + 1) / ((N + 1).factorial : ℝ)
  | 0, u, hu => by
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, zero_add, pow_one, Nat.factorial_one]
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [abs_le]; constructor <;> linarith
  | N + 1, u, hu => by
    let R : ℕ → ℝ → ℝ := fun n t ↦
      Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (k.factorial : ℝ)
    have hderiv : ∀ t : ℝ, HasDerivAt (R (N + 1)) (-(R N t)) t := fun t ↦ by
      have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hsum : HasDerivAt
          (fun x ↦ ∑ k ∈ Finset.range (N + 2), (-x) ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range (N + 1), (-t) ^ k / (k.factorial : ℝ))) t := by
        have hterm : ∀ k ∈ Finset.range (N + 2),
            HasDerivAt (fun x : ℝ ↦ (-x) ^ k / (k.factorial : ℝ))
              (if k = 0 then 0 else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := by
          intro k _
          cases k with
          | zero => simp [hasDerivAt_const]
          | succ k' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (k' + 1))
                (-((k' + 1 : ℕ) * (-t) ^ k')) t := by
              have h1 := HasDerivAt.fun_pow (hasDerivAt_neg t) (k' + 1)
              simpa [mul_comm, mul_neg] using h1
            have hdiv := hpow.div_const (((k' + 1).factorial : ℝ))
            convert hdiv using 1
            rw [Nat.factorial_succ]
            push_cast
            have hfac_ne : (k'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hk1_ne : (k' : ℝ) + 1 ≠ 0 := by positivity
            field_simp
        have htot := HasDerivAt.fun_sum hterm
        convert htot using 1
        rw [Finset.sum_range_succ' (fun k ↦ if k = 0 then (0 : ℝ)
          else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) (N + 1)]
        simp [Finset.sum_neg_distrib]
      have hsub := hexp.sub hsum
      convert hsub using 1
      dsimp only [R]; ring
    have hR0 : R (N + 1) 0 = 0 := by
      dsimp only [R]
      rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp
    have hcont_RN : Continuous (fun t ↦ -(R N t)) := by
      dsimp only [R]
      fun_prop
    have hftc : ∫ t in (0 : ℝ)..u, -(R N t) = R (N + 1) u - R (N + 1) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont_RN.intervalIntegrable 0 u)
    rw [hR0, sub_zero] at hftc
    change |R (N + 1) u| ≤ u ^ (N + 2) / ((N + 2).factorial : ℝ)
    rw [← hftc]
    calc |∫ t in (0 : ℝ)..u, -(R N t)|
        ≤ ∫ t in (0 : ℝ)..u, |-(R N t)| :=
          intervalIntegral.abs_integral_le_integral_abs hu
      _ = ∫ t in (0 : ℝ)..u, |R N t| := by
          refine intervalIntegral.integral_congr fun t _ ↦ abs_neg _
      _ ≤ ∫ t in (0 : ℝ)..u, t ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          refine intervalIntegral.integral_mono_on hu
            (hcont_RN.abs.intervalIntegrable 0 u |>.congr fun t ↦ by simp)
            (((continuous_pow (N + 1)).div_const _).intervalIntegrable 0 u)
            fun t ht ↦ abs_exp_neg_sub_taylor_le N ht.1
      _ = u ^ (N + 2) / ((N + 2).factorial : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero,
            Nat.factorial_succ (N + 1)]
          push_cast
          field_simp

/-- Integral representation of the standard normal CDF `Φ(z)`:
`Φ(z) = 1 / 2 + (√(2π))⁻¹ * ∫ t in 0..z, exp (-t^2 / 2)`. -/
theorem stdNormalCDF_eq_half_add_integral (z : ℝ) :
    stdNormalCDF z =
      1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
  rw [stdNormalCDF_eq]
  have hderiv : ∀ t : ℝ, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
    fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    continuity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable 0 z)
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  rw [h0] at hftc
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := fun t ↦ by
    simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
  have hint : ∫ t in (0 : ℝ)..z, gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ hpdf t
  linarith

/-- Truncated Maclaurin polynomial of `Φ` of degree `2 * N + 1`. -/
def stdNormalCDFTaylor (N : ℕ) (z : ℝ) : ℝ :=
  1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ *
    ∑ k ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k)

/-- Truncation error of `stdNormalCDFTaylor N` on `[-R, R]` (`R ≥ 1`):
`|Φ(z) - Φ_N(z)| ≤ R * (R^2 / 2)^(N + 1) / (N + 1)!`. -/
theorem abs_stdNormalCDF_sub_taylor_le (N : ℕ) {z R : ℝ} (hR : 0 ≤ R) (hz : |z| ≤ R) :
    |stdNormalCDF z - stdNormalCDFTaylor N z| ≤
      R * (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  rw [stdNormalCDF_eq_half_add_integral]
  unfold stdNormalCDFTaylor
  have hpoly_int :
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k) =
      ∫ t in (0 : ℝ)..z, ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ) := by
    have hsum_int : ∀ s : Finset ℕ,
        ∫ t in (0 : ℝ)..z, ∑ k ∈ s, (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
          ∑ k ∈ s, ∫ t in (0 : ℝ)..z, (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun t : ℝ ↦
            (-(t ^ 2 / 2)) ^ a / (a.factorial : ℝ)).intervalIntegrable 0 z)
          ((by fun_prop : Continuous fun t : ℝ ↦
            ∑ k ∈ s, (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)).intervalIntegrable 0 z), ih]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ t : ℝ, (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
        ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * 2 ^ k)) * t ^ (2 * k) := fun t ↦ by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul]
      ring
    simp_rw [hterm]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    push_cast
    field_simp
  rw [hpoly_int]
  have hdiff : (1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2))) -
      (1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in (0 : ℝ)..z, ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in (0 : ℝ)..z,
          (Real.exp (-(t ^ 2 / 2)) -
            ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub]
    · exact (Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2 |>.neg)).intervalIntegrable 0 z
    · exact (by fun_prop : Continuous fun t : ℝ ↦
        ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)).intervalIntegrable 0 z
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
  have hint_le :
      |∫ t in (0 : ℝ)..z,
        (Real.exp (-(t ^ 2 / 2)) -
          ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ))| ≤
      R * (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) z,
        |Real.exp (-(t ^ 2 / 2)) -
          ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)| ≤
        (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := fun t ht ↦ by
      have ht_le : |t| ≤ R := by
        rw [Set.mem_uIoc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1.le]; exact h2.trans (le_trans (le_abs_self z) hz)
        · rw [abs_of_nonpos h2]; linarith [neg_abs_le z]
      have ht2 : t ^ 2 / 2 ≤ R ^ 2 / 2 := by
        have : t ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs t]; nlinarith [abs_nonneg t]
        linarith
      calc |Real.exp (-(t ^ 2 / 2)) -
              ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)|
          ≤ (t ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) :=
            abs_exp_neg_sub_taylor_le N (by positivity)
        _ ≤ (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
            gcongr
    have hbd' : ∀ t ∈ Set.uIoc (0 : ℝ) z,
        ‖Real.exp (-(t ^ 2 / 2)) -
          ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)‖ ≤
        (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hbd t ht
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd'
    have hstep : |∫ t in (0 : ℝ)..z,
          (Real.exp (-(t ^ 2 / 2)) -
            ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ))| ≤
        (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) * R := by
      have h1 := hnorm.trans
        (mul_le_mul_of_nonneg_left (by simpa [sub_zero] using hz) (by positivity))
      simpa only [Real.norm_eq_abs, sub_zero] using h1
    linarith [show (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) * R =
      R * (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) by ring]
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
        |∫ t in (0 : ℝ)..z,
          (Real.exp (-(t ^ 2 / 2)) -
            ∑ k ∈ Finset.range (N + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ))|
      ≤ 1 * (R * (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) :=
        mul_le_mul hinv_le hint_le (abs_nonneg _) zero_le_one
    _ = R * (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := one_mul _

/-- Gaussian tail bound: for `R ≥ 1`, `1 - Φ(R) ≤ exp (-R^2 / 2)`. -/
theorem one_sub_stdNormalCDF_le_exp {R : ℝ} (hR : 1 ≤ R) :
    1 - stdNormalCDF R ≤ Real.exp (-(R ^ 2 / 2)) := by
  have hcdf_eq : 1 - stdNormalCDF R = ∫ t in Set.Ioi R, gaussianPDFReal 0 1 t := by
    rw [stdNormalCDF_eq]
    have htot : ∫ t : ℝ, gaussianPDFReal 0 1 t = 1 :=
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    have hint : Integrable (gaussianPDFReal 0 1) volume :=
      ProbabilityTheory.integrable_gaussianPDFReal 0 1
    have hIic : cdf (gaussianReal 0 1) R = ∫ t in Set.Iic R, gaussianPDFReal 0 1 t := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero,
        TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero]
    have hsplit : (∫ t in Set.Iic R, gaussianPDFReal 0 1 t) +
        (∫ t in Set.Ioi R, gaussianPDFReal 0 1 t) = ∫ t : ℝ, gaussianPDFReal 0 1 t := by
      have hunion : Set.Iic R ∪ Set.Ioi R = Set.univ := Set.Iic_union_Ioi
      have hdisj : Disjoint (Set.Iic R) (Set.Ioi R) := Set.Iic_disjoint_Ioi le_rfl
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint.integrableOn hint.integrableOn, hunion, MeasureTheory.setIntegral_univ]
    linarith
  rw [hcdf_eq]
  have hint_g : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi R) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
  -- Bound `gaussianPDFReal 0 1 t ≤ t * exp (-t^2 / 2)` on `(R, ∞)` since `1 ≤ R < t`
  have hderiv_tail : ∀ t : ℝ, HasDerivAt (fun x ↦ -Real.exp (-(x ^ 2 / 2)))
      (t * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert this using 1; ring
    have h2 := h1.exp.neg
    convert h2 using 1; ring
  have htend : Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos
      exact Filter.tendsto_neg_atTop_atBot.comp h1
    simpa using (Real.tendsto_exp_atBot.comp hsq).neg
  have hint_dom : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2))) (Set.Ioi R) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      (fun t _ ↦ hderiv_tail t)
      (fun t ht ↦ mul_nonneg (le_trans (by linarith) ht.le) (Real.exp_pos _).le) htend
  have hint_val : ∫ t in Set.Ioi R, t * Real.exp (-(t ^ 2 / 2)) =
      Real.exp (-(R ^ 2 / 2)) := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := R)
      (fun t _ ↦ hderiv_tail t)
      (fun t ht ↦ mul_nonneg (le_trans (by linarith) ht.le) (Real.exp_pos _).le) htend
    simpa using h
  rw [← hint_val]
  refine MeasureTheory.setIntegral_mono_on hint_g hint_dom measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : 1 ≤ t := hR.trans ht.le
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hpdf : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
  rw [hpdf]
  have hle : (Real.sqrt (2 * Real.pi))⁻¹ ≤ t := (inv_le_one_of_one_le₀ hsqrt).trans ht1
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-! ### 4. Theorem 3.2 (`normalcdfapprox`): Uniform `polylog(1/ε)` Approximation of `Φ` -/

/-- ReLU clamping network `x ↦ max 0 (min 1 x)` of depth 2 and hidden width 2. -/
def clampUnitANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 1 1
    (NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ), ![0, -1]⟩
      (NeuralNetwork.ANNChain.single
        ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else -1, 0⟩))

lemma inDim_clampUnitANN : clampUnitANN.inDim = 1 := by rfl
lemma outDim_clampUnitANN : clampUnitANN.outDim = 1 := by rfl
lemma length_clampUnitANN : clampUnitANN.length = 2 := by rfl
lemma maxHiddenWidth_clampUnitANN_le : clampUnitANN.maxHiddenWidth ≤ 2 := by
  rw [NeuralNetwork.ANN.maxHiddenWidth_le_iff]
  intro k hk1 hk2
  have hk : k = 1 := by simp [length_clampUnitANN] at hk2; omega
  subst hk; simp [clampUnitANN]

lemma realize_clampUnitANN (x : ℝ) :
    realizeScalar clampUnitANN inDim_clampUnitANN outDim_clampUnitANN x =
      max 0 (min 1 x) := by
  rw [realizeScalar_def]
  simp only [clampUnitANN, NeuralNetwork.ANN.realizeAt, NeuralNetwork.ANN.realize,
    NeuralNetwork.ANNChain.realize, NeuralNetwork.AffineLayer.eval,
    NeuralNetwork.multidimAct, NeuralNetwork.castVec_rfl, NeuralNetwork.relu,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
    Pi.add_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.one_eq_zero_iff, one_mul]
  have h21 : ¬ (2 : ℕ) = 1 := by omega
  simp only [h21, ↓reduceIte]
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_right hx0, max_eq_right (by linarith : x + -1 ≤ 0), min_eq_right (by linarith),
      max_eq_left hx0]
    ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [max_eq_left hx0, max_eq_right (by linarith : x + -1 ≤ 0), min_eq_right hx1,
        max_eq_right hx0]
      ring
    · rw [max_eq_left hx0, max_eq_left (by linarith : 0 ≤ x + -1), min_eq_left hx1,
        max_eq_right zero_le_one]
      ring

/-- Maclaurin coefficient of `z^j` in the standard normal CDF series. -/
private def stdNormalMacCoeff (j : ℕ) : ℝ :=
  if j % 2 = 1 then
    let k := j / 2
    (Real.sqrt (2 * Real.pi))⁻¹ * (-1 : ℝ) ^ k /
      ((k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k)
  else 0

private lemma abs_stdNormalMacCoeff_le (j : ℕ) :
    |stdNormalMacCoeff j| ≤ if j % 2 = 1 then 1 else 0 := by
  unfold stdNormalMacCoeff
  split_ifs with hodd
  · set k := j / 2
    rw [abs_div, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k)]
    have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hden_ge : 1 ≤ (k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k := by
      have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k := by gcongr
    exact (div_le_one (by positivity)).mpr ((inv_le_one_of_one_le₀ hsqrt_ge).trans hden_ge)
  · simp

private lemma stdNormalCDFTaylor_eq_sum_macCoeff (N : ℕ) (u : ℝ) :
    stdNormalCDFTaylor N u =
      1 / 2 + ∑ j : Fin (2 * N + 2), stdNormalMacCoeff j.val * u ^ j.val := by
  unfold stdNormalCDFTaylor
  congr 1
  rw [Finset.mul_sum]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ stdNormalMacCoeff j * u ^ j) (2 * N + 2),
    show 2 * N + 2 = 2 * (N + 1) by omega]
  have hsum_odd : ∀ M : ℕ,
      ∑ j ∈ Finset.range (2 * M), stdNormalMacCoeff j * u ^ j =
      ∑ k ∈ Finset.range M,
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ((-1 : ℝ) ^ k * u ^ (2 * k + 1) /
            ((k.factorial : ℝ) * (2 * (k : ℝ) + 1) * 2 ^ k)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h0 : (2 * M) % 2 = 0 := by omega
      have h1 : (2 * M + 1) % 2 = 1 := by omega
      have hdiv : (2 * M + 1) / 2 = M := by omega
      simp only [stdNormalMacCoeff, h0, h1, hdiv, zero_ne_one, ↓reduceIte, zero_mul, add_zero]
      ring
  exact hsum_odd (N + 1)

private lemma sum_odd_indicator (N : ℕ) :
    ∑ j : Fin (2 * N + 2), (if j.val % 2 = 1 then (1 : ℝ) else 0) = (N : ℝ) + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j % 2 = 1 then (1 : ℝ) else 0) (2 * N + 2),
    show 2 * N + 2 = 2 * (N + 1) by omega]
  have hcnt : ∀ M : ℕ, ∑ j ∈ Finset.range (2 * M),
      (if j % 2 = 1 then (1 : ℝ) else 0) = (M : ℝ) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : (2 * M) % 2 = 0 := by omega
      have h1 : (2 * M + 1) % 2 = 1 := by omega
      simp [h0, h1]
  simpa [Nat.cast_add, Nat.cast_one] using hcnt (N + 1)

private lemma normalcdfapprox_trunc_bound {ε R : ℝ} (hε : 0 < ε) (hR : 1 ≤ R)
    {N : ℕ} (hN_ge : Real.exp 1 * R ^ 2 + 2 * Real.log (max (1 / ε) 2) + 2 * R + 6 ≤ (N : ℝ))
    {u : ℝ} (hu : |u| ≤ R) :
    |stdNormalCDF u - stdNormalCDFTaylor N u| ≤ ε / 4 := by
  set L : ℝ := Real.log (max (1 / ε) 2)
  have h1 := abs_stdNormalCDF_sub_taylor_le N (by linarith) hu
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfac : ((N : ℝ) + 1) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp ((N : ℝ) + 1) := by
    have := Real.pow_div_factorial_le_exp ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (N + 1)
    simpa using this
  have hexp_pow : Real.exp ((N : ℝ) + 1) = (Real.exp 1) ^ (N + 1) := by
    rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
  have hinv_fac : 1 / ((N + 1).factorial : ℝ) ≤ (Real.exp 1 / ((N : ℝ) + 1)) ^ (N + 1) := by
    rw [div_pow, le_div_iff₀ (pow_pos hN1_pos (N + 1))]
    calc 1 / ((N + 1).factorial : ℝ) * ((N : ℝ) + 1) ^ (N + 1)
        = ((N : ℝ) + 1) ^ (N + 1) / ((N + 1).factorial : ℝ) := by ring
      _ ≤ (Real.exp 1) ^ (N + 1) := hexp_pow ▸ hfac
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
  have hratio : Real.exp 1 * (R ^ 2 / 2) / ((N : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hN1_pos]
    linarith [Real.exp_pos 1, hL_nn]
  have h2pow : R * (1 / 2 : ℝ) ^ (N + 1) ≤ ε / 4 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h
    have h2ge : Real.exp (L + R + 3) ≤ (2 : ℝ) ^ (N + 1) := by
      have hexp_le : L + R + 3 ≤ ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast
        have h1' : (N : ℝ) + 1 ≥ 2 * L + 2 * R + 6 := by nlinarith [Real.exp_pos 1]
        nlinarith
      calc Real.exp (L + R + 3) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr hexp_le
        _ = (2 : ℝ) ^ (N + 1) := by
            rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    have hR_exp : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    have h4_exp : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hε_exp : 1 / ε ≤ Real.exp L := by
      rw [show Real.exp L = max (1 / ε) 2 from
        Real.exp_log (lt_of_lt_of_le two_pos (le_max_right _ _))]
      exact le_max_left _ _
    have hprod : 4 * R / ε ≤ (2 : ℝ) ^ (N + 1) := by
      calc 4 * R / ε = 4 * R * (1 / ε) := by ring
        _ ≤ Real.exp 3 * Real.exp R * Real.exp L := by gcongr
        _ = Real.exp (L + R + 3) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ (2 : ℝ) ^ (N + 1) := h2ge
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos two_pos _)]
    have : 4 * R ≤ (2 : ℝ) ^ (N + 1) * ε := (div_le_iff₀ hε).mp hprod
    linarith
  calc |stdNormalCDF u - stdNormalCDFTaylor N u|
      ≤ R * (R ^ 2 / 2) ^ (N + 1) * (1 / ((N + 1).factorial : ℝ)) := by
        simpa [mul_div_assoc, div_eq_mul_inv] using h1
    _ ≤ R * (R ^ 2 / 2) ^ (N + 1) * (Real.exp 1 / ((N : ℝ) + 1)) ^ (N + 1) := by gcongr
    _ = R * (Real.exp 1 * (R ^ 2 / 2) / ((N : ℝ) + 1)) ^ (N + 1) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ R * (1 / 2 : ℝ) ^ (N + 1) := by gcongr
    _ ≤ ε / 4 := h2pow

/-- **Theorem 3.2 (`normalcdfapprox`)**: For any accuracy `ε > 0`, there exists a ReLU neural
network `Φ_net : ℝ → ℝ` with `poly(ln(max (1/ε) 2))` total nodes whose realization takes values
in `[0, 1]` and approximates `Φ` uniformly on all of `ℝ` to within `ε`. -/
theorem normalcdfapprox {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ_net : NeuralNetwork.ANN,
      Φ_net.inDim = 1 ∧ Φ_net.outDim = 1 ∧
      (totalNodes Φ_net : ℝ) ≤ 10 ^ 8 * (Real.log (max (1 / ε) 2) + 4) ^ 6 ∧
      ∀ (hin : Φ_net.inDim = 1) (hout : Φ_net.outDim = 1) (z : ℝ),
        realizeScalar Φ_net hin hout z ∈ Set.Icc (0 : ℝ) 1 ∧
        |realizeScalar Φ_net hin hout z - stdNormalCDF z| ≤ ε := by
  set L : ℝ := Real.log (max (1 / ε) 2)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right (1 / ε) 2)
  -- Choose input-clip radius `R` so `1 - Φ(R) ≤ ε / 2`
  set R : ℝ := Real.sqrt (2 * L + 4)
  have hR_ge2 : 2 ≤ R := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_sq : R ^ 2 = 2 * L + 4 := Real.sq_sqrt (by linarith)
  have htail : 1 - stdNormalCDF R ≤ ε / 2 := by
    calc 1 - stdNormalCDF R ≤ Real.exp (-(R ^ 2 / 2)) := one_sub_stdNormalCDF_le_exp hR_ge1
      _ = Real.exp (-(L + 2)) := by rw [hR_sq]; ring_nf
      _ = (Real.exp L)⁻¹ * (Real.exp 2)⁻¹ := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      _ ≤ (1 / ε)⁻¹ * (1 / 2) := by
          have hexpL : 1 / ε ≤ Real.exp L := by
            rw [show Real.exp L = max (1 / ε) 2 from
              Real.exp_log (lt_of_lt_of_le two_pos (le_max_right _ _))]
            exact le_max_left _ _
          have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
            linarith [Real.add_one_le_exp (2 : ℝ)]
          exact mul_le_mul (inv_anti₀ (by positivity) hexpL)
            (by rw [one_div]; exact inv_anti₀ two_pos hexp2)
            (inv_nonneg.mpr (Real.exp_pos 2).le) (inv_nonneg.mpr (by positivity))
      _ = ε / 2 := by field_simp
  -- Choose Maclaurin order `N` so `R * (R^2 / 2)^(N + 1) / (N + 1)! ≤ ε / 4`
  set N : ℕ := Nat.ceil (Real.exp 1 * R ^ 2 + 2 * L + 2 * R + 6)
  have hN_ge : Real.exp 1 * R ^ 2 + 2 * L + 2 * R + 6 ≤ (N : ℝ) := Nat.le_ceil _
  have htrunc : ∀ u : ℝ, |u| ≤ R → |stdNormalCDF u - stdNormalCDFTaylor N u| ≤ ε / 4 :=
    fun _ hu ↦ normalcdfapprox_trunc_bound hε hR_ge1 hN_ge hu
  -- Approximate `(x^0, ..., x^(2N+1))` on `[-R, R]` to within `ε' := ε / (4 * (N + 1))`
  set ε' : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨Φ_pow, hin_pow, hout_pow, hnodes_pow, herr_pow⟩ :=
    powerseries (2 * N + 1) hR_ge1 hε'_pos
  -- Build the Maclaurin linear readout layer from `Fin (2*N+2)` to `Fin 1`
  let macCoeff : Fin (2 * N + 2) → ℝ := fun j ↦ stdNormalMacCoeff j.val
  let readout : NeuralNetwork.ANN :=
    NeuralNetwork.ANN.affineANN (Matrix.of fun (_ : Fin 1) (j : Fin (2 * N + 2)) ↦ macCoeff j)
      ![1 / 2]
  -- Compose: `clampUnitANN ∘ readout ∘ Φ_pow ∘ clipRelu R`
  let clipIn := NeuralNetwork.ANN.clipRelu R
  let step1 := Φ_pow.comp clipIn (by rw [hin_pow, NeuralNetwork.ANN.outDim_clipRelu])
  let step2 := readout.comp step1
    (by rw [NeuralNetwork.ANN.inDim_affineANN, NeuralNetwork.ANN.outDim_comp, hout_pow])
  let Φ_net := clampUnitANN.comp step2
    (by rw [inDim_clampUnitANN, NeuralNetwork.ANN.outDim_comp, NeuralNetwork.ANN.outDim_affineANN])
  have hin_net : Φ_net.inDim = 1 := rfl
  have hout_net : Φ_net.outDim = 1 := rfl
  refine ⟨Φ_net, hin_net, hout_net, ?_, ?_⟩
  · -- Polylog total node bound
    have htot_net : totalNodes Φ_net ≤ totalNodes Φ_pow + 10 := by
      -- `clipIn` adds 1 hidden layer of width 2; `readout` merges with `Φ_pow`;
      -- `clampUnitANN` adds 1 hidden layer of width 2!
      have hlen_step1 : step1.length = Φ_pow.length + 1 := by
        simp [step1, clipIn, NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_clipRelu]
      have hlen_step2 : step2.length = Φ_pow.length + 1 := by
        simp [step2, readout, NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_affineANN,
          hlen_step1]
      have hlen_net : Φ_net.length = Φ_pow.length + 2 := by
        dsimp only [Φ_net]
        rw [NeuralNetwork.ANN.length_comp, length_clampUnitANN, hlen_step2]
        omega
      have hhid_step1 : hiddenNodes step1 = hiddenNodes Φ_pow + 2 := by
        rw [hiddenNodes_def, hiddenNodes_def, hlen_step1]
        have h1 := Φ_pow.one_le_length
        have hico : Finset.Ico 1 (Φ_pow.length + 1) =
            insert 1 ((Finset.Ico 1 Φ_pow.length).image (· + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨a, b⟩
            rcases a.eq_or_lt with rfl | hlt
            · left; rfl
            · right; exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨j, ⟨a, b⟩, rfl⟩) <;> omega
        rw [hico, Finset.sum_insert (by simp),
          Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
        have hdim1 : step1.dimAt 1 = 2 := by
          dsimp [step1]
          rw [NeuralNetwork.ANN.dimAt_comp_of_lt _ _ _
            (by simp [clipIn, NeuralNetwork.ANN.length_clipRelu])]
          simp [clipIn, NeuralNetwork.ANN.clipRelu, NeuralNetwork.ANN.clipReluChain]
        have hdim_gt : ∀ j ∈ Finset.Ico 1 Φ_pow.length, step1.dimAt (j + 1) = Φ_pow.dimAt j := by
          intro j hj
          have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          dsimp [step1]
          rw [NeuralNetwork.ANN.dimAt_comp_of_le _ _ _
            (by simp [clipIn, NeuralNetwork.ANN.length_clipRelu]; omega)]
          simp [clipIn, NeuralNetwork.ANN.length_clipRelu]
        rw [hdim1, Finset.sum_congr rfl hdim_gt, add_comm]
      have hhid_step2 : hiddenNodes step2 = hiddenNodes step1 := by
        rw [hiddenNodes_def, hiddenNodes_def, hlen_step2, ← hlen_step1]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have ⟨_, hj2⟩ := Finset.mem_Ico.mp hj
        dsimp [step2]
        exact NeuralNetwork.ANN.dimAt_comp_of_lt _ _ _ hj2
      have hhid_net : hiddenNodes Φ_net = hiddenNodes step2 + 2 := by
        rw [hiddenNodes_def, hiddenNodes_def, hlen_net,
          show Φ_pow.length + 2 = step2.length + 1 by omega]
        have h1 : 1 ≤ step2.length := step2.one_le_length
        rw [Finset.sum_Ico_succ_top h1]
        have hdim_lt : ∀ j ∈ Finset.Ico 1 step2.length, Φ_net.dimAt j = step2.dimAt j := by
          intro j hj
          exact NeuralNetwork.ANN.dimAt_comp_of_lt _ _ _ (Finset.mem_Ico.mp hj).2
        have hdim_top : Φ_net.dimAt step2.length = 2 := by
          dsimp [Φ_net]
          rw [NeuralNetwork.ANN.dimAt_comp_of_le _ _ _ le_rfl]
          simp [clampUnitANN]
        rw [Finset.sum_congr rfl hdim_lt, hdim_top]
      rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
          totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
          hin_net, hout_net, hin_pow, hout_pow, hhid_net, hhid_step2, hhid_step1]
      omega
    have hR_le : R ≤ L + 4 := by
      have : R ^ 2 ≤ (L + 4) ^ 2 := by rw [hR_sq]; nlinarith
      nlinarith
    have hN_le : (N : ℝ) ≤ 10 * (L + 4) := by
      have h1 : (N : ℝ) < Real.exp 1 * R ^ 2 + 2 * L + 2 * R + 6 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [hR_sq] at h1
      nlinarith
    have hlogR : Real.log (max R 2) ≤ L + 4 := by
      rw [max_eq_left hR_ge2]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < R)]
    have hlogε' : Real.log (max (1 / ε') 2) ≤ 2 * L + 12 := by
      have h1 : 1 / ε' = 4 * ((N : ℝ) + 1) * (1 / ε) := by dsimp [ε']; field_simp
      have hle : max (1 / ε') 2 ≤ 4 * ((N : ℝ) + 1) * max (1 / ε) 2 := by
        apply max_le
        · rw [h1]; gcongr; exact le_max_left _ _
        · have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
          have : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
          nlinarith
      calc Real.log (max (1 / ε') 2)
          ≤ Real.log (4 * ((N : ℝ) + 1) * max (1 / ε) 2) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log (4 * ((N : ℝ) + 1)) + L := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ 2 * L + 12 := by
            have h4N : 4 * ((N : ℝ) + 1) ≤ Real.exp (L + 12) := by
              have h44 : 4 * ((N : ℝ) + 1) ≤ 44 * (L + 4) := by linarith
              have hexp12 : 44 * (L + 4) ≤ Real.exp (L + 12) := by
                have h3 : (L + 12) ^ 3 / 6 ≤ Real.exp (L + 12) := by
                  have := Real.pow_div_factorial_le_exp (L + 12) (by linarith) 3
                  simpa [Nat.factorial] using this
                have hpoly : 44 * (L + 4) ≤ (L + 12) ^ 3 / 6 := by
                  have hid : (L + 12) ^ 3 / 6 - 44 * (L + 4) =
                      L ^ 3 / 6 + 6 * L ^ 2 + 28 * L + 112 := by ring
                  nlinarith [pow_nonneg hL_nn 3, sq_nonneg L]
                exact hpoly.trans h3
              exact h44.trans hexp12
            have := Real.log_le_log (by positivity) h4N
            rw [Real.log_exp] at this
            linarith
    have h2N2 : ((2 * N + 1 : ℕ) : ℝ) + 1 ≤ 22 * (L + 4) := by
      push_cast; linarith
    have htot_r : (totalNodes Φ_net : ℝ) ≤ (totalNodes Φ_pow : ℝ) + 10 := by
      exact_mod_cast htot_net
    have hlog_sum : Real.log (max R 2) + Real.log (max (1 / ε') 2) + 4 ≤ 5 * (L + 4) := by
      linarith
    have hlog_sum_nn : 0 ≤ Real.log (max R 2) + Real.log (max (1 / ε') 2) + 4 := by
      have h1 : 0 ≤ Real.log (max R 2) := Real.log_nonneg (by linarith [le_max_right R 2])
      have h2 : 0 ≤ Real.log (max (1 / ε') 2) :=
        Real.log_nonneg (by linarith [le_max_right (1 / ε') 2])
      linarith
    have hpow4 : (((2 * N + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ (22 * (L + 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2N2 4
    have hbound_pow : (totalNodes Φ_pow : ℝ) ≤ 64 * (22 * (L + 4)) ^ 4 * (5 * (L + 4)) := by
      calc (totalNodes Φ_pow : ℝ)
          ≤ 64 * (((2 * N + 1 : ℕ) : ℝ) + 1) ^ 4 *
              (Real.log (max R 2) + Real.log (max (1 / ε') 2) + 4) := hnodes_pow
        _ ≤ 64 * (22 * (L + 4)) ^ 4 * (5 * (L + 4)) := by gcongr
    have hL4 : (4 : ℝ) ≤ L + 4 := by linarith
    have hpow5_nn : (0 : ℝ) ≤ (L + 4) ^ 5 := pow_nonneg (by linarith) 5
    have hpow5_le : (L + 4) ^ 5 ≤ (L + 4) ^ 6 := by
      rw [pow_succ]; nlinarith
    have h10_le : (10 : ℝ) ≤ (L + 4) ^ 6 := by
      have h4_le : (4 : ℝ) ^ 6 ≤ (L + 4) ^ 6 := pow_le_pow_left₀ (by norm_num) hL4 6
      norm_num at h4_le; linarith
    have hcoeff : 64 * (22 * (L + 4)) ^ 4 * (5 * (L + 4)) = 74961920 * (L + 4) ^ 5 := by ring
    nlinarith
  · -- Uniform accuracy and `[0, 1]` range bound
    intro hin hout z
    -- Evaluate `realizeScalar Φ_net hin hout z = max 0 (min 1 (readout (Φ_pow (clip_R z))))`
    set u : ℝ := max (-R) (min R z)
    have hu_abs : |u| ≤ R := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclip_eq : clipIn.realizeAt NeuralNetwork.relu
        (NeuralNetwork.ANN.inDim_clipRelu R) (NeuralNetwork.ANN.outDim_clipRelu R) ![z] 0 = u := by
      simpa [clipIn, u] using
        NeuralNetwork.ANN.realizeAt_clipRelu (by linarith : (0 : ℝ) ≤ R) ![z]
    set y_raw : ℝ :=
      1 / 2 + ∑ j : Fin (2 * N + 2),
        macCoeff j * Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u] j
    have hnet_eq : realizeScalar Φ_net hin hout z = max 0 (min 1 y_raw) := by
      rw [realizeScalar_def]
      have hstep1_in : step1.inDim = 1 := NeuralNetwork.ANN.inDim_clipRelu R
      have hstep1_out : step1.outDim = 2 * N + 2 := hout_pow
      have hstep2_in : step2.inDim = 1 := hstep1_in
      have hstep2_out : step2.outDim = 1 := rfl
      have h1 : Φ_net.realizeAt NeuralNetwork.relu hin hout ![z] 0 =
          realizeScalar clampUnitANN inDim_clampUnitANN outDim_clampUnitANN
            (step2.realizeAt NeuralNetwork.relu hstep2_in hstep2_out ![z] 0) := by
        rw [realizeScalar_def]
        have hc := congrFun (NeuralNetwork.ANN.realizeAt_comp clampUnitANN step2
          (by rw [inDim_clampUnitANN, NeuralNetwork.ANN.outDim_comp,
            NeuralNetwork.ANN.outDim_affineANN])
          NeuralNetwork.relu hstep2_in hstep2_out inDim_clampUnitANN outDim_clampUnitANN ![z]) 0
        have hvec : step2.realizeAt NeuralNetwork.relu hstep2_in hstep2_out ![z] =
            ![step2.realizeAt NeuralNetwork.relu hstep2_in hstep2_out ![z] 0] := by
          funext i; fin_cases i; rfl
        rw [hvec] at hc
        exact hc
      rw [h1, realize_clampUnitANN]
      congr 2
      have h2 : step2.realizeAt NeuralNetwork.relu hstep2_in hstep2_out ![z] 0 = y_raw := by
        have hc2 := congrFun (NeuralNetwork.ANN.realizeAt_comp readout step1
          (by rw [NeuralNetwork.ANN.inDim_affineANN, NeuralNetwork.ANN.outDim_comp, hout_pow])
          NeuralNetwork.relu hstep1_in hstep1_out
          (NeuralNetwork.ANN.inDim_affineANN _ _) (NeuralNetwork.ANN.outDim_affineANN _ _) ![z]) 0
        have hc1 := NeuralNetwork.ANN.realizeAt_comp Φ_pow clipIn
          (by rw [hin_pow, NeuralNetwork.ANN.outDim_clipRelu])
          NeuralNetwork.relu (NeuralNetwork.ANN.inDim_clipRelu R)
          (NeuralNetwork.ANN.outDim_clipRelu R) hin_pow hout_pow ![z]
        have hclip_vec : clipIn.realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_clipRelu R) (NeuralNetwork.ANN.outDim_clipRelu R) ![z] =
            ![u] := by
          funext i; fin_cases i; exact hclip_eq
        rw [hclip_vec] at hc1
        have hstep1_eq : step1.realizeAt NeuralNetwork.relu hstep1_in hstep1_out ![z] =
            Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u] := hc1
        rw [hstep1_eq] at hc2
        rw [hc2]
        have hread : ∀ v : Fin (2 * N + 2) → ℝ,
            readout.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_affineANN _ _)
              (NeuralNetwork.ANN.outDim_affineANN _ _) v 0 =
              1 / 2 + ∑ j : Fin (2 * N + 2), macCoeff j * v j := fun v ↦ by
          change (((Matrix.of fun (_ : Fin 1) j ↦ macCoeff j).mulVec v +
              (![1 / 2] : Fin 1 → ℝ)) 0) = _
          simp [Matrix.mulVec, dotProduct]
          ring
        exact hread (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u])
      exact h2
    rw [hnet_eq]
    constructor
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · -- Clamping to `[0, 1]` cannot increase distance to `stdNormalCDF z ∈ [0, 1]`
      have hcdf_mem : stdNormalCDF z ∈ Set.Icc (0 : ℝ) 1 := by
        rw [stdNormalCDF_eq]
        exact ⟨(TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le,
         (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le⟩
      have hclamp_dist : |max 0 (min 1 y_raw) - stdNormalCDF z| ≤ |y_raw - stdNormalCDF z| := by
        rw [abs_le]
        have ⟨h0, h1⟩ := hcdf_mem
        rcases le_total y_raw 0 with hy0 | hy0
        · rw [min_eq_right (by linarith), max_eq_left hy0]
          rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rcases le_total y_raw 1 with hy1 | hy1
          · rw [min_eq_right hy1, max_eq_right hy0]
            exact ⟨neg_abs_le _, le_abs_self _⟩
          · rw [min_eq_left hy1, max_eq_right zero_le_one]
            rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
      refine hclamp_dist.trans ?_
      -- Step A: `|stdNormalCDF u - stdNormalCDF z| ≤ ε / 2`
      have hclip_err : |stdNormalCDF u - stdNormalCDF z| ≤ ε / 2 := by
        rcases le_total z (-R) with hz_lo | hz_lo
        · have hu_eq : u = -R := by
            dsimp [u]; rw [min_eq_right (by linarith), max_eq_left hz_lo]
          rw [hu_eq]
          have hmono : stdNormalCDF z ≤ stdNormalCDF (-R) := by
            rw [stdNormalCDF_eq, stdNormalCDF_eq]
            exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz_lo
          have hpos : 0 ≤ stdNormalCDF z := by
            rw [stdNormalCDF_eq]
            exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
          have hsym : stdNormalCDF (-R) = 1 - stdNormalCDF R := by
            rw [stdNormalCDF_eq, stdNormalCDF_eq]
            exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg R
          rw [abs_of_nonneg (by linarith), hsym]; linarith
        · rcases le_total z R with hz_hi | hz_hi
          · have hu_eq : u = z := by
              dsimp [u]; rw [min_eq_right hz_hi, max_eq_right hz_lo]
            rw [hu_eq, sub_self, abs_zero]; positivity
          · have hu_eq : u = R := by
              dsimp [u]; rw [min_eq_left hz_hi, max_eq_right (by linarith)]
            rw [hu_eq]
            have hmono : stdNormalCDF R ≤ stdNormalCDF z := by
              rw [stdNormalCDF_eq, stdNormalCDF_eq]
              exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz_hi
            have hlt1 : stdNormalCDF z ≤ 1 := by
              rw [stdNormalCDF_eq]
              exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
            rw [abs_of_nonpos (by linarith)]; linarith
      -- Step B: `|y_raw - stdNormalCDFTaylor N u| ≤ ε / 4`
      have hpoly_err : |y_raw - stdNormalCDFTaylor N u| ≤ ε / 4 := by
        rw [stdNormalCDFTaylor_eq_sum_macCoeff N u]
        have hdiff_eq :
            y_raw - (1 / 2 + ∑ j : Fin (2 * N + 2), stdNormalMacCoeff j.val * u ^ j.val) =
            ∑ j : Fin (2 * N + 2),
              stdNormalMacCoeff j.val *
                (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u] j - u ^ j.val) := by
          dsimp only [y_raw, macCoeff]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdiff_eq]
        calc |∑ j : Fin (2 * N + 2), stdNormalMacCoeff j.val *
                (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u] j - u ^ j.val)|
            ≤ ∑ j : Fin (2 * N + 2),
                |stdNormalMacCoeff j.val *
                  (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u] j - u ^ j.val)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (2 * N + 2),
                |stdNormalMacCoeff j.val| *
                  |Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![u] j - u ^ j.val| :=
              Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ j : Fin (2 * N + 2), (if j.val % 2 = 1 then 1 else 0) * ε' := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul (abs_stdNormalMacCoeff_le j.val)
                (herr_pow hin_pow hout_pow u hu_abs j)
                (abs_nonneg _) (by split_ifs <;> norm_num)
          _ = ((N : ℝ) + 1) * ε' := by
              rw [← Finset.sum_mul, sum_odd_indicator]
          _ = ε / 4 := by
              dsimp only [ε']
              have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
              calc ((N : ℝ) + 1) * (ε / (4 * ((N : ℝ) + 1)))
                  = ((N : ℝ) + 1) * ((ε / 4) / ((N : ℝ) + 1)) := by rw [div_div]
                _ = ε / 4 := mul_div_cancel₀ _ hN1
      -- Combine triangle inequalities: `ε / 4 + ε / 4 + ε / 2 = ε`
      have ht := htrunc u hu_abs
      have htri : |y_raw - stdNormalCDF z| ≤
          |y_raw - stdNormalCDFTaylor N u| + |stdNormalCDFTaylor N u - stdNormalCDF u| +
            |stdNormalCDF u - stdNormalCDF z| := by
        have h12 := abs_add_le (y_raw - stdNormalCDFTaylor N u)
          (stdNormalCDFTaylor N u - stdNormalCDF u)
        calc |y_raw - stdNormalCDF z|
            = |(y_raw - stdNormalCDFTaylor N u) +
                (stdNormalCDFTaylor N u - stdNormalCDF u) +
                (stdNormalCDF u - stdNormalCDF z)| := by ring_nf
          _ ≤ |(y_raw - stdNormalCDFTaylor N u) +
                (stdNormalCDFTaylor N u - stdNormalCDF u)| +
                |stdNormalCDF u - stdNormalCDF z| := abs_add_le _ _
          _ ≤ |y_raw - stdNormalCDFTaylor N u| +
                |stdNormalCDFTaylor N u - stdNormalCDF u| +
                |stdNormalCDF u - stdNormalCDF z| := by linarith
      rw [abs_sub_comm (stdNormalCDFTaylor N u)] at htri
      calc |y_raw - stdNormalCDF z|
          ≤ |y_raw - stdNormalCDFTaylor N u| + |stdNormalCDF u - stdNormalCDFTaylor N u| +
              |stdNormalCDF u - stdNormalCDF z| := htri
        _ ≤ ε / 4 + ε / 4 + ε / 2 := add_le_add (add_le_add hpoly_err ht) hclip_err
        _ = ε := by ring

/-! ### 5. Theorem 3.3: Normal-to-Uniform Generative Network -/

/-- **Probability integral transform**: pushing `N(0, 1)` forward through its CDF `Φ` gives the
uniform distribution `U([0, 1])`. -/
theorem map_stdNormalCDF_eq_uniformUnit :
    stdNormal.map stdNormalCDF = uniformUnit := by
  have hcdf_fn : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_eq
  have hcont : Continuous stdNormalCDF := by
    rw [hcdf_fn]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have : IsProbabilityMeasure (stdNormal.map stdNormalCDF) :=
    ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext u
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  rw [Measure.real, Measure.real, Measure.map_apply hcont.measurable measurableSet_Iic,
    uniformUnit_def, Measure.restrict_apply measurableSet_Iic]
  by_cases hu0 : u ≤ 0
  · have hempty : stdNormalCDF ⁻¹' Set.Iic u = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
        stdNormalCDF_eq]
      exact lt_of_le_of_lt hu0 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)
    have hinter : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = if u = 0 then {0} else ∅ := by
      ext x; split_ifs with h0
      · subst h0
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
      · simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, h2, _⟩; exact h0 (by linarith)
    rw [hempty, measure_empty, hinter]
    split_ifs <;> simp
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have huniv : stdNormalCDF ⁻¹' Set.Iic u = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true, stdNormalCDF_eq]
        exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).le.trans hu1
      have hinter : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
        intro h; exact h.2.trans hu1
      rw [huniv, measure_univ, hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    · push Not at hu1
      -- `0 < u < 1`: use `x₀ = Φ⁻¹(u)` where `Φ(x₀) = u`
      set x₀ := stdNormalInvCDF u
      have hΦx₀ : stdNormalCDF x₀ = u := by
        dsimp only [x₀]
        rw [stdNormalCDF_eq, stdNormalInvCDF_def,
          TauCeti.Probability.cdf_gaussianReal_zero_one,
          TauCeti.Probability.quantile_gaussianReal_zero_one ⟨hu0, hu1⟩]
        have hmul : (Real.sqrt 2 * Real.erfInv (2 * u - 1)) / Real.sqrt 2 =
            Real.erfInv (2 * u - 1) := mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr two_pos).ne'
        rw [hmul, Real.erf_erfInv (by constructor <;> linarith)]
        ring
      have hpre : stdNormalCDF ⁻¹' Set.Iic u = Set.Iic x₀ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic]
        rw [← hΦx₀, stdNormalCDF_eq, stdNormalCDF_eq]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le
      have hinter : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · intro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu1.le⟩
      rw [hpre, hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu0.le]
      have hcdf_x0 : (stdNormal (Set.Iic x₀)).toReal = stdNormalCDF x₀ := by
        rw [stdNormalCDF_eq, ProbabilityTheory.cdf_eq_real, Measure.real, stdNormal_def]
      rw [hcdf_x0, hΦx₀]

/-- **Theorem 3.3**: For any `ε > 0`, there exists a ReLU generative network `Φ_net : ℝ → ℝ` with
`polylog(1/ε)` total nodes pushing standard univariate normal noise `N(0, 1)` to a distribution
within Wasserstein-1 distance `ε` of `U([0, 1])`. -/
theorem normal_to_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ_net : NeuralNetwork.ANN,
      Φ_net.inDim = 1 ∧ Φ_net.outDim = 1 ∧
      (totalNodes Φ_net : ℝ) ≤ 10 ^ 8 * (Real.log (max (1 / ε) 2) + 4) ^ 6 ∧
      ∀ (hin : Φ_net.inDim = 1) (hout : Φ_net.outDim = 1),
        wasserstein1 uniformUnit (stdNormal.map (realizeScalar Φ_net hin hout)) ≤
          ENNReal.ofReal ε := by
  obtain ⟨Φ_net, hin, hout, hnodes, hspec⟩ := normalcdfapprox hε
  refine ⟨Φ_net, hin, hout, hnodes, fun hin' hout' ↦ ?_⟩
  rw [← map_stdNormalCDF_eq_uniformUnit]
  have hcont_cdf : Continuous stdNormalCDF := by
    rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  refine wasserstein1_map_le_of_ae_edist_le stdNormal
    hcont_cdf.aestronglyMeasurable
    (continuous_realizeScalar Φ_net hin' hout').aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [edist_dist, Real.dist_eq, abs_sub_comm]
  exact ENNReal.ofReal_le_ofReal (hspec hin' hout' z).2

end Papers.arxiv_1810_11158

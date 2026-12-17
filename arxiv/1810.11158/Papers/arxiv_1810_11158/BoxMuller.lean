/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.BoxMullerApproxHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Box–Muller Transform Approximation (Section 3.2.1, Theorem 3.6)

This module formalizes Theorem 3.6 (`box_muller_approx`) of `arXiv:1810.11158v1`:
combining the ReLU inversion of `r ↦ -exp(-r²/2)` (via Lemma 3.2) with ReLU approximations of
`cos(2π x₂)`, `sin(2π x₂)` (from `BoxMullerApproxHelpers`) and `ANN.mulRelu` yields a
`poly(ln(1/ε), ln(1/ζ))`-node ReLU network approximating the Box–Muller transform uniformly off a
measurable subset `A ⊆ [0, 1]²` of measure `< ζ`.
-/

public section

noncomputable section

open MeasureTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 3. Network Combination Helpers for Box–Muller -/

private lemma hiddenNodes_comp_eq (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    hiddenNodes (Φ₁.comp Φ₂ h) = hiddenNodes Φ₁ + hiddenNodes Φ₂ := by
  rw [hiddenNodes_def, hiddenNodes_def, hiddenNodes_def, NeuralNetwork.ANN.length_comp]
  have h1 : 1 ≤ Φ₁.length := Φ₁.one_le_length
  have h2 : 1 ≤ Φ₂.length := Φ₂.one_le_length
  rw [← Finset.sum_Ico_consecutive (f := fun j ↦ (Φ₁.comp Φ₂ h).dimAt j)
    h2 (by omega : Φ₂.length ≤ Φ₁.length + Φ₂.length - 1)]
  have hleft : ∑ j ∈ Finset.Ico 1 Φ₂.length, (Φ₁.comp Φ₂ h).dimAt j =
      ∑ j ∈ Finset.Ico 1 Φ₂.length, Φ₂.dimAt j :=
    Finset.sum_congr rfl fun j hj ↦
      NeuralNetwork.ANN.dimAt_comp_of_lt Φ₁ Φ₂ h (Finset.mem_Ico.mp hj).2
  have hright : ∑ j ∈ Finset.Ico Φ₂.length (Φ₁.length + Φ₂.length - 1),
        (Φ₁.comp Φ₂ h).dimAt j =
      ∑ k ∈ Finset.Ico 1 Φ₁.length, Φ₁.dimAt k := by
    refine Finset.sum_nbij (fun j ↦ j - (Φ₂.length - 1)) ?_ ?_ ?_ ?_
    · intro j hj
      have ⟨ha, hb⟩ := Finset.mem_Ico.mp hj
      rw [Finset.mem_Ico]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have ⟨ha₁, _⟩ := Finset.mem_Ico.mp hj₁
      have ⟨ha₂, _⟩ := Finset.mem_Ico.mp hj₂
      dsimp at heq; omega
    · intro k hk
      have ⟨ha, hb⟩ := Finset.mem_Ico.mp hk
      refine ⟨k + (Φ₂.length - 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
    · intro j hj
      have ⟨ha, _⟩ := Finset.mem_Ico.mp hj
      rw [NeuralNetwork.ANN.dimAt_comp_of_le Φ₁ Φ₂ h ha]
      congr 1; omega
  rw [hleft, hright, add_comm]

private lemma hiddenNodes_parallel₂_eq (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.length = Φ₂.length) :
    hiddenNodes (Φ₁.parallel₂ Φ₂ h) = hiddenNodes Φ₁ + hiddenNodes Φ₂ := by
  rw [hiddenNodes_def, hiddenNodes_def, hiddenNodes_def,
    NeuralNetwork.ANN.length_parallel₂, ← h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ NeuralNetwork.ANN.dimAt_parallel₂ Φ₁ Φ₂ h j

private lemma hiddenNodes_extendDepth_le (Φ : NeuralNetwork.ANN) (D : ℕ) :
    hiddenNodes (Φ.extendDepth D) ≤ hiddenNodes Φ + 2 * Φ.outDim * D := by
  rw [NeuralNetwork.ANN.extendDepth_def, hiddenNodes_comp_eq]
  have hid : hiddenNodes (NeuralNetwork.ANN.idReluIter Φ.outDim (D - Φ.length)) ≤
      2 * Φ.outDim * D := by
    have htot := totalNodes_le_of_maxHiddenWidth
      (NeuralNetwork.ANN.idReluIter Φ.outDim (D - Φ.length))
    rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim] at htot
    have hlen : (NeuralNetwork.ANN.idReluIter Φ.outDim (D - Φ.length)).hiddenLength =
        D - Φ.length := by
      rw [NeuralNetwork.ANN.hiddenLength_def, NeuralNetwork.ANN.length_idReluIter]; omega
    rw [hlen] at htot
    have hw := NeuralNetwork.ANN.maxHiddenWidth_idReluIter_le Φ.outDim (D - Φ.length)
    have hmul : (D - Φ.length) *
        (NeuralNetwork.ANN.idReluIter Φ.outDim (D - Φ.length)).maxHiddenWidth ≤
        D * (2 * Φ.outDim) :=
      Nat.mul_le_mul (Nat.sub_le D Φ.length) hw
    have hcomm : D * (2 * Φ.outDim) = 2 * Φ.outDim * D := by ring
    omega
  omega

/-- Combine three `1 → 1` ReLU networks `(R_raw, C_raw, S_raw)` with `ANN.mulRelu B_mul m_mul`
into a single `2 → 2` ReLU network computing `(mulRelu(R(x₁), C(x₂)), mulRelu(R(x₁), S(x₂)))`. -/
private lemma combineBoxMuller (R_raw C_raw S_raw : NeuralNetwork.ANN)
    (hRin : R_raw.inDim = 1) (hRout : R_raw.outDim = 1)
    (hCin : C_raw.inDim = 1) (hCout : C_raw.outDim = 1)
    (hSin : S_raw.inDim = 1) (hSout : S_raw.outDim = 1)
    (B_mul : ℝ) (m_mul : ℕ) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 2 ∧ Φ.outDim = 2 ∧
      totalNodes Φ ≤
        20 * (totalNodes R_raw + totalNodes C_raw + totalNodes S_raw + m_mul + 4) ∧
      ∀ (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) (x₁ x₂ : ℝ),
        Φ.realizeAt NeuralNetwork.relu hin hout ![x₁, x₂] 0 =
          (NeuralNetwork.ANN.mulRelu B_mul m_mul).realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul)
            ![realizeScalar R_raw hRin hRout x₁, realizeScalar C_raw hCin hCout x₂] 0 ∧
        Φ.realizeAt NeuralNetwork.relu hin hout ![x₁, x₂] 1 =
          (NeuralNetwork.ANN.mulRelu B_mul m_mul).realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul)
            ![realizeScalar R_raw hRin hRout x₁, realizeScalar S_raw hSin hSout x₂] 0 := by
  let prune1 (A : NeuralNetwork.ANN) (h1 : A.inDim = 1) (h2 : A.outDim = 1) :
      NeuralNetwork.ANN := ⟨1, 1, pruneZeroLayers (A.chain.cast h1 h2)⟩
  have hprune_real : ∀ (A : NeuralNetwork.ANN) (h1 : A.inDim = 1) (h2 : A.outDim = 1) (x : ℝ),
      (prune1 A h1 h2).realize NeuralNetwork.relu ![x] = ![realizeScalar A h1 h2 x] := by
    intro A h1 h2 x
    funext i; fin_cases i
    dsimp only [prune1, NeuralNetwork.ANN.realize]
    rw [realize_pruneZeroLayers, realizeScalar_def]
    simp [NeuralNetwork.ANN.realizeAt, NeuralNetwork.ANN.realize,
      NeuralNetwork.ANNChain.realize_cast, NeuralNetwork.castVec_apply]
  have hprune_hid : ∀ (A : NeuralNetwork.ANN) (h1 : A.inDim = 1) (h2 : A.outDim = 1),
      hiddenNodes (prune1 A h1 h2) ≤ hiddenNodes A := by
    intro A h1 h2
    refine (hiddenNodes_pruneZeroLayers_le (A.chain.cast h1 h2)).trans_eq ?_
    rw [hiddenNodes_def, hiddenNodes_def]
    have hlen : (⟨1, 1, A.chain.cast h1 h2⟩ : NeuralNetwork.ANN).length = A.length := by
      simp [NeuralNetwork.ANN.length]
    rw [hlen]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [NeuralNetwork.ANN.dimAt]
  have hprune_len : ∀ (A : NeuralNetwork.ANN) (h1 : A.inDim = 1) (h2 : A.outDim = 1),
      (prune1 A h1 h2).length ≤ totalNodes A + 1 := by
    intro A h1 h2
    have hhl := hiddenLength_pruneZeroLayers_le (A.chain.cast h1 h2)
    have hhd := hprune_hid A h1 h2
    have hle := hiddenNodes_le_totalNodes A
    have hdef : (prune1 A h1 h2).length = (pruneZeroLayers (A.chain.cast h1 h2)).length := rfl
    have hpos : 1 ≤ (pruneZeroLayers (A.chain.cast h1 h2)).length :=
      (pruneZeroLayers (A.chain.cast h1 h2)).one_le_length
    rw [NeuralNetwork.ANNChain.hiddenLength_def] at hhl
    dsimp only [prune1] at hhd hdef ⊢
    omega
  let R_net := prune1 R_raw hRin hRout
  let C_net := prune1 C_raw hCin hCout
  let S_net := prune1 S_raw hSin hSout
  let D : ℕ := max (max R_net.length C_net.length) S_net.length
  have hDR : R_net.length ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hDC : C_net.length ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDS : S_net.length ≤ D := le_max_right _ _
  let R_pad := R_net.extendDepth D
  let C_pad := C_net.extendDepth D
  let S_pad := S_net.extendDepth D
  have hlenR : R_pad.length = D := NeuralNetwork.ANN.length_extendDepth R_net hDR
  have hlenC : C_pad.length = D := NeuralNetwork.ANN.length_extendDepth C_net hDC
  have hlenS : S_pad.length = D := NeuralNetwork.ANN.length_extendDepth S_net hDS
  let pair1 := R_pad.parallel₂ C_pad (hlenR.trans hlenC.symm)
  let pair2 := R_pad.parallel₂ S_pad (hlenR.trans hlenS.symm)
  let stage1_par := pair1.parallel₂ pair2 (by
    rw [NeuralNetwork.ANN.length_parallel₂, NeuralNetwork.ANN.length_parallel₂])
  let dup2 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun r c ↦
    if (r.val = 0 ∨ r.val = 2) ∧ c = 0 then 1
    else if (r.val = 1 ∨ r.val = 3) ∧ c = 1 then 1
    else 0
  have hs1_in : stage1_par.inDim = (NeuralNetwork.ANN.matrixANN dup2).outDim := by
    simp [stage1_par, pair1, pair2, R_pad, C_pad, S_pad, R_net, C_net, S_net, prune1]
  let stage1 := stage1_par.comp (NeuralNetwork.ANN.matrixANN dup2) hs1_in
  let M := NeuralNetwork.ANN.mulRelu B_mul m_mul
  let stage2 := M.parallel₂ M rfl
  have hs2_in : stage2.inDim = stage1.outDim := by
    simp [stage2, M, stage1, stage1_par, pair1, pair2, R_pad, C_pad, S_pad, R_net, C_net, S_net,
      prune1]
  let Φ := stage2.comp stage1 hs2_in
  have hΦ_in : Φ.inDim = 2 := by simp [Φ, stage1]
  have hΦ_out : Φ.outDim = 2 := by simp [Φ, stage2, M]
  refine ⟨Φ, hΦ_in, hΦ_out, ?_, ?_⟩
  · -- Total node bound
    have hD_le : D ≤ totalNodes R_raw + totalNodes C_raw + totalNodes S_raw + 1 := by
      have h1 := hprune_len R_raw hRin hRout
      have h2 := hprune_len C_raw hCin hCout
      have h3 := hprune_len S_raw hSin hSout
      dsimp only [D, R_net, C_net, S_net]; omega
    have hhid_M : hiddenNodes M ≤ 10 * (m_mul + 1) := by
      have htot := totalNodes_le_of_maxHiddenWidth M
      rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim] at htot
      have hlen : M.hiddenLength = m_mul + 1 := by
        rw [NeuralNetwork.ANN.hiddenLength_def, NeuralNetwork.ANN.length_mulRelu]; omega
      rw [hlen] at htot
      have hw := NeuralNetwork.ANN.maxHiddenWidth_mulRelu_le B_mul m_mul
      have hmul : (m_mul + 1) * M.maxHiddenWidth ≤ (m_mul + 1) * 10 :=
        Nat.mul_le_mul_left _ hw
      omega
    have hhid_dup : hiddenNodes (NeuralNetwork.ANN.matrixANN dup2) = 0 := by
      simp [hiddenNodes_def, NeuralNetwork.ANN.length_matrixANN]
    have hhid_Φ : hiddenNodes Φ =
        hiddenNodes M + hiddenNodes M +
          ((hiddenNodes R_pad + hiddenNodes C_pad) +
            (hiddenNodes R_pad + hiddenNodes S_pad)) := by
      dsimp only [Φ, stage2, stage1, stage1_par, pair1, pair2]
      rw [hiddenNodes_comp_eq, hiddenNodes_parallel₂_eq, hiddenNodes_comp_eq, hhid_dup, add_zero,
        hiddenNodes_parallel₂_eq, hiddenNodes_parallel₂_eq, hiddenNodes_parallel₂_eq]
    have hRpad := hiddenNodes_extendDepth_le R_net D
    have hCpad := hiddenNodes_extendDepth_le C_net D
    have hSpad := hiddenNodes_extendDepth_le S_net D
    have hRh := (hprune_hid R_raw hRin hRout).trans (hiddenNodes_le_totalNodes R_raw)
    have hCh := (hprune_hid C_raw hCin hCout).trans (hiddenNodes_le_totalNodes C_raw)
    have hSh := (hprune_hid S_raw hSin hSout).trans (hiddenNodes_le_totalNodes S_raw)
    have hRout1 : R_net.outDim = 1 := rfl
    have hCout1 : C_net.outDim = 1 := rfl
    have hSout1 : S_net.outDim = 1 := rfl
    rw [hRout1] at hRpad; rw [hCout1] at hCpad; rw [hSout1] at hSpad
    dsimp only [R_pad, C_pad, S_pad] at hhid_Φ
    dsimp only [R_net, C_net, S_net] at hRpad hCpad hSpad hhid_Φ
    rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim, hΦ_in, hΦ_out]
    omega
  · -- Exact coordinate evaluation
    intro hin hout x₁ x₂
    have happ2 : ∀ a b : ℝ, Fin.append ![a] ![b] = ![a, b] := fun a b ↦ by
      funext i; fin_cases i <;> rfl
    have hdup : (NeuralNetwork.ANN.matrixANN dup2).realizeAt NeuralNetwork.relu
        (NeuralNetwork.ANN.inDim_matrixANN dup2) (NeuralNetwork.ANN.outDim_matrixANN dup2)
        ![x₁, x₂] =
        Fin.append ![x₁, x₂] ![x₁, x₂] := by
      funext r
      have hmat : (NeuralNetwork.ANN.matrixANN dup2).realizeAt NeuralNetwork.relu
          (NeuralNetwork.ANN.inDim_matrixANN dup2) (NeuralNetwork.ANN.outDim_matrixANN dup2)
          ![x₁, x₂] r = (dup2.mulVec ![x₁, x₂]) r := by
        simp [NeuralNetwork.ANN.realizeAt]
      rw [hmat]
      fin_cases r
      · change (dup2.mulVec ![x₁, x₂]) 0 = Fin.append ![x₁, x₂] ![x₁, x₂] (Fin.castAdd 2 0)
        rw [Fin.append_left]
        simp [dup2, Matrix.mulVec, dotProduct]
      · change (dup2.mulVec ![x₁, x₂]) 1 = Fin.append ![x₁, x₂] ![x₁, x₂] (Fin.castAdd 2 1)
        rw [Fin.append_left]
        simp [dup2, Matrix.mulVec, dotProduct]
      · change (dup2.mulVec ![x₁, x₂]) 2 = Fin.append ![x₁, x₂] ![x₁, x₂] (Fin.natAdd 2 0)
        rw [Fin.append_right]
        simp [dup2, Matrix.mulVec, dotProduct]
      · change (dup2.mulVec ![x₁, x₂]) 3 = Fin.append ![x₁, x₂] ![x₁, x₂] (Fin.natAdd 2 1)
        rw [Fin.append_right]
        simp [dup2, Matrix.mulVec, dotProduct]
    have hs1_out : stage1.outDim = 4 := by
      simp [stage1, stage1_par, pair1, pair2, R_pad, C_pad, S_pad, R_net, C_net, S_net, prune1]
    have hs1_inDim : stage1.inDim = 2 := by simp [stage1]
    have hs1_par_in : stage1_par.inDim = 4 := by
      simp [stage1_par, pair1, pair2, R_pad, C_pad, S_pad, R_net, C_net, S_net, prune1]
    have hs1_par_out : stage1_par.outDim = 4 := by
      simp [stage1_par, pair1, pair2, R_pad, C_pad, S_pad, R_net, C_net, S_net, prune1]
    have hs1 : stage1.realizeAt NeuralNetwork.relu hs1_inDim hs1_out ![x₁, x₂] =
        Fin.append
          ![realizeScalar R_raw hRin hRout x₁, realizeScalar C_raw hCin hCout x₂]
          ![realizeScalar R_raw hRin hRout x₁, realizeScalar S_raw hSin hSout x₂] := by
      have hc := NeuralNetwork.ANN.realizeAt_comp stage1_par (NeuralNetwork.ANN.matrixANN dup2)
        hs1_in NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN dup2)
        (NeuralNetwork.ANN.outDim_matrixANN dup2) hs1_par_in hs1_par_out ![x₁, x₂]
      rw [hdup] at hc
      have hsub : stage1.realizeAt NeuralNetwork.relu hs1_inDim hs1_out ![x₁, x₂] =
          stage1_par.realizeAt NeuralNetwork.relu hs1_par_in hs1_par_out
            (Fin.append ![x₁, x₂] ![x₁, x₂]) := by
        simpa only [stage1] using hc
      rw [hsub, ← happ2 x₁ x₂]
      let x₁R : Fin R_pad.inDim → ℝ := ![x₁]
      let x₂C : Fin C_pad.inDim → ℝ := ![x₂]
      let x₂S : Fin S_pad.inDim → ℝ := ![x₂]
      let y₁ : Fin pair1.inDim → ℝ := Fin.append x₁R x₂C
      let y₂ : Fin pair2.inDim → ℝ := Fin.append x₁R x₂S
      have heval : stage1_par.realize NeuralNetwork.relu (Fin.append y₁ y₂) =
          Fin.append
            (Fin.append ![realizeScalar R_raw hRin hRout x₁]
              ![realizeScalar C_raw hCin hCout x₂])
            (Fin.append ![realizeScalar R_raw hRin hRout x₁]
              ![realizeScalar S_raw hSin hSout x₂]) := by
        have hpar : stage1_par.realize NeuralNetwork.relu (Fin.append y₁ y₂) =
            Fin.append (pair1.realize NeuralNetwork.relu y₁)
              (pair2.realize NeuralNetwork.relu y₂) :=
          NeuralNetwork.ANN.realize_parallel₂ pair1 pair2 _ NeuralNetwork.relu y₁ y₂
        have hpar1 : pair1.realize NeuralNetwork.relu y₁ =
            Fin.append (R_pad.realize NeuralNetwork.relu x₁R)
              (C_pad.realize NeuralNetwork.relu x₂C) :=
          NeuralNetwork.ANN.realize_parallel₂ R_pad C_pad _ NeuralNetwork.relu x₁R x₂C
        have hpar2 : pair2.realize NeuralNetwork.relu y₂ =
            Fin.append (R_pad.realize NeuralNetwork.relu x₁R)
              (S_pad.realize NeuralNetwork.relu x₂S) :=
          NeuralNetwork.ANN.realize_parallel₂ R_pad S_pad _ NeuralNetwork.relu x₁R x₂S
        have hR_ev : R_pad.realize NeuralNetwork.relu x₁R =
            ![realizeScalar R_raw hRin hRout x₁] := by
          dsimp only [R_pad, x₁R]
          rw [NeuralNetwork.ANN.realize_extendDepth, hprune_real]
        have hC_ev : C_pad.realize NeuralNetwork.relu x₂C =
            ![realizeScalar C_raw hCin hCout x₂] := by
          dsimp only [C_pad, x₂C]
          rw [NeuralNetwork.ANN.realize_extendDepth, hprune_real]
        have hS_ev : S_pad.realize NeuralNetwork.relu x₂S =
            ![realizeScalar S_raw hSin hSout x₂] := by
          dsimp only [S_pad, x₂S]
          rw [NeuralNetwork.ANN.realize_extendDepth, hprune_real]
        rw [hpar, hpar1, hpar2, hR_ev, hC_ev, hS_ev]
        rfl
      rw [Subsingleton.elim hs1_par_in rfl, Subsingleton.elim hs1_par_out rfl]
      change stage1_par.realize NeuralNetwork.relu (Fin.append y₁ y₂) = _
      rw [heval, happ2, happ2]
    have hs2_inDim : stage2.inDim = 4 := by simp [stage2, M]
    have hs2_outDim : stage2.outDim = 2 := by simp [stage2, M]
    have hΦ_vec : Φ.realizeAt NeuralNetwork.relu hin hout ![x₁, x₂] =
        Fin.append
          (M.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul)
            ![realizeScalar R_raw hRin hRout x₁, realizeScalar C_raw hCin hCout x₂])
          (M.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul)
            ![realizeScalar R_raw hRin hRout x₁, realizeScalar S_raw hSin hSout x₂]) := by
      have hc := NeuralNetwork.ANN.realizeAt_comp stage2 stage1 hs2_in NeuralNetwork.relu
        hs1_inDim hs1_out hs2_inDim hs2_outDim ![x₁, x₂]
      rw [hs1] at hc
      have hsub : Φ.realizeAt NeuralNetwork.relu hin hout ![x₁, x₂] =
          stage2.realizeAt NeuralNetwork.relu hs2_inDim hs2_outDim
            (Fin.append
              ![realizeScalar R_raw hRin hRout x₁, realizeScalar C_raw hCin hCout x₂]
              ![realizeScalar R_raw hRin hRout x₁, realizeScalar S_raw hSin hSout x₂]) := by
        simpa only [Φ] using hc
      rw [hsub, Subsingleton.elim hs2_inDim rfl, Subsingleton.elim hs2_outDim rfl]
      change stage2.realize NeuralNetwork.relu _ = _
      exact NeuralNetwork.ANN.realize_parallel₂ M M rfl NeuralNetwork.relu _ _
    rw [hΦ_vec]
    constructor
    · change Fin.append _ _ (Fin.castAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_left]
    · change Fin.append _ _ (Fin.natAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_right]

/-! ### 4. Node-Count Helper and Theorem 3.6 (`box_muller_approx`) -/

/-- Purely algebraic polylogarithmic node-count bound for `box_muller_approx`, factored out to keep
arithmetic elaboration lightweight. -/
private lemma box_muller_nodes_bound {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    {n_exp n_rad0 n_rad n_cos n_sin n_Φ : ℕ}
    (hnodes_exp : (n_exp : ℝ) ≤
      10 ^ 8 * ((Real.sqrt (2 * Real.log (2 / min (ζ / 4) (1 / 4)))) ^ 2 +
        Real.log (max (1 / ((min (ε / 4) 1 / 2) *
          (min (1 / 2) (Real.sqrt (ζ / 2)) * (min (ζ / 4) (1 / 4) / 2)))) 2) + 4) ^ 6)
    (hΨ0_nodes : n_rad0 ≤ 12 *
      (Nat.ceil (Real.log (max (2 * Real.sqrt (2 * Real.log (2 / min (ζ / 4) (1 / 4))) /
        min (ε / 4) 1) 2) / Real.log 2) + 1) * (n_exp + 2))
    (hΨ_nodes : n_rad ≤ n_rad0 + 2)
    (hnodes_cos : (n_cos : ℝ) ≤ 10 ^ 8 *
      (Real.log (max (1 / min (ε / (4 * Real.sqrt (2 * Real.log (2 / min (ζ / 4) (1 / 4))))) 1)
        2) + 4) ^ 5)
    (hnodes_sin : (n_sin : ℝ) ≤ 10 ^ 8 *
      (Real.log (max (1 / min (ε / (4 * Real.sqrt (2 * Real.log (2 / min (ζ / 4) (1 / 4))))) 1)
        2) + 4) ^ 5)
    (hΦ_nodes : n_Φ ≤ 20 * (n_rad + n_cos + n_sin +
      Nat.ceil (Real.log (max (8 * (Real.sqrt (2 * Real.log (2 / min (ζ / 4) (1 / 4))) + 2) ^ 2 /
        ε) 2) / Real.log 4) + 4)) :
    (n_Φ : ℝ) ≤ 10 ^ 20 * (Real.log (max (1 / ε) 2) + Real.log (max (1 / ζ) 2) + 4) ^ 14 := by
  set δ₀ : ℝ := min (ζ / 4) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  set R_max : ℝ := Real.sqrt (2 * Real.log (2 / δ₀))
  have hlog_ge2 : 2 ≤ Real.log (2 / δ₀) := by
    have hδ₀_le_q : δ₀ ≤ 1 / 4 := min_le_right _ _
    have h8 : (8 : ℝ) ≤ 2 / δ₀ := by rw [le_div_iff₀ hδ₀_pos]; linarith
    have hexp2 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (2 / δ₀) := Real.log_le_log (Real.exp_pos 2) (hexp2.trans h8)
  have hR_ge2 : 2 ≤ R_max := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hR_sq : R_max ^ 2 = 2 * Real.log (2 / δ₀) := Real.sq_sqrt (by linarith)
  set r₀ : ℝ := min (1 / 2) (Real.sqrt (ζ / 2))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  set m_rad : ℝ := r₀ * (δ₀ / 2)
  set ε_rad : ℝ := min (ε / 4) 1
  have hε_rad_pos : 0 < ε_rad := lt_min (by positivity) zero_lt_one
  set ε_exp : ℝ := (ε_rad / 2) * m_rad
  have hε_exp_pos : 0 < ε_exp := by positivity
  set t_rad : ℕ := Nat.ceil (Real.log (max (2 * R_max / ε_rad) 2) / Real.log 2)
  set ε_trig : ℝ := min (ε / (4 * R_max)) 1
  have hε_trig_pos : 0 < ε_trig := lt_min (by positivity) zero_lt_one
  set B_mul : ℝ := R_max + 2
  have hB_mul_pos : 0 < B_mul := by linarith
  set m_mul : ℕ := Nat.ceil (Real.log (max (8 * B_mul ^ 2 / ε) 2) / Real.log 4)
  set L_ε : ℝ := Real.log (max (1 / ε) 2)
  set L_ζ : ℝ := Real.log (max (1 / ζ) 2)
  set S : ℝ := L_ε + L_ζ + 4
  have hLε_nn : 0 ≤ L_ε := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
  have hLζ_nn : 0 ≤ L_ζ := Real.log_nonneg (by linarith [le_max_right (1 / ζ) 2])
  have hS_ge4 : 4 ≤ S := by dsimp [S]; linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h
  have h2_div_δ₀ : 2 / δ₀ ≤ 8 * max (1 / ζ) 2 := by
    rcases le_total (ζ / 4) (1 / 4) with h | h
    · rw [show δ₀ = ζ / 4 from min_eq_left h, show 2 / (ζ / 4) = 8 * (1 / ζ) by field_simp; ring]
      gcongr; exact le_max_left _ _
    · rw [show δ₀ = 1 / 4 from min_eq_right h]
      have hm : (2 : ℝ) ≤ max (1 / ζ) 2 := le_max_right _ _
      linarith only [hm]
  have hR2_le : R_max ^ 2 ≤ 2 * S := by
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8e : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two h2 3
        rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith only [h3]
      calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h8e
        _ = 3 := Real.log_exp 3
    have hlog_bd : Real.log (2 / δ₀) ≤ 3 + L_ζ := by
      calc Real.log (2 / δ₀) ≤ Real.log (8 * max (1 / ζ) 2) :=
            Real.log_le_log (by positivity) h2_div_δ₀
        _ = Real.log 8 + L_ζ := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 3 + L_ζ := by linarith only [hlog8]
    rw [hR_sq]; dsimp [S]; linarith only [hlog_bd, hLε_nn]
  have hR_le : R_max ≤ 2 * S := by nlinarith only [hR_ge2, hR2_le]
  have h1_div_r₀ : 1 / r₀ ≤ 2 * max (1 / ζ) 2 := by
    rcases le_total (1 / 2 : ℝ) (Real.sqrt (ζ / 2)) with h | h
    · rw [show r₀ = 1 / 2 from min_eq_left h]
      have hm : (2 : ℝ) ≤ max (1 / ζ) 2 := le_max_right _ _
      linarith only [hm]
    · rw [show r₀ = Real.sqrt (ζ / 2) from min_eq_right h]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq : (1 : ℝ) ^ 2 ≤ (2 * max (1 / ζ) 2 * Real.sqrt (ζ / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have h3 : (1 / ζ) * 2 ≤ (max (1 / ζ) 2) ^ 2 := by
          rw [sq]
          exact mul_le_mul (le_max_left _ _) (le_max_right _ _) zero_le_two (by positivity)
        calc (1 : ℝ) ^ 2 ≤ 4 := by norm_num
          _ = (2 : ℝ) ^ 2 * ((1 / ζ) * 2) * (ζ / 2) := by field_simp; ring
          _ ≤ (2 : ℝ) ^ 2 * (max (1 / ζ) 2) ^ 2 * (ζ / 2) := by gcongr
      have hnn : 0 ≤ 2 * max (1 / ζ) 2 * Real.sqrt (ζ / 2) := by positivity
      nlinarith only [hsq, hnn]
  have h1_div_εrad : 1 / ε_rad ≤ 4 * max (1 / ε) 2 := by
    rcases le_total (ε / 4) 1 with h | h
    · rw [show ε_rad = ε / 4 from min_eq_left h, show 1 / (ε / 4) = 4 * (1 / ε) by field_simp]
      gcongr; exact le_max_left _ _
    · rw [show ε_rad = 1 from min_eq_right h]
      have hm : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
      linarith only [hm]
  have hlog_εexp : Real.log (max (1 / ε_exp) 2) ≤ 2 * S := by
    have h1 : 1 / ε_exp = 2 * (1 / ε_rad) * (1 / r₀) * (2 / δ₀) := by
      dsimp only [ε_exp, m_rad]; field_simp
    have hprod : 1 / ε_exp ≤ 128 * max (1 / ε) 2 * (max (1 / ζ) 2) ^ 2 := by
      rw [h1]
      have hmul1 : 2 * (1 / ε_rad) * (1 / r₀) * (2 / δ₀) ≤
          2 * (4 * max (1 / ε) 2) * (2 * max (1 / ζ) 2) * (8 * max (1 / ζ) 2) := by gcongr
      have hring : 2 * (4 * max (1 / ε) 2) * (2 * max (1 / ζ) 2) * (8 * max (1 / ζ) 2) =
          128 * max (1 / ε) 2 * (max (1 / ζ) 2) ^ 2 := by ring
      linarith only [hmul1, hring]
    have hmax : max (1 / ε_exp) 2 ≤ 128 * max (1 / ε) 2 * (max (1 / ζ) 2) ^ 2 := by
      refine max_le hprod ?_
      have hme : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
      have hmz : (2 : ℝ) ≤ max (1 / ζ) 2 := le_max_right _ _
      have hmz2 : (4 : ℝ) ≤ (max (1 / ζ) 2) ^ 2 := by nlinarith only [hmz]
      nlinarith only [hme, hmz2]
    have hlog128 : Real.log 128 ≤ 6 := by
      have h128e : (128 : ℝ) ≤ Real.exp 6 := by
        have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h6 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
        rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith only [h6]
      calc Real.log 128 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) h128e
        _ = 6 := Real.log_exp 6
    calc Real.log (max (1 / ε_exp) 2)
        ≤ Real.log (128 * max (1 / ε) 2 * (max (1 / ζ) 2) ^ 2) :=
          Real.log_le_log (by positivity) hmax
      _ = Real.log 128 + L_ε + 2 * L_ζ := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
      _ ≤ 6 + L_ε + 2 * L_ζ := by linarith only [hlog128]
      _ ≤ 2 * S := by dsimp [S]; linarith only [hLε_nn]
  have h16S_exp : 16 * S ≤ Real.exp (2 * S) := by
    have h4 : (2 * S) ^ 4 / 24 ≤ Real.exp (2 * S) := by
      have := Real.pow_div_factorial_le_exp (2 * S) (by linarith only [hS_ge4]) 4
      simpa [Nat.factorial] using this
    have hS3 : (64 : ℝ) ≤ S ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hS_ge4 3
      norm_num at this; exact this
    have h4eq : (2 * S) ^ 4 / 24 = (2 / 3 : ℝ) * S * S ^ 3 := by ring
    nlinarith only [h4, hS3, h4eq, hS_ge4]
  have htrad_le : (t_rad : ℝ) + 1 ≤ 8 * S := by
    have h1 : (t_rad : ℝ) < Real.log (max (2 * R_max / ε_rad) 2) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_right (2 * R_max / ε_rad) 2]))
        (by linarith only [hlog2_ge]))
    have hmax : max (2 * R_max / ε_rad) 2 ≤ 16 * S * max (1 / ε) 2 := by
      apply max_le
      · rw [div_eq_mul_inv, ← one_div]
        calc 2 * R_max * (1 / ε_rad) ≤ 2 * (2 * S) * (4 * max (1 / ε) 2) := by gcongr
          _ = 16 * S * max (1 / ε) 2 := by ring
      · have hm : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
        nlinarith only [hm, hS_ge4]
    have hlog_bd : Real.log (max (2 * R_max / ε_rad) 2) ≤ 3 * S := by
      calc Real.log (max (2 * R_max / ε_rad) 2)
          ≤ Real.log (16 * S * max (1 / ε) 2) := Real.log_le_log (by positivity) hmax
        _ = Real.log (16 * S) + L_ε := Real.log_mul (by positivity) (by positivity)
        _ ≤ 2 * S + L_ε := by
            have hle := Real.log_le_log (by positivity) h16S_exp
            rw [Real.log_exp] at hle; linarith only [hle]
        _ ≤ 3 * S := by dsimp [S]; linarith only [hLζ_nn]
    have hdiv : Real.log (max (2 * R_max / ε_rad) 2) / Real.log 2 ≤ 6 * S := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]
      nlinarith only [hlog_bd, hlog2_ge, hS_ge4]
    linarith only [h1, hdiv, hS_ge4]
  have hΨ_bd : (n_rad : ℝ) ≤ 10 ^ 15 * S ^ 7 := by
    have hsum_le : R_max ^ 2 + Real.log (max (1 / ε_exp) 2) + 4 ≤ 5 * S := by
      linarith only [hR2_le, hlog_εexp, hS_ge4]
    have hpow6 : (R_max ^ 2 + Real.log (max (1 / ε_exp) 2) + 4) ^ 6 ≤ (5 * S) ^ 6 :=
      pow_le_pow_left₀ (by
        have hln := Real.log_nonneg (by linarith only [le_max_right (1 / ε_exp) 2] :
          (1 : ℝ) ≤ max (1 / ε_exp) 2)
        nlinarith only [hln, sq_nonneg R_max]) hsum_le 6
    have hexp_bd : (n_exp : ℝ) + 2 ≤ 2 * 10 ^ 12 * S ^ 6 := by
      have h56 : 10 ^ 8 * (5 * S) ^ 6 = 15625 * 10 ^ 8 * S ^ 6 := by ring
      have h1 : (1 : ℝ) ≤ S ^ 6 := one_le_pow₀ (by linarith only [hS_ge4])
      linarith only [hnodes_exp, hpow6, h56, h1]
    have hΨ0_r : (n_rad0 : ℝ) ≤ 12 * ((t_rad : ℝ) + 1) * ((n_exp : ℝ) + 2) := by
      exact_mod_cast hΨ0_nodes
    have hΨ_r : (n_rad : ℝ) ≤ (n_rad0 : ℝ) + 2 := by exact_mod_cast hΨ_nodes
    have hmul : 12 * ((t_rad : ℝ) + 1) * ((n_exp : ℝ) + 2) ≤
        12 * (8 * S) * (2 * 10 ^ 12 * S ^ 6) := by
      have h1 : 12 * ((t_rad : ℝ) + 1) ≤ 12 * (8 * S) := by linarith only [htrad_le]
      exact mul_le_mul h1 hexp_bd (by positivity) (by positivity)
    have h1 : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ (by linarith only [hS_ge4])
    have hcoeff : 12 * (8 * S) * (2 * 10 ^ 12 * S ^ 6) = 192 * 10 ^ 12 * S ^ 7 := by ring
    linarith only [hΨ_r, hΨ0_r, hmul, h1, hcoeff]
  have hlog_εtrig : Real.log (max (1 / ε_trig) 2) + 4 ≤ 4 * S := by
    have h1 : 1 / ε_trig ≤ 8 * S * max (1 / ε) 2 := by
      rcases le_total (ε / (4 * R_max)) 1 with h | h
      · rw [show ε_trig = ε / (4 * R_max) from min_eq_left h,
          show 1 / (ε / (4 * R_max)) = 4 * R_max * (1 / ε) by field_simp]
        calc 4 * R_max * (1 / ε) ≤ 4 * (2 * S) * max (1 / ε) 2 := by
              gcongr; exact le_max_left _ _
          _ = 8 * S * max (1 / ε) 2 := by ring
      · rw [show ε_trig = 1 from min_eq_right h]
        have hm : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
        nlinarith only [hm, hS_ge4]
    have hmax : max (1 / ε_trig) 2 ≤ 16 * S * max (1 / ε) 2 := by
      have hm : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
      refine max_le (h1.trans (by nlinarith only [hm, hS_ge4])) (by nlinarith only [hm, hS_ge4])
    have hlog_bd : Real.log (max (1 / ε_trig) 2) ≤ 3 * S := by
      calc Real.log (max (1 / ε_trig) 2)
          ≤ Real.log (16 * S * max (1 / ε) 2) := Real.log_le_log (by positivity) hmax
        _ = Real.log (16 * S) + L_ε := Real.log_mul (by positivity) (by positivity)
        _ ≤ 2 * S + L_ε := by
            have hle := Real.log_le_log (by positivity) h16S_exp
            rw [Real.log_exp] at hle; linarith only [hle]
        _ ≤ 3 * S := by dsimp [S]; linarith only [hLζ_nn]
    linarith only [hlog_bd, hS_ge4]
  have htrig_pow : (Real.log (max (1 / ε_trig) 2) + 4) ^ 5 ≤ (4 * S) ^ 5 :=
    pow_le_pow_left₀ (by
      have hln := Real.log_nonneg (by linarith only [le_max_right (1 / ε_trig) 2] :
        (1 : ℝ) ≤ max (1 / ε_trig) 2)
      linarith only [hln]) hlog_εtrig 5
  have hS_ge1 : (1 : ℝ) ≤ S := by linarith only [hS_ge4]
  have hS5_le : S ^ 5 ≤ S ^ 7 := pow_le_pow_right₀ hS_ge1 (by norm_num)
  have hcos_bd : (n_cos : ℝ) ≤ 10 ^ 12 * S ^ 7 := by
    have h45 : 10 ^ 8 * (4 * S) ^ 5 = 1024 * 10 ^ 8 * S ^ 5 := by ring
    linarith only [hnodes_cos, htrig_pow, h45, hS5_le]
  have hsin_bd : (n_sin : ℝ) ≤ 10 ^ 12 * S ^ 7 := by
    have h45 : 10 ^ 8 * (4 * S) ^ 5 = 1024 * 10 ^ 8 * S ^ 5 := by ring
    linarith only [hnodes_sin, htrig_pow, h45, hS5_le]
  have hmmul_bd : (m_mul : ℝ) ≤ 6 * S := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_ge]
    have h1 : (m_mul : ℝ) < Real.log (max (8 * B_mul ^ 2 / ε) 2) / Real.log 4 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_right (8 * B_mul ^ 2 / ε) 2]))
        (by linarith only [hlog4]))
    have hB_le : B_mul ≤ 3 * S := by dsimp [B_mul]; linarith only [hR_le, hS_ge4]
    have h72 : 72 * S ^ 2 ≤ Real.exp (4 * S) := by
      have h4 : (4 * S) ^ 4 / 24 ≤ Real.exp (4 * S) := by
        have := Real.pow_div_factorial_le_exp (4 * S) (by linarith only [hS_ge4]) 4
        simpa [Nat.factorial] using this
      have h4eq : (4 * S) ^ 4 / 24 = (32 / 3 : ℝ) * S ^ 2 * S ^ 2 := by ring
      have hS2 : (16 : ℝ) ≤ S ^ 2 := by nlinarith only [hS_ge4]
      nlinarith only [h4, h4eq, hS2]
    have hmax : max (8 * B_mul ^ 2 / ε) 2 ≤ 72 * S ^ 2 * max (1 / ε) 2 := by
      apply max_le
      · rw [div_eq_mul_inv, ← one_div]
        have hB2 : B_mul ^ 2 ≤ (3 * S) ^ 2 := pow_le_pow_left₀ hB_mul_pos.le hB_le 2
        calc 8 * B_mul ^ 2 * (1 / ε) ≤ 8 * (3 * S) ^ 2 * max (1 / ε) 2 := by
              gcongr; exact le_max_left _ _
          _ = 72 * S ^ 2 * max (1 / ε) 2 := by ring
      · have hm : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
        have hS2 : (16 : ℝ) ≤ S ^ 2 := by nlinarith only [hS_ge4]
        nlinarith only [hm, hS2]
    have hlog_bd : Real.log (max (8 * B_mul ^ 2 / ε) 2) ≤ 5 * S := by
      calc Real.log (max (8 * B_mul ^ 2 / ε) 2)
          ≤ Real.log (72 * S ^ 2 * max (1 / ε) 2) := Real.log_le_log (by positivity) hmax
        _ = Real.log (72 * S ^ 2) + L_ε := Real.log_mul (by positivity) (by positivity)
        _ ≤ 4 * S + L_ε := by
            have hle := Real.log_le_log (by positivity) h72
            rw [Real.log_exp] at hle; linarith only [hle]
        _ ≤ 5 * S := by dsimp [S]; linarith only [hLζ_nn]
    have hdiv : Real.log (max (8 * B_mul ^ 2 / ε) 2) / Real.log 4 ≤ 5 * S := by
      rw [div_le_iff₀ (by linarith only [hlog4])]
      nlinarith only [hlog_bd, hlog4, hS_ge4]
    linarith only [h1, hdiv, hS_ge4]
  have hΦ_r : (n_Φ : ℝ) ≤
      20 * ((n_rad : ℝ) + (n_cos : ℝ) + (n_sin : ℝ) + (m_mul : ℝ) + 4) := by
    exact_mod_cast hΦ_nodes
  have hS7_le : S ^ 7 ≤ S ^ 14 := pow_le_pow_right₀ hS_ge1 (by norm_num)
  have hS1_le : S ≤ S ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hS_ge1 (by norm_num : 1 ≤ 7)
  have h1_le : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS_ge1
  linarith only [hΦ_r, hΨ_bd, hcos_bd, hsin_bd, hmmul_bd, hS7_le, hS1_le, h1_le]

/-- Clamping to `[-R, R]` cannot increase distance to any `r ∈ [-R, R]`. -/
private lemma abs_clamp_sub_le {R v r : ℝ} (hlo : -R ≤ r) (hhi : r ≤ R) :
    |max (-R) (min R v) - r| ≤ |v - r| := by
  rw [abs_le]
  constructor
  · rcases le_total v R with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (-R) v with h2 | h2
      · rw [max_eq_right h2]; linarith [neg_le_abs (v - r)]
      · rw [max_eq_left h2]; linarith [neg_le_abs (v - r)]
    · rw [min_eq_left h1, max_eq_right (by linarith)]; linarith [abs_nonneg (v - r)]
  · rcases le_total v R with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (-R) v with h2 | h2
      · rw [max_eq_right h2]; exact le_abs_self _
      · rw [max_eq_left h2]; linarith [abs_nonneg (v - r)]
    · rw [min_eq_left h1, max_eq_right (by linarith)]; linarith [le_abs_self (v - r)]

/-- **Theorem 3.6 (`box_muller_approx`)**: For any accuracy `ε > 0` and mistake measure `ζ > 0`,
there exists a pure ReLU neural network `Φ : ℝ² → ℝ²` with `poly(ln(1/ε), ln(1/ζ))` total nodes
and a measurable set `A ⊆ [0, 1]²` with 2D Lebesgue measure `< ζ` such that for every
`x ∈ [0, 1]² \ A`,
`|Φ(x)_0 - √(-2 ln (x 0)) cos (2π (x 1))| ≤ ε` and
`|Φ(x)_1 - √(-2 ln (x 0)) sin (2π (x 1))| ≤ ε`. -/
theorem box_muller_approx {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ (Φ : NeuralNetwork.ANN) (A : Set (EuclideanSpace ℝ (Fin 2))),
      A ⊆ unitCube 2 ∧ MeasurableSet A ∧ volume A < ENNReal.ofReal ζ ∧
      Φ.inDim = 2 ∧ Φ.outDim = 2 ∧
      (totalNodes Φ : ℝ) ≤
        10 ^ 20 * (Real.log (max (1 / ε) 2) + Real.log (max (1 / ζ) 2) + 4) ^ 14 ∧
      ∀ (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ unitCube 2 \ A →
          |Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin 2) ℝ x) 0 -
              Real.sqrt (-2 * Real.log (x 0)) * Real.cos (2 * Real.pi * x 1)| ≤ ε ∧
          |Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin 2) ℝ x) 1 -
              Real.sqrt (-2 * Real.log (x 0)) * Real.sin (2 * Real.pi * x 1)| ≤ ε := by
  -- 1. Choose radial truncation `[r₀, R_max]` so the excluded `x₁`-region
  --    `[0, δ₀) ∪ (exp(-r₀²/2), 1]` has measure `≤ ζ / 2`
  set δ₀ : ℝ := min (ζ / 4) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_le_ζ : δ₀ ≤ ζ / 4 := min_le_left _ _
  have hδ₀_le_q : δ₀ ≤ 1 / 4 := min_le_right _ _
  set R_max : ℝ := Real.sqrt (2 * Real.log (2 / δ₀))
  have hlog_ge2 : 2 ≤ Real.log (2 / δ₀) := by
    have h8 : (8 : ℝ) ≤ 2 / δ₀ := by rw [le_div_iff₀ hδ₀_pos]; linarith
    have hexp2 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (2 / δ₀) := Real.log_le_log (Real.exp_pos 2) (hexp2.trans h8)
  have hR_ge2 : 2 ≤ R_max := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hR_sq : R_max ^ 2 = 2 * Real.log (2 / δ₀) := Real.sq_sqrt (by linarith)
  have hexp_R : Real.exp (-(R_max ^ 2 / 2)) = δ₀ / 2 := by
    rw [hR_sq, show 2 * Real.log (2 / δ₀) / 2 = Real.log (2 / δ₀) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set r₀ : ℝ := min (1 / 2) (Real.sqrt (ζ / 2))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hr₀_lt_R : r₀ < R_max := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₀_sq_le : r₀ ^ 2 / 2 ≤ ζ / 4 := by
    have h1 : r₀ ≤ Real.sqrt (ζ / 2) := min_le_right _ _
    have h2 : r₀ ^ 2 ≤ Real.sqrt (ζ / 2) ^ 2 := pow_le_pow_left₀ hr₀_pos.le h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  -- 2. Approximate `r ↦ -exp (-r^2 / 2)` on `[r₀, R_max]` and invert via Lemma 3.2
  set m_rad : ℝ := r₀ * (δ₀ / 2)
  have hm_rad_pos : 0 < m_rad := by positivity
  set ε_rad : ℝ := min (ε / 4) 1
  have hε_rad_pos : 0 < ε_rad := lt_min (by positivity) zero_lt_one
  set ε_exp : ℝ := (ε_rad / 2) * m_rad
  have hε_exp_pos : 0 < ε_exp := by positivity
  obtain ⟨Φ_exp, hin_exp, hout_exp, hnodes_exp, herr_exp⟩ :=
    negExpHalfSq_approx (by linarith : 1 ≤ R_max) hε_exp_pos
  set t_rad : ℕ := Nat.ceil (Real.log (max (2 * R_max / ε_rad) 2) / Real.log 2)
  have hcont_h : ContinuousOn (fun r : ℝ ↦ -Real.exp (-(r ^ 2 / 2))) (Set.Icc r₀ R_max) :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 2 |>.neg)).neg.continuousOn
  have hderiv_h : ∀ r ∈ Set.Ioo r₀ R_max,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) (r * Real.exp (-(r ^ 2 / 2))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-r) r := by
      have := ((hasDerivAt_pow 2 r).div_const 2).neg; convert this using 1; ring
    have h2 := h1.exp.neg
    convert h2 using 1; ring
  have hlow_h : ∀ r ∈ Set.Ioo r₀ R_max, m_rad ≤ r * Real.exp (-(r ^ 2 / 2)) := by
    intro r hr
    have hr_sq : r ^ 2 ≤ R_max ^ 2 := by nlinarith [hr.1, hr.2]
    have hexp_ge : δ₀ / 2 ≤ Real.exp (-(r ^ 2 / 2)) := by
      rw [← hexp_R]; exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hr.1.le hexp_ge (by positivity) (by linarith [hr₀_pos, hr.1])
  obtain ⟨Ψ_rad0, B_neg, hB_sub, hB_meas, hB_diff, hΨ0_in, hΨ0_out, hΨ0_nodes, hΨ0_acc⟩ :=
    inverseapprox_of_deriv hr₀_lt_R hm_rad_pos hε_exp_pos.le (ζ := ζ / 4) (by positivity)
      hcont_h hderiv_h hlow_h Φ_exp hin_exp hout_exp
      (fun r hr ↦ herr_exp hin_exp hout_exp r (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)) t_rad
  -- Prepend negation `x₁ ↦ -x₁` and clamp output to `[-R_max, R_max]`
  let negANN : NeuralNetwork.ANN :=
    NeuralNetwork.ANN.matrixANN (Matrix.of fun (_ _ : Fin 1) ↦ (-1 : ℝ))
  let Ψ_rad1 : NeuralNetwork.ANN :=
    Ψ_rad0.comp negANN (by rw [hΨ0_in, NeuralNetwork.ANN.outDim_matrixANN])
  let Ψ_rad : NeuralNetwork.ANN :=
    (NeuralNetwork.ANN.clipRelu R_max).comp Ψ_rad1
      (by rw [NeuralNetwork.ANN.inDim_clipRelu, NeuralNetwork.ANN.outDim_comp, hΨ0_out])
  have hΨ_in : Ψ_rad.inDim = 1 := rfl
  have hΨ_out : Ψ_rad.outDim = 1 := NeuralNetwork.ANN.outDim_clipRelu R_max
  have hΨ_nodes : totalNodes Ψ_rad ≤ totalNodes Ψ_rad0 + 2 := by
    have hneg_hid : hiddenNodes negANN = 0 := by
      simp [negANN, hiddenNodes_def, NeuralNetwork.ANN.length_matrixANN]
    have hclip_hid : hiddenNodes (NeuralNetwork.ANN.clipRelu R_max) = 2 := by
      simp [hiddenNodes_def, NeuralNetwork.ANN.clipRelu, NeuralNetwork.ANN.clipReluChain]
    have hhid : hiddenNodes Ψ_rad = 2 + hiddenNodes Ψ_rad0 := by
      dsimp only [Ψ_rad, Ψ_rad1]
      rw [hiddenNodes_comp_eq, hiddenNodes_comp_eq, hclip_hid, hneg_hid, add_zero]
    rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
      totalNodes_eq_inDim_add_hiddenNodes_add_outDim, hΨ_in, hΨ_out, hΨ0_in, hΨ0_out, hhid]
    omega
  have hΨ_eval : ∀ x₁ : ℝ,
      realizeScalar Ψ_rad hΨ_in hΨ_out x₁ =
        max (-R_max) (min R_max (realizeScalar Ψ_rad0 hΨ0_in hΨ0_out (-x₁))) := fun x₁ ↦ by
    rw [realizeScalar_def, realizeScalar_def]
    have hΨ1_in : Ψ_rad1.inDim = 1 := by simp [Ψ_rad1, negANN]
    have hΨ1_out : Ψ_rad1.outDim = 1 := by simp [Ψ_rad1, hΨ0_out]
    have hc2 := congrFun (NeuralNetwork.ANN.realizeAt_comp (NeuralNetwork.ANN.clipRelu R_max)
      Ψ_rad1 (by rw [NeuralNetwork.ANN.inDim_clipRelu, hΨ1_out])
      NeuralNetwork.relu hΨ1_in hΨ1_out
      (NeuralNetwork.ANN.inDim_clipRelu R_max) (NeuralNetwork.ANN.outDim_clipRelu R_max)
      ![x₁]) 0
    have hc1 := NeuralNetwork.ANN.realizeAt_comp Ψ_rad0 negANN
      (by rw [hΨ0_in, NeuralNetwork.ANN.outDim_matrixANN]) NeuralNetwork.relu
      (NeuralNetwork.ANN.inDim_matrixANN _) (NeuralNetwork.ANN.outDim_matrixANN _)
      hΨ0_in hΨ0_out ![x₁]
    have hneg : negANN.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN _)
        (NeuralNetwork.ANN.outDim_matrixANN _) ![x₁] = ![-x₁] := by
      funext i; fin_cases i; simp [negANN, NeuralNetwork.ANN.realizeAt]
    rw [hneg] at hc1
    have hvec : Ψ_rad1.realizeAt NeuralNetwork.relu hΨ1_in hΨ1_out ![x₁] =
        ![Ψ_rad0.realizeAt NeuralNetwork.relu hΨ0_in hΨ0_out ![-x₁] 0] := by
      have hc1' : Ψ_rad1.realizeAt NeuralNetwork.relu hΨ1_in hΨ1_out ![x₁] =
          Ψ_rad0.realizeAt NeuralNetwork.relu hΨ0_in hΨ0_out ![-x₁] := by
        simpa only [Ψ_rad1] using hc1
      rw [hc1']; funext i; fin_cases i; rfl
    rw [hvec] at hc2
    have hsub : Ψ_rad.realizeAt NeuralNetwork.relu hΨ_in hΨ_out ![x₁] 0 =
        (NeuralNetwork.ANN.clipRelu R_max).realizeAt NeuralNetwork.relu
          (NeuralNetwork.ANN.inDim_clipRelu R_max) (NeuralNetwork.ANN.outDim_clipRelu R_max)
          ![Ψ_rad0.realizeAt NeuralNetwork.relu hΨ0_in hΨ0_out ![-x₁] 0] 0 := by
      simpa only [Ψ_rad] using hc2
    rw [hsub]
    exact NeuralNetwork.ANN.realizeAt_clipRelu (by linarith only [hR_ge2]) _
  -- 3. Approximate `cos(2π x₂)` and `sin(2π x₂)` to within `ε_trig := min (ε / (4 * R_max)) 1`
  set ε_trig : ℝ := min (ε / (4 * R_max)) 1
  have hε_trig_pos : 0 < ε_trig := lt_min (by positivity) zero_lt_one
  obtain ⟨Φ_cos, hin_cos, hout_cos, hnodes_cos, herr_cos⟩ := trigTwoPi_approx false hε_trig_pos
  obtain ⟨Φ_sin, hin_sin, hout_sin, hnodes_sin, herr_sin⟩ := trigTwoPi_approx true hε_trig_pos
  -- 4. Build multiplication networks `mulRelu B_mul m_mul` with `B_mul = R_max + 2`
  set B_mul : ℝ := R_max + 2
  have hB_mul_pos : 0 < B_mul := by linarith
  set m_mul : ℕ := Nat.ceil (Real.log (max (8 * B_mul ^ 2 / ε) 2) / Real.log 4)
  -- 5. Assemble the 2D → 2D network via `combineBoxMuller`
  obtain ⟨Φ, hΦ_in, hΦ_out, hΦ_nodes, hΦ_eval⟩ :=
    combineBoxMuller Ψ_rad Φ_cos Φ_sin hΨ_in hΨ_out hin_cos hout_cos hin_sin hout_sin B_mul m_mul
  -- 6. Define the 2D mistake set `A ⊆ [0, 1]²` and bound `volume A < ENNReal.ofReal ζ`
  set badNeg : Set ℝ := Set.Icc (-Real.exp (-(r₀ ^ 2 / 2))) (-Real.exp (-(R_max ^ 2 / 2))) \ B_neg
  let E₁ : Set ℝ :=
    Set.Iio δ₀ ∪ Set.Ioi (Real.exp (-(r₀ ^ 2 / 2))) ∪ (Neg.neg ⁻¹' badNeg)
  have hE₁_meas : MeasurableSet E₁ :=
    (measurableSet_Iio.union measurableSet_Ioi).union
      ((measurableSet_Icc.diff hB_meas).preimage measurable_neg)
  let A : Set (EuclideanSpace ℝ (Fin 2)) := unitCube 2 ∩ {x | x 0 ∈ E₁}
  have hA_sub : A ⊆ unitCube 2 := Set.inter_subset_left
  have hA_meas : MeasurableSet A :=
    (measurableSet_unitCube 2).inter
      (hE₁_meas.preimage ((continuous_apply (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).continuous).measurable)
  have hvol_E₁ : volume (E₁ ∩ Set.Icc (0 : ℝ) 1) < ENNReal.ofReal ζ := by
    have hsub : E₁ ∩ Set.Icc (0 : ℝ) 1 ⊆
        Set.Icc (0 : ℝ) δ₀ ∪ Set.Icc (Real.exp (-(r₀ ^ 2 / 2))) 1 ∪ (Neg.neg ⁻¹' badNeg) := by
      intro t ⟨ht, h0, h1⟩
      rcases ht with (ht1 | ht2) | ht3
      · exact Or.inl (Or.inl ⟨h0, ht1.le⟩)
      · exact Or.inl (Or.inr ⟨ht2.le, h1⟩)
      · exact Or.inr ht3
    have hv1 : volume (Set.Icc (0 : ℝ) δ₀) ≤ ENNReal.ofReal (ζ / 4) := by
      rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_le_ofReal hδ₀_le_ζ
    have hv2 : volume (Set.Icc (Real.exp (-(r₀ ^ 2 / 2))) 1) ≤ ENNReal.ofReal (ζ / 4) := by
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      have hexp : 1 - r₀ ^ 2 / 2 ≤ Real.exp (-(r₀ ^ 2 / 2)) := by
        linarith [Real.add_one_le_exp (-(r₀ ^ 2 / 2))]
      linarith
    have hv3 : volume (Neg.neg ⁻¹' badNeg) < ENNReal.ofReal (ζ / 4) := by
      have hpres := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [hpres.measure_preimage (measurableSet_Icc.diff hB_meas).nullMeasurableSet]
      exact hB_diff
    have hsum_le : volume (E₁ ∩ Set.Icc (0 : ℝ) 1) ≤
        ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) + volume (Neg.neg ⁻¹' badNeg) := by
      calc volume (E₁ ∩ Set.Icc (0 : ℝ) 1)
          ≤ volume (Set.Icc (0 : ℝ) δ₀ ∪ Set.Icc (Real.exp (-(r₀ ^ 2 / 2))) 1 ∪
              (Neg.neg ⁻¹' badNeg)) := measure_mono hsub
        _ ≤ volume (Set.Icc (0 : ℝ) δ₀ ∪ Set.Icc (Real.exp (-(r₀ ^ 2 / 2))) 1) +
              volume (Neg.neg ⁻¹' badNeg) := measure_union_le _ _
        _ ≤ volume (Set.Icc (0 : ℝ) δ₀) + volume (Set.Icc (Real.exp (-(r₀ ^ 2 / 2))) 1) +
              volume (Neg.neg ⁻¹' badNeg) := by gcongr; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) +
              volume (Neg.neg ⁻¹' badNeg) := by gcongr
    have hlt : ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) + volume (Neg.neg ⁻¹' badNeg) <
        ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) :=
      ENNReal.add_lt_add_left
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hv3
    have h34 : ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) + ENNReal.ofReal (ζ / 4) ≤
        ENNReal.ofReal ζ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt h34)
  have hA_vol : volume A < ENNReal.ofReal ζ := by
    let s : Fin 2 → Set ℝ := fun i ↦ if i = 0 then E₁ ∩ Set.Icc 0 1 else Set.Icc 0 1
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi s) = A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, s, A, mem_unitCube, Set.mem_inter_iff,
        Set.mem_ofPred_eq, MeasurableEquiv.coe_toLp_symm]
      constructor
      · intro h
        have h0 : x 0 ∈ E₁ ∧ x 0 ∈ Set.Icc 0 1 := by simpa using h 0
        have h1 : x 1 ∈ Set.Icc 0 1 := by simpa using h 1
        refine ⟨fun i ↦ by fin_cases i <;> [exact h0.2; exact h1], h0.1⟩
      · rintro ⟨hc, hx0⟩ i
        fin_cases i
        · simpa using And.intro hx0 (hc 0)
        · simpa using hc 1
    have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have hpi_meas : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.univ_pi fun i ↦ by
        fin_cases i
        · exact hE₁_meas.inter measurableSet_Icc
        · exact measurableSet_Icc
    rw [← hpre, hpres.measure_preimage hpi_meas.nullMeasurableSet, MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_two, s, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact hvol_E₁
  refine ⟨Φ, A, hA_sub, hA_meas, hA_vol, hΦ_in, hΦ_out,
    box_muller_nodes_bound hε hζ hnodes_exp hΨ0_nodes hΨ_nodes hnodes_cos hnodes_sin hΦ_nodes,
    ?_⟩
  · -- Pointwise coordinate accuracy on `[0, 1]² \ A`
    intro hin hout x ⟨hx_cube, hx_notA⟩
    have hx0_mem : x 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_unitCube.mp hx_cube) 0
    have hx1_mem : x 1 ∈ Set.Icc (0 : ℝ) 1 := (mem_unitCube.mp hx_cube) 1
    have hx0_notE : x 0 ∉ E₁ := fun h ↦ hx_notA ⟨hx_cube, h⟩
    have hx0_ge : δ₀ ≤ x 0 := le_of_not_gt fun h ↦ hx0_notE (Or.inl (Or.inl h))
    have hx0_le : x 0 ≤ Real.exp (-(r₀ ^ 2 / 2)) :=
      le_of_not_gt fun h ↦ hx0_notE (Or.inl (Or.inr h))
    have hx0_pos : 0 < x 0 := lt_of_lt_of_le hδ₀_pos hx0_ge
    have hneg_mem : -x 0 ∈ B_neg := by
      have hIcc : -x 0 ∈ Set.Icc (-Real.exp (-(r₀ ^ 2 / 2))) (-Real.exp (-(R_max ^ 2 / 2))) := by
        rw [hexp_R]
        exact ⟨by linarith, by linarith⟩
      by_contra hnot
      exact hx0_notE (Or.inr ⟨hIcc, hnot⟩)
    set r : ℝ := Real.sqrt (-2 * Real.log (x 0))
    have hlog_neg : Real.log (x 0) ≤ -(r₀ ^ 2 / 2) := by
      have := Real.log_le_log hx0_pos hx0_le
      rwa [Real.log_exp] at this
    have hlog_ge : -(R_max ^ 2 / 2) ≤ Real.log (x 0) := by
      have h1 : Real.exp (-(R_max ^ 2 / 2)) ≤ x 0 := by rw [hexp_R]; linarith
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hr_sq : r ^ 2 = -2 * Real.log (x 0) :=
      Real.sq_sqrt (by nlinarith only [hlog_neg, sq_nonneg r₀])
    have hr_mem : r ∈ Set.Icc r₀ R_max := by
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      constructor
      · have hsq : r₀ ^ 2 ≤ r ^ 2 := by rw [hr_sq]; linarith only [hlog_neg]
        nlinarith only [hsq, hr₀_pos, hr_nn]
      · have hsq : r ^ 2 ≤ R_max ^ 2 := by rw [hr_sq]; linarith only [hlog_ge]
        nlinarith only [hsq, hR_ge2, hr_nn]
    have hexp_r : -Real.exp (-(r ^ 2 / 2)) = -x 0 := by
      rw [hr_sq, show -(-2 * Real.log (x 0) / 2) = Real.log (x 0) by ring, Real.exp_log hx0_pos]
    -- Radial error `|r̃ - r| ≤ ε / 4` and `|r̃| ≤ R_max ≤ B_mul`
    set r_tilde : ℝ := realizeScalar Ψ_rad hΨ_in hΨ_out (x 0)
    have hr0_acc : |realizeScalar Ψ_rad0 hΨ0_in hΨ0_out (-x 0) - r| ≤ ε_rad := by
      have h1 := hΨ0_acc hΨ0_in hΨ0_out r hr_mem (hexp_r.symm ▸ hneg_mem)
      rw [hexp_r] at h1
      have h2t : 2 * R_max / ε_rad ≤ (2 : ℝ) ^ t_rad := by
        have hc : Real.log (max (2 * R_max / ε_rad) 2) / Real.log 2 ≤ (t_rad : ℝ) := Nat.le_ceil _
        have h2 : Real.log (max (2 * R_max / ε_rad) 2) ≤ (t_rad : ℝ) * Real.log 2 :=
          (div_le_iff₀ (Real.log_pos (by norm_num))).mp hc
        have h3 : max (2 * R_max / ε_rad) 2 ≤ Real.exp ((t_rad : ℝ) * Real.log 2) :=
          (Real.log_le_iff_le_exp (by positivity)).mp h2
        have hexp2 : Real.exp ((t_rad : ℝ) * Real.log 2) = (2 : ℝ) ^ t_rad := by
          rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
        exact (le_max_left _ _).trans (hexp2 ▸ h3)
      have hterm1 : (R_max - r₀) * (2⁻¹ : ℝ) ^ t_rad ≤ ε_rad / 2 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos two_pos t_rad)]
        have : 2 * R_max ≤ (2 : ℝ) ^ t_rad * ε_rad := (div_le_iff₀ hε_rad_pos).mp h2t
        linarith
      have hterm2 : ε_exp / m_rad = ε_rad / 2 := by dsimp only [ε_exp]; field_simp
      linarith
    have hr_acc : |r_tilde - r| ≤ ε / 4 := by
      have hclamp : |r_tilde - r| ≤ |realizeScalar Ψ_rad0 hΨ0_in hΨ0_out (-x 0) - r| := by
        dsimp only [r_tilde]
        rw [hΨ_eval (x 0)]
        exact abs_clamp_sub_le (by linarith [hr_mem.1, hr₀_pos, hR_ge2]) hr_mem.2
      exact hclamp.trans (hr0_acc.trans (min_le_left _ _))
    have hr_abs : |r_tilde| ≤ R_max := by
      dsimp only [r_tilde]; rw [hΨ_eval (x 0), abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    -- Multiplication error `≤ ε / 4`
    have hmul_err : 2 * B_mul ^ 2 * (4⁻¹ : ℝ) ^ (m_mul + 1) ≤ ε / 4 := by
      have h4m : 8 * B_mul ^ 2 / ε ≤ (4 : ℝ) ^ m_mul := by
        have hc : Real.log (max (8 * B_mul ^ 2 / ε) 2) / Real.log 4 ≤ (m_mul : ℝ) := Nat.le_ceil _
        have h2 : Real.log (max (8 * B_mul ^ 2 / ε) 2) ≤ (m_mul : ℝ) * Real.log 4 :=
          (div_le_iff₀ (Real.log_pos (by norm_num))).mp hc
        have h3 : max (8 * B_mul ^ 2 / ε) 2 ≤ Real.exp ((m_mul : ℝ) * Real.log 4) :=
          (Real.log_le_iff_le_exp (by positivity)).mp h2
        have hexp4 : Real.exp ((m_mul : ℝ) * Real.log 4) = (4 : ℝ) ^ m_mul := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
        exact (le_max_left _ _).trans (hexp4 ▸ h3)
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) (m_mul + 1))]
      have h1 : 8 * B_mul ^ 2 ≤ (4 : ℝ) ^ m_mul * ε := (div_le_iff₀ hε).mp h4m
      have hring : ε / 4 * ((4 : ℝ) ^ m_mul * 4) = (4 : ℝ) ^ m_mul * ε := by ring
      rw [pow_succ (4 : ℝ) m_mul]; linarith only [h1, hring, sq_nonneg B_mul]
    -- Helper combining radial, trig, and multiplication errors for a trig coordinate
    have hcomb : ∀ (c_tilde c : ℝ), |c| ≤ 1 → |c_tilde - c| ≤ ε_trig →
        |(NeuralNetwork.ANN.mulRelu B_mul m_mul).realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul) ![r_tilde, c_tilde] 0 - r * c| ≤ ε := by
      intro c_tilde c hc_bd hc_err
      have hc_abs : |c_tilde| ≤ B_mul := by
        have h1 : |c_tilde| ≤ |c_tilde - c| + |c| := by
          simpa [sub_add_cancel] using abs_add_le (c_tilde - c) c
        have h2 : ε_trig ≤ 1 := min_le_right _ _
        dsimp [B_mul]; linarith
      have hm := NeuralNetwork.ANN.abs_realizeAt_mulRelu_sub_le hB_mul_pos m_mul
        (hr_abs.trans (by dsimp [B_mul]; linarith)) hc_abs
      have hterm_c : |r_tilde * (c_tilde - c)| ≤ ε / 4 := by
        rw [abs_mul]
        have h1 : |r_tilde| * |c_tilde - c| ≤ R_max * (ε / (4 * R_max)) :=
          mul_le_mul hr_abs (hc_err.trans (min_le_left _ _)) (abs_nonneg _) (by linarith)
        have h2 : R_max * (ε / (4 * R_max)) = ε / 4 := by field_simp
        linarith
      have hterm_r : |(r_tilde - r) * c| ≤ ε / 4 := by
        rw [abs_mul]
        have h1 : |r_tilde - r| * |c| ≤ (ε / 4) * 1 :=
          mul_le_mul hr_acc hc_bd (abs_nonneg _) (by linarith)
        linarith
      have hsplit : (NeuralNetwork.ANN.mulRelu B_mul m_mul).realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul) ![r_tilde, c_tilde] 0 - r * c =
          ((NeuralNetwork.ANN.mulRelu B_mul m_mul).realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_mulRelu B_mul m_mul)
            (NeuralNetwork.ANN.outDim_mulRelu B_mul m_mul) ![r_tilde, c_tilde] 0 -
            r_tilde * c_tilde) + (r_tilde * (c_tilde - c) + (r_tilde - r) * c) := by ring
      rw [hsplit]
      calc |_ + _|
          ≤ |_ - r_tilde * c_tilde| + |r_tilde * (c_tilde - c) + (r_tilde - r) * c| :=
            abs_add_le _ _
        _ ≤ |_ - r_tilde * c_tilde| + (|r_tilde * (c_tilde - c)| + |(r_tilde - r) * c|) := by
            gcongr; exact abs_add_le _ _
        _ ≤ ε / 4 + (ε / 4 + ε / 4) := by linarith
        _ ≤ ε := by linarith
    have heq_vec : EuclideanSpace.equiv (Fin 2) ℝ x = ![x 0, x 1] := by
      funext i; fin_cases i <;> rfl
    rw [heq_vec]
    have ⟨heval0, heval1⟩ := hΦ_eval hin hout (x 0) (x 1)
    rw [heval0, heval1]
    exact ⟨hcomb _ _ (Real.abs_cos_le_one _)
        (by simpa using herr_cos hin_cos hout_cos (x 1) hx1_mem),
      hcomb _ _ (Real.abs_sin_le_one _)
        (by simpa using herr_sin hin_sin hout_sin (x 1) hx1_mem)⟩

end Papers.arxiv_1810_11158

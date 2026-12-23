/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Multivariable Affine Complexity of ReLU Networks (Section 2.2 & Appendix A.2)

This module formalizes the hyperplane orthant bound and the multivariable affine piece bound for
deep ReLU networks from Section 2.2 and Appendix A.2 of `arXiv:1810.11158v1`:

- **Lemma A.2** (`card_affineSignPatterns_le`, `hyperplane_orthants_le`): a `k`-dimensional affine
  subspace in `ℝ^m` (equivalently, `m` affine functionals on `ℝ^k`) intersects at most
  `∑ j ∈ Finset.range (k + 1), Nat.choose m j` orthants.
- **Lemma 2.1** (`multidimAffinePiece`, `multidimAffinePiece_hidden`): a ReLU network
  `f : ℝ^{n_0} → ℝ^d` with `L` layers and at most `N` total nodes (or `L` hidden layers and at most
  `N` hidden nodes) is piecewise affine with at most `(e * (N / (n_0 * L)) + e) ^ (n_0 * L)` convex
  pieces.
-/

public section

noncomputable section

open Set Finset Real
open scoped BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 1. Lemma A.2: Orthants Intersected by an Affine Subspace -/

/-- The orthant sign pattern `s(x) ∈ {false, true}^m` of an affine map `x ↦ A x + b` from `ℝ^k`
to `ℝ^m`, recording `0 < (A x + b)_i` in each coordinate. -/
def affineSignPattern {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ)
    (x : Fin k → ℝ) : Fin m → Bool :=
  fun i ↦ decide (0 < (A.mulVec x + b) i)

/-- The finite set of all orthant sign patterns realized by `x ↦ A x + b` as `x` ranges over
`ℝ^k`. -/
def affineSignPatterns {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ) :
    Finset (Fin m → Bool) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun s ↦ ∃ x : Fin k → ℝ, affineSignPattern A b x = s

lemma mem_affineSignPatterns {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {b : Fin m → ℝ}
    {s : Fin m → Bool} :
    s ∈ affineSignPatterns A b ↔ ∃ x : Fin k → ℝ, affineSignPattern A b x = s := by
  simp [affineSignPatterns]

private lemma sum_choose_succ_left (m k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), Nat.choose (m + 1) j =
      (∑ j ∈ Finset.range (k + 2), Nat.choose m j) +
      ∑ j ∈ Finset.range (k + 1), Nat.choose m j := by
  rw [Finset.sum_range_succ' (fun j ↦ Nat.choose (m + 1) j) (k + 1),
      Finset.sum_range_succ' (fun j ↦ Nat.choose m j) (k + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib]
  ring

private lemma convex_affineSignPattern_fiber {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ) (p : Fin m → Bool) :
    Convex ℝ {x : Fin k → ℝ | affineSignPattern A b x = p} := by
  intro x hx y hy a c ha hc hac
  change affineSignPattern A b (a • x + c • y) = p
  funext i
  have hlin : (A.mulVec (a • x + c • y) + b) i =
      a * (A.mulVec x + b) i + c * (A.mulVec y + b) i := by
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination -(b i) * hac
  have hxi : decide (0 < (A.mulVec x + b) i) = p i := congrFun hx i
  have hyi : decide (0 < (A.mulVec y + b) i) = p i := congrFun hy i
  simp only [affineSignPattern, hlin]
  cases hpi : p i with
  | false =>
    rw [hpi] at hxi hyi
    have hx' : (A.mulVec x + b) i ≤ 0 := by simpa using hxi
    have hy' : (A.mulVec y + b) i ≤ 0 := by simpa using hyi
    have hle : a * (A.mulVec x + b) i + c * (A.mulVec y + b) i ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx') (mul_nonpos_of_nonneg_of_nonpos hc hy')
    exact decide_eq_false (not_lt.mpr hle)
  | true =>
    rw [hpi] at hxi hyi
    have hx' : 0 < (A.mulVec x + b) i := by simpa using hxi
    have hy' : 0 < (A.mulVec y + b) i := by simpa using hyi
    have hpos : 0 < a * (A.mulVec x + b) i + c * (A.mulVec y + b) i := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hc1 : c = 1 := by linarith
        simpa [hc1] using hy'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hc hy'.le)
    exact decide_eq_true hpos

/-- **Lemma A.2** (affine-functional / Schläfli form): `m` affine functionals on `ℝ^k` realize at
most `∑ j = 0..k, C(m, j)` orthant sign patterns in `{false, true}^m`. -/
theorem card_affineSignPatterns_le :
    ∀ (m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ),
      (affineSignPatterns A b).card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose m j
  | 0, k, A, b => by
    have hcard : (affineSignPatterns A b).card ≤ Fintype.card (Fin 0 → Bool) :=
      Finset.card_le_univ _
    have hsum : ∑ j ∈ Finset.range (k + 1), Nat.choose 0 j = 1 := by
      rw [Finset.sum_range_succ']
      simp
    simpa [hsum] using hcard
  | m + 1, k, A, b => by
    classical
    let A' : Matrix (Fin m) (Fin k) ℝ := fun i ↦ A i.castSucc
    let b' : Fin m → ℝ := fun i ↦ b i.castSucc
    let a_last : Fin k → ℝ := A (Fin.last m)
    let b_last : ℝ := b (Fin.last m)
    let h_last : (Fin k → ℝ) → ℝ := fun x ↦ (A.mulVec x + b) (Fin.last m)
    let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun s i ↦ s i.castSucc
    let S := affineSignPatterns A b
    let S' := affineSignPatterns A' b'
    let S_split := S'.filter fun p ↦
      (∃ x₀, affineSignPattern A' b' x₀ = p ∧ h_last x₀ ≤ 0) ∧
      (∃ x₁, affineSignPattern A' b' x₁ = p ∧ 0 < h_last x₁)
    have hmaps : ∀ s ∈ S, proj s ∈ S' := by
      intro s hs
      rw [mem_affineSignPatterns] at hs ⊢
      obtain ⟨x, rfl⟩ := hs
      exact ⟨x, rfl⟩
    have hfib_le : ∀ p ∈ S',
        (S.filter (fun s ↦ proj s = p)).card ≤ 1 + if p ∈ S_split then 1 else 0 := by
      intro p hp
      let F := S.filter (fun s ↦ proj s = p)
      have hcard_le2 : F.card ≤ 2 := by
        have hinj : Set.InjOn (fun s : Fin (m + 1) → Bool ↦ s (Fin.last m)) (F : Set _) := by
          intro s₁ hs₁ s₂ hs₂ heq
          have hp₁ : proj s₁ = p := (Finset.mem_filter.mp hs₁).2
          have hp₂ : proj s₂ = p := (Finset.mem_filter.mp hs₂).2
          funext i
          refine Fin.lastCases heq (fun j ↦ ?_) i
          exact (congrFun hp₁ j).trans (congrFun hp₂ j).symm
        calc F.card = (F.image (fun s ↦ s (Fin.last m))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card Bool := Finset.card_le_univ _
          _ = 2 := by decide
      by_cases hps : p ∈ S_split
      · simp only [hps, ↓reduceIte]; exact hcard_le2
      · simp only [hps, ↓reduceIte, add_zero]
        refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
        have hs₁' := Finset.mem_filter.mp hs₁
        have hs₂' := Finset.mem_filter.mp hs₂
        obtain ⟨x₁, rfl⟩ := mem_affineSignPatterns.mp hs₁'.1
        obtain ⟨x₂, rfl⟩ := mem_affineSignPatterns.mp hs₂'.1
        have hp₁ : affineSignPattern A' b' x₁ = p := hs₁'.2
        have hp₂ : affineSignPattern A' b' x₂ = p := hs₂'.2
        funext i
        refine Fin.lastCases ?_ (fun j ↦ (congrFun hp₁ j).trans (congrFun hp₂ j).symm) i
        by_contra hne
        simp only [affineSignPattern] at hne
        have hsplit : p ∈ S_split := by
          rw [Finset.mem_filter]
          refine ⟨hp, ?_, ?_⟩
          · by_cases h1 : 0 < h_last x₁
            · have h2 : ¬ 0 < h_last x₂ := by
                intro h2
                apply hne
                dsimp only [h_last] at h1 h2
                rw [decide_eq_true h1, decide_eq_true h2]
              exact ⟨x₂, hp₂, not_lt.mp h2⟩
            · exact ⟨x₁, hp₁, not_lt.mp h1⟩
          · by_cases h1 : 0 < h_last x₁
            · exact ⟨x₁, hp₁, h1⟩
            · have h2 : 0 < h_last x₂ := by
                by_contra h2
                apply hne
                dsimp only [h_last] at h1 h2
                rw [decide_eq_false h1, decide_eq_false h2]
              exact ⟨x₂, hp₂, h2⟩
        exact hps hsplit
    have hcard_S : S.card ≤ S'.card + S_split.card := by
      have hdecomp : S.card = ∑ p ∈ S', (S.filter (fun s ↦ proj s = p)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hs ↦ ⟨proj s, hmaps s hs, hs, rfl⟩, fun ⟨_, _, hs, _⟩ ↦ hs⟩
        · intro p₁ _ p₂ _ hne
          exact Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
            hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
      calc S.card = ∑ p ∈ S', (S.filter (fun s ↦ proj s = p)).card := hdecomp
        _ ≤ ∑ p ∈ S', (1 + if p ∈ S_split then 1 else 0) := Finset.sum_le_sum hfib_le
        _ = S'.card + (S'.filter (· ∈ S_split)).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_boole]
            simp
        _ = S'.card + S_split.card := by
            congr 1
            have hsub : S_split ⊆ S' := Finset.filter_subset _ _
            rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have hmem_split : ∀ p, p ∈ S_split →
        p ∈ S' ∧ (∃ x₀, affineSignPattern A' b' x₀ = p ∧ h_last x₀ ≤ 0) ∧
          (∃ x₁, affineSignPattern A' b' x₁ = p ∧ 0 < h_last x₁) := by
      intro p hp
      exact Finset.mem_filter.mp hp
    have hIH₁ : S'.card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose m j :=
      card_affineSignPatterns_le m k A' b'
    change S.card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose (m + 1) j
    cases k with
    | zero =>
      have hempty : S_split = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨_, ⟨x₀, _, h0⟩, ⟨x₁, _, h1⟩⟩ := hmem_split p hp
        have heq : x₀ = x₁ := Subsingleton.elim x₀ x₁
        subst heq
        linarith
      have hsum0 : ∑ j ∈ Finset.range 1, Nat.choose (m + 1) j = 1 := by simp
      have hsum0' : ∑ j ∈ Finset.range 1, Nat.choose m j = 1 := by simp
      rw [hempty, Finset.card_empty, add_zero] at hcard_S
      rw [hsum0'] at hIH₁
      rw [hsum0]
      omega
    | succ k' =>
      by_cases ha0 : a_last = 0
      · have hempty : S_split = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨_, ⟨x₀, _, h0⟩, ⟨x₁, _, h1⟩⟩ := hmem_split p hp
          have ha_zero : ∀ j, A (Fin.last m) j = 0 := fun j ↦ congrFun ha0 j
          have heq0 : h_last x₀ = b_last := by
            simp [h_last, Matrix.mulVec, dotProduct, b_last, ha_zero]
          have heq1 : h_last x₁ = b_last := by
            simp [h_last, Matrix.mulVec, dotProduct, b_last, ha_zero]
          linarith
        rw [hempty, Finset.card_empty, add_zero] at hcard_S
        have hk2 : k' + 1 + 1 = k' + 2 := by omega
        rw [hk2] at hIH₁ ⊢
        rw [sum_choose_succ_left]
        omega
      · have hex_r : ∃ r : Fin (k' + 1), a_last r ≠ 0 := Function.ne_iff.mp ha0
        obtain ⟨r, hr⟩ := hex_r
        -- Affine parameterization `ψ(u) = M u + v` of the hyperplane `a_last ⬝ᵥ x + b_last = 0`
        let M : Matrix (Fin (k' + 1)) (Fin k') ℝ :=
          fun i j ↦
            if i = r then -(a_last (r.succAbove j) / a_last r)
            else if i = r.succAbove j then 1 else 0
        let v : Fin (k' + 1) → ℝ :=
          fun i ↦ if i = r then -(b_last / a_last r) else 0
        have hψ : ∀ x : Fin (k' + 1) → ℝ, h_last x = 0 →
            M.mulVec (r.removeNth x) + v = x := by
          intro x hx
          funext i
          by_cases hir : i = r
          · subst i
            have hsum_x : (∑ j : Fin k', a_last (r.succAbove j) * x (r.succAbove j)) +
                a_last r * x r = -b_last := by
              have h0 : (∑ idx : Fin (k' + 1), a_last idx * x idx) + b_last = 0 := by
                simpa [h_last, a_last, b_last, Matrix.mulVec, dotProduct] using hx
              have hsplit := Fin.sum_univ_succAbove (fun idx ↦ a_last idx * x idx) r
              linarith
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct, M, v, ↓reduceIte,
              Fin.removeNth_apply]
            have h1 : ∑ j : Fin k', -(a_last (r.succAbove j) / a_last r) * x (r.succAbove j) =
                -(∑ j : Fin k', a_last (r.succAbove j) * x (r.succAbove j)) / a_last r := by
              rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            rw [h1]
            have h2 : -(∑ j : Fin k', a_last (r.succAbove j) * x (r.succAbove j)) - b_last =
                a_last r * x r := by linarith
            calc -(∑ j : Fin k', a_last (r.succAbove j) * x (r.succAbove j)) / a_last r +
                  -(b_last / a_last r)
                = (-(∑ j : Fin k', a_last (r.succAbove j) * x (r.succAbove j)) - b_last) /
                    a_last r := by ring
              _ = (a_last r * x r) / a_last r := by rw [h2]
              _ = x r := mul_div_cancel_left₀ (x r) hr
          · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hir
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct, M, v, hir, ↓reduceIte, add_zero,
              Fin.removeNth_apply]
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hne
              have hne' : r.succAbove j₀ ≠ r.succAbove j :=
                fun h ↦ hne (r.succAbove_right_injective h).symm
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
        have hsub_split : S_split ⊆ affineSignPatterns (A' * M) (A'.mulVec v + b') := by
          intro p hp
          obtain ⟨_, ⟨x₀, hx₀, h0⟩, ⟨x₁, hx₁, h1⟩⟩ := hmem_split p hp
          set d := h_last x₁ - h_last x₀
          have hd : 0 < d := by linarith
          set t := -h_last x₀ / d
          have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
          have ht1 : t ≤ 1 := by
            rw [div_le_one hd]
            linarith
          set xstar := (1 - t) • x₀ + t • x₁
          have hxstar_p : affineSignPattern A' b' xstar = p := by
            have hconv := convex_affineSignPattern_fiber A' b' p
            exact hconv hx₀ hx₁ (by linarith) ht0 (by ring)
          have hxstar_zero : h_last xstar = 0 := by
            have hlin : h_last xstar = (1 - t) * h_last x₀ + t * h_last x₁ := by
              simp only [h_last, xstar, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
                Pi.smul_apply, smul_eq_mul]
              ring
            rw [hlin]
            have : (1 - t) * h_last x₀ + t * h_last x₁ = h_last x₀ + t * d := by ring
            rw [this, show t * d = -h_last x₀ from div_mul_cancel₀ _ hd.ne']
            ring
          rw [mem_affineSignPatterns]
          refine ⟨r.removeNth xstar, ?_⟩
          have hparam := hψ xstar hxstar_zero
          have hval : (A' * M).mulVec (r.removeNth xstar) + (A'.mulVec v + b') =
              A'.mulVec xstar + b' := by
            rw [← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, hparam]
          funext i
          have hci := congrFun hval i
          simpa [affineSignPattern, hci] using congrFun hxstar_p i
        have hIH₂ := card_affineSignPatterns_le m k' (A' * M) (A'.mulVec v + b')
        have hsplit_le : S_split.card ≤ ∑ j ∈ Finset.range (k' + 1), Nat.choose m j :=
          (Finset.card_le_card hsub_split).trans hIH₂
        have hk2 : k' + 1 + 1 = k' + 2 := by omega
        rw [hk2] at hIH₁ ⊢
        rw [sum_choose_succ_left]
        omega

/-- **Lemma A.2** (orthant formulation): the image of an affine map `x ↦ A x + b` from `ℝ^k` into
`ℝ^m` intersects at most `∑ j = 0..k, C(m, j)` orthants. -/
theorem hyperplane_orthants_le (m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ) :
    (affineSignPatterns A b).card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose m j :=
  card_affineSignPatterns_le m k A b

/-! ### 2. Lemma 2.1: Multivariable Affine Piece Bound for ReLU Networks -/

/-- Exact layer-by-layer inductive affine piece count for an `ANNChain` composed with an affine
input map on a convex subset `S ⊆ ℝ^{n₀}`. -/
private theorem annChain_piecewiseAffine_on_convex :
    ∀ {m n n₀ : ℕ} (c : NeuralNetwork.ANNChain m n)
      (S : Set (Fin n₀ → ℝ)) (_ : Convex ℝ S)
      (M : Matrix (Fin m) (Fin n₀) ℝ) (v : Fin m → ℝ),
      ∃ (k : ℕ)
        (_ : k ≤ ∏ i ∈ Finset.Ico 1 c.length,
          ∑ j ∈ Finset.range (n₀ + 1), Nat.choose (c.dimAt i) j)
        (pieces : Fin k → Set (Fin n₀ → ℝ)),
        (∀ i, Convex ℝ (pieces i)) ∧
        S ⊆ (⋃ i, pieces i) ∧
        ∀ i, ∃ (A : Matrix (Fin n) (Fin n₀) ℝ) (b : Fin n → ℝ),
          ∀ x ∈ pieces i, c.realize NeuralNetwork.relu (M.mulVec x + v) = A.mulVec x + b
  | m, n, n₀, NeuralNetwork.ANNChain.single L, S, hS, M, v => by
    refine ⟨1, by simp, fun _ ↦ S, fun _ ↦ hS, by rw [Set.iUnion_const], fun _ ↦ ?_⟩
    refine ⟨L.weight * M, L.weight.mulVec v + L.bias, fun x _ ↦ ?_⟩
    simp [NeuralNetwork.ANNChain.realize, NeuralNetwork.AffineLayer.eval,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  | m, n, n₀, NeuralNetwork.ANNChain.cons (k := h) head tail, S, hS, M, v => by
    classical
    let M' : Matrix (Fin h) (Fin n₀) ℝ := head.weight * M
    let v' : Fin h → ℝ := head.weight.mulVec v + head.bias
    let Pats := affineSignPatterns M' v'
    have hPats_card : Pats.card ≤ ∑ j ∈ Finset.range (n₀ + 1), Nat.choose h j :=
      card_affineSignPatterns_le h n₀ M' v'
    -- For each realized sign pattern `s`, `relu` acts affinely on `S ∩ fiber(s)`
    have hstep : ∀ s : Pats,
        ∃ (k_s : ℕ)
          (_ : k_s ≤ ∏ i ∈ Finset.Ico 1 tail.length,
            ∑ j ∈ Finset.range (n₀ + 1), Nat.choose (tail.dimAt i) j)
          (pieces_s : Fin k_s → Set (Fin n₀ → ℝ)),
          (∀ i, Convex ℝ (pieces_s i)) ∧
          (S ∩ {x | affineSignPattern M' v' x = s.1}) ⊆ (⋃ i, pieces_s i) ∧
          ∀ i, ∃ (A : Matrix (Fin n) (Fin n₀) ℝ) (b : Fin n → ℝ),
            ∀ x ∈ pieces_s i,
              (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu
                (M.mulVec x + v) = A.mulVec x + b := by
      intro s
      let M_s : Matrix (Fin h) (Fin n₀) ℝ := fun r c' ↦ if s.1 r then M' r c' else 0
      let v_s : Fin h → ℝ := fun r ↦ if s.1 r then v' r else 0
      let S_s := S ∩ {x | affineSignPattern M' v' x = s.1}
      have hS_s_conv : Convex ℝ S_s := hS.inter (convex_affineSignPattern_fiber M' v' s.1)
      obtain ⟨k_s, hk_s, pieces_s, hconv_s, hcov_s, haff_s⟩ :=
        annChain_piecewiseAffine_on_convex tail S_s hS_s_conv M_s v_s
      refine ⟨k_s, hk_s, fun i ↦ pieces_s i ∩ S_s,
        fun i ↦ (hconv_s i).inter hS_s_conv, ?_, fun i ↦ ?_⟩
      · intro x hx
        have hmem := hcov_s hx
        rw [Set.mem_iUnion] at hmem ⊢
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, hi, hx⟩
      · obtain ⟨A, b, hAb⟩ := haff_s i
        refine ⟨A, b, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
        have hpat : affineSignPattern M' v' x = s.1 := hx2.2
        have hact : NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval (M.mulVec x + v)) =
            M_s.mulVec x + v_s := by
          funext r
          have hpre : head.eval (M.mulVec x + v) r = (M'.mulVec x + v') r := by
            simp [NeuralNetwork.AffineLayer.eval, M', v', Matrix.mulVec_add,
              Matrix.mulVec_mulVec, add_assoc]
          have hsr : decide (0 < (M'.mulVec x + v') r) = s.1 r := congrFun hpat r
          simp only [NeuralNetwork.multidimAct, hpre, NeuralNetwork.relu, M_s, v_s,
            Pi.add_apply, Matrix.mulVec, dotProduct]
          cases hbr : s.1 r with
          | false =>
            rw [hbr] at hsr
            have hle : (M'.mulVec x + v') r ≤ 0 := by simpa using hsr
            have hle' : (∑ j : Fin n₀, M' r j * x j) + v' r ≤ 0 := by
              simpa [Matrix.mulVec, dotProduct] using hle
            simp [max_eq_right hle']
          | true =>
            rw [hbr] at hsr
            have hpos : 0 < (M'.mulVec x + v') r := by simpa using hsr
            have hpos' : 0 < (∑ j : Fin n₀, M' r j * x j) + v' r := by
              simpa [Matrix.mulVec, dotProduct] using hpos
            simp [max_eq_left hpos'.le]
        rw [NeuralNetwork.ANNChain.realize, hact]
        exact hAb x hx1
    choose k_s hk_s pieces_s hconv_s hcov_s haff_s using hstep
    -- Reindex the disjoint union `Σ s : Pats, Fin (k_s s)` by `Fin K`
    let K := ∑ s : Pats, k_s s
    let e : (Σ s : Pats, Fin (k_s s)) ≃ Fin K :=
      (Fintype.equivFin (Σ s : Pats, Fin (k_s s))).trans (finCongr (by simp [K]))
    have hK_le : K ≤ ∏ i ∈ Finset.Ico 1 (NeuralNetwork.ANNChain.cons head tail).length,
        ∑ j ∈ Finset.range (n₀ + 1),
          Nat.choose ((NeuralNetwork.ANNChain.cons head tail).dimAt i) j := by
      set B := ∏ i ∈ Finset.Ico 1 tail.length,
        ∑ j ∈ Finset.range (n₀ + 1), Nat.choose (tail.dimAt i) j
      have hprod_eq : ∏ i ∈ Finset.Ico 1 (NeuralNetwork.ANNChain.cons head tail).length,
          ∑ j ∈ Finset.range (n₀ + 1),
            Nat.choose ((NeuralNetwork.ANNChain.cons head tail).dimAt i) j =
          (∑ j ∈ Finset.range (n₀ + 1), Nat.choose h j) * B := by
        have hlen : (NeuralNetwork.ANNChain.cons head tail).length = tail.length + 1 := rfl
        rw [hlen]
        have h1 : 1 ≤ tail.length := tail.one_le_length
        have hico : Finset.Ico 1 (tail.length + 1) =
            insert 1 ((Finset.Ico 1 tail.length).image (· + 1)) := by
          ext i
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨hi1, hi2⟩
            rcases hi1.eq_or_lt with rfl | hlt
            · left; rfl
            · right; exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
        rw [hico, Finset.prod_insert (by simp),
          Finset.prod_image (by intro a _ b _ h; dsimp at h; omega)]
        rfl
      rw [hprod_eq]
      calc K = ∑ s : Pats, k_s s := rfl
        _ ≤ ∑ _s : Pats, B := Finset.sum_le_sum fun s _ ↦ hk_s s
        _ = Pats.card * B := by simp
        _ ≤ (∑ j ∈ Finset.range (n₀ + 1), Nat.choose h j) * B :=
            Nat.mul_le_mul_right B hPats_card
    refine ⟨K, hK_le, fun idx ↦ pieces_s (e.symm idx).1 (e.symm idx).2,
      fun idx ↦ hconv_s (e.symm idx).1 (e.symm idx).2, ?_,
      fun idx ↦ haff_s (e.symm idx).1 (e.symm idx).2⟩
    intro x hx
    have hmem_pat : affineSignPattern M' v' x ∈ Pats :=
      mem_affineSignPatterns.mpr ⟨x, rfl⟩
    let s : Pats := ⟨affineSignPattern M' v' x, hmem_pat⟩
    have hx_sub : x ∈ S ∩ {y | affineSignPattern M' v' y = s.1} := ⟨hx, rfl⟩
    have hmem_u := hcov_s s hx_sub
    rw [Set.mem_iUnion] at hmem_u ⊢
    obtain ⟨j, hj⟩ := hmem_u
    refine ⟨e ⟨s, j⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hj

/-- Exact combinatorial upper bound on the number of convex affine pieces of a ReLU network `Φ`:
`N_A(Φ) ≤ ∏_{i=1}^{L-1} ∑_{j=0}^{n_0} C(n_i, j)`. -/
theorem isPiecewiseAffine_ann_exact (Φ : NeuralNetwork.ANN) :
    IsPiecewiseAffine (Φ.realize NeuralNetwork.relu)
      (∏ i ∈ Finset.Ico 1 Φ.length,
        ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt i) j) := by
  obtain ⟨k, hk, pieces, hconv, hcov, haff⟩ :=
    annChain_piecewiseAffine_on_convex Φ.chain Set.univ convex_univ
      (1 : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ) 0
  refine ⟨k, hk, pieces, hconv, Set.eq_univ_of_univ_subset hcov, fun i ↦ ?_⟩
  obtain ⟨A, b, hAb⟩ := haff i
  exact ⟨A, b, fun x hx ↦ by simpa [NeuralNetwork.ANN.realize] using hAb x hx⟩

/-! ### 3. Analytic Upper Bound `(e * N / (n₀ * L) + e) ^ (n₀ * L)` -/

private lemma sum_choose_le_choose_add (a k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose a j ≤ Nat.choose (a + k) k := by
  rw [Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Nat.choose a i * Nat.choose k j) k]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpos : 1 ≤ Nat.choose k (k - j) := Nat.choose_pos (Nat.sub_le k j)
  simpa using Nat.mul_le_mul_left (Nat.choose a j) hpos

private lemma choose_le_pow_div_factorial (m k : ℕ) :
    (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by
  have hnat : Nat.choose m k * k.factorial ≤ m ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hpos]
  exact_mod_cast hnat

private lemma sum_choose_le_exp_pow (a n₀ : ℕ) (hn₀ : 0 < n₀) :
    (∑ j ∈ Finset.range (n₀ + 1), Nat.choose a j : ℝ) ≤
      (Real.exp 1 * ((a : ℝ) / n₀ + 1)) ^ n₀ := by
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have h1 : (∑ j ∈ Finset.range (n₀ + 1), Nat.choose a j : ℝ) ≤ (Nat.choose (a + n₀) n₀ : ℝ) := by
    exact_mod_cast sum_choose_le_choose_add a n₀
  have h2 : (Nat.choose (a + n₀) n₀ : ℝ) ≤ ((a + n₀ : ℕ) : ℝ) ^ n₀ / (n₀.factorial : ℝ) :=
    choose_le_pow_div_factorial (a + n₀) n₀
  have h3 : (n₀ : ℝ) ^ n₀ / (n₀.factorial : ℝ) ≤ Real.exp n₀ :=
    Real.pow_div_factorial_le_exp (n₀ : ℝ) (Nat.cast_nonneg n₀) n₀
  have hexp : Real.exp (n₀ : ℝ) = (Real.exp 1) ^ n₀ := by
    rw [← Real.exp_nat_mul, mul_one]
  have hfac : (1 : ℝ) / (n₀.factorial : ℝ) ≤ (Real.exp 1 / n₀) ^ n₀ := by
    rw [div_pow, le_div_iff₀ (pow_pos hn₀_pos n₀)]
    calc (1 : ℝ) / (n₀.factorial : ℝ) * (n₀ : ℝ) ^ n₀
        = (n₀ : ℝ) ^ n₀ / (n₀.factorial : ℝ) := by ring
      _ ≤ (Real.exp 1) ^ n₀ := hexp ▸ h3
  calc (∑ j ∈ Finset.range (n₀ + 1), Nat.choose a j : ℝ)
      ≤ ((a + n₀ : ℕ) : ℝ) ^ n₀ * (1 / (n₀.factorial : ℝ)) := by
          have := h1.trans h2; linarith [show ((a + n₀ : ℕ) : ℝ) ^ n₀ / (n₀.factorial : ℝ) =
            ((a + n₀ : ℕ) : ℝ) ^ n₀ * (1 / (n₀.factorial : ℝ)) by ring]
    _ ≤ ((a + n₀ : ℕ) : ℝ) ^ n₀ * (Real.exp 1 / n₀) ^ n₀ :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (((a + n₀ : ℕ) : ℝ) * (Real.exp 1 / n₀)) ^ n₀ := (mul_pow _ _ n₀).symm
    _ = (Real.exp 1 * ((a : ℝ) / n₀ + 1)) ^ n₀ := by
        congr 1
        push_cast
        field_simp

private lemma prod_le_arith_mean_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hcard_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) f hw hw_sum hf
  have h1 : (∏ i ∈ s, f i ^ (s.card : ℝ)⁻¹) ^ s.card ≤
      (∑ i ∈ s, (s.card : ℝ)⁻¹ * f i) ^ s.card :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _) hamgm s.card
  have hprod : (∏ i ∈ s, f i ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi), inv_mul_cancel₀ hcard_pos.ne',
      Real.rpow_one]
  have hsum : ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i = (∑ i ∈ s, f i) / s.card := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rwa [hprod, hsum] at h1

/-- Analytic bound converting the exact layer product into `(e * (N / (n₀ * L)) + e) ^ (n₀ * L)`. -/
theorem prod_sum_choose_le_exp_bound {L n₀ N : ℕ} (hL : 0 < L) (hn₀ : 0 < n₀)
    (widths : Fin L → ℕ) (hsum : (∑ i : Fin L, widths i) ≤ N) :
    (∏ i : Fin L, ∑ j ∈ Finset.range (n₀ + 1), Nat.choose (widths i) j : ℝ) ≤
      (Real.exp 1 * ((N : ℝ) / (n₀ * L)) + Real.exp 1) ^ (n₀ * L) := by
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let g : Fin L → ℝ := fun i ↦ Real.exp 1 * ((widths i : ℝ) / n₀ + 1)
  have hg_nn : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 ≤ g i := fun i _ ↦ by
    dsimp [g]; positivity
  have hstep1 : (∏ i : Fin L, ∑ j ∈ Finset.range (n₀ + 1), Nat.choose (widths i) j : ℝ) ≤
      (∏ i : Fin L, g i) ^ n₀ := by
    rw [← Finset.prod_pow]
    gcongr with i _
    exact sum_choose_le_exp_pow (widths i) n₀ hn₀
  have hstep2 : ∏ i : Fin L, g i ≤ ((∑ i : Fin L, g i) / L) ^ L := by
    simpa using prod_le_arith_mean_pow Finset.univ g hne hg_nn
  have hsum_g : (∑ i : Fin L, g i) / L ≤ Real.exp 1 * ((N : ℝ) / (n₀ * L)) + Real.exp 1 := by
    have hsum_le : (∑ i : Fin L, (widths i : ℝ)) ≤ N := by exact_mod_cast hsum
    have hexp_eq : (∑ i : Fin L, g i) / L =
        Real.exp 1 * ((∑ i : Fin L, (widths i : ℝ)) / (n₀ * L)) + Real.exp 1 := by
      simp only [g, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
      field_simp
    rw [hexp_eq]
    have hdiv : (∑ i : Fin L, (widths i : ℝ)) / (n₀ * L) ≤ (N : ℝ) / (n₀ * L) :=
      div_le_div_of_nonneg_right hsum_le (by positivity)
    nlinarith [Real.exp_pos 1]
  have hstep3 : ((∑ i : Fin L, g i) / L) ^ L ≤
      (Real.exp 1 * ((N : ℝ) / (n₀ * L)) + Real.exp 1) ^ L :=
    pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg hg_nn) hL_pos.le) hsum_g L
  calc (∏ i : Fin L, ∑ j ∈ Finset.range (n₀ + 1), Nat.choose (widths i) j : ℝ)
      ≤ (∏ i : Fin L, g i) ^ n₀ := hstep1
    _ ≤ (((∑ i : Fin L, g i) / L) ^ L) ^ n₀ :=
        pow_le_pow_left₀ (Finset.prod_nonneg hg_nn) hstep2 n₀
    _ ≤ ((Real.exp 1 * ((N : ℝ) / (n₀ * L)) + Real.exp 1) ^ L) ^ n₀ :=
        pow_le_pow_left₀ (pow_nonneg (div_nonneg (Finset.sum_nonneg hg_nn) hL_pos.le) L) hstep3 n₀
    _ = (Real.exp 1 * ((N : ℝ) / (n₀ * L)) + Real.exp 1) ^ (n₀ * L) := by
        rw [← pow_mul, mul_comm L n₀]

/-- **Lemma 2.1 (`MultidimAffinePiece`)**: A ReLU neural network `Φ : ℝ^{n₀} → ℝ^d` with
`n₀ = Φ.inDim ≥ 1`, `L = Φ.length ≥ 1` layers, and `totalNodes Φ ≤ N` is piecewise affine with
`N_A` convex pieces satisfying `N_A ≤ (e * (N / (n₀ * L)) + e) ^ (n₀ * L)`. -/
theorem multidimAffinePiece (Φ : NeuralNetwork.ANN) {N : ℕ}
    (hn₀ : 0 < Φ.inDim) (hN : totalNodes Φ ≤ N) :
    ∃ N_A : ℕ, IsPiecewiseAffine (Φ.realize NeuralNetwork.relu) N_A ∧
      (N_A : ℝ) ≤ (Real.exp 1 * ((N : ℝ) / (Φ.inDim * Φ.length)) + Real.exp 1) ^
        (Φ.inDim * Φ.length) := by
  let N_A := ∏ i ∈ Finset.Ico 1 Φ.length,
    ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt i) j
  refine ⟨N_A, isPiecewiseAffine_ann_exact Φ, ?_⟩
  let widths : Fin Φ.length → ℕ := fun i ↦ if i.val = 0 then 0 else Φ.dimAt i.val
  have hsum_w : (∑ i : Fin Φ.length, widths i) ≤ N := by
    have hle_hid : ∑ i : Fin Φ.length, widths i = hiddenNodes Φ := by
      rw [hiddenNodes_def]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i = 0 then 0 else Φ.dimAt i) Φ.length]
      have hlen : 1 ≤ Φ.length := Φ.one_le_length
      have hsplit : Finset.range Φ.length = insert 0 (Finset.Ico 1 Φ.length) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      simp [show i ≠ 0 by omega]
    exact hle_hid.le.trans ((hiddenNodes_le_totalNodes Φ).trans hN)
  have hNA_eq : (N_A : ℝ) =
      ∏ i : Fin Φ.length, ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (widths i) j := by
    have hnat : N_A = ∏ i : Fin Φ.length,
        ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (widths i) j := by
      rw [Fin.prod_univ_eq_prod_range
        (fun i ↦ ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (if i = 0 then 0 else Φ.dimAt i) j)
        Φ.length]
      have hlen : 1 ≤ Φ.length := Φ.one_le_length
      have hsplit : Finset.range Φ.length = insert 0 (Finset.Ico 1 Φ.length) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have hzero : ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose 0 j = 1 := by
        rw [Finset.sum_range_succ']; simp
      simp only [↓reduceIte, hzero, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      simp [show i ≠ 0 by omega]
    exact_mod_cast hnat
  rw [hNA_eq]
  push_cast
  exact prod_sum_choose_le_exp_bound Φ.one_le_length hn₀ widths hsum_w

/-- Hidden-layer version of **Lemma 2.1**: for a ReLU network with `L = Φ.hiddenLength ≥ 1` hidden
layers and `hiddenNodes Φ ≤ N`, `N_A ≤ (e * (N / (n₀ * L)) + e) ^ (n₀ * L)`. -/
theorem multidimAffinePiece_hidden (Φ : NeuralNetwork.ANN) {N : ℕ}
    (hn₀ : 0 < Φ.inDim) (hL : 0 < Φ.hiddenLength) (hN : hiddenNodes Φ ≤ N) :
    ∃ N_A : ℕ, IsPiecewiseAffine (Φ.realize NeuralNetwork.relu) N_A ∧
      (N_A : ℝ) ≤ (Real.exp 1 * ((N : ℝ) / (Φ.inDim * Φ.hiddenLength)) + Real.exp 1) ^
        (Φ.inDim * Φ.hiddenLength) := by
  let N_A := ∏ i ∈ Finset.Ico 1 Φ.length,
    ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt i) j
  refine ⟨N_A, isPiecewiseAffine_ann_exact Φ, ?_⟩
  let widths : Fin Φ.hiddenLength → ℕ := fun i ↦ Φ.dimAt (i.val + 1)
  have hlen : Φ.length = Φ.hiddenLength + 1 := by
    have := Φ.one_le_length; rw [NeuralNetwork.ANN.hiddenLength_def]; omega
  have hico : Finset.Ico 1 Φ.length = (Finset.range Φ.hiddenLength).image (· + 1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have hsum_w : (∑ i : Fin Φ.hiddenLength, widths i) ≤ N := by
    have heq : ∑ i : Fin Φ.hiddenLength, widths i = hiddenNodes Φ := by
      rw [hiddenNodes_def]
      rw [hico, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega),
        ← Fin.sum_univ_eq_sum_range (fun i ↦ Φ.dimAt (i + 1)) Φ.hiddenLength]
    exact heq.le.trans hN
  have hNA_eq : (N_A : ℝ) =
      ∏ i : Fin Φ.hiddenLength, ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (widths i) j := by
    have hnat : N_A = ∏ i : Fin Φ.hiddenLength,
        ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (widths i) j := by
      dsimp only [N_A, widths]
      rw [hico, Finset.prod_image (by intro a _ b _ h; dsimp at h; omega),
        ← Fin.prod_univ_eq_prod_range
          (fun i ↦ ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt (i + 1)) j)
          Φ.hiddenLength]
    exact_mod_cast hnat
  rw [hNA_eq]
  push_cast
  exact prod_sum_choose_le_exp_bound hL hn₀ widths hsum_w

/-- Euclidean-space version of **Lemma 2.1** for `realizeEuclid Φ`. -/
theorem multidimAffinePiece_euclid (Φ : NeuralNetwork.ANN) {N : ℕ}
    (hn₀ : 0 < Φ.inDim) (hN : totalNodes Φ ≤ N) :
    ∃ N_A : ℕ, IsPiecewiseAffineEuclid (realizeEuclid Φ) N_A ∧
      (N_A : ℝ) ≤ (Real.exp 1 * ((N : ℝ) / (Φ.inDim * Φ.length)) + Real.exp 1) ^
        (Φ.inDim * Φ.length) := by
  obtain ⟨N_A, hpa, hbd⟩ := multidimAffinePiece Φ hn₀ hN
  refine ⟨N_A, ?_, hbd⟩
  have heq : (fun x ↦ (realizeEuclid Φ ((EuclideanSpace.equiv (Fin Φ.inDim) ℝ).symm x)).ofLp) =
      Φ.realize NeuralNetwork.relu := by
    funext x
    rw [realizeEuclid_def]
    rfl
  rw [IsPiecewiseAffineEuclid, heq]
  exact hpa

/-- Univariate exponential bound on `N_A(Φ)` in terms of total nodes `N` alone:
for `Φ : ℝ → ℝ` with `totalNodes Φ ≤ N`, `N_A(Φ) ≤ exp N`. -/
theorem univariate_affinePieces_le_exp (Φ : NeuralNetwork.ANN) {N : ℕ}
    (hin : Φ.inDim = 1) (hN : totalNodes Φ ≤ N) :
    ∃ N_A : ℕ, IsPiecewiseAffine (Φ.realize NeuralNetwork.relu) N_A ∧
      (N_A : ℝ) ≤ Real.exp (N : ℝ) := by
  let N_A := ∏ i ∈ Finset.Ico 1 Φ.length,
    ∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt i) j
  refine ⟨N_A, isPiecewiseAffine_ann_exact Φ, ?_⟩
  have hterm : ∀ i ∈ Finset.Ico 1 Φ.length,
      (∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt i) j : ℝ) ≤
        Real.exp (Φ.dimAt i : ℝ) := by
    intro i _
    rw [hin]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    linarith [Real.add_one_le_exp (Φ.dimAt i : ℝ)]
  calc (N_A : ℝ)
      = ∏ i ∈ Finset.Ico 1 Φ.length,
          (∑ j ∈ Finset.range (Φ.inDim + 1), Nat.choose (Φ.dimAt i) j : ℝ) := by
          dsimp [N_A]; push_cast; rfl
    _ ≤ ∏ i ∈ Finset.Ico 1 Φ.length, Real.exp (Φ.dimAt i : ℝ) := by
        gcongr with i hi
        exact hterm i hi
    _ = Real.exp (∑ i ∈ Finset.Ico 1 Φ.length, (Φ.dimAt i : ℝ)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (hiddenNodes Φ : ℝ) := by
        rw [hiddenNodes_def]; simp
    _ ≤ Real.exp (N : ℝ) := by
        apply Real.exp_le_exp.mpr
        exact_mod_cast (hiddenNodes_le_totalNodes Φ).trans hN

end Papers.arxiv_1810_11158

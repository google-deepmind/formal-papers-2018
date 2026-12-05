module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_09290.KrawtchoukAndEntropy
public import Papers.arxiv_1812_09290.LovaszTheta

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.InformationTheory.Coding.CoveringRate

/-!
# Orthogonal Rank and Schrijver Theta Bounds for `G_K` (Appendix E)

This module formalizes Appendix E of Briët, Buhrman, Leung, Piovesan, and Speelman,
*Round elimination in exact communication complexity* (`arXiv:1812.09290`), establishing:

## Main results

* `Papers.arxiv_1812_09290.hasOrthogonalRep_of_nonneg_boolPoly`: the nonnegative-coefficient
  multilinear polynomial criterion for orthonormal representations of `H(n, d)` and `G_K`.
* `Papers.arxiv_1812_09290.orthogonalRank_gkGraph_le` (`prop:uppxi`):
  `ξ(G_K) ≤ 2 ^ (H(1 / 4) * n + 1)` for every even `n ≥ 2` (together with the sharper coloring
  bound `ξ(G_K) ≤ 2 ^ (n / 2 + 1)`).
* `Papers.arxiv_1812_09290.kleitman_boundary_counterexample`: refutation of the stated `r = n / 2`
  boundary case of `thm:kleitman` at `n = 2, r = 1` (`A = {0, 1}^2` has diameter `2` and size
  `4 > 3`).
* `Papers.arxiv_1812_09290.kleitman_diameter_bound` (`thm:kleitman`, sharp repair `2 * r < n`):
  Kleitman's binary diametric theorem `|A| ≤ ∑_{k=0}^r n.choose k ≤ 2 ^ (n * H(r / n))` for every
  `A ⊆ {0, 1}^n` of Hamming diameter at most `2 * r < n`.
* `Papers.arxiv_1812_09290.orthogonalRank_gkGraph_linear_lower` (`prop:lowxi`):
  `ξ(G_K) ≥ ((1 - H(1 / 4)) / log₂ 25) * n` for every even `n ≥ 2`.
* `Papers.arxiv_1812_09290.schrijverTheta_compl_gkGraph_le` (`prop:thetaG_{k}`):
  `ϑ'(G_Kᶜ) ≤ 2 * n` for every positive even `n`.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix MeasureTheory
open scoped ENNReal

/-! ### 1. Polynomial Criterion and Upper Bound on `ξ(G_K)` (`prop:uppxi`) -/

section UpperBoundGK

/-- Nonnegative-coefficient multilinear polynomial criterion (Appendix E, L1526–1547):
if `P(z) = ∑_S α_S ∏_{k ∈ S} z_k` has `α_S ≥ 0`, `∑_S α_S > 0`, and vanishes whenever `z ∈ {-1,1}^n`
has `hammingDist x y` coordinates equal to `-1` for an edge `(x, y)` of `G`, then `ξ(G)` is at
most the number of nonzero monomials of `P`. -/
theorem hasOrthogonalRep_of_nonneg_boolPoly {n : ℕ} (G : SimpleGraph (Fin n → Bool))
    (α : Finset (Fin n) → ℝ) (hnn : ∀ S, 0 ≤ α S) (hpos : 0 < ∑ S, α S)
    (hvanish : ∀ x y : Fin n → Bool, G.Adj x y →
      ∑ S : Finset (Fin n), α S * ∏ k ∈ S, (if xor (x k) (y k) then (-1 : ℝ) else 1) = 0) :
    orthogonalRank G ≤ (Finset.univ.filter fun S : Finset (Fin n) ↦ α S ≠ 0).card := by
  classical
  set supp := Finset.univ.filter fun S : Finset (Fin n) ↦ α S ≠ 0
  let e : supp ≃ Fin supp.card := Fintype.equivFinOfCardEq (Fintype.card_coe supp)
  let c : ℝ := Real.sqrt (∑ S, α S)
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  let φ : (Fin n → Bool) → EuclideanSpace ℂ (Fin supp.card) := fun x ↦
    WithLp.toLp 2 fun i ↦
      let S := (e.symm i).1
      (((Real.sqrt (α S) / c : ℝ) * ∏ k ∈ S, (if x k then (-1 : ℝ) else 1)) : ℂ)
  have hinner : ∀ x y : Fin n → Bool, inner ℂ (φ x) (φ y) =
      (((∑ S : Finset (Fin n), α S * ∏ k ∈ S, (if xor (x k) (y k) then (-1 : ℝ) else 1)) /
        (∑ S : Finset (Fin n), α S) : ℝ) : ℂ) := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp e]
    simp only [φ, Equiv.symm_apply_apply, Pi.star_apply]
    have hprod_sign : ∀ (S : Finset (Fin n)),
        (∏ k ∈ S, if y k then (-1 : ℝ) else 1) * (∏ k ∈ S, if x k then (-1 : ℝ) else 1) =
        ∏ k ∈ S, if xor (x k) (y k) then (-1 : ℝ) else 1 := fun S ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by cases x k <;> cases y k <;> norm_num
    have hterm : ∀ S : supp,
        (((Real.sqrt (α S.1) / c : ℝ) * ∏ k ∈ S.1, if y k then (-1 : ℝ) else 1) : ℂ) *
        star (((Real.sqrt (α S.1) / c : ℝ) * ∏ k ∈ S.1, if x k then (-1 : ℝ) else 1) : ℂ) =
        (((α S.1 * ∏ k ∈ S.1, if xor (x k) (y k) then (-1 : ℝ) else 1) /
          (∑ T : Finset (Fin n), α T) : ℝ) : ℂ) := fun S ↦ by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hsq1 : Real.sqrt (α S.1) * Real.sqrt (α S.1) = α S.1 := Real.mul_self_sqrt (hnn S.1)
      have hsq2 : c * c = ∑ T : Finset (Fin n), α T := Real.mul_self_sqrt hpos.le
      calc
        Real.sqrt (α S.1) / c * (∏ k ∈ S.1, if y k then (-1 : ℝ) else 1) *
            ((∏ k ∈ S.1, if x k then (-1 : ℝ) else 1) * (Real.sqrt (α S.1) / c))
            = (Real.sqrt (α S.1) * Real.sqrt (α S.1)) / (c * c) *
                ((∏ k ∈ S.1, if y k then (-1 : ℝ) else 1) *
                  (∏ k ∈ S.1, if x k then (-1 : ℝ) else 1)) := by ring
        _ = α S.1 / (∑ T, α T) * ∏ k ∈ S.1, if xor (x k) (y k) then (-1 : ℝ) else 1 := by
              rw [hsq1, hsq2, hprod_sign]
        _ = (α S.1 * ∏ k ∈ S.1, if xor (x k) (y k) then (-1 : ℝ) else 1) / ∑ T, α T := by ring
    simp_rw [hterm, ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div,
      Finset.sum_coe_sort supp (fun S ↦ α S * ∏ k ∈ S, if xor (x k) (y k) then (-1 : ℝ) else 1)]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h0 : α S = 0 <;> simp [h0]
  refine orthogonalRank_le_of_hasOrthogonalRep ⟨φ, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hsq : ((‖φ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hL : ((‖φ x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (φ x) (φ x) := by
        simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
      rw [hL, hinner x x]
      have h1 : ∀ S : Finset (Fin n), (∏ k ∈ S, if xor (x k) (x k) then (-1 : ℝ) else 1) = 1 :=
        fun S ↦ Finset.prod_eq_one fun k _ ↦ by cases x k <;> simp
      simp_rw [h1, mul_one, div_self hpos.ne', Complex.ofReal_one]
    have hsqR : ‖φ x‖ ^ 2 = 1 := Complex.ofReal_injective hsq
    nlinarith [norm_nonneg (φ x)]
  · rw [hinner x y, hvanish x y hxy, zero_div, Complex.ofReal_zero]

/-- Direct coloring upper bound on `gkGraph n`: projecting onto the first `n - n / 2 + 1`
coordinates gives a proper `2 ^ (n - n / 2 + 1)`-coloring of `gkGraph n`, hence
`ξ(G_K) ≤ 2 ^ (n / 2 + 1)` for all even `n ≥ 2`. -/
theorem orthogonalRank_gkGraph_le_two_pow_half {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    orthogonalRank (gkGraph n) ≤ 2 ^ (n / 2 + 1) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 1 ≤ m := by omega
  have hlen : m + 1 ≤ m + m := by omega
  let e : (Fin (m + 1) → Bool) ≃ Fin (2 ^ (m + 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  let C : (gkGraph (m + m)).Coloring (Fin (2 ^ (m + 1))) :=
    SimpleGraph.Coloring.mk (fun x ↦ e (fun i ↦ x ⟨i.val, by omega⟩)) fun {x y} hxy hEq ↦ by
      have hpref : ∀ i : Fin (m + 1), x ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩ :=
        fun i ↦ congrFun (e.injective hEq) i
      have hsub : (Finset.univ.filter fun j : Fin (m + m) ↦ x j ≠ y j) ⊆
          Finset.univ.filter fun j : Fin (m + m) ↦ m + 1 ≤ j.val := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        exact hj.2 (hpref ⟨j.val, by omega⟩)
      have hcard_le : hammingDist x y ≤
          (Finset.univ.filter fun j : Fin (m + m) ↦ m + 1 ≤ j.val).card :=
        Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun j : Fin (m + m) ↦ m + 1 ≤ j.val).card = m - 1 := by
        have hbij : (Finset.univ.filter fun j : Fin (m + m) ↦ m + 1 ≤ j.val).card =
            (Finset.Ico (m + 1) (m + m)).card :=
          Finset.card_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]; omega
      have hge := hxy.2
      omega
  have hle := orthogonalRank_le_of_hasOrthogonalRep (HasOrthogonalRep.of_coloring C)
  simpa [show (m + m) / 2 = m by omega] using hle

/-- **Proposition (`prop:uppxi`)**: for every even `n ≥ 2`,
`ξ(G_K) ≤ 2 ^ (H(1 / 4) * n + 1)`. -/
theorem orthogonalRank_gkGraph_le {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (orthogonalRank (gkGraph n) : ℝ) ≤ (2 : ℝ) ^ (binEntropyBits (1 / 4) * (n : ℝ) + 1) := by
  have hhalf : (orthogonalRank (gkGraph n) : ℝ) ≤ (2 : ℝ) ^ ((n / 2 + 1 : ℕ) : ℝ) := by
    have h := orthogonalRank_gkGraph_le_two_pow_half hn hn2
    rw [Real.rpow_natCast]; exact_mod_cast h
  refine hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hH : (3 / 4 : ℝ) ≤ binEntropyBits (1 / 4) := by
    have := one_sub_sq_le_binEntropyBits (p := 1 / 4) (by norm_num) (by norm_num)
    linarith
  obtain ⟨m, rfl⟩ := hn
  have hm_eq : ((m + m) / 2 + 1 : ℕ) = m + 1 := by omega
  rw [hm_eq]; push_cast; nlinarith

end UpperBoundGK

/-! ### 2. Kleitman's Binary Diametric Theorem (`thm:kleitman`: Counterexample & Sharp Proof) -/

section KleitmanTheorem

/-- **Case-1 counterexample to the stated `r ≤ n / 2` boundary of `thm:kleitman`**:
at `n = 2` and `r = 1` (`r ≤ n / 2`), `A = {0, 1}^2` has Hamming diameter `2 = 2 * r` and
cardinality `4 > 3 = ∑_{k=0}^1 2.choose k`. -/
theorem kleitman_boundary_counterexample :
    ∃ (n r : ℕ) (A : Finset (Fin n → Bool)),
      0 < r ∧ 0 < n ∧ r ≤ n / 2 ∧
      (∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * r) ∧
      (∃ x ∈ A, ∃ y ∈ A, hammingDist x y = 2 * r) ∧
      ∑ k ∈ Finset.range (r + 1), n.choose k < A.card := by
  refine ⟨2, 1, Finset.univ, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro x _ y _
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
  · refine ⟨fun _ ↦ false, Finset.mem_univ _, fun _ ↦ true, Finset.mem_univ _, ?_⟩
    decide
  · decide

/-- Kleitman's exact diametric bound `K(n, d)` for `d < n`:
`∑_{k=0}^{d/2} n.choose k` for even `d`, and `2 * ∑_{k=0}^{d/2} (n - 1).choose k` for odd `d`. -/
def kleitmanBound (n d : ℕ) : ℕ :=
  if d % 2 = 0 then ∑ k ∈ Finset.range (d / 2 + 1), n.choose k
  else 2 * ∑ k ∈ Finset.range (d / 2 + 1), (n - 1).choose k

private theorem kleitmanBound_zero (n : ℕ) : kleitmanBound n 0 = 1 := by
  simp [kleitmanBound]

private theorem kleitmanBound_one (n : ℕ) : kleitmanBound n 1 = 2 := by
  simp [kleitmanBound]

private theorem kleitmanBound_pred {n : ℕ} (hn : 1 ≤ n) :
    kleitmanBound n (n - 1) = 2 ^ (n - 1) := by
  have hhalf_sum : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1), (2 * r + 1).choose k = 2 ^ (2 * r) := by
    intro r
    have htot : ∑ k ∈ Finset.range (2 * r + 2), (2 * r + 1).choose k = 2 ^ (2 * r + 1) :=
      Nat.sum_range_choose (2 * r + 1)
    have hsplit : ∑ k ∈ Finset.range (2 * r + 2), (2 * r + 1).choose k =
        (∑ k ∈ Finset.range (r + 1), (2 * r + 1).choose k) +
        (∑ k ∈ Finset.Ico (r + 1) (2 * r + 2), (2 * r + 1).choose k) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ 2 * r + 2)]
    have hsymm : ∑ k ∈ Finset.Ico (r + 1) (2 * r + 2), (2 * r + 1).choose k =
        ∑ k ∈ Finset.range (r + 1), (2 * r + 1).choose k := by
      refine Finset.sum_bij (fun k _ ↦ 2 * r + 1 - k)
        (fun k hk ↦ Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
        (fun j hj ↦ ⟨2 * r + 1 - j, Finset.mem_Ico.mpr (by
          have := Finset.mem_range.mp hj; omega), by
          have := Finset.mem_range.mp hj; omega⟩)
        (fun k hk ↦ (Nat.choose_symm (by have := Finset.mem_Ico.mp hk; omega)).symm)
    rw [hsymm] at hsplit
    rw [pow_succ] at htot
    omega
  unfold kleitmanBound
  split_ifs with heven
  · obtain ⟨r, hr⟩ : ∃ r, n = 2 * r + 1 := ⟨(n - 1) / 2, by omega⟩
    subst hr
    simpa [show (2 * r + 1 - 1) / 2 = r by omega] using hhalf_sum r
  · obtain ⟨r, hr⟩ : ∃ r, n = 2 * r + 2 := ⟨(n - 1) / 2, by omega⟩
    subst hr
    have h1 := hhalf_sum r
    rw [show 2 * r + 2 - 1 = 2 * r + 1 by omega, show (2 * r + 1) / 2 = r by omega, h1,
      pow_succ']

private theorem kleitmanBound_pascal {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    kleitmanBound (n - 1) d + kleitmanBound (n - 1) (d - 2) = kleitmanBound n d := by
  have hsum_pascal : ∀ (m r : ℕ), 1 ≤ m → 1 ≤ r →
      (∑ k ∈ Finset.range (r + 1), (m - 1).choose k) +
      (∑ k ∈ Finset.range r, (m - 1).choose k) = ∑ k ∈ Finset.range (r + 1), m.choose k := by
    intro m r hm hr
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_sub_one, Finset.sum_range_succ',
      Finset.sum_range_succ' (f := fun k ↦ (m' + 1).choose k)]
    simp only [Nat.choose_zero_right]
    rw [show (∑ k ∈ Finset.range r, m'.choose (k + 1)) + 1 + ∑ k ∈ Finset.range r, m'.choose k =
        (∑ k ∈ Finset.range r, (m'.choose k + m'.choose (k + 1))) + 1 by
      rw [Finset.sum_add_distrib]; ring]
    congr 1
  unfold kleitmanBound
  have hmod : (d - 2) % 2 = d % 2 := by omega
  have hdiv : (d - 2) / 2 + 1 = d / 2 := by omega
  rw [hmod, hdiv]
  split_ifs
  · exact hsum_pascal n (d / 2) (by omega) (by omega)
  · have h := hsum_pascal (n - 1) (d / 2) (by omega) (by omega)
    rw [← mul_add, h]

/-- Kleitman down-compression in coordinate `i` on a set family `F ⊆ 2^{Fin n}`. -/
private def downCompress {n : ℕ} (i : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image fun S ↦ if i ∈ S ∧ S.erase i ∉ F then S.erase i else S

private theorem card_downCompress {n : ℕ} (i : Fin n) (F : Finset (Finset (Fin n))) :
    (downCompress i F).card = F.card := by
  classical
  refine Finset.card_image_of_injOn fun S hS T hT hEq ↦ ?_
  split_ifs at hEq with h1 h2 h2
  · have := congrArg (insert i) hEq
    rwa [Finset.insert_erase h1.1, Finset.insert_erase h2.1] at this
  · exfalso; exact h1.2 (hEq ▸ hT)
  · exfalso; exact h2.2 (hEq.symm ▸ hS)
  · exact hEq

private theorem downCompress_diam_le {n d : ℕ} (i : Fin n) {F : Finset (Finset (Fin n))}
    (hdiam : ∀ S ∈ F, ∀ T ∈ F, (symmDiff S T).card ≤ d) :
    ∀ S' ∈ downCompress i F, ∀ T' ∈ downCompress i F, (symmDiff S' T').card ≤ d := by
  classical
  intro S' hS' T' hT'
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
  split_ifs with h1 h2 h2
  · have hsub : symmDiff (S.erase i) (T.erase i) = symmDiff S T := by
      ext k; simp only [Finset.mem_symmDiff, Finset.mem_erase]
      by_cases hk : k = i
      · subst hk; simp [h1.1, h2.1]
      · simp [hk]
    rw [hsub]; exact hdiam S hS T hT
  · by_cases hiT : i ∈ T
    · have hTe : T.erase i ∈ F := by
        by_contra hnot; exact h2 ⟨hiT, hnot⟩
      have hEq : symmDiff (S.erase i) T = symmDiff S (T.erase i) := by
        ext k; simp only [Finset.mem_symmDiff, Finset.mem_erase]
        by_cases hk : k = i
        · subst hk; simp [h1.1, hiT]
        · simp [hk]
      rw [hEq]; exact hdiam S hS (T.erase i) hTe
    · have hsub : symmDiff (S.erase i) T ⊆ symmDiff S T := by
        intro k hk; simp only [Finset.mem_symmDiff, Finset.mem_erase] at hk ⊢
        rcases hk with ⟨⟨_, hkS⟩, hkT⟩ | ⟨hkT, hkS⟩
        · exact Or.inl ⟨hkS, hkT⟩
        · exact Or.inr ⟨hkT, fun h ↦ hkS ⟨fun hki ↦ hiT (hki ▸ hkT), h⟩⟩
      exact (Finset.card_le_card hsub).trans (hdiam S hS T hT)
  · by_cases hiS : i ∈ S
    · have hSe : S.erase i ∈ F := by
        by_contra hnot; exact h1 ⟨hiS, hnot⟩
      have hEq : symmDiff S (T.erase i) = symmDiff (S.erase i) T := by
        ext k; simp only [Finset.mem_symmDiff, Finset.mem_erase]
        by_cases hk : k = i
        · subst hk; simp [hiS, h2.1]
        · simp [hk]
      rw [hEq]; exact hdiam (S.erase i) hSe T hT
    · have hsub : symmDiff S (T.erase i) ⊆ symmDiff S T := by
        intro k hk; simp only [Finset.mem_symmDiff, Finset.mem_erase] at hk ⊢
        rcases hk with ⟨hkS, hkT⟩ | ⟨⟨_, hkT⟩, hkS⟩
        · exact Or.inl ⟨hkS, fun h ↦ hkT ⟨fun hki ↦ hiS (hki ▸ hkS), h⟩⟩
        · exact Or.inr ⟨hkT, hkS⟩
      exact (Finset.card_le_card hsub).trans (hdiam S hS T hT)
  · exact hdiam S hS T hT

/-- Left-shifting `S_{i, j}` (`i < j`) on a set family `F ⊆ 2^{Fin n}`. -/
private def leftShift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image fun S ↦ if j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ F then insert i (S.erase j) else S

private theorem card_leftShift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (leftShift i j F).card = F.card := by
  classical
  refine Finset.card_image_of_injOn fun S hS T hT hEq ↦ ?_
  split_ifs at hEq with h1 h2 h2
  · have h1' : (insert i (S.erase j)).erase i = S.erase j :=
      Finset.erase_insert (by simp [h1.2.1])
    have h2' : (insert i (T.erase j)).erase i = T.erase j :=
      Finset.erase_insert (by simp [h2.2.1])
    have he := congrArg (fun A ↦ insert j (A.erase i)) hEq
    rw [h1', h2', Finset.insert_erase h1.1, Finset.insert_erase h2.1] at he
    exact he
  · exfalso; exact h1.2.2 (hEq ▸ hT)
  · exfalso; exact h2.2.2 (hEq.symm ▸ hS)
  · exact hEq

private theorem leftShift_union_le {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hU : ∀ S ∈ F, ∀ T ∈ F, (S ∪ T).card ≤ d) :
    ∀ S' ∈ leftShift i j F, ∀ T' ∈ leftShift i j F, (S' ∪ T').card ≤ d := by
  classical
  intro S' hS' T' hT'
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
  have hshift_card : ∀ A : Finset (Fin n), j ∈ A → i ∉ A →
      (insert i (A.erase j)).card = A.card := fun A hj hi ↦ by
    rw [Finset.card_insert_of_notMem (by simp [hi]), Finset.card_erase_of_mem hj]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  split_ifs with h1 h2 h2
  · have hEq : insert i (S.erase j) ∪ insert i (T.erase j) = insert i ((S ∪ T).erase j) := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
    rw [hEq, hshift_card (S ∪ T) (Finset.mem_union_left _ h1.1) (by simp [h1.2.1, h2.2.1])]
    exact hU S hS T hT
  · by_cases hiT : i ∈ T
    · have hsub : insert i (S.erase j) ∪ T ⊆ S ∪ T := by
        intro k hk
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hk ⊢
        rcases hk with (rfl | ⟨_, hkS⟩) | hkT
        · exact Or.inr hiT
        · exact Or.inl hkS
        · exact Or.inr hkT
      exact (Finset.card_le_card hsub).trans (hU S hS T hT)
    · by_cases hjT : j ∈ T
      · have hTshift : insert i (T.erase j) ∈ F := by
          by_contra hnot; exact h2 ⟨hjT, hiT, hnot⟩
        have hEq : insert i (S.erase j) ∪ T = S ∪ insert i (T.erase j) := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hki : k = i <;> by_cases hkj : k = j
          · exact absurd (hki.symm.trans hkj) hij
          · subst hki; simp
          · subst hkj; simp [h1.1, hjT]
          · simp [hki, hkj]
        rw [hEq]; exact hU S hS _ hTshift
      · have hEq : insert i (S.erase j) ∪ T = insert i ((S ∪ T).erase j) := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hki : k = i <;> by_cases hkj : k = j
          · exact absurd (hki.symm.trans hkj) hij
          · subst hki; simp
          · subst hkj; simp [hjT, hij.symm]
          · simp [hki, hkj]
        rw [hEq, hshift_card (S ∪ T) (Finset.mem_union_left _ h1.1) (by simp [h1.2.1, hiT])]
        exact hU S hS T hT
  · by_cases hiS : i ∈ S
    · have hsub : S ∪ insert i (T.erase j) ⊆ S ∪ T := by
        intro k hk
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hk ⊢
        rcases hk with hkS | (rfl | ⟨_, hkT⟩)
        · exact Or.inl hkS
        · exact Or.inl hiS
        · exact Or.inr hkT
      exact (Finset.card_le_card hsub).trans (hU S hS T hT)
    · by_cases hjS : j ∈ S
      · have hSshift : insert i (S.erase j) ∈ F := by
          by_contra hnot; exact h1 ⟨hjS, hiS, hnot⟩
        have hEq : S ∪ insert i (T.erase j) = insert i (S.erase j) ∪ T := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hki : k = i <;> by_cases hkj : k = j
          · exact absurd (hki.symm.trans hkj) hij
          · subst hki; simp
          · subst hkj; simp [hjS, h2.1]
          · simp [hki, hkj]
        rw [hEq]; exact hU _ hSshift T hT
      · have hEq : S ∪ insert i (T.erase j) = insert i ((S ∪ T).erase j) := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hki : k = i <;> by_cases hkj : k = j
          · exact absurd (hki.symm.trans hkj) hij
          · subst hki; simp
          · subst hkj; simp [hjS, hij.symm]
          · simp [hki, hkj]
        rw [hEq, hshift_card (S ∪ T) (Finset.mem_union_right _ h2.1) (by simp [hiS, h2.2.1])]
        exact hU S hS T hT
  · exact hU S hS T hT

/-- Union-bounded families of subsets of `Fin n` satisfy `|F| ≤ kleitmanBound n d` for `d < n`. -/
private theorem card_le_kleitmanBound_of_union : ∀ (n d : ℕ), d < n →
    ∀ F : Finset (Finset (Fin n)),
      (∀ S ∈ F, ∀ T ∈ F, (S ∪ T).card ≤ d) → F.card ≤ kleitmanBound n d := by
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd F hU
    rcases d with _ | _ | d'
    · -- `d = 0`: every `S ∈ F` is `∅`, so `|F| ≤ 1`.
      rw [kleitmanBound_zero]
      have hsub : F ⊆ {∅} := fun S hS ↦ by
        rw [Finset.mem_singleton]
        have h0 := hU S hS S hS
        rw [Finset.union_idempotent] at h0
        exact Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
      exact (Finset.card_le_card hsub).trans (by simp)
    · -- `d = 1`: `|S ∪ T| ≤ 1` forces `F ⊆ {∅, {i₀}}` for some `i₀`, so `|F| ≤ 2`.
      rw [kleitmanBound_one]
      by_cases hex : ∃ S ∈ F, S.Nonempty
      · obtain ⟨S₀, hS₀, i₀, hi₀⟩ := hex
        have hsub : F ⊆ {∅, {i₀}} := fun S hS ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
          · exact Or.inl rfl
          · right
            have hle := hU S hS S₀ hS₀
            have hmem : ∀ x ∈ S, x = i₀ := fun x hx ↦ by
              by_contra hne
              have hpair : ({x, i₀} : Finset (Fin (n + 1))) ⊆ S ∪ S₀ := by
                intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact Finset.mem_union_left _ hx
                · exact Finset.mem_union_right _ hi₀
              have hc := Finset.card_le_card hpair
              rw [Finset.card_pair hne] at hc; omega
            ext x; simp only [Finset.mem_singleton]
            exact ⟨hmem x, fun h ↦ h ▸ (hmem j hj ▸ hj)⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · push Not at hex
        have hsub : F ⊆ {∅} := fun S hS ↦ Finset.mem_singleton.mpr (hex S hS)
        exact (Finset.card_le_card hsub).trans (by simp)
    · -- `d = d' + 2`:
      by_cases htop : d' + 2 = n
      · -- `d = n = (n + 1) - 1`: complement pairing `S ↦ univ \ S` gives `|F| ≤ 2^n`.
        rw [htop]
        have hpred := kleitmanBound_pred (n := n + 1) (by omega)
        rw [Nat.succ_sub_one] at hpred
        rw [hpred]
        let comp (S : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) := Finset.univ \ S
        have hcomp_inj : Function.Injective comp := fun A B h ↦ by
          ext k
          have hk := congrArg (k ∈ ·) h
          simp only [comp, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
          exact not_iff_not.mp hk.to_iff
        have hdisj : Disjoint F (F.image comp) := by
          rw [Finset.disjoint_left]
          intro S hS hSc
          obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hSc
          have hle := hU S hS T hT
          have huniv : S ∪ T = Finset.univ := by
            rw [← hTeq]; ext k; simp [comp]
          rw [huniv] at hle
          simp at hle; omega
        have hcard_union : (F ∪ F.image comp).card ≤ 2 ^ (n + 1) := by
          have := Finset.card_le_univ (F ∪ F.image comp)
          simpa [Fintype.card_fin] using this
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective F hcomp_inj, pow_succ] at hcard_union
        omega
      · -- `2 ≤ d < n`: pick a minimal-weight family of the same cardinality (left-shifted!).
        have hd_lt : d' + 2 < n := by omega
        have hn1 : 1 ≤ n := by omega
        let weight (G : Finset (Finset (Fin (n + 1)))) : ℕ :=
          ∑ S ∈ G, ∑ k ∈ S, k.val
        let cands := (Finset.univ : Finset (Finset (Finset (Fin (n + 1))))).filter
          fun G ↦ G.card = F.card ∧ ∀ S ∈ G, ∀ T ∈ G, (S ∪ T).card ≤ d' + 2
        have hcands_ne : cands.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hU⟩⟩
        obtain ⟨G, hG_mem, hG_min⟩ := Finset.exists_min_image cands weight hcands_ne
        have hG_card : G.card = F.card := (Finset.mem_filter.mp hG_mem).2.1
        have hG_U : ∀ S ∈ G, ∀ T ∈ G, (S ∪ T).card ≤ d' + 2 := (Finset.mem_filter.mp hG_mem).2.2
        have hG_shifted : ∀ (i j : Fin (n + 1)), i.val < j.val →
            ∀ S ∈ G, j ∈ S → i ∉ S → insert i (S.erase j) ∈ G := by
          intro i j hij S hS hj hi
          by_contra hnot
          have hne : i ≠ j := fun h ↦ by subst h; omega
          let G' := leftShift i j G
          have hG'_mem : G' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (card_leftShift i j G).trans hG_card, leftShift_union_le hne hG_U⟩
          have hwt_lt : weight G' < weight G := by
            let f : Finset (Fin (n + 1)) → Finset (Fin (n + 1)) := fun A ↦
              if j ∈ A ∧ i ∉ A ∧ insert i (A.erase j) ∉ G then insert i (A.erase j) else A
            have hG'_eq : G' = G.image f := rfl
            have hinj : Set.InjOn f G := by
              intro A hA B hB hEq
              have hcard := card_leftShift i j G
              exact (Finset.card_image_iff.mp hcard) hA hB hEq
            rw [show weight G' = ∑ A ∈ G, ∑ k ∈ f A, k.val by
              dsimp only [weight]; rw [hG'_eq, Finset.sum_image hinj]]
            refine Finset.sum_lt_sum (fun A hA ↦ ?_) ⟨S, hS, ?_⟩
            · dsimp only [f]
              split_ifs with hA'
              · rw [Finset.sum_insert (by simp [hA'.2.1])]
                have hA_eq := Finset.add_sum_erase A (fun k : Fin (n + 1) ↦ k.val) hA'.1
                omega
              · exact le_rfl
            · dsimp only [f]
              simp only [hj, hi, hnot, and_self, not_false_eq_true, ↓reduceIte]
              rw [Finset.sum_insert (by simp [hi])]
              have hS_eq := Finset.add_sum_erase S (fun k : Fin (n + 1) ↦ k.val) hj
              omega
          exact not_lt.mpr (hG_min G' hG'_mem) hwt_lt
        -- Split `G` on the last coordinate `Fin.last n`:
        let last : Fin (n + 1) := Fin.last n
        let proj (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
          (Finset.univ : Finset (Fin n)).filter fun k ↦ k.castSucc ∈ S
        let G₀ : Finset (Finset (Fin n)) := (G.filter (fun S ↦ last ∉ S)).image proj
        let G₁ : Finset (Finset (Fin n)) := (G.filter (fun S ↦ last ∈ S)).image proj
        have hproj_inj₀ : Set.InjOn proj (G.filter (fun S ↦ last ∉ S)) := by
          intro A hA B hB hEq
          have hAl : last ∉ A := (Finset.mem_filter.mp hA).2
          have hBl : last ∉ B := (Finset.mem_filter.mp hB).2
          ext x
          refine Fin.lastCases (by simp [last, hAl, hBl]) (fun k ↦ ?_) x
          have := congrArg (k ∈ ·) hEq
          simpa [proj] using this
        have hproj_inj₁ : Set.InjOn proj (G.filter (fun S ↦ last ∈ S)) := by
          intro A hA B hB hEq
          have hAl : last ∈ A := (Finset.mem_filter.mp hA).2
          have hBl : last ∈ B := (Finset.mem_filter.mp hB).2
          ext x
          refine Fin.lastCases (by simp [last, hAl, hBl]) (fun k ↦ ?_) x
          have := congrArg (k ∈ ·) hEq
          simpa [proj] using this
        have hcard_split : G.card = G₀.card + G₁.card := by
          rw [Finset.card_image_of_injOn hproj_inj₀, Finset.card_image_of_injOn hproj_inj₁]
          conv_rhs => rw [add_comm]
          exact (Finset.card_filter_add_card_filter_not (s := G) (fun S ↦ last ∈ S)).symm
        have hproj_card : ∀ S : Finset (Fin (n + 1)),
            (proj S).card = if last ∈ S then S.card - 1 else S.card := fun S ↦ by
          have hbij : (proj S).card = (S.erase last).card := by
            refine Finset.card_bij (fun k _ ↦ k.castSucc)
              (fun k hk ↦ Finset.mem_erase.mpr
                ⟨Fin.castSucc_ne_last k, (Finset.mem_filter.mp hk).2⟩)
              (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
              (fun x hx ↦ by
                have hne : x ≠ last := (Finset.mem_erase.mp hx).1
                have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
                have hlt : x.val < n := by
                  have := x.isLt; have : x.val ≠ n := fun h ↦ hne (Fin.ext h); omega
                exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, Fin.ext rfl⟩)
          rw [hbij]
          split_ifs with hl
          · exact Finset.card_erase_of_mem hl
          · rw [Finset.erase_eq_of_notMem hl]
        have hG₀_U : ∀ A ∈ G₀, ∀ B ∈ G₀, (A ∪ B).card ≤ d' + 2 := by
          intro A hA B hB
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
          have hprojU : proj S ∪ proj T = proj (S ∪ T) := by ext k; simp [proj]
          have hnot : last ∉ S ∪ T := by
            simp [(Finset.mem_filter.mp hS).2, (Finset.mem_filter.mp hT).2]
          rw [hprojU, hproj_card]
          simp only [hnot, ↓reduceIte]
          exact hG_U S (Finset.mem_filter.mp hS).1 T (Finset.mem_filter.mp hT).1
        have hG₁_U : ∀ A ∈ G₁, ∀ B ∈ G₁, (A ∪ B).card ≤ d' := by
          intro A hA B hB
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
          have hSG : S ∈ G := (Finset.mem_filter.mp hS).1
          have hSl : last ∈ S := (Finset.mem_filter.mp hS).2
          have hTG : T ∈ G := (Finset.mem_filter.mp hT).1
          have hTl : last ∈ T := (Finset.mem_filter.mp hT).2
          have hprojU : proj S ∪ proj T = proj (S ∪ T) := by ext k; simp [proj]
          have hmem : last ∈ S ∪ T := Finset.mem_union_left _ hSl
          have hle1 : (proj S ∪ proj T).card ≤ d' + 1 := by
            rw [hprojU, hproj_card]
            simp only [hmem, ↓reduceIte]
            have := hG_U S hSG T hTG
            omega
          by_contra hgt
          have heq : (proj S ∪ proj T).card = d' + 1 := by omega
          -- Since `d' + 1 < n`, pick `k : Fin n` with `k ∉ proj S ∪ proj T`!
          have hex_k : ∃ k : Fin n, k ∉ proj S ∪ proj T := by
            by_contra hall
            push Not at hall
            have huniv : proj S ∪ proj T = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            rw [huniv, Finset.card_univ, Fintype.card_fin] at heq
            omega
          obtain ⟨k, hk⟩ := hex_k
          have hkS : k.castSucc ∉ S := fun h ↦
            hk (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hkT : k.castSucc ∉ T := fun h ↦
            hk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hS' : insert k.castSucc (S.erase last) ∈ G :=
            hG_shifted k.castSucc last k.isLt S hSG hSl hkS
          have hU' := hG_U _ hS' T hTG
          have hEqU : insert k.castSucc (S.erase last) ∪ T = insert k.castSucc (S ∪ T) := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hx : x = last
            · subst hx; simp [hTl]
            · simp [hx]; tauto
          rw [hEqU, Finset.card_insert_of_notMem (by simp [hkS, hkT])] at hU'
          have hST_card : (S ∪ T).card = d' + 2 := by
            have h1 := hproj_card (S ∪ T)
            simp only [hmem, ↓reduceIte] at h1
            rw [← hprojU, heq] at h1
            have hpos : 0 < (S ∪ T).card := Finset.card_pos.mpr ⟨last, hmem⟩
            omega
          omega
        have hbd₀ := ih (d' + 2) hd_lt G₀ hG₀_U
        have hbd₁ := ih d' (by omega) G₁ hG₁_U
        have hpas := kleitmanBound_pascal (n := n + 1) (d := d' + 2) (by omega) (by omega)
        rw [Nat.succ_sub_one, show d' + 2 - 2 = d' by omega] at hpas
        change F.card ≤ kleitmanBound (n + 1) (d' + 2)
        omega

/-- **General Kleitman binary diametric theorem** (sharp for all `d < n`):
every `A ⊆ {0, 1}^n` of Hamming diameter at most `d < n` satisfies `|A| ≤ kleitmanBound n d`. -/
theorem kleitman_diameter_bound_general {n d : ℕ} (hdn : d < n) (A : Finset (Fin n → Bool))
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ d) : A.card ≤ kleitmanBound n d := by
  classical
  let toSet (x : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
  have htoSet_inj : Function.Injective toSet := fun x y h ↦ funext fun i ↦ by
    have hi : (x i = true) ↔ (y i = true) := by simpa [toSet] using congrArg (i ∈ ·) h
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  have htoSet_dist : ∀ x y, (symmDiff (toSet x) (toSet y)).card = hammingDist x y := fun x y ↦ by
    unfold hammingDist
    congr 1; ext i
    simp only [Finset.mem_symmDiff, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> cases y i <;> simp
  let F₀ : Finset (Finset (Fin n)) := A.image toSet
  have hF₀_card : F₀.card = A.card := Finset.card_image_of_injective A htoSet_inj
  have hF₀_diam : ∀ S ∈ F₀, ∀ T ∈ F₀, (symmDiff S T).card ≤ d := by
    intro S hS T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hT
    rw [htoSet_dist]; exact hdiam x hx y hy
  -- Pick a minimum-total-cardinality family of the same size and diameter `≤ d` (down-closed!).
  let totalCard (G : Finset (Finset (Fin n))) : ℕ := ∑ S ∈ G, S.card
  let cands := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    fun G ↦ G.card = F₀.card ∧ ∀ S ∈ G, ∀ T ∈ G, (symmDiff S T).card ≤ d
  have hcands_ne : cands.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hF₀_diam⟩⟩
  obtain ⟨G, hG_mem, hG_min⟩ := Finset.exists_min_image cands totalCard hcands_ne
  have hG_card : G.card = F₀.card := (Finset.mem_filter.mp hG_mem).2.1
  have hG_diam : ∀ S ∈ G, ∀ T ∈ G, (symmDiff S T).card ≤ d := (Finset.mem_filter.mp hG_mem).2.2
  have hG_down : ∀ S ∈ G, ∀ i ∈ S, S.erase i ∈ G := by
    intro S hS i hi
    by_contra hnot
    let G' := downCompress i G
    have hG'_mem : G' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (card_downCompress i G).trans hG_card, downCompress_diam_le i hG_diam⟩
    have hlt : totalCard G' < totalCard G := by
      let f : Finset (Fin n) → Finset (Fin n) := fun B ↦
        if i ∈ B ∧ B.erase i ∉ G then B.erase i else B
      have hinj : Set.InjOn f G := Finset.card_image_iff.mp (card_downCompress i G)
      rw [show totalCard G' = ∑ B ∈ G, (f B).card by
        dsimp only [totalCard]; exact Finset.sum_image hinj]
      refine Finset.sum_lt_sum (fun B _ ↦ ?_) ⟨S, hS, ?_⟩
      · dsimp only [f]; split_ifs
        · exact Finset.card_erase_le
        · exact le_rfl
      · dsimp only [f]
        simp only [hi, hnot, and_self, not_false_eq_true, ↓reduceIte]
        exact Finset.card_erase_lt_of_mem hi
    exact not_lt.mpr (hG_min G' hG'_mem) hlt
  have hG_subset : ∀ S ∈ G, ∀ T, T ⊆ S → T ∈ G := by
    intro S hS T hTS
    have hrec : ∀ k : ℕ, ∀ B : Finset (Fin n), B ⊆ S → (S \ B).card = k → B ∈ G := by
      intro k
      induction k with
      | zero =>
        intro B hBS h0
        have hEq : B = S := Finset.Subset.antisymm hBS (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp h0))
        exact hEq ▸ hS
      | succ k ih =>
        intro B hBS hk
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (S \ B).card)
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hiB : i ∉ B := (Finset.mem_sdiff.mp hi).2
        have hins_sub : insert i B ⊆ S := Finset.insert_subset hiS hBS
        have hcard_sdiff : (S \ insert i B).card = k := by
          have : S \ insert i B = (S \ B).erase i := by ext x; simp; tauto
          rw [this, Finset.card_erase_of_mem hi]; omega
        have hmem := ih (insert i B) hins_sub hcard_sdiff
        have herase := hG_down (insert i B) hmem i (Finset.mem_insert_self i B)
        rwa [Finset.erase_insert hiB] at herase
    exact hrec (S \ T).card T hTS rfl
  have hG_U : ∀ S ∈ G, ∀ T ∈ G, (S ∪ T).card ≤ d := by
    intro S hS T hT
    have hST : S \ T ∈ G := hG_subset S hS (S \ T) Finset.sdiff_subset
    have hEq : symmDiff (S \ T) T = S ∪ T := by
      ext k; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [← hEq]; exact hG_diam (S \ T) hST T hT
  rw [← hF₀_card, ← hG_card]
  exact card_le_kleitmanBound_of_union n d hdn G hG_U

/-- **Theorem (`thm:kleitman`, sharp repair `2 * r < n`)**: for positive integers `r, n` with
`2 * r < n`, every set `A ⊆ {0, 1}^n` of Hamming diameter at most `2 * r` satisfies
`|A| ≤ ∑_{k=0}^r n.choose k ≤ 2 ^ (n * H(r / n))`. -/
theorem kleitman_diameter_bound {n r : ℕ} (hr : 2 * r < n) (A : Finset (Fin n → Bool))
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * r) :
    A.card ≤ ∑ k ∈ Finset.range (r + 1), n.choose k ∧
    (A.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((r : ℝ) / n)) := by
  have h1 : A.card ≤ ∑ k ∈ Finset.range (r + 1), n.choose k := by
    have h := kleitman_diameter_bound_general hr A hdiam
    simpa [kleitmanBound] using h
  refine ⟨h1, ?_⟩
  have hn_pos : 0 < n := by omega
  have hratio : (r : ℝ) / (n : ℝ) ≤ 1 - 1 / (2 : ℝ) := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ hnR]
    have h2r : (2 * r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ n)
    linarith
  have hball := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (by norm_num)
    (n := n) (r := r) (by omega : 1 ≤ n) hratio
  have hvol : TauCeti.hammingBallVolume 2 n r = ∑ k ∈ Finset.range (r + 1), n.choose k := by
    rw [TauCeti.hammingBallVolume_def]; simp
  have hbase : Real.qaryEntropyBase 2 ((r : ℝ) / n) = binEntropyBits ((r : ℝ) / n) := by
    rw [Real.qaryEntropyBase_eq_logb, binEntropyBits_eq_logb]
    norm_num
  rw [hvol, hbase] at hball
  exact (by exact_mod_cast h1 : (A.card : ℝ) ≤
    ((∑ k ∈ Finset.range (r + 1), n.choose k : ℕ) : ℝ)).trans hball

end KleitmanTheorem

/-! ### 3. Linear Lower Bound on `ξ(G_K)` (`prop:lowxi`) -/

section LowerBoundGK

/-- Volume-packing bound on a `(1 / 2)`-separated subset of the unit sphere in `ℝ^m`:
any finite subset `N ⊆ S^{m - 1}` with pairwise distance `≥ 1 / 2` has `|N| ≤ 5 ^ m`. -/
private theorem card_half_separated_unit_sphere_le {m : ℕ} (N : Finset (EuclideanSpace ℝ (Fin m)))
    (hunit : ∀ p ∈ N, ‖p‖ = 1) (hsep : ∀ p ∈ N, ∀ q ∈ N, p ≠ q → (1 / 2 : ℝ) ≤ ‖p - q‖) :
    N.card ≤ 5 ^ m := by
  let μ : Measure (EuclideanSpace ℝ (Fin m)) := volume
  have hdisj : (N : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint
      fun p ↦ Metric.ball p (1 / 4) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.mpr fun x hxp hxq ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hxp hxq
    have htri : ‖p - q‖ ≤ ‖p - x‖ + ‖x - q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (p - x) (x - q)
    rw [norm_sub_rev p x] at htri
    linarith [hsep p hp q hq hpq]
  have hsub : (⋃ p ∈ N, Metric.ball p (1 / 4)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (5 / 4) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hxp
    have htri : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa [sub_add_cancel] using norm_add_le (x - p) p
    linarith [hunit p hp]
  have hmeas_sum : (∑ p ∈ N, μ (Metric.ball p (1 / 4))) ≤
      μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (5 / 4)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hsub
  have hball_eq : ∀ p : EuclideanSpace ℝ (Fin m), μ (Metric.ball p (1 / 4)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ m) * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    intro p
    rw [Measure.addHaar_ball_of_pos μ p (by norm_num : (0 : ℝ) < 1 / 4),
      finrank_euclideanSpace, Fintype.card_fin]
  have hball5 : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (5 / 4)) =
      ENNReal.ofReal ((5 / 4 : ℝ) ^ m) * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [Measure.addHaar_ball_of_pos μ 0 (by norm_num : (0 : ℝ) < 5 / 4),
      finrank_euclideanSpace, Fintype.card_fin]
  simp_rw [hball_eq, Finset.sum_const, nsmul_eq_mul] at hmeas_sum
  rw [hball5] at hmeas_sum
  have hvol_pos : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ 0 :=
    (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hvol_top : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ ⊤ :=
    (measure_ball_lt_top).ne
  have hle_real : (N.card : ℝ) * (1 / 4 : ℝ) ^ m ≤ (5 / 4 : ℝ) ^ m := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_top) hmeas_sum
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m),
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ m)] at hto
    have hvol_toReal : 0 < (μ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal :=
      ENNReal.toReal_pos hvol_pos hvol_top
    nlinarith
  have hpow : (5 / 4 : ℝ) ^ m = (5 : ℝ) ^ m * (1 / 4 : ℝ) ^ m := by
    rw [← mul_pow]; ring
  rw [hpow] at hle_real
  have hcardR : (N.card : ℝ) ≤ (5 : ℝ) ^ m :=
    le_of_mul_le_mul_right hle_real (by positivity)
  exact_mod_cast hcardR

/-- **Proposition (`prop:lowxi`)**: for every even `n ≥ 2`,
`((1 - H(1 / 4)) / log₂ 25) * n ≤ ξ(G_K)`. -/
theorem orthogonalRank_gkGraph_linear_lower {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ((1 - binEntropyBits (1 / 4)) / Real.logb 2 25) * (n : ℝ) ≤
      (orthogonalRank (gkGraph n) : ℝ) := by
  classical
  set d := orthogonalRank (gkGraph n)
  have hd_pos : 0 < d := orthogonalRank_pos (gkGraph n)
  have hlog25_pos : 0 < Real.logb 2 25 := Real.logb_pos (by norm_num) (by norm_num)
  -- For `n = 2`: `ξ(G_K(2)) ≥ 2`, while `((1 - H(1/4)) / log₂ 25) * 2 ≤ 2`.
  by_cases hn4 : n < 4
  · have hn_eq : n = 2 := by obtain ⟨m, rfl⟩ := hn; omega
    subst hn_eq
    have hH_nn : 0 ≤ binEntropyBits (1 / 4) := binEntropyBits_nonneg (by norm_num) (by norm_num)
    have hlog25_ge1 : (1 : ℝ) ≤ Real.logb 2 25 := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 25 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have hd_ge2 : 2 ≤ d := by
      have hadj : (gkGraph 2).Adj (fun _ : Fin 2 ↦ false) (fun _ : Fin 2 ↦ true) := by
        refine ⟨by decide, ?_⟩; decide
      have hclq : (gkGraph 2).IsClique
          (({(fun _ : Fin 2 ↦ false), (fun _ : Fin 2 ↦ true)} : Finset (Fin 2 → Bool)) :
            Set (Fin 2 → Bool)) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      have h2 := card_le_orthogonalRank_of_isClique hclq
      rwa [Finset.card_pair hadj.ne] at h2
    have h1 : (1 - binEntropyBits (1 / 4)) / Real.logb 2 25 ≤ 1 := by
      rw [div_le_one hlog25_pos]; linarith
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
    push_cast; nlinarith
  · -- `n ≥ 4` even: embed `ℂ^d → ℝ^{2d}` isometrically and pack `1/2`-separated net on `S^{2d-1}`.
    obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank (gkGraph n)
    let toReal : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℝ (Fin (2 * d)) := fun v ↦
      WithLp.toLp 2 fun k ↦
        if h : k.val < d then (v.ofLp ⟨k.val, h⟩).re else (v.ofLp ⟨k.val - d, by omega⟩).im
    have htoReal_norm : ∀ v : EuclideanSpace ℂ (Fin d), ‖toReal v‖ = ‖v‖ := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsplit : (∑ k : Fin (2 * d), ‖(toReal v).ofLp k‖ ^ 2) =
          (∑ j : Fin d, (v.ofLp j).re ^ 2) + (∑ j : Fin d, (v.ofLp j).im ^ 2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (fun k : Fin (2 * d) ↦ k.val < d)]
        congr 1
        · refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
            (fun j _ ↦ ⟨⟨j.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            (fun k hk ↦ by simp [toReal, (Finset.mem_filter.mp hk).2])
        · refine Finset.sum_bij
            (fun k hk ↦ ⟨k.val - d, by have := (Finset.mem_filter.mp hk).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
              have := (Finset.mem_filter.mp hk₁).2
              have := (Finset.mem_filter.mp hk₂).2
              have := congrArg (Fin.val : Fin d → ℕ) h; dsimp at this; omega))
            (fun j _ ↦ ⟨⟨d + j.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun k hk ↦ by simp [toReal, (Finset.mem_filter.mp hk).2])
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have htoReal_sub : ∀ u v : EuclideanSpace ℂ (Fin d), toReal (u - v) = toReal u - toReal v :=
      fun u v ↦ by ext k; dsimp [toReal]; split_ifs <;> simp
    have htoReal_dist : ∀ u v, ‖toReal u - toReal v‖ = ‖u - v‖ := fun u v ↦ by
      rw [← htoReal_sub, htoReal_norm]
    -- Choose a maximal `(1 / 2)`-separated subset `N` of the finite image `toReal (φ ({0, 1}^n))`!
    let pts : Finset (EuclideanSpace ℝ (Fin (2 * d))) := Finset.univ.image (fun x ↦ toReal (φ x))
    let nets := pts.powerset.filter fun N ↦
      ∀ p ∈ N, ∀ q ∈ N, p ≠ q → (1 / 2 : ℝ) ≤ ‖p - q‖
    have hnets_ne : nets.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
    obtain ⟨N, hN_mem, hN_max⟩ := Finset.exists_max_image nets Finset.card hnets_ne
    have hN_sub : N ⊆ pts := Finset.mem_powerset.mp (Finset.mem_filter.mp hN_mem).1
    have hN_sep : ∀ p ∈ N, ∀ q ∈ N, p ≠ q → (1 / 2 : ℝ) ≤ ‖p - q‖ := (Finset.mem_filter.mp hN_mem).2
    have hN_unit : ∀ p ∈ N, ‖p‖ = 1 := fun p hp ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (hN_sub hp)
      rw [htoReal_norm, hnorm x]
    have hN_card : N.card ≤ 25 ^ d := by
      have h := card_half_separated_unit_sphere_le N hN_unit hN_sep
      simpa [pow_mul] using h
    -- By maximality, every `x ∈ {0, 1}^n` has `toReal (φ x)` within `< 1 / 2` of some `p ∈ N`.
    have hcover : ∀ x : Fin n → Bool, ∃ p ∈ N, ‖toReal (φ x) - p‖ < 1 / 2 := by
      intro x
      by_contra hall
      push Not at hall
      have hx_not : toReal (φ x) ∉ N := fun hmem ↦ by
        have := hall (toReal (φ x)) hmem; rw [sub_self, norm_zero] at this; norm_num at this
      have hins : insert (toReal (φ x)) N ∈ nets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hN_sub), ?_⟩
        intro p hp q hq hpq
        simp only [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · exact hall q hq
        · rw [norm_sub_rev]; exact hall p hp
        · exact hN_sep p hp q hq hpq
      have hle := hN_max _ hins
      rw [Finset.card_insert_of_notMem hx_not] at hle
      omega
    -- Pigeonhole Principle: some `p ∈ N` captures `A ⊆ {0, 1}^n` of size `|A| * |N| ≥ 2 ^ n`.
    let assign : (Fin n → Bool) → EuclideanSpace ℝ (Fin (2 * d)) := fun x ↦ (hcover x).choose
    have hassign_mem : ∀ x, assign x ∈ N := fun x ↦ (hcover x).choose_spec.1
    have hassign_lt : ∀ x, ‖toReal (φ x) - assign x‖ < 1 / 2 := fun x ↦ (hcover x).choose_spec.2
    have hN_ne : N.Nonempty := ⟨assign (fun _ ↦ false), hassign_mem _⟩
    have hsum_fib :
        ∑ p ∈ N, (Finset.univ.filter fun x : Fin n → Bool ↦ assign x = p).card = 2 ^ n := by
      rw [← Finset.card_biUnion (fun p _ q _ hpq ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hpq (h1.symm.trans h2))]
      have huniv : N.biUnion (fun p ↦ Finset.univ.filter fun x : Fin n → Bool ↦ assign x = p) =
          Finset.univ := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact ⟨assign x, hassign_mem x, rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image N
      (fun p ↦ (Finset.univ.filter fun x : Fin n → Bool ↦ assign x = p).card) hN_ne
    set A := Finset.univ.filter fun x : Fin n → Bool ↦ assign x = p₀
    have hA_pigeon : 2 ^ n ≤ N.card * A.card := by
      rw [← hsum_fib]
      calc
        ∑ p ∈ N, (Finset.univ.filter fun x : Fin n → Bool ↦ assign x = p).card
            ≤ ∑ _p ∈ N, A.card := Finset.sum_le_sum fun p hp ↦ hp₀_max p hp
        _ = N.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
    -- Every pair in `A` satisfies `‖φ x - φ y‖ < 1`, so `⟪φ x, φ y⟫ ≠ 0` and
    -- `hammingDist x y ≤ n / 2 - 1`.
    have hA_diam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ n / 2 - 1 := by
      intro x hx y hy
      by_contra hge
      have hne : x ≠ y := fun h ↦ by subst h; simp at hge
      have hadj : (gkGraph n).Adj x y := ⟨hne, by omega⟩
      have horth_xy : inner ℂ (φ x) (φ y) = 0 := horth x y hadj
      have hnorm_diff : ‖φ x - φ y‖ ^ 2 = 2 := by
        have h1 := norm_sub_sq (𝕜 := ℂ) (φ x) (φ y)
        rw [hnorm x, hnorm y, horth_xy, map_zero] at h1
        linarith
      have hlt1 : ‖φ x - φ y‖ < 1 := by
        rw [← htoReal_dist]
        have hx' := hassign_lt x
        have hy' := hassign_lt y
        rw [(Finset.mem_filter.mp hx).2] at hx'
        rw [(Finset.mem_filter.mp hy).2] at hy'
        have htri : ‖toReal (φ x) - toReal (φ y)‖ ≤ ‖toReal (φ x) - p₀‖ + ‖p₀ - toReal (φ y)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (toReal (φ x) - p₀) (p₀ - toReal (φ y))
        rw [norm_sub_rev p₀ (toReal (φ y))] at htri
        linarith
      nlinarith [norm_nonneg (φ x - φ y)]
    -- Apply Kleitman's theorem to `A` (`d = n / 2 - 1 < n`): `|A| ≤ 2 ^ (n * H(1 / 4))`.
    have hA_kleit : (A.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropyBits (1 / 4)) := by
      have hk := kleitman_diameter_bound_general (d := n / 2 - 1) (by omega) A hA_diam
      have hle_choose :
          kleitmanBound n (n / 2 - 1) ≤ ∑ k ∈ Finset.range (n / 4 + 1), n.choose k := by
        obtain ⟨m, rfl⟩ := hn
        have hm2 : 2 ≤ m := by omega
        unfold kleitmanBound
        split_ifs with hmod
        · -- `m - 1` even (`m = 2q + 1`): `(m - 1) / 2 = (m + m) / 4`.
          have : (m + m) / 2 - 1 = m - 1 := by omega
          have : ((m + m) / 2 - 1) / 2 = (m + m) / 4 := by omega
          rw [this]
        · -- `m - 1` odd (`m = 2q`): `2 * ∑_{k<q} (4q-1).choose k ≤ ∑_{k≤q} (4q).choose k`.
          obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
          have hq1 : 1 ≤ q := by omega
          have hdiv1 : ((2 * q + 2 * q) / 2 - 1) / 2 + 1 = q := by omega
          have hdiv2 : (2 * q + 2 * q) / 4 + 1 = q + 1 := by omega
          rw [hdiv1, hdiv2]
          have hpas : ∑ k ∈ Finset.range (q + 1), (2 * q + 2 * q).choose k =
              (∑ k ∈ Finset.range (q + 1), (2 * q + 2 * q - 1).choose k) +
              (∑ k ∈ Finset.range q, (2 * q + 2 * q - 1).choose k) := by
            have h4 : 2 * q + 2 * q = (4 * q - 1) + 1 := by omega
            have h4' : 2 * q + 2 * q - 1 = 4 * q - 1 := by omega
            rw [h4', Finset.sum_range_succ' (f := fun k ↦ (4 * q - 1).choose k),
              Finset.sum_range_succ' (f := fun k ↦ (2 * q + 2 * q).choose k)]
            simp only [Nat.choose_zero_right]
            rw [show (∑ k ∈ Finset.range q, (4 * q - 1).choose (k + 1)) + 1 +
                ∑ k ∈ Finset.range q, (4 * q - 1).choose k =
                (∑ k ∈ Finset.range q, ((4 * q - 1).choose k + (4 * q - 1).choose (k + 1))) + 1 by
              rw [Finset.sum_add_distrib]; ring]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by
              rw [← Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← h4]
          have hsplit : ∑ k ∈ Finset.range (q + 1), (2 * q + 2 * q - 1).choose k =
              (∑ k ∈ Finset.range q, (2 * q + 2 * q - 1).choose k) +
              (2 * q + 2 * q - 1).choose q := Finset.sum_range_succ _ q
          omega
      have hle_ball : (A.card : ℝ) ≤ (TauCeti.hammingBallVolume 2 n (n / 4) : ℝ) := by
        have hnat : A.card ≤ ∑ k ∈ Finset.range (n / 4 + 1), n.choose k := hk.trans hle_choose
        have hvol : TauCeti.hammingBallVolume 2 n (n / 4) =
            ∑ k ∈ Finset.range (n / 4 + 1), n.choose k := by
          rw [TauCeti.hammingBallVolume_def]; simp
        rw [hvol]
        exact_mod_cast hnat
      have hratio_le : ((n / 4 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 4 := by
        have hnR : (0 : ℝ) < n := by positivity
        rw [div_le_iff₀ hnR]
        have : (4 * (n / 4) : ℕ) ≤ n := by omega
        have : (4 * (n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hball := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (by norm_num)
        (n := n) (r := n / 4) (by omega : 1 ≤ n) (hratio_le.trans (by norm_num))
      have hbase : Real.qaryEntropyBase 2 (((n / 4 : ℕ) : ℝ) / n) =
          binEntropyBits (((n / 4 : ℕ) : ℝ) / n) := by
        rw [Real.qaryEntropyBase_eq_logb, binEntropyBits_eq_logb]
        norm_num
      rw [hbase] at hball
      have hH_le : binEntropyBits (((n / 4 : ℕ) : ℝ) / (n : ℝ)) ≤ binEntropyBits (1 / 4) :=
        binEntropyBits_strictMonoOn.monotoneOn
          ⟨by positivity, hratio_le.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hratio_le
      exact hle_ball.trans (hball.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hH_le (Nat.cast_nonneg n))))
    -- Combine `2 ^ n ≤ 25 ^ d * 2 ^ (n * H(1 / 4))` and take `log₂`.
    have hcomb : (2 : ℝ) ^ (n : ℝ) ≤
        (25 : ℝ) ^ d * (2 : ℝ) ^ ((n : ℝ) * binEntropyBits (1 / 4)) := by
      have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (N.card : ℝ) * (A.card : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hA_pigeon
      have h2 : (N.card : ℝ) ≤ (25 : ℝ) ^ d := by exact_mod_cast hN_card
      exact h1.trans (mul_le_mul h2 hA_kleit (Nat.cast_nonneg _) (by positivity))
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb
    rw [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog25_pos]
    linarith

end LowerBoundGK

/-! ### 4. Schrijver Theta Upper Bound for `G_Kᶜ` (`prop:thetaG_{k}`) -/

section SchrijverBoundGK

/-- **Proposition (`prop:thetaG_{k}`)**: for every positive even integer `n`,
`ϑ'(G_Kᶜ) ≤ 2 * n`. -/
theorem schrijverTheta_compl_gkGraph_le {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    schrijverTheta (gkGraph n)ᶜ ≤ (2 * n : ℝ) := by
  classical
  have hne : {v : ℝ | ∃ X : Matrix (Fin n → Bool) (Fin n → Bool) ℝ, X.PosSemidef ∧ X.trace = 1 ∧
      (∀ x y, 0 ≤ X x y) ∧ (∀ x y, (gkGraph n)ᶜ.Adj x y → X x y = 0) ∧
      v = ∑ x, ∑ y, X x y}.Nonempty := by
    have hcard : (0 : ℝ) < Fintype.card (Fin n → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨1, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ • 1,
      Matrix.PosSemidef.one.smul (inv_nonneg.mpr hcard.le),
      by rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard.ne'],
      fun x y ↦ by by_cases h : x = y <;> simp [h],
      fun x y hadj ↦ by simp [Matrix.one_apply_ne hadj.ne], ?_⟩
    simp [Matrix.one_apply]
  refine csSup_le hne ?_
  rintro val ⟨X, hX, hXtr, hXnn, hXadj, rfl⟩
  let v : Fin n → (Fin n → Bool) → ℝ := fun i x ↦ if x i then -1 else 1
  let w : Fin n → Fin n → (Fin n → Bool) → ℝ := fun i j x ↦ v i x * v j x
  -- Combine `0 ≤ n * ∑_i v_iᵀ X v_i + ∑_{i ≠ j} w_{ij}ᵀ X w_{ij}`.
  have hS1 : 0 ≤ ∑ i : Fin n, v i ⬝ᵥ (X *ᵥ v i) :=
    Finset.sum_nonneg fun i _ ↦ by simpa using hX.dotProduct_mulVec_nonneg (v i)
  have hS2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j ⬝ᵥ (X *ᵥ w i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      simpa using hX.dotProduct_mulVec_nonneg (w i j)
  have hsum_v : ∀ x y : Fin n → Bool,
      ∑ i : Fin n, v i x * v i y = (n : ℝ) - 2 * (hammingDist x y : ℝ) := fun x y ↦ by
    have hterm : ∀ i : Fin n, v i x * v i y = if x i ≠ y i then (-1 : ℝ) else 1 := fun i ↦ by
      dsimp [v]; cases x i <;> cases y i <;> norm_num
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i : Fin n ↦ x i ≠ y i)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i),
        if x i ≠ y i then (-1 : ℝ) else 1) = -(hammingDist x y : ℝ) := by
      trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i), (-1 : ℝ)
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      · rw [Finset.sum_const, nsmul_eq_mul]; unfold hammingDist; ring
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i),
        if x i ≠ y i then (-1 : ℝ) else 1) = (n : ℝ) - (hammingDist x y : ℝ) := by
      trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i), (1 : ℝ)
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i : Fin n ↦ x i ≠ y i)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        have htotR : (hammingDist x y : ℝ) +
            ((Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i)).card : ℝ) = n := by
          unfold hammingDist; exact_mod_cast htot
        linarith
    linarith
  have hsum_w : ∀ x y : Fin n → Bool,
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j x * w i j y =
        ((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 - (n : ℝ) := fun x y ↦ by
    have hfull : ∑ i : Fin n, ∑ j : Fin n, w i j x * w i j y =
        ((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 := by
      rw [← hsum_v x y, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    have hdiag : ∀ i : Fin n, w i i x * w i i y = 1 := fun i ↦ by
      dsimp [w, v]; cases x i <;> cases y i <;> norm_num
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, w i j x * w i j y =
        (∑ i : Fin n, (1 : ℝ)) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j x * w i j y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsplit
    linarith
  have hcomb_eq : (n : ℝ) * (∑ i : Fin n, v i ⬝ᵥ (X *ᵥ v i)) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j ⬝ᵥ (X *ᵥ w i j)) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y *
        (((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 +
          (n : ℝ) * ((n : ℝ) - 2 * (hammingDist x y : ℝ)) - (n : ℝ)) := by
    have hE1 : ∑ i : Fin n, v i ⬝ᵥ (X *ᵥ v i) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y * ((n : ℝ) - 2 * (hammingDist x y : ℝ)) := by
      simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← hsum_v x y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hE2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j ⬝ᵥ (X *ᵥ w i j) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          X x y * (((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 - (n : ℝ)) := by
      simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      trans ∑ i : Fin n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          ∑ j ∈ Finset.univ.erase i, w i j x * (X x y * w i j y)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← hsum_w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hE1, hE2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hcomb_nn : 0 ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y *
      (((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 +
        (n : ℝ) * ((n : ℝ) - 2 * (hammingDist x y : ℝ)) - (n : ℝ)) := by
    rw [← hcomb_eq]; positivity
  -- Bound every term by `(if x = y then 2 n^2 else 0) * X x y - n * X x y`!
  have hterm_le : ∀ x y : Fin n → Bool,
      X x y * (((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 +
        (n : ℝ) * ((n : ℝ) - 2 * (hammingDist x y : ℝ)) - (n : ℝ)) ≤
      (if x = y then 2 * (n : ℝ) ^ 2 * X x y else 0) - (n : ℝ) * X x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp only [hammingDist_self, Nat.cast_zero, ↓reduceIte]; ring_nf; linarith
    · simp only [hxy, ↓reduceIte, zero_sub]
      by_cases hge : n / 2 ≤ hammingDist x y
      · obtain ⟨m, rfl⟩ := heven
        have hdn : hammingDist x y ≤ m + m := by
          have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (m + m) ↦ x i ≠ y i))
          simpa [hammingDist, Fintype.card_fin] using this
        have h2d : m + m ≤ 2 * hammingDist x y := by omega
        have ht_le : ((m + m : ℕ) : ℝ) - 2 * (hammingDist x y : ℝ) ≤ 0 := by
          have : ((m + m : ℕ) : ℝ) ≤ 2 * (hammingDist x y : ℝ) := by exact_mod_cast h2d
          linarith
        have ht_ge : -((m + m : ℕ) : ℝ) ≤ ((m + m : ℕ) : ℝ) - 2 * (hammingDist x y : ℝ) := by
          have : (hammingDist x y : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hdn
          linarith
        have hpoly : (((m + m : ℕ) : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 +
            ((m + m : ℕ) : ℝ) * (((m + m : ℕ) : ℝ) - 2 * (hammingDist x y : ℝ)) -
            ((m + m : ℕ) : ℝ) ≤ -((m + m : ℕ) : ℝ) := by
          have hprod : (((m + m : ℕ) : ℝ) - 2 * (hammingDist x y : ℝ)) *
              ((((m + m : ℕ) : ℝ) - 2 * (hammingDist x y : ℝ)) + ((m + m : ℕ) : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg ht_le (by linarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hpoly (hXnn x y)
        linarith
      · have hc : (gkGraph n)ᶜ.Adj x y := by
          rw [SimpleGraph.compl_adj]
          exact ⟨hxy, fun h ↦ hge h.2⟩
        rw [hXadj x y hc]; norm_num
  have hsum_le : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y *
      (((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 +
        (n : ℝ) * ((n : ℝ) - 2 * (hammingDist x y : ℝ)) - (n : ℝ)) ≤
      2 * (n : ℝ) ^ 2 - (n : ℝ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y := by
    calc ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y *
          (((n : ℝ) - 2 * (hammingDist x y : ℝ)) ^ 2 +
            (n : ℝ) * ((n : ℝ) - 2 * (hammingDist x y : ℝ)) - (n : ℝ))
      _ ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            ((if x = y then 2 * (n : ℝ) ^ 2 * X x y else 0) - (n : ℝ) * X x y) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm_le x y
      _ = (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            if x = y then 2 * (n : ℝ) ^ 2 * X x y else 0) -
          (n : ℝ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (n : ℝ) ^ 2 - (n : ℝ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X x y := by
          have hdiag : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (if x = y then 2 * (n : ℝ) ^ 2 * X x y else 0) = 2 * (n : ℝ) ^ 2 := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
            have : ∑ x : Fin n → Bool, X x x = X.trace := rfl
            rw [this, hXtr, mul_one]
          rw [hdiag]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

end SchrijverBoundGK

end Papers.arxiv_1812_09290

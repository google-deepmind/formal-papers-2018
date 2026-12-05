module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Amir Yehudayoff, "An
   isoperimetric inequality for Hamming balls and local expansion in hypercubes",
   arXiv:1807.00626 (v3), https://arxiv.org/abs/1807.00626 (DOI: https://doi.org/10.37236/9860).
   Original paper copyright (c) 2018-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_00626.Defs

import Mathlib.Algebra.Polynomial.Eval.Defs
import Papers.arxiv_1807_00626.BinomialBounds
import Papers.arxiv_1807_00626.HammingBallIsoperimetry
import Papers.arxiv_1807_00626.LocalExpansion
import Papers.arxiv_1807_00626.QuadraticInterlacing
import Papers.arxiv_1807_00626.Sharpness
import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Sharpness Identities, Benchmarks, and Non-Vacuity Checks (`arXiv:1807.00626v3`)

This module formalizes the Section 1 half-space benchmark and normalized-matching sharpness
families from Zilin Jiang and Amir Yehudayoff, *An isoperimetric inequality for Hamming balls and
local expansion in hypercubes* (`arXiv:1807.00626v3`, `iso_ball.tex`), together with private
intended-domain non-vacuity and carrier-separation checks for all main theorems.

## Main declarations

* `Papers.arxiv_1807_00626.hammingBallGraph_halfSpace_slice_benchmark`: exact evaluation of the
  Section 1 half-space slice benchmark on `hammingBallGraph 4 2` (`#ℳ = 8`, vertex boundary `2`).
* `Papers.arxiv_1807_00626.card_cubeLowerShadow_filter_not_mem`,
  `Papers.arxiv_1807_00626.card_cubeUpperShadow_filter_mem`: general exact sharpness identities
  for Proposition 3 on the coordinate-free and coordinate-containing families `𝒜₀` and `𝒜₁` for
  all `0 < r`, `0 < s`, `n = r + s`, and arbitrary `i₀ : Fin n`.

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

- Section 1 half-space benchmark (lines 118–122):
  `hammingBallGraph_halfSpace_slice_benchmark`.
- Proposition 3 sharpness families (lines 143–144):
  `card_cubeLowerShadow_filter_not_mem`, `card_cubeUpperShadow_filter_mem`.
- Private non-vacuity checks cover Theorem 1, Proposition 2, Theorem 4, Proposition 5, Lemma 6,
  Lemma 7, Proposition 8, and Proposition 9.
-/

public section

namespace Papers.arxiv_1807_00626

open Finset SimpleGraph
open scoped symmDiff

/-! ### Hamming-ball isoperimetry and main technical bound checks -/

private lemma choose_80_two : Nat.choose 80 2 = 3160 := by
  have h2 : Nat.choose 80 2 * 2 = Nat.choose 80 1 * (80 - 1) :=
    Nat.choose_succ_right_eq 80 1
  rw [Nat.choose_one_right] at h2
  omega

private lemma choose_80_three : Nat.choose 80 3 = 82160 := by
  have h3 : Nat.choose 80 3 * 3 = Nat.choose 80 2 * (80 - 2) :=
    Nat.choose_succ_right_eq 80 2
  rw [choose_80_two] at h3
  omega

private lemma card_powersetCardLe_80_one :
    #(Finset.powersetCardLe 1 (Finset.univ : Finset (Fin 80))) = 81 := by
  rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right]

private lemma card_powersetCardLe_80_two :
    #(Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 80))) = 3241 := by
  rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Nat.choose_zero_right, Nat.choose_one_right, choose_80_two]

private lemma card_powersetCardLe_80_three :
    #(Finset.powersetCardLe 3 (Finset.univ : Finset (Fin 80))) = 85401 := by
  rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Nat.choose_zero_right, Nat.choose_one_right, choose_80_two, choose_80_three]

/-- Joint intended-domain witness for Lemma 7 at `n = 80`, `R = 40`, and
`𝒜 = powersetCardLe 2 univ`: verifies `hammingBallThreshold 80 40 𝒜 = 2`, `0 < c`, `40 ≤ 80 - 2`,
and the strictly positive vertex-boundary lower bound in `hammingBallGraph 80 40`. -/
private theorem ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty_witness :
    let 𝒜 : Finset (Finset (Fin 80)) := Finset.powersetCardLe 2 Finset.univ
    let ε : ℝ := (40 : ℝ) / (2 * 80)
    let r₀ : ℕ := hammingBallThreshold 80 40 𝒜
    let c : ℝ := 1 - 1 / ((#(Finset.powersetCardLe 40 (Finset.univ : Finset (Fin 80))) : ℝ) /
      (#𝒜 : ℝ) - ε)
    𝒜 ⊆ Finset.powersetCardLe 40 Finset.univ ∧ 𝒜.Nonempty ∧
      r₀ = 2 ∧ 40 ≤ 80 - r₀ ∧ 0 < c ∧
      0 < ((2 * c * Real.sqrt r₀) / (5 * 80)) * ε * (#𝒜 : ℝ) ∧
      ((2 * c * Real.sqrt r₀) / (5 * 80)) * ε * (#𝒜 : ℝ) ≤
        ((hammingBallGraph 80 40).extBoundarySet
          (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin 80))))).ncard := by
  intro 𝒜 ε r₀ c
  have h𝒜 : 𝒜 ⊆ Finset.powersetCardLe 40 Finset.univ :=
    Finset.powersetCardLe_mono_left (by omega) _
  have hne : 𝒜.Nonempty := Finset.powersetCardLe_nonempty 2 Finset.univ
  have hA_card : (#𝒜 : ℝ) = 3241 := by exact_mod_cast card_powersetCardLe_80_two
  have hε_eq : ε = 1 / 4 := by dsimp [ε]; norm_num
  have hr₀_eq : r₀ = 2 := by
    refine hammingBallThreshold_eq_of (by omega) ?_ ?_
    · rw [card_powersetCardLe_80_two]
      norm_num
    · intro r hr
      have hr1 : r ≤ 1 := Nat.lt_succ_iff.mp hr
      have hle : (#(Finset.powersetCardLe r (Finset.univ : Finset (Fin 80))) : ℝ) ≤
          (#(Finset.powersetCardLe 1 (Finset.univ : Finset (Fin 80))) : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.powersetCardLe_mono_left hr1 Finset.univ)
      have h81 : (#(Finset.powersetCardLe 1 (Finset.univ : Finset (Fin 80))) : ℝ) = 81 := by
        exact_mod_cast card_powersetCardLe_80_one
      change (#(Finset.powersetCardLe r (Finset.univ : Finset (Fin 80))) : ℝ) < ε * (#𝒜 : ℝ)
      rw [hA_card, hε_eq]
      linarith
  have hB40 : (85401 : ℝ) ≤ #(Finset.powersetCardLe 40 (Finset.univ : Finset (Fin 80))) := by
    have hle : #(Finset.powersetCardLe 3 (Finset.univ : Finset (Fin 80))) ≤
        #(Finset.powersetCardLe 40 (Finset.univ : Finset (Fin 80))) :=
      Finset.card_le_card (Finset.powersetCardLe_mono_left (by omega) _)
    rw [card_powersetCardLe_80_three] at hle
    exact_mod_cast hle
  have hden : 2 ≤ (#(Finset.powersetCardLe 40 (Finset.univ : Finset (Fin 80))) : ℝ) /
      (#𝒜 : ℝ) - ε := by
    rw [hA_card, hε_eq]
    linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hinv : 1 / ((#(Finset.powersetCardLe 40 (Finset.univ : Finset (Fin 80))) : ℝ) /
        (#𝒜 : ℝ) - ε) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hR_sub : 40 ≤ 80 - r₀ := by
    rw [hr₀_eq]
    omega
  have hbound := ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty (n := 80) (R := 40)
    (by omega) h𝒜 hne (by omega) hR_sub
  have hlhs_pos : 0 < ((2 * c * Real.sqrt r₀) / (5 * 80)) * ε * (#𝒜 : ℝ) := by
    rw [hr₀_eq, hA_card, hε_eq]
    have hsqrt2 : 0 < Real.sqrt (2 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  exact ⟨h𝒜, hne, hr₀_eq, hR_sub, hc_pos, hlhs_pos, hbound⟩

private lemma floor_quarter_mul_nat_eq (n : ℕ) : ⌊(1 / 4 : ℝ) * n⌋₊ = n / 4 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  have h2 : n < 4 * (n / 4 + 1) := by omega
  have hr1 : (4 * (n / 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have hr2 : (n : ℝ) < (4 * ((n / 4 : ℕ) + 1) : ℕ) := by exact_mod_cast h2
  push_cast at hr1 hr2
  exact ⟨by linarith, by linarith⟩

private lemma two_mul_card_powersetCardLe_quarter_le_half {n : ℕ} (hn : 8 ≤ n) :
    2 * #(Finset.powersetCardLe (n / 4) (Finset.univ : Finset (Fin n))) ≤
      #(Finset.powersetCardLe (n / 2) (Finset.univ : Finset (Fin n))) := by
  set m := n / 4
  have hm_lt : m < n := by omega
  have hstep : (n - m) * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) ≤
      (m + 1) * #(Finset.powersetCardLe (m + 1) (Finset.univ : Finset (Fin n))) := by
    have hpos : 0 < n.choose m := Nat.choose_pos hm_lt.le
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hmono := card_powersetCard_mul_card_powersetCardLe_le hm_lt
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hmono
    have hmul := Nat.mul_le_mul_right (m + 1) hmono
    calc
      n.choose m * ((n - m) * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))))
        = n.choose m * (n - m) * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) := by
          ring
      _ = n.choose (m + 1) * (m + 1) *
            #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) := by
          rw [Nat.choose_succ_right_eq]
      _ = n.choose (m + 1) *
            #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) * (m + 1) := by ring
      _ ≤ n.choose m *
            #(Finset.powersetCardLe (m + 1) (Finset.univ : Finset (Fin n))) * (m + 1) := hmul
      _ = n.choose m * ((m + 1) *
            #(Finset.powersetCardLe (m + 1) (Finset.univ : Finset (Fin n)))) := by ring
  have hm2 : 2 * (m + 1) ≤ n - m := by omega
  have htwo_step : 2 * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) ≤
      #(Finset.powersetCardLe (m + 1) (Finset.univ : Finset (Fin n))) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    calc
      (m + 1) * (2 * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))))
        = 2 * (m + 1) * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) := by ring
      _ ≤ (n - m) * #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) :=
          Nat.mul_le_mul_right _ hm2
      _ ≤ (m + 1) * #(Finset.powersetCardLe (m + 1) (Finset.univ : Finset (Fin n))) := hstep
  have hmR : m + 1 ≤ n / 2 := by omega
  have hmonoR : #(Finset.powersetCardLe (m + 1) (Finset.univ : Finset (Fin n))) ≤
      #(Finset.powersetCardLe (n / 2) (Finset.univ : Finset (Fin n))) :=
    Finset.card_le_card (Finset.powersetCardLe_mono_left hmR Finset.univ)
  exact htwo_step.trans hmonoR

/-- Joint intended-domain witness for Theorem 1 at `ρ = 1 / 4`: instantiating
`exists_ncard_vertexBoundary_hammingBallGraph_ge` at `n = max n₀ 8`, `R = n / 2`, and
`𝒜 = powersetCardLe ⌊(1 / 4 : ℝ) * n⌋₊ univ` satisfies every hypothesis jointly with a strictly
positive boundary lower bound. -/
private theorem hammingBallGraph_isoperimetry_joint_witness :
    ∃ n R : ℕ, ∃ 𝒜 : Finset (Finset (Fin n)),
      8 ≤ n ∧ 2 * R ≤ n ∧
      𝒜 ⊆ Finset.powersetCardLe R Finset.univ ∧
      #(Finset.powersetCardLe ⌊(1 / 4 : ℝ) * n⌋₊ (Finset.univ : Finset (Fin n))) ≤ #𝒜 ∧
      #𝒜 ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) -
        #(Finset.powersetCardLe ⌊(1 / 4 : ℝ) * n⌋₊ (Finset.univ : Finset (Fin n))) ∧
      0 < ((1 / 4 : ℝ) ^ (3 / 2 : ℝ) / (18 * Real.sqrt n)) *
        min (#𝒜 : ℝ) ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) ∧
      ((1 / 4 : ℝ) ^ (3 / 2 : ℝ) / (18 * Real.sqrt n)) *
        min (#𝒜 : ℝ) ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) ≤
        ((hammingBallGraph n R).extBoundarySet
          (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard := by
  obtain ⟨n₀, _, hthm⟩ := exists_ncard_vertexBoundary_hammingBallGraph_ge
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  let n := max n₀ 8
  let R := n / 2
  let 𝒜 : Finset (Finset (Fin n)) := Finset.powersetCardLe ⌊(1 / 4 : ℝ) * n⌋₊ Finset.univ
  have hn8 : 8 ≤ n := le_max_right _ _
  have hn0 : n₀ ≤ n := le_max_left _ _
  have hRn : 2 * R ≤ n := Nat.mul_div_le n 2
  have hfloor : ⌊(1 / 4 : ℝ) * n⌋₊ = n / 4 := floor_quarter_mul_nat_eq n
  have h𝒜_sub : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ :=
    Finset.powersetCardLe_mono_left (hfloor ▸ by dsimp only [R]; omega) Finset.univ
  have hdouble := two_mul_card_powersetCardLe_quarter_le_half hn8
  rw [← hfloor] at hdouble
  have hhigh : #𝒜 ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) -
      #(Finset.powersetCardLe ⌊(1 / 4 : ℝ) * n⌋₊ (Finset.univ : Finset (Fin n))) := by
    dsimp only [𝒜, R]
    omega
  have hbound := hthm hn0 hRn h𝒜_sub le_rfl hhigh
  have h𝒜_pos : (0 : ℝ) < #𝒜 :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.powersetCardLe_nonempty _ _))
  have hcomp_ge : (#𝒜 : ℝ) ≤
      (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜 := by
    have hr : (2 : ℝ) * #𝒜 ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
      exact_mod_cast hdouble
    linarith
  have hmin_pos : 0 < min (#𝒜 : ℝ)
      ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) := by
    rw [min_eq_left hcomp_ge]
    exact h𝒜_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoeff_pos : 0 < (1 / 4 : ℝ) ^ (3 / 2 : ℝ) / (18 * Real.sqrt n) := by
    have hpow : 0 < (1 / 4 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    positivity
  exact ⟨n, R, 𝒜, hn8, hRn, h𝒜_sub, le_rfl, hhigh, mul_pos hcoeff_pos hmin_pos, hbound⟩

/-- Carrier-separation check showing `hammingBallGraph 4 1` restricts boundaries to radius `1`
whereas `subsetHypercubeGraph 4` includes weight-`2` neighbors: for `𝒜 = powersetCard 1 univ`,
the boundary has size `1` in `hammingBallGraph 4 1` versus `7` in `subsetHypercubeGraph 4`. -/
private theorem hammingBallGraph_boundary_lt_subsetHypercubeGraph_boundary_witness :
    let 𝒜 : Finset (Finset (Fin 4)) := Finset.powersetCard 1 Finset.univ
    ((hammingBallGraph 4 1).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin 4))))).ncard = 1 ∧
      ((subsetHypercubeGraph 4).extBoundarySet (𝒜 : Set (Finset (Fin 4)))).ncard = 7 := by
  intro 𝒜
  have h𝒜_ball : 𝒜 ⊆ Finset.powersetCardLe 1 Finset.univ := fun X hX ↦ by
    rw [Finset.mem_powersetCard] at hX
    exact Finset.mem_powersetCardLe.mpr ⟨hX.1, by omega⟩
  have h𝒜_layer : 𝒜 ⊆ Finset.powersetCard 1 Finset.univ := Subset.rfl
  have hcube : ((subsetHypercubeGraph 4).extBoundarySet (𝒜 : Set (Finset (Fin 4)))).ncard = 7 := by
    rw [ncard_extBoundarySet_subsetHypercubeGraph_eq_add h𝒜_layer]
    have hlo : cubeLowerShadow 4 1 𝒜 = Finset.powersetCard 0 Finset.univ := by
      rw [cubeLowerShadow_eq_shadow h𝒜_layer]
      ext Y
      simp only [𝒜, Finset.mem_shadow_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨X, hX, x, hx, rfl⟩
        rw [Finset.card_erase_of_mem hx, hX]
      · intro hY
        refine ⟨{0}, rfl, 0, Finset.mem_singleton_self 0, ?_⟩
        rw [Finset.card_eq_zero.mp hY, Finset.erase_singleton]
    have hup : cubeUpperShadow 4 1 𝒜 = Finset.powersetCard 2 Finset.univ := by
      rw [cubeUpperShadow_eq_upShadow h𝒜_layer]
      ext Y
      simp only [𝒜, Finset.mem_upShadow_iff, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      constructor
      · rintro ⟨X, hX, x, hx, rfl⟩
        rw [Finset.card_insert_of_notMem hx, hX]
      · intro hY
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #Y)
        refine ⟨Y.erase x, Finset.card_erase_of_mem hx ▸ by omega, x,
          Finset.notMem_erase x Y, Finset.insert_erase hx⟩
    rw [hlo, hup, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    decide
  have hball : ((hammingBallGraph 4 1).extBoundarySet
      (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin 4))))).ncard = 1 := by
    rw [ncard_extBoundarySet_hammingBallGraph_eq_sum h𝒜_ball, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : ((subsetHypercubeGraph 4).extBoundarySet (𝒜 : Set (Finset (Fin 4))) ∩
        (Finset.powersetCard 0 (Finset.univ : Finset (Fin 4)) :
          Set (Finset (Fin 4)))).ncard = 1 := by
      have heq : (subsetHypercubeGraph 4).extBoundarySet (𝒜 : Set (Finset (Fin 4))) ∩
          (Finset.powersetCard 0 (Finset.univ : Finset (Fin 4)) :
            Set (Finset (Fin 4))) = {(∅ : Finset (Fin 4))} := by
        ext Y
        simp only [Set.mem_inter_iff, mem_extBoundarySet_iff, Set.mem_singleton_iff,
          Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.card_eq_zero]
        constructor
        · exact fun h ↦ h.2
        · rintro rfl
          refine ⟨⟨⟨{0}, ?_, ?_⟩, ?_⟩, rfl⟩
          · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
          · rw [subsetHypercubeGraph_adj]
            decide
          · simp [𝒜, Finset.mem_powersetCard]
      rw [heq, Set.ncard_singleton]
    have h1 : ((subsetHypercubeGraph 4).extBoundarySet (𝒜 : Set (Finset (Fin 4))) ∩
        (Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) :
          Set (Finset (Fin 4)))).ncard = 0 := by
      have heq : (subsetHypercubeGraph 4).extBoundarySet (𝒜 : Set (Finset (Fin 4))) ∩
          (Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) :
            Set (Finset (Fin 4))) = ∅ := by
        ext Y
        simp only [Set.mem_inter_iff, mem_extBoundarySet_iff, Finset.mem_coe,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, hYnot⟩ hY1
        exact hYnot hY1
      rw [heq, Set.ncard_empty]
    rw [h0, h1]
  exact ⟨hball, hcube⟩

/-- Non-vacuous intended-domain witness for Proposition 2 at `ε = 1 / 4`,
`n = 4`, `R = 2`, and `α = 1 / 2`: gives a family `ℳ ⊆ powersetCardLe 2 univ` with `#ℳ = 5`,
`0 < min #ℳ (#ℬ_4(2) - #ℳ)`, and boundary at most `(C / √4) * min #ℳ (#ℬ_4(2) - #ℳ)`. -/
private theorem hammingBallGraph_sharpness_witness :
    ∃ C > 0, ∃ ℳ ⊆ Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4)),
      #ℳ = 5 ∧
      0 < min (#ℳ : ℝ)
        ((#(Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4))) : ℝ) - #ℳ) ∧
      (((hammingBallGraph 4 2).extBoundarySet
          (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin 4))))).ncard : ℝ) ≤
        C / Real.sqrt (4 : ℕ) * min (#ℳ : ℝ)
          ((#(Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4))) : ℝ) - #ℳ) := by
  obtain ⟨C, hC_pos, hsharp⟩ := exists_subset_card_floor_vertexBoundary_hammingBallGraph_le
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ℳ, hℳ_sub, hℳ_card, hbd⟩ := hsharp (n := 4) (R := 2) (by norm_num) (by omega)
    (α := 1 / 2) (by norm_num) (by norm_num)
  have hB : #(Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4))) = 11 := by decide
  have hm5 : ⌊(1 / 2 : ℝ) *
      (#(Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4))) : ℝ)⌋₊ = 5 := by
    rw [hB, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hℳ5 : #ℳ = 5 := hℳ_card.trans hm5
  have hmin_pos : 0 < min (#ℳ : ℝ)
      ((#(Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4))) : ℝ) - #ℳ) := by
    rw [hℳ5, hB]
    norm_num
  exact ⟨C, hC_pos, ℳ, hℳ_sub, hℳ5, hmin_pos, hbd⟩

/-- Exact evaluation of the orthogonal half-space slice benchmark on `hammingBallGraph 4 2`:
`ℳ = {X ∈ B_4(2) | 2 * #(X ∩ {0, 1}) ≤ #X}` has cardinality `8` out of `11` and vertex boundary
cardinality `2` in `hammingBallGraph 4 2`. -/
theorem hammingBallGraph_halfSpace_slice_benchmark :
    let Y : Finset (Fin 4) := {0, 1}
    let ℳ : Finset (Finset (Fin 4)) :=
      (Finset.powersetCardLe 2 Finset.univ).filter fun X ↦ 2 * #(X ∩ Y) ≤ #X
    ℳ ⊆ Finset.powersetCardLe 2 Finset.univ ∧ #ℳ = 8 ∧
      ((hammingBallGraph 4 2).extBoundarySet
        (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin 4))))).ncard = 2 := by
  intro Y ℳ
  have hℳ_sub : ℳ ⊆ Finset.powersetCardLe 2 Finset.univ := Finset.filter_subset _ _
  have hcard : #ℳ = 8 := by decide
  let B : Finset (Finset (Fin 4)) :=
    (Finset.powersetCardLe 2 Finset.univ).filter fun Z ↦ (∃ X ∈ ℳ, #(X ∆ Z) = 1) ∧ Z ∉ ℳ
  have hB_eq : (B : Set (Finset (Fin 4))) =
      (subsetHypercubeGraph 4).extBoundarySet (ℳ : Set (Finset (Fin 4))) ∩
        (Finset.powersetCardLe 2 (Finset.univ : Finset (Fin 4)) : Set (Finset (Fin 4))) := by
    ext Z
    simp only [B, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, mem_extBoundarySet_iff,
      subsetHypercubeGraph_adj]
    tauto
  have hbd : ((hammingBallGraph 4 2).extBoundarySet
      (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin 4))))).ncard = 2 := by
    rw [ncard_extBoundarySet_hammingBallGraph_eq hℳ_sub, ← hB_eq, Set.ncard_coe_finset]
    decide
  exact ⟨hℳ_sub, hcard, hbd⟩

/-! ### Normalized matching sharpness, local expansion, and binomial checks -/

private lemma cubeLowerShadow_filter_not_mem {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hn : n = r + s) (i₀ : Fin n) :
    cubeLowerShadow n r
        ((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ i₀ ∉ X) =
      (powersetCard (r - 1) (univ : Finset (Fin n))).filter fun Y ↦ i₀ ∉ Y := by
  let 𝒜₀ := (powersetCard r (univ : Finset (Fin n))).filter fun X ↦ i₀ ∉ X
  change cubeLowerShadow n r 𝒜₀ = _
  ext Y
  simp only [mem_cubeLowerShadow, mem_filter, mem_powersetCard, subset_univ, true_and, 𝒜₀]
  constructor
  · rintro ⟨⟨X, ⟨hXr, h0X⟩, hXY⟩, _, hYr⟩
    have hxy_adj := subsetHypercubeGraph_adj.mpr hXY
    rw [subsetHypercubeGraph_adj_iff] at hxy_adj
    rcases hxy_adj with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [card_insert_of_notMem hx, hXr] at hYr
      omega
    · refine ⟨?_, fun h0 ↦ h0X (erase_subset x X h0)⟩
      rw [card_erase_of_mem hx, hXr]
  · rintro ⟨hYr, h0Y⟩
    have hcompl_pos : 0 < #((insert i₀ Y)ᶜ) := by
      rw [card_compl, Fintype.card_fin]
      have hcard_le : #(insert i₀ Y) ≤ #Y + 1 := card_insert_le i₀ Y
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hcompl_pos
    rw [mem_compl, mem_insert, not_or] at hx
    let X : Finset (Fin n) := insert x Y
    have hX_mem : #X = r ∧ i₀ ∉ X := by
      refine ⟨?_, ?_⟩
      · rw [card_insert_of_notMem hx.2, hYr]
        omega
      · rw [mem_insert, not_or]
        exact ⟨Ne.symm hx.1, h0Y⟩
    have hXY : #(X ∆ Y) = 1 := by
      rw [← subsetHypercubeGraph_adj, subsetHypercubeGraph_adj_iff]
      exact Or.inr ⟨x, mem_insert_self x Y, erase_insert hx.2⟩
    exact ⟨⟨X, hX_mem, hXY⟩, fun h ↦ by omega, by omega⟩

private lemma card_powersetCard_filter_not_mem_coord {n k : ℕ} (i₀ : Fin n) :
    #((powersetCard k (univ : Finset (Fin n))).filter fun X ↦ i₀ ∉ X) = (n - 1).choose k := by
  have heq : (powersetCard k (univ : Finset (Fin n))).filter (fun X ↦ i₀ ∉ X) =
      powersetCard k (univ.erase i₀) := by
    ext X
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_erase]
    tauto
  rw [heq, card_powersetCard, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]

private lemma card_powersetCard_filter_mem_coord {n k : ℕ} (hk : 1 ≤ k) (i₀ : Fin n) :
    #((powersetCard k (univ : Finset (Fin n))).filter fun X ↦ i₀ ∈ X) =
      (n - 1).choose (k - 1) := by
  rw [← show #(univ.erase i₀) = n - 1 by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin],
    ← card_powersetCard]
  refine card_bij (fun X _ ↦ X.erase i₀) ?_ ?_ ?_
  · intro X hX
    rw [mem_filter, mem_powersetCard] at hX
    rw [mem_powersetCard, subset_erase]
    exact ⟨⟨subset_univ _, notMem_erase i₀ X⟩, by rw [card_erase_of_mem hX.2, hX.1.2]⟩
  · intro X hX Y hY hXY
    rw [mem_filter] at hX hY
    rw [← insert_erase hX.2, ← insert_erase hY.2, hXY]
  · intro Z hZ
    rw [mem_powersetCard, subset_erase] at hZ
    refine ⟨insert i₀ Z, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      mem_insert_self i₀ Z⟩, erase_insert hZ.1.2⟩
    rw [card_insert_of_notMem hZ.1.2, hZ.2]
    omega

/-- Exact sharpness of the lower-shadow normalized matching inequality (Proposition 3):
for all `0 < r`, `0 < s`, `n = r + s`, and every coordinate `i₀ : Fin n`, the coordinate-avoiding
family `𝒜₀ = {X ∈ S_n(r) | i₀ ∉ X}` satisfies `#(cubeLowerShadow n r 𝒜₀) * s = #𝒜₀ * r`. -/
theorem card_cubeLowerShadow_filter_not_mem {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hn : n = r + s) (i₀ : Fin n) :
    #(cubeLowerShadow n r ((powersetCard r univ).filter fun X ↦ i₀ ∉ X)) * s =
      #((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ i₀ ∉ X) * r := by
  rw [cubeLowerShadow_filter_not_mem hr hs hn i₀,
    card_powersetCard_filter_not_mem_coord i₀,
    card_powersetCard_filter_not_mem_coord i₀]
  have h := Nat.choose_succ_right_eq (n - 1) (r - 1)
  rw [show r - 1 + 1 = r by omega, show n - 1 - (r - 1) = s by omega] at h
  exact h.symm

/-- Exact sharpness of the upper-shadow normalized matching inequality (Proposition 3):
for all `0 < r`, `0 < s`, `n = r + s`, and every coordinate `i₀ : Fin n`, the
coordinate-containing family `𝒜₁ = {X ∈ S_n(r) | i₀ ∈ X}` satisfies
`#(cubeUpperShadow n r 𝒜₁) * r = #𝒜₁ * s`. -/
theorem card_cubeUpperShadow_filter_mem {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hn : n = r + s) (i₀ : Fin n) :
    #(cubeUpperShadow n r ((powersetCard r univ).filter fun X ↦ i₀ ∈ X)) * r =
      #((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ i₀ ∈ X) * s := by
  let 𝒜₁ : Finset (Finset (Fin n)) := (powersetCard r univ).filter fun X ↦ i₀ ∈ X
  change #(cubeUpperShadow n r 𝒜₁) * r = #𝒜₁ * s
  have hup : cubeUpperShadow n r 𝒜₁ =
      (powersetCard (r + 1) (univ : Finset (Fin n))).filter fun Y ↦ i₀ ∈ Y := by
    ext Y
    simp only [mem_cubeUpperShadow, mem_filter, mem_powersetCard, subset_univ, true_and, 𝒜₁]
    constructor
    · rintro ⟨⟨X, ⟨hXr, h0X⟩, hXY⟩, _, hYr⟩
      have hxy_adj := subsetHypercubeGraph_adj.mpr hXY
      rw [subsetHypercubeGraph_adj_iff] at hxy_adj
      rcases hxy_adj with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hYr, mem_insert_of_mem h0X⟩
      · rw [card_erase_of_mem hx, hXr] at hYr
        omega
    · rintro ⟨hYr, h0Y⟩
      have he_pos : 0 < #(Y.erase i₀) := by
        rw [card_erase_of_mem h0Y, hYr]
        omega
      obtain ⟨x, hx⟩ := card_pos.mp he_pos
      have hx0 : x ≠ i₀ := (mem_erase.mp hx).1
      have hxY : x ∈ Y := (mem_erase.mp hx).2
      let X : Finset (Fin n) := Y.erase x
      have hX_mem : #X = r ∧ i₀ ∈ X := by
        refine ⟨?_, mem_erase.mpr ⟨hx0.symm, h0Y⟩⟩
        rw [card_erase_of_mem hxY, hYr]
        omega
      have hXY : #(X ∆ Y) = 1 := by
        rw [← subsetHypercubeGraph_adj, subsetHypercubeGraph_adj_iff]
        exact Or.inl ⟨x, notMem_erase x Y, insert_erase hxY⟩
      exact ⟨⟨X, hX_mem, hXY⟩, fun h ↦ by omega, hYr⟩
  rw [hup, card_powersetCard_filter_mem_coord (by omega) i₀,
    card_powersetCard_filter_mem_coord hr i₀]
  have h := Nat.choose_succ_right_eq (n - 1) (r - 1)
  rw [show r - 1 + 1 = r by omega, show n - 1 - (r - 1) = s by omega] at h
  exact h

/-- Explicit witness for Theorem 4 at `n = 4`, `r = 2`, `s = 2`: the family
`𝒜₀ = {X ∈ S_4(2) | 0 ∉ X}` satisfies `#𝒜₀ = 3 < 6 = Nat.choose 4 2`, gives a strictly positive
expansion margin `3 / 2 > 0`, and achieves vertex boundary `7` vs the lower bound `11 / 2`. -/
private theorem ncard_vertexBoundary_subsetHypercubeGraph_ge_witness :
    let 𝒜₀ : Finset (Finset (Fin 4)) := (powersetCard 2 univ).filter (fun X ↦ (0 : Fin 4) ∉ X)
    𝒜₀ ⊆ powersetCard 2 univ ∧ 0 < #𝒜₀ ∧ #𝒜₀ < Nat.choose 4 2 ∧
      ((2 : ℝ) / ((2 : ℝ) + 1) + (2 : ℝ) / ((2 : ℝ) + 1)) * (#𝒜₀ : ℝ) +
          Real.sqrt ((4 : ℝ) / ((2 : ℝ) * 2)) * ((#𝒜₀ : ℝ) / Nat.choose 4 2) *
            (1 - (#𝒜₀ : ℝ) / Nat.choose 4 2) * (Nat.choose 4 2 : ℝ) = (11 / 2 : ℝ) ∧
      (11 / 2 : ℝ) ≤ ((subsetHypercubeGraph 4).extBoundarySet
          (𝒜₀ : Set (Finset (Fin 4)))).ncard ∧
      ((subsetHypercubeGraph 4).extBoundarySet
          (𝒜₀ : Set (Finset (Fin 4)))).ncard = 7 := by
  intro 𝒜₀
  have hsub : 𝒜₀ ⊆ powersetCard 2 univ := filter_subset _ _
  have h𝒜₀ : #𝒜₀ = 3 := by decide
  have hch : Nat.choose 4 2 = 6 := by decide
  have hrhs : ((2 : ℝ) / ((2 : ℝ) + 1) + (2 : ℝ) / ((2 : ℝ) + 1)) * (#𝒜₀ : ℝ) +
      Real.sqrt ((4 : ℝ) / ((2 : ℝ) * 2)) * ((#𝒜₀ : ℝ) / Nat.choose 4 2) *
        (1 - (#𝒜₀ : ℝ) / Nat.choose 4 2) * (Nat.choose 4 2 : ℝ) = (11 / 2 : ℝ) := by
    rw [h𝒜₀, hch]
    norm_num
  have hthm : (11 / 2 : ℝ) ≤ ((subsetHypercubeGraph 4).extBoundarySet
      (𝒜₀ : Set (Finset (Fin 4)))).ncard := by
    have h := ncard_vertexBoundary_subsetHypercubeGraph_ge (n := 4) (r := 2) (s := 2)
      (by omega) (by omega) rfl hsub
    linarith [h, hrhs]
  have hup_card : #(cubeUpperShadow 4 2 𝒜₀) = 4 := by
    have heq : cubeUpperShadow 4 2 𝒜₀ = powersetCard 3 univ := by
      ext Y
      rw [mem_cubeUpperShadow, mem_powersetCard]
      constructor
      · exact fun h ↦ ⟨subset_univ _, h.2.2⟩
      · intro hY
        by_cases h0Y : (0 : Fin 4) ∈ Y
        · have hmem : Y.erase 0 ∈ 𝒜₀ := by
            rw [mem_filter, mem_powersetCard]
            exact ⟨⟨subset_univ _, by rw [card_erase_of_mem h0Y, hY.2]⟩, notMem_erase 0 Y⟩
          have hXY : #(Y.erase 0 ∆ Y) = 1 := by
            rw [← subsetHypercubeGraph_adj, subsetHypercubeGraph_adj_iff]
            exact Or.inl ⟨0, notMem_erase 0 Y, insert_erase h0Y⟩
          have hYnot : Y ∉ 𝒜₀ := fun h ↦ (mem_filter.mp h).2 h0Y
          exact ⟨⟨Y.erase 0, hmem, hXY⟩, hYnot, hY.2⟩
        · obtain ⟨x, hxY⟩ := card_pos.mp (by omega : 0 < #Y)
          have hmem : Y.erase x ∈ 𝒜₀ := by
            rw [mem_filter, mem_powersetCard]
            refine ⟨⟨subset_univ _, by rw [card_erase_of_mem hxY, hY.2]⟩,
              fun h ↦ h0Y (erase_subset x Y h)⟩
          have hXY : #(Y.erase x ∆ Y) = 1 := by
            rw [← subsetHypercubeGraph_adj, subsetHypercubeGraph_adj_iff]
            exact Or.inl ⟨x, notMem_erase x Y, insert_erase hxY⟩
          have hYnot : Y ∉ 𝒜₀ := fun h ↦ by
            have := (mem_powersetCard.mp (mem_filter.mp h).1).2
            omega
          exact ⟨⟨Y.erase x, hmem, hXY⟩, hYnot, hY.2⟩
    rw [heq, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hlo_card : #(cubeLowerShadow 4 2 𝒜₀) = 3 := by
    have hlo := cubeLowerShadow_filter_not_mem (n := 4) (r := 2) (s := 2) (by omega) (by omega)
      rfl (0 : Fin 4)
    have hc := card_powersetCard_filter_not_mem_coord (n := 4) (k := 1) (0 : Fin 4)
    change cubeLowerShadow 4 2 𝒜₀ = _ at hlo
    rw [hlo, show 2 - 1 = 1 by rfl, hc]
    decide
  have hbd : ((subsetHypercubeGraph 4).extBoundarySet
      (𝒜₀ : Set (Finset (Fin 4)))).ncard = 7 := by
    rw [ncard_extBoundarySet_subsetHypercubeGraph_eq_add hsub, hlo_card, hup_card]
  exact ⟨hsub, by omega, by rw [h𝒜₀, hch]; omega, hrhs, hthm, hbd⟩

/-- Non-vacuous witness instantiating Proposition 5 at `ε = 1 / 4`,
`n = 4`, `r = 2`, `s = 2`, and `α = 1 / 2`: gives `𝒞 ⊆ powersetCard 2 univ` with `#𝒞 = 3 < 6`
and bounded vertex boundary in `subsetHypercubeGraph 4`. -/
private theorem localExpansion_sharpness_witness :
    ∃ C > 0, ∃ 𝒞 ⊆ powersetCard 2 (univ : Finset (Fin 4)),
      #𝒞 = 3 ∧ 0 < #𝒞 ∧ #𝒞 < Nat.choose 4 2 ∧
      (((subsetHypercubeGraph 4).extBoundarySet
          (𝒞 : Set (Finset (Fin 4)))).ncard : ℝ) ≤
        ((2 : ℝ) / ((2 : ℝ) + 1) + (2 : ℝ) / ((2 : ℝ) + 1)) * (#𝒞 : ℝ) +
          C / Real.sqrt (4 : ℕ) * (Nat.choose 4 2 : ℝ) := by
  obtain ⟨C, hC_pos, hsharp⟩ := exists_subset_card_floor_vertexBoundary_subsetHypercubeGraph_le
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨𝒞, h𝒞_sub, h𝒞_card, hbd⟩ := hsharp (n := 4) (r := 2) (s := 2) rfl
    (by norm_num) (by norm_num) (α := 1 / 2) (by norm_num) (by norm_num)
  have hch : Nat.choose 4 2 = 6 := by decide
  have h𝒞3 : #𝒞 = 3 := by
    rw [h𝒞_card, hch]
    norm_num
  exact ⟨C, hC_pos, 𝒞, h𝒞_sub, h𝒞3, by omega, by rw [h𝒞3, hch]; omega, hbd⟩

/-- Non-vacuous evaluation of slice-to-ball density monotonicity and the `1 / √n` lower bound
(Lemma 6) at `n = 4`, `r = 1`. -/
private theorem monotone_slice_ball_witness :
    (#(powersetCard 2 (univ : Finset (Fin 4))) : ℝ) /
        #(powersetCardLe 2 (univ : Finset (Fin 4))) = 6 / 11 ∧
      (#(powersetCard 1 (univ : Finset (Fin 4))) : ℝ) /
        #(powersetCardLe 1 (univ : Finset (Fin 4))) = 4 / 5 ∧
      (#(powersetCard 2 (univ : Finset (Fin 4))) : ℝ) /
          #(powersetCardLe 2 (univ : Finset (Fin 4))) ≤
        (#(powersetCard 1 (univ : Finset (Fin 4))) : ℝ) /
          #(powersetCardLe 1 (univ : Finset (Fin 4))) ∧
      (#(powersetCardLe 1 (univ : Finset (Fin 4))) : ℝ) / Real.sqrt (4 : ℕ) ≤
        #(powersetCard 1 (univ : Finset (Fin 4))) := by
  have hS2 : #(powersetCard 2 (univ : Finset (Fin 4))) = 6 := by decide
  have hB2 : #(powersetCardLe 2 (univ : Finset (Fin 4))) = 11 := by decide
  have hS1 : #(powersetCard 1 (univ : Finset (Fin 4))) = 4 := by decide
  have hB1 : #(powersetCardLe 1 (univ : Finset (Fin 4))) = 5 := by decide
  exact ⟨by rw [hS2, hB2]; norm_num, by rw [hS1, hB1]; norm_num,
    card_powersetCard_div_card_powersetCardLe_ge (n := 4) (r := 1) (by omega),
    card_powersetCardLe_div_sqrt_le_card_powersetCard (n := 4) (r := 1) (by omega) (by omega)⟩

section QuadraticInterlacingCheck

open Polynomial

/-! ### Quadratic root interlacing check -/

/-- Explicit witness for Proposition 8 on `p₁(x) = x^2 - x - 2 = (x + 1)(x - 2)` and
`p₂(x) = x^2 - 4x + 3 = (x - 1)(x - 3)`, verifying strict root ordering, the negative resultant
criterion `-8 < 0`, and the interlacing conclusion `(1 : ℝ) < 2`. -/
private theorem quadratic_root_interlace_witness :
    let p₁ : Polynomial ℝ := X ^ 2 + C (-1 : ℝ) * X + C (-2 : ℝ)
    let p₂ : Polynomial ℝ := X ^ 2 + C (-4 : ℝ) * X + C (3 : ℝ)
    p₁.IsRoot (-1) ∧ p₁.IsRoot 2 ∧ p₂.IsRoot 1 ∧ p₂.IsRoot 3 ∧
      ((-2 : ℝ) - 3) ^ 2 + ((-1 : ℝ) - (-4)) * ((-1) * 3 - (-4) * (-2)) < 0 ∧
      (1 : ℝ) < 2 := by
  intro p₁ p₂
  have hr₁m : p₁.IsRoot (-1) := by simp [p₁]; norm_num
  have hr₁p : p₁.IsRoot 2 := by simp [p₁]; norm_num
  have hr₂m : p₂.IsRoot 1 := by simp [p₂]; norm_num
  have hr₂p : p₂.IsRoot 3 := by simp [p₂]; norm_num
  have hcond : ((-2 : ℝ) - 3) ^ 2 + ((-1 : ℝ) - (-4)) * ((-1) * 3 - (-4) * (-2)) < 0 := by
    norm_num
  have hlt := quadratic_root_interlace (by norm_num : (-1 : ℝ) < 2) hr₁m hr₁p
    (by norm_num : (1 : ℝ) < 3) hr₂m hr₂p hcond
  exact ⟨hr₁m, hr₁p, hr₂m, hr₂p, hcond, hlt⟩

end QuadraticInterlacingCheck

section HypergeometricMiddleCheck

open TauCeti.Probability

/-! ### Hypergeometric middle-layer check -/

/-- Non-vacuous positive evaluation of the hypergeometric middle-layer concentration bound
(Proposition 9) at `n = 4`, `r = 2`, `k = 1`, where `0 < r < n` holds and the mass is
strictly positive (`2 / 3 > 0`). -/
private theorem hypergeometricMeasure_half_singleton_witness :
    (hypergeometricMeasure 4 (4 / 2) 2).real {1} = 2 / 3 ∧
      (hypergeometricMeasure 4 (4 / 2) 2).real {1} ≤
        Real.sqrt 3 * Real.sqrt ((4 : ℝ) / ((2 : ℝ) * (4 - 2 : ℕ))) := by
  have hval : (hypergeometricMeasure 4 (4 / 2) 2).real {1} = 2 / 3 := by
    rw [hypergeometricMeasure_real_singleton (by omega : 4 / 2 ≤ 4) 1]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceDiv, Nat.reduceSub]
    norm_num [show Nat.choose 2 1 = 2 by decide, show Nat.choose 4 2 = 6 by decide]
  exact ⟨hval, hypergeometricMeasure_half_singleton_le (n := 4) (r := 2) (k := 1)
    (by omega) (by omega)⟩

end HypergeometricMiddleCheck

end Papers.arxiv_1807_00626

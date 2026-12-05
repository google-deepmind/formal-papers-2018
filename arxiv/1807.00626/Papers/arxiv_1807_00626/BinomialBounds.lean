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

public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import TauCeti.Data.Nat.Choose.Central

/-!
# Binomial and Hamming-Ball Bounds (`arXiv:1807.00626v3`)

This module establishes the binomial and Hamming-ball estimates from Section 2 and Appendix A of
Zilin Jiang and Amir Yehudayoff, *An isoperimetric inequality for Hamming balls and local expansion
in hypercubes* (`arXiv:1807.00626v3`, `iso_ball.tex`), together with the auxiliary ball and
central-binomial bounds used in the main isoperimetric theorem and sharpness constructions.

Specifically, writing $\mathcal{S}_n(r) = \mathrm{powersetCard}\ r\ [n]$ and
$\mathcal{B}_n(r) = \mathrm{powersetCardLe}\ r\ [n]$:

1. **Slice-to-ball density monotonicity**: the ratio $|\mathcal{S}_n(r)| / |\mathcal{B}_n(r)|$ is
   antitone for $0 \le r \le n$, proved in both exact $\mathbb{N}$-multiplicative form and
   $\mathbb{R}$-quotient form.
2. **Half-ball identities and $1 / \sqrt{n}$ lower bound**: exact evaluations of
   $|\mathcal{B}_n(\lfloor n/2 \rfloor)|$ for even $n = 2m$ and odd $n = 2m + 1$, combined with
   the Wallis lower bound `Real.inv_two_mul_sqrt_le_centralBinomHalf` to show
   $|\mathcal{B}_n(r)| / \sqrt{n} \le |\mathcal{S}_n(r)|$ for $n \ge 3$ and $r \le n / 2$.
3. **Geometric ball-stepping and tail bounds**: iterating the density monotonicity gives
   $((1 - \rho) / \rho)^{r_1} |\mathcal{B}_n(\lfloor \rho n \rfloor - r_1)| \le
   |\mathcal{B}_n(\lfloor \rho n \rfloor)|$ for $0 < \rho < 1$, and
   $|\mathcal{B}_n(\lfloor R / 2 \rfloor)| \le (2 / 3)^{R - \lfloor R / 2 \rfloor}
   |\mathcal{B}_n(R)|$ for $2 R \le n$.
4. **Middle binomial lower bound**: $2^n / \sqrt{3 n} \le \binom{n}{\lfloor n / 2 \rfloor}$ for
   $n \ge 2$, together with the explicit hypergeometric numerator-over-middle ratio bound.

## Main declarations

* `Papers.arxiv_1807_00626.card_powersetCard_mul_card_powersetCardLe_le`,
  `Papers.arxiv_1807_00626.card_powersetCard_div_card_powersetCardLe_ge`,
  `Papers.arxiv_1807_00626.card_powersetCard_div_card_powersetCardLe_antitone`,
  `Papers.arxiv_1807_00626.card_powersetCard_mul_card_powersetCardLe_le_of_le`: slice-to-ball
  ratio monotonicity.
* `Papers.arxiv_1807_00626.two_mul_card_powersetCardLe_two_mul`,
  `Papers.arxiv_1807_00626.card_powersetCardLe_two_mul_add_one`:
  half-ball cardinality identities for even and odd ambient dimension.
* `Papers.arxiv_1807_00626.card_powersetCardLe_div_sqrt_le_card_powersetCard`,
  `Papers.arxiv_1807_00626.card_powersetCardLe_le_sqrt_mul_card_powersetCard`: lower bound on
  slice density inside the lower half-cube for $n \ge 3$.
* `Papers.arxiv_1807_00626.pow_ratio_mul_card_powersetCardLe_sub_le`: geometric ball-stepping
  bound below radius $\lfloor \rho n \rfloor$.
* `Papers.arxiv_1807_00626.card_powersetCardLe_half_le_two_thirds_pow`: tail ball ratio bound for
  $2 R \le n$.
* `Papers.arxiv_1807_00626.two_pow_div_sqrt_three_mul_le_choose_half`,
  `Papers.arxiv_1807_00626.choose_mul_choose_div_choose_half_le`:
  middle binomial lower bound and hypergeometric middle-layer ratio bound.

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

- Lemma 6 (lines 173–181) and Appendix A (lines 799–836):
  `card_powersetCard_mul_card_powersetCardLe_le`,
  `card_powersetCard_div_card_powersetCardLe_ge`,
  `card_powersetCard_div_card_powersetCardLe_antitone`,
  `card_powersetCard_mul_card_powersetCardLe_le_of_le`,
  `two_mul_card_powersetCardLe_two_mul`,
  `card_powersetCardLe_two_mul_add_one`,
  `card_powersetCardLe_div_sqrt_le_card_powersetCard`,
  `card_powersetCardLe_le_sqrt_mul_card_powersetCard`.
- Helper bound for Theorem 1 proof (lines 366–371):
  `pow_ratio_mul_card_powersetCardLe_sub_le`.
- Helper bound for Proposition 2 proof (lines 751–755):
  `card_powersetCardLe_half_le_two_thirds_pow`.
- Helper bounds for Proposition 9 (lines 712–725):
  `two_pow_div_sqrt_three_mul_le_choose_half`, `choose_mul_choose_div_choose_half_le`.
-/

public section

namespace Papers.arxiv_1807_00626

private lemma two_pow_le_two_mul_sqrt_mul_choose {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * m) ≤ 2 * Real.sqrt m * ((2 * m).choose m : ℝ) := by
  have hwallis := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hwallis
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hden : 0 < 2 * Real.sqrt m := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  rw [h4, div_le_div_iff₀ hden hpow, one_mul] at hwallis
  linarith

private lemma two_pow_le_sqrt_succ_mul_choose (m : ℕ) :
    (2 : ℝ) ^ (2 * m) ≤ Real.sqrt (m + 1 : ℕ) * ((2 * m + 1).choose m : ℝ) := by
  have hwallis := Real.inv_two_mul_sqrt_le_centralBinomHalf (Nat.succ_pos m)
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hwallis
  have hchoose : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose m : ℝ) := by
    have hnat : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [mul_add_one, Nat.choose_succ_succ', Nat.choose_symm_half, ← two_mul]
    exact_mod_cast hnat
  have h4 : (4 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [pow_succ', show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hden : 0 < 2 * Real.sqrt (m + 1 : ℕ) := by positivity
  rw [hchoose, h4] at hwallis
  have hwallis' : 1 / (2 * Real.sqrt (m + 1 : ℕ)) ≤
      ((2 * m + 1).choose m : ℝ) / (2 * (2 : ℝ) ^ (2 * m)) := by
    linarith [show (2 * ((2 * m + 1).choose m : ℝ)) / (4 * (2 : ℝ) ^ (2 * m)) =
      ((2 * m + 1).choose m : ℝ) / (2 * (2 : ℝ) ^ (2 * m)) by ring]
  rw [div_le_div_iff₀ hden (by positivity), one_mul] at hwallis'
  nlinarith

section SliceBallBounds

open Finset

private lemma card_powersetCard_univ (n k : ℕ) :
    #(powersetCard k (univ : Finset (Fin n))) = n.choose k := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]

private lemma card_powersetCardLe_univ (n d : ℕ) :
    #(powersetCardLe d (univ : Finset (Fin n))) = ∑ k ∈ range (d + 1), n.choose k := by
  rw [card_powersetCardLe, card_univ, Fintype.card_fin]

private lemma card_powersetCardLe_univ_pos (n d : ℕ) :
    0 < #(powersetCardLe d (univ : Finset (Fin n))) :=
  card_pos.2 (powersetCardLe_nonempty d _)

/-! ### Slice-to-ball density monotonicity -/

/-- Exact natural-number cross-multiplication form of one-step slice-to-ball density monotonicity:
for `r < n`, `#(powersetCard (r + 1) univ) * #(powersetCardLe r univ) ≤
#(powersetCard r univ) * #(powersetCardLe (r + 1) univ)` on `Fin n`. -/
theorem card_powersetCard_mul_card_powersetCardLe_le {n r : ℕ} (hr : r < n) :
    #(powersetCard (r + 1) (univ : Finset (Fin n))) *
        #(powersetCardLe r (univ : Finset (Fin n))) ≤
      #(powersetCard r (univ : Finset (Fin n))) *
        #(powersetCardLe (r + 1) (univ : Finset (Fin n))) := by
  rw [card_powersetCard_univ, card_powersetCard_univ, card_powersetCardLe_univ,
    card_powersetCardLe_univ]
  have hstep : ∀ k ≤ r, n.choose (r + 1) * n.choose k ≤ n.choose r * n.choose (k + 1) := by
    intro k hk
    have hmul_pos : 0 < (r + 1) * (n - k) := Nat.mul_pos (Nat.succ_pos r) (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ hmul_pos
    calc
      n.choose (r + 1) * n.choose k * ((r + 1) * (n - k))
        = (n.choose (r + 1) * (r + 1)) * (n.choose k * (n - k)) := by ring
      _ = (n.choose r * (n - r)) * (n.choose (k + 1) * (k + 1)) := by
        rw [Nat.choose_succ_right_eq n r, Nat.choose_succ_right_eq n k]
      _ = n.choose r * n.choose (k + 1) * ((n - r) * (k + 1)) := by ring
      _ ≤ n.choose r * n.choose (k + 1) * ((r + 1) * (n - k)) :=
        Nat.mul_le_mul_left _ <| by
          rw [mul_comm (r + 1) (n - k)]
          exact Nat.mul_le_mul (by omega) (by omega)
  calc
    n.choose (r + 1) * ∑ k ∈ range (r + 1), n.choose k
      = ∑ k ∈ range (r + 1), n.choose (r + 1) * n.choose k := mul_sum _ _ _
    _ ≤ ∑ k ∈ range (r + 1), n.choose r * n.choose (k + 1) :=
      sum_le_sum fun k hk ↦ hstep k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = n.choose r * ∑ k ∈ range (r + 1), n.choose (k + 1) := (mul_sum _ _ _).symm
    _ ≤ n.choose r * ((∑ k ∈ range (r + 1), n.choose (k + 1)) + n.choose 0) := by
      gcongr
      exact Nat.le_add_right _ _
    _ = n.choose r * ∑ k ∈ range (r + 1 + 1), n.choose k := by
      rw [← sum_range_succ' (fun k ↦ n.choose k) (r + 1)]

/-- One-step slice-to-ball density monotonicity over `ℝ`: for `r < n`, the ratio
`#(powersetCard r univ) / #(powersetCardLe r univ)` is antitone from `r` to `r + 1` on `Fin n`. -/
theorem card_powersetCard_div_card_powersetCardLe_ge {n r : ℕ} (hr : r < n) :
    (#(powersetCard (r + 1) (univ : Finset (Fin n))) : ℝ) /
        #(powersetCardLe (r + 1) (univ : Finset (Fin n))) ≤
      (#(powersetCard r (univ : Finset (Fin n))) : ℝ) /
        #(powersetCardLe r (univ : Finset (Fin n))) := by
  have hpos1 : (0 : ℝ) < #(powersetCardLe (r + 1) (univ : Finset (Fin n))) :=
    Nat.cast_pos.mpr (card_powersetCardLe_univ_pos n (r + 1))
  have hpos0 : (0 : ℝ) < #(powersetCardLe r (univ : Finset (Fin n))) :=
    Nat.cast_pos.mpr (card_powersetCardLe_univ_pos n r)
  rw [div_le_div_iff₀ hpos1 hpos0]
  exact_mod_cast card_powersetCard_mul_card_powersetCardLe_le hr

/-- Iterated slice-to-ball density monotonicity over `ℝ`: for `r ≤ s ≤ n`, the slice-to-ball
ratio at radius `s` is at most that at radius `r` on `Fin n`. -/
theorem card_powersetCard_div_card_powersetCardLe_antitone {n r s : ℕ} (hrs : r ≤ s)
    (hs : s ≤ n) :
    (#(powersetCard s (univ : Finset (Fin n))) : ℝ) /
        #(powersetCardLe s (univ : Finset (Fin n))) ≤
      (#(powersetCard r (univ : Finset (Fin n))) : ℝ) /
        #(powersetCardLe r (univ : Finset (Fin n))) := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    exact (card_powersetCard_div_card_powersetCardLe_ge (by omega : k < n)).trans
      (ih (by omega))

/-- Iterated natural-number cross-multiplication form of slice-to-ball density monotonicity:
for `r ≤ s ≤ n`, `#(powersetCard s univ) * #(powersetCardLe r univ) ≤
#(powersetCard r univ) * #(powersetCardLe s univ)` on `Fin n`. -/
theorem card_powersetCard_mul_card_powersetCardLe_le_of_le {n r s : ℕ} (hrs : r ≤ s)
    (hs : s ≤ n) :
    #(powersetCard s (univ : Finset (Fin n))) *
        #(powersetCardLe r (univ : Finset (Fin n))) ≤
      #(powersetCard r (univ : Finset (Fin n))) *
        #(powersetCardLe s (univ : Finset (Fin n))) := by
  have hpos_s : (0 : ℝ) < #(powersetCardLe s (univ : Finset (Fin n))) :=
    Nat.cast_pos.mpr (card_powersetCardLe_univ_pos n s)
  have hpos_r : (0 : ℝ) < #(powersetCardLe r (univ : Finset (Fin n))) :=
    Nat.cast_pos.mpr (card_powersetCardLe_univ_pos n r)
  exact_mod_cast (div_le_div_iff₀ hpos_s hpos_r).mp
    (card_powersetCard_div_card_powersetCardLe_antitone hrs hs)

/-! ### Half-ball identities and $1 / \sqrt{n}$ lower bound -/

/-- Exact half-ball identity for even dimension `2 * m`: twice the cardinality of
`powersetCardLe m (univ : Finset (Fin (2 * m)))` equals `2 ^ (2 * m) + (2 * m).choose m`. -/
theorem two_mul_card_powersetCardLe_two_mul (m : ℕ) :
    2 * #(powersetCardLe m (univ : Finset (Fin (2 * m)))) =
      2 ^ (2 * m) + (2 * m).choose m := by
  rw [card_powersetCardLe_univ]
  have hsum : ∑ k ∈ range (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hsplit : ∑ k ∈ range (2 * m + 1), (2 * m).choose k =
      (∑ k ∈ range (m + 1), (2 * m).choose k) +
        ∑ k ∈ Ico (m + 1) (2 * m + 1), (2 * m).choose k :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  have hrefl : ∑ k ∈ Ico (m + 1) (2 * m + 1), (2 * m).choose k =
      ∑ k ∈ range m, (2 * m).choose k := by
    symm
    calc
      ∑ k ∈ range m, (2 * m).choose k
        = ∑ k ∈ Ico 0 m, (2 * m).choose (2 * m - k) := by
          rw [range_eq_Ico]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [mem_Ico] at hk
          exact (Nat.choose_symm (by omega)).symm
      _ = ∑ k ∈ Ico (m + 1) (2 * m + 1), (2 * m).choose k := by
          rw [sum_Ico_reflect (fun k ↦ (2 * m).choose k) 0 (by omega)]
          congr 2; omega
  rw [hsplit, hrefl] at hsum
  rw [sum_range_succ] at hsum ⊢
  omega

/-- Exact half-ball identity for odd dimension `2 * m + 1`: the cardinality of
`powersetCardLe m (univ : Finset (Fin (2 * m + 1)))` equals `2 ^ (2 * m)`. -/
theorem card_powersetCardLe_two_mul_add_one (m : ℕ) :
    #(powersetCardLe m (univ : Finset (Fin (2 * m + 1)))) = 2 ^ (2 * m) := by
  rw [card_powersetCardLe_univ, Nat.sum_range_choose_halfway]
  rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]

private lemma card_powersetCardLe_half_le_sqrt_mul {n : ℕ} (hn : 3 ≤ n) :
    (#(powersetCardLe (n / 2) (univ : Finset (Fin n))) : ℝ) ≤
      Real.sqrt n * #(powersetCard (n / 2) (univ : Finset (Fin n))) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv, card_powersetCard_univ]
    have hball : 2 * (#(powersetCardLe m (univ : Finset (Fin (2 * m)))) : ℝ) =
        (2 : ℝ) ^ (2 * m) + ((2 * m).choose m : ℝ) := by
      exact_mod_cast two_mul_card_powersetCardLe_two_mul m
    have hsqrt_le : Real.sqrt m + 1 / 2 ≤ Real.sqrt (2 * m : ℕ) := by
      have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hsq_m : Real.sqrt m ≤ (m : ℝ) - 1 / 4 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have hnonneg : 0 ≤ Real.sqrt m + 1 / 2 := by positivity
      rw [← sq_le_sq₀ hnonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m)]
    have hbound := two_pow_le_two_mul_sqrt_mul_choose hm1
    have hchoose_nonneg : (0 : ℝ) ≤ ((2 * m).choose m : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hsqrt_le hchoose_nonneg]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, card_powersetCard_univ]
    have hball : (#(powersetCardLe m (univ : Finset (Fin (2 * m + 1)))) : ℝ) =
        (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast card_powersetCardLe_two_mul_add_one m
    have hsqrt_le : Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt (2 * m + 1 : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1))
    have hchoose_nonneg : (0 : ℝ) ≤ ((2 * m + 1).choose m : ℝ) := Nat.cast_nonneg _
    rw [hball]
    exact (two_pow_le_sqrt_succ_mul_choose m).trans
      (mul_le_mul_of_nonneg_right hsqrt_le hchoose_nonneg)

/-- For `n ≥ 3` and `r ≤ n / 2`, the Hamming ball `powersetCardLe r univ` on `Fin n` has
cardinality at most `√n * #(powersetCard r univ)`. -/
theorem card_powersetCardLe_le_sqrt_mul_card_powersetCard {n r : ℕ} (hn : 3 ≤ n)
    (hr : r ≤ n / 2) :
    (#(powersetCardLe r (univ : Finset (Fin n))) : ℝ) ≤
      Real.sqrt n * #(powersetCard r (univ : Finset (Fin n))) := by
  have hmono : #(powersetCard (n / 2) (univ : Finset (Fin n))) *
      #(powersetCardLe r (univ : Finset (Fin n))) ≤
      #(powersetCard r (univ : Finset (Fin n))) *
        #(powersetCardLe (n / 2) (univ : Finset (Fin n))) :=
    card_powersetCard_mul_card_powersetCardLe_le_of_le hr (Nat.div_le_self n 2)
  have hmono_r : (#(powersetCard (n / 2) (univ : Finset (Fin n))) : ℝ) *
      (#(powersetCardLe r (univ : Finset (Fin n))) : ℝ) ≤
      (#(powersetCard r (univ : Finset (Fin n))) : ℝ) *
        (#(powersetCardLe (n / 2) (univ : Finset (Fin n))) : ℝ) := by
    exact_mod_cast hmono
  have hhalf := card_powersetCardLe_half_le_sqrt_mul hn
  have hmid_pos : (0 : ℝ) < #(powersetCard (n / 2) (univ : Finset (Fin n))) := by
    rw [card_powersetCard_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hcomb : (#(powersetCard (n / 2) (univ : Finset (Fin n))) : ℝ) *
      (#(powersetCardLe r (univ : Finset (Fin n))) : ℝ) ≤
      (#(powersetCard (n / 2) (univ : Finset (Fin n))) : ℝ) *
        (Real.sqrt n * #(powersetCard r (univ : Finset (Fin n)))) := by
    calc
      (#(powersetCard (n / 2) (univ : Finset (Fin n))) : ℝ) *
          (#(powersetCardLe r (univ : Finset (Fin n))) : ℝ)
        ≤ (#(powersetCard r (univ : Finset (Fin n))) : ℝ) *
            (#(powersetCardLe (n / 2) (univ : Finset (Fin n))) : ℝ) := hmono_r
      _ ≤ (#(powersetCard r (univ : Finset (Fin n))) : ℝ) *
            (Real.sqrt n * #(powersetCard (n / 2) (univ : Finset (Fin n)))) :=
          mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
      _ = (#(powersetCard (n / 2) (univ : Finset (Fin n))) : ℝ) *
            (Real.sqrt n * #(powersetCard r (univ : Finset (Fin n)))) := by ring
  exact le_of_mul_le_mul_left hcomb hmid_pos

/-- For `n ≥ 3` and `r ≤ n / 2`, the Hamming ball `powersetCardLe r univ` on `Fin n` satisfies
`#(powersetCardLe r univ) / √n ≤ #(powersetCard r univ)`. -/
theorem card_powersetCardLe_div_sqrt_le_card_powersetCard {n r : ℕ} (hn : 3 ≤ n)
    (hr : r ≤ n / 2) :
    (#(powersetCardLe r (univ : Finset (Fin n))) : ℝ) / Real.sqrt n ≤
      #(powersetCard r (univ : Finset (Fin n))) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rw [div_le_iff₀ hsqrt_pos, mul_comm]
  exact card_powersetCardLe_le_sqrt_mul_card_powersetCard hn hr

/-! ### Geometric ball-stepping and tail bounds -/

private lemma sub_mul_card_powersetCardLe_le {n m : ℕ} (hm : m < n) :
    (n - m) * #(powersetCardLe m (univ : Finset (Fin n))) ≤
      (m + 1) * #(powersetCardLe (m + 1) (univ : Finset (Fin n))) := by
  have hpos : 0 < n.choose m := Nat.choose_pos hm.le
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hmono := card_powersetCard_mul_card_powersetCardLe_le hm
  rw [card_powersetCard_univ, card_powersetCard_univ] at hmono
  have hmul := Nat.mul_le_mul_right (m + 1) hmono
  calc
    n.choose m * ((n - m) * #(powersetCardLe m (univ : Finset (Fin n))))
      = n.choose m * (n - m) * #(powersetCardLe m (univ : Finset (Fin n))) := by ring
    _ = n.choose (m + 1) * (m + 1) * #(powersetCardLe m (univ : Finset (Fin n))) := by
      rw [Nat.choose_succ_right_eq]
    _ = n.choose (m + 1) * #(powersetCardLe m (univ : Finset (Fin n))) * (m + 1) := by ring
    _ ≤ n.choose m * #(powersetCardLe (m + 1) (univ : Finset (Fin n))) * (m + 1) := hmul
    _ = n.choose m * ((m + 1) * #(powersetCardLe (m + 1) (univ : Finset (Fin n)))) := by ring

/-- Geometric ball-stepping lower bound below radius `⌊ρ * n⌋₊`: for `0 < ρ < 1` and
`r₁ ≤ ⌊ρ * n⌋₊ ≤ n`, stepping `r₁` radii up from `⌊ρ * n⌋₊ - r₁` multiplies the Hamming-ball
size by at least `((1 - ρ) / ρ) ^ r₁`. -/
theorem pow_ratio_mul_card_powersetCardLe_sub_le {n r₁ : ℕ} {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hr₁ : r₁ ≤ ⌊ρ * n⌋₊) (hn : ⌊ρ * n⌋₊ ≤ n) :
    ((1 - ρ) / ρ) ^ r₁ *
        (#(powersetCardLe (⌊ρ * n⌋₊ - r₁) (univ : Finset (Fin n))) : ℝ) ≤
      #(powersetCardLe ⌊ρ * n⌋₊ (univ : Finset (Fin n))) := by
  induction r₁ with
  | zero => simp
  | succ k ih =>
    set m := ⌊ρ * n⌋₊ - (k + 1)
    have hm1_eq : m + 1 = ⌊ρ * n⌋₊ - k := by omega
    have hm_lt : m < n := by omega
    have hfloor_le : (⌊ρ * n⌋₊ : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
    have hm1_le_rho : ((m + 1 : ℕ) : ℝ) ≤ ρ * n := by
      have hm1_nat : m + 1 ≤ ⌊ρ * n⌋₊ := by omega
      exact (Nat.cast_le.mpr hm1_nat).trans hfloor_le
    have hratio : (1 - ρ) / ρ ≤ ((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      rw [div_le_div_iff₀ hρ₀ hm1_pos, Nat.cast_sub hm_lt.le]
      have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      nlinarith [mul_le_mul_of_nonneg_left hm_le_m1 hρ₀.le]
    have hstep_nat : (((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (#(powersetCardLe m (univ : Finset (Fin n))) : ℝ) ≤
        (#(powersetCardLe (m + 1) (univ : Finset (Fin n))) : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos, mul_comm _ ((m + 1 : ℕ) : ℝ)]
      exact_mod_cast sub_mul_card_powersetCardLe_le hm_lt
    have hstep : (1 - ρ) / ρ * (#(powersetCardLe m (univ : Finset (Fin n))) : ℝ) ≤
        (#(powersetCardLe (m + 1) (univ : Finset (Fin n))) : ℝ) :=
      (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)).trans hstep_nat
    have hbase_nonneg : 0 ≤ ((1 - ρ) / ρ) ^ k :=
      pow_nonneg (div_nonneg (sub_nonneg.mpr hρ₁.le) hρ₀.le) k
    calc
      ((1 - ρ) / ρ) ^ (k + 1) * (#(powersetCardLe m (univ : Finset (Fin n))) : ℝ)
        = ((1 - ρ) / ρ) ^ k *
            ((1 - ρ) / ρ * (#(powersetCardLe m (univ : Finset (Fin n))) : ℝ)) := by
          rw [pow_succ, mul_assoc]
      _ ≤ ((1 - ρ) / ρ) ^ k * (#(powersetCardLe (m + 1) (univ : Finset (Fin n))) : ℝ) :=
          mul_le_mul_of_nonneg_left hstep hbase_nonneg
      _ = ((1 - ρ) / ρ) ^ k * (#(powersetCardLe (⌊ρ * n⌋₊ - k) (univ : Finset (Fin n))) : ℝ) := by
          rw [hm1_eq]
      _ ≤ #(powersetCardLe ⌊ρ * n⌋₊ (univ : Finset (Fin n))) := ih (Nat.le_of_succ_le hr₁)

private lemma choose_mul_descFactorial_eq {n R d : ℕ} (hRn : R ≤ n) (hd : d ≤ R) :
    n.choose (R - d) * (n - (R - d)).descFactorial d = n.choose R * R.descFactorial d := by
  have hpos : 0 < Nat.factorial (R - d) * Nat.factorial (n - R) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h1 : (n - (R - d)).descFactorial d * Nat.factorial (n - R) =
      Nat.factorial (n - (R - d)) := by
    have heq : n - (R - d) - d = n - R := by omega
    rw [mul_comm, ← heq]
    exact Nat.factorial_mul_descFactorial (by omega)
  have h2 : R.descFactorial d * Nat.factorial (R - d) = Nat.factorial R := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial hd
  calc
    n.choose (R - d) * (n - (R - d)).descFactorial d *
        (Nat.factorial (R - d) * Nat.factorial (n - R))
      = n.choose (R - d) * Nat.factorial (R - d) *
          ((n - (R - d)).descFactorial d * Nat.factorial (n - R)) := by ring
    _ = n.choose (R - d) * Nat.factorial (R - d) * Nat.factorial (n - (R - d)) := by rw [h1]
    _ = Nat.factorial n := Nat.choose_mul_factorial_mul_factorial (by omega)
    _ = n.choose R * Nat.factorial R * Nat.factorial (n - R) :=
        (Nat.choose_mul_factorial_mul_factorial hRn).symm
    _ = n.choose R * (R.descFactorial d * Nat.factorial (R - d)) * Nat.factorial (n - R) := by
        rw [h2]
    _ = n.choose R * R.descFactorial d * (Nat.factorial (R - d) * Nat.factorial (n - R)) := by
        ring

/-- Tail Hamming-ball ratio bound: whenever `2 * R ≤ n`, the ball of radius `R / 2` has size at
most `(2 / 3) ^ (R - R / 2)` times the size of the ball of radius `R` on `Fin n`. -/
theorem card_powersetCardLe_half_le_two_thirds_pow {n R : ℕ} (hRn : 2 * R ≤ n) :
    (#(powersetCardLe (R / 2) (univ : Finset (Fin n))) : ℝ) ≤
      (2 / 3 : ℝ) ^ (R - R / 2) * #(powersetCardLe R (univ : Finset (Fin n))) := by
  set R0 := R / 2
  set d := R - R0
  have hR0_le : R0 ≤ R := Nat.div_le_self R 2
  have hR_le_n : R ≤ n := by omega
  have hdesc_le : 3 ^ d * R.descFactorial d ≤ 2 ^ d * (n - R0).descFactorial d := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have hpow3 : 3 ^ d = ∏ _j ∈ range d, 3 := by simp
    have hpow2 : 2 ^ d = ∏ _j ∈ range d, 2 := by simp
    rw [hpow3, hpow2, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod fun j hj ↦ ?_
    have hjd : j < d := mem_range.mp hj
    omega
  have hchoose_le : 3 ^ d * n.choose R0 ≤ 2 ^ d * n.choose R := by
    have hdesc_pos : 0 < (n - R0).descFactorial d := by
      rw [Nat.descFactorial_eq_prod_range]
      exact prod_pos fun j hj ↦ by
        have hjd : j < d := mem_range.mp hj
        omega
    refine Nat.le_of_mul_le_mul_right ?_ hdesc_pos
    have hfac := choose_mul_descFactorial_eq hR_le_n (by omega : d ≤ R)
    rw [show R - d = R0 by omega] at hfac
    calc
      3 ^ d * n.choose R0 * (n - R0).descFactorial d
        = 3 ^ d * (n.choose R0 * (n - R0).descFactorial d) := by ring
      _ = 3 ^ d * (n.choose R * R.descFactorial d) := by rw [hfac]
      _ = n.choose R * (3 ^ d * R.descFactorial d) := by ring
      _ ≤ n.choose R * (2 ^ d * (n - R0).descFactorial d) := Nat.mul_le_mul_left _ hdesc_le
      _ = 2 ^ d * n.choose R * (n - R0).descFactorial d := by ring
  have hmono : n.choose R * #(powersetCardLe R0 (univ : Finset (Fin n))) ≤
      n.choose R0 * #(powersetCardLe R (univ : Finset (Fin n))) := by
    simpa only [card_powersetCard_univ] using
      card_powersetCard_mul_card_powersetCardLe_le_of_le hR0_le hR_le_n
  have hball_nat : 3 ^ d * #(powersetCardLe R0 (univ : Finset (Fin n))) ≤
      2 ^ d * #(powersetCardLe R (univ : Finset (Fin n))) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hR_le_n)
    calc
      n.choose R * (3 ^ d * #(powersetCardLe R0 (univ : Finset (Fin n))))
        = 3 ^ d * (n.choose R * #(powersetCardLe R0 (univ : Finset (Fin n)))) := by ring
      _ ≤ 3 ^ d * (n.choose R0 * #(powersetCardLe R (univ : Finset (Fin n)))) :=
        Nat.mul_le_mul_left _ hmono
      _ = (3 ^ d * n.choose R0) * #(powersetCardLe R (univ : Finset (Fin n))) := by ring
      _ ≤ (2 ^ d * n.choose R) * #(powersetCardLe R (univ : Finset (Fin n))) :=
        Nat.mul_le_mul_right _ hchoose_le
      _ = n.choose R * (2 ^ d * #(powersetCardLe R (univ : Finset (Fin n)))) := by ring
  have hball_real : (3 : ℝ) ^ d * (#(powersetCardLe R0 (univ : Finset (Fin n))) : ℝ) ≤
      (2 : ℝ) ^ d * (#(powersetCardLe R (univ : Finset (Fin n))) : ℝ) := by
    exact_mod_cast hball_nat
  have hpow3_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpow3_pos, mul_comm _ ((3 : ℝ) ^ d)]
  exact hball_real

end SliceBallBounds

section MiddleBinom

/-! ### Middle binomial lower bound and hypergeometric ratio -/

/-- For every `n ≥ 2`, the middle binomial coefficient satisfies
`2 ^ n / √(3 * n) ≤ n.choose (n / 2)`. -/
theorem two_pow_div_sqrt_three_mul_le_choose_half {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ n / Real.sqrt (3 * n) ≤ (n.choose (n / 2) : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (3 * n) :=
    Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * n)
  rw [div_le_iff₀ hsqrt_pos]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm1 : 1 ≤ m := by omega
    rw [show (2 * m) / 2 = m by omega]
    have hsqrt_le : 2 * Real.sqrt m ≤ Real.sqrt (3 * (2 * m : ℕ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      nlinarith
    calc
      (2 : ℝ) ^ (2 * m) ≤ 2 * Real.sqrt m * ((2 * m).choose m : ℝ) :=
        two_pow_le_two_mul_sqrt_mul_choose hm1
      _ = ((2 * m).choose m : ℝ) * (2 * Real.sqrt m) := by ring
      _ ≤ ((2 * m).choose m : ℝ) * Real.sqrt (3 * (2 * m : ℕ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
  · have hm1 : 1 ≤ m := by omega
    rw [show (2 * m + 1) / 2 = m by omega]
    have hsqrt_le : 2 * Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt (3 * (2 * m + 1 : ℕ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast
      nlinarith
    calc
      (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by rw [pow_succ']
      _ ≤ 2 * (Real.sqrt (m + 1 : ℕ) * ((2 * m + 1).choose m : ℝ)) :=
        mul_le_mul_of_nonneg_left (two_pow_le_sqrt_succ_mul_choose m) (by norm_num)
      _ = ((2 * m + 1).choose m : ℝ) * (2 * Real.sqrt (m + 1 : ℕ)) := by ring
      _ ≤ ((2 * m + 1).choose m : ℝ) * Real.sqrt (3 * (2 * m + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)

private lemma choose_le_two_pow_div_sqrt {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (a.choose k : ℝ) ≤ (2 : ℝ) ^ a / Real.sqrt a := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hmid : (a.choose k : ℝ) ≤ (a.choose (a / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k a
  have hub := Nat.choose_middle_mul_sqrt_le_two_pow a
  have hsr : Real.sqrt a ≤ Real.sqrt (a + 1 : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ a)
  have h1 : (a.choose k : ℝ) * Real.sqrt a ≤ (2 : ℝ) ^ a := by
    calc
      (a.choose k : ℝ) * Real.sqrt a ≤ (a.choose (a / 2) : ℝ) * Real.sqrt (a + 1 : ℕ) :=
        mul_le_mul hmid hsr (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ a := by simpa using hub
  exact (le_div_iff₀ (Real.sqrt_pos.mpr ha_pos)).mpr h1

/-- Hypergeometric middle-layer ratio bound: for `2 ≤ n` and `1 ≤ r < n`,
`(r.choose k * (n - r).choose (n / 2 - k)) / n.choose (n / 2) ≤ √(3 * n / (r * (n - r)))`. -/
theorem choose_mul_choose_div_choose_half_le {n r k : ℕ} (hn : 2 ≤ n) (hr₀ : 1 ≤ r)
    (hrn : r < n) :
    ((r.choose k : ℝ) * ((n - r).choose (n / 2 - k) : ℝ)) / (n.choose (n / 2) : ℝ) ≤
      Real.sqrt (3 * n / (r * (n - r))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr₀
  have hleft := choose_le_two_pow_div_sqrt hr₀ k
  have hright := choose_le_two_pow_div_sqrt (by omega : 1 ≤ n - r) (n / 2 - k)
  have hden_lb := two_pow_div_sqrt_three_mul_le_choose_half hn
  have hnum_le : (r.choose k : ℝ) * ((n - r).choose (n / 2 - k) : ℝ) ≤
      (2 : ℝ) ^ n / (Real.sqrt r * Real.sqrt (n - r : ℕ)) := by
    calc
      (r.choose k : ℝ) * ((n - r).choose (n / 2 - k) : ℝ)
        ≤ ((2 : ℝ) ^ r / Real.sqrt r) * ((2 : ℝ) ^ (n - r) / Real.sqrt (n - r : ℕ)) :=
          mul_le_mul hleft hright (Nat.cast_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ r * (2 : ℝ) ^ (n - r)) / (Real.sqrt r * Real.sqrt (n - r : ℕ)) := by ring
      _ = (2 : ℝ) ^ n / (Real.sqrt r * Real.sqrt (n - r : ℕ)) := by
          rw [← pow_add, Nat.add_sub_cancel' hrn.le]
  have hden_lb_pos : (0 : ℝ) < (2 : ℝ) ^ n / Real.sqrt (3 * n) := by positivity
  have hdiv_le : ((r.choose k : ℝ) * ((n - r).choose (n / 2 - k) : ℝ)) /
      (n.choose (n / 2) : ℝ) ≤
      ((2 : ℝ) ^ n / (Real.sqrt r * Real.sqrt (n - r : ℕ))) /
        ((2 : ℝ) ^ n / Real.sqrt (3 * n)) :=
    div_le_div₀ (by positivity) hnum_le hden_lb_pos hden_lb
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsimp : ((2 : ℝ) ^ n / (Real.sqrt r * Real.sqrt (n - r : ℕ))) /
      ((2 : ℝ) ^ n / Real.sqrt (3 * n)) =
      Real.sqrt (3 * n / (r * (n - r))) := by
    rw [div_div_div_eq, mul_comm ((2 : ℝ) ^ n) (Real.sqrt (3 * n)),
      mul_div_mul_right _ _ hpow_ne, ← Real.sqrt_mul hr_pos.le, ← Real.sqrt_div (by positivity),
      Nat.cast_sub hrn.le]
  exact hdiv_le.trans_eq hsimp

end MiddleBinom

end Papers.arxiv_1807_00626

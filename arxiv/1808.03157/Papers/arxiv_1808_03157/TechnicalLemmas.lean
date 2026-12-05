module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v2 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extremal Optimization Inequalities for Book Ramsey Numbers

This module formalizes Subsection 2.3 ("Some technical lemmas") of David Conlon,
*The Ramsey number of books* (`arXiv:1808.03157v2`), together with Lovász's convex real extension
of the binomial coefficient and the summed and scaled specializations invoked in Section 3 of
the paper. All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1808_03157.lovaszChoose`: Lovász's convex real binomial coefficient extending
  `Nat.choose` to `ℝ`
  by setting $\binom{x}{0} = 1$, $\binom{x}{k} = \frac{1}{k!} \prod_{i=0}^{k-1} (x - i)$ for
  $k \ge 1$ and $x \ge k - 1$, and $0$ for $k \ge 1$ and $x < k - 1$.
* `Papers.arxiv_1808_03157.lovaszChoose_def`, `Papers.arxiv_1808_03157.lovaszChoose_zero_right`,
  `Papers.arxiv_1808_03157.lovaszChoose_one_right_of_nonneg`,
  `Papers.arxiv_1808_03157.lovaszChoose_eq_ringChoose_of_le`,
  `Papers.arxiv_1808_03157.lovaszChoose_eq_zero_of_lt`,
  `Papers.arxiv_1808_03157.lovaszChoose_natCast`: evaluation and agreement API for
  `Papers.arxiv_1808_03157.lovaszChoose`.
* `Papers.arxiv_1808_03157.lovaszChoose_nonneg`, `Papers.arxiv_1808_03157.monotone_lovaszChoose`,
  `Papers.arxiv_1808_03157.convexOn_univ_lovaszChoose`,
  `Papers.arxiv_1808_03157.lovaszChoose_mean_le_mean`: nonnegativity, monotonicity, global convexity
  on `ℝ`, and
  discrete Jensen inequality for `Papers.arxiv_1808_03157.lovaszChoose`.
* `Papers.arxiv_1808_03157.ringChoose_half_three_eq`: benchmark witness `Ring.choose (1 / 2 : ℝ) 3 =
  1 / 16`
  illustrating why raw `Ring.choose` is positive and non-convex on `(0, k - 1)` for `k = 3`.
* `Papers.arxiv_1808_03157.two_mul_half_pow_le_avg_one_sub_pow_add_prod`,
  `Papers.arxiv_1808_03157.two_mul_half_pow_le_avg_pow_sub_add_prod`: normalized and general
  dichotomy inequality
  $2 (t / 2)^k \le \frac{1}{k} \sum_{i=1}^k (t - x_i)^k + \prod_{i=1}^k x_i$ for $1 \le k$ and
  $x_i \in [0, t]$.
* `Papers.arxiv_1808_03157.not_two_mul_half_pow_le_zero`: boundary witness showing the necessity of
  `1 ≤ k`.
* `Papers.arxiv_1808_03157.sum_pow_sub_ge_or_sum_prod_ge`: summed dichotomy alternative across a
  finite vertex set.
* `Papers.arxiv_1808_03157.lovaszChoose_sum_le_sum_powersetCard_prod`,
  `Papers.arxiv_1808_03157.lovaszChoose_sum_le_sum_strictMono_prod`,
  `Papers.arxiv_1808_03157.ringChoose_sum_le_sum_powersetCard_prod`: elementary symmetric
  degree-product lower bound
  $\binom{\sum_i x_i}{k} \le \sum_{1 \le i_1 < \dots < i_k \le \ell} \prod_{j=1}^k x_{i_j}$ for
  $k \le \ell$ and $x_i \in [0, 1]$.
* `Papers.arxiv_1808_03157.two_inv_pow_mul_one_sub_mul_choose_le_lovaszChoose`: scaled binomial
  lower bound
  $2^{-k} (1 - k \xi) \binom{t}{k} \le \binom{\frac{1}{2}(1 - 4\alpha) t}{k}$ for large cliques.

## Source correspondence

* Subsection 2.3, Lemma 8:
  `Papers.arxiv_1808_03157.two_mul_half_pow_le_avg_pow_sub_add_prod` (normalized form
  `Papers.arxiv_1808_03157.two_mul_half_pow_le_avg_one_sub_pow_add_prod`; `k = 0` sharpness
  `Papers.arxiv_1808_03157.not_two_mul_half_pow_le_zero`).
* Subsection 2.3, Lemma 9:
  `Papers.arxiv_1808_03157.lovaszChoose_sum_le_sum_powersetCard_prod`,
  `Papers.arxiv_1808_03157.lovaszChoose_sum_le_sum_strictMono_prod`, and
  `Papers.arxiv_1808_03157.ringChoose_sum_le_sum_powersetCard_prod`.
* Section 3, blue-clique degree-product and Jensen chain:
  `Papers.arxiv_1808_03157.lovaszChoose_mean_le_mean` and
  `Papers.arxiv_1808_03157.two_inv_pow_mul_one_sub_mul_choose_le_lovaszChoose`.
* Section 3, red-blow-up dichotomy split:
  `Papers.arxiv_1808_03157.sum_pow_sub_ge_or_sum_prod_ge`.

-/

public section

namespace Papers.arxiv_1808_03157

open Real
open scoped Finset

/-! ### Lovász's convex real binomial coefficient -/

/-- Lovász's convex real binomial coefficient extending `Nat.choose` to `ℝ`:
equals `1` when `k = 0`, `Ring.choose x k` when `1 ≤ k` and `k - 1 ≤ x`, and `0` when
`1 ≤ k` and `x < k - 1`. -/
noncomputable def lovaszChoose (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if ((k - 1 : ℕ) : ℝ) ≤ x then Ring.choose x k else 0

/-- Defining formula for `Papers.arxiv_1808_03157.lovaszChoose`. -/
theorem lovaszChoose_def (x : ℝ) (k : ℕ) :
    lovaszChoose x k =
      if k = 0 then 1 else if ((k - 1 : ℕ) : ℝ) ≤ x then Ring.choose x k else 0 := by
  rfl

@[simp, grind =]
theorem lovaszChoose_zero_right (x : ℝ) : lovaszChoose x 0 = 1 := by
  simp [lovaszChoose]

/-- On `[0, ∞)`, `lovaszChoose x 1` agrees with the identity function `x`. -/
theorem lovaszChoose_one_right_of_nonneg {x : ℝ} (hx : 0 ≤ x) : lovaszChoose x 1 = x := by
  simp [lovaszChoose, hx]

/-- For `1 ≤ k` and `((k - 1 : ℕ) : ℝ) ≤ x`, `lovaszChoose x k` equals `Ring.choose x k`. -/
theorem lovaszChoose_eq_ringChoose_of_le {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx : ((k - 1 : ℕ) : ℝ) ≤ x) :
    lovaszChoose x k = Ring.choose x k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp [lovaszChoose, hk0, hx]

/-- For `1 ≤ k` and `x < ((k - 1 : ℕ) : ℝ)`, `lovaszChoose x k` vanishes. -/
theorem lovaszChoose_eq_zero_of_lt {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx : x < ((k - 1 : ℕ) : ℝ)) :
    lovaszChoose x k = 0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hnot : ¬ ((k - 1 : ℕ) : ℝ) ≤ x := not_le.mpr hx
  simp [lovaszChoose, hk0, hnot]

@[simp, grind =]
theorem lovaszChoose_natCast (n k : ℕ) : lovaszChoose (n : ℝ) k = (n.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hle : k - 1 ≤ n
    · have hcast : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      rw [lovaszChoose_eq_ringChoose_of_le hk hcast, Ring.choose_natCast]
    · have hlt : n < k - 1 := Nat.lt_of_not_ge hle
      have hcast : (n : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [lovaszChoose_eq_zero_of_lt hk hcast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma descPochhammer_int_smeval_eq_eval (k : ℕ) (x : ℝ) :
    (descPochhammer ℤ k).smeval x = (descPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, descPochhammer_succ_eval, ih,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp

private lemma ringChoose_real_eq_descPochhammer_div (x : ℝ) (k : ℕ) :
    Ring.choose x k = (descPochhammer ℝ k).eval x / (k.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, descPochhammer_int_smeval_eq_eval, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

private lemma ringChoose_real_eq_prod_div_factorial (x : ℝ) (k : ℕ) :
    Ring.choose x k = (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (k.factorial : ℝ) := by
  rw [ringChoose_real_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

/-- Benchmark witness showing that `Ring.choose` takes the positive value `1 / 16` at `x = 1 / 2`
and `k = 3`, whereas `lovaszChoose (1 / 2) 3 = 0`. -/
theorem ringChoose_half_three_eq : Ring.choose (1 / 2 : ℝ) 3 = 1 / 16 := by
  rw [ringChoose_real_eq_prod_div_factorial]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  norm_num

private lemma convexOn_descPochhammer_eval (k : ℕ) :
    ConvexOn ℝ (Set.Ici ((k : ℝ) - 1)) (descPochhammer ℝ k).eval := by
  induction k with
  | zero =>
      simpa [descPochhammer_zero] using convexOn_const (1 : ℝ) (convex_Ici _)
  | succ k ih =>
      have hsub : Set.Ici (((k + 1 : ℕ) : ℝ) - 1) ⊆ Set.Ici ((k : ℝ) - 1) := by
        intro x hx
        simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hx ⊢
        linarith
      have hf_conv : ConvexOn ℝ (Set.Ici (((k + 1 : ℕ) : ℝ) - 1)) (descPochhammer ℝ k).eval :=
        ih.subset hsub (convex_Ici _)
      have hg_conv : ConvexOn ℝ (Set.Ici (((k + 1 : ℕ) : ℝ) - 1)) (fun x : ℝ ↦ x - (k : ℝ)) := by
        refine ⟨convex_Ici _, fun x _ y _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hk_eq : (a + b) * (k : ℝ) = k := by rw [hab, one_mul]
        linarith
      have hf0 : ∀ ⦃x : ℝ⦄, x ∈ Set.Ici (((k + 1 : ℕ) : ℝ) - 1) →
          0 ≤ (descPochhammer ℝ k).eval x :=
        fun _ hx ↦ descPochhammer_nonneg (hsub hx)
      have hg0 : ∀ ⦃x : ℝ⦄, x ∈ Set.Ici (((k + 1 : ℕ) : ℝ) - 1) → 0 ≤ x - (k : ℝ) := by
        intro x hx
        simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hx
        linarith
      have hf_mono : MonotoneOn (descPochhammer ℝ k).eval (Set.Ici (((k + 1 : ℕ) : ℝ) - 1)) :=
        (monotoneOn_descPochhammer_eval k).mono hsub
      have hg_mono : MonotoneOn (fun x : ℝ ↦ x - (k : ℝ)) (Set.Ici (((k + 1 : ℕ) : ℝ) - 1)) :=
        fun _ _ _ _ hab ↦ sub_le_sub_right hab (k : ℝ)
      refine (hf_conv.mul hg_conv hf0 hg0 (hf_mono.monovaryOn hg_mono)).congr fun x _ ↦ ?_
      simp [descPochhammer_succ_eval]

private lemma ringChoose_nonneg_of_le {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx : ((k - 1 : ℕ) : ℝ) ≤ x) :
    0 ≤ Ring.choose x k := by
  rw [ringChoose_real_eq_descPochhammer_div]
  have hx' : (k : ℝ) - 1 ≤ x := by rwa [← Nat.cast_one, ← Nat.cast_sub hk]
  exact div_nonneg (descPochhammer_nonneg hx') (Nat.cast_nonneg _)

private lemma monotoneOn_ringChoose {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (fun x : ℝ ↦ Ring.choose x k) (Set.Ici ((k - 1 : ℕ) : ℝ)) := by
  intro a ha b hb hab
  simp only [ringChoose_real_eq_descPochhammer_div]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have ha' : a ∈ Set.Ici ((k : ℝ) - 1) := by simpa [hcast] using ha
  have hb' : b ∈ Set.Ici ((k : ℝ) - 1) := by simpa [hcast] using hb
  exact div_le_div_of_nonneg_right
    (monotoneOn_descPochhammer_eval k ha' hb' hab) (Nat.cast_nonneg _)

private lemma convexOn_ringChoose {k : ℕ} (hk : 1 ≤ k) :
    ConvexOn ℝ (Set.Ici ((k - 1 : ℕ) : ℝ)) (fun x : ℝ ↦ Ring.choose x k) := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hcast]
  have h := (convexOn_descPochhammer_eval k).smul (inv_nonneg.mpr (Nat.cast_nonneg k.factorial))
  refine h.congr fun x _ ↦ ?_
  simp only [ringChoose_real_eq_descPochhammer_div, smul_eq_mul, div_eq_inv_mul]

private lemma lovaszChoose_eq_ringChoose_max {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    lovaszChoose x k = Ring.choose (max x ((k - 1 : ℕ) : ℝ)) k := by
  by_cases hx : ((k - 1 : ℕ) : ℝ) ≤ x
  · rw [lovaszChoose_eq_ringChoose_of_le hk hx, max_eq_left hx]
  · have hlt : x < ((k - 1 : ℕ) : ℝ) := lt_of_not_ge hx
    rw [lovaszChoose_eq_zero_of_lt hk hlt, max_eq_right hlt.le, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- `lovaszChoose x k` is nonnegative for all `x : ℝ` and `k : ℕ`. -/
theorem lovaszChoose_nonneg (x : ℝ) (k : ℕ) : 0 ≤ lovaszChoose x k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [lovaszChoose_eq_ringChoose_max hk]
    exact ringChoose_nonneg_of_le hk (le_max_right _ _)

/-- For every `k : ℕ`, `x ↦ lovaszChoose x k` is monotone on `ℝ`. -/
theorem monotone_lovaszChoose (k : ℕ) : Monotone (fun x : ℝ ↦ lovaszChoose x k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro _ _ _; simp
  · intro x y hxy
    simp only [lovaszChoose_eq_ringChoose_max hk]
    exact monotoneOn_ringChoose hk (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ hxy)

/-- For every `k : ℕ`, `x ↦ lovaszChoose x k` is convex on all of `ℝ`. -/
theorem convexOn_univ_lovaszChoose (k : ℕ) :
    ConvexOn ℝ Set.univ (fun x ↦ lovaszChoose x k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using convexOn_const (1 : ℝ) convex_univ
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let c : ℝ := ((k - 1 : ℕ) : ℝ)
    simp only [smul_eq_mul, lovaszChoose_eq_ringChoose_max hk]
    have hmax_le : max (a * x + b * y) c ≤ a * max x c + b * max y c := by
      refine max_le ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x c) ha)
          (mul_le_mul_of_nonneg_left (le_max_left y c) hb)
      · calc
          c = a * c + b * c := by rw [← add_mul, hab, one_mul]
          _ ≤ a * max x c + b * max y c :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right x c) ha)
              (mul_le_mul_of_nonneg_left (le_max_right y c) hb)
    have hc_mem : c ≤ a * max x c + b * max y c := (le_max_right _ _).trans hmax_le
    calc
      Ring.choose (max (a * x + b * y) c) k
        ≤ Ring.choose (a * max x c + b * max y c) k :=
          monotoneOn_ringChoose hk (le_max_right _ _) hc_mem hmax_le
      _ ≤ a * Ring.choose (max x c) k + b * Ring.choose (max y c) k := by
          simpa only [smul_eq_mul] using
            (convexOn_ringChoose hk).2 (le_max_right x c) (le_max_right y c) ha hb hab

/-- Discrete Jensen inequality for `Papers.arxiv_1808_03157.lovaszChoose` over any nonempty finite
index set `J`. -/
theorem lovaszChoose_mean_le_mean {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    (f : ι → ℝ) (k : ℕ) :
    (#J : ℝ) * lovaszChoose ((∑ j ∈ J, f j) / (#J : ℝ)) k ≤
      ∑ j ∈ J, lovaszChoose (f j) k := by
  have hcard_pos : (0 : ℝ) < (#J : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hw0 : ∀ j ∈ J, (0 : ℝ) ≤ (#J : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ _j ∈ J, (#J : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hjensen :=
    (convexOn_univ_lovaszChoose k).map_sum_le hw0 hw1 (fun j _ ↦ Set.mem_univ (f j))
  simp only [smul_eq_mul] at hjensen
  have hsum_eq : ∑ j ∈ J, (#J : ℝ)⁻¹ * f j = (∑ j ∈ J, f j) / (#J : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hsum_eq, ← Finset.mul_sum] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul

/-! ### Dichotomy inequality (Subsection 2.3, Lemma 8) -/

private lemma hasDerivAt_one_sub_exp_pow (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (1 - Real.exp z) ^ k)
      (-(k : ℝ) * Real.exp y * (1 - Real.exp y) ^ (k - 1)) y := by
  convert ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_exp y)).pow k using 1; dsimp; ring

private lemma convexOn_one_sub_exp_pow {k : ℕ} (hk : 2 ≤ k) :
    ConvexOn ℝ (Set.Icc (Real.log (1 / (k : ℝ))) 0) (fun y : ℝ ↦ (1 - Real.exp y) ^ k) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  let D : Set ℝ := Set.Icc (Real.log (1 / ((r + 2 : ℕ) : ℝ))) 0
  let φ : ℝ → ℝ := fun y ↦ (1 - Real.exp y) ^ (r + 2)
  let ψ : ℝ → ℝ := fun y ↦ -((r + 2 : ℕ) : ℝ) * Real.exp y * (1 - Real.exp y) ^ (r + 1)
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (ψ y) y := fun y ↦ hasDerivAt_one_sub_exp_pow (r + 2) y
  have hderiv_eq : deriv φ = ψ := funext fun y ↦ (hφ_deriv y).deriv
  have hψ_deriv : ∀ y : ℝ, HasDerivAt ψ
      (((r + 2 : ℕ) : ℝ) * Real.exp y * (1 - Real.exp y) ^ r *
        (((r + 2 : ℕ) : ℝ) * Real.exp y - 1)) y := fun y ↦ by
    have ha := (Real.hasDerivAt_exp y).const_mul (-((r + 2 : ℕ) : ℝ))
    convert ha.mul (hasDerivAt_one_sub_exp_pow (r + 1) y) using 1
    push_cast; ring
  have hψ_diff : Differentiable ℝ ψ := fun y ↦ (hψ_deriv y).differentiableAt
  have hψ_mono : MonotoneOn ψ D := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hψ_diff.continuous.continuousOn
      hψ_diff.differentiableOn fun y hy ↦ ?_
    rw [(hψ_deriv y).deriv]
    have hyD : y ∈ D := interior_subset hy
    have hk_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
    have hexp_le : Real.exp y ≤ 1 := by simpa using Real.exp_le_exp.mpr hyD.2
    have hexp_ge : 1 / ((r + 2 : ℕ) : ℝ) ≤ Real.exp y := by
      have hlog := Real.exp_le_exp.mpr hyD.1
      rwa [Real.exp_log (div_pos zero_lt_one hk_pos)] at hlog
    have hk_exp : 1 ≤ ((r + 2 : ℕ) : ℝ) * Real.exp y := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at hmul
    have hsub1 : 0 ≤ 1 - Real.exp y := sub_nonneg.mpr hexp_le
    have hsub2 : 0 ≤ ((r + 2 : ℕ) : ℝ) * Real.exp y - 1 := sub_nonneg.mpr hk_exp
    positivity
  have hφ_diff : Differentiable ℝ φ := fun y ↦ (hφ_deriv y).differentiableAt
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hφ_diff.continuous.continuousOn
    hφ_diff.differentiableOn ?_
  rw [hderiv_eq]
  exact hψ_mono.mono interior_subset

private lemma exists_geom_mean_pow_sub_le {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {v : Fin m → ℝ} (hvk : ∀ j, 1 / (k : ℝ) ≤ v j) (hv1 : ∀ j, v j ≤ 1) :
    ∃ g : ℝ, 1 / (k : ℝ) ≤ g ∧ g ≤ 1 ∧ g ^ m = ∏ j : Fin m, v j ∧
      (m : ℝ) * (1 - g) ^ k ≤ ∑ j : Fin m, (1 - v j) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hv_pos : ∀ j, 0 < v j := fun j ↦ (div_pos zero_lt_one hk_pos).trans_le (hvk j)
  let D : Set ℝ := Set.Icc (Real.log (1 / (k : ℝ))) 0
  let y : Fin m → ℝ := fun j ↦ Real.log (v j)
  have hyD : ∀ j ∈ (Finset.univ : Finset (Fin m)), y j ∈ D := fun j _ ↦
    ⟨Real.log_le_log (div_pos zero_lt_one hk_pos) (hvk j),
      by simpa using Real.log_le_log (hv_pos j) (hv1 j)⟩
  have hw0 : ∀ _j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hm_pos.le
  have hw1 : ∑ _j : Fin m, (m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  let ybar : ℝ := ∑ j : Fin m, (m : ℝ)⁻¹ * y j
  have hybarD : ybar ∈ D := by
    simpa only [ybar, smul_eq_mul] using (convex_Icc _ _).sum_mem hw0 hw1 hyD
  let g : ℝ := Real.exp ybar
  refine ⟨g, ?_, by simpa [g] using Real.exp_le_exp.mpr hybarD.2, ?_, ?_⟩
  · have hlog := Real.exp_le_exp.mpr hybarD.1
    rwa [Real.exp_log (div_pos zero_lt_one hk_pos)] at hlog
  · calc
      g ^ m = Real.exp ((m : ℝ) * ybar) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (∑ j : Fin m, y j) := by
            congr 1
            simp only [ybar, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
      _ = ∏ j : Fin m, Real.exp (y j) := Real.exp_sum Finset.univ y
      _ = ∏ j : Fin m, v j := Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hv_pos j)
  · have hjensen := (convexOn_one_sub_exp_pow hk).map_sum_le hw0 hw1 hyD
    simp only [smul_eq_mul] at hjensen
    have hjensen' : (1 - g) ^ k ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, (1 - v j) ^ k :=
      hjensen.trans_eq <| by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.exp_log (hv_pos j)]
    have hmul := mul_le_mul_of_nonneg_left hjensen' hm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul

private lemma two_mul_half_pow_le_one_sub_pow_add_pow (k : ℕ) {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    2 * (1 / 2 : ℝ) ^ k ≤ (1 - g) ^ k + g ^ k := by
  have hconv := (convexOn_pow k).2 (show 1 - g ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hg1)
    (show g ∈ Set.Ici (0 : ℝ) from hg0) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * (1 - g) + (1 / 2 : ℝ) * g = 1 / 2 by ring] at hconv
  linarith

private lemma dichotomy_unit_of_forall_ge {k : ℕ} (hk : 2 ≤ k) {u : Fin k → ℝ}
    (huk : ∀ i, 1 / (k : ℝ) ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    2 * (1 / 2 : ℝ) ^ k ≤
      (1 / (k : ℝ)) * (∑ i : Fin k, (1 - u i) ^ k) + ∏ i : Fin k, u i := by
  obtain ⟨g, hgk, hg1, hgprod, hgsum⟩ := exists_geom_mean_pow_sub_le hk (by omega) huk hu1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hg0 : 0 ≤ g := (div_nonneg zero_le_one hk_pos.le).trans hgk
  have hgsum' : (1 - g) ^ k ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (1 - u i) ^ k := by
    have hmul := mul_le_mul_of_nonneg_left hgsum (one_div_nonneg.mpr hk_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hk_pos.ne', one_mul] at hmul
  linarith [two_mul_half_pow_le_one_sub_pow_add_pow k hg0 hg1]

private lemma dichotomy_unit_three {u : Fin 3 → ℝ} (hu1 : ∀ i, u i ≤ 1) :
    2 * (1 / 2 : ℝ) ^ 3 ≤
      (1 / (3 : ℝ)) * (∑ i : Fin 3, (1 - u i) ^ 3) + ∏ i : Fin 3, u i := by
  rw [Fin.sum_univ_three, Fin.prod_univ_three]
  let a : ℝ := 1 - u 0; let b : ℝ := 1 - u 1; let c : ℝ := 1 - u 2
  have ha0 : 0 ≤ a := sub_nonneg.mpr (hu1 0)
  have hb0 : 0 ≤ b := sub_nonneg.mpr (hu1 1)
  have hc0 : 0 ≤ c := sub_nonneg.mpr (hu1 2)
  let s : ℝ := a + b + c
  let q : ℝ := (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2
  have hident : a ^ 3 + b ^ 3 + c ^ 3 + 3 * u 0 * u 1 * u 2 - 3 / 4 =
      (s - 3 / 2) ^ 2 + (s - 1) * (q / 2) := by simp only [a, b, c, s, q]; ring
  suffices h : 0 ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * u 0 * u 1 * u 2 - 3 / 4 by
    change 2 * (1 / 2 : ℝ) ^ 3 ≤ (1 / 3) * (a ^ 3 + b ^ 3 + c ^ 3) + u 0 * u 1 * u 2; linarith
  rw [hident]
  by_cases hs : 1 ≤ s
  · have hq0 : 0 ≤ q := by positivity
    nlinarith [sq_nonneg (s - 3 / 2)]
  · have hs_lt : s < 1 := lt_of_not_ge hs
    have hs0 : 0 ≤ s := by positivity
    have hq_le : q / 2 ≤ s ^ 2 := by
      have hdiff : s ^ 2 - q / 2 = 3 * (a * b + b * c + c * a) := by simp only [s, q]; ring
      nlinarith
    have hmul : (s - 1) * s ^ 2 ≤ (s - 1) * (q / 2) :=
      mul_le_mul_of_nonpos_left hq_le (by linarith)
    have hpoly : (s - 3 / 2) ^ 2 + (s - 1) * s ^ 2 = (1 - s) * (2 - s - s ^ 2) + 1 / 4 := by ring
    have hfactor : 0 ≤ 2 - s - s ^ 2 := by nlinarith
    nlinarith

private lemma four_var_single_small_aux {a b : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (hb4 : 1 / 4 ≤ b) (hb1 : b ≤ 1) :
    1 / 2 ≤ (1 - a) ^ 4 + 3 * (1 - b) ^ 4 + 4 * a * b ^ 3 := by
  have hb0 : 0 ≤ b := by linarith
  have h1b0 : 0 ≤ 1 - b := by linarith
  let d : ℝ := 1 / 4 - a
  have hd0 : 0 ≤ d := sub_nonneg.mpr ha4
  by_cases hb34 : 3 / 4 ≤ b
  · have hb_cube : (27 / 64 : ℝ) ≤ b ^ 3 := by
      simpa [(by norm_num : (3 / 4 : ℝ) ^ 3 = 27 / 64)] using
        pow_le_pow_left₀ (by norm_num) hb34 3
    have h1b_pow : 0 ≤ (1 - b) ^ 4 := by positivity
    have ha_poly : (1 - a) ^ 4 + 4 * a * (27 / 64) =
        189 / 256 + (27 / 8) * d ^ 2 + 3 * d ^ 3 + d ^ 4 := by simp only [d]; ring
    have hd_pos : 0 ≤ (27 / 8) * d ^ 2 + 3 * d ^ 3 + d ^ 4 := by positivity
    nlinarith
  · have hb_le : b ≤ 3 / 4 := le_of_not_ge hb34
    have hb_cube : b ^ 3 ≤ 27 / 64 := by
      simpa [(by norm_num : (3 / 4 : ℝ) ^ 3 = 27 / 64)] using
        pow_le_pow_left₀ hb0 hb_le 3
    have hdecomp : (1 - a) ^ 4 + 3 * (1 - b) ^ 4 + 4 * a * b ^ 3 =
        (81 / 256 + 3 * (1 - b) ^ 4 + b ^ 3) + d * (27 / 16 - 4 * b ^ 3) +
          (27 / 8) * d ^ 2 + 3 * d ^ 3 + d ^ 4 := by simp only [d]; ring
    have hd_nonneg : 0 ≤ d * (27 / 16 - 4 * b ^ 3) + (27 / 8) * d ^ 2 + 3 * d ^ 3 + d ^ 4 := by
      have h27 : 0 ≤ 27 / 16 - 4 * b ^ 3 := by linarith
      positivity
    suffices hb_bound : 47 / 256 ≤ 3 * (1 - b) ^ 4 + b ^ 3 by linarith
    by_cases hb12 : b ≤ 1 / 2
    · have h1b_pow : (1 / 16 : ℝ) ≤ (1 - b) ^ 4 :=
        (by norm_num : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4).trans_le
          (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
      have hb3_nonneg : 0 ≤ b ^ 3 := by positivity
      linarith
    · by_cases hb35 : b ≤ 3 / 5
      · have h1b_pow : (16 / 625 : ℝ) ≤ (1 - b) ^ 4 :=
          (by norm_num : (16 / 625 : ℝ) = (2 / 5 : ℝ) ^ 4).trans_le
            (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
        have hb3_ge : (1 / 8 : ℝ) ≤ b ^ 3 :=
          (by norm_num : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3).trans_le
            (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
        linarith
      · have hb3_ge : (27 / 125 : ℝ) ≤ b ^ 3 :=
          (by norm_num : (27 / 125 : ℝ) = (3 / 5 : ℝ) ^ 3).trans_le
            (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
        have h1b_pow : 0 ≤ (1 - b) ^ 4 := by positivity
        linarith

private lemma dichotomy_unit_four {u : Fin 4 → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    2 * (1 / 2 : ℝ) ^ 4 ≤
      (1 / (4 : ℝ)) * (∑ i : Fin 4, (1 - u i) ^ 4) + ∏ i : Fin 4, u i := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ u i < 1 / 4
  rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
  · refine dichotomy_unit_of_forall_ge (by omega) (fun i ↦ ?_) hu1
    have hi : i ∉ S := by rw [Finset.card_eq_zero.mp hS0]; exact Finset.notMem_empty i
    simpa [S] using hi
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hSpos) with hS1 | hS2
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hS1.symm
      have hi₀_mem : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
      have hui₀ : u i₀ < 1 / 4 := (Finset.mem_filter.mp hi₀_mem).2
      let v : Fin 3 → ℝ := fun j ↦ u (i₀.succAbove j)
      have hv4 : ∀ j : Fin 3, 1 / ((4 : ℕ) : ℝ) ≤ v j := by
        intro j
        by_contra! hlt
        have hjS : i₀.succAbove j ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num at hlt; exact hlt⟩
        rw [hi₀, Finset.mem_singleton] at hjS
        exact Fin.succAbove_ne i₀ j hjS
      have hv1 : ∀ j : Fin 3, v j ≤ 1 := fun j ↦ hu1 (i₀.succAbove j)
      obtain ⟨b, hb4, hb1, hbprod, hbsum⟩ :=
        exists_geom_mean_pow_sub_le (k := 4) (m := 3) (by omega) (by omega) hv4 hv1
      rw [Fin.sum_univ_succAbove _ i₀, Fin.prod_univ_succAbove _ i₀]
      change 2 * (1 / 2 : ℝ) ^ 4 ≤
        (1 / 4) * ((1 - u i₀) ^ 4 + ∑ j : Fin 3, (1 - v j) ^ 4) + u i₀ * ∏ j : Fin 3, v j
      rw [← hbprod]
      norm_num at hb4 hbsum ⊢
      have hmain := four_var_single_small_aux (hu0 i₀) hui₀.le hb4 hb1
      linarith
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hS2
      have hui : u i < 1 / 4 := (Finset.mem_filter.mp hi).2
      have huj : u j < 1 / 4 := (Finset.mem_filter.mp hj).2
      have hi_pow : (81 / 256 : ℝ) ≤ (1 - u i) ^ 4 := by
        simpa [ (by norm_num : (3 / 4 : ℝ) ^ 4 = 81 / 256) ] using
          pow_le_pow_left₀ (by norm_num) (by linarith : (3 / 4 : ℝ) ≤ 1 - u i) 4
      have hj_pow : (81 / 256 : ℝ) ≤ (1 - u j) ^ 4 := by
        simpa [ (by norm_num : (3 / 4 : ℝ) ^ 4 = 81 / 256) ] using
          pow_le_pow_left₀ (by norm_num) (by linarith : (3 / 4 : ℝ) ≤ 1 - u j) 4
      have hpair_eq :
          ∑ r ∈ ({i, j} : Finset (Fin 4)), (1 - u r) ^ 4 = (1 - u i) ^ 4 + (1 - u j) ^ 4 :=
        Finset.sum_pair hij
      have hpair : (1 - u i) ^ 4 + (1 - u j) ^ 4 ≤ ∑ r : Fin 4, (1 - u r) ^ 4 := by
        rw [← hpair_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun r _ _ ↦ by positivity
      have hprod0 : 0 ≤ ∏ r : Fin 4, u r := Finset.prod_nonneg fun r _ ↦ hu0 r
      linarith

private lemma one_sub_inv_pow_mono {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (k : ℝ)) ^ k ≤ (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let d : ℝ := (k : ℝ) ^ 2 - 1
  have hd_pos : 0 < d := by simp only [d]; nlinarith
  have hstep_base :
      1 - 1 / ((k + 1 : ℕ) : ℝ) = (1 - 1 / (k : ℝ)) * (1 + 1 / d) := by
    rw [Nat.cast_add, Nat.cast_one]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    field_simp [hd_ne, hk_pos.ne', hk1_pos.ne']
    simp only [d]
    ring
  have hbern : 1 + (k : ℝ) * (1 / d) ≤ (1 + 1 / d) ^ k :=
    one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hd_pos.le]) k
  have hprod_ge_one : 1 ≤ (1 + (k : ℝ) * (1 / d)) * (1 - 1 / ((k + 1 : ℕ) : ℝ)) := by
    have hdenom : 0 < d * ((k : ℝ) + 1) := mul_pos hd_pos hk1_pos
    have hd_ne : d ≠ 0 := hd_pos.ne'
    rw [show 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k : ℝ) + 1) by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring]
    have hfrac :
        (1 + (k : ℝ) * (1 / d)) * ((k : ℝ) / ((k : ℝ) + 1)) =
          ((d + (k : ℝ)) * (k : ℝ)) / (d * ((k : ℝ) + 1)) := by
      field_simp [hd_ne, hk1_pos.ne']
    rw [hfrac, one_le_div hdenom]
    simp only [d]
    nlinarith
  have h1k_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ)) hk_pos.le]
  have h1k1_nonneg : 0 ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) hk1_pos.le]
  calc
    (1 - 1 / (k : ℝ)) ^ k
      ≤ (1 - 1 / (k : ℝ)) ^ k * ((1 + (k : ℝ) * (1 / d)) * (1 - 1 / ((k + 1 : ℕ) : ℝ))) :=
        le_mul_of_one_le_right (pow_nonneg h1k_nonneg k) hprod_ge_one
    _ ≤ (1 - 1 / (k : ℝ)) ^ k * ((1 + 1 / d) ^ k * (1 - 1 / ((k + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbern h1k1_nonneg)
          (pow_nonneg h1k_nonneg k)
    _ = ((1 - 1 / (k : ℝ)) * (1 + 1 / d)) ^ k * (1 - 1 / ((k + 1 : ℕ) : ℝ)) := by
        rw [mul_pow, mul_assoc]
    _ = (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by rw [← hstep_base, pow_succ]

private lemma four_fifths_pow_five_le_one_sub_inv_pow {k : ℕ} (hk : 5 ≤ k) :
    (4 / 5 : ℝ) ^ 5 ≤ (1 - 1 / (k : ℝ)) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => exact ih.trans (one_sub_inv_pow_mono (by omega))

private lemma two_mul_natCast_mul_half_pow_le {k : ℕ} (hk : 5 ≤ k) :
    2 * (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 5 / 16 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      calc
        2 * ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
          = ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
        _ ≤ 2 * (m : ℝ) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right (by linarith) hpow
        _ ≤ 5 / 16 := ih

/-- Normalized `[0, 1]` dichotomy inequality: for `1 ≤ k` and `u : Fin k → ℝ` with
`0 ≤ u i ≤ 1`, the average of `(1 - u i) ^ k` plus the product `∏ i, u i` is at least
`2 * (1 / 2) ^ k`. -/
theorem two_mul_half_pow_le_avg_one_sub_pow_add_prod {k : ℕ} (hk : 1 ≤ k)
    {u : Fin k → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    2 * (1 / 2 : ℝ) ^ k ≤
      (1 / (k : ℝ)) * (∑ i : Fin k, (1 - u i) ^ k) + ∏ i : Fin k, u i := by
  match k, hk with
  | 1, _ => rw [Fin.sum_univ_one, Fin.prod_univ_one]; norm_num
  | 2, _ => rw [Fin.sum_univ_two, Fin.prod_univ_two]; nlinarith [sq_nonneg (u 0 + u 1 - 1)]
  | 3, _ => exact dichotomy_unit_three hu1
  | 4, _ => exact dichotomy_unit_four hu0 hu1
  | m + 5, _ =>
      let k := m + 5
      change 2 * (1 / 2 : ℝ) ^ k ≤
        (1 / (k : ℝ)) * (∑ i : Fin k, (1 - u i) ^ k) + ∏ i : Fin k, u i
      by_cases hall : ∀ i : Fin k, 1 / (k : ℝ) ≤ u i
      · exact dichotomy_unit_of_forall_ge (by omega) hall hu1
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have h1k_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          linarith [div_le_one_of_le₀ hk1 hk_pos.le]
        have hterm : (1 - 1 / (k : ℝ)) ^ k ≤ (1 - u i₀) ^ k :=
          pow_le_pow_left₀ h1k_nonneg (by linarith) k
        have hsum_ge : (1 - u i₀) ^ k ≤ ∑ i : Fin k, (1 - u i) ^ k :=
          Finset.single_le_sum (fun i _ ↦ pow_nonneg (sub_nonneg.mpr (hu1 i)) k)
            (Finset.mem_univ i₀)
        have hprod0 : 0 ≤ ∏ i : Fin k, u i := Finset.prod_nonneg fun i _ ↦ hu0 i
        have h45 := four_fifths_pow_five_le_one_sub_inv_pow (k := k) (by omega)
        have h516 := two_mul_natCast_mul_half_pow_le (k := k) (by omega)
        have hnum : (5 / 16 : ℝ) < (4 / 5 : ℝ) ^ 5 := by norm_num
        have hdiv : 2 * (1 / 2 : ℝ) ^ k ≤ (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ k := by
          rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]; linarith
        have hdiv2 : (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ k ≤
            (1 / (k : ℝ)) * ∑ i : Fin k, (1 - u i) ^ k :=
          mul_le_mul_of_nonneg_left (hterm.trans hsum_ge) (by positivity)
        linarith

/-- Dichotomy inequality for `1 ≤ k` and `x : Fin k → ℝ` with `0 ≤ x i ≤ t`:
`2 * (t / 2) ^ k ≤ (1 / k) * ∑ i, (t - x i) ^ k + ∏ i, x i`. -/
theorem two_mul_half_pow_le_avg_pow_sub_add_prod {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    {x : Fin k → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxt : ∀ i, x i ≤ t) :
    2 * (t / 2) ^ k ≤
      (1 / (k : ℝ)) * (∑ i : Fin k, (t - x i) ^ k) + ∏ i : Fin k, x i := by
  have ht0 : 0 ≤ t := (hx0 ⟨0, hk⟩).trans (hxt ⟨0, hk⟩)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hx_zero : ∀ i, x i = 0 := fun i ↦ le_antisymm (hxt i) (hx0 i)
    simp [hx_zero, zero_pow (Nat.ne_of_gt hk)]
  · let u : Fin k → ℝ := fun i ↦ x i / t
    have hu0 : ∀ i, 0 ≤ u i := fun i ↦ div_nonneg (hx0 i) ht_pos.le
    have hu1 : ∀ i, u i ≤ 1 := fun i ↦ (div_le_one ht_pos).mpr (hxt i)
    have hmul := mul_le_mul_of_nonneg_left
      (two_mul_half_pow_le_avg_one_sub_pow_add_prod hk hu0 hu1) (pow_nonneg ht_pos.le k)
    have hlhs : t ^ k * (2 * (1 / 2 : ℝ) ^ k) = 2 * (t / 2) ^ k := by
      rw [div_eq_mul_inv, mul_pow]; ring
    have hsum : t ^ k * ((1 / (k : ℝ)) * ∑ i : Fin k, (1 - u i) ^ k) =
        (1 / (k : ℝ)) * ∑ i : Fin k, (t - x i) ^ k := by
      rw [← mul_assoc, mul_comm (t ^ k), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_pow]; congr 1; simp only [u]; field_simp [ht_pos.ne']
    have hprod : t ^ k * ∏ i : Fin k, u i = ∏ i : Fin k, x i := by
      have htk : t ^ k = ∏ _i : Fin k, t := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [htk, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [u, mul_div_cancel₀ _ ht_pos.ne']
    linarith

/-- Sharpness witness at `k = 0`: the dichotomy inequality fails when `k = 0`, where the
left-hand side equals `2` and the right-hand side equals `1`. -/
theorem not_two_mul_half_pow_le_zero (t : ℝ) (x : Fin 0 → ℝ) :
    ¬ (2 * (t / 2) ^ 0 ≤
      (1 / ((0 : ℕ) : ℝ)) * (∑ i : Fin 0, (t - x i) ^ 0) + ∏ i : Fin 0, x i) := by
  simp

/-- Summed dichotomy alternative across a finite index set `J`: if `1 ≤ k` and
`0 ≤ e j i ≤ t` for all `j ∈ J` and `i : Fin k`, then either the double sum of `(t - e j i) ^ k`
is at least `(t / 2) ^ k * k * #J` or the sum of products `∏ i, e j i` is at least
`(t / 2) ^ k * #J`. -/
theorem sum_pow_sub_ge_or_sum_prod_ge {ι : Type*} {J : Finset ι} {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} {e : ι → Fin k → ℝ} (he : ∀ j ∈ J, ∀ i, 0 ≤ e j i ∧ e j i ≤ t) :
    (t / 2) ^ k * (k : ℝ) * (#J : ℝ) ≤ ∑ j ∈ J, ∑ i : Fin k, (t - e j i) ^ k ∨
      (t / 2) ^ k * (#J : ℝ) ≤ ∑ j ∈ J, ∏ i : Fin k, e j i := by
  have hsum :
      ∑ _j ∈ J, (2 * (t / 2) ^ k) ≤
        ∑ j ∈ J, ((1 / (k : ℝ)) * (∑ i : Fin k, (t - e j i) ^ k) + ∏ i : Fin k, e j i) :=
    Finset.sum_le_sum fun j hj ↦
      two_mul_half_pow_le_avg_pow_sub_add_prod hk
        (fun i ↦ (he j hj i).1) (fun i ↦ (he j hj i).2)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_contra! hlt
  rcases hlt with ⟨h1, h2⟩
  have h1' : (1 / (k : ℝ)) * ∑ j ∈ J, ∑ i : Fin k, (t - e j i) ^ k < (t / 2) ^ k * (#J : ℝ) := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hk_pos]
    linarith
  linarith

/-! ### Elementary symmetric degree-product bound (Subsection 2.3, Lemma 9) -/

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (A : Finset ι) {y : ι → ℝ}
    (hy0 : ∀ i ∈ A, 0 ≤ y i) (hy1 : ∀ i ∈ A, y i ≤ 1) :
    1 - ∑ i ∈ A, y i ≤ ∏ i ∈ A, (1 - y i) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hya0 : 0 ≤ y a := hy0 a (Finset.mem_insert_self a B)
      have hya1 : y a ≤ 1 := hy1 a (Finset.mem_insert_self a B)
      have hyB0 : ∀ i ∈ B, 0 ≤ y i := fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi)
      have hyB1 : ∀ i ∈ B, y i ≤ 1 := fun i hi ↦ hy1 i (Finset.mem_insert_of_mem hi)
      by_cases hsum : ∑ i ∈ B, y i ≤ 1
      · have hprod_ge := mul_le_mul_of_nonneg_left (ih hyB0 hyB1) (sub_nonneg.mpr hya1)
        have hsum_nonneg : 0 ≤ ∑ i ∈ B, y i := Finset.sum_nonneg hyB0
        nlinarith
      · have hprod_nonneg : 0 ≤ (1 - y a) * ∏ i ∈ B, (1 - y i) :=
          mul_nonneg (sub_nonneg.mpr hya1)
            (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hyB1 i hi))
        linarith

private lemma prod_range_sub_eq_factorial (r : ℕ) :
    (∏ j ∈ Finset.range r, (((r + 1 - j : ℕ) : ℝ))) = ((r + 1).factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih, Nat.factorial_succ (m + 1), Nat.cast_mul, mul_comm]

private lemma lovaszChoose_sum_le_prod_self {k : ℕ} {x : Fin k → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    lovaszChoose (∑ i : Fin k, x i) k ≤ ∏ i : Fin k, x i := by
  rcases k with _ | r
  · simp
  · let S : ℝ := ∑ i : Fin (r + 1), x i
    by_cases hS : ((r : ℕ) : ℝ) ≤ S
    · have hk1 : 1 ≤ r + 1 := Nat.succ_pos r
      have hS' : (((r + 1) - 1 : ℕ) : ℝ) ≤ S := by simpa using hS
      rw [lovaszChoose_eq_ringChoose_of_le hk1 hS', ringChoose_real_eq_prod_div_factorial]
      let s : ℝ := ∑ i : Fin (r + 1), (1 - x i)
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hx1 i)
      have hS_eq : S = ((r + 1 : ℕ) : ℝ) - s := by
        simp only [S, s, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      have hs1 : s ≤ 1 := by
        have : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) - s := by simpa [hS_eq] using hS
        rw [Nat.cast_add, Nat.cast_one] at this
        linarith
      have hprod_le :
          (∏ j ∈ Finset.range (r + 1), (S - (j : ℝ))) ≤
            (((r + 1).factorial : ℝ)) * (1 - s) := by
        rw [Finset.prod_range_succ, hS_eq]
        have hlast : (((r + 1 : ℕ) : ℝ) - s - (r : ℝ)) = 1 - s := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [hlast, ← prod_range_sub_eq_factorial r]
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_))
          (sub_nonneg.mpr hs1)
        · have hjr : j < r := Finset.mem_range.mp hj
          have hj_cast : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hjr
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        · have hjr : j ≤ r + 1 := (Finset.mem_range.mp hj).le.trans (Nat.le_succ r)
          rw [Nat.cast_sub hjr]
          linarith
      have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hring_le : (∏ j ∈ Finset.range (r + 1), (S - (j : ℝ))) / ((r + 1).factorial : ℝ) ≤
          1 - s := by
        rwa [div_le_iff₀ hfac_pos, mul_comm]
      have hweier : 1 - s ≤ ∏ i : Fin (r + 1), x i := by
        have hw := one_sub_sum_le_prod_one_sub (Finset.univ : Finset (Fin (r + 1)))
          (y := fun i ↦ 1 - x i) (fun i _ ↦ sub_nonneg.mpr (hx1 i))
          (fun i _ ↦ sub_le_self 1 (hx0 i))
        simpa only [s, sub_sub_cancel] using hw
      exact hring_le.trans hweier
    · have hlt : S < (((r + 1) - 1 : ℕ) : ℝ) := by simpa using lt_of_not_ge hS
      rw [lovaszChoose_eq_zero_of_lt (Nat.succ_pos r) hlt]
      exact Finset.prod_nonneg fun i _ ↦ hx0 i

private lemma lovaszChoose_add_one_le (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    lovaszChoose (x + 1) k ≤ lovaszChoose x k + lovaszChoose x (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, lovaszChoose_zero_right]
    by_cases hx1 : 0 ≤ x + 1
    · rw [show lovaszChoose (x + 1) 1 = x + 1 from lovaszChoose_one_right_of_nonneg hx1]
      by_cases hx0 : 0 ≤ x
      · rw [lovaszChoose_one_right_of_nonneg hx0]
      · have h0 : lovaszChoose x 1 = 0 :=
          lovaszChoose_eq_zero_of_lt le_rfl (by simpa using lt_of_not_ge hx0)
        rw [h0]
        linarith
    · rw [lovaszChoose_eq_zero_of_lt le_rfl (by simpa using lt_of_not_ge hx1)]
      linarith [lovaszChoose_nonneg x 1]
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    change lovaszChoose (x + 1) (r + 2) ≤ lovaszChoose x (r + 2) + lovaszChoose x (r + 1)
    by_cases hxr : ((r : ℕ) : ℝ) ≤ x
    · by_cases hxr1 : ((r + 1 : ℕ) : ℝ) ≤ x
      · have hx1_ge : (((r + 2) - 1 : ℕ) : ℝ) ≤ x + 1 := by
          change ((r + 1 : ℕ) : ℝ) ≤ x + 1
          linarith
        have hx_ge2 : (((r + 2) - 1 : ℕ) : ℝ) ≤ x := hxr1
        have hx_ge1 : (((r + 1) - 1 : ℕ) : ℝ) ≤ x := hxr
        rw [lovaszChoose_eq_ringChoose_of_le (by omega) hx1_ge,
          lovaszChoose_eq_ringChoose_of_le (by omega) hx_ge2,
          lovaszChoose_eq_ringChoose_of_le (by omega) hx_ge1,
          Ring.choose_succ_succ x (r + 1), add_comm]
      · have hxr1_lt : x < ((r + 1 : ℕ) : ℝ) := lt_of_not_ge hxr1
        have hx1_ge : (((r + 2) - 1 : ℕ) : ℝ) ≤ x + 1 := by
          change ((r + 1 : ℕ) : ℝ) ≤ x + 1
          simp only [Nat.cast_add, Nat.cast_one]
          linarith
        have hx_lt2 : x < (((r + 2) - 1 : ℕ) : ℝ) := hxr1_lt
        have hx_ge1 : (((r + 1) - 1 : ℕ) : ℝ) ≤ x := hxr
        rw [lovaszChoose_eq_ringChoose_of_le (by omega) hx1_ge,
          lovaszChoose_eq_zero_of_lt (by omega) hx_lt2, zero_add,
          lovaszChoose_eq_ringChoose_of_le (by omega) hx_ge1]
        have hrel : Ring.choose (x + 1) (r + 2) =
            ((x + 1) / ((r + 2 : ℕ) : ℝ)) * Ring.choose x (r + 1) := by
          rw [ringChoose_real_eq_prod_div_factorial, ringChoose_real_eq_prod_div_factorial,
            Finset.prod_range_succ' _ (r + 1), Nat.factorial_succ (r + 1)]
          simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub,
            Nat.cast_mul]
          field_simp; ring
        rw [hrel]
        have hrc_nonneg : 0 ≤ Ring.choose x (r + 1) :=
          ringChoose_nonneg_of_le (by omega) hx_ge1
        have hratio_le : (x + 1) / ((r + 2 : ℕ) : ℝ) ≤ 1 := by
          refine div_le_one_of_le₀ ?_ (by positivity)
          push_cast at hxr1_lt ⊢; linarith
        exact mul_le_of_le_one_left hrc_nonneg hratio_le
    · have hxr_lt : x < ((r : ℕ) : ℝ) := lt_of_not_ge hxr
      have hx1_lt : x + 1 < (((r + 2) - 1 : ℕ) : ℝ) := by
        change x + 1 < ((r + 1 : ℕ) : ℝ)
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
      rw [lovaszChoose_eq_zero_of_lt (by omega) hx1_lt]
      positivity [lovaszChoose_nonneg x (r + 2), lovaszChoose_nonneg x (r + 1)]

private lemma lovaszChoose_add_le_of_mem_Icc (x : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    lovaszChoose (x + t) k ≤ lovaszChoose x k + t * lovaszChoose x (k - 1) := by
  have hconv := (convexOn_univ_lovaszChoose k).2 (Set.mem_univ x) (Set.mem_univ (x + 1))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hconv
  have hmid : (1 - t) * x + t * (x + 1) = x + t := by ring
  rw [hmid] at hconv
  have hstep := mul_le_mul_of_nonneg_left (lovaszChoose_add_one_le x hk) ht0
  linarith

private lemma sum_powersetCard_succ_fin (m r : ℕ) (x : Fin (m + 1) → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (r + 1), ∏ i ∈ S, x i) =
      (∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard (r + 1), ∏ j ∈ U, x j.succ) +
        x 0 * ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ j ∈ U, x j.succ := by
  let s : Finset (Fin (m + 1)) := (Finset.univ : Finset (Fin m)).map (Fin.succEmb m)
  have h0s : (0 : Fin (m + 1)) ∉ s := by
    simp [s]
  have huniv : (Finset.univ : Finset (Fin (m + 1))) = insert 0 s := by
    rw [Fin.univ_succ, Finset.cons_eq_insert]
    rfl
  rw [huniv, Finset.powersetCard_succ_insert h0s r]
  have hdisj : Disjoint (s.powersetCard (r + 1)) ((s.powersetCard r).image (insert 0)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨A, _, rfl⟩
    exact h0s ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self 0 A))
  rw [Finset.sum_union hdisj]
  have himg :
      (∑ T ∈ (s.powersetCard r).image (insert 0), ∏ i ∈ T, x i) =
        x 0 * ∑ A ∈ s.powersetCard r, ∏ i ∈ A, x i := by
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      exact Finset.prod_insert fun h0 ↦ h0s ((Finset.mem_powersetCard.mp hA).1 h0)
    · intro A hA B hB hAB
      have h0A : (0 : Fin (m + 1)) ∉ A := fun h0 ↦ h0s ((Finset.mem_powersetCard.mp hA).1 h0)
      have h0B : (0 : Fin (m + 1)) ∉ B := fun h0 ↦ h0s ((Finset.mem_powersetCard.mp hB).1 h0)
      simpa [Finset.erase_insert h0A, Finset.erase_insert h0B] using
        congrArg (fun U : Finset (Fin (m + 1)) ↦ U.erase 0) hAB
  rw [himg]
  have hmap : ∀ n : ℕ,
      (∑ A ∈ s.powersetCard n, ∏ i ∈ A, x i) =
        ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard n, ∏ j ∈ U, x j.succ := by
    intro n
    simp only [s, Finset.powersetCard_map, Finset.sum_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.prod_map]
    rfl
  rw [hmap (r + 1), hmap r]

/-- Elementary symmetric degree-product bound (`powersetCard` form): for `k ≤ ℓ` and
`x : Fin ℓ → ℝ` with `0 ≤ x i ≤ 1`, `lovaszChoose (∑ i, x i) k` is at most the `k`-th elementary
symmetric polynomial `∑ S ∈ univ.powersetCard k, ∏ i ∈ S, x i`. -/
theorem lovaszChoose_sum_le_sum_powersetCard_prod {k ℓ : ℕ} (hk : k ≤ ℓ)
    {x : Fin ℓ → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    lovaszChoose (∑ i : Fin ℓ, x i) k ≤
      ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard k, ∏ i ∈ S, x i := by
  induction ℓ generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ m ih =>
      rcases k with _ | r
      · simp
      · rcases Nat.of_le_succ hk with hkm | hkeq
        · rw [sum_powersetCard_succ_fin m r x, Fin.sum_univ_succ]
          let c : ℝ := ∑ j : Fin m, x j.succ
          have step1 : lovaszChoose (x 0 + c) (r + 1) ≤
              lovaszChoose c (r + 1) + x 0 * lovaszChoose c r := by
            rw [add_comm (x 0) c]
            simpa using lovaszChoose_add_le_of_mem_Icc c (hx0 0) (hx1 0) (Nat.succ_pos r)
          have ih1 := ih hkm (x := fun j ↦ x j.succ) (fun j ↦ hx0 j.succ) (fun j ↦ hx1 j.succ)
          have ih2 := ih (Nat.le_of_succ_le hkm) (x := fun j ↦ x j.succ)
            (fun j ↦ hx0 j.succ) (fun j ↦ hx1 j.succ)
          linarith [mul_le_mul_of_nonneg_left ih2 (hx0 0)]
        · obtain rfl : r = m := Nat.succ.inj hkeq
          have hpow :
              (Finset.univ : Finset (Fin (r + 1))).powersetCard (r + 1) = {Finset.univ} := by
            simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (r + 1)))
          rw [hpow, Finset.sum_singleton]
          exact lovaszChoose_sum_le_prod_self hx0 hx1

/-- Elementary symmetric degree-product bound (strictly increasing tuple form): for `k ≤ ℓ` and
`x : Fin ℓ → ℝ` with `0 ≤ x i ≤ 1`, `lovaszChoose (∑ i, x i) k` is at most
`∑ f ∈ univ.filter StrictMono, ∏ j : Fin k, x (f j)`. -/
theorem lovaszChoose_sum_le_sum_strictMono_prod {k ℓ : ℕ} (hk : k ≤ ℓ)
    {x : Fin ℓ → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    lovaszChoose (∑ i : Fin ℓ, x i) k ≤
      ∑ f ∈ (Finset.univ : Finset (Fin k → Fin ℓ)).filter StrictMono, ∏ j : Fin k, x (f j) := by
  refine (lovaszChoose_sum_le_sum_powersetCard_prod hk hx0 hx1).trans (le_of_eq ?_)
  symm
  refine Finset.sum_bij (fun f _ ↦ Finset.univ.image f) ?_ ?_ ?_ ?_
  · intro f hf
    have hmono : StrictMono f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard, Finset.card_image_of_injective _ hmono.injective,
      Finset.card_univ, Fintype.card_fin]
    exact ⟨Finset.subset_univ _, rfl⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    have hm₁ : StrictMono f₁ := (Finset.mem_filter.mp hf₁).2
    have hm₂ : StrictMono f₂ := (Finset.mem_filter.mp hf₂).2
    have hc₁ : #(Finset.univ.image f₁) = k := by
      rw [Finset.card_image_of_injective _ hm₁.injective, Finset.card_univ, Fintype.card_fin]
    have hmem₁ : ∀ j, f₁ j ∈ Finset.univ.image f₁ :=
      fun j ↦ Finset.mem_image_of_mem f₁ (Finset.mem_univ j)
    have hmem₂ : ∀ j, f₂ j ∈ Finset.univ.image f₁ := by
      rw [heq]; exact fun j ↦ Finset.mem_image_of_mem f₂ (Finset.mem_univ j)
    rw [Finset.orderEmbOfFin_unique hc₁ hmem₁ hm₁, Finset.orderEmbOfFin_unique hc₁ hmem₂ hm₂]
  · intro S hS
    have hScard : #S = k := (Finset.mem_powersetCard.mp hS).2
    exact ⟨⇑(S.orderEmbOfFin hScard),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin hScard).strictMono⟩,
      Finset.image_orderEmbOfFin_univ S hScard⟩
  · intro f hf
    exact (Finset.prod_image fun _ _ _ _ h ↦ (Finset.mem_filter.mp hf).2.injective h).symm

/-- Raw `Ring.choose` form of the degree-product bound when `((k - 1 : ℕ) : ℝ) ≤ ∑ i, x i`. -/
theorem ringChoose_sum_le_sum_powersetCard_prod {k ℓ : ℕ} (hk : k ≤ ℓ)
    {x : Fin ℓ → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hsum : ((k - 1 : ℕ) : ℝ) ≤ ∑ i : Fin ℓ, x i) :
    Ring.choose (∑ i : Fin ℓ, x i) k ≤
      ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard k, ∏ i ∈ S, x i := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rw [← lovaszChoose_eq_ringChoose_of_le hkpos hsum]
    exact lovaszChoose_sum_le_sum_powersetCard_prod hk hx0 hx1

/-- Scaled binomial lower bound for large cliques: when `1 ≤ k`, `0 < ξ < 1`, `0 ≤ α`,
`4 * α < ξ`, and `((1 + ξ) * k) / (ξ - 4 * α) ≤ t`, one has
`2⁻¹ ^ k * (1 - k * ξ) * (t.choose k) ≤ lovaszChoose ((1 / 2) * (1 - 4 * α) * t) k`. -/
theorem two_inv_pow_mul_one_sub_mul_choose_le_lovaszChoose {k : ℕ} (hk : 1 ≤ k)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hαξ : 4 * α < ξ)
    {t : ℕ} (ht : ((1 + ξ) * (k : ℝ)) / (ξ - 4 * α) ≤ (t : ℝ)) :
    (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (t.choose k : ℝ) ≤
      lovaszChoose ((1 / 2) * (1 - 4 * α) * (t : ℝ)) k := by
  have hdiff_pos : 0 < ξ - 4 * α := sub_pos.mpr hαξ
  have h1ξ_pos : 0 < 1 + ξ := add_pos zero_lt_one hξ0
  have ht_mul : (1 + ξ) * (k : ℝ) ≤ (ξ - 4 * α) * (t : ℝ) := by
    linarith [(div_le_iff₀ hdiff_pos).mp ht]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkt_real : (k : ℝ) < (t : ℝ) :=
    lt_of_mul_lt_mul_left
      ((mul_lt_mul_of_pos_right (by linarith [hα0] : ξ - 4 * α < 1 + ξ) hk_pos).trans_le ht_mul)
      hdiff_pos.le
  have hfactor : ∀ u : ℝ, u ≤ (k : ℝ) →
      (1 / 2) * (1 - ξ) * ((t : ℝ) - u) ≤ (1 / 2) * (1 - 4 * α) * (t : ℝ) - u := fun u hu ↦ by
    have hu_mul : (1 + ξ) * u ≤ (1 + ξ) * (k : ℝ) := mul_le_mul_of_nonneg_left hu h1ξ_pos.le
    have hident : ((1 / 2) * (1 - 4 * α) * (t : ℝ) - u) - (1 / 2) * (1 - ξ) * ((t : ℝ) - u) =
        (1 / 2) * ((ξ - 4 * α) * (t : ℝ) - (1 + ξ) * u) := by ring
    linarith
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have harg_ge : ((k - 1 : ℕ) : ℝ) ≤ (1 / 2) * (1 - 4 * α) * (t : ℝ) := by
    have h0 : 0 ≤ (1 / 2) * (1 - ξ) * ((t : ℝ) - ((k - 1 : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hξ1.le))
        (sub_nonneg.mpr (hk1_le.trans hkt_real.le))
    linarith [hfactor ((k - 1 : ℕ) : ℝ) hk1_le]
  rw [lovaszChoose_eq_ringChoose_of_le hk harg_ge, ringChoose_real_eq_prod_div_factorial,
    ← Ring.choose_natCast (R := ℝ) t k, ringChoose_real_eq_prod_div_factorial]
  have hprod_le :
      ((1 / 2 : ℝ) * (1 - ξ)) ^ k * (∏ i ∈ Finset.range k, ((t : ℝ) - (i : ℝ))) ≤
        ∏ i ∈ Finset.range k, ((1 / 2) * (1 - 4 * α) * (t : ℝ) - (i : ℝ)) := by
    rw [show ((1 / 2 : ℝ) * (1 - ξ)) ^ k = ∏ _i ∈ Finset.range k, ((1 / 2 : ℝ) * (1 - ξ)) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_)
      (fun i hi ↦ hfactor (i : ℝ) (by exact_mod_cast (Finset.mem_range.mp hi).le))
    have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hξ1.le)) (by linarith)
  have hbern : 1 - (k : ℝ) * ξ ≤ (1 - ξ) ^ k := by
    simpa [sub_eq_add_neg, mul_neg] using (one_add_mul_le_pow (a := -ξ) (by linarith [hξ1]) k)
  have htprod_nonneg : 0 ≤ ∏ i ∈ Finset.range k, ((t : ℝ) - (i : ℝ)) :=
    Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr <|
      (show (i : ℝ) ≤ (k : ℝ) by exact_mod_cast (Finset.mem_range.mp hi).le).trans hkt_real.le
  have hlhs_le :
      (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (∏ i ∈ Finset.range k, ((t : ℝ) - (i : ℝ))) ≤
        ((1 / 2 : ℝ) * (1 - ξ)) ^ k * (∏ i ∈ Finset.range k, ((t : ℝ) - (i : ℝ))) := by
    rw [show ((1 / 2 : ℝ) * (1 - ξ)) ^ k = (2 : ℝ)⁻¹ ^ k * (1 - ξ) ^ k by rw [mul_pow, one_div]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbern (by positivity)) htprod_nonneg
  simpa [mul_div_assoc] using
    div_le_div_of_nonneg_right (hlhs_le.trans hprod_le) (Nat.cast_nonneg k.factorial)

end Papers.arxiv_1808_03157

end

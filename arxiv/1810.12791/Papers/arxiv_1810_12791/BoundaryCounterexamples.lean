module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.RothTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary-Parameter Counterexamples (`arXiv:1810.12791`)

Formalizes compiling counterexamples demonstrating why extremal parameter normalizations,
group-size hypotheses, and sub-Bohr order relaxations in `Papers.arxiv_1810_12791` (see also
`README.md`, `## Formalization Notes`) are necessary:

- `not_rothCounting_log_one_div_alpha`: Theorem 5.8 written with $\log(1/\alpha)$ fails at
  $\alpha = 2/3$ for $A = \{0, 1\} \subset \mathbb{Z}/3\mathbb{Z}$
  (where $T(A) = 2 < 4 = |A|^2$ and $C (3/2) (\log(3/2))^C < \log 2$ for every $C > 0$).
- `not_roth_nonTrivial_threeAP_of_card_three`: Theorem 2.1's density threshold
  $(\log\log |G|)^C / \log |G|$ fails without a group-size lower bound (for
  $G = \mathbb{Z}/3\mathbb{Z}$ with $A = \{0, 1\}$ for every $C \ge 1$).
- `not_mainIterator_log_div_alpha`: Proposition 5.7 written with $d \log(d / \alpha)$ fails at
  $d = 1, \alpha = 1$ on $B = \{-1, 0, 1\} \subset \mathbb{Z}/5\mathbb{Z}$.
- `not_dilateTwo_narrow_le_self`: Proposition 5.7's proof step (line 484) applying Proposition 5.5
  to $2 \cdot B_\tau$ does not yield $2 \cdot B_\tau \le B$ under Definition 4.1, as witnessed on
  $B = \mathrm{Bohr}(\{\chi_1\}, 3/2) \subset \mathbb{Z}/5\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_1810_12791.not_rothCounting_log_one_div_alpha`
- `Papers.arxiv_1810_12791.not_roth_nonTrivial_threeAP_of_card_three`
- `Papers.arxiv_1810_12791.not_mainIterator_log_div_alpha`
- `Papers.arxiv_1810_12791.not_dilateTwo_narrow_le_self`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 2, Theorem 2.1 (`\label{thm:rothCounting}`, lines 173–177):
  `not_roth_nonTrivial_threeAP_of_card_three`.
- Section 4, Definitions 4.1 & 4.5 (lines 294, 321–323) and Section 5, Proposition 5.7
  (`\label{prop:mainIterator}`, lines 474–475, 484): `not_mainIterator_log_div_alpha`,
  `not_dilateTwo_narrow_le_self`.
- Section 5, Theorem 5.8 (line 492): `not_rothCounting_log_one_div_alpha`.
-/

public section

open Finset

namespace Papers.arxiv_1810_12791

/-! ### Counterexamples for Unnormalized Logarithms and Small Groups -/

section BoundaryCounterexamples

/-- Explicit counterexample on `ZMod 3` showing that writing $\log(1 / \alpha)$ instead of
$\log(2 / \alpha)$ in Theorem 5.8 (line 492) fails for every $C > 0$: for
$G = \mathbb{Z}/3\mathbb{Z}$ and $A = \{0, 1\}$ ($\alpha = 2/3$), $T(A) = 2$ and $|A|^2 = 4$,
whereas $C \alpha^{-1} (\log(1/\alpha))^C < 15/22 < \log 2$, so
$\exp(-C \alpha^{-1} (\log(1/\alpha))^C) |A|^2 > 2 = T(A)$. -/
theorem not_rothCounting_log_one_div_alpha :
    ¬ (∃ C > (0 : ℝ), ∀ {G : Type} [AddCommGroup G] [Fintype G],
      Odd (Fintype.card G) → ∀ {A : Finset G} {α : ℝ}, 0 < α →
      α * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
      Real.exp (-C * α⁻¹ * (Real.log (1 / α)) ^ C) * (#A : ℝ) ^ 2 ≤ threeAPCountSelf A) := by
  rintro ⟨C, hC, h⟩
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1, rfl⟩
  let A : Finset (ZMod 3) := {0, 1}
  have hcardA_nat : #A = 2 := by decide
  have hcardA : (#A : ℝ) = 2 := by exact_mod_cast hcardA_nat
  have hdens : (2 / 3 : ℝ) * (Fintype.card (ZMod 3) : ℝ) ≤ (#A : ℝ) := by
    rw [ZMod.card, hcardA]; norm_num
  have h3 := h hodd (A := A) (α := 2 / 3) (by norm_num) hdens
  have hcnt : threeAPCountSelf A = 2 := by
    have hnat :
        (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + z = (2 : ℕ) • y then 1 else 0) = 2 := by decide
    simp only [threeAPCountSelf_def, threeAPCount_def]
    exact_mod_cast hnat
  rw [hcnt, hcardA] at h3
  let u : ℝ := Real.log (3 / 2)
  have hu_pos : 0 < u := Real.log_pos (by norm_num)
  have hu_ub : u < 5 / 12 := by
    have hpow : (3 / 2 : ℝ) ^ (12 : ℕ) < Real.exp 5 := by
      have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (3 / 2 : ℝ) ^ (12 : ℕ) < (2718 / 1000 : ℝ) ^ (5 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (5 : ℕ) := pow_lt_pow_left₀ he (by positivity) (by norm_num)
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hl
    dsimp [u]
    linarith
  let L : ℝ := Real.log (1 / u)
  have hL_eq : L = -Real.log u := by dsimp [L]; rw [one_div, Real.log_inv]
  have hL_lb : 6 / 7 < L := by
    have h12_5 : (12 / 5 : ℝ) < 1 / u := by
      rw [lt_div_iff₀ hu_pos]; linarith
    have hlog12 : 6 / 7 < Real.log (12 / 5) := by
      have hpow : Real.exp 6 < (12 / 5 : ℝ) ^ (7 : ℕ) := by
        have he : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
          _ < (2719 / 1000 : ℝ) ^ (6 : ℕ) := pow_lt_pow_left₀ he (Real.exp_nonneg 1) (by norm_num)
          _ < (12 / 5 : ℝ) ^ (7 : ℕ) := by norm_num
      have hl := Real.log_lt_log (Real.exp_pos 6) hpow
      rw [Real.log_exp, Real.log_pow] at hl
      linarith
    exact hlog12.trans (Real.log_lt_log (by norm_num) h12_5)
  have hL_pos : 0 < L := by linarith
  have hCu_le : C * u ^ C ≤ Real.exp (-5 / 6) := by
    have hlogCL : Real.log (C * L) ≤ C * L - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hC hL_pos)
    have hlogLinv : Real.log L⁻¹ ≤ L⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hL_pos)
    have hLinv_le : L⁻¹ ≤ 7 / 6 := by
      rw [inv_le_comm₀ hL_pos (by norm_num)]; linarith
    have hsum : Real.log C + C * Real.log u ≤ -5 / 6 := by
      rw [Real.log_mul hC.ne' hL_pos.ne'] at hlogCL
      rw [Real.log_inv] at hlogLinv
      have hCL_eq : C * Real.log u = -(C * L) := by rw [hL_eq]; ring
      linarith
    have hprod_eq : C * u ^ C = Real.exp (Real.log C + C * Real.log u) := by
      rw [Real.exp_add, Real.exp_log hC, Real.rpow_def_of_pos hu_pos, mul_comm (Real.log u) C]
    rw [hprod_eq]
    exact Real.exp_le_exp.mpr hsum
  have hexp56_lt : Real.exp (-5 / 6) < 5 / 11 := by
    have hpow : (11 / 5 : ℝ) ^ (6 : ℕ) < Real.exp 5 := by
      have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (11 / 5 : ℝ) ^ (6 : ℕ) < (2718 / 1000 : ℝ) ^ (5 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (5 : ℕ) := pow_lt_pow_left₀ he (by positivity) (by norm_num)
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hl
    have hexp_gt : (11 / 5 : ℝ) < Real.exp (5 / 6) := by
      have h1 := Real.exp_lt_exp.mpr (by linarith : Real.log (11 / 5) < 5 / 6)
      rwa [Real.exp_log (by norm_num)] at h1
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 11 / 5) hexp_gt
    rw [← Real.exp_neg] at hinv
    norm_num at hinv
    simpa [neg_div] using hinv
  have hexp_gt_half :
      (1 / 2 : ℝ) < Real.exp (-C * (2 / 3 : ℝ)⁻¹ * (Real.log (1 / (2 / 3))) ^ C) := by
    have harg : -Real.log 2 < -C * (2 / 3 : ℝ)⁻¹ * (Real.log (1 / (2 / 3))) ^ C := by
      have h13 : (1 / (2 / 3 : ℝ)) = 3 / 2 := by norm_num
      rw [h13]
      change -Real.log 2 < -C * (2 / 3 : ℝ)⁻¹ * u ^ C
      have hCu_lt : C * (2 / 3 : ℝ)⁻¹ * u ^ C < 15 / 22 := by
        have h1 : C * u ^ C < 5 / 11 := lt_of_le_of_lt hCu_le hexp56_lt
        linarith
      linarith [Real.log_two_gt_d9]
    have h2 := Real.exp_lt_exp.mpr harg
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at h2
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  nlinarith

/-- Explicit counterexample on `ZMod 3` showing that for $C \ge 1$ (per Section 2's convention
$C \ge 1$), Theorem 2.1's threshold $\alpha \ge (\log\log |G|)^C / \log |G|$ fails when
$|G| = 3$: $A = \{0, 1\} \subset \mathbb{Z}/3\mathbb{Z}$ has density $2/3 > (\log\log 3)^C /
\log 3$ yet no non-trivial 3AP. -/
theorem not_roth_nonTrivial_threeAP_of_card_three :
    ¬ (∃ C ≥ (1 : ℝ), ∀ {G : Type} [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
      3 ≤ Fintype.card G → ∀ {A : Finset G},
        (Real.log (Real.log (Fintype.card G : ℝ))) ^ C / Real.log (Fintype.card G : ℝ) ≤
          (#A : ℝ) / (Fintype.card G : ℝ) →
        ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x + z = (2 : ℕ) • y ∧ ¬(x = y ∧ y = z)) := by
  rintro ⟨C, hC, h⟩
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1, rfl⟩
  let A : Finset (ZMod 3) := {0, 1}
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3) (by norm_num : (2 : ℝ) ^ 3 ≤ 3 ^ 2)
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_gt_d9]
  have hlog3_lt_6_5 : Real.log (3 : ℝ) < 6 / 5 := by
    have hexp : (3 : ℝ) < Real.exp (6 / 5 : ℝ) := by
      have h1 : (3 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (6 : ℕ) := by
        have he : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (3 : ℝ) ^ (5 : ℕ) < (2718 / 1000 : ℝ) ^ (6 : ℕ) := by norm_num
          _ < (Real.exp 1) ^ (6 : ℕ) := pow_lt_pow_left₀ he (by positivity) (by norm_num)
      have h5 : (3 : ℝ) ^ (5 : ℕ) < Real.exp (6 : ℝ) := by
        rwa [← Real.exp_nat_mul, mul_one] at h1
      have hrpow := Real.rpow_lt_rpow (by positivity) h5 (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_natCast (3 : ℝ) 5, ← Real.rpow_mul (by positivity), ← Real.exp_mul] at hrpow
      norm_num at hrpow
      exact hrpow
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_three hexp
  have hloglog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3_gt1
  have hloglog3_le_fifth : Real.log (Real.log (3 : ℝ)) ≤ 1 / 5 := by
    have hlog_sub := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (3 : ℝ))
    linarith
  have hpow_le : (Real.log (Real.log (3 : ℝ))) ^ C ≤ 1 / 5 := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hloglog3_pos (by linarith) hC
    rw [Real.rpow_one] at h1
    exact h1.trans hloglog3_le_fifth
  have hdens : (Real.log (Real.log (Fintype.card (ZMod 3) : ℝ))) ^ C /
      Real.log (Fintype.card (ZMod 3) : ℝ) ≤ (#A : ℝ) / (Fintype.card (ZMod 3) : ℝ) := by
    rw [ZMod.card]
    have hcardA_nat : #A = 2 := by decide
    have hcardA : (#A : ℝ) = 2 := by exact_mod_cast hcardA_nat
    rw [hcardA]
    calc (Real.log (Real.log ((3 : ℕ) : ℝ))) ^ C / Real.log ((3 : ℕ) : ℝ)
        ≤ (1 / 5 : ℝ) / Real.log (3 : ℝ) := by
          norm_num
          exact div_le_div_of_nonneg_right hpow_le (by linarith)
      _ ≤ (1 / 5 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hlog3_gt1.le
      _ ≤ (2 : ℝ) / 3 := by norm_num
  obtain ⟨x, hx, y, hy, z, hz, heq, hne⟩ := h hodd (by rw [ZMod.card]) hdens
  have hfree : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = (2 : ℕ) • b → a = b ∧ b = c := by
    decide
  exact hne (hfree x hx y hy z hz heq)

private noncomputable def zmodFiveFundChar : AddChar (ZMod 5) ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / 5)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← Complex.exp_add]
    have hval :
        ((a + b).val : ℂ) =
          (a.val : ℂ) + (b.val : ℂ) - 5 * (((a.val + b.val) / 5 : ℕ) : ℂ) := by
      have hmod : (a.val + b.val) % 5 + 5 * ((a.val + b.val) / 5) = a.val + b.val :=
        Nat.mod_add_div _ 5
      have hcast : (((a + b).val : ℕ) : ℂ) + 5 * (((a.val + b.val) / 5 : ℕ) : ℂ) =
          (a.val : ℂ) + (b.val : ℂ) := by
        rw [ZMod.val_add]; exact_mod_cast hmod
      linear_combination hcast
    rw [hval, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(((a.val + b.val) / 5 : ℕ) : ℤ), ?_⟩
    simp only [Int.cast_neg, Int.cast_natCast]
    ring

private lemma zmodFiveFundChar_norm_sub_one_sq (x : ZMod 5) :
    ‖zmodFiveFundChar x - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / 5) := by
  have harg : (2 * Real.pi * Complex.I * (x.val : ℂ) / 5 : ℂ) =
      (((2 * Real.pi * (x.val : ℝ) / 5 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  simp only [zmodFiveFundChar, AddChar.coe_mk]
  rw [harg, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm,
    Complex.norm_exp_ofReal_mul_I]
  simp only [map_one, mul_one, Complex.exp_ofReal_mul_I_re]
  ring

private lemma zmodFive_bohr_mem_iff {r : ℝ} (hr0 : 4 / 3 ≤ r) (hr1 : r ≤ 13 / 8) (x : ZMod 5) :
    ‖zmodFiveFundChar x - 1‖ ≤ r ↔ x ∈ ({0, 1, 4} : Finset (ZMod 5)) := by
  have hr_nn : 0 ≤ r := by linarith
  have hnorm_nn : 0 ≤ ‖zmodFiveFundChar x - 1‖ := norm_nonneg _
  have hsq_iff : ‖zmodFiveFundChar x - 1‖ ≤ r ↔ ‖zmodFiveFundChar x - 1‖ ^ 2 ≤ r ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ hnorm_nn h 2,
     fun h ↦ nonneg_le_nonneg_of_sq_le_sq hr_nn (by nlinarith)⟩
  rw [hsq_iff, zmodFiveFundChar_norm_sub_one_sq]
  have hpi : 0 < Real.pi := Real.pi_pos
  let θ : ℝ := 2 * Real.pi / 5
  let c : ℝ := Real.cos θ
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_half : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have hθ_pi : θ ≤ Real.pi := by dsimp [θ]; linarith
  have hhalf_pi : Real.pi / 2 ≤ Real.pi := by linarith
  have hc_pos : 0 < c := by
    have hlt := Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_pi⟩ ⟨by positivity, hhalf_pi⟩ hθ_half
    simpa [c] using hlt
  have hc_lt1 : c < 1 := by
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨hθ_pos.le, hθ_pi⟩ hθ_pos
    simpa [c] using hlt
  have hpoly : 4 * c ^ 2 + 2 * c - 1 = 0 := by
    have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
      have heq : 3 * θ = 2 * Real.pi - 2 * θ := by dsimp [θ]; ring
      rw [heq, Real.cos_sub]; simp
    rw [Real.cos_three_mul, Real.cos_two_mul] at h32
    have hfac : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
      change (Real.cos θ - 1) * (4 * Real.cos θ ^ 2 + 2 * Real.cos θ - 1) = 0
      linear_combination h32
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hc_lt1.ne)
  have hc_lb : 1 / 4 < c := by
    have hsq5 : (4 * c + 1) ^ 2 = 5 := by linear_combination 4 * hpoly
    nlinarith
  have hx5 : x.val < 5 := ZMod.val_lt x
  have hx_eq : ((x.val : ℕ) : ZMod 5) = x := ZMod.natCast_zmod_val x
  interval_cases h : x.val
  · have hx0 : x = 0 := by simpa using hx_eq.symm
    subst hx0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
      Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    nlinarith
  · have hx1 : x = 1 := by simpa using hx_eq.symm
    subst hx1
    rw [Nat.cast_one]
    have harg1 : 2 * Real.pi * 1 / 5 = θ := by dsimp [θ]; ring
    rw [harg1]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, iff_true]
    change 2 - 2 * c ≤ r ^ 2
    nlinarith
  · have hx2 : x = 2 := by simpa using hx_eq.symm
    subst hx2
    rw [Nat.cast_ofNat]
    have harg2 : 2 * Real.pi * 2 / 5 = 2 * θ := by dsimp [θ]; ring
    rw [harg2, Real.cos_two_mul]
    have hmem : ¬((2 : ZMod 5) ∈ ({0, 1, 4} : Finset (ZMod 5))) := by decide
    simp only [hmem, iff_false, not_le]
    change r ^ 2 < 2 - 2 * (2 * c ^ 2 - 1)
    nlinarith [hpoly]
  · have hx3 : x = 3 := by simpa using hx_eq.symm
    subst hx3
    rw [Nat.cast_ofNat]
    have harg3 : 2 * Real.pi * 3 / 5 = 2 * Real.pi - 2 * θ := by dsimp [θ]; ring
    have hcos3 : Real.cos (2 * Real.pi * 3 / 5) = 2 * c ^ 2 - 1 := by
      rw [harg3, Real.cos_sub]
      simp only [Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero]
      rw [Real.cos_two_mul]
    rw [hcos3]
    have hmem : ¬((3 : ZMod 5) ∈ ({0, 1, 4} : Finset (ZMod 5))) := by decide
    simp only [hmem, iff_false, not_le]
    nlinarith [hpoly]
  · have hx4 : x = 4 := by simpa using hx_eq.symm
    subst hx4
    rw [Nat.cast_ofNat]
    have harg4 : 2 * Real.pi * 4 / 5 = 2 * Real.pi - θ := by dsimp [θ]; ring
    have hcos4 : Real.cos (2 * Real.pi * 4 / 5) = c := by
      rw [harg4, Real.cos_sub]; simp [c]
    rw [hcos4]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
    nlinarith

private noncomputable def zmodFiveBohr : BohrSet (ZMod 5) :=
  ⟨{zmodFiveFundChar}, 3 / 2, by norm_num⟩

private lemma zmodFiveBohr_toFinset :
    zmodFiveBohr.toFinset = ({0, 1, 4} : Finset (ZMod 5)) := by
  ext x
  rw [BohrSet.mem_toFinset_iff]
  simp only [zmodFiveBohr, Finset.mem_singleton, forall_eq]
  exact zmodFive_bohr_mem_iff (by norm_num) (by norm_num) x

private lemma zmodFiveBohr_rk : zmodFiveBohr.rk = 1 :=
  Finset.card_singleton zmodFiveFundChar

private lemma zmodFiveBohr_isRegular : zmodFiveBohr.IsRegular := by
  intro τ hτ
  rw [zmodFiveBohr_rk, Nat.cast_one, mul_one] at hτ
  have habs : |τ| ≤ 1 / 12 := by linarith
  have hτ_nn : 0 ≤ 1 + τ := by linarith [(abs_le.mp habs).1]
  have h2 : (zmodFiveBohr.narrow (1 + τ)).toFinset = ({0, 1, 4} : Finset (ZMod 5)) := by
    ext x
    rw [BohrSet.mem_toFinset_iff, BohrSet.narrow_freq,
      BohrSet.narrow_radius_of_nonneg zmodFiveBohr hτ_nn]
    simp only [zmodFiveBohr, Finset.mem_singleton, forall_eq]
    exact zmodFive_bohr_mem_iff (by linarith [(abs_le.mp habs).1])
      (by linarith [(abs_le.mp habs).2]) x
  rw [zmodFiveBohr_toFinset, h2]
  have hnn :
      0 ≤ 12 * (zmodFiveBohr.rk : ℝ) * |τ| * (#({0, 1, 4} : Finset (ZMod 5)) : ℝ) := by
    positivity
  exact ⟨by linarith, by linarith⟩

/-- Explicit counterexample on `ZMod 5` showing that writing $d \log(d / \alpha)$ instead of
$\max(1, d) \log(2 \max(1, d) / \alpha)$ in Proposition 5.7 (`\label{prop:mainIterator}`, line 474)
fails when $d = 1$ and $\alpha = 1$: for $B = \mathrm{Bohr}(\{\chi\}, 3/2) = \{-1, 0, 1\} \subset
\mathbb{Z}/5\mathbb{Z}$ and $A = B$, $B$ is regular of rank $1$, $T(A) = 5 < 9 = |A|^2$, and no
$T$ can give $\|1_A * \mu_T\|_\infty \ge \frac{9}{8} > 1$. -/
theorem not_mainIterator_log_div_alpha :
    ¬ (∃ C_3ap > (0 : ℝ), ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ), ∃ C_e > (0 : ℝ),
      ∀ {G : Type} [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
        ∀ {B : BohrSet G}, B.IsRegular → 0 < B.radius →
        ∀ {A : Finset G}, A ⊆ B.toFinset → ∀ {α : ℝ}, 0 < α →
        α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        Real.exp (-C_3ap * (B.rk : ℝ) * Real.log ((B.rk : ℝ) / α)) * (#A : ℝ) ^ 2 ≤
          threeAPCountSelf A ∨
        ∃ T : BohrSet G,
          T.toFinset ⊆ B.toFinset ∧ T.IsRegular ∧ 0 < T.radius ∧
          T.radius ≤ B.radius ∧
          (T.rk : ℝ) ≤ (B.rk : ℝ) + C_d * α⁻¹ * Real.log (2 / α) ^ 4 ∧
          c_r * B.radius * α ^ (C_e * Real.log (2 / α)) / (B.rk : ℝ) ^ 5 ≤ T.radius ∧
          (9 / 8) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset))) := by
  rintro ⟨C_3ap, _, _, _, _, _, _, _, h⟩
  have hodd : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card]; exact ⟨2, rfl⟩
  have hrad : 0 < zmodFiveBohr.radius := by dsimp [zmodFiveBohr]; norm_num
  rcases h hodd zmodFiveBohr_isRegular hrad
    (Subset.rfl : zmodFiveBohr.toFinset ⊆ zmodFiveBohr.toFinset)
    (zero_lt_one : (0 : ℝ) < 1) (by simp) with h3ap | ⟨T, _, _, _, _, _, _, hsup⟩
  · rw [zmodFiveBohr_rk, zmodFiveBohr_toFinset] at h3ap
    have hcnt : threeAPCountSelf ({0, 1, 4} : Finset (ZMod 5)) = 5 := by
      have hnat :
          (∑ x ∈ ({0, 1, 4} : Finset (ZMod 5)), ∑ y ∈ ({0, 1, 4} : Finset (ZMod 5)),
            ∑ z ∈ ({0, 1, 4} : Finset (ZMod 5)), if x + z = (2 : ℕ) • y then 1 else 0) = 5 := by
        decide
      simp only [threeAPCountSelf_def, threeAPCount_def]
      exact_mod_cast hnat
    rw [hcnt] at h3ap
    have hcard_nat : #({0, 1, 4} : Finset (ZMod 5)) = 3 := by decide
    have hcard : (#({0, 1, 4} : Finset (ZMod 5)) : ℝ) = 3 := by exact_mod_cast hcard_nat
    rw [hcard] at h3ap
    simp only [Nat.cast_one, div_one, Real.log_one, mul_zero, Real.exp_zero, one_mul]
      at h3ap
    norm_num at h3ap
  · have hsup_le1 :
        finSupNorm (addConv (indFn zmodFiveBohr.toFinset) (normMeasFn T.toFinset)) ≤ 1 := by
      refine finSupNorm_le _ zero_le_one fun x ↦ ?_
      rw [Real.norm_eq_abs,
        abs_of_nonneg (addConv_nonneg (indFn_nonneg _) (normMeasFn_nonneg _) x)]
      exact addConv_indFn_normMeasFn_le_one zmodFiveBohr.toFinset T.toFinset x
    linarith

/-- Explicit counterexample on `ZMod 5` showing that in Proposition 5.7
(`\label{prop:mainIterator}`, line 484), applying Proposition 5.5 to $2 \cdot B_\tau$ does not
guarantee $2 \cdot B_\tau \le B$ under Definition 4.1 (line 294): for the regular rank-$1$ Bohr
set $B = \mathrm{Bohr}(\{\chi_1\}, 3/2) \subset \mathbb{Z}/5\mathbb{Z}$, $\chi_1^{1/2}(1) =
\chi_1(3) \neq \chi_1(1)$, so $B.\mathrm{freq} \not\subseteq (2 \cdot B_\tau).\mathrm{freq}$
and $\neg ((B.\mathrm{narrow}\,\tau).\mathrm{dilateTwo}\,\mathrm{hodd} \le B)$ for all
$\tau \in \mathbb{R}$. -/
theorem not_dilateTwo_narrow_le_self :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (hodd : Odd (Fintype.card G))
      (B : BohrSet G), B.IsRegular ∧ 0 < B.radius ∧ B.rk = 1 ∧
      ∀ τ : ℝ, ¬ ((B.narrow τ).dilateTwo hodd ≤ B) := by
  have hodd : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card]; exact ⟨2, rfl⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, hodd, zmodFiveBohr, zmodFiveBohr_isRegular,
    by dsimp [zmodFiveBohr]; norm_num, zmodFiveBohr_rk, fun τ hle ↦ ?_⟩
  have hsub : zmodFiveBohr.freq ⊆ ((zmodFiveBohr.narrow τ).dilateTwo hodd).freq :=
    (BohrSet.le_iff.mp hle).1
  have hfreq : ((zmodFiveBohr.narrow τ).dilateTwo hodd).freq = {charHalf zmodFiveFundChar} := by
    classical
    simp [BohrSet.dilateTwo_def, BohrSet.narrow_freq, zmodFiveBohr]
  have heq : charHalf zmodFiveFundChar = zmodFiveFundChar := by
    have hmem : zmodFiveFundChar ∈ ({charHalf zmodFiveFundChar} : Finset _) := by
      rw [← hfreq]
      exact hsub (by simp [zmodFiveBohr])
    exact (Finset.mem_singleton.mp hmem).symm
  have h1 : zmodFiveFundChar (3 : ZMod 5) = zmodFiveFundChar (1 : ZMod 5) := by
    have hval := DFunLike.congr_fun heq (1 : ZMod 5)
    rw [charHalf_apply, ZMod.card] at hval
    simpa using hval
  have hmem1 : ‖zmodFiveFundChar (1 : ZMod 5) - 1‖ ≤ 3 / 2 :=
    (zmodFive_bohr_mem_iff (by norm_num) (by norm_num) 1).mpr (by decide)
  have hmem3 : ‖zmodFiveFundChar (3 : ZMod 5) - 1‖ ≤ 3 / 2 := by rwa [h1]
  exact absurd ((zmodFive_bohr_mem_iff (by norm_num) (by norm_num) 3).mp hmem3) (by decide)

end BoundaryCounterexamples

end Papers.arxiv_1810_12791

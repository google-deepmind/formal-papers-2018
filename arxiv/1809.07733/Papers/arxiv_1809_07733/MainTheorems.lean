module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Reverse Markov- and
   Bernstein-type inequalities for incomplete polynomials", arXiv:1809.07733 (v1),
   https://arxiv.org/abs/1809.07733. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_1809_07733.Defs
public import Papers.arxiv_1809_07733.EquioscillationZeros

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reverse Markov- and Bernstein-Type Inequalities for Incomplete Polynomials

Müntz–Chebyshev $L^2([0, 1])$ lower bounds and two-sided reverse Markov- and Bernstein-type
inequalities for incomplete polynomials on $[0, 1]$, proved under standard Lean axioms
parameterized over the restricted-zeros Bernstein derivative constant.

## Main declarations

- `muntzChebyshevL2ConstOf`, `lemma_3_9_half_of_bernstein`, `lemma_3_9_of_bernstein`:
  explicit constant $c_5 = 1 / (768 c_3) > 0$ and $L^2([0, 1])$ lower bound
  $\int_0^1 T_{\nu,\kappa}(u)^2 \, du \ge c_5 \kappa / \nu$ for $\kappa \ge 2$ and
  $20\kappa \le \nu$.
- `theorem_2_1_lower`, `theorem_2_1_upper_of_lemma_3_9`, `theorem_2_1_of_lemma_3_9`,
  `theorem_2_1_ennreal_eq_ofReal_sInf`, `theorem_2_1_ennreal_of_lemma_3_9`:
  two-sided reverse Markov-type inequality on $[0, 1]$ with explicit lower constant $c_1 = 1 / 12$,
  stated in both real `sInf` and extended nonnegative real `⨅` forms.
- `theorem_2_2_lower`, `theorem_2_2_upper_of_lemma_3_9`, `theorem_2_2_of_lemma_3_9`,
  `theorem_2_2_ennreal_eq_ofReal_sInf`, `theorem_2_2_ennreal_of_lemma_3_9`:
  two-sided reverse Bernstein-type inequality on $[0, 1]$ with explicit lower constant
  $c_1 = 1 / 6$, stated in both real `sInf` and extended nonnegative real `⨅` forms.

## Source correspondence

- Section 2 (`main.tex`, lines 93–103) and Section 5 (`main.tex`, lines 270–364):
  - Theorem 2.1: `theorem_2_1_lower`, `theorem_2_1_upper_of_lemma_3_9`, `theorem_2_1_of_lemma_3_9`,
    `theorem_2_1_ennreal_eq_ofReal_sInf`, `theorem_2_1_ennreal_of_lemma_3_9`.
  - Theorem 2.2: `theorem_2_2_lower`, `theorem_2_2_upper_of_lemma_3_9`, `theorem_2_2_of_lemma_3_9`,
    `theorem_2_2_ennreal_eq_ofReal_sInf`, `theorem_2_2_ennreal_of_lemma_3_9`.
- Section 3 (`main.tex`, lines 192–197) and Section 4 (`main.tex`, lines 243–266):
  - Lemma 3.9: `muntzChebyshevL2ConstOf`, `lemma_3_9_half_of_bernstein`, `lemma_3_9_of_bernstein`.
-/

public section

namespace Papers.arxiv_1809_07733

open Polynomial

/-! ### Müntz–Chebyshev $L^2$ lower bound (Lemma 3.9) -/

/-- Explicit positive constant $1 / (768 c_3)$ in Lemma 3.9 as a function of the restricted-zeros
Bernstein constant $c_3 > 0$. -/
noncomputable def muntzChebyshevL2ConstOf (c₃ : ℝ) : ℝ :=
  1 / (768 * c₃)

/-- Definitional unfolding of `muntzChebyshevL2ConstOf`. -/
theorem muntzChebyshevL2ConstOf_def (c₃ : ℝ) :
    muntzChebyshevL2ConstOf c₃ = 1 / (768 * c₃) := by
  rfl

/-- Strict positivity of `muntzChebyshevL2ConstOf c₃` when `0 < c₃`. -/
theorem muntzChebyshevL2ConstOf_pos {c₃ : ℝ} (hc₃ : 0 < c₃) :
    0 < muntzChebyshevL2ConstOf c₃ := by
  rw [muntzChebyshevL2ConstOf_def]
  positivity

private lemma muntzChebyshev_equiosc_last_ge_half {ν κ : ℕ} (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν)
    {x : Fin (κ + 1) → ℝ} (hx0 : x 0 = 1) (hx_anti : StrictAnti x) (hx_pos : ∀ j, 0 < x j)
    (hx_mem : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hx_alt : ∀ j : Fin (κ + 1), (muntzChebyshev ν κ).eval (x j) = (-1 : ℝ) ^ (j : ℕ)) :
    1 / 2 ≤ x (Fin.last κ) := by
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  have hratio : 10 * (κ : ℝ) / (ν : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hν_pos zero_lt_two]
    have hle : 20 * (κ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hνκ
    linarith
  have hlast_ge : 1 - 10 * (κ : ℝ) / (ν : ℝ) ≤ x (Fin.last κ) := by
    by_contra! hlt
    obtain ⟨S, hS, hTeq⟩ := mem_muntzSpace_iff.mp (muntzChebyshev_mem_muntzSpace ν κ)
    have h34 := lemma_3_4 (by omega : 1 ≤ ν) (by omega : 1 ≤ κ) hS
      ⟨(hx_mem (Fin.last κ)).1, hlt.le⟩
    have heval : ∀ u : ℝ, u ^ ν * S.eval u = (muntzChebyshev ν κ).eval u := fun u ↦ by
      rw [hTeq, eval_mul, eval_pow, eval_X]
    simp only [heval] at h34
    rw [hx_alt (Fin.last κ), Fin.val_last, abs_neg_one_pow, supNormOn_muntzChebyshev, mul_one]
      at h34
    have hlast_lt_one : x (Fin.last κ) < 1 :=
      hx0 ▸ hx_anti (Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff]; omega))
    have hrpow_lt : x (Fin.last κ) ^ ((ν : ℝ) / 2) < 1 :=
      Real.rpow_lt_one (hx_pos (Fin.last κ)).le hlast_lt_one (by positivity)
    linarith
  linarith

private lemma exists_muntzChebyshev_half_level_subinterval {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u))
    {ν κ : ℕ} (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν)
    {x : Fin (κ + 1) → ℝ} (hx0 : x 0 = 1) (hx_anti : StrictAnti x) (hx_pos : ∀ j, 0 < x j)
    (hx_mem : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hx_alt : ∀ j : Fin (κ + 1), (muntzChebyshev ν κ).eval (x j) = (-1 : ℝ) ^ (j : ℕ))
    (hx_betw : ∀ j : Fin κ, muntzChebyshevRoot ν κ j ∈ Set.Ioo (x j.succ) (x j.castSucc))
    (j : Fin (κ - 1)) :
    ∃ y : ℝ,
      let b := x ⟨(j : ℕ) + 1, by omega⟩
      1 / 2 ≤ y ∧ y < b ∧ b < 1 ∧
        (∀ u ∈ Set.Icc y b, 1 / 2 ≤ |(muntzChebyshev ν κ).eval u|) ∧
        ((j : ℝ) + 1) / (48 * c₃ * (ν : ℝ) * (κ : ℝ)) ≤ b - y ∧
        (∀ j' : Fin (κ - 1), j < j' → x ⟨(j' : ℕ) + 1, by omega⟩ < y) := by
  classical
  set T := muntzChebyshev ν κ
  let idxX : Fin (κ + 1) := ⟨(j : ℕ) + 1, by omega⟩
  let idxβ : Fin κ := ⟨(j : ℕ) + 1, by omega⟩
  let idxβPrev : Fin κ := ⟨(j : ℕ), by omega⟩
  set b := x idxX
  set a := muntzChebyshevRoot ν κ idxβ
  set s : ℝ := (-1 : ℝ) ^ ((j : ℕ) + 1)
  have hs_sq : s * s = 1 := by dsimp [s]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hs_abs : |s| = 1 := abs_neg_one_pow _
  have hab : a < b := by
    have h := (hx_betw idxβ).2
    have hcast : idxβ.castSucc = idxX := Fin.ext rfl
    rwa [hcast] at h
  have hb_ge_half : 1 / 2 ≤ b :=
    (muntzChebyshev_equiosc_last_ge_half hκ hνκ hx0 hx_anti hx_pos hx_mem hx_alt).trans
      (hx_anti.antitone (Fin.le_def.mpr (by simp [idxX]; omega)))
  have hb_lt_one : b < 1 := hx0 ▸ hx_anti (Fin.pos_iff_ne_zero.mpr (by simp [idxX, Fin.ext_iff]))
  have hTa : T.eval a = 0 := by
    obtain ⟨c, -, hfac⟩ := muntzChebyshev_eq_mul_prod ν κ
    dsimp [T]
    rw [hfac, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ idxβ) (by simp [a]),
      mul_zero]
  have hTb : s * T.eval b = 1 := by
    change s * T.eval (x idxX) = 1
    rw [hx_alt idxX]
    exact hs_sq
  let S : Set ℝ := { t ∈ Set.Icc a b | s * T.eval t ≤ 1 / 2 }
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, by rw [hTa, mul_zero]; norm_num⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_const.mul T.continuous) continuous_const)
  set y := sSup S
  have hy_mem_S : y ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hy_lt_b : y < b := lt_of_le_of_ne hy_mem_S.1.2 fun heq ↦ by
    have h := hy_mem_S.2; rw [heq, hTb] at h; linarith
  have hy_eq : s * T.eval y = 1 / 2 := by
    refine le_antisymm hy_mem_S.2 ?_
    by_contra! hlt
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (f := fun t : ℝ ↦ s * T.eval t)
      hy_lt_b.le (continuous_const.mul T.continuous).continuousOn
      ⟨hlt.le, by linarith [hTb]⟩
    dsimp only at hz_eq
    have hz_ne_y : z ≠ y := fun h ↦ by subst h; linarith
    have hz_mem_S : z ∈ S := ⟨⟨hy_mem_S.1.1.trans hz_mem.1, hz_mem.2⟩, hz_eq.le⟩
    exact (lt_of_le_of_ne hz_mem.1 hz_ne_y.symm).not_ge (le_csSup hS_bdd hz_mem_S)
  have ha_lt_y : a < y := lt_of_le_of_ne hy_mem_S.1.1 fun heq ↦ by
    have h := hy_eq; rw [← heq, hTa, mul_zero] at h; norm_num at h
  have hy_ge_half : 1 / 2 ≤ y := by
    by_cases ha_le : a ≤ 1 / 2
    · obtain ⟨S₀, hS₀, hTeq⟩ := mem_muntzSpace_iff.mp (muntzChebyshev_mem_muntzSpace ν κ)
      have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
      have hratio : 10 * (κ : ℝ) / (ν : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hν_pos zero_lt_two]
        have hle : 20 * (κ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hνκ
        linarith
      have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - 10 * (κ : ℝ) / (ν : ℝ)) :=
        ⟨by norm_num, by linarith⟩
      have h34 := lemma_3_4 (by omega : 1 ≤ ν) (by omega : 1 ≤ κ) hS₀ hhalf_mem
      have heval : ∀ u : ℝ, u ^ ν * S₀.eval u = T.eval u := fun u ↦ by
        dsimp [T]; rw [hTeq, eval_mul, eval_pow, eval_X]
      simp only [heval] at h34
      have h40 : (40 : ℝ) ≤ ν := by exact_mod_cast (by omega : 40 ≤ ν)
      have hpow_le : (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 1 / 2 := Real.rpow_one _
      have hT_half : |T.eval (1 / 2)| ≤ 1 / 2 := by
        have hsup : supNormOn (Set.Icc 0 1) (fun u ↦ T.eval u) = 1 :=
          supNormOn_muntzChebyshev ν κ
        rw [hsup, mul_one] at h34
        exact h34.trans hpow_le
      have hsT_le : s * T.eval (1 / 2) ≤ 1 / 2 := by
        calc s * T.eval (1 / 2) ≤ |s * T.eval (1 / 2)| := le_abs_self _
          _ = |T.eval (1 / 2)| := by rw [abs_mul, hs_abs, one_mul]
          _ ≤ 1 / 2 := hT_half
      exact le_csSup hS_bdd ⟨⟨ha_le, hb_ge_half⟩, hsT_le⟩
    · push Not at ha_le
      exact ha_le.le.trans hy_mem_S.1.1
  have habs_on_Icc : ∀ u ∈ Set.Icc y b, 1 / 2 ≤ |T.eval u| := by
    intro u hu
    have hsu : 1 / 2 ≤ s * T.eval u := by
      by_contra! hlt
      have hu_eq : u = y := le_antisymm
        (le_csSup hS_bdd ⟨⟨hy_mem_S.1.1.trans hu.1, hu.2⟩, hlt.le⟩) hu.1
      subst hu_eq; linarith [hy_eq]
    calc 1 / 2 ≤ s * T.eval u := hsu
      _ ≤ |s * T.eval u| := le_abs_self _
      _ = |T.eval u| := by rw [abs_mul, hs_abs, one_mul]
  obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ T.eval t)
    (fun t : ℝ ↦ T.derivative.eval t) hy_lt_b T.continuous.continuousOn fun t _ ↦ T.hasDerivAt t
  have hξ_ge_half : 1 / 2 ≤ ξ := hy_ge_half.trans hξ_mem.1.le
  have hξ_lt_β : ξ < muntzChebyshevRoot ν κ idxβPrev := by
    have hsucc : x idxβPrev.succ = b := congrArg x (Fin.ext rfl)
    exact hξ_mem.2.trans (hsucc ▸ (hx_betw idxβPrev).1)
  have h38_pair := lemma_3_8_repaired (by omega : 1 ≤ κ) (by omega : κ + 1 ≤ ν) idxβPrev
  have h38 := h38_pair.1.trans h38_pair.2
  rw [equioscZeroGapConst_def] at h38
  have h1_sub_ξ : (1 / 128 : ℝ) * (((j : ℕ) + 1 : ℝ) ^ 2) / ((ν : ℝ) * (κ : ℝ)) ≤ 1 - ξ := by
    dsimp [idxβPrev] at h38; linarith
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hm_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hprod_ge : ((j : ℝ) + 1) ^ 2 / (256 * (ν : ℝ) * (κ : ℝ)) ≤ ξ * (1 - ξ) := by
    calc ((j : ℝ) + 1) ^ 2 / (256 * (ν : ℝ) * (κ : ℝ))
        = (1 / 2) * ((1 / 128 : ℝ) * (((j : ℕ) + 1 : ℝ) ^ 2) / ((ν : ℝ) * (κ : ℝ))) := by ring
      _ ≤ ξ * (1 - ξ) := mul_le_mul hξ_ge_half h1_sub_ξ (by positivity) (by positivity)
  have hbern := h36 (by omega : 1 ≤ κ) (muntzChebyshev_mem_polyDegLe ν κ)
    (fun [DecidablePred (· ∈ openUnitDiameterDisk)] ↦
      muntzChebyshev_roots_in_openUnitDiameterDisk ν κ)
    ⟨lt_of_lt_of_le (by norm_num) hξ_ge_half, hξ_mem.2.trans hb_lt_one⟩
  rw [supNormOn_muntzChebyshev, mul_one] at hbern
  have hquot_le : ((ν + κ : ℕ) : ℝ) * (κ : ℝ) / (ξ * (1 - ξ)) ≤
      (24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
    have hnum : ((ν + κ : ℕ) : ℝ) * (κ : ℝ) ≤ 2 * (ν : ℝ) * (κ : ℝ) := by
      have : ((ν + κ : ℕ) : ℝ) ≤ 2 * (ν : ℝ) := by exact_mod_cast (by omega : ν + κ ≤ 2 * ν)
      nlinarith
    calc ((ν + κ : ℕ) : ℝ) * (κ : ℝ) / (ξ * (1 - ξ))
        ≤ (2 * (ν : ℝ) * (κ : ℝ)) / (((j : ℝ) + 1) ^ 2 / (256 * (ν : ℝ) * (κ : ℝ))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hprod_ge
      _ = 512 * ((ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
            field_simp [hm_pos.ne', hν_pos.ne', hκ_pos.ne']; ring
      _ ≤ (24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
            have hsq_nn : 0 ≤ ((ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2 := sq_nonneg _
            calc 512 * ((ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2
                ≤ 576 * ((ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2 := by linarith
              _ = (24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ 2 := by ring
  have hrpow_le : (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (ξ * (1 - ξ))) ^ ((1 : ℝ) / 2)) ≤
      24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1) := by
    have hbase_nn : 0 ≤ 24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1) :=
      div_nonneg (by positivity) hm_pos.le
    calc (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (ξ * (1 - ξ))) ^ ((1 : ℝ) / 2))
        ≤ (((24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
            rw [Real.rpow_two]
            exact Real.rpow_le_rpow
              (div_nonneg (by positivity)
                (mul_nonneg (by positivity) (le_trans (by positivity) h1_sub_ξ)))
              hquot_le (by norm_num)
      _ = 24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1) := by
            rw [← Real.rpow_mul hbase_nn]
            norm_num
  have hmvt_eq : (b - y) * |T.derivative.eval ξ| = 1 / 2 := by
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hy_lt_b),
      mul_div_cancel₀ _ (sub_pos.mpr hy_lt_b).ne']
    have habs_s : |T.eval b - T.eval y| = |s * (T.eval b - T.eval y)| := by
      rw [abs_mul, hs_abs, one_mul]
    rw [habs_s, mul_sub, hTb, hy_eq]; norm_num
  have hlen_ge : ((j : ℝ) + 1) / (48 * c₃ * (ν : ℝ) * (κ : ℝ)) ≤ b - y := by
    have hprod_le : (b - y) * |T.derivative.eval ξ| ≤
        (b - y) * (c₃ * (24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left
        (hbern.trans (mul_le_mul_of_nonneg_left hrpow_le hc₃.le)) (sub_nonneg.mpr hy_lt_b.le)
    rw [hmvt_eq] at hprod_le
    rw [div_le_iff₀ (by positivity)]
    have hm_ne : (j : ℝ) + 1 ≠ 0 := hm_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right hprod_le hm_pos.le
    have hrhs : (b - y) * (c₃ * (24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1))) * ((j : ℝ) + 1) =
        (b - y) * (24 * c₃ * (ν : ℝ) * (κ : ℝ)) := by
      calc (b - y) * (c₃ * (24 * (ν : ℝ) * (κ : ℝ) / ((j : ℝ) + 1))) * ((j : ℝ) + 1)
          = (b - y) * (24 * c₃ * (ν : ℝ) * (κ : ℝ)) * (((j : ℝ) + 1) / ((j : ℝ) + 1)) := by ring
        _ = (b - y) * (24 * c₃ * (ν : ℝ) * (κ : ℝ)) := by rw [div_self hm_ne, mul_one]
    linarith
  refine ⟨y, hy_ge_half, hy_lt_b, hb_lt_one, habs_on_Icc, hlen_ge, fun j' hjj' ↦ ?_⟩
  have hle_succ : (⟨(j : ℕ) + 2, by omega⟩ : Fin (κ + 1)) ≤ ⟨(j' : ℕ) + 1, by omega⟩ :=
    Fin.le_def.mpr (by simp; omega)
  have hsucc_eq : idxβ.succ = ⟨(j : ℕ) + 2, by omega⟩ := Fin.ext rfl
  exact ((hx_anti.antitone hle_succ).trans_lt (hsucc_eq ▸ (hx_betw idxβ).1)).trans ha_lt_y

private lemma sum_intervalIntegral_le_of_ordered {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ u : ℝ, 0 ≤ f u) :
    ∀ {m : ℕ} {a b : Fin m → ℝ} {c d : ℝ},
      c ≤ d →
      (∀ i : Fin m, a i ≤ b i) → (∀ i : Fin m, b i ≤ d) → (∀ i : Fin m, c ≤ a i) →
      (∀ i : Fin (m - 1), b ⟨(i : ℕ) + 1, by omega⟩ ≤ a ⟨(i : ℕ), by omega⟩) →
      (∑ i : Fin m, ∫ u in a i..b i, f u) ≤ ∫ u in c..d, f u
  | 0, _, _, c, d, hcd, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact intervalIntegral.integral_nonneg hcd fun u _ ↦ hf_nn u
  | m + 1, a, b, c, d, _, hab, hbd, hca, hord => by
      rw [Fin.sum_univ_succ]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) c (a 0))
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (a 0) (b 0))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) c (b 0))
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (b 0) d)
      have htail_nn : 0 ≤ ∫ u in b 0..d, f u :=
        intervalIntegral.integral_nonneg (hbd 0) fun u _ ↦ hf_nn u
      have hb_le_a0 : ∀ (k : ℕ) (hk : k < m), b ⟨k + 1, by omega⟩ ≤ a 0 := by
        intro k
        induction k with
        | zero => intro _; exact hord ⟨0, by omega⟩
        | succ k ih =>
            intro hk
            exact (hord ⟨k + 1, by omega⟩).trans ((hab ⟨k + 1, by omega⟩).trans (ih (by omega)))
      have hrec := sum_intervalIntegral_le_of_ordered hf_cont hf_nn (hca 0)
        (a := fun i : Fin m ↦ a i.succ) (b := fun i : Fin m ↦ b i.succ) (c := c) (d := a 0)
        (fun i ↦ hab i.succ)
        (fun i ↦ hb_le_a0 i.1 i.2)
        (fun i ↦ hca i.succ)
        (fun i ↦ hord ⟨(i : ℕ) + 1, by omega⟩)
      linarith

private lemma sum_fin_succ_ge {κ : ℕ} (hκ : 2 ≤ κ) :
    (κ : ℝ) ^ 2 / 4 ≤ ∑ j : Fin (κ - 1), ((j : ℝ) + 1) := by
  have hnat : 2 * (∑ j : Fin (κ - 1), ((j : ℕ) + 1)) = (κ - 1) * κ := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) (κ - 1)]
    set r := κ - 1
    have hr : r + 1 = κ := by omega
    rw [← hr]
    clear hr
    induction r with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcast : 2 * (∑ j : Fin (κ - 1), ((j : ℝ) + 1)) = ((κ - 1 : ℕ) : ℝ) * (κ : ℝ) := by
    exact_mod_cast hnat
  have hκ_ge : (κ : ℝ) ≤ 2 * ((κ - 1 : ℕ) : ℝ) := by
    have : κ ≤ 2 * (κ - 1) := by omega
    exact_mod_cast this
  nlinarith [Nat.cast_nonneg (α := ℝ) κ]

/-- Half-interval $L^2$ lower bound for `muntzChebyshev ν κ` on $[1/2, 1]$ when $\kappa \ge 2$ and
$20\kappa \le \nu$. -/
theorem lemma_3_9_half_of_bernstein {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u))
    {ν κ : ℕ} (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν) :
    muntzChebyshevL2ConstOf c₃ * (κ : ℝ) / (ν : ℝ) ≤
      ∫ u in (1 / 2 : ℝ)..1, ((muntzChebyshev ν κ).eval u) ^ 2 := by
  obtain ⟨x, hx0, hx_anti, hx_pos, hx_mem, hx_alt, hx_betw⟩ :=
    exists_equiosc_muntzChebyshev (by omega : 1 ≤ ν) κ
  have hsub := fun j : Fin (κ - 1) ↦
    exists_muntzChebyshev_half_level_subinterval hc₃ h36 hκ hνκ hx0 hx_anti hx_pos hx_mem
      hx_alt hx_betw j
  let y : Fin (κ - 1) → ℝ := fun j ↦ (hsub j).choose
  let b : Fin (κ - 1) → ℝ := fun j ↦ x ⟨(j : ℕ) + 1, by omega⟩
  have hy_spec := fun j : Fin (κ - 1) ↦ (hsub j).choose_spec
  set T := muntzChebyshev ν κ
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hterm : ∀ j : Fin (κ - 1),
      ((j : ℝ) + 1) / (192 * c₃ * (ν : ℝ) * (κ : ℝ)) ≤ ∫ u in y j..b j, (T.eval u) ^ 2 := by
    intro j
    obtain ⟨_, hyb, _, habs, hlen, _⟩ := hy_spec j
    have hint_ge : ∫ u in y j..b j, (1 / 4 : ℝ) ≤ ∫ u in y j..b j, (T.eval u) ^ 2 := by
      refine intervalIntegral.integral_mono_on hyb.le intervalIntegrable_const
        ((T.continuous.pow 2).intervalIntegrable _ _) fun u hu ↦ ?_
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ |T.eval u| ^ 2 := pow_le_pow_left₀ (by norm_num) (habs u hu) 2
      rw [sq_abs] at h1; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge
    calc ((j : ℝ) + 1) / (192 * c₃ * (ν : ℝ) * (κ : ℝ))
        = ((j : ℝ) + 1) / (48 * c₃ * (ν : ℝ) * (κ : ℝ)) * (1 / 4) := by ring
      _ ≤ (b j - y j) * (1 / 4) := mul_le_mul_of_nonneg_right hlen (by norm_num)
      _ ≤ ∫ u in y j..b j, (T.eval u) ^ 2 := hint_ge
  have hsum_le : (∑ j : Fin (κ - 1), ∫ u in y j..b j, (T.eval u) ^ 2) ≤
      ∫ u in (1 / 2 : ℝ)..1, (T.eval u) ^ 2 :=
    sum_intervalIntegral_le_of_ordered (T.continuous.pow 2) (fun u ↦ sq_nonneg _) (by norm_num)
      (fun j ↦ (hy_spec j).2.1.le) (fun j ↦ (hy_spec j).2.2.1.le) (fun j ↦ (hy_spec j).1)
      (fun i ↦ ((hy_spec ⟨(i : ℕ), by omega⟩).2.2.2.2.2 ⟨(i : ℕ) + 1, by omega⟩
        (Fin.lt_def.mpr (by simp))).le)
  calc muntzChebyshevL2ConstOf c₃ * (κ : ℝ) / (ν : ℝ)
      = ((κ : ℝ) ^ 2 / 4) / (192 * c₃ * (ν : ℝ) * (κ : ℝ)) := by
          rw [muntzChebyshevL2ConstOf_def]; field_simp [hc₃.ne', hν_pos.ne', hκ_pos.ne']; ring
    _ ≤ (∑ j : Fin (κ - 1), ((j : ℝ) + 1)) / (192 * c₃ * (ν : ℝ) * (κ : ℝ)) :=
          div_le_div_of_nonneg_right (sum_fin_succ_ge hκ) (by positivity)
    _ = ∑ j : Fin (κ - 1), ((j : ℝ) + 1) / (192 * c₃ * (ν : ℝ) * (κ : ℝ)) :=
          Finset.sum_div _ _ _
    _ ≤ ∑ j : Fin (κ - 1), ∫ u in y j..b j, (T.eval u) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∫ u in (1 / 2 : ℝ)..1, (T.eval u) ^ 2 := hsum_le

/-- Lemma 3.9 (parameterized by the restricted-zeros Bernstein bound): for $\kappa \ge 2$ and
$20\kappa \le \nu$, $\int_0^1 T_{\nu,\kappa}(u)^2 \, du \ge c_5 \kappa / \nu$ with
$c_5 = 1 / (768 c_3) > 0$. -/
theorem lemma_3_9_of_bernstein {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₅ > 0, ∀ ν κ : ℕ, 2 ≤ κ → 20 * κ ≤ ν →
      c₅ * (κ : ℝ) / (ν : ℝ) ≤ ∫ u in (0 : ℝ)..1, ((muntzChebyshev ν κ).eval u) ^ 2 := by
  refine ⟨muntzChebyshevL2ConstOf c₃, muntzChebyshevL2ConstOf_pos hc₃, fun ν κ hκ hνκ ↦ ?_⟩
  have hhalf := lemma_3_9_half_of_bernstein hc₃ h36 hκ hνκ
  have hcont := (muntzChebyshev ν κ).continuous.pow 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2 : ℝ))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) (1 : ℝ))
  simp only [Pi.pow_apply] at hsplit
  have hleft_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ((muntzChebyshev ν κ).eval u) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ sq_nonneg _
  linarith [hsplit, hleft_nn, hhalf]

/-! ### Polynomial antiderivative and upper-bound test polynomials -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, coeff_add, ih]

private noncomputable def polyAntiDeriv (F : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), monomial (i + 1) (F.coeff i / ((i + 1 : ℕ) : ℝ))

private lemma coeff_polyAntiDeriv_zero (F : ℝ[X]) : (polyAntiDeriv F).coeff 0 = 0 := by
  rw [polyAntiDeriv, coeff_finset_sum]
  exact Finset.sum_eq_zero fun i _ ↦ coeff_monomial_of_ne _ (Nat.succ_ne_zero i).symm

private lemma eval_polyAntiDeriv_zero (F : ℝ[X]) : (polyAntiDeriv F).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_polyAntiDeriv_zero]

private lemma coeff_polyAntiDeriv_succ (F : ℝ[X]) (j : ℕ) :
    (polyAntiDeriv F).coeff (j + 1) = F.coeff j / ((j + 1 : ℕ) : ℝ) := by
  rw [polyAntiDeriv, coeff_finset_sum]
  by_cases hj : j ∈ Finset.range (F.natDegree + 1)
  · rw [Finset.sum_eq_single j
      (fun i _ hij ↦ coeff_monomial_of_ne _ (by omega))
      (fun hnot ↦ False.elim (hnot hj)), coeff_monomial_same]
  · rw [Finset.sum_eq_zero (fun i hi ↦ coeff_monomial_of_ne _ (by
      rw [Finset.mem_range] at hi hj; omega)),
      coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega), zero_div]

private lemma derivative_polyAntiDeriv (F : ℝ[X]) : (polyAntiDeriv F).derivative = F := by
  ext j
  rw [coeff_derivative, coeff_polyAntiDeriv_succ]
  have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [← Nat.cast_add_one, div_mul_cancel₀ _ hj_ne]

private lemma natDegree_polyAntiDeriv_le (F : ℝ[X]) :
    (polyAntiDeriv F).natDegree ≤ F.natDegree + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [coeff_polyAntiDeriv_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

private lemma muntzChebyshev_sq_antideriv_props {n k ν κ : ℕ}
    (hκ : 2 ≤ κ) (_hνκ : 20 * κ ≤ ν) (hν : ν = n / 2) (hκk : 2 * κ ≤ k - 2) :
    let P := polyAntiDeriv ((X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2)
    P ∈ incompletePoly n k ∧ P.derivative = (X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2 ∧
      P.eval 0 = 0 := by
  intro P
  set r := n - 2 * ν
  have hr_sum : r + 2 * ν = n := by omega
  obtain ⟨c, hc_pos, hT_fac⟩ := muntzChebyshev_eq_mul_prod ν κ
  let R₀ : ℝ[X] := C c * ∏ j : Fin κ, (X - C (muntzChebyshevRoot ν κ j))
  have hT_eq : muntzChebyshev ν κ = X ^ ν * R₀ := by rw [hT_fac]; dsimp [R₀]; ring
  have hR₀_deg : R₀.natDegree ≤ κ := by
    dsimp [R₀]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]; simp
  have hR₀_eval0 : R₀.eval 0 ≠ 0 := by
    simp only [R₀, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine mul_ne_zero hc_pos.ne' (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    have hpos := (muntzChebyshevRoot_mem_Ioo ν κ j).1; linarith
  set F : ℝ[X] := X ^ r * (muntzChebyshev ν κ) ^ 2
  have hF_eq : F = X ^ n * R₀ ^ 2 := by
    dsimp [F]; rw [hT_eq, mul_pow, ← pow_mul, mul_comm ν 2, ← mul_assoc, ← pow_add, hr_sum]
  have hF_deg : F.natDegree ≤ n + 2 * κ := by
    rw [hF_eq]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow, sq]
    exact Nat.add_le_add_left (natDegree_mul_le.trans (by omega)) n
  have hP_deriv : P.derivative = F := derivative_polyAntiDeriv F
  have hP_eval0 : P.eval 0 = 0 := eval_polyAntiDeriv_zero F
  have hP_coeff_le : ∀ j ≤ n, P.coeff j = 0 := by
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj_ne
    · exact coeff_polyAntiDeriv_zero F
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      dsimp [P]
      rw [coeff_polyAntiDeriv_succ]
      change F.coeff m / ((m + 1 : ℕ) : ℝ) = 0
      rw [hF_eq, coeff_X_pow_mul', ite_eq_right (fun h ↦ by omega), zero_div]
  have hP_coeff_succ : P.coeff (n + 1) ≠ 0 := by
    dsimp [P]
    rw [coeff_polyAntiDeriv_succ]
    change F.coeff n / ((n + 1 : ℕ) : ℝ) ≠ 0
    rw [hF_eq, coeff_X_pow_mul', ite_eq_left_of_eq_true _ _ (eq_true le_rfl), Nat.sub_self,
      coeff_zero_eq_eval_zero, eval_pow]
    exact div_ne_zero (pow_ne_zero 2 hR₀_eval0) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hP_ne : P ≠ 0 := fun h ↦ hP_coeff_succ (by simp [h])
  have hP_in : P ∈ incompletePoly n k := by
    rw [mem_incompletePoly_iff]
    refine ⟨hP_ne, (natDegree_polyAntiDeriv_le F).trans (by omega), le_antisymm ?_ ?_⟩
    · by_contra! hlt
      have hdvd : (X - C (0 : ℝ)) ^ (n + 2) ∣ P := (le_rootMultiplicity_iff hP_ne).mp (by omega)
      rw [C_0, sub_zero] at hdvd
      obtain ⟨Q, hPQ⟩ := hdvd
      have hcoeff0 : P.coeff (n + 1) = 0 := by
        rw [hPQ, coeff_X_pow_mul', ite_eq_right (fun h ↦ by omega)]
      exact hP_coeff_succ hcoeff0
    · refine (le_rootMultiplicity_iff hP_ne).mpr ?_
      rw [C_0, sub_zero, X_pow_dvd_iff]
      exact fun d hd ↦ hP_coeff_le d (by omega)
  exact ⟨hP_in, hP_deriv, hP_eval0⟩

private lemma muntzChebyshev_sq_antideriv_eval_one_ge {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u))
    {n k ν κ : ℕ} (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν) (hν : ν = n / 2) (hκk : 2 * κ ≤ k - 2) :
    let P := polyAntiDeriv ((X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2)
    (1 / 2 : ℝ) * (muntzChebyshevL2ConstOf c₃ * (κ : ℝ) / (ν : ℝ)) ≤ P.eval 1 ∧ P.eval 1 ≠ 0 := by
  intro P
  obtain ⟨-, hP_deriv, hP_eval0⟩ := muntzChebyshev_sq_antideriv_props hκ hνκ hν hκk
  set r := n - 2 * ν
  have hftc : ∫ u in (0 : ℝ)..1, P.derivative.eval u = P.eval 1 - P.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ P.hasDerivAt u)
      (P.derivative.continuous.intervalIntegrable 0 1)
  rw [hP_eval0, sub_zero, hP_deriv] at hftc
  have hcont := ((X : ℝ[X]) ^ r * (muntzChebyshev ν κ) ^ 2).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2 : ℝ))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) (1 : ℝ))
  rw [hftc] at hsplit
  have hleft_nn :
      0 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ((X : ℝ[X]) ^ r * (muntzChebyshev ν κ) ^ 2).eval u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ by
      simp only [eval_mul, eval_pow, eval_X]
      exact mul_nonneg (pow_nonneg hu.1 r) (sq_nonneg _)
  have hright_ge : (1 / 2 : ℝ) * ∫ u in (1 / 2 : ℝ)..1, ((muntzChebyshev ν κ).eval u) ^ 2 ≤
      ∫ u in (1 / 2 : ℝ)..1, ((X : ℝ[X]) ^ r * (muntzChebyshev ν κ) ^ 2).eval u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul ((muntzChebyshev ν κ).continuous.pow 2)).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun u hu ↦ ?_
    simp only [eval_mul, eval_pow, eval_X]
    have hur : (1 / 2 : ℝ) ≤ u ^ r := by
      calc (1 / 2 : ℝ) ≤ u := hu.1
        _ = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ r := pow_le_pow_of_le_one (by linarith [hu.1]) hu.2 (by omega)
    exact mul_le_mul_of_nonneg_right hur (sq_nonneg _)
  have hhalf := lemma_3_9_half_of_bernstein hc₃ h36 hκ hνκ
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hc₅_pos := muntzChebyshevL2ConstOf_pos hc₃
  have hlow : (1 / 2 : ℝ) * (muntzChebyshevL2ConstOf c₃ * (κ : ℝ) / (ν : ℝ)) ≤ P.eval 1 := by
    linarith [hsplit, hleft_nn, hright_ge,
      mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ⟨hlow, (lt_of_lt_of_le (by positivity) hlow).ne'⟩

private lemma muntzChebyshev_sq_antideriv_deriv_supNormOn_le_one {n k ν κ : ℕ}
    (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν) (hν : ν = n / 2) (hκk : 2 * κ ≤ k - 2) :
    let P := polyAntiDeriv ((X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2)
    supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) ≤ 1 := by
  intro P
  obtain ⟨-, hP_deriv, -⟩ := muntzChebyshev_sq_antideriv_props hκ hνκ hν hκk
  refine supNormOn_le_of_forall (Set.nonempty_Icc.mpr zero_le_one) fun u hu ↦ ?_
  rw [hP_deriv]
  simp only [eval_mul, eval_pow, eval_X, abs_mul, abs_pow, abs_of_nonneg hu.1]
  have hT_le : |(muntzChebyshev ν κ).eval u| ≤ 1 :=
    (le_supNormOn_of_continuousOn isCompact_Icc
      (muntzChebyshev ν κ).continuous.continuousOn hu).trans_eq
      (supNormOn_muntzChebyshev ν κ)
  have hur : u ^ (n - 2 * ν) ≤ 1 := pow_le_one₀ hu.1 hu.2 (n := n - 2 * ν)
  have hT2 : |(muntzChebyshev ν κ).eval u| ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hT_le 2
  nlinarith [pow_nonneg hu.1 (n - 2 * ν), sq_nonneg |(muntzChebyshev ν κ).eval u|]

private lemma X_pow_succ_deriv_supNormOn (n : ℕ) :
    supNormOn (Set.Icc 0 1) (fun x ↦ ((X : ℝ[X]) ^ (n + 1)).derivative.eval x) = (n : ℝ) + 1 := by
  have hderiv : ((X : ℝ[X]) ^ (n + 1)).derivative = C ((n + 1 : ℕ) : ℝ) * X ^ n := by
    rw [derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
  refine le_antisymm ?_ ?_
  · refine supNormOn_le_of_forall (Set.nonempty_Icc.mpr zero_le_one) fun u hu ↦ ?_
    rw [hderiv]
    simp only [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow, abs_of_nonneg hu.1,
      Nat.cast_add_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    nlinarith [pow_nonneg hu.1 n, pow_le_one₀ hu.1 hu.2 (n := n)]
  · have h1 := le_supNormOn_of_continuousOn isCompact_Icc
      ((X : ℝ[X]) ^ (n + 1)).derivative.continuous.continuousOn
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    simpa [hderiv, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] using h1

private lemma X_pow_succ_weighted_deriv_supNormOn_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hcase : n < 160 ∨ k ≤ 5) :
    supNormOn (Set.Icc 0 1)
        (fun x ↦ ((X : ℝ[X]) ^ (n + 1)).derivative.eval x * Real.sqrt (1 - x ^ 2)) ≤
      160 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
  have hderiv : ((X : ℝ[X]) ^ (n + 1)).derivative = C ((n + 1 : ℕ) : ℝ) * X ^ n := by
    rw [derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpow_ge_one : 1 ≤ ((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [div_nonneg hn_pos.le hk_pos.le]) (by norm_num)
  refine supNormOn_le_of_forall (Set.nonempty_Icc.mpr zero_le_one) fun x hx ↦ ?_
  rw [hderiv]; simp only [eval_mul, eval_C, eval_pow, eval_X]
  have h1x2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have habs_eq : |((n + 1 : ℕ) : ℝ) * x ^ n * Real.sqrt (1 - x ^ 2)| =
      ((n : ℝ) + 1) * x ^ n * Real.sqrt (1 - x ^ 2) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 n))
      (Real.sqrt_nonneg _))]; push_cast; ring
  rw [habs_eq]
  rcases hcase with hn_lt | hk_le
  · have hxn_le : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2 (n := n)
    have hsqrt_le : Real.sqrt (1 - x ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2] : 1 - x ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    have hn1_le : (n : ℝ) + 1 ≤ 160 := by exact_mod_cast (by omega : n + 1 ≤ 160)
    calc ((n : ℝ) + 1) * x ^ n * Real.sqrt (1 - x ^ 2) ≤ ((n : ℝ) + 1) * 1 * 1 := by gcongr
      _ ≤ 160 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by linarith
  · have hgeom : ((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) * (1 - x) ≤ 1 := by
      have hsum_ge : ((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) ≤
          ∑ i ∈ Finset.range (2 * n + 1), x ^ i := by
        rw [← show ∑ _i ∈ Finset.range (2 * n + 1), x ^ (2 * n) =
            ((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) by simp [Finset.sum_const, nsmul_eq_mul]]
        exact Finset.sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one hx.1 hx.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      calc ((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) * (1 - x)
          ≤ (∑ i ∈ Finset.range (2 * n + 1), x ^ i) * (1 - x) :=
            mul_le_mul_of_nonneg_right hsum_ge (by linarith [hx.2])
        _ = 1 - x ^ (2 * n + 1) := geom_sum_mul_neg x (2 * n + 1)
        _ ≤ 1 := by linarith [pow_nonneg hx.1 (2 * n + 1)]
    have hsq_le : (((n : ℝ) + 1) * x ^ n * Real.sqrt (1 - x ^ 2)) ^ 2 ≤
        (4 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2))) ^ 2 := by
      have hprod_le : ((2 * n + 1 : ℕ) : ℝ) * (x ^ (2 * n) * (1 - x ^ 2)) ≤ 2 := by
        calc ((2 * n + 1 : ℕ) : ℝ) * (x ^ (2 * n) * (1 - x ^ 2))
            = (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) * (1 - x)) * (1 + x) := by ring
          _ ≤ 1 * 2 := mul_le_mul hgeom (by linarith [hx.2]) (by linarith [hx.1]) zero_le_one
          _ = 2 := one_mul 2
      have hn_deg : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((2 * n + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hk_le' : (k : ℝ) ≤ 5 := by exact_mod_cast hk_le
      have hnk : (n : ℝ) + 1 ≤ 5 * ((n : ℝ) / (k : ℝ) + 1) := by
        rw [div_add_one hk_pos.ne', mul_div_assoc', le_div_iff₀ hk_pos]; nlinarith
      have hrpow_sq : (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 2 =
          (n : ℝ) / (k : ℝ) + 1 := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]
      calc (((n : ℝ) + 1) * x ^ n * Real.sqrt (1 - x ^ 2)) ^ 2
          = ((n : ℝ) + 1) ^ 2 * (x ^ (2 * n) * (1 - x ^ 2)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt h1x2_nn, ← pow_mul, mul_comm 2 n]; ring
        _ ≤ (((n : ℝ) + 1) * ((2 * n + 1 : ℕ) : ℝ)) * (x ^ (2 * n) * (1 - x ^ 2)) :=
            mul_le_mul_of_nonneg_right hn_deg (mul_nonneg (pow_nonneg hx.1 _) h1x2_nn)
        _ = ((n : ℝ) + 1) * (((2 * n + 1 : ℕ) : ℝ) * (x ^ (2 * n) * (1 - x ^ 2))) := by ring
        _ ≤ ((n : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ ≤ (5 * ((n : ℝ) / (k : ℝ) + 1)) * 2 := mul_le_mul_of_nonneg_right hnk zero_le_two
        _ ≤ (4 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2))) ^ 2 := by
            rw [mul_pow, hrpow_sq]; linarith
    calc ((n : ℝ) + 1) * x ^ n * Real.sqrt (1 - x ^ 2)
        ≤ 4 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := le_of_sq_le_sq hsq_le (by positivity)
      _ ≤ 160 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### Shared integral and infimum helpers -/

private lemma integral_rpow_half_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ x in (0 : ℝ)..y, x ^ ((n : ℝ) / 2) ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (n : ℝ) / 2)),
    Real.zero_rpow (by positivity), sub_zero]
  calc y ^ ((n : ℝ) / 2 + 1) / ((n : ℝ) / 2 + 1)
      ≤ 1 / ((n : ℝ) / 2 + 1) :=
        div_le_div_of_nonneg_right (Real.rpow_le_one hy0 hy1 (by positivity)) (by positivity)
    _ ≤ 1 / ((n : ℝ) / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']

private lemma sInf_chain_of_bounds {n k : ℕ} {num : ℝ[X] → ℝ} {L U : ℝ}
    (hnum_nn : ∀ P ∈ incompletePoly n k, 0 ≤ num P)
    (hlow : ∀ P ∈ incompletePoly n k,
      L ≤ num P / totalVariationIcc 0 1 (fun x ↦ P.eval x) ∧
        (P.eval 1 ≠ 0 →
          num P / totalVariationIcc 0 1 (fun x ↦ P.eval x) ≤ num P / |P.eval 1|))
    (hup : ∃ P₀ ∈ incompletePoly n k, P₀.eval 1 ≠ 0 ∧ num P₀ / |P₀.eval 1| ≤ U) :
    let tvSet : Set ℝ :=
      (fun P : ℝ[X] ↦ num P / totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k
    let endSet : Set ℝ :=
      (fun P : ℝ[X] ↦ num P / |P.eval 1|) '' {P ∈ incompletePoly n k | P.eval 1 ≠ 0}
    L ≤ sInf tvSet ∧ sInf tvSet ≤ sInf endSet ∧ sInf endSet ≤ U := by
  obtain ⟨P₀, hP₀_mem, hP₀_ne, hP₀_le⟩ := hup
  have hbdd_tv : BddBelow ((fun P : ℝ[X] ↦ num P / totalVariationIcc 0 1 (fun x ↦ P.eval x)) ''
      incompletePoly n k) := ⟨0, fun _ ⟨P, hP, hy⟩ ↦
    hy ▸ div_nonneg (hnum_nn P hP) (totalVariationIcc_poly_nonneg zero_le_one P)⟩
  have hbdd_end : BddBelow ((fun P : ℝ[X] ↦ num P / |P.eval 1|) ''
      {P ∈ incompletePoly n k | P.eval 1 ≠ 0}) :=
    ⟨0, fun _ ⟨P, ⟨hP, _⟩, hy⟩ ↦ hy ▸ div_nonneg (hnum_nn P hP) (abs_nonneg _)⟩
  refine ⟨le_csInf ⟨_, P₀, hP₀_mem, rfl⟩ ?_, le_csInf ⟨_, P₀, ⟨hP₀_mem, hP₀_ne⟩, rfl⟩ ?_,
    (csInf_le hbdd_end ⟨P₀, ⟨hP₀_mem, hP₀_ne⟩, rfl⟩).trans hP₀_le⟩
  · rintro _ ⟨P, hP, rfl⟩; exact (hlow P hP).1
  · rintro _ ⟨P, ⟨hP, hP1⟩, rfl⟩
    exact (csInf_le hbdd_tv ⟨P, hP, rfl⟩).trans ((hlow P hP).2 hP1)

private lemma ofReal_sInf_image_eq_iInf {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} (hf_nn : ∀ x ∈ S, 0 ≤ f x) :
    ENNReal.ofReal (sInf (f '' S)) = ⨅ x ∈ S, ENNReal.ofReal (f x) := by
  have hbdd : BddBelow (f '' S) := ⟨0, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hf_nn x hx⟩
  refine le_antisymm
    (le_iInf fun x ↦ le_iInf fun hx ↦ ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨x, hx, rfl⟩)) ?_
  set L := ⨅ x ∈ S, ENNReal.ofReal (f x)
  obtain ⟨x₀, hx₀⟩ := hS
  rw [← ENNReal.ofReal_toReal (a := L) (lt_of_le_of_lt (iInf₂_le x₀ hx₀) ENNReal.ofReal_lt_top).ne]
  refine ENNReal.ofReal_le_ofReal (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf₂_le x hx)).trans_eq
    (ENNReal.toReal_ofReal (hf_nn x hx))

private lemma ennreal_ratios_eq_ofReal_sInf {n k : ℕ} (hk : 1 ≤ k) {num : ℝ[X] → ℝ}
    (hnum_nn : ∀ P ∈ incompletePoly n k, 0 ≤ num P)
    (hnum_pos : ∀ P ∈ incompletePoly n k, 0 < num P) :
    (⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (num P) / ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))) =
      ENNReal.ofReal (sInf ((fun P : ℝ[X] ↦
        num P / totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k)) ∧
    (⨅ P ∈ incompletePoly n k, ENNReal.ofReal (num P) / ENNReal.ofReal |P.eval 1|) =
      ENNReal.ofReal (sInf ((fun P : ℝ[X] ↦ num P / |P.eval 1|) ''
        {P ∈ incompletePoly n k | P.eval 1 ≠ 0})) := by
  refine ⟨?_, ?_⟩
  · rw [ofReal_sInf_image_eq_iInf (S := incompletePoly n k)
      ⟨_, X_pow_succ_mem_incompletePoly n hk⟩ fun P hP ↦
        div_nonneg (hnum_nn P hP) (totalVariationIcc_poly_nonneg zero_le_one P)]
    exact iInf_congr fun P ↦ iInf_congr fun hP ↦
      (ENNReal.ofReal_div_of_pos (totalVariationIcc_poly_pos_of_mem_incompletePoly hP)).symm
  · rw [ofReal_sInf_image_eq_iInf (S := {P ∈ incompletePoly n k | P.eval 1 ≠ 0})
      ⟨_, X_pow_succ_mem_incompletePoly n hk, by simp⟩ fun P hP ↦
        div_nonneg (hnum_nn P hP.1) (abs_nonneg _),
      show (⨅ P ∈ {P ∈ incompletePoly n k | P.eval 1 ≠ 0}, ENNReal.ofReal (num P / |P.eval 1|)) =
        ⨅ P ∈ {P ∈ incompletePoly n k | P.eval 1 ≠ 0},
          ENNReal.ofReal (num P) / ENNReal.ofReal |P.eval 1| from
        iInf_congr fun P ↦ iInf_congr fun hP ↦ ENNReal.ofReal_div_of_pos (abs_pos.mpr hP.2)]
    refine le_antisymm (le_iInf fun P ↦ le_iInf fun hP ↦ iInf₂_le P hP.1)
      (le_iInf fun P ↦ le_iInf fun hP ↦ ?_)
    by_cases hP1 : P.eval 1 = 0
    · simp [hP1, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hnum_pos P hP)).ne']
    · exact iInf₂_le P ⟨hP, hP1⟩

/-! ### Reverse Markov inequality for incomplete polynomials (Theorem 2.1) -/

/-- Pointwise lower bound in Theorem 2.1 with explicit constant $c_1 = 1 / 12$: for all
$n, k \ge 1$ and $P \in \mathcal{P}_{n,k}$,
$\frac{1}{12} \frac{n}{k} \le \frac{\|P'\|_{[0, 1]}}{V_0^1(P)} \le \frac{\|P'\|_{[0, 1]}}{|P(1)|}$
(with the second inequality whenever $P(1) \neq 0$). -/
theorem theorem_2_1_lower {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) :
    (1 / 12 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x) ∧
      (P.eval 1 ≠ 0 →
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
            totalVariationIcc 0 1 (fun x ↦ P.eval x) ≤
          supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1|) := by
  obtain ⟨Q, hQ, hP_deriv⟩ := derivative_factor_of_mem_incompletePoly hk hP
  have hQ_k : Q ∈ polyDegLe k := polyDegLe_mono (Nat.sub_le k 1) hQ
  set M := supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)
  have hM_nn : 0 ≤ M := supNormOn_nonneg _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set y := max (1 - 10 * (k : ℝ) / (n : ℝ)) 0
  have hy0 : 0 ≤ y := le_max_right _ _
  have hy1 : y ≤ 1 := max_le (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 10 * k) hn_pos.le])
    zero_le_one
  have htv_eq : totalVariationIcc 0 1 (fun x ↦ P.eval x) =
      (∫ x in (0 : ℝ)..y, |P.derivative.eval x|) + (∫ x in y..1, |P.derivative.eval x|) := by
    rw [totalVariationIcc_poly]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (P.derivative.continuous.abs.intervalIntegrable 0 y)
      (P.derivative.continuous.abs.intervalIntegrable y 1)).symm
  have hint1 : ∫ x in (0 : ℝ)..y, |P.derivative.eval x| ≤ (2 / (n : ℝ)) * M := by
    rcases le_or_gt (1 - 10 * (k : ℝ) / (n : ℝ)) 0 with hneg | hpos
    · dsimp [y]; rw [max_eq_right hneg, intervalIntegral.integral_same]; positivity
    · have hy_val : y = 1 - 10 * (k : ℝ) / (n : ℝ) := max_eq_left hpos.le
      have hbound : ∫ x in (0 : ℝ)..y, |P.derivative.eval x| ≤
          ∫ x in (0 : ℝ)..y, x ^ ((n : ℝ) / 2) * M := by
        refine intervalIntegral.integral_mono_on hy0
          (P.derivative.continuous.abs.intervalIntegrable 0 y)
          (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)).mul
            continuous_const).intervalIntegrable 0 y) fun x hx ↦ ?_
        have h34 := lemma_3_4 hn hk hQ_k ⟨hx.1, hy_val ▸ hx.2⟩
        have hsup_eq : supNormOn (Set.Icc 0 1) (fun u ↦ u ^ n * Q.eval u) = M := by
          dsimp [M]; congr 1; ext u; rw [hP_deriv, eval_mul, eval_pow, eval_X]
        rw [hP_deriv, eval_mul, eval_pow, eval_X]; exact h34.trans_eq (by rw [hsup_eq])
      rw [intervalIntegral.integral_mul_const] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (integral_rpow_half_le hn hy0 hy1) hM_nn)
  have hint2 : ∫ x in y..1, |P.derivative.eval x| ≤ (10 * (k : ℝ) / (n : ℝ)) * M := by
    have hbound : ∫ x in y..1, |P.derivative.eval x| ≤ ∫ _x in y..1, M :=
      intervalIntegral.integral_mono_on hy1
        (P.derivative.continuous.abs.intervalIntegrable y 1) intervalIntegrable_const
        fun x hx ↦ le_supNormOn_of_continuousOn isCompact_Icc P.derivative.continuous.continuousOn
          ⟨hy0.trans hx.1, hx.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left (1 - 10 * (k : ℝ) / (n : ℝ)) 0]) hM_nn)
  have htv_le : totalVariationIcc 0 1 (fun x ↦ P.eval x) ≤ (12 * (k : ℝ) / (n : ℝ)) * M := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hsum_le : 2 / (n : ℝ) + 10 * (k : ℝ) / (n : ℝ) ≤ 12 * (k : ℝ) / (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    calc totalVariationIcc 0 1 (fun x ↦ P.eval x)
        ≤ (2 / (n : ℝ) + 10 * (k : ℝ) / (n : ℝ)) * M := by linarith
      _ ≤ (12 * (k : ℝ) / (n : ℝ)) * M := mul_le_mul_of_nonneg_right hsum_le hM_nn
  refine ⟨?_, fun hP1 ↦ div_le_div_of_nonneg_left hM_nn (abs_pos.mpr hP1)
    (abs_eval_one_le_totalVariationIcc_of_mem_incompletePoly hP)⟩
  rw [div_mul_div_comm, one_mul,
    div_le_div_iff₀ (by positivity) (totalVariationIcc_poly_pos_of_mem_incompletePoly hP)]
  have hlhs : (n : ℝ) * totalVariationIcc 0 1 (fun x ↦ P.eval x) ≤
      (n : ℝ) * ((12 * (k : ℝ) / (n : ℝ)) * M) := mul_le_mul_of_nonneg_left htv_le hn_pos.le
  have hrhs : (n : ℝ) * ((12 * (k : ℝ) / (n : ℝ)) * M) = M * (12 * (k : ℝ)) := by
    field_simp [hn_pos.ne']
  linarith

/-- Upper bound witness in Theorem 2.1 (parameterized by the restricted-zeros Bernstein bound):
there exists $c_2 > 0$ such that for all $n, k \ge 1$ there is $P \in \mathcal{P}_{n,k}$ with
$P(1) \neq 0$ and $\|P'\|_{[0, 1]} / |P(1)| \le c_2 (n / k + 1)$. -/
theorem theorem_2_1_upper_of_lemma_3_9 {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ P ∈ incompletePoly n k, P.eval 1 ≠ 0 ∧
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1| ≤
          c₂ * ((n : ℝ) / (k : ℝ) + 1) := by
  set c₅ := muntzChebyshevL2ConstOf c₃
  have hc₅ : 0 < c₅ := muntzChebyshevL2ConstOf_pos hc₃
  refine ⟨max 160 (160 / c₅), by positivity, fun n k hn hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase_pos : 0 < (n : ℝ) / (k : ℝ) + 1 := by positivity
  by_cases hsmall : n < 160 ∨ k ≤ 5
  · refine ⟨(X : ℝ[X]) ^ (n + 1), X_pow_succ_mem_incompletePoly n hk, by simp, ?_⟩
    rw [X_pow_succ_deriv_supNormOn]; simp only [eval_pow, eval_X, one_pow, abs_one, div_one]
    have hle_160 : (n : ℝ) + 1 ≤ 160 * ((n : ℝ) / (k : ℝ) + 1) := by
      rcases hsmall with hn_lt | hk_le
      · have : (n : ℝ) + 1 ≤ 160 := by exact_mod_cast (by omega : n + 1 ≤ 160)
        nlinarith [div_nonneg hn_pos.le hk_pos.le]
      · have hk_le' : (k : ℝ) ≤ 5 := by exact_mod_cast hk_le
        have hnk : (n : ℝ) + 1 ≤ 5 * ((n : ℝ) / (k : ℝ) + 1) := by
          rw [div_add_one hk_pos.ne', mul_div_assoc', le_div_iff₀ hk_pos]; nlinarith
        linarith
    exact hle_160.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hbase_pos.le)
  · push Not at hsmall
    obtain ⟨hn160, hk6⟩ := hsmall
    set ν := n / 2
    set κ := min ((k - 2) / 2) (n / 80)
    have hκ : 2 ≤ κ := by omega
    have hνκ : 20 * κ ≤ ν := by omega
    have hκk : 2 * κ ≤ k - 2 := by omega
    let P := polyAntiDeriv ((X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2)
    obtain ⟨hP_mem, -, -⟩ := muntzChebyshev_sq_antideriv_props hκ hνκ rfl hκk
    obtain ⟨hP1_ge, hP1_ne⟩ := muntzChebyshev_sq_antideriv_eval_one_ge hc₃ h36 hκ hνκ rfl hκk
    have hP'_le := muntzChebyshev_sq_antideriv_deriv_supNormOn_le_one hκ hνκ rfl hκk
    have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
    have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
    have hν_div_κ : (ν : ℝ) / (κ : ℝ) ≤ 80 * ((n : ℝ) / (k : ℝ) + 1) := by
      rcases le_total ((k - 2) / 2) (n / 80) with hmin | hmin
      · have hκ_eq : κ = (k - 2) / 2 := Nat.min_eq_left hmin
        have hk_le_4κ : (k : ℝ) ≤ 4 * (κ : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * κ)
        have h2ν_le_n : 2 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * ν ≤ n)
        rw [div_le_iff₀ hκ_pos]
        have h1 : (n : ℝ) ≤ 4 * ((n : ℝ) / (k : ℝ)) * (κ : ℝ) := by
          rw [mul_assoc, mul_comm ((n : ℝ) / (k : ℝ)) (κ : ℝ), ← mul_assoc, ← mul_div_assoc,
            le_div_iff₀ hk_pos]
          nlinarith
        nlinarith [div_nonneg hn_pos.le hk_pos.le]
      · have hκ_eq : κ = n / 80 := Nat.min_eq_right hmin
        have hn_le_160κ : (n : ℝ) ≤ 160 * (κ : ℝ) := by exact_mod_cast (by omega : n ≤ 160 * κ)
        have h2ν_le_n : 2 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * ν ≤ n)
        rw [div_le_iff₀ hκ_pos]; nlinarith [div_nonneg hn_pos.le hk_pos.le]
    refine ⟨P, hP_mem, hP1_ne, ?_⟩
    calc supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1|
        ≤ 1 / ((1 / 2 : ℝ) * (c₅ * (κ : ℝ) / (ν : ℝ))) :=
          div_le_div₀ zero_le_one hP'_le (by positivity) (hP1_ge.trans (le_abs_self _))
      _ = (2 / c₅) * ((ν : ℝ) / (κ : ℝ)) := by field_simp [hc₅.ne', hν_pos.ne', hκ_pos.ne']
      _ ≤ (2 / c₅) * (80 * ((n : ℝ) / (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hν_div_κ (by positivity)
      _ = (160 / c₅) * ((n : ℝ) / (k : ℝ) + 1) := by ring
      _ ≤ max 160 (160 / c₅) * ((n : ℝ) / (k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hbase_pos.le

/-- Theorem 2.1 (real `sInf` form, parameterized by the restricted-zeros Bernstein bound). -/
theorem theorem_2_1_of_lemma_3_9 {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvSet : Set ℝ :=
        (fun P : ℝ[X] ↦ supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k
      let endSet : Set ℝ :=
        (fun P : ℝ[X] ↦ supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1|) ''
          {P ∈ incompletePoly n k | P.eval 1 ≠ 0}
      (1 / 12 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ sInf tvSet ∧
        sInf tvSet ≤ sInf endSet ∧
        sInf endSet ≤ c₂ * ((n : ℝ) / (k : ℝ) + 1) := by
  obtain ⟨c₂, hc₂, hup⟩ := theorem_2_1_upper_of_lemma_3_9 hc₃ h36
  exact ⟨c₂, hc₂, fun n k hn hk ↦ sInf_chain_of_bounds (fun _ _ ↦ supNormOn_nonneg _ _)
    (fun _ hP ↦ theorem_2_1_lower hn hk hP) (hup n k hn hk)⟩

/-- Equivalence between the extended nonnegative real `⨅ P ∈ incompletePoly n k` infima and the
real `sInf` infima in Theorem 2.1 for all $n, k \ge 1$. -/
theorem theorem_2_1_ennreal_eq_ofReal_sInf {n k : ℕ} (hk : 1 ≤ k) :
    (⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)) /
          ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))) =
      ENNReal.ofReal (sInf ((fun P : ℝ[X] ↦
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k)) ∧
    (⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)) /
          ENNReal.ofReal |P.eval 1|) =
      ENNReal.ofReal (sInf ((fun P : ℝ[X] ↦
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1|) ''
          {P ∈ incompletePoly n k | P.eval 1 ≠ 0})) :=
  ennreal_ratios_eq_ofReal_sInf hk (fun _ _ ↦ supNormOn_nonneg _ _) fun _ hP ↦
    supNormOn_poly_pos_of_ne_zero zero_lt_one (derivative_ne_zero_of_mem_incompletePoly hP)

/-- Theorem 2.1 (`ℝ≥0∞`-valued `⨅` form, parameterized by the restricted-zeros Bernstein bound). -/
theorem theorem_2_1_ennreal_of_lemma_3_9 {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)) /
          ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))
      let endInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)) /
          ENNReal.ofReal |P.eval 1|
      ENNReal.ofReal ((1 / 12 : ℝ) * ((n : ℝ) / (k : ℝ))) ≤ tvInf ∧
        tvInf ≤ endInf ∧
        endInf ≤ ENNReal.ofReal (c₂ * ((n : ℝ) / (k : ℝ) + 1)) := by
  obtain ⟨c₂, hc₂, hreal⟩ := theorem_2_1_of_lemma_3_9 hc₃ h36
  exact ⟨c₂, hc₂, fun n k hn hk ↦ by
    obtain ⟨h1, h2, h3⟩ := hreal n k hn hk
    obtain ⟨heq1, heq2⟩ := theorem_2_1_ennreal_eq_ofReal_sInf (n := n) hk
    dsimp only; rw [heq1, heq2]
    exact ⟨ENNReal.ofReal_le_ofReal h1, ENNReal.ofReal_le_ofReal h2, ENNReal.ofReal_le_ofReal h3⟩⟩

/-! ### Reverse Bernstein inequality for incomplete polynomials (Theorem 2.2) -/

private lemma integral_one_div_sqrt_one_sub_sq_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ x in y..1, 1 / Real.sqrt (1 - x ^ 2) ≤ Real.sqrt ((80000 / 32041 : ℝ) * (1 - y)) := by
  rw [TauCeti.integral_one_div_sqrt_one_sub_sq, Real.arcsin_one,
    ← Real.arccos_eq_pi_div_two_sub_arcsin]
  set θ := Real.arccos y
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg y
  have hθ_half : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hy0
  have hcos : Real.cos θ = y := Real.cos_arccos (by linarith) hy1
  have hpi_half : Real.pi / 2 ≤ 158 / 100 := by
    have hcos_158 : Real.cos (158 / 100) ≤ 0 := by
      have hsin79 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 79 / 100)
      have hc : Real.cos (158 / 100) = 1 - 2 * Real.sin (79 / 100) ^ 2 := by
        have h2 := Real.cos_two_mul (79 / 100)
        norm_num at h2
        have hsc := Real.sin_sq_add_cos_sq (79 / 100)
        linarith
      nlinarith
    calc Real.pi / 2 = Real.arccos 0 := Real.arccos_zero.symm
      _ ≤ Real.arccos (Real.cos (158 / 100)) := Real.arccos_le_arccos hcos_158
      _ = 158 / 100 := Real.arccos_cos (by norm_num) (by linarith [Real.two_le_pi])
  have hsin_lower : (179 / 400 : ℝ) * θ ≤ Real.sin (θ / 2) := by
    rcases eq_or_lt_of_le hθ0 with h0 | hpos
    · simp [← h0]
    · have hu_pos : 0 < θ / 2 := by linarith
      have hu_le : θ / 2 ≤ 79 / 100 := by linarith
      have hcube := Real.sin_gt_sub_cube hu_pos
      have hu2 : (θ / 2) ^ 2 ≤ (79 / 100 : ℝ) ^ 2 := by nlinarith
      have hu3 : (θ / 2) ^ 3 ≤ (79 / 100 : ℝ) ^ 2 * (θ / 2) := by
        nlinarith [sq_nonneg (θ / 2)]
      linarith
  have hhalf_angle : 1 - y = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    linarith
  have hsq : θ ^ 2 ≤ (80000 / 32041 : ℝ) * (1 - y) := by
    have hsin_sq : ((179 / 400 : ℝ) * θ) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 179 / 400) hθ0]
    linarith
  exact (Real.sqrt_sq hθ0).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma weighted_deriv_supNormOn_pos_of_mem_incompletePoly {n k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) :
    0 < supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) := by
  classical
  have hP' : P.derivative ≠ 0 := derivative_ne_zero_of_mem_incompletePoly hP
  obtain ⟨x₀, hx₀, hxnot⟩ :=
    (Set.Ioo_infinite zero_lt_one).exists_notMem_finset P.derivative.roots.toFinset
  have heval : P.derivative.eval x₀ ≠ 0 := fun h0 ↦
    hxnot (Multiset.mem_toFinset.mpr ((mem_roots hP').mpr h0))
  have hsqrt_pos : 0 < Real.sqrt (1 - x₀ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx₀.1, hx₀.2])
  exact lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero heval hsqrt_pos.ne'))
    (le_supNormOn_of_continuousOn isCompact_Icc
      (P.derivative.continuous.continuousOn.mul
        ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)) ⟨hx₀.1.le, hx₀.2.le⟩)

private lemma muntzChebyshev_sq_antideriv_weighted_supNormOn_le {n k ν κ : ℕ}
    (hn160 : 160 ≤ n) (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν)
    (hν : ν = n / 2) (hκk : 2 * κ ≤ k - 2) :
    let P := polyAntiDeriv ((X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2)
    supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) ≤
      (20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) := by
  intro P
  obtain ⟨hP_mem, hP_deriv, -⟩ := muntzChebyshev_sq_antideriv_props hκ hνκ hν hκk
  set f : ℝ → ℝ := fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    P.derivative.continuous.continuousOn.mul
      ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)
  obtain ⟨y, hy_mem, hy_max⟩ :=
    exists_mem_eq_supNormOn isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one) hf_cont
  have hf_sup_pos := weighted_deriv_supNormOn_pos_of_mem_incompletePoly hP_mem
  set k' := 2 * κ + 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hy_ge : 1 - 10 * (k' : ℝ) / (n : ℝ) ≤ y := by
    by_contra! hlt
    obtain ⟨S₀, hS₀, hTeq⟩ := mem_muntzSpace_iff.mp (muntzChebyshev_mem_muntzSpace ν κ)
    have hS₀2 : S₀ ^ 2 ∈ polyDegLe (k' - 1) := by
      refine polyDegLe_mono (by omega : 2 * κ ≤ k' - 1) ?_
      rw [sq]; simpa [two_mul] using mul_mem_polyDegLe hS₀ hS₀
    have hr_sum : (n - 2 * ν) + 2 * ν = n := by omega
    have hP'_fac : ∀ u : ℝ, f u = u ^ n * (S₀ ^ 2).eval u * Real.sqrt (1 - u ^ 2) := fun u ↦ by
      dsimp [f]; rw [hP_deriv, hTeq]; simp only [eval_mul, eval_pow, eval_X]
      calc u ^ (n - 2 * ν) * (u ^ ν * S₀.eval u) ^ 2 * Real.sqrt (1 - u ^ 2)
          = (u ^ (n - 2 * ν) * (u ^ ν) ^ 2) * S₀.eval u ^ 2 * Real.sqrt (1 - u ^ 2) := by ring
        _ = u ^ n * S₀.eval u ^ 2 * Real.sqrt (1 - u ^ 2) := by
            rw [← pow_mul, mul_comm ν 2, ← pow_add, hr_sum]
    have hy_pos : 0 < y := by
      by_contra! hy0
      have hfy0 : f y = 0 := by
        rw [hP'_fac, le_antisymm hy0 hy_mem.1, zero_pow (by omega : n ≠ 0), zero_mul, zero_mul]
      rw [← hy_max, hfy0, abs_zero] at hf_sup_pos; exact lt_irrefl 0 hf_sup_pos
    have hy_lt_one : y < 1 := by
      have h10k'_pos : 0 < 10 * (k' : ℝ) / (n : ℝ) := by positivity
      linarith
    have h35 := lemma_3_5 (by omega : 1 ≤ n) (by omega : 1 ≤ k') hS₀2 ⟨hy_mem.1, hlt.le⟩
    rw [show (fun u ↦ u ^ n * (S₀ ^ 2).eval u * Real.sqrt (1 - u ^ 2)) = f from
      funext fun u ↦ (hP'_fac u).symm] at h35
    dsimp only [f] at h35 hy_max hP'_fac; rw [← hP'_fac y] at h35
    have hmul_lt := mul_lt_mul_of_pos_right
      (Real.rpow_lt_one hy_pos.le hy_lt_one (by positivity : (0 : ℝ) < (n : ℝ) / 2)) hf_sup_pos
    linarith [hy_max, h35, hmul_lt]
  have hP'y_le : |P.derivative.eval y| ≤ 1 :=
    (le_supNormOn_of_continuousOn isCompact_Icc P.derivative.continuous.continuousOn hy_mem).trans
      (muntzChebyshev_sq_antideriv_deriv_supNormOn_le_one hκ hνκ hν hκk)
  have h1y2_le : 1 - y ^ 2 ≤ 20 * (k' : ℝ) / (n : ℝ) := by
    calc 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
      _ ≤ (10 * (k' : ℝ) / (n : ℝ)) * 2 :=
          mul_le_mul (by linarith) (by linarith [hy_mem.2]) (by linarith [hy_mem.1]) (by positivity)
      _ = 20 * (k' : ℝ) / (n : ℝ) := by ring
  rw [← hy_max]; dsimp [f]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow]
  calc |P.derivative.eval y| * Real.sqrt (1 - y ^ 2)
      ≤ 1 * Real.sqrt (20 * (k' : ℝ) / (n : ℝ)) :=
        mul_le_mul hP'y_le (Real.sqrt_le_sqrt h1y2_le) (Real.sqrt_nonneg _) zero_le_one
    _ = Real.sqrt (20 * (k' : ℝ) / (n : ℝ)) := one_mul _

/-- Pointwise lower bound in Theorem 2.2 with explicit constant $c_1 = 1 / 6$: for all
$n, k \ge 1$ and $P \in \mathcal{P}_{n,k}$,
$\frac{1}{6} \left(\frac{n}{k}\right)^{1/2} \le
\frac{\|P'(x)\sqrt{1-x^2}\|_{[0, 1]}}{V_0^1(P)} \le
\frac{\|P'(x)\sqrt{1-x^2}\|_{[0, 1]}}{|P(1)|}$
(with the second inequality whenever $P(1) \neq 0$). -/
theorem theorem_2_2_lower {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) :
    (1 / 6 : ℝ) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x) ∧
      (P.eval 1 ≠ 0 →
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
            totalVariationIcc 0 1 (fun x ↦ P.eval x) ≤
          supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
            |P.eval 1|) := by
  obtain ⟨Q, hQ, hP_deriv⟩ := derivative_factor_of_mem_incompletePoly hk hP
  set S : ℝ → ℝ := fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)
  set M := supNormOn (Set.Icc 0 1) S
  have hM_nn : 0 ≤ M := supNormOn_nonneg _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set y := max (1 - 10 * (k : ℝ) / (n : ℝ)) 0
  have hy0 : 0 ≤ y := le_max_right _ _
  have hy1 : y ≤ 1 := max_le (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 10 * k) hn_pos.le])
    zero_le_one
  have htv_eq : totalVariationIcc 0 1 (fun x ↦ P.eval x) =
      (∫ x in (0 : ℝ)..y, |P.derivative.eval x|) + (∫ x in y..1, |P.derivative.eval x|) := by
    rw [totalVariationIcc_poly]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (P.derivative.continuous.abs.intervalIntegrable 0 y)
      (P.derivative.continuous.abs.intervalIntegrable y 1)).symm
  have hint1 : ∫ x in (0 : ℝ)..y, |P.derivative.eval x| ≤
      (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) * M := by
    rcases le_or_gt (1 - 10 * (k : ℝ) / (n : ℝ)) 0 with hneg | hpos
    · dsimp [y]; rw [max_eq_right hneg, intervalIntegral.integral_same]; positivity
    · have hy_val : y = 1 - 10 * (k : ℝ) / (n : ℝ) := max_eq_left hpos.le
      have h1y_eq : 1 - y = 10 * (k : ℝ) / (n : ℝ) := by linarith
      have h1y_pos : 0 < 1 - y := by rw [h1y_eq]; positivity
      have hbound : ∫ x in (0 : ℝ)..y, |P.derivative.eval x| ≤
          ∫ x in (0 : ℝ)..y, x ^ ((n : ℝ) / 2) * (M / Real.sqrt (1 - y)) := by
        refine intervalIntegral.integral_mono_on hy0
          (P.derivative.continuous.abs.intervalIntegrable 0 y)
          (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)).mul
            continuous_const).intervalIntegrable 0 y) fun x hx ↦ ?_
        have h35 := lemma_3_5 hn hk hQ ⟨hx.1, hy_val ▸ hx.2⟩
        have hsup_eq : supNormOn (Set.Icc 0 1) (fun u ↦ u ^ n * Q.eval u * Real.sqrt (1 - u ^ 2)) =
            M := by
          dsimp [M, S]; congr 1; ext u; rw [hP_deriv, eval_mul, eval_pow, eval_X]
        have hSx : x ^ n * Q.eval x * Real.sqrt (1 - x ^ 2) = S x := by
          dsimp [S]; rw [hP_deriv, eval_mul, eval_pow, eval_X]
        rw [hSx, hsup_eq] at h35; dsimp [S] at h35
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h35
        rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr h1y_pos)]
        exact (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2, hy1])) (abs_nonneg _)).trans h35
      rw [intervalIntegral.integral_mul_const] at hbound
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hsq_le : ((2 / (n : ℝ)) / Real.sqrt (10 * (k : ℝ) / (n : ℝ))) ^ 2 ≤
          (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) hn_pos]
        calc (2 / (n : ℝ)) ^ 2 * (n : ℝ) = 4 / (n : ℝ) := by field_simp [hn_pos.ne']; norm_num
          _ ≤ (k : ℝ) * (10 * (k : ℝ) / (n : ℝ)) := by
              rw [mul_div_assoc', div_le_div_iff₀ hn_pos hn_pos]
              exact mul_le_mul_of_nonneg_right (by nlinarith : (4 : ℝ) ≤ k * (10 * k)) hn_pos.le
      have hcoeff_le : (2 / (n : ℝ)) * (M / Real.sqrt (1 - y)) ≤
          (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) * M := by
        rw [h1y_eq, show (2 / (n : ℝ)) * (M / Real.sqrt (10 * (k : ℝ) / (n : ℝ))) =
          ((2 / (n : ℝ)) / Real.sqrt (10 * (k : ℝ) / (n : ℝ))) * M by ring]
        exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq hsq_le (by positivity)) hM_nn
      exact hbound.trans ((mul_le_mul_of_nonneg_right
        (integral_rpow_half_le hn hy0 hy1) (by positivity)).trans hcoeff_le)
  have hint2 : ∫ x in y..1, |P.derivative.eval x| ≤
      (5 * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2))) * M := by
    have hbound : ∫ x in y..1, |P.derivative.eval x| ≤
        ∫ x in y..1, M * (1 / Real.sqrt (1 - x ^ 2)) := by
      rw [intervalIntegral.integral_of_le hy1, intervalIntegral.integral_of_le hy1]
      refine MeasureTheory.setIntegral_mono_ae_restrict
        ((P.derivative.continuous.abs.intervalIntegrable y 1).1)
        (((TauCeti.integrable_one_div_sqrt_one_sub_sq.const_mul M).intervalIntegrable
          (a := y) (b := 1)).1) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_iff.mpr
          (by simp only [not_not, Set.ofPred_eq_eq_singleton, MeasureTheory.measure_singleton] :
            MeasureTheory.volume {x : ℝ | ¬ x ≠ 1} = 0))] with x hx hx_ne
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx_ne
      have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hy0.trans hx.1.le, hx1])
      have hSx : |S x| ≤ M :=
        le_supNormOn_of_continuousOn isCompact_Icc
          (P.derivative.continuous.continuousOn.mul
            ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn))
          ⟨hy0.trans hx.1.le, hx1.le⟩
      dsimp [S] at hSx; rw [abs_mul, abs_of_nonneg hsqrt_pos.le] at hSx
      rw [mul_one_div, le_div_iff₀ hsqrt_pos]; exact hSx
    rw [intervalIntegral.integral_const_mul] at hbound
    have hsqrt_le : Real.sqrt ((80000 / 32041 : ℝ) * (1 - y)) ≤
        5 * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
      have h1y : 1 - y ≤ 10 * ((k : ℝ) / (n : ℝ)) := by
        simpa [mul_div_assoc] using (show 1 - y ≤ 10 * (k : ℝ) / (n : ℝ) by
          linarith [le_max_left (1 - 10 * (k : ℝ) / (n : ℝ)) 0])
      have hsq : Real.sqrt ((80000 / 32041 : ℝ) * (1 - y)) ^ 2 ≤
          (5 * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (by positivity)]
        norm_num; linarith [div_nonneg hk_pos.le hn_pos.le]
      exact le_of_sq_le_sq hsq (by positivity)
    calc ∫ x in y..1, |P.derivative.eval x|
        ≤ M * ∫ x in y..1, 1 / Real.sqrt (1 - x ^ 2) := hbound
      _ ≤ M * Real.sqrt ((80000 / 32041 : ℝ) * (1 - y)) :=
          mul_le_mul_of_nonneg_left (integral_one_div_sqrt_one_sub_sq_le hy0 hy1) hM_nn
      _ ≤ M * (5 * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2))) := by gcongr
      _ = (5 * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2))) * M := by ring
  refine ⟨?_, fun hP1 ↦ div_le_div_of_nonneg_left hM_nn (abs_pos.mpr hP1)
    (abs_eval_one_le_totalVariationIcc_of_mem_incompletePoly hP)⟩
  rw [show (1 / 6 : ℝ) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) =
      (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) / 6 by ring,
    div_le_div_iff₀ (by positivity) (totalVariationIcc_poly_pos_of_mem_incompletePoly hP)]
  have hprod_one : (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) *
      (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) = 1 by field_simp [hn_pos.ne', hk_pos.ne'],
      Real.one_rpow]
  calc (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) * totalVariationIcc 0 1 (fun x ↦ P.eval x)
      ≤ (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) *
          ((6 * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2))) * M) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = M * (6 * ((((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) *
          (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)))) := by ring
    _ = M * 6 := by rw [hprod_one, mul_one]

/-- Upper bound witness in Theorem 2.2 (parameterized by the restricted-zeros Bernstein bound):
there exists $c_2 > 0$ such that for all $n, k \ge 1$ there is $P \in \mathcal{P}_{n,k}$ with
$P(1) \neq 0$ and $\|P'(x)\sqrt{1-x^2}\|_{[0, 1]} / |P(1)| \le c_2 (n / k + 1)^{1/2}$. -/
theorem theorem_2_2_upper_of_lemma_3_9 {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ P ∈ incompletePoly n k, P.eval 1 ≠ 0 ∧
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
          |P.eval 1| ≤ c₂ * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
  set c₅ := muntzChebyshevL2ConstOf c₃
  have hc₅ : 0 < c₅ := muntzChebyshevL2ConstOf_pos hc₃
  refine ⟨max 160 (160 / c₅), by positivity, fun n k hn hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase_ge_one : 1 ≤ (n : ℝ) / (k : ℝ) + 1 := by linarith [div_nonneg hn_pos.le hk_pos.le]
  have hrpow_pos : 0 < ((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by positivity
  by_cases hsmall : n < 160 ∨ k ≤ 5
  · refine ⟨(X : ℝ[X]) ^ (n + 1), X_pow_succ_mem_incompletePoly n hk, by simp, ?_⟩
    simp only [eval_pow, eval_X, one_pow, abs_one, div_one]
    exact (X_pow_succ_weighted_deriv_supNormOn_le hn hk hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)
  · push Not at hsmall
    obtain ⟨hn160, hk6⟩ := hsmall
    set ν := n / 2
    set κ := min ((k - 2) / 2) (n / 80)
    have hκ : 2 ≤ κ := by omega
    have hνκ : 20 * κ ≤ ν := by omega
    have hκk : 2 * κ ≤ k - 2 := by omega
    let P := polyAntiDeriv ((X : ℝ[X]) ^ (n - 2 * ν) * (muntzChebyshev ν κ) ^ 2)
    obtain ⟨hP_mem, -, -⟩ := muntzChebyshev_sq_antideriv_props hκ hνκ rfl hκk
    obtain ⟨hP1_ge, hP1_ne⟩ := muntzChebyshev_sq_antideriv_eval_one_ge hc₃ h36 hκ hνκ rfl hκk
    have hnum_le := muntzChebyshev_sq_antideriv_weighted_supNormOn_le hn160 hκ hνκ rfl hκk
    have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
    have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
    have hprod_bound :
        (20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) * ((ν : ℝ) / (κ : ℝ)) ≤
          80 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
      rcases le_total ((k - 2) / 2) (n / 80) with hmin | hmin
      · have hκ_eq : κ = (k - 2) / 2 := Nat.min_eq_left hmin
        have hk'_le_k : ((2 * κ + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (by omega : 2 * κ + 2 ≤ k)
        have hk_le_4κ : (k : ℝ) ≤ 4 * (κ : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * κ)
        have h2ν_le_n : 2 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * ν ≤ n)
        have hν_div_κ : (ν : ℝ) / (κ : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by
          rw [div_le_iff₀ hκ_pos, mul_assoc, mul_comm ((n : ℝ) / (k : ℝ)) (κ : ℝ), ← mul_assoc,
            ← mul_div_assoc, le_div_iff₀ hk_pos]; nlinarith
        have h20_split : (20 * (k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) =
            (20 : ℝ) ^ ((1 : ℝ) / 2) * (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
          rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        have hnk_split : (n : ℝ) / (k : ℝ) =
            (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) := by
          rw [← Real.rpow_add (by positivity), add_halves, Real.rpow_one]
        have hprod_one : (((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) *
            (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            show ((k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ)) = 1 by
              field_simp [hn_pos.ne', hk_pos.ne'], Real.one_rpow]
        have h20_sqrt_le : 2 * (20 : ℝ) ^ ((1 : ℝ) / 2) ≤ 80 := by
          refine le_of_sq_le_sq ?_ (by norm_num)
          rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]; norm_num
        calc (20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) * ((ν : ℝ) / (κ : ℝ))
            ≤ (20 * (k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) * (2 * ((n : ℝ) / (k : ℝ))) :=
              mul_le_mul (Real.rpow_le_rpow (by positivity)
                (div_le_div_of_nonneg_right (by linarith) hn_pos.le) (by norm_num))
                hν_div_κ (by positivity) (by positivity)
          _ = (2 * (20 : ℝ) ^ ((1 : ℝ) / 2)) *
                ((((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2)) *
                  (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2))) *
                (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) := by
              rw [h20_split]; conv_lhs => rw [hnk_split]
              ring
          _ = (2 * (20 : ℝ) ^ ((1 : ℝ) / 2)) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) := by
              rw [hprod_one, mul_one]
          _ ≤ 80 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul h20_sqrt_le (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
                (by positivity) (by norm_num)
      · have hκ_eq : κ = n / 80 := Nat.min_eq_right hmin
        have hn_le_160κ : (n : ℝ) ≤ 160 * (κ : ℝ) := by exact_mod_cast (by omega : n ≤ 160 * κ)
        have h2ν_le_n : 2 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * ν ≤ n)
        have hν_div_κ : (ν : ℝ) / (κ : ℝ) ≤ 80 := by rw [div_le_iff₀ hκ_pos]; linarith
        have hfrac : 20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast (by omega : 20 * (2 * κ + 2) ≤ n)
        have h20_le_one : (20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ 1 :=
          (Real.rpow_le_rpow (by positivity) hfrac (by norm_num)).trans_eq (Real.one_rpow _)
        calc (20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) * ((ν : ℝ) / (κ : ℝ))
            ≤ 1 * 80 := mul_le_mul h20_le_one hν_div_κ (by positivity) zero_le_one
          _ ≤ 80 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
              nlinarith [Real.one_le_rpow hbase_ge_one (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ⟨P, hP_mem, hP1_ne, ?_⟩
    calc supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) / |P.eval 1|
        ≤ (20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) /
            ((1 / 2 : ℝ) * (c₅ * (κ : ℝ) / (ν : ℝ))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) (hP1_ge.trans (le_abs_self _))
      _ = (2 / c₅) *
            ((20 * ((2 * κ + 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) * ((ν : ℝ) / (κ : ℝ))) := by
          field_simp [hc₅.ne', hν_pos.ne', hκ_pos.ne']
      _ ≤ (2 / c₅) * (80 * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = (160 / c₅) * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ max 160 (160 / c₅) * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le

/-- Theorem 2.2 (real `sInf` form, parameterized by the restricted-zeros Bernstein bound). -/
theorem theorem_2_2_of_lemma_3_9 {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvSet : Set ℝ :=
        (fun P : ℝ[X] ↦
          supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
            totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k
      let endSet : Set ℝ :=
        (fun P : ℝ[X] ↦
          supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
            |P.eval 1|) '' {P ∈ incompletePoly n k | P.eval 1 ≠ 0}
      (1 / 6 : ℝ) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) ≤ sInf tvSet ∧
        sInf tvSet ≤ sInf endSet ∧
        sInf endSet ≤ c₂ * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨c₂, hc₂, hup⟩ := theorem_2_2_upper_of_lemma_3_9 hc₃ h36
  exact ⟨c₂, hc₂, fun n k hn hk ↦ sInf_chain_of_bounds (fun _ _ ↦ supNormOn_nonneg _ _)
    (fun _ hP ↦ theorem_2_2_lower hn hk hP) (hup n k hn hk)⟩

/-- Equivalence between the extended nonnegative real `⨅ P ∈ incompletePoly n k` infima and the
real `sInf` infima in Theorem 2.2 for all $n, k \ge 1$. -/
theorem theorem_2_2_ennreal_eq_ofReal_sInf {n k : ℕ} (hk : 1 ≤ k) :
    (⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1)
          (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2))) /
        ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))) =
      ENNReal.ofReal (sInf ((fun P : ℝ[X] ↦
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k)) ∧
    (⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1)
          (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2))) /
        ENNReal.ofReal |P.eval 1|) =
      ENNReal.ofReal (sInf ((fun P : ℝ[X] ↦
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
          |P.eval 1|) '' {P ∈ incompletePoly n k | P.eval 1 ≠ 0})) :=
  ennreal_ratios_eq_ofReal_sInf hk (fun _ _ ↦ supNormOn_nonneg _ _) fun _ hP ↦
    weighted_deriv_supNormOn_pos_of_mem_incompletePoly hP

/-- Theorem 2.2 (`ℝ≥0∞`-valued `⨅` form, parameterized by the restricted-zeros Bernstein bound). -/
theorem theorem_2_2_ennreal_of_lemma_3_9 {c₃ : ℝ} (hc₃ : 0 < c₃)
    (h36 : ∀ {ν κ : ℕ}, 1 ≤ κ → ∀ {P : ℝ[X]}, P ∈ polyDegLe (ν + κ) →
      (∀ [DecidablePred (· ∈ openUnitDiameterDisk)],
        ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        |P.derivative.eval x| ≤
          c₃ * (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
            supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)) :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1)
          (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2))) /
        ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))
      let endInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1)
          (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2))) /
        ENNReal.ofReal |P.eval 1|
      ENNReal.ofReal ((1 / 6 : ℝ) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2))) ≤ tvInf ∧
        tvInf ≤ endInf ∧
        endInf ≤ ENNReal.ofReal (c₂ * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2))) := by
  obtain ⟨c₂, hc₂, hreal⟩ := theorem_2_2_of_lemma_3_9 hc₃ h36
  exact ⟨c₂, hc₂, fun n k hn hk ↦ by
    obtain ⟨h1, h2, h3⟩ := hreal n k hn hk
    obtain ⟨heq1, heq2⟩ := theorem_2_2_ennreal_eq_ofReal_sInf (n := n) hk
    dsimp only; rw [heq1, heq2]
    exact ⟨ENNReal.ofReal_le_ofReal h1, ENNReal.ofReal_le_ofReal h2, ENNReal.ofReal_le_ofReal h3⟩⟩

end Papers.arxiv_1809_07733

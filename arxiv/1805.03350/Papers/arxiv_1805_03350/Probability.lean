module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability Tools: Poisson Approximation and Hoeffding's Inequality

This module proves Lemma 1 (`thm:pois`, Poisson approximation, Corollary 5.9 in Mitzenmacher &
Upfal) and Lemma 2 (`thm:hoeffding`, Hoeffding's inequality) from Section 2 of
`main.tex` (`arXiv:1805.03350`), together with elementary
factorial bounds and Poisson moment/tail lemmas used in Lemma 4 and Theorem 3.

## Main results

* `factorial_le_exp_mul_sqrt`: elementary Stirling upper bound `m! ≤ e * √m * (m / e)^m` (`m ≥ 1`).
* `pow_div_exp_le_factorial`: lower bound `(k / e)^k ≤ k!`.
* `poisson_approximation`: **Lemma 1 (`thm:pois`)** comparing balls-and-bins counts to i.i.d.
  `Poisson(m / n)` variables.
* `hoeffding_inequality` & `hoeffding_inequality_lower`: **Lemma 2 (`thm:hoeffding`)** for
  independent bounded random variables.
* `poissonMeasure_integral_sq` & `poissonMeasure_tail_le`: second moment `r + r^2` and
  exponential tail bound for `ProbabilityTheory.poissonMeasure r`.
-/

public section

namespace Papers.arxiv_1805_03350

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat

/-! ### Elementary Factorial / Stirling Bounds -/

/-- Lower bound `(k / e)^k ≤ k!` for all `k : ℕ`. -/
theorem pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (k : ℝ) := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp
  have hepow : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, hepow]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h1

/-- Elementary inequality `2 * x ≤ log (1 + x) - log (1 - x)` for `0 ≤ x < 1`. -/
private lemma two_mul_le_log_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · apply ContinuousOn.sub
      · apply ContinuousOn.sub
        · refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
          linarith [ht.1]
        · refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
          linarith [ht.2]
      · fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
        have hlin : HasDerivAt (fun u ↦ (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add 1
        simpa using hlin.log (by linarith [ht.1])
      have h2 : HasDerivAt (fun u ↦ Real.log (1 - u)) ((-1) / (1 - t)) t := by
        have hlin : HasDerivAt (fun u ↦ (1 : ℝ) - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using hlin.log (by linarith [ht.2])
      have h3 : HasDerivAt (fun u ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hf : HasDerivAt f (1 / (1 + t) - (-1) / (1 - t) - 2) t := (h1.sub h2).sub h3
      exact hf.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
        have hlin : HasDerivAt (fun u ↦ (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add 1
        simpa using hlin.log (by linarith [ht.1])
      have h2 : HasDerivAt (fun u ↦ Real.log (1 - u)) ((-1) / (1 - t)) t := by
        have hlin : HasDerivAt (fun u ↦ (1 : ℝ) - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using hlin.log (by linarith [ht.2])
      have h3 : HasDerivAt (fun u ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hf : HasDerivAt f (1 / (1 + t) - (-1) / (1 - t) - 2) t := (h1.sub h2).sub h3
      rw [hf.deriv]
      have hp1 : 0 < 1 + t := by linarith [ht.1]
      have hp2 : 0 < 1 - t := by linarith [ht.2]
      have hval : 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp
        ring
      rw [hval]
      positivity
  have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, add_zero, sub_zero, Real.log_one, mul_zero] at hle
  linarith

/-- Step inequality `(m + 1/2) * log ((m + 1) / m) ≥ 1` for `m ≥ 1`. -/
private lemma one_le_half_add_mul_log {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let x : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hlog := two_mul_le_log_div hx0 hx1
  have h1p : 1 + x = (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) := by
    simp only [x]; field_simp; ring
  have h1m : 1 - x = (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) := by
    simp only [x]; field_simp; ring
  have hdiv : (1 + x) / (1 - x) = ((m : ℝ) + 1) / (m : ℝ) := by
    rw [h1p, h1m]
    field_simp
  have hlog_eq : Real.log (1 + x) - Real.log (1 - x) = Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
    rw [← Real.log_div (by linarith) (by linarith), hdiv]
  rw [hlog_eq] at hlog
  have hmul : ((m : ℝ) + 1 / 2) * (2 * x) = 1 := by
    simp only [x]; field_simp
  calc (1 : ℝ) = ((m : ℝ) + 1 / 2) * (2 * x) := hmul.symm
    _ ≤ ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hlog (by linarith)

/-- Elementary Stirling upper bound `m! ≤ e * √m * (m / e)^m` for all `m ≥ 1`. -/
theorem factorial_le_exp_mul_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  suffices h : (m.factorial : ℝ) * Real.exp m / ((m : ℝ) ^ m * Real.sqrt m) ≤ Real.exp 1 by
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < (m : ℝ) ^ m * Real.sqrt m := by positivity
    have h1 : (m.factorial : ℝ) * Real.exp m ≤ Real.exp 1 * ((m : ℝ) ^ m * Real.sqrt m) :=
      (div_le_iff₀ hden).mp h
    rw [div_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
    linarith
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hratio : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ k *
        Real.sqrt (((k : ℝ) + 1) / (k : ℝ)) := by
      have hlog := one_le_half_add_mul_log hk
      have hpos_q : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
      have hexp := Real.exp_le_exp.mpr hlog
      refine le_trans hexp ?_
      rw [add_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log hpos_q]
      have hhalf : Real.exp ((1 / 2 : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ))) =
          Real.sqrt (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos_q, mul_comm]
      rw [hhalf]
    have hstep : (((k + 1).factorial : ℝ) * Real.exp (k + 1 : ℕ)) /
          (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt (k + 1 : ℕ)) ≤
        ((k.factorial : ℝ) * Real.exp k) / ((k : ℝ) ^ k * Real.sqrt k) := by
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hexp_s : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp (k : ℝ) * Real.exp 1 := by
        push_cast; rw [Real.exp_add]
      have hsqrt_div : Real.sqrt (((k : ℝ) + 1) / (k : ℝ)) =
          Real.sqrt ((k : ℝ) + 1) / Real.sqrt (k : ℝ) := Real.sqrt_div (by linarith) _
      rw [hsqrt_div, div_pow] at hratio
      have hcross : Real.exp 1 * ((k : ℝ) ^ k * Real.sqrt (k : ℝ)) ≤
          ((k : ℝ) + 1) ^ k * Real.sqrt ((k : ℝ) + 1) := by
        have hden : (0 : ℝ) < (k : ℝ) ^ k * Real.sqrt (k : ℝ) := by positivity
        rw [div_mul_div_comm] at hratio
        exact (le_div_iff₀ hden).mp hratio
      rw [hfac, hexp_s]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [pow_succ]
      have hfac_nn : (0 : ℝ) ≤ (k.factorial : ℝ) * Real.exp (k : ℝ) * ((k : ℝ) + 1) := by
        positivity
      nlinarith
    exact hstep

/-! ### Balls-and-Bins and Lemma 1 (`thm:pois`: Poisson Approximation) -/

/-- Number of balls landing in bin `i` under ball-to-bin assignment `ω : Fin m → Fin n`. -/
def binCount {m n : ℕ} (ω : Fin m → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ ω j = i).card

theorem binCount_eq_card {m n : ℕ} (ω : Fin m → Fin n) (i : Fin n) :
    binCount ω i = (Finset.univ.filter fun j : Fin m ↦ ω j = i).card := by rfl

theorem binCount_pos_of_eq {m n : ℕ} {ω : Fin m → Fin n} {j : Fin m} {i : Fin n} (h : ω j = i) :
    0 < binCount ω i :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem sum_binCount {m n : ℕ} (ω : Fin m → Fin n) :
    ∑ i : Fin n, binCount ω i = m := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n)))
    (f := ω) (fun _ _ ↦ Finset.mem_univ _)
  simpa [binCount] using h.symm

/-- Multinomial fiber counting: the number of assignments `ω : Fin m → Fin n` with bin counts `y`
satisfies `#{ω | binCount ω = y} * ∏ i, (y i)! = m!` whenever `∑ i, y i = m`. -/
theorem card_binCount_eq_mul_prod_factorial {m n : ℕ} (y : Fin n → ℕ)
    (hsum : ∑ i : Fin n, y i = m) :
    (Finset.univ.filter fun ω : Fin m → Fin n ↦ binCount ω = y).card *
      ∏ i : Fin n, (y i).factorial = m.factorial := by
  induction m generalizing y with
  | zero =>
    have hy0 : y = 0 := by
      ext i
      have hle : y i ≤ ∑ j : Fin n, y j :=
        Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    subst hy0
    have hcard : (Finset.univ.filter fun ω : Fin 0 → Fin n ↦ binCount ω = 0).card = 1 := by
      have : (Finset.univ.filter fun ω : Fin 0 → Fin n ↦ binCount ω = 0) =
          {Fin.elim0} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext j; exact j.elim0
        · intro _; funext i; simp [binCount]
      rw [this, Finset.card_singleton]
    rw [hcard]
    simp
  | succ m ih =>
    have hpart : (Finset.univ.filter fun ω : Fin (m + 1) → Fin n ↦ binCount ω = y).card =
        ∑ i₀ : Fin n, (Finset.univ.filter fun ω : Fin (m + 1) → Fin n ↦
          binCount ω = y ∧ ω (Fin.last m) = i₀).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨ω (Fin.last m), h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ω h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ i₀ : Fin n,
        (Finset.univ.filter fun ω : Fin (m + 1) → Fin n ↦
          binCount ω = y ∧ ω (Fin.last m) = i₀).card *
          ∏ i : Fin n, (y i).factorial = y i₀ * m.factorial := by
      intro i₀
      by_cases hy : y i₀ = 0
      · have hempty : (Finset.univ.filter fun ω : Fin (m + 1) → Fin n ↦
            binCount ω = y ∧ ω (Fin.last m) = i₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ω hω
          rcases (Finset.mem_filter.mp hω).2 with ⟨hc, hlast⟩
          have hpos : 0 < binCount ω i₀ :=
            Finset.card_pos.mpr ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
          rw [hc] at hpos
          omega
        rw [hempty, Finset.card_empty, hy, zero_mul, zero_mul]
      · let y' : Fin n → ℕ := Function.update y i₀ (y i₀ - 1)
        have hsum' : ∑ i : Fin n, y' i = m := by
          have h1 := Finset.sum_update_of_mem (Finset.mem_univ i₀) y (y i₀ - 1)
          have h2 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀)
          rw [Finset.sdiff_singleton_eq_erase] at h1
          dsimp only [y']
          rw [h1]
          omega
        have hbij : (Finset.univ.filter fun ω : Fin (m + 1) → Fin n ↦
            binCount ω = y ∧ ω (Fin.last m) = i₀).card =
            (Finset.univ.filter fun ω' : Fin m → Fin n ↦ binCount ω' = y').card := by
          refine Finset.card_bij (fun ω _ ↦ Fin.init ω) ?_ ?_ ?_
          · intro ω hω
            rcases (Finset.mem_filter.mp hω).2 with ⟨hc, hlast⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            funext i
            have hcnt : binCount ω i = binCount (Fin.init ω) i + if i₀ = i then 1 else 0 := by
              unfold binCount
              have hunion : (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = i) =
                  ((Finset.univ.filter fun j : Fin m ↦ Fin.init ω j = i).map
                    ⟨Fin.castSucc, Fin.castSucc_injective m⟩) ∪
                  (if ω (Fin.last m) = i then {Fin.last m} else ∅) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_map, Function.Embedding.coeFn_mk]
                refine Fin.lastCases ?_ ?_ j
                · simp only [Fin.castSucc_ne_last, and_false, exists_false, false_or]
                  split_ifs with h <;> simp [h]
                · intro k
                  simp only [Fin.init_def, Fin.castSucc_inj, exists_eq_right]
                  have hne : Fin.castSucc k ≠ Fin.last m := Fin.castSucc_ne_last k
                  split_ifs <;> simp [hne]
              rw [hunion, Finset.card_union_of_disjoint]
              · rw [Finset.card_map, hlast]
                split_ifs <;> simp
              · rw [Finset.disjoint_left]
                intro j hj1 hj2
                rcases Finset.mem_map.mp hj1 with ⟨k, _, rfl⟩
                split_ifs at hj2
                · exact Fin.castSucc_ne_last k (Finset.mem_singleton.mp hj2)
                · exact Finset.notMem_empty _ hj2
            rw [hc] at hcnt
            by_cases hi : i = i₀
            · subst hi; simp [y'] at hcnt ⊢; omega
            · simp [y', hi, Ne.symm hi] at hcnt ⊢; omega
          · intro ω₁ hω₁ ω₂ hω₂ hinit
            have hl1 := (Finset.mem_filter.mp hω₁).2.2
            have hl2 := (Finset.mem_filter.mp hω₂).2.2
            funext j
            refine Fin.lastCases (hl1.trans hl2.symm) (fun k ↦ congrFun hinit k) j
          · intro ω' hω'
            have hc' : binCount ω' = y' := (Finset.mem_filter.mp hω').2
            let ω : Fin (m + 1) → Fin n := Fin.snoc ω' i₀
            refine ⟨ω, ?_, by simp [ω]⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, by simp [ω]⟩
            funext i
            have hcnt : binCount ω i = binCount ω' i + if i₀ = i then 1 else 0 := by
              unfold binCount
              have hunion : (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = i) =
                  ((Finset.univ.filter fun j : Fin m ↦ ω' j = i).map
                    ⟨Fin.castSucc, Fin.castSucc_injective m⟩) ∪
                  (if i₀ = i then {Fin.last m} else ∅) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_map, Function.Embedding.coeFn_mk]
                refine Fin.lastCases ?_ ?_ j
                · simp only [ω, Fin.snoc_last, Fin.castSucc_ne_last, and_false, exists_false,
                    false_or]
                  split_ifs with h <;> simp [h]
                · intro k
                  simp only [ω, Fin.snoc_castSucc, Fin.castSucc_inj, exists_eq_right]
                  have hne : Fin.castSucc k ≠ Fin.last m := Fin.castSucc_ne_last k
                  split_ifs <;> simp [hne]
              rw [hunion, Finset.card_union_of_disjoint]
              · rw [Finset.card_map]; split_ifs <;> simp
              · rw [Finset.disjoint_left]
                intro j hj1 hj2
                rcases Finset.mem_map.mp hj1 with ⟨k, _, rfl⟩
                split_ifs at hj2
                · exact Fin.castSucc_ne_last k (Finset.mem_singleton.mp hj2)
                · exact Finset.notMem_empty _ hj2
            rw [hcnt, hc']
            by_cases hi : i = i₀
            · subst hi; simp [y']; omega
            · simp [y', hi, Ne.symm hi]
        have hprod : ∏ i : Fin n, (y i).factorial =
            y i₀ * ∏ i : Fin n, (y' i).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (y i).factorial) (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ (y' i).factorial) (Finset.mem_univ i₀)]
          have herase : ∏ i ∈ Finset.univ.erase i₀, (y' i).factorial =
              ∏ i ∈ Finset.univ.erase i₀, (y i).factorial := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [y', hne]
          rw [herase]
          have hfac : (y i₀).factorial = y i₀ * (y i₀ - 1).factorial := by
            cases hval : y i₀ with
            | zero => exact absurd hval hy
            | succ k => simp [Nat.factorial_succ]
          have hy'i : y' i₀ = y i₀ - 1 := by simp [y']
          rw [hy'i, hfac, mul_assoc]
        rw [hbij, hprod, ← mul_assoc, mul_comm _ (y i₀), mul_assoc, ih y' hsum']
    simp_rw [hterm, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Uniform distribution over throwing `m` balls independently and uniformly into `n` bins. -/
noncomputable def ballsBinsPMF (m n : ℕ) (hn : 1 ≤ n) : PMF (Fin m → Fin n) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n)

/-- Real-valued probability of an event under `ballsBinsPMF m n hn`. -/
noncomputable def ballsBinsProb (m n : ℕ) (hn : 1 ≤ n) (P : (Fin m → Fin n) → Prop) : ℝ :=
  ((ballsBinsPMF m n hn).toOuterMeasure {ω | P ω}).toReal

theorem ballsBinsPMF_eq_uniformOfFintype (m n : ℕ) (hn : 1 ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ballsBinsPMF m n hn = Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n) := by rfl

theorem ballsBinsProb_eq (m n : ℕ) (hn : 1 ≤ n) (P : (Fin m → Fin n) → Prop) :
    ballsBinsProb m n hn P = ((ballsBinsPMF m n hn).toOuterMeasure {ω | P ω}).toReal := by rfl

/-- Product of `n` i.i.d. `Poisson(r)` measures on `Fin n → ℕ`. -/
noncomputable def poissonPiMeasure (n : ℕ) (r : ℝ≥0) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.poissonMeasure r

theorem poissonPiMeasure_pi (n : ℕ) (r : ℝ≥0) (s : Fin n → Set ℕ) :
    poissonPiMeasure n r (Set.univ.pi s) =
      ∏ i : Fin n, ProbabilityTheory.poissonMeasure r (s i) := by
  unfold poissonPiMeasure
  exact Measure.pi_pi _ _

instance isProbabilityMeasure_poissonPiMeasure (n : ℕ) (r : ℝ≥0) :
    IsProbabilityMeasure (poissonPiMeasure n r) := by
  unfold poissonPiMeasure
  infer_instance

theorem poissonPiMeasure_real_singleton (n : ℕ) (r : ℝ≥0) (y : Fin n → ℕ) :
    (poissonPiMeasure n r).real {y} =
      ∏ i : Fin n, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (y i) / ((y i).factorial : ℝ)) := by
  rw [measureReal_def, poissonPiMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

/-- **Lemma 1 (`thm:pois`, Poisson approximation)**:
For `m ≥ 1` balls thrown uniformly at random into `n ≥ 1` bins and independent `Poisson(m/n)`
random variables `Y_1, ..., Y_n`, any event `ε` on bin counts satisfies
`Pr[ε(X)] ≤ e * √m * Pr[ε(Y)]`. -/
theorem poisson_approximation {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ε : (Fin n → ℕ) → Prop) :
    ((ballsBinsPMF m n hn).toOuterMeasure {ω | ε (binCount ω)}).toReal ≤
      Real.exp 1 * Real.sqrt m *
        (poissonPiMeasure n ⟨(m : ℝ) / n, by positivity⟩).real {y | ε y} := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r : ℝ≥0 := ⟨(m : ℝ) / n, by positivity⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  -- Express LHS as a finite sum over `y ∈ S` where `∑ y i = m` and `ε y`.
  let S : Finset (Fin n → ℕ) :=
    (Finset.univ : Finset (Fin m → Fin n)).image binCount |>.filter ε
  have hlhs_card : (Finset.univ.filter fun ω : Fin m → Fin n ↦ ε (binCount ω)).card =
      ∑ y ∈ S, (Finset.univ.filter fun ω : Fin m → Fin n ↦ binCount ω = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
        Finset.mem_image]
      exact ⟨fun h ↦ ⟨binCount ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩, fun ⟨y, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy⟩
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ω h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hlhs : ((ballsBinsPMF m n hn).toOuterMeasure {ω | ε (binCount ω)}).toReal =
      ∑ y ∈ S, ((Finset.univ.filter fun ω : Fin m → Fin n ↦ binCount ω = y).card : ℝ) /
        (n : ℝ) ^ m := by
    unfold ballsBinsPMF
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast; rfl
    have hfil : (Finset.univ.filter fun x : Fin m → Fin n ↦ x ∈ {ω | ε (binCount ω)}).card =
        (Finset.univ.filter fun ω : Fin m → Fin n ↦ ε (binCount ω)).card := by
      congr 1
    rw [hcard, hfil, hlhs_card, Nat.cast_sum, Finset.sum_div]
  -- Pointwise comparison for each `y ∈ S`: `Pr[X = y] ≤ e * √m * Pr[Y = y]`.
  have hpoint : ∀ y ∈ S,
      ((Finset.univ.filter fun ω : Fin m → Fin n ↦ binCount ω = y).card : ℝ) / (n : ℝ) ^ m ≤
        Real.exp 1 * Real.sqrt m * (poissonPiMeasure n r).real {y} := by
    intro y hy
    have hmem_img : y ∈ (Finset.univ : Finset (Fin m → Fin n)).image binCount :=
      (Finset.mem_filter.mp hy).1
    rcases Finset.mem_image.mp hmem_img with ⟨ω₀, _, rfl⟩
    have hsum : ∑ i : Fin n, binCount ω₀ i = m := sum_binCount ω₀
    have hmult : ((Finset.univ.filter fun ω : Fin m → Fin n ↦
        binCount ω = binCount ω₀).card : ℝ) *
        ∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast card_binCount_eq_mul_prod_factorial (binCount ω₀) hsum
    have hprod_pos : (0 : ℝ) < ∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpois : (poissonPiMeasure n r).real {binCount ω₀} =
        Real.exp (-(m : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ m /
          (∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ)) := by
      rw [poissonPiMeasure_real_singleton]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum,
        hsum]
      have hnr : (n : ℝ) * (-(r : ℝ)) = -(m : ℝ) := by
        change (n : ℝ) * -((m : ℝ) / (n : ℝ)) = -(m : ℝ)
        field_simp
      rw [hnr]
      rfl
    rw [hpois]
    have hcard_eq : ((Finset.univ.filter fun ω : Fin m → Fin n ↦
        binCount ω = binCount ω₀).card : ℝ) =
        (m.factorial : ℝ) / (∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ)) :=
      eq_div_of_mul_eq (ne_of_gt hprod_pos) hmult
    rw [hcard_eq]
    have hstirl := factorial_le_exp_mul_sqrt hm
    have hrewrite : Real.exp 1 * Real.sqrt m *
        (Real.exp (-(m : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ m /
          (∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ))) =
        (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m /
          (∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ))) / (n : ℝ) ^ m := by
      rw [div_pow, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
      have hprod_ne : (∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ)) ≠ 0 := ne_of_gt hprod_pos
      have hpow_ne : (n : ℝ) ^ m ≠ 0 := by positivity
      have hexp_ne : Real.exp (m : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp
    rw [hrewrite]
    have hden1 : (0 : ℝ) ≤ (∏ i : Fin n, ((binCount ω₀ i).factorial : ℝ)) := le_of_lt hprod_pos
    have hden2 : (0 : ℝ) ≤ (n : ℝ) ^ m := by positivity
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hstirl hden1) hden2
  -- Sum over `y ∈ S` and bound `∑_{y ∈ S} μ({y}) = μ(S) ≤ μ({y | ε y})`.
  have hsum_le : ∑ y ∈ S, (poissonPiMeasure n r).real {y} ≤
      (poissonPiMeasure n r).real {y | ε y} := by
    have hsub : (S : Set (Fin n → ℕ)) ⊆ {y | ε y} := fun y hy ↦ (Finset.mem_filter.mp hy).2
    have heq : ∑ y ∈ S, (poissonPiMeasure n r).real {y} =
        (poissonPiMeasure n r).real (S : Set (Fin n → ℕ)) := by
      rw [← measureReal_biUnion_finset]
      · congr 1
        ext y
        simp
      · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
      · intro _ _; exact .of_discrete
    rw [heq]
    exact measureReal_mono hsub (measure_ne_top _ _)
  rw [hlhs]
  calc ∑ y ∈ S, ((Finset.univ.filter fun ω : Fin m → Fin n ↦ binCount ω = y).card : ℝ) /
        (n : ℝ) ^ m
    _ ≤ ∑ y ∈ S, Real.exp 1 * Real.sqrt m * (poissonPiMeasure n r).real {y} :=
        Finset.sum_le_sum hpoint
    _ = Real.exp 1 * Real.sqrt m * ∑ y ∈ S, (poissonPiMeasure n r).real {y} := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * Real.sqrt m * (poissonPiMeasure n r).real {y | ε y} := by
        gcongr

/-! ### Lemma 2 (`thm:hoeffding`: Hoeffding's Inequality) -/

/-- **Lemma 2 (`thm:hoeffding`, Hoeffding's inequality)**:
If `X_1, ..., X_n` are independent random variables with `a_k ≤ X_k ≤ b_k` a.e., then for any
`t ≥ 0`, `Pr[∑ X_k - E[∑ X_k] ≥ t * n] ≤ exp(-2 * n^2 * t^2 / ∑ (b_k - a_k)^2)`. -/
theorem hoeffding_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ k, AEMeasurable (X k) μ)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (a k) (b k))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t * (n : ℝ) ≤ (∑ k, X k ω) - ∫ ω', (∑ k, X k ω') ∂μ} ≤
      Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 / ∑ k, (b k - a k) ^ 2) := by
  let Y : Fin n → Ω → ℝ := fun k ω ↦ X k ω - μ[X k]
  let c : Fin n → ℝ≥0 := fun k ↦ (‖b k - a k‖₊ / 2) ^ 2
  have hindepY : ProbabilityTheory.iIndepFun Y μ := by
    have h := hindep.comp (fun k (x : ℝ) ↦ x - μ[X k]) (fun _ ↦ by fun_prop)
    exact h
  have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y k) (c k) μ :=
    fun k _ ↦ hasSubgaussianMGF_of_mem_Icc (hmeas k) (hbdd k)
  have hint : ∀ k : Fin n, Integrable (X k) μ :=
    fun k ↦ Integrable.of_mem_Icc (a k) (b k) (hmeas k) (hbdd k)
  have hsum_int : ∫ ω', (∑ k, X k ω') ∂μ = ∑ k, ∫ ω', X k ω' ∂μ := by
    have hgen : ∀ s : Finset (Fin n),
        Integrable (fun ω' ↦ ∑ k ∈ s, X k ω') μ ∧
        ∫ ω', (∑ k ∈ s, X k ω') ∂μ = ∑ k ∈ s, ∫ ω', X k ω' ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hfun : (fun ω' ↦ ∑ k ∈ insert a s, X k ω') =
            fun ω' ↦ X a ω' + ∑ k ∈ s, X k ω' := by
          funext ω'; exact Finset.sum_insert ha
        rw [hfun]
        exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, Finset.sum_insert ha, ih.2]⟩
    exact (hgen Finset.univ).2
  have hset : {ω | t * (n : ℝ) ≤ (∑ k, X k ω) - ∫ ω', (∑ k, X k ω') ∂μ} =
      {ω | t * (n : ℝ) ≤ ∑ k ∈ Finset.univ, Y k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum_int, Y, Finset.sum_sub_distrib]
  rw [hset]
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG
    (ε := t * (n : ℝ)) (by positivity)
  have hsum_c : (2 : ℝ) * ((∑ k : Fin n, c k : ℝ≥0) : ℝ) = (∑ k : Fin n, (b k - a k) ^ 2) / 2 := by
    push_cast [c]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hsum_c] at hbound
  refine hbound.trans_eq ?_
  congr 1
  by_cases hden : ∑ k : Fin n, (b k - a k) ^ 2 = 0
  · simp [hden]
  · field_simp

/-- Lower-tail Hoeffding inequality (obtained by applying Lemma 2 to `-X`). -/
theorem hoeffding_inequality_lower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ k, AEMeasurable (X k) μ)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (a k) (b k))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ k, X k ω) ≤ (∫ ω', (∑ k, X k ω') ∂μ) - t * (n : ℝ)} ≤
      Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 / ∑ k, (b k - a k) ^ 2) := by
  let Z : Fin n → Ω → ℝ := fun k ω ↦ -X k ω
  have hindepZ : ProbabilityTheory.iIndepFun Z μ :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ by fun_prop)
  have hmeasZ : ∀ k, AEMeasurable (Z k) μ := fun k ↦ (hmeas k).neg
  have hbddZ : ∀ k, ∀ᵐ ω ∂μ, Z k ω ∈ Set.Icc (-b k) (-a k) := by
    intro k
    filter_upwards [hbdd k] with ω ⟨h1, h2⟩
    exact ⟨neg_le_neg h2, neg_le_neg h1⟩
  have h := hoeffding_inequality hindepZ hmeasZ hbddZ ht
  have hset : {ω | (∑ k, X k ω) ≤ (∫ ω', (∑ k, X k ω') ∂μ) - t * (n : ℝ)} =
      {ω | t * (n : ℝ) ≤ (∑ k, Z k ω) - ∫ ω', (∑ k, Z k ω') ∂μ} := by
    ext ω
    have hneg : ∫ ω', (∑ k, Z k ω') ∂μ = -∫ ω', (∑ k, X k ω') ∂μ := by
      have hfun : (fun ω' ↦ ∑ k, Z k ω') = fun ω' ↦ -(∑ k, X k ω') := by
        funext ω'; simp [Z, Finset.sum_neg_distrib]
      rw [hfun, integral_neg]
    simp only [Set.mem_ofPred_eq]
    rw [hneg]
    have hsumZ : ∑ k, Z k ω = -∑ k, X k ω := by simp [Z, Finset.sum_neg_distrib]
    rw [hsumZ]
    constructor <;> intro hle <;> linarith
  have hden : ∑ k : Fin n, (-a k - -b k) ^ 2 = ∑ k : Fin n, (b k - a k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hset, ← hden]
  exact h

/-! ### Poisson Moment, Tail, and Coordinate-Independence Lemmas -/

theorem iIndepFun_eval_poissonPiMeasure (n : ℕ) (r : ℝ≥0) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (y : Fin n → ℕ) ↦ y i) (poissonPiMeasure n r) := by
  simpa [poissonPiMeasure] using
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ProbabilityTheory.poissonMeasure r)
      (X := fun (_ : Fin n) (k : ℕ) ↦ k) (fun _ ↦ measurable_id.aemeasurable)

/-- Second moment of a `Poisson(r)` random variable: `E[Y^2] = r + r^2`. -/
theorem poissonMeasure_integral_sq (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) ^ 2) ∂(ProbabilityTheory.poissonMeasure r) = (r : ℝ) + (r : ℝ) ^ 2 := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hsum_exp : HasSum (fun j : ℕ ↦ (r : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (r : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  have h1 : HasSum (fun k : ℕ ↦ (r : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ))
      ((r : ℝ) * Real.exp (r : ℝ)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.cast_zero, mul_zero, sub_zero]
    have hrew : (fun n : ℕ ↦ (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ (r : ℝ) * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
      funext n
      rw [pow_succ', Nat.factorial_succ]
      push_cast
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hrew]
    exact hsum_exp.mul_left (r : ℝ)
  have h2 : HasSum (fun k : ℕ ↦ (r : ℝ) ^ k / (k.factorial : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)))
      ((r : ℝ) ^ 2 * Real.exp (r : ℝ)) := by
    rw [← hasSum_nat_add_iff' 2]
    have hinit : ∑ i ∈ Finset.range 2,
        (r : ℝ) ^ i / (i.factorial : ℝ) * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hinit, sub_zero]
    have hrew : (fun n : ℕ ↦ (r : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) *
        (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) =
        fun n : ℕ ↦ (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
      funext n
      have hpow : (r : ℝ) ^ (n + 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ n := by ring
      have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hpow, hfac]
      push_cast
      have h1ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hrew]
    exact hsum_exp.mul_left ((r : ℝ) ^ 2)
  have htot : HasSum (fun k : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * ((k : ℝ) ^ 2))
      ((r : ℝ) + (r : ℝ) ^ 2) := by
    have hadd := (h1.add h2).mul_left (Real.exp (-(r : ℝ)))
    convert hadd using 1
    · funext k; ring
    · have hexp_mul : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (r : ℝ) + (r : ℝ) ^ 2
        _ = ((r : ℝ) + (r : ℝ) ^ 2) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) := by
            rw [hexp_mul, mul_one]
        _ = Real.exp (-(r : ℝ)) *
            ((r : ℝ) * Real.exp (r : ℝ) + (r : ℝ) ^ 2 * Real.exp (r : ℝ)) := by
            ring
  exact htot.tsum_eq

/-- Exponential upper tail bound for a `Poisson(r)` random variable:
whenever `2 * e * r ≤ M` (`M ≥ 1`), `Pr[Y ≥ M] ≤ 2 * e^{-r} * (e * r / M)^M`. -/
theorem poissonMeasure_tail_le (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (hrM : 2 * Real.exp 1 * (r : ℝ) ≤ M) :
    (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} ≤
      2 * Real.exp (-(r : ℝ)) * (Real.exp 1 * (r : ℝ) / M) ^ M := by
  let q : ℝ := Real.exp 1 * (r : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 2 := by
    rw [div_le_iff₀ hMpos]
    linarith
  have hq_lt : q < 1 := by linarith
  have hterm : ∀ k : ℕ, M ≤ k →
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) ≤
        Real.exp (-(r : ℝ)) * q ^ k := by
    intro k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hfac := pow_div_exp_le_factorial k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : (r : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := by
      have hdiv_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
      calc (r : ℝ) ^ k / (k.factorial : ℝ)
        _ ≤ (r : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
            gcongr
        _ = (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := by
            rw [div_pow, div_pow, div_div_eq_mul_div, mul_comm ((r : ℝ) ^ k), ← mul_pow]
    have h2 : (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k ≤ q ^ k := by
      have hbase : Real.exp 1 * (r : ℝ) / (k : ℝ) ≤ q := by
        dsimp only [q]
        gcongr
      exact pow_le_pow_left₀ (by positivity) hbase k
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (le_of_lt (Real.exp_pos _))
  -- Compute the measure of `{k | M ≤ k}` as a `tsum`.
  have hmeas_eq : (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} =
      ∑' j : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ (M + j) / ((M + j).factorial : ℝ) := by
    have h_int : ∫ k : ℕ, ({k : ℕ | M ≤ k}.indicator (fun _ ↦ (1 : ℝ)) k)
        ∂(ProbabilityTheory.poissonMeasure r) =
        (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} := by
      rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
    rw [← h_int, ProbabilityTheory.integral_poissonMeasure]
    simp only [smul_eq_mul]
    have h_ind : (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
        ({k : ℕ | M ≤ k}.indicator (fun _ ↦ (1 : ℝ)) k)) =
        fun k : ℕ ↦ if M ≤ k then Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) else 0 := by
      funext k
      by_cases hk : M ≤ k
      · simp [Set.indicator_of_mem, hk]
      · simp [Set.indicator_of_notMem, hk]
    rw [h_ind]
    have hsum_all : Summable (fun k : ℕ ↦
        if M ≤ k then Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) else 0) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
        (ProbabilityTheory.hasSum_one_poissonMeasure r).summable
      split_ifs
      · exact le_rfl
      · positivity
    rw [← Summable.sum_add_tsum_nat_add M hsum_all]
    have hzero : ∑ i ∈ Finset.range M,
        (if M ≤ i then Real.exp (-(r : ℝ)) * (r : ℝ) ^ i / (i.factorial : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt : i < M := Finset.mem_range.mp hi
      simp [Nat.not_le.mpr hlt]
    rw [hzero, zero_add]
    congr 1
    funext j
    simp [Nat.add_comm]
  rw [hmeas_eq]
  have hsum_geom : HasSum (fun j : ℕ ↦ Real.exp (-(r : ℝ)) * q ^ (M + j))
      (Real.exp (-(r : ℝ)) * q ^ M * (1 - q)⁻¹) := by
    have hg := (hasSum_geometric_of_lt_one hq0 hq_lt).mul_left (Real.exp (-(r : ℝ)) * q ^ M)
    convert hg using 1
    funext j
    rw [pow_add, mul_assoc]
  have hsum_lhs : Summable (fun j : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (M + j) / ((M + j).factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ hterm (M + j) (Nat.le_add_right M j)) hsum_geom.summable
  have htsum_le := Summable.tsum_le_tsum (fun j ↦ hterm (M + j) (Nat.le_add_right M j))
    hsum_lhs hsum_geom.summable
  rw [hsum_geom.tsum_eq] at htsum_le
  have hinv_le : (1 - q)⁻¹ ≤ 2 := by
    have hpos : (0 : ℝ) < 1 - q := by linarith
    rw [inv_le_comm₀ hpos (by positivity)]
    linarith
  calc ∑' j : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ (M + j) / ((M + j).factorial : ℝ)
    _ ≤ Real.exp (-(r : ℝ)) * q ^ M * (1 - q)⁻¹ := htsum_le
    _ ≤ Real.exp (-(r : ℝ)) * q ^ M * 2 := by
        gcongr
    _ = 2 * Real.exp (-(r : ℝ)) * q ^ M := by ring

end Papers.arxiv_1805_03350

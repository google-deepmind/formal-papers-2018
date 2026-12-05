module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Gorodetsky, "Mean values of arithmetic
   functions in short intervals and in arithmetic progressions in the large-degree limit",
   arXiv:1810.00483 (v2), https://arxiv.org/abs/1810.00483, DOI: https://doi.org/10.1112/mtk.12032.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_1810_00483.Defs

import PaperLib.FieldTheory.Finite.IrreducibleCount
import PaperLib.NumberTheory.FunctionField.PolyArith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Real.Basic

/-!
# Arithmetic Bounds for Polynomial Divisors, Hooley's $\Delta_q$, and Counterexamples

Unconditional arithmetic estimates for `countWithDivisorOfDeg` ($H_q(n, d)$), sub-power upper
bounds on `Polynomial.polyDivisorCount` and Hooley's function `polyHooleyDelta` ($\Delta_q$),
mean-value bounds on `polyHooleyDelta`, and explicit counterexamples refuting the
$\limsup_{n \to \infty} h / n > 1 / 2$ formulation of the short-interval corollaries, formalized
under standard Lean axioms.

## Main declarations

* `countWithDivisorOfDeg_zero`, `countWithDivisorOfDeg_self`,
  `countWithDivisorOfDeg_eq_zero_of_lt`, `countWithDivisorOfDeg_sub`: boundary evaluations and
  complementary-degree symmetry $H_q(n, n - d) = H_q(n, d)$.
* `natCard_pow_le_eight_mul_countWithDivisorOfDeg`,
  `natCard_pow_div_eight_mul_le_countWithDivisorOfDeg`: unconditional Cauchy–Schwarz lower bound
  $q^n / (8 n) \le H_q(n, d)$ for $1 \le n$ and $0 \le d \le n$.
* `exists_polyDivisorCount_le_rpow`, `maxNormOn_polyHooleyDelta_le_rpow`: sub-power growth
  $\tau(f) \le C_\varepsilon q^{\varepsilon \deg f}$ and
  $\max_{f \in S} \|\Delta_q(f)\| \le C_\varepsilon q^{\varepsilon n}$.
* `im_polyHooleyDelta`, `im_meanValue_polyHooleyDelta`, `one_le_re_meanValue_polyHooleyDelta`,
  `one_le_norm_meanValue_polyHooleyDelta`, `meanValue_monicOfDeg_polyDivisorCountFunc`:
  real-valuedness, lower bounds $\langle \Delta_q \rangle_S \ge 1$, and exact divisor mean
  $\langle d_2 \rangle_{\mathcal{M}_n} = n + 1$.
* `not_hasDivisorOfDeg_asymptotic_of_limsup`,
  `not_hooleyDelta_shortInterval_asymptotic_of_limsup`: explicit short-interval counterexamples
  over $\mathbb{F}_2$ and $\mathbb{F}_3$ with $\limsup_{n \to \infty} h(n) / n = 1 > 1 / 2$.

## Source correspondence

* `MeanValue.tex` (`arXiv:1810.00483v2`), Section 1.3 (Applications, Corollaries 1.4 and 1.5,
  lines 167–227): `countWithDivisorOfDeg_sub`, `natCard_pow_le_eight_mul_countWithDivisorOfDeg`,
  `exists_polyDivisorCount_le_rpow`, `maxNormOn_polyHooleyDelta_le_rpow`,
  `one_le_re_meanValue_polyHooleyDelta`, `meanValue_monicOfDeg_polyDivisorCountFunc`, and
  counterexamples `not_hasDivisorOfDeg_asymptotic_of_limsup` and
  `not_hooleyDelta_shortInterval_asymptotic_of_limsup` (see `README.md`, `Formalization Notes`).
-/

public section

namespace Papers.arxiv_1810_00483

open Polynomial

/-! ### 1. Symmetry and Cauchy–Schwarz Lower Bound for `countWithDivisorOfDeg` -/

section CountWithDivisorBounds

/-- Every monic polynomial of degree `n` has `1` as a monic divisor of degree `0`. -/
@[simp, grind =] theorem countWithDivisorOfDeg_zero (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) : countWithDivisorOfDeg Fq n 0 = Nat.card Fq ^ n := by
  classical
  rw [countWithDivisorOfDeg_def, Finset.filter_eq_self.mpr, card_monicOfDeg]
  exact fun f _ ↦ ⟨1, one_dvd f, Polynomial.natDegree_one⟩

/-- Every monic polynomial of degree `n` divides itself. -/
@[simp, grind =] theorem countWithDivisorOfDeg_self (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) : countWithDivisorOfDeg Fq n n = Nat.card Fq ^ n := by
  classical
  rw [countWithDivisorOfDeg_def, Finset.filter_eq_self.mpr, card_monicOfDeg]
  exact fun f hf ↦ ⟨f, dvd_rfl, mem_monicOfDeg.mp hf⟩

/-- No monic polynomial of degree `n` has a monic divisor of degree `d > n`. -/
theorem countWithDivisorOfDeg_eq_zero_of_lt (Fq : Type*) [Field Fq] [Finite Fq] {n d : ℕ}
    (h : n < d) : countWithDivisorOfDeg Fq n d = 0 := by
  classical
  rw [countWithDivisorOfDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro f hf ⟨g, hdvd, hdeg⟩
  have hle := Polynomial.natDegree_le_of_dvd (MonicPoly.dvd_iff.mp hdvd) f.ne_zero
  rw [hdeg, mem_monicOfDeg.mp hf] at hle; omega

/-- Complementary-degree symmetry `H_q(n, n - d) = H_q(n, d)` for `d ≤ n`. -/
theorem countWithDivisorOfDeg_sub (Fq : Type*) [Field Fq] [Finite Fq] {n d : ℕ} (hd : d ≤ n) :
    countWithDivisorOfDeg Fq n (n - d) = countWithDivisorOfDeg Fq n d := by
  classical
  rw [countWithDivisorOfDeg_def, countWithDivisorOfDeg_def]
  refine congrArg Finset.card (Finset.filter_congr fun f hf ↦ ?_)
  have hfn : f.1.natDegree = n := mem_monicOfDeg.mp hf
  exact ⟨fun ⟨q, ⟨g, hfg⟩, hqd⟩ ↦ ⟨g, ⟨q, hfg.trans (mul_comm q g)⟩, by
      rw [hfg, MonicPoly.natDegree_mul] at hfn; omega⟩,
    fun ⟨g, ⟨q, hfg⟩, hgd⟩ ↦ ⟨q, ⟨g, hfg.trans (mul_comm g q)⟩, by
      rw [hfg, MonicPoly.natDegree_mul] at hfn; omega⟩⟩

private theorem card_monicOfDeg_filter_dvd {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ} {g : Fq[X]}
    (hgm : g.Monic) (hgn : g.natDegree ≤ n) [DecidablePred fun f : MonicPoly Fq ↦ g ∣ f.1] :
    ((monicOfDeg Fq n).filter fun f ↦ g ∣ f.1).card = Nat.card Fq ^ (n - g.natDegree) := by
  rw [← card_monicOfDeg Fq (n - g.natDegree)]; symm
  refine Finset.card_bij (fun Q _ ↦ ⟨g * Q.1, hgm.mul Q.2⟩) (fun Q hQ ↦ ?_)
    (fun _ _ _ _ heq ↦ MonicPoly.ext (mul_left_cancel₀ hgm.ne_zero (congrArg Subtype.val heq))) ?_
  · rw [Finset.mem_filter, mem_monicOfDeg, hgm.natDegree_mul Q.2, mem_monicOfDeg.mp hQ]
    exact ⟨by omega, dvd_mul_right g Q.1⟩
  · intro f hf
    obtain ⟨hfn, r, hr⟩ := (Finset.mem_filter.mp hf).imp_left mem_monicOfDeg.mp
    have hrm : r.Monic := hgm.of_mul_monic_left (hr ▸ f.2)
    exact ⟨⟨r, hrm⟩, mem_monicOfDeg.mpr
      (by change r.natDegree = n - g.natDegree; rw [hr, hgm.natDegree_mul hrm] at hfn; omega),
      MonicPoly.ext hr.symm⟩

private theorem isCoprime_of_monic_irreducible_ne {Fq : Type*} [Field Fq] {P₁ P₂ : Fq[X]}
    (h1m : P₁.Monic) (h1i : Irreducible P₁) (h2m : P₂.Monic) (h2i : Irreducible P₂)
    (hne : P₁ ≠ P₂) : IsCoprime P₁ P₂ := by
  rw [← isRelPrime_iff_isCoprime]
  intro r ⟨c, hc⟩ hr2; by_contra hnu
  have hcu : IsUnit c := (h1i.isUnit_or_isUnit hc).resolve_left hnu
  have hdvd : P₁ ∣ P₂ :=
    dvd_trans ⟨↑hcu.unit⁻¹, by rw [hc, mul_assoc, hcu.mul_val_inv, mul_one]⟩ hr2
  exact hne (Polynomial.eq_of_monic_of_associated h1m h2m (h1i.associated_of_dvd h2i hdvd))

private theorem natCard_pow_le_eight_mul_of_two_mul_le (Fq : Type*) [Field Fq] [Finite Fq]
    {n d : ℕ} (hd1 : 1 ≤ d) (h2d : 2 * d ≤ n) :
    Nat.card Fq ^ n ≤ 8 * d * countWithDivisorOfDeg Fq n d := by
  classical
  set q := Nat.card Fq
  set Pd := Polynomial.monicIrreduciblesFinset Fq d
  let N : MonicPoly Fq → ℕ := fun f ↦ (Pd.filter fun P ↦ P ∣ f.1).card
  let Hset := (monicOfDeg Fq n).filter fun f ↦ ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d
  have hHcard : Hset.card = countWithDivisorOfDeg Fq n d :=
    (countWithDivisorOfDeg_def Fq n d).symm
  have hPd_card : Pd.card = Polynomial.monicIrreducibleCount Fq d :=
    Polynomial.card_monicIrreduciblesFinset Fq d
  have hsupp : ∑ f ∈ monicOfDeg Fq n, N f = ∑ f ∈ Hset, N f := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun f hf hnot ↦ ?_).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP hdvd; obtain ⟨hPm, _, hPdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
    exact hnot (Finset.mem_filter.mpr ⟨hf, ⟨⟨P, hPm⟩, MonicPoly.dvd_iff.mpr hdvd, hPdeg⟩⟩)
  have hm1_low : q ^ n ≤ 2 * d * ∑ f ∈ monicOfDeg Fq n, N f := by
    have hm1_eq : ∑ f ∈ monicOfDeg Fq n, N f = Pd.card * q ^ (n - d) := by
      simp only [N, Finset.card_filter]; rw [Finset.sum_comm]
      have h1 : ∀ P ∈ Pd, (∑ f ∈ monicOfDeg Fq n, if P ∣ f.1 then 1 else 0) = q ^ (n - d) := by
        intro P hP; obtain ⟨hPm, _, hPdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
        rw [← Finset.card_filter, card_monicOfDeg_filter_dvd hPm (by omega), hPdeg]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    rw [hm1_eq, ← mul_assoc, hPd_card, show q ^ n = q ^ d * q ^ (n - d) by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    exact Nat.mul_le_mul_right _ (Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount Fq hd1)
  have hm2_le : ∑ f ∈ monicOfDeg Fq n, N f ^ 2 ≤
      Pd.card * q ^ (n - d) + Pd.card ^ 2 * q ^ (n - 2 * d) := by
    have hsq : ∀ f : MonicPoly Fq, N f ^ 2 =
        ∑ P₁ ∈ Pd, ∑ P₂ ∈ Pd, if P₁ ∣ f.1 ∧ P₂ ∣ f.1 then 1 else 0 := fun f ↦ by
      simp only [sq, N, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun P₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P₂ _ ↦ ?_
      by_cases h1 : P₁ ∣ f.1 <;> by_cases h2 : P₂ ∣ f.1 <;> simp [h1, h2]
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hP1 : ∀ P₁ ∈ Pd, (∑ f ∈ monicOfDeg Fq n, ∑ P₂ ∈ Pd,
        if P₁ ∣ f.1 ∧ P₂ ∣ f.1 then 1 else 0) ≤ q ^ (n - d) + Pd.card * q ^ (n - 2 * d) := by
      intro P₁ hP₁; rw [Finset.sum_comm]
      obtain ⟨h1m, h1i, h1deg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP₁
      have hP2 : ∀ P₂ ∈ Pd, (∑ f ∈ monicOfDeg Fq n, if P₁ ∣ f.1 ∧ P₂ ∣ f.1 then 1 else 0) ≤
          (if P₂ = P₁ then q ^ (n - d) else 0) + q ^ (n - 2 * d) := by
        intro P₂ hP₂; rw [← Finset.card_filter]
        by_cases heq : P₂ = P₁
        · subst heq
          rw [show ((monicOfDeg Fq n).filter fun f ↦ P₂ ∣ f.1 ∧ P₂ ∣ f.1) =
              (monicOfDeg Fq n).filter fun f ↦ P₂ ∣ f.1 from Finset.filter_congr fun _ _ ↦
                and_self_iff, card_monicOfDeg_filter_dvd h1m (by omega), h1deg]; simp [q]
        · obtain ⟨h2m, h2i, h2deg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP₂
          have hcop := isCoprime_of_monic_irreducible_ne h1m h1i h2m h2i (Ne.symm heq)
          rw [show ((monicOfDeg Fq n).filter fun f ↦ P₁ ∣ f.1 ∧ P₂ ∣ f.1) =
              (monicOfDeg Fq n).filter fun f ↦ P₁ * P₂ ∣ f.1 from Finset.filter_congr fun _ _ ↦
                ⟨fun ⟨ha, hb⟩ ↦ hcop.mul_dvd ha hb,
                 fun hab ↦ ⟨dvd_of_mul_right_dvd hab, dvd_of_mul_left_dvd hab⟩⟩,
            card_monicOfDeg_filter_dvd (h1m.mul h2m) (by rw [h1m.natDegree_mul h2m]; omega),
            h1m.natDegree_mul h2m, h1deg, h2deg, ← two_mul]; simp [q, heq]
      refine (Finset.sum_le_sum hP2).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Pd P₁, Finset.sum_const, smul_eq_mul]
      simp [hP₁]
    refine (Finset.sum_le_sum hP1).trans_eq ?_
    rw [Finset.sum_const, smul_eq_mul]; ring
  have hdm2 : d * ∑ f ∈ monicOfDeg Fq n, N f ^ 2 ≤ 2 * q ^ n := by
    have hub : d * Pd.card ≤ q ^ d :=
      hPd_card ▸ Polynomial.mul_monicIrreducibleCount_le_natCard_pow Fq hd1
    have ht1 : d * Pd.card * q ^ (n - d) ≤ q ^ n :=
      (Nat.mul_le_mul_right _ hub).trans_eq (by rw [← pow_add, Nat.add_sub_of_le (by omega)])
    have ht2 : d * Pd.card ^ 2 * q ^ (n - 2 * d) ≤ q ^ n := by
      calc d * Pd.card ^ 2 * q ^ (n - 2 * d)
        _ ≤ (d * Pd.card) ^ 2 * q ^ (n - 2 * d) := Nat.mul_le_mul_right _
            (by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) d))
        _ ≤ (q ^ d) ^ 2 * q ^ (n - 2 * d) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hub 2)
        _ = q ^ n := by rw [← pow_mul, mul_comm d 2, ← pow_add, Nat.add_sub_of_le h2d]
    calc d * ∑ f ∈ monicOfDeg Fq n, N f ^ 2
      _ ≤ d * Pd.card * q ^ (n - d) + d * Pd.card ^ 2 * q ^ (n - 2 * d) := by
          simpa [mul_add, mul_assoc] using Nat.mul_le_mul_left d hm2_le
      _ ≤ q ^ n + q ^ n := Nat.add_le_add ht1 ht2
      _ = 2 * q ^ n := (two_mul _).symm
  have hcs : (∑ f ∈ monicOfDeg Fq n, N f) ^ 2 ≤
      countWithDivisorOfDeg Fq n d * ∑ f ∈ monicOfDeg Fq n, N f ^ 2 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq Hset (fun _ ↦ (1 : ℕ)) N
    simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, hHcard] at hcs0
    exact (hsupp ▸ hcs0).trans (Nat.mul_le_mul_left _
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.card_pos (α := Fq)) n)
  calc q ^ n * q ^ n = (q ^ n) ^ 2 := (sq _).symm
    _ ≤ (2 * d * ∑ f ∈ monicOfDeg Fq n, N f) ^ 2 := Nat.pow_le_pow_left hm1_low 2
    _ = 4 * d ^ 2 * (∑ f ∈ monicOfDeg Fq n, N f) ^ 2 := by ring
    _ ≤ 4 * d ^ 2 * (countWithDivisorOfDeg Fq n d * ∑ f ∈ monicOfDeg Fq n, N f ^ 2) :=
        Nat.mul_le_mul_left _ hcs
    _ = 4 * d * countWithDivisorOfDeg Fq n d * (d * ∑ f ∈ monicOfDeg Fq n, N f ^ 2) := by ring
    _ ≤ 4 * d * countWithDivisorOfDeg Fq n d * (2 * q ^ n) := Nat.mul_le_mul_left _ hdm2
    _ = 8 * d * countWithDivisorOfDeg Fq n d * q ^ n := by ring

/-- **Cauchy–Schwarz lower bound on `countWithDivisorOfDeg`**: for every finite field `Fq`,
`1 ≤ n`, and `d ≤ n`, `Nat.card Fq ^ n ≤ 8 * n * countWithDivisorOfDeg Fq n d`. -/
theorem natCard_pow_le_eight_mul_countWithDivisorOfDeg (Fq : Type*) [Field Fq] [Finite Fq]
    {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    Nat.card Fq ^ n ≤ 8 * n * countWithDivisorOfDeg Fq n d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [countWithDivisorOfDeg_zero]; exact Nat.le_mul_of_pos_left _ (by omega)
  · rcases eq_or_ne d n with rfl | hdn
    · rw [countWithDivisorOfDeg_self]; exact Nat.le_mul_of_pos_left _ (by omega)
    · by_cases h2d : 2 * d ≤ n
      · exact (natCard_pow_le_eight_mul_of_two_mul_le Fq (by omega) h2d).trans
          (Nat.mul_le_mul_right _ (by omega))
      · rw [← countWithDivisorOfDeg_sub Fq hd]
        exact (natCard_pow_le_eight_mul_of_two_mul_le Fq (by omega) (by omega)).trans
          (Nat.mul_le_mul_right _ (by omega))

/-- Real-valued Cauchy–Schwarz lower bound `(Nat.card Fq : ℝ) ^ n / (8 * n) ≤ H_q(n, d)`. -/
theorem natCard_pow_div_eight_mul_le_countWithDivisorOfDeg (Fq : Type*) [Field Fq] [Finite Fq]
    {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    ((Nat.card Fq : ℝ) ^ n) / (8 * (n : ℝ)) ≤ (countWithDivisorOfDeg Fq n d : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have hcast : ((Nat.card Fq ^ n : ℕ) : ℝ) ≤ ((8 * n * countWithDivisorOfDeg Fq n d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (natCard_pow_le_eight_mul_countWithDivisorOfDeg Fq hn hd)
  push_cast at hcast; linarith

end CountWithDivisorBounds

/-! ### 2. Sub-Power Divisor Bound and Hooley $\Delta_q$ Mean Bounds -/

section HooleyDeltaBounds

private theorem multiset_prod_le_prod_mul_rpow {q ε B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (D : ℕ) (s : Multiset (ℕ × ℕ))
    (hs : ∀ p ∈ s, ((p.2 + 1 : ℕ) : ℝ) ≤
      (if p.1 < D then B else 1) * q ^ (ε * ((p.1 * p.2 : ℕ) : ℝ))) :
    (((s.map fun p ↦ p.2 + 1).prod : ℕ) : ℝ) ≤
      B ^ (s.filter fun p ↦ p.1 < D).card *
        q ^ (ε * (((s.map fun p ↦ p.1 * p.2).sum : ℕ) : ℝ)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    have hw0 : (0 : ℝ) ≤ if a.1 < D then B else 1 := by split_ifs <;> linarith
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_mul]
    calc ((a.2 + 1 : ℕ) : ℝ) * (((s.map fun p ↦ p.2 + 1).prod : ℕ) : ℝ)
      _ ≤ ((if a.1 < D then B else 1) * q ^ (ε * ((a.1 * a.2 : ℕ) : ℝ))) *
          (B ^ (s.filter fun p ↦ p.1 < D).card *
            q ^ (ε * (((s.map fun p ↦ p.1 * p.2).sum : ℕ) : ℝ))) :=
          mul_le_mul ha ih' (Nat.cast_nonneg _) (mul_nonneg hw0 (Real.rpow_pos_of_pos hq _).le)
      _ = ((if a.1 < D then B else 1) * B ^ (s.filter fun p ↦ p.1 < D).card) *
          (q ^ (ε * ((a.1 * a.2 : ℕ) : ℝ)) *
            q ^ (ε * (((s.map fun p ↦ p.1 * p.2).sum : ℕ) : ℝ))) := by ring
      _ = B ^ ((a ::ₘ s).filter fun p ↦ p.1 < D).card *
          q ^ (ε * (((a.1 * a.2 + (s.map fun p ↦ p.1 * p.2).sum : ℕ) : ℝ))) := by
          congr 1
          · by_cases hlt : a.1 < D <;> simp [hlt, pow_succ']
          · rw [Nat.cast_add, mul_add, Real.rpow_add hq]

/-- **Sub-power polynomial divisor bound**: for every finite field `Fq` and `ε > 0`, there exists
`C > 0` with `(Polynomial.polyDivisorCount f.1 : ℝ) ≤ C * |Fq| ^ (ε * deg f)` for all `f`. -/
theorem exists_polyDivisorCount_le_rpow (Fq : Type*) [Field Fq] [Finite Fq] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∀ f : MonicPoly Fq, (Polynomial.polyDivisorCount f.1 : ℝ) ≤
      C * (Nat.card Fq : ℝ) ^ (ε * (f.1.natDegree : ℝ)) := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2_nat : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2_nat
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq1
  set u : ℝ := ε * Real.log q
  have hu : 0 < u := mul_pos hε hlog
  let D : ℕ := ⌊1 / u⌋₊ + 1
  have h2_le_qD : (2 : ℝ) ≤ q ^ (ε * (D : ℝ)) := by
    have hD_gt : 1 / u < (D : ℝ) := by dsimp [D]; push_cast; exact Nat.lt_floor_add_one (1 / u)
    have huD : 1 < u * (D : ℝ) := (div_lt_iff₀' hu).mp hD_gt
    rw [Real.rpow_def_of_pos hq0]
    have hexp := Real.add_one_le_exp (Real.log q * (ε * (D : ℝ)))
    have heq : Real.log q * (ε * (D : ℝ)) = u * (D : ℝ) := by dsimp [u]; ring
    linarith
  let K : ℕ := ∑ d ∈ Finset.range D, Polynomial.monicIrreducibleCount Fq d
  set B : ℝ := 1 + 1 / u
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := by linarith
  refine ⟨B ^ K, pow_pos (by positivity) K, fun f ↦ ?_⟩
  rw [polyDivisorCount_eq_multiset_prod f, ← size_polyFactType f, ExtFactType.size_def]
  have hentry : ∀ p ∈ (polyFactType f).entries, ((p.2 + 1 : ℕ) : ℝ) ≤
      (if p.1 < D then B else 1) * q ^ (ε * ((p.1 * p.2 : ℕ) : ℝ)) := by
    intro p hp
    obtain ⟨hd1, _⟩ := (polyFactType f).pos p hp
    split_ifs with hlt
    · have hd_real : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hd1
      have hue_le : u * (p.2 : ℝ) ≤ Real.log q * (ε * ((p.1 * p.2 : ℕ) : ℝ)) := by
        calc u * (p.2 : ℝ) = u * (1 * (p.2 : ℝ)) := by ring
          _ ≤ u * ((p.1 : ℝ) * (p.2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_real (Nat.cast_nonneg _))
                hu.le
          _ = Real.log q * (ε * ((p.1 * p.2 : ℕ) : ℝ)) := by dsimp [u]; push_cast; ring
      have hlin : ((p.2 + 1 : ℕ) : ℝ) ≤ B * (u * (p.2 : ℝ) + 1) := by
        push_cast; dsimp [B]
        have huv : (1 / u) * u = 1 := one_div_mul_cancel hu.ne'
        have hpos_inv : 0 ≤ 1 / u := by positivity
        nlinarith
      exact hlin.trans <| (mul_le_mul_of_nonneg_left
        ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hue_le)) hB0).trans_eq
          (by rw [Real.rpow_def_of_pos hq0])
    · have hdD : (D : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
      have h2_le_qd : (2 : ℝ) ≤ q ^ (ε * (p.1 : ℝ)) :=
        h2_le_qD.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
          (mul_le_mul_of_nonneg_left hdD hε.le))
      calc ((p.2 + 1 : ℕ) : ℝ) ≤ ((2 ^ p.2 : ℕ) : ℝ) := Nat.cast_le.mpr Nat.lt_two_pow_self
        _ = (2 : ℝ) ^ p.2 := by push_cast; rfl
        _ ≤ (q ^ (ε * (p.1 : ℝ))) ^ p.2 := pow_le_pow_left₀ (by norm_num) h2_le_qd p.2
        _ = 1 * q ^ (ε * ((p.1 * p.2 : ℕ) : ℝ)) := by
            rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
  have hcard_le : ((polyFactType f).entries.filter fun p ↦ p.1 < D).card ≤ K := by
    rw [polyFactType_def, Multiset.filter_map, Multiset.card_map]
    change ((UniqueFactorizationMonoid.normalizedFactors f.1).toFinset.val.filter
      fun P : Fq[X] ↦ P.natDegree < D).card ≤ K
    rw [← Finset.filter_val, Finset.card_val]
    refine (Finset.card_le_card fun P hP ↦ ?_).trans (Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl fun d _ ↦ Polynomial.card_monicIrreduciblesFinset Fq d))
    rw [Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff f.ne_zero] at hP
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr hP.2,
      Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hP.1.2.1, hP.1.1, rfl⟩⟩
  exact (multiset_prod_le_prod_mul_rpow hq0 hB0 D _ hentry).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hcard_le) (Real.rpow_pos_of_pos hq0 _).le)

/-- Sub-power upper bound on `maxNormOn S polyHooleyDelta` for `S ⊆ monicOfDeg Fq n`. -/
theorem maxNormOn_polyHooleyDelta_le_rpow (Fq : Type*) [Field Fq] [Finite Fq] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∀ (n : ℕ) (S : Finset (MonicPoly Fq)), S ⊆ monicOfDeg Fq n →
      maxNormOn S polyHooleyDelta ≤ C * (Nat.card Fq : ℝ) ^ (ε * (n : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_polyDivisorCount_le_rpow Fq hε
  refine ⟨C, hC0, fun n S hS ↦ ?_⟩
  by_cases hne : S.Nonempty
  · exact (maxNormOn_le_iff hne _).mpr fun f hf ↦
      (norm_polyHooleyDelta_le_polyDivisorCount f).trans
        (by simpa [mem_monicOfDeg.mp (hS hf)] using hC f)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, maxNormOn_empty]; positivity

/-- `hasDivisorOfDegInd` is real-valued (`im = 0`). -/
@[simp, grind =] theorem im_hasDivisorOfDegInd {Fq : Type*} [Field Fq] (d : ℕ)
    (f : MonicPoly Fq) : (hasDivisorOfDegInd d f).im = 0 := by
  classical rw [hasDivisorOfDegInd_def]; split_ifs <;> simp

/-- `hasDivisorOfDegInd` has nonnegative real part. -/
theorem re_hasDivisorOfDegInd_nonneg {Fq : Type*} [Field Fq] (d : ℕ) (f : MonicPoly Fq) :
    0 ≤ (hasDivisorOfDegInd d f).re := by
  classical rw [hasDivisorOfDegInd_def]; split_ifs <;> simp

/-- `polyHooleyDelta` is real-valued (`im = 0`). -/
@[simp, grind =] theorem im_polyHooleyDelta {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    (polyHooleyDelta f).im = 0 := by
  rw [polyHooleyDelta_def, Complex.natCast_im]

private theorem re_im_meanValue {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) :
    (meanValue S α).re = (S.card : ℝ)⁻¹ * ∑ f ∈ S, (α f).re ∧
      (meanValue S α).im = (S.card : ℝ)⁻¹ * ∑ f ∈ S, (α f).im := by
  rw [meanValue_def]
  have hinv : (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_sum, Complex.im_sum]
  exact ⟨by ring, by ring⟩

/-- The mean value of `polyHooleyDelta` over any finite set `S` is real-valued (`im = 0`). -/
@[simp, grind =] theorem im_meanValue_polyHooleyDelta {Fq : Type*} [Field Fq]
    (S : Finset (MonicPoly Fq)) : (meanValue S polyHooleyDelta).im = 0 := by
  rw [(re_im_meanValue S polyHooleyDelta).2]; simp

/-- The mean value of `hasDivisorOfDegInd d` over any finite set `S` is real-valued (`im = 0`). -/
@[simp, grind =] theorem im_meanValue_hasDivisorOfDegInd {Fq : Type*} [Field Fq] (d : ℕ)
    (S : Finset (MonicPoly Fq)) : (meanValue S (hasDivisorOfDegInd d)).im = 0 := by
  rw [(re_im_meanValue S (hasDivisorOfDegInd d)).2]; simp

/-- For every nonempty finite set `S`, `1 ≤ (meanValue S polyHooleyDelta).re`. -/
theorem one_le_re_meanValue_polyHooleyDelta {Fq : Type*} [Field Fq]
    {S : Finset (MonicPoly Fq)} (hS : S.Nonempty) :
    1 ≤ (meanValue S polyHooleyDelta).re := by
  rw [(re_im_meanValue S polyHooleyDelta).1]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  calc (1 : ℝ) = (S.card : ℝ)⁻¹ * ∑ _f ∈ S, (1 : ℝ) := by simp [inv_mul_cancel₀ hc.ne']
    _ ≤ (S.card : ℝ)⁻¹ * ∑ f ∈ S, (polyHooleyDelta f).re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ one_le_re_polyHooleyDelta f)
          (inv_nonneg.mpr hc.le)

/-- For every nonempty finite set `S`, `1 ≤ ‖meanValue S polyHooleyDelta‖`. -/
theorem one_le_norm_meanValue_polyHooleyDelta {Fq : Type*} [Field Fq]
    {S : Finset (MonicPoly Fq)} (hS : S.Nonempty) :
    1 ≤ ‖meanValue S polyHooleyDelta‖ :=
  (one_le_re_meanValue_polyHooleyDelta hS).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Lower bound `1 ≤ (meanValue (monicOfDeg Fq n) polyHooleyDelta).re` on degree-`n` monics. -/
theorem one_le_re_meanValue_monicOfDeg_polyHooleyDelta (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) : 1 ≤ (meanValue (monicOfDeg Fq n) polyHooleyDelta).re :=
  one_le_re_meanValue_polyHooleyDelta (monicOfDeg_nonempty Fq n)

/-- Lower bound `1 ≤ ‖meanValue (monicOfDeg Fq n) polyHooleyDelta‖` on degree-`n` monics. -/
theorem one_le_norm_meanValue_monicOfDeg_polyHooleyDelta (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) : 1 ≤ ‖meanValue (monicOfDeg Fq n) polyHooleyDelta‖ :=
  one_le_norm_meanValue_polyHooleyDelta (monicOfDeg_nonempty Fq n)

/-- Lower bound `1 ≤ (meanValue (monicCoprimePolys Fq n M) polyHooleyDelta).re`. -/
theorem one_le_re_meanValue_monicCoprimePolys_polyHooleyDelta (Fq : Type*) [Field Fq] [Finite Fq]
    {n : ℕ} {M : Fq[X]} (hM : M ≠ 0) (hle : M.natDegree ≤ n) :
    1 ≤ (meanValue (monicCoprimePolys Fq n M) polyHooleyDelta).re :=
  one_le_re_meanValue_polyHooleyDelta (monicCoprimePolys_nonempty hM hle)

/-- Lower bound `1 ≤ ‖meanValue (monicCoprimePolys Fq n M) polyHooleyDelta‖`. -/
theorem one_le_norm_meanValue_monicCoprimePolys_polyHooleyDelta (Fq : Type*) [Field Fq]
    [Finite Fq] {n : ℕ} {M : Fq[X]} (hM : M ≠ 0) (hle : M.natDegree ≤ n) :
    1 ≤ ‖meanValue (monicCoprimePolys Fq n M) polyHooleyDelta‖ :=
  one_le_norm_meanValue_polyHooleyDelta (monicCoprimePolys_nonempty hM hle)

/-- Exact mean value `⟨d_2⟩_{M_n} = n + 1` of the divisor function over `monicOfDeg Fq n`. -/
theorem meanValue_monicOfDeg_polyDivisorCountFunc (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) : meanValue (monicOfDeg Fq n) polyDivisorCountFunc = (n + 1 : ℂ) := by
  classical
  rw [meanValue_def, card_monicOfDeg]
  have hsum : ∑ f ∈ monicOfDeg Fq n, polyDivisorCountFunc f =
      (((n + 1) * Nat.card Fq ^ n : ℕ) : ℂ) := by
    simp_rw [polyDivisorCountFunc_def]
    rw [← Nat.cast_sum, ← Finset.sum_image Subtype.val_injective.injOn, image_val_monicOfDeg,
      Polynomial.sum_monicPolysOfNatDegree_polyDivisorCount]
  have hqn : ((Nat.card Fq ^ n : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_pos Nat.card_pos n).ne'
  rw [hsum, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℂ), ← mul_assoc, inv_mul_cancel₀ hqn, one_mul]
  push_cast; rfl

/-- Upper bound `(meanValue (monicOfDeg Fq n) polyHooleyDelta).re ≤ n + 1`. -/
theorem re_meanValue_monicOfDeg_polyHooleyDelta_le (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) : (meanValue (monicOfDeg Fq n) polyHooleyDelta).re ≤ (n + 1 : ℝ) := by
  have hle : (meanValue (monicOfDeg Fq n) polyHooleyDelta).re ≤
      (meanValue (monicOfDeg Fq n) polyDivisorCountFunc).re := by
    rw [(re_im_meanValue _ _).1, (re_im_meanValue _ _).1]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ ?_) (by positivity)
    rw [polyDivisorCountFunc_def, Complex.natCast_re]
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      (norm_polyHooleyDelta_le_polyDivisorCount f)
  rwa [meanValue_monicOfDeg_polyDivisorCountFunc, Complex.add_re, Complex.natCast_re,
    Complex.one_re] at hle

end HooleyDeltaBounds

/-! ### 3. Short-Interval Counterexamples under `limsup (h n / n) > 1 / 2` -/

section LimsupCounterexamples

private def altRadius (n : ℕ) : ℕ := if n % 3 = 0 then 0 else n - 1

private theorem altRadius_ratio_props :
    (∀ n, 1 ≤ n → altRadius n ≤ n - 1) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (altRadius n : ℝ) / (n : ℝ)) ∧
      (∃ᶠ n in Filter.atTop, (3 / 4 : ℝ) ≤ (altRadius n : ℝ) / (n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (altRadius n : ℝ) / (n : ℝ)) Filter.atTop = 1 := by
  set u : ℕ → ℝ := fun n ↦ (altRadius n : ℝ) / (n : ℝ)
  have hu_Icc : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [u, altRadius]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
      exact_mod_cast (by dsimp [altRadius]; split_ifs <;> omega : altRadius n ≤ n)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ (hu_Icc n).2⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    (Filter.isBoundedUnder_of ⟨0, fun n ↦ (hu_Icc n).1⟩).isCoboundedUnder_le
  refine ⟨fun _ _ ↦ by dsimp [altRadius]; split_ifs <;> omega, hbdd, ?_, ?_⟩
  · rw [Filter.frequently_atTop]; intro N
    refine ⟨3 * (N + 1) + 1, by omega, ?_⟩
    have hval : altRadius (3 * (N + 1) + 1) = 3 * (N + 1) := by
      dsimp [altRadius]; split_ifs <;> omega
    change (3 / 4 : ℝ) ≤ (altRadius (3 * (N + 1) + 1) : ℝ) / ((3 * (N + 1) + 1 : ℕ) : ℝ)
    rw [hval, div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
  · refine le_antisymm
      (Filter.limsup_le_of_le hcobdd (Filter.Eventually.of_forall fun n ↦ (hu_Icc n).2))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hfreq : ∃ᶠ n in Filter.atTop, 1 - ε ≤ u n := by
      rw [Filter.frequently_atTop]; intro N
      let k := max N (⌈1 / ε⌉₊ + 1)
      refine ⟨3 * k + 1, by omega, ?_⟩
      have hval : altRadius (3 * k + 1) = 3 * k := by dsimp [altRadius]; split_ifs <;> omega
      change 1 - ε ≤ (altRadius (3 * k + 1) : ℝ) / ((3 * k + 1 : ℕ) : ℝ)
      rw [hval, le_div_iff₀ (by positivity)]
      have hk_gt : 1 / ε < (k : ℝ) := (Nat.le_ceil _).trans_lt <|
        (lt_add_one _).trans_le (by exact_mod_cast le_max_right N (⌈1 / ε⌉₊ + 1))
      have h1 : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk_gt
      push_cast; nlinarith
    linarith [Filter.le_limsup_of_frequently_le hfreq hbdd]

private theorem quad_irred_zmod_two_spec :
    (X ^ 2 + (X + 1) : (ZMod 2)[X]).Monic ∧ (X ^ 2 + (X + 1) : (ZMod 2)[X]).natDegree = 2 := by
  have hlt : (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le X 1).trans_lt (by simp)
  exact ⟨(Polynomial.monic_X_pow 2).add_of_left hlt, by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      Polynomial.natDegree_X_pow]⟩

private theorem countWithDivisorOfDeg_zmod_two_two_le {n : ℕ} (hn : 5 ≤ n) :
    countWithDivisorOfDeg (ZMod 2) n 2 ≤ 31 * 2 ^ (n - 5) := by
  classical
  let q2 : (ZMod 2)[X] := X ^ 2 + (X + 1)
  obtain ⟨hq2m, hq2deg⟩ := quad_irred_zmod_two_spec
  have hX1m : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
  have hX1deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
  let M₅ : (ZMod 2)[X] := X ^ 2 * (X + 1) * q2
  have hM₅m : M₅.Monic := ((Polynomial.monic_X_pow 2).mul hX1m).mul hq2m
  have hM₅deg : M₅.natDegree = 5 := by
    rw [((Polynomial.monic_X_pow 2).mul hX1m).natDegree_mul hq2m,
      (Polynomial.monic_X_pow 2).natDegree_mul hX1m, Polynomial.natDegree_X_pow, hX1deg, hq2deg]
  have hdeg_pos : ∀ Q : MonicPoly (ZMod 2), (1 : (ZMod 2)[X]).degree < (M₅ * Q.1).degree :=
    fun Q ↦ Polynomial.degree_lt_degree <| by
      rw [Polynomial.natDegree_one, hM₅m.natDegree_mul Q.2, hM₅deg]; omega
  let Φ : MonicPoly (ZMod 2) → MonicPoly (ZMod 2) :=
    fun Q ↦ ⟨M₅ * Q.1 + 1, (hM₅m.mul Q.2).add_of_left (hdeg_pos Q)⟩
  have hΦ_inj : Function.Injective Φ := fun Q₁ Q₂ h ↦ MonicPoly.ext <|
    mul_left_cancel₀ hM₅m.ne_zero (add_right_cancel (congrArg Subtype.val h))
  have hΦ_mem : ∀ Q ∈ monicOfDeg (ZMod 2) (n - 5), Φ Q ∈ monicOfDeg (ZMod 2) n := fun Q hQ ↦ by
    rw [mem_monicOfDeg, Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_add_eq_left_of_degree_lt (hdeg_pos Q)), hM₅m.natDegree_mul Q.2, hM₅deg,
      mem_monicOfDeg.mp hQ]; omega
  have hΦ_nodiv : ∀ Q : MonicPoly (ZMod 2),
      ¬ ∃ D : MonicPoly (ZMod 2), D ∣ Φ Q ∧ D.1.natDegree = 2 := by
    rintro Q ⟨D, hdvd_m, hDdeg⟩
    have hdvd : D.1 ∣ M₅ * Q.1 + 1 := MonicPoly.dvd_iff.mp hdvd_m
    obtain ⟨a, b, hDeq⟩ : ∃ a b : ZMod 2, D.1 = X ^ 2 + C a * X + C b := by
      refine ⟨D.1.coeff 1, D.1.coeff 0, ?_⟩
      ext m; rcases m with _ | _ | _ | m
      · simp
      · simp
      · have hlc : D.1.leadingCoeff = 1 := D.2.leadingCoeff
        rw [Polynomial.leadingCoeff, hDdeg] at hlc; simp [hlc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X_pow]
    have hnot : ∀ P : (ZMod 2)[X], 0 < P.natDegree → P ∣ D.1 → P ∣ M₅ → False := by
      intro P hPpos hPD hPM
      have hsub := dvd_sub (dvd_trans hPD hdvd) (dvd_mul_of_dvd_left hPM Q.1)
      rw [add_sub_cancel_left] at hsub
      exact hPpos.ne' (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hsub))
    have hchar2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · exact hnot X (by simp) ⟨X, by rw [hDeq]; simp; ring⟩
        ⟨X * (X + 1) * q2, by dsimp [M₅]; ring⟩
    · refine hnot (X + 1) (by rw [hX1deg]; omega) ⟨X + 1, ?_⟩ ⟨X ^ 2 * q2, by dsimp [M₅]; ring⟩
      rw [hDeq, map_zero, zero_mul, add_zero, map_one]
      calc (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) * (X + 1) - 2 * X := by ring
        _ = (X + 1) * (X + 1) := by rw [hchar2, zero_mul, sub_zero]
    · exact hnot X (by simp) ⟨X + 1, by rw [hDeq]; simp; ring⟩
        ⟨X * (X + 1) * q2, by dsimp [M₅]; ring⟩
    · refine hnot q2 (by dsimp [q2]; rw [hq2deg]; omega) ⟨1, ?_⟩
        ⟨X ^ 2 * (X + 1), by dsimp [M₅]; ring⟩
      rw [hDeq, map_one]; dsimp [q2]; ring
  let Good := (monicOfDeg (ZMod 2) n).filter fun f ↦
    ∃ g : MonicPoly (ZMod 2), g ∣ f ∧ g.1.natDegree = 2
  let Bad := (monicOfDeg (ZMod 2) (n - 5)).image Φ
  have hdisj : Disjoint Good Bad := Finset.disjoint_left.mpr fun _ hfG hfB ↦ by
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hfB
    exact hΦ_nodiv Q (Finset.mem_filter.mp hfG).2
  have hsum : Good.card + Bad.card ≤ 2 ^ n := by
    calc Good.card + Bad.card = (Good ∪ Bad).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (monicOfDeg (ZMod 2) n).card := Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset _ _) (Finset.image_subset_iff.mpr hΦ_mem))
      _ = 2 ^ n := by rw [card_monicOfDeg, Nat.card_zmod]
  have hBad : Bad.card = 2 ^ (n - 5) := by
    rw [Finset.card_image_of_injective _ hΦ_inj, card_monicOfDeg, Nat.card_zmod]
  have hpow : 2 ^ n = 32 * 2 ^ (n - 5) := by
    rw [show 32 = 2 ^ 5 by norm_num, ← pow_add, Nat.add_sub_of_le hn]
  rw [countWithDivisorOfDeg_def]; change Good.card ≤ 31 * 2 ^ (n - 5); omega

/-- **Counterexample to short-interval divisor-indicator asymptotic under `limsup > 1 / 2`**:
over `ZMod 2` with `d = 2`, there exist monic polynomials `f₀ n` of degree `n` and radii
`h n ≤ n - 1` with `limsup_{n → ∞} h(n) / n = 1 > 1 / 2` for which the short-interval count of
degree-`2` divisors is not asymptotically equivalent to `q ^ (h n + 1) * H_q(n, 2) / q ^ n`. -/
theorem not_hasDivisorOfDeg_asymptotic_of_limsup :
    ∃ (f₀ : ℕ → MonicPoly (ZMod 2)) (h : ℕ → ℕ),
      (∀ n, (f₀ n).1.natDegree = n) ∧
      (∀ n, 1 ≤ n → h n ≤ n - 1) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) ∧
      (∃ᶠ n in Filter.atTop, (3 / 4 : ℝ) ≤ (h n : ℝ) / (n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop = 1 ∧
      (1 / 2 : ℝ) < Filter.limsup (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ ∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd 2 f)
        (fun n ↦ (Nat.card (ZMod 2) : ℂ) ^ (h n + 1) *
          (countWithDivisorOfDeg (ZMod 2) n 2 : ℂ) / (Nat.card (ZMod 2) : ℂ) ^ n) := by
  classical
  have hrem_lt : ∀ {n : ℕ}, 6 ≤ n →
      (X ^ (n - 3) + X ^ 3 : (ZMod 2)[X]).degree < (X ^ n : (ZMod 2)[X]).degree := fun hn6 ↦ by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_add_le _ _).trans_lt ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow, max_lt_iff]
    exact ⟨Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  let f₀ : ℕ → MonicPoly (ZMod 2) := fun n ↦
    if hn : 6 ≤ n ∧ n % 3 = 0 then
      ⟨X ^ n + (X ^ (n - 3) + X ^ 3), (Polynomial.monic_X_pow n).add_of_left (hrem_lt hn.1)⟩
    else ⟨X ^ n, Polynomial.monic_X_pow n⟩
  have hf₀_deg : ∀ n, (f₀ n).1.natDegree = n := fun n ↦ by
    dsimp [f₀]; split_ifs with hn
    · rw [Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (hrem_lt hn.1)), Polynomial.natDegree_X_pow]
    · exact Polynomial.natDegree_X_pow n
  obtain ⟨h_le, h_bdd, h_freq, h_lim⟩ := altRadius_ratio_props
  refine ⟨f₀, altRadius, hf₀_deg, h_le, h_bdd, h_freq, h_lim,
    by rw [h_lim]; norm_num, fun heq ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (heq.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 64))
  let k : ℕ := N + 1
  let n : ℕ := 3 * k + 3
  have hrad : altRadius n = 0 := by dsimp [altRadius, n]; split_ifs <;> omega
  have hf₀_val : (f₀ n).1 = X ^ (3 * k + 3) + (X ^ (3 * k) + X ^ 3) := by
    dsimp [f₀]; split_ifs with hn
    · rfl
    · exfalso; exact hn ⟨by omega, by omega⟩
  have h1_lt : (1 : (ZMod 2)[X]).degree < (f₀ n).1.degree :=
    Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_one, hf₀_deg]; dsimp [n]; omega)
  let g₁ : MonicPoly (ZMod 2) := ⟨(f₀ n).1 + 1, (f₀ n).2.add_of_left h1_lt⟩
  have hpair_ne : f₀ n ≠ g₁ := fun h ↦ by
    have hval := sub_eq_zero.mpr (congrArg Subtype.val h)
    dsimp [g₁] at hval; rw [sub_add_cancel_left] at hval
    exact one_ne_zero (neg_eq_zero.mp hval)
  have hshort_eq : shortInterval (f₀ n) 0 = {f₀ n, g₁} := by
    symm; refine Finset.eq_of_subset_of_card_le (fun g hg ↦ ?_) ?_
    · rcases Finset.mem_insert.mp hg with rfl | hg1
      · exact mem_shortInterval.mpr (by simp)
      · rw [Finset.mem_singleton.mp hg1, mem_shortInterval]; dsimp [g₁]; simp
    · rw [card_shortInterval (by rw [hf₀_deg]; omega), Nat.card_zmod, pow_one,
        Finset.card_pair hpair_ne]
  have hind0 : hasDivisorOfDegInd 2 (f₀ n) = 1 := by
    refine hasDivisorOfDegInd_eq_one_iff.mpr ⟨⟨X ^ 2, Polynomial.monic_X_pow 2⟩,
      MonicPoly.dvd_iff.mpr ⟨X ^ (3 * k + 1) + X ^ (3 * k - 2) + X, ?_⟩,
      Polynomial.natDegree_X_pow 2⟩
    rw [hf₀_val]
    calc X ^ (3 * k + 3) + (X ^ (3 * k) + X ^ 3)
      _ = X ^ (2 + (3 * k + 1)) + X ^ (2 + (3 * k - 2)) + X ^ (2 + 1) := by
          rw [show 2 + (3 * k - 2) = 3 * k by omega, show 2 + (3 * k + 1) = 3 * k + 3 by omega]
          ring
      _ = X ^ 2 * (X ^ (3 * k + 1) + X ^ (3 * k - 2) + X) := by simp only [pow_add, pow_one]; ring
  have hind1 : hasDivisorOfDegInd 2 g₁ = 1 := by
    obtain ⟨hq2m, hq2deg⟩ := quad_irred_zmod_two_spec
    refine hasDivisorOfDegInd_eq_one_iff.mpr ⟨⟨X ^ 2 + (X + 1), hq2m⟩,
      MonicPoly.dvd_iff.mpr ⟨(X + 1) * (X ^ (3 * k) + 1), ?_⟩, hq2deg⟩
    have hchar2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
    dsimp [g₁]; rw [hf₀_val]
    calc X ^ (3 * k + 3) + (X ^ (3 * k) + X ^ 3) + 1
      _ = X ^ (3 * k) * X ^ 3 + X ^ (3 * k) + X ^ 3 + 1 := by rw [← pow_add]; ring
      _ = ((X ^ 2 + (X + 1)) * (X + 1) - 2 * X ^ 2 - 2 * X) * (X ^ (3 * k) + 1) := by ring
      _ = (X ^ 2 + (X + 1)) * ((X + 1) * (X ^ (3 * k) + 1)) := by rw [hchar2]; ring
  have hlhs : (∑ f ∈ shortInterval (f₀ n) (altRadius n), hasDivisorOfDegInd 2 f) = 2 := by
    rw [hrad, hshort_eq, Finset.sum_pair hpair_ne, hind0, hind1]; norm_num
  set r : ℝ := 2 * (countWithDivisorOfDeg (ZMod 2) n 2 : ℝ) / (2 : ℝ) ^ n
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ 31 / 16 := by
    have hcnt : (countWithDivisorOfDeg (ZMod 2) n 2 : ℝ) ≤ 31 * (2 : ℝ) ^ (n - 5) :=
      by exact_mod_cast countWithDivisorOfDeg_zmod_two_two_le (n := n) (by omega)
    have hpow : (2 : ℝ) ^ n = 32 * (2 : ℝ) ^ (n - 5) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
    dsimp [r]; rw [hpow, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) < (2 : ℝ) ^ (n - 5) := by positivity
    linarith
  have hrhs : (Nat.card (ZMod 2) : ℂ) ^ (altRadius n + 1) *
      (countWithDivisorOfDeg (ZMod 2) n 2 : ℂ) / (Nat.card (ZMod 2) : ℂ) ^ n = (r : ℂ) := by
    rw [Nat.card_zmod, hrad]; dsimp [r]; push_cast; ring
  have hbound := hN n (by omega)
  change ‖(∑ f ∈ shortInterval (f₀ n) (altRadius n), hasDivisorOfDegInd 2 f) -
    (Nat.card (ZMod 2) : ℂ) ^ (altRadius n + 1) * (countWithDivisorOfDeg (ZMod 2) n 2 : ℂ) /
      (Nat.card (ZMod 2) : ℂ) ^ n‖ ≤ (1 / 64 : ℝ) * ‖(Nat.card (ZMod 2) : ℂ) ^ (altRadius n + 1) *
        (countWithDivisorOfDeg (ZMod 2) n 2 : ℂ) / (Nat.card (ZMod 2) : ℂ) ^ n‖ at hbound
  rw [hlhs, hrhs, show (2 : ℂ) - (r : ℂ) = ((2 - r : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg hr_nonneg] at hbound
  linarith

private theorem prod_three_linear_spec (a b c : ℕ) :
    (X ^ a * (X - 1) ^ b * (X - C 2) ^ c : (ZMod 3)[X]).Monic ∧
      (X ^ a * (X - 1) ^ b * (X - C 2) ^ c : (ZMod 3)[X]).natDegree = a + b + c := by
  have h1m : (X - 1 : (ZMod 3)[X]).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : ZMod 3)
  have h1d : (X - 1 : (ZMod 3)[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ZMod 3)
  have h2m : (X - C 2 : (ZMod 3)[X]).Monic := Polynomial.monic_X_sub_C 2
  refine ⟨(((Polynomial.monic_X_pow a).mul (h1m.pow b)).mul (h2m.pow c)), ?_⟩
  rw [(((Polynomial.monic_X_pow a).mul (h1m.pow b)).natDegree_mul (h2m.pow c)),
    (Polynomial.monic_X_pow a).natDegree_mul (h1m.pow b), Polynomial.natDegree_X_pow,
    h1m.natDegree_pow, h2m.natDegree_pow, h1d, Polynomial.natDegree_X_sub_C]; omega

private theorem sq_div_four_le_polyHooleyDelta_zmod_three {k : ℕ} (hk : 1 ≤ k) :
    ((k / 2 + 1 : ℕ) ^ 2 : ℝ) ≤
      (polyHooleyDelta (Fq := ZMod 3)
        ⟨X ^ k * (X - 1) ^ k * (X - C 2) ^ k, (prod_three_linear_spec k k k).1⟩).re := by
  classical
  let f : MonicPoly (ZMod 3) :=
    ⟨X ^ k * (X - 1) ^ k * (X - C 2) ^ k, (prod_three_linear_spec k k k).1⟩
  let ψ : ℕ × ℕ → (ZMod 3)[X] := fun p ↦ X ^ p.1 * (X - 1) ^ p.2 * (X - C 2) ^ (k - p.1 - p.2)
  have hrm0 : ∀ a b c : ℕ,
      (X ^ a * (X - 1) ^ b * (X - C 2) ^ c : (ZMod 3)[X]).rootMultiplicity 0 = a := fun a b c ↦ by
    let q₀ : (ZMod 3)[X] := (X - 1) ^ b * (X - C 2) ^ c
    have hq₀m : q₀.Monic := by simpa [q₀] using (prod_three_linear_spec 0 b c).1
    have hnr : ¬ Polynomial.IsRoot q₀ 0 := by
      rw [Polynomial.IsRoot.def]; dsimp [q₀]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      exact mul_ne_zero (pow_ne_zero b (by decide)) (pow_ne_zero c (by decide))
    rw [show (X ^ a * (X - 1) ^ b * (X - C 2) ^ c : (ZMod 3)[X]) = q₀ * (X - C 0) ^ a by
      simp [q₀]; ring, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq₀m.ne_zero,
      Polynomial.rootMultiplicity_eq_zero hnr, zero_add]
  have hrm1 : ∀ a b c : ℕ,
      (X ^ a * (X - 1) ^ b * (X - C 2) ^ c : (ZMod 3)[X]).rootMultiplicity 1 = b := fun a b c ↦ by
    let q₁ : (ZMod 3)[X] := X ^ a * (X - C 2) ^ c
    have hq₁m : q₁.Monic := (Polynomial.monic_X_pow a).mul ((Polynomial.monic_X_sub_C 2).pow c)
    have hnr : ¬ Polynomial.IsRoot q₁ 1 := by
      rw [Polynomial.IsRoot.def]; dsimp [q₁]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, one_pow, one_mul]
      exact pow_ne_zero c (by decide)
    rw [show (X ^ a * (X - 1) ^ b * (X - C 2) ^ c : (ZMod 3)[X]) = q₁ * (X - C 1) ^ b by
      simp [q₁]; ring, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq₁m.ne_zero,
      Polynomial.rootMultiplicity_eq_zero hnr, zero_add]
  let Box : Finset (ℕ × ℕ) := Finset.Icc 0 (k / 2) ×ˢ Finset.Icc 0 (k / 2)
  have hψ_inj : Set.InjOn ψ ↑Box := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq ↦ Prod.ext
    (by simpa [ψ, hrm0] using congrArg (fun p : (ZMod 3)[X] ↦ p.rootMultiplicity 0) heq)
    (by simpa [ψ, hrm1] using congrArg (fun p : (ZMod 3)[X] ↦ p.rootMultiplicity 1) heq)
  have hψ_mem : ∀ p ∈ Box,
      ψ p ∈ (Polynomial.monicDivisors f.1).filter fun g : (ZMod 3)[X] ↦ g.natDegree = k := by
    rintro ⟨a, b⟩ hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Polynomial.mem_monicDivisors_of_ne_zero f.ne_zero]
    refine ⟨⟨(prod_three_linear_spec a b (k - a - b)).1,
      mul_dvd_mul (mul_dvd_mul (pow_dvd_pow X (by omega)) (pow_dvd_pow (X - 1) (by omega)))
        (pow_dvd_pow (X - C 2) (by omega))⟩, ?_⟩
    rw [(prod_three_linear_spec a b (k - a - b)).2]; omega
  have hk_mem : k ∈ Finset.range (f.1.natDegree + 1) := by
    rw [Finset.mem_range, (prod_three_linear_spec k k k).2]; omega
  rw [polyHooleyDelta_def, Complex.natCast_re]
  exact_mod_cast (show (k / 2 + 1) ^ 2 ≤ _ from
    calc (k / 2 + 1) ^ 2 = (Box.image ψ).card := by
            rw [Finset.card_image_of_injOn hψ_inj]; simp [Box, sq]
      _ ≤ ((Polynomial.monicDivisors f.1).filter fun g : (ZMod 3)[X] ↦ g.natDegree = k).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hψ_mem)
      _ ≤ _ := Finset.le_sup' (fun i ↦
          ((Polynomial.monicDivisors f.1).filter
            fun g : (ZMod 3)[X] ↦ g.natDegree = i).card) hk_mem)

/-- **Counterexample to short-interval Hooley-$\Delta_q$ asymptotic under `limsup > 1 / 2`**:
over `ZMod 3`, there exist monic polynomials `f₀ n` of degree `n` and radii `h n ≤ n - 1` with
`limsup_{n → ∞} h(n) / n = 1 > 1 / 2` for which `meanValue (shortInterval (f₀ n) (h n))` of
`polyHooleyDelta` is not asymptotically equivalent to `meanValue (monicOfDeg (ZMod 3) n)` of
`polyHooleyDelta`. -/
theorem not_hooleyDelta_shortInterval_asymptotic_of_limsup :
    ∃ (f₀ : ℕ → MonicPoly (ZMod 3)) (h : ℕ → ℕ),
      (∀ n, (f₀ n).1.natDegree = n) ∧
      (∀ n, 1 ≤ n → h n ≤ n - 1) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) ∧
      (∃ᶠ n in Filter.atTop, (3 / 4 : ℝ) ≤ (h n : ℝ) / (n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop = 1 ∧
      (1 / 2 : ℝ) < Filter.limsup (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ meanValue (shortInterval (f₀ n) (h n)) polyHooleyDelta)
        (fun n ↦ meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta) := by
  classical
  let f₀ : ℕ → MonicPoly (ZMod 3) := fun n ↦
    if n % 3 = 0 then
      ⟨X ^ (n / 3) * (X - 1) ^ (n / 3) * (X - C 2) ^ (n / 3),
        (prod_three_linear_spec (n / 3) (n / 3) (n / 3)).1⟩
    else ⟨X ^ n, Polynomial.monic_X_pow n⟩
  have hf₀_deg : ∀ n, (f₀ n).1.natDegree = n := fun n ↦ by
    dsimp [f₀]; split_ifs with hn
    · rw [(prod_three_linear_spec (n / 3) (n / 3) (n / 3)).2]; omega
    · exact Polynomial.natDegree_X_pow n
  obtain ⟨h_le, h_bdd, h_freq, h_lim⟩ := altRadius_ratio_props
  refine ⟨f₀, altRadius, hf₀_deg, h_le, h_bdd, h_freq, h_lim,
    by rw [h_lim]; norm_num, fun heq ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (heq.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2))
  let k : ℕ := max N 80
  let n : ℕ := 3 * k
  have hk80 : 80 ≤ k := le_max_right N 80
  have hnN : N ≤ n := by have := le_max_left N 80; omega
  have hrad : altRadius n = 0 := by dsimp [altRadius, n]; split_ifs <;> omega
  have hf₀_n : f₀ n =
      ⟨X ^ k * (X - 1) ^ k * (X - C 2) ^ k, (prod_three_linear_spec k k k).1⟩ := by
    have hmod : n % 3 = 0 := by omega
    have hdiv : n / 3 = k := by omega
    simp [f₀, hmod, hdiv]
  have hshort_card : (shortInterval (f₀ n) 0).card = 3 := by
    rw [card_shortInterval (by rw [hf₀_deg]; omega), Nat.card_zmod, pow_one]
  have hlhs_re : ((k : ℝ) ^ 2) / 12 ≤
      (meanValue (shortInterval (f₀ n) (altRadius n)) polyHooleyDelta).re := by
    rw [hrad, (re_im_meanValue _ _).1, hshort_card]
    have hpt_f0 : ((k / 2 + 1 : ℕ) ^ 2 : ℝ) ≤ (polyHooleyDelta (f₀ n)).re :=
      hf₀_n ▸ sq_div_four_le_polyHooleyDelta_zmod_three (by omega)
    have hsum_ge : (polyHooleyDelta (f₀ n)).re ≤
        ∑ f ∈ shortInterval (f₀ n) 0, (polyHooleyDelta f).re :=
      Finset.single_le_sum (f := fun f ↦ (polyHooleyDelta f).re)
        (fun f _ ↦ zero_le_one.trans (one_le_re_polyHooleyDelta f))
        (mem_shortInterval.mpr (by simp))
    have hk_half : (k : ℝ) / 2 ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
      have hcast : (k : ℝ) ≤ ((2 * (k / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hcast ⊢; linarith
    have hsq_half : (k : ℝ) ^ 2 / 4 ≤ ((k / 2 + 1 : ℕ) ^ 2 : ℝ) := by
      have := pow_le_pow_left₀ (by positivity) hk_half 2
      push_cast at this ⊢; linarith
    linarith
  have hrhs_re : (meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta).re ≤ 3 * (k : ℝ) + 1 := by
    have h := re_meanValue_monicOfDeg_polyHooleyDelta_le (ZMod 3) n
    have hn_cast : (n : ℝ) = 3 * (k : ℝ) := by dsimp [n]; push_cast; ring
    linarith
  have hrhs_nonneg : 0 ≤ (meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta).re :=
    zero_le_one.trans (one_le_re_meanValue_monicOfDeg_polyHooleyDelta (ZMod 3) n)
  have hrhs_norm : ‖meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta‖ =
      (meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta).re := by
    have hz : meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta =
        Complex.ofReal (meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta).re :=
      Complex.ext rfl (by simp)
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg, Complex.ofReal_re]
  have hdiff_ge : (meanValue (shortInterval (f₀ n) (altRadius n)) polyHooleyDelta).re -
      (meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta).re ≤
      ‖meanValue (shortInterval (f₀ n) (altRadius n)) polyHooleyDelta -
        meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta‖ := by
    rw [← Complex.sub_re]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hbound := hN n hnN
  change ‖meanValue (shortInterval (f₀ n) (altRadius n)) polyHooleyDelta -
    meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta‖ ≤
      (1 / 2 : ℝ) * ‖meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta‖ at hbound
  rw [hrhs_norm] at hbound
  have hk_real : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk80
  nlinarith

end LimsupCounterexamples

end Papers.arxiv_1810_00483

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_1804_09847.ModelLogMGF

/-!
# Function Field Preliminaries, Explicit Truncation, Mertens, GRH Bounds, and Orthogonality

Formalizes Section 2 of Lumley (arXiv:1804.09847):

1. **Prime sums and PNT (`Lemma 2.1`)**: `PiPoly_asymp_effective` and `PiPoly_isBigO`
   for $\Pi_q(M) = \zeta_{\mathbb{A}}(2)\frac{q^M}{M}(1 + O(\log M / M))$.
2. **Explicit $L$-function truncation (`Lemma 2.2`)**: `dirichletL_truncation_edge`
   proving that for $\mathrm{Re}(s) = 1$, $\chi \neq 1$, $\deg F \ge 1$, and $M \ge 1$,
   there exists $w \in \mathbb{C}$ with $\exp(w) = L(s, \chi) \prod_{\deg P \le M}
   (1 - \chi(P)/|P|^s)$ and $\|w\| \le 16\,\deg F\,\frac{q^{-M/2}}{M}$.
3. **Refined Mertens (`Lemma 2.3`)**: `mertens_poly_effective` from
   `PaperLib.NumberTheory.FunctionField.PolyPrimeSums`.
4. **Unconditional Weil-RH bounds (`Proposition 1.4`)**: `dirichletL_re_one_bounds`
   for $\frac{\zeta_{\mathbb{A}}(2)}{2 e^{\gamma}} (\log_2 |F| + C)^{-1} \le \|L(s, \chi)\| \le
   2 e^{\gamma} \log_2 |F| + C$ on $\mathrm{Re}(s) = 1$.
5. **Ensemble orthogonality (`Lemma 2.4`)**: `orthogonality_isSquare` and
   `orthogonality_not_isSquare`.

## Source correspondence

* Section 2.1 (`Eq. (2.1)`, `Eq. (2.2)`, `Eq. (2.3)`, `Eq. (2.5)`):
  re-exported and bridged from `PolyPrimeSums` and `PolyDirichletL`.
* Section 2.2 (`Lemma 2.1`, `Lemma 2.2`, `Lemma 2.3`):
  `PiPoly_asymp_effective`, `dirichletL_truncation_edge`, `mertens_poly_effective`.
* Section 2.3 (`Proposition 1.4`): `dirichletL_re_one_bounds`.
* Section 2.4 (`Lemma 2.4`): `orthogonality_isSquare`,
  `orthogonality_not_isSquare`.

## Implementation notes

* `Lemma 2.4`(1) omits the $\prod_{P \mid f} (1 - |P|^{-1/2})^{-1}$ dependence on
  $f$ in its uniform $O(\sqrt{|\mathcal{H}_n|})$ error term; we formalize the sharp explicit bound
  from `PolyQuadEnsemble`.
-/

public section

namespace Papers.arxiv_1804_09847

open Filter Asymptotics Polynomial Complex
open scoped BigOperators Topology

/-! ### 1. Prime Sums (`Lemma 2.1`) and Mertens (`Lemma 2.3`) -/

section PrimeAndMertens

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- Effective cumulative prime-polynomial estimate (`Lemma 2.1`,
`Eq. (2.7)`):
for all `M ≥ 2`, `|(PiPoly Fq M : ℝ) / (ζ_A(2) * q^M / M) - 1| ≤ 86 * (Real.log M / M)`. -/
theorem PiPoly_asymp_effective {M : ℕ} (hM : 2 ≤ M) :
    |(PiPoly Fq M : ℝ) / (zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ M / (M : ℝ)) - 1| ≤
      86 * (Real.log (M : ℝ) / (M : ℝ)) :=
  abs_PiPoly_div_main_sub_one_le_log hM

/-- Asymptotic form of `Lemma 2.1`:
`Π_q(M) / (ζ_A(2) q^M / M) - 1 = O(log M / M)`. -/
theorem PiPoly_isBigO :
    (fun M : ℕ => (PiPoly Fq M : ℝ) /
        (zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ M / (M : ℝ)) - 1) =O[atTop]
      (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) :=
  isBigO_PiPoly_div_main_sub_one

/-- Refined Mertens estimate (`Lemma 2.3`): for every `M ≥ 1`,
`|-∑_{1 ≤ deg P ≤ M} log (1 - |P|⁻¹) - (log M + γ + 1 / (2 M))| ≤ 8 / M²`. -/
theorem mertens_poly_effective [DecidableEq Fq] {M : ℕ} (hM : 1 ≤ M) :
    |(-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
          Real.log (1 - (polyNorm P : ℝ)⁻¹)) -
        (Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (M : ℝ)))| ≤
      8 / (M : ℝ) ^ 2 :=
  abs_neg_sum_log_sub_mertens_le hM

end PrimeAndMertens

/-! ### 2. Explicit Truncation on `Re(s) = 1` (`Lemma 2.2`) -/

section TruncationEdge

private lemma log_one_sub_hasSum_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => -(z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) (Complex.log (1 - z)) := by
  have h := Complex.hasSum_taylorSeries_neg_log hz
  have hshift := (hasSum_nat_add_iff' 1).mpr h.neg
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, neg_zero, sub_zero,
    neg_neg] at hshift
  exact hshift

private lemma rpow_neg_half_geom_bound {q : ℝ} (hq : 2 ≤ q) :
    q ^ (-(1 / 2 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 3 := by
  have hq0 : 0 < q := by linarith
  have h2_le : q ^ (-(1 / 2 : ℝ)) ≤ 2 ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hq0.le, Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hq (by norm_num))
  have hsq2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_iff_one_lt_mul₀ (by positivity)]
    have hr_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have h9 : (3 / 4 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 9 / 8 := by rw [mul_pow, hr_sq]; norm_num
    by_contra! hle
    have hsq_le : (3 / 4 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    linarith
  have hq_lt : q ^ (-(1 / 2 : ℝ)) < 3 / 4 := h2_le.trans_lt hsq2
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  linarith

private lemma sum_properDivisors_mul_piPoly_le_two_mul_pow_half (Fq : Type*) [Field Fq] [Finite Fq]
    (k : ℕ) :
    ∑ d ∈ k.properDivisors, (d : ℝ) * (piPoly Fq d : ℝ) ≤
      2 * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hsplit : (k : ℝ) * (piPoly Fq k : ℝ) +
        ∑ d ∈ k.properDivisors, (d : ℝ) * (piPoly Fq d : ℝ) = (Nat.card Fq : ℝ) ^ k := by
      have hnat := sum_divisors_mul_piPoly (F := Fq) hk1
      rw [← Nat.insert_self_properDivisors hk0,
        Finset.sum_insert Nat.self_notMem_properDivisors] at hnat
      exact_mod_cast hnat
    have hpnt := abs_piPoly_sub_pow_div_le_sharp (F := Fq) hk1
    have hsub : (Nat.card Fq : ℝ) ^ k / (k : ℝ) - (piPoly Fq k : ℝ) ≤
        zetaPolyAtTwo Fq * ((Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ)) :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    have hmul := mul_le_mul_of_nonneg_left hsub hk_pos.le
    have hlhs : (k : ℝ) * ((Nat.card Fq : ℝ) ^ k / (k : ℝ) - (piPoly Fq k : ℝ)) =
        ∑ d ∈ k.properDivisors, (d : ℝ) * (piPoly Fq d : ℝ) := by
      rw [mul_sub, mul_div_cancel₀ _ hk_pos.ne']
      linarith
    have hrhs : (k : ℝ) * (zetaPolyAtTwo Fq * ((Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ))) =
        zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← mul_assoc, mul_comm (k : ℝ) (zetaPolyAtTwo Fq), mul_assoc,
        mul_div_cancel₀ _ hk_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (zetaPolyAtTwo_le_two Fq) (by positivity))

private lemma cexp_multiset_sum (M : Multiset ℂ) :
    Complex.exp M.sum = (M.map Complex.exp).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Complex.exp_add, ih]

private lemma hasSum_multiset {α : Type*} (S : Multiset α) (f : α → ℕ → ℂ) (g : α → ℂ)
    (h : ∀ a ∈ S, HasSum (f a) (g a)) :
    HasSum (fun k => (S.map fun a => f a k).sum) (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [hasSum_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

private lemma multiset_sum_neg_mul_div (S : Multiset ℂ) (k : ℕ) (u : ℂ) :
    -(S.map fun α => α ^ (k + 1)).sum * u ^ (k + 1) / ((k + 1 : ℕ) : ℂ) =
      (S.map fun α => -((α * u) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [← ih, mul_pow]
    ring

private lemma hasSum_logTrunc_of_re_one {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {F : Fq[X]} (hF0 : F ≠ 0) (χ : DirichletChar ℂ F) {s : ℂ} (hs : s.re = 1) (M : ℕ) :
    let u : ℂ := (Nat.card Fq : ℂ) ^ (-s)
    let truncSet := (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq)
    let logTrunc : ℂ := -∑ P ∈ truncSet, Complex.log (1 - dirichletEval χ P * u ^ P.natDegree)
    HasSum (fun k : ℕ =>
        (∑ d ∈ (k + 1).divisors.filter (· ≤ M), (d : ℂ) *
          ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d)) *
          u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) logTrunc := by
  intro u truncSet logTrunc
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  have hu_norm : ‖u‖ = q⁻¹ := by
    dsimp only [u]
    rw [show (Nat.card Fq : ℂ) = (q : ℂ) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, hs, Real.rpow_neg_one]
  have hP_hasSum : ∀ P ∈ truncSet, HasSum (fun k : ℕ =>
      if P.natDegree ∣ (k + 1) then
        ((P.natDegree : ℂ) * dirichletEval χ P ^ ((k + 1) / P.natDegree)) *
          u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
      else 0) (-Complex.log (1 - dirichletEval χ P * u ^ P.natDegree)) := fun P hP => by
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    have hdeg := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hPdeg1 : 1 ≤ P.natDegree := by omega
    have hz : ‖dirichletEval χ P * u ^ P.natDegree‖ < 1 := by
      rw [norm_mul, norm_pow, hu_norm]
      calc ‖dirichletEval χ P‖ * (q⁻¹) ^ P.natDegree
          ≤ 1 * (q⁻¹) ^ 1 := mul_le_mul (norm_dirichletEval_le_one hF0 χ P)
              (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
                hPdeg1) (by positivity) zero_le_one
        _ = q⁻¹ := by rw [one_mul, pow_one]
        _ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hs_m : HasSum (fun m : ℕ =>
        (dirichletEval χ P * u ^ P.natDegree) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
        (-Complex.log (1 - dirichletEval χ P * u ^ P.natDegree)) :=
      (log_one_sub_hasSum_of_norm_lt_one hz).neg.congr_fun fun m => by rw [neg_neg]
    let g : ℕ → ℕ := fun m => P.natDegree * (m + 1) - 1
    have hg_inj : Function.Injective g := fun m₁ m₂ heq => by
      dsimp only [g] at heq
      have h1 : 1 ≤ P.natDegree * (m₁ + 1) := by nlinarith
      have h2 : 1 ≤ P.natDegree * (m₂ + 1) := by nlinarith
      have hm : P.natDegree * (m₁ + 1) = P.natDegree * (m₂ + 1) := by omega
      have := mul_left_cancel₀ (by omega : P.natDegree ≠ 0) hm
      omega
    have hsupp : ∀ k ∉ Set.range g,
        (if P.natDegree ∣ (k + 1) then
          ((P.natDegree : ℂ) * dirichletEval χ P ^ ((k + 1) / P.natDegree)) *
            u ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) = 0 := fun k hk => by
      rw [ite_eq_right]; intro hdvd
      obtain ⟨q', hq'⟩ := hdvd
      have hq1 : 1 ≤ q' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq'
      exact hk ⟨q' - 1, by dsimp only [g]; rw [Nat.sub_add_cancel hq1, ← hq']; omega⟩
    rw [← hg_inj.hasSum_iff hsupp]
    refine hs_m.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    have hm1 : 1 ≤ P.natDegree * (m + 1) := by nlinarith
    have hgm : g m + 1 = P.natDegree * (m + 1) := by dsimp only [g]; omega
    have hdvd : P.natDegree ∣ (g m + 1) := ⟨m + 1, hgm⟩
    rw [ite_eq_left hdvd, hgm, Nat.mul_div_cancel_left _ hPdeg1]
    have hP0 : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_pow, ← pow_mul, mul_comm P.natDegree (m + 1)]
    push_cast; field_simp [hP0]
  have hsum := hasSum_sum hP_hasSum
  dsimp only [logTrunc]; rw [← Finset.sum_neg_distrib]
  refine hsum.congr_fun fun k => ?_
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (monicIrredPolysOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredPolysOfNatDegree.subset (Set.subset_univ _)
  rw [Finset.sum_biUnion hdisj]
  have hsplit_d : ∀ d ∈ Finset.Icc 1 M,
      (∑ P ∈ monicIrredPolysOfNatDegree Fq d,
        if P.natDegree ∣ (k + 1) then
          ((P.natDegree : ℂ) * dirichletEval χ P ^ ((k + 1) / P.natDegree)) *
            u ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) =
      if d ∣ (k + 1) then
        ((d : ℂ) * ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d)) *
          u ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0 := fun d _ => by
    by_cases hdvd : d ∣ (k + 1)
    · rw [ite_eq_left hdvd, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hPd := ((mem_monicIrredPolysOfNatDegree d).mp hP).2.2
      rw [hPd, ite_eq_left hdvd]
    · rw [ite_eq_right hdvd]
      refine Finset.sum_eq_zero fun P hP => ?_
      have hPd := ((mem_monicIrredPolysOfNatDegree d).mp hP).2.2
      rw [hPd, ite_eq_right hdvd]
  rw [Finset.sum_congr rfl hsplit_d, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 M).filter (· ∣ (k + 1)) = (k + 1).divisors.filter (· ≤ M) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨⟨_, hdM⟩, hdvd⟩ => ⟨⟨hdvd, Nat.succ_ne_zero k⟩, hdM⟩,
      fun ⟨⟨hdvd, _⟩, hdM⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos k), hdM⟩, hdvd⟩⟩
  rw [hfilt, Finset.sum_mul, Finset.sum_div]

/-- **Explicit Truncation Lemma (`Lemma 2.2`)**:
for `F : Fq[X]` with `1 ≤ F.natDegree`, nontrivial `χ : DirichletChar ℂ F`, `s : ℂ` with
`s.re = 1`, and `M ≥ 1`, there exists `w : ℂ` with
`exp w = L(s, χ) * ∏_{1 ≤ deg P ≤ M} (1 - χ(P)/|P|^s)` and
`‖w‖ ≤ 16 * (F.natDegree : ℝ) * (q ^ (-(M : ℝ) / 2) / M)`. -/
theorem dirichletL_truncation_edge {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {F : Fq[X]} (hF : 1 ≤ F.natDegree) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1)
    {s : ℂ} (hs : s.re = 1) {M : ℕ} (hM : 1 ≤ M) :
    ∃ w : ℂ,
      Complex.exp w = dirichletL χ s *
        ∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - dirichletEval χ P / (polyNorm P : ℂ) ^ s) ∧
      ‖w‖ ≤ 16 * (F.natDegree : ℝ) * ((Nat.card Fq : ℝ) ^ (-((M : ℝ) / 2)) / (M : ℝ)) := by
  have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  let u : ℂ := (Nat.card Fq : ℂ) ^ (-s)
  have hu_norm : ‖u‖ = q⁻¹ := by
    dsimp only [u]
    rw [show (Nat.card Fq : ℂ) = (q : ℂ) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, hs, Real.rpow_neg_one]
  set S := (dirichletLRecipPoly χ).roots
  have hS_norm : ∀ α ∈ S, ‖α * u‖ ≤ q ^ (-(1 / 2 : ℝ)) := fun α hα => by
    rw [norm_mul, hu_norm]
    have hq_half : Real.sqrt q * q⁻¹ = q ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hq0]; congr 1; norm_num
    rcases norm_root_dirichletLRecipPoly_eq_one_or_sqrt hF hχ hα with h1 | hsq
    · rw [h1, one_mul, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    · rw [hsq, hq_half]
  have hq_inv_half_lt : q ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg hq0.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by linarith) (by norm_num))
  have hL_eq : dirichletL χ s = (S.map fun α => 1 - α * u).prod := by
    rw [dirichletL_eq_eval hF0 hχ s, dirichletCharLPoly_eq_prod_roots hF χ, eval_multiset_prod]
    congr 1; rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => by simp [u]
  let logL : ℂ := (S.map fun α => Complex.log (1 - α * u)).sum
  have hexp_logL : Complex.exp logL = dirichletL χ s := by
    rw [hL_eq, cexp_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α hα => Complex.exp_log fun h0 => ?_)
    have h1 : ‖α * u‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith [hS_norm α hα, hq_inv_half_lt]
  have hlogL_series : HasSum (fun k : ℕ =>
      (dirichletWeightedPrimeSum χ (k + 1) * u ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)) logL := by
    have hterm : ∀ α ∈ S, HasSum (fun k : ℕ => -((α * u) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)))
        (Complex.log (1 - α * u)) := fun α hα =>
      log_one_sub_hasSum_of_norm_lt_one ((hS_norm α hα).trans_lt hq_inv_half_lt)
    refine (hasSum_multiset S
      (fun α k => -((α * u) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) _ hterm).congr_fun fun k => ?_
    rw [dirichletWeightedPrimeSum_eq_neg_sum_roots hF hχ (Nat.succ_pos k)]
    exact multiset_sum_neg_mul_div S k u
  let truncSet := (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq)
  let logTrunc : ℂ := -∑ P ∈ truncSet, Complex.log (1 - dirichletEval χ P * u ^ P.natDegree)
  have hexp_trunc : Complex.exp (-logTrunc) =
      ∏ P ∈ truncSet, (1 - dirichletEval χ P / (polyNorm P : ℂ) ^ s) := by
    dsimp only [logTrunc]; rw [neg_neg, Complex.exp_sum]
    refine Finset.prod_congr rfl fun P hP => ?_
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPm, -, hdeg⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hpu : (polyNorm P : ℂ) ^ (-s) = u ^ P.natDegree := by
      have harg : ((Nat.card Fq : ℂ)).arg = 0 := by
        rw [show (Nat.card Fq : ℂ) = (q : ℂ) from rfl]
        exact Complex.arg_ofReal_of_nonneg hq0.le
      dsimp only [u]
      rw [hPm.polyNorm, Nat.cast_pow,
        ← Complex.cpow_nat_mul' (by rw [harg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
          (by rw [harg, mul_zero]; exact Real.pi_pos.le),
        Complex.cpow_nat_mul]
    have hne : 1 - dirichletEval χ P * u ^ P.natDegree ≠ 0 := by
      intro h0
      have h1 : ‖dirichletEval χ P * u ^ P.natDegree‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      have hle : ‖dirichletEval χ P * u ^ P.natDegree‖ ≤ q⁻¹ := by
        rw [norm_mul, norm_pow, hu_norm]
        calc ‖dirichletEval χ P‖ * (q⁻¹) ^ P.natDegree
            ≤ 1 * (q⁻¹) ^ 1 := mul_le_mul (norm_dirichletEval_le_one hF0 χ P)
                (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
                  (by omega)) (by positivity) zero_le_one
          _ = q⁻¹ := by rw [one_mul, pow_one]
      linarith [show q⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by linarith)]
    rw [Complex.exp_log hne, ← hpu, Complex.cpow_neg, div_eq_mul_inv]
  have hlogTrunc_series := hasSum_logTrunc_of_re_one hF0 χ hs M
  let diff : ℕ → ℂ := fun k =>
    (∑ d ∈ (k + 1).divisors.filter (M < ·), (d : ℂ) *
      ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d)) *
      u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
  have hdiff_hasSum : HasSum diff (logL - logTrunc) := by
    refine (hlogL_series.sub hlogTrunc_series).congr_fun fun k => ?_
    rw [dirichletWeightedPrimeSum_def]
    have hpart := (Finset.sum_filter_add_sum_filter_not (k + 1).divisors (· ≤ M)
      (fun d => (d : ℂ) *
        ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d))).symm
    have hnot : (k + 1).divisors.filter (fun d => ¬ d ≤ M) =
        (k + 1).divisors.filter (M < ·) := by
      ext d; simp only [Finset.mem_filter, not_le]
    rw [hnot] at hpart
    dsimp only [diff]; rw [hpart]; ring
  let pterm : ℕ → ℂ := fun k =>
    if M < k + 1 then u ^ (k + 1) * ∑ P ∈ monicIrredPolysOfNatDegree Fq (k + 1), dirichletEval χ P
    else 0
  let hterm : ℕ → ℂ := fun k =>
    (∑ d ∈ (k + 1).properDivisors.filter (M < ·), (d : ℂ) *
      ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d)) *
      u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
  have hdiff_eq : ∀ k : ℕ, diff k = pterm k + hterm k := fun k => by
    dsimp only [diff, pterm, hterm]
    have hmem : k + 1 ∈ (k + 1).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero k⟩
    have herase : ((k + 1).divisors.filter (M < ·)).erase (k + 1) =
        (k + 1).properDivisors.filter (M < ·) := by
      ext d; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors,
        Nat.mem_properDivisors]
      exact ⟨fun ⟨hne, ⟨hd, _⟩, hM'⟩ => ⟨⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos k) hd)
        hne⟩, hM'⟩, fun ⟨⟨hd, hlt⟩, hM'⟩ => ⟨hlt.ne, ⟨hd, Nat.succ_ne_zero k⟩, hM'⟩⟩
    by_cases hk : M < k + 1
    · rw [ite_eq_left hk]
      have hfmem : k + 1 ∈ (k + 1).divisors.filter (M < ·) := Finset.mem_filter.mpr ⟨hmem, hk⟩
      rw [← Finset.add_sum_erase _ _ hfmem, herase, Nat.div_self (Nat.succ_pos k)]
      simp only [pow_one]
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast; field_simp [hk0]
    · rw [ite_eq_right hk]
      have hfnot : (k + 1).divisors.filter (M < ·) = (k + 1).properDivisors.filter (M < ·) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_properDivisors]
        exact ⟨fun ⟨⟨hd, _⟩, hM'⟩ => ⟨⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos k) hd)
          (fun heq => hk (heq ▸ hM'))⟩, hM'⟩,
          fun ⟨⟨hd, _⟩, hM'⟩ => ⟨⟨hd, Nat.succ_ne_zero k⟩, hM'⟩⟩
      rw [hfnot, zero_add]
  have hp_bd : ∀ k : ℕ, ‖pterm k‖ ≤
      2 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) * (q ^ (-(1 / 2 : ℝ))) ^ (k - M) :=
    fun k => by
      dsimp only [pterm]; split_ifs with hk
      · have hnorm := norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_two_mul hF hχ
          (Nat.succ_pos k)
        have h1 : (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk.le
        have hqpow : q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) =
            q ^ (-((M : ℝ) / 2)) * (q ^ (-(1 / 2 : ℝ))) ^ (k + 1 - M) := by
          rw [← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hq0.le,
            ← Real.rpow_add hq0]
          congr 1; have : ((k + 1 - M : ℕ) : ℝ) = (k + 1 : ℝ) - M := by
            exact_mod_cast Nat.cast_sub hk.le
          rw [this]; push_cast; ring
        have hpow_le : (q ^ (-(1 / 2 : ℝ))) ^ (k + 1 - M) ≤ (q ^ (-(1 / 2 : ℝ))) ^ (k - M) := by
          refine pow_le_pow_of_le_one (by positivity) hq_inv_half_lt.le ?_
          omega
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hq_split : q⁻¹ ^ (k + 1) * q ^ (((k + 1 : ℕ) : ℝ) / 2) =
            q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast q⁻¹, Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le,
            ← Real.rpow_add hq0]
          congr 1; ring
        rw [norm_mul, norm_pow, hu_norm]
        calc q⁻¹ ^ (k + 1) * ‖∑ P ∈ monicIrredPolysOfNatDegree Fq (k + 1), dirichletEval χ P‖
            ≤ q⁻¹ ^ (k + 1) *
                (2 * (F.natDegree : ℝ) * (q ^ (((k + 1 : ℕ) : ℝ) / 2) / ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = 2 * (F.natDegree : ℝ) * (q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) / ((k + 1 : ℕ) : ℝ)) := by
              rw [← hq_split]; ring
          _ ≤ 2 * (F.natDegree : ℝ) * (q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) / (M : ℝ)) := by
              gcongr
          _ = 2 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) *
                (q ^ (-(1 / 2 : ℝ))) ^ (k + 1 - M) := by rw [hqpow]; ring
          _ ≤ 2 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) *
                (q ^ (-(1 / 2 : ℝ))) ^ (k - M) := by gcongr
      · rw [norm_zero]; positivity
  have hh_bd : ∀ k : ℕ, ‖hterm k‖ ≤
      (2 / (M : ℝ)) * q ^ (-((M : ℝ) / 2)) * (q ^ (-(1 / 2 : ℝ))) ^ (k - M) := fun k => by
    dsimp only [hterm]
    by_cases hk : 2 * (M + 1) ≤ k + 1
    · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hsum_le : ‖∑ d ∈ (k + 1).properDivisors.filter (M < ·), (d : ℂ) *
            ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d)‖ ≤
          2 * q ^ (((k + 1 : ℕ) : ℝ) / 2) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ d ∈ (k + 1).properDivisors.filter (M < ·),
                ‖(d : ℂ) * ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ ((k + 1) / d)‖
            ≤ ∑ d ∈ (k + 1).properDivisors, (d : ℝ) * (piPoly Fq d : ℝ) := by
              refine (Finset.sum_le_sum fun d _ => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity))
              rw [norm_mul, Complex.norm_natCast]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              refine (norm_sum_le _ _).trans ?_
              calc ∑ P ∈ monicIrredPolysOfNatDegree Fq d, ‖dirichletEval χ P ^ ((k + 1) / d)‖
                  ≤ ∑ _P ∈ monicIrredPolysOfNatDegree Fq d, (1 : ℝ) :=
                    Finset.sum_le_sum fun P _ => by
                      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
                        (norm_dirichletEval_le_one hF0 χ P)
                _ = (piPoly Fq d : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one, piPoly_def]
          _ ≤ 2 * q ^ (((k + 1 : ℕ) : ℝ) / 2) :=
              sum_properDivisors_mul_piPoly_le_two_mul_pow_half Fq (k + 1)
      have hq_split : q⁻¹ ^ (k + 1) * q ^ (((k + 1 : ℕ) : ℝ) / 2) =
          q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
        rw [← Real.rpow_natCast q⁻¹, Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le,
          ← Real.rpow_add hq0]
        congr 1; ring
      have hqpow : q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) =
          q ^ (-((M : ℝ) / 2)) * (q ^ (-(1 / 2 : ℝ))) ^ (k + 1 - M) := by
        rw [← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hq0.le,
          ← Real.rpow_add hq0]
        congr 1; have : ((k + 1 - M : ℕ) : ℝ) = (k + 1 : ℝ) - M := by
          exact_mod_cast Nat.cast_sub (by omega : M ≤ k + 1)
        rw [this]; push_cast; ring
      have hpow_le : (q ^ (-(1 / 2 : ℝ))) ^ (k + 1 - M) ≤ (q ^ (-(1 / 2 : ℝ))) ^ (k - M) :=
        pow_le_pow_of_le_one (by positivity) hq_inv_half_lt.le (by omega)
      have hk_ge_M : (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ k + 1)
      rw [norm_div, norm_mul, norm_pow, hu_norm, Complex.norm_natCast]
      calc (‖∑ d ∈ (k + 1).properDivisors.filter (M < ·), _‖ * q⁻¹ ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)
          ≤ ((2 * q ^ (((k + 1 : ℕ) : ℝ) / 2)) * q⁻¹ ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by gcongr
        _ = (2 / ((k + 1 : ℕ) : ℝ)) * q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
            rw [mul_assoc, mul_comm (q ^ (((k + 1 : ℕ) : ℝ) / 2)), hq_split]; ring
        _ ≤ (2 / (M : ℝ)) * q ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by gcongr
        _ = (2 / (M : ℝ)) * q ^ (-((M : ℝ) / 2)) * (q ^ (-(1 / 2 : ℝ))) ^ (k + 1 - M) := by
            rw [hqpow]; ring
        _ ≤ (2 / (M : ℝ)) * q ^ (-((M : ℝ) / 2)) * (q ^ (-(1 / 2 : ℝ))) ^ (k - M) := by gcongr
    · have hzero : (k + 1).properDivisors.filter (M < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd).1
        have hM' := (Finset.mem_filter.mp hd).2
        obtain ⟨m, hm⟩ := hdvd
        have hm2 : 2 ≤ m := by
          rcases m with _ | _ | m'
          · simp at hm
          · simp [hm] at hlt
          · omega
        have : 2 * (M + 1) ≤ k + 1 := by
          rw [hm]; exact Nat.mul_le_mul hm2 hM' |>.trans_eq (mul_comm _ _)
        omega
      rw [hzero, Finset.sum_empty, zero_mul, zero_div, norm_zero]
      positivity
  let C0 : ℝ := (2 * (F.natDegree : ℝ) + 2) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ))
  have hdiff_bd : ∀ k : ℕ, ‖diff k‖ ≤ C0 * (q ^ (-(1 / 2 : ℝ))) ^ (k - M) := fun k => by
    rw [hdiff_eq k]
    calc ‖pterm k + hterm k‖ ≤ ‖pterm k‖ + ‖hterm k‖ := norm_add_le _ _
      _ ≤ 2 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) *
              (q ^ (-(1 / 2 : ℝ))) ^ (k - M) +
            (2 / (M : ℝ)) * q ^ (-((M : ℝ) / 2)) * (q ^ (-(1 / 2 : ℝ))) ^ (k - M) :=
          add_le_add (hp_bd k) (hh_bd k)
      _ = C0 * (q ^ (-(1 / 2 : ℝ))) ^ (k - M) := by dsimp only [C0]; ring
  have hdiff_zero : ∀ k ∈ Finset.range M, diff k = 0 := fun k hk => by
    have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
    have hfilt : (k + 1).divisors.filter (M < ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
      have hd_dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hd_le := Nat.le_of_dvd (Nat.succ_pos k) hd_dvd
      have hM' := (Finset.mem_filter.mp hd).2
      omega
    dsimp only [diff]; rw [hfilt, Finset.sum_empty, zero_mul, zero_div]
  have hs_geom : Summable (fun j : ℕ => C0 * (q ^ (-(1 / 2 : ℝ))) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hq_inv_half_lt).mul_left C0
  have hdiff_shift : HasSum (fun j : ℕ => diff (j + M)) (logL - logTrunc) := by
    have hs := (hasSum_nat_add_iff' M).mpr hdiff_hasSum
    rw [Finset.sum_eq_zero hdiff_zero, sub_zero] at hs
    exact hs
  have hs_diff_norm : Summable (fun j : ℕ => ‖diff (j + M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by simpa [Nat.add_sub_cancel] using hdiff_bd (j + M)) hs_geom
  have hgeom_sum : ∑' j : ℕ, C0 * (q ^ (-(1 / 2 : ℝ))) ^ j ≤
      4 * C0 := by
    have hq_inv : (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
      have h1 : q ^ (-(1 / 2 : ℝ)) ≤ 2 ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hq0.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) hq2 (by norm_num))
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith [show ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num,
          Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq_inv_half_lt, mul_comm]
    exact mul_le_mul_of_nonneg_right hq_inv (by dsimp only [C0]; positivity)
  have hF1 : (1 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hF
  have hC0_le : 4 * C0 ≤ 16 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) := by
    dsimp only [C0]
    have hnn : 0 ≤ q ^ (-((M : ℝ) / 2)) / (M : ℝ) := by positivity
    calc 4 * ((2 * (F.natDegree : ℝ) + 2) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)))
        ≤ 4 * ((2 * (F.natDegree : ℝ) + 2 * (F.natDegree : ℝ)) *
            (q ^ (-((M : ℝ) / 2)) / (M : ℝ))) := by gcongr; linarith
      _ = 16 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) := by ring
  refine ⟨logL - logTrunc, ?_, ?_⟩
  · rw [sub_eq_add_neg, Complex.exp_add, hexp_logL, hexp_trunc]
  · rw [← hdiff_shift.tsum_eq]
    calc ‖∑' j : ℕ, diff (j + M)‖
        ≤ ∑' j : ℕ, ‖diff (j + M)‖ := norm_tsum_le_tsum_norm hs_diff_norm
      _ ≤ ∑' j : ℕ, C0 * (q ^ (-(1 / 2 : ℝ))) ^ j :=
          hs_diff_norm.tsum_le_tsum
            (fun j => by simpa [Nat.add_sub_cancel] using hdiff_bd (j + M)) hs_geom
      _ ≤ 4 * C0 := hgeom_sum
      _ ≤ 16 * (F.natDegree : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) := hC0_le

end TruncationEdge

/-! ### 3. Unconditional Weil-RH Bounds on `Re(s) = 1` (`Proposition 1.4`) -/

section GRHBounds

private lemma prod_inv_one_sub_inv_sq_ge (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq]
    (M : ℕ) :
    zetaPolyAtTwo Fq * Real.exp (-4 * (Nat.card Fq : ℝ) ^ (-(M : ℝ))) ≤
      ∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hdisj : (Set.univ : Set ℕ).PairwiseDisjoint (monicIrredPolysOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredPolysOfNatDegree
  have hN_le : ∀ N : ℕ, M ≤ N →
      (∏ P ∈ (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹) ≤
        (∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹) *
          Real.exp (4 * q ^ (-(M : ℝ))) := fun N hMN => by
    let S_N := (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq)
    have hsplit_prod : ∏ P ∈ S_N, (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ =
        (∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹) *
          ∏ P ∈ (Finset.Icc (M + 1) N).biUnion (monicIrredPolysOfNatDegree Fq),
            (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ := by
      have hdisj_P : Disjoint ((Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq))
          ((Finset.Icc (M + 1) N).biUnion (monicIrredPolysOfNatDegree Fq)) := by
        refine Finset.disjoint_left.mpr fun P h1 h2 => ?_
        obtain ⟨d₁, hd₁, hPd₁⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨d₂, hd₂, hPd₂⟩ := Finset.mem_biUnion.mp h2
        have hdeg₁ := ((mem_monicIrredPolysOfNatDegree d₁).mp hPd₁).2.2
        have hdeg₂ := ((mem_monicIrredPolysOfNatDegree d₂).mp hPd₂).2.2
        have hI₁ := Finset.mem_Icc.mp hd₁
        have hI₂ := Finset.mem_Icc.mp hd₂
        omega
      have hS_union : S_N = (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq) ∪
          (Finset.Icc (M + 1) N).biUnion (monicIrredPolysOfNatDegree Fq) := by
        ext P
        simp only [S_N, Finset.mem_biUnion, Finset.mem_union, Finset.mem_Icc]
        constructor
        · rintro ⟨d, ⟨hd1, hdN⟩, hPd⟩
          by_cases hdM : d ≤ M
          · exact Or.inl ⟨d, ⟨hd1, hdM⟩, hPd⟩
          · exact Or.inr ⟨d, ⟨by omega, hdN⟩, hPd⟩
        · rintro (⟨d, ⟨hd1, hdM⟩, hPd⟩ | ⟨d, ⟨hdM, hdN⟩, hPd⟩)
          · exact ⟨d, ⟨hd1, hdM.trans hMN⟩, hPd⟩
          · exact ⟨d, ⟨by omega, hdN⟩, hPd⟩
      rw [hS_union, Finset.prod_union hdisj_P]
    have htail_le : ∏ P ∈ (Finset.Icc (M + 1) N).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ ≤ Real.exp (4 * q ^ (-(M : ℝ))) := by
      have hterm_exp : ∀ P ∈ (Finset.Icc (M + 1) N).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ ≤ Real.exp (2 * (polyNorm P : ℝ)⁻¹ ^ 2) := fun P hP => by
        obtain ⟨d, _, hPd⟩ := Finset.mem_biUnion.mp hP
        have hPi := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.1
        have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
          exact_mod_cast two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
        have hx : (polyNorm P : ℝ)⁻¹ ^ 2 ≤ 1 / 4 := by
          have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith)
          nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ (polyNorm P : ℝ))]
        have h1x : 0 < 1 - (polyNorm P : ℝ)⁻¹ ^ 2 := by linarith
        calc (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ ≤ 1 + 2 * (polyNorm P : ℝ)⁻¹ ^ 2 := by
              rw [inv_le_iff_one_le_mul₀ h1x]
              nlinarith [show 0 ≤ (polyNorm P : ℝ)⁻¹ ^ 2 * (1 - 2 * (polyNorm P : ℝ)⁻¹ ^ 2) by
                nlinarith]
          _ ≤ Real.exp (2 * (polyNorm P : ℝ)⁻¹ ^ 2) := by
              linarith [Real.add_one_le_exp (2 * (polyNorm P : ℝ)⁻¹ ^ 2)]
      have hnn_P : ∀ P ∈ (Finset.Icc (M + 1) N).biUnion (monicIrredPolysOfNatDegree Fq),
          0 ≤ (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ := fun P hP => by
        obtain ⟨d, _, hPd⟩ := Finset.mem_biUnion.mp hP
        have hPi := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.1
        have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
          exact_mod_cast two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
        have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 :=
          inv_le_of_inv_le₀ (by norm_num) (by linarith)
        have : (polyNorm P : ℝ)⁻¹ ^ 2 ≤ 1 / 4 := by
          nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ (polyNorm P : ℝ))]
        exact inv_nonneg.mpr (by linarith)
      refine (Finset.prod_le_prod₀ hnn_P hterm_exp).trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      rw [← Finset.mul_sum, Finset.sum_biUnion (fun d₁ _ d₂ _ hne => hdisj trivial trivial hne)]
      have hsum_d : ∑ d ∈ Finset.Icc (M + 1) N,
            ∑ P ∈ monicIrredPolysOfNatDegree Fq d, (polyNorm P : ℝ)⁻¹ ^ 2 ≤
          2 * q ^ (-(M : ℝ)) := by
        have hsingle_d : ∀ d ∈ Finset.Icc (M + 1) N,
            ∑ P ∈ monicIrredPolysOfNatDegree Fq d, (polyNorm P : ℝ)⁻¹ ^ 2 ≤ (q⁻¹) ^ d :=
          fun d hd => by
            have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
            have hterm : ∀ P ∈ monicIrredPolysOfNatDegree Fq d,
                (polyNorm P : ℝ)⁻¹ ^ 2 = (q ^ d)⁻¹ ^ 2 := fun P hP => by
              obtain ⟨hPm, _, hPd⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP
              rw [hPm.polyNorm, hPd, Nat.cast_pow]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← piPoly_def]
            have hpi : (piPoly Fq d : ℝ) ≤ q ^ d := by
              have h1 : (piPoly Fq d : ℝ) ≤ (d : ℝ) * (piPoly Fq d : ℝ) :=
                le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd1)
              have h2 : ((d * piPoly Fq d : ℕ) : ℝ) ≤ ((Nat.card Fq ^ d : ℕ) : ℝ) :=
                Nat.cast_le.mpr (nat_mul_piPoly_le (F := Fq) hd1)
              push_cast at h2
              exact h1.trans h2
            have hqd : q ^ d ≠ 0 := by positivity
            calc (piPoly Fq d : ℝ) * (q ^ d)⁻¹ ^ 2 ≤ q ^ d * (q ^ d)⁻¹ ^ 2 := by gcongr
              _ = (q⁻¹) ^ d := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hqd, one_mul, inv_pow]
        refine (Finset.sum_le_sum hsingle_d).trans ?_
        have hsub_sum : ∑ d ∈ Finset.Icc (M + 1) N, (q⁻¹) ^ d ≤
            q ^ (-(M : ℝ)) * (q⁻¹ * (1 - q⁻¹)⁻¹) := by
          have hinv1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          have hbij : ∑ d ∈ Finset.Icc (M + 1) N, (q⁻¹) ^ d =
              ∑ j ∈ Finset.range (N - M), (q ^ M)⁻¹ * q⁻¹ * (q⁻¹) ^ j := by
            by_cases hMN' : M + 1 ≤ N
            · refine Finset.sum_bij (fun d _ => d - (M + 1))
                (fun d hd => Finset.mem_range.mpr (by
                  have := Finset.mem_Icc.mp hd; omega))
                (fun d₁ hd₁ d₂ hd₂ h => by
                  have h1 := Finset.mem_Icc.mp hd₁
                  have h2 := Finset.mem_Icc.mp hd₂
                  omega)
                (fun j hj => ⟨j + M + 1, Finset.mem_Icc.mpr ⟨by omega, by
                  have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                (fun d hd => by
                  have h1 := Finset.mem_Icc.mp hd
                  conv_lhs =>
                    rw [show d = (M + 1) + (d - (M + 1)) by omega, pow_add, pow_succ, inv_pow])
            · have hI : Finset.Icc (M + 1) N = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
                have := Finset.mem_Icc.mp hd; omega
              have hR : N - M = 0 := by omega
              rw [hI, hR, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
          rw [hbij]
          have hts := sum_le_hasSum (Finset.range (N - M)) (fun _ _ => by positivity)
            ((hasSum_geometric_of_lt_one (by positivity) hinv1).mul_left ((q ^ M)⁻¹ * q⁻¹))
          refine hts.trans_eq ?_
          rw [← Real.rpow_natCast q, ← Real.rpow_neg (by linarith : 0 ≤ q)]; ring
        have hqinv_le2 : q⁻¹ * (1 - q⁻¹)⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))]
          have : q⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        calc ∑ d ∈ Finset.Icc (M + 1) N, (q⁻¹) ^ d
            ≤ q ^ (-(M : ℝ)) * (q⁻¹ * (1 - q⁻¹)⁻¹) := hsub_sum
          _ ≤ q ^ (-(M : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hqinv_le2 (Real.rpow_nonneg (by linarith) _)
          _ = 2 * q ^ (-(M : ℝ)) := mul_comm _ _
      linarith
    rw [hsplit_prod]
    exact mul_le_mul_of_nonneg_left htail_le (Finset.prod_nonneg fun P hP => by
      obtain ⟨d, _, hPd⟩ := Finset.mem_biUnion.mp hP
      have hPi := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.1
      have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
        exact_mod_cast two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
      have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 :=
        inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have : (polyNorm P : ℝ)⁻¹ ^ 2 ≤ 1 / 4 := by
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ (polyNorm P : ℝ))]
      exact inv_nonneg.mpr (by linarith))
  have hlim : Tendsto (fun N : ℕ =>
      ∏ P ∈ (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹)
      atTop (𝓝 (zetaPolyAtTwo Fq)) := by
    have h0 : Tendsto (fun N : ℕ =>
        ∏ P ∈ monicIrredUpTo Fq N, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
        atTop (𝓝 (zetaPolyAtTwo Fq)) := by
      rw [← tprod_one_sub_inv_sq_eq_zetaPolyAtTwo (Fq := Fq)]
      exact (multipliable_inv_one_sub_inv_sq (Fq := Fq)).hasProd.comp tendsto_monicIrredUpTo
    refine h0.congr fun N => Finset.prod_bij (fun P _ => P.1)
      (fun P hP => Finset.mem_biUnion.mpr ⟨P.1.natDegree,
        Finset.mem_Icc.mpr ⟨P.2.2.natDegree_pos, (mem_monicIrredUpTo N).mp hP⟩,
        (mem_monicIrredPolysOfNatDegree _).mpr ⟨P.2.1, P.2.2, rfl⟩⟩)
      (fun P₁ _ P₂ _ h => Subtype.ext h)
      (fun P hP => by
        obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨hPm, hPi, hdeg⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
        exact ⟨⟨P, hPm, hPi⟩, (mem_monicIrredUpTo N).mpr (hdeg ▸ (Finset.mem_Icc.mp hd).2), rfl⟩)
      (fun _ _ => rfl)
  have hbd := le_of_tendsto hlim (eventually_atTop.mpr ⟨M, hN_le⟩)
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg,
    show -(4 * q ^ (-(M : ℝ))) = -4 * q ^ (-(M : ℝ)) by ring] at hbd
  exact hbd

private lemma dirichletL_re_one_step_bounds {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : 2 ≤ F.natDegree) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1)
    {s : ℂ} (hs : s.re = 1) {M : ℕ} (hM1 : 1 ≤ M) :
    ∃ w : ℂ,
      ‖w‖ ≤ 16 * (F.natDegree : ℝ) * ((Nat.card Fq : ℝ) ^ (-((M : ℝ) / 2)) / (M : ℝ)) ∧
      ‖dirichletL χ s‖ ≤
        Real.exp ‖w‖ *
          (Real.exp Real.eulerMascheroniConstant * (M : ℝ) *
            Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) ∧
      zetaPolyAtTwo Fq /
          (Real.exp (‖w‖ + 4 * (Nat.card Fq : ℝ) ^ (-(M : ℝ)) +
              1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) *
            (Real.exp Real.eulerMascheroniConstant * (M : ℝ))) ≤ ‖dirichletL χ s‖ := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hζ_pos : 0 < zetaPolyAtTwo Fq := zero_lt_one.trans (one_lt_zetaPolyAtTwo Fq)
  set eg : ℝ := Real.exp Real.eulerMascheroniConstant
  have heg_pos : 0 < eg := Real.exp_pos _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  obtain ⟨w, hw_exp, hw_bd⟩ := dirichletL_truncation_edge (Fq := Fq) (by omega) hχ hs hM1
  set Pprod := ∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
    (1 - dirichletEval χ P / (polyNorm P : ℂ) ^ s)
  have hPprod_ne : Pprod ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun P hP => sub_ne_zero.mpr (ne_of_apply_ne norm ?_)
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    have hdegP := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.2
    have hPm := ((mem_monicIrredPolysOfNatDegree d).mp hPd).1
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hnorm_p : ‖(polyNorm P : ℂ) ^ s‖ = (polyNorm P : ℝ) := by
      have hp0 : (0 : ℝ) < (polyNorm P : ℝ) := by
        exact_mod_cast polyNorm_pos_iff.mpr hPm.ne_zero
      rw [show (polyNorm P : ℂ) = ((polyNorm P : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hp0, hs, Real.rpow_one]
    have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
      exact_mod_cast two_le_polyNorm_of_natDegree_pos (by omega)
    rw [norm_div, hnorm_p, norm_one]
    have hle : ‖dirichletEval χ P‖ / (polyNorm P : ℝ) ≤ 1 / 2 :=
      div_le_div₀ zero_le_one (norm_dirichletEval_le_one (by intro h0; simp [h0] at hF) χ P)
        (by norm_num) hp2
    linarith
  have hL_eq_prod : dirichletL χ s = Complex.exp w * Pprod⁻¹ := by
    rw [hw_exp, mul_inv_cancel_right₀ hPprod_ne]
  have hnorm_exp : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
  have hnorm_exp_lo : Real.exp (-‖w‖) ≤ ‖Complex.exp w‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (neg_le.mp (by
      simpa using Complex.re_le_norm (-w)))
  have hPprod_inv_le : ‖Pprod⁻¹‖ ≤
      Real.exp (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
        Real.log (1 - (polyNorm P : ℝ)⁻¹)) := by
    rw [norm_inv, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    rw [Complex.norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun P hP => by positivity) fun P hP => ?_
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    have hPm := ((mem_monicIrredPolysOfNatDegree d).mp hPd).1
    have hdegP := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.2
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
      exact_mod_cast two_le_polyNorm_of_natDegree_pos (by omega)
    have hnorm_p : ‖(polyNorm P : ℂ) ^ s‖ = (polyNorm P : ℝ) := by
      have hp0 : (0 : ℝ) < (polyNorm P : ℝ) := by
        exact_mod_cast polyNorm_pos_iff.mpr hPm.ne_zero
      rw [show (polyNorm P : ℂ) = ((polyNorm P : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hp0, hs, Real.rpow_one]
    have hinv_le : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 :=
      inv_le_of_inv_le₀ (by norm_num) (by linarith)
    rw [Real.exp_log (by linarith)]
    calc 1 - (polyNorm P : ℝ)⁻¹
        ≤ 1 - ‖dirichletEval χ P‖ / (polyNorm P : ℝ) := by
          gcongr
          rw [div_le_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
          exact norm_dirichletEval_le_one (by intro h0; simp [h0] at hF) χ P
      _ = ‖(1 : ℂ)‖ - ‖dirichletEval χ P / (polyNorm P : ℂ) ^ s‖ := by
          rw [norm_one, norm_div, hnorm_p]
      _ ≤ ‖1 - dirichletEval χ P / (polyNorm P : ℂ) ^ s‖ := norm_sub_norm_le _ _
  have hmert := mertens_poly_effective (Fq := Fq) hM1
  have hsum_log_up :
      -∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
          Real.log (1 - (polyNorm P : ℝ)⁻¹) ≤
        Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2 := by
    linarith [(abs_sub_le_iff.mp hmert).1]
  have hprod_sq_ge := prod_inv_one_sub_inv_sq_ge Fq M
  have hPprod_inv_bd :
      ‖Pprod⁻¹‖ ≤ eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) := by
    calc ‖Pprod⁻¹‖
        ≤ Real.exp (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            Real.log (1 - (polyNorm P : ℝ)⁻¹)) := hPprod_inv_le
      _ ≤ Real.exp (Real.log (M : ℝ) + Real.eulerMascheroniConstant +
            1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) := Real.exp_le_exp.mpr hsum_log_up
      _ = Real.exp Real.eulerMascheroniConstant * Real.exp (Real.log (M : ℝ)) *
            Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) := by
          rw [Real.exp_log hM_pos]
  have hPprod_bd :
      ‖Pprod‖ ≤ (zetaPolyAtTwo Fq)⁻¹ * Real.exp (4 * q ^ (-(M : ℝ))) *
          (eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) := by
    have hPprod_split : ‖Pprod‖ ≤
        (∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹)⁻¹ *
          Real.exp (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            Real.log (1 - (polyNorm P : ℝ)⁻¹)) := by
      rw [Complex.norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
      obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
      have hPm := ((mem_monicIrredPolysOfNatDegree d).mp hPd).1
      have hdegP := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.2
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
        exact_mod_cast two_le_polyNorm_of_natDegree_pos (by omega)
      have hnorm_p : ‖(polyNorm P : ℂ) ^ s‖ = (polyNorm P : ℝ) := by
        have hp0 : (0 : ℝ) < (polyNorm P : ℝ) := by
          exact_mod_cast polyNorm_pos_iff.mpr hPm.ne_zero
        rw [show (polyNorm P : ℂ) = ((polyNorm P : ℝ) : ℂ) from rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hp0, hs, Real.rpow_one]
      have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 :=
        inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have h1p : 0 < 1 - (polyNorm P : ℝ)⁻¹ := by linarith
      rw [inv_inv, Real.exp_neg, Real.exp_log h1p]
      have hsq_id : (1 - (polyNorm P : ℝ)⁻¹ ^ 2) * (1 - (polyNorm P : ℝ)⁻¹)⁻¹ =
          1 + (polyNorm P : ℝ)⁻¹ := by
        have : 1 - (polyNorm P : ℝ)⁻¹ ^ 2 =
            (1 + (polyNorm P : ℝ)⁻¹) * (1 - (polyNorm P : ℝ)⁻¹) := by ring
        rw [this, mul_inv_cancel_right₀ h1p.ne']
      rw [hsq_id]
      calc ‖1 - dirichletEval χ P / (polyNorm P : ℂ) ^ s‖
          ≤ ‖(1 : ℂ)‖ + ‖dirichletEval χ P / (polyNorm P : ℂ) ^ s‖ := norm_sub_le _ _
        _ = 1 + ‖dirichletEval χ P‖ / (polyNorm P : ℝ) := by rw [norm_one, norm_div, hnorm_p]
        _ ≤ 1 + (polyNorm P : ℝ)⁻¹ := by
            gcongr; rw [inv_eq_one_div]
            exact div_le_div_of_nonneg_right
              (norm_dirichletEval_le_one (by intro h0; simp [h0] at hF) χ P) (by positivity)
    have hprod_inv_le : (∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹)⁻¹ ≤
        (zetaPolyAtTwo Fq)⁻¹ * Real.exp (4 * q ^ (-(M : ℝ))) := by
      have h1 := inv_anti₀ (by positivity) hprod_sq_ge
      rw [mul_inv, ← Real.exp_neg,
        show -(-4 * q ^ (-(M : ℝ))) = 4 * q ^ (-(M : ℝ)) by ring] at h1
      exact h1
    have hMexp : Real.exp (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
          Real.log (1 - (polyNorm P : ℝ)⁻¹)) ≤
        Real.exp (Real.log (M : ℝ) + Real.eulerMascheroniConstant +
          1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) := Real.exp_le_exp.mpr hsum_log_up
    calc ‖Pprod‖
        ≤ (∏ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹)⁻¹ *
          Real.exp (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
            Real.log (1 - (polyNorm P : ℝ)⁻¹)) := hPprod_split
      _ ≤ ((zetaPolyAtTwo Fq)⁻¹ * Real.exp (4 * q ^ (-(M : ℝ)))) *
            Real.exp (Real.log (M : ℝ) + Real.eulerMascheroniConstant +
              1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) :=
          mul_le_mul hprod_inv_le hMexp (Real.exp_pos _).le (by positivity)
      _ = (zetaPolyAtTwo Fq)⁻¹ * Real.exp (4 * q ^ (-(M : ℝ))) *
            (eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) := by
          congr 1
          rw [show Real.log (M : ℝ) + Real.eulerMascheroniConstant +
              1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2 =
            Real.eulerMascheroniConstant + Real.log (M : ℝ) +
              (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) by ring,
            Real.exp_add, Real.exp_add, Real.exp_log hM_pos]
  have hPprod_pos : 0 < ‖Pprod‖ := norm_pos_iff.mpr hPprod_ne
  refine ⟨w, hw_bd, ?_, ?_⟩
  · rw [hL_eq_prod, norm_mul]
    exact mul_le_mul hnorm_exp hPprod_inv_bd (norm_nonneg _) (Real.exp_pos _).le
  · have hnorm_L : Real.exp (-‖w‖) * ‖Pprod‖⁻¹ ≤ ‖dirichletL χ s‖ := by
      rw [hL_eq_prod, norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right hnorm_exp_lo (by positivity)
    have hPprod_inv_lo : ‖Pprod‖⁻¹ ≥
        zetaPolyAtTwo Fq /
          (Real.exp (4 * q ^ (-(M : ℝ))) *
            (eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2))) := by
      rw [ge_iff_le, div_eq_mul_inv]
      have h1 := inv_anti₀ hPprod_pos hPprod_bd
      rwa [mul_inv, mul_inv, inv_inv, mul_assoc, ← mul_inv] at h1
    calc zetaPolyAtTwo Fq /
            (Real.exp (‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) *
              (eg * (M : ℝ)))
        = Real.exp (-‖w‖) * (zetaPolyAtTwo Fq /
            (Real.exp (4 * q ^ (-(M : ℝ))) *
              (eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)))) := by
          rw [show ‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2 =
            ‖w‖ + (4 * q ^ (-(M : ℝ)) + (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) by ring,
            Real.exp_add, Real.exp_add, Real.exp_neg]
          field_simp
      _ ≤ Real.exp (-‖w‖) * ‖Pprod‖⁻¹ :=
          mul_le_mul_of_nonneg_left hPprod_inv_lo (Real.exp_pos _).le
      _ ≤ ‖dirichletL χ s‖ := hnorm_L

/-- **Unconditional Weil-RH upper and lower bounds on `Re(s) = 1`
(`Proposition 1.4`, `Eq. (1.12)`)**:
for every finite field `Fq`, `F : Fq[X]` with `2 ≤ F.natDegree` (so `log_2 |F| > 0`),
nontrivial `χ : DirichletChar ℂ F`, and `s : ℂ` with `s.re = 1`,
`∃ C > 0`, `(ζ_A(2) / (2 * e^γ)) / (log_2 |F| + C) ≤ ‖L(s, χ)‖ ≤ 2 * e^γ * log_2 |F| + C`. -/
theorem dirichletL_re_one_bounds (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Fq[X]}, 2 ≤ F.natDegree →
      ∀ {χ : DirichletChar ℂ F}, χ ≠ 1 → ∀ {s : ℂ}, s.re = 1 →
        (zetaPolyAtTwo Fq / (2 * Real.exp Real.eulerMascheroniConstant)) /
            (logQ Fq (F.natDegree : ℝ) + C) ≤ ‖dirichletL χ s‖ ∧
          ‖dirichletL χ s‖ ≤
            2 * Real.exp Real.eulerMascheroniConstant * logQ Fq (F.natDegree : ℝ) + C := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hζ_pos : 0 < zetaPolyAtTwo Fq := zero_lt_one.trans (one_lt_zetaPolyAtTwo Fq)
  set eg : ℝ := Real.exp Real.eulerMascheroniConstant
  have heg_pos : 0 < eg := Real.exp_pos _
  have heg1 : 1 ≤ eg := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  set M0 : ℝ := 32 * q ^ (1 / 2 : ℝ) + 20 with hM0_def
  set C : ℝ := Real.exp (16 * q ^ (1 / 2 : ℝ) + 20) * (eg + 2) * M0 with hC_def
  have hM0_pos : 0 < M0 := by rw [hM0_def]; positivity
  refine ⟨C, by rw [hC_def]; positivity, fun {F} hF {χ} hχ {s} hs => ?_⟩
  set degR : ℝ := (F.natDegree : ℝ)
  have hdeg2 : (2 : ℝ) ≤ degR := Nat.cast_le.mpr hF
  set M : ℕ := max 1 (Nat.floor (2 * logQ Fq degR)) with hM_def
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  obtain ⟨w, hw_bd, hL_up, hL_lo⟩ := dirichletL_re_one_step_bounds hF hχ hs hM1
  have hlog2_pos : 0 < logQ Fq degR := div_pos (Real.log_pos (by linarith)) hlq
  have hM_ge_two_log : 2 * logQ Fq degR - 1 ≤ (M : ℝ) := by
    have h1 : 2 * logQ Fq degR - 1 < (Nat.floor (2 * logQ Fq degR) : ℝ) := by
      linarith [Nat.lt_floor_add_one (2 * logQ Fq degR)]
    exact h1.le.trans (by rw [hM_def]; exact_mod_cast le_max_right 1 (Nat.floor (2 * logQ Fq degR)))
  have hqM_bd : degR * q ^ (-((M : ℝ) / 2)) ≤ q ^ (1 / 2 : ℝ) := by
    have hdeg_eq : degR = q ^ (logQ Fq degR) := by
      rw [logQ_def, Real.rpow_def_of_pos (by linarith : 0 < q),
        mul_div_cancel₀ _ hlq.ne', Real.exp_log (by linarith)]
    calc degR * q ^ (-((M : ℝ) / 2))
        = q ^ (logQ Fq degR + -((M : ℝ) / 2)) := by
          conv_lhs => rw [hdeg_eq]
          rw [← Real.rpow_add (by linarith)]
      _ ≤ q ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hw_bd_le : ‖w‖ ≤ 16 * q ^ (1 / 2 : ℝ) / (M : ℝ) := by
    calc ‖w‖ ≤ 16 * degR * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) := hw_bd
      _ = 16 * (degR * q ^ (-((M : ℝ) / 2))) / (M : ℝ) := by ring
      _ ≤ 16 * q ^ (1 / 2 : ℝ) / (M : ℝ) := by gcongr
  have hM0_gt2 : 20 ≤ M0 := by
    rw [hM0_def]; linarith [show (0 : ℝ) ≤ 32 * q ^ (1 / 2 : ℝ) by positivity]
  have h12_C : 2 * eg * (16 * q ^ (1 / 2 : ℝ) + 5) ≤ C := by
    have h_exp1 : 1 ≤ Real.exp (16 * q ^ (1 / 2 : ℝ) + 20) := Real.one_le_exp (by positivity)
    have h_eg2 : eg ≤ eg + 2 := by linarith
    have h_M0 : 2 * (16 * q ^ (1 / 2 : ℝ) + 5) ≤ M0 := by rw [hM0_def]; linarith
    rw [hC_def]
    calc 2 * eg * (16 * q ^ (1 / 2 : ℝ) + 5)
        = (1 * eg) * (2 * (16 * q ^ (1 / 2 : ℝ) + 5)) := by ring
      _ ≤ (Real.exp (16 * q ^ (1 / 2 : ℝ) + 20) * (eg + 2)) * M0 :=
          mul_le_mul (mul_le_mul h_exp1 h_eg2 heg_pos.le (Real.exp_pos _).le) h_M0
            (by positivity) (by positivity)
  have h2_C : 2 * (16 * q ^ (1 / 2 : ℝ) + 5) ≤ C := by
    refine (?_ : 2 * (16 * q ^ (1 / 2 : ℝ) + 5) ≤ 2 * eg * (16 * q ^ (1 / 2 : ℝ) + 5)).trans h12_C
    have h5 : 0 ≤ 2 * (16 * q ^ (1 / 2 : ℝ) + 5) := by positivity
    calc 2 * (16 * q ^ (1 / 2 : ℝ) + 5) = 1 * (2 * (16 * q ^ (1 / 2 : ℝ) + 5)) := (one_mul _).symm
      _ ≤ eg * (2 * (16 * q ^ (1 / 2 : ℝ) + 5)) := mul_le_mul_of_nonneg_right heg1 h5
      _ = 2 * eg * (16 * q ^ (1 / 2 : ℝ) + 5) := by ring
  by_cases hM_big : M0 ≤ (M : ℝ)
  · have hM20 : (20 : ℝ) ≤ (M : ℝ) := hM0_gt2.trans hM_big
    have hM_eq_floor : (M : ℝ) ≤ 2 * logQ Fq degR := by
      have hnot1 : 1 < M := by
        by_contra! hle1
        have hM1' : (M : ℝ) ≤ 1 := by exact_mod_cast hle1
        linarith
      have hm_eq : M = Nat.floor (2 * logQ Fq degR) := by
        rw [hM_def] at hnot1 ⊢
        rcases max_choice 1 (Nat.floor (2 * logQ Fq degR)) with h | h
        · omega
        · exact h
      rw [hm_eq]; exact Nat.floor_le (by linarith)
    have h4q : 4 * q ^ (-(M : ℝ)) ≤ 4 / (M : ℝ) := by
      have hM_le_2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
      calc 4 * q ^ (-(M : ℝ)) = 4 / q ^ (M : ℕ) := by
            rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ q), Real.rpow_natCast, div_eq_mul_inv]
        _ ≤ 4 / (2 : ℝ) ^ M := by gcongr
        _ ≤ 4 / (M : ℝ) := by gcongr
    have h8M : 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
      have : 8 / (M : ℝ) ^ 2 ≤ 1 / (2 * (M : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (by positivity)]
        calc 8 * (2 * (M : ℝ)) = 16 * (M : ℝ) := by ring
          _ ≤ (M : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
          _ = 1 * (M : ℝ) ^ 2 := by ring
      linarith [show 1 / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) = 1 / (M : ℝ) by ring]
    set x := ‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2 with hx_def
    have hx_le : x ≤ (16 * q ^ (1 / 2 : ℝ) + 5) / (M : ℝ) := by
      rw [hx_def]
      calc ‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2
          ≤ 16 * q ^ (1 / 2 : ℝ) / (M : ℝ) + 4 / (M : ℝ) + 1 / (M : ℝ) := by linarith
        _ = (16 * q ^ (1 / 2 : ℝ) + 5) / (M : ℝ) := by ring
    have hx_half : x ≤ 1 / 2 := by
      refine hx_le.trans ?_
      rw [div_le_iff₀ hM_pos]
      rw [hM0_def] at hM_big; linarith
    have hx_nn : 0 ≤ x := by rw [hx_def]; positivity
    have hexp_x : Real.exp x ≤ 1 + 2 * x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
        rw [← inv_inv (Real.exp x), ← Real.exp_neg]
        exact inv_anti₀ (by linarith) h1
      refine h2.trans ?_
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hsq : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx_nn (by linarith)
      linarith [show (1 - x) * (1 + 2 * x) = 1 + x * (1 - 2 * x) by ring]
    have hup_exp : Real.exp ‖w‖ * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) ≤ 1 + 2 * x := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans hexp_x
      rw [hx_def]; linarith [show 0 ≤ 4 * q ^ (-(M : ℝ)) by positivity]
    refine ⟨?_, ?_⟩
    · have hden_le : (M : ℝ) * Real.exp x ≤ 2 * (logQ Fq degR + C) := by
        calc (M : ℝ) * Real.exp x
            ≤ (M : ℝ) * (1 + 2 * ((16 * q ^ (1 / 2 : ℝ) + 5) / (M : ℝ))) :=
              mul_le_mul_of_nonneg_left (hexp_x.trans (by gcongr)) hM_pos.le
          _ = (M : ℝ) + 2 * (16 * q ^ (1 / 2 : ℝ) + 5) := by field_simp [hM_pos.ne']
          _ ≤ 2 * logQ Fq degR + 2 * C :=
              add_le_add hM_eq_floor
                (by calc 2 * (16 * q ^ (1 / 2 : ℝ) + 5) ≤ C := h2_C
                      _ ≤ C + C := le_add_of_nonneg_right (by rw [hC_def]; positivity)
                      _ = 2 * C := (two_mul C).symm)
          _ = 2 * (logQ Fq degR + C) := by ring
      calc (zetaPolyAtTwo Fq / (2 * eg)) / (logQ Fq degR + C)
          = zetaPolyAtTwo Fq / (eg * (2 * (logQ Fq degR + C))) := by rw [div_div]; congr 1; ring
        _ ≤ zetaPolyAtTwo Fq / (eg * ((M : ℝ) * Real.exp x)) := by
            gcongr
        _ = zetaPolyAtTwo Fq / (Real.exp x * (eg * (M : ℝ))) := by congr 1; ring
        _ ≤ ‖dirichletL χ s‖ := hL_lo
    · calc ‖dirichletL χ s‖
          ≤ Real.exp ‖w‖ *
              (eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) := hL_up
        _ = eg * (M : ℝ) *
              (Real.exp ‖w‖ * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) := by ring
        _ ≤ eg * (M : ℝ) * (1 + 2 * ((16 * q ^ (1 / 2 : ℝ) + 5) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (hup_exp.trans (by gcongr)) (by positivity)
        _ = eg * (M : ℝ) + 2 * eg * (16 * q ^ (1 / 2 : ℝ) + 5) := by field_simp [hM_pos.ne']
        _ ≤ eg * (2 * logQ Fq degR) + C :=
            add_le_add (mul_le_mul_of_nonneg_left hM_eq_floor heg_pos.le) h12_C
        _ = 2 * eg * logQ Fq degR + C := by ring
  · have hM_lt : (M : ℝ) ≤ M0 := (lt_of_not_ge hM_big).le
    have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hw_small : ‖w‖ ≤ 16 * q ^ (1 / 2 : ℝ) := by
      calc ‖w‖ ≤ 16 * q ^ (1 / 2 : ℝ) / (M : ℝ) := hw_bd_le
        _ ≤ 16 * q ^ (1 / 2 : ℝ) / 1 := by gcongr
        _ = 16 * q ^ (1 / 2 : ℝ) := div_one _
    have h9 : 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2 ≤ 9 := by
      have h1 : 1 / (2 * (M : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : 8 / (M : ℝ) ^ 2 ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ hM1_r)
      linarith
    have h4q : 4 * q ^ (-(M : ℝ)) ≤ 4 := by
      have : q ^ (-(M : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      linarith
    have hexp_C : Real.exp (16 * q ^ (1 / 2 : ℝ) + 13) * (eg * M0) ≤ C := by
      have h_e : Real.exp (16 * q ^ (1 / 2 : ℝ) + 13) ≤ Real.exp (16 * q ^ (1 / 2 : ℝ) + 20) :=
        Real.exp_le_exp.mpr (by linarith)
      have h_eg2 : eg ≤ eg + 2 := by linarith
      rw [hC_def, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h_e h_eg2 heg_pos.le (Real.exp_pos _).le) hM0_pos.le
    refine ⟨?_, ?_⟩
    · have hden_le : Real.exp (‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) *
          (eg * (M : ℝ)) ≤ 2 * eg * (logQ Fq degR + C) := by
        have hexp13 : Real.exp (‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) ≤
            Real.exp (16 * q ^ (1 / 2 : ℝ) + 13) := Real.exp_le_exp.mpr (by linarith)
        have hC_nn : 0 ≤ C := by rw [hC_def]; positivity
        calc Real.exp (‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) *
              (eg * (M : ℝ))
            ≤ Real.exp (16 * q ^ (1 / 2 : ℝ) + 13) * (eg * M0) :=
              mul_le_mul hexp13 (mul_le_mul_of_nonneg_left hM_lt heg_pos.le)
                (by positivity) (Real.exp_pos _).le
          _ ≤ C := hexp_C
          _ = 1 * C := (one_mul C).symm
          _ ≤ (2 * eg) * C := mul_le_mul_of_nonneg_right (by linarith) hC_nn
          _ ≤ 2 * eg * (logQ Fq degR + C) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hlog2_pos.le) (by positivity)
      calc (zetaPolyAtTwo Fq / (2 * eg)) / (logQ Fq degR + C)
          = zetaPolyAtTwo Fq / (2 * eg * (logQ Fq degR + C)) := div_div _ _ _
        _ ≤ zetaPolyAtTwo Fq /
              (Real.exp (‖w‖ + 4 * q ^ (-(M : ℝ)) + 1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2) *
                (eg * (M : ℝ))) := by gcongr
        _ ≤ ‖dirichletL χ s‖ := hL_lo
    · calc ‖dirichletL χ s‖
          ≤ Real.exp ‖w‖ *
              (eg * (M : ℝ) * Real.exp (1 / (2 * (M : ℝ)) + 8 / (M : ℝ) ^ 2)) := hL_up
        _ ≤ Real.exp (16 * q ^ (1 / 2 : ℝ)) * (eg * M0 * Real.exp 9) := by gcongr
        _ = Real.exp (16 * q ^ (1 / 2 : ℝ) + 9) * (eg * M0) := by
            rw [Real.exp_add]; ring
        _ ≤ Real.exp (16 * q ^ (1 / 2 : ℝ) + 13) * (eg * M0) := by gcongr; norm_num
        _ ≤ C := hexp_C
        _ ≤ 2 * eg * logQ Fq degR + C :=
            le_add_of_nonneg_left (mul_nonneg (by positivity) hlog2_pos.le)

end GRHBounds

/-! ### 4. Ensemble Orthogonality (`Lemma 2.4`) -/

section Orthogonality

/-- **Ensemble orthogonality, square case (`Lemma 2.4(1)`)**:
for `¬ 2 ∣ |Fq|`, `2 ≤ n`, and monic square `f : Fq[X]`,
`‖∑_{D ∈ H_n} χ_D(f) - |H_n| ∏_{P | f} (1 + |P|⁻¹)⁻¹‖ ≤ √|H_n| ∏_{P | f} (1 - |P|^{-1/2})⁻¹`. -/
theorem orthogonality_isSquare {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {n : ℕ} (hn : 2 ≤ n) {f : Fq[X]} (hf : f.Monic) (hsq : IsSquare f) :
    ‖(∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f) -
        ((Hn Fq n).card : ℂ) * ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹‖ ≤
      Real.sqrt ((Hn Fq n).card : ℝ) *
        ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
  sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_isSquare_le_sharp hq hn hf hsq

/-- **Ensemble orthogonality, fixed-square asymptotic (`Lemma 2.4(1)`)**:
for `¬ 2 ∣ |Fq|` and a fixed monic square `f : Fq[X]`,
`(∑_{D ∈ H_n} χ_D(f)) - |H_n| ∏_{P | f} (1 + |P|⁻¹)⁻¹ = O(√|H_n|)` as `n → ∞`. -/
theorem orthogonality_isSquare_fixed_isBigO {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {f : Fq[X]} (hf : f.Monic) (hsq : IsSquare f) :
    (fun n : ℕ =>
        (∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f) -
          ((Hn Fq n).card : ℂ) * ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) =O[atTop]
      (fun n => Real.sqrt ((Hn Fq n).card : ℝ)) :=
  isBigO_sum_quadDirichletChar_of_isSquare hq hf hsq

/-- **Ensemble orthogonality, non-square case (`Lemma 2.4(2)`)**:
when `|Fq| % 4 = 1`, for any `n : ℕ` and monic non-square `f : Fq[X]`,
`‖∑_{D ∈ H_n} χ_D(f)‖ ≤ √|H_n| * 2 ^ f.natDegree`. -/
theorem orthogonality_not_isSquare {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) (n : ℕ) {f : Fq[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f) :
    ‖∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f‖ ≤
      Real.sqrt ((Hn Fq n).card : ℝ) * (2 : ℝ) ^ f.natDegree :=
  sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_not_isSquare_le hq hf hnsq n

end Orthogonality

end Papers.arxiv_1804_09847


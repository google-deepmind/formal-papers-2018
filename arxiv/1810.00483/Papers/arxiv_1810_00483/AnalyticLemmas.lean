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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand

import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
import PaperLib.Combinatorics.Enumerative.ExponentialBell
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Permutation Statistics, Binomial Power Series, and Divisor-Sum Bounds

This module formalizes uniform permutation-expectation identities, binomial power-series
identities, and finite divisor-sum and cubic-binomial inequalities over finite-field polynomial
rings under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1810_00483.permExpect`, `Papers.arxiv_1810_00483.cycleWeightProd`,
  `Papers.arxiv_1810_00483.oneSubXPowSeries`,
  `Papers.arxiv_1810_00483.permExpect_prod_parts_eq_coeff_exp`,
  `Papers.arxiv_1810_00483.permExpect_cycleWeightProd_eq_coeff`,
  `Papers.arxiv_1810_00483.rescale_permExpect_cycleWeightProd_eq`: uniform permutation
  expectations, cycle-length weight products, the exponential formula for permutations, and exact
  and rescaled power-series generating identities.
- `Papers.arxiv_1810_00483.sum_divisors_two_pow_mul_rpow_le`,
  `Papers.arxiv_1810_00483.sum_divisorsAntidiagonal_two_pow_mul_pow_le`,
  `Papers.arxiv_1810_00483.sum_divisorsAntidiagonal_lt_two_pow_mul_pow_le`,
  `Papers.arxiv_1810_00483.sum_divisorsAntidiagonal_quot_two_pow_mul_rpow_le`,
  `Papers.arxiv_1810_00483.sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le`,
  `Papers.arxiv_1810_00483.sum_divisorsAntidiagonal_gt_one_lt_two_pow_mul_pow_add_le`,
  `Papers.arxiv_1810_00483.sum_choose_three_le`: finite divisor-sum and truncated binomial
  estimates.

## Source correspondence

Source file: `MeanValue.tex` (`arXiv:1810.00483v2`):

- Section 5.3 (Lemma 5.4, lines 610–634): `permExpect`, `cycleWeightProd`, `oneSubXPowSeries`,
  `permExpect_prod_parts_eq_coeff_exp`, `permExpect_cycleWeightProd_eq_coeff`,
  `permExpect_cycleWeightProd_eq_coeff_complex`, `permExpect_cycleWeightProd_eq_coeff_real`,
  `rescale_permExpect_cycleWeightProd_eq`.
- Section 5.4 (Lemmas 5.5, 5.6, and 5.7, lines 636–667):
  `sum_divisors_two_pow_mul_rpow_le`, `sum_divisorsAntidiagonal_two_pow_mul_pow_le`,
  `sum_divisorsAntidiagonal_lt_two_pow_mul_pow_le`,
  `sum_divisorsAntidiagonal_quot_two_pow_mul_rpow_le`,
  `sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le`,
  `sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le_set`,
  `sum_divisorsAntidiagonal_gt_one_lt_two_pow_mul_pow_add_le`, `sum_choose_three_le`.
-/

@[expose] public section

namespace Papers.arxiv_1810_00483

open Finset
open scoped Nat PowerSeries

/-! ### Section 5.3: Permutation statistics and the exponential formula -/

section PermutationStats

/-- Uniform expectation $\frac{1}{n!} \sum_{\pi \in S_n} f(\pi)$ over the symmetric group
on `Fin n`, valued in any commutative $\mathbb{Q}$-algebra `R`. -/
def permExpect {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (f : Equiv.Perm (Fin n) → R) : R :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f π

/-- Definitional unfolding of `permExpect`. -/
theorem permExpect_def {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (f : Equiv.Perm (Fin n) → R) :
    permExpect n f = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f π := rfl

/-- The uniform expectation of a constant function on `Equiv.Perm (Fin n)` equals that
constant. -/
@[simp]
theorem permExpect_const {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (c : R) :
    permExpect n (fun _ ↦ c) = c := by
  rw [permExpect_def, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Additivity of `permExpect`. -/
theorem permExpect_add {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (f g : Equiv.Perm (Fin n) → R) :
    permExpect n (fun π ↦ f π + g π) = permExpect n f + permExpect n g := by
  simp [permExpect_def, sum_add_distrib, mul_add]

/-- Multiplication by a constant on the left commutes with `permExpect`. -/
theorem permExpect_const_mul {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (c : R)
    (f : Equiv.Perm (Fin n) → R) : permExpect n (fun π ↦ c * f π) = c * permExpect n f := by
  simp only [permExpect_def, ← mul_sum]; ring

/-- Multiplication by a constant on the right commutes with `permExpect`. -/
theorem permExpect_mul_const {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (f : Equiv.Perm (Fin n) → R) (c : R) :
    permExpect n (fun π ↦ f π * c) = permExpect n f * c := by
  simp only [permExpect_def, ← sum_mul]; ring

/-- Monotonicity of real-valued `permExpect`. -/
theorem permExpect_le_permExpect {n : ℕ} {f g : Equiv.Perm (Fin n) → ℝ}
    (h : ∀ π, f π ≤ g π) : permExpect n f ≤ permExpect n g := by
  rw [permExpect_def, permExpect_def, eq_ratCast]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun π _ ↦ h π) (by positivity)

/-- Non-negativity of real-valued `permExpect`. -/
theorem permExpect_nonneg {n : ℕ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : ∀ π, 0 ≤ f π) : 0 ≤ permExpect n f := by simpa using permExpect_le_permExpect h

/-- Cycle-length weight product
$\prod_{C \in \pi,\, m \nmid |C|} z_1 \prod_{C \in \pi,\, m \mid |C|} z_2$ over all disjoint
cycles of $\pi \in S_n$ (including fixed points as cycles of length $1$ via `π.partition.parts`).
-/
def cycleWeightProd {R : Type*} [CommMonoid R] {n : ℕ} (m : ℕ) (z₁ z₂ : R)
    (π : Equiv.Perm (Fin n)) : R :=
  ((π.partition.parts.filter (fun c ↦ ¬ m ∣ c)).map (fun _ ↦ z₁)).prod *
    ((π.partition.parts.filter (fun c ↦ m ∣ c)).map (fun _ ↦ z₂)).prod

/-- Definitional unfolding of `cycleWeightProd`. -/
theorem cycleWeightProd_def {R : Type*} [CommMonoid R] {n : ℕ} (m : ℕ) (z₁ z₂ : R)
    (π : Equiv.Perm (Fin n)) :
    cycleWeightProd m z₁ z₂ π =
      ((π.partition.parts.filter (fun c ↦ ¬ m ∣ c)).map (fun _ ↦ z₁)).prod *
        ((π.partition.parts.filter (fun c ↦ m ∣ c)).map (fun _ ↦ z₂)).prod := rfl

/-- Power-count form of `cycleWeightProd`. -/
theorem cycleWeightProd_eq_pow {R : Type*} [CommMonoid R] {n : ℕ} (m : ℕ) (z₁ z₂ : R)
    (π : Equiv.Perm (Fin n)) :
    cycleWeightProd m z₁ z₂ π =
      z₁ ^ (π.partition.parts.filter (fun c ↦ ¬ m ∣ c)).card *
        z₂ ^ (π.partition.parts.filter (fun c ↦ m ∣ c)).card := by
  simp [cycleWeightProd_def, Multiset.map_const']

/-- Mapped-multiset form of `cycleWeightProd`. -/
theorem cycleWeightProd_eq_prod_ite {R : Type*} [CommMonoid R] {n : ℕ} (m : ℕ) (z₁ z₂ : R)
    (π : Equiv.Perm (Fin n)) :
    cycleWeightProd m z₁ z₂ π = (π.partition.parts.map fun c ↦ if m ∣ c then z₂ else z₁).prod := by
  conv_rhs => rw [← Multiset.filter_add_not (fun c ↦ m ∣ c) π.partition.parts]
  rw [Multiset.map_add, Multiset.prod_add, mul_comm, cycleWeightProd_def]
  congr 1
  · rw [Multiset.map_congr rfl fun c hc ↦ ite_eq_right (Multiset.mem_filter.mp hc).2]
  · rw [Multiset.map_congr rfl fun c hc ↦ ite_eq_left (Multiset.mem_filter.mp hc).2]

/-- For $m \ge 2$, fixed points ($1$-cycles) are not divisible by $m$ and contribute $z_1$. -/
theorem cycleWeightProd_one_not_dvd {m : ℕ} (hm : 2 ≤ m) : ¬ m ∣ 1 :=
  fun hd ↦ by have := Nat.le_of_dvd one_pos hd; omega

/-- Formal binomial power series $(1 - c X^m)^w$ defined over any commutative binomial ring `R`
for $m \ge 1$. -/
noncomputable def oneSubXPowSeries {R : Type*} [CommRing R] [BinomialRing R]
    (c : R) (m : ℕ) (hm : 1 ≤ m) (w : R) : PowerSeries R :=
  PowerSeries.expand m (Nat.ne_of_gt hm)
    (PowerSeries.rescale (-c) (PowerSeries.binomialSeries R w))

/-- Definitional unfolding of `oneSubXPowSeries`. -/
theorem oneSubXPowSeries_def {R : Type*} [CommRing R] [BinomialRing R]
    (c : R) (m : ℕ) (hm : 1 ≤ m) (w : R) :
    oneSubXPowSeries c m hm w = PowerSeries.expand m (Nat.ne_of_gt hm)
      (PowerSeries.rescale (-c) (PowerSeries.binomialSeries R w)) := rfl

/-- Representation of `oneSubXPowSeries c m hm w` via `PowerSeries.subst`. -/
theorem oneSubXPowSeries_eq_subst {R : Type*} [CommRing R] [BinomialRing R]
    (c : R) (m : ℕ) (hm : 1 ≤ m) (w : R) :
    oneSubXPowSeries c m hm w =
      (PowerSeries.binomialSeries R w).subst (-(PowerSeries.C c * PowerSeries.X ^ m)) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hsub1 : PowerSeries.HasSubst (PowerSeries.C (-c) * PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub2 : PowerSeries.HasSubst (PowerSeries.X ^ m : R⟦X⟧) := PowerSeries.HasSubst.X_pow hm0
  have heq : -(PowerSeries.C c * PowerSeries.X ^ m : R⟦X⟧) =
      (PowerSeries.C (-c) * PowerSeries.X).subst (PowerSeries.X ^ m) := by
    rw [PowerSeries.subst_mul hsub2, PowerSeries.subst_C, PowerSeries.subst_X hsub2]
    simp only [map_neg, neg_mul]; rfl
  rw [oneSubXPowSeries_def, heq, ← PowerSeries.subst_comp_subst_apply hsub1 hsub2,
    ← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst, ← PowerSeries.expand_apply]

/-- The constant coefficient of `oneSubXPowSeries c m hm w` equals $1$. -/
@[simp]
theorem constantCoeff_oneSubXPowSeries {R : Type*} [CommRing R] [BinomialRing R]
    (c : R) (m : ℕ) (hm : 1 ≤ m) (w : R) :
    PowerSeries.constantCoeff (oneSubXPowSeries c m hm w) = 1 := by
  rw [oneSubXPowSeries_def, PowerSeries.constantCoeff_expand,
    PowerSeries.constantCoeff_rescale, PowerSeries.binomialSeries_constantCoeff]

/-- Coefficient formula $[X^n] (1 - X)^w = (-1)^n \binom{w}{n}$. -/
theorem coeff_oneSubXPowSeries_one {R : Type*} [CommRing R] [BinomialRing R]
    (w : R) (n : ℕ) :
    PowerSeries.coeff n (oneSubXPowSeries 1 1 le_rfl w) = (-1 : R) ^ n * Ring.choose w n := by
  rw [oneSubXPowSeries_def, PowerSeries.expand_one, AlgHom.id_apply,
    PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

/-- Coefficient formula $[X^n] (1 - X)^{-w} = \binom{w + n - 1}{n}$. -/
theorem coeff_oneSubXPowSeries_one_neg {R : Type*} [CommRing R] [BinomialRing R]
    (w : R) (n : ℕ) :
    PowerSeries.coeff n (oneSubXPowSeries 1 1 le_rfl (-w)) = Ring.choose (w + (n : R) - 1) n := by
  rw [coeff_oneSubXPowSeries_one, Ring.choose_neg, Units.smul_def, zsmul_eq_mul,
    Int.coe_negOnePow, Int.natAbs_natCast, ← mul_assoc, ← mul_pow]; simp

/-- Rescaling a formal exponential satisfies `rescale a (exp.subst g) = exp.subst (rescale a g)`
whenever `g` has zero constant coefficient. -/
theorem subst_rescale_exp_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : R) {g : R⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.rescale a ((PowerSeries.exp R).subst g) =
      (PowerSeries.exp R).subst (PowerSeries.rescale a g) := by
  have hg' : PowerSeries.constantCoeff (PowerSeries.rescale a g) = 0 := by
    rw [PowerSeries.constantCoeff_rescale, hg]
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst_eq_sum_range _ hg n,
    PowerSeries.coeff_subst_eq_sum_range _ hg' n, mul_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm, ← PowerSeries.coeff_rescale, map_pow]

private lemma subst_expand_exp_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (hm : m ≠ 0) {g : R⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.expand m hm ((PowerSeries.exp R).subst g) =
      (PowerSeries.exp R).subst (PowerSeries.expand m hm g) := by
  have hg' : PowerSeries.constantCoeff (PowerSeries.expand m hm g) = 0 := by
    rw [PowerSeries.constantCoeff_expand, hg]
  ext n; rw [PowerSeries.coeff_expand, PowerSeries.coeff_subst_eq_sum_range _ hg' n]
  split_ifs with hmn
  · obtain ⟨q, rfl⟩ := hmn
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm),
      PowerSeries.coeff_subst_eq_sum_range _ hg q]
    have hsub : q + 1 ≤ m * q + 1 := by
      have := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hm); omega
    have hzero : ∑ k ∈ Ico (q + 1) (m * q + 1), PowerSeries.coeff k (PowerSeries.exp R) •
        PowerSeries.coeff (m * q) ((PowerSeries.expand m hm g) ^ k) = 0 := sum_eq_zero fun k hk ↦ by
      rw [mem_Ico] at hk; rw [← map_pow, PowerSeries.coeff_expand_mul]
      rw [PowerSeries.coeff_of_lt_order q ((Nat.cast_lt.mpr hk.1).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg)), smul_zero]
    rw [← sum_range_add_sum_Ico _ hsub, hzero, add_zero]
    exact sum_congr rfl fun k _ ↦ by rw [← map_pow, PowerSeries.coeff_expand_mul]
  · exact (sum_eq_zero fun k _ ↦ by
      rw [← map_pow, PowerSeries.coeff_expand_of_not_dvd m hm _ hmn, smul_zero]).symm

/-- Exponential-logarithmic representation $(1 - c X^m)^{-z} =
\exp\bigl(\sum_{k \ge 1} \frac{z c^k}{k} X^{m k}\bigr)$. -/
theorem oneSubXPowSeries_neg_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
    (c : R) (m : ℕ) (hm : 1 ≤ m) (z : R) :
    oneSubXPowSeries c m hm (-z) =
      (PowerSeries.exp R).subst (PowerSeries.mk fun k ↦
        if k = 0 then 0 else if m ∣ k then z * algebraMap ℚ R ((k / m : ℕ) : ℚ)⁻¹ * c ^ (k / m)
        else 0) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hlog0 : PowerSeries.constantCoeff (PowerSeries.C (-z) * PowerSeries.log R) = 0 := by simp
  have hres0 : PowerSeries.constantCoeff
      (PowerSeries.rescale (-c) (PowerSeries.C (-z) * PowerSeries.log R)) = 0 := by
    rw [PowerSeries.constantCoeff_rescale, hlog0]
  rw [oneSubXPowSeries_def, ← PowerSeries.subst_exp_C_mul_log (-z),
    subst_rescale_exp_eq (-c) hlog0, subst_expand_exp_eq m hm0 hres0]
  congr 1; ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]
  split_ifs with hmk hk0 hk0
  · simp [hk0]
  · obtain ⟨q, rfl⟩ := hmk
    rw [Nat.mul_div_cancel_left _ hm, PowerSeries.coeff_C_mul, PowerSeries.coeff_log,
      ite_eq_right (right_ne_zero_of_mul hk0), neg_pow,
      show algebraMap ℚ R ((-1 : ℚ) ^ (q + 1) / (q : ℚ)) =
        (-1 : R) ^ (q + 1) * algebraMap ℚ R ((q : ℚ)⁻¹) by
        rw [div_eq_mul_inv, map_mul, map_pow, map_neg, map_one], pow_succ]
    have hsq : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by rw [← mul_pow]; simp
    calc (-1 : R) ^ q * c ^ q * (-z * ((-1 : R) ^ q * (-1 : R) * algebraMap ℚ R (q : ℚ)⁻¹))
        = ((-1 : R) ^ q * (-1 : R) ^ q) * (z * algebraMap ℚ R ((q : ℚ)⁻¹) * c ^ q) := by ring
      _ = z * algebraMap ℚ R ((q : ℚ)⁻¹) * c ^ q := by rw [hsq, one_mul]
  · simp
  · simp

/-- Rescaling `oneSubXPowSeries c m hm w` by `a` scales `c` by `a ^ m`. -/
theorem rescale_oneSubXPowSeries {R : Type*} [CommRing R] [BinomialRing R]
    (a c : R) (m : ℕ) (hm : 1 ≤ m) (w : R) :
    PowerSeries.rescale a (oneSubXPowSeries c m hm w) = oneSubXPowSeries (c * a ^ m) m hm w := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  rw [oneSubXPowSeries_def, oneSubXPowSeries_def,
    PowerSeries.rescale_expand m hm0, PowerSeries.rescale_rescale]
  exact congrArg (PowerSeries.expand m hm0)
    (congrArg (fun r ↦ PowerSeries.rescale r (PowerSeries.binomialSeries R w)) (by ring))

private lemma partition_parts_subset_Icc {n : ℕ} (μ : n.Partition) :
    μ.parts.toFinset ⊆ Icc 1 n := fun _ hk ↦ mem_Icc.mpr
  ⟨μ.parts_pos (Multiset.mem_toFinset.mp hk),
   Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hk)⟩

private lemma partition_sum_count {n : ℕ} (μ : n.Partition) :
    ∑ i : Icc 1 n, i.1 * μ.parts.count i.1 = n := by
  have hsub : ∑ k ∈ Icc 1 n, k * μ.parts.count k = ∑ k ∈ μ.parts.toFinset, μ.parts.count k * k := by
    rw [← sum_subset (partition_parts_subset_Icc μ) fun k _ hk ↦ by
      simp [Multiset.count_eq_zero_of_notMem (by simpa using hk)]]
    exact sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [← sum_coe_sort (Icc 1 n) (fun k ↦ k * μ.parts.count k)] at hsub
  exact hsub.trans ((sum_multiset_count μ.parts).symm.trans μ.parts_sum)

private noncomputable def partCountEquiv (n : ℕ) :
    n.Partition ≃
      {l ∈ Fintype.piFinset (fun _ : Icc 1 n ↦ range (n + 1)) | ∑ i : Icc 1 n, i.1 * l i = n} where
  toFun μ := ⟨fun i ↦ μ.parts.count i.1, by
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ mem_range.mpr ?_, partition_sum_count μ⟩
    have hle := Multiset.count_le_card i.1 μ.parts
    have hcard : μ.parts.card ≤ n := by
      simpa [μ.parts_sum] using μ.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ μ.parts_pos hx
    omega⟩
  invFun l := Nat.Partition.ofSums n (∑ i : Icc 1 n, Multiset.replicate (l.1 i) i.1) (by
    simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    exact (sum_congr rfl fun i _ ↦ mul_comm _ _).trans (mem_filter.mp l.2).2)
  left_inv μ := by
    apply Nat.Partition.ext; ext k; by_cases hk0 : k = 0; · subst hk0; simp
    change (Nat.Partition.ofSums n (∑ i : Icc 1 n,
        Multiset.replicate (μ.parts.count i.1) i.1) _).parts.count k = μ.parts.count k
    rw [Nat.Partition.count_ofSums_of_ne_zero _ hk0]
    simp only [Multiset.count_sum', Multiset.count_replicate]
    by_cases hk : k ∈ Icc 1 n
    · rw [sum_eq_single ⟨k, hk⟩] <;> [simp;
        (intro j _ hj; simp [show j.1 ≠ k from fun h ↦ hj (Subtype.ext h)]); simp]
    · rw [Multiset.count_eq_zero_of_notMem fun hm ↦ hk (mem_Icc.mpr
        ⟨μ.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩)]
      exact sum_eq_zero fun j _ ↦ by
        have hne : j.1 ≠ k := fun h ↦ hk (h ▸ j.2); simp only [hne, ite_false]
  right_inv l := by
    ext i; have hi0 : i.1 ≠ 0 := by have := (mem_Icc.mp i.2).1; omega
    change (Nat.Partition.ofSums n (∑ j : Icc 1 n,
        Multiset.replicate (l.1 j) j.1) _).parts.count i.1 = l.1 i
    rw [Nat.Partition.count_ofSums_of_ne_zero _ hi0]
    simp only [Multiset.count_sum', Multiset.count_replicate]
    rw [sum_eq_single i] <;> [simp;
      (intro j _ hj; simp [show j.1 ≠ i.1 from fun h ↦ hj (Subtype.ext h)]); simp]

private lemma prod_map_partition_parts {R : Type*} [CommMonoid R] {n : ℕ}
    (μ : n.Partition) (g : ℕ → R) :
    (μ.parts.map g).prod = ∏ i : Icc 1 n, g i.1 ^ μ.parts.count i.1 := by
  calc (μ.parts.map g).prod = ∏ m ∈ μ.parts.toFinset, g m ^ μ.parts.count m :=
        prod_multiset_map_count μ.parts g
    _ = ∏ m ∈ Icc 1 n, g m ^ μ.parts.count m :=
        prod_subset (partition_parts_subset_Icc μ) fun k _ hk ↦ by
          rw [Multiset.count_eq_zero_of_notMem (by simpa using hk), pow_zero]
    _ = ∏ i : Icc 1 n, g i.1 ^ μ.parts.count i.1 :=
        (prod_coe_sort (Icc 1 n) (fun k ↦ g k ^ μ.parts.count k)).symm

private lemma zPart_eq_prod_Icc {n : ℕ} (μ : n.Partition) :
    TauCeti.zPart μ = ∏ i : Icc 1 n, i.1 ^ μ.parts.count i.1 * (μ.parts.count i.1)! := by
  rw [TauCeti.zPart_eq_prod_of_subset μ (partition_parts_subset_Icc μ),
    ← prod_coe_sort (Icc 1 n) (fun i ↦ i ^ μ.parts.count i * (μ.parts.count i)!)]

private def permCastPart (n : ℕ) (π : Equiv.Perm (Fin n)) : n.Partition :=
  Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) π.partition

private lemma permCastPart_parts (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permCastPart n π).parts = π.partition.parts :=
  TauCeti.parts_equivCast (Fintype.card_fin n) π.partition

private lemma card_filter_permCastPart_eq_div_zPart (n : ℕ) (μ : n.Partition) :
    (univ.filter (fun π : Equiv.Perm (Fin n) ↦ permCastPart n π = μ)).card =
      n ! / TauCeti.zPart μ := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr
    (Equiv.subtypeEquivRight fun π ↦ by rw [Nat.Partition.ext_iff, permCastPart_parts]),
    TauCeti.card_partition_parts_div_zPart_fin n μ]

private lemma inv_nat_mul_div_zPart_eq {n : ℕ} (μ : n.Partition) :
    (n ! : ℚ)⁻¹ * ((n ! / TauCeti.zPart μ : ℕ) : ℚ) = (TauCeti.zPart μ : ℚ)⁻¹ := by
  have hz : (TauCeti.zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  have hm : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : ((n ! / TauCeti.zPart μ : ℕ) : ℚ) * (TauCeti.zPart μ : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (TauCeti.zPart_dvd_factorial μ)
  field_simp; linarith

private lemma inv_factorial_mul_zPart_prod_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : n.Partition) :
    algebraMap ℚ R (n ! : ℚ)⁻¹ * algebraMap ℚ R ((n ! : ℚ) /
        ∏ i : Icc 1 n, ((μ.parts.count i.1).factorial : ℚ)) *
        (∏ i : Icc 1 n, algebraMap ℚ R ((i.1 : ℚ)⁻¹ ^ (μ.parts.count i.1))) =
      algebraMap ℚ R (TauCeti.zPart μ : ℚ)⁻¹ := by
  have hinv : ∏ i : Icc 1 n, algebraMap ℚ R ((i.1 : ℚ)⁻¹ ^ (μ.parts.count i.1)) =
      algebraMap ℚ R (∏ i : Icc 1 n, (i.1 : ℚ) ^ (μ.parts.count i.1))⁻¹ := by
    rw [← map_prod (algebraMap ℚ R)]; congr 1; simp_rw [inv_pow, prod_inv_distrib]
  rw [hinv, ← map_mul, ← map_mul]; congr 1; rw [zPart_eq_prod_Icc, Nat.cast_prod]
  simp only [Nat.cast_mul, Nat.cast_pow, prod_mul_distrib]
  have h1 : (∏ i : Icc 1 n, ((μ.parts.count i.1).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (∏ i : Icc 1 n, (i.1 : ℚ) ^ μ.parts.count i.1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _
      (Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp i.2).1; omega))
  have hm : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- **Exponential formula for permutations**: given any weight function $g : \mathbb{N} \to R$
into a commutative $\mathbb{Q}$-algebra `R`,
$1 + \sum_{n \ge 1} \mathrm{E}_{\pi \in S_n}\bigl[\prod_{C \in \pi} g(|C|)\bigr] u^n
= \exp\bigl(\sum_{j \ge 1} \frac{g(j)}{j} u^j\bigr)$. -/
theorem permExpect_prod_parts_eq_coeff_exp {R : Type*} [CommRing R] [Algebra ℚ R] (g : ℕ → R) :
    PowerSeries.mk (fun n ↦ permExpect n fun π ↦ (π.partition.parts.map g).prod) =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (j : ℚ)⁻¹ * g j) := by
  let x : ℕ → R := fun j ↦ ((j - 1).factorial : R) * g j
  have hgen : (PowerSeries.mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (j : ℚ)⁻¹ * g j) =
      PowerSeries.expGenSeries x := by
    ext j; cases j with
    | zero => simp
    | succ j =>
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_expGenSeries_succ,
        ite_eq_right (Nat.succ_ne_zero j)]
      simp only [x, Nat.add_sub_cancel, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 2; rw [Nat.factorial_succ]; push_cast
      have : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have : ((j : ℚ) + 1) ≠ 0 := by positivity
      field_simp
  rw [hgen, PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_completeBellSeries]
  cases n with
  | zero =>
    rw [Combinatorics.completeBellPoly_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
      mul_one, permExpect_def, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul,
      sum_congr rfl fun π _ ↦ by
        rw [Nat.Partition.partition_zero_parts π.partition, Multiset.map_zero, Multiset.prod_zero]]
    simp
  | succ n =>
    rw [Combinatorics.completeBellPoly_eq_sum_piAntidiag (Nat.succ_pos n) x, permExpect_def]
    have hfib : ∑ π : Equiv.Perm (Fin (n + 1)), (π.partition.parts.map g).prod =
        ∑ μ : (n + 1).Partition, (((n + 1)! / TauCeti.zPart μ : ℕ) : R) * (μ.parts.map g).prod := by
      have h0 := sum_fiberwise (s := (univ : Finset (Equiv.Perm (Fin (n + 1)))))
        (g := permCastPart (n + 1)) (f := fun π ↦ ((permCastPart (n + 1) π).parts.map g).prod)
      simp_rw [permCastPart_parts] at h0; rw [← h0]
      refine sum_congr rfl fun μ _ ↦ ?_
      have hcon : ∑ π ∈ univ.filter (fun π ↦ permCastPart (n + 1) π = μ),
            (π.partition.parts.map g).prod =
          ∑ _π ∈ univ.filter (fun π ↦ permCastPart (n + 1) π = μ), (μ.parts.map g).prod :=
        sum_congr rfl fun π hπ ↦ by rw [← permCastPart_parts (n + 1) π, (mem_filter.mp hπ).2]
      rw [hcon, sum_const, nsmul_eq_mul, card_filter_permCastPart_eq_div_zPart]
    rw [hfib, mul_sum, mul_sum]
    refine sum_bij (fun μ _ ↦ (partCountEquiv (n + 1) μ).1)
      (fun μ _ ↦ (partCountEquiv (n + 1) μ).2)
      (fun _ _ _ _ h ↦ (partCountEquiv (n + 1)).injective (Subtype.ext h))
      (fun l hl ↦ ⟨(partCountEquiv (n + 1)).symm ⟨l, hl⟩, mem_univ _,
        congrArg Subtype.val ((partCountEquiv (n + 1)).apply_symm_apply ⟨l, hl⟩)⟩) fun μ _ ↦ ?_
    have hrhs_term : ∏ i : Icc 1 (n + 1),
        (algebraMap ℚ R (i.1.factorial : ℚ)⁻¹ * x i.1) ^ ((partCountEquiv (n + 1) μ).1 i) =
        (∏ i : Icc 1 (n + 1), algebraMap ℚ R ((i.1 : ℚ)⁻¹ ^ (μ.parts.count i.1))) *
          (μ.parts.map g).prod := by
      rw [prod_map_partition_parts, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      have hxi : algebraMap ℚ R (i.1.factorial : ℚ)⁻¹ * x i.1 =
          algebraMap ℚ R (i.1 : ℚ)⁻¹ * g i.1 := by
        simp only [x, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]; congr 2
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp i.2).1
        rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
        have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have : ((k : ℚ) + 1) ≠ 0 := by positivity
        field_simp
      change (_ * x i.1) ^ (μ.parts.count i.1) = _; rw [hxi, mul_pow, map_pow]
    calc algebraMap ℚ R ((n + 1)! : ℚ)⁻¹ *
          ((((n + 1)! / TauCeti.zPart μ : ℕ) : R) * (μ.parts.map g).prod)
        = algebraMap ℚ R (TauCeti.zPart μ : ℚ)⁻¹ * (μ.parts.map g).prod := by
          rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, inv_nat_mul_div_zPart_eq]
      _ = (algebraMap ℚ R ((n + 1)! : ℚ)⁻¹ * algebraMap ℚ R (((n + 1)! : ℚ) /
            ∏ i : Icc 1 (n + 1), (((partCountEquiv (n + 1) μ).1 i).factorial : ℚ)) *
          ∏ i : Icc 1 (n + 1), algebraMap ℚ R ((i.1 : ℚ)⁻¹ ^ (μ.parts.count i.1))) *
          (μ.parts.map g).prod := by rw [← inv_factorial_mul_zPart_prod_eq μ]; rfl
      _ = _ := by rw [mul_assoc _ _ (μ.parts.map g).prod, ← hrhs_term]; ring

/-- Coefficient form of the exponential formula for permutations. -/
theorem permExpect_prod_parts_eq_coeff {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : ℕ → R) :
    permExpect n (fun π ↦ (π.partition.parts.map g).prod) =
      PowerSeries.coeff n ((PowerSeries.exp R).subst
        (PowerSeries.mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (j : ℚ)⁻¹ * g j)) := by
  simpa using congrArg (PowerSeries.coeff n) (permExpect_prod_parts_eq_coeff_exp g)

/-- **Permutation expectation of cycle weights**: for any commutative binomial
$\mathbb{Q}$-algebra `R`, $n \in \mathbb{N}$, $m \ge 2$, and $z_1, z_2 \in R$,
$\mathrm{E}_{\pi \in S_n} f(\pi) = [u^n] (1 - u)^{-z_1} (1 - u^m)^{(-z_2 + z_1) / m}$. -/
theorem permExpect_cycleWeightProd_eq_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (n : ℕ) {m : ℕ} (hm : 2 ≤ m) (z₁ z₂ : R) :
    permExpect n (cycleWeightProd m z₁ z₂) =
      PowerSeries.coeff n (oneSubXPowSeries 1 1 le_rfl (-z₁) *
        oneSubXPowSeries 1 m (by omega) ((-z₂ + z₁) * algebraMap ℚ R (m : ℚ)⁻¹)) := by
  let g : ℕ → R := fun j ↦ if m ∣ j then z₂ else z₁
  have hfun : cycleWeightProd m z₁ z₂ = fun π : Equiv.Perm (Fin n) ↦
      (π.partition.parts.map g).prod := funext fun π ↦ cycleWeightProd_eq_prod_ite m z₁ z₂ π
  rw [hfun, permExpect_prod_parts_eq_coeff n g,
    show (-z₂ + z₁) * algebraMap ℚ R (m : ℚ)⁻¹ = -((z₂ - z₁) * algebraMap ℚ R (m : ℚ)⁻¹) by ring,
    oneSubXPowSeries_neg_eq_subst_exp 1 1 le_rfl z₁,
    oneSubXPowSeries_neg_eq_subst_exp 1 m (by omega) ((z₂ - z₁) * algebraMap ℚ R (m : ℚ)⁻¹)]
  let a₁ : R⟦X⟧ := PowerSeries.mk fun k ↦
    if k = 0 then 0 else if 1 ∣ k then z₁ * algebraMap ℚ R ((k / 1 : ℕ) : ℚ)⁻¹ * 1 ^ (k / 1) else 0
  let a₂ : R⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else if m ∣ k then
    ((z₂ - z₁) * algebraMap ℚ R (m : ℚ)⁻¹) * algebraMap ℚ R ((k / m : ℕ) : ℚ)⁻¹ * 1 ^ (k / m)
    else 0
  have hsum :
      (PowerSeries.mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (j : ℚ)⁻¹ * g j) = a₁ + a₂ := by
    ext j; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hj : j = 0; · simp [hj]
    simp only [hj, ite_false, Nat.one_dvd, ite_true, Nat.div_one, one_pow, mul_one, g]
    by_cases hmj : m ∣ j
    · simp only [hmj, ite_true]; obtain ⟨q, rfl⟩ := hmj
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < m), mul_assoc (z₂ - z₁),
        ← map_mul (algebraMap ℚ R),
        show (m : ℚ)⁻¹ * (q : ℚ)⁻¹ = ((m * q : ℕ) : ℚ)⁻¹ by push_cast; rw [mul_inv]]; ring
    · simp only [hmj, ite_false, add_zero]; ring
  rw [hsum, PowerSeries.subst_exp_add (by simp [a₁]) (by simp [a₂])]

/-- Specialization of `permExpect_cycleWeightProd_eq_coeff` to $\mathbb{C}$. -/
theorem permExpect_cycleWeightProd_eq_coeff_complex (n : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (z₁ z₂ : ℂ) :
    permExpect n (cycleWeightProd m z₁ z₂) =
      PowerSeries.coeff n (oneSubXPowSeries 1 1 le_rfl (-z₁) *
        oneSubXPowSeries 1 m (by omega) ((-z₂ + z₁) * algebraMap ℚ ℂ (m : ℚ)⁻¹)) :=
  permExpect_cycleWeightProd_eq_coeff n hm z₁ z₂

/-- Specialization of `permExpect_cycleWeightProd_eq_coeff` to $\mathbb{R}$. -/
theorem permExpect_cycleWeightProd_eq_coeff_real (n : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (z₁ z₂ : ℝ) :
    permExpect n (cycleWeightProd m z₁ z₂) =
      PowerSeries.coeff n (oneSubXPowSeries 1 1 le_rfl (-z₁) *
        oneSubXPowSeries 1 m (by omega) ((-z₂ + z₁) * algebraMap ℚ ℝ (m : ℚ)⁻¹)) :=
  permExpect_cycleWeightProd_eq_coeff n hm z₁ z₂

/-- Rescaled generating series for cycle-weight expectations. -/
theorem rescale_permExpect_cycleWeightProd_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] {m : ℕ} (hm : 2 ≤ m) (a z₁ z₂ : R) :
    PowerSeries.mk (fun n ↦ a ^ n * permExpect n (cycleWeightProd m z₁ z₂)) =
      oneSubXPowSeries a 1 le_rfl (-z₁) *
        oneSubXPowSeries (a ^ m) m (by omega) ((-z₂ + z₁) * algebraMap ℚ R (m : ℚ)⁻¹) ∧
    PowerSeries.mk (fun n ↦ a ^ n * permExpect n (cycleWeightProd m z₁ z₂)) =
      (PowerSeries.exp R).subst (PowerSeries.mk fun j ↦
        if j = 0 then 0 else a ^ j * algebraMap ℚ R (j : ℚ)⁻¹ * (if m ∣ j then z₂ else z₁)) := by
  let g : ℕ → R := fun j ↦ if m ∣ j then z₂ else z₁
  have hbase : PowerSeries.mk (fun n ↦ permExpect n (cycleWeightProd m z₁ z₂)) =
      oneSubXPowSeries 1 1 le_rfl (-z₁) *
        oneSubXPowSeries 1 m (by omega) ((-z₂ + z₁) * algebraMap ℚ R (m : ℚ)⁻¹) := by
    ext n; rw [PowerSeries.coeff_mk]
    exact permExpect_cycleWeightProd_eq_coeff n hm z₁ z₂
  have hbase_exp : PowerSeries.mk (fun n ↦ permExpect n (cycleWeightProd m z₁ z₂)) =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (j : ℚ)⁻¹ * g j) := by
    rw [show (fun n ↦ permExpect n (cycleWeightProd m z₁ z₂)) =
        fun n ↦ permExpect n fun π ↦ (π.partition.parts.map g).prod from
      funext fun n ↦ congrArg (permExpect n) (funext fun π ↦ cycleWeightProd_eq_prod_ite m z₁ z₂ π)]
    exact permExpect_prod_parts_eq_coeff_exp g
  have hres : PowerSeries.mk (fun n ↦ a ^ n * permExpect n (cycleWeightProd m z₁ z₂)) =
      PowerSeries.rescale a (PowerSeries.mk fun n ↦ permExpect n (cycleWeightProd m z₁ z₂)) := by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  constructor
  · rw [hres, hbase, map_mul, rescale_oneSubXPowSeries, rescale_oneSubXPowSeries, one_mul,
      pow_one, one_mul]
  · rw [hres, hbase_exp, subst_rescale_exp_eq a (by simp)]
    congr 1; ext j; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hj : j = 0 <;> [simp [hj]; by_cases hmj : m ∣ j <;> simp [g, hj, hmj, mul_assoc]]

end PermutationStats

/-! ### Section 5.4: Bounds on finite divisor sums and binomial partial sums -/

section DivisorAndBinomialBounds

private lemma two_mul_nat_le_four_mul_two_pow (m : ℕ) : 2 * m ≤ 4 * 2 ^ m := by
  rcases Nat.lt_or_ge m 3 with hm | hm; · interval_cases m <;> norm_num
  have := Nat.lt_two_pow_self (n := m); omega

private lemma sum_divisors_two_pow_mul_rpow_le_aux (x : ℝ) (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (2 : ℝ) ^ (n / d) * x ^ d ≤ 8 * x ^ n := by
  have hx0 : 0 ≤ x := by linarith
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · interval_cases n
    · norm_num [Nat.divisors_one]; linarith
    · rw [show (2 : ℕ).divisors = {1, 2} by decide, sum_pair (by decide)]; nlinarith
    · rw [show (3 : ℕ).divisors = {1, 3} by decide, sum_pair (by decide)]
      have h8 : (8 : ℝ) ≤ 2 * x ^ 2 := by nlinarith
      nlinarith
  · have hsplit : n.divisors = insert 1 (insert n (n.divisors.filter fun d ↦ 1 < d ∧ d < n)) := by
      ext d; simp only [mem_insert, mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun h ↦ ?_⟩
      · have := Nat.pos_of_dvd_of_pos hd hn; have := Nat.le_of_dvd hn hd; omega
      · rcases h with rfl | rfl | ⟨⟨hd, hn0⟩, _⟩ <;>
          [exact ⟨one_dvd n, by omega⟩; exact ⟨dvd_rfl, by omega⟩; exact ⟨hd, hn0⟩]
    rw [hsplit, sum_insert (by simp only [mem_insert, mem_filter]; omega),
      sum_insert (by simp only [mem_filter]; omega), Nat.div_one, Nat.div_self hn, pow_one, pow_one]
    have ht1 : (2 : ℝ) ^ n * x ≤ 2 * x ^ n := by
      calc (2 : ℝ) ^ n * x = 2 * (2 : ℝ) ^ (n - 1) * x := by rw [← pow_succ', Nat.sub_add_cancel hn]
        _ ≤ 2 * x ^ (n - 1) * x := by gcongr
        _ = 2 * x ^ n := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    have ht_mid : ∑ d ∈ n.divisors.filter (fun d ↦ 1 < d ∧ d < n),
        (2 : ℝ) ^ (n / d) * x ^ d ≤ 4 * x ^ n := by
      by_cases hp : n.Prime
      · rw [filter_eq_empty_iff.mpr fun d hd _ ↦ by
          rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mem_divisors hd) with rfl | rfl <;> omega,
          sum_empty]; positivity
      · set p := n.minFac; set k := n / p
        have hp2 : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
        have hpk : p * k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
        have hpk_le : p ≤ k := Nat.le_of_mul_le_mul_left
          ((sq p).symm ▸ (Nat.minFac_sq_le_self hn hp).trans_eq hpk.symm) (by omega)
        have hsub : (n.divisors.filter fun d ↦ 1 < d ∧ d < n) ⊆ Icc 2 (n / 2) := fun d hd ↦ by
          rw [mem_filter, Nat.mem_divisors] at hd
          have h1 := Nat.mul_div_cancel' hd.1.1
          have hpos := Nat.div_pos (Nat.le_of_dvd hn hd.1.1) (by omega : 0 < d)
          have hq2 : 2 ≤ n / d := by
            have : n / d ≠ 1 := fun h1' ↦ by rw [h1', mul_one] at h1; omega
            omega
          exact mem_Icc.mpr ⟨hd.2.1, (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
            ((Nat.mul_le_mul_left d hq2).trans_eq h1)⟩
        have hcard := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega :
          (Icc 2 (n / 2)).card ≤ n / 2 - 1)
        have hterm : ∀ d ∈ n.divisors.filter (fun d ↦ 1 < d ∧ d < n),
            (2 : ℝ) ^ (n / d) * x ^ d ≤ (2 : ℝ) ^ p * x ^ k := fun d hd ↦ by
          rw [mem_filter, Nat.mem_divisors] at hd
          have hddvd := hd.1.1; have hdp : p ≤ d := Nat.minFac_le_of_dvd hd.2.1 hddvd
          have h1 := Nat.mul_div_cancel' hddvd
          have h0 := Nat.div_pos (Nat.le_of_dvd hn hddvd) (by omega : 0 < d)
          have hndp : p ≤ n / d := Nat.minFac_le_of_dvd (by
            have : n / d ≠ 1 := fun h ↦ by rw [h, mul_one] at h1; omega
            omega) (Nat.div_dvd_of_dvd hddvd)
          have hdk : d ≤ k := Nat.le_of_mul_le_mul_left
            (by rw [← mul_comm d p, hpk, ← h1]; exact Nat.mul_le_mul_left d hndp) (by omega)
          have hsum_le : d + n / d ≤ p + k := by
            have hprod_z : (d : ℤ) * ((n / d : ℕ) : ℤ) = (p : ℤ) * k := by
              exact_mod_cast h1.trans hpk.symm
            have hz : ((d : ℤ) - p) * (((n / d : ℕ) : ℤ) - p) ≥ 0 :=
              mul_nonneg (by omega) (by omega)
            exact Nat.le_of_mul_le_mul_left (by exact_mod_cast (by nlinarith :
              (p : ℤ) * ((d : ℤ) + ((n / d : ℕ) : ℤ)) ≤ (p : ℤ) * (p + k))) (by omega)
          have hrew : ∀ a b : ℕ, (2 : ℝ) ^ a * x ^ b = (2 : ℝ) ^ (a + b) * (x / 2) ^ b :=
            fun a b ↦ by rw [pow_add, mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]
          rw [hrew (n / d) d, hrew p k]
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ (by linarith) hdk) (by positivity) (by positivity)
        have hnat_bound : (n / 2 - 1) * 2 ^ p ≤ 4 * 2 ^ (n - k) := by
          set m := n - k - p + 1
          have hnk : n - k = (p - 1) * k := by rw [← hpk, Nat.sub_mul, one_mul, mul_comm]
          have hpk_sub : p - 1 ≤ n - k := (by omega : p - 1 ≤ 2 * (p - 1)).trans
            ((Nat.mul_le_mul_right _ (by omega : 2 ≤ k)).trans_eq (by rw [mul_comm, hnk]))
          have hpk_z : (p : ℤ) * k = n := by exact_mod_cast hpk
          have hz : ((p : ℤ) - 2) * ((k : ℤ) - 2) ≥ 0 := mul_nonneg (by omega) (by omega)
          have h2kp : 2 * k + 2 * p ≤ n + 4 := by
            exact_mod_cast (by nlinarith : 2 * (k : ℤ) + 2 * p ≤ n + 4)
          have h2m := (by omega : n - 2 ≤ 2 * m).trans (two_mul_nat_le_four_mul_two_pow m)
          calc (n / 2 - 1) * 2 ^ p = (2 * (n / 2 - 1)) * 2 ^ (p - 1) := by
                nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ]; ring
            _ ≤ (4 * 2 ^ m) * 2 ^ (p - 1) :=
                Nat.mul_le_mul_right _ ((by omega : 2 * (n / 2 - 1) ≤ n - 2).trans h2m)
            _ = 4 * 2 ^ (n - k) := by rw [mul_assoc, ← pow_add, show m + (p - 1) = n - k by omega]
        have hkn : k ≤ n := by rw [← hpk]; exact Nat.le_mul_of_pos_left k (by omega)
        calc ∑ d ∈ n.divisors.filter (fun d ↦ 1 < d ∧ d < n), (2 : ℝ) ^ (n / d) * x ^ d
            ≤ ((n.divisors.filter (fun d ↦ 1 < d ∧ d < n)).card : ℝ) * ((2 : ℝ) ^ p * x ^ k) :=
              (sum_le_sum hterm).trans_eq (by rw [sum_const, nsmul_eq_mul])
          _ ≤ ((n / 2 - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p * x ^ k) := by gcongr
          _ = (((n / 2 - 1) * 2 ^ p : ℕ) : ℝ) * x ^ k := by push_cast; ring
          _ ≤ ((4 * 2 ^ (n - k) : ℕ) : ℝ) * x ^ k := by gcongr
          _ ≤ (4 * x ^ (n - k)) * x ^ k := by push_cast; gcongr
          _ = 4 * x ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
    linarith

/-- **First divisor-sum bound**: for $x \ge 2$ and $n \ge 1$,
$\sum_{d \mid n} 2^{n / d} x^d \le 8 x^n$. -/
theorem sum_divisors_two_pow_mul_rpow_le {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (2 : ℝ) ^ (n / d) * x ^ d ≤ 8 * x ^ n :=
  sum_divisors_two_pow_mul_rpow_le_aux x hx hn

/-- **First divisor-sum bound (antidiagonal form)**: for $x \ge 2$ and $n \ge 1$,
$\sum_{d_1 d_2 = n} 2^{d_1} x^{d_2} \le 8 x^n$. -/
theorem sum_divisorsAntidiagonal_two_pow_mul_pow_le {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.divisorsAntidiagonal n, (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 8 * x ^ n := by
  rw [Nat.sum_divisorsAntidiagonal' (fun d₁ d₂ ↦ (2 : ℝ) ^ d₁ * x ^ d₂)]
  exact sum_divisors_two_pow_mul_rpow_le hx hn

/-- **Second divisor-sum bound**: for $x \ge 2$, $n \ge 1$, and $m \ge 2$ dividing $n$,
$\sum_{d_1 d_2 = n / m} 2^{d_1} x^{d_2} \le 8 x^{n / 2}$. -/
theorem sum_divisorsAntidiagonal_quot_two_pow_mul_rpow_le {x : ℝ} (hx : 2 ≤ x) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 2 ≤ m) (hmn : m ∣ n) :
    ∑ p ∈ Nat.divisorsAntidiagonal (n / m), (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 8 * x ^ ((n : ℝ) / 2) := by
  have h1 := sum_divisorsAntidiagonal_two_pow_mul_pow_le hx
    (Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega))
  have h2nm : 2 * ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (n / m) hm).trans_eq (Nat.mul_div_cancel' hmn)
  have hpow : x ^ (n / m) ≤ x ^ ((n : ℝ) / 2) := (Real.rpow_natCast x (n / m)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  linarith

private lemma sum_ite_eq_single_bound {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) (p₀ : α) (B : ℝ)
    (hB0 : 0 ≤ B) (huniq : ∀ p ∈ S, P p → p = p₀) (hf : ∀ p ∈ S, P p → f p ≤ B) :
    ∑ p ∈ S, (if P p then f p else 0) ≤ B := by
  classical
  calc ∑ p ∈ S, (if P p then f p else 0)
      ≤ ∑ p ∈ S, (if p = p₀ then B else 0) := sum_le_sum fun p hp ↦ by
        split_ifs with hP hp0 <;> [exact hf p hp hP; exact absurd (huniq p hp hP) hp0;
          exact hB0; exact le_rfl]
    _ ≤ B := by rw [sum_ite_eq']; split_ifs <;> linarith

/-- **Proper-divisor sum bound**: for any $x \ge \sqrt{2}$ and $n \ge 1$,
$\sum_{d_1 d_2 = n,\, d_1 \ne n} 2^{d_1} x^{d_2} \le 7 x^n$. -/
theorem sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le {x : ℝ} (hx : Real.sqrt 2 ≤ x) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.1 ≠ n),
      (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 7 * x ^ n := by
  have hx0 : 0 ≤ x := le_trans (Real.sqrt_nonneg 2) hx
  have hx1 : 1 ≤ x := (Real.one_le_sqrt.mpr (by norm_num)).trans hx
  have hxsq : 2 ≤ x ^ 2 := by simpa using pow_le_pow_left₀ (Real.sqrt_nonneg 2) hx 2
  set S := (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.1 ≠ n)
  have hmem : ∀ p ∈ S, p.1 * p.2 = n ∧ 1 ≤ p.1 ∧ 2 ≤ p.2 := fun p hp ↦ by
    rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hp; omega)
    have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hp; omega)
    have hne : p.2 ≠ 1 := fun h ↦ hp.2 (by rw [← hp.1.1, h, mul_one])
    exact ⟨hp.1.1, hp1, by omega⟩
  have hdecomp : ∀ p ∈ S, (2 : ℝ) ^ p.1 * x ^ p.2 =
      (if p.1 = 1 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
      (if p.1 ≠ 1 ∧ p.2 = 2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
      (if p.1 ≠ 1 ∧ p.2 = 3 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
      (if p.1 = 2 ∧ 4 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
      (if 3 ≤ p.1 ∧ 4 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) := fun p hp ↦ by
    obtain ⟨_, hp1, hp2⟩ := hmem p hp
    rcases eq_or_ne p.1 1 with h1 | h1; · simp [h1]
    rcases eq_or_ne p.2 2 with h2 | h2; · simp [h1, h2]
    rcases eq_or_ne p.2 3 with h3 | h3; · simp [h1, h3]
    rcases eq_or_ne p.1 2 with h2' | h2'
    · simp [h2, h3, h2', show 4 ≤ p.2 by omega]
    · simp [h1, h2, h3, h2', show 3 ≤ p.1 by omega, show 4 ≤ p.2 by omega]
  rw [sum_congr rfl hdecomp]; simp only [sum_add_distrib]
  have hs1 : ∑ p ∈ S, (if p.1 = 1 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤ 2 * x ^ n :=
    sum_ite_eq_single_bound S (fun p ↦ p.1 = 1) _ (1, n) (2 * x ^ n) (by positivity)
      (fun p hp h1 ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h1, one_mul] at hprod; ext <;> [exact h1; exact hprod])
      (fun p hp h1 ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h1, one_mul] at hprod; rw [h1, hprod, pow_one])
  have hs2 : ∑ p ∈ S, (if p.1 ≠ 1 ∧ p.2 = 2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤ 2 * x ^ n :=
    sum_ite_eq_single_bound S (fun p ↦ p.1 ≠ 1 ∧ p.2 = 2) _ (n / 2, 2) (2 * x ^ n) (by positivity)
      (fun p hp h ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2] at hprod
        ext
        · rw [← hprod, Nat.mul_div_cancel _ (by omega)]
        · exact h.2)
      (fun p hp h ↦ by
        obtain ⟨hprod, hp1, _⟩ := hmem p hp; rw [h.2] at hprod ⊢
        have h2p : (2 : ℝ) ^ p.1 = 2 * (2 : ℝ) ^ (p.1 - 1) := by
          nth_rw 1 [← Nat.sub_add_cancel hp1]; rw [pow_succ']
        calc (2 : ℝ) ^ p.1 * x ^ 2 = 2 * ((2 : ℝ) ^ (p.1 - 1) * x ^ 2) := by rw [h2p]; ring
          _ ≤ 2 * ((x ^ 2) ^ (p.1 - 1) * x ^ 2) := by gcongr
          _ = 2 * x ^ n := by rw [← pow_mul, ← pow_add, show 2 * (p.1 - 1) + 2 = n by omega])
  have hs3 : ∑ p ∈ S, (if p.1 ≠ 1 ∧ p.2 = 3 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
      if n = 6 then 2 * x ^ n else x ^ n :=
    sum_ite_eq_single_bound S (fun p ↦ p.1 ≠ 1 ∧ p.2 = 3) _ (n / 3, 3) _
      (by split_ifs <;> positivity)
      (fun p hp h ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2] at hprod
        ext
        · rw [← hprod, Nat.mul_div_cancel _ (by omega)]
        · exact h.2)
      (fun p hp h ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; have := h.1; rw [h.2] at hprod ⊢
        split_ifs with hn6
        · rw [show p.1 = 2 by omega, hn6]; have hx3 : 2 ≤ x ^ 3 := by nlinarith
          nlinarith
        · have hp1_ge3 : 3 ≤ p.1 := by
            by_contra hlt; exact hn6 (by rw [← hprod, show p.1 = 2 by omega])
          calc (2 : ℝ) ^ p.1 * x ^ 3 ≤ (x ^ 2) ^ p.1 * x ^ 3 := by gcongr
            _ = x ^ (2 * p.1 + 3) := by rw [← pow_mul, ← pow_add]
            _ ≤ x ^ n := pow_le_pow_right₀ hx1 (by rw [← hprod]; nlinarith))
  have hs4 : ∑ p ∈ S, (if p.1 = 2 ∧ 4 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
      if n = 6 then 0 else x ^ n :=
    sum_ite_eq_single_bound S (fun p ↦ p.1 = 2 ∧ 4 ≤ p.2) _ (2, n / 2) _
      (by split_ifs <;> positivity)
      (fun p hp h ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod
        ext
        · exact h.1
        · rw [← hprod, Nat.mul_div_cancel_left _ (by omega)])
      (fun p hp h ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod ⊢
        split_ifs with hn6
        · exfalso; have := h.2; omega
        · have hx4 : (4 : ℝ) ≤ x ^ p.2 := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le
            (((pow_le_pow_left₀ (by norm_num) hxsq 2).trans_eq (by ring)).trans
              (pow_le_pow_right₀ hx1 h.2))
          calc (2 : ℝ) ^ 2 * x ^ p.2 = 4 * x ^ p.2 := by norm_num
            _ ≤ x ^ p.2 * x ^ p.2 := by gcongr
            _ = x ^ n := by rw [← pow_add, ← two_mul, hprod])
  have hs5 : ∑ p ∈ S, (if 3 ≤ p.1 ∧ 4 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
      if n = 6 then 0 else x ^ n := by
    by_cases hn12 : n < 12
    · rw [sum_eq_zero fun p hp ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp
        rw [ite_eq_right_iff]; intro h; have := Nat.mul_le_mul h.1 h.2; omega]
      split_ifs <;> positivity
    · rw [ite_eq_right (by omega : n ≠ 6)]
      set k := n / 4 - 2; set T := S.filter (fun p ↦ 3 ≤ p.1 ∧ 4 ≤ p.2)
      have hT_sub : T.image Prod.fst ⊆ Icc 3 (n / 4) := fun a ha ↦ by
        rw [mem_image] at ha; obtain ⟨p, hp, rfl⟩ := ha
        rw [mem_filter] at hp; obtain ⟨hprod, _⟩ := hmem p hp.1
        exact mem_Icc.mpr ⟨hp.2.1, (Nat.le_div_iff_mul_le (by omega)).mpr
          ((Nat.mul_le_mul_left p.1 hp.2.2).trans_eq hprod)⟩
      have hinj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁.1 = p₂.1 → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [mem_filter] at hp₁ hp₂
        obtain ⟨h1, _⟩ := hmem p₁ hp₁.1; obtain ⟨h2, _⟩ := hmem p₂ hp₂.1
        ext <;> [exact heq; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁.1)
          (h1.trans (by rw [← heq] at h2; exact h2.symm))]
      have hcard_T := (card_image_of_injOn hinj).symm.trans_le
        ((card_le_card hT_sub).trans (by rw [Nat.card_Icc]; omega : (Icc 3 (n / 4)).card ≤ k))
      have hterm_T : ∀ p ∈ T, (2 : ℝ) ^ p.1 * x ^ p.2 ≤ x ^ ((n + 8) / 2) := fun p hp ↦ by
        rw [mem_filter] at hp; obtain ⟨hprod, _⟩ := hmem p hp.1
        have hprod_z : (p.1 : ℤ) * p.2 = n := by exact_mod_cast hprod
        have hz : ((p.1 : ℤ) - 2) * ((p.2 : ℤ) - 4) ≥ 0 := mul_nonneg (by omega) (by omega)
        have h2z : 2 * (2 * (p.1 : ℤ) + p.2) ≤ (n : ℤ) + 8 := by nlinarith
        exact ((by gcongr : (2 : ℝ) ^ p.1 * x ^ p.2 ≤ (x ^ 2) ^ p.1 * x ^ p.2).trans_eq
          (by rw [← pow_mul, ← pow_add])).trans (pow_le_pow_right₀ hx1 (by omega))
      rw [(sum_filter _ _).symm]
      calc ∑ p ∈ T, (2 : ℝ) ^ p.1 * x ^ p.2
          ≤ (T.card : ℝ) * x ^ ((n + 8) / 2) :=
            (sum_le_sum hterm_T).trans_eq (by rw [sum_const, nsmul_eq_mul])
        _ ≤ ((2 ^ k : ℕ) : ℝ) * x ^ ((n + 8) / 2) := by
            gcongr; exact_mod_cast hcard_T.trans (Nat.lt_two_pow_self (n := k)).le
        _ ≤ (x ^ 2) ^ k * x ^ ((n + 8) / 2) := by push_cast; gcongr
        _ ≤ x ^ n := ((by rw [← pow_mul, ← pow_add, add_comm] :
            (x ^ 2) ^ k * x ^ ((n + 8) / 2) = x ^ ((n + 8) / 2 + 2 * k)).symm ▸
            pow_le_pow_right₀ hx1 (by omega))
  by_cases hn6 : n = 6
  · simp only [hn6, ite_true] at hs3 hs4 hs5; rw [hn6] at hs1 hs2 ⊢; linarith [pow_nonneg hx0 6]
  · simp only [hn6, ite_false] at hs3 hs4 hs5; linarith

/-- **Proper-divisor sum bound (explicit set specialization)**: for
$x \in \{\sqrt{2}, \sqrt{3}, 2, 3\}$ and $n \ge 1$,
$\sum_{d_1 d_2 = n,\, d_1 \ne n} 2^{d_1} x^{d_2} \le 7 x^n$. -/
theorem sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le_set {x : ℝ}
    (hx : x ∈ ({Real.sqrt 2, Real.sqrt 3, 2, 3} : Set ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.1 ≠ n),
      (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 7 * x ^ n := by
  refine sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le ?_ hn
  rcases hx with rfl | rfl | rfl | rfl <;>
    first | exact le_rfl | exact Real.sqrt_le_sqrt (by norm_num) |
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma two_pow_mul_pow_le_rpow_half_of_four_le {x c : ℝ} (hx : 4 ≤ x) (hc : 0 ≤ c)
    {a b n : ℕ} (h2b : 2 * b ≤ n) (hpow : (2 : ℝ) ^ a ≤ c * (2 : ℝ) ^ (n - 2 * b)) :
    (2 : ℝ) ^ a * x ^ b ≤ c * x ^ ((n : ℝ) / 2) := by
  have hx0 : 0 < x := by linarith
  have h4 : (2 : ℝ) ^ (n - 2 * b) = (4 : ℝ) ^ (((n - 2 * b : ℕ) : ℝ) / 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1; ring
  have hsub : ((n - 2 * b : ℕ) : ℝ) / 2 = (n : ℝ) / 2 - (b : ℝ) := by
    rw [Nat.cast_sub h2b, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hexp_nn : 0 ≤ (n : ℝ) / 2 - (b : ℝ) := by
    have : (2 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2b
    linarith
  have hle : (2 : ℝ) ^ (n - 2 * b) ≤ x ^ ((n : ℝ) / 2 - (b : ℝ)) := by
    rw [h4, hsub]; exact Real.rpow_le_rpow (by norm_num) hx hexp_nn
  calc (2 : ℝ) ^ a * x ^ b
      ≤ (c * (2 : ℝ) ^ (n - 2 * b)) * x ^ b := by gcongr
    _ ≤ (c * x ^ ((n : ℝ) / 2 - (b : ℝ))) * x ^ b := by gcongr
    _ = c * x ^ ((n : ℝ) / 2) := by
      rw [mul_assoc, ← Real.rpow_natCast x b, ← Real.rpow_add hx0, sub_add_cancel]

private lemma sum_Icc_half_pow_le (m N : ℕ) :
    ∑ k ∈ Icc m N, ((1 : ℝ) / 2) ^ k ≤ 2 * ((1 : ℝ) / 2) ^ m := by
  induction N with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  | succ N ih =>
    by_cases h : m ≤ N + 1
    · have hsub : Icc m (N + 1) ⊆ (range (N + 2 - m)).image (fun i ↦ m + i) := fun k hk ↦ by
        rw [mem_Icc] at hk
        exact mem_image.mpr ⟨k - m, mem_range.mpr (by omega), by omega⟩
      have hgeom : ∑ i ∈ range (N + 2 - m), ((1 : ℝ) / 2) ^ (m + i) ≤
          2 * ((1 : ℝ) / 2) ^ m := by
        simp_rw [pow_add, ← mul_sum]
        rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
        have hpos : 0 ≤ ((1 : ℝ) / 2) ^ (N + 2 - m) := by positivity
        have h1 : (((1 : ℝ) / 2) ^ (N + 2 - m) - 1) / ((1 : ℝ) / 2 - 1) ≤ 2 := by
          rw [show (((1 : ℝ) / 2) ^ (N + 2 - m) - 1) / ((1 : ℝ) / 2 - 1) =
            2 * (1 - ((1 : ℝ) / 2) ^ (N + 2 - m)) by ring]
          linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]
      calc ∑ k ∈ Icc m (N + 1), ((1 : ℝ) / 2) ^ k
          ≤ ∑ k ∈ (range (N + 2 - m)).image (fun i ↦ m + i), ((1 : ℝ) / 2) ^ k :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ∑ i ∈ range (N + 2 - m), ((1 : ℝ) / 2) ^ (m + i) :=
            sum_image fun _ _ _ _ heq ↦ by omega
        _ ≤ 2 * ((1 : ℝ) / 2) ^ m := hgeom
    · rw [Icc_eq_empty (by omega), sum_empty]; positivity

/-- **Proper-divisor sum bound (Lemma 5.5, Part 2)**: for $x \ge 4$ and $n \ge 1$,
$\sum_{d_1 d_2 = n,\, d_2 < n} 2^{d_1} x^{d_2} \le 10 x^{n/2}$. -/
theorem sum_divisorsAntidiagonal_lt_two_pow_mul_pow_le {x : ℝ} (hx : 4 ≤ x) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.2 < n),
      (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 10 * x ^ ((n : ℝ) / 2) := by
  have hx0 : 0 ≤ x := by linarith
  have hxh : 0 ≤ x ^ ((n : ℝ) / 2) := Real.rpow_nonneg hx0 _
  set S := (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.2 < n)
  have hmem : ∀ p ∈ S, p.1 * p.2 = n ∧ 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ 2 * p.2 ≤ n := fun p hp ↦ by
    rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hp; omega)
    have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hp; omega)
    have hp1_ne1 : p.1 ≠ 1 := fun h1 ↦ by rw [h1, one_mul] at hp; omega
    have h2b : 2 * p.2 ≤ n := (Nat.mul_le_mul_right p.2 (by omega : 2 ≤ p.1)).trans_eq hp.1.1
    exact ⟨hp.1.1, by omega, hp2, h2b⟩
  have hdecomp : ∀ p ∈ S, (2 : ℝ) ^ p.1 * x ^ p.2 =
      (if p.2 = 1 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
      (if p.1 = 2 ∧ 2 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
      (if 3 ≤ p.1 ∧ 2 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) := fun p hp ↦ by
    obtain ⟨_, hp1, hp2, _⟩ := hmem p hp
    rcases eq_or_ne p.2 1 with h1 | h1; · simp [h1]
    rcases eq_or_ne p.1 2 with h2 | h2
    · simp [h1, h2, show 2 ≤ p.2 by omega]
    · simp [h1, h2, show 3 ≤ p.1 by omega, show 2 ≤ p.2 by omega]
  rw [sum_congr rfl hdecomp]; simp only [sum_add_distrib]
  have hs1 : ∑ p ∈ S, (if p.2 = 1 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
      4 * x ^ ((n : ℝ) / 2) :=
    sum_ite_eq_single_bound S (fun p ↦ p.2 = 1) _ (n, 1) (4 * x ^ ((n : ℝ) / 2)) (by positivity)
      (fun p hp h1 ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h1, mul_one] at hprod; ext <;> [exact hprod; exact h1])
      (fun p hp h1 ↦ by
        obtain ⟨hprod, hp1, _, h2b⟩ := hmem p hp; rw [h1, mul_one] at hprod
        refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by norm_num) h2b ?_
        rw [hprod, h1, mul_one]
        have hn2 : 2 ≤ n := by omega
        exact (by rw [← Nat.add_sub_of_le hn2, pow_add]; norm_num :
          (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2)).le)
  have hs2 : ∑ p ∈ S, (if p.1 = 2 ∧ 2 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
      4 * x ^ ((n : ℝ) / 2) :=
    sum_ite_eq_single_bound S (fun p ↦ p.1 = 2 ∧ 2 ≤ p.2) _ (2, n / 2)
      (4 * x ^ ((n : ℝ) / 2)) (by positivity)
      (fun p hp h ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod
        ext <;> [exact h.1; rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]])
      (fun p hp h ↦ by
        obtain ⟨hprod, _, _, h2b⟩ := hmem p hp
        rw [h.1] at hprod
        refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by norm_num) h2b ?_
        rw [h.1, show n - 2 * p.2 = 0 by omega]; norm_num)
  have hs3 : ∑ p ∈ S, (if 3 ≤ p.1 ∧ 2 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
      2 * x ^ ((n : ℝ) / 2) := by
    rcases Nat.lt_or_ge n 12 with hn12 | hn12
    · have huniq : ∀ p ∈ S, (3 ≤ p.1 ∧ 2 ≤ p.2) → p = (if n = 9 then (3, 3) else (n / 2, 2)) :=
        fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp
          have hp2_le3 : p.2 ≤ 3 := by
            have := Nat.mul_le_mul_right p.2 h.1; omega
          rcases (by omega : p.2 = 2 ∨ p.2 = 3) with h2 | h3
          · rw [h2] at hprod
            have hn9 : n ≠ 9 := by omega
            simp only [hn9, ite_false]; ext
            · rw [← hprod, Nat.mul_div_cancel _ (by omega)]
            · exact h2
          · rw [h3] at hprod
            have hp1_eq3 : p.1 = 3 := by omega
            have hn9 : n = 9 := by omega
            simp only [hn9, ite_true]
            ext <;> [exact hp1_eq3; exact h3]
      refine sum_ite_eq_single_bound S (fun p ↦ 3 ≤ p.1 ∧ 2 ≤ p.2) _ _
        (2 * x ^ ((n : ℝ) / 2)) (by positivity) huniq fun p hp h ↦ ?_
      obtain ⟨hprod, _, _, h2b⟩ := hmem p hp
      refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by norm_num) h2b ?_
      have hexp : p.1 ≤ (n - 2 * p.2) + 1 := by
        have hprod_z : (p.1 : ℤ) * p.2 = n := by exact_mod_cast hprod
        have hz : (p.1 : ℤ) + 2 * p.2 ≤ n + 1 := by nlinarith
        omega
      calc (2 : ℝ) ^ p.1 ≤ (2 : ℝ) ^ ((n - 2 * p.2) + 1) := pow_le_pow_right₀ (by norm_num) hexp
        _ = 2 * (2 : ℝ) ^ (n - 2 * p.2) := by rw [pow_succ]; ring
    · set T := S.filter (fun p ↦ 3 ≤ p.1 ∧ 2 ≤ p.2)
      rw [← sum_filter]
      have hT_decomp : ∀ p ∈ T, (2 : ℝ) ^ p.1 * x ^ p.2 =
          (if p.2 = 2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
          (if p.1 = 3 ∧ 3 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
          (if 4 ≤ p.1 ∧ p.2 = 3 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) +
          (if 4 ≤ p.1 ∧ 4 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) := fun p hp ↦ by
        rw [mem_filter] at hp; obtain ⟨_, h3, h2⟩ := hp
        rcases eq_or_ne p.2 2 with hb2 | hb2; · simp [hb2]
        rcases eq_or_ne p.1 3 with ha3 | ha3
        · simp [hb2, ha3, show 3 ≤ p.2 by omega]
        rcases eq_or_ne p.2 3 with hb3 | hb3
        · simp [ha3, hb3, show 4 ≤ p.1 by omega]
        · simp [hb2, ha3, hb3, show 4 ≤ p.1 by omega, show 4 ≤ p.2 by omega]
      rw [sum_congr rfl hT_decomp]; simp only [sum_add_distrib]
      have ht1 : ∑ p ∈ T, (if p.2 = 2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
          (1 / 4) * x ^ ((n : ℝ) / 2) :=
        sum_ite_eq_single_bound T (fun p ↦ p.2 = 2) _ (n / 2, 2) _ (by positivity)
          (fun p hp hb ↦ by
            obtain ⟨hprod, _⟩ := hmem p (mem_filter.mp hp).1
            ext <;> [rw [← hprod, hb, Nat.mul_div_cancel _ (by omega)]; exact hb])
          (fun p hp hb ↦ by
            obtain ⟨hprod, _, _, h2b⟩ := hmem p (mem_filter.mp hp).1
            rw [hb] at hprod
            refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by norm_num) h2b ?_
            have hle : p.1 + 2 ≤ n - 2 * p.2 := by omega
            have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
            rw [pow_add] at h2; linarith)
      have ht2 : ∑ p ∈ T, (if p.1 = 3 ∧ 3 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
          (1 / 2) * x ^ ((n : ℝ) / 2) :=
        sum_ite_eq_single_bound T (fun p ↦ p.1 = 3 ∧ 3 ≤ p.2) _ (3, n / 3) _ (by positivity)
          (fun p hp h ↦ by
            obtain ⟨hprod, _⟩ := hmem p (mem_filter.mp hp).1
            ext <;> [exact h.1; rw [← hprod, h.1, Nat.mul_div_cancel_left _ (by omega)]])
          (fun p hp h ↦ by
            obtain ⟨hprod, _, _, h2b⟩ := hmem p (mem_filter.mp hp).1
            rw [h.1] at hprod
            refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by norm_num) h2b ?_
            have hle : p.1 + 1 ≤ n - 2 * p.2 := by omega
            have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
            rw [pow_succ] at h2; linarith)
      have ht3 : ∑ p ∈ T, (if 4 ≤ p.1 ∧ p.2 = 3 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
          (1 / 4) * x ^ ((n : ℝ) / 2) :=
        sum_ite_eq_single_bound T (fun p ↦ 4 ≤ p.1 ∧ p.2 = 3) _ (n / 3, 3) _ (by positivity)
          (fun p hp h ↦ by
            obtain ⟨hprod, _⟩ := hmem p (mem_filter.mp hp).1
            ext <;> [rw [← hprod, h.2, Nat.mul_div_cancel _ (by omega)]; exact h.2])
          (fun p hp h ↦ by
            obtain ⟨hprod, _, _, h2b⟩ := hmem p (mem_filter.mp hp).1
            rw [h.2] at hprod
            refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by norm_num) h2b ?_
            have hle : p.1 + 2 ≤ n - 2 * p.2 := by omega
            have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
            rw [pow_add] at h2; linarith)
      have ht4 : ∑ p ∈ T, (if 4 ≤ p.1 ∧ 4 ≤ p.2 then (2 : ℝ) ^ p.1 * x ^ p.2 else 0) ≤
          (1 / 8) * x ^ ((n : ℝ) / 2) := by
        set U := T.filter (fun p ↦ 4 ≤ p.1 ∧ 4 ≤ p.2)
        rw [← sum_filter]
        have hterm : ∀ p ∈ U, (2 : ℝ) ^ p.1 * x ^ p.2 ≤
            ((1 : ℝ) / 2) ^ p.2 * x ^ ((n : ℝ) / 2) := fun p hp ↦ by
          obtain ⟨hpT, ha4, hb4⟩ := mem_filter.mp hp
          obtain ⟨hprod, _, _, h2b⟩ := hmem p (mem_filter.mp hpT).1
          refine two_pow_mul_pow_le_rpow_half_of_four_le hx (by positivity) h2b ?_
          have hprod_z : (p.1 : ℤ) * p.2 = n := by exact_mod_cast hprod
          have hz : (p.1 : ℤ) + 3 * p.2 ≤ n := by nlinarith
          have hle : p.1 + p.2 ≤ n - 2 * p.2 := by omega
          have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
          rw [pow_add] at h2
          have h2p : (0 : ℝ) < (2 : ℝ) ^ p.2 := by positivity
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ h2p]; linarith
        have hinj : Set.InjOn Prod.snd (U : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
          obtain ⟨h1, _, hb1, _⟩ := hmem p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
          obtain ⟨h2, _⟩ := hmem p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1
          ext
          · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁.2)
              (h1.trans (by rw [heq]; exact h2.symm))
          · exact heq
        have himg : U.image Prod.snd ⊆ Icc 4 n := fun b hb ↦ by
          obtain ⟨p, hpU, rfl⟩ := mem_image.mp hb
          obtain ⟨hpT, _, hb4⟩ := mem_filter.mp hpU
          obtain ⟨_, _, _, h2b⟩ := hmem p (mem_filter.mp hpT).1
          exact mem_Icc.mpr ⟨hb4, by omega⟩
        calc ∑ p ∈ U, (2 : ℝ) ^ p.1 * x ^ p.2
            ≤ ∑ p ∈ U, ((1 : ℝ) / 2) ^ p.2 * x ^ ((n : ℝ) / 2) := sum_le_sum hterm
          _ = (∑ p ∈ U, ((1 : ℝ) / 2) ^ p.2) * x ^ ((n : ℝ) / 2) := (sum_mul ..).symm
          _ = (∑ b ∈ U.image Prod.snd, ((1 : ℝ) / 2) ^ b) * x ^ ((n : ℝ) / 2) := by
            rw [sum_image hinj]
          _ ≤ (∑ b ∈ Icc 4 n, ((1 : ℝ) / 2) ^ b) * x ^ ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right
              (sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) hxh
          _ ≤ (2 * ((1 : ℝ) / 2) ^ 4) * x ^ ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (sum_Icc_half_pow_le 4 n) hxh
          _ = (1 / 8) * x ^ ((n : ℝ) / 2) := by norm_num
      linarith
  linarith

private lemma sum_divisorsAntidiagonal_gt_one_lt_two_pow_sum_le_small {n : ℕ} (hn18 : n < 18) :
    (∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n),
      2 ^ (p.1 + p.2)) ^ 2 ≤ 144 * 2 ^ n := by
  interval_cases n <;> decide

private lemma sum_divisorsAntidiagonal_gt_one_lt_two_pow_sum_le (n : ℕ) :
    ∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n),
      (2 : ℝ) ^ (p.1 + p.2) ≤ 12 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have h2h : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  rcases Nat.lt_or_ge n 18 with hn18 | hn18
  · have hnat := sum_divisorsAntidiagonal_gt_one_lt_two_pow_sum_le_small hn18
    have hsq : (∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n),
        (2 : ℝ) ^ (p.1 + p.2)) ^ 2 ≤ (12 * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
      have hcast : ((∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n),
          2 ^ (p.1 + p.2)) ^ 2 : ℝ) ≤ (144 * 2 ^ n : ℝ) := by exact_mod_cast hnat
      have hrhs : (12 * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = 144 * (2 : ℝ) ^ n := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hrhs]; simpa [Nat.cast_sum, Nat.cast_pow] using hcast
    exact le_of_sq_le_sq hsq (by positivity)
  · set S := (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n)
    have hmem : ∀ p ∈ S, p.1 * p.2 = n ∧ 2 ≤ p.1 ∧ 2 ≤ p.2 := fun p hp ↦ by
      rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hp
      have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hp; omega)
      have hp1_ne : p.1 ≠ 1 := fun h1 ↦ by rw [h1, one_mul] at hp; omega
      exact ⟨hp.1.1, by omega, hp.2.1⟩
    have hbound : ∀ {m : ℕ} {c : ℝ}, 0 ≤ c →
        (2 : ℝ) ^ (2 * m) ≤ c ^ 2 * (2 : ℝ) ^ n →
        (2 : ℝ) ^ m ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) := fun {m c} hc hsq ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ← pow_mul, mul_comm m 2,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num), show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact hsq
    have hdecomp : ∀ p ∈ S, (2 : ℝ) ^ (p.1 + p.2) =
        (if p.1 = 2 then (2 : ℝ) ^ (p.1 + p.2) else 0) +
        (if 3 ≤ p.1 ∧ p.2 = 2 then (2 : ℝ) ^ (p.1 + p.2) else 0) +
        (if p.1 = 3 ∧ 3 ≤ p.2 then (2 : ℝ) ^ (p.1 + p.2) else 0) +
        (if 4 ≤ p.1 ∧ p.2 = 3 then (2 : ℝ) ^ (p.1 + p.2) else 0) +
        (if 4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.1 ≤ p.2 then (2 : ℝ) ^ (p.1 + p.2) else 0) +
        (if 4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.2 < p.1 then (2 : ℝ) ^ (p.1 + p.2) else 0) := fun p hp ↦ by
      obtain ⟨_, ha2, hb2⟩ := hmem p hp
      rcases eq_or_ne p.1 2 with ha | ha; · simp [ha]
      rcases eq_or_ne p.2 2 with hb | hb; · simp [ha, hb, show 3 ≤ p.1 by omega]
      rcases eq_or_ne p.1 3 with ha3 | ha3; · simp [hb, ha3, show 3 ≤ p.2 by omega]
      rcases eq_or_ne p.2 3 with hb3 | hb3; · simp [ha, ha3, hb3, show 4 ≤ p.1 by omega]
      rcases le_or_gt p.1 p.2 with hle | hlt
      · simp [ha, hb, ha3, hb3, hle, not_lt.mpr hle, show 4 ≤ p.1 by omega, show 4 ≤ p.2 by omega]
      · simp [ha, hb, ha3, hb3, hlt, not_le.mpr hlt, show 4 ≤ p.1 by omega, show 4 ≤ p.2 by omega]
    rw [sum_congr rfl hdecomp]; simp only [sum_add_distrib]
    have hs1 : ∑ p ∈ S, (if p.1 = 2 then (2 : ℝ) ^ (p.1 + p.2) else 0) ≤
        4 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
      sum_ite_eq_single_bound S (fun p ↦ p.1 = 2) _ (2, n / 2) _ (by positivity)
        (fun p hp ha ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp
          ext <;> [exact ha; rw [← hprod, ha, Nat.mul_div_cancel_left _ (by omega)]])
        (fun p hp ha ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp; rw [ha] at hprod
          refine hbound (by norm_num) ?_
          rw [show 2 * (p.1 + p.2) = 4 + n by omega, pow_add]; norm_num)
    have hs2 : ∑ p ∈ S, (if 3 ≤ p.1 ∧ p.2 = 2 then (2 : ℝ) ^ (p.1 + p.2) else 0) ≤
        4 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
      sum_ite_eq_single_bound S (fun p ↦ 3 ≤ p.1 ∧ p.2 = 2) _ (n / 2, 2) _ (by positivity)
        (fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp
          ext <;> [rw [← hprod, h.2, Nat.mul_div_cancel _ (by omega)]; exact h.2])
        (fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2] at hprod
          refine hbound (by norm_num) ?_
          rw [show 2 * (p.1 + p.2) = 4 + n by omega, pow_add]; norm_num)
    have hs3 : ∑ p ∈ S, (if p.1 = 3 ∧ 3 ≤ p.2 then (2 : ℝ) ^ (p.1 + p.2) else 0) ≤
        1 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
      sum_ite_eq_single_bound S (fun p ↦ p.1 = 3 ∧ 3 ≤ p.2) _ (3, n / 3) _ (by positivity)
        (fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp
          ext <;> [exact h.1; rw [← hprod, h.1, Nat.mul_div_cancel_left _ (by omega)]])
        (fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod
          refine hbound (by norm_num) ?_
          rw [one_pow, one_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))
    have hs4 : ∑ p ∈ S, (if 4 ≤ p.1 ∧ p.2 = 3 then (2 : ℝ) ^ (p.1 + p.2) else 0) ≤
        1 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
      sum_ite_eq_single_bound S (fun p ↦ 4 ≤ p.1 ∧ p.2 = 3) _ (n / 3, 3) _ (by positivity)
        (fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp
          ext <;> [rw [← hprod, h.2, Nat.mul_div_cancel _ (by omega)]; exact h.2])
        (fun p hp h ↦ by
          obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2] at hprod
          refine hbound (by norm_num) ?_
          rw [one_pow, one_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))
    have hs5 : ∑ p ∈ S, (if 4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.1 ≤ p.2 then (2 : ℝ) ^ (p.1 + p.2) else 0) ≤
        1 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      set U := S.filter (fun p ↦ 4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.1 ≤ p.2)
      rw [← sum_filter]
      have hterm : ∀ p ∈ U, (2 : ℝ) ^ (p.1 + p.2) ≤
          ((1 : ℝ) / 2) ^ (p.2 - 4) * (2 : ℝ) ^ ((n : ℝ) / 2) := fun p hp ↦ by
        obtain ⟨hpS, ha4, hb4, hle⟩ := mem_filter.mp hp
        obtain ⟨hprod, _⟩ := hmem p hpS
        refine hbound (by positivity) ?_
        have hprod_z : (p.1 : ℤ) * p.2 = n := by exact_mod_cast hprod
        have hz : 2 * (p.1 : ℤ) + 4 * p.2 - 8 ≤ n := by nlinarith
        have hexp : 2 * (p.1 + p.2) + 2 * (p.2 - 4) ≤ n := by omega
        have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        rw [pow_add] at h2
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (p.2 - 4)) := by positivity
        rw [one_div, ← pow_mul, mul_comm (p.2 - 4) 2, inv_pow, inv_mul_eq_div, le_div_iff₀ hpos]
        linarith
      have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - 4) (U : Set (ℕ × ℕ)) :=
        fun p₁ hp₁ p₂ hp₂ heq ↦ by
          dsimp only at heq
          obtain ⟨hpS1, _, hb1, _⟩ := mem_filter.mp hp₁
          obtain ⟨hpS2, _, hb2, _⟩ := mem_filter.mp hp₂
          have hb_eq : p₁.2 = p₂.2 := by omega
          obtain ⟨h1, _⟩ := hmem p₁ hpS1; obtain ⟨h2, _⟩ := hmem p₂ hpS2
          ext
          · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁.2)
              (h1.trans (by rw [hb_eq]; exact h2.symm))
          · exact hb_eq
      have himg : U.image (fun p ↦ p.2 - 4) ⊆ Icc 1 n := fun k hk ↦ by
        obtain ⟨p, hpU, rfl⟩ := mem_image.mp hk
        obtain ⟨hpS, ha4, hb4, hle⟩ := mem_filter.mp hpU
        obtain ⟨hprod, _⟩ := hmem p hpS
        have hb5 : 5 ≤ p.2 := by
          by_contra hlt5; have : p.1 = 4 ∧ p.2 = 4 := by omega
          rw [this.1, this.2] at hprod; omega
        have hle_n : p.2 ≤ n := (Nat.le_mul_of_pos_left p.2 (by omega : 0 < p.1)).trans_eq hprod
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ p ∈ U, (2 : ℝ) ^ (p.1 + p.2)
          ≤ ∑ p ∈ U, ((1 : ℝ) / 2) ^ (p.2 - 4) * (2 : ℝ) ^ ((n : ℝ) / 2) := sum_le_sum hterm
        _ = (∑ p ∈ U, ((1 : ℝ) / 2) ^ (p.2 - 4)) * (2 : ℝ) ^ ((n : ℝ) / 2) := (sum_mul ..).symm
        _ = (∑ k ∈ U.image (fun p ↦ p.2 - 4), ((1 : ℝ) / 2) ^ k) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [sum_image hinj]
        _ ≤ (∑ k ∈ Icc 1 n, ((1 : ℝ) / 2) ^ k) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) h2h
        _ ≤ (2 * ((1 : ℝ) / 2) ^ 1) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (sum_Icc_half_pow_le 1 n) h2h
        _ = 1 * (2 : ℝ) ^ ((n : ℝ) / 2) := by norm_num
    have hs6 : ∑ p ∈ S, (if 4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.2 < p.1 then (2 : ℝ) ^ (p.1 + p.2) else 0) ≤
        1 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      set U := S.filter (fun p ↦ 4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.2 < p.1)
      rw [← sum_filter]
      have hterm : ∀ p ∈ U, (2 : ℝ) ^ (p.1 + p.2) ≤
          ((1 : ℝ) / 2) ^ (p.1 - 4) * (2 : ℝ) ^ ((n : ℝ) / 2) := fun p hp ↦ by
        obtain ⟨hpS, ha4, hb4, hlt⟩ := mem_filter.mp hp
        obtain ⟨hprod, _⟩ := hmem p hpS
        refine hbound (by positivity) ?_
        have hprod_z : (p.1 : ℤ) * p.2 = n := by exact_mod_cast hprod
        have hz : 4 * (p.1 : ℤ) + 2 * p.2 - 8 ≤ n := by nlinarith
        have hexp : 2 * (p.1 + p.2) + 2 * (p.1 - 4) ≤ n := by omega
        have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        rw [pow_add] at h2
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (p.1 - 4)) := by positivity
        rw [one_div, ← pow_mul, mul_comm (p.1 - 4) 2, inv_pow, inv_mul_eq_div, le_div_iff₀ hpos]
        linarith
      have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 - 4) (U : Set (ℕ × ℕ)) :=
        fun p₁ hp₁ p₂ hp₂ heq ↦ by
          dsimp only at heq
          obtain ⟨hpS1, ha1, _, _⟩ := mem_filter.mp hp₁
          obtain ⟨hpS2, ha2, _, _⟩ := mem_filter.mp hp₂
          have ha_eq : p₁.1 = p₂.1 := by omega
          obtain ⟨h1, _⟩ := hmem p₁ hpS1; obtain ⟨h2, _⟩ := hmem p₂ hpS2
          ext
          · exact ha_eq
          · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁.1)
              (h1.trans (by rw [ha_eq]; exact h2.symm))
      have himg : U.image (fun p ↦ p.1 - 4) ⊆ Icc 1 n := fun k hk ↦ by
        obtain ⟨p, hpU, rfl⟩ := mem_image.mp hk
        obtain ⟨hpS, ha4, hb4, hlt⟩ := mem_filter.mp hpU
        obtain ⟨hprod, _⟩ := hmem p hpS
        have hle_n : p.1 ≤ n := (Nat.le_mul_of_pos_right p.1 (by omega : 0 < p.2)).trans_eq hprod
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ p ∈ U, (2 : ℝ) ^ (p.1 + p.2)
          ≤ ∑ p ∈ U, ((1 : ℝ) / 2) ^ (p.1 - 4) * (2 : ℝ) ^ ((n : ℝ) / 2) := sum_le_sum hterm
        _ = (∑ p ∈ U, ((1 : ℝ) / 2) ^ (p.1 - 4)) * (2 : ℝ) ^ ((n : ℝ) / 2) := (sum_mul ..).symm
        _ = (∑ k ∈ U.image (fun p ↦ p.1 - 4), ((1 : ℝ) / 2) ^ k) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [sum_image hinj]
        _ ≤ (∑ k ∈ Icc 1 n, ((1 : ℝ) / 2) ^ k) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) h2h
        _ ≤ (2 * ((1 : ℝ) / 2) ^ 1) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (sum_Icc_half_pow_le 1 n) h2h
        _ = 1 * (2 : ℝ) ^ ((n : ℝ) / 2) := by norm_num
    linarith

/-- **Proper-divisor sum bound with exponential term (Lemma 5.6, Part 2)**: for
$x \in \{2, 3\}$ and $n \ge 1$,
$\sum_{d_1 d_2 = n,\, 1 < d_2 < n} 2^{d_1} x^{d_2} + 1.4^n x \le 14 x^{n/2}$. -/
theorem sum_divisorsAntidiagonal_gt_one_lt_two_pow_mul_pow_add_le {x : ℝ}
    (hx : x ∈ ({2, 3} : Set ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n),
      (2 : ℝ) ^ p.1 * x ^ p.2) + (1.4 : ℝ) ^ n * x ≤ 14 * x ^ ((n : ℝ) / 2) := by
  have hx2 : 2 ≤ x := by rcases hx with rfl | rfl <;> norm_num
  have hx3 : x ≤ 3 := by rcases hx with rfl | rfl <;> norm_num
  have hx0 : 0 < x := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hemp : ((Nat.divisorsAntidiagonal 1).filter (fun p ↦ 1 < p.2 ∧ p.2 < 1)) = ∅ := by
      ext p; simp; omega
    rw [hemp, sum_empty, zero_add, pow_one]
    have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  · set S := (Nat.divisorsAntidiagonal n).filter (fun p ↦ 1 < p.2 ∧ p.2 < n)
    have hterm : ∀ p ∈ S, (2 : ℝ) ^ p.1 * x ^ p.2 ≤
        (2 : ℝ) ^ (p.1 + p.2) * (x ^ ((n : ℝ) / 2) / (2 : ℝ) ^ ((n : ℝ) / 2)) := fun p hp ↦ by
      rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hp
      have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hp; omega)
      have hp1_ne : p.1 ≠ 1 := fun h1 ↦ by rw [h1, one_mul] at hp; omega
      have h2b : 2 * p.2 ≤ n := (Nat.mul_le_mul_right p.2 (by omega : 2 ≤ p.1)).trans_eq hp.1.1
      have hexp_nn : 0 ≤ (n : ℝ) / 2 - (p.2 : ℝ) := by
        have : (2 : ℝ) * (p.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2b
        linarith
      have hratio : (2 : ℝ) ^ ((n : ℝ) / 2 - (p.2 : ℝ)) ≤ x ^ ((n : ℝ) / 2 - (p.2 : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) hx2 hexp_nn
      have hxb : x ^ p.2 * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ p.2 * x ^ ((n : ℝ) / 2) := by
        have h1 : (2 : ℝ) ^ ((n : ℝ) / 2) =
            (2 : ℝ) ^ p.2 * (2 : ℝ) ^ ((n : ℝ) / 2 - (p.2 : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) p.2, ← Real.rpow_add (by norm_num), add_sub_cancel]
        have h2 : x ^ ((n : ℝ) / 2) = x ^ p.2 * x ^ ((n : ℝ) / 2 - (p.2 : ℝ)) := by
          rw [← Real.rpow_natCast x p.2, ← Real.rpow_add hx0, add_sub_cancel]
        rw [h1, h2]
        calc x ^ p.2 * ((2 : ℝ) ^ p.2 * (2 : ℝ) ^ ((n : ℝ) / 2 - (p.2 : ℝ)))
            = (x ^ p.2 * (2 : ℝ) ^ p.2) * (2 : ℝ) ^ ((n : ℝ) / 2 - (p.2 : ℝ)) := by ring
          _ ≤ (x ^ p.2 * (2 : ℝ) ^ p.2) * x ^ ((n : ℝ) / 2 - (p.2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (2 : ℝ) ^ p.2 * (x ^ p.2 * x ^ ((n : ℝ) / 2 - (p.2 : ℝ))) := by ring
      rw [mul_div_assoc', le_div_iff₀ h2pos, pow_add]
      calc (2 : ℝ) ^ p.1 * x ^ p.2 * (2 : ℝ) ^ ((n : ℝ) / 2)
          = (2 : ℝ) ^ p.1 * (x ^ p.2 * (2 : ℝ) ^ ((n : ℝ) / 2)) := by ring
        _ ≤ (2 : ℝ) ^ p.1 * ((2 : ℝ) ^ p.2 * x ^ ((n : ℝ) / 2)) := by gcongr
        _ = (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2 * x ^ ((n : ℝ) / 2) := by ring
    have hsum : ∑ p ∈ S, (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 12 * x ^ ((n : ℝ) / 2) := by
      calc ∑ p ∈ S, (2 : ℝ) ^ p.1 * x ^ p.2
          ≤ ∑ p ∈ S, (2 : ℝ) ^ (p.1 + p.2) * (x ^ ((n : ℝ) / 2) / (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            sum_le_sum hterm
        _ = (∑ p ∈ S, (2 : ℝ) ^ (p.1 + p.2)) * (x ^ ((n : ℝ) / 2) / (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            (sum_mul ..).symm
        _ ≤ (12 * (2 : ℝ) ^ ((n : ℝ) / 2)) * (x ^ ((n : ℝ) / 2) / (2 : ℝ) ^ ((n : ℝ) / 2)) := by
            gcongr; exact sum_divisorsAntidiagonal_gt_one_lt_two_pow_sum_le n
        _ = 12 * x ^ ((n : ℝ) / 2) := by field_simp
    have h14 : (1.4 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      have hsq : (1.4 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hx0.le]; norm_num; linarith
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg hx0.le _)
    have hexp_term : (1.4 : ℝ) ^ n * x ≤ 2 * x ^ ((n : ℝ) / 2) := by
      have hn_sub : n = 2 + (n - 2) := by omega
      have hrpow_eq : (x ^ ((1 : ℝ) / 2)) ^ (n - 2) * x = x ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) (n - 2), ← Real.rpow_mul hx0.le]
        conv_lhs => arg 2; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]
        congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
      calc (1.4 : ℝ) ^ n * x = (1.4 : ℝ) ^ 2 * (1.4 : ℝ) ^ (n - 2) * x := by
            conv_lhs => rw [hn_sub, pow_add]
        _ ≤ 2 * (x ^ ((1 : ℝ) / 2)) ^ (n - 2) * x := by
            have hpow := pow_le_pow_left₀ (by norm_num) h14 (n - 2)
            nlinarith [pow_nonneg (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2)) (n - 2)]
        _ = 2 * ((x ^ ((1 : ℝ) / 2)) ^ (n - 2) * x) := by ring
        _ = 2 * x ^ ((n : ℝ) / 2) := by rw [hrpow_eq]
    linarith

private lemma six_mul_sum_choose_range_four (n : ℕ) :
    6 * ∑ i ∈ range 4, n.choose i = n ^ 3 + 5 * n + 6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsum : ∑ i ∈ range 4, (n + 1).choose i =
        (∑ i ∈ range 4, n.choose i) + (n.choose 0 + n.choose 1 + n.choose 2) := by
      simp only [sum_range_succ, range_zero, sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_succ_succ]; ring
    have hch2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hstep : 6 * (n.choose 0 + n.choose 1 + n.choose 2) = 3 * n ^ 2 + 3 * n + 6 := by
      rw [Nat.choose_zero_right, Nat.choose_one_right]
      calc 6 * (1 + n + n.choose 2) = 6 + 6 * n + 3 * (2 * n.choose 2) := by ring
        _ = 6 + 6 * n + 3 * (n * (n - 1)) := by rw [hch2]
        _ = 3 * n ^ 2 + 3 * n + 6 := by cases n with | zero => simp | succ k => simp; ring
    rw [hsum, mul_add, ih, hstep]; ring

/-- **Cubic-binomial exponential bound**: for every $n \ge 1$,
$\sum_{i=0}^{3} \binom{n}{i} \le 7 \cdot 1.4^n$. -/
theorem sum_choose_three_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range 4, (n.choose i : ℝ)) ≤ 7 * (1.4 : ℝ) ^ n := by
  have hnat : (n ^ 3 + 5 * n + 6) * 5 ^ n ≤ 42 * 7 ^ n := by
    rcases Nat.lt_or_ge n 10 with hn10 | hn10; · interval_cases n <;> norm_num
    clear hn; induction n, hn10 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hpoly : 5 * ((m + 10 + 1) ^ 3 + 5 * (m + 10 + 1) + 6) ≤
          7 * ((m + 10) ^ 3 + 5 * (m + 10) + 6) := by
        rw [show 7 * ((m + 10) ^ 3 + 5 * (m + 10) + 6) =
          5 * ((m + 10 + 1) ^ 3 + 5 * (m + 10 + 1) + 6) +
            (2 * m ^ 3 + 45 * m ^ 2 + 295 * m + 432) by ring]; omega
      calc ((m + 10 + 1) ^ 3 + 5 * (m + 10 + 1) + 6) * 5 ^ (m + 10 + 1)
          = (5 * ((m + 10 + 1) ^ 3 + 5 * (m + 10 + 1) + 6)) * 5 ^ (m + 10) := by
            rw [pow_succ]; ring
        _ ≤ (7 * ((m + 10) ^ 3 + 5 * (m + 10) + 6)) * 5 ^ (m + 10) := Nat.mul_le_mul_right _ hpoly
        _ ≤ 7 * (42 * 7 ^ (m + 10)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 7 ih
        _ = 42 * 7 ^ (m + 10 + 1) := by rw [pow_succ]; ring
  have hsum_r : 6 * (∑ i ∈ range 4, (n.choose i : ℝ)) * (5 : ℝ) ^ n ≤ 42 * (7 : ℝ) ^ n := by
    have hcast : ((6 * ∑ i ∈ range 4, n.choose i : ℕ) : ℝ) * 5 ^ n ≤ 42 * 7 ^ n := by
      rw [six_mul_sum_choose_range_four n]; exact_mod_cast hnat
    simpa [Nat.cast_sum] using hcast
  rw [show (1.4 : ℝ) = (7 : ℝ) / 5 by norm_num, div_pow]
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ n := by positivity
  calc ∑ i ∈ range 4, (n.choose i : ℝ)
      = (6 * (∑ i ∈ range 4, (n.choose i : ℝ)) * (5 : ℝ) ^ n) / (6 * (5 : ℝ) ^ n) := by field_simp
    _ ≤ (42 * (7 : ℝ) ^ n) / (6 * (5 : ℝ) ^ n) := by gcongr
    _ = 7 * ((7 : ℝ) ^ n / (5 : ℝ) ^ n) := by ring

end DivisorAndBinomialBounds

end Papers.arxiv_1810_00483

module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Probability.UniformSampling

/-!
# Definitions and Sub-Gaussian Norms for Root-of-Unity Subset Sums

Foundational definitions and general probability inequalities for the complex-valued discrete
random variables $X_l(m, N) = U_l(m, N) + i V_l(m, N)$ obtained by summing $m$ elements sampled
uniformly without replacement from the multiset
$\Phi(l, N) = \{ e^{-i 2 n l \pi / N} : n = 1, \dots, N \}$.

## Main declarations

* **Roots of unity**: `rootUnit`, `norm_rootUnit`, `rootUnit_zero`, `rootUnit_freq_zero`,
  `rootUnit_eq_pow`, `rootUnit_N`, `rootUnit_re`, `rootUnit_im`, `sum_rootUnit_Icc_eq_zero`,
  `sum_rootUnit_sq_Icc_eq_zero`, `phiMultiset`, `phiMultiset_card`, `phiMultiset_zero`.
* **Sample space and uniform measure**: `SubsetOmega`, `subsetOmegaEquiv`,
  `fintypeCard_subsetOmega`, `nonempty_subsetOmega`, `uniformSubsetMeasure`,
  `isProbabilityMeasure_uniformSubsetMeasure`, `integral_uniformSubsetMeasure`.
* **Subset-sum random variables**: `rvX`, `rvU`, `rvV`, `rvX_eq_re_add_im`, `norm_sq_rvX_eq`,
  `norm_rvX_le`, `abs_rvU_le`, `abs_rvV_le`, `measureReal_rvX_eq`.
* **Sub-Gaussian tail, Orlicz, and moment norms**: `IsSubGaussianTail`, `subGaussianNormPrime`,
  `subGaussianNormPrime_eq_psiOrliczNorm_two`, `psiOrliczNorm_two_le_of_abs_le`,
  `sqrt_integral_sq_div_log_two_le_psiOrliczNorm_two`, `isSubGaussianTail_of_memOrliczPsi_two`,
  `subGaussianNormMoment`, `subGaussianNormMoment_le_of_abs_le`.

## Source correspondence

`main.tex` (`arXiv:1803.04521v1`), Sections 1–2 (Eq. (1)–(3), Definition 1.1, and the
sub-Gaussian tail, Orlicz, and moment norms in Section 2).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1803_04521

/-! ### Roots of unity and the multiset `Φ(l, N)` -/

section RootsOfUnity

/-- The $n$-th root-of-unity unit $\exp(-i \cdot 2 \pi n l / N)$ in $\mathbb{C}$. -/
def rootUnit (N l n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) * (l : ℂ) / (N : ℂ))

/-- Definitional expansion of `rootUnit`. -/
lemma rootUnit_def (N l n : ℕ) :
    rootUnit N l n = Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) * (l : ℂ) / (N : ℂ)) :=
  rfl

private lemma rootUnit_arg_eq (N l n : ℕ) :
    -Complex.I * 2 * Real.pi * (n : ℂ) * (l : ℂ) / (N : ℂ) =
      ((-(2 * Real.pi * (n : ℝ) * (l : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- Every `rootUnit N l n` has complex norm `1`. -/
@[simp, grind =]
theorem norm_rootUnit (N l n : ℕ) : ‖rootUnit N l n‖ = 1 := by
  rw [rootUnit_def, rootUnit_arg_eq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- At `n = 0`, `rootUnit N l 0 = 1`. -/
@[simp, grind =]
theorem rootUnit_zero (N l : ℕ) : rootUnit N l 0 = 1 := by
  simp [rootUnit_def]

/-- At frequency `l = 0`, `rootUnit N 0 n = 1`. -/
@[simp, grind =]
theorem rootUnit_freq_zero (N n : ℕ) : rootUnit N 0 n = 1 := by
  simp [rootUnit_def]

/-- Multiplicative power representation `rootUnit N l n = (rootUnit N l 1) ^ n` for `N ≠ 0`. -/
theorem rootUnit_eq_pow {N : ℕ} (hN : N ≠ 0) (l n : ℕ) :
    rootUnit N l n = (rootUnit N l 1) ^ n := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [rootUnit_def, rootUnit_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hN0]

/-- Periodicity `rootUnit N l N = 1` for `N ≠ 0`. -/
@[simp]
theorem rootUnit_N {N : ℕ} (hN : N ≠ 0) (l : ℕ) : rootUnit N l N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [rootUnit_def, show -Complex.I * 2 * Real.pi * (N : ℂ) * (l : ℂ) / (N : ℂ) =
      ((-l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast
    field_simp [hN0]]
  exact Complex.exp_int_mul_two_pi_mul_I (-l)

/-- Real part of `rootUnit N l n`. -/
theorem rootUnit_re (N l n : ℕ) :
    (rootUnit N l n).re = Real.cos (2 * Real.pi * (n : ℝ) * (l : ℝ) / (N : ℝ)) := by
  rw [rootUnit_def, rootUnit_arg_eq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Imaginary part of `rootUnit N l n`. -/
theorem rootUnit_im (N l n : ℕ) :
    (rootUnit N l n).im = -Real.sin (2 * Real.pi * (n : ℝ) * (l : ℝ) / (N : ℝ)) := by
  rw [rootUnit_def, rootUnit_arg_eq, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma rootUnit_one_ne_one_of_not_dvd {N k : ℕ} (hN : N ≠ 0) (hk : ¬ N ∣ k) :
    rootUnit N k 1 ≠ 1 := by
  intro heq
  rw [rootUnit_def, Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hmul : (-Complex.I * 2 * Real.pi * 1 * (k : ℂ) / (N : ℂ)) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by simpa using hm
  have hdiv : -(k : ℂ) / (N : ℂ) = (m : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc -(k : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I)
        = -Complex.I * 2 * Real.pi * 1 * (k : ℂ) / (N : ℂ) := by ring
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hmul
  have hZ : -(k : ℤ) = m * (N : ℤ) := Int.cast_injective (α := ℂ) (by
    push_cast
    exact (div_eq_iff hN0).mp hdiv)
  have hdvdZ : (N : ℤ) ∣ -(k : ℤ) := ⟨m, by linarith⟩
  exact hk (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvdZ))

private lemma sum_rootUnit_Icc_eq_zero_of_not_dvd {N k : ℕ} (hN : N ≠ 0) (hk : ¬ N ∣ k) :
    ∑ n ∈ Finset.Icc 1 N, rootUnit N k n = 0 := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hIcc : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hN_not_mem : N ∉ Finset.Ico 1 N := by simp
  have h0_not_mem : 0 ∉ Finset.Ico 1 N := by simp
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, rootUnit N k n =
      ∑ n ∈ Finset.range N, (rootUnit N k 1) ^ n := by
    rw [hIcc, Finset.sum_insert hN_not_mem, hrange, Finset.sum_insert h0_not_mem,
      rootUnit_N hN k, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact rootUnit_eq_pow hN k n
  rw [hsum_eq, geom_sum_eq (rootUnit_one_ne_one_of_not_dvd hN hk), ← rootUnit_eq_pow hN,
    rootUnit_N hN k, sub_self, zero_div]

/-- For `1 ≤ l ≤ N - 1` and `N ≠ 0`, the roots of unity over `{1, ..., N}` sum to `0`. -/
theorem sum_rootUnit_Icc_eq_zero {N l : ℕ} (hN : N ≠ 0) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1) :
    ∑ n ∈ Finset.Icc 1 N, rootUnit N l n = 0 := by
  refine sum_rootUnit_Icc_eq_zero_of_not_dvd hN fun hdvd ↦ ?_
  have hle : N ≤ l := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For `1 ≤ l ≤ N - 1`, `N ≠ 2 * l`, and `N ≠ 0`, the squares `(rootUnit N l n) ^ 2` over
`{1, ..., N}` sum to `0`. -/
theorem sum_rootUnit_sq_Icc_eq_zero {N l : ℕ} (hN : N ≠ 0) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) : ∑ n ∈ Finset.Icc 1 N, (rootUnit N l n) ^ 2 = 0 := by
  have hsq : ∀ n : ℕ, (rootUnit N l n) ^ 2 = rootUnit N (2 * l) n := fun n ↦ by
    rw [rootUnit_def, rootUnit_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hsq]
  refine sum_rootUnit_Icc_eq_zero_of_not_dvd hN fun ⟨q, hq⟩ ↦ ?_
  have hq0 : q ≠ 0 := by
    rintro rfl
    omega
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    subst hq1
    omega
  have h2N : 2 * N ≤ N * q := (mul_comm 2 N).le.trans (Nat.mul_le_mul_left N hq2)
  omega

/-- The multiset $\Phi(l, N) = \{ e^{-i 2 n l \pi / N} : n = 1, \dots, N \}$. -/
def phiMultiset (N l : ℕ) : Multiset ℂ :=
  (Finset.Icc 1 N).val.map (rootUnit N l)

/-- Definitional expansion of `phiMultiset`. -/
lemma phiMultiset_def (N l : ℕ) :
    phiMultiset N l = (Finset.Icc 1 N).val.map (rootUnit N l) := rfl

/-- The cardinality of `phiMultiset N l` is `N`. -/
@[simp, grind =]
theorem phiMultiset_card (N l : ℕ) : (phiMultiset N l).card = N := by
  simp [phiMultiset_def, Nat.card_Icc]

/-- At `l = 0`, `phiMultiset N 0` consists of `N` copies of `1`. -/
@[simp, grind =]
theorem phiMultiset_zero (N : ℕ) : phiMultiset N 0 = Multiset.replicate N 1 := by
  rw [phiMultiset_def]
  have hmap : (Finset.Icc 1 N).val.map (rootUnit N 0) =
      (Finset.Icc 1 N).val.map (fun _ ↦ (1 : ℂ)) := by
    congr 1
    funext n
    exact rootUnit_freq_zero N n
  rw [hmap, Multiset.map_const']
  simp [Nat.card_Icc]

end RootsOfUnity

/-! ### Sample space of `m`-element subsets of `{1, ..., N}` -/

section SampleSpace

/-- The sample space of $m$-element subsets of $\{1, \dots, N\}$. -/
@[ext]
structure SubsetOmega (N m : ℕ) where
  /-- The underlying `m`-element subset of `{1, ..., N}`. -/
  sets : Finset ℕ
  /-- Membership proof in `(Finset.Icc 1 N).powersetCard m`. -/
  mem_powersetCard : sets ∈ (Finset.Icc 1 N).powersetCard m

/-- Inclusion `S.sets ⊆ Finset.Icc 1 N` for any `S : SubsetOmega N m`. -/
theorem SubsetOmega.sets_subset {N m : ℕ} (S : SubsetOmega N m) :
    S.sets ⊆ Finset.Icc 1 N :=
  (Finset.mem_powersetCard.mp S.mem_powersetCard).1

/-- Cardinality `S.sets.card = m` for any `S : SubsetOmega N m`. -/
@[simp]
theorem SubsetOmega.card_sets {N m : ℕ} (S : SubsetOmega N m) : S.sets.card = m :=
  (Finset.mem_powersetCard.mp S.mem_powersetCard).2

/-- Equivalence between `SubsetOmega N m` and the subtype of `(Finset.Icc 1 N).powersetCard m`. -/
def subsetOmegaEquiv (N m : ℕ) :
    SubsetOmega N m ≃ {S : Finset ℕ // S ∈ (Finset.Icc 1 N).powersetCard m} where
  toFun S := ⟨S.sets, S.mem_powersetCard⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `subsetOmegaEquiv`. -/
@[simp]
theorem subsetOmegaEquiv_apply (N m : ℕ) (S : SubsetOmega N m) :
    subsetOmegaEquiv N m S = ⟨S.sets, S.mem_powersetCard⟩ := rfl

/-- Evaluation of `(subsetOmegaEquiv N m).symm`. -/
@[simp]
theorem subsetOmegaEquiv_symm_apply (N m : ℕ)
    (S : {S : Finset ℕ // S ∈ (Finset.Icc 1 N).powersetCard m}) :
    (subsetOmegaEquiv N m).symm S = ⟨S.1, S.2⟩ := rfl

/-- `Fintype` instance on `SubsetOmega N m`. -/
instance instFintypeSubsetOmega (N m : ℕ) : Fintype (SubsetOmega N m) :=
  Fintype.ofEquiv _ (subsetOmegaEquiv N m).symm

/-- `DecidableEq` instance on `SubsetOmega N m`. -/
instance instDecidableEqSubsetOmega (N m : ℕ) : DecidableEq (SubsetOmega N m) :=
  Equiv.decidableEq (subsetOmegaEquiv N m)

/-- Discrete `MeasurableSpace` instance on `SubsetOmega N m`. -/
instance instMeasurableSpaceSubsetOmega (N m : ℕ) : MeasurableSpace (SubsetOmega N m) := ⊤

/-- `MeasurableSingletonClass` instance on `SubsetOmega N m`. -/
instance instMeasurableSingletonClassSubsetOmega (N m : ℕ) :
    MeasurableSingletonClass (SubsetOmega N m) := ⟨fun _ ↦ trivial⟩

/-- The cardinality of `SubsetOmega N m` is `N.choose m`. -/
@[simp]
theorem fintypeCard_subsetOmega (N m : ℕ) : Fintype.card (SubsetOmega N m) = N.choose m := by
  rw [Fintype.card_congr (subsetOmegaEquiv N m), Fintype.card_coe, Finset.card_powersetCard,
    Nat.card_Icc]
  simp

/-- When `m ≤ N`, `SubsetOmega N m` is nonempty. -/
theorem nonempty_subsetOmega {N m : ℕ} (hm : m ≤ N) : Nonempty (SubsetOmega N m) := by
  obtain ⟨S, hS⟩ :=
    Finset.powersetCard_nonempty (n := m) (s := Finset.Icc 1 N).mpr (by rw [Nat.card_Icc]; omega)
  exact ⟨⟨S, hS⟩⟩

/-- The uniform probability measure on `SubsetOmega N m`. -/
def uniformSubsetMeasure (N m : ℕ) : Measure (SubsetOmega N m) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional expansion of `uniformSubsetMeasure`. -/
lemma uniformSubsetMeasure_def (N m : ℕ) :
    uniformSubsetMeasure N m = ProbabilityTheory.uniformOn Set.univ := rfl

/-- `uniformSubsetMeasure N m` is a zero-or-probability measure. -/
instance instIsZeroOrProbabilityMeasureUniformSubsetMeasure (N m : ℕ) :
    IsZeroOrProbabilityMeasure (uniformSubsetMeasure N m) := by
  rw [uniformSubsetMeasure_def]
  infer_instance

/-- When `m ≤ N`, `uniformSubsetMeasure N m` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {N m : ℕ} (hm : m ≤ N) :
    IsProbabilityMeasure (uniformSubsetMeasure N m) := by
  have : Nonempty (SubsetOmega N m) := nonempty_subsetOmega hm
  rw [uniformSubsetMeasure_def]
  exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Integral formula for functions on `SubsetOmega N m` under `uniformSubsetMeasure N m`. -/
theorem integral_uniformSubsetMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N m : ℕ} (f : SubsetOmega N m → E) :
    ∫ S, f S ∂(uniformSubsetMeasure N m) =
      (N.choose m : ℝ)⁻¹ • ∑ S : SubsetOmega N m, f S := by
  rw [uniformSubsetMeasure_def, ProbabilityTheory.uniformOn, ProbabilityTheory.cond,
    Measure.restrict_univ, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count,
    Measure.count_apply_finite _ Set.finite_univ, Set.Finite.toFinset_univ, Finset.card_univ,
    fintypeCard_subsetOmega, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end SampleSpace

/-! ### Subset-sum random variables `X_l(m, N)`, `U_l(m, N)`, `V_l(m, N)` -/

section RandomVariables

/-- Complex-valued subset-sum random variable
$X_l(m, N)(S) = \sum_{n \in S} e^{-i 2 n l \pi / N}$. -/
def rvX (N l m : ℕ) (S : SubsetOmega N m) : ℂ :=
  ∑ n ∈ S.sets, rootUnit N l n

/-- Definitional expansion of `rvX`. -/
lemma rvX_def (N l m : ℕ) (S : SubsetOmega N m) :
    rvX N l m S = ∑ n ∈ S.sets, rootUnit N l n := rfl

/-- Real part $U_l(m, N) = \mathrm{Re}(X_l(m, N))$. -/
def rvU (N l m : ℕ) (S : SubsetOmega N m) : ℝ :=
  (rvX N l m S).re

/-- Definitional expansion of `rvU`. -/
lemma rvU_def (N l m : ℕ) (S : SubsetOmega N m) : rvU N l m S = (rvX N l m S).re := rfl

/-- Imaginary part $V_l(m, N) = \mathrm{Im}(X_l(m, N))$. -/
def rvV (N l m : ℕ) (S : SubsetOmega N m) : ℝ :=
  (rvX N l m S).im

/-- Definitional expansion of `rvV`. -/
lemma rvV_def (N l m : ℕ) (S : SubsetOmega N m) : rvV N l m S = (rvX N l m S).im := rfl

/-- Decomposition `rvX N l m S = rvU N l m S + I * rvV N l m S`. -/
theorem rvX_eq_re_add_im (N l m : ℕ) (S : SubsetOmega N m) :
    rvX N l m S = (rvU N l m S : ℂ) + (rvV N l m S : ℂ) * Complex.I := by
  rw [rvU_def, rvV_def]
  exact (Complex.re_add_im (rvX N l m S)).symm

/-- Pythagorean identity `‖rvX N l m S‖ ^ 2 = rvU N l m S ^ 2 + rvV N l m S ^ 2`. -/
theorem norm_sq_rvX_eq (N l m : ℕ) (S : SubsetOmega N m) :
    ‖rvX N l m S‖ ^ 2 = rvU N l m S ^ 2 + rvV N l m S ^ 2 := by
  rw [rvU_def, rvV_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Uniform bound `‖rvX N l m S‖ ≤ m`. -/
theorem norm_rvX_le (N l m : ℕ) (S : SubsetOmega N m) : ‖rvX N l m S‖ ≤ (m : ℝ) := by
  rw [rvX_def]
  calc ‖∑ n ∈ S.sets, rootUnit N l n‖
      ≤ ∑ n ∈ S.sets, ‖rootUnit N l n‖ := norm_sum_le _ _
    _ = ∑ _ ∈ S.sets, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ norm_rootUnit N l _
    _ = (S.sets.card : ℝ) := by simp
    _ = (m : ℝ) := by rw [S.card_sets]

/-- Uniform bound `|rvU N l m S| ≤ m`. -/
theorem abs_rvU_le (N l m : ℕ) (S : SubsetOmega N m) : |rvU N l m S| ≤ (m : ℝ) := by
  rw [rvU_def]
  exact (Complex.abs_re_le_norm (rvX N l m S)).trans (norm_rvX_le N l m S)

/-- Uniform bound `|rvV N l m S| ≤ m`. -/
theorem abs_rvV_le (N l m : ℕ) (S : SubsetOmega N m) : |rvV N l m S| ≤ (m : ℝ) := by
  rw [rvV_def]
  exact (Complex.abs_im_le_norm (rvX N l m S)).trans (norm_rvX_le N l m S)

/-- Exact probability mass formula for `rvX N l m` under `uniformSubsetMeasure N m`. -/
theorem measureReal_rvX_eq {N l m : ℕ} (z : ℂ) :
    (uniformSubsetMeasure N m).real {S | rvX N l m S = z} =
      ({T : Finset ℕ | T ∈ (Finset.Icc 1 N).powersetCard m ∧
        ∑ n ∈ T, rootUnit N l n = z} : Set (Finset ℕ)).ncard / (N.choose m : ℝ) := by
  rw [uniformSubsetMeasure_def, Measure.real_def, TauCeti.Probability.uniformOn_toReal]
  have eNum : {S : SubsetOmega N m // S ∈ Set.univ ∩ {S | rvX N l m S = z}} ≃
      {T : Finset ℕ // T ∈ (Finset.Icc 1 N).powersetCard m ∧ ∑ n ∈ T, rootUnit N l n = z} :=
    { toFun := fun S ↦ ⟨S.1.sets, S.1.mem_powersetCard, by
        simpa only [Set.univ_inter, Set.mem_ofPred_eq, rvX_def] using S.2⟩
      invFun := fun T ↦ ⟨⟨T.1, T.2.1⟩, by
        simpa only [Set.univ_inter, Set.mem_ofPred_eq, rvX_def] using T.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eDen : {S : SubsetOmega N m // S ∈ (Set.univ : Set (SubsetOmega N m))} ≃ SubsetOmega N m :=
    Equiv.Set.univ _
  rw [Nat.card_congr eNum, Nat.card_congr eDen, ← Set.ncard_ofPred, Nat.card_eq_fintype_card,
    fintypeCard_subsetOmega]

end RandomVariables

/-! ### Sub-Gaussian tail, Orlicz, and moment norms -/

section SubGaussianNorms

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sub-Gaussian tail predicate: there exists $C > 0$ such that
$\mu_{\mathbb{R}}(\{|X| > t\}) \le \exp(1 - t^2 / C^2)$ for all $t \ge 0$. -/
def IsSubGaussianTail (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t < |X ω|} ≤ Real.exp (1 - t ^ 2 / C ^ 2)

/-- Definitional expansion of `IsSubGaussianTail`. -/
lemma isSubGaussianTail_def (X : Ω → ℝ) (μ : Measure Ω) : IsSubGaussianTail X μ =
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t < |X ω|} ≤ Real.exp (1 - t ^ 2 / C ^ 2)) :=
  rfl

/-- Simp/grind characterization of `IsSubGaussianTail`. -/
@[simp, grind =]
theorem isSubGaussianTail_iff {X : Ω → ℝ} {μ : Measure Ω} : IsSubGaussianTail X μ ↔
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t < |X ω|} ≤ Real.exp (1 - t ^ 2 / C ^ 2) :=
  Iff.rfl

/-- Equivalent sub-Gaussian norm $\Vert X \Vert_{\psi_2}' =
\inf \{ K > 0 : \mathbb{E}[\exp(X^2 / K^2)] \le 2 \}$, guarding the integral by integrability. -/
def subGaussianNormPrime (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sInf {K : ℝ | 0 < K ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ ∧
    ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2}

/-- Definitional expansion of `subGaussianNormPrime`. -/
lemma subGaussianNormPrime_def (X : Ω → ℝ) (μ : Measure Ω) : subGaussianNormPrime X μ =
    sInf {K : ℝ | 0 < K ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2} := rfl

private lemma integrable_exp_sq_div_le_two_iff {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {s : ℝ} :
    (Integrable (fun ω ↦ Real.exp (X ω ^ 2 / s ^ 2)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / s ^ 2) ∂μ ≤ 2) ↔
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) ∂μ ≤ 1 := by
  have hExp_m : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / s ^ 2)) μ :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const (s ^ 2))).comp_aestronglyMeasurable hX
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / s ^ 2)) =
      ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) + 1 := fun ω ↦ by
    have hpsi : psiOrlicz 2 (|X ω| / s) = Real.exp (X ω ^ 2 / s ^ 2) - 1 := by
      rw [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs]
    have hnn : 0 ≤ psiOrlicz 2 (|X ω| / s) := by
      rw [hpsi]
      exact sub_nonneg.mpr (Real.one_le_exp (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hnn zero_le_one, hpsi, sub_add_cancel]
  have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / s ^ 2)) ∂μ =
      (∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) ∂μ) + 1 := by
    simp_rw [hpt]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  constructor
  · rintro ⟨hint, hle⟩
    have h1 := (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
    rw [hlin] at h1
    have hle2 : (∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) ∂μ) + 1 ≤ 1 + 1 := by
      rw [h1, one_add_one_eq_two, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hle
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hle2
  · intro hmod
    have hle2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / s ^ 2)) ∂μ ≤ 2 := by
      rw [hlin]
      exact (add_le_add_left hmod 1).trans_eq one_add_one_eq_two
    have hint : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / s ^ 2)) μ :=
      ⟨hExp_m, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (hle2.trans_lt ENNReal.ofNat_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hExp_m]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hle2)

private lemma psiOrliczNorm_le_iff_lintegral_le_one {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ) {s : ℝ} (hs : 0 < s) :
    psiOrliczNorm 2 X μ ≤ s ↔ ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) ∂μ ≤ 1 := by
  set sNN : ℝ≥0 := ⟨s, hs.le⟩
  have hsNN : 0 < sNN := NNReal.coe_pos.mp (show (0 : ℝ) < sNN from hs)
  rw [psiOrliczNorm_def, ← ENNReal.ofReal_le_ofReal_iff hs.le,
    ENNReal.ofReal_toReal (memOrliczPsi_iff.mp hmem),
    show ENNReal.ofReal s = (sNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := sNN)]
  exact eOrliczPsiNorm_le_coe_iff zero_lt_two hX hsNN

/-- Equivalence between `subGaussianNormPrime` and `ProbabilityTheory.psiOrliczNorm 2` on a
probability space whenever `MemOrliczPsi 2 X μ`. -/
theorem subGaussianNormPrime_eq_psiOrliczNorm_two {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ) :
    subGaussianNormPrime X μ = ProbabilityTheory.psiOrliczNorm 2 X μ := by
  set S : Set ℝ := {K : ℝ | 0 < K ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ ∧
    ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2}
  set s : ℝ := ProbabilityTheory.psiOrliczNorm 2 X μ
  have hs_nn : 0 ≤ s := psiOrliczNorm_nonneg 2 X μ
  have hmemS : ∀ K : ℝ, 0 < K → (K ∈ S ↔ s ≤ K) := fun K hK ↦ by
    change (0 < K ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2) ↔ s ≤ K
    rw [and_iff_right hK, integrable_exp_sq_div_le_two_iff hX,
      ← psiOrliczNorm_le_iff_lintegral_le_one hX hmem hK]
  have hne : S.Nonempty := ⟨s + 1, (hmemS (s + 1) (by linarith)).mpr (by linarith)⟩
  have hbdd : BddBelow S := ⟨s, fun K hK ↦ (hmemS K hK.1).mp hK⟩
  rw [subGaussianNormPrime_def]
  refine le_antisymm ?_ (le_csInf hne fun K hK ↦ (hmemS K hK.1).mp hK)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact csInf_le hbdd ((hmemS (s + ε) (by linarith)).mpr (by linarith))

/-- Any a.e. bounded random variable satisfies `MemOrliczPsi 2` and
`psiOrliczNorm 2 X μ ≤ M / Real.sqrt (Real.log 2)`. -/
theorem psiOrliczNorm_two_le_of_abs_le {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    MemOrliczPsi 2 X μ ∧ ProbabilityTheory.psiOrliczNorm 2 X μ ≤ M / Real.sqrt (Real.log 2) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hX0 : X =ᵐ[μ] 0 := hle.mono fun _ hω ↦ abs_nonpos_iff.mp hω
    have he0 : eOrliczPsiNorm 2 X μ = 0 :=
      (eOrliczPsiNorm_congr_ae hX0).trans (eOrliczPsiNorm_zero zero_lt_two μ)
    refine ⟨by rw [memOrliczPsi_iff, he0]; exact ENNReal.zero_ne_top, ?_⟩
    rw [psiOrliczNorm_def, he0, ENNReal.toReal_zero, zero_div]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set c : ℝ := M / Real.sqrt (Real.log 2)
    have hc : 0 < c := div_pos hM_pos (Real.sqrt_pos.mpr hlog2)
    set cNN : ℝ≥0 := ⟨c, hc.le⟩
    have hcNN : 0 < cNN := NNReal.coe_pos.mp (show (0 : ℝ) < cNN from hc)
    have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (psiOrlicz 2 (|X ω| / c)) ≤ (1 : ℝ≥0∞) := by
      refine hle.mono fun ω hω ↦ ?_
      have h1 : psiOrlicz 2 (|X ω| / c) ≤ psiOrlicz 2 (M / c) :=
        psiOrlicz_mono zero_lt_two (div_nonneg (abs_nonneg _) hc.le)
          (div_le_div_of_nonneg_right hω hc.le)
      have h2 : psiOrlicz 2 (M / c) = 1 := by
        rw [psiOrlicz_def, show M / c = Real.sqrt (Real.log 2) by
            dsimp [c]; field_simp [hM_pos.ne'],
          Real.rpow_two, Real.sq_sqrt hlog2.le, Real.exp_log two_pos]
        norm_num
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (h1.trans_eq h2)
    have hint : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / c)) ∂μ ≤ 1 :=
      (lintegral_mono_ae hpt).trans (by rw [lintegral_const, measure_univ, one_mul])
    have he_le : eOrliczPsiNorm 2 X μ ≤ (cNN : ℝ≥0∞) :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_two hX hcNN).mpr hint
    refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he_le, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal hc.le
      (he_le.trans_eq (ENNReal.ofReal_coe_nnreal (p := cNN)).symm)

/-- Second-moment lower bound on the $\psi_2$ Orlicz norm:
$\sqrt{\mathbb{E}[X^2] / \ln 2} \le \Vert X \Vert_{\psi_2}$. -/
theorem sqrt_integral_sq_div_log_two_le_psiOrliczNorm_two {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hsq : Integrable (fun ω ↦ X ω ^ 2) μ) :
    Real.sqrt ((∫ ω, X ω ^ 2 ∂μ) / Real.log 2) ≤ ProbabilityTheory.psiOrliczNorm 2 X μ := by
  set s : ℝ := ProbabilityTheory.psiOrliczNorm 2 X μ
  have hs_nn : 0 ≤ s := psiOrliczNorm_nonneg 2 X μ
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have he0 : eOrliczPsiNorm 2 X μ = 0 := by
      have h0 : (eOrliczPsiNorm 2 X μ).toReal = 0 := by
        rw [← psiOrliczNorm_def]
        exact hs0.symm
      exact (ENNReal.toReal_eq_zero_iff (eOrliczPsiNorm 2 X μ)).mp h0 |>.resolve_right
        (memOrliczPsi_iff.mp hmem)
    have hae0 : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp he0
    have hsq0 : (fun ω ↦ X ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae0.mono fun ω hω ↦ by
      dsimp only
      rw [hω, Pi.zero_apply, zero_pow two_ne_zero]
    rw [integral_congr_ae hsq0, integral_zero, zero_div, Real.sqrt_zero, ← hs0]
  · have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) ∂μ ≤ 1 :=
      (psiOrliczNorm_le_iff_lintegral_le_one hX hmem hs_pos).mp le_rfl
    obtain ⟨hint_exp, hle2⟩ := (integrable_exp_sq_div_le_two_iff hX).mpr hmod
    have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) (hsq.div_const (s ^ 2)) hint_exp
    change Real.exp (∫ ω, X ω ^ 2 / s ^ 2 ∂μ) ≤ ∫ ω, Real.exp (X ω ^ 2 / s ^ 2) ∂μ at hjensen
    rw [integral_div] at hjensen
    have hlog_le : (∫ ω, X ω ^ 2 ∂μ) / s ^ 2 ≤ Real.log 2 :=
      (Real.le_log_iff_exp_le zero_lt_two).mpr (hjensen.trans hle2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have hdiv_le : (∫ ω, X ω ^ 2 ∂μ) / Real.log 2 ≤ s ^ 2 := by
      rw [div_le_iff₀ hlog2]
      rw [div_le_iff₀ hs2] at hlog_le
      linarith
    exact (Real.sqrt_le_left hs_pos.le).mpr hdiv_le

/-- Every $X \in L^{\psi_2}(\mu)$ on a probability space has a sub-Gaussian tail. -/
theorem isSubGaussianTail_of_memOrliczPsi_two {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ) :
    IsSubGaussianTail X μ := by
  set s : ℝ := ProbabilityTheory.psiOrliczNorm 2 X μ
  have hs_nn : 0 ≤ s := psiOrliczNorm_nonneg 2 X μ
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans (by
        rw [probReal_univ]
        linarith [Real.add_one_le_exp (1 : ℝ)])
    · have h0 := measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_two hX hmem hs0.symm
        ht_pos
      have hle : μ.real {ω | t < |X ω|} ≤ μ.real {ω | t ≤ |X ω|} :=
        measureReal_mono fun _ (hω : t < |X _|) ↦ hω.le
      rw [h0] at hle
      exact hle.trans (Real.exp_nonneg _)
  · refine ⟨s, hs_pos, fun t ht ↦ ?_⟩
    have htail := measureReal_abs_ge_le_of_memOrliczPsi zero_lt_two hX hmem hs_pos ht
    have hle : μ.real {ω | t < |X ω|} ≤ μ.real {ω | t ≤ |X ω|} :=
      measureReal_mono fun _ (hω : t < |X _|) ↦ hω.le
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc μ.real {ω | t < |X ω|}
        ≤ 2 * Real.exp (-((t / s) ^ (2 : ℝ))) := hle.trans htail
      _ ≤ Real.exp 1 * Real.exp (-((t / s) ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
      _ = Real.exp (1 - t ^ 2 / s ^ 2) := by
          rw [← Real.exp_add, Real.rpow_two, div_pow, ← sub_eq_add_neg]

/-- Moment-growth sub-Gaussian norm
$\Vert X \Vert_{\psi_2}'' = \sup_{p \ge 1} p^{-1/2} (\mathbb{E}[|X|^p])^{1/p}$. -/
def subGaussianNormMoment (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ⨆ p ∈ Set.Ici (1 : ℝ), p ^ (-(1 / 2 : ℝ)) * (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)

/-- Definitional expansion of `subGaussianNormMoment`. -/
lemma subGaussianNormMoment_def (X : Ω → ℝ) (μ : Measure Ω) : subGaussianNormMoment X μ =
    ⨆ p ∈ Set.Ici (1 : ℝ), p ^ (-(1 / 2 : ℝ)) * (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) := rfl

/-- Bounded-variable upper bound on `subGaussianNormMoment`:
if $|X| \le M$ a.e. with $M \ge 0$, then $\Vert X \Vert_{\psi_2}'' \le M$. -/
theorem subGaussianNormMoment_le_of_abs_le {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    subGaussianNormMoment X μ ≤ M := by
  rw [subGaussianNormMoment_def]
  refine ciSup_le fun p ↦ ?_
  by_cases hp : p ∈ Set.Ici (1 : ℝ)
  · have hp1 : 1 ≤ p := hp
    have hp0 : 0 < p := zero_lt_one.trans_le hp1
    rw [ciSup_pos hp]
    have hp_neg : p ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
    have hXp_m : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) μ :=
      (hX.norm.aemeasurable.pow_const p).aestronglyMeasurable
    have hXp_int : Integrable (fun ω ↦ |X ω| ^ p) μ :=
      (integrable_const (M ^ p)).mono' hXp_m (hle.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact Real.rpow_le_rpow (abs_nonneg _) hω hp0.le)
    have hint_le : ∫ ω, |X ω| ^ p ∂μ ≤ M ^ p := by
      have hmono := integral_mono_ae hXp_int (integrable_const (M ^ p))
        (hle.mono fun ω hω ↦ Real.rpow_le_rpow (abs_nonneg _) hω hp0.le)
      simpa [integral_const, probReal_univ] using hmono
    have hint_nn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hrpow_le : (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ M := by
      calc (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
          ≤ (M ^ p) ^ (1 / p) := Real.rpow_le_rpow hint_nn hint_le (one_div_nonneg.mpr hp0.le)
        _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp0.ne', Real.rpow_one]
    calc p ^ (-(1 / 2 : ℝ)) * (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
        ≤ 1 * M := mul_le_mul hp_neg hrpow_le (Real.rpow_nonneg hint_nn _) zero_le_one
      _ = M := one_mul M
  · have : IsEmpty (p ∈ Set.Ici (1 : ℝ)) := ⟨fun h ↦ hp h⟩
    rw [iSup_of_empty', Real.sSup_empty]
    exact hM

end SubGaussianNorms

end Papers.arxiv_1803_04521

end

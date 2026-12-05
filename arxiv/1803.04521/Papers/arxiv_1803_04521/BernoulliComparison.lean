module

public import Papers.arxiv_1803_04521.Moments
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Independent-Bernoulli Comparison and Bessel's Correction Ratio

Independent-Bernoulli analogue
$\widetilde{X}_l(m, N) = \widetilde{U}_l(m, N) + i \widetilde{V}_l(m, N)$ of the
without-replacement root-of-unity subset-sum random variables $X_l(m, N)$ from Section 1 of Romeo
Meštrović, "A note on some sub-Gaussian random variables" (`arXiv:1803.04521v1`), together with
exact first and second moments, variance ratios, and Bessel's correction interpretation.

## Main declarations

* **Product Bernoulli probability model**: `bernoulliParam`, `bernoulliModelMeasure`,
  `bernoulliModelMeasure_def`, `instIsProbabilityMeasureBernoulliModelMeasure`,
  `isProbabilityMeasure_bernoulliModelMeasure`.
* **Bernoulli root-of-unity random variables**: `tildeRvX`, `tildeRvU`, `tildeRvV`,
  `tildeRvX_eq_re_add_im`, `norm_sq_tildeRvX_eq`, `norm_tildeRvX_le`, `abs_tildeRvU_le`,
  `abs_tildeRvV_le`.
* **Master Bernoulli expectation identities**: `integral_linear_bernoulli_sum`,
  `integral_mul_bernoulli_sum`.
* **First and second moments (Eq. (7)–(9))**: `integral_tildeRvX_eq_zero`,
  `integral_tildeRvU_eq_zero`, `integral_tildeRvV_eq_zero`, `integral_norm_sq_tildeRvX_eq`,
  `integral_tildeRvX_sq_eq_zero`, `integral_tildeRvU_sq_eq`, `integral_tildeRvV_sq_eq`,
  `tildeRvV_eq_zero_of_eq_two_mul`, `integral_tildeRvU_sq_eq_of_eq_two_mul`.
* **Variance ratios and Bessel's correction (Eq. (10)–(13), Remark 1.2)**:
  `variance_ratio_rvX_tildeRvX`, `variance_ratio_rvU_tildeRvU`, `variance_ratio_rvV_tildeRvV`,
  `std_ratio_rvX_tildeRvX`, `std_ratio_rvU_tildeRvU`, `std_ratio_rvV_tildeRvV`,
  `biasedSampleVariance`, `unbiasedSampleVariance`,
  `unbiasedSampleVariance_div_biasedSampleVariance`.

## Source correspondence

`main.tex` (`arXiv:1803.04521v1`), Section 1 (Eq. (7)–(13) and Remark 1.2).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1803_04521

/-! ### Product Bernoulli model on `Fin N → Bool` -/

section BernoulliModel

/-- Success probability parameter $p = m / N$ clamped to `unitInterval` (`[0, 1]`). -/
def bernoulliParam (N m : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((m : ℝ) / (N : ℝ))

/-- Definitional expansion of `bernoulliParam`. -/
lemma bernoulliParam_def (N m : ℕ) :
    bernoulliParam N m = Set.projIcc 0 1 zero_le_one ((m : ℝ) / (N : ℝ)) := rfl

/-- When `m ≤ N`, `(bernoulliParam N m : ℝ) = (m : ℝ) / (N : ℝ)`. -/
theorem coe_bernoulliParam {N m : ℕ} (hmN : m ≤ N) :
    (bernoulliParam N m : ℝ) = (m : ℝ) / (N : ℝ) := by
  have hmem : (m : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hNpos
    · rw [← hN0]
      simp
    · exact (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (Nat.cast_le.mpr hmN)
  rw [bernoulliParam_def, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]

/-- Product Bernoulli probability measure on `Fin N → Bool` modeling $N$ i.i.d. Bernoulli
variables $B_1, \dots, B_N$ with $\mathbb{P}(B_n = 1) = m / N$. -/
def bernoulliModelMeasure (N m : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N ↦
    ProbabilityTheory.bernoulliMeasure true false (bernoulliParam N m)

/-- Definitional expansion of `bernoulliModelMeasure`. -/
lemma bernoulliModelMeasure_def (N m : ℕ) :
    bernoulliModelMeasure N m =
      Measure.pi fun _ : Fin N ↦
        ProbabilityTheory.bernoulliMeasure true false (bernoulliParam N m) := rfl

/-- `bernoulliModelMeasure N m` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliModelMeasure (N m : ℕ) :
    IsProbabilityMeasure (bernoulliModelMeasure N m) := by
  rw [bernoulliModelMeasure_def]
  infer_instance

/-- When `1 ≤ m` and `m ≤ N`, `bernoulliModelMeasure N m` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliModelMeasure {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    IsProbabilityMeasure (bernoulliModelMeasure N m) := by
  have _ := hm1
  have _ := hmN
  infer_instance

end BernoulliModel

/-! ### Independent-Bernoulli random variables `tildeRvX`, `tildeRvU`, `tildeRvV` -/

section RandomVariables

/-- Complex-valued independent-Bernoulli root-of-unity sum
$\widetilde{X}_l(m, N)(\omega) = \sum_{n=1}^N e^{-i 2 n l \pi / N} B_n(\omega)$. -/
def tildeRvX (N l : ℕ) (ω : Fin N → Bool) : ℂ :=
  ∑ n : Fin N, if ω n then rootUnit N l (n.1 + 1) else 0

/-- Definitional expansion of `tildeRvX`. -/
lemma tildeRvX_def (N l : ℕ) (ω : Fin N → Bool) :
    tildeRvX N l ω = ∑ n : Fin N, if ω n then rootUnit N l (n.1 + 1) else 0 := rfl

/-- Real part $\widetilde{U}_l(m, N) = \mathrm{Re}(\widetilde{X}_l(m, N))$. -/
def tildeRvU (N l : ℕ) (ω : Fin N → Bool) : ℝ :=
  (tildeRvX N l ω).re

/-- Definitional expansion of `tildeRvU`. -/
lemma tildeRvU_def (N l : ℕ) (ω : Fin N → Bool) :
    tildeRvU N l ω = (tildeRvX N l ω).re := rfl

/-- Imaginary part $\widetilde{V}_l(m, N) = \mathrm{Im}(\widetilde{X}_l(m, N))$. -/
def tildeRvV (N l : ℕ) (ω : Fin N → Bool) : ℝ :=
  (tildeRvX N l ω).im

/-- Definitional expansion of `tildeRvV`. -/
lemma tildeRvV_def (N l : ℕ) (ω : Fin N → Bool) :
    tildeRvV N l ω = (tildeRvX N l ω).im := rfl

/-- Decomposition `tildeRvX N l ω = tildeRvU N l ω + tildeRvV N l ω * I`. -/
theorem tildeRvX_eq_re_add_im (N l : ℕ) (ω : Fin N → Bool) :
    tildeRvX N l ω = (tildeRvU N l ω : ℂ) + (tildeRvV N l ω : ℂ) * Complex.I := by
  rw [tildeRvU_def, tildeRvV_def]
  exact (Complex.re_add_im (tildeRvX N l ω)).symm

/-- Pythagorean identity `‖tildeRvX N l ω‖ ^ 2 = tildeRvU N l ω ^ 2 + tildeRvV N l ω ^ 2`. -/
theorem norm_sq_tildeRvX_eq (N l : ℕ) (ω : Fin N → Bool) :
    ‖tildeRvX N l ω‖ ^ 2 = tildeRvU N l ω ^ 2 + tildeRvV N l ω ^ 2 := by
  rw [tildeRvU_def, tildeRvV_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Uniform bound `‖tildeRvX N l ω‖ ≤ N`. -/
theorem norm_tildeRvX_le (N l : ℕ) (ω : Fin N → Bool) :
    ‖tildeRvX N l ω‖ ≤ (N : ℝ) := by
  rw [tildeRvX_def]
  calc ‖∑ n : Fin N, if ω n then rootUnit N l (n.1 + 1) else 0‖
      ≤ ∑ n : Fin N, ‖if ω n then rootUnit N l (n.1 + 1) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        split_ifs
        · exact (norm_rootUnit N l (n.1 + 1)).le
        · simp
    _ = (N : ℝ) := by simp

/-- Uniform bound `|tildeRvU N l ω| ≤ N`. -/
theorem abs_tildeRvU_le (N l : ℕ) (ω : Fin N → Bool) :
    |tildeRvU N l ω| ≤ (N : ℝ) := by
  rw [tildeRvU_def]
  exact (Complex.abs_re_le_norm (tildeRvX N l ω)).trans (norm_tildeRvX_le N l ω)

/-- Uniform bound `|tildeRvV N l ω| ≤ N`. -/
theorem abs_tildeRvV_le (N l : ℕ) (ω : Fin N → Bool) :
    |tildeRvV N l ω| ≤ (N : ℝ) := by
  rw [tildeRvV_def]
  exact (Complex.abs_im_le_norm (tildeRvX N l ω)).trans (norm_tildeRvX_le N l ω)

end RandomVariables

/-! ### Coordinate expectations and master Bernoulli sum identities -/

section MasterExpectations

private def boolInd (b : Bool) : ℝ :=
  if b then 1 else 0

private lemma boolInd_sq (b : Bool) : boolInd b ^ 2 = boolInd b := by
  cases b <;> simp [boolInd]

private lemma integral_finset_sum_of_finite {α E ι : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_boolInd_coord {N m : ℕ} (hmN : m ≤ N) (n : Fin N) :
    ∫ ω : Fin N → Bool, boolInd (ω n) ∂(bernoulliModelMeasure N m) = (m : ℝ) / (N : ℝ) := by
  have heval := MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin N ↦ ProbabilityTheory.bernoulliMeasure true false (bernoulliParam N m))
    (i := n) (f := boolInd) (measurable_from_top.aestronglyMeasurable)
  rw [bernoulliModelMeasure_def, heval, ProbabilityTheory.integral_bernoulliMeasure]
  simp [boolInd, coe_bernoulliParam hmN]

private lemma integral_boolInd_mul_coord {N m : ℕ} (hmN : m ≤ N) (i j : Fin N) :
    ∫ ω : Fin N → Bool, boolInd (ω i) * boolInd (ω j) ∂(bernoulliModelMeasure N m) =
      if i = j then (m : ℝ) / (N : ℝ) else ((m : ℝ) / (N : ℝ)) ^ 2 := by
  split_ifs with hij
  · subst hij
    have hsq : ∀ ω : Fin N → Bool, boolInd (ω i) * boolInd (ω i) = boolInd (ω i) := fun ω ↦ by
      rw [← sq, boolInd_sq]
    simp_rw [hsq]
    exact integral_boolInd_coord hmN i
  · have hindep : IndepFun (fun ω : Fin N → Bool ↦ boolInd (ω i))
        (fun ω : Fin N → Bool ↦ boolInd (ω j)) (bernoulliModelMeasure N m) := by
      rw [bernoulliModelMeasure_def]
      exact (iIndepFun_pi (X := fun _ : Fin N ↦ boolInd)
        fun _ ↦ measurable_from_top.aemeasurable).indepFun hij
    have hm_meas : ∀ k : Fin N,
        AEStronglyMeasurable (fun ω : Fin N → Bool ↦ boolInd (ω k))
          (bernoulliModelMeasure N m) :=
      fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
    rw [hindep.integral_fun_mul_eq_mul_integral (hm_meas i) (hm_meas j),
      integral_boolInd_coord hmN i, integral_boolInd_coord hmN j, sq]

private lemma sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n : Fin N, f (n.1 + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  refine Finset.sum_bij (fun (n : Fin N) _ ↦ n.1 + 1) ?_ ?_ ?_ ?_
  · intro n _
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  · intro n₁ _ n₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

/-- Master linear expectation formula for independent Bernoulli-weighted sums on `Fin N → Bool`. -/
theorem integral_linear_bernoulli_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N m : ℕ} (hmN : m ≤ N) (f : Fin N → E) :
    ∫ ω : Fin N → Bool, (∑ n : Fin N, if ω n then f n else 0) ∂(bernoulliModelMeasure N m) =
      ((m : ℝ) / (N : ℝ)) • ∑ n : Fin N, f n := by
  have hpt : ∀ ω : Fin N → Bool,
      (∑ n : Fin N, if ω n then f n else 0) = ∑ n : Fin N, boolInd (ω n) • f n := fun ω ↦ by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    cases ω n <;> simp [boolInd]
  simp_rw [hpt]
  rw [integral_finset_sum_of_finite]
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      (∫ ω : Fin N → Bool, boolInd (ω n) • f n ∂(bernoulliModelMeasure N m)) =
        ((m : ℝ) / (N : ℝ)) • f n := fun n _ ↦ by
    rw [integral_smul_const, integral_boolInd_coord hmN n]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]

/-- Master bilinear expectation formula for products of two complex Bernoulli-weighted sums on
`Fin N → Bool`. -/
theorem integral_mul_bernoulli_sum {N m : ℕ} (hmN : m ≤ N) (f g : Fin N → ℂ) :
    ∫ ω : Fin N → Bool,
        (∑ i : Fin N, if ω i then f i else 0) * (∑ j : Fin N, if ω j then g j else 0)
        ∂(bernoulliModelMeasure N m) =
      (((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) ^ 2 : ℝ) : ℂ) * (∑ i : Fin N, f i * g i) +
      (((m : ℝ) / (N : ℝ)) ^ 2 : ℂ) * ((∑ i : Fin N, f i) * (∑ j : Fin N, g j)) := by
  have hpt : ∀ ω : Fin N → Bool,
      (∑ i : Fin N, if ω i then f i else 0) * (∑ j : Fin N, if ω j then g j else 0) =
        ∑ i : Fin N, ∑ j : Fin N, ((boolInd (ω i) * boolInd (ω j) : ℝ) : ℂ) * (f i * g j) :=
    fun ω ↦ by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      cases ω i <;> cases ω j <;> simp [boolInd]
  simp_rw [hpt]
  rw [integral_finset_sum_of_finite]
  have hinner : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (∫ ω : Fin N → Bool,
          ∑ j : Fin N, ((boolInd (ω i) * boolInd (ω j) : ℝ) : ℂ) * (f i * g j)
          ∂(bernoulliModelMeasure N m)) =
        ∑ j : Fin N,
          (((if i = j then (m : ℝ) / (N : ℝ) else ((m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (f i * g j)) := fun i _ ↦ by
    rw [integral_finset_sum_of_finite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_complex_ofReal, integral_boolInd_mul_coord hmN i j]
  rw [Finset.sum_congr rfl hinner]
  set p : ℝ := (m : ℝ) / (N : ℝ)
  have hsplit : ∀ i : Fin N,
      (∑ j : Fin N, (((if i = j then p else p ^ 2 : ℝ) : ℂ) * (f i * g j))) =
        ((p - p ^ 2 : ℝ) : ℂ) * (f i * g i) +
          ((p ^ 2 : ℝ) : ℂ) * ∑ j : Fin N, f i * g j := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ f i * g j) (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have herase : (∑ j ∈ Finset.univ.erase i,
        (((if i = j then p else p ^ 2 : ℝ) : ℂ) * (f i * g j))) =
        ((p ^ 2 : ℝ) : ℂ) * ∑ j ∈ Finset.univ.erase i, f i * g j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ ((Finset.ne_of_mem_erase hj).symm h).elim)]
    rw [herase]
    push_cast
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul_sum]
  rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hNpos
  · subst hN0
    simp [p]
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff : p - p ^ 2 = (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) ^ 2 := by
      dsimp [p]
      field_simp [hNne]
    rw [hcoeff, Complex.ofReal_pow]
    dsimp [p]
    push_cast
    rfl

end MasterExpectations

/-! ### Exact first and second moments of `tildeRvX`, `tildeRvU`, and `tildeRvV` (Eq. (7)–(9)) -/

section Moments

/-- Eq. (7) (`main.tex:275`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[\widetilde{X}_l(m, N)] = 0$. -/
theorem integral_tildeRvX_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ ω, tildeRvX N l ω ∂(bernoulliModelMeasure N m) = 0 := by
  have _ := hm1
  have hN0 : N ≠ 0 := by omega
  simp_rw [tildeRvX_def]
  rw [integral_linear_bernoulli_sum hmN (fun n : Fin N ↦ rootUnit N l (n.1 + 1)),
    sum_fin_eq_sum_Icc N (rootUnit N l), sum_rootUnit_Icc_eq_zero hN0 hl1 hl2, smul_zero]

/-- Eq. (7) (`main.tex:275`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[\widetilde{U}_l(m, N)] = 0$. -/
theorem integral_tildeRvU_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ ω, tildeRvU N l ω ∂(bernoulliModelMeasure N m) = 0 := by
  have hint : Integrable (tildeRvX N l) (bernoulliModelMeasure N m) := Integrable.of_finite
  have h := (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint).symm
  change (∫ ω, tildeRvX N l ω ∂(bernoulliModelMeasure N m)).re =
    ∫ ω, tildeRvU N l ω ∂(bernoulliModelMeasure N m) at h
  rw [← h, integral_tildeRvX_eq_zero hl1 hl2 hm1 hmN, Complex.zero_re]

/-- Eq. (7) (`main.tex:275`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[\widetilde{V}_l(m, N)] = 0$. -/
theorem integral_tildeRvV_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ ω, tildeRvV N l ω ∂(bernoulliModelMeasure N m) = 0 := by
  have hint : Integrable (tildeRvX N l) (bernoulliModelMeasure N m) := Integrable.of_finite
  have h := (ContinuousLinearMap.integral_comp_comm Complex.imCLM hint).symm
  change (∫ ω, tildeRvX N l ω ∂(bernoulliModelMeasure N m)).im =
    ∫ ω, tildeRvV N l ω ∂(bernoulliModelMeasure N m) at h
  rw [← h, integral_tildeRvX_eq_zero hl1 hl2 hm1 hmN, Complex.zero_im]

/-- Eq. (8) (`main.tex:279`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[|\widetilde{X}_l(m, N)|^2] = \frac{m(N - m)}{N}$. -/
theorem integral_norm_sq_tildeRvX_eq {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ ω, ‖tildeRvX N l ω‖ ^ 2 ∂(bernoulliModelMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
  have _ := hm1
  have hN0 : N ≠ 0 := by omega
  have hC : ∫ ω, ((‖tildeRvX N l ω‖ ^ 2 : ℝ) : ℂ) ∂(bernoulliModelMeasure N m) =
      (((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) : ℝ) : ℂ) := by
    have hpt : ∀ ω : Fin N → Bool, ((‖tildeRvX N l ω‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : Fin N, if ω i then rootUnit N l (i.1 + 1) else 0) *
        (∑ j : Fin N, if ω j then star (rootUnit N l (j.1 + 1)) else 0) := fun ω ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, tildeRvX_def, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases ω j <;> simp
    simp_rw [hpt]
    rw [integral_mul_bernoulli_sum hmN (fun i : Fin N ↦ rootUnit N l (i.1 + 1))
      (fun j : Fin N ↦ star (rootUnit N l (j.1 + 1)))]
    have hdiag : (∑ i : Fin N, rootUnit N l (i.1 + 1) * star (rootUnit N l (i.1 + 1))) =
        (N : ℂ) := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          rootUnit N l (i.1 + 1) * star (rootUnit N l (i.1 + 1)) = 1 := fun i _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rootUnit]
        norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    rw [hdiag, sum_fin_eq_sum_Icc N (rootUnit N l), sum_rootUnit_Icc_eq_zero hN0 hl1 hl2,
      zero_mul, mul_zero, add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    field_simp [hNne]
  have hre := congrArg Complex.re hC
  have hint : Integrable (fun ω ↦ ((‖tildeRvX N l ω‖ ^ 2 : ℝ) : ℂ)) (bernoulliModelMeasure N m) :=
    Integrable.of_finite
  have hcomm := (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint).symm
  change (∫ ω, ((‖tildeRvX N l ω‖ ^ 2 : ℝ) : ℂ) ∂(bernoulliModelMeasure N m)).re =
    ∫ ω, ‖tildeRvX N l ω‖ ^ 2 ∂(bernoulliModelMeasure N m) at hcomm
  rw [hcomm, Complex.ofReal_re] at hre
  exact hre

/-- Complex second moment $\mathbb{E}[\widetilde{X}_l(m, N)^2] = 0$ for $1 \le l \le N - 1$,
$1 \le m \le N$, and $N \ne 2l$. -/
theorem integral_tildeRvX_sq_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N ≠ 2 * l) :
    ∫ ω, (tildeRvX N l ω) ^ 2 ∂(bernoulliModelMeasure N m) = 0 := by
  have _ := hm1
  have hN0 : N ≠ 0 := by omega
  have hpt : ∀ ω : Fin N → Bool, (tildeRvX N l ω) ^ 2 =
      (∑ i : Fin N, if ω i then rootUnit N l (i.1 + 1) else 0) *
      (∑ j : Fin N, if ω j then rootUnit N l (j.1 + 1) else 0) := fun ω ↦ by
    rw [sq, tildeRvX_def]
  simp_rw [hpt]
  rw [integral_mul_bernoulli_sum hmN (fun i : Fin N ↦ rootUnit N l (i.1 + 1))
    (fun j : Fin N ↦ rootUnit N l (j.1 + 1))]
  simp_rw [← sq]
  rw [sum_fin_eq_sum_Icc N (fun n ↦ (rootUnit N l n) ^ 2),
    sum_rootUnit_sq_Icc_eq_zero hN0 hl1 hl2 hN2l,
    sum_fin_eq_sum_Icc N (rootUnit N l), sum_rootUnit_Icc_eq_zero hN0 hl1 hl2,
    mul_zero, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Eq. (9) (`main.tex:283`): for $1 \le l \le N - 1$, $1 \le m \le N$, and $N \ne 2l$,
$\mathbb{E}[\widetilde{U}_l(m, N)^2] = \frac{m(N - m)}{2N}$. -/
theorem integral_tildeRvU_sq_eq {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N ≠ 2 * l) :
    ∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * (N : ℝ)) := by
  have hint_sq : Integrable (fun ω ↦ (tildeRvX N l ω) ^ 2) (bernoulliModelMeasure N m) :=
    Integrable.of_finite
  have hint_U : Integrable (fun ω ↦ (tildeRvU N l ω) ^ 2) (bernoulliModelMeasure N m) :=
    Integrable.of_finite
  have hint_V : Integrable (fun ω ↦ (tildeRvV N l ω) ^ 2) (bernoulliModelMeasure N m) :=
    Integrable.of_finite
  have hdiff : (∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) -
      (∫ ω, (tildeRvV N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) = 0 := by
    have hre : ((∫ ω, (tildeRvX N l ω) ^ 2 ∂(bernoulliModelMeasure N m))).re = 0 := by
      rw [integral_tildeRvX_sq_eq_zero hl1 hl2 hm1 hmN hN2l, Complex.zero_re]
    have hcomm := (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sq).symm
    change ((∫ ω, (tildeRvX N l ω) ^ 2 ∂(bernoulliModelMeasure N m))).re =
      ∫ ω, ((tildeRvX N l ω) ^ 2).re ∂(bernoulliModelMeasure N m) at hcomm
    have hpt : ∀ ω : Fin N → Bool,
        ((tildeRvX N l ω) ^ 2).re = (tildeRvU N l ω) ^ 2 - (tildeRvV N l ω) ^ 2 := fun ω ↦ by
      rw [sq, Complex.mul_re, tildeRvU_def, tildeRvV_def, sq, sq]
    simp_rw [hpt] at hcomm
    rw [hcomm, integral_sub hint_U hint_V] at hre
    exact hre
  have hsum : (∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) +
      (∫ ω, (tildeRvV N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
    rw [← integral_add hint_U hint_V]
    simp_rw [← norm_sq_tildeRvX_eq]
    exact integral_norm_sq_tildeRvX_eq hl1 hl2 hm1 hmN
  have hhalf : (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) =
      2 * ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * (N : ℝ))) := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNne]
  linarith

/-- Eq. (9) (`main.tex:283`): for $1 \le l \le N - 1$, $1 \le m \le N$, and $N \ne 2l$,
$\mathbb{E}[\widetilde{V}_l(m, N)^2] = \frac{m(N - m)}{2N}$. -/
theorem integral_tildeRvV_sq_eq {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N ≠ 2 * l) :
    ∫ ω, (tildeRvV N l ω) ^ 2 ∂(bernoulliModelMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * (N : ℝ)) := by
  have hint_U : Integrable (fun ω ↦ (tildeRvU N l ω) ^ 2) (bernoulliModelMeasure N m) :=
    Integrable.of_finite
  have hint_V : Integrable (fun ω ↦ (tildeRvV N l ω) ^ 2) (bernoulliModelMeasure N m) :=
    Integrable.of_finite
  have hsum : (∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) +
      (∫ ω, (tildeRvV N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
    rw [← integral_add hint_U hint_V]
    simp_rw [← norm_sq_tildeRvX_eq]
    exact integral_norm_sq_tildeRvX_eq hl1 hl2 hm1 hmN
  have hU := integral_tildeRvU_sq_eq hl1 hl2 hm1 hmN hN2l
  have hhalf : (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) =
      2 * ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * (N : ℝ))) := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNne]
  linarith

/-- When $N = 2l$ ($l \ge 1$), every root $e^{-i 2 n l \pi / (2l)} = (-1)^n$ is real, so
$\widetilde{V}_l(m, 2l) = 0$ identically. -/
theorem tildeRvV_eq_zero_of_eq_two_mul {N l : ℕ} (hl : 1 ≤ l) (hN2l : N = 2 * l)
    (ω : Fin N → Bool) : tildeRvV N l ω = 0 := by
  subst hN2l
  rw [tildeRvV_def, tildeRvX_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  split_ifs
  · rw [rootUnit_im]
    have harg : 2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) * (l : ℝ) / ((2 * l : ℕ) : ℝ) =
        ((n.1 + 1 : ℕ) : ℝ) * Real.pi := by
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hl0]
    rw [harg, Real.sin_nat_mul_pi, neg_zero]
  · simp

/-- When $N = 2l$ ($1 \le l \le N - 1$, $1 \le m \le N$),
$\mathbb{E}[\widetilde{U}_l(m, 2l)^2] = \frac{m(N - m)}{N}$. -/
theorem integral_tildeRvU_sq_eq_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N = 2 * l) :
    ∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
  have hpt : ∀ ω : Fin N → Bool, (tildeRvU N l ω) ^ 2 = ‖tildeRvX N l ω‖ ^ 2 := fun ω ↦ by
    rw [norm_sq_tildeRvX_eq, tildeRvV_eq_zero_of_eq_two_mul hl1 hN2l ω, zero_pow two_ne_zero,
      add_zero]
  simp_rw [hpt]
  exact integral_norm_sq_tildeRvX_eq hl1 hl2 hm1 hmN

end Moments

/-! ### Variance ratios and Bessel's correction (Eq. (10)–(13), Remark 1.2) -/

section VarianceRatios

private lemma variance_ratio_algebra {N m : ℕ} (hN2 : 2 ≤ N) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) :
    ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) /
      ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ)) = (N : ℝ) / ((N : ℝ) - 1) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm_ne : (N : ℝ) - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
    linarith
  field_simp [hm_ne, hN_ne, hNm_ne, hNm1_ne]

/-- Eq. (10) (`main.tex:294`): for $2 \le N$, $1 \le l \le N - 1$, and $1 \le m \le N - 1$,
$\frac{\mathrm{Var}[X_l(m, N)]}{\mathrm{Var}[\widetilde{X}_l(m, N)]} = \frac{N}{N - 1}$. -/
theorem variance_ratio_rvX_tildeRvX {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) :
    (∫ S, ‖rvX N l m S‖ ^ 2 ∂(uniformSubsetMeasure N m)) /
      (∫ ω, ‖tildeRvX N l ω‖ ^ 2 ∂(bernoulliModelMeasure N m)) =
      (N : ℝ) / ((N : ℝ) - 1) := by
  have hmN : m ≤ N := by omega
  rw [integral_norm_sq_rvX_eq hl1 hl2 hm1 hmN, integral_norm_sq_tildeRvX_eq hl1 hl2 hm1 hmN]
  exact variance_ratio_algebra hN2 hm1 hmN1

/-- Remark 1.2 (`main.tex:304`): for $2 \le N$, $1 \le l \le N - 1$, $1 \le m \le N - 1$, and
$N \ne 2l$,
$\frac{\mathrm{Var}[U_l(m, N)]}{\mathrm{Var}[\widetilde{U}_l(m, N)]} = \frac{N}{N - 1}$. -/
theorem variance_ratio_rvU_tildeRvU {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) (hN2l : N ≠ 2 * l) :
    (∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) /
      (∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) =
      (N : ℝ) / ((N : ℝ) - 1) := by
  have hmN : m ≤ N := by omega
  have hhalf : ∀ a b : ℝ, a / (2 * b) = (a / b) / 2 := fun a b ↦ by ring
  rw [integral_rvU_sq_eq hl1 hl2 hm1 hmN hN2l, integral_tildeRvU_sq_eq hl1 hl2 hm1 hmN hN2l,
    hhalf, hhalf, div_div_div_cancel_right₀ two_ne_zero]
  exact variance_ratio_algebra hN2 hm1 hmN1

/-- Remark 1.2 (`main.tex:304`): for $2 \le N$, $1 \le l \le N - 1$, $1 \le m \le N - 1$, and
$N \ne 2l$,
$\frac{\mathrm{Var}[V_l(m, N)]}{\mathrm{Var}[\widetilde{V}_l(m, N)]} = \frac{N}{N - 1}$. -/
theorem variance_ratio_rvV_tildeRvV {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) (hN2l : N ≠ 2 * l) :
    (∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) /
      (∫ ω, (tildeRvV N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) =
      (N : ℝ) / ((N : ℝ) - 1) := by
  have hmN : m ≤ N := by omega
  have hhalf : ∀ a b : ℝ, a / (2 * b) = (a / b) / 2 := fun a b ↦ by ring
  rw [integral_rvV_sq_eq hl1 hl2 hm1 hmN hN2l, integral_tildeRvV_sq_eq hl1 hl2 hm1 hmN hN2l,
    hhalf, hhalf, div_div_div_cancel_right₀ two_ne_zero]
  exact variance_ratio_algebra hN2 hm1 hmN1

/-- Eq. (11) (`main.tex:299`): standard-deviation ratio
$\frac{\sigma[X_l(m, N)]}{\sigma[\widetilde{X}_l(m, N)]} = \sqrt{\frac{N}{N - 1}}$. -/
theorem std_ratio_rvX_tildeRvX {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) :
    Real.sqrt (∫ S, ‖rvX N l m S‖ ^ 2 ∂(uniformSubsetMeasure N m)) /
      Real.sqrt (∫ ω, ‖tildeRvX N l ω‖ ^ 2 ∂(bernoulliModelMeasure N m)) =
      Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) := by
  rw [← Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _),
    variance_ratio_rvX_tildeRvX hN2 hl1 hl2 hm1 hmN1]

/-- Remark 1.2 (`main.tex:304`): standard-deviation ratio for the real parts $U_l, \widetilde{U}_l$
when $N \ne 2l$. -/
theorem std_ratio_rvU_tildeRvU {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) (hN2l : N ≠ 2 * l) :
    Real.sqrt (∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) /
      Real.sqrt (∫ ω, (tildeRvU N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) =
      Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) := by
  rw [← Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _),
    variance_ratio_rvU_tildeRvU hN2 hl1 hl2 hm1 hmN1 hN2l]

/-- Remark 1.2 (`main.tex:304`): standard-deviation ratio for the imaginary parts
$V_l, \widetilde{V}_l$ when $N \ne 2l$. -/
theorem std_ratio_rvV_tildeRvV {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN1 : m ≤ N - 1) (hN2l : N ≠ 2 * l) :
    Real.sqrt (∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) /
      Real.sqrt (∫ ω, (tildeRvV N l ω) ^ 2 ∂(bernoulliModelMeasure N m)) =
      Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) := by
  rw [← Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _),
    variance_ratio_rvV_tildeRvV hN2 hl1 hl2 hm1 hmN1 hN2l]

/-- Eq. (12) (`main.tex:314`): uncorrected (biased) sample variance
$s_N = \frac{1}{N} \sum_{i=1}^N (x_i - \bar{x})^2$ of a sample
$x : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def biasedSampleVariance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - (∑ j : Fin N, x j) / (N : ℝ)) ^ 2

/-- Definitional expansion of `biasedSampleVariance`. -/
lemma biasedSampleVariance_def {N : ℕ} (x : Fin N → ℝ) :
    biasedSampleVariance x =
      (1 / (N : ℝ)) * ∑ i : Fin N, (x i - (∑ j : Fin N, x j) / (N : ℝ)) ^ 2 := rfl

/-- Eq. (13) (`main.tex:326`): Bessel-corrected (unbiased) sample variance
$\bar{s}_N^2 = \frac{1}{N - 1} \sum_{i=1}^N (x_i - \bar{x})^2$ of a sample
$x : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def unbiasedSampleVariance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (x i - (∑ j : Fin N, x j) / (N : ℝ)) ^ 2

/-- Definitional expansion of `unbiasedSampleVariance`. -/
lemma unbiasedSampleVariance_def {N : ℕ} (x : Fin N → ℝ) :
    unbiasedSampleVariance x =
      (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (x i - (∑ j : Fin N, x j) / (N : ℝ)) ^ 2 := rfl

/-- Remark 1.2 (`main.tex:331`): for any sample $x : \mathrm{Fin}\,N \to \mathbb{R}$ ($N \ge 2$)
with nonzero sum of squared deviations, $\bar{s}_N^2 / s_N = N / (N - 1)$. -/
theorem unbiasedSampleVariance_div_biasedSampleVariance {N : ℕ} (hN2 : 2 ≤ N)
    (x : Fin N → ℝ)
    (hss : ∑ i : Fin N, (x i - (∑ j : Fin N, x j) / (N : ℝ)) ^ 2 ≠ 0) :
    unbiasedSampleVariance x / biasedSampleVariance x = (N : ℝ) / ((N : ℝ) - 1) := by
  rw [unbiasedSampleVariance_def, biasedSampleVariance_def, mul_div_mul_right _ _ hss]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
    linarith
  field_simp [hN_ne, hNm1_ne]

end VarianceRatios

end Papers.arxiv_1803_04521

end

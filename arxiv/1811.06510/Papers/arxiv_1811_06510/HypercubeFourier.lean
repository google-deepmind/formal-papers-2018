module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v4 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.EntropyCounting
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Single-Direction Fourier Bound on the Hypercube

This module formalizes the coordinatewise conditional entropy quantities `γ_j`, `φ_j`, and `J(y)`
from Sections 3.1–3.2 of Rao and Yehudayoff, *"Anti-concentration in most directions"*
(`arXiv:1811.06510v4`, `CC BY 4.0`), together with the single-direction Fourier upper bound
(Lemma 4):

1. **Prefix conditioning and `pmOneFinset` splitting (`sum_pmOneFinset_succ`,
   `uniformFinsetPMF`, `prefixBranchMass`, `prefixMass`, `condMinProb`, `condTailExp`,
   `condPhase`)**: represents arbitrary distributions `Y : PMF (Fin n → ℤ)` supported on `{±1}^n`,
   uniform distributions on nonempty subsets `B ⊆ {±1}^n`, and the coordinatewise conditional
   parameters `γ_j(y)` (`condMinProb`) and `φ_j(x, y)` (`condPhase`), along with their prefix/suffix
   dependence properties and chain-rule decomposition.
2. **High-entropy coordinate set (`goodJ`)**: formalizes `J_{Y, κ}(y) = {j ∈ [n] : γ_j(y) ≥ κ}` and
   proves that membership `j ∈ J(y)` depends only on `y_{< j}`.
3. **Single-direction Fourier inequality (`norm_sq_expect_exp_le_expect_prod`,
   `norm_expect_exp_le_sqrt_expect_exp_neg_sum`)**: proves Lemma 4 for arbitrary
   `x : Fin n → ℝ`, arbitrary `Y : PMF (Fin n → ℤ)` supported on `{±1}^n`, and arbitrary `η : ℝ`,
   together with its exponential corollary.

## Main declarations

* `Papers.arxiv_1811_06510.uniformFinsetPMF`: uniform `PMF` on a nonempty finite subset `B`.
* `Papers.arxiv_1811_06510.condMinProb`, `Papers.arxiv_1811_06510.condPhase`:
  coordinatewise conditional minimum probability `γ_j(y)` and phase `φ_j(x, y)`.
* `Papers.arxiv_1811_06510.goodJ`: high-entropy coordinate set `J_{Y, κ}(y)`.
* `Papers.arxiv_1811_06510.norm_sq_expect_exp_le_expect_prod`: single-direction Fourier bound
  (Lemma 4).
* `Papers.arxiv_1811_06510.norm_expect_exp_le_sqrt_expect_exp_neg_sum`: exponential form used in
  Theorem 3.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Definitions of `γ_j` and `φ_j` (lines 688–707): `condMinProb`, `condPhase`.
  * Lemma 4 (lines 715–775): `norm_sq_expect_exp_le_expect_prod`.
  * Definition of `J(y)` (line 803): `goodJ`.
  * Exponential reduction in Proof of Theorem 3 (lines 980–985):
    `norm_expect_exp_le_sqrt_expect_exp_neg_sum`.

## Formalization notes

Index variable typo `i ∈ [n]` vs `j` in line 721 of Lemma 4 is normalized cleanly.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ENNReal

namespace Papers.arxiv_1811_06510

section PMFSupportAndSum

/-- Real-integer Euclidean inner product `⟨x, y⟩ = ∑ j, x j * (y j : ℝ)`. -/
def realIntInner {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℤ) : ℝ :=
  ∑ j : Fin n, x j * (y j : ℝ)

/-- Definitional unfolding of `realIntInner`. -/
theorem realIntInner_def {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℤ) :
    realIntInner x y = ∑ j : Fin n, x j * (y j : ℝ) :=
  rfl

/-- Splitting a sum over `pmOneFinset (n + 1)` by the `0`-th coordinate `1` or `-1`. -/
theorem sum_pmOneFinset_succ {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → ℤ) → M) :
    ∑ y ∈ pmOneFinset (n + 1), f y =
      ∑ z ∈ pmOneFinset n, f (Fin.cons 1 z) + ∑ z ∈ pmOneFinset n, f (Fin.cons (-1) z) := by
  classical
  let cons1 : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.cons (1 : ℤ) z
  let consm1 : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.cons (-1 : ℤ) z
  have hpart : pmOneFinset (n + 1) =
      (pmOneFinset n).image cons1 ∪ (pmOneFinset n).image consm1 := by
    ext y
    simp only [Finset.mem_union, Finset.mem_image, mem_pmOneFinset_iff]
    constructor
    · intro hy
      have hy0 := hy 0
      have htail : ∀ j : Fin n, Fin.tail y j = 1 ∨ Fin.tail y j = -1 :=
        fun j ↦ hy j.succ
      rcases hy0 with h1 | hm1
      · left
        refine ⟨Fin.tail y, htail, ?_⟩
        ext i
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        simpa [cons1] using h1.symm
      · right
        refine ⟨Fin.tail y, htail, ?_⟩
        ext i
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        simpa [consm1] using hm1.symm
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · intro i
        exact Fin.cases (Or.inl rfl) hz i
      · intro i
        exact Fin.cases (Or.inr rfl) hz i
  have hdisj : Disjoint ((pmOneFinset n).image cons1) ((pmOneFinset n).image consm1) := by
    rw [Finset.disjoint_left]
    rintro y hy1 hym1
    rcases Finset.mem_image.mp hy1 with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp hym1 with ⟨z₂, _, hz⟩
    have h0 := congrFun hz 0
    simp [cons1, consm1] at h0
  have hinj1 : Function.Injective cons1 := by
    intro a b hab
    ext j
    simpa [cons1] using congrFun hab j.succ
  have hinjm1 : Function.Injective consm1 := by
    intro a b hab
    ext j
    simpa [consm1] using congrFun hab j.succ
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinjm1 h)]

/-- Any `PMF (Fin n → ℤ)` supported in `pmOneCube n` has real weights summing to `1` over
`pmOneFinset n`. -/
theorem sum_pmOneFinset_toReal_eq_one {n : ℕ} {Y : PMF (Fin n → ℤ)}
    (hY : Y.support ⊆ pmOneCube n) :
    ∑ y ∈ pmOneFinset n, (Y y).toReal = 1 := by
  have hzero : ∀ y : Fin n → ℤ, y ∉ pmOneFinset n → Y y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ Y.support := (PMF.mem_support_iff Y y).mpr hne
    have hcube : y ∈ pmOneCube n := hY hmem
    exact hy (Finset.mem_coe.mp (coe_pmOneFinset n ▸ hcube))
  have hhas : HasSum (fun y ↦ Y y) (∑ y ∈ pmOneFinset n, Y y) :=
    hasSum_sum_of_ne_finset_zero hzero
  have henn : ∑ y ∈ pmOneFinset n, Y y = 1 :=
    hhas.tsum_eq.symm.trans Y.tsum_coe
  have hto := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_sum (fun y _ ↦ Y.apply_ne_top y), ENNReal.toReal_one] at hto
  exact hto

/-- Uniform probability mass function on a nonempty finite set `B ⊆ Fin n → ℤ`. -/
noncomputable def uniformFinsetPMF {n : ℕ} (B : Finset (Fin n → ℤ)) (hB : B.Nonempty) :
    PMF (Fin n → ℤ) :=
  PMF.ofFinset (fun y ↦ if y ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0) B
    (by
      have hpos : 0 < B.card := hB.card_pos
      have hne0 : (B.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hneTop : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B.card
      calc
        ∑ y ∈ B, (if y ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0)
          = ∑ _y ∈ B, (B.card : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun y hy ↦ by simp [hy]
        _ = (B.card : ℝ≥0∞) * (B.card : ℝ≥0∞)⁻¹ := by simp
        _ = 1 := ENNReal.mul_inv_cancel hne0 hneTop)
    (fun y hy ↦ by simp [hy])

/-- Real probability value of `uniformFinsetPMF`. -/
theorem uniformFinsetPMF_toReal {n : ℕ} {B : Finset (Fin n → ℤ)} (hB : B.Nonempty)
    (y : Fin n → ℤ) :
    (uniformFinsetPMF B hB y).toReal = if y ∈ B then (B.card : ℝ)⁻¹ else 0 := by
  rw [uniformFinsetPMF, PMF.ofFinset_apply]
  split_ifs with hy
  · simp [ENNReal.toReal_inv]
  · simp

/-- Support inclusion for `uniformFinsetPMF` when `B ⊆ pmOneFinset n`. -/
theorem uniformFinsetPMF_support_subset {n : ℕ} {B : Finset (Fin n → ℤ)} (hB : B.Nonempty)
    (hBsub : B ⊆ pmOneFinset n) :
    (uniformFinsetPMF B hB).support ⊆ pmOneCube n := by
  intro y hy
  dsimp [uniformFinsetPMF] at hy
  rw [PMF.mem_support_ofFinset_iff] at hy
  exact (coe_pmOneFinset n) ▸ Finset.mem_coe.mpr (hBsub hy.1)

end PMFSupportAndSum

section ConditionalDefinitions

/-- Unnormalized prefix-conditioned probability mass `Pr[Y_{< j} = y_{< j} ∧ Y_j = ε]` for a
distribution `Y` on `{±1}^n`. -/
noncomputable def prefixBranchMass {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    (y : Fin n → ℤ) (ε : ℤ) : ℝ :=
  ∑ z ∈ (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = ε),
    (Y z).toReal

/-- Definitional unfolding of `prefixBranchMass`. -/
theorem prefixBranchMass_def {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    (y : Fin n → ℤ) (ε : ℤ) :
    prefixBranchMass Y j y ε =
      ∑ z ∈ (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = ε),
        (Y z).toReal :=
  rfl

/-- Unnormalized prefix probability mass `Pr[Y_{< j} = y_{< j}]`. -/
noncomputable def prefixMass {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) : ℝ :=
  prefixBranchMass Y j y 1 + prefixBranchMass Y j y (-1)

/-- Definitional unfolding of `prefixMass`. -/
theorem prefixMass_def {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    prefixMass Y j y = prefixBranchMass Y j y 1 + prefixBranchMass Y j y (-1) :=
  rfl

/-- `prefixBranchMass` is nonnegative. -/
theorem prefixBranchMass_nonneg {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    (y : Fin n → ℤ) (ε : ℤ) :
    0 ≤ prefixBranchMass Y j y ε :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `prefixMass` is nonnegative. -/
theorem prefixMass_nonneg {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    0 ≤ prefixMass Y j y :=
  add_nonneg (prefixBranchMass_nonneg Y j y 1) (prefixBranchMass_nonneg Y j y (-1))

/-- `prefixMass Y j y` equals the sum of `(Y z).toReal` over all `z ∈ pmOneFinset n` matching
`y` on `< j`. -/
theorem prefixMass_eq_sum {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    prefixMass Y j y =
      ∑ z ∈ (pmOneFinset n).filter (fun z ↦ ∀ i : Fin n, i < j → z i = y i), (Y z).toReal := by
  classical
  let s1 := (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = 1)
  let sm1 := (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = -1)
  let s := (pmOneFinset n).filter (fun z ↦ ∀ i : Fin n, i < j → z i = y i)
  have hunion : s1 ∪ sm1 = s := by
    ext z
    simp only [s1, sm1, s, Finset.mem_union, Finset.mem_filter, mem_pmOneFinset_iff]
    constructor
    · rintro (⟨⟨hz, hpre, _⟩⟩ | ⟨⟨hz, hpre, _⟩⟩)
      · exact ⟨hz, hpre⟩
      · exact ⟨hz, hpre⟩
    · rintro ⟨hz, hpre⟩
      rcases hz j with h1 | hm1
      · exact Or.inl ⟨hz, hpre, h1⟩
      · exact Or.inr ⟨hz, hpre, hm1⟩
  have hdisj : Disjoint s1 sm1 := by
    rw [Finset.disjoint_left]
    intro z hz1 hzm1
    simp only [s1, sm1, Finset.mem_filter] at hz1 hzm1
    linarith [hz1.2.2, hzm1.2.2]
  change (∑ z ∈ s1, (Y z).toReal) + ∑ z ∈ sm1, (Y z).toReal = ∑ z ∈ s, (Y z).toReal
  rw [← Finset.sum_union hdisj, hunion]

/-- Conditional minimum coordinate probability
`γ_j(y) = min_{ε ∈ {±1}} Pr[Y_j = ε | Y_{< j} = y_{< j}]`. -/
noncomputable def condMinProb {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n)
    (y : Fin n → ℤ) : ℝ :=
  min (prefixBranchMass Y j y 1 / prefixMass Y j y)
    (prefixBranchMass Y j y (-1) / prefixMass Y j y)

/-- Definitional unfolding of `condMinProb`. -/
theorem condMinProb_def {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    condMinProb Y j y =
      min (prefixBranchMass Y j y 1 / prefixMass Y j y)
        (prefixBranchMass Y j y (-1) / prefixMass Y j y) :=
  rfl

/-- `condMinProb` is nonnegative. -/
theorem condMinProb_nonneg {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    0 ≤ condMinProb Y j y := by
  refine le_min ?_ ?_
  · exact div_nonneg (prefixBranchMass_nonneg Y j y 1) (prefixMass_nonneg Y j y)
  · exact div_nonneg (prefixBranchMass_nonneg Y j y (-1)) (prefixMass_nonneg Y j y)

/-- `condMinProb` is at most `1 / 2`. -/
theorem condMinProb_le_half {n : ℕ} (Y : PMF (Fin n → ℤ)) (j : Fin n) (y : Fin n → ℤ) :
    condMinProb Y j y ≤ 1 / 2 := by
  by_cases h0 : prefixMass Y j y = 0
  · simp [condMinProb_def, h0]
  have hsum : prefixBranchMass Y j y 1 / prefixMass Y j y +
      prefixBranchMass Y j y (-1) / prefixMass Y j y = 1 := by
    rw [← add_div, ← prefixMass_def, div_self h0]
  rw [condMinProb_def]
  linarith [min_le_left (prefixBranchMass Y j y 1 / prefixMass Y j y)
      (prefixBranchMass Y j y (-1) / prefixMass Y j y),
    min_le_right (prefixBranchMass Y j y 1 / prefixMass Y j y)
      (prefixBranchMass Y j y (-1) / prefixMass Y j y)]

/-- `prefixBranchMass` depends only on coordinates `< j`. -/
theorem prefixBranchMass_eq_of_prefix {n : ℕ} (Y : PMF (Fin n → ℤ)) {j : Fin n}
    {y₁ y₂ : Fin n → ℤ} (h : ∀ i : Fin n, i < j → y₁ i = y₂ i) (ε : ℤ) :
    prefixBranchMass Y j y₁ ε = prefixBranchMass Y j y₂ ε := by
  classical
  have hfilt :
      (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y₁ i) ∧ z j = ε) =
        (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y₂ i) ∧ z j = ε) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hp, hj⟩
      exact ⟨hz, fun i hi ↦ (hp i hi).trans (h i hi), hj⟩
    · rintro ⟨hz, hp, hj⟩
      exact ⟨hz, fun i hi ↦ (hp i hi).trans (h i hi).symm, hj⟩
  dsimp [prefixBranchMass]
  rw [hfilt]

/-- `prefixMass` depends only on coordinates `< j`. -/
theorem prefixMass_eq_of_prefix {n : ℕ} (Y : PMF (Fin n → ℤ)) {j : Fin n}
    {y₁ y₂ : Fin n → ℤ} (h : ∀ i : Fin n, i < j → y₁ i = y₂ i) :
    prefixMass Y j y₁ = prefixMass Y j y₂ := by
  rw [prefixMass_def, prefixBranchMass_eq_of_prefix Y h 1,
    prefixBranchMass_eq_of_prefix Y h (-1)]
  rfl

/-- `condMinProb` depends only on coordinates `< j`. -/
theorem condMinProb_eq_of_prefix {n : ℕ} (Y : PMF (Fin n → ℤ)) {j : Fin n}
    {y₁ y₂ : Fin n → ℤ} (h : ∀ i : Fin n, i < j → y₁ i = y₂ i) :
    condMinProb Y j y₁ = condMinProb Y j y₂ := by
  rw [condMinProb_def, prefixBranchMass_eq_of_prefix Y h 1,
    prefixBranchMass_eq_of_prefix Y h (-1), prefixMass_eq_of_prefix Y h]
  rfl

/-- Tail inner product `⟨x_{> j}, y_{> j}⟩`. -/
def tailDotProduct {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℤ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, if j < i then x i * (y i : ℝ) else 0

/-- Definitional unfolding of `tailDotProduct`. -/
theorem tailDotProduct_def {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℤ) (j : Fin n) :
    tailDotProduct x y j = ∑ i : Fin n, if j < i then x i * (y i : ℝ) else 0 :=
  rfl

/-- `tailDotProduct` depends only on coordinates of `x` strictly after `j`. -/
theorem tailDotProduct_eq_of_suffix {n : ℕ} {x₁ x₂ : Fin n → ℝ} {y : Fin n → ℤ} {j : Fin n}
    (h : ∀ i : Fin n, j < i → x₁ i = x₂ i) :
    tailDotProduct x₁ y j = tailDotProduct x₂ y j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hji
  · rw [h i hji]
  · rfl

/-- Conditional tail Fourier expectation
`E_{Y_{> j} | Y_j = ε, Y_{< j} = y_{< j}}[exp(i η ⟨x_{> j}, Y_{> j}⟩)]`. -/
noncomputable def condTailExp {n : ℕ} (Y : PMF (Fin n → ℤ)) (η : ℝ) (x : Fin n → ℝ)
    (j : Fin n) (y : Fin n → ℤ) (ε : ℤ) : ℂ :=
  (∑ z ∈ (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = ε),
      ((Y z).toReal : ℂ) * Complex.exp (Complex.I * η * tailDotProduct x z j)) /
    (prefixBranchMass Y j y ε : ℂ)

/-- Definitional unfolding of `condTailExp`. -/
theorem condTailExp_def {n : ℕ} (Y : PMF (Fin n → ℤ)) (η : ℝ) (x : Fin n → ℝ)
    (j : Fin n) (y : Fin n → ℤ) (ε : ℤ) :
    condTailExp Y η x j y ε =
      (∑ z ∈ (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = ε),
          ((Y z).toReal : ℂ) * Complex.exp (Complex.I * η * tailDotProduct x z j)) /
        (prefixBranchMass Y j y ε : ℂ) :=
  rfl

/-- Half-phase angle `φ_j(x, y)` of
`E[exp(i η ⟨x_{>j}, Y_{>j}⟩) | Y_j=1, Y_{<j}=y_{<j}] * conj E[...| Y_j=-1, ...]`,
set to `0` when `γ_j(y) = 0`. -/
noncomputable def condPhase {n : ℕ} (Y : PMF (Fin n → ℤ)) (η : ℝ) (x : Fin n → ℝ)
    (j : Fin n) (y : Fin n → ℤ) : ℝ :=
  if condMinProb Y j y = 0 then 0 else
    Complex.arg (condTailExp Y η x j y 1 * starRingEnd ℂ (condTailExp Y η x j y (-1))) / 2

/-- Definitional unfolding of `condPhase`. -/
theorem condPhase_def {n : ℕ} (Y : PMF (Fin n → ℤ)) (η : ℝ) (x : Fin n → ℝ)
    (j : Fin n) (y : Fin n → ℤ) :
    condPhase Y η x j y =
      if condMinProb Y j y = 0 then 0 else
        Complex.arg
          (condTailExp Y η x j y 1 * starRingEnd ℂ (condTailExp Y η x j y (-1))) / 2 :=
  rfl

/-- `condTailExp` depends only on `y_{< j}` and `x_{> j}`. -/
theorem condTailExp_eq_of_prefix_suffix {n : ℕ} (Y : PMF (Fin n → ℤ)) (η : ℝ)
    {x₁ x₂ : Fin n → ℝ} {j : Fin n} {y₁ y₂ : Fin n → ℤ}
    (hx : ∀ i : Fin n, j < i → x₁ i = x₂ i)
    (hy : ∀ i : Fin n, i < j → y₁ i = y₂ i) (ε : ℤ) :
    condTailExp Y η x₁ j y₁ ε = condTailExp Y η x₂ j y₂ ε := by
  classical
  dsimp [condTailExp]
  rw [prefixBranchMass_eq_of_prefix Y hy ε]
  congr 1
  have hfilt :
      (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y₁ i) ∧ z j = ε) =
        (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y₂ i) ∧ z j = ε) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hp, hj⟩
      exact ⟨hz, fun i hi ↦ (hp i hi).trans (hy i hi), hj⟩
    · rintro ⟨hz, hp, hj⟩
      exact ⟨hz, fun i hi ↦ (hp i hi).trans (hy i hi).symm, hj⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tailDotProduct_eq_of_suffix hx]

/-- `condPhase` depends only on `y_{< j}` and `x_{> j}`. -/
theorem condPhase_eq_of_prefix_suffix {n : ℕ} (Y : PMF (Fin n → ℤ)) (η : ℝ)
    {x₁ x₂ : Fin n → ℝ} {j : Fin n} {y₁ y₂ : Fin n → ℤ}
    (hx : ∀ i : Fin n, j < i → x₁ i = x₂ i)
    (hy : ∀ i : Fin n, i < j → y₁ i = y₂ i) :
    condPhase Y η x₁ j y₁ = condPhase Y η x₂ j y₂ := by
  dsimp [condPhase]
  rw [condMinProb_eq_of_prefix Y hy, condTailExp_eq_of_prefix_suffix Y η hx hy 1,
    condTailExp_eq_of_prefix_suffix Y η hx hy (-1)]

/-- The high-entropy coordinate set `J_{Y, κ}(y) = {j ∈ Fin n | γ_j(y) ≥ κ}`. -/
noncomputable def goodJ {n : ℕ} (Y : PMF (Fin n → ℤ)) (κ : ℝ) (y : Fin n → ℤ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ κ ≤ condMinProb Y j y

/-- Membership characterization for `goodJ`. -/
@[simp, grind =]
theorem mem_goodJ_iff {n : ℕ} {Y : PMF (Fin n → ℤ)} {κ : ℝ} {y : Fin n → ℤ} {j : Fin n} :
    j ∈ goodJ Y κ y ↔ κ ≤ condMinProb Y j y := by
  classical
  simp [goodJ]

/-- Membership `j ∈ goodJ Y κ y` depends only on `y_{< j}`. -/
theorem mem_goodJ_iff_of_prefix {n : ℕ} (Y : PMF (Fin n → ℤ)) (κ : ℝ) {j : Fin n}
    {y₁ y₂ : Fin n → ℤ} (h : ∀ i : Fin n, i < j → y₁ i = y₂ i) :
    j ∈ goodJ Y κ y₁ ↔ j ∈ goodJ Y κ y₂ := by
  simp only [mem_goodJ_iff, condMinProb_eq_of_prefix Y h]

end ConditionalDefinitions

section InductiveConditioning

/-- Zero-coordinate prefix branch mass equals the tail marginal probability sum. -/
theorem prefixBranchMass_zero_eq_sum {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    (y : Fin (n + 1) → ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    prefixBranchMass Y 0 y ε = ∑ z ∈ pmOneFinset n, (Y (Fin.cons ε z)).toReal := by
  classical
  let consε : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.cons ε z
  dsimp [prefixBranchMass]
  refine (Finset.sum_bij (fun z _ ↦ consε z) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro z hz
    rw [Finset.mem_filter, mem_pmOneFinset_iff]
    rw [mem_pmOneFinset_iff] at hz
    refine ⟨fun i ↦ Fin.cases hε hz i, fun i hi ↦ absurd hi (Fin.not_lt_zero i), rfl⟩
  · intro a _ b _ hab
    ext j
    simpa [consε] using congrFun hab j.succ
  · intro w hw
    rw [Finset.mem_filter, mem_pmOneFinset_iff] at hw
    refine ⟨Fin.tail w, mem_pmOneFinset_iff.mpr fun j ↦ hw.1 j.succ, ?_⟩
    ext i
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact hw.2.2.symm

/-- Conditional tail PMF obtained by conditioning `Y` on `Y 0 = ε` (`ε = 1` or `ε = -1`) when that
branch has positive probability mass. -/
noncomputable def condTailPMF {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    (ε : ℤ) (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε) : PMF (Fin n → ℤ) :=
  PMF.ofFinset
    (fun z ↦ if z ∈ pmOneFinset n then
      Y (Fin.cons ε z) / ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) else 0)
    (pmOneFinset n)
    (by
      have hε : ε = 1 ∨ ε = -1 := by
        by_contra hnot
        have h0 : prefixBranchMass Y 0 (fun _ ↦ 1) ε = 0 := by
          dsimp [prefixBranchMass]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          exfalso
          rw [Finset.mem_filter, mem_pmOneFinset_iff] at hw
          exact hnot (hw.2.2 ▸ hw.1 0)
        linarith
      have hne0 : ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hpos).ne'
      have hneTop : ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have hbij : ∑ z ∈ pmOneFinset n, (Y (Fin.cons ε z)).toReal =
          prefixBranchMass Y 0 (fun _ ↦ 1) ε :=
        (prefixBranchMass_zero_eq_sum Y _ hε).symm
      have hsum_ne_top : (∑ z ∈ pmOneFinset n, Y (Fin.cons ε z)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun z _ ↦ Y.apply_ne_top _
      have hreal : (∑ z ∈ pmOneFinset n, Y (Fin.cons ε z)).toReal =
          prefixBranchMass Y 0 (fun _ ↦ 1) ε := by
        rw [ENNReal.toReal_sum (fun z _ ↦ Y.apply_ne_top _), hbij]
      have hsum : ∑ z ∈ pmOneFinset n, Y (Fin.cons ε z) =
          ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) := by
        rw [← ENNReal.ofReal_toReal hsum_ne_top, hreal]
      calc
        ∑ z ∈ pmOneFinset n,
            (if z ∈ pmOneFinset n then
              Y (Fin.cons ε z) / ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) else 0)
          = ∑ z ∈ pmOneFinset n,
              Y (Fin.cons ε z) / ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) :=
              Finset.sum_congr rfl fun z hz ↦ by simp [hz]
        _ = (∑ z ∈ pmOneFinset n, Y (Fin.cons ε z)) /
              ENNReal.ofReal (prefixBranchMass Y 0 (fun _ ↦ 1) ε) := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = 1 := by rw [hsum, ENNReal.div_self hne0 hneTop])
    (fun z hz ↦ by simp [hz])

/-- Real probability value of `condTailPMF` on `pmOneFinset n`. -/
theorem condTailPMF_toReal {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    {ε : ℤ} (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε) {z : Fin n → ℤ}
    (hz : z ∈ pmOneFinset n) :
    (condTailPMF Y ε hpos z).toReal =
      (Y (Fin.cons ε z)).toReal / prefixBranchMass Y 0 (fun _ ↦ 1) ε := by
  rw [condTailPMF, PMF.ofFinset_apply]
  simp only [hz, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_ofReal hpos.le]

/-- Support inclusion for `condTailPMF` in `pmOneCube n`. -/
theorem condTailPMF_support_subset {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    {ε : ℤ} (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε) :
    (condTailPMF Y ε hpos).support ⊆ pmOneCube n := by
  intro z hz
  dsimp [condTailPMF] at hz
  rw [PMF.mem_support_ofFinset_iff] at hz
  exact (coe_pmOneFinset n) ▸ Finset.mem_coe.mpr hz.1

/-- Prefix branch mass scales by `(prefixBranchMass Y 0 (fun _ ↦ 1) ε)⁻¹` under `condTailPMF`. -/
theorem prefixBranchMass_condTailPMF {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε)
    (j : Fin n) (z : Fin n → ℤ) (δ : ℤ) :
    prefixBranchMass (condTailPMF Y ε hpos) j z δ =
      prefixBranchMass Y j.succ (Fin.cons ε z) δ / prefixBranchMass Y 0 (fun _ ↦ 1) ε := by
  classical
  let consε : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun u ↦ Fin.cons ε u
  dsimp [prefixBranchMass]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun u _ ↦ consε u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, mem_pmOneFinset_iff] at hu ⊢
    refine ⟨fun i ↦ Fin.cases hε hu.1 i, fun i hi ↦ ?_, hu.2.2⟩
    refine Fin.cases (fun _ ↦ rfl) (fun k hk ↦ ?_) i hi
    exact hu.2.1 k (Fin.succ_lt_succ_iff.mp hk)
  · intro a _ b _ hab
    ext i
    simpa [consε] using congrFun hab i.succ
  · intro w hw
    rw [Finset.mem_filter, mem_pmOneFinset_iff] at hw
    have hw0 : w 0 = ε := hw.2.1 0 (Fin.succ_pos j)
    refine ⟨Fin.tail w, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_pmOneFinset_iff]
      refine ⟨fun i ↦ hw.1 i.succ, fun i hi ↦ ?_, hw.2.2⟩
      exact hw.2.1 i.succ (Fin.succ_lt_succ_iff.mpr hi)
    · ext i
      refine Fin.cases ?_ (fun _ ↦ rfl) i
      exact hw0.symm
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact condTailPMF_toReal Y hpos hu.1

/-- `prefixMass` invariance under `condTailPMF`. -/
theorem prefixMass_condTailPMF {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε)
    (j : Fin n) (z : Fin n → ℤ) :
    prefixMass (condTailPMF Y ε hpos) j z =
      prefixMass Y j.succ (Fin.cons ε z) / prefixBranchMass Y 0 (fun _ ↦ 1) ε := by
  rw [prefixMass_def, prefixBranchMass_condTailPMF Y hε hpos j z 1,
    prefixBranchMass_condTailPMF Y hε hpos j z (-1), ← add_div, ← prefixMass_def]

/-- Conditional minimum probability invariance under `condTailPMF`. -/
theorem condMinProb_condTailPMF {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε)
    (j : Fin n) (z : Fin n → ℤ) :
    condMinProb (condTailPMF Y ε hpos) j z = condMinProb Y j.succ (Fin.cons ε z) := by
  rw [condMinProb_def, condMinProb_def, prefixBranchMass_condTailPMF Y hε hpos j z 1,
    prefixBranchMass_condTailPMF Y hε hpos j z (-1), prefixMass_condTailPMF Y hε hpos j z,
    div_div_div_cancel_right₀ hpos.ne', div_div_div_cancel_right₀ hpos.ne']

/-- Tail dot product shift under `Fin.cons`. -/
theorem tailDotProduct_cons_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (ε : ℤ)
    (u : Fin n → ℤ) (j : Fin n) :
    tailDotProduct x (Fin.cons ε u) j.succ = tailDotProduct (Fin.tail x) u j := by
  dsimp [tailDotProduct]
  rw [Fin.sum_univ_succ]
  let w : Fin (n + 1) → ℤ := Fin.cons ε u
  have h0 : (if j.succ < 0 then x 0 * ((w 0 : ℤ) : ℝ) else 0) = 0 := by
    rw [ite_eq_right fun h ↦ absurd h (Fin.not_lt_zero j.succ)]
  change (if j.succ < 0 then x 0 * ((w 0 : ℤ) : ℝ) else 0) + _ = _
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Fin.succ_lt_succ_iff, Fin.tail]

/-- Conditional tail Fourier expectation invariance under `condTailPMF`. -/
theorem condTailExp_condTailPMF {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ)) (η : ℝ)
    (x : Fin (n + 1) → ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε)
    (j : Fin n) (z : Fin n → ℤ) (δ : ℤ) :
    condTailExp (condTailPMF Y ε hpos) η (Fin.tail x) j z δ =
      condTailExp Y η x j.succ (Fin.cons ε z) δ := by
  classical
  let consε : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun u ↦ Fin.cons ε u
  dsimp [condTailExp]
  rw [prefixBranchMass_condTailPMF Y hε hpos j z δ]
  have hpC : (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnum :
      ∑ u ∈ (pmOneFinset n).filter (fun u ↦ (∀ i : Fin n, i < j → u i = z i) ∧ u j = δ),
        ((condTailPMF Y ε hpos u).toReal : ℂ) *
          Complex.exp (Complex.I * η * tailDotProduct (Fin.tail x) u j) =
      (∑ w ∈ (pmOneFinset (n + 1)).filter
          (fun w ↦ (∀ i : Fin (n + 1), i < j.succ → w i = consε z i) ∧ w j.succ = δ),
          ((Y w).toReal : ℂ) * Complex.exp (Complex.I * η * tailDotProduct x w j.succ)) /
        (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun u _ ↦ consε u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, mem_pmOneFinset_iff] at hu ⊢
      refine ⟨fun i ↦ Fin.cases hε hu.1 i, fun i hi ↦ ?_, hu.2.2⟩
      refine Fin.cases (fun _ ↦ rfl) (fun k hk ↦ ?_) i hi
      exact hu.2.1 k (Fin.succ_lt_succ_iff.mp hk)
    · intro a _ b _ hab
      ext i
      simpa [consε] using congrFun hab i.succ
    · intro w hw
      rw [Finset.mem_filter, mem_pmOneFinset_iff] at hw
      have hw0 : w 0 = ε := hw.2.1 0 (Fin.succ_pos j)
      refine ⟨Fin.tail w, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_pmOneFinset_iff]
        refine ⟨fun i ↦ hw.1 i.succ, fun i hi ↦ ?_, hw.2.2⟩
        exact hw.2.1 i.succ (Fin.succ_lt_succ_iff.mpr hi)
      · ext i
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        exact hw0.symm
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [condTailPMF_toReal Y hpos hu.1, tailDotProduct_cons_succ]
      push_cast
      ring
  rw [hnum]
  push_cast
  exact div_div_div_cancel_right₀ hpC _ _

/-- Conditional phase invariance under `condTailPMF`. -/
theorem condPhase_condTailPMF {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ)) (η : ℝ)
    (x : Fin (n + 1) → ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε)
    (j : Fin n) (z : Fin n → ℤ) :
    condPhase (condTailPMF Y ε hpos) η (Fin.tail x) j z =
      condPhase Y η x j.succ (Fin.cons ε z) := by
  dsimp [condPhase]
  rw [condMinProb_condTailPMF Y hε hpos j z,
    condTailExp_condTailPMF Y η x hε hpos j z 1,
    condTailExp_condTailPMF Y η x hε hpos j z (-1)]

end InductiveConditioning

section SingleDirectionBound

private lemma norm_exp_I_mul_real (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma complex_two_branch_norm_sq_le (p1 pm1 θ φ : ℝ) (Z1 Zm1 : ℂ)
    (hp1 : 0 ≤ p1) (hpm1 : 0 ≤ pm1) (hsum : p1 + pm1 = 1)
    (hphase : (0 < p1 ∧ 0 < pm1) →
      Z1 * starRingEnd ℂ Zm1 =
        ((‖Z1‖ * ‖Zm1‖ : ℝ) : ℂ) * Complex.exp ((2 * (φ : ℂ)) * Complex.I)) :
    ‖(p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 +
        (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1‖ ^ 2 ≤
      (1 - min p1 pm1 * Real.sin (φ + θ) ^ 2) * (p1 * ‖Z1‖ ^ 2 + pm1 * ‖Zm1‖ ^ 2) := by
  set γ := min p1 pm1
  have hγ0 : 0 ≤ γ := le_min hp1 hpm1
  have hγ_le1 : γ ≤ p1 := min_le_left p1 pm1
  have hγ_lem1 : γ ≤ pm1 := min_le_right p1 pm1
  have hsin_le1 : Real.sin (φ + θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hsin_nonneg : 0 ≤ Real.sin (φ + θ) ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le hp1 with rfl | hp1_pos
  · have hm : pm1 = 1 := by linarith
    have hγ : γ = 0 := min_eq_left hpm1
    subst hm
    rw [hγ, Complex.ofReal_zero, zero_mul, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      norm_mul, norm_exp_I_mul_real, one_mul]
    simp
  rcases eq_or_lt_of_le hpm1 with rfl | hpm1_pos
  · have hp : p1 = 1 := by linarith
    have hγ : γ = 0 := min_eq_right hp1
    subst hp
    rw [hγ, Complex.ofReal_zero, zero_mul, zero_mul, add_zero, Complex.ofReal_one, one_mul,
      norm_mul, norm_exp_I_mul_real, one_mul]
    simp
  have hre :
      ‖(p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 +
          (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1‖ ^ 2 =
        p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 +
          2 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ) := by
    let A : ℂ := (p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1
    let B : ℂ := (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1
    have hsqA : Complex.normSq A = p1 ^ 2 * ‖Z1‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      dsimp [A]
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hp1_pos.le, norm_exp_I_mul_real, mul_one]
      ring
    have hsqB : Complex.normSq B = pm1 ^ 2 * ‖Zm1‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      dsimp [B]
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hpm1_pos.le, norm_exp_I_mul_real, mul_one]
      ring
    have hAB : A * starRingEnd ℂ B =
        ((p1 * pm1 * (‖Z1‖ * ‖Zm1‖) : ℝ) : ℂ) *
          Complex.exp (((2 * φ + 2 * θ : ℝ) : ℂ) * Complex.I) := by
      have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_conj]
        simp [mul_comm]
      have hmul : A * starRingEnd ℂ B =
          (p1 * pm1 : ℂ) * (Z1 * starRingEnd ℂ Zm1) * Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
        dsimp [A, B]
        rw [map_mul, map_mul, Complex.conj_ofReal, hconj]
        have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
            Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        calc
          (p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 *
              ((pm1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * starRingEnd ℂ Zm1)
            = (p1 : ℂ) * (pm1 : ℂ) * (Z1 * starRingEnd ℂ Zm1) *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
          _ = (p1 * pm1 : ℂ) * (Z1 * starRingEnd ℂ Zm1) *
                Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by rw [hexp]
      rw [hmul, hphase ⟨hp1_pos, hpm1_pos⟩]
      have hexp2 : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * φ + 2 * θ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp_eq1 : Complex.exp ((2 * (φ : ℂ)) * Complex.I) =
          Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
      have hexp_eq2 : Complex.exp ((2 * (θ : ℂ)) * Complex.I) =
          Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
      calc
        (p1 * pm1 : ℂ) * (((‖Z1‖ * ‖Zm1‖ : ℝ) : ℂ) * Complex.exp ((2 * (φ : ℂ)) * Complex.I)) *
            Complex.exp ((2 * (θ : ℂ)) * Complex.I)
          = ((p1 * pm1 * (‖Z1‖ * ‖Zm1‖) : ℝ) : ℂ) *
              (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) := by
              rw [hexp_eq1, hexp_eq2]
              push_cast
              ring
        _ = ((p1 * pm1 * (‖Z1‖ * ‖Zm1‖) : ℝ) : ℂ) *
              Complex.exp (((2 * φ + 2 * θ : ℝ) : ℂ) * Complex.I) := by rw [hexp2]
    have hAB_re : (A * starRingEnd ℂ B).re =
        p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ) := by
      rw [hAB, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    change Complex.normSq A + Complex.normSq B + 2 * (A * starRingEnd ℂ B).re = _
    rw [hsqA, hsqB, hAB_re]
    ring
  rw [hre]
  rcases lt_or_ge (Real.cos (2 * φ + 2 * θ)) 0 with hcos | hcos
  · have hdrop : p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 +
        2 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ) ≤
        p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 := by
      have hneg : 2 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos.le
      linarith
    have hp1_le : p1 ≤ 1 - γ := by linarith
    have hpm1_le : pm1 ≤ 1 - γ := by linarith
    have h1mg_le : 1 - γ ≤ 1 - γ * Real.sin (φ + θ) ^ 2 := by nlinarith
    calc
      p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 +
          2 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ)
        ≤ p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 := hdrop
      _ = p1 * (p1 * ‖Z1‖ ^ 2) + pm1 * (pm1 * ‖Zm1‖ ^ 2) := by ring
      _ ≤ (1 - γ) * (p1 * ‖Z1‖ ^ 2) + (1 - γ) * (pm1 * ‖Zm1‖ ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hp1_le (mul_nonneg hp1_pos.le (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right hpm1_le (mul_nonneg hpm1_pos.le (sq_nonneg _)))
      _ = (1 - γ) * (p1 * ‖Z1‖ ^ 2 + pm1 * ‖Zm1‖ ^ 2) := by ring
      _ ≤ (1 - γ * Real.sin (φ + θ) ^ 2) * (p1 * ‖Z1‖ ^ 2 + pm1 * ‖Zm1‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1mg_le (by positivity)
  · have hamgm : 2 * ‖Z1‖ * ‖Zm1‖ ≤ ‖Z1‖ ^ 2 + ‖Zm1‖ ^ 2 :=
      by nlinarith [sq_nonneg (‖Z1‖ - ‖Zm1‖)]
    have hcos_id : Real.cos (2 * φ + 2 * θ) = 1 - 2 * Real.sin (φ + θ) ^ 2 := by
      have h1 : 2 * φ + 2 * θ = 2 * (φ + θ) := by ring
      rw [h1, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (φ + θ)]
    have hp1_bd : p1 + pm1 * Real.cos (2 * φ + 2 * θ) ≤ 1 - γ * Real.sin (φ + θ) ^ 2 := by
      have h1 : p1 + pm1 * Real.cos (2 * φ + 2 * θ) =
          1 - pm1 * (1 - Real.cos (2 * φ + 2 * θ)) := by linarith
      rw [h1, hcos_id]
      nlinarith
    have hpm1_bd : pm1 + p1 * Real.cos (2 * φ + 2 * θ) ≤ 1 - γ * Real.sin (φ + θ) ^ 2 := by
      have h1 : pm1 + p1 * Real.cos (2 * φ + 2 * θ) =
          1 - p1 * (1 - Real.cos (2 * φ + 2 * θ)) := by linarith
      rw [h1, hcos_id]
      nlinarith
    calc
      p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 +
          2 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ)
        ≤ p1 ^ 2 * ‖Z1‖ ^ 2 + pm1 ^ 2 * ‖Zm1‖ ^ 2 +
            p1 * pm1 * (‖Z1‖ ^ 2 + ‖Zm1‖ ^ 2) * Real.cos (2 * φ + 2 * θ) := by
          have := mul_le_mul_of_nonneg_right hamgm
            (by positivity : 0 ≤ p1 * pm1 * Real.cos (2 * φ + 2 * θ))
          linarith
      _ = p1 * (p1 + pm1 * Real.cos (2 * φ + 2 * θ)) * ‖Z1‖ ^ 2 +
            pm1 * (pm1 + p1 * Real.cos (2 * φ + 2 * θ)) * ‖Zm1‖ ^ 2 := by ring
      _ ≤ p1 * (1 - γ * Real.sin (φ + θ) ^ 2) * ‖Z1‖ ^ 2 +
            pm1 * (1 - γ * Real.sin (φ + θ) ^ 2) * ‖Zm1‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp1_bd hp1_pos.le) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpm1_bd hpm1_pos.le) (sq_nonneg _))
      _ = (1 - γ * Real.sin (φ + θ) ^ 2) * (p1 * ‖Z1‖ ^ 2 + pm1 * ‖Zm1‖ ^ 2) := by ring

/-- **Single-direction Fourier inequality (Lemma 4)**: for every `x : Fin n → ℝ`, every
distribution `Y : PMF (Fin n → ℤ)` supported on `{±1}^n`, and every angle `η : ℝ`,
`‖E_Y[exp(i η ⟨x, Y⟩)]‖^2 ≤ E_Y[∏_j (1 - γ_j(Y) sin^2(φ_j(x, Y) + x_j η))]`. -/
theorem norm_sq_expect_exp_le_expect_prod :
    ∀ (n : ℕ) (x : Fin n → ℝ) (Y : PMF (Fin n → ℤ)),
      Y.support ⊆ pmOneCube n →
      ∀ (η : ℝ),
        ‖∑ y ∈ pmOneFinset n, ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y)‖ ^ 2 ≤
          ∑ y ∈ pmOneFinset n, (Y y).toReal *
            ∏ j : Fin n, (1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2)
  | 0, x, Y, hY, η => by
    have hsum1 : ∑ y ∈ pmOneFinset 0, (Y y).toReal = 1 := sum_pmOneFinset_toReal_eq_one hY
    have hL : ∑ y ∈ pmOneFinset 0, ((Y y).toReal : ℂ) *
        Complex.exp (Complex.I * η * realIntInner x y) = 1 := by
      have h0 : ∀ y : Fin 0 → ℤ, realIntInner x y = 0 := fun y ↦ by simp [realIntInner]
      simp_rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sum,
        hsum1, Complex.ofReal_one]
    have hR : ∑ y ∈ pmOneFinset 0, (Y y).toReal *
        ∏ j : Fin 0, (1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2) =
        1 := by
      simp [hsum1]
    rw [hL, hR]
    norm_num
  | n + 1, x, Y, hY, η => by
    let p1 := prefixBranchMass Y 0 (fun _ ↦ 1) 1
    let pm1 := prefixBranchMass Y 0 (fun _ ↦ 1) (-1)
    let Z1 := condTailExp Y η x 0 (fun _ ↦ 1) 1
    let Zm1 := condTailExp Y η x 0 (fun _ ↦ 1) (-1)
    have hp1_nonneg : 0 ≤ p1 := prefixBranchMass_nonneg Y 0 (fun _ ↦ 1) 1
    have hpm1_nonneg : 0 ≤ pm1 := prefixBranchMass_nonneg Y 0 (fun _ ↦ 1) (-1)
    have hsum_pm : p1 + pm1 = 1 := by
      change prefixMass Y 0 (fun _ ↦ 1) = 1
      rw [prefixMass_eq_sum]
      have hall : (pmOneFinset (n + 1)).filter
          (fun z ↦ ∀ i : Fin (n + 1), i < 0 → z i = 1) = pmOneFinset (n + 1) := by
        ext z
        simp
      rw [hall]
      exact sum_pmOneFinset_toReal_eq_one hY
    have htail_dot : ∀ (ε : ℤ) (z : Fin n → ℤ),
        tailDotProduct x (Fin.cons ε z) 0 = realIntInner (Fin.tail x) z := by
      intro ε z
      dsimp [tailDotProduct, realIntInner]
      rw [Fin.sum_univ_succ]
      simp [Fin.tail]
    have hfull_dot : ∀ (ε : ℤ) (z : Fin n → ℤ),
        realIntInner x (Fin.cons ε z) = x 0 * (ε : ℝ) + realIntInner (Fin.tail x) z := by
      intro ε z
      dsimp [realIntInner]
      rw [Fin.sum_univ_succ]
      simp [Fin.tail]
    have hbranch_sum : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
        ∑ z ∈ pmOneFinset n, ((Y (Fin.cons ε z)).toReal : ℂ) *
          Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) =
        (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) * condTailExp Y η x 0 (fun _ ↦ 1) ε := by
      intro ε hε
      by_cases h0 : prefixBranchMass Y 0 (fun _ ↦ 1) ε = 0
      · have hall0 : ∀ z ∈ pmOneFinset n, (Y (Fin.cons ε z)).toReal = 0 := by
          have hs := (prefixBranchMass_zero_eq_sum Y (fun _ ↦ 1) hε).symm.trans h0
          exact fun z hz ↦ (Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs z hz
        rw [h0, Complex.ofReal_zero, zero_mul]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        rw [hall0 z hz, Complex.ofReal_zero, zero_mul]
      · have hC : (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) ≠ 0 := by exact_mod_cast h0
        dsimp [condTailExp]
        rw [mul_div_cancel₀ _ hC]
        let consε : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.cons ε z
        refine Finset.sum_bij (fun z _ ↦ consε z) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter, mem_pmOneFinset_iff]
          rw [mem_pmOneFinset_iff] at hz
          exact ⟨fun i ↦ Fin.cases hε hz i, fun i hi ↦ absurd hi (Fin.not_lt_zero i), rfl⟩
        · intro a _ b _ hab
          ext i
          simpa [consε] using congrFun hab i.succ
        · intro w hw
          rw [Finset.mem_filter, mem_pmOneFinset_iff] at hw
          refine ⟨Fin.tail w, mem_pmOneFinset_iff.mpr fun j ↦ hw.1 j.succ, ?_⟩
          ext i
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact hw.2.2.symm
        · intro z _
          rw [htail_dot ε z]
    have hsplit_lhs :
        ∑ y ∈ pmOneFinset (n + 1), ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y) =
          (p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
            (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1 := by
      rw [sum_pmOneFinset_succ]
      have h1 : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x (Fin.cons 1 z)) =
          (p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 := by
        have hf : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
              Complex.exp (Complex.I * η * realIntInner x (Fin.cons 1 z)) =
            Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) *
              ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
                Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [hfull_dot 1 z]
          have harg :
              Complex.I * (η : ℂ) * ((x 0 * (1 : ℤ) + realIntInner (Fin.tail x) z : ℝ) : ℂ) =
                Complex.I * ((x 0 * η : ℝ) : ℂ) +
                  Complex.I * (η : ℂ) * (realIntInner (Fin.tail x) z : ℂ) := by
            push_cast
            ring
          rw [harg, Complex.exp_add]
          ring
        rw [hf, hbranch_sum 1 (Or.inl rfl)]
        dsimp [p1, Z1]
        ring
      have hm1 : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x (Fin.cons (-1) z)) =
          (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1 := by
        have hf : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
              Complex.exp (Complex.I * η * realIntInner x (Fin.cons (-1) z)) =
            Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) *
              ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
                Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [hfull_dot (-1) z]
          have harg : Complex.I * (η : ℂ) *
                ((x 0 * (-1 : ℤ) + realIntInner (Fin.tail x) z : ℝ) : ℂ) =
              Complex.I * ((-(x 0 * η) : ℝ) : ℂ) +
                Complex.I * (η : ℂ) * (realIntInner (Fin.tail x) z : ℂ) := by
            push_cast
            ring
          rw [harg, Complex.exp_add]
          ring
        rw [hf, hbranch_sum (-1) (Or.inr rfl)]
        dsimp [pm1, Zm1]
        ring
      rw [h1, hm1]
    have hγ0_const : ∀ y : Fin (n + 1) → ℤ, condMinProb Y 0 y = min p1 pm1 := by
      intro y
      have h0 : ∀ i : Fin (n + 1), i < 0 → y i = (1 : ℤ) :=
        fun i hi ↦ absurd hi (Fin.not_lt_zero i)
      rw [condMinProb_def,
        prefixBranchMass_eq_of_prefix Y (y₂ := fun _ ↦ 1) h0 1,
        prefixBranchMass_eq_of_prefix Y (y₂ := fun _ ↦ 1) h0 (-1),
        prefixMass_eq_of_prefix Y (y₂ := fun _ ↦ 1) h0]
      have hm1 : prefixMass Y 0 (fun _ ↦ 1) = 1 := by
        rw [prefixMass_def]
        exact hsum_pm
      dsimp [p1, pm1]
      rw [hm1, div_one, div_one]
    have hφ0_const : ∀ y : Fin (n + 1) → ℤ,
        condPhase Y η x 0 y = condPhase Y η x 0 (fun _ ↦ 1) := by
      intro y
      exact condPhase_eq_of_prefix_suffix Y η (fun _ _ ↦ rfl)
        (fun i hi ↦ absurd hi (Fin.not_lt_zero i))
    let φ₀ := condPhase Y η x 0 (fun _ ↦ 1)
    have hphase_eq : (0 < p1 ∧ 0 < pm1) →
        Z1 * starRingEnd ℂ Zm1 =
          ((‖Z1‖ * ‖Zm1‖ : ℝ) : ℂ) * Complex.exp ((2 * (φ₀ : ℂ)) * Complex.I) := by
      rintro ⟨hp1_pos, hpm1_pos⟩
      have hγ_pos : condMinProb Y 0 (fun _ ↦ 1) ≠ 0 := by
        rw [hγ0_const]
        exact (lt_min hp1_pos hpm1_pos).ne'
      have hφ_eq : 2 * φ₀ = Complex.arg (Z1 * starRingEnd ℂ Zm1) := by
        dsimp [φ₀, condPhase]
        simp only [hγ_pos, ↓reduceIte]
        change 2 * (Complex.arg (Z1 * starRingEnd ℂ Zm1) / 2) = _
        ring
      have h2φ : (2 * (φ₀ : ℂ)) * Complex.I =
          ((Complex.arg (Z1 * starRingEnd ℂ Zm1) : ℝ) : ℂ) * Complex.I := by
        rw [← hφ_eq]
        push_cast
        ring
      rw [h2φ, ← Complex.norm_conj Zm1, ← Complex.norm_mul, Complex.norm_mul_exp_arg_mul_I]
    have hstep2 :
        ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
            (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ 2 ≤
          (1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2) * (p1 * ‖Z1‖ ^ 2 + pm1 * ‖Zm1‖ ^ 2) :=
      complex_two_branch_norm_sq_le p1 pm1 (x 0 * η) φ₀ Z1 Zm1
        hp1_nonneg hpm1_nonneg hsum_pm hphase_eq
    have h1_ih :
        p1 * ‖Z1‖ ^ 2 ≤
          ∑ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal *
            ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons 1 z) *
              Real.sin (condPhase Y η x j.succ (Fin.cons 1 z) + x j.succ * η) ^ 2) := by
      rcases eq_or_lt_of_le hp1_nonneg with hp1_0 | hp1_pos
      · have hall0 : ∀ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal = 0 := by
          have hs := (prefixBranchMass_zero_eq_sum Y (fun _ ↦ 1) (Or.inl rfl)).symm.trans
            (show p1 = 0 from hp1_0.symm)
          exact fun z hz ↦ (Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs z hz
        rw [← hp1_0, zero_mul]
        exact Eq.le (Eq.symm (Finset.sum_eq_zero fun z hz ↦ by rw [hall0 z hz, zero_mul]))
      · let Y1 := condTailPMF Y 1 hp1_pos
        have ih1 := norm_sq_expect_exp_le_expect_prod n (Fin.tail x) Y1
          (condTailPMF_support_subset Y hp1_pos) η
        have hZ1_eq : Z1 = ∑ z ∈ pmOneFinset n, ((Y1 z).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          have hbranch := hbranch_sum 1 (Or.inl rfl)
          have hpC : (p1 : ℂ) ≠ 0 := by exact_mod_cast hp1_pos.ne'
          calc
            Z1 = (p1 : ℂ)⁻¹ * ((p1 : ℂ) * Z1) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
            _ = (p1 : ℂ)⁻¹ * ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
                  Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
                  rw [← hbranch]
            _ = ∑ z ∈ pmOneFinset n, ((Y1 z).toReal : ℂ) *
                  Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z hz ↦ ?_
                rw [condTailPMF_toReal Y hp1_pos hz]
                push_cast
                ring
        rw [← hZ1_eq] at ih1
        have hmul := mul_le_mul_of_nonneg_left ih1 hp1_nonneg
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [condTailPMF_toReal Y hp1_pos hz]
        have hprod : ∏ j : Fin n, (1 - condMinProb Y1 j z *
              Real.sin (condPhase Y1 η (Fin.tail x) j z + Fin.tail x j * η) ^ 2) =
            ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons 1 z) *
              Real.sin (condPhase Y η x j.succ (Fin.cons 1 z) + x j.succ * η) ^ 2) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [condMinProb_condTailPMF Y (Or.inl rfl) hp1_pos j z,
            condPhase_condTailPMF Y η x (Or.inl rfl) hp1_pos j z]
          rfl
        rw [hprod, ← mul_assoc, mul_div_cancel₀ _ hp1_pos.ne']
    have hm1_ih :
        pm1 * ‖Zm1‖ ^ 2 ≤
          ∑ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal *
            ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons (-1) z) *
              Real.sin (condPhase Y η x j.succ (Fin.cons (-1) z) + x j.succ * η) ^ 2) := by
      rcases eq_or_lt_of_le hpm1_nonneg with hpm1_0 | hpm1_pos
      · have hall0 : ∀ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal = 0 := by
          have hs := (prefixBranchMass_zero_eq_sum Y (fun _ ↦ 1) (Or.inr rfl)).symm.trans
            (show pm1 = 0 from hpm1_0.symm)
          exact fun z hz ↦ (Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs z hz
        rw [← hpm1_0, zero_mul]
        exact Eq.le (Eq.symm (Finset.sum_eq_zero fun z hz ↦ by rw [hall0 z hz, zero_mul]))
      · let Ym1 := condTailPMF Y (-1) hpm1_pos
        have ihm1 := norm_sq_expect_exp_le_expect_prod n (Fin.tail x) Ym1
          (condTailPMF_support_subset Y hpm1_pos) η
        have hZm1_eq : Zm1 = ∑ z ∈ pmOneFinset n, ((Ym1 z).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          have hbranch := hbranch_sum (-1) (Or.inr rfl)
          have hpC : (pm1 : ℂ) ≠ 0 := by exact_mod_cast hpm1_pos.ne'
          calc
            Zm1 = (pm1 : ℂ)⁻¹ * ((pm1 : ℂ) * Zm1) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
            _ = (pm1 : ℂ)⁻¹ * ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
                  Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
                  rw [← hbranch]
            _ = ∑ z ∈ pmOneFinset n, ((Ym1 z).toReal : ℂ) *
                  Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z hz ↦ ?_
                rw [condTailPMF_toReal Y hpm1_pos hz]
                push_cast
                ring
        rw [← hZm1_eq] at ihm1
        have hmul := mul_le_mul_of_nonneg_left ihm1 hpm1_nonneg
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [condTailPMF_toReal Y hpm1_pos hz]
        have hprod : ∏ j : Fin n, (1 - condMinProb Ym1 j z *
              Real.sin (condPhase Ym1 η (Fin.tail x) j z + Fin.tail x j * η) ^ 2) =
            ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons (-1) z) *
              Real.sin (condPhase Y η x j.succ (Fin.cons (-1) z) + x j.succ * η) ^ 2) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [condMinProb_condTailPMF Y (Or.inr rfl) hpm1_pos j z,
            condPhase_condTailPMF Y η x (Or.inr rfl) hpm1_pos j z]
          rfl
        rw [hprod, ← mul_assoc, mul_div_cancel₀ _ hpm1_pos.ne']
    have hfac_nonneg : 0 ≤ 1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2 := by
      have hmin_le : min p1 pm1 ≤ 1 / 2 := by linarith [min_le_left p1 pm1, min_le_right p1 pm1]
      have hsin_le : Real.sin (φ₀ + x 0 * η) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [le_min hp1_nonneg hpm1_nonneg]
    have hrhs_eq :
        (1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2) *
            ((∑ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal *
                ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons 1 z) *
                  Real.sin (condPhase Y η x j.succ (Fin.cons 1 z) + x j.succ * η) ^ 2)) +
              (∑ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal *
                ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons (-1) z) *
                  Real.sin (condPhase Y η x j.succ (Fin.cons (-1) z) + x j.succ * η) ^ 2))) =
          ∑ y ∈ pmOneFinset (n + 1), (Y y).toReal *
            ∏ j : Fin (n + 1),
              (1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
      rw [sum_pmOneFinset_succ]
      simp_rw [Fin.prod_univ_succ, hγ0_const, hφ0_const]
      change _ = (∑ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal *
          ((1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2) *
            ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons 1 z) *
              Real.sin (condPhase Y η x j.succ (Fin.cons 1 z) + x j.succ * η) ^ 2))) +
        (∑ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal *
          ((1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2) *
            ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons (-1) z) *
              Real.sin (condPhase Y η x j.succ (Fin.cons (-1) z) + x j.succ * η) ^ 2)))
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ by ring
    calc
      ‖∑ y ∈ pmOneFinset (n + 1), ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y)‖ ^ 2
        = ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
            (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ 2 := by
            rw [hsplit_lhs]
      _ ≤ (1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2) * (p1 * ‖Z1‖ ^ 2 + pm1 * ‖Zm1‖ ^ 2) :=
          hstep2
      _ ≤ (1 - min p1 pm1 * Real.sin (φ₀ + x 0 * η) ^ 2) *
            ((∑ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal *
                ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons 1 z) *
                  Real.sin (condPhase Y η x j.succ (Fin.cons 1 z) + x j.succ * η) ^ 2)) +
              (∑ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal *
                ∏ j : Fin n, (1 - condMinProb Y j.succ (Fin.cons (-1) z) *
                  Real.sin (condPhase Y η x j.succ (Fin.cons (-1) z) + x j.succ * η) ^ 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_ih hm1_ih) hfac_nonneg
      _ = ∑ y ∈ pmOneFinset (n + 1), (Y y).toReal *
            ∏ j : Fin (n + 1),
              (1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2) :=
          hrhs_eq

/-- Exponential form of Lemma 4 used in Theorem 3:
`‖E_Y[exp(i η ⟨x, Y⟩)]‖ ≤ √(E_Y[exp(- ∑_j γ_j(Y) sin^2(φ_j(x, Y) + x_j η))])`. -/
theorem norm_expect_exp_le_sqrt_expect_exp_neg_sum {n : ℕ} (x : Fin n → ℝ)
    (Y : PMF (Fin n → ℤ)) (hY : Y.support ⊆ pmOneCube n) (η : ℝ) :
    ‖∑ y ∈ pmOneFinset n, ((Y y).toReal : ℂ) *
        Complex.exp (Complex.I * η * realIntInner x y)‖ ≤
      Real.sqrt (∑ y ∈ pmOneFinset n, (Y y).toReal *
        Real.exp (-∑ j : Fin n,
          condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2)) := by
  have hsq := norm_sq_expect_exp_le_expect_prod n x Y hY η
  have hexp_bound :
      ∑ y ∈ pmOneFinset n, (Y y).toReal *
          ∏ j : Fin n, (1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2) ≤
        ∑ y ∈ pmOneFinset n, (Y y).toReal *
          Real.exp (-∑ j : Fin n,
            condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ 1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2 := fun j _ ↦ by
      have hle := condMinProb_le_half Y j y
      have hge := condMinProb_nonneg Y j y
      have hs := Real.sin_sq_le_one (condPhase Y η x j y + x j * η)
      nlinarith
    have hterm : ∀ j : Fin n,
        1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2 ≤
          Real.exp (-(condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2)) := by
      intro j
      have h := Real.add_one_le_exp
        (-(condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2))
      linarith
    calc
      ∏ j : Fin n, (1 - condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2)
        ≤ ∏ j : Fin n,
            Real.exp (-(condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2)) :=
          Finset.prod_le_prod₀ hnonneg (fun j _ ↦ hterm j)
      _ = Real.exp (-∑ j : Fin n,
            condMinProb Y j y * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact Real.le_sqrt_of_sq_le (hsq.trans hexp_bound)

end SingleDirectionBound

end Papers.arxiv_1811_06510

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenge Guo, Gavin Lynch, Joseph P. Romano,
   "A New Approach for Large Scale Multiple Testing with Application to FDR Control for
   Graphically Structured Hypotheses", arXiv:1812.00258 (v1), https://arxiv.org/abs/1812.00258.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.MultipleTesting.ReferenceFamily
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive Dependence and Intersection-Event Conditioning under Independence

This module formalizes the preliminary distributional assumptions and positive-dependence theory
from Sections 2–3 and Section 9.1 of Wenge Guo, Gavin Lynch, and Joseph P. Romano,
*"A New Approach for Large Scale Multiple Testing with Application to FDR Control for Graphically
Structured Hypotheses"* (`arXiv:1812.00258v1`):

1. **Super-uniformity (`\label{EQN_UNIFORM}`)**: extending marginal super-uniformity
   `μ.real {x | P i x ≤ p} ≤ p` from `p ∈ (0, 1)` to `[0, 1]` and `[0, ∞)`.
2. **PRDS and positive dependence (`\label{ASM_POS_DEPENDENCE}`, `\label{ASM_POS_DEPENDENCE_L}`)**:
   `isPRDS` (Assumption 2.1), `IsPositiveDependentError` (Assumption 3.1), and their equivalence
   for single-hypothesis threshold error events `{x | P i x ≤ β}` on `Statistics.trueNulls H μ`.
3. **Intersection-event positive dependence under independence (`\label{LEMMA_POS_INDPENDENCE}`)**:
   Lemma 3.1 (`isPositiveDependentError_iInter_of_iIndepFun`), proved via product-measure Fubini
   induction on `MeasureTheory.Measure.pi`.

## Main declarations

- `Papers.arxiv_1812_00258.IsSuperUniformOn`
- `Papers.arxiv_1812_00258.isPRDS`
- `Papers.arxiv_1812_00258.IsPositiveDependentError`
- `Papers.arxiv_1812_00258.isPRDS_iff_forall_isPositiveDependentError`
- `Papers.arxiv_1812_00258.isPositiveDependentError_iInter_of_iIndepFun`

## Source correspondence

From `Lynch_Guo_Romano_2017_rev1.tex` (`arXiv:1812.00258v1`):
- `\label{EQN_UNIFORM}`: `IsSuperUniformOn`, `IsSuperUniformOn.measureReal_le_of_nonneg`.
- `\label{ASM_POS_DEPENDENCE}`: `isPRDS`.
- `\label{ASM_POS_DEPENDENCE_L}`: `IsPositiveDependentError`,
  `isPRDS_iff_forall_isPositiveDependentError`.
- `\label{LEMMA_POS_INDPENDENCE}` (proof in Section 9.1):
  `isPositiveDependentError_iInter_of_iIndepFun`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1812_00258

section SuperUniform

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Marginal super-uniformity of a `p`-value `p : 𝒳 → ℝ` under `μ` on `(0, 1)`
(`\label{EQN_UNIFORM}`). -/
def IsSuperUniformOn (μ : Measure 𝒳) (p : 𝒳 → ℝ) : Prop :=
  ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.real {x | p x ≤ u} ≤ u

/-- Definitional unfolding of `IsSuperUniformOn`. -/
lemma isSuperUniformOn_def (μ : Measure 𝒳) (p : 𝒳 → ℝ) :
    IsSuperUniformOn μ p = ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.real {x | p x ≤ u} ≤ u :=
  rfl

@[simp, grind =]
theorem isSuperUniformOn_iff (μ : Measure 𝒳) (p : 𝒳 → ℝ) :
    IsSuperUniformOn μ p ↔ ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.real {x | p x ≤ u} ≤ u :=
  Iff.rfl

/-- Under a probability measure, marginal super-uniformity on `(0, 1)` extends to all `u ≥ 0`. -/
theorem IsSuperUniformOn.measureReal_le_of_nonneg {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} (hp : IsSuperUniformOn μ p) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {x | p x ≤ u} ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · have hle : ∀ n : ℕ, μ.real {x | p x ≤ (0 : ℝ)} ≤ 1 / ((n : ℝ) + 2) := by
      intro n
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt_n : 1 / ((n : ℝ) + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub_n : {x | p x ≤ (0 : ℝ)} ⊆ {x | p x ≤ 1 / ((n : ℝ) + 2 : ℝ)} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
      exact (measureReal_mono hsub_n).trans (hp _ ⟨hpos_n, hlt_n⟩)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hε_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) ≤ ε := by
      rw [div_le_iff₀ hε_pos]
      have h2 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      nlinarith
    linarith [hle n]
  · by_cases hu1 : u < 1
    · exact hp u ⟨hpos, hu1⟩
    · push Not at hu1
      exact measureReal_le_one.trans hu1

end SuperUniform

section PositiveDependence

variable {ι 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Conditional expectation of `f` given a measurable event `A`:
`(∫ x in A, f x ∂μ) / μ.real A`. -/
noncomputable def condExpEvent (μ : Measure 𝒳) (A : Set 𝒳) (f : 𝒳 → ℝ) : ℝ :=
  (∫ x in A, f x ∂μ) / μ.real A

/-- Definitional unfolding of `condExpEvent`. -/
lemma condExpEvent_def (μ : Measure 𝒳) (A : Set 𝒳) (f : 𝒳 → ℝ) :
    condExpEvent μ A f = (∫ x in A, f x ∂μ) / μ.real A :=
  rfl

/-- Positive regression dependency on each subset (`PRDS`, `\label{ASM_POS_DEPENDENCE}`): for
every true null `i ∈ Statistics.trueNulls H μ` and every bounded measurable coordinatewise
monotone function `ψ : (ι → ℝ) → ℝ`, `E[ψ(P) | P_i ≤ p]` is non-decreasing in `p` over `p > 0`
where `μ.real {x | P i x ≤ p} > 0`. -/
def isPRDS [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (P : ι → 𝒳 → ℝ) : Prop :=
  ∀ i ∈ Statistics.trueNulls H μ, ∀ (ψ : (ι → ℝ) → ℝ),
    Measurable ψ → Monotone ψ → (∃ C : ℝ, ∀ y, |ψ y| ≤ C) →
    ∀ {p₁ p₂ : ℝ}, 0 < p₁ → p₁ ≤ p₂ →
      0 < μ.real {x | P i x ≤ p₁} →
      condExpEvent μ {x | P i x ≤ p₁} (fun x ↦ ψ (fun j ↦ P j x)) ≤
        condExpEvent μ {x | P i x ≤ p₂} (fun x ↦ ψ (fun j ↦ P j x))

/-- Definitional unfolding of `isPRDS`. -/
lemma isPRDS_def [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (P : ι → 𝒳 → ℝ) :
    isPRDS H μ P =
      ∀ i ∈ Statistics.trueNulls H μ, ∀ (ψ : (ι → ℝ) → ℝ),
        Measurable ψ → Monotone ψ → (∃ C : ℝ, ∀ y, |ψ y| ≤ C) →
        ∀ {p₁ p₂ : ℝ}, 0 < p₁ → p₁ ≤ p₂ →
          0 < μ.real {x | P i x ≤ p₁} →
          condExpEvent μ {x | P i x ≤ p₁} (fun x ↦ ψ (fun j ↦ P j x)) ≤
            condExpEvent μ {x | P i x ≤ p₂} (fun x ↦ ψ (fun j ↦ P j x)) :=
  rfl

/-- Positive dependence with respect to a binary error event family `E : ℝ → Set 𝒳`
(corresponding to `{x | L(β, x) > 0}`, `\label{ASM_POS_DEPENDENCE_L}`):
for every bounded measurable coordinatewise monotone `ψ : (ι → ℝ) → ℝ`,
`E[ψ(P) | E β]` is non-decreasing in `β` over `β > 0` where `μ.real (E β) > 0`. -/
def IsPositiveDependentError (μ : Measure 𝒳) (P : ι → 𝒳 → ℝ) (E : ℝ → Set 𝒳) : Prop :=
  ∀ (ψ : (ι → ℝ) → ℝ),
    Measurable ψ → Monotone ψ → (∃ C : ℝ, ∀ y, |ψ y| ≤ C) →
    ∀ {β₁ β₂ : ℝ}, 0 < β₁ → β₁ ≤ β₂ →
      0 < μ.real (E β₁) →
      condExpEvent μ (E β₁) (fun x ↦ ψ (fun j ↦ P j x)) ≤
        condExpEvent μ (E β₂) (fun x ↦ ψ (fun j ↦ P j x))

/-- Definitional unfolding of `IsPositiveDependentError`. -/
lemma isPositiveDependentError_def (μ : Measure 𝒳) (P : ι → 𝒳 → ℝ) (E : ℝ → Set 𝒳) :
    IsPositiveDependentError μ P E =
      ∀ (ψ : (ι → ℝ) → ℝ),
        Measurable ψ → Monotone ψ → (∃ C : ℝ, ∀ y, |ψ y| ≤ C) →
        ∀ {β₁ β₂ : ℝ}, 0 < β₁ → β₁ ≤ β₂ →
          0 < μ.real (E β₁) →
          condExpEvent μ (E β₁) (fun x ↦ ψ (fun j ↦ P j x)) ≤
            condExpEvent μ (E β₂) (fun x ↦ ψ (fun j ↦ P j x)) :=
  rfl

/-- Equivalence between `isPRDS` (`\label{ASM_POS_DEPENDENCE}`) and `IsPositiveDependentError`
(`\label{ASM_POS_DEPENDENCE_L}`)
applied to the single-coordinate threshold error events `E_i(β) = {x | P i x ≤ β}` for all
`i ∈ Statistics.trueNulls H μ`. -/
theorem isPRDS_iff_forall_isPositiveDependentError [Fintype ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (P : ι → 𝒳 → ℝ) :
    isPRDS H μ P ↔
      ∀ i ∈ Statistics.trueNulls H μ,
        IsPositiveDependentError μ P (fun β ↦ {x | P i x ≤ β}) :=
  Iff.rfl

/-- Equivalent cross-multiplied form of `IsPositiveDependentError` avoiding division by `0` when
`E` is monotone in `β`. -/
theorem IsPositiveDependentError.mul_le_mul {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} {E : ℝ → Set 𝒳} (hpos : IsPositiveDependentError μ P E)
    (hE_mono : Monotone E) {ψ : (ι → ℝ) → ℝ}
    (hψ_meas : Measurable ψ) (hψ_mono : Monotone ψ) (hψ_bdd : ∃ C : ℝ, ∀ y, |ψ y| ≤ C)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    (∫ x in E β₁, ψ (fun j ↦ P j x) ∂μ) * μ.real (E β₂) ≤
      (∫ x in E β₂, ψ (fun j ↦ P j x) ∂μ) * μ.real (E β₁) := by
  by_cases hm₁ : 0 < μ.real (E β₁)
  · have hm₂ : 0 < μ.real (E β₂) := lt_of_lt_of_le hm₁ (measureReal_mono (hE_mono hβ₁₂))
    have hdiv := hpos ψ hψ_meas hψ_mono hψ_bdd hβ₁ hβ₁₂ hm₁
    rw [condExpEvent_def, condExpEvent_def, div_le_div_iff₀ hm₁ hm₂] at hdiv
    exact hdiv
  · have hm₁_eq : μ.real (E β₁) = 0 :=
      le_antisymm (not_lt.mp hm₁) MeasureTheory.measureReal_nonneg
    have hE₁_null : μ (E β₁) = 0 := by
      have hne_top : μ (E β₁) ≠ ⊤ := measure_ne_top μ _
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left hne_top] at hm₁_eq
    simp [hm₁_eq, setIntegral_measure_zero _ hE₁_null]

end PositiveDependence

section IndependenceLemma

/-! ### Lemma 3.1: Intersection-event positive dependence under independence -/

private def boxSet (n : ℕ) (M : Fin n → Bool) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ k, M k = true → z k ≤ a k}

private theorem measurableSet_boxSet (n : ℕ) (M : Fin n → Bool) (a : Fin n → ℝ) :
    MeasurableSet (boxSet n M a) := by
  have h_eq : boxSet n M a =
      ⋂ k : Fin n, if M k = true then {z : Fin n → ℝ | z k ≤ a k} else Set.univ := by
    ext z
    simp [boxSet]
  rw [h_eq]
  refine MeasurableSet.iInter fun k ↦ ?_
  by_cases hk : M k = true
  · simp [hk, measurableSet_le (measurable_pi_apply k) measurable_const]
  · simp [hk]

private theorem integral_Iic_mul_le_oneDim {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mono : Monotone g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Iic a, g x ∂ν) * ν.real (Set.Iic b) ≤
      (∫ x in Set.Iic b, g x ∂ν) * ν.real (Set.Iic a) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (ae_of_all ν hC)
  have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le.mpr hx₂.1 hx₁
  have hm_split : ν.real (Set.Iic b) = ν.real (Set.Iic a) + ν.real (Set.Ioc a b) := by
    rw [hsplit, measureReal_union hdisj measurableSet_Ioc]
  have hint_split : (∫ x in Set.Iic b, g x ∂ν) =
      (∫ x in Set.Iic a, g x ∂ν) + (∫ x in Set.Ioc a b, g x ∂ν) := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
  have hle_a : (∫ x in Set.Iic a, g x ∂ν) ≤ g a * ν.real (Set.Iic a) := by
    calc
      (∫ x in Set.Iic a, g x ∂ν) ≤ ∫ _ in Set.Iic a, g a ∂ν :=
        setIntegral_mono_on hg_int.integrableOn (integrableOn_const (hs := measure_ne_top ν _))
          measurableSet_Iic fun x hx ↦ hg_mono hx
      _ = g a * ν.real (Set.Iic a) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hge_a : g a * ν.real (Set.Ioc a b) ≤ ∫ x in Set.Ioc a b, g x ∂ν := by
    calc
      g a * ν.real (Set.Ioc a b) = ∫ _ in Set.Ioc a b, g a ∂ν := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Ioc a b, g x ∂ν :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _)) hg_int.integrableOn
          measurableSet_Ioc fun x hx ↦ hg_mono (le_of_lt hx.1)
  rw [hm_split, hint_split]
  nlinarith [MeasureTheory.measureReal_nonneg (μ := ν) (s := Set.Iic a),
    MeasureTheory.measureReal_nonneg (μ := ν) (s := Set.Ioc a b)]

private theorem pi_boxSet_fin_succ (n : ℕ) (M : Fin (n + 1) → Bool) (a : Fin (n + 1) → ℝ) :
    boxSet (n + 1) M a =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0) ⁻¹'
        ((if M 0 = true then Set.Iic (a 0) else Set.univ) ×ˢ
          boxSet n (Fin.tail M) (Fin.tail a)) := by
  ext z
  simp only [boxSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
    MeasurableEquiv.piFinSuccAbove_apply]
  constructor
  · intro hz
    refine ⟨?_, fun j hj ↦ hz j.succ hj⟩
    by_cases h0 : M 0 = true
    · simpa [h0] using hz 0 h0
    · simp [h0]
  · rintro ⟨h0, htail⟩ i hi
    refine Fin.cases ?_ ?_ i hi
    · intro hM0
      simpa [hM0] using h0
    · intro j hMj
      exact htail j hMj

private theorem integral_boxSet_mul_le_pi_fin :
    ∀ (n : ℕ) (M : Fin n → Bool) (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      {ψ : (Fin n → ℝ) → ℝ}, Measurable ψ → Monotone ψ → (∃ C : ℝ, ∀ y, |ψ y| ≤ C) →
      ∀ {a b : Fin n → ℝ}, a ≤ b →
        (∫ z in boxSet n M a, ψ z ∂(Measure.pi ν)) * (Measure.pi ν).real (boxSet n M b) ≤
          (∫ z in boxSet n M b, ψ z ∂(Measure.pi ν)) * (Measure.pi ν).real (boxSet n M a)
  | 0, M, ν, _, ψ, _, _, _, a, b, _ => by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact le_rfl
  | n + 1, M, ν, hprob, ψ, hψ_meas, hψ_mono, hψ_bdd, a, b, hab => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let ν' : Fin n → Measure ℝ := Fin.tail ν
    have hprob' : ∀ i, IsProbabilityMeasure (ν' i) := fun i ↦ hprob i.succ
    let μ₀ : Measure ℝ := ν 0
    let π' : Measure (Fin n → ℝ) := Measure.pi ν'
    have hmp : (Measure.pi ν).map e = μ₀.prod π' :=
      (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).map_eq
    let ψ' : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ψ (e.symm p)
    have hψ'_meas : Measurable ψ' := hψ_meas.comp e.symm.measurable
    have hψ_comp : ∀ z, ψ z = ψ' (e z) := fun z ↦ by
      simp [ψ']
    obtain ⟨C, hC⟩ := hψ_bdd
    have hψ'_int : Integrable ψ' (μ₀.prod π') :=
      Integrable.of_bound hψ'_meas.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC _)
    let A₀ : ℝ → Set ℝ := fun x₀ ↦ if M 0 = true then Set.Iic x₀ else Set.univ
    have hA₀_meas (x₀ : ℝ) : MeasurableSet (A₀ x₀) := by
      dsimp [A₀]
      split_ifs
      · exact measurableSet_Iic
      · exact MeasurableSet.univ
    have h_int_eq (c : Fin (n + 1) → ℝ) :
        (∫ z in boxSet (n + 1) M c, ψ z ∂(Measure.pi ν)) =
          ∫ x₀ in A₀ (c 0),
            (∫ y in boxSet n (Fin.tail M) (Fin.tail c), ψ' (x₀, y) ∂π') ∂μ₀ := by
      have h1 : (∫ z in boxSet (n + 1) M c, ψ z ∂(Measure.pi ν)) =
          ∫ p in A₀ (c 0) ×ˢ boxSet n (Fin.tail M) (Fin.tail c), ψ' p ∂(μ₀.prod π') := by
        rw [← hmp, e.measurableEmbedding.setIntegral_map]
        have hpre : e ⁻¹' (A₀ (c 0) ×ˢ boxSet n (Fin.tail M) (Fin.tail c)) =
            boxSet (n + 1) M c :=
          (pi_boxSet_fin_succ n M c).symm
        rw [hpre]
        exact setIntegral_congr_fun (measurableSet_boxSet (n + 1) M c) fun z _ ↦ hψ_comp z
      rw [h1, MeasureTheory.setIntegral_prod ψ' hψ'_int.integrableOn]
    have h_meas_eq (c : Fin (n + 1) → ℝ) :
        (Measure.pi ν).real (boxSet (n + 1) M c) =
          μ₀.real (A₀ (c 0)) * π'.real (boxSet n (Fin.tail M) (Fin.tail c)) := by
      have h1 : (Measure.pi ν) (boxSet (n + 1) M c) =
          (μ₀.prod π') (A₀ (c 0) ×ˢ boxSet n (Fin.tail M) (Fin.tail c)) := by
        rw [← hmp, e.measurableEmbedding.map_apply, (pi_boxSet_fin_succ n M c).symm]
      simp only [Measure.real, h1, Measure.prod_prod, ENNReal.toReal_mul]
    let F_a : ℝ → ℝ := fun x₀ ↦ ∫ y in boxSet n (Fin.tail M) (Fin.tail a), ψ' (x₀, y) ∂π'
    let F_b : ℝ → ℝ := fun x₀ ↦ ∫ y in boxSet n (Fin.tail M) (Fin.tail b), ψ' (x₀, y) ∂π'
    have h_meas_slice (c : Fin n → ℝ) :
        Measurable fun x₀ : ℝ ↦ ∫ y in boxSet n (Fin.tail M) c, ψ' (x₀, y) ∂π' := by
      have hg_meas : Measurable ((Set.univ ×ˢ boxSet n (Fin.tail M) c).indicator ψ') :=
        hψ'_meas.indicator (MeasurableSet.univ.prod (measurableSet_boxSet n (Fin.tail M) c))
      have hsm := hg_meas.stronglyMeasurable.integral_prod_right' (ν := π')
      have hfn : (fun x₀ : ℝ ↦ ∫ y in boxSet n (Fin.tail M) c, ψ' (x₀, y) ∂π') =
          fun x₀ ↦ ∫ y, (Set.univ ×ˢ boxSet n (Fin.tail M) c).indicator ψ' (x₀, y) ∂π' := by
        ext x₀
        rw [← integral_indicator (measurableSet_boxSet n (Fin.tail M) c)]
        congr 1
        ext y
        by_cases hy : y ∈ boxSet n (Fin.tail M) c <;> simp [Set.indicator, hy]
      exact hfn ▸ hsm.measurable
    have hFb_meas : Measurable F_b := h_meas_slice (Fin.tail b)
    have hFb_mono : Monotone F_b := by
      intro x₁ x₂ hx
      refine setIntegral_mono_on
        (Integrable.of_bound
          (hψ'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (ae_of_all _ fun y ↦ hC _)).integrableOn
        (Integrable.of_bound
          (hψ'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (ae_of_all _ fun y ↦ hC _)).integrableOn
        (measurableSet_boxSet n (Fin.tail M) (Fin.tail b)) fun y _ ↦ hψ_mono fun i ↦ ?_
      refine Fin.cases ?_ ?_ i
      · exact hx
      · intro j; exact le_rfl
    have h_abs_slice (c : Fin n → ℝ) (x₀ : ℝ) :
        |∫ y in boxSet n (Fin.tail M) c, ψ' (x₀, y) ∂π'| ≤ max C 0 := by
      calc
        |∫ y in boxSet n (Fin.tail M) c, ψ' (x₀, y) ∂π'|
          ≤ ∫ y in boxSet n (Fin.tail M) c, |ψ' (x₀, y)| ∂π' :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in boxSet n (Fin.tail M) c, max C 0 ∂π' :=
            setIntegral_mono_on
              (Integrable.of_bound
                (hψ'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                C (ae_of_all _ fun y ↦ hC _)).norm.integrableOn
              (integrableOn_const (hs := measure_ne_top π' _))
              (measurableSet_boxSet n (Fin.tail M) c)
              fun y _ ↦ (hC _).trans (le_max_left _ _)
        _ = max C 0 * π'.real (boxSet n (Fin.tail M) c) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ max C 0 * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one (le_max_right _ _)
        _ = max C 0 := mul_one _
    have hFb_bdd : ∃ C' : ℝ, ∀ x₀, |F_b x₀| ≤ C' := ⟨max C 0, h_abs_slice (Fin.tail b)⟩
    have hFa_int : IntegrableOn F_a (A₀ (a 0)) μ₀ :=
      (Integrable.of_bound (h_meas_slice (Fin.tail a)).aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x₀ ↦ h_abs_slice (Fin.tail a) x₀)).integrableOn
    have hFb_int : IntegrableOn F_b (A₀ (a 0)) μ₀ :=
      (Integrable.of_bound hFb_meas.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x₀ ↦ h_abs_slice (Fin.tail b) x₀)).integrableOn
    have h_inner : ∀ x₀ : ℝ,
        F_a x₀ * π'.real (boxSet n (Fin.tail M) (Fin.tail b)) ≤
          F_b x₀ * π'.real (boxSet n (Fin.tail M) (Fin.tail a)) := by
      intro x₀
      refine integral_boxSet_mul_le_pi_fin n (Fin.tail M) ν'
        (hψ'_meas.comp (measurable_const.prodMk measurable_id))
        (fun y₁ y₂ hy ↦ hψ_mono fun i ↦ Fin.cases le_rfl (fun j ↦ hy j) i)
        ⟨C, fun y ↦ hC _⟩ (fun j ↦ hab j.succ)
    have h_step1 :
        (∫ x₀ in A₀ (a 0), F_a x₀ ∂μ₀) * π'.real (boxSet n (Fin.tail M) (Fin.tail b)) ≤
          (∫ x₀ in A₀ (a 0), F_b x₀ ∂μ₀) * π'.real (boxSet n (Fin.tail M) (Fin.tail a)) := by
      rw [← integral_mul_const, ← integral_mul_const]
      exact setIntegral_mono_on (hFa_int.mul_const _) (hFb_int.mul_const _) (hA₀_meas (a 0))
        fun x₀ _ ↦ h_inner x₀
    have h_step2 :
        (∫ x₀ in A₀ (a 0), F_b x₀ ∂μ₀) * μ₀.real (A₀ (b 0)) ≤
          (∫ x₀ in A₀ (b 0), F_b x₀ ∂μ₀) * μ₀.real (A₀ (a 0)) := by
      by_cases hM0 : M 0 = true
      · simp only [A₀, hM0, ↓reduceIte]
        exact integral_Iic_mul_le_oneDim hFb_meas hFb_mono hFb_bdd (hab 0)
      · simp only [A₀, hM0]
        exact le_rfl
    rw [h_int_eq a, h_int_eq b, h_meas_eq a, h_meas_eq b]
    change (∫ x₀ in A₀ (a 0), F_a x₀ ∂μ₀) *
        (μ₀.real (A₀ (b 0)) * π'.real (boxSet n (Fin.tail M) (Fin.tail b))) ≤
      (∫ x₀ in A₀ (b 0), F_b x₀ ∂μ₀) *
        (μ₀.real (A₀ (a 0)) * π'.real (boxSet n (Fin.tail M) (Fin.tail a)))
    have hpa : 0 ≤ π'.real (boxSet n (Fin.tail M) (Fin.tail a)) := MeasureTheory.measureReal_nonneg
    have hpb : 0 ≤ π'.real (boxSet n (Fin.tail M) (Fin.tail b)) := MeasureTheory.measureReal_nonneg
    have hm0a : 0 ≤ μ₀.real (A₀ (a 0)) := MeasureTheory.measureReal_nonneg
    have hm0b : 0 ≤ μ₀.real (A₀ (b 0)) := MeasureTheory.measureReal_nonneg
    calc
      (∫ x₀ in A₀ (a 0), F_a x₀ ∂μ₀) *
          (μ₀.real (A₀ (b 0)) * π'.real (boxSet n (Fin.tail M) (Fin.tail b)))
        = ((∫ x₀ in A₀ (a 0), F_a x₀ ∂μ₀) * π'.real (boxSet n (Fin.tail M) (Fin.tail b))) *
            μ₀.real (A₀ (b 0)) := by ring
      _ ≤ ((∫ x₀ in A₀ (a 0), F_b x₀ ∂μ₀) * π'.real (boxSet n (Fin.tail M) (Fin.tail a))) *
            μ₀.real (A₀ (b 0)) :=
          mul_le_mul_of_nonneg_right h_step1 hm0b
      _ = ((∫ x₀ in A₀ (a 0), F_b x₀ ∂μ₀) * μ₀.real (A₀ (b 0))) *
            π'.real (boxSet n (Fin.tail M) (Fin.tail a)) := by ring
      _ ≤ ((∫ x₀ in A₀ (b 0), F_b x₀ ∂μ₀) * μ₀.real (A₀ (a 0))) *
            π'.real (boxSet n (Fin.tail M) (Fin.tail a)) :=
          mul_le_mul_of_nonneg_right h_step2 hpa
      _ = (∫ x₀ in A₀ (b 0), F_b x₀ ∂μ₀) *
            (μ₀.real (A₀ (a 0)) * π'.real (boxSet n (Fin.tail M) (Fin.tail a))) := by ring

/-- **Intersection-event positive dependence under independence**
(`\label{LEMMA_POS_INDPENDENCE}`): if the `p`-values `P : ι → 𝒳 → ℝ` are mutually independent
(`ProbabilityTheory.iIndepFun P μ`), `S : Set ι` is a subset of hypotheses, and `t : ι → ℝ →
ℝ` is a family of functions monotone on `(0, ∞)` for every `i ∈ S`, then the intersection
event `E(β) = {x | ∀ i ∈ S, P i x ≤ t i β}` satisfies `IsPositiveDependentError μ P E`. -/
theorem isPositiveDependentError_iInter_of_iIndepFun {ι 𝒳 : Type*} [Finite ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    (S : Set ι) {t : ι → ℝ → ℝ} (ht_mono : ∀ i ∈ S, MonotoneOn (t i) (Set.Ioi 0)) :
    IsPositiveDependentError μ P (fun β ↦ {x | ∀ i ∈ S, P i x ≤ t i β}) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  intro ψ hψ_meas hψ_mono hψ_bdd β₁ β₂ hβ₁ hβ₁₂ hm₁
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let M : Fin (Fintype.card ι) → Bool := fun k ↦ decide (e.symm k ∈ S)
  let φ : 𝒳 → Fin (Fintype.card ι) → ℝ := fun x k ↦ P (e.symm k) x
  have hφ_meas : Measurable φ := Measurable.of_eval fun k ↦ hP_meas (e.symm k)
  let ν : Fin (Fintype.card ι) → Measure ℝ := fun k ↦ μ.map (P (e.symm k))
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    have _ : AEMeasurable (P (e.symm k)) μ := (hP_meas (e.symm k)).aemeasurable
    exact inferInstance
  have hφ_indep : iIndepFun (fun k x ↦ P (e.symm k) x) μ :=
    hP_indep.precomp e.symm.injective
  have hmap : μ.map φ = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hP_meas (e.symm k)).aemeasurable).mp hφ_indep
  let ψ' : (Fin (Fintype.card ι) → ℝ) → ℝ := fun z ↦ ψ (fun i ↦ z (e i))
  have hψ'_meas : Measurable ψ' :=
    hψ_meas.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))
  have hψ'_mono : Monotone ψ' := fun z₁ z₂ hz ↦ hψ_mono fun i ↦ hz (e i)
  obtain ⟨C, hC⟩ := hψ_bdd
  have hψ'_bdd : ∃ C' : ℝ, ∀ z, |ψ' z| ≤ C' := ⟨C, fun z ↦ hC _⟩
  let c : ℝ → Fin (Fintype.card ι) → ℝ := fun β k ↦
    if M k = true then t (e.symm k) β else 0
  have hab : c β₁ ≤ c β₂ := by
    intro k
    dsimp [c, M]
    split_ifs with hk
    · exact ht_mono (e.symm k) (decide_eq_true_eq.mp hk) hβ₁ hβ₂ hβ₁₂
    · exact le_rfl
  have h_event (β : ℝ) :
      {x | ∀ i ∈ S, P i x ≤ t i β} = φ ⁻¹' boxSet (Fintype.card ι) M (c β) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_preimage, boxSet, φ, c, M]
    constructor
    · intro h k hk
      have hkS : e.symm k ∈ S := decide_eq_true_eq.mp hk
      simpa [hk] using h (e.symm k) hkS
    · intro h i hi
      have hMi : decide (e.symm (e i) ∈ S) = true := decide_eq_true (by simpa using hi)
      have hres := h (e i) hMi
      simp only [Equiv.symm_apply_apply, decide_eq_true_eq, hi, ↓reduceIte] at hres
      exact hres
  have h_int_transport (β : ℝ) :
      (∫ x in {x | ∀ i ∈ S, P i x ≤ t i β}, ψ (fun j ↦ P j x) ∂μ) =
        ∫ z in boxSet (Fintype.card ι) M (c β), ψ' z ∂(Measure.pi ν) := by
    rw [h_event β, ← hmap, setIntegral_map (measurableSet_boxSet (Fintype.card ι) M (c β))
      hψ'_meas.aestronglyMeasurable hφ_meas.aemeasurable]
    refine setIntegral_congr_fun (hφ_meas (measurableSet_boxSet (Fintype.card ι) M (c β)))
      fun x _ ↦ ?_
    simp [ψ', φ]
  have h_meas_transport (β : ℝ) :
      μ.real {x | ∀ i ∈ S, P i x ≤ t i β} =
        (Measure.pi ν).real (boxSet (Fintype.card ι) M (c β)) := by
    rw [h_event β, ← hmap, Measure.real, Measure.real,
      Measure.map_apply hφ_meas (measurableSet_boxSet (Fintype.card ι) M (c β))]
  have h_cross :=
    integral_boxSet_mul_le_pi_fin (Fintype.card ι) M ν hψ'_meas hψ'_mono hψ'_bdd hab
  rw [← h_int_transport β₁, ← h_int_transport β₂, ← h_meas_transport β₁,
    ← h_meas_transport β₂] at h_cross
  have hm₂ : 0 < μ.real {x | ∀ i ∈ S, P i x ≤ t i β₂} := by
    refine lt_of_lt_of_le hm₁ (measureReal_mono fun x hx i hi ↦ ?_)
    exact (hx i hi).trans (ht_mono i hi hβ₁ hβ₂ hβ₁₂)
  rw [condExpEvent_def, condExpEvent_def, div_le_div_iff₀ hm₁ hm₂]
  exact h_cross

/-- Specialization of `isPositiveDependentError_iInter_of_iIndepFun`
(`\label{LEMMA_POS_INDPENDENCE}`) to full intersection over all `i : ι` with globally monotone
thresholds. -/
theorem isPositiveDependentError_iInter_of_iIndepFun_univ {ι 𝒳 : Type*} [Finite ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    {t : ι → ℝ → ℝ} (ht_mono : ∀ i, Monotone (t i)) :
    IsPositiveDependentError μ P (fun β ↦ {x | ∀ i, P i x ≤ t i β}) := by
  simpa using isPositiveDependentError_iInter_of_iIndepFun hP_meas hP_indep Set.univ
    (fun i _ ↦ (ht_mono i).monotoneOn _)

/-- Mutual independence of measurable `p`-values implies `isPRDS H μ P` for every hypothesis
family `H`. -/
theorem isPRDS_of_iIndepFun {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ) :
    isPRDS H μ P := by
  rw [isPRDS_iff_forall_isPositiveDependentError]
  intro i _
  simpa using isPositiveDependentError_iInter_of_iIndepFun hP_meas hP_indep ({i} : Set ι)
    fun _ _ ↦ monotoneOn_id

end IndependenceLemma

end Papers.arxiv_1812_00258

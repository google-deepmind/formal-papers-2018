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

public import PaperLib.NumberTheory.FunctionField.HayesCharacter
public import Papers.arxiv_1810_00483.BrickTabloids
public import Papers.arxiv_1810_00483.Defs

/-!
# Hayes Characters on Monic Polynomials, Generalized Arithmetic Progressions, and Symmetric Sums

Bridges `PaperLib.NumberTheory.FunctionField.HayesCharacter` to `MonicPoly Fq`, defines
generalized arithmetic progressions `genArithProg`, proves the indicator, sum, and empirical
variance identities over `monicCoprimePolys Fq n M`, and establishes degree-slice multiplicativity
and symmetric-polynomial representations of factorization-type character sums under standard Lean
axioms.

## Main declarations

* `hayesEval`, `genArithProg`, `genArithProg_eq_arithProg_inter_shortInterval`,
  `genArithProg_one_right`, `genArithProg_zero_left`, `genArithProg_subset_monicCoprimePolys`,
  `card_genArithProg`, `degreeSum_hayesEval`.
* `finsetVariance`, `exists_monicOfDeg_hayesQuotMk_eq`, `mean_sum_genArithProg_eq`,
  `lemshort_indicator`, `sum_genArithProg_eq_sum_characters`, `sum_genArithProg_eq_meanValue_add`,
  `finsetVariance_sum_genArithProg_eq`, `finsetVariance_sum_genArithProg`.
* `degreeSum_mul_hayesEval_eq_sum_extFactTypesOfSize`, `norm_degreeSum_mul_hayesEval_le`,
  `degreeSum_hayesEval_mul_factTypeInd_eq_prod`, `degreeSum_factTypeOfPartition_eq_aeval_msymm`,
  `aeval_psumPart_hayesEval`, `degreeSum_factTypeOfPartition_eq_sum_connCoeff`.

## Source correspondence

* `MeanValue.tex` (`arXiv:1810.00483v2`):
  * Section 2 (triangle-inequality reduction, lines 260–263): `norm_degreeSum_mul_hayesEval_le`.
  * Section 3.1.1 (character orthogonality and `GAP`, lines 285–304): `hayesEval`, `genArithProg`,
    `degreeSum_hayesEval`.
  * Section 3.2 (Lemma 3.2, lines 366–404): `finsetVariance`, `lemshort_indicator`,
    `sum_genArithProg_eq_meanValue_add`, `finsetVariance_sum_genArithProg`.
  * Sections 5.1–5.2 (Lemmas 5.1 and 5.2, lines 427–470):
    `degreeSum_hayesEval_mul_factTypeInd_eq_prod`, `degreeSum_factTypeOfPartition_eq_aeval_msymm`,
    `aeval_psumPart_hayesEval`, `degreeSum_factTypeOfPartition_eq_sum_connCoeff`.
-/

public section

namespace Papers.arxiv_1810_00483

open Polynomial

/-! ### 1. Hayes Character Evaluation on `MonicPoly` and Generalized Arithmetic Progressions -/

section RingEval
variable {Fq : Type*} [CommRing Fq] {R : Type*} [CommMonoidWithZero R] {ℓ : ℕ} {M : Fq[X]}

/-- Evaluation of a Hayes character `χ` on a monic polynomial `f : MonicPoly Fq`. -/
noncomputable def hayesEval (χ : HayesCharacter Fq R ℓ M) (f : MonicPoly Fq) : R := χ.evalPoly f.1

/-- Definitional unfolding of `hayesEval`. -/
theorem hayesEval_def (χ : HayesCharacter Fq R ℓ M) (f : MonicPoly Fq) :
    hayesEval χ f = χ.evalPoly f.1 := by unfold hayesEval; rfl

/-- Evaluation of `hayesEval` via `Polynomial.hayesQuotMk`. -/
theorem hayesEval_eq_hayesQuotMk (χ : HayesCharacter Fq R ℓ M) (f : MonicPoly Fq) :
    hayesEval χ f = χ (hayesQuotMk ℓ M f) := by
  rw [hayesEval_def, χ.evalPoly_of_monic f.2]

/-- Simp evaluation of `hayesEval` on an explicit monic subtype constructor `⟨p, hp⟩`. -/
@[simp, grind =] theorem hayesEval_apply (χ : HayesCharacter Fq R ℓ M) (p : Fq[X])
    (hp : p.Monic) : hayesEval χ ⟨p, hp⟩ = χ (hayesQuotMk ℓ M ⟨p, hp⟩) :=
  hayesEval_eq_hayesQuotMk χ ⟨p, hp⟩

/-- Every Hayes character evaluates to `1` at `1 : MonicPoly Fq`. -/
@[simp, grind =] theorem hayesEval_one (χ : HayesCharacter Fq R ℓ M) : hayesEval χ 1 = 1 := by
  rw [hayesEval_def, MonicPoly.coe_one, χ.evalPoly_one]

/-- Multiplicativity of `hayesEval` on `MonicPoly Fq`. -/
@[simp, grind =] theorem hayesEval_mul (χ : HayesCharacter Fq R ℓ M) (f g : MonicPoly Fq) :
    hayesEval χ (f * g) = hayesEval χ f * hayesEval χ g := by
  rw [hayesEval_def, hayesEval_def, hayesEval_def, MonicPoly.coe_mul,
    χ.evalPoly_mul_of_monic f.2 g.2]

/-- Power preservation of `hayesEval` on `MonicPoly Fq`. -/
@[simp, grind =] theorem hayesEval_pow (χ : HayesCharacter Fq R ℓ M) (f : MonicPoly Fq) (k : ℕ) :
    hayesEval χ (f ^ k) = hayesEval χ f ^ k := by
  rw [hayesEval_def, hayesEval_def, MonicPoly.coe_pow, χ.evalPoly_pow_of_monic f.2 k]

/-- Finite-product preservation of `hayesEval` on `MonicPoly Fq`. -/
theorem hayesEval_prod {ι : Type*} (χ : HayesCharacter Fq R ℓ M) (s : Finset ι)
    (g : ι → MonicPoly Fq) : hayesEval χ (∏ i ∈ s, g i) = ∏ i ∈ s, hayesEval χ (g i) := by
  simp_rw [hayesEval_def]; rw [MonicPoly.coe_prod, χ.evalPoly_prod_of_monic s fun i _ ↦ (g i).2]

/-- Hayes-congruent monic polynomials take equal values under `hayesEval`. -/
theorem congr_hayesEval (χ : HayesCharacter Fq R ℓ M) {f g : MonicPoly Fq}
    (h : hayesRel ℓ M f g) : hayesEval χ f = hayesEval χ g := by
  rw [hayesEval_def, hayesEval_def, χ.congr_evalPoly h]

/-- Positive character power `(χ ^ d)` (`d ≠ 0`) evaluated via `hayesEval`. -/
theorem pow_hayesEval (χ : HayesCharacter Fq R ℓ M) {d : ℕ} (hd : d ≠ 0) (f : MonicPoly Fq) :
    hayesEval (χ ^ d) f = hayesEval χ f ^ d := by
  rw [hayesEval_def, hayesEval_def, χ.pow_evalPoly_of_monic hd f.2]
end RingEval

section FieldEval
variable {Fq : Type*} [Field Fq] {R : Type*} [CommMonoidWithZero R] {ℓ : ℕ} {M : Fq[X]}

/-- If `f.1` is not coprime to `M` (`M ≠ 0`), then `hayesEval χ f = 0`. -/
theorem hayesEval_of_not_isCoprime (χ : HayesCharacter Fq R ℓ M) (hM : M ≠ 0) {f : MonicPoly Fq}
    (hc : ¬ IsCoprime f.1 M) : hayesEval χ f = 0 := by
  rw [hayesEval_def, χ.evalPoly_of_not_isCoprime hM hc]

/-- Over a nontrivial target `R` (`M ≠ 0`), `hayesEval χ f = 0` iff `¬ IsCoprime f.1 M`. -/
theorem hayesEval_eq_zero_iff [Nontrivial R] (χ : HayesCharacter Fq R ℓ M) (hM : M ≠ 0)
    (f : MonicPoly Fq) : hayesEval χ f = 0 ↔ ¬ IsCoprime f.1 M := by
  rw [hayesEval_def, χ.evalPoly_eq_zero_iff hM f.2]

/-- Evaluation of the trivial Hayes character `1` on `f : MonicPoly Fq` (`M ≠ 0`). -/
theorem one_hayesEval (hM : M ≠ 0) (f : MonicPoly Fq) [Decidable (IsCoprime f.1 M)] :
    hayesEval (1 : HayesCharacter Fq R ℓ M) f = if IsCoprime f.1 M then 1 else 0 := by
  rw [hayesEval_def, HayesCharacter.one_evalPoly_of_monic hM f.2]
end FieldEval

section FiniteFieldGAP
variable {Fq : Type*} [Field Fq] [Finite Fq]

private theorem finite_monicModHayes_units_all (ℓ : ℕ) (M : Fq[X]) :
    Finite (MonicModHayes Fq ℓ M)ˣ := by
  rcases eq_or_ne M 0 with rfl | hM
  · have h1 : ∀ w : (MonicModHayes Fq ℓ 0)ˣ, w = 1 := fun w ↦ by
      obtain ⟨f, hf⟩ := hayesQuotMk_surjective ℓ (0 : Fq[X]) w.1
      obtain ⟨g, hg⟩ := hayesQuotMk_surjective ℓ (0 : Fq[X]) (w⁻¹ : _).1
      have hrel : hayesRel ℓ 0 (f * g) 1 := by
        rw [← hayesQuotMk_eq_iff, map_mul, hf, hg, Units.mul_inv, map_one]
      have hd := congrArg natDegree (sub_eq_zero.mp (zero_dvd_iff.mp (hayesRel_iff.mp hrel).1))
      rw [Submonoid.coe_mul, f.2.natDegree_mul g.2, Submonoid.coe_one, natDegree_one] at hd
      have hd0 : f.1.natDegree = 0 := by omega
      have hf1 : f = 1 := Subtype.ext (congrArg Subtype.val
        ((MonicPoly.eq_one_iff_natDegree_eq_zero ⟨f.1, f.2⟩).mpr hd0))
      exact Units.ext (hf.symm.trans (by rw [hf1, map_one]; rfl))
    have _ : Subsingleton (MonicModHayes Fq ℓ 0)ˣ := ⟨fun u v ↦ (h1 u).trans (h1 v).symm⟩
    exact Finite.of_subsingleton
  · exact finite_monicModHayes_units ℓ hM

/-- On a monic polynomial coprime to `M` (`M ≠ 0`), a complex Hayes character has norm `1`. -/
theorem norm_hayesEval_of_isCoprime {ℓ : ℕ} {M : Fq[X]} (χ : HayesCharacter Fq ℂ ℓ M) (hM : M ≠ 0)
    {f : MonicPoly Fq} (hcop : IsCoprime f.1 M) : ‖hayesEval χ f‖ = 1 := by
  rw [hayesEval_def, χ.norm_evalPoly_of_isCoprime hM f.2 hcop]

/-- Every complex Hayes character satisfies `‖hayesEval χ f‖ ≤ 1` on all `f : MonicPoly Fq`. -/
theorem norm_hayesEval_le_one {ℓ : ℕ} {M : Fq[X]} (χ : HayesCharacter Fq ℂ ℓ M)
    (f : MonicPoly Fq) : ‖hayesEval χ f‖ ≤ 1 := by
  have _ := finite_monicModHayes_units_all (Fq := Fq) ℓ M; rw [hayesEval_eq_hayesQuotMk]
  by_cases hu : IsUnit (hayesQuotMk ℓ M ⟨f.1, f.2⟩)
  · obtain ⟨u, hu'⟩ := hu; rw [← hu', MulChar.norm_apply_unit χ u]
  · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one

/-- Complex conjugation of `hayesEval χ f` equals `hayesEval χ⁻¹ f`. -/
theorem star_hayesEval {ℓ : ℕ} {M : Fq[X]} (χ : HayesCharacter Fq ℂ ℓ M) (f : MonicPoly Fq) :
    starRingEnd ℂ (hayesEval χ f) = hayesEval χ⁻¹ f := by
  have _ := finite_monicModHayes_units_all (Fq := Fq) ℓ M
  rw [hayesEval_eq_hayesQuotMk, hayesEval_eq_hayesQuotMk]
  by_cases hu : IsUnit (hayesQuotMk ℓ M ⟨f.1, f.2⟩)
  · obtain ⟨u, hu'⟩ := hu
    rw [← hu', MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (MulChar.norm_apply_unit χ u)]
  · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, map_zero]

/-- Degree-slice orthogonality of `hayesEval χ` over `monicOfDeg Fq n`. -/
theorem degreeSum_hayesEval {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0) (hn : ℓ + M.natDegree ≤ n)
    (χ : HayesCharacter Fq ℂ ℓ M) [Decidable (χ = 1)] :
    degreeSum Fq n (hayesEval χ) =
      if χ = 1 then (Nat.card Fq ^ (n - M.natDegree) * polyTotient M : ℂ) else 0 := by
  classical
  simp_rw [degreeSum_def, hayesEval_def]
  rw [← χ.sum_monicPolysOfNatDegree_evalPoly hM hn, ← image_val_monicOfDeg Fq n,
    Finset.sum_image fun _ _ _ _ h ↦ MonicPoly.ext h]

/-- Generalized arithmetic progression of monic polynomials of degree `A.1.natDegree` that are
Hayes-congruent to `A` modulo `(ℜ_ℓ, M)`. -/
noncomputable def genArithProg (A : MonicPoly Fq) (ℓ : ℕ) (M : Fq[X]) : Finset (MonicPoly Fq) :=
  by
    classical
    exact (monicOfDeg Fq A.1.natDegree).filter fun f ↦ hayesRel ℓ M f A

/-- Definitional unfolding of `genArithProg`. -/
theorem genArithProg_def (A : MonicPoly Fq) (ℓ : ℕ) (M : Fq[X])
    [DecidablePred fun f : MonicPoly Fq ↦ hayesRel ℓ M f A] :
    genArithProg A ℓ M = (monicOfDeg Fq A.1.natDegree).filter fun f ↦
      hayesRel ℓ M f A := by unfold genArithProg; convert rfl

/-- Membership characterization for `genArithProg A ℓ M`. -/
@[simp, grind =] theorem mem_genArithProg {A f : MonicPoly Fq} {ℓ : ℕ} {M : Fq[X]} :
    f ∈ genArithProg A ℓ M ↔ f.1.natDegree = A.1.natDegree ∧ hayesRel ℓ M f A :=
  by classical rw [genArithProg_def, Finset.mem_filter, mem_monicOfDeg]

/-- Every monic polynomial `A` belongs to `genArithProg A ℓ M`. -/
theorem self_mem_genArithProg (A : MonicPoly Fq) (ℓ : ℕ) (M : Fq[X]) : A ∈ genArithProg A ℓ M :=
  mem_genArithProg.mpr ⟨rfl, hayesRel_refl ℓ M A⟩

/-- Every generalized arithmetic progression `genArithProg A ℓ M` is nonempty. -/
theorem genArithProg_nonempty (A : MonicPoly Fq) (ℓ : ℕ) (M : Fq[X]) :
    (genArithProg A ℓ M).Nonempty := ⟨A, self_mem_genArithProg A ℓ M⟩

/-- When `ℓ + 1 ≤ A.1.natDegree`, `genArithProg A ℓ M` is the intersection of `arithProg A M`
and `shortInterval A (A.1.natDegree - ℓ - 1)`. -/
theorem genArithProg_eq_arithProg_inter_shortInterval [DecidableEq (MonicPoly Fq)]
    (A : MonicPoly Fq) {ℓ : ℕ} (hℓ : ℓ + 1 ≤ A.1.natDegree) (M : Fq[X]) :
    genArithProg A ℓ M = arithProg A M ∩ shortInterval A (A.1.natDegree - ℓ - 1) := by
  ext f; simp only [mem_genArithProg, Finset.mem_inter, mem_arithProg, mem_shortInterval,
    hayesRel_iff]
  refine ⟨fun ⟨hdeg, hdvd, hcoeff⟩ ↦ ⟨⟨hdeg, hdvd⟩, ?_⟩,
    fun ⟨⟨hdeg, hdvd⟩, hshort⟩ ↦ ⟨hdeg, hdvd, fun j hj1 hj2 ↦ ?_⟩⟩
  · have hlt : (f.1 - A.1).degree < ((A.1.natDegree - ℓ : ℕ) : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub, sub_eq_zero]
      rcases lt_trichotomy m A.1.natDegree with hlt | rfl | hgt
      · have hc := hcoeff (A.1.natDegree - m) (by omega) (by omega)
        rwa [nextToLeadingCoeff_of_le_natDegree (by omega),
          nextToLeadingCoeff_of_le_natDegree (by omega), hdeg, Nat.sub_sub_self (by omega)] at hc
      · rw [← leadingCoeff, A.2.leadingCoeff, ← hdeg, ← leadingCoeff, f.2.leadingCoeff]
      · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt), coeff_eq_zero_of_natDegree_lt hgt]
    rcases eq_or_ne (f.1 - A.1) 0 with h0 | hne
    · rw [h0, degree_zero]; exact bot_le
    · have hnat := (natDegree_lt_iff_degree_lt hne).mpr hlt
      exact degree_le_of_natDegree_le (by omega)
  · have hlt : (f.1 - A.1).degree < ((A.1.natDegree - ℓ : ℕ) : WithBot ℕ) := by
      rcases eq_or_ne (f.1 - A.1) 0 with h0 | hne
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      · have hle := natDegree_le_of_degree_le hshort
        exact (natDegree_lt_iff_degree_lt hne).mp (by omega)
    have hzero : (f.1 - A.1).coeff (A.1.natDegree - j) = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (Nat.cast_le.mpr (by omega)))
    rw [nextToLeadingCoeff_of_le_natDegree (by omega),
      nextToLeadingCoeff_of_le_natDegree (by omega), hdeg]
    exact sub_eq_zero.mp (by rwa [coeff_sub] at hzero)

/-- Specializing `M = 1` and `ℓ = A.1.natDegree - h - 1` (`h < A.1.natDegree`) recovers
`shortInterval A h`. -/
theorem genArithProg_one_right (A : MonicPoly Fq) {h : ℕ} (hh : h < A.1.natDegree) :
    genArithProg A (A.1.natDegree - h - 1) 1 = shortInterval A h := by
  classical
  rw [genArithProg_eq_arithProg_inter_shortInterval A (by omega) 1,
    show A.1.natDegree - (A.1.natDegree - h - 1) - 1 = h by omega]
  exact Finset.inter_eq_right.mpr fun f hf ↦
    mem_arithProg.mpr ⟨mem_monicOfDeg.mp (shortInterval_subset_monicOfDeg hh hf), one_dvd _⟩

/-- Specializing `ℓ = 0` recovers the polynomial arithmetic progression `arithProg A M`. -/
theorem genArithProg_zero_left (A : MonicPoly Fq) (M : Fq[X]) :
    genArithProg A 0 M = arithProg A M := by
  ext f; simp only [mem_genArithProg, mem_arithProg, hayesRel_iff]
  exact ⟨fun ⟨hdeg, hdvd, _⟩ ↦ ⟨hdeg, hdvd⟩,
    fun ⟨hdeg, hdvd⟩ ↦ ⟨hdeg, hdvd, fun _ hj1 hj2 ↦ by omega⟩⟩

/-- When `IsCoprime A.1 M`, `genArithProg A ℓ M ⊆ monicCoprimePolys Fq A.1.natDegree M`. -/
theorem genArithProg_subset_monicCoprimePolys {A : MonicPoly Fq} {ℓ : ℕ} {M : Fq[X]}
    (hcop : IsCoprime A.1 M) : genArithProg A ℓ M ⊆ monicCoprimePolys Fq A.1.natDegree M :=
  Finset.Subset.trans (fun _ hf ↦ mem_arithProg.mpr ⟨(mem_genArithProg.mp hf).1,
    (hayesRel_iff.mp (mem_genArithProg.mp hf).2).1⟩) (arithProg_subset_monicCoprimePolys hcop)

/-- For `M ≠ 0` and `ℓ + M.natDegree ≤ A.1.natDegree`, `genArithProg A ℓ M` has exact
cardinality `Nat.card Fq ^ (A.1.natDegree - (ℓ + M.natDegree))`. -/
theorem card_genArithProg {A : MonicPoly Fq} {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hle : ℓ + M.natDegree ≤ A.1.natDegree) :
    (genArithProg A ℓ M).card = Nat.card Fq ^ (A.1.natDegree - (ℓ + M.natDegree)) := by
  classical
  rw [← card_filter_monicPolysOfNatDegree_hayesQuotMk ℓ hM hle (hayesQuotMk ℓ M ⟨A.1, A.2⟩)]
  refine Finset.card_bij (fun f _ ↦ f.1) (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ MonicPoly.ext h)
    fun p hp ↦ ?_
  · obtain ⟨hdeg, hrel⟩ := mem_genArithProg.mp hf
    exact Finset.mem_filter.mpr ⟨(mem_monicPolysOfNatDegree _).mpr ⟨f.2, hdeg⟩,
      f.2, hayesQuotMk_eq_iff.mpr hrel⟩
  · obtain ⟨hmem, hp_m, hquot⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨p, hp_m⟩, mem_genArithProg.mpr ⟨((mem_monicPolysOfNatDegree _).mp hmem).2,
      hayesQuotMk_eq_iff.mp hquot⟩, rfl⟩
end FiniteFieldGAP

/-! ### 2. Progression Sums and Empirical Variance via Character Orthogonality -/

/-- Empirical variance of `F : α → ℂ` over a finite set `S`. -/
noncomputable def finsetVariance {α : Type*} (S : Finset α) (F : α → ℂ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖F x - ((S.card : ℂ)⁻¹ * ∑ y ∈ S, F y)‖ ^ 2

/-- Definitional unfolding of `finsetVariance`. -/
theorem finsetVariance_def {α : Type*} (S : Finset α) (F : α → ℂ) :
    finsetVariance S F =
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖F x - ((S.card : ℂ)⁻¹ * ∑ y ∈ S, F y)‖ ^ 2 := by
  unfold finsetVariance; rfl

/-- Empirical variance is always nonnegative. -/
theorem finsetVariance_nonneg {α : Type*} (S : Finset α) (F : α → ℂ) :
    0 ≤ finsetVariance S F := by rw [finsetVariance_def]; positivity

section ProgressionSumsAndVariance
variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Every Hayes congruence class (`M ≠ 0`, `ℓ + M.natDegree ≤ n`) has a representative in
`monicOfDeg Fq n`. -/
theorem exists_monicOfDeg_hayesQuotMk_eq {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hn : ℓ + M.natDegree ≤ n) (c : MonicModHayes Fq ℓ M) :
    ∃ f ∈ monicOfDeg Fq n, hayesQuotMk ℓ M f = c := by
  let x := (monicDegreeSliceHayesEquiv ℓ hM hn).symm (c, 0)
  have hx := congrArg Prod.fst ((monicDegreeSliceHayesEquiv ℓ hM hn).apply_symm_apply (c, 0))
  rw [monicDegreeSliceHayesEquiv_fst] at hx
  exact ⟨x.1, mem_monicOfDeg.mpr x.2, hx⟩

private theorem polyTotient_pos_of_ne_zero {M : Fq[X]} (hM : M ≠ 0) : 0 < polyTotient M := by
  have hc : 0 < Nat.card (Fq[X] ⧸ Ideal.span {M}) :=
    (natCard_quotient_span_eq_polyNorm hM).symm ▸ polyNorm_pos_iff.mpr hM
  have _ : Finite (Fq[X] ⧸ Ideal.span {M}) := Nat.finite_of_card_ne_zero hc.ne'
  have _ : Finite (Fq[X] ⧸ Ideal.span {M})ˣ := Finite.of_injective Units.val Units.val_injective
  rw [polyTotient_of_ne_zero hM]; exact Nat.card_pos

/-- Empirical mean of `f ↦ ∑ g ∈ genArithProg f ℓ M, α g` over `monicCoprimePolys Fq n M`. -/
theorem mean_sum_genArithProg_eq {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0) (hn : ℓ + M.natDegree ≤ n)
    (α : MonicPoly Fq → ℂ) :
    meanValue (monicCoprimePolys Fq n M) (fun f ↦ ∑ g ∈ genArithProg f ℓ M, α g) =
      (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) * meanValue (monicCoprimePolys Fq n M) α := by
  classical
  set S := monicCoprimePolys Fq n M
  have hsub : ∀ h ∈ S, genArithProg h ℓ M ⊆ S := fun h hh ↦ by
    obtain ⟨hd, hc⟩ := mem_monicCoprimePolys.mp hh
    change genArithProg h ℓ M ⊆ monicCoprimePolys Fq n M
    exact hd ▸ genArithProg_subset_monicCoprimePolys hc
  have hite : ∀ (h : MonicPoly Fq) (hh : h ∈ S) (β : MonicPoly Fq → ℂ),
      ∑ g ∈ genArithProg h ℓ M, β g = ∑ g ∈ S, if g ∈ genArithProg h ℓ M then β g else 0 :=
    fun h hh β ↦ by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub h hh)]
  have hswap : ∑ f ∈ S, ∑ g ∈ genArithProg f ℓ M, α g =
      ∑ g ∈ S, ∑ _ ∈ genArithProg g ℓ M, α g := by
    rw [Finset.sum_congr rfl fun f hf ↦ hite f hf α, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦
      ((hite g hg fun _ ↦ α g).trans (Finset.sum_congr rfl fun f hf ↦ ?_)).symm
    have hiff : f ∈ genArithProg g ℓ M ↔ g ∈ genArithProg f ℓ M := by
      rw [mem_genArithProg, mem_genArithProg, (mem_monicCoprimePolys.mp hf).1,
        (mem_monicCoprimePolys.mp hg).1]
      exact ⟨fun ⟨_, hr⟩ ↦ ⟨rfl, hr.symm⟩, fun ⟨_, hr⟩ ↦ ⟨rfl, hr.symm⟩⟩
    simp [hiff]
  rw [meanValue_def, meanValue_def, hswap]
  have hinner : ∀ g ∈ S, (∑ _ ∈ genArithProg g ℓ M, α g) =
      (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) * α g := fun g hg ↦ by
    have hgd := (mem_monicCoprimePolys.mp hg).1
    rw [Finset.sum_const, nsmul_eq_mul, card_genArithProg hM (hgd.symm ▸ hn), hgd,
      Nat.sub_sub, Nat.cast_pow]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_left_comm]

/-- Character-orthogonality expansion of the indicator of `g ∈ genArithProg f_A ℓ M`. -/
theorem lemshort_indicator {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0) (A : (MonicModHayes Fq ℓ M)ˣ)
    {f_A : MonicPoly Fq} (hf_deg : f_A.1.natDegree = n)
    (hf_cls : hayesQuotMk ℓ M f_A = A.1) {g : MonicPoly Fq}
    (hg : g ∈ monicCoprimePolys Fq n M) [Decidable (g ∈ genArithProg f_A ℓ M)] :
    (if g ∈ genArithProg f_A ℓ M then (1 : ℂ) else 0) =
      (∑ χ ∈ hayesCharactersFinset Fq ℓ M, starRingEnd ℂ (χ A.1) * hayesEval χ g) /
        ((polyTotient M : ℂ) * (Nat.card Fq : ℂ) ^ ℓ) := by
  classical
  have hf_cop : IsCoprime f_A.1 M :=
    (isUnit_hayesQuotMk_iff ℓ hM f_A).mp (hf_cls ▸ A.isUnit)
  have hterm : ∀ χ ∈ hayesCharactersFinset Fq ℓ M,
      starRingEnd ℂ (χ A.1) * hayesEval χ g =
        χ.evalPoly g.1 * starRingEnd ℂ (χ.evalPoly f_A.1) := fun χ _ ↦ by
    rw [← hf_cls, ← χ.evalPoly_of_monic f_A.2, hayesEval_def, mul_comm]
  rw [Finset.sum_congr rfl hterm,
    HayesCharacter.sum_hayesCharactersFinset_evalPoly_mul_conj hM g.2 f_A.2 hf_cop]
  have hdenom : ((polyTotient M : ℂ) * (Nat.card Fq : ℂ) ^ ℓ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (polyTotient_pos_of_ne_zero hM).ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hmem_iff : g ∈ genArithProg f_A ℓ M ↔ hayesRel ℓ M g f_A := by
    simp [mem_genArithProg, (mem_monicCoprimePolys.mp hg).1, hf_deg]
  split_ifs with h1 h2 h2
  · rw [mul_comm ((Nat.card Fq : ℂ) ^ ℓ), div_self hdenom]
  · exact absurd (hmem_iff.mp h1) h2
  · exact absurd (hmem_iff.mpr h2) h1
  · rw [zero_div]

private theorem degreeSum_mul_hayesEval_one {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0) (n : ℕ)
    (α : MonicPoly Fq → ℂ) :
    degreeSum Fq n (fun g ↦ α g * hayesEval (1 : HayesCharacter Fq ℂ ℓ M) g) =
      ∑ g ∈ monicCoprimePolys Fq n M, α g := by
  classical
  rw [degreeSum_def, monicCoprimePolys_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [one_hayesEval hM g]; by_cases hc : IsCoprime g.1 M <;> simp [hc]

/-- Character-sum representation of `∑ g ∈ genArithProg f_A ℓ M, α g` over Hayes characters. -/
theorem sum_genArithProg_eq_sum_characters {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (A : (MonicModHayes Fq ℓ M)ˣ) {f_A : MonicPoly Fq} (hf_deg : f_A.1.natDegree = n)
    (hf_cls : hayesQuotMk ℓ M f_A = A.1) (α : MonicPoly Fq → ℂ) :
    ∑ g ∈ genArithProg f_A ℓ M, α g =
      (∑ χ ∈ hayesCharactersFinset Fq ℓ M,
        starRingEnd ℂ (χ A.1) * degreeSum Fq n (fun g ↦ α g * hayesEval χ g)) /
        ((polyTotient M : ℂ) * (Nat.card Fq : ℂ) ^ ℓ) := by
  classical
  have hf_cop : IsCoprime f_A.1 M :=
    (isUnit_hayesQuotMk_iff ℓ hM f_A).mp (hf_cls ▸ A.isUnit)
  have hsub : genArithProg f_A ℓ M ⊆ monicCoprimePolys Fq n M :=
    hf_deg ▸ genArithProg_subset_monicCoprimePolys hf_cop
  have hlhs : ∑ g ∈ genArithProg f_A ℓ M, α g =
      ∑ g ∈ monicCoprimePolys Fq n M, α g * (if g ∈ genArithProg f_A ℓ M then 1 else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  have hstep : ∀ g ∈ monicCoprimePolys Fq n M,
      α g * (if g ∈ genArithProg f_A ℓ M then (1 : ℂ) else 0) =
        (∑ χ ∈ hayesCharactersFinset Fq ℓ M, starRingEnd ℂ (χ A.1) * (α g * hayesEval χ g)) *
          ((polyTotient M : ℂ) * (Nat.card Fq : ℂ) ^ ℓ)⁻¹ := fun g hg ↦ by
    rw [lemshort_indicator hM A hf_deg hf_cls hg, div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
    exact congrArg (· * _) (Finset.sum_congr rfl fun χ _ ↦ by ring)
  rw [hlhs, Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [← Finset.mul_sum, degreeSum_def, monicCoprimePolys_def]
  exact congrArg (_ * ·) (Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot ↦ by
    rw [hayesEval_of_not_isCoprime χ hM (fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hg, hc⟩)),
      mul_zero])

/-- Decomposition of `∑ g ∈ genArithProg f_A ℓ M, α g` into main term and `χ ≠ 1` sum. -/
theorem sum_genArithProg_eq_meanValue_add {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hn : ℓ + M.natDegree ≤ n) (A : (MonicModHayes Fq ℓ M)ˣ) {f_A : MonicPoly Fq}
    (hf_deg : f_A.1.natDegree = n) (hf_cls : hayesQuotMk ℓ M f_A = A.1)
    (α : MonicPoly Fq → ℂ) [DecidableEq (HayesCharacter Fq ℂ ℓ M)] :
    ∑ g ∈ genArithProg f_A ℓ M, α g =
      (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) * meanValue (monicCoprimePolys Fq n M) α +
        (∑ χ ∈ (hayesCharactersFinset Fq ℓ M).erase 1,
          starRingEnd ℂ (χ A.1) * degreeSum Fq n (fun g ↦ α g * hayesEval χ g)) /
          ((Nat.card Fq : ℂ) ^ ℓ * (polyTotient M : ℂ)) := by
  rw [sum_genArithProg_eq_sum_characters hM A hf_deg hf_cls α,
    ← Finset.add_sum_erase _ _ (mem_hayesCharactersFinset hM 1), add_div,
    mul_comm (polyTotient M : ℂ) ((Nat.card Fq : ℂ) ^ ℓ)]
  congr 1
  rw [show (1 : HayesCharacter Fq ℂ ℓ M) A.1 = 1 from MulChar.one_apply_coe A,
    map_one, one_mul, degreeSum_mul_hayesEval_one hM n α, meanValue_def,
    card_monicCoprimePolys hM (by omega)]
  have htot : (polyTotient M : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (polyTotient_pos_of_ne_zero hM).ne'
  have hq : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [show n - M.natDegree = (n - ℓ - M.natDegree) + ℓ by omega, pow_add,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  field_simp [htot, hq]

/-- Explicit expanded form of the empirical variance of progression sums. -/
theorem finsetVariance_sum_genArithProg_eq {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hn : ℓ + M.natDegree ≤ n) (α : MonicPoly Fq → ℂ) :
    ((monicCoprimePolys Fq n M).card : ℝ)⁻¹ *
        ∑ f ∈ monicCoprimePolys Fq n M,
          ‖(∑ g ∈ genArithProg f ℓ M, α g) -
            (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) *
              meanValue (monicCoprimePolys Fq n M) α‖ ^ 2 =
      finsetVariance (monicCoprimePolys Fq n M) (fun f ↦ ∑ g ∈ genArithProg f ℓ M, α g) := by
  rw [finsetVariance_def, ← meanValue_def, mean_sum_genArithProg_eq hM hn α]

/-- Plancherel-type character-sum identity for the empirical variance of generalized arithmetic
progression sums over `monicCoprimePolys Fq n M`. -/
theorem finsetVariance_sum_genArithProg {ℓ n : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hn : ℓ + M.natDegree ≤ n) (α : MonicPoly Fq → ℂ) [DecidableEq (HayesCharacter Fq ℂ ℓ M)] :
    finsetVariance (monicCoprimePolys Fq n M) (fun f ↦ ∑ g ∈ genArithProg f ℓ M, α g) =
      (∑ χ ∈ (hayesCharactersFinset Fq ℓ M).erase 1,
        ‖degreeSum Fq n (fun g ↦ α g * hayesEval χ g)‖ ^ 2) /
        ((Nat.card Fq : ℝ) ^ (2 * ℓ) * (polyTotient M : ℝ) ^ 2) := by
  classical
  rw [← finsetVariance_sum_genArithProg_eq hM hn α]
  have _ := finite_monicModHayes_units ℓ hM
  let _ : Fintype (MonicModHayes Fq ℓ M)ˣ := Fintype.ofFinite _
  set S := monicCoprimePolys Fq n M
  set H' := (hayesCharactersFinset Fq ℓ M).erase 1
  set D : HayesCharacter Fq ℂ ℓ M → ℂ := fun χ ↦ degreeSum Fq n (fun g ↦ α g * hayesEval χ g)
  set μ : ℂ := (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) * meanValue S α
  set N_R : ℝ := (Nat.card Fq : ℝ) ^ ℓ * (polyTotient M : ℝ)
  set N_C : ℂ := (Nat.card Fq : ℂ) ^ ℓ * (polyTotient M : ℂ)
  have hNR_pos : 0 < N_R := mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)
    (Nat.cast_pos.mpr (polyTotient_pos_of_ne_zero hM))
  have hnorm_NC : ‖N_C‖ = N_R := by
    rw [show N_C = (N_R : ℂ) by simp [N_C, N_R], Complex.norm_real]
    exact Real.norm_of_nonneg hNR_pos.le
  let clsOf : MonicPoly Fq → MonicModHayes Fq ℓ M := fun f ↦ hayesQuotMk ℓ M ⟨f.1, f.2⟩
  have hmaps : ∀ f ∈ S, clsOf f ∈ Finset.univ.image (Units.val :
      (MonicModHayes Fq ℓ M)ˣ → MonicModHayes Fq ℓ M) := fun f hf ↦ by
    obtain ⟨u, hu⟩ := (isUnit_hayesQuotMk_iff ℓ hM ⟨f.1, f.2⟩).mpr (mem_monicCoprimePolys.mp hf).2
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
  let err : MonicPoly Fq → ℝ := fun f ↦ ‖(∑ g ∈ genArithProg f ℓ M, α g) - μ‖ ^ 2
  have hfib_sum : ∑ f ∈ S, err f = (Nat.card Fq : ℝ) ^ (n - (ℓ + M.natDegree)) *
      (∑ A : (MonicModHayes Fq ℓ M)ˣ, ‖∑ χ ∈ H', starRingEnd ℂ (χ A.1) * D χ‖ ^ 2) *
        (N_R ^ 2)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps err, Finset.sum_image fun _ _ _ _ h ↦ Units.ext h]
    have hA : ∀ A : (MonicModHayes Fq ℓ M)ˣ, ∑ f ∈ S.filter (fun f ↦ clsOf f = A.1), err f =
        (Nat.card Fq : ℝ) ^ (n - (ℓ + M.natDegree)) *
          (‖∑ χ ∈ H', starRingEnd ℂ (χ A.1) * D χ‖ ^ 2 * (N_R ^ 2)⁻¹) := fun A ↦ by
      obtain ⟨f_A, hf_mem, hf_cls⟩ := exists_monicOfDeg_hayesQuotMk_eq hM hn A.1
      have hf_deg : f_A.1.natDegree = n := mem_monicOfDeg.mp hf_mem
      have hf_cop : IsCoprime f_A.1 M :=
        (isUnit_hayesQuotMk_iff ℓ hM ⟨f_A.1, f_A.2⟩).mp (hf_cls ▸ A.isUnit)
      have hfil_eq : S.filter (fun f ↦ clsOf f = A.1) = genArithProg f_A ℓ M := by
        ext f; simp only [Finset.mem_filter, mem_monicCoprimePolys, S, clsOf, mem_genArithProg]
        refine ⟨fun ⟨⟨hfd, _⟩, hfc⟩ ↦ ⟨hfd.trans hf_deg.symm,
          hayesQuotMk_eq_iff.mp (hfc.trans hf_cls.symm)⟩, fun ⟨hfd, hrel⟩ ↦
          ⟨mem_monicCoprimePolys.mp ((hf_deg ▸ genArithProg_subset_monicCoprimePolys hf_cop)
            (mem_genArithProg.mpr ⟨hfd, hrel⟩)), (hayesQuotMk_eq_iff.mpr hrel).trans hf_cls⟩⟩
      have herr_eq : ∀ f ∈ genArithProg f_A ℓ M,
          err f = ‖∑ χ ∈ H', starRingEnd ℂ (χ A.1) * D χ‖ ^ 2 * (N_R ^ 2)⁻¹ := fun f hf ↦ by
        obtain ⟨hfd, hrel⟩ := mem_genArithProg.mp hf; dsimp only [err]
        rw [sum_genArithProg_eq_meanValue_add hM hn A (hfd.trans hf_deg)
          ((hayesQuotMk_eq_iff.mpr hrel).trans hf_cls) α,
          add_sub_cancel_left, norm_div, hnorm_NC, div_pow, div_eq_mul_inv]
      rw [hfil_eq, Finset.sum_congr rfl herr_eq, Finset.sum_const, nsmul_eq_mul,
        card_genArithProg hM (hf_deg.symm ▸ hn), hf_deg, Nat.cast_pow]
    rw [Finset.sum_congr rfl fun A _ ↦ hA A, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  have hortho : ∑ A : (MonicModHayes Fq ℓ M)ˣ,
      ‖∑ χ ∈ H', starRingEnd ℂ (χ A.1) * D χ‖ ^ 2 = (∑ χ ∈ H', ‖D χ‖ ^ 2) * N_R := by
    apply Complex.ofReal_injective
    have hnsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦ by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    push_cast; simp_rw [hnsq]
    have hexp : ∀ A : (MonicModHayes Fq ℓ M)ˣ,
        (∑ χ ∈ H', starRingEnd ℂ (χ A.1) * D χ) *
          starRingEnd ℂ (∑ χ ∈ H', starRingEnd ℂ (χ A.1) * D χ) =
        ∑ χ₁ ∈ H', ∑ χ₂ ∈ H', (D χ₁ * starRingEnd ℂ (D χ₂)) *
          (χ₂ A.1 * starRingEnd ℂ (χ₁ A.1)) := fun A ↦ by
      rw [_root_.map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ₂ _ ↦ ?_
      rw [map_mul, Complex.conj_conj]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hsw : ∑ x ∈ H', ∑ A : (MonicModHayes Fq ℓ M)ˣ,
          ∑ y ∈ H', D x * starRingEnd ℂ (D y) * (y A.1 * starRingEnd ℂ (x A.1)) =
        ∑ x ∈ H', ∑ y ∈ H', (D x * starRingEnd ℂ (D y)) *
          ∑ A : (MonicModHayes Fq ℓ M)ˣ, y A.1 * starRingEnd ℂ (x A.1) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    have hinn : ∀ χ₁ ∈ H', ∑ χ₂ ∈ H', (D χ₁ * starRingEnd ℂ (D χ₂)) *
          (∑ A : (MonicModHayes Fq ℓ M)ˣ, χ₂ A.1 * starRingEnd ℂ (χ₁ A.1)) =
        (D χ₁ * starRingEnd ℂ (D χ₁)) * N_C := fun χ₁ hχ₁ ↦ by
      simp_rw [HayesCharacter.sum_univ_mul_conj hM _ χ₁]
      rw [Finset.sum_eq_single χ₁
        (fun χ₂ _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero])
        (fun hnot ↦ absurd hχ₁ hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hsw, Finset.sum_congr rfl hinn, ← Finset.sum_mul]
    exact congrArg (_ * ·) (by simp [N_C, N_R])
  rw [hortho] at hfib_sum
  have hScard : (S.card : ℝ) = (Nat.card Fq : ℝ) ^ (n - (ℓ + M.natDegree)) * N_R := by
    rw [card_monicCoprimePolys hM (by omega),
      show n - M.natDegree = (n - (ℓ + M.natDegree)) + ℓ by omega, pow_add]
    push_cast; simp only [N_R, mul_assoc]
  have hqpow_ne : (Nat.card Fq : ℝ) ^ (n - (ℓ + M.natDegree)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hN2 : N_R ^ 2 = (Nat.card Fq : ℝ) ^ (2 * ℓ) * (polyTotient M : ℝ) ^ 2 := by
    dsimp only [N_R]; rw [mul_pow, ← pow_mul, mul_comm ℓ 2]
  change (S.card : ℝ)⁻¹ * ∑ f ∈ S, err f = (∑ χ ∈ H', ‖D χ‖ ^ 2) / _
  rw [hfib_sum, hScard, ← hN2]; field_simp [hqpow_ne, hNR_pos.ne']
end ProgressionSumsAndVariance

/-! ### 3. Multiplicativity and Symmetric-Function Representation of Character Sums -/

private theorem count_sum_replicate {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → ℕ) (P : σ) :
    (∑ Q : σ, Multiset.replicate (c Q) Q).count P = c P := by
  rw [Multiset.count_sum']
  have ht : ∀ Q : σ, (Multiset.replicate (c Q) Q).count P = if Q = P then c P else 0 := fun Q ↦ by
    by_cases hQP : Q = P
    · subst hQP; simp
    · rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hQP,
        ite_eq_right_iff.mpr fun h ↦ absurd h hQP]
  simp [ht]

private def expEquivSym {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ} (lam : m.Partition) :
    {e : σ → ℕ // (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts} ≃
      {a : Sym σ m // Nat.Partition.ofSym a = lam} where
  toFun e :=
    ⟨⟨∑ P : σ, Multiset.replicate (e.1 P) P, by
      have hcs : ∀ U : Finset σ, (∑ P ∈ U, Multiset.replicate (e.1 P) P).card = ∑ P ∈ U, e.1 P :=
        fun U ↦ by induction U using Finset.induction_on <;> simp [*]
      have hz : ((Finset.univ.val.map e.1).filter (fun a ↦ ¬ a ≠ 0)).sum = 0 :=
        Multiset.sum_eq_zero fun x hx ↦ not_not.mp (Multiset.mem_filter.mp hx).2
      have h2 : (Finset.univ.val.map e.1).sum =
          ((Finset.univ.val.map e.1).filter (· ≠ 0)).sum := by
        conv_lhs => rw [← Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map e.1)]
        rw [Multiset.sum_add, hz, add_zero]
      rw [hcs Finset.univ, Finset.sum_eq_multiset_sum Finset.univ e.1, h2, e.2, lam.parts_sum]⟩,
      by
        let ms : Multiset σ := ∑ P : σ, Multiset.replicate (e.1 P) P
        have hcnt : ∀ P : σ, ms.count P = e.1 P := count_sum_replicate e.1
        have hdedup : ms.dedup = Finset.univ.val.filter (fun P ↦ e.1 P ≠ 0) :=
          (Multiset.Nodup.ext (Multiset.nodup_dedup _) ((Finset.nodup _).filter _)).mpr fun P ↦ by
            rw [Multiset.mem_dedup, ← Multiset.count_pos, hcnt P, Multiset.mem_filter,
              and_iff_right (Finset.mem_val.mpr (Finset.mem_univ P)), Nat.pos_iff_ne_zero]
        apply Nat.Partition.ext; change ms.dedup.map ms.count = lam.parts
        rw [hdedup, show ms.count = e.1 from _root_.funext hcnt]
        exact (Multiset.filter_map (· ≠ 0) e.1 Finset.univ.val).symm.trans e.2⟩
  invFun s := ⟨fun P ↦ s.1.1.count P, by
    have hdedup : Finset.univ.val.filter (fun P : σ ↦ s.1.1.count P ≠ 0) = s.1.1.dedup :=
      (Multiset.Nodup.ext ((Finset.nodup _).filter _) (Multiset.nodup_dedup _)).mpr fun P ↦ by
        rw [Multiset.mem_filter, and_iff_right (Finset.mem_val.mpr (Finset.mem_univ P)),
          Multiset.mem_dedup, ← Multiset.count_pos, Nat.pos_iff_ne_zero]
    exact (Multiset.filter_map (· ≠ 0) (fun P : σ ↦ s.1.1.count P)
      Finset.univ.val).trans (hdedup ▸ congrArg Nat.Partition.parts s.2)⟩
  left_inv e := Subtype.ext <| _root_.funext (count_sum_replicate e.1)
  right_inv s := Subtype.ext <| Sym.ext <| Multiset.ext.mpr
    (count_sum_replicate fun P ↦ s.1.1.count P)

private theorem aeval_prod_map_X {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → ℂ)
    (t : Multiset σ) :
    MvPolynomial.aeval x ((t.map (MvPolynomial.X : σ → MvPolynomial σ ℚ)).prod) =
      ∏ P : σ, x P ^ t.count P := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, MvPolynomial.aeval_X, ih,
      ← Finset.mul_prod_erase Finset.univ (fun P ↦ x P ^ t.count P) (Finset.mem_univ a),
      ← mul_assoc, ← pow_succ',
      ← Finset.mul_prod_erase Finset.univ (fun P ↦ x P ^ (a ::ₘ t).count P) (Finset.mem_univ a)]
    refine congrArg₂ (· * ·) (by rw [Multiset.count_cons_self])
      (Finset.prod_congr rfl fun P hP ↦ by
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hP)])

section MultiplicativityAndSymmetricSums
variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Grouping `degreeSum Fq n (fun f ↦ α f * hayesEval χ f)` by `ω ∈ extFactTypesOfSize n`. -/
theorem degreeSum_mul_hayesEval_eq_sum_extFactTypesOfSize {ℓ : ℕ} {M : Fq[X]}
    {α : MonicPoly Fq → ℂ} (hα : IsFactorizationFunction α) (χ : HayesCharacter Fq ℂ ℓ M)
    (n : ℕ) :
    degreeSum Fq n (fun f ↦ α f * hayesEval χ f) =
      ∑ ω ∈ extFactTypesOfSize n,
        evalOnFactType α ω * degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f) := by
  classical
  simp_rw [degreeSum_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_mem : polyFactType f ∈ extFactTypesOfSize n :=
    mem_extFactTypesOfSize.mpr ((size_polyFactType f).trans (mem_monicOfDeg.mp hf))
  rw [Finset.sum_eq_single (polyFactType f)
    (fun ω _ hne ↦ by rw [factTypeInd_eq_zero_iff.mpr hne.symm, mul_zero, mul_zero])
    (fun hnot ↦ absurd hf_mem hnot),
    factTypeInd_eq_one_iff.mpr rfl, mul_one, hα.evalOnFactType_polyFactType f]

/-- Triangle-inequality bound reducing `‖degreeSum Fq n (fun f ↦ α f * hayesEval χ f)‖` (`M ≠ 0`)
to `maxNormOn (monicCoprimePolys Fq n M) α` times the sum over `ω ∈ extFactTypesOfSize n`. -/
theorem norm_degreeSum_mul_hayesEval_le {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {α : MonicPoly Fq → ℂ} (hα : IsFactorizationFunction α) (χ : HayesCharacter Fq ℂ ℓ M)
    (n : ℕ) :
    ‖degreeSum Fq n (fun f ↦ α f * hayesEval χ f)‖ ≤
      maxNormOn (monicCoprimePolys Fq n M) α *
        ∑ ω ∈ extFactTypesOfSize n,
          ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖ := by
  rw [degreeSum_mul_hayesEval_eq_sum_extFactTypesOfSize hα χ n, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_); rw [norm_mul]
  by_cases hex : ∃ f₀ ∈ monicCoprimePolys Fq n M, polyFactType f₀ = ω
  · obtain ⟨f₀, hf₀, hf₀ω⟩ := hex; rw [hα.evalOnFactType_eq_of_polyFactType_eq hf₀ω]
    exact mul_le_mul_of_nonneg_right (norm_le_maxNormOn α hf₀) (norm_nonneg _)
  · push Not at hex
    have hzero : degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f) = 0 := by
      rw [degreeSum_def]; refine Finset.sum_eq_zero fun f hf ↦ ?_
      by_cases hfω : polyFactType f = ω
      · rw [hayesEval_of_not_isCoprime χ hM
          (fun hc ↦ hex f (mem_monicCoprimePolys.mpr ⟨mem_monicOfDeg.mp hf, hc⟩) hfω), zero_mul]
      · rw [factTypeInd_eq_zero_iff.mpr hfω, mul_zero]
    rw [hzero, norm_zero, mul_zero, mul_zero]

/-- Degree-slice multiplicativity of `degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)`
for any `ω : ExtFactType` of size `n`. -/
theorem degreeSum_hayesEval_mul_factTypeInd_eq_prod {ℓ n : ℕ} {M : Fq[X]}
    (χ : HayesCharacter Fq ℂ ℓ M) {ω : ExtFactType} (hω : ω.size = n) :
    degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f) =
      ∏ d ∈ Finset.Icc 1 n,
        degreeSum Fq (ω.slice d).size (fun g ↦ hayesEval χ g * factTypeInd (ω.slice d) g) := by
  classical
  let I := Finset.Icc 1 n
  have hsum_ind : ∀ (m : ℕ) (τ : ExtFactType),
      degreeSum Fq m (fun g ↦ hayesEval χ g * factTypeInd τ g) =
        ∑ g ∈ (monicOfDeg Fq m).filter (fun g ↦ polyFactType g = τ), hayesEval χ g := fun m τ ↦ by
    rw [degreeSum_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [factTypeInd_apply]; split_ifs <;> simp
  let gOf : (∀ d ∈ I, MonicPoly Fq) → ℕ → MonicPoly Fq :=
    fun p d ↦ if hd : d ∈ I then p d hd else 1
  have hgOf_mem : ∀ (p : ∀ d ∈ I, MonicPoly Fq) (d : ℕ) (hd : d ∈ I), gOf p d = p d hd :=
    fun p d hd ↦ by dsimp only [gOf]; split_ifs; rfl
  have hgOf_prod : ∀ p : ∀ d ∈ I, MonicPoly Fq,
      (∏ x ∈ I.attach, p x.1 x.2) = ∏ d ∈ I, gOf p d := fun p ↦ by
    rw [← Finset.prod_attach I (gOf p)]
    exact Finset.prod_congr rfl fun x _ ↦ (hgOf_mem p x.1 x.2).symm
  rw [hsum_ind n ω, Finset.prod_congr rfl fun d _ ↦ hsum_ind (ω.slice d).size (ω.slice d),
    Finset.prod_sum]
  refine Finset.sum_bij' (fun f _ d _ ↦ polyDegreePart f d) (fun p _ ↦ ∏ x ∈ I.attach, p x.1 x.2)
    (fun f hf ↦ ?_) (fun p hp ↦ ?_) (fun f hf ↦ ?_) (fun p hp ↦ ?_) (fun f hf ↦ ?_)
  · refine Finset.mem_pi.mpr fun d _ ↦ Finset.mem_filter.mpr ?_
    have hpft : polyFactType (polyDegreePart f d) = ω.slice d := by
      rw [polyFactType_polyDegreePart, (Finset.mem_filter.mp hf).2]
    exact ⟨mem_monicOfDeg.mpr ((size_polyFactType _).symm.trans (congrArg ExtFactType.size hpft)),
      hpft⟩
  · have hpft : polyFactType (∏ d ∈ I, gOf p d) = ω :=
      (polyFactType_eq_iff_exists_prod hω).mpr ⟨gOf p, rfl, fun d hd ↦ by
        rw [hgOf_mem p d hd]; exact (Finset.mem_filter.mp (Finset.mem_pi.mp hp d hd)).2⟩
    rw [hgOf_prod p]
    exact Finset.mem_filter.mpr ⟨mem_monicOfDeg.mpr
      ((size_polyFactType _).symm.trans ((congrArg ExtFactType.size hpft).trans hω)), hpft⟩
  · rw [Finset.prod_attach I (polyDegreePart f)]
    exact prod_polyDegreePart_eq_of_natDegree_le f
      (mem_monicOfDeg.mp (Finset.mem_filter.mp hf).1).le
  · funext d hd
    have hdeg_g : ∀ k ∈ I, ∀ P : Fq[X], Irreducible P → P ∣ (gOf p k).1 → P.natDegree = k := by
      intro k hk P hPi hPdvd; rw [hgOf_mem p k hk] at hPdvd
      let Q : Fq[X] := normalize P
      have hQa : Associated P Q := (normalize_associated P).symm
      let nf := UniqueFactorizationMonoid.normalizedFactors (p k hk).1
      have hQmem : Q ∈ nf := (Polynomial.mem_normalizedFactors_iff (p k hk).ne_zero).mpr
        ⟨hQa.irreducible hPi, monic_normalize hPi.ne_zero, hQa.dvd_iff_dvd_left.mp hPdvd⟩
      have hent : (Q.natDegree, nf.count Q) ∈ (polyFactType (p k hk)).entries := by
        rw [polyFactType_def]; exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr hQmem)
      rw [(Finset.mem_filter.mp (Finset.mem_pi.mp hp k hk)).2] at hent
      simpa [Q, natDegree_normalize] using ExtFactType.fst_eq_of_mem_slice hent
    rw [hgOf_prod p, ← eq_polyDegreePart_of_prod_eq rfl hdeg_g hd, hgOf_mem p d hd]
  · conv_lhs => rw [← prod_polyDegreePart_eq_of_natDegree_le f
      (mem_monicOfDeg.mp (Finset.mem_filter.mp hf).1).le]
    rw [hayesEval_prod, ← Finset.prod_attach I (fun d ↦ hayesEval χ (polyDegreePart f d))]

private theorem degreeSum_mul_factTypeInd_eq_sum_equiv {ℓ : ℕ} {M : Fq[X]}
    (χ : HayesCharacter Fq ℂ ℓ M) (ω : ExtFactType) {α : Type*} [Fintype α]
    (e : {g : MonicPoly Fq // polyFactType g = ω} ≃ α) :
    degreeSum Fq ω.size (fun f ↦ hayesEval χ f * factTypeInd ω f) =
      ∑ a : α, hayesEval χ (e.symm a).1 := by
  classical
  let S := (monicOfDeg Fq ω.size).filter fun f ↦ polyFactType f = ω
  have hlhs : degreeSum Fq ω.size (fun f ↦ hayesEval χ f * factTypeInd ω f) =
      ∑ f : S, hayesEval χ f.1 := by
    rw [degreeSum_def, Finset.sum_coe_sort S, Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [factTypeInd_apply]; split_ifs <;> simp
  let subEquiv : S ≃ {g : MonicPoly Fq // polyFactType g = ω} :=
    { toFun := fun f ↦ ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
      invFun := fun g ↦ ⟨g.1, Finset.mem_filter.mpr ⟨mem_monicOfDeg.mpr
        ((size_polyFactType g.1).symm.trans (congrArg ExtFactType.size g.2)), g.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hlhs]
  exact Fintype.sum_equiv (subEquiv.trans e) (fun f : S ↦ hayesEval χ f.1)
    (fun a : α ↦ hayesEval χ (e.symm a).1) fun f ↦ by simp [subEquiv]

/-- Evaluation of `degreeSum` on `factTypeInd (factTypeOfPartition lam d hd)` as
`MvPolynomial.msymm` evaluated at prime values of `hayesEval χ`. -/
theorem degreeSum_factTypeOfPartition_eq_aeval_msymm {ℓ m d : ℕ} {M : Fq[X]}
    (lam : m.Partition) (hd : 1 ≤ d) (χ : HayesCharacter Fq ℂ ℓ M)
    [DecidableEq (monicIrreduciblesFinset Fq d)] :
    degreeSum Fq (factTypeOfPartition lam d hd).size
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f) =
      MvPolynomial.aeval
        (fun P : monicIrreduciblesFinset Fq d ↦
          hayesEval χ ⟨P.1, (mem_monicIrreduciblesFinset.mp P.2).1⟩)
        (MvPolynomial.msymm (monicIrreduciblesFinset Fq d) ℚ lam) := by
  let ω := factTypeOfPartition lam d hd
  let x : monicIrreduciblesFinset Fq d → ℂ :=
    fun P ↦ hayesEval χ ⟨P.1, (mem_monicIrreduciblesFinset.mp P.2).1⟩
  let eSym := (monicPolyFactTypePartitionEquiv (Fq := Fq) lam d hd).trans (expEquivSym lam)
  rw [degreeSum_mul_factTypeInd_eq_sum_equiv χ ω eSym, MvPolynomial.msymm,
    _root_.map_sum (MvPolynomial.aeval x)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hval : (eSym.symm s).1.1 =
      ∏ P : monicIrreduciblesFinset Fq d, (P : Fq[X]) ^ s.1.1.count P :=
    monicPolyFactTypePartitionEquiv_symm_apply_val lam d hd ((expEquivSym lam).symm s)
  have hmon : ∀ P : monicIrreduciblesFinset Fq d, (P : Fq[X]).Monic :=
    fun P ↦ (mem_monicIrreduciblesFinset.mp P.2).1
  rw [aeval_prod_map_X x s.1.1, hayesEval_def, hval,
    χ.evalPoly_prod_of_monic Finset.univ fun P _ ↦ (hmon P).pow _]
  exact Finset.prod_congr rfl fun P _ ↦ by
    rw [χ.evalPoly_pow_of_monic (hmon P), ← hayesEval_def χ ⟨P.1, hmon P⟩]

/-- Evaluating `MvPolynomial.psumPart` at prime values of `hayesEval χ` yields the product over
`r ∈ mu.parts` of `∑ P ∈ Polynomial.monicIrreduciblesFinset Fq d, (χ ^ r).evalPoly P`. -/
theorem aeval_psumPart_hayesEval {ℓ m d : ℕ} {M : Fq[X]} (mu : m.Partition)
    (χ : HayesCharacter Fq ℂ ℓ M) :
    MvPolynomial.aeval
        (fun P : monicIrreduciblesFinset Fq d ↦
          hayesEval χ ⟨P.1, (mem_monicIrreduciblesFinset.mp P.2).1⟩)
        (MvPolynomial.psumPart (monicIrreduciblesFinset Fq d) ℚ mu) =
      (mu.parts.map fun r ↦ ∑ P ∈ monicIrreduciblesFinset Fq d, (χ ^ r).evalPoly P).prod := by
  let φ : MvPolynomial (monicIrreduciblesFinset Fq d) ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval fun P : monicIrreduciblesFinset Fq d ↦
      hayesEval χ ⟨P.1, (mem_monicIrreduciblesFinset.mp P.2).1⟩
  change φ (MvPolynomial.psumPart (monicIrreduciblesFinset Fq d) ℚ mu) = _
  rw [MvPolynomial.psumPart, map_multiset_prod φ, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
  have hr0 : r ≠ 0 := (mu.parts_pos hr).ne'
  simp only [Function.comp_apply, MvPolynomial.psum, _root_.map_sum φ, map_pow,
    φ, MvPolynomial.aeval_X]
  rw [← Finset.sum_coe_sort (monicIrreduciblesFinset Fq d)]
  exact Finset.sum_congr rfl fun P _ ↦ by rw [← pow_hayesEval χ hr0, hayesEval_def]

/-- Eğecioğlu–Remmel power-sum expansion of `degreeSum` on
`factTypeInd (factTypeOfPartition lam d hd)`. -/
theorem degreeSum_factTypeOfPartition_eq_sum_connCoeff {ℓ m d : ℕ} {M : Fq[X]}
    (lam : m.Partition) (hd : 1 ≤ d) (χ : HayesCharacter Fq ℂ ℓ M) :
    degreeSum Fq (factTypeOfPartition lam d hd).size
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f) =
      ∑ mu : m.Partition, (connCoeff lam mu : ℂ) *
        MvPolynomial.aeval
          (fun P : monicIrreduciblesFinset Fq d ↦
            hayesEval χ ⟨P.1, (mem_monicIrreduciblesFinset.mp P.2).1⟩)
          (MvPolynomial.psumPart (monicIrreduciblesFinset Fq d) ℚ mu) := by
  classical
  rw [degreeSum_factTypeOfPartition_eq_aeval_msymm lam hd χ,
    aeval_msymm_eq_sum_connCoeff_aeval_psumPart]
  simp
end MultiplicativityAndSymmetricSums

end Papers.arxiv_1810_00483

end

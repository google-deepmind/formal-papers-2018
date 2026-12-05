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

public import PaperLib.NumberTheory.FunctionField.PolyQuadEnsemble
public import PaperLib.NumberTheory.FunctionField.QuadraticClassNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core Notation, Ensembles, Artin Class Number Formulas, and Conjecture

Foundational paper-specific definitions and bridges for Lumley (arXiv:1804.09847),
grounded directly in `PaperLib.NumberTheory.FunctionField.{PolyQuadEnsemble,
QuadraticClassNumber}`:

1. **Base-`q` logarithms**: `logQ`, `logQ2`, `logQ3` (`\log_q`, `\log_2`, `\log_3` in the paper).
2. **Ensemble and $L$-function notation**: `Hn` (`\mathcal{H}_n`), `chiD` (`\chi_D`), `L1ChiD`
   (`L(1, \chi_D)`), `L1ChiDReal`, `zetaA` (`\zeta_{\mathbb{A}}`), and the strict realness and
   positivity of `L(1, \chi_D)` for `D ∈ Hn Fq n` (`n ≥ 1`, `¬ 2 ∣ q`).
3. **Artin class number formulas**: `artin_ramified_classNumber` (`Eq. (1.3)` for
   `D ∈ Hn Fq (2 * g + 1)`) and `artin_real_classNumber` (`Eq. (1.15)` for
   `D ∈ Hn Fq (2 * g + 2)`), valid whenever `Nat.card Fq % 4 = 1`, together with the canonical
   class number `quadClassNumber` ($h_D$) and regulator `quadRegulator` ($R_D$) of
   $K_D = \mathbb{F}_q(X)(\sqrt{D})$.
4. **Extreme-value conjecture**: `hDConjecture` (`Conjecture 1.5`), linked to
   `Polynomial.LumleyExtremeValueConjecture`.

## Source correspondence

* Section 1 (`Eq. (1.5)`, `Eq. (1.3)`, `Eq. (1.15)`,
  `Conjecture 1.5`): `Hn`, `chiD`, `L1ChiD`, `zetaA`, `quadClassNumber`,
  `quadRegulator`, `artin_ramified_classNumber`, `artin_real_classNumber`, `hDConjecture`.

-/

public section

namespace Papers.arxiv_1804_09847

open Polynomial TauCeti IsDedekindDomain
open scoped BigOperators IntermediateField

/-! ### 1. Base-`q` Logarithms and Zeta Function -/

private lemma card_fq_ge_five_of_mod_four {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : 5 ≤ Nat.card Fq := by
  have h1 := Finite.one_lt_card (α := Fq)
  omega

private lemma odd_card_of_mod_four {Fq : Type*}
    (hq : Nat.card Fq % 4 = 1) : ¬ 2 ∣ Nat.card Fq := by
  omega

private lemma log_card_fq_pos_basic (Fq : Type*) [Field Fq] [Finite Fq] :
    0 < Real.log (Nat.card Fq : ℝ) :=
  Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := Fq))

section BaseQLog

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- Base-`q` logarithm `log_q x = Real.log x / Real.log q` (`\log` in the paper). -/
@[expose] noncomputable def logQ (x : ℝ) : ℝ := Real.log x / Real.log (Nat.card Fq)

/-- Doubly iterated base-`q` logarithm `log_q (log_q x)`. -/
@[expose] noncomputable def logQ2 (x : ℝ) : ℝ := logQ Fq (logQ Fq x)

/-- Triply iterated base-`q` logarithm `log_q (log_q (log_q x))`. -/
@[expose] noncomputable def logQ3 (x : ℝ) : ℝ := logQ Fq (logQ2 Fq x)

/-- Polynomial ring zeta function `\zeta_{\mathbb{A}}(s) = (1 - q ^ (1 - s))⁻¹` (`s ≠ 1`). -/
@[expose] noncomputable def zetaA (s : ℂ) : ℂ :=
  (1 - (Nat.card Fq : ℂ) ^ (1 - s))⁻¹

omit [Field Fq] [Finite Fq] in
theorem logQ_def (x : ℝ) : logQ Fq x = Real.log x / Real.log (Nat.card Fq) := rfl
omit [Field Fq] [Finite Fq] in
theorem logQ2_def (x : ℝ) : logQ2 Fq x = logQ Fq (logQ Fq x) := rfl
omit [Field Fq] [Finite Fq] in
theorem logQ3_def (x : ℝ) : logQ3 Fq x = logQ Fq (logQ2 Fq x) := rfl
omit [Field Fq] [Finite Fq] in
theorem zetaA_def (s : ℂ) : zetaA Fq s = (1 - (Nat.card Fq : ℂ) ^ (1 - s))⁻¹ := rfl

@[simp, grind =]
theorem logQ_pow (n : ℕ) : logQ Fq ((Nat.card Fq : ℝ) ^ n) = n := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hlq : Real.log (Nat.card Fq : ℝ) ≠ 0 := (log_card_fq_pos_basic Fq).ne'
  rw [logQ_def, Real.log_pow, mul_div_cancel_right₀ _ hlq]

@[simp, grind =]
theorem logQ_polyNorm {f : Fq[X]} (hf : f ≠ 0) :
    logQ Fq (polyNorm f : ℝ) = f.natDegree := by
  rw [polyNorm_of_ne_zero hf, Nat.cast_pow, logQ_pow]

theorem zetaA_two : zetaA Fq 2 = (zetaPolyAtTwo Fq : ℂ) := by
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [zetaA_def, show (1 : ℂ) - 2 = -1 by ring, Complex.cpow_neg_one, zetaPolyAtTwo_def]
  simp only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]

end BaseQLog

/-! ### 2. Hyperelliptic Ensemble `Hn`, Characters `chiD`, and `L(1, χ_D)` -/

section Ensemble

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- The ensemble `\mathcal{H}_n` of squarefree monic polynomials of degree `n` in `Fq[X]`. -/
noncomputable abbrev Hn (n : ℕ) : Finset Fq[X] := squarefreeMonicPolysOfNatDegree Fq n

/-- The quadratic Dirichlet character `\chi_D` modulo `D` (`D ∈ Fq[X]`). -/
noncomputable abbrev chiD (D : Fq[X]) : DirichletChar ℂ D := quadDirichletChar D

/-- The complex value `L(1, \chi_D)`. -/
noncomputable abbrev L1ChiD (D : Fq[X]) : ℂ := dirichletL (quadDirichletChar D) 1

lemma L1ChiD_def (D : Fq[X]) : L1ChiD Fq D = dirichletL (quadDirichletChar D) 1 := rfl

/-- The real value `L(1, \chi_D).re` (coinciding with `L(1, \chi_D)` when `D` is nonconstant
squarefree and `¬ 2 ∣ |Fq|`). -/
noncomputable abbrev L1ChiDReal (D : Fq[X]) : ℝ := (dirichletL (quadDirichletChar D) 1).re

/-- Lumley's Extreme Value Conjecture (`Conjecture 1.5`). -/
def hDConjecture : Prop := LumleyExtremeValueConjecture Fq

theorem hDConjecture_def : hDConjecture Fq ↔ LumleyExtremeValueConjecture Fq := Iff.rfl

variable {Fq}

theorem mem_Hn {n : ℕ} {D : Fq[X]} :
    D ∈ Hn Fq n ↔ D.Monic ∧ Squarefree D ∧ D.natDegree = n :=
  mem_squarefreeMonicPolysOfNatDegree n

theorem card_Hn_one : (Hn Fq 1).card = Nat.card Fq :=
  card_squarefreeMonicPolysOfNatDegree_one

theorem card_Hn_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (Hn Fq n).card = Nat.card Fq ^ (n - 1) * (Nat.card Fq - 1) :=
  card_squarefreeMonicPolysOfNatDegree_of_two_le hn

theorem card_Hn_pos (n : ℕ) : 0 < (Hn Fq n).card :=
  Finset.card_pos.mpr (squarefreeMonicPolysOfNatDegree_nonempty Fq n)

theorem L1ChiD_real_and_pos (hq : ¬ 2 ∣ Nat.card Fq) {n : ℕ} (hn : 1 ≤ n)
    {D : Fq[X]} (hD : D ∈ Hn Fq n) :
    L1ChiD Fq D = (L1ChiDReal Fq D : ℂ) ∧ 0 < L1ChiDReal Fq D := by
  obtain ⟨_, hDs, hdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hre := re_dirichletL_quadDirichletChar_at_one_pos hq hDs (by omega)
  refine ⟨Complex.ext rfl hre.1, hre.2⟩

theorem L1ChiD_eq_ofReal (hq : ¬ 2 ∣ Nat.card Fq) {n : ℕ} (hn : 1 ≤ n)
    {D : Fq[X]} (hD : D ∈ Hn Fq n) :
    L1ChiD Fq D = (L1ChiDReal Fq D : ℂ) :=
  (L1ChiD_real_and_pos hq hn hD).1

theorem L1ChiDReal_pos (hq : ¬ 2 ∣ Nat.card Fq) {n : ℕ} (hn : 1 ≤ n)
    {D : Fq[X]} (hD : D ∈ Hn Fq n) :
    0 < L1ChiDReal Fq D :=
  (L1ChiD_real_and_pos hq hn hD).2

end Ensemble

/-! ### 3. Quadratic Reciprocity Sign and Artin Class Number Formulas -/

section ArtinClassNumber

/-- When `|Fq| ≡ 1 (mod 4)` and `D` is monic, the Kronecker reciprocity sign `quadRecipSign D` is
`1` (in all degrees, even or odd). -/
theorem quadRecipSign_eq_one_of_monic_mod_four {Fq : Type*} [Field Fq] (hq : Nat.card Fq % 4 = 1)
    {D : Fq[X]} (hDm : D.Monic) : quadRecipSign D = 1 := by
  classical
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four hq
  have hdiv2 : Even ((Nat.card Fq - 1) / 2) := by
    refine ⟨(Nat.card Fq - 1) / 4, ?_⟩; omega
  obtain ⟨m, hm⟩ := hdiv2
  have h1 : (-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) = 1 := by
    rw [hm, ← two_mul, mul_assoc, pow_mul, neg_one_sq, one_pow]
  have h2 : D.leadingCoeff ^ ((Nat.card Fq - 1) / 2) = 1 := by
    rw [hDm.leadingCoeff, one_pow]
  rw [quadRecipSign_def, ite_eq_left ⟨hodd, hDm.ne_zero⟩, h1, h2, mul_one, ite_eq_left rfl]

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- When `|Fq| ≡ 1 (mod 4)`, `quadKroneckerL D s = dirichletL (quadDirichletChar D) s` for any
nonconstant squarefree monic `D : Fq[X]`. -/
theorem quadKroneckerL_eq_dirichletL_of_monic_mod_four (hq : Nat.card Fq % 4 = 1) {D : Fq[X]}
    (hDm : D.Monic) (hDs : Squarefree D) (hdeg : 1 ≤ D.natDegree) (s : ℂ) :
    quadKroneckerL D s = dirichletL (quadDirichletChar D) s := by
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four hq
  rw [quadKroneckerL_eq_eval hodd hDs hdeg s,
    quadKroneckerLPoly_eq_comp_dirichletCharLPoly hodd hDm.ne_zero,
    quadRecipSign_eq_one_of_monic_mod_four hq hDm, map_one, one_mul, comp_X,
    ← dirichletL_eq_eval hDm.ne_zero (quadDirichletChar_ne_one_of_squarefree hodd hDs hdeg) s]

/-- **Artin's Class Number Formula (ramified / imaginary quadratic case, `Eq. (1.3)`)**:
when `|Fq| ≡ 1 (mod 4)` and `D ∈ \mathcal{H}_{2g+1}`, the class number `h_D` of the integral closure
of `Fq[X]` in `K = Fq(X)(√D)` satisfies `h_D = q^g L(1, \chi_D)` and
`L(1, \chi_D) = q^{-g} h_D`. -/
theorem artin_ramified_classNumber (hq : Nat.card Fq % 4 = 1) {g : ℕ} {D : Fq[X]}
    (hD : D ∈ Hn Fq (2 * g + 1)) {K : Type*} [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq (RatFunc Fq) K] {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) :
    (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℝ) =
      (Nat.card Fq : ℝ) ^ g * L1ChiDReal Fq D := by
  obtain ⟨hDm, hDs, hdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hodd_card : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four hq
  have hodd_deg : Odd D.natDegree := ⟨g, hdeg⟩
  have hform := (FunctionField.ramified_classNumber_formula_of_sq_eq
    hodd_card hDs hodd_deg hgen hy hK).2.1
  rw [hdeg, show (2 * g + 1 - 1) / 2 = g by omega,
    quadKroneckerL_eq_dirichletL_of_monic_mod_four hq hDm hDs (by omega) 1,
    show dirichletL (quadDirichletChar D) 1 = L1ChiD Fq D from rfl,
    L1ChiD_eq_ofReal hodd_card (by omega) hD] at hform
  have hcast : ((Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℝ) : ℂ) =
      (((Nat.card Fq : ℝ) ^ g * L1ChiDReal Fq D : ℝ) : ℂ) := by
    push_cast; exact hform
  exact Complex.ofReal_injective hcast

/-- **Artin's Class Number Formula (real quadratic case, `Eq. (1.15)`)**:
when `|Fq| ≡ 1 (mod 4)` and `D ∈ \mathcal{H}_{2g+2}`, if `P₁ ≠ P₂` are the two places of
`K = Fq(X)(√D)` lying over `∞`, then `((q - 1) : ℝ) * h_D * R_D = q^{g+1} * L(1, \chi_D)`. -/
theorem artin_real_classNumber (hq : Nat.card Fq % 4 = 1) {g : ℕ} {D : Fq[X]}
    (hD : D ∈ Hn Fq (2 * g + 2)) {K : Type*} [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsIntegral (RatFunc Fq) K]
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) {P₁ P₂ : Place Fq K} (hne : P₁ ≠ P₂)
    (hset : {Q : Place Fq K | Q.restrict Fq (RatFunc Fq) = Place.infty Fq} = {P₁, P₂}) :
    ((Nat.card Fq - 1 : ℕ) : ℝ) * (TauCeti.FunctionField.twoPlaceRegulator hK P₁ P₂ : ℝ) *
        (Nat.card (ClassGroup
          (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℝ) =
      (Nat.card Fq : ℝ) ^ (g + 1) * L1ChiDReal Fq D := by
  obtain ⟨hDm, hDs, hdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hodd_card : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four hq
  have heven_deg : Even D.natDegree := ⟨g + 1, by omega⟩
  have hsq : IsSquare D.leadingCoeff := ⟨1, by rw [hDm.leadingCoeff, one_mul]⟩
  have hform := (FunctionField.real_classNumber_formula_of_sq_eq hodd_card hDs (by omega)
    heven_deg hsq hgen hy hK hne hset).2.1
  rw [hdeg, show (2 * g + 2) / 2 = g + 1 by omega,
    show dirichletL (quadDirichletChar D) 1 = L1ChiD Fq D from rfl,
    L1ChiD_eq_ofReal hodd_card (by omega) hD] at hform
  have hcast : ((((Nat.card Fq - 1 : ℕ) : ℝ) *
      (TauCeti.FunctionField.twoPlaceRegulator hK P₁ P₂ : ℝ) *
      (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℝ) : ℝ) :
      ℂ) = (((Nat.card Fq : ℝ) ^ (g + 1) * L1ChiDReal Fq D : ℝ) : ℂ) := by
    push_cast; exact hform
  exact Complex.ofReal_injective hcast

end ArtinClassNumber

section CanonicalInvariants

/-- Canonical quadratic function field `K_D = AdjoinRoot (X^2 - D)` over `RatFunc Fq`. -/
abbrev QuadField (Fq : Type*) [Field Fq] (D : Fq[X]) :=
  AdjoinRoot (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X])

/-- Canonical class number `h_D = |Cl(O_D)|` of the integral closure of `Fq[X]` in `K_D`. -/
noncomputable def quadClassNumber (Fq : Type*) [Field Fq] (D : Fq[X]) : ℕ := by
  classical
  exact if h : Squarefree D ∧ 0 < D.natDegree then
    let _ : Fact (Irreducible (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X])) :=
      ⟨TauCeti.irreducible_X_sq_sub_C_algebraMap_of_squarefree h.1 h.2⟩
    Nat.card (ClassGroup (integralClosure
      (Algebra.adjoin Fq {algebraMap (RatFunc Fq) (QuadField Fq D) RatFunc.X}) (QuadField Fq D)))
  else 0

/-- Canonical regulator `R_D` of the real quadratic function field `K_D` (`D` monic squarefree of
even positive degree in odd characteristic), equal to `twoPlaceRegulator hK P₁ P₂` for the two
places `P₁ ≠ P₂` lying above `∞` (and `0` outside that regime). -/
noncomputable def quadRegulator (Fq : Type*) [Field Fq] (D : Fq[X]) : ℕ := by
  classical
  exact if h : (2 : Fq) ≠ 0 ∧ Squarefree D ∧ 0 < D.natDegree ∧ Even D.natDegree ∧
      IsSquare D.leadingCoeff then
    let _ : Fact (Irreducible (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X])) :=
      ⟨TauCeti.irreducible_X_sq_sub_C_algebraMap_of_squarefree h.2.1 h.2.2.1⟩
    let hgen : (RatFunc Fq)⟮AdjoinRoot.root
        (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X])⟯ = ⊤ :=
      eq_top_iff.mpr fun z _ => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
        rw [← AdjoinRoot.aeval_eq]
        exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc Fq) _
          (Polynomial.aeval_mem_adjoin_singleton (RatFunc Fq) _)
    let hy : (AdjoinRoot.root
        (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X])) ^ 2 =
        algebraMap (RatFunc Fq) (QuadField Fq D) (algebraMap Fq[X] (RatFunc Fq) D) := by
      have hroot := AdjoinRoot.eval₂_root
        (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X])
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hroot; exact hroot
    let _ := (TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h.1 h.2.1 h.2.2.1 hgen hy).1
    let _ : Algebra.IsIntegral (RatFunc Fq) (QuadField Fq D) := Algebra.IsIntegral.of_finite _ _
    let hK : IsFunctionField Fq (QuadField Fq D) :=
      isFunctionField_iff_functionField.mpr inferInstance
    let hex := Place.exists_two_restrict_eq_infty_of_real_sq_eq h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2 hgen hy
    TauCeti.FunctionField.twoPlaceRegulator hK hex.choose hex.choose_spec.choose
  else 0

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- **Artin's Class Number Formula for `quadClassNumber` (`D ∈ \mathcal{H}_{2g+1}`)**:
when `|Fq| ≡ 1 (mod 4)` and `D ∈ Hn Fq (2 * g + 1)`,
`(quadClassNumber Fq D : ℝ) = |Fq| ^ g * L(1, \chi_D)`. -/
theorem quadClassNumber_eq_ramified (hq : Nat.card Fq % 4 = 1) {g : ℕ} {D : Fq[X]}
    (hD : D ∈ Hn Fq (2 * g + 1)) :
    (quadClassNumber Fq D : ℝ) = (Nat.card Fq : ℝ) ^ g * L1ChiDReal Fq D := by
  classical
  obtain ⟨_, hDs, hdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hdeg0 : 0 < D.natDegree := by omega
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four hq
  have h2 : (2 : Fq) ≠ 0 := by
    intro h2; let _ := Fintype.ofFinite Fq
    have hord : addOrderOf (1 : Fq) = 2 := (addOrderOf_eq_iff (by norm_num)).mpr
      ⟨by simpa [two_nsmul] using h2, fun m _ hm2 => by interval_cases m; simp⟩
    exact hodd (hord ▸ addOrderOf_dvd_natCard (1 : Fq))
  rw [quadClassNumber, dite_eq_left ⟨hDs, hdeg0⟩]
  let f : (RatFunc Fq)[X] := X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D)
  let _ : Fact (Irreducible f) :=
    ⟨TauCeti.irreducible_X_sq_sub_C_algebraMap_of_squarefree hDs hdeg0⟩
  have hgen : (RatFunc Fq)⟮AdjoinRoot.root f⟯ = ⊤ := eq_top_iff.mpr fun z _ => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc Fq) _
      (Polynomial.aeval_mem_adjoin_singleton (RatFunc Fq) _)
  have hy : (AdjoinRoot.root f) ^ 2 =
      algebraMap (RatFunc Fq) (QuadField Fq D) (algebraMap Fq[X] (RatFunc Fq) D) := by
    have hroot := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hroot; exact hroot
  obtain ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hDs hdeg0 hgen hy
  have hK : IsFunctionField Fq (QuadField Fq D) :=
    isFunctionField_iff_functionField.mpr inferInstance
  exact artin_ramified_classNumber hq hD hgen hy hK

/-- **Artin's Class Number Formula for `quadClassNumber` and `quadRegulator`
(`D ∈ \mathcal{H}_{2g+2}`)**: when `|Fq| ≡ 1 (mod 4)` and `D ∈ Hn Fq (2 * g + 2)`,
`(quadClassNumber Fq D : ℝ) * (quadRegulator Fq D : ℝ) =
  (|Fq| ^ (g + 1) / (|Fq| - 1)) * L(1, \chi_D)`. -/
theorem quadClassNumber_mul_quadRegulator_eq_real (hq : Nat.card Fq % 4 = 1) {g : ℕ} {D : Fq[X]}
    (hD : D ∈ Hn Fq (2 * g + 2)) :
    (quadClassNumber Fq D : ℝ) * (quadRegulator Fq D : ℝ) =
      ((Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)) * L1ChiDReal Fq D := by
  classical
  obtain ⟨hDm, hDs, hdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hdeg0 : 0 < D.natDegree := by omega
  have heven : Even D.natDegree := ⟨g + 1, by omega⟩
  have hsq : IsSquare D.leadingCoeff := ⟨1, by rw [hDm.leadingCoeff, one_mul]⟩
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four hq
  have h2 : (2 : Fq) ≠ 0 := by
    intro h2; let _ := Fintype.ofFinite Fq
    have hord : addOrderOf (1 : Fq) = 2 := (addOrderOf_eq_iff (by norm_num)).mpr
      ⟨by simpa [two_nsmul] using h2, fun m _ hm2 => by interval_cases m; simp⟩
    exact hodd (hord ▸ addOrderOf_dvd_natCard (1 : Fq))
  rw [quadClassNumber, dite_eq_left ⟨hDs, hdeg0⟩, quadRegulator,
    dite_eq_left ⟨h2, hDs, hdeg0, heven, hsq⟩]
  let f : (RatFunc Fq)[X] := X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D)
  let _ : Fact (Irreducible f) :=
    ⟨TauCeti.irreducible_X_sq_sub_C_algebraMap_of_squarefree hDs hdeg0⟩
  have hgen : (RatFunc Fq)⟮AdjoinRoot.root f⟯ = ⊤ := eq_top_iff.mpr fun z _ => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc Fq) _
      (Polynomial.aeval_mem_adjoin_singleton (RatFunc Fq) _)
  have hy : (AdjoinRoot.root f) ^ 2 =
      algebraMap (RatFunc Fq) (QuadField Fq D) (algebraMap Fq[X] (RatFunc Fq) D) := by
    have hroot := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hroot; exact hroot
  obtain ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hDs hdeg0 hgen hy
  let _ : Algebra.IsIntegral (RatFunc Fq) (QuadField Fq D) := Algebra.IsIntegral.of_finite _ _
  have hK : IsFunctionField Fq (QuadField Fq D) :=
    isFunctionField_iff_functionField.mpr inferInstance
  set hex := Place.exists_two_restrict_eq_infty_of_real_sq_eq h2 hDs hdeg0 heven hsq hgen hy
  have hne : hex.choose ≠ hex.choose_spec.choose := hex.choose_spec.choose_spec.1
  have hset : {Q : Place Fq (QuadField Fq D) | Q.restrict Fq (RatFunc Fq) = Place.infty Fq} =
      {hex.choose, hex.choose_spec.choose} := hex.choose_spec.choose_spec.2.2.2
  have hform := artin_real_classNumber hq hD hgen hy hK hne hset
  have hq1_pos : (0 : ℝ) < (Nat.card Fq : ℝ) - 1 := by
    have hq5 : 5 ≤ Nat.card Fq := card_fq_ge_five_of_mod_four hq
    have : (5 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast hq5
    linarith
  have hsub : ((Nat.card Fq - 1 : ℕ) : ℝ) = (Nat.card Fq : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq))), Nat.cast_one]
  rw [hsub] at hform
  rw [div_mul_eq_mul_div, eq_div_iff hq1_pos.ne']
  linarith

end CanonicalInvariants

/-! ### 4. Concrete Non-Vacuity Witness over `\mathbb{F}_5` -/

section Witness

local instance instFactPrimeFiveBasic : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `\mathbb{F}_5`, `|Fq| % 4 = 1`, `|\mathcal{H}_2| = 20`, and `X^2 + 2 ∈ \mathcal{H}_2`
gives a valid positive `L(1, \chi_D)` value (`\mathrm{ZMod} 5`). -/
theorem basic_zmod_five_witness :
    Nat.card (ZMod 5) % 4 = 1 ∧ (Hn (ZMod 5) 2).card = 20 ∧
      0 < L1ChiDReal (ZMod 5) (X ^ 2 + 2 : (ZMod 5)[X]) := by
  have hq4 : Nat.card (ZMod 5) % 4 = 1 := by rw [Nat.card_zmod]
  have hodd : ¬ 2 ∣ Nat.card (ZMod 5) := odd_card_of_mod_four hq4
  have hcard : (Hn (ZMod 5) 2).card = 20 := by
    rw [card_Hn_of_two_le (by decide), Nat.card_zmod]; decide
  have hX2_irred : Irreducible (X ^ 2 + 2 : (ZMod 5)[X]) := by
    have hdeg : (X ^ 2 + 2 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr => ?_
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_ofNat] at hr
    fin_cases r <;> revert hr <;> decide
  have hX2_mem : (X ^ 2 + 2 : (ZMod 5)[X]) ∈ Hn (ZMod 5) 2 :=
    (mem_Hn (Fq := ZMod 5)).mpr ⟨by monicity!, hX2_irred.squarefree, by compute_degree!⟩
  exact ⟨hq4, hcard, L1ChiDReal_pos hodd (by decide) hX2_mem⟩

end Witness

end Papers.arxiv_1804_09847

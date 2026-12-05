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

public import Papers.arxiv_1810_00483.PolyTypes

import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Factorization Functions, Classical Polynomial Arithmetic Functions, and Averages

Factorization functions, classical function-field arithmetic functions (`polyVonMangoldt`,
`polyMoebius`, `polySquarefreeInd`, `polyDivisorCountFunc`, `hasDivisorOfDegInd`,
`countWithDivisorOfDeg`, `polyHooleyDelta`), short intervals `shortInterval`, coprime sets
`monicCoprimePolys`, arithmetic progressions `arithProg`, mean values `meanValue`, max-norms
`maxNormOn`, and degree sums `degreeSum`, formalized under standard Lean axioms.

## Main declarations

* `IsFactorizationFunction`, `evalOnFactType`, `factTypeInd`, `polyVonMangoldt`, `polyMoebius`,
  `polySquarefreeInd`, `polyDivisorCountFunc`, `hasDivisorOfDegInd`, `countWithDivisorOfDeg`,
  `polyHooleyDelta`.
* `shortIntervalPoly`, `shortInterval`, `monicCoprimePolys`, `arithProg`, `meanValue`, `maxNormOn`,
  `degreeSum`.

## Source correspondence

* `MeanValue.tex` (`arXiv:1810.00483v2`):
  * Sections 1.1–1.2: `IsFactorizationFunction`, `polyVonMangoldt`, `polyMoebius`,
    `polySquarefreeInd`, `shortIntervalPoly`, `shortInterval`, `arithProg`, `monicCoprimePolys`,
    `meanValue`, `maxNormOn`.
  * Section 1.3: `polyDivisorCountFunc`, `hasDivisorOfDegInd`, `countWithDivisorOfDeg`,
    `polyHooleyDelta`.
  * Sections 2 and 3.2: `evalOnFactType`, `degreeSum`.

See `README.md` (`Formalization Notes`) for the Section 1.1 short-interval norm note and
counterexample `not_polyNorm_le_succ_iff_degree_le`.
-/

public section

namespace Papers.arxiv_1810_00483

open Polynomial

/-! ### 4. Factorization Functions and Classical Arithmetic Functions -/

section FactorizationFunctions

open UniqueFactorizationMonoid

/-- An arithmetic function `α : MonicPoly Fq → ℂ` is a factorization function if `α f` depends
only on `polyFactType f`. -/
def IsFactorizationFunction {Fq : Type*} [Field Fq] (α : MonicPoly Fq → ℂ) : Prop :=
  ∀ f g : MonicPoly Fq, polyFactType f = polyFactType g → α f = α g

/-- Definitional unfolding of `IsFactorizationFunction`. -/
theorem isFactorizationFunction_def {Fq : Type*} [Field Fq] (α : MonicPoly Fq → ℂ) :
    IsFactorizationFunction α ↔ ∀ f g : MonicPoly Fq, polyFactType f = polyFactType g → α f = α g :=
  Iff.rfl

/-- Characterization of `IsFactorizationFunction`. -/
theorem isFactorizationFunction_iff {Fq : Type*} [Field Fq] {α : MonicPoly Fq → ℂ} :
    IsFactorizationFunction α ↔ ∀ f g : MonicPoly Fq, polyFactType f = polyFactType g → α f = α g :=
  Iff.rfl

/-- Constant functions are factorization functions. -/
theorem IsFactorizationFunction.const {Fq : Type*} [Field Fq] (c : ℂ) :
    IsFactorizationFunction (fun _ : MonicPoly Fq ↦ c) := fun _ _ _ ↦ rfl

/-- Sums of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.add {Fq : Type*} [Field Fq] {α β : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) (hβ : IsFactorizationFunction β) :
    IsFactorizationFunction (fun f ↦ α f + β f) := fun f g h ↦ by
  dsimp only; rw [hα f g h, hβ f g h]

/-- Differences of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.sub {Fq : Type*} [Field Fq] {α β : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) (hβ : IsFactorizationFunction β) :
    IsFactorizationFunction (fun f ↦ α f - β f) := fun f g h ↦ by
  dsimp only; rw [hα f g h, hβ f g h]

/-- Negations of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.neg {Fq : Type*} [Field Fq] {α : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) : IsFactorizationFunction (fun f ↦ -α f) := fun f g h ↦ by
  dsimp only; rw [hα f g h]

/-- Scalar multiples of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.smul {Fq : Type*} [Field Fq] (c : ℂ) {α : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) : IsFactorizationFunction (fun f ↦ c * α f) := fun f g h ↦ by
  dsimp only; rw [hα f g h]

/-- Pointwise products of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.mul {Fq : Type*} [Field Fq] {α β : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) (hβ : IsFactorizationFunction β) :
    IsFactorizationFunction (fun f ↦ α f * β f) := fun f g h ↦ by
  dsimp only; rw [hα f g h, hβ f g h]

/-- Complex conjugates of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.conj {Fq : Type*} [Field Fq] {α : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) :
    IsFactorizationFunction (fun f ↦ starRingEnd ℂ (α f)) := fun f g h ↦ by
  dsimp only; rw [hα f g h]

/-- Finite sums of factorization functions are factorization functions. -/
theorem IsFactorizationFunction.sum {Fq : Type*} [Field Fq] {ι : Type*} (s : Finset ι)
    {α : ι → MonicPoly Fq → ℂ} (hα : ∀ i ∈ s, IsFactorizationFunction (α i)) :
    IsFactorizationFunction (fun f ↦ ∑ i ∈ s, α i f) := fun f g hfg ↦
  Finset.sum_congr rfl fun i hi ↦ hα i hi f g hfg

/-- Indicator `1_ω` taking value `1` when `polyFactType f = ω` and `0` otherwise. -/
noncomputable def factTypeInd {Fq : Type*} [Field Fq] (ω : ExtFactType)
    (f : MonicPoly Fq) : ℂ := by
  classical exact if polyFactType f = ω then 1 else 0

/-- Definitional unfolding of `factTypeInd`. -/
theorem factTypeInd_def {Fq : Type*} [Field Fq] (ω : ExtFactType) (f : MonicPoly Fq)
    [Decidable (polyFactType f = ω)] :
    factTypeInd ω f = if polyFactType f = ω then 1 else 0 := by
  unfold factTypeInd; split_ifs <;> rfl

/-- Simp evaluation of `factTypeInd`. -/
@[simp, grind =] theorem factTypeInd_apply {Fq : Type*} [Field Fq] (ω : ExtFactType)
    (f : MonicPoly Fq) [Decidable (polyFactType f = ω)] :
    factTypeInd ω f = if polyFactType f = ω then 1 else 0 := factTypeInd_def ω f

/-- `factTypeInd ω f = 1` iff `polyFactType f = ω`. -/
theorem factTypeInd_eq_one_iff {Fq : Type*} [Field Fq] {ω : ExtFactType} {f : MonicPoly Fq} :
    factTypeInd ω f = 1 ↔ polyFactType f = ω := by
  classical rw [factTypeInd_def]; split_ifs with h <;> simp [h]

/-- `factTypeInd ω f = 0` iff `polyFactType f ≠ ω`. -/
theorem factTypeInd_eq_zero_iff {Fq : Type*} [Field Fq] {ω : ExtFactType} {f : MonicPoly Fq} :
    factTypeInd ω f = 0 ↔ polyFactType f ≠ ω := by
  classical rw [factTypeInd_def]; split_ifs with h <;> simp [h]

/-- Every factorization-type indicator is a factorization function. -/
theorem isFactorizationFunction_factTypeInd {Fq : Type*} [Field Fq] (ω : ExtFactType) :
    IsFactorizationFunction (factTypeInd (Fq := Fq) ω) := fun f g hfg ↦ by
  classical simp [hfg]

/-- Evaluation of `α : MonicPoly Fq → ℂ` on `ω`: returns `α f` for a witness `f` with
`polyFactType f = ω` if one exists, and `0` otherwise. -/
noncomputable def evalOnFactType {Fq : Type*} [Field Fq] (α : MonicPoly Fq → ℂ)
    (ω : ExtFactType) : ℂ := by
  classical exact if h : ∃ f : MonicPoly Fq, polyFactType f = ω then α h.choose else 0

/-- Definitional unfolding of `evalOnFactType`. -/
theorem evalOnFactType_def {Fq : Type*} [Field Fq] (α : MonicPoly Fq → ℂ) (ω : ExtFactType)
    [Decidable (∃ f : MonicPoly Fq, polyFactType f = ω)] :
    evalOnFactType α ω =
      if h : ∃ f : MonicPoly Fq, polyFactType f = ω then α h.choose else 0 := by
  unfold evalOnFactType; split_ifs <;> rfl

/-- If no monic polynomial has extended factorization type `ω`, `evalOnFactType α ω = 0`. -/
theorem evalOnFactType_of_not_exists {Fq : Type*} [Field Fq] (α : MonicPoly Fq → ℂ)
    {ω : ExtFactType} (h : ¬ ∃ f : MonicPoly Fq, polyFactType f = ω) :
    evalOnFactType α ω = 0 := by
  classical rw [evalOnFactType_def]; split_ifs; rfl

/-- For a factorization function `α`, `evalOnFactType α (polyFactType f) = α f`. -/
theorem IsFactorizationFunction.evalOnFactType_polyFactType {Fq : Type*} [Field Fq]
    {α : MonicPoly Fq → ℂ} (hα : IsFactorizationFunction α) (f : MonicPoly Fq) :
    evalOnFactType α (polyFactType f) = α f := by
  classical rw [evalOnFactType_def]; split_ifs with hex
  · exact hα hex.choose f hex.choose_spec
  · exact (hex ⟨f, rfl⟩).elim

/-- For a factorization function `α`, if `polyFactType f = ω`, then `evalOnFactType α ω = α f`. -/
theorem IsFactorizationFunction.evalOnFactType_eq_of_polyFactType_eq {Fq : Type*} [Field Fq]
    {α : MonicPoly Fq → ℂ} (hα : IsFactorizationFunction α) {f : MonicPoly Fq}
    {ω : ExtFactType} (h : polyFactType f = ω) : evalOnFactType α ω = α f := by
  rw [← h, hα.evalOnFactType_polyFactType f]

private theorem count_normalizedFactors_prod_pow {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (S : Finset Fq[X]) (hSm : ∀ P ∈ S, P.Monic) (hSi : ∀ P ∈ S, Irreducible P)
    (a : ↥S → ℕ) (P : ↥S) :
    (normalizedFactors (∏ Q : ↥S, (Q : Fq[X]) ^ a Q)).count (P : Fq[X]) = a P := by
  have hnf : normalizedFactors (∏ Q : ↥S, (Q : Fq[X]) ^ a Q) =
      ∑ Q : ↥S, Multiset.replicate (a Q) (Q : Fq[X]) := by
    classical
    have hgen : ∀ T : Finset ↥S, normalizedFactors (∏ Q ∈ T, (Q : Fq[X]) ^ a Q) =
        ∑ Q ∈ T, Multiset.replicate (a Q) (Q : Fq[X]) := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert Q T hQT ih =>
        have hQi := hSi Q.1 Q.2
        have hQm := hSm Q.1 Q.2
        have hne : ∏ R ∈ T, (R : Fq[X]) ^ a R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R _ ↦
          pow_ne_zero _ (hSi R.1 R.2).ne_zero
        rw [Finset.prod_insert hQT, Finset.sum_insert hQT,
          normalizedFactors_mul (pow_ne_zero _ hQi.ne_zero) hne, ih,
          normalizedFactors_pow, normalizedFactors_irreducible hQi, hQm.normalize_eq_self,
          Multiset.nsmul_singleton]
    exact hgen Finset.univ
  rw [hnf, Multiset.count_sum']
  have hterm : ∀ Q : ↥S,
      (Multiset.replicate (a Q) (Q : Fq[X])).count (P : Fq[X]) = if Q = P then a P else 0 :=
    fun Q ↦ by
      split_ifs with hQP
      · subst hQP; simp
      · rw [Multiset.count_replicate]; split_ifs with h
        · exact (hQP (Subtype.ext h)).elim
        · rfl
  simp [hterm]

private noncomputable def monicDivisorsEquivBoundedExp {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (f : MonicPoly Fq) :
    {h : Fq[X] // h ∈ Polynomial.monicDivisors f.1} ≃
      {a : (normalizedFactors f.1).toFinset → ℕ //
        ∀ P, a P ≤ (normalizedFactors f.1).count P.1} := by
  set s := normalizedFactors f.1
  have hSm : ∀ Q ∈ s.toFinset, Q.Monic := fun Q hQ ↦
    ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp (Multiset.mem_toFinset.mp hQ)).2.1
  have hSi : ∀ Q ∈ s.toFinset, Irreducible Q := fun Q hQ ↦
    ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp (Multiset.mem_toFinset.mp hQ)).1
  refine
    { toFun := fun h ↦ ⟨fun P ↦ (normalizedFactors h.1).count P.1, fun P ↦ by
        obtain ⟨_, hhm, hdvd⟩ := Polynomial.mem_monicDivisors_iff.mp h.2
        exact Multiset.count_le_of_le _
          ((dvd_iff_normalizedFactors_le_normalizedFactors hhm.ne_zero f.2.ne_zero).mp hdvd)⟩
      invFun := fun a ↦ ⟨∏ P : s.toFinset, (P : Fq[X]) ^ a.1 P, by
        rw [Polynomial.mem_monicDivisors_of_ne_zero f.2.ne_zero]
        refine ⟨Polynomial.monic_prod_of_monic _ _ fun P _ ↦ (hSm P.1 P.2).pow _, ?_⟩
        calc ∏ P : s.toFinset, (P : Fq[X]) ^ a.1 P
          _ ∣ ∏ P : s.toFinset, (P : Fq[X]) ^ s.count P.1 :=
              Finset.prod_dvd_prod_of_dvd _ _ fun P _ ↦ pow_dvd_pow _ (a.2 P)
          _ = ∏ Q ∈ s.toFinset, Q ^ s.count Q :=
              Finset.prod_coe_sort (s := s.toFinset) (fun Q ↦ Q ^ s.count Q)
          _ = s.prod := (Finset.prod_multiset_count s).symm
          _ = f.1 := prod_normalizedFactors_monic f⟩
      left_inv := fun h ↦ Subtype.ext ?_
      right_inv := fun a ↦ Subtype.ext (funext fun P ↦
        count_normalizedFactors_prod_pow s.toFinset hSm hSi a.1 P) }
  obtain ⟨_, hhm, hdvd⟩ := Polynomial.mem_monicDivisors_iff.mp h.2
  have hsub : (normalizedFactors h.1).toFinset ⊆ s.toFinset := fun Q hQ ↦
    Multiset.mem_toFinset.mpr (Multiset.subset_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors hhm.ne_zero f.2.ne_zero).mp hdvd)
      (Multiset.mem_toFinset.mp hQ))
  calc ∏ P : s.toFinset, (P : Fq[X]) ^ (normalizedFactors h.1).count P.1
    _ = ∏ Q ∈ s.toFinset, Q ^ (normalizedFactors h.1).count Q :=
        Finset.prod_coe_sort (s := s.toFinset) (fun Q ↦ Q ^ (normalizedFactors h.1).count Q)
    _ = ∏ Q ∈ (normalizedFactors h.1).toFinset, Q ^ (normalizedFactors h.1).count Q :=
        (Finset.prod_subset hsub fun Q _ hQ ↦ by
          rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hQ), pow_zero]).symm
    _ = (normalizedFactors h.1).prod := (Finset.prod_multiset_count _).symm
    _ = h.1 := prod_normalizedFactors_monic ⟨h.1, hhm⟩

private theorem monicDivisorsEquivBoundedExp_symm_val {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (f : MonicPoly Fq)
    (a : {a : (normalizedFactors f.1).toFinset → ℕ //
      ∀ P, a P ≤ (normalizedFactors f.1).count P.1}) :
    ((monicDivisorsEquivBoundedExp f).symm a).1 =
      ∏ P : (normalizedFactors f.1).toFinset, (P : Fq[X]) ^ a.1 P := rfl

private theorem natDegree_monicDivisorsEquivBoundedExp_symm {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (f : MonicPoly Fq)
    (a : {a : (normalizedFactors f.1).toFinset → ℕ //
      ∀ P, a P ≤ (normalizedFactors f.1).count P.1}) :
    ((monicDivisorsEquivBoundedExp f).symm a).1.natDegree =
      ∑ P : (normalizedFactors f.1).toFinset, a.1 P * P.1.natDegree := by
  rw [monicDivisorsEquivBoundedExp_symm_val, Polynomial.natDegree_prod_of_monic _ _ fun P _ ↦
    ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp
      (Multiset.mem_toFinset.mp P.2)).2.1.pow _]
  exact Finset.sum_congr rfl fun P _ ↦ (((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp
    (Multiset.mem_toFinset.mp P.2)).2.1).natDegree_pow (a.1 P)

/-- Two monic polynomials with the same extended factorization type have the same number of monic
divisors in every degree `i`. -/
theorem card_monicDivisors_filter_natDegree_eq_of_polyFactType_eq {Fq : Type*} [Field Fq]
    {f g : MonicPoly Fq} (hfg : polyFactType f = polyFactType g) (i : ℕ) :
    ((Polynomial.monicDivisors f.1).filter fun d ↦ d.natDegree = i).card =
      ((Polynomial.monicDivisors g.1).filter fun d ↦ d.natDegree = i).card := by
  classical
  set sf := normalizedFactors f.1; set sg := normalizedFactors g.1
  let F₁ : sf.toFinset → ℕ × ℕ := fun P ↦ (P.1.natDegree, sf.count P.1)
  let F₂ : sg.toFinset → ℕ × ℕ := fun Q ↦ (Q.1.natDegree, sg.count Q.1)
  have hcard_fiber : ∀ x : ℕ × ℕ,
      Fintype.card {P : sf.toFinset // F₁ P = x} =
        Fintype.card {Q : sg.toFinset // F₂ Q = x} := fun x ↦ by
    have hcount_eq : ∀ {h : MonicPoly Fq},
        Fintype.card {P : (normalizedFactors h.1).toFinset //
          (P.1.natDegree, (normalizedFactors h.1).count P.1) = x} =
          (polyFactType h).entries.count x := fun {h} ↦ by
      rw [polyFactType_def, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
        Fintype.card_subtype]
      refine Finset.card_bij (fun P _ ↦ P.1)
        (fun P hP ↦ Finset.mem_filter.mpr ⟨P.2, (Finset.mem_filter.mp hP).2.symm⟩)
        (fun _ _ _ _ hP ↦ Subtype.ext hP) fun P hP ↦ ?_
      rw [Finset.mem_filter] at hP
      exact ⟨⟨P, hP.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2.symm⟩, rfl⟩
    rw [hcount_eq (h := f), hcount_eq (h := g), hfg]
  let φ : sf.toFinset ≃ sg.toFinset :=
    Equiv.ofFiberEquiv fun x ↦ Fintype.equivOfCardEq (hcard_fiber x)
  have hφ_map : ∀ P : sf.toFinset, F₂ (φ P) = F₁ P := fun P ↦ Equiv.ofFiberEquiv_map _ P
  let e_exp : {a : sf.toFinset → ℕ // ∀ P, a P ≤ sf.count P.1} ≃
      {b : sg.toFinset → ℕ // ∀ Q, b Q ≤ sg.count Q.1} :=
    { toFun := fun a ↦ ⟨fun Q ↦ a.1 (φ.symm Q), fun Q ↦ by
        have hcnt := congrArg Prod.snd (hφ_map (φ.symm Q))
        simp only [F₂, F₁, Equiv.apply_symm_apply] at hcnt; rw [hcnt]; exact a.2 (φ.symm Q)⟩
      invFun := fun b ↦ ⟨fun P ↦ b.1 (φ P), fun P ↦ by
        have hcnt := congrArg Prod.snd (hφ_map P)
        simp only [F₂, F₁] at hcnt; rw [← hcnt]; exact b.2 (φ P)⟩
      left_inv := fun a ↦ Subtype.ext (funext fun P ↦ by simp)
      right_inv := fun b ↦ Subtype.ext (funext fun Q ↦ by simp) }
  let e_div : {h : Fq[X] // h ∈ Polynomial.monicDivisors f.1} ≃
      {h' : Fq[X] // h' ∈ Polynomial.monicDivisors g.1} :=
    (monicDivisorsEquivBoundedExp f).trans (e_exp.trans (monicDivisorsEquivBoundedExp g).symm)
  have he_deg : ∀ h : {h : Fq[X] // h ∈ Polynomial.monicDivisors f.1},
      (e_div h).1.natDegree = h.1.natDegree := fun h ↦ by
    dsimp [e_div]; rw [natDegree_monicDivisorsEquivBoundedExp_symm]
    have hdeg_f : h.1.natDegree =
        ∑ P : sf.toFinset, (monicDivisorsEquivBoundedExp f h).1 P * P.1.natDegree := by
      conv_lhs => rw [← (monicDivisorsEquivBoundedExp f).left_inv h]
      exact natDegree_monicDivisorsEquivBoundedExp_symm f _
    rw [hdeg_f]; refine Fintype.sum_equiv φ.symm _ _ fun Q ↦ ?_
    have hdegQ := congrArg Prod.fst (hφ_map (φ.symm Q))
    simp only [F₂, F₁, Equiv.apply_symm_apply] at hdegQ
    change (monicDivisorsEquivBoundedExp f h).1 (φ.symm Q) * Q.1.natDegree =
      (monicDivisorsEquivBoundedExp f h).1 (φ.symm Q) * (φ.symm Q).1.natDegree
    rw [hdegQ]
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨(e_div ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(e_div ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).2,
          (he_deg ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).trans (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun y ↦ ⟨(e_div.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(e_div.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).2, by
          have h'deg := he_deg (e_div.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)
          rw [e_div.apply_symm_apply] at h'deg
          exact h'deg.symm.trans (Finset.mem_filter.mp y.2).2⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (e_div.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (e_div.apply_symm_apply _) }

/-- The polynomial von Mangoldt function `Λ(f)`: `deg P` if `f = P ^ k` (`P` monic irreducible,
`k ≥ 1`), and `0` otherwise. -/
noncomputable def polyVonMangoldt {Fq : Type*} [Field Fq] (f : MonicPoly Fq) : ℂ := by
  classical exact if h : ∃ P : Fq[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f.1 = P ^ k
    then (h.choose.natDegree : ℂ) else 0

/-- Definitional unfolding of `polyVonMangoldt`. -/
theorem polyVonMangoldt_def {Fq : Type*} [Field Fq] (f : MonicPoly Fq)
    [Decidable (∃ P : Fq[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f.1 = P ^ k)] :
    polyVonMangoldt f =
      if h : ∃ P : Fq[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f.1 = P ^ k
        then (h.choose.natDegree : ℂ) else 0 := by unfold polyVonMangoldt; split_ifs <;> rfl

/-- `(polyFactType f).length = 1` iff `f` is a positive power of a monic irreducible. -/
theorem length_polyFactType_eq_one_iff {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    (polyFactType f).length = 1 ↔
      ∃ P : Fq[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f.1 = P ^ k := by
  classical
  constructor
  · intro hlen
    rw [ExtFactType.length_def, polyFactType_def, Multiset.card_map, Finset.card_val,
      Finset.card_eq_one] at hlen
    obtain ⟨P, hP⟩ := hlen
    have hPmem : P ∈ normalizedFactors f.1 :=
      Multiset.mem_toFinset.mp (hP ▸ Finset.mem_singleton_self P)
    obtain ⟨hPi, hPm, _⟩ := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp hPmem
    set k := (normalizedFactors f.1).count P
    have hnf : normalizedFactors f.1 = Multiset.replicate k P := by
      refine Multiset.ext.mpr fun Q ↦ ?_
      by_cases hQP : Q = P
      · subst hQP; simp [k]
      · have hQnot : Q ∉ normalizedFactors f.1 := fun hQ ↦
          hQP (Finset.mem_singleton.mp (hP ▸ Multiset.mem_toFinset.mpr hQ))
        rw [Multiset.count_eq_zero.mpr hQnot, Multiset.count_replicate]
        split_ifs with h
        · exact (hQP h.symm).elim
        · rfl
    exact ⟨P, hPm, hPi, k, Multiset.count_pos.mpr hPmem,
      by rw [← prod_normalizedFactors_monic f, hnf, Multiset.prod_replicate]⟩
  · rintro ⟨P, hPm, hPi, k, hk, hf⟩
    have hsub : f = ⟨P ^ k, hPm.pow k⟩ := MonicPoly.ext hf
    rw [hsub, ExtFactType.length_def, polyFactType_pow_irreducible hPm hPi hk,
      Multiset.card_singleton]

/-- On `1 : MonicPoly Fq`, `polyVonMangoldt` vanishes. -/
@[simp, grind =] theorem polyVonMangoldt_one {Fq : Type*} [Field Fq] :
    polyVonMangoldt (1 : MonicPoly Fq) = 0 := by
  classical
  have hnot : ¬ (polyFactType (1 : MonicPoly Fq)).length = 1 := by simp
  rw [length_polyFactType_eq_one_iff] at hnot
  rw [polyVonMangoldt_def]; split_ifs; rfl

/-- On a prime power `P ^ k` (`P` monic irreducible, `1 ≤ k`), `polyVonMangoldt` equals `deg P`. -/
theorem polyVonMangoldt_pow_irreducible {Fq : Type*} [Field Fq] {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {k : ℕ} (hk : 1 ≤ k) :
    polyVonMangoldt ⟨P ^ k, hPm.pow k⟩ = (P.natDegree : ℂ) := by
  classical rw [polyVonMangoldt_def]; split_ifs with hex
  · obtain ⟨hQm, hQi, m, hm, hPQ⟩ := hex.choose_spec
    have hdvd : hex.choose ∣ P ^ k := ⟨hex.choose ^ (m - 1), by
      calc P ^ k = hex.choose ^ m := hPQ
        _ = hex.choose ^ (1 + (m - 1)) := by rw [Nat.add_sub_cancel' hm]
        _ = hex.choose * hex.choose ^ (m - 1) := by rw [pow_add, pow_one]⟩
    rw [Polynomial.eq_of_monic_of_associated hQm hPm (hQi.associated_of_dvd hPi
      (hQi.prime.dvd_of_dvd_pow hdvd))]
  · exact (hex ⟨P, hPm, hPi, k, hk, rfl⟩).elim

/-- If `f` is not a prime power, `polyVonMangoldt f = 0`. -/
theorem polyVonMangoldt_eq_zero_of_not_prime_pow {Fq : Type*} [Field Fq] {f : MonicPoly Fq}
    (h : ¬ ∃ P : Fq[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f.1 = P ^ k) :
    polyVonMangoldt f = 0 := by
  classical rw [polyVonMangoldt_def]; split_ifs; rfl

/-- `polyVonMangoldt` is a factorization function. -/
theorem isFactorizationFunction_polyVonMangoldt {Fq : Type*} [Field Fq] :
    IsFactorizationFunction (polyVonMangoldt (Fq := Fq)) := by
  intro f g hfg
  by_cases hlen : (polyFactType f).length = 1
  · have hlen_g : (polyFactType g).length = 1 := hfg ▸ hlen
    obtain ⟨P₁, hP₁m, hP₁i, k₁, hk₁, hf1⟩ := (length_polyFactType_eq_one_iff f).mp hlen
    obtain ⟨P₂, hP₂m, hP₂i, k₂, hk₂, hg1⟩ := (length_polyFactType_eq_one_iff g).mp hlen_g
    have hf' : f = ⟨P₁ ^ k₁, hP₁m.pow k₁⟩ := MonicPoly.ext hf1
    have hg' : g = ⟨P₂ ^ k₂, hP₂m.pow k₂⟩ := MonicPoly.ext hg1
    have hent := congrArg ExtFactType.entries hfg
    rw [hf', hg', polyFactType_pow_irreducible hP₁m hP₁i hk₁,
      polyFactType_pow_irreducible hP₂m hP₂i hk₂, Multiset.singleton_inj, Prod.mk.injEq] at hent
    rw [hf', hg', polyVonMangoldt_pow_irreducible hP₁m hP₁i hk₁,
      polyVonMangoldt_pow_irreducible hP₂m hP₂i hk₂, hent.1]
  · have hlen_g : ¬ (polyFactType g).length = 1 := fun hg ↦ hlen (by rw [hfg, hg])
    rw [length_polyFactType_eq_one_iff] at hlen hlen_g
    rw [polyVonMangoldt_eq_zero_of_not_prime_pow hlen,
      polyVonMangoldt_eq_zero_of_not_prime_pow hlen_g]

/-- The polynomial Möbius function `μ(f)`: `(-1) ^ k` if `f` is squarefree with `k` distinct
monic irreducible factors, and `0` otherwise. -/
noncomputable def polyMoebius {Fq : Type*} [Field Fq] (f : MonicPoly Fq) : ℂ := by
  classical exact if Squarefree f.1 then (-1 : ℂ) ^ (polyFactType f).length else 0

/-- Definitional unfolding of `polyMoebius`. -/
theorem polyMoebius_def {Fq : Type*} [Field Fq] (f : MonicPoly Fq) [Decidable (Squarefree f.1)] :
    polyMoebius f = if Squarefree f.1 then (-1 : ℂ) ^ (polyFactType f).length else 0 := by
  unfold polyMoebius; split_ifs <;> rfl

private theorem squarefree_iff_forall_snd_eq_one {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    Squarefree f.1 ↔ ∀ p ∈ (polyFactType f).entries, p.2 = 1 := by
  classical
  rw [squarefree_iff_nodup_normalizedFactors f.2.ne_zero, Multiset.nodup_iff_count_le_one,
    polyFactType_def]
  refine ⟨fun h p hp ↦ ?_, fun h P ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hp
    exact le_antisymm (h P) (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP))
  · by_cases hP : P ∈ normalizedFactors f.1
    · exact (h (P.natDegree, (normalizedFactors f.1).count P)
        (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr hP))).le
    · rw [Multiset.count_eq_zero.mpr hP]; exact zero_le_one

/-- `polyMoebius 1 = 1`. -/
@[simp, grind =] theorem polyMoebius_one {Fq : Type*} [Field Fq] :
    polyMoebius (1 : MonicPoly Fq) = 1 := by
  classical
  rw [polyMoebius_def, MonicPoly.coe_one]
  split_ifs with h
  · simp
  · exact (h squarefree_one).elim

/-- On a monic irreducible polynomial `P`, `polyMoebius ⟨P, hPm⟩ = -1`. -/
theorem polyMoebius_irreducible {Fq : Type*} [Field Fq] {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : polyMoebius ⟨P, hPm⟩ = -1 := by
  classical
  have h1 : (⟨P, hPm⟩ : MonicPoly Fq) = ⟨P ^ 1, hPm.pow 1⟩ := MonicPoly.ext (pow_one P).symm
  rw [polyMoebius_def]; split_ifs with h
  · rw [h1, ExtFactType.length_def, polyFactType_pow_irreducible hPm hPi le_rfl,
      Multiset.card_singleton, pow_one]
  · exact (h hPi.squarefree).elim

/-- If `f` is not squarefree, `polyMoebius f = 0`. -/
theorem polyMoebius_eq_zero_of_not_squarefree {Fq : Type*} [Field Fq] {f : MonicPoly Fq}
    (h : ¬ Squarefree f.1) : polyMoebius f = 0 := by
  classical rw [polyMoebius_def]; split_ifs; rfl

/-- On a product of distinct monic irreducibles `S`, `polyMoebius f = (-1) ^ S.card`. -/
theorem polyMoebius_eq_neg_one_pow_of_prod_irreducibles {Fq : Type*} [Field Fq]
    {S : Finset Fq[X]} (hSm : ∀ P ∈ S, P.Monic) (hSi : ∀ P ∈ S, Irreducible P)
    {f : MonicPoly Fq} (hf : f.1 = ∏ P ∈ S, P) : polyMoebius f = (-1 : ℂ) ^ S.card := by
  classical
  have hprod := Polynomial.monic_squarefree_normalizedFactors_prod (s := S.val) hSm hSi
    (Finset.nodup S)
  rw [Finset.prod_val] at hprod
  have hprod' : (∏ P ∈ S, P).Monic ∧ Squarefree (∏ P ∈ S, P) ∧
      normalizedFactors (∏ P ∈ S, P) = S.val := by simpa using hprod
  have hlen : (polyFactType f).length = S.card := by
    rw [ExtFactType.length_def, polyFactType_def, hf, hprod'.2.2, Multiset.card_map,
      Multiset.toFinset_val, Finset.dedup_eq_self, Finset.card_val]
  rw [polyMoebius_def, hf]; split_ifs with h
  · rw [hlen]
  · exact (h hprod'.2.1).elim

/-- Coprime multiplicativity of `polyMoebius`. -/
theorem polyMoebius_mul_of_isCoprime {Fq : Type*} [Field Fq] {f g : MonicPoly Fq}
    (hfg : IsCoprime f.1 g.1) : polyMoebius (f * g) = polyMoebius f * polyMoebius g := by
  classical
  rw [polyMoebius_def, polyMoebius_def, polyMoebius_def, MonicPoly.coe_mul,
    squarefree_mul_iff, polyFactType_mul_of_isCoprime hfg, ExtFactType.length_add]
  have hrel : IsRelPrime f.1 g.1 := isRelPrime_iff_isCoprime.mpr hfg
  by_cases hf : Squarefree f.1 <;> by_cases hg : Squarefree g.1 <;> simp [hf, hg, hrel, pow_add]

/-- `polyMoebius` is a factorization function. -/
theorem isFactorizationFunction_polyMoebius {Fq : Type*} [Field Fq] :
    IsFactorizationFunction (polyMoebius (Fq := Fq)) := by
  classical
  intro f g hfg
  have hsq : Squarefree f.1 ↔ Squarefree g.1 := by
    rw [squarefree_iff_forall_snd_eq_one, squarefree_iff_forall_snd_eq_one, hfg]
  rw [polyMoebius_def, polyMoebius_def, hfg, hsq]

/-- Indicator function `μ²(f)` of squarefree monic polynomials. -/
noncomputable def polySquarefreeInd {Fq : Type*} [Field Fq] (f : MonicPoly Fq) : ℂ := by
  classical exact if Squarefree f.1 then 1 else 0

/-- Definitional unfolding of `polySquarefreeInd`. -/
theorem polySquarefreeInd_def {Fq : Type*} [Field Fq] (f : MonicPoly Fq)
    [Decidable (Squarefree f.1)] :
    polySquarefreeInd f = if Squarefree f.1 then 1 else 0 := by
  unfold polySquarefreeInd; split_ifs <;> rfl

/-- `polyMoebius f ^ 2 = polySquarefreeInd f` for every monic polynomial `f`. -/
theorem polyMoebius_sq {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    polyMoebius f ^ 2 = polySquarefreeInd f := by
  classical rw [polyMoebius_def, polySquarefreeInd_def]
  split_ifs
  · rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · simp

/-- `polySquarefreeInd` is a factorization function. -/
theorem isFactorizationFunction_polySquarefreeInd {Fq : Type*} [Field Fq] :
    IsFactorizationFunction (polySquarefreeInd (Fq := Fq)) := fun f g hfg ↦ by
  rw [← polyMoebius_sq, ← polyMoebius_sq, isFactorizationFunction_polyMoebius f g hfg]

/-- The complex-valued divisor-count function `d_2(f) = τ(f)` on monic polynomials. -/
noncomputable def polyDivisorCountFunc {Fq : Type*} [Field Fq] (f : MonicPoly Fq) : ℂ :=
  (Polynomial.polyDivisorCount f.1 : ℂ)

/-- Definitional unfolding of `polyDivisorCountFunc`. -/
theorem polyDivisorCountFunc_def {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    polyDivisorCountFunc f = (Polynomial.polyDivisorCount f.1 : ℂ) := by
  unfold polyDivisorCountFunc; rfl

/-- `Polynomial.polyDivisorCount f.1` equals the product of `p.2 + 1` over
`(polyFactType f).entries`. -/
theorem polyDivisorCount_eq_multiset_prod {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    Polynomial.polyDivisorCount f.1 = ((polyFactType f).entries.map fun p ↦ p.2 + 1).prod := by
  classical
  set s := normalizedFactors f.1
  have hprod_eq : f.1 = ∏ P ∈ s.toFinset, P ^ s.count P := by
    rw [← Finset.prod_multiset_count, prod_normalizedFactors_monic]
  have hdiv_prod : ∀ T : Finset Fq[X], T ⊆ s.toFinset →
      Polynomial.polyDivisorCount (∏ P ∈ T, P ^ s.count P) = ∏ P ∈ T, (s.count P + 1) := by
    intro T hT; induction T using Finset.induction_on with
    | empty => simp
    | @insert P T hPT ih =>
      have hPm := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp
        (Multiset.mem_toFinset.mp (hT (Finset.mem_insert_self P T)))
      have hcop : IsCoprime (P ^ s.count P) (∏ Q ∈ T, Q ^ s.count Q) :=
        IsCoprime.prod_right fun Q hQT ↦ by
          have hQm := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp
            (Multiset.mem_toFinset.mp (hT (Finset.mem_insert_of_mem hQT)))
          have hne : P ≠ Q := fun h ↦ hPT (h ▸ hQT)
          exact ((Ideal.isCoprime_span_singleton_iff P Q).mp <|
            Ideal.isCoprime_iff_sup_eq.mpr <| Ideal.IsMaximal.coprime_of_ne
              (PrincipalIdealRing.isMaximal_of_irreducible hPm.1)
              (PrincipalIdealRing.isMaximal_of_irreducible hQm.1) fun heq ↦
                hne (Polynomial.eq_of_monic_of_associated hPm.2.1 hQm.2.1
                  (Ideal.span_singleton_eq_span_singleton.mp heq))).pow
      rw [Finset.prod_insert hPT, Finset.prod_insert hPT,
        Polynomial.polyDivisorCount_mul_of_isCoprime hcop,
        Polynomial.polyDivisorCount_prime_pow hPm.1 _,
        ih (Finset.Subset.trans (Finset.subset_insert P T) hT)]
  rw [hprod_eq, hdiv_prod s.toFinset Finset.Subset.rfl, Finset.prod_eq_multiset_prod,
    polyFactType_def, Multiset.map_map]; rfl

/-- `polyDivisorCountFunc f` equals the product of `(p.2 + 1 : ℂ)` over
`(polyFactType f).entries`. -/
theorem polyDivisorCountFunc_eq_prod {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    polyDivisorCountFunc f = ((polyFactType f).entries.map fun p ↦ (p.2 + 1 : ℂ)).prod := by
  rw [polyDivisorCountFunc_def, polyDivisorCount_eq_multiset_prod, Nat.cast_multiset_prod,
    Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun p _ ↦ by simp)

/-- `polyDivisorCountFunc` is a factorization function. -/
theorem isFactorizationFunction_polyDivisorCountFunc {Fq : Type*} [Field Fq] :
    IsFactorizationFunction (polyDivisorCountFunc (Fq := Fq)) := fun f g hfg ↦ by
  rw [polyDivisorCountFunc_eq_prod, polyDivisorCountFunc_eq_prod, hfg]

/-- Indicator `α_d(f)` equal to `1` if `f` has a monic divisor of degree `d`, and `0` otherwise.
-/
noncomputable def hasDivisorOfDegInd {Fq : Type*} [Field Fq] (d : ℕ) (f : MonicPoly Fq) : ℂ := by
  classical exact if ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d then 1 else 0

/-- Definitional unfolding of `hasDivisorOfDegInd`. -/
theorem hasDivisorOfDegInd_def {Fq : Type*} [Field Fq] (d : ℕ) (f : MonicPoly Fq)
    [Decidable (∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d)] :
    hasDivisorOfDegInd d f = if ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d then 1 else 0 := by
  unfold hasDivisorOfDegInd; split_ifs <;> rfl

/-- `hasDivisorOfDegInd d f = 1` iff `f` has a monic divisor of degree `d`. -/
theorem hasDivisorOfDegInd_eq_one_iff {Fq : Type*} [Field Fq] {d : ℕ} {f : MonicPoly Fq} :
    hasDivisorOfDegInd d f = 1 ↔ ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d := by
  classical rw [hasDivisorOfDegInd_def]; split_ifs with h <;> simp [h]

private theorem exists_monicPoly_dvd_iff_filter_nonempty {Fq : Type*} [Field Fq]
    (f : MonicPoly Fq) (d : ℕ) :
    (∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d) ↔
      ((Polynomial.monicDivisors f.1).filter fun h ↦ h.natDegree = d).Nonempty := by
  classical
  constructor
  · rintro ⟨g, hdvd, hdeg⟩
    exact ⟨g.1, Finset.mem_filter.mpr
      ⟨(Polynomial.mem_monicDivisors_of_ne_zero f.ne_zero).mpr ⟨g.2, MonicPoly.dvd_iff.mp hdvd⟩,
        hdeg⟩⟩
  · rintro ⟨h, hh⟩
    rw [Finset.mem_filter, Polynomial.mem_monicDivisors_of_ne_zero f.ne_zero] at hh
    exact ⟨⟨h, hh.1.1⟩, MonicPoly.dvd_iff.mpr hh.1.2, hh.2⟩

/-- `hasDivisorOfDegInd d` is a factorization function. -/
theorem isFactorizationFunction_hasDivisorOfDegInd {Fq : Type*} [Field Fq] (d : ℕ) :
    IsFactorizationFunction (hasDivisorOfDegInd (Fq := Fq) d) := by
  classical
  intro f g hfg
  have heq : (∃ h : MonicPoly Fq, h ∣ f ∧ h.1.natDegree = d) ↔
      (∃ h : MonicPoly Fq, h ∣ g ∧ h.1.natDegree = d) := by
    rw [exists_monicPoly_dvd_iff_filter_nonempty, exists_monicPoly_dvd_iff_filter_nonempty,
      ← Finset.card_pos, ← Finset.card_pos,
      card_monicDivisors_filter_natDegree_eq_of_polyFactType_eq hfg d]
  rw [hasDivisorOfDegInd_def, hasDivisorOfDegInd_def, heq]

/-- Count `H_q(n, d)` of monic polynomials of degree `n` over `Fq` having a monic divisor of
degree `d`. -/
noncomputable def countWithDivisorOfDeg (Fq : Type*) [Field Fq] [Finite Fq] (n d : ℕ) : ℕ := by
  classical
  exact ((monicOfDeg Fq n).filter fun f ↦ ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d).card

/-- Definitional unfolding of `countWithDivisorOfDeg`. -/
theorem countWithDivisorOfDeg_def (Fq : Type*) [Field Fq] [Finite Fq] (n d : ℕ)
    [DecidablePred (fun f : MonicPoly Fq ↦ ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d)] :
    countWithDivisorOfDeg Fq n d =
      ((monicOfDeg Fq n).filter fun f ↦ ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d).card := by
  unfold countWithDivisorOfDeg; congr 1; ext; simp

/-- `(countWithDivisorOfDeg Fq n d : ℂ)` equals the sum of `hasDivisorOfDegInd d` over
`monicOfDeg Fq n`. -/
theorem countWithDivisorOfDeg_eq_sum (Fq : Type*) [Field Fq] [Finite Fq] (n d : ℕ) :
    (countWithDivisorOfDeg Fq n d : ℂ) = ∑ f ∈ monicOfDeg Fq n, hasDivisorOfDegInd d f := by
  classical rw [countWithDivisorOfDeg_def]; simp_rw [hasDivisorOfDegInd_def]; rw [Finset.sum_boole]

/-- The function-field Hooley Delta function `Δ_q(f)`. -/
noncomputable def polyHooleyDelta {Fq : Type*} [Field Fq] (f : MonicPoly Fq) : ℂ := by
  classical
  exact (((Finset.range (f.1.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    fun i ↦ ((Polynomial.monicDivisors f.1).filter fun (g : Fq[X]) ↦
      g.natDegree = i).card : ℕ) : ℂ)

/-- Definitional unfolding of `polyHooleyDelta`. -/
theorem polyHooleyDelta_def {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    polyHooleyDelta f =
      (((Finset.range (f.1.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
        fun i ↦ ((Polynomial.monicDivisors f.1).filter fun (g : Fq[X]) ↦
          g.natDegree = i).card : ℕ) : ℂ) := by
  classical unfold polyHooleyDelta; rfl

/-- `polyHooleyDelta` is a factorization function. -/
theorem isFactorizationFunction_polyHooleyDelta {Fq : Type*} [Field Fq] :
    IsFactorizationFunction (polyHooleyDelta (Fq := Fq)) := by
  classical
  intro f g hfg
  have hdeg : f.1.natDegree = g.1.natDegree := by
    rw [← size_polyFactType f, ← size_polyFactType g, hfg]
  rw [polyHooleyDelta_def, polyHooleyDelta_def, hdeg]; congr 1
  exact Finset.sup'_congr _ rfl fun i _ ↦
    card_monicDivisors_filter_natDegree_eq_of_polyFactType_eq hfg i

/-- For every monic polynomial `f`, `1 ≤ (polyHooleyDelta f).re`. -/
theorem one_le_re_polyHooleyDelta {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    1 ≤ (polyHooleyDelta f).re := by
  classical rw [polyHooleyDelta_def, Complex.natCast_re]
  have h0 : 0 ∈ Finset.range (f.1.natDegree + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have h1 : 1 ∈ (Polynomial.monicDivisors f.1).filter fun (g : Fq[X]) ↦ g.natDegree = 0 :=
    Finset.mem_filter.mpr ⟨(Polynomial.mem_monicDivisors_of_ne_zero f.ne_zero).mpr
      ⟨Polynomial.monic_one, one_dvd _⟩, Polynomial.natDegree_one⟩
  exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, h1⟩)).trans (Finset.le_sup' (fun i ↦
    ((Polynomial.monicDivisors f.1).filter fun (g : Fq[X]) ↦ g.natDegree = i).card) h0)

/-- Pointwise upper bound `‖polyHooleyDelta f‖ ≤ Polynomial.polyDivisorCount f.1`. -/
theorem norm_polyHooleyDelta_le_polyDivisorCount {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    ‖polyHooleyDelta f‖ ≤ (Polynomial.polyDivisorCount f.1 : ℝ) := by
  classical rw [polyHooleyDelta_def, Complex.norm_natCast]
  exact_mod_cast Finset.sup'_le ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _ fun i _ ↦
    (Finset.card_filter_le _ _).trans (by rw [Polynomial.polyDivisorCount_def])

end FactorizationFunctions

/-! ### 5. Short Intervals, Arithmetic Progressions, Means, and Max-Norms -/

section ShortIntervalsAndProgressions

/-- Finiteness of the short interval `{f : Fq[X] | (f - f₀).degree ≤ h}`. -/
theorem finite_shortIntervalPoly {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : Fq[X]) (h : ℕ) :
    {f : Fq[X] | (f - f₀).degree ≤ (h : WithBot ℕ)}.Finite := by
  have hfin_lt : Finite (Polynomial.degreeLT Fq (h + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq (h + 1)).toEquiv.symm
  let ι : Polynomial.degreeLT Fq (h + 1) → Fq[X] := fun g ↦ f₀ + g.1
  refine (Set.finite_range ι).subset fun f hf ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hf
  have hlt : (f - f₀).degree < ((h + 1 : ℕ) : WithBot ℕ) := by
    rcases eq_or_ne (f - f₀) 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt hne).mp
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hf))
  exact ⟨⟨f - f₀, Polynomial.mem_degreeLT.mpr hlt⟩, by simp [ι]⟩

/-- The short interval around `f₀` of radius `h` in `Fq[X]`, with `deg (f - f₀) ≤ h`. -/
noncomputable def shortIntervalPoly {Fq : Type*} [Field Fq] [Finite Fq]
    (f₀ : Fq[X]) (h : ℕ) : Finset Fq[X] := by
  classical exact (finite_shortIntervalPoly f₀ h).toFinset

/-- Definitional unfolding of `shortIntervalPoly`. -/
theorem shortIntervalPoly_def {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : Fq[X]) (h : ℕ) :
    shortIntervalPoly f₀ h = (finite_shortIntervalPoly f₀ h).toFinset := by
  classical unfold shortIntervalPoly; convert rfl

/-- Membership in `shortIntervalPoly f₀ h` holds iff `(f - f₀).degree ≤ h`. -/
@[simp, grind =] theorem mem_shortIntervalPoly {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ f : Fq[X]} {h : ℕ} : f ∈ shortIntervalPoly f₀ h ↔ (f - f₀).degree ≤ (h : WithBot ℕ) := by
  classical rw [shortIntervalPoly, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Equivalent norm characterization of `shortIntervalPoly`: `polyNorm (f - f₀) ≤ Nat.card Fq ^ h`.
-/
theorem mem_shortIntervalPoly_iff_polyNorm_le {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ f : Fq[X]} {h : ℕ} :
    f ∈ shortIntervalPoly f₀ h ↔ Polynomial.polyNorm (f - f₀) ≤ Nat.card Fq ^ h := by
  rw [mem_shortIntervalPoly, ← Polynomial.natDegree_le_iff_degree_le]
  have hq : 1 < Nat.card Fq := Finite.one_lt_card
  by_cases hg : f - f₀ = 0
  · simp [hg]
  · rw [Polynomial.polyNorm_of_ne_zero hg, Nat.pow_le_pow_iff_right hq]

/-- Strict norm characterization: `polyNorm (f - f₀) < Nat.card Fq ^ (h + 1)`. -/
theorem mem_shortIntervalPoly_iff_polyNorm_lt {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ f : Fq[X]} {h : ℕ} :
    f ∈ shortIntervalPoly f₀ h ↔ Polynomial.polyNorm (f - f₀) < Nat.card Fq ^ (h + 1) := by
  rw [mem_shortIntervalPoly_iff_polyNorm_le]; have hq : 1 < Nat.card Fq := Finite.one_lt_card
  by_cases hg : f - f₀ = 0
  · simp [hg, pow_pos Nat.card_pos]
  · rw [Polynomial.polyNorm_of_ne_zero hg, Nat.pow_le_pow_iff_right hq,
      Nat.pow_lt_pow_iff_right hq, Nat.lt_succ_iff]

/-- Counterexample witness showing that for any `f₀ : Fq[X]` and `h : ℕ`, `f = f₀ + X ^ (h + 1)`
satisfies `polyNorm (f - f₀) = Nat.card Fq ^ (h + 1) ≤ Nat.card Fq ^ (h + 1)` while
`f ∉ shortIntervalPoly f₀ h` and `¬ (f - f₀).degree ≤ h`. -/
theorem not_polyNorm_le_succ_iff_degree_le (Fq : Type*) [Field Fq] [Finite Fq] (f₀ : Fq[X])
    (h : ℕ) :
    Polynomial.polyNorm ((f₀ + X ^ (h + 1)) - f₀) = Nat.card Fq ^ (h + 1) ∧
      Polynomial.polyNorm ((f₀ + X ^ (h + 1)) - f₀) ≤ Nat.card Fq ^ (h + 1) ∧
      f₀ + X ^ (h + 1) ∉ shortIntervalPoly f₀ h ∧
      ¬ ((f₀ + X ^ (h + 1)) - f₀).degree ≤ (h : WithBot ℕ) := by
  have hd : ¬ ((f₀ + X ^ (h + 1)) - f₀).degree ≤ (h : WithBot ℕ) := by
    rw [add_sub_cancel_left, ← Polynomial.natDegree_le_iff_degree_le, Polynomial.natDegree_X_pow]
    omega
  rw [mem_shortIntervalPoly, add_sub_cancel_left, (Polynomial.monic_X_pow (h + 1)).polyNorm,
    Polynomial.natDegree_X_pow]
  exact ⟨rfl, le_rfl, by rwa [add_sub_cancel_left] at hd, by rwa [add_sub_cancel_left] at hd⟩

/-- Every short interval `shortIntervalPoly f₀ h` has cardinality `Nat.card Fq ^ (h + 1)`. -/
@[simp, grind =] theorem card_shortIntervalPoly {Fq : Type*} [Field Fq] [Finite Fq]
    (f₀ : Fq[X]) (h : ℕ) : (shortIntervalPoly f₀ h).card = Nat.card Fq ^ (h + 1) := by
  have heq : {f : Fq[X] // f ∈ shortIntervalPoly f₀ h} ≃ (Fin (h + 1) → Fq) :=
    { toFun := fun f ↦ Polynomial.degreeLTEquiv Fq (h + 1) ⟨f.1 - f₀, by
        have hle := mem_shortIntervalPoly.mp f.2; apply Polynomial.mem_degreeLT.mpr
        rcases eq_or_ne (f.1 - f₀) 0 with h0 | hne
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · exact (Polynomial.natDegree_lt_iff_degree_lt hne).mp
            (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hle))⟩
      invFun := fun v ↦ ⟨f₀ + ((Polynomial.degreeLTEquiv Fq (h + 1)).symm v).1, by
        rw [mem_shortIntervalPoly, add_sub_cancel_left]
        have hlt := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv Fq (h + 1)).symm v).2
        rcases eq_or_ne (((Polynomial.degreeLTEquiv Fq (h + 1)).symm v).1) 0 with h0 | hne
        · rw [h0, Polynomial.degree_zero]; exact bot_le
        · exact Polynomial.degree_le_of_natDegree_le
            (Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt))⟩
      left_inv := fun f ↦ Subtype.ext <| by
        change f₀ + ((Polynomial.degreeLTEquiv Fq (h + 1)).symm
          (Polynomial.degreeLTEquiv Fq (h + 1) ⟨f.1 - f₀, _⟩)).1 = f.1
        rw [LinearEquiv.symm_apply_apply, add_sub_cancel]
      right_inv := fun v ↦ by
        apply (Polynomial.degreeLTEquiv Fq (h + 1)).symm.injective
        rw [LinearEquiv.symm_apply_apply]; ext1; exact add_sub_cancel_left f₀ _ }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq, Nat.card_fun,
    Nat.card_fin]

/-- Every short interval `shortIntervalPoly f₀ h` is nonempty. -/
theorem shortIntervalPoly_nonempty {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : Fq[X]) (h : ℕ) :
    (shortIntervalPoly f₀ h).Nonempty := ⟨f₀, mem_shortIntervalPoly.mpr (by simp)⟩

/-- The monic short interval around `f₀ : MonicPoly Fq` of radius `h`. -/
noncomputable def shortInterval {Fq : Type*} [Field Fq] [Finite Fq]
    (f₀ : MonicPoly Fq) (h : ℕ) : Finset (MonicPoly Fq) := by
  classical exact (shortIntervalPoly f₀.1 h).subtype (· ∈ Polynomial.monics Fq)

/-- Definitional unfolding of `shortInterval`. -/
theorem shortInterval_def {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : MonicPoly Fq) (h : ℕ)
    [DecidablePred (· ∈ Polynomial.monics Fq)] :
    shortInterval f₀ h = (shortIntervalPoly f₀.1 h).subtype (· ∈ Polynomial.monics Fq) := by
  unfold shortInterval; convert rfl

/-- Membership in `shortInterval f₀ h` holds iff `(f.1 - f₀.1).degree ≤ h`. -/
@[simp, grind =] theorem mem_shortInterval {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ f : MonicPoly Fq} {h : ℕ} :
    f ∈ shortInterval f₀ h ↔ (f.1 - f₀.1).degree ≤ (h : WithBot ℕ) := by
  classical rw [shortInterval, Finset.mem_subtype, mem_shortIntervalPoly]

private theorem monic_and_natDegree_of_mem_shortIntervalPoly {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ : MonicPoly Fq} {h : ℕ} (hh : h < f₀.1.natDegree) {g : Fq[X]}
    (hg : g ∈ shortIntervalPoly f₀.1 h) : g.Monic ∧ g.natDegree = f₀.1.natDegree := by
  have hdeg_lt : (g - f₀.1).degree < f₀.1.degree := by
    rw [Polynomial.degree_eq_natDegree f₀.ne_zero]
    rcases eq_or_ne (g - f₀.1) 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt hne).mp
        ((Polynomial.natDegree_le_of_degree_le (mem_shortIntervalPoly.mp hg)).trans_lt hh)
  have hg_eq : f₀.1 + (g - f₀.1) = g := add_sub_cancel f₀.1 g
  refine ⟨hg_eq ▸ f₀.2.add_of_left hdeg_lt, ?_⟩
  rw [← hg_eq, Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt)]

/-- When `h < f₀.1.natDegree`, every polynomial in `shortInterval f₀ h` has degree `f₀.1.natDegree`.
-/
theorem shortInterval_subset_monicOfDeg {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ : MonicPoly Fq} {h : ℕ} (hh : h < f₀.1.natDegree) :
    shortInterval f₀ h ⊆ monicOfDeg Fq f₀.1.natDegree := fun _ hf ↦ mem_monicOfDeg.mpr
  (monic_and_natDegree_of_mem_shortIntervalPoly hh (mem_shortIntervalPoly.mpr
    (mem_shortInterval.mp hf))).2

/-- When `h < f₀.1.natDegree`, coercing `shortInterval f₀ h` to `Fq[X]` gives
`shortIntervalPoly f₀.1 h`. -/
theorem image_val_shortInterval {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {f₀ : MonicPoly Fq} {h : ℕ} (hh : h < f₀.1.natDegree) :
    (shortInterval f₀ h).image Subtype.val = shortIntervalPoly f₀.1 h := by
  ext g; simp only [Finset.mem_image, mem_shortInterval, Subtype.exists, mem_shortIntervalPoly]
  exact ⟨fun ⟨_, _, hdeg, rfl⟩ ↦ hdeg, fun hdeg ↦
    ⟨g, (monic_and_natDegree_of_mem_shortIntervalPoly hh (mem_shortIntervalPoly.mpr hdeg)).1,
      hdeg, rfl⟩⟩

/-- When `h < f₀.1.natDegree`, `(shortInterval f₀ h).card = Nat.card Fq ^ (h + 1)`. -/
theorem card_shortInterval {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ : MonicPoly Fq} {h : ℕ} (hh : h < f₀.1.natDegree) :
    (shortInterval f₀ h).card = Nat.card Fq ^ (h + 1) := by
  classical rw [← card_shortIntervalPoly f₀.1 h, ← image_val_shortInterval hh,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- Every monic short interval `shortInterval f₀ h` is nonempty (containing `f₀`). -/
theorem shortInterval_nonempty {Fq : Type*} [Field Fq] [Finite Fq]
    (f₀ : MonicPoly Fq) (h : ℕ) : (shortInterval f₀ h).Nonempty :=
  ⟨f₀, mem_shortInterval.mpr (by simp)⟩

/-- The finite set `M_{n; M}` of monic polynomials of degree `n` coprime to `M`. -/
noncomputable def monicCoprimePolys (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) (M : Fq[X]) : Finset (MonicPoly Fq) := by
  classical exact (monicOfDeg Fq n).filter fun f ↦ IsCoprime f.1 M

/-- Definitional unfolding of `monicCoprimePolys`. -/
theorem monicCoprimePolys_def (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (M : Fq[X])
    [DecidablePred (fun f : MonicPoly Fq ↦ IsCoprime f.1 M)] :
    monicCoprimePolys Fq n M = (monicOfDeg Fq n).filter fun f ↦ IsCoprime f.1 M := by
  unfold monicCoprimePolys; convert rfl

/-- Membership in `monicCoprimePolys Fq n M`. -/
@[simp, grind =] theorem mem_monicCoprimePolys {Fq : Type*} [Field Fq] [Finite Fq]
    {n : ℕ} {M : Fq[X]} {f : MonicPoly Fq} :
    f ∈ monicCoprimePolys Fq n M ↔ f.1.natDegree = n ∧ IsCoprime f.1 M := by
  classical rw [monicCoprimePolys, Finset.mem_filter, mem_monicOfDeg]

/-- `monicCoprimePolys Fq n M ⊆ monicOfDeg Fq n`. -/
theorem monicCoprimePolys_subset_monicOfDeg (Fq : Type*) [Field Fq] [Finite Fq]
    (n : ℕ) (M : Fq[X]) : monicCoprimePolys Fq n M ⊆ monicOfDeg Fq n := by
  classical exact Finset.filter_subset _ _

private theorem isCoprime_add_mul_left_iff {R : Type*} [CommRing R] (a b c : R) :
    IsCoprime (c * b + a) c ↔ IsCoprime c a :=
  ⟨fun ⟨u, v, huv⟩ ↦ ⟨u * b + v, u, by linear_combination huv⟩,
   fun ⟨u, v, huv⟩ ↦ ⟨v, u - v * b, by linear_combination huv⟩⟩

private theorem isCoprime_of_associated_right {R : Type*} [CommRing R] {a b c : R}
    (hbc : Associated b c) : IsCoprime a b ↔ IsCoprime a c := by
  obtain ⟨u, rfl⟩ := hbc
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨x, y * ↑u⁻¹, by
      calc x * a + y * ↑u⁻¹ * (b * ↑u) = x * a + y * b * (↑u⁻¹ * ↑u) := by ring
        _ = 1 := by rw [Units.inv_mul, mul_one]; exact h⟩,
    fun ⟨x, y, h⟩ ↦ ⟨x, y * ↑u, by linear_combination h⟩⟩

/-- Cardinality of `monicCoprimePolys Fq n M` when `M ≠ 0` and `M.natDegree ≤ n`. -/
theorem card_monicCoprimePolys {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ} {M : Fq[X]}
    (hM : M ≠ 0) (hle : M.natDegree ≤ n) :
    (monicCoprimePolys Fq n M).card =
      Nat.card Fq ^ (n - M.natDegree) * Polynomial.polyTotient M := by
  classical
  have hlc : M.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hM
  let M₀ : Fq[X] := Polynomial.C M.leadingCoeff⁻¹ * M
  have hM₀m : M₀.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hassoc : Associated M M₀ :=
    (associated_unit_mul_left M _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map Polynomial.C)).symm
  have hM₀_deg : M₀.degree = M.degree := (Polynomial.degree_eq_degree_of_associated hassoc).symm
  have hM₀_nat : M₀.natDegree = M.natDegree := Polynomial.natDegree_eq_of_degree_eq hM₀_deg
  have hcop_iff : ∀ f : Fq[X], IsCoprime f M ↔ IsCoprime f M₀ := fun f ↦
    isCoprime_of_associated_right hassoc
  let e : {f : MonicPoly Fq // f ∈ monicCoprimePolys Fq n M} ≃
      {Q : MonicPoly Fq // Q ∈ monicOfDeg Fq (n - M.natDegree)} ×
        {R : Fq[X] // R.degree < M.degree ∧ IsCoprime M R} :=
    { toFun := fun f ↦ by
        have hf_deg : f.1.1.natDegree = n := (mem_monicCoprimePolys.mp f.2).1
        have hf_cop : IsCoprime f.1.1 M := (mem_monicCoprimePolys.mp f.2).2
        let Q := f.1.1 /ₘ M₀; let R := f.1.1 %ₘ M₀
        have hdiv : R + M₀ * Q = f.1.1 := Polynomial.modByMonic_add_div f.1.1 M₀
        have hR_deg : R.degree < M.degree := hM₀_deg ▸ Polynomial.degree_modByMonic_lt f.1.1 hM₀m
        have hR_lt_f : R.degree < f.1.1.degree := by
          rw [Polynomial.degree_eq_natDegree f.1.ne_zero, hf_deg]
          rcases eq_or_ne R 0 with hR0 | hR0
          · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · exact (Polynomial.natDegree_lt_iff_degree_lt hR0).mp
              (((Polynomial.natDegree_lt_iff_degree_lt hR0).mpr
                (by rwa [← Polynomial.degree_eq_natDegree hM])).trans_le hle)
        have hMQ_eq : M₀ * Q = f.1.1 - R := eq_sub_of_add_eq' hdiv
        have hQm : Q.Monic := hM₀m.of_mul_monic_left (hMQ_eq ▸ f.1.2.sub_of_left hR_lt_f)
        have hMQ_deg : (M₀ * Q).natDegree = n := by
          rw [hMQ_eq, Polynomial.natDegree_eq_of_degree_eq
            (Polynomial.degree_sub_eq_left_of_degree_lt hR_lt_f), hf_deg]
        have hQ_deg : Q.natDegree = n - M.natDegree := by
          rw [hM₀m.natDegree_mul hQm, hM₀_nat] at hMQ_deg; omega
        have hR_cop : IsCoprime M R := by
          have h1 : IsCoprime (M₀ * Q + R) M₀ := by
            rw [add_comm, hdiv]; exact (hcop_iff f.1.1).mp hf_cop
          rw [isCoprime_add_mul_left_iff] at h1; exact ((hcop_iff R).mpr h1.symm).symm
        exact (⟨⟨Q, hQm⟩, mem_monicOfDeg.mpr hQ_deg⟩, ⟨R, hR_deg, hR_cop⟩)
      invFun := fun p ↦ by
        let Q := p.1.1; let R := p.2.1
        have hQ_deg : Q.1.natDegree = n - M.natDegree := mem_monicOfDeg.mp p.1.2
        have hMQ_m : (M₀ * Q.1).Monic := hM₀m.mul Q.2
        have hMQ_deg : (M₀ * Q.1).natDegree = n := by
          rw [hM₀m.natDegree_mul Q.2, hM₀_nat, hQ_deg]; omega
        have hR_lt' : R.degree < (M.natDegree : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree hM]; exact p.2.2.1
        have hR_lt : R.degree < (M₀ * Q.1).degree := by
          rw [Polynomial.degree_eq_natDegree hMQ_m.ne_zero, hMQ_deg]
          rcases eq_or_ne R 0 with hR0 | hR0
          · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · exact (Polynomial.natDegree_lt_iff_degree_lt hR0).mp
              (((Polynomial.natDegree_lt_iff_degree_lt hR0).mpr hR_lt').trans_le hle)
        let f : Fq[X] := M₀ * Q.1 + R
        have hf_deg : f.natDegree = n := by
          rw [← hMQ_deg]; exact Polynomial.natDegree_eq_of_degree_eq
            (Polynomial.degree_add_eq_left_of_degree_lt hR_lt)
        have hf_cop : IsCoprime f M := by
          rw [hcop_iff]; exact (isCoprime_add_mul_left_iff R Q.1 M₀).mpr
            ((hcop_iff R).mp p.2.2.2.symm).symm
        exact ⟨⟨f, hMQ_m.add_of_left hR_lt⟩, mem_monicCoprimePolys.mpr ⟨hf_deg, hf_cop⟩⟩
      left_inv := fun f ↦ Subtype.ext (MonicPoly.ext (by
        dsimp; rw [add_comm, Polynomial.modByMonic_add_div]))
      right_inv := fun p ↦ by
        rcases p with ⟨⟨Q, hQ⟩, ⟨R, hR⟩⟩
        have huniq := Polynomial.div_modByMonic_unique Q.1 R hM₀m
          ⟨add_comm _ _, hM₀_deg ▸ hR.1⟩
        exact Prod.ext (Subtype.ext (MonicPoly.ext huniq.1)) (Subtype.ext huniq.2) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_coe, card_monicOfDeg,
    Polynomial.polyTotient_eq_card_degree_lt_coprime hM]; rfl

/-- When `M ≠ 0` and `M.natDegree ≤ n`, `monicCoprimePolys Fq n M` is nonempty. -/
theorem monicCoprimePolys_nonempty {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ} {M : Fq[X]}
    (hM : M ≠ 0) (hle : M.natDegree ≤ n) : (monicCoprimePolys Fq n M).Nonempty := by
  rw [← Finset.card_pos, card_monicCoprimePolys hM hle]
  have hfin : Finite (Fq[X] ⧸ Ideal.span {M}) :=
    Nat.finite_of_card_ne_zero <| by
      rw [Polynomial.natCard_quotient_span_eq_polyNorm hM]
      exact (Polynomial.polyNorm_pos_iff.mpr hM).ne'
  have hfin_u : Finite (Fq[X] ⧸ Ideal.span {M})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  have hne : Nonempty (Fq[X] ⧸ Ideal.span {M})ˣ := ⟨1⟩
  have htot : 0 < Polynomial.polyTotient M := by
    rw [Polynomial.polyTotient_of_ne_zero hM]; exact Nat.card_pos
  exact Nat.mul_pos (pow_pos Nat.card_pos _) htot

/-- The arithmetic progression `AP(f₀, M)` of monic polynomials of degree `deg f₀` congruent to
`f₀` modulo `M`. -/
noncomputable def arithProg {Fq : Type*} [Field Fq] [Finite Fq]
    (f₀ : MonicPoly Fq) (M : Fq[X]) : Finset (MonicPoly Fq) := by
  classical exact (monicOfDeg Fq f₀.1.natDegree).filter fun f ↦ M ∣ (f.1 - f₀.1)

/-- Definitional unfolding of `arithProg`. -/
theorem arithProg_def {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : MonicPoly Fq) (M : Fq[X])
    [DecidablePred (fun f : MonicPoly Fq ↦ M ∣ (f.1 - f₀.1))] :
    arithProg f₀ M = (monicOfDeg Fq f₀.1.natDegree).filter fun f ↦ M ∣ (f.1 - f₀.1) := by
  unfold arithProg; convert rfl

/-- Membership in `arithProg f₀ M`. -/
@[simp, grind =] theorem mem_arithProg {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ f : MonicPoly Fq} {M : Fq[X]} :
    f ∈ arithProg f₀ M ↔ f.1.natDegree = f₀.1.natDegree ∧ M ∣ (f.1 - f₀.1) := by
  classical rw [arithProg, Finset.mem_filter, mem_monicOfDeg]

/-- `f₀` belongs to `arithProg f₀ M`. -/
theorem self_mem_arithProg {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : MonicPoly Fq) (M : Fq[X]) :
    f₀ ∈ arithProg f₀ M := mem_arithProg.mpr ⟨rfl, by simp⟩

/-- Every arithmetic progression `arithProg f₀ M` is nonempty. -/
theorem arithProg_nonempty {Fq : Type*} [Field Fq] [Finite Fq] (f₀ : MonicPoly Fq) (M : Fq[X]) :
    (arithProg f₀ M).Nonempty := ⟨f₀, self_mem_arithProg f₀ M⟩

/-- `arithProg f₀ M ⊆ monicOfDeg Fq f₀.1.natDegree`. -/
theorem arithProg_subset_monicOfDeg {Fq : Type*} [Field Fq] [Finite Fq]
    (f₀ : MonicPoly Fq) (M : Fq[X]) : arithProg f₀ M ⊆ monicOfDeg Fq f₀.1.natDegree := by
  classical exact Finset.filter_subset _ _

/-- When `IsCoprime f₀.1 M`, every element of `arithProg f₀ M` is coprime to `M`. -/
theorem arithProg_subset_monicCoprimePolys {Fq : Type*} [Field Fq] [Finite Fq]
    {f₀ : MonicPoly Fq} {M : Fq[X]} (hcop : IsCoprime f₀.1 M) :
    arithProg f₀ M ⊆ monicCoprimePolys Fq f₀.1.natDegree M := fun _ hf ↦ by
  obtain ⟨hdeg, Q, hQ⟩ := mem_arithProg.mp hf
  refine mem_monicCoprimePolys.mpr ⟨hdeg, ?_⟩
  rw [eq_add_of_sub_eq hQ]; obtain ⟨u, v, huv⟩ := hcop
  exact ⟨u, v - u * Q, by linear_combination huv⟩

private theorem degree_sub_lt_of_monic_of_natDegree_eq {Fq : Type*} [Field Fq]
    {f g : MonicPoly Fq} (hdeg : f.1.natDegree = g.1.natDegree) :
    (f.1 - g.1).degree < (g.1.natDegree : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · rw [Polynomial.coeff_natDegree, g.2.leadingCoeff, ← hdeg, Polynomial.coeff_natDegree,
      f.2.leadingCoeff, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_self]

/-- Cardinality of `arithProg f₀ M`: for nonzero `M` with `M.natDegree ≤ f₀.1.natDegree`,
`(arithProg f₀ M).card = Nat.card Fq ^ (f₀.1.natDegree - M.natDegree)`. -/
theorem card_arithProg {Fq : Type*} [Field Fq] [Finite Fq] {f₀ : MonicPoly Fq} {M : Fq[X]}
    (hM : M ≠ 0) (hle : M.natDegree ≤ f₀.1.natDegree) :
    (arithProg f₀ M).card = Nat.card Fq ^ (f₀.1.natDegree - M.natDegree) := by
  classical set n := f₀.1.natDegree
  let e : {f : MonicPoly Fq // f ∈ arithProg f₀ M} ≃
      Polynomial.degreeLT Fq (n - M.natDegree) :=
    { toFun := fun f ↦ by
        have hmem := mem_arithProg.mp f.2
        let Q := hmem.2.choose; have hQ : f.1.1 - f₀.1 = M * Q := hmem.2.choose_spec
        have hlt_sub : (f.1.1 - f₀.1).degree < (n : WithBot ℕ) :=
          degree_sub_lt_of_monic_of_natDegree_eq hmem.1
        rw [hQ] at hlt_sub; refine ⟨Q, Polynomial.mem_degreeLT.mpr ?_⟩
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hMQ0 : M * Q ≠ 0 := mul_ne_zero hM hQ0
          have hlt' : M.natDegree + Q.natDegree < n := by
            rw [← Polynomial.natDegree_mul hM hQ0]
            exact (Polynomial.natDegree_lt_iff_degree_lt hMQ0).mpr hlt_sub
          exact (Polynomial.natDegree_lt_iff_degree_lt hQ0).mp (by omega)
      invFun := fun Q ↦ by
        have hQ_lt := Polynomial.mem_degreeLT.mp Q.2
        have hMQ_lt : (M * Q.1).degree < f₀.1.degree := by
          rw [Polynomial.degree_eq_natDegree f₀.ne_zero]
          by_cases hQ0 : Q.1 = 0
          · rw [hQ0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hQ' : Q.1.natDegree < n - M.natDegree :=
              (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr hQ_lt
            exact (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hM hQ0)).mp (by
              rw [Polynomial.natDegree_mul hM hQ0]; omega)
        let f : Fq[X] := f₀.1 + M * Q.1
        have hdeg : f.natDegree = n := Polynomial.natDegree_eq_of_degree_eq
          (Polynomial.degree_add_eq_left_of_degree_lt hMQ_lt)
        exact ⟨⟨f, f₀.2.add_of_left hMQ_lt⟩,
          mem_arithProg.mpr ⟨hdeg, ⟨Q.1, add_sub_cancel_left f₀.1 (M * Q.1)⟩⟩⟩
      left_inv := fun f ↦ Subtype.ext (MonicPoly.ext (by
        dsimp; rw [← (mem_arithProg.mp f.2).2.choose_spec, add_sub_cancel]))
      right_inv := fun Q ↦ Subtype.ext (by
        dsimp; have hdvd : M ∣ (f₀.1 + M * Q.1 - f₀.1) := ⟨Q.1, add_sub_cancel_left f₀.1 _⟩
        exact mul_left_cancel₀ hM (hdvd.choose_spec.symm.trans (add_sub_cancel_left f₀.1 _))) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_congr (Polynomial.degreeLTEquiv Fq (n - M.natDegree)).toEquiv,
    Nat.card_fun, Nat.card_fin]

/-- The arithmetic mean `⟨α⟩_S = |S|⁻¹ * ∑ f ∈ S, α f` over a finite set `S`. -/
noncomputable def meanValue {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) : ℂ := (S.card : ℂ)⁻¹ * ∑ f ∈ S, α f

/-- Definitional unfolding of `meanValue`. -/
theorem meanValue_def {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) : meanValue S α = (S.card : ℂ)⁻¹ * ∑ f ∈ S, α f := by
  unfold meanValue; rfl

/-- The mean value over the empty set is `0`. -/
@[simp, grind =] theorem meanValue_empty {Fq : Type*} [Semiring Fq] (α : MonicPoly Fq → ℂ) :
    meanValue (∅ : Finset (MonicPoly Fq)) α = 0 := by simp [meanValue_def]

/-- The mean value of a constant function over a nonempty finite set equals that constant. -/
theorem meanValue_const {Fq : Type*} [Semiring Fq] {S : Finset (MonicPoly Fq)}
    (hS : S.Nonempty) (c : ℂ) : meanValue S (fun _ ↦ c) = c := by
  have hc : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  rw [meanValue_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Linearity of `meanValue` under addition. -/
theorem meanValue_add {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α β : MonicPoly Fq → ℂ) :
    meanValue S (fun f ↦ α f + β f) = meanValue S α + meanValue S β := by
  simp [meanValue_def, Finset.sum_add_distrib, mul_add]

/-- Linearity of `meanValue` under subtraction. -/
theorem meanValue_sub {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α β : MonicPoly Fq → ℂ) :
    meanValue S (fun f ↦ α f - β f) = meanValue S α - meanValue S β := by
  simp [meanValue_def, Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `meanValue` under scalar multiplication. -/
theorem meanValue_smul {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (c : ℂ) (α : MonicPoly Fq → ℂ) :
    meanValue S (fun f ↦ c * α f) = c * meanValue S α := by
  simp only [meanValue_def, ← Finset.mul_sum]; ring

/-- The maximum norm `max_{f ∈ S} ‖α f‖` over a finite set `S` (and `0` when `S` is empty). -/
noncomputable def maxNormOn {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) : ℝ := if h : S.Nonempty then S.sup' h (fun f ↦ ‖α f‖) else 0

/-- Definitional unfolding of `maxNormOn`. -/
theorem maxNormOn_def {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) :
    maxNormOn S α = if h : S.Nonempty then S.sup' h (fun f ↦ ‖α f‖) else 0 := by
  unfold maxNormOn; rfl

/-- The maximum norm over the empty set is `0`. -/
@[simp, grind =] theorem maxNormOn_empty {Fq : Type*} [Semiring Fq] (α : MonicPoly Fq → ℂ) :
    maxNormOn (∅ : Finset (MonicPoly Fq)) α = 0 := by simp [maxNormOn_def]

/-- `maxNormOn S α` is always nonnegative. -/
theorem maxNormOn_nonneg {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) : 0 ≤ maxNormOn S α := by
  rw [maxNormOn_def]; split_ifs with h
  · obtain ⟨f, hf⟩ := h; exact (norm_nonneg (α f)).trans (Finset.le_sup' (fun g ↦ ‖α g‖) hf)
  · exact le_rfl

/-- Pointwise bound: for every `f ∈ S`, `‖α f‖ ≤ maxNormOn S α`. -/
theorem norm_le_maxNormOn {Fq : Type*} [Semiring Fq] {S : Finset (MonicPoly Fq)}
    (α : MonicPoly Fq → ℂ) {f : MonicPoly Fq} (hf : f ∈ S) : ‖α f‖ ≤ maxNormOn S α := by
  rw [maxNormOn_def]; split_ifs with h
  · exact Finset.le_sup' (fun g ↦ ‖α g‖) hf
  · exact (h ⟨f, hf⟩).elim

/-- Monotonicity of `maxNormOn` under set inclusion. -/
theorem maxNormOn_mono {Fq : Type*} [Semiring Fq] {S₁ S₂ : Finset (MonicPoly Fq)}
    (hsub : S₁ ⊆ S₂) (α : MonicPoly Fq → ℂ) : maxNormOn S₁ α ≤ maxNormOn S₂ α := by
  rw [maxNormOn_def]; split_ifs with h1
  · exact Finset.sup'_le h1 _ fun f hf ↦ norm_le_maxNormOn α (hsub hf)
  · exact maxNormOn_nonneg S₂ α

/-- Upper-bound characterization of `maxNormOn` for nonempty `S`. -/
theorem maxNormOn_le_iff {Fq : Type*} [Semiring Fq] {S : Finset (MonicPoly Fq)}
    (hS : S.Nonempty) (α : MonicPoly Fq → ℂ) {C : ℝ} :
    maxNormOn S α ≤ C ↔ ∀ f ∈ S, ‖α f‖ ≤ C := by
  rw [maxNormOn_def]; split_ifs
  exact ⟨fun h' f hf ↦ (Finset.le_sup' (fun g ↦ ‖α g‖) hf).trans h',
    fun h' ↦ Finset.sup'_le hS _ h'⟩

/-- The norm of the mean value over `S` is at most `maxNormOn S α`. -/
theorem norm_meanValue_le_maxNormOn {Fq : Type*} [Semiring Fq] (S : Finset (MonicPoly Fq))
    (α : MonicPoly Fq → ℂ) : ‖meanValue S α‖ ≤ maxNormOn S α := by
  by_cases hS : S.Nonempty
  · rw [meanValue_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    have hsum : ‖∑ f ∈ S, α f‖ ≤ (S.card : ℝ) * maxNormOn S α :=
      (norm_sum_le S α).trans <| (Finset.sum_le_sum fun f hf ↦ norm_le_maxNormOn α hf).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    calc (S.card : ℝ)⁻¹ * ‖∑ f ∈ S, α f‖
      _ ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * maxNormOn S α) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
      _ = maxNormOn S α := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, meanValue_empty, maxNormOn_empty, norm_zero]

/-- The degree-`n` sum `S(n, α) = ∑ f ∈ monicOfDeg Fq n, α f`. -/
noncomputable def degreeSum (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ)
    (α : MonicPoly Fq → ℂ) : ℂ := ∑ f ∈ monicOfDeg Fq n, α f

/-- Definitional unfolding of `degreeSum`. -/
theorem degreeSum_def (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (α : MonicPoly Fq → ℂ) :
    degreeSum Fq n α = ∑ f ∈ monicOfDeg Fq n, α f := by unfold degreeSum; rfl

/-- Additivity of `degreeSum`. -/
theorem degreeSum_add (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (α β : MonicPoly Fq → ℂ) :
    degreeSum Fq n (fun f ↦ α f + β f) = degreeSum Fq n α + degreeSum Fq n β := by
  simp [degreeSum_def, Finset.sum_add_distrib]

/-- Subtractivity of `degreeSum`. -/
theorem degreeSum_sub (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (α β : MonicPoly Fq → ℂ) :
    degreeSum Fq n (fun f ↦ α f - β f) = degreeSum Fq n α - degreeSum Fq n β := by
  simp [degreeSum_def, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `degreeSum`. -/
theorem degreeSum_smul (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (c : ℂ)
    (α : MonicPoly Fq → ℂ) : degreeSum Fq n (fun f ↦ c * α f) = c * degreeSum Fq n α := by
  simp [degreeSum_def, Finset.mul_sum]

/-- Relation between `degreeSum` and `meanValue` on `monicOfDeg Fq n`. -/
theorem degreeSum_eq_card_mul_meanValue (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ)
    (α : MonicPoly Fq → ℂ) :
    degreeSum Fq n α = (Nat.card Fq : ℂ) ^ n * meanValue (monicOfDeg Fq n) α := by
  have hc : ((monicOfDeg Fq n).card : ℂ) ≠ 0 := by
    rw [card_monicOfDeg, Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [degreeSum_def, meanValue_def, ← mul_assoc, ← Nat.cast_pow, ← card_monicOfDeg Fq n,
    mul_inv_cancel₀ hc, one_mul]

/-- Bound on `‖degreeSum Fq n α‖` in terms of `maxNormOn (monicOfDeg Fq n) α`. -/
theorem norm_degreeSum_le (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (α : MonicPoly Fq → ℂ) :
    ‖degreeSum Fq n α‖ ≤ (Nat.card Fq : ℝ) ^ n * maxNormOn (monicOfDeg Fq n) α := by
  rw [degreeSum_def]
  exact (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun f hf ↦ norm_le_maxNormOn α hf).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_monicOfDeg, Nat.cast_pow])

end ShortIntervalsAndProgressions

end Papers.arxiv_1810_00483

end

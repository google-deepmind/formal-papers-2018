module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.VP

import Mathlib.Tactic.Ring

/-!
# Multi-r-ic Depth-Three, Depth-Four, ΠΣΠ, and ABP Circuit Models

This module defines the structured algebraic circuit and branching program models studied in
Sections 6–8 of Kayal, Saha, and Tavenas, *On the Size of Homogeneous and of Depth-Four Formulas
with Low Individual Degree* (`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`):

* `Papers.toc_v014a016.DepthThreeCircuit`: multi-`r`-ic `ΣΠΣ` circuits (Section 6).
* `Papers.toc_v014a016.DepthFourCircuit`: shared-gate multi-`r`-ic `ΣΠΣΠ` circuits and
  `Z`-support bounds (Definition 7.1, Sections 7–8).
* `Papers.toc_v014a016.PiSigmaPiCircuit`: multi-`r`-ic `ΠΣΠ` circuits (Theorems 1.9, 6.4, 7.8).
* `Papers.toc_v014a016.MultiRABP`: multi-`r`-ic algebraic branching programs (Theorem 1.6).

## Main results

* `Papers.toc_v014a016.DepthThreeCircuit.polynomial_restrict`,
  `Papers.toc_v014a016.DepthThreeCircuit.IsMultiR.restrict`: restrictions of `ΣΠΣ` circuits.
* `Papers.toc_v014a016.DepthFourCircuit.polynomial_ofDepthThree`,
  `Papers.toc_v014a016.DepthFourCircuit.zSupportAtMost_one_ofDepthThree`,
  `Papers.toc_v014a016.DepthFourCircuit.isMultiR_ofDepthThree`: embedding `ΣΠΣ` into
  `1`-supported `ΣΠΣΠ`.
* `Papers.toc_v014a016.DepthFourCircuit.polynomial_restrict01`,
  `Papers.toc_v014a016.DepthFourCircuit.IsMultiR.restrict01`: `0`/`1`/variable restrictions of
  `ΣΠΣΠ` circuits.
* `Papers.toc_v014a016.MultiRABP.pathSum_eq`: path-sum linear recurrence for ABPs.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

variable {K : Type*} {σ τ : Type*}

/-- An affine linear form `∑ v, coeffs v * X v + constTerm` over `K`. -/
@[ext] structure AffineForm (K σ : Type*) where
  /-- Linear coefficients of the variables. -/
  coeffs : σ → K
  /-- Constant term. -/
  constTerm : K

namespace AffineForm

/-- The polynomial represented by an affine form. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (ℓ : AffineForm K σ) :
    MvPolynomial σ K :=
  ∑ v, C (ℓ.coeffs v) * X v + C ℓ.constTerm

/-- Explicit expansion of an affine form's polynomial. -/
theorem polynomial_eq [CommSemiring K] [Fintype σ] (ℓ : AffineForm K σ) :
    ℓ.polynomial = ∑ v, C (ℓ.coeffs v) * X v + C ℓ.constTerm := by
  rw [polynomial]

/-- Formal degree of an affine form with respect to `v`: `1` if `coeffs v ≠ 0`, else `0`. -/
@[expose] noncomputable def formalDeg [Zero K] (ℓ : AffineForm K σ) (v : σ) : ℕ :=
  by classical exact if ℓ.coeffs v = 0 then 0 else 1

/-- Formal degree of an affine form is `0` when the coefficient of `v` vanishes. -/
theorem formalDeg_eq_zero [Zero K] {ℓ : AffineForm K σ} {v : σ} (h : ℓ.coeffs v = 0) :
    ℓ.formalDeg v = 0 := by
  classical rw [formalDeg, ite_eq_left h]

/-- Formal degree of an affine form is `1` when the coefficient of `v` is nonzero. -/
theorem formalDeg_eq_one [Zero K] {ℓ : AffineForm K σ} {v : σ} (h : ℓ.coeffs v ≠ 0) :
    ℓ.formalDeg v = 1 := by
  classical rw [formalDeg, ite_eq_right h]

/-- Decidable `if`-characterization of an affine form's formal degree. -/
theorem formalDeg_eq_ite [Zero K] (ℓ : AffineForm K σ) (v : σ) [Decidable (ℓ.coeffs v = 0)] :
    ℓ.formalDeg v = if ℓ.coeffs v = 0 then 0 else 1 := by
  classical rw [formalDeg]; split_ifs <;> rfl

/-- Partial derivative of an affine form with respect to `v` is the constant `C (coeffs v)`. -/
theorem pderiv_polynomial [CommSemiring K] [Fintype σ] (ℓ : AffineForm K σ) (v : σ) :
    pderiv v ℓ.polynomial = C (ℓ.coeffs v) := by
  classical
  rw [polynomial, map_add, map_sum, pderiv_C, add_zero]
  rw [Finset.sum_eq_single v]
  · simp [pderiv_X, smul_eq_mul]
  · intro b _ hb
    simp [pderiv_X, Pi.single_eq_of_ne hb, smul_eq_mul]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- An affine form whose coefficients on `Z` all vanish lies in `supported K Zᶜ`. -/
theorem polynomial_mem_supported_compl [CommSemiring K] [Fintype σ] {Z : Set σ}
    {ℓ : AffineForm K σ} (h : ∀ z ∈ Z, ℓ.coeffs z = 0) :
    ℓ.polynomial ∈ MvPolynomial.supported K Zᶜ := by
  rw [polynomial]
  refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun v _ ↦ ?_)
    (Subalgebra.algebraMap_mem _ _)
  by_cases hv : v ∈ Z
  · simp [h v hv]
  · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨v, hv, rfl⟩)

end AffineForm

/-- A single product term in a `ΣΠΣ` (depth-three) circuit. -/
structure DepthThreeTerm (K σ : Type*) where
  /-- Number of affine-form factors in the product. -/
  fanIn : ℕ
  /-- The affine-form factors. -/
  factors : Fin fanIn → AffineForm K σ

namespace DepthThreeTerm

/-- The polynomial computed by a depth-three product term. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (T : DepthThreeTerm K σ) :
    MvPolynomial σ K :=
  ∏ j, (T.factors j).polynomial

/-- Product expansion of a depth-three term's polynomial. -/
theorem polynomial_eq [CommSemiring K] [Fintype σ] (T : DepthThreeTerm K σ) :
    T.polynomial = ∏ j, (T.factors j).polynomial := by
  rw [polynomial]

/-- Formal degree of a depth-three product term with respect to variable `v`. -/
@[expose] noncomputable def formalDeg [Zero K] (T : DepthThreeTerm K σ) (v : σ) : ℕ :=
  ∑ j, (T.factors j).formalDeg v

/-- Sum expansion of a depth-three term's formal degree. -/
theorem formalDeg_eq [Zero K] (T : DepthThreeTerm K σ) (v : σ) :
    T.formalDeg v = ∑ j, (T.factors j).formalDeg v := by
  rw [formalDeg]

end DepthThreeTerm

/-- A depth-three `ΣΠΣ` arithmetic circuit over `K` in variables `σ`. -/
structure DepthThreeCircuit (K σ : Type*) where
  /-- Top addition gate fan-in (number of product terms). -/
  topFanIn : ℕ
  /-- Edge scalars on the top addition gate. -/
  outCoeff : Fin topFanIn → K
  /-- The product terms. -/
  terms : Fin topFanIn → DepthThreeTerm K σ

namespace DepthThreeCircuit

/-- The polynomial computed by a `ΣΠΣ` circuit. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (C : DepthThreeCircuit K σ) :
    MvPolynomial σ K :=
  ∑ i, MvPolynomial.C (C.outCoeff i) * (C.terms i).polynomial

/-- Sum expansion of a `ΣΠΣ` circuit's polynomial. -/
theorem polynomial_eq [CommSemiring K] [Fintype σ] (C : DepthThreeCircuit K σ) :
    C.polynomial = ∑ i, MvPolynomial.C (C.outCoeff i) * (C.terms i).polynomial := by
  rw [polynomial]

/-- Formal degree of a `ΣΠΣ` circuit with respect to variable `v`. -/
@[expose] noncomputable def formalDeg [Zero K] (C : DepthThreeCircuit K σ) (v : σ) : ℕ :=
  Finset.univ.sup fun i ↦ (C.terms i).formalDeg v

/-- Supremum expansion of a `ΣΠΣ` circuit's formal degree. -/
theorem formalDeg_eq [Zero K] (C : DepthThreeCircuit K σ) (v : σ) :
    C.formalDeg v = Finset.univ.sup fun i ↦ (C.terms i).formalDeg v := by
  rw [formalDeg]

/-- A `ΣΠΣ` circuit is multi-`r`-ic if every variable has formal degree at most `r`. -/
@[expose] def IsMultiR [Zero K] (r : ℕ) (C : DepthThreeCircuit K σ) : Prop :=
  ∀ v, C.formalDeg v ≤ r

/-- Edge-count size of a `ΣΠΣ` circuit (always at least `topFanIn`). -/
@[expose] noncomputable def size [Zero K] [Fintype σ] (C : DepthThreeCircuit K σ) : ℕ :=
  by classical exact C.topFanIn + ∑ i, ((C.terms i).fanIn +
    ∑ j, (Finset.univ.filter fun v ↦ ((C.terms i).factors j).coeffs v ≠ 0).card)

/-- Explicit edge-count formula for a `ΣΠΣ` circuit's size. -/
theorem size_eq [Zero K] [Fintype σ] (C : DepthThreeCircuit K σ)
    [∀ i j, DecidablePred fun v : σ ↦ ((C.terms i).factors j).coeffs v ≠ 0] :
    C.size = C.topFanIn + ∑ i, ((C.terms i).fanIn +
      ∑ j, (Finset.univ.filter fun v ↦ ((C.terms i).factors j).coeffs v ≠ 0).card) := by
  classical
  rw [size]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  ext v
  simp

/-- The top fan-in of a `ΣΠΣ` circuit is at most its size. -/
theorem topFanIn_le_size [Zero K] [Fintype σ] (C : DepthThreeCircuit K σ) :
    C.topFanIn ≤ C.size := by
  classical exact Nat.le_add_right _ _

/-- Restrict a `ΣΠΣ` circuit by substituting each variable with either a target variable or a
constant (`ρ : σ → τ ⊕ K`). -/
@[expose] noncomputable def restrict [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (C : DepthThreeCircuit K σ) : DepthThreeCircuit K τ where
  topFanIn := C.topFanIn
  outCoeff := C.outCoeff
  terms i :=
    { fanIn := (C.terms i).fanIn
      factors := fun j ↦
        let ℓ := (C.terms i).factors j
        { coeffs := fun t ↦
            ∑ v, match ρ v with | Sum.inl u => if u = t then ℓ.coeffs v else 0 | Sum.inr _ => 0
          constTerm := ℓ.constTerm +
            ∑ v, match ρ v with | Sum.inr a => ℓ.coeffs v * a | _ => 0 } }

/-- Restricting a `ΣΠΣ` circuit preserves its top fan-in. -/
theorem topFanIn_restrict [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (C : DepthThreeCircuit K σ) :
    (C.restrict ρ).topFanIn = C.topFanIn := rfl

/-- Restricting a `ΣΠΣ` circuit computes the projected polynomial. -/
theorem polynomial_restrict [CommSemiring K] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (C : DepthThreeCircuit K σ) :
    (C.restrict ρ).polynomial = projection ρ C.polynomial := by
  simp only [polynomial, restrict, DepthThreeTerm.polynomial, map_sum, map_mul, map_prod,
    projection_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  set ℓ := (C.terms i).factors j
  simp only [AffineForm.polynomial, map_add, map_sum, map_mul, projection_C, projection_X]
  have hsplit :
      ∑ v : σ, MvPolynomial.C (ℓ.coeffs v) * Sum.elim X (fun a ↦ MvPolynomial.C a) (ρ v) =
      (∑ t : τ, (∑ v : σ, MvPolynomial.C (match ρ v with
          | Sum.inl u => if u = t then ℓ.coeffs v else 0 | Sum.inr _ => 0)) * X t) +
      ∑ v : σ, MvPolynomial.C (match ρ v with | Sum.inr a => ℓ.coeffs v * a | _ => 0) := by
    have h1 : ∀ v : σ, MvPolynomial.C (ℓ.coeffs v) *
        Sum.elim X (fun a ↦ MvPolynomial.C a) (ρ v) =
        (match ρ v with | Sum.inl t => MvPolynomial.C (ℓ.coeffs v) * X t | Sum.inr _ => 0) +
        (match ρ v with | Sum.inl _ => 0 | Sum.inr a => MvPolynomial.C (ℓ.coeffs v * a)) := by
      intro v; cases ρ v with | inl t => simp | inr a => simp [map_mul]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases hρ : ρ v with
      | inl t =>
        rw [Finset.sum_eq_single t]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ t) h
      | inr a => simp
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases ρ v <;> simp
  rw [hsplit, add_assoc, add_comm (MvPolynomial.C ℓ.constTerm)]
  congr!

/-- A restriction that is injective on surviving variables preserves multi-`r`-icity of a `ΣΠΣ`
circuit. -/
theorem IsMultiR.restrict [CommSemiring K] [Fintype σ] [DecidableEq τ]
    {ρ : σ → τ ⊕ K} (hinj : ∀ v₁ v₂ t, ρ v₁ = Sum.inl t → ρ v₂ = Sum.inl t → v₁ = v₂)
    {r : ℕ} {C : DepthThreeCircuit K σ} (hC : C.IsMultiR r) :
    (C.restrict ρ).IsMultiR r := by
  classical
  intro t
  change Finset.univ.sup (fun i : Fin C.topFanIn ↦
    ∑ j : Fin (C.terms i).fanIn,
      (if (∑ w : σ, match ρ w with
          | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
          | Sum.inr _ => 0) = 0 then 0 else 1)) ≤ r
  by_cases hex : ∃ v, ρ v = Sum.inl t
  · obtain ⟨v, hv⟩ := hex
    refine (Finset.sup_le fun i _ ↦ ?_).trans (hC v)
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.le_sup (f := fun i ↦ (C.terms i).formalDeg v) (Finset.mem_univ i))
    simp only [AffineForm.formalDeg]
    have hsum : (∑ w : σ, match ρ w with
          | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
          | Sum.inr _ => 0) = ((C.terms i).factors j).coeffs v := by
      rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro w _ hne
        cases hρw : ρ w with
        | inl u =>
          by_cases hut : u = t
          · subst hut; exact absurd (hinj w v u hρw hv) hne
          · simp [hut]
        | inr _ => rfl
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsum]
  · push Not at hex
    refine Finset.sup_le fun i _ ↦ ?_
    have hzero : (∑ j : Fin (C.terms i).fanIn,
        (if (∑ w : σ, match ρ w with
            | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
            | Sum.inr _ => 0) = 0 then 0 else 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hs0 : (∑ w : σ, match ρ w with
          | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
          | Sum.inr _ => 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        cases hρw : ρ w with
        | inl u =>
          have hne : u ≠ t := fun h ↦ hex w (h ▸ hρw)
          simp [hne]
        | inr _ => rfl
      rw [hs0, ite_eq_left rfl]
    rw [hzero]
    exact Nat.zero_le r

end DepthThreeCircuit

/-- A shared-gate depth-four `ΣΠΣΠ` arithmetic circuit over `K` in variables `σ`.
Bottom gates compute monomials, middle sum gates compute linear combinations of bottom gates,
top product gates multiply middle sum gates, and the output adds top product gates. -/
structure DepthFourCircuit (K σ : Type*) where
  /-- Number of bottom product gates (monomials). -/
  bottom : ℕ
  /-- Number of middle sum gates. -/
  middle : ℕ
  /-- Number of top product gates (top fan-in). -/
  top : ℕ
  /-- Exponent vector of each bottom product gate. -/
  bottomExp : Fin bottom → (σ →₀ ℕ)
  /-- Coefficients of bottom product gates in each middle sum gate. -/
  middleCoeff : Fin middle → Fin bottom → K
  /-- Arity of each top product gate. -/
  topArity : Fin top → ℕ
  /-- Middle sum gates fed into each top product gate. -/
  topInputs : (i : Fin top) → Fin (topArity i) → Fin middle
  /-- Output linear combination coefficients on the top product gates. -/
  outCoeff : Fin top → K

namespace DepthFourCircuit

/-- Total gate count `top + middle + bottom` of a `ΣΠΣΠ` circuit. -/
@[expose] def size (C : DepthFourCircuit K σ) : ℕ :=
  C.top + C.middle + C.bottom

/-- Top fan-in `C.top` is at most `C.size`. -/
theorem top_le_size (C : DepthFourCircuit K σ) : C.top ≤ C.size := by
  simp only [size]; omega

/-- Bottom product gate count `C.bottom` is at most `C.size`. -/
theorem bottom_le_size (C : DepthFourCircuit K σ) : C.bottom ≤ C.size := by
  simp only [size]; omega

/-- Polynomial computed by bottom product gate `b`. -/
@[expose] noncomputable def bottomPoly [CommSemiring K] (C : DepthFourCircuit K σ)
    (b : Fin C.bottom) : MvPolynomial σ K :=
  MvPolynomial.monomial (C.bottomExp b) 1

/-- Polynomial computed by middle sum gate `j`. -/
@[expose] noncomputable def middlePoly [CommSemiring K] (C : DepthFourCircuit K σ)
    (j : Fin C.middle) : MvPolynomial σ K :=
  ∑ b, MvPolynomial.C (C.middleCoeff j b) * C.bottomPoly b

/-- Polynomial computed by top product gate `i`. -/
@[expose] noncomputable def topPoly [CommSemiring K] (C : DepthFourCircuit K σ) (i : Fin C.top) :
    MvPolynomial σ K :=
  ∏ a, C.middlePoly (C.topInputs i a)

/-- Product expansion of a top product gate's polynomial. -/
theorem topPoly_eq [CommSemiring K] (C : DepthFourCircuit K σ) (i : Fin C.top) :
    C.topPoly i = ∏ a, C.middlePoly (C.topInputs i a) := by
  rw [topPoly]

/-- Output polynomial computed by a `ΣΠΣΠ` circuit. -/
@[expose] noncomputable def polynomial [CommSemiring K] (C : DepthFourCircuit K σ) :
    MvPolynomial σ K :=
  ∑ i, MvPolynomial.C (C.outCoeff i) * C.topPoly i

/-- Sum expansion of a `ΣΠΣΠ` circuit's polynomial. -/
theorem polynomial_eq [CommSemiring K] (C : DepthFourCircuit K σ) :
    C.polynomial = ∑ i, MvPolynomial.C (C.outCoeff i) * C.topPoly i := by
  rw [polynomial]

/-- Formal degree of middle sum gate `j` with respect to variable `v`. -/
@[expose] noncomputable def middleFormalDeg [Zero K] (C : DepthFourCircuit K σ) (j : Fin C.middle)
    (v : σ) : ℕ :=
  by classical exact Finset.univ.sup fun b ↦ if C.middleCoeff j b = 0 then 0 else C.bottomExp b v

/-- Formal degree of top product gate `i` with respect to variable `v`. -/
@[expose] noncomputable def topFormalDeg [Zero K] (C : DepthFourCircuit K σ) (i : Fin C.top)
    (v : σ) : ℕ :=
  ∑ a, C.middleFormalDeg (C.topInputs i a) v

/-- Formal degree of a `ΣΠΣΠ` circuit with respect to variable `v`. -/
@[expose] noncomputable def formalDeg [Zero K] (C : DepthFourCircuit K σ) (v : σ) : ℕ :=
  by classical exact Finset.univ.sup fun i ↦ if C.outCoeff i = 0 then 0 else C.topFormalDeg i v

/-- The formal degree of any active top gate (`outCoeff i ≠ 0`) is at most the circuit's formal
degree. -/
theorem topFormalDeg_le_formalDeg [Zero K] (C : DepthFourCircuit K σ) (i : Fin C.top) (v : σ)
    (ho : C.outCoeff i ≠ 0) :
    C.topFormalDeg i v ≤ C.formalDeg v := by
  classical
  rw [formalDeg]
  have hsup := Finset.le_sup
    (f := fun idx ↦ if C.outCoeff idx = 0 then 0 else C.topFormalDeg idx v) (Finset.mem_univ i)
  simpa [ho] using hsup

/-- A `ΣΠΣΠ` circuit is multi-`r`-ic if every variable has formal degree at most `r`. -/
@[expose] def IsMultiR [Zero K] (r : ℕ) (C : DepthFourCircuit K σ) : Prop :=
  ∀ v, C.formalDeg v ≤ r

/-- A `ΣΠΣΠ` circuit has `Z`-bottom support at most `τ` if every active bottom monomial has
`Z`-support cardinality at most `τ` (Definition 7.1). -/
@[expose] def ZSupportAtMost [Zero K] (Z : Set σ) (τ : ℕ) (C : DepthFourCircuit K σ) : Prop :=
  ∀ j b, C.middleCoeff j b ≠ 0 → (monomialZSupp Z (C.bottomExp b)).card ≤ τ

/-- Characterization of `ZSupportAtMost` in terms of active bottom monomials. -/
theorem zSupportAtMost_iff [Zero K] (Z : Set σ) (τ : ℕ) (C : DepthFourCircuit K σ) :
    C.ZSupportAtMost Z τ ↔
      ∀ j b, C.middleCoeff j b ≠ 0 → (monomialZSupp Z (C.bottomExp b)).card ≤ τ := Iff.rfl

/-- Actual degree of a middle sum gate is at most its formal degree. -/
theorem degreeOf_middlePoly_le [CommSemiring K] (C : DepthFourCircuit K σ)
    (j : Fin C.middle) (v : σ) :
    (C.middlePoly j).degreeOf v ≤ C.middleFormalDeg j v := by
  classical
  rw [middlePoly]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro b _
  by_cases h0 : C.middleCoeff j b = 0
  · simp [h0]
  · have hmul : (MvPolynomial.C (C.middleCoeff j b) * C.bottomPoly b).degreeOf v ≤
        C.bottomExp b v := by
      rw [bottomPoly, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.degreeOf_eq_sup,
        Finset.sup_le_iff]
      intro e he
      have heq : e = C.bottomExp b :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      rw [heq]
    refine hmul.trans ?_
    rw [middleFormalDeg]
    have hsup := Finset.le_sup
      (f := fun b ↦ if C.middleCoeff j b = 0 then 0 else C.bottomExp b v) (Finset.mem_univ b)
    simpa [h0] using hsup

/-- The `Z`-support size of every middle sum gate is at most `τ` when `ZSupportAtMost Z τ`. -/
theorem polyZSuppSize_middlePoly_le [CommSemiring K] {Z : Set σ} {τ : ℕ}
    {C : DepthFourCircuit K σ} (hτ : C.ZSupportAtMost Z τ) (j : Fin C.middle) :
    polyZSuppSize Z (C.middlePoly j) ≤ τ := by
  classical
  rw [polyZSuppSize_le_iff]
  intro e he
  rw [middlePoly, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
  have hex : ∃ b : Fin C.bottom,
      (MvPolynomial.C (C.middleCoeff j b) * C.bottomPoly b).coeff e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he (Finset.sum_eq_zero fun b _ ↦ hall b)
  obtain ⟨b, hb⟩ := hex
  rw [bottomPoly, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hb
  split_ifs at hb with hbe
  · subst hbe
    exact hτ j b hb
  · exact absurd rfl hb

/-- Look up an affine-form factor from a sigma-pair index of a `ΣΠΣ` circuit. -/
@[expose] def depthThreeFactor (C : DepthThreeCircuit K σ)
    (p : Σ i : Fin C.topFanIn, Fin (C.terms i).fanIn) : AffineForm K σ :=
  (C.terms p.1).factors p.2

/-- Embed a `ΣΠΣ` circuit into a `ΣΠΣΠ` circuit with support at most `1` and the same top fan-in,
preserving multi-`r`-icity. -/
@[expose] noncomputable def ofDepthThree [Fintype σ]
    (C : DepthThreeCircuit K σ) : DepthFourCircuit K σ where
  bottom := Fintype.card σ + 1
  middle := Fintype.card (Σ i : Fin C.topFanIn, Fin (C.terms i).fanIn)
  top := C.topFanIn
  bottomExp b :=
    if h : b.val < Fintype.card σ then Finsupp.single ((Fintype.equivFin σ).symm ⟨b.val, h⟩) 1
    else 0
  middleCoeff j b :=
    let ℓ := depthThreeFactor C
      ((Fintype.equivFin (Σ i : Fin C.topFanIn, Fin (C.terms i).fanIn)).symm j)
    if h : b.val < Fintype.card σ then ℓ.coeffs ((Fintype.equivFin σ).symm ⟨b.val, h⟩)
    else ℓ.constTerm
  topArity i := (C.terms i).fanIn
  topInputs i a := Fintype.equivFin (Σ i : Fin C.topFanIn, Fin (C.terms i).fanIn) ⟨i, a⟩
  outCoeff := C.outCoeff

/-- `ofDepthThree` preserves the computed polynomial. -/
theorem polynomial_ofDepthThree [CommSemiring K] [Fintype σ]
    (C : DepthThreeCircuit K σ) :
    (ofDepthThree C).polynomial = C.polynomial := by
  unfold polynomial DepthThreeCircuit.polynomial topPoly DepthThreeTerm.polynomial
    middlePoly bottomPoly ofDepthThree
  dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_)
  simp only [Equiv.symm_apply_apply]
  simp only [depthThreeFactor]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
    MvPolynomial.monomial_zero', map_one, mul_one, AffineForm.polynomial]
  congr 1
  rw [← (Fintype.equivFin σ).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [MvPolynomial.X]

/-- `ofDepthThree` has `Z`-bottom support at most `1` for every variable set `Z`. -/
theorem zSupportAtMost_one_ofDepthThree [Zero K] [Fintype σ]
    (C : DepthThreeCircuit K σ) (Z : Set σ) :
    (ofDepthThree C).ZSupportAtMost Z 1 := by
  intro j b _
  unfold ofDepthThree
  dsimp only
  split_ifs with h
  · exact card_monomialZSupp_single_le Z _ 1
  · simp only [monomialZSupp_zero, Finset.card_empty]
    exact Nat.zero_le 1

/-- `ofDepthThree` preserves multi-`r`-icity. -/
theorem isMultiR_ofDepthThree [Zero K] [Fintype σ]
    {r : ℕ} {C : DepthThreeCircuit K σ} (hC : C.IsMultiR r) :
    (ofDepthThree C).IsMultiR r := by
  classical
  intro v
  unfold formalDeg topFormalDeg middleFormalDeg ofDepthThree
  dsimp only
  refine (Finset.sup_le fun i _ ↦ ?_).trans (hC v)
  split_ifs with ho
  · exact Nat.zero_le _
  · refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
      (Finset.le_sup (f := fun i ↦ (C.terms i).formalDeg v) (Finset.mem_univ i))
    simp only [AffineForm.formalDeg]
    rw [Finset.sup_le_iff]
    intro b _
    simp only [Equiv.symm_apply_apply]
    simp only [depthThreeFactor]
    by_cases hb : b.val < Fintype.card σ
    · simp only [hb, ↓reduceDIte]
      by_cases hveq : (Fintype.equivFin σ).symm ⟨b.val, hb⟩ = v
      · rw [hveq, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hveq)]
        split_ifs <;> omega
    · simp [hb]

/-- Restrict a `ΣΠΣΠ` circuit under a variable/0/1 substitution `ρ : σ → τ ⊕ Bool`
(mapping variables to target variables, `0`, or `1`). -/
@[expose] noncomputable def restrict01 [CommSemiring K] [DecidableEq τ]
    (ρ : σ → τ ⊕ Bool) (C : DepthFourCircuit K σ) : DepthFourCircuit K τ where
  bottom := C.bottom
  middle := C.middle
  top := C.top
  bottomExp b := (C.bottomExp b).sum fun v e ↦
    match ρ v with
    | Sum.inl t => Finsupp.single t e
    | Sum.inr _ => 0
  middleCoeff j b :=
    if ∀ v ∈ (C.bottomExp b).support, ρ v ≠ Sum.inr false then C.middleCoeff j b else 0
  topArity := C.topArity
  topInputs := C.topInputs
  outCoeff := C.outCoeff

/-- Middle-gate coefficient of a `0`/`1`-restricted `ΣΠΣΠ` circuit. -/
theorem middleCoeff_restrict01 [CommSemiring K] [DecidableEq τ]
    (ρ : σ → τ ⊕ Bool) (C : DepthFourCircuit K σ) (j : Fin C.middle) (b : Fin C.bottom) :
    (C.restrict01 ρ).middleCoeff j b =
      if ∀ v ∈ (C.bottomExp b).support, ρ v ≠ Sum.inr false then C.middleCoeff j b else 0 := rfl

/-- Bottom exponent vector of a `0`/`1`-restricted `ΣΠΣΠ` circuit. -/
theorem bottomExp_restrict01 [CommSemiring K] [DecidableEq τ]
    (ρ : σ → τ ⊕ Bool) (C : DepthFourCircuit K σ) (b : Fin C.bottom) :
    (C.restrict01 ρ).bottomExp b = (C.bottomExp b).sum fun v e ↦
      match ρ v with
      | Sum.inl t => Finsupp.single t e
      | Sum.inr _ => 0 := rfl

/-- Helper: converting a `σ → τ ⊕ Bool` restriction to a `σ → τ ⊕ K` projection. -/
@[expose] def boolToConst (K : Type*) [Zero K] [One K] (ρ : σ → τ ⊕ Bool) : σ → τ ⊕ K :=
  fun v ↦ match ρ v with
    | Sum.inl t => Sum.inl t
    | Sum.inr false => Sum.inr 0
    | Sum.inr true => Sum.inr 1

/-- Pointwise evaluation of `boolToConst`. -/
theorem boolToConst_apply (K : Type*) [Zero K] [One K] (ρ : σ → τ ⊕ Bool) (v : σ) :
    boolToConst K ρ v = match ρ v with
      | Sum.inl t => Sum.inl t
      | Sum.inr false => Sum.inr 0
      | Sum.inr true => Sum.inr 1 := rfl

/-- `boolToConst` sends `v` to `Sum.inl t` if and only if `ρ v = Sum.inl t`. -/
theorem boolToConst_eq_inl_iff (K : Type*) [Zero K] [One K] (ρ : σ → τ ⊕ Bool) (v : σ) (t : τ) :
    boolToConst K ρ v = Sum.inl t ↔ ρ v = Sum.inl t := by
  cases h : ρ v with
  | inl u => simp [boolToConst, h]
  | inr b => cases b <;> simp [boolToConst, h]

/-- `restrict01` computes the projected polynomial. -/
theorem polynomial_restrict01 [CommSemiring K] [DecidableEq τ]
    (ρ : σ → τ ⊕ Bool) (C : DepthFourCircuit K σ) :
    (C.restrict01 ρ).polynomial = projection (boolToConst K ρ) C.polynomial := by
  classical
  simp only [polynomial, topPoly, middlePoly, restrict01, map_sum, map_mul, map_prod, projection_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_)
  simp only [bottomPoly]
  split_ifs with hsurv
  · congr 1
    rw [projection, aeval_monomial, RingHom.map_one, one_mul, MvPolynomial.monomial_eq, map_one,
      one_mul]
    rw [Finsupp.prod_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    cases hρ : ρ v with
    | inl t =>
      simp only [boolToConst, hρ, Sum.elim_inl]
      rw [Finsupp.prod_single_index (by simp)]
    | inr flag =>
      cases flag with
      | false => exact absurd hρ (hsurv v hv)
      | true => simp [boolToConst, hρ]
  · rw [map_zero, zero_mul]
    push Not at hsurv
    obtain ⟨v, hv, hρ⟩ := hsurv
    have hzero :
        projection (boolToConst K ρ) (MvPolynomial.monomial (C.bottomExp b) 1) = 0 := by
      rw [projection, aeval_monomial, RingHom.map_one, one_mul]
      refine Finset.prod_eq_zero hv ?_
      simp [boolToConst, hρ, Finsupp.mem_support_iff.mp hv]
    rw [hzero, mul_zero]

/-- If `ρ` is injective on surviving variables, `restrict01` preserves multi-`r`-icity. -/
theorem IsMultiR.restrict01 [CommSemiring K] [DecidableEq τ]
    {ρ : σ → τ ⊕ Bool} (hinj : ∀ v₁ v₂ t, ρ v₁ = Sum.inl t → ρ v₂ = Sum.inl t → v₁ = v₂)
    {r : ℕ} {C : DepthFourCircuit K σ} (hC : C.IsMultiR r) :
    (C.restrict01 ρ).IsMultiR r := by
  classical
  intro t
  unfold formalDeg topFormalDeg middleFormalDeg DepthFourCircuit.restrict01
  dsimp only
  by_cases hex : ∃ v, ρ v = Sum.inl t
  · obtain ⟨v, hv⟩ := hex
    refine (Finset.sup_le fun i _ ↦ ?_).trans (hC v)
    by_cases ho : C.outCoeff i = 0
    · simp only [ho, ↓reduceIte]
      exact Nat.zero_le _
    · simp only [ho, ↓reduceIte]
      have htop : (∑ a : Fin (C.topArity i), Finset.univ.sup fun b : Fin C.bottom ↦
            if (if ∀ w ∈ (C.bottomExp b).support, ρ w ≠ Sum.inr false then
                C.middleCoeff (C.topInputs i a) b else 0) = 0 then 0
            else ((C.bottomExp b).sum fun w e ↦
                match ρ w with | Sum.inl u => Finsupp.single u e | Sum.inr _ => 0) t) ≤
          C.topFormalDeg i v := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Finset.sup_le_iff]
        intro b _
        by_cases h0 : (if ∀ w ∈ (C.bottomExp b).support, ρ w ≠ Sum.inr false then
            C.middleCoeff (C.topInputs i a) b else 0) = 0
        · simp only [h0, ↓reduceIte]
          exact Nat.zero_le _
        · simp only [h0, ↓reduceIte]
          have hmc : C.middleCoeff (C.topInputs i a) b ≠ 0 := by
            intro hc; apply h0; simp [hc]
          have hexp : ((C.bottomExp b).sum fun w e ↦
              match ρ w with | Sum.inl u => Finsupp.single u e | Sum.inr _ => 0) t ≤
              C.bottomExp b v := by
            rw [Finsupp.sum_apply, Finsupp.sum]
            by_cases hvs : v ∈ (C.bottomExp b).support
            · rw [Finset.sum_eq_single v]
              · simp [hv]
              · intro w _ hne
                cases hρw : ρ w with
                | inl u =>
                  by_cases hut : u = t
                  · subst hut; exact absurd (hinj w v u hρw hv) hne
                  · exact Finsupp.single_eq_of_ne (Ne.symm hut)
                | inr _ => simp
              · intro h; exact absurd hvs h
            · rw [Finset.sum_eq_zero]
              · exact Nat.zero_le _
              · intro w hw
                cases hρw : ρ w with
                | inl u =>
                  by_cases hut : u = t
                  · subst hut
                    have hvw := hinj w v u hρw hv
                    subst hvw
                    exact absurd hw hvs
                  · exact Finsupp.single_eq_of_ne (Ne.symm hut)
                | inr _ => simp
          have hsup : (if C.middleCoeff (C.topInputs i a) b = 0 then 0 else C.bottomExp b v) ≤
              C.middleFormalDeg (C.topInputs i a) v :=
            Finset.le_sup
              (f := fun b ↦ if C.middleCoeff (C.topInputs i a) b = 0 then 0 else C.bottomExp b v)
              (Finset.mem_univ b)
          simp only [hmc, ↓reduceIte] at hsup
          exact hexp.trans hsup
      have hsup : (if C.outCoeff i = 0 then 0 else C.topFormalDeg i v) ≤ C.formalDeg v :=
        Finset.le_sup
          (f := fun i ↦ if C.outCoeff i = 0 then 0 else C.topFormalDeg i v) (Finset.mem_univ i)
      simp only [ho, ↓reduceIte] at hsup
      exact htop.trans hsup
  · push Not at hex
    refine Finset.sup_le fun i _ ↦ ?_
    by_cases ho : C.outCoeff i = 0
    · simp only [ho, ↓reduceIte]
      exact Nat.zero_le _
    · simp only [ho, ↓reduceIte]
      have h0 : (∑ a : Fin (C.topArity i), Finset.univ.sup fun b : Fin C.bottom ↦
            if (if ∀ w ∈ (C.bottomExp b).support, ρ w ≠ Sum.inr false then
                C.middleCoeff (C.topInputs i a) b else 0) = 0 then 0
            else ((C.bottomExp b).sum fun w e ↦
                match ρ w with | Sum.inl u => Finsupp.single u e | Sum.inr _ => 0) t) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        apply Nat.eq_zero_of_le_zero
        rw [Finset.sup_le_iff]
        intro b _
        by_cases hmc : (if ∀ w ∈ (C.bottomExp b).support, ρ w ≠ Sum.inr false then
            C.middleCoeff (C.topInputs i a) b else 0) = 0
        · simp only [hmc, ↓reduceIte]
          exact le_rfl
        · simp only [hmc, ↓reduceIte]
          rw [Finsupp.sum_apply, Finsupp.sum]
          have hs0 : (∑ w ∈ (C.bottomExp b).support,
              (match ρ w with
                | Sum.inl u => Finsupp.single u (C.bottomExp b w)
                | Sum.inr _ => 0) t) = 0 := by
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            cases hρw : ρ w with
            | inl u =>
              have hne : u ≠ t := fun h ↦ hex w (h ▸ hρw)
              exact Finsupp.single_eq_of_ne (Ne.symm hne)
            | inr _ => simp
          omega
      rw [h0]
      exact Nat.zero_le _

/-- Restrict a `ΣΠΣΠ` circuit under a general variable/constant substitution `ρ : σ → τ ⊕ K`. -/
@[expose] noncomputable def restrict [CommSemiring K]
    (ρ : σ → τ ⊕ K) (C : DepthFourCircuit K σ) : DepthFourCircuit K τ where
  bottom := C.bottom
  middle := C.middle
  top := C.top
  bottomExp b := (C.bottomExp b).sum fun v e ↦
    match ρ v with
    | Sum.inl t => Finsupp.single t e
    | Sum.inr _ => 0
  middleCoeff j b := C.middleCoeff j b *
    (C.bottomExp b).prod fun v e ↦
      match ρ v with
      | Sum.inl _ => 1
      | Sum.inr c => c ^ e
  topArity := C.topArity
  topInputs := C.topInputs
  outCoeff := C.outCoeff

/-- `restrict` computes the projected polynomial. -/
theorem polynomial_restrict [CommSemiring K]
    (ρ : σ → τ ⊕ K) (C : DepthFourCircuit K σ) :
    (C.restrict ρ).polynomial = projection ρ C.polynomial := by
  classical
  unfold polynomial topPoly middlePoly bottomPoly restrict
  dsimp only
  simp only [map_sum, map_mul, map_prod, projection_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_)
  simp only [projection]
  rw [aeval_monomial, RingHom.map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul,
    mul_assoc]
  congr 1
  rw [Finsupp.prod_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  cases ρ v with
  | inl t =>
    simp only [map_one, one_mul, Sum.elim_inl]
    rw [Finsupp.prod_single_index (by simp)]
  | inr c => simp [map_pow]

/-- If `ρ` is injective on surviving variables, `restrict` preserves multi-`r`-icity. -/
theorem IsMultiR.restrict [CommSemiring K]
    {ρ : σ → τ ⊕ K} (hinj : ∀ v₁ v₂ t, ρ v₁ = Sum.inl t → ρ v₂ = Sum.inl t → v₁ = v₂)
    {r : ℕ} {C : DepthFourCircuit K σ} (hC : C.IsMultiR r) :
    (C.restrict ρ).IsMultiR r := by
  classical
  intro t
  unfold formalDeg topFormalDeg middleFormalDeg DepthFourCircuit.restrict
  dsimp only
  by_cases hex : ∃ v, ρ v = Sum.inl t
  · obtain ⟨v, hv⟩ := hex
    refine (Finset.sup_le fun i _ ↦ ?_).trans (hC v)
    by_cases ho : C.outCoeff i = 0
    · simp only [ho, ↓reduceIte]
      exact Nat.zero_le _
    · simp only [ho, ↓reduceIte]
      have htop : (∑ a : Fin (C.topArity i), Finset.univ.sup fun b : Fin C.bottom ↦
            if (C.middleCoeff (C.topInputs i a) b *
                (C.bottomExp b).prod fun w e ↦ match ρ w with | Sum.inl _ => 1 | Sum.inr c => c ^ e)
                = 0 then 0
            else ((C.bottomExp b).sum fun w e ↦
                match ρ w with | Sum.inl u => Finsupp.single u e | Sum.inr _ => 0) t) ≤
          C.topFormalDeg i v := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Finset.sup_le_iff]
        intro b _
        by_cases hmc : (C.middleCoeff (C.topInputs i a) b *
            (C.bottomExp b).prod fun w e ↦ match ρ w with | Sum.inl _ => 1 | Sum.inr c => c ^ e) = 0
        · simp only [hmc, ↓reduceIte]
          exact Nat.zero_le _
        · simp only [hmc, ↓reduceIte]
          have hmc' : C.middleCoeff (C.topInputs i a) b ≠ 0 := left_ne_zero_of_mul hmc
          have hexp : ((C.bottomExp b).sum fun w e ↦
              match ρ w with | Sum.inl u => Finsupp.single u e | Sum.inr _ => 0) t ≤
              C.bottomExp b v := by
            rw [Finsupp.sum_apply, Finsupp.sum]
            by_cases hvs : v ∈ (C.bottomExp b).support
            · rw [Finset.sum_eq_single v]
              · simp [hv]
              · intro w _ hne
                cases hρw : ρ w with
                | inl u =>
                  by_cases hut : u = t
                  · subst hut; exact absurd (hinj w v u hρw hv) hne
                  · exact Finsupp.single_eq_of_ne (Ne.symm hut)
                | inr _ => simp
              · intro h; exact absurd hvs h
            · rw [Finset.sum_eq_zero]
              · exact Nat.zero_le _
              · intro w hw
                cases hρw : ρ w with
                | inl u =>
                  by_cases hut : u = t
                  · subst hut
                    have hvw := hinj w v u hρw hv
                    subst hvw
                    exact absurd hw hvs
                  · exact Finsupp.single_eq_of_ne (Ne.symm hut)
                | inr _ => simp
          have hsup : (if C.middleCoeff (C.topInputs i a) b = 0 then 0 else C.bottomExp b v) ≤
              C.middleFormalDeg (C.topInputs i a) v :=
            Finset.le_sup
              (f := fun b ↦ if C.middleCoeff (C.topInputs i a) b = 0 then 0 else C.bottomExp b v)
              (Finset.mem_univ b)
          simp only [hmc', ↓reduceIte] at hsup
          exact hexp.trans hsup
      have hsup : (if C.outCoeff i = 0 then 0 else C.topFormalDeg i v) ≤ C.formalDeg v :=
        Finset.le_sup
          (f := fun i ↦ if C.outCoeff i = 0 then 0 else C.topFormalDeg i v) (Finset.mem_univ i)
      simp only [ho, ↓reduceIte] at hsup
      exact htop.trans hsup
  · push Not at hex
    refine Finset.sup_le fun i _ ↦ ?_
    by_cases ho : C.outCoeff i = 0
    · simp only [ho, ↓reduceIte]
      exact Nat.zero_le _
    · simp only [ho, ↓reduceIte]
      have h0 : (∑ a : Fin (C.topArity i), Finset.univ.sup fun b : Fin C.bottom ↦
            if (C.middleCoeff (C.topInputs i a) b *
                (C.bottomExp b).prod fun w e ↦ match ρ w with | Sum.inl _ => 1 | Sum.inr c => c ^ e)
                = 0 then 0
            else ((C.bottomExp b).sum fun w e ↦
                match ρ w with | Sum.inl u => Finsupp.single u e | Sum.inr _ => 0) t) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        apply Nat.eq_zero_of_le_zero
        rw [Finset.sup_le_iff]
        intro b _
        by_cases hmc : (C.middleCoeff (C.topInputs i a) b *
            (C.bottomExp b).prod fun w e ↦ match ρ w with | Sum.inl _ => 1 | Sum.inr c => c ^ e) = 0
        · simp [hmc]
        · simp only [hmc, ↓reduceIte]
          rw [Finsupp.sum_apply, Finsupp.sum]
          have hs0 : (∑ w ∈ (C.bottomExp b).support,
              (match ρ w with
                | Sum.inl u => Finsupp.single u (C.bottomExp b w)
                | Sum.inr _ => 0) t) = 0 := by
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            cases hρw : ρ w with
            | inl u =>
              have hne : u ≠ t := fun h ↦ hex w (h ▸ hρw)
              exact Finsupp.single_eq_of_ne (Ne.symm hne)
            | inr _ => simp
          omega
      rw [h0]
      exact Nat.zero_le _

end DepthFourCircuit

/-- A depth-three `ΠΣΠ` circuit over `K` in variables `σ` (product of sums of monomials). -/
structure PiSigmaPiCircuit (K σ : Type*) where
  /-- Top product fan-in. -/
  topFanIn : ℕ
  /-- Fan-in of each middle sum gate. -/
  middleFanIn : Fin topFanIn → ℕ
  /-- Coefficient of each bottom monomial. -/
  coeff : (i : Fin topFanIn) → Fin (middleFanIn i) → K
  /-- Exponent vector of each bottom monomial. -/
  exp : (i : Fin topFanIn) → Fin (middleFanIn i) → (σ →₀ ℕ)

namespace PiSigmaPiCircuit

/-- The polynomial computed by a `ΠΣΠ` circuit. -/
@[expose] noncomputable def polynomial [CommSemiring K] (C : PiSigmaPiCircuit K σ) :
    MvPolynomial σ K :=
  ∏ i, ∑ j, MvPolynomial.monomial (C.exp i j) (C.coeff i j)

/-- Product-of-sums expansion of a `ΠΣΠ` circuit's polynomial. -/
theorem polynomial_eq [CommSemiring K] (C : PiSigmaPiCircuit K σ) :
    C.polynomial = ∏ i, ∑ j, MvPolynomial.monomial (C.exp i j) (C.coeff i j) := by
  rw [polynomial]

/-- Formal degree of a `ΠΣΠ` circuit with respect to variable `v`. -/
@[expose] def formalDeg (C : PiSigmaPiCircuit K σ) (v : σ) : ℕ :=
  ∑ i, Finset.univ.sup fun j ↦ C.exp i j v

/-- Sum-of-suprema expansion of a `ΠΣΠ` circuit's formal degree. -/
theorem formalDeg_eq (C : PiSigmaPiCircuit K σ) (v : σ) :
    C.formalDeg v = ∑ i, Finset.univ.sup fun j ↦ C.exp i j v := by
  rw [formalDeg]

/-- A `ΠΣΠ` circuit is multi-`r`-ic if its formal degree in every variable is at most `r`. -/
@[expose] def IsMultiR (r : ℕ) (C : PiSigmaPiCircuit K σ) : Prop :=
  ∀ v, C.formalDeg v ≤ r

/-- Support bound on the bottom product gates of a `ΠΣΠ` circuit (`ΠΣΠ^{τ}`). -/
@[expose] def SupportAtMost (τ : ℕ) (C : PiSigmaPiCircuit K σ) : Prop :=
  ∀ i j, (C.exp i j).support.card ≤ τ

/-- Gate-plus-leaf size of a `ΠΣΠ` circuit. -/
@[expose] def size (C : PiSigmaPiCircuit K σ) : ℕ :=
  1 + C.topFanIn + ∑ i, (C.middleFanIn i + ∑ j, (C.exp i j).sum fun _ e ↦ e)

/-- Explicit expansion of a `ΠΣΠ` circuit's size. -/
theorem size_eq (C : PiSigmaPiCircuit K σ) :
    C.size = 1 + C.topFanIn + ∑ i, (C.middleFanIn i + ∑ j, (C.exp i j).sum fun _ e ↦ e) := by
  rw [size]

end PiSigmaPiCircuit

/-- An acyclic multi-`r`-ic algebraic branching program (ABP) over `K` in variables `σ`:
a strictly upper-triangular DAG on `Fin (numInner + 2)` whose edge labels are single variables or
constants (matching `IsSubstABP`). -/
structure MultiRABP (K σ : Type*) where
  /-- Number of internal vertices (total vertices = `numInner + 2`). -/
  numInner : ℕ
  /-- Edge labels: `none` for no edge, `some (Sum.inl v)` for variable `X v`, `some (Sum.inr c)`
  for constant `C c`. Only edges `u < w` are used. -/
  edge : Fin (numInner + 2) → Fin (numInner + 2) → Option (σ ⊕ K)
  /-- Strict upper triangularity (acyclicity). -/
  strict_upper : ∀ u w, w ≤ u → edge u w = none

namespace MultiRABP

/-- The weighted adjacency matrix of the ABP over `MvPolynomial σ K`. -/
noncomputable def adjMatrix [CommSemiring K] (P : MultiRABP K σ) :
    Matrix (Fin (P.numInner + 2)) (Fin (P.numInner + 2)) (MvPolynomial σ K) :=
  Matrix.of fun u w ↦ match P.edge u w with
    | none => 0
    | some (Sum.inl v) => MvPolynomial.X v
    | some (Sum.inr c) => MvPolynomial.C c

/-- The vector of path-sum polynomials from the source `0` to each vertex `w`. -/
noncomputable def pathSum [CommSemiring K] (P : MultiRABP K σ) :
    Fin (P.numInner + 2) → MvPolynomial σ K :=
  fun w ↦ aux w.val w.isLt
where
  aux : (k : ℕ) → k < P.numInner + 2 → MvPolynomial σ K
    | 0, _ => 1
    | k + 1, hk =>
      ∑ u : Fin (k + 1), aux u.val (Nat.lt_trans u.isLt hk) *
        P.adjMatrix ⟨u.val, Nat.lt_trans u.isLt hk⟩ ⟨k + 1, hk⟩

/-- The polynomial computed by the ABP (path sum at the sink `Fin.last (numInner + 1)`). -/
noncomputable def polynomial [CommSemiring K] (P : MultiRABP K σ) : MvPolynomial σ K :=
  P.pathSum (Fin.last (P.numInner + 1))

/-- Formal degree of vertex `w` in the ABP with respect to variable `v`. -/
noncomputable def vertexFormalDeg [DecidableEq σ] (P : MultiRABP K σ) (v : σ) :
    Fin (P.numInner + 2) → ℕ :=
  fun w ↦ aux w.val w.isLt
where
  aux : (k : ℕ) → k < P.numInner + 2 → ℕ
    | 0, _ => 0
    | k + 1, hk =>
      Finset.univ.sup fun u : Fin (k + 1) ↦
        match P.edge ⟨u.val, Nat.lt_trans u.isLt hk⟩ ⟨k + 1, hk⟩ with
        | none => 0
        | some (Sum.inl x) => aux u.val (Nat.lt_trans u.isLt hk) + if x = v then 1 else 0
        | some (Sum.inr _) => aux u.val (Nat.lt_trans u.isLt hk)

/-- An ABP is multi-`r`-ic if the sink's formal degree in every variable is at most `r`. -/
@[expose] def IsMultiR [DecidableEq σ] (r : ℕ) (P : MultiRABP K σ) : Prop :=
  ∀ v, P.vertexFormalDeg v (Fin.last (P.numInner + 1)) ≤ r

/-- Vertex-count size of the ABP. -/
@[expose] def size (P : MultiRABP K σ) : ℕ :=
  P.numInner + 2

/-- Entry equation for `adjMatrix`. -/
theorem adjMatrix_apply [CommSemiring K] (P : MultiRABP K σ)
    (u w : Fin (P.numInner + 2)) :
    P.adjMatrix u w = match P.edge u w with
      | none => 0
      | some (Sum.inl v) => MvPolynomial.X v
      | some (Sum.inr c) => MvPolynomial.C c := by
  rw [adjMatrix, Matrix.of_apply]
  cases P.edge u w with
  | none => rfl
  | some s => cases s <;> rfl

/-- Characterization of `MultiRABP.polynomial` as the sink path sum. -/
theorem polynomial_eq_pathSum_last [CommSemiring K] (P : MultiRABP K σ) :
    P.polynomial = P.pathSum (Fin.last (P.numInner + 1)) := by
  rw [polynomial]

/-- The source path sum is `1`. -/
@[simp] theorem pathSum_zero [CommSemiring K] (P : MultiRABP K σ) :
    P.pathSum 0 = 1 := by
  simp [pathSum, pathSum.aux]

/-- Exact vertex-count equation for `MultiRABP.size`. -/
theorem size_eq (P : MultiRABP K σ) : P.size = P.numInner + 2 := by
  rw [size]

/-- Characterization of `MultiRABP.IsMultiR`. -/
theorem isMultiR_iff [DecidableEq σ] (r : ℕ) (P : MultiRABP K σ) :
    P.IsMultiR r ↔ ∀ v, P.vertexFormalDeg v (Fin.last (P.numInner + 1)) ≤ r := Iff.rfl

/-- The source vertex has formal degree `0`. -/
@[simp] theorem vertexFormalDeg_zero [DecidableEq σ] (P : MultiRABP K σ) (v : σ) :
    P.vertexFormalDeg v 0 = 0 := by
  simp [vertexFormalDeg, vertexFormalDeg.aux]

/-- Recurrence equation for `vertexFormalDeg` at vertex `k + 1`. -/
theorem vertexFormalDeg_succ [DecidableEq σ] (P : MultiRABP K σ) (v : σ)
    (k : ℕ) (hk : k + 1 < P.numInner + 2) :
    P.vertexFormalDeg v ⟨k + 1, hk⟩ =
      Finset.univ.sup fun u : Fin (k + 1) ↦
        match P.edge ⟨u.val, Nat.lt_trans u.isLt hk⟩ ⟨k + 1, hk⟩ with
        | none => 0
        | some (Sum.inl x) =>
          P.vertexFormalDeg v ⟨u.val, Nat.lt_trans u.isLt hk⟩ + if x = v then 1 else 0
        | some (Sum.inr _) => P.vertexFormalDeg v ⟨u.val, Nat.lt_trans u.isLt hk⟩ := by
  rw [vertexFormalDeg, vertexFormalDeg.aux]
  rfl

/-- Path-sum recursion for `pathSum`: `q = Pi.single 0 1 + q ᵥ* P.adjMatrix`. -/
theorem pathSum_eq [CommRing K] (P : MultiRABP K σ) :
    P.pathSum = Pi.single 0 1 + P.pathSum ᵥ* P.adjMatrix := by
  ext w
  rcases w with ⟨k, hk⟩
  cases k with
  | zero =>
    have h0 : (P.pathSum ᵥ* P.adjMatrix) 0 = 0 := by
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hnone := P.strict_upper u 0 (Fin.zero_le u)
      simp [adjMatrix, hnone]
    have hmk : (⟨0, hk⟩ : Fin (P.numInner + 2)) = 0 := rfl
    rw [hmk]
    simp [pathSum, pathSum.aux, h0]
  | succ k =>
    have hne : (⟨k + 1, hk⟩ : Fin (P.numInner + 2)) ≠ 0 := by simp [Fin.ext_iff]
    simp only [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add, Matrix.vecMul, dotProduct]
    rw [pathSum, pathSum.aux]
    have hsplit : ∑ u : Fin (P.numInner + 2), P.pathSum u * P.adjMatrix u ⟨k + 1, hk⟩ =
        ∑ u : Fin (k + 1), P.pathSum ⟨u.val, Nat.lt_trans u.isLt hk⟩ *
          P.adjMatrix ⟨u.val, Nat.lt_trans u.isLt hk⟩ ⟨k + 1, hk⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (P.numInner + 2) ↦
        u.val < k + 1)]
      have hzero : ∑ u ∈ Finset.univ.filter (fun u : Fin (P.numInner + 2) ↦ ¬ u.val < k + 1),
          P.pathSum u * P.adjMatrix u ⟨k + 1, hk⟩ = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hle : (⟨k + 1, hk⟩ : Fin (P.numInner + 2)) ≤ u := by
          have := (Finset.mem_filter.mp hu).2; exact Nat.le_of_not_lt this
        simp [adjMatrix, P.strict_upper u ⟨k + 1, hk⟩ hle]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun u hu ↦ (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin (k + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ _ u₂ _ h ↦ Fin.ext (congrArg (fun x : Fin (k + 1) ↦ x.val) h))
        (fun u _ ↦ ⟨⟨u.val, Nat.lt_trans u.isLt hk⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit]
    rfl

end MultiRABP

end Papers.toc_v014a016

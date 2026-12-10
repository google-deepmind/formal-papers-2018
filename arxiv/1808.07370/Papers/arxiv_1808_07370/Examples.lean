module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiyared Iampan, "The UP-Isomorphism
   Theorems for UP-algebras", arXiv:1808.07370 (v1), https://arxiv.org/abs/1808.07370. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic
public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal
public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Hom
public import Papers.arxiv_1808_07370.IsomorphismTheorems

/-!
# Concrete UP-Algebra Examples and Non-Vacuity Witnesses

This module formalizes the concrete finite Cayley-table examples from Section 1 of Aiyared Iampan,
*The UP-Isomorphism Theorems for UP-algebras* (`arXiv:1808.07370v1`), and verifies joint
non-vacuity of the main isomorphism theorems on non-degenerate finite UP-algebras:

- `FourElemUP`: the 4-element UP-algebra `{0, a, b, c}` defined by the Cayley table in
  Example 1.4 (Eq. (1.1)).
- `FiveElemUP`: the 5-element UP-algebra `{0, a, b, c, d}` defined by the Cayley table in
  Example 1.8 (Eq. (1.2)), together with the UP-ideals `{0, a, b}` (`idealAB`),
  `{0, a, c}` (`idealAC`), and `{0, a}` (`idealA`).
- Non-vacuity instantiations of the Fundamental Theorem and First, Second, Third, and Fourth
  UP-isomorphism Theorems on `FiveElemUP` with proper nontrivial subalgebras, ideals, and
  non-injective epimorphisms.

## Main declarations

- `Papers.arxiv_1808_07370.FourElemUP`,
  `Papers.arxiv_1808_07370.FourElemUP.instUPAlgebra`.
- `Papers.arxiv_1808_07370.FiveElemUP`,
  `Papers.arxiv_1808_07370.FiveElemUP.instUPAlgebra`,
  `Papers.arxiv_1808_07370.FiveElemUP.idealAB`,
  `Papers.arxiv_1808_07370.FiveElemUP.idealAC`,
  `Papers.arxiv_1808_07370.FiveElemUP.idealA`.
- `Papers.arxiv_1808_07370.FiveElemUP.nonvacuity_isomorphism_theorems`.

## Source correspondence

- `main.tex` (`arXiv:1808.07370v1`, Section 1):
  - Example 1.2: `PaperLib.Logic.UPAlgebra.powerType1`.
  - Example 1.3: `PaperLib.Logic.UPAlgebra.powerType2`.
  - Example 1.4 (Eq. (1.1)): `FourElemUP`, `FourElemUP.instUPAlgebra`.
  - Example 1.8 (Eq. (1.2)): `FiveElemUP`, `FiveElemUP.instUPAlgebra`,
    `FiveElemUP.idealAB`, `FiveElemUP.idealAC`.
-/

public section

namespace Papers.arxiv_1808_07370

open PaperLib.Logic PaperLib.Logic.UPAlgebra

/-! ### Four-Element UP-Algebra (Example 1.4, Eq. (1.1)) -/

/-- Carrier of the 4-element UP-algebra `{0, a, b, c}` from Example 1.4. -/
inductive FourElemUP : Type
  | zero
  | a
  | b
  | c
  deriving DecidableEq

namespace FourElemUP

/-- Binary operation on `FourElemUP` given by the Cayley table in Eq. (1.1). -/
def mul : FourElemUP → FourElemUP → FourElemUP
  | zero, x => x
  | a, _ => zero
  | b, zero => zero
  | b, a => a
  | b, b => zero
  | b, c => c
  | c, zero => zero
  | c, a => a
  | c, b => b
  | c, c => zero

/-- The 4-element algebra `(FourElemUP, mul, zero)` is a UP-algebra. -/
instance instUPAlgebra : UPAlgebra FourElemUP where
  upOp := mul
  upZero := zero
  up_one x y z := by cases x <;> cases y <;> cases z <;> rfl
  up_two x := by cases x <;> rfl
  up_three x := by cases x <;> rfl
  up_four {x y} hxy hyx := by cases x <;> cases y <;> first | rfl | simp [mul] at hxy hyx

@[simp]
theorem upZero_eq : (upZero : FourElemUP) = zero := by
  rfl

@[simp]
theorem upOp_eq (x y : FourElemUP) : upOp x y = mul x y := by
  rfl

/-- `FourElemUP` is nontrivial (`a ≠ 0`). -/
instance instNontrivial : Nontrivial FourElemUP :=
  ⟨⟨a, zero, by decide⟩⟩

end FourElemUP

/-! ### Five-Element UP-Algebra and Ideals (Example 1.8, Eq. (1.2)) -/

/-- Carrier of the 5-element UP-algebra `{0, a, b, c, d}` from Example 1.8. -/
inductive FiveElemUP : Type
  | zero
  | a
  | b
  | c
  | d
  deriving DecidableEq

namespace FiveElemUP

/-- Binary operation on `FiveElemUP` given by the Cayley table in Eq. (1.2). -/
def mul : FiveElemUP → FiveElemUP → FiveElemUP
  | zero, x => x
  | a, zero => zero
  | a, a => zero
  | a, b => b
  | a, c => c
  | a, d => d
  | b, zero => zero
  | b, a => zero
  | b, b => zero
  | b, c => c
  | b, d => d
  | c, zero => zero
  | c, a => zero
  | c, b => b
  | c, c => zero
  | c, d => d
  | d, _ => zero

/-- The 5-element algebra `(FiveElemUP, mul, zero)` is a UP-algebra. -/
instance instUPAlgebra : UPAlgebra FiveElemUP where
  upOp := mul
  upZero := zero
  up_one x y z := by cases x <;> cases y <;> cases z <;> rfl
  up_two x := by cases x <;> rfl
  up_three x := by cases x <;> rfl
  up_four {x y} hxy hyx := by cases x <;> cases y <;> first | rfl | simp [mul] at hxy hyx

@[simp]
theorem upZero_eq : (upZero : FiveElemUP) = zero := by
  rfl

@[simp]
theorem upOp_eq (x y : FiveElemUP) : upOp x y = mul x y := by
  rfl

/-- `FiveElemUP` is nontrivial (`a ≠ 0`). -/
instance instNontrivial : Nontrivial FiveElemUP :=
  ⟨⟨a, zero, by decide⟩⟩

/-- The UP-ideal `{0, a, b}` of `FiveElemUP` from Example 1.8. -/
def idealAB : Ideal FiveElemUP where
  carrier := {zero, a, b}
  upZero_mem' := Or.inl rfl
  upOp_mem_of_upOp_upOp_mem' := by
    intro x y z hxyz hy
    cases x <;> cases y <;> cases z <;> simp_all [upOp_eq, mul]

@[simp]
theorem coe_idealAB : (idealAB : Set FiveElemUP) = {zero, a, b} := by
  rfl

@[simp]
theorem mem_idealAB {x : FiveElemUP} : x ∈ idealAB ↔ x = zero ∨ x = a ∨ x = b := by
  change x ∈ ({zero, a, b} : Set FiveElemUP) ↔ _
  simp

/-- The UP-ideal `{0, a, c}` of `FiveElemUP` from Example 1.8. -/
def idealAC : Ideal FiveElemUP where
  carrier := {zero, a, c}
  upZero_mem' := Or.inl rfl
  upOp_mem_of_upOp_upOp_mem' := by
    intro x y z hxyz hy
    cases x <;> cases y <;> cases z <;> simp_all [upOp_eq, mul]

@[simp]
theorem coe_idealAC : (idealAC : Set FiveElemUP) = {zero, a, c} := by
  rfl

@[simp]
theorem mem_idealAC {x : FiveElemUP} : x ∈ idealAC ↔ x = zero ∨ x = a ∨ x = c := by
  change x ∈ ({zero, a, c} : Set FiveElemUP) ↔ _
  simp

/-- The proper nontrivial UP-ideal `{0, a}` of `FiveElemUP`, equal to `idealAB ⊓ idealAC`. -/
def idealA : Ideal FiveElemUP where
  carrier := {zero, a}
  upZero_mem' := Or.inl rfl
  upOp_mem_of_upOp_upOp_mem' := by
    intro x y z hxyz hy
    cases x <;> cases y <;> cases z <;> simp_all [upOp_eq, mul]

@[simp]
theorem coe_idealA : (idealA : Set FiveElemUP) = {zero, a} := by
  rfl

@[simp]
theorem mem_idealA {x : FiveElemUP} : x ∈ idealA ↔ x = zero ∨ x = a := by
  change x ∈ ({zero, a} : Set FiveElemUP) ↔ _
  simp

/-- `idealA` is a proper nontrivial UP-ideal strictly contained in `idealAB` and `idealAC`. -/
theorem idealA_strict_chain :
    (⊥ : Ideal FiveElemUP) < idealA ∧
    idealA < idealAB ∧
    idealAB < (⊤ : Ideal FiveElemUP) ∧
    idealA = idealAB ⊓ idealAC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have ha : a ∈ (⊥ : Ideal FiveElemUP) := h ▸ mem_idealA.mpr (Or.inr rfl)
    simp at ha
  · refine lt_of_le_of_ne (fun x hx ↦ by
        change x ∈ idealA at hx
        change x ∈ idealAB
        cases x <;> simp_all) fun h ↦ ?_
    have hb : b ∈ idealA := h ▸ mem_idealAB.mpr (Or.inr (Or.inr rfl))
    simp at hb
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hd : d ∈ idealAB := h ▸ Ideal.mem_top d
    simp at hd
  · ext x
    cases x <;> simp

/-- Joint non-vacuity verification of the Fundamental Theorem and First, Second, Third, and Fourth
UP-isomorphism Theorems on the non-degenerate 5-element UP-algebra `FiveElemUP` with proper
nontrivial ideals `⊥ < idealA < idealAB < ⊤` and non-injective epimorphism `idealA.mkHom`. -/
theorem nonvacuity_isomorphism_theorems :
    Function.Surjective idealA.mkHom ∧ ¬ Function.Injective idealA.mkHom ∧
    idealA ≤ idealAB ∧
    Nonempty (UPAlgebra.Equiv idealA.mkHom.ker.Quotient idealA.mkHom.range) ∧
    Nonempty (UPAlgebra.Equiv (idealAB.restrict idealAC.toSubalgebra).Quotient
      (quotSatSubalgebra idealAC.toSubalgebra idealAB)) ∧
    Nonempty (UPAlgebra.Equiv (quotIdeal idealA idealAB idealA_strict_chain.2.1.le).Quotient
      idealAB.Quotient) ∧
    Nonempty (UPAlgebra.Equiv idealAB.Quotient
      (idealAB.mapOfSurjective idealA.mkHom idealA.mkHom_surjective
        (by rw [Ideal.ker_mkHom]; exact idealA_strict_chain.2.1.le)).Quotient) := by
  refine ⟨idealA.mkHom_surjective, ?_, idealA_strict_chain.2.1.le,
    first_up_isomorphism_theorem idealA.mkHom,
    second_up_isomorphism_theorem idealAC.toSubalgebra idealAB,
    third_up_isomorphism_theorem idealA idealAB idealA_strict_chain.2.1.le,
    (fourth_up_isomorphism_theorem idealA.mkHom idealA.mkHom_surjective).2
      ⟨idealAB, by rw [Ideal.ker_mkHom]; exact idealA_strict_chain.2.1.le⟩⟩
  intro hinj
  have hker := (Hom.ker_eq_bot_iff_injective idealA.mkHom).mpr hinj
  rw [Ideal.ker_mkHom] at hker
  exact idealA_strict_chain.1.ne' hker

end FiveElemUP

end Papers.arxiv_1808_07370

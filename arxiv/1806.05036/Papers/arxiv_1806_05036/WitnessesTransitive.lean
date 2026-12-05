module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jochen Burghardt,
"Simple Laws about Nonprominent Properties of Binary Relations",
arXiv:1806.05036 (v2), https://arxiv.org/abs/1806.05036v2. Original paper
copyright (c) 2018 Jochen Burghardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1806_05036.Defs

import Mathlib.Tactic.FinCases

/-!
# Six-Element Counterexamples and Five-Element Laws for Transitive Relations

This module formalizes the six transitive finite-threshold examples of Section 5 and their paired
sharp five-element disjunction laws from Section 3 of Jochen Burghardt, *Simple Laws about
Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`), working directly on
`SetRel X X`:

- Transitivity and the second semi-order property without asymmetry, the first semi-order property,
  or left or right seriality: six-element counterexample `exm262Fin6Rel` and sharp
  `ENat.card X ≤ 5` law `law262_of_enatCard_le_five`.
- Transitivity and the second semi-order property without anti-symmetry,
  incomparability-transitivity, or left or right seriality: six-element counterexample
  `exm263Fin6Rel` and sharp `ENat.card X ≤ 5` law `law263_of_enatCard_le_five`.
- Transitivity, the second semi-order property, left seriality, and right seriality without
  anti-symmetry or incomparability-transitivity: six-element counterexample `exm264Fin6Rel`
  and sharp `ENat.card X ≤ 5` law `law264_of_enatCard_le_five`.
- Transitivity, left seriality, and right seriality without anti-symmetry, density, or the first
  semi-order property: six-element counterexample `exm266Fin6Rel` and sharp
  `ENat.card X ≤ 5` law `law266_of_enatCard_le_five`.
- Transitivity, left seriality, and right seriality without anti-symmetry, semi-connexity, or
  density: six-element counterexample `exm268Fin6Rel` and sharp `ENat.card X ≤ 5` law
  `law268_of_enatCard_le_five`.
- Transitivity and incomparability-transitivity without anti-symmetry, semi-connexity, density, or
  left or right seriality: six-element counterexample `exm271Fin6Rel` and sharp
  `ENat.card X ≤ 5` law `law271_of_enatCard_le_five`.

## Main declarations

- Transitivity and second semi-order property versus asymmetry, first semi-order property, and
  seriality: `exm262Fin6Rel`, `exm262Fin6Rel_def`, `mem_exm262Fin6Rel_iff`,
  `isTrans_exm262Fin6Rel`, `not_isAsymm_exm262Fin6Rel`,
  `not_isLeftSerial_exm262Fin6Rel`, `not_isSerial_exm262Fin6Rel`,
  `isSemiOrd2_exm262Fin6Rel`, `not_isSemiOrd1_exm262Fin6Rel`,
  `exm262Fin6Rel_counterexample`, `law262_of_enatCard_le_five`.
- Transitivity and second semi-order property versus anti-symmetry, incomparability-transitivity,
  and seriality: `exm263Fin6Rel`, `exm263Fin6Rel_def`,
  `mem_exm263Fin6Rel_iff`, `isSemiOrd2_exm263Fin6Rel`, `isTrans_exm263Fin6Rel`,
  `not_isAntisymm_exm263Fin6Rel`, `not_isIncompTrans_exm263Fin6Rel`,
  `not_isLeftSerial_exm263Fin6Rel`, `not_isSerial_exm263Fin6Rel`,
  `exm263Fin6Rel_counterexample`, `law263_of_enatCard_le_five`.
- Transitivity, second semi-order property, and seriality versus anti-symmetry and
  incomparability-transitivity: `exm264Fin6Rel`, `exm264Fin6Rel_def`,
  `mem_exm264Fin6Rel_iff`, `isSemiOrd2_exm264Fin6Rel`, `isTrans_exm264Fin6Rel`,
  `isLeftSerial_exm264Fin6Rel`, `isSerial_exm264Fin6Rel`,
  `not_isAntisymm_exm264Fin6Rel`, `not_isIncompTrans_exm264Fin6Rel`,
  `exm264Fin6Rel_counterexample`, `law264_of_enatCard_le_five`.
- Transitivity and seriality versus first semi-order property, anti-symmetry, and density:
  `exm266Fin6Rel`, `exm266Fin6Rel_def`, `mem_exm266Fin6Rel_iff`,
  `isTrans_exm266Fin6Rel`, `isLeftSerial_exm266Fin6Rel`,
  `isSerial_exm266Fin6Rel`, `not_isAntisymm_exm266Fin6Rel`,
  `not_isDense_exm266Fin6Rel`, `not_isSemiOrd1_exm266Fin6Rel`,
  `exm266Fin6Rel_counterexample`, `law266_of_enatCard_le_five`.
- Transitivity and seriality versus anti-symmetry, semi-connexity, and density:
  `exm268Fin6Rel`, `exm268Fin6Rel_def`, `mem_exm268Fin6Rel_iff`,
  `isTrans_exm268Fin6Rel`, `isLeftSerial_exm268Fin6Rel`,
  `isSerial_exm268Fin6Rel`, `not_isAntisymm_exm268Fin6Rel`,
  `not_isSemiConnex_exm268Fin6Rel`, `not_isDense_exm268Fin6Rel`,
  `exm268Fin6Rel_counterexample`, `law268_of_enatCard_le_five`.
- Transitivity and incomparability-transitivity versus anti-symmetry, semi-connexity, density, and
  seriality: `exm271Fin6Rel`, `exm271Fin6Rel_def`, `mem_exm271Fin6Rel_iff`,
  `isTrans_exm271Fin6Rel`, `isIncompTrans_exm271Fin6Rel`,
  `not_isAntisymm_exm271Fin6Rel`, `not_isSemiConnex_exm271Fin6Rel`,
  `not_isDense_exm271Fin6Rel`, `not_isLeftSerial_exm271Fin6Rel`,
  `not_isSerial_exm271Fin6Rel`, `exm271Fin6Rel_counterexample`,
  `law271_of_enatCard_le_five`.

## Source correspondence

- Section 3 (`\label{Reported laws for level 6}`, `\label{Reported laws for level 7}`) &
  Section 5 (`\label{Examples}`):
  - `\label{exm 262}` (`\QRef{262}`, `\label{Counter-example 262}`): `exm262Fin6Rel`,
    `exm262Fin6Rel_def`, `mem_exm262Fin6Rel_iff`, `isTrans_exm262Fin6Rel`,
    `not_isAsymm_exm262Fin6Rel`, `not_isLeftSerial_exm262Fin6Rel`,
    `not_isSerial_exm262Fin6Rel`, `isSemiOrd2_exm262Fin6Rel`,
    `not_isSemiOrd1_exm262Fin6Rel`, `exm262Fin6Rel_counterexample`,
    `law262_of_enatCard_le_five`.
  - `\label{exm 263}` (`\QRef{263}`, `\label{Counter-example 263}`): `exm263Fin6Rel`,
    `exm263Fin6Rel_def`, `mem_exm263Fin6Rel_iff`, `isSemiOrd2_exm263Fin6Rel`,
    `isTrans_exm263Fin6Rel`, `not_isAntisymm_exm263Fin6Rel`,
    `not_isIncompTrans_exm263Fin6Rel`, `not_isLeftSerial_exm263Fin6Rel`,
    `not_isSerial_exm263Fin6Rel`, `exm263Fin6Rel_counterexample`,
    `law263_of_enatCard_le_five`.
  - `\label{exm 264}` (`\QRef{264}`, `\label{Counter-example 264}`): `exm264Fin6Rel`,
    `exm264Fin6Rel_def`, `mem_exm264Fin6Rel_iff`, `isSemiOrd2_exm264Fin6Rel`,
    `isTrans_exm264Fin6Rel`, `isLeftSerial_exm264Fin6Rel`,
    `isSerial_exm264Fin6Rel`, `not_isAntisymm_exm264Fin6Rel`,
    `not_isIncompTrans_exm264Fin6Rel`, `exm264Fin6Rel_counterexample`,
    `law264_of_enatCard_le_five`.
  - `\label{exm 266}` (`\QRef{266}`, `\label{Counter-example 266}`): `exm266Fin6Rel`,
    `exm266Fin6Rel_def`, `mem_exm266Fin6Rel_iff`, `isTrans_exm266Fin6Rel`,
    `isLeftSerial_exm266Fin6Rel`, `isSerial_exm266Fin6Rel`,
    `not_isAntisymm_exm266Fin6Rel`, `not_isDense_exm266Fin6Rel`,
    `not_isSemiOrd1_exm266Fin6Rel`, `exm266Fin6Rel_counterexample`,
    `law266_of_enatCard_le_five`.
  - `\label{exm 268}` (`\QRef{268}`): `exm268Fin6Rel`, `exm268Fin6Rel_def`,
    `mem_exm268Fin6Rel_iff`, `isTrans_exm268Fin6Rel`,
    `isLeftSerial_exm268Fin6Rel`, `isSerial_exm268Fin6Rel`,
    `not_isAntisymm_exm268Fin6Rel`, `not_isSemiConnex_exm268Fin6Rel`,
    `not_isDense_exm268Fin6Rel`, `exm268Fin6Rel_counterexample`,
    `law268_of_enatCard_le_five`.
  - `\label{exm 271}` (`\QRef{271}`, `\label{Counter-example for Exm. exm 271}`):
    `exm271Fin6Rel`, `exm271Fin6Rel_def`, `mem_exm271Fin6Rel_iff`,
    `isTrans_exm271Fin6Rel`, `isIncompTrans_exm271Fin6Rel`,
    `not_isAntisymm_exm271Fin6Rel`, `not_isSemiConnex_exm271Fin6Rel`,
    `not_isDense_exm271Fin6Rel`, `not_isLeftSerial_exm271Fin6Rel`,
    `not_isSerial_exm271Fin6Rel`, `exm271Fin6Rel_counterexample`,
    `law271_of_enatCard_le_five`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

/-! ### Private combinatorial and structural helpers for five-element threshold proofs -/

section PrivateHelpers

variable {X : Type*}

private def sixTuple (x₀ x₁ x₂ x₃ x₄ x₅ : X) : Fin 6 → X
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄
  | 5 => x₅

private lemma ne_of_mem_notMem_diag {R : SetRel X X} {x y : X}
    (hx : (x, x) ∈ R) (hy : (y, y) ∉ R) : x ≠ y := by
  rintro rfl
  exact hy hx

private lemma ne_of_forall_notMem_left {R : SetRel X X} {u x y : X}
    (hu : ∀ z, (z, u) ∉ R) (hxy : (x, y) ∈ R) : u ≠ y := by
  rintro rfl
  exact hu x hxy

private lemma ne_of_forall_notMem_right {R : SetRel X X} {v x y : X}
    (hv : ∀ z, (v, z) ∉ R) (hxy : (x, y) ∈ R) : v ≠ x := by
  rintro rfl
  exact hv y hxy

private lemma false_of_six_distinct (hcard : ENat.card X ≤ 5) {x₀ x₁ x₂ x₃ x₄ x₅ : X}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄) (h05 : x₀ ≠ x₅)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅) : False := by
  refine not_enatCard_le_of_injective (f := sixTuple x₀ x₁ x₂ x₃ x₄ x₅) (fun i j hij ↦ ?_) hcard
  fin_cases i <;> fin_cases j <;> dsimp [sixTuple] at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h05 | exact absurd hij.symm h05
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h15 | exact absurd hij.symm h15
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h25 | exact absurd hij.symm h25
    | exact absurd hij h34 | exact absurd hij.symm h34
    | exact absurd hij h35 | exact absurd hij.symm h35
    | exact absurd hij h45 | exact absurd hij.symm h45

private lemma false_of_one_refl_four_irrefl_sixth {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    {f a b c d w : X} (hff : (f, f) ∈ R)
    (haa : (a, a) ∉ R) (hbb : (b, b) ∉ R) (hcc : (c, c) ∉ R) (hdd : (d, d) ∉ R)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hwf : w ≠ f) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (hwd : w ≠ d) : False :=
  false_of_six_distinct hcard
    (ne_of_mem_notMem_diag hff haa) (ne_of_mem_notMem_diag hff hbb)
    (ne_of_mem_notMem_diag hff hcc) (ne_of_mem_notMem_diag hff hdd) hwf.symm
    hab hac had hwa.symm hbc hbd hwb.symm hcd hwc.symm hwd.symm

private lemma false_of_two_refl_three_irrefl_sixth {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    {e f a b c w : X} (hee : (e, e) ∈ R) (hff : (f, f) ∈ R) (hef : e ≠ f)
    (haa : (a, a) ∉ R) (hbb : (b, b) ∉ R) (hcc : (c, c) ∉ R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwe : w ≠ e) (hwf : w ≠ f) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) : False :=
  false_of_six_distinct hcard
    hef (ne_of_mem_notMem_diag hee haa) (ne_of_mem_notMem_diag hee hbb)
    (ne_of_mem_notMem_diag hee hcc) hwe.symm
    (ne_of_mem_notMem_diag hff haa) (ne_of_mem_notMem_diag hff hbb)
    (ne_of_mem_notMem_diag hff hcc) hwf.symm
    hab hac hwa.symm hbc hwb.symm hwc.symm

private lemma false_of_three_refl_two_irrefl_sixth {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    {e f g c d w : X} (hee : (e, e) ∈ R) (hff : (f, f) ∈ R) (hgg : (g, g) ∈ R)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hcc : (c, c) ∉ R) (hdd : (d, d) ∉ R) (hcd : c ≠ d)
    (hwe : w ≠ e) (hwf : w ≠ f) (hwg : w ≠ g) (hwc : w ≠ c) (hwd : w ≠ d) : False :=
  false_of_six_distinct hcard
    hef heg (ne_of_mem_notMem_diag hee hcc) (ne_of_mem_notMem_diag hee hdd) hwe.symm
    hfg (ne_of_mem_notMem_diag hff hcc) (ne_of_mem_notMem_diag hff hdd) hwf.symm
    (ne_of_mem_notMem_diag hgg hcc) (ne_of_mem_notMem_diag hgg hdd) hwg.symm
    hcd hwc.symm hwd.symm

private lemma mem_or_mem_of_isSemiOrd2_of_mem_diag {R : SetRel X X} (hS2 : IsSemiOrd2 R)
    {r : X} (hrr : (r, r) ∈ R) (w : X) : (w, r) ∈ R ∨ (r, w) ∈ R := by
  rcases isSemiOrd2_iff.mp hS2 (w := w) hrr hrr with h | h | h | h | h | h
  all_goals first | exact .inl h | exact .inr h

private lemma mem_or_mem_of_isIncompTrans_of_mem_diag {R : SetRel X X} (hIT : IsIncompTrans R)
    {r : X} (hrr : (r, r) ∈ R) (w : X) : (w, r) ∈ R ∨ (r, w) ∈ R := by
  by_contra h
  push Not at h
  exact (isIncompTrans_iff.mp hIT h.2 h.1 h.1 h.2).1 hrr

private lemma iterate_add_one_mem_of_isTrans {R : SetRel X X} (hT : R.IsTrans) {f : X → X}
    (hf : ∀ x : X, (x, f x) ∈ R) : ∀ (n : ℕ) (x : X), (x, f^[n + 1] x) ∈ R
  | 0, x => hf x
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact isTrans_iff.mp hT (iterate_add_one_mem_of_isTrans hT hf n x) (hf (f^[n + 1] x))

private lemma exists_refl_succ_of_isTrans_of_isSerial (hfin : Finite X) {R : SetRel X X}
    (hT : R.IsTrans) (hS : R.IsSerial) (u : X) : ∃ r : X, (u, r) ∈ R ∧ (r, r) ∈ R := by
  choose f hf using isSerial_iff.mp hS
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ f^[n + 1] u) :=
    @not_injective_infinite_finite _ _ _ hfin (fun n : ℕ ↦ f^[n + 1] u)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨m, n, heq, hmn⟩ := hnotinj
  have hstep : ∀ {a b : ℕ}, a < b → f^[a + 1] u = f^[b + 1] u →
      ∃ r : X, (u, r) ∈ R ∧ (r, r) ∈ R := by
    intro a b hab hfab
    refine ⟨f^[a + 1] u, iterate_add_one_mem_of_isTrans hT hf a u, ?_⟩
    have hadd : (b - a - 1 + 1) + (a + 1) = b + 1 := by omega
    have hmem : (f^[a + 1] u, f^[b - a - 1 + 1] (f^[a + 1] u)) ∈ R :=
      iterate_add_one_mem_of_isTrans hT hf (b - a - 1) (f^[a + 1] u)
    rw [← Function.iterate_add_apply, hadd, ← hfab] at hmem
    exact hmem
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · exact hstep hlt heq
  · exact hstep hgt heq.symm

private lemma exists_refl_pred_of_isTrans_of_isLeftSerial (hfin : Finite X) {R : SetRel X X}
    (hT : R.IsTrans) (hLS : IsLeftSerial R) (u : X) : ∃ l : X, (l, u) ∈ R ∧ (l, l) ∈ R :=
  exists_refl_succ_of_isTrans_of_isSerial hfin (isTrans_inv.mpr hT) (isSerial_inv.mpr hLS) u

private lemma exists_five_of_not_isAntisymm_of_not_isIncompTrans {R : SetRel X X}
    (hT : R.IsTrans) (hS2 : IsSemiOrd2 R) (hnAnti : ¬ IsAntisymm R) (hnIT : ¬ IsIncompTrans R) :
    ∃ e f a b c : X,
      (e, f) ∈ R ∧ (f, e) ∈ R ∧ (e, e) ∈ R ∧ (f, f) ∈ R ∧ e ≠ f ∧
      Incomp R b a ∧ Incomp R a c ∧ (c, b) ∈ R ∧
      (a, a) ∉ R ∧ (b, b) ∉ R ∧ (c, c) ∉ R ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [isAntisymm_iff] at hnAnti
  push Not at hnAnti
  obtain ⟨e, f, hef, hne, hfe⟩ := hnAnti
  have hee : (e, e) ∈ R := isTrans_iff.mp hT hef hfe
  have hff : (f, f) ∈ R := isTrans_iff.mp hT hfe hef
  rw [isIncompTrans_iff_incomp] at hnIT
  push Not at hnIT
  obtain ⟨x, a, y, hxa, hay, hnxy⟩ := hnIT
  have hcb_exists : ∃ b c : X, Incomp R b a ∧ Incomp R a c ∧ (c, b) ∈ R := by
    rw [incomp_iff] at hnxy
    push Not at hnxy
    by_cases hxy : (x, y) ∈ R
    · exact ⟨y, x, hay.symm, hxa.symm, hxy⟩
    · exact ⟨x, y, hxa, hay, hnxy hxy⟩
  obtain ⟨b, c, hba, hac, hcb⟩ := hcb_exists
  have haa : (a, a) ∉ R := fun ha ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 ha b).elim (incomp_iff.mp hba).1 (incomp_iff.mp hba).2
  have hbb : (b, b) ∉ R := fun hb ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hb a).elim (incomp_iff.mp hba).2 (incomp_iff.mp hba).1
  have hcc : (c, c) ∉ R := fun hc ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hc a).elim (incomp_iff.mp hac).1 (incomp_iff.mp hac).2
  have hab : a ≠ b := by rintro rfl; exact (incomp_iff.mp hac).2 hcb
  have hac_ne : a ≠ c := by rintro rfl; exact (incomp_iff.mp hba).2 hcb
  have hbc : b ≠ c := by rintro rfl; exact hbb hcb
  exact ⟨e, f, a, b, c, hef, hfe, hee, hff, hne, hba, hac, hcb, haa, hbb, hcc, hab, hac_ne, hbc⟩

end PrivateHelpers

/-! ### Transitivity and second semi-order property vs. asymmetry, first semi-order, seriality -/

section Law262

/-- Explicit six-element relation on `Fin 6` (identifying $(a, b, c, d, e, f)$ with
$(0, 1, 2, 3, 4, 5)$) that is transitive and satisfies the second semi-order property, yet is
neither asymmetric, left serial, right serial, nor a model of the first semi-order property. -/
def exm262Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {(2, 1), (3, 0)} ∪
    {(4, 0), (4, 1), (4, 2), (4, 3), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 5)}

/-- Definitional expansion of `exm262Fin6Rel`. -/
lemma exm262Fin6Rel_def :
    exm262Fin6Rel =
      {(2, 1), (3, 0)} ∪
        {(4, 0), (4, 1), (4, 2), (4, 3), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 5)} := rfl

/-- Coordinate characterization of membership in `exm262Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm262Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm262Fin6Rel ↔ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 0) ∨ (4 ≤ x ∧ y ≠ 4) := by
  fin_cases x <;> fin_cases y <;> simp [exm262Fin6Rel_def]

/-- `exm262Fin6Rel` is transitive. -/
theorem isTrans_exm262Fin6Rel : exm262Fin6Rel.IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rw [mem_exm262Fin6Rel_iff] at hxy hyz ⊢
  have hy2 : 2 ≤ y := by rcases hyz with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hy, -⟩ <;> omega
  have hx4 : 4 ≤ x := by rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hx, -⟩ <;> omega
  have hz4 : z ≠ 4 := by
    rcases hyz with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hz⟩
    · decide
    · decide
    · exact hz
  exact .inr (.inr ⟨hx4, hz4⟩)

/-- `exm262Fin6Rel` is not asymmetric, witnessed by `(5, 5) ∈ exm262Fin6Rel`. -/
theorem not_isAsymm_exm262Fin6Rel : ¬ IsAsymm exm262Fin6Rel :=
  fun h ↦ isAsymm_iff.mp h (by simp : ((5 : Fin 6), 5) ∈ exm262Fin6Rel) (by simp)

/-- `exm262Fin6Rel` is not left serial, since `4` has no predecessor. -/
theorem not_isLeftSerial_exm262Fin6Rel : ¬ IsLeftSerial exm262Fin6Rel := by
  intro h
  obtain ⟨x, hx⟩ := isLeftSerial_iff.mp h 4
  rcases mem_exm262Fin6Rel_iff.mp hx with ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩
  · exact absurd h4 (by decide)
  · exact absurd h4 (by decide)
  · exact h4 rfl

/-- `exm262Fin6Rel` is not right serial, since `0` has no successor. -/
theorem not_isSerial_exm262Fin6Rel : ¬ exm262Fin6Rel.IsSerial := by
  intro h
  obtain ⟨y, hy⟩ := isSerial_iff.mp h 0
  rcases mem_exm262Fin6Rel_iff.mp hy with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;>
    exact absurd h0 (by decide)

/-- `exm262Fin6Rel` satisfies the second semi-order property. -/
theorem isSemiOrd2_exm262Fin6Rel : IsSemiOrd2 exm262Fin6Rel := by
  refine isSemiOrd2_iff.mpr fun w x y z hxy hyz ↦ ?_
  rw [mem_exm262Fin6Rel_iff] at hxy hyz
  have hy2 : 2 ≤ y := by rcases hyz with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hy, -⟩ <;> omega
  have hx4 : 4 ≤ x ∧ y ≠ 4 := by rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | hxy' <;> omega
  by_cases hw : w = 4
  · subst hw
    exact .inr (.inr (.inl (mem_exm262Fin6Rel_iff.mpr (.inr (.inr ⟨le_rfl, hx4.2⟩)))))
  · exact .inr (.inl (mem_exm262Fin6Rel_iff.mpr (.inr (.inr ⟨hx4.1, hw⟩))))

/-- `exm262Fin6Rel` does not satisfy the first semi-order property, witnessed by `(3, 0)`,
incomparable `0` and `2`, and `(2, 1)` without `(3, 1)`. -/
theorem not_isSemiOrd1_exm262Fin6Rel : ¬ IsSemiOrd1 exm262Fin6Rel := fun h ↦
  (by simp : ((3 : Fin 6), 1) ∉ exm262Fin6Rel)
    (isSemiOrd1_iff.mp h (x := 0) (y := 2) (by simp) (by simp) (by simp) (by simp))

/-- Combined property profile of the six-element counterexample `exm262Fin6Rel`. -/
theorem exm262Fin6Rel_counterexample :
    exm262Fin6Rel.IsTrans ∧ ¬ IsAsymm exm262Fin6Rel ∧ ¬ IsLeftSerial exm262Fin6Rel ∧
      ¬ exm262Fin6Rel.IsSerial ∧ IsSemiOrd2 exm262Fin6Rel ∧ ¬ IsSemiOrd1 exm262Fin6Rel :=
  ⟨isTrans_exm262Fin6Rel, not_isAsymm_exm262Fin6Rel, not_isLeftSerial_exm262Fin6Rel,
    not_isSerial_exm262Fin6Rel, isSemiOrd2_exm262Fin6Rel, not_isSemiOrd1_exm262Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive relation `R : SetRel X X`
satisfying the second semi-order property is asymmetric, satisfies the first semi-order property,
is left serial, or is right serial. -/
theorem law262_of_enatCard_le_five {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hT : R.IsTrans) (hS2 : IsSemiOrd2 R) :
    IsAsymm R ∨ IsSemiOrd1 R ∨ IsLeftSerial R ∨ R.IsSerial := by
  by_contra h
  push Not at h
  rcases h with ⟨hnAsym, hnS1, hnLS, hnS⟩
  rw [isAsymm_iff] at hnAsym
  push Not at hnAsym
  obtain ⟨f, q, hfq, hqf⟩ := hnAsym
  have hff : (f, f) ∈ R := isTrans_iff.mp hT hfq hqf
  rw [isSemiOrd1_iff] at hnS1
  push Not at hnS1
  obtain ⟨d, a, c, b, hda, hnac, hnca, hcb, hndb⟩ := hnS1
  have hnbd : (b, d) ∉ R := fun hbd ↦
    hnca (isTrans_iff.mp hT hcb (isTrans_iff.mp hT hbd hda))
  have haa : (a, a) ∉ R := fun ha ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 ha c).elim hnca hnac
  have hbb : (b, b) ∉ R := fun hb ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hb d).elim hndb hnbd
  have hcc : (c, c) ∉ R := fun hc ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hc a).elim hnac hnca
  have hdd : (d, d) ∉ R := fun hd ↦
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hd b).elim hnbd hndb
  have hab : a ≠ b := by rintro rfl; exact hnca hcb
  have hac : a ≠ c := by rintro rfl; exact hndb (isTrans_iff.mp hT hda hcb)
  have had : a ≠ d := by rintro rfl; exact haa hda
  have hbc : b ≠ c := by rintro rfl; exact hcc hcb
  have hbd : b ≠ d := by rintro rfl; exact hnca (isTrans_iff.mp hT hcb hda)
  have hcd : c ≠ d := by rintro rfl; exact hndb hcb
  rw [isLeftSerial_iff] at hnLS
  push Not at hnLS
  obtain ⟨u, hu⟩ := hnLS
  rw [isSerial_iff] at hnS
  push Not at hnS
  obtain ⟨v, hv⟩ := hnS
  have huf : (u, f) ∈ R :=
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hff u).resolve_right (hu f)
  have hfv : (f, v) ∈ R :=
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hff v).resolve_left (hv f)
  have huv : (u, v) ∈ R := isTrans_iff.mp hT huf hfv
  have hu_cd : u = c ∨ u = d := by
    by_contra hnucd
    push Not at hnucd
    exact false_of_one_refl_four_irrefl_sixth hcard hff haa hbb hcc hdd hab hac had hbc hbd hcd
      (ne_of_forall_notMem_left hu hff) (ne_of_forall_notMem_left hu hda)
      (ne_of_forall_notMem_left hu hcb) hnucd.1 hnucd.2
  have hv_ab : v = a ∨ v = b := by
    by_contra hnvab
    push Not at hnvab
    exact false_of_one_refl_four_irrefl_sixth hcard hff haa hbb hcc hdd hab hac had hbc hbd hcd
      (ne_of_forall_notMem_right hv hff) hnvab.1 hnvab.2
      (ne_of_forall_notMem_right hv hcb) (ne_of_forall_notMem_right hv hda)
  rcases hu_cd with rfl | rfl <;> rcases hv_ab with rfl | rfl
  · exact hnca huv
  · rcases mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hff d with hdf | hfd
    · exact hndb (isTrans_iff.mp hT hdf hfv)
    · exact hnca (isTrans_iff.mp hT (isTrans_iff.mp hT huf hfd) hda)
  · rcases mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hff c with hcf | hfc
    · exact hnca (isTrans_iff.mp hT hcf hfv)
    · exact hndb (isTrans_iff.mp hT (isTrans_iff.mp hT huf hfc) hcb)
  · exact hndb huv

end Law262

/-! ### Transitivity and second semi-order property vs. anti-symmetry, incomp-trans, seriality -/

section Law263

/-- Explicit six-element relation on `Fin 6` (identifying $(a, b, c, d, e, f)$ with
$(0, 1, 2, 3, 4, 5)$) that satisfies the second semi-order property and is transitive, yet is
neither anti-symmetric, incomparability-transitive, left serial, nor right serial. -/
def exm263Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {(2, 1)} ∪ {p : Fin 6 × Fin 6 | 3 ≤ p.1 ∧ p.2 ≠ 3}

/-- Definitional expansion of `exm263Fin6Rel`. -/
lemma exm263Fin6Rel_def :
    exm263Fin6Rel = {(2, 1)} ∪ {p : Fin 6 × Fin 6 | 3 ≤ p.1 ∧ p.2 ≠ 3} := rfl

/-- Coordinate characterization of membership in `exm263Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm263Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm263Fin6Rel ↔ (x = 2 ∧ y = 1) ∨ (3 ≤ x ∧ y ≠ 3) := by
  simp [exm263Fin6Rel_def, Prod.ext_iff]

/-- `exm263Fin6Rel` satisfies the second semi-order property. -/
theorem isSemiOrd2_exm263Fin6Rel : IsSemiOrd2 exm263Fin6Rel := by
  refine isSemiOrd2_iff.mpr fun w x y z hxy hyz ↦ ?_
  rw [mem_exm263Fin6Rel_iff] at hxy hyz
  have hy2 : 2 ≤ y := by rcases hyz with ⟨rfl, -⟩ | ⟨hy, -⟩ <;> omega
  have hx3 : 3 ≤ x ∧ y ≠ 3 := by rcases hxy with ⟨-, rfl⟩ | hxy' <;> omega
  by_cases hw : w = 3
  · subst hw
    exact .inr (.inr (.inl (mem_exm263Fin6Rel_iff.mpr (.inr ⟨le_rfl, hx3.2⟩))))
  · exact .inr (.inl (mem_exm263Fin6Rel_iff.mpr (.inr ⟨hx3.1, hw⟩)))

/-- `exm263Fin6Rel` is transitive. -/
theorem isTrans_exm263Fin6Rel : exm263Fin6Rel.IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rw [mem_exm263Fin6Rel_iff] at hxy hyz ⊢
  have hy2 : 2 ≤ y := by rcases hyz with ⟨rfl, -⟩ | ⟨hy, -⟩ <;> omega
  have hx3 : 3 ≤ x := by rcases hxy with ⟨-, rfl⟩ | ⟨hx, -⟩ <;> omega
  have hz3 : z ≠ 3 := by
    rcases hyz with ⟨-, rfl⟩ | ⟨-, hz⟩
    · decide
    · exact hz
  exact .inr ⟨hx3, hz3⟩

/-- `exm263Fin6Rel` is not anti-symmetric, witnessed by `(4, 5)` and `(5, 4)`. -/
theorem not_isAntisymm_exm263Fin6Rel : ¬ IsAntisymm exm263Fin6Rel := fun h ↦
  isAntisymm_iff.mp h (by simp : ((4 : Fin 6), 5) ∈ exm263Fin6Rel) (by decide) (by simp)

/-- `exm263Fin6Rel` is not incomparability-transitive, since `1` and `0` as well as `0` and
`2` are incomparable whereas `(2, 1) ∈ exm263Fin6Rel`. -/
theorem not_isIncompTrans_exm263Fin6Rel : ¬ IsIncompTrans exm263Fin6Rel := fun h ↦
  (isIncompTrans_iff.mp h (x := 1) (y := 0) (z := 2) (by simp) (by simp) (by simp) (by simp)).2
    (by simp)

/-- `exm263Fin6Rel` is not left serial, since `3` has no predecessor. -/
theorem not_isLeftSerial_exm263Fin6Rel : ¬ IsLeftSerial exm263Fin6Rel := by
  intro h
  obtain ⟨x, hx⟩ := isLeftSerial_iff.mp h 3
  rcases mem_exm263Fin6Rel_iff.mp hx with ⟨-, h3⟩ | ⟨-, h3⟩
  · exact absurd h3 (by decide)
  · exact h3 rfl

/-- `exm263Fin6Rel` is not right serial, since `0` has no successor. -/
theorem not_isSerial_exm263Fin6Rel : ¬ exm263Fin6Rel.IsSerial := by
  intro h
  obtain ⟨y, hy⟩ := isSerial_iff.mp h 0
  rcases mem_exm263Fin6Rel_iff.mp hy with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
    exact absurd h0 (by decide)

/-- Combined property profile of the six-element counterexample `exm263Fin6Rel`. -/
theorem exm263Fin6Rel_counterexample :
    IsSemiOrd2 exm263Fin6Rel ∧ exm263Fin6Rel.IsTrans ∧ ¬ IsAntisymm exm263Fin6Rel ∧
      ¬ IsIncompTrans exm263Fin6Rel ∧ ¬ IsLeftSerial exm263Fin6Rel ∧
      ¬ exm263Fin6Rel.IsSerial :=
  ⟨isSemiOrd2_exm263Fin6Rel, isTrans_exm263Fin6Rel, not_isAntisymm_exm263Fin6Rel,
    not_isIncompTrans_exm263Fin6Rel, not_isLeftSerial_exm263Fin6Rel,
    not_isSerial_exm263Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive relation `R : SetRel X X`
satisfying the second semi-order property is anti-symmetric, incomparability-transitive, left
serial, or right serial. -/
theorem law263_of_enatCard_le_five {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hT : R.IsTrans) (hS2 : IsSemiOrd2 R) :
    IsAntisymm R ∨ IsIncompTrans R ∨ IsLeftSerial R ∨ R.IsSerial := by
  by_contra h
  push Not at h
  rcases h with ⟨hnAnti, hnIT, hnLS, hnS⟩
  obtain ⟨e, f, a, b, c, -, -, hee, hff, hef, hba, hac, hcb, haa, hbb, hcc, hab, hac_ne, hbc⟩ :=
    exists_five_of_not_isAntisymm_of_not_isIncompTrans hT hS2 hnAnti hnIT
  rw [isLeftSerial_iff] at hnLS
  push Not at hnLS
  obtain ⟨u, hu⟩ := hnLS
  rw [isSerial_iff] at hnS
  push Not at hnS
  obtain ⟨v, hv⟩ := hnS
  have hue : (u, e) ∈ R :=
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hee u).resolve_right (hu e)
  have hev : (e, v) ∈ R :=
    (mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hee v).resolve_left (hv e)
  have huv : (u, v) ∈ R := isTrans_iff.mp hT hue hev
  have hu_ac : u = a ∨ u = c := by
    by_contra hnuac
    push Not at hnuac
    exact false_of_two_refl_three_irrefl_sixth hcard hee hff hef haa hbb hcc hab hac_ne hbc
      (ne_of_forall_notMem_left hu hee) (ne_of_forall_notMem_left hu hff)
      hnuac.1 (ne_of_forall_notMem_left hu hcb) hnuac.2
  have hv_ab : v = a ∨ v = b := by
    by_contra hnvab
    push Not at hnvab
    exact false_of_two_refl_three_irrefl_sixth hcard hee hff hef haa hbb hcc hab hac_ne hbc
      (ne_of_forall_notMem_right hv hee) (ne_of_forall_notMem_right hv hff)
      hnvab.1 hnvab.2 (ne_of_forall_notMem_right hv hcb)
  rcases hu_ac with rfl | rfl <;> rcases hv_ab with rfl | rfl
  · exact haa huv
  · exact (incomp_iff.mp hba).2 huv
  · exact (incomp_iff.mp hac).2 huv
  · rcases mem_or_mem_of_isSemiOrd2_of_mem_diag hS2 hee a with hae | hea
    · exact (incomp_iff.mp hba).2 (isTrans_iff.mp hT hae hev)
    · exact (incomp_iff.mp hac).2 (isTrans_iff.mp hT hue hea)

end Law263

/-! ### Transitivity, second semi-order, and seriality vs. anti-symmetry and incomp-trans -/

section Law264

/-- Explicit six-element relation on `Fin 6` (identifying $(a, b, c, d, e, f)$ with
$(0, 1, 2, 3, 4, 5)$) that satisfies the second semi-order property and is transitive, left serial,
and right serial, yet is neither anti-symmetric nor incomparability-transitive. -/
def exm264Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {(2, 1)} ∪ {p : Fin 6 × Fin 6 | p.1 = 3 ∨ p.1 = 4} ∪ {p : Fin 6 × Fin 6 | p.2 = 5}

/-- Definitional expansion of `exm264Fin6Rel`. -/
lemma exm264Fin6Rel_def :
    exm264Fin6Rel =
      {(2, 1)} ∪ {p : Fin 6 × Fin 6 | p.1 = 3 ∨ p.1 = 4} ∪ {p : Fin 6 × Fin 6 | p.2 = 5} := rfl

/-- Coordinate characterization of membership in `exm264Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm264Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm264Fin6Rel ↔ (x = 2 ∧ y = 1) ∨ x = 3 ∨ x = 4 ∨ y = 5 := by
  simp [exm264Fin6Rel_def, Prod.ext_iff, or_assoc]

/-- `exm264Fin6Rel` satisfies the second semi-order property. -/
theorem isSemiOrd2_exm264Fin6Rel : IsSemiOrd2 exm264Fin6Rel := by
  refine isSemiOrd2_iff.mpr fun w x y z hxy hyz ↦ ?_
  rw [mem_exm264Fin6Rel_iff] at hxy hyz
  rcases hxy with ⟨-, rfl⟩ | rfl | rfl | rfl
  · rcases hyz with ⟨h12, -⟩ | h13 | h14 | rfl
    · exact absurd h12 (by decide)
    · exact absurd h13 (by decide)
    · exact absurd h14 (by decide)
    · exact .inr (.inr (.inr (.inr (.inl (by simp)))))
  · exact .inr (.inl (by simp))
  · exact .inr (.inl (by simp))
  · rcases hyz with ⟨h52, -⟩ | h53 | h54 | rfl
    · exact absurd h52 (by decide)
    · exact absurd h53 (by decide)
    · exact absurd h54 (by decide)
    · exact .inr (.inr (.inr (.inr (.inl (by simp)))))

/-- `exm264Fin6Rel` is transitive. -/
theorem isTrans_exm264Fin6Rel : exm264Fin6Rel.IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rw [mem_exm264Fin6Rel_iff] at hxy hyz ⊢
  rcases hxy with ⟨rfl, rfl⟩ | rfl | rfl | rfl
  · rcases hyz with ⟨h12, -⟩ | h13 | h14 | rfl
    · exact absurd h12 (by decide)
    · exact absurd h13 (by decide)
    · exact absurd h14 (by decide)
    · exact .inr (.inr (.inr rfl))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · rcases hyz with ⟨h52, -⟩ | h53 | h54 | rfl
    · exact absurd h52 (by decide)
    · exact absurd h53 (by decide)
    · exact absurd h54 (by decide)
    · exact .inr (.inr (.inr rfl))

/-- `exm264Fin6Rel` is left serial, since `3` is a predecessor of every element. -/
theorem isLeftSerial_exm264Fin6Rel : IsLeftSerial exm264Fin6Rel :=
  isLeftSerial_iff.mpr fun y ↦ ⟨3, by simp⟩

/-- `exm264Fin6Rel` is right serial, since `5` is a successor of every element. -/
theorem isSerial_exm264Fin6Rel : exm264Fin6Rel.IsSerial :=
  isSerial_iff.mpr fun x ↦ ⟨5, by simp⟩

/-- `exm264Fin6Rel` is not anti-symmetric, witnessed by `(4, 3)` and `(3, 4)`. -/
theorem not_isAntisymm_exm264Fin6Rel : ¬ IsAntisymm exm264Fin6Rel := fun h ↦
  isAntisymm_iff.mp h (by simp : ((4 : Fin 6), 3) ∈ exm264Fin6Rel) (by decide) (by simp)

/-- `exm264Fin6Rel` is not incomparability-transitive, since `1` and `0` as well as `0` and
`2` are incomparable whereas `(2, 1) ∈ exm264Fin6Rel`. -/
theorem not_isIncompTrans_exm264Fin6Rel : ¬ IsIncompTrans exm264Fin6Rel := fun h ↦
  (isIncompTrans_iff.mp h (x := 1) (y := 0) (z := 2) (by simp) (by simp) (by simp) (by simp)).2
    (by simp)

/-- Combined property profile of the six-element counterexample `exm264Fin6Rel`. -/
theorem exm264Fin6Rel_counterexample :
    IsSemiOrd2 exm264Fin6Rel ∧ exm264Fin6Rel.IsTrans ∧ IsLeftSerial exm264Fin6Rel ∧
      exm264Fin6Rel.IsSerial ∧ ¬ IsAntisymm exm264Fin6Rel ∧ ¬ IsIncompTrans exm264Fin6Rel :=
  ⟨isSemiOrd2_exm264Fin6Rel, isTrans_exm264Fin6Rel, isLeftSerial_exm264Fin6Rel,
    isSerial_exm264Fin6Rel, not_isAntisymm_exm264Fin6Rel, not_isIncompTrans_exm264Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive, left serial, and right serial
relation `R : SetRel X X` satisfying the second semi-order property is either anti-symmetric or
incomparability-transitive. -/
theorem law264_of_enatCard_le_five {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hT : R.IsTrans) (hS2 : IsSemiOrd2 R) (hLS : IsLeftSerial R) (hS : R.IsSerial) :
    IsAntisymm R ∨ IsIncompTrans R := by
  by_contra h
  push Not at h
  rcases h with ⟨hnAnti, hnIT⟩
  obtain ⟨e, f, a, b, c, hef_mem, hfe_mem, hee, hff, hef, -, -, -, haa, hbb, hcc, hab, hac, hbc⟩ :=
    exists_five_of_not_isAntisymm_of_not_isIncompTrans hT hS2 hnAnti hnIT
  obtain ⟨l, hla, hll⟩ :=
    exists_refl_pred_of_isTrans_of_isLeftSerial (finite_of_enatCard_le_natCast hcard) hT hLS a
  obtain ⟨r, har, hrr⟩ :=
    exists_refl_succ_of_isTrans_of_isSerial (finite_of_enatCard_le_natCast hcard) hT hS a
  have hl_ef : l = e ∨ l = f := by
    by_contra hnl
    push Not at hnl
    exact false_of_two_refl_three_irrefl_sixth hcard hee hff hef haa hbb hcc hab hac hbc
      hnl.1 hnl.2 (ne_of_mem_notMem_diag hll haa) (ne_of_mem_notMem_diag hll hbb)
      (ne_of_mem_notMem_diag hll hcc)
  have hr_ef : r = e ∨ r = f := by
    by_contra hnr
    push Not at hnr
    exact false_of_two_refl_three_irrefl_sixth hcard hee hff hef haa hbb hcc hab hac hbc
      hnr.1 hnr.2 (ne_of_mem_notMem_diag hrr haa) (ne_of_mem_notMem_diag hrr hbb)
      (ne_of_mem_notMem_diag hrr hcc)
  have hea : (e, a) ∈ R := by
    rcases hl_ef with rfl | rfl
    · exact hla
    · exact isTrans_iff.mp hT hef_mem hla
  have hae : (a, e) ∈ R := by
    rcases hr_ef with rfl | rfl
    · exact har
    · exact isTrans_iff.mp hT har hfe_mem
  exact haa (isTrans_iff.mp hT hae hea)

end Law264

/-! ### Transitivity and seriality vs. anti-symmetry, semi-connexity, and density -/

section Law268

/-- Explicit six-element relation on `Fin 6` (identifying $(a, b, c, d, e, f)$ with
$(0, 1, 2, 3, 4, 5)$) that is transitive, left serial, and right serial, yet is neither
anti-symmetric, semi-connex, nor dense. -/
def exm268Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  ({0, 1} : Set (Fin 6)) ×ˢ ({0, 1} : Set (Fin 6)) ∪
    {(2, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (5, 5)}

/-- Definitional expansion of `exm268Fin6Rel`. -/
lemma exm268Fin6Rel_def :
    exm268Fin6Rel =
      ({0, 1} : Set (Fin 6)) ×ˢ ({0, 1} : Set (Fin 6)) ∪
        {(2, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (5, 5)} := rfl

/-- Coordinate characterization of membership in `exm268Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm268Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm268Fin6Rel ↔
      (x ≤ 1 ∧ y ≤ 1) ∨ (2 ≤ x ∧ x < y) ∨ (x = 2 ∧ y = 2) ∨ (x = 5 ∧ y = 5) := by
  fin_cases x <;> fin_cases y <;> simp [exm268Fin6Rel_def]

/-- `exm268Fin6Rel` is transitive. -/
theorem isTrans_exm268Fin6Rel : exm268Fin6Rel.IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rw [mem_exm268Fin6Rel_iff] at hxy hyz ⊢
  rcases hxy with ⟨hx1, hy1⟩ | ⟨hx2, hxy_lt⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hyz with ⟨-, hz1⟩ | ⟨hy2, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl ⟨hx1, hz1⟩
    · omega
    · exact absurd hy1 (by decide)
    · exact absurd hy1 (by decide)
  · rcases hyz with ⟨hy1, -⟩ | ⟨-, hyz_lt⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact .inr (.inl ⟨hx2, lt_trans hxy_lt hyz_lt⟩)
    · omega
    · exact .inr (.inl ⟨hx2, hxy_lt⟩)
  · exact hyz
  · rcases hyz with ⟨h51, -⟩ | ⟨-, h5z⟩ | ⟨h52, -⟩ | ⟨-, rfl⟩
    · exact absurd h51 (by decide)
    · omega
    · exact absurd h52 (by decide)
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- `exm268Fin6Rel` is left serial, since `0` precedes `{0, 1}` and `2` precedes
`{2, 3, 4, 5}`. -/
theorem isLeftSerial_exm268Fin6Rel : IsLeftSerial exm268Fin6Rel := by
  refine isLeftSerial_iff.mpr fun y ↦ ?_
  by_cases hy : y ≤ 1
  · exact ⟨0, mem_exm268Fin6Rel_iff.mpr (.inl ⟨by decide, hy⟩)⟩
  · by_cases hy2 : y = 2
    · subst hy2; exact ⟨2, by simp⟩
    · exact ⟨2, mem_exm268Fin6Rel_iff.mpr (.inr (.inl ⟨le_rfl, by omega⟩))⟩

/-- `exm268Fin6Rel` is right serial, since `0` succeeds `{0, 1}` and `5` succeeds
`{2, 3, 4, 5}`. -/
theorem isSerial_exm268Fin6Rel : exm268Fin6Rel.IsSerial := by
  refine isSerial_iff.mpr fun x ↦ ?_
  by_cases hx : x ≤ 1
  · exact ⟨0, mem_exm268Fin6Rel_iff.mpr (.inl ⟨hx, by decide⟩)⟩
  · by_cases hx5 : x = 5
    · subst hx5; exact ⟨5, by simp⟩
    · exact ⟨5, mem_exm268Fin6Rel_iff.mpr (.inr (.inl ⟨by omega, by omega⟩))⟩

/-- `exm268Fin6Rel` is not anti-symmetric, witnessed by `(0, 1)` and `(1, 0)`. -/
theorem not_isAntisymm_exm268Fin6Rel : ¬ IsAntisymm exm268Fin6Rel := fun h ↦
  isAntisymm_iff.mp h (by simp : ((0 : Fin 6), 1) ∈ exm268Fin6Rel) (by decide) (by simp)

/-- `exm268Fin6Rel` is not semi-connex, since `0` and `2` are distinct and incomparable. -/
theorem not_isSemiConnex_exm268Fin6Rel : ¬ IsSemiConnex exm268Fin6Rel := by
  intro h
  rcases isSemiConnex_iff.mp h 0 2 with h02 | h20 | h02_eq
  · exact (by simp : ((0 : Fin 6), 2) ∉ exm268Fin6Rel) h02
  · exact (by simp : ((2 : Fin 6), 0) ∉ exm268Fin6Rel) h20
  · exact absurd h02_eq (by decide)

/-- `exm268Fin6Rel` is not dense, since `(3, 4)` admits no intermediate element. -/
theorem not_isDense_exm268Fin6Rel : ¬ IsDense exm268Fin6Rel := by
  intro h
  obtain ⟨y, h3y, hy4⟩ := isDense_iff_exists.mp h (by simp : ((3 : Fin 6), 4) ∈ exm268Fin6Rel)
  rw [mem_exm268Fin6Rel_iff] at h3y hy4
  rcases h3y with ⟨h31, -⟩ | ⟨-, h3y_lt⟩ | ⟨h32, -⟩ | ⟨h35, -⟩
  · exact absurd h31 (by decide)
  · rcases hy4 with ⟨hy1, -⟩ | ⟨-, hy4_lt⟩ | ⟨-, h42⟩ | ⟨-, h45⟩
    · have h1 := Fin.lt_def.mp h3y_lt
      have h2 := Fin.le_def.mp hy1
      omega
    · have h1 := Fin.lt_def.mp h3y_lt
      have h2 := Fin.lt_def.mp hy4_lt
      omega
    · exact absurd h42 (by decide)
    · exact absurd h45 (by decide)
  · exact absurd h32 (by decide)
  · exact absurd h35 (by decide)

/-- Combined property profile of the six-element counterexample `exm268Fin6Rel`. -/
theorem exm268Fin6Rel_counterexample :
    exm268Fin6Rel.IsTrans ∧ IsLeftSerial exm268Fin6Rel ∧ exm268Fin6Rel.IsSerial ∧
      ¬ IsAntisymm exm268Fin6Rel ∧ ¬ IsSemiConnex exm268Fin6Rel ∧ ¬ IsDense exm268Fin6Rel :=
  ⟨isTrans_exm268Fin6Rel, isLeftSerial_exm268Fin6Rel, isSerial_exm268Fin6Rel,
    not_isAntisymm_exm268Fin6Rel, not_isSemiConnex_exm268Fin6Rel, not_isDense_exm268Fin6Rel⟩

private lemma false_of_clique_chain_refl_succ {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 5) (hT : R.IsTrans) (hnSC : ¬ IsSemiConnex R) {e f r c d : X}
    (hee : (e, e) ∈ R) (hff : (f, f) ∈ R) (hrr : (r, r) ∈ R)
    (hef_mem : (e, f) ∈ R) (hfe_mem : (f, e) ∈ R) (hef : e ≠ f) (hre : r ≠ e) (hrf : r ≠ f)
    (hcc : (c, c) ∉ R) (hdd : (d, d) ∉ R) (hcd : c ≠ d)
    (hec : (e, c) ∈ R) (hcd_mem : (c, d) ∈ R) (hdr : (d, r) ∈ R) : False := by
  have hfc : (f, c) ∈ R := isTrans_iff.mp hT hfe_mem hec
  have hed : (e, d) ∈ R := isTrans_iff.mp hT hec hcd_mem
  have hfd : (f, d) ∈ R := isTrans_iff.mp hT hfc hcd_mem
  have hcr : (c, r) ∈ R := isTrans_iff.mp hT hcd_mem hdr
  have her : (e, r) ∈ R := isTrans_iff.mp hT hed hdr
  have hfr : (f, r) ∈ R := isTrans_iff.mp hT hfd hdr
  rw [isSemiConnex_iff] at hnSC
  push Not at hnSC
  obtain ⟨u, v, hnuv, hnvu, huv_ne⟩ := hnSC
  by_cases hu_mem : u = e ∨ u = f ∨ u = r ∨ u = c ∨ u = d
  · by_cases hv_mem : v = e ∨ v = f ∨ v = r ∨ v = c ∨ v = d
    · rcases hu_mem with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv_mem with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact huv_ne rfl
        | exact hnuv hef_mem | exact hnvu hef_mem
        | exact hnuv her | exact hnvu her
        | exact hnuv hec | exact hnvu hec
        | exact hnuv hed | exact hnvu hed
        | exact hnuv hfr | exact hnvu hfr
        | exact hnuv hfc | exact hnvu hfc
        | exact hnuv hfd | exact hnvu hfd
        | exact hnuv hcr | exact hnvu hcr
        | exact hnuv hdr | exact hnvu hdr
        | exact hnuv hcd_mem | exact hnvu hcd_mem
    · push Not at hv_mem
      rcases hv_mem with ⟨hve, hvf, hvr, hvc, hvd⟩
      exact false_of_three_refl_two_irrefl_sixth hcard hee hff hrr hef hre.symm hrf.symm
        hcc hdd hcd hve hvf hvr hvc hvd
  · push Not at hu_mem
    rcases hu_mem with ⟨hue, huf, hur, huc, hud⟩
    exact false_of_three_refl_two_irrefl_sixth hcard hee hff hrr hef hre.symm hrf.symm
      hcc hdd hcd hue huf hur huc hud

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive, left serial, and right serial
relation `R : SetRel X X` is anti-symmetric, semi-connex, or dense. -/
theorem law268_of_enatCard_le_five {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hT : R.IsTrans) (hLS : IsLeftSerial R) (hS : R.IsSerial) :
    IsAntisymm R ∨ IsSemiConnex R ∨ IsDense R := by
  by_contra h
  push Not at h
  rcases h with ⟨hnAnti, hnSC, hnD⟩
  rw [isAntisymm_iff] at hnAnti
  push Not at hnAnti
  obtain ⟨e, f, hef_mem, hef, hfe_mem⟩ := hnAnti
  have hee : (e, e) ∈ R := isTrans_iff.mp hT hef_mem hfe_mem
  have hff : (f, f) ∈ R := isTrans_iff.mp hT hfe_mem hef_mem
  rw [isDense_iff_exists] at hnD
  push Not at hnD
  obtain ⟨c, d, hcd_mem, hnodense⟩ := hnD
  have hcc : (c, c) ∉ R := fun hc ↦ hnodense c hc hcd_mem
  have hdd : (d, d) ∉ R := fun hd ↦ hnodense d hcd_mem hd
  have hcd : c ≠ d := by rintro rfl; exact hcc hcd_mem
  obtain ⟨l, hlc, hll⟩ :=
    exists_refl_pred_of_isTrans_of_isLeftSerial (finite_of_enatCard_le_natCast hcard) hT hLS c
  obtain ⟨r, hdr, hrr⟩ :=
    exists_refl_succ_of_isTrans_of_isSerial (finite_of_enatCard_le_natCast hcard) hT hS d
  have hnrl : (r, l) ∉ R := fun hrl ↦
    hcc (isTrans_iff.mp hT hcd_mem (isTrans_iff.mp hT hdr (isTrans_iff.mp hT hrl hlc)))
  have hlr : l ≠ r := by rintro rfl; exact hnrl hll
  by_cases hl_ef : l = e ∨ l = f
  · have hre : r ≠ e := by
      rintro rfl; rcases hl_ef with rfl | rfl <;> [exact hnrl hee; exact hnrl hef_mem]
    have hrf : r ≠ f := by
      rintro rfl; rcases hl_ef with rfl | rfl <;> [exact hnrl hfe_mem; exact hnrl hff]
    have hec : (e, c) ∈ R := by
      rcases hl_ef with rfl | rfl
      · exact hlc
      · exact isTrans_iff.mp hT hef_mem hlc
    exact false_of_clique_chain_refl_succ hcard hT hnSC hee hff hrr hef_mem hfe_mem hef hre hrf
      hcc hdd hcd hec hcd_mem hdr
  · push Not at hl_ef
    rcases hl_ef with ⟨hle, hlf⟩
    by_cases hr_ef : r = e ∨ r = f
    · have hde : (d, e) ∈ R := by
        rcases hr_ef with rfl | rfl
        · exact hdr
        · exact isTrans_iff.mp hT hdr hfe_mem
      exact false_of_clique_chain_refl_succ (R := R.inv) hcard (isTrans_inv.mpr hT)
        (mt isSemiConnex_inv.mp hnSC) hee hff hll hfe_mem hef_mem hef hle hlf
        hdd hcc hcd.symm hde hcd_mem hlc
    · push Not at hr_ef
      rcases hr_ef with ⟨hre, hrf⟩
      exact false_of_three_refl_two_irrefl_sixth hcard hee hff hll hef hle.symm hlf.symm
        hcc hdd hcd hre hrf hlr.symm (ne_of_mem_notMem_diag hrr hcc)
        (ne_of_mem_notMem_diag hrr hdd)

end Law268

/-! ### Transitivity and seriality vs. first semi-order property, anti-symmetry, and density -/

section Law266

/-- Explicit six-element relation on `Fin 6` (identifying $(a, b, c, d, e, f)$ with
$(0, 1, 2, 3, 4, 5)$) that is transitive, left serial, and right serial, yet is neither
anti-symmetric, dense, nor a model of the first semi-order property. -/
def exm266Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {(1, 1), (2, 0)} ∪ {p : Fin 6 × Fin 6 | (p.1 = 3 ∨ p.1 = 4) ∧ p.2 ≠ 1} ∪
    {p : Fin 6 × Fin 6 | p.2 = 5 ∧ p.1 ≠ 1}

/-- Definitional expansion of `exm266Fin6Rel`. -/
lemma exm266Fin6Rel_def :
    exm266Fin6Rel =
      {(1, 1), (2, 0)} ∪ {p : Fin 6 × Fin 6 | (p.1 = 3 ∨ p.1 = 4) ∧ p.2 ≠ 1} ∪
        {p : Fin 6 × Fin 6 | p.2 = 5 ∧ p.1 ≠ 1} := rfl

/-- Coordinate characterization of membership in `exm266Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm266Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm266Fin6Rel ↔
      (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨ ((x = 3 ∨ x = 4) ∧ y ≠ 1) ∨ (y = 5 ∧ x ≠ 1) := by
  simp [exm266Fin6Rel_def, Prod.ext_iff, or_assoc]

/-- `exm266Fin6Rel` is transitive. -/
theorem isTrans_exm266Fin6Rel : exm266Fin6Rel.IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rw [mem_exm266Fin6Rel_iff] at hxy hyz ⊢
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx34, hy1⟩ | ⟨rfl, hx1⟩
  · rcases hyz with ⟨-, rfl⟩ | ⟨h12, -⟩ | ⟨h13 | h14, -⟩ | ⟨-, h11⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd h12 (by decide)
    · exact absurd h13 (by decide)
    · exact absurd h14 (by decide)
    · exact absurd rfl h11
  · rcases hyz with ⟨h01, -⟩ | ⟨h02, -⟩ | ⟨h03 | h04, -⟩ | ⟨rfl, -⟩
    · exact absurd h01 (by decide)
    · exact absurd h02 (by decide)
    · exact absurd h03 (by decide)
    · exact absurd h04 (by decide)
    · exact .inr (.inr (.inr ⟨rfl, by decide⟩))
  · have hz1 : z ≠ 1 := by
      rcases hyz with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, hz1⟩ | ⟨rfl, -⟩
      · exact absurd rfl hy1
      · decide
      · exact hz1
      · decide
    exact .inr (.inr (.inl ⟨hx34, hz1⟩))
  · rcases hyz with ⟨h51, -⟩ | ⟨h52, -⟩ | ⟨h53 | h54, -⟩ | ⟨rfl, -⟩
    · exact absurd h51 (by decide)
    · exact absurd h52 (by decide)
    · exact absurd h53 (by decide)
    · exact absurd h54 (by decide)
    · exact .inr (.inr (.inr ⟨rfl, hx1⟩))

/-- `exm266Fin6Rel` is left serial, since `1` precedes `1` and `3` precedes every element
distinct from `1`. -/
theorem isLeftSerial_exm266Fin6Rel : IsLeftSerial exm266Fin6Rel := by
  refine isLeftSerial_iff.mpr fun y ↦ ?_
  by_cases hy : y = 1
  · subst hy; exact ⟨1, by simp⟩
  · exact ⟨3, mem_exm266Fin6Rel_iff.mpr (.inr (.inr (.inl ⟨.inl rfl, hy⟩)))⟩

/-- `exm266Fin6Rel` is right serial, since `1` succeeds `1` and `5` succeeds every element
distinct from `1`. -/
theorem isSerial_exm266Fin6Rel : exm266Fin6Rel.IsSerial := by
  refine isSerial_iff.mpr fun x ↦ ?_
  by_cases hx : x = 1
  · subst hx; exact ⟨1, by simp⟩
  · exact ⟨5, mem_exm266Fin6Rel_iff.mpr (.inr (.inr (.inr ⟨rfl, hx⟩)))⟩

/-- `exm266Fin6Rel` is not anti-symmetric, witnessed by `(3, 4)` and `(4, 3)`. -/
theorem not_isAntisymm_exm266Fin6Rel : ¬ IsAntisymm exm266Fin6Rel := fun h ↦
  isAntisymm_iff.mp h (by simp : ((3 : Fin 6), 4) ∈ exm266Fin6Rel) (by decide) (by simp)

/-- `exm266Fin6Rel` is not dense, since `(2, 0)` admits no intermediate element. -/
theorem not_isDense_exm266Fin6Rel : ¬ IsDense exm266Fin6Rel := by
  intro h
  obtain ⟨y, h2y, hy0⟩ := isDense_iff_exists.mp h (by simp : ((2 : Fin 6), 0) ∈ exm266Fin6Rel)
  rw [mem_exm266Fin6Rel_iff] at h2y hy0
  rcases h2y with ⟨h21, -⟩ | ⟨-, rfl⟩ | ⟨h23 | h24, -⟩ | ⟨rfl, -⟩
  · exact absurd h21 (by decide)
  · simp at hy0
  · exact absurd h23 (by decide)
  · exact absurd h24 (by decide)
  · simp at hy0

/-- `exm266Fin6Rel` does not satisfy the first semi-order property, witnessed by `(1, 1)`,
incomparable `1` and `2`, and `(2, 0)` without `(1, 0)`. -/
theorem not_isSemiOrd1_exm266Fin6Rel : ¬ IsSemiOrd1 exm266Fin6Rel := fun h ↦
  (by simp : ((1 : Fin 6), 0) ∉ exm266Fin6Rel)
    (isSemiOrd1_iff.mp h (x := 1) (y := 2) (by simp) (by simp) (by simp) (by simp))

/-- Combined property profile of the six-element counterexample `exm266Fin6Rel`. -/
theorem exm266Fin6Rel_counterexample :
    exm266Fin6Rel.IsTrans ∧ IsLeftSerial exm266Fin6Rel ∧ exm266Fin6Rel.IsSerial ∧
      ¬ IsAntisymm exm266Fin6Rel ∧ ¬ IsDense exm266Fin6Rel ∧ ¬ IsSemiOrd1 exm266Fin6Rel :=
  ⟨isTrans_exm266Fin6Rel, isLeftSerial_exm266Fin6Rel, isSerial_exm266Fin6Rel,
    not_isAntisymm_exm266Fin6Rel, not_isDense_exm266Fin6Rel, not_isSemiOrd1_exm266Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive, left serial, and right serial
relation `R : SetRel X X` satisfies the first semi-order property, is anti-symmetric, or is dense.
-/
theorem law266_of_enatCard_le_five {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hT : R.IsTrans) (hLS : IsLeftSerial R) (hS : R.IsSerial) :
    IsSemiOrd1 R ∨ IsAntisymm R ∨ IsDense R := by
  rcases law268_of_enatCard_le_five hcard hT hLS hS with hAnti | hSC | hD
  · exact .inr (.inl hAnti)
  · refine .inl (isSemiOrd1_iff.mpr fun w x y z hwx hnxy hnyx hyz ↦ ?_)
    rcases isSemiConnex_iff.mp hSC x y with hxy | hyx | rfl
    · exact absurd hxy hnxy
    · exact absurd hyx hnyx
    · exact isTrans_iff.mp hT hwx hyz
  · exact .inr (.inr hD)

end Law266

/-! ### Transitivity and incomparability-transitivity vs. anti-symmetry, semi-connexity, density,
seriality -/

section Law271

/-- Explicit six-element relation on `Fin 6` (identifying $(d, f, c, e, a, b)$ with
$(0, 1, 2, 3, 4, 5)$) that is transitive and incomparability-transitive, yet is neither
anti-symmetric, semi-connex, dense, left serial, nor right serial. -/
def exm271Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {(2, 0), (2, 1)} ∪ {p : Fin 6 × Fin 6 | 3 ≤ p.1 ∧ p.2 ≠ 3}

/-- Definitional expansion of `exm271Fin6Rel`. -/
lemma exm271Fin6Rel_def :
    exm271Fin6Rel = {(2, 0), (2, 1)} ∪ {p : Fin 6 × Fin 6 | 3 ≤ p.1 ∧ p.2 ≠ 3} := rfl

/-- Coordinate characterization of membership in `exm271Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm271Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm271Fin6Rel ↔ (x = 2 ∧ y ≤ 1) ∨ (3 ≤ x ∧ y ≠ 3) := by
  fin_cases x <;> fin_cases y <;> simp [exm271Fin6Rel_def]

private lemma exm271Fin6Rel_incomp_iff {x y : Fin 6} :
    Incomp exm271Fin6Rel x y ↔ (x ≤ 1 ∧ y ≤ 1) ∨ (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) := by
  rw [incomp_iff]
  fin_cases x <;> fin_cases y <;> simp

/-- `exm271Fin6Rel` is transitive. -/
theorem isTrans_exm271Fin6Rel : exm271Fin6Rel.IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rw [mem_exm271Fin6Rel_iff] at hxy hyz ⊢
  have hy2 : 2 ≤ y := by rcases hyz with ⟨rfl, -⟩ | ⟨hy, -⟩ <;> omega
  have hx3 : 3 ≤ x := by rcases hxy with ⟨-, hy1⟩ | ⟨hx, -⟩ <;> omega
  have hz3 : z ≠ 3 := by
    rcases hyz with ⟨-, hz1⟩ | ⟨-, hz⟩
    · omega
    · exact hz
  exact .inr ⟨hx3, hz3⟩

/-- `exm271Fin6Rel` is incomparability-transitive. -/
theorem isIncompTrans_exm271Fin6Rel : IsIncompTrans exm271Fin6Rel := by
  refine isIncompTrans_iff_incomp.mpr fun x y z hxy hyz ↦ ?_
  rw [exm271Fin6Rel_incomp_iff] at hxy hyz ⊢
  rcases hxy with ⟨hx1, hy1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hyz with ⟨-, hz1⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl ⟨hx1, hz1⟩
    · exact absurd hy1 (by decide)
    · exact absurd hy1 (by decide)
  · rcases hyz with ⟨h21, -⟩ | ⟨-, rfl⟩ | ⟨h23, -⟩
    · exact absurd h21 (by decide)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact absurd h23 (by decide)
  · rcases hyz with ⟨h31, -⟩ | ⟨h32, -⟩ | ⟨-, rfl⟩
    · exact absurd h31 (by decide)
    · exact absurd h32 (by decide)
    · exact .inr (.inr ⟨rfl, rfl⟩)

/-- `exm271Fin6Rel` is not anti-symmetric, witnessed by `(4, 5)` and `(5, 4)`. -/
theorem not_isAntisymm_exm271Fin6Rel : ¬ IsAntisymm exm271Fin6Rel := fun h ↦
  isAntisymm_iff.mp h (by simp : ((4 : Fin 6), 5) ∈ exm271Fin6Rel) (by decide) (by simp)

/-- `exm271Fin6Rel` is not semi-connex, since `0` and `1` are distinct and incomparable. -/
theorem not_isSemiConnex_exm271Fin6Rel : ¬ IsSemiConnex exm271Fin6Rel := by
  intro h
  rcases isSemiConnex_iff.mp h 0 1 with h01 | h10 | h01_eq
  · exact (by simp : ((0 : Fin 6), 1) ∉ exm271Fin6Rel) h01
  · exact (by simp : ((1 : Fin 6), 0) ∉ exm271Fin6Rel) h10
  · exact absurd h01_eq (by decide)

/-- `exm271Fin6Rel` is not dense, since `(2, 1)` admits no intermediate element. -/
theorem not_isDense_exm271Fin6Rel : ¬ IsDense exm271Fin6Rel := by
  intro h
  obtain ⟨y, h2y, hy1⟩ := isDense_iff_exists.mp h (by simp : ((2 : Fin 6), 1) ∈ exm271Fin6Rel)
  rw [mem_exm271Fin6Rel_iff] at h2y hy1
  rcases h2y with ⟨-, hy_le⟩ | ⟨h23, -⟩
  · rcases hy1 with ⟨rfl, -⟩ | ⟨hy3, -⟩ <;> omega
  · exact absurd h23 (by decide)

/-- `exm271Fin6Rel` is not left serial, since `3` has no predecessor. -/
theorem not_isLeftSerial_exm271Fin6Rel : ¬ IsLeftSerial exm271Fin6Rel := by
  intro h
  obtain ⟨x, hx⟩ := isLeftSerial_iff.mp h 3
  rcases mem_exm271Fin6Rel_iff.mp hx with ⟨-, h3⟩ | ⟨-, h3⟩
  · exact absurd h3 (by decide)
  · exact h3 rfl

/-- `exm271Fin6Rel` is not right serial, since `1` has no successor. -/
theorem not_isSerial_exm271Fin6Rel : ¬ exm271Fin6Rel.IsSerial := by
  intro h
  obtain ⟨y, hy⟩ := isSerial_iff.mp h 1
  rcases mem_exm271Fin6Rel_iff.mp hy with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    exact absurd h1 (by decide)

/-- Combined property profile of the six-element counterexample `exm271Fin6Rel`. -/
theorem exm271Fin6Rel_counterexample :
    exm271Fin6Rel.IsTrans ∧ IsIncompTrans exm271Fin6Rel ∧ ¬ IsAntisymm exm271Fin6Rel ∧
      ¬ IsSemiConnex exm271Fin6Rel ∧ ¬ IsDense exm271Fin6Rel ∧
      ¬ IsLeftSerial exm271Fin6Rel ∧ ¬ exm271Fin6Rel.IsSerial :=
  ⟨isTrans_exm271Fin6Rel, isIncompTrans_exm271Fin6Rel, not_isAntisymm_exm271Fin6Rel,
    not_isSemiConnex_exm271Fin6Rel, not_isDense_exm271Fin6Rel,
    not_isLeftSerial_exm271Fin6Rel, not_isSerial_exm271Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive and incomparability-transitive
relation `R : SetRel X X` is anti-symmetric, semi-connex, dense, left serial, or right serial. -/
theorem law271_of_enatCard_le_five {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hT : R.IsTrans) (hIT : IsIncompTrans R) :
    IsAntisymm R ∨ IsSemiConnex R ∨ IsDense R ∨ IsLeftSerial R ∨ R.IsSerial := by
  by_contra h
  push Not at h
  rcases h with ⟨hnAnti, hnSC, hnD, hnLS, hnS⟩
  rw [isAntisymm_iff] at hnAnti
  push Not at hnAnti
  obtain ⟨p, q, hpq_mem, hpq, hqp_mem⟩ := hnAnti
  have hpp : (p, p) ∈ R := isTrans_iff.mp hT hpq_mem hqp_mem
  have hqq : (q, q) ∈ R := isTrans_iff.mp hT hqp_mem hpq_mem
  rw [isSemiConnex_iff] at hnSC
  push Not at hnSC
  obtain ⟨d, f, hndf, hnfd, hdf⟩ := hnSC
  have hdd : (d, d) ∉ R := fun hd ↦
    (mem_or_mem_of_isIncompTrans_of_mem_diag hIT hd f).elim hnfd hndf
  have hff : (f, f) ∉ R := fun hf ↦
    (mem_or_mem_of_isIncompTrans_of_mem_diag hIT hf d).elim hndf hnfd
  have hpdf : ((p, d) ∈ R ∧ (p, f) ∈ R) ∨ ((d, p) ∈ R ∧ (f, p) ∈ R) := by
    rcases mem_or_mem_of_isIncompTrans_of_mem_diag hIT hpp d with hdp | hpd <;>
      rcases mem_or_mem_of_isIncompTrans_of_mem_diag hIT hpp f with hfp | hpf
    · exact .inr ⟨hdp, hfp⟩
    · exact absurd (isTrans_iff.mp hT hdp hpf) hndf
    · exact absurd (isTrans_iff.mp hT hfp hpd) hnfd
    · exact .inl ⟨hpd, hpf⟩
  rw [isDense_iff_exists] at hnD
  push Not at hnD
  obtain ⟨x, z, hxz_mem, hnodense⟩ := hnD
  have hxx : (x, x) ∉ R := fun hx ↦ hnodense x hx hxz_mem
  have hzz : (z, z) ∉ R := fun hz ↦ hnodense z hxz_mem hz
  have hxz : x ≠ z := by rintro rfl; exact hxx hxz_mem
  have hpxz : ((p, x) ∈ R ∧ (p, z) ∈ R) ∨ ((x, p) ∈ R ∧ (z, p) ∈ R) := by
    rcases mem_or_mem_of_isIncompTrans_of_mem_diag hIT hpp x with hxp | hpx <;>
      rcases mem_or_mem_of_isIncompTrans_of_mem_diag hIT hpp z with hzp | hpz
    · exact .inr ⟨hxp, hzp⟩
    · exact absurd hpz (hnodense p hxp)
    · exact absurd (isTrans_iff.mp hT hxz_mem (isTrans_iff.mp hT hzp hpx)) hxx
    · exact .inl ⟨hpx, hpz⟩
  have h_fifth : ∃ c g : X, (c, c) ∉ R ∧ c ≠ d ∧ c ≠ f ∧ (g = d ∨ g = f) ∧
      ((c = x ∧ g = z) ∨ (c = z ∧ g = x)) := by
    by_cases hx_df : x = d ∨ x = f
    · by_cases hz_df : z = d ∨ z = f
      · rcases hx_df with rfl | rfl <;> rcases hz_df with rfl | rfl
        · exact absurd rfl hxz
        · exact absurd hxz_mem hndf
        · exact absurd hxz_mem hnfd
        · exact absurd rfl hxz
      · push Not at hz_df
        exact ⟨z, x, hzz, hz_df.1, hz_df.2, hx_df, .inr ⟨rfl, rfl⟩⟩
    · push Not at hx_df
      by_cases hz_df : z = d ∨ z = f
      · exact ⟨x, z, hxx, hx_df.1, hx_df.2, hz_df, .inl ⟨rfl, rfl⟩⟩
      · push Not at hz_df
        exact False.elim (false_of_two_refl_three_irrefl_sixth hcard hpp hqq hpq hdd hff hxx
          hdf hx_df.1.symm hx_df.2.symm
          (ne_of_mem_notMem_diag hpp hzz).symm (ne_of_mem_notMem_diag hqq hzz).symm
          hz_df.1 hz_df.2 hxz.symm)
  obtain ⟨c, g, hcc, hcd, hcf, hg_df, hcg_xz⟩ := h_fifth
  have hgg : (g, g) ∉ R := by rcases hg_df with rfl | rfl <;> [exact hdd; exact hff]
  rcases hpxz with ⟨hpx, hpz⟩ | ⟨hxp, hzp⟩
  · have hpc_pg : (p, c) ∈ R ∧ (p, g) ∈ R := by
      rcases hcg_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hpx, hpz⟩; exact ⟨hpz, hpx⟩]
    have hn_gp : (g, p) ∉ R := fun hgp ↦ hgg (isTrans_iff.mp hT hgp hpc_pg.2)
    have hpd_pf : (p, d) ∈ R ∧ (p, f) ∈ R := by
      rcases hpdf with hpdf' | ⟨hdp, hfp⟩
      · exact hpdf'
      · rcases hg_df with rfl | rfl <;> [exact absurd hdp hn_gp; exact absurd hfp hn_gp]
    rw [isLeftSerial_iff] at hnLS
    push Not at hnLS
    obtain ⟨u, hu⟩ := hnLS
    exact false_of_two_refl_three_irrefl_sixth hcard hpp hqq hpq hdd hff hcc
      hdf hcd.symm hcf.symm
      (ne_of_forall_notMem_left hu hpp) (ne_of_forall_notMem_left hu hpq_mem)
      (ne_of_forall_notMem_left hu hpd_pf.1) (ne_of_forall_notMem_left hu hpd_pf.2)
      (ne_of_forall_notMem_left hu hpc_pg.1)
  · have hcp_gp : (c, p) ∈ R ∧ (g, p) ∈ R := by
      rcases hcg_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hxp, hzp⟩; exact ⟨hzp, hxp⟩]
    have hn_pg : (p, g) ∉ R := fun hpg ↦ hgg (isTrans_iff.mp hT hcp_gp.2 hpg)
    have hdp_fp : (d, p) ∈ R ∧ (f, p) ∈ R := by
      rcases hpdf with ⟨hpd, hpf⟩ | hpdf'
      · rcases hg_df with rfl | rfl <;> [exact absurd hpd hn_pg; exact absurd hpf hn_pg]
      · exact hpdf'
    rw [isSerial_iff] at hnS
    push Not at hnS
    obtain ⟨v, hv⟩ := hnS
    exact false_of_two_refl_three_irrefl_sixth hcard hpp hqq hpq hdd hff hcc
      hdf hcd.symm hcf.symm
      (ne_of_forall_notMem_right hv hpp) (ne_of_forall_notMem_right hv hqp_mem)
      (ne_of_forall_notMem_right hv hdp_fp.1) (ne_of_forall_notMem_right hv hdp_fp.2)
      (ne_of_forall_notMem_right hv hcp_gp.1)

end Law271

end Papers.arxiv_1806_05036

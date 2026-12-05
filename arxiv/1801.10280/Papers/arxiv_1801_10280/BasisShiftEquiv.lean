module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.LocallyFinite

import Papers.arxiv_1801_10280.CompTools

/-!
# Basis-Shift Equivalence for Locally Finite and Open-Set Representations

This module formalizes the Section 3 basis-shift computable equivalences `δ_{Γ,α} ≡ δ_{Γ,α'}` and
`δ_{Σ⁰₁(X), α} ≡ δ_{Σ⁰₁(X), α'}` from Robert Kenny, *"Dugundji systems and a retract
characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- `isLFInUnion_shift_iff`, `lfShiftEquiv`, `lfRep2Shift`.
- `isComputableMap_lfRep2_shift`, `isComputableMap_lfRep2_unshift`,
  `computablyEquiv_lfRep2_shift`, and `computablyEquiv_openSetRep_shift`.

## Source correspondence

- `short5crev2.tex`, Section 3 (L1058–1061):
  `isLFInUnion_shift_iff`, `lfShiftEquiv`, `lfRep2Shift`,
  `isComputableMap_lfRep2_shift`, `isComputableMap_lfRep2_unshift`,
  `computablyEquiv_lfRep2_shift`, `computablyEquiv_openSetRep_shift`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Basis-shift equivalence for `lfRep2` and `openSetRep` (Section 3, L1058–1061) -/

section BasisShiftEquivalence

private lemma basisShift_eq_shiftNum {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    (α.shift : ℕ → Set X) = shiftNum α := by
  funext n; cases n with
  | zero => exact α.shift_zero.trans (shiftNum_zero _).symm
  | succ n => exact (α.shift_succ n).trans (shiftNum_succ _ _).symm

/-- Shifting a basis numbering `α` to `α.shift` preserves local finiteness in union. -/
theorem isLFInUnion_shift_iff {X J : Type*} [TopologicalSpace X] {α : BasisNumbering X}
    {S : J → Set X} : IsLFInUnion α.shift S ↔ IsLFInUnion α S := by
  rw [isLFInUnion_def, isLFInUnion_def, basisShift_eq_shiftNum]; constructor
  · intro h x i hxi; obtain ⟨_ | k, T, hxa, hT⟩ := h x i hxi
    · rw [shiftNum_zero] at hxa; exact False.elim hxa
    · rw [shiftNum_succ] at hxa hT; exact ⟨k, T, hxa, hT⟩
  · intro h x i hxi; obtain ⟨k, T, hxa, hT⟩ := h x i hxi
    exact ⟨k + 1, T, by rw [shiftNum_succ]; exact hxa, by simpa only [shiftNum_succ] using hT⟩

/-- Canonical equivalence between `LF' Γ α` and `LF' Γ α.shift` (Section 3, L1058–1060). -/
def lfShiftEquiv {X : Type*} [TopologicalSpace X] (Γ : Set X → Prop) (α : BasisNumbering X) :
    LF' Γ α ≃ LF' Γ α.shift where
  toFun A := ⟨A.1, isLFInUnion_shift_iff.mpr A.2.1, A.2.2⟩
  invFun B := ⟨B.1, isLFInUnion_shift_iff.mp B.2.1, B.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional equality for `lfShiftEquiv`. -/
theorem lfShiftEquiv_def {X : Type*} [TopologicalSpace X] (Γ : Set X → Prop)
    (α : BasisNumbering X) :
    lfShiftEquiv Γ α =
      { toFun := fun A ↦ ⟨A.1, isLFInUnion_shift_iff.mpr A.2.1, A.2.2⟩
        invFun := fun B ↦ ⟨B.1, isLFInUnion_shift_iff.mp B.2.1, B.2.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl } := by rfl

/-- Underlying sequence of `lfShiftEquiv Γ α A`. -/
@[simp] theorem lfShiftEquiv_apply_val {X : Type*} [TopologicalSpace X] (Γ : Set X → Prop)
    (α : BasisNumbering X) (A : LF' Γ α) : (lfShiftEquiv Γ α A).1 = A.1 := by rfl

/-- Underlying sequence of `(lfShiftEquiv Γ α).symm B`. -/
@[simp] theorem lfShiftEquiv_symm_apply_val {X : Type*} [TopologicalSpace X] (Γ : Set X → Prop)
    (α : BasisNumbering X) (B : LF' Γ α.shift) :
    ((lfShiftEquiv Γ α).symm B).1 = B.1 := by rfl

/-- Representation `δ_{Γ, α'}` transported back to `LF' Γ α` along `lfShiftEquiv` (L1061). -/
noncomputable def lfRep2Shift {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) (α : BasisNumbering X) :
    Representation (LF' Γ α) where
  toPFun w := ((lfRep2 δΓ α.shift α.shift_exists_empty) w).map (lfShiftEquiv Γ α).symm
  surjective A := by
    obtain ⟨w, hw⟩ := (lfRep2 δΓ α.shift α.shift_exists_empty).exists_mem (lfShiftEquiv Γ α A)
    exact ⟨w, (Part.mem_map_iff (lfShiftEquiv Γ α).symm).mpr ⟨_, hw, (lfShiftEquiv Γ α).left_inv A⟩⟩

/-- Membership characterization for `lfRep2Shift`. -/
@[simp] theorem mem_lfRep2Shift_iff {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    {δΓ : Representation {S : Set X // Γ S}} {α : BasisNumbering X} {w : ℕ → ℕ}
    {A : LF' Γ α} :
    A ∈ lfRep2Shift δΓ α w ↔
      lfShiftEquiv Γ α A ∈ lfRep2 δΓ α.shift α.shift_exists_empty w := by
  change A ∈ ((lfRep2 δΓ α.shift α.shift_exists_empty) w).map (lfShiftEquiv Γ α).symm ↔ _
  rw [Part.mem_map_iff]
  exact ⟨by rintro ⟨B, hB, rfl⟩; simpa using hB, fun h ↦ ⟨lfShiftEquiv Γ α A, h, rfl⟩⟩

private lemma isComputableMap_lfRep2_idx {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) {α₁ α₂ : BasisNumbering X}
    (h₁ : ∃ a₀, α₁ a₀ = ∅) (h₂ : ∃ a₀, α₂ a₀ = ∅)
    {φ : LF' Γ α₁ → LF' Γ α₂} (hval : ∀ A, (φ A).1 = A.1)
    {idx : ℕ → ℕ} (hidx : Computable idx) (hα : ∀ n, α₂ (idx n) = α₁ n) :
    IsComputableMap (lfRep2 δΓ α₁ h₁) (lfRep2 δΓ α₂ h₂) (φ : LF' Γ α₁ →. LF' Γ α₂) := by
  have hcomp : IsType2Computable (fun w : ℕ → ℕ ↦
      Part.some fun k ↦ if k % 4 = 1 then idx (w k) else w k) :=
    isType2Computable_coordMap (computable₂_mk (f := fun k w ↦ if k % 4 = 1 then idx w else w)
      ((computable_ite_bool
        (Primrec.eq.decide.to_comp.comp
          (Primrec.nat_mod.to_comp.comp Computable.fst (Computable.const 4)) (Computable.const 1))
        (hidx.comp Computable.snd) Computable.snd).of_eq
          (g := fun p : ℕ × ℕ ↦ if p.1 % 4 = 1 then idx p.2 else p.2) fun _ ↦ by simp)
      fun _ _ ↦ rfl)
  refine isComputableMap_iff.mpr ⟨_, hcomp, isRealizer_lift_iff.mpr fun w A hw ↦ ?_⟩
  let w' : ℕ → ℕ := fun k ↦ if k % 4 = 1 then idx (w k) else w k
  refine ⟨w', Part.mem_some w', mem_lfRep2_iff.mpr ?_⟩
  obtain ⟨hp, hcov, hfin⟩ := mem_lfRep2_iff.mp hw
  have hev : evenSubseq w' = evenSubseq w := by
    ext n; simp only [w', evenSubseq_apply]; rw [ite_eq_right_iff]; intro h; omega
  have hoo : oddSubseq (oddSubseq w') = oddSubseq (oddSubseq w) := by
    ext n; simp only [w', oddSubseq_apply]; rw [ite_eq_right_iff]; intro h; omega
  have heo : evenSubseq (oddSubseq w') = fun n ↦ idx (evenSubseq (oddSubseq w) n) := by
    ext n; simp only [w', evenSubseq_apply, oddSubseq_apply]
    rw [ite_eq_left_iff]; intro h; exfalso; omega
  rw [hev, heo, hoo]
  exact ⟨fun i ↦ by rw [hval A]; exact hp i, by simp only [hval, hα]; exact hcov,
    fun i j hij ↦ by simp only [hval, hα] at hij ⊢; exact hfin i j hij⟩

/-- Forward shift reduction `δ_{Γ, α} ≤ δ_{Γ, α'}` (Section 3, L1061). -/
theorem isComputableMap_lfRep2_shift {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    IsComputableMap (lfRep2 δΓ α hEmpty) (lfRep2 δΓ α.shift α.shift_exists_empty)
      ((lfShiftEquiv Γ α : LF' Γ α → LF' Γ α.shift) : LF' Γ α →. LF' Γ α.shift) :=
  isComputableMap_lfRep2_idx δΓ hEmpty α.shift_exists_empty (fun _ ↦ rfl) Computable.succ
    α.shift_succ

/-- Backward shift reduction `δ_{Γ, α'} ≤ δ_{Γ, α}` (Section 3, L1061). -/
theorem isComputableMap_lfRep2_unshift {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    IsComputableMap (lfRep2 δΓ α.shift α.shift_exists_empty) (lfRep2 δΓ α hEmpty)
      (((lfShiftEquiv Γ α).symm : LF' Γ α.shift → LF' Γ α) : LF' Γ α.shift →. LF' Γ α) := by
  obtain ⟨a₀, ha₀⟩ := hEmpty
  let u : ℕ → ℕ := fun n ↦ if n = 0 then a₀ else n - 1
  have hu : Computable u := (computable_ite_bool
    (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0))
    (Computable.const a₀) Primrec.pred.to_comp).of_eq fun _ ↦ by simp [u]
  exact isComputableMap_lfRep2_idx δΓ α.shift_exists_empty ⟨a₀, ha₀⟩ (fun _ ↦ rfl) hu
    fun | 0 => by simp [u, ha₀] | k + 1 => by simp [u]

/-- Basis-shift equivalence `δ_{Γ, α} ≡ δ_{Γ, α'}` on `LF' Γ α` (Section 3, L1061). -/
theorem computablyEquiv_lfRep2_shift {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    (lfRep2 δΓ α hEmpty).ComputablyEquiv (lfRep2Shift δΓ α) := by
  obtain ⟨F₁, hF₁, hr₁⟩ := isComputableMap_iff.mp (isComputableMap_lfRep2_shift δΓ α hEmpty)
  obtain ⟨F₂, hF₂, hr₂⟩ := isComputableMap_iff.mp (isComputableMap_lfRep2_unshift δΓ α hEmpty)
  rw [Representation.computablyEquiv_iff]
  refine ⟨isComputableMap_iff.mpr ⟨F₁, hF₁, isRealizer_iff.mpr fun w A B hA hB ↦ ?_⟩,
      isComputableMap_iff.mpr ⟨F₂, hF₂, isRealizer_iff.mpr fun w A B hA hB ↦ ?_⟩⟩
  · rw [PFun.id_apply, Part.mem_some_iff] at hB; subst hB
    obtain ⟨w', hw', hmem⟩ := isRealizer_lift_iff.mp hr₁ hA
    exact ⟨w', hw', mem_lfRep2Shift_iff.mpr hmem⟩
  · rw [PFun.id_apply, Part.mem_some_iff] at hB; subst hB
    obtain ⟨w', hw', hmem⟩ := isRealizer_lift_iff.mp hr₂ (mem_lfRep2Shift_iff.mp hA)
    exact ⟨w', hw', by simpa using hmem⟩

private lemma isComputableMap_openSetRep_coord {X : Type*} [TopologicalSpace X]
    {α₁ α₂ : BasisNumbering X} {g : ℕ → ℕ} (hg : Computable g)
    (heq : ∀ p : ℕ → ℕ, openSetOfName α₂ (fun k ↦ g (p k)) = openSetOfName α₁ p) :
    IsComputableMap (openSetRep α₁) (openSetRep α₂) (PFun.id (OpenSets X)) := by
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_coordMap (hg.comp Computable.snd).to₂,
    isRealizer_iff.mpr fun p U V hU hV ↦ ?_⟩
  rw [PFun.id_apply, Part.mem_some_iff] at hV; subst hV
  exact ⟨_, Part.mem_some _, mem_openSetRep_iff.mpr
    ((mem_openSetRep_iff.mp hU).trans (heq p).symm)⟩

/-- Basis-shift computable equivalence `(openSetRep α).ComputablyEquiv (openSetRep α.shift)`. -/
theorem computablyEquiv_openSetRep_shift {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) : (openSetRep α).ComputablyEquiv (openSetRep α.shift) := by
  let g₁ : ℕ → ℕ := fun a ↦ if a = 0 then 0 else a + 1
  let g₂ : ℕ → ℕ := fun a ↦ if a ≤ 1 then 0 else a - 1
  have hg₁ : Computable g₁ := (computable_ite_bool
    (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0))
    (Computable.const 0) Computable.succ).of_eq fun _ ↦ by simp [g₁]
  have hg₂ : Computable g₂ := (computable_ite_bool
    (Primrec.nat_le.decide.to_comp.comp Computable.id (Computable.const 1))
    (Computable.const 0) Primrec.pred.to_comp).of_eq fun _ ↦ by simp [g₂]
  rw [Representation.computablyEquiv_iff]
  refine ⟨isComputableMap_openSetRep_coord hg₁ fun p ↦ ?_,
      isComputableMap_openSetRep_coord hg₂ fun p ↦ ?_⟩
  · ext x; simp only [mem_openSetOfName_iff]
    refine exists_congr fun i ↦ ?_; cases p i <;> simp [g₁]
  · ext x; simp only [mem_openSetOfName_iff]
    refine exists_congr fun i ↦ ?_
    rcases p i with _ | _ | k <;> simp [g₂, α.shift_zero]

end BasisShiftEquivalence

end Papers.arxiv_1801_10280

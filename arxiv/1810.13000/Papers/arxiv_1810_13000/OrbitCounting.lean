module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mélodie Lapointe, "Number of Orbits of Discrete Interval Exchanges", arXiv:1810.13000
(DMTCS 21(3), #17, 2019; DOI: 10.23638/DMTCS-21-3-17), https://arxiv.org/abs/1810.13000.
Original paper copyright © 2019 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1810_13000.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Lex
import Mathlib.Tactic.FinCases

/-!
# Orbit Counting Algorithm and Word Substitution Morphism (Section 3)

This module formalizes Section 3 of Mélodie Lapointe,
*Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`; DMTCS **21**(3), 2019, #17):

1. **Pivot existence and uniqueness (, lines 178–208)**:
   every nonempty composition has an index $t$ with $\lambda_t \ge |s_t|$
   (`exists_abs_transParam_le`), characterized by the midpoint condition
   $2\,\mathrm{sizeUpTo}(t) \le n \le 2\,\mathrm{sizeUpTo}(t + 1)$, with at most two such indices
   (`card_filter_abs_transParam_le_two`, plus the witness `(2, 1, 2, 1)`).
2. **Recursive orbit-counting function $f$ (, lines 209–248)**:
   `dietOrbitRec`, well-foundedness of the shortlex order `ShortlexLT`, and strict descent under
   every recursive step of $f$.
3. **Zero-translation deletion (, lines 252–312)**:
   if $s_t = 0$, then $\gamma(T_\lambda) = \lambda_t + \gamma(T_{\lambda \setminus t})$, proved via
   the unique order-preserving conjugation $\omega : \llbracket 1, n \rrbracket \setminus B_t \simeq
   \llbracket 1, n - \lambda_t \rrbracket$.
4. **General non-erasing word substitution ( background)**:
   `Equiv.Perm.IsWordPartition`, `Equiv.Perm.substPerm`, `Equiv.Perm.orbitCount_substPerm`, and
   `Equiv.Perm.isCycleNotation_flatMap_substPerm`.

## Source correspondence

- : `exists_abs_transParam_le`,
  `abs_transParam_le_iff_sizeUpTo`, `card_filter_abs_transParam_le_two`,
  `card_filter_abs_transParam_le_comp2121`.
- : `dietOrbitRec`, `ShortlexLT`, `wellFounded_shortlexLT`,
  `shortlexLT_eraseBlock`, `shortlexLT_subBlock`.
- : `orbitCount_dietPerm_of_transParam_eq_zero`.
-  general substitution machinery:
  `Equiv.Perm.IsWordPartition`, `Equiv.Perm.substPerm`, `Equiv.Perm.orbitCount_substPerm`,
  `Equiv.Perm.isCycleNotation_flatMap_substPerm`.

## Formalization Notes

None for Section 3 theorem statements (note that line 272 of the proof of
contains a typo "decreasing" for the increasing bijection $\omega$, and we use the intended
increasing bijection).
-/

@[expose] public section

namespace Papers.arxiv_1810_13000

open Equiv Equiv.Perm

section SubstPermTheory

namespace Equiv.Perm

/-- A **word partition** $\varphi : \alpha \to \mathrm{List}\,\beta$ splits the type $\beta$ into
nonempty duplicate-free words indexed by $\alpha$. -/
structure IsWordPartition {α β : Type*} (φ : α → List β) : Prop where
  nonempty : ∀ a, φ a ≠ []
  nodup : ∀ a, (φ a).Nodup
  disjoint : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ b, b ∈ φ a₁ → b ∉ φ a₂
  cover : ∀ b : β, ∃ a : α, b ∈ φ a

/-- Equivalence identifying the dependent sum of positions inside each word `φ a` with `β`. -/
noncomputable def wordPartitionEquiv {α β : Type*} {φ : α → List β}
    (hφ : IsWordPartition φ) :
    (Σ a : α, Fin (φ a).length) ≃ β :=
  Equiv.ofBijective (fun x ↦ (φ x.1)[x.2.1]'x.2.isLt) ⟨by
    rintro ⟨a₁, ⟨i₁, hi₁⟩⟩ ⟨a₂, ⟨i₂, hi₂⟩⟩ heq
    dsimp at heq
    by_cases ha : a₁ = a₂
    · subst ha
      congr 1
      apply Fin.ext
      exact ((hφ.nodup a₁).getElem_inj_iff).mp heq
    · have hm₁ : (φ a₁)[i₁]'hi₁ ∈ φ a₁ := List.getElem_mem hi₁
      have hm₂ : (φ a₂)[i₂]'hi₂ ∈ φ a₂ := List.getElem_mem hi₂
      rw [← heq] at hm₂
      exact False.elim (hφ.disjoint a₁ a₂ ha _ hm₁ hm₂), fun b ↦ by
    obtain ⟨a, ha⟩ := hφ.cover b
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    exact ⟨⟨a, ⟨i, hi⟩⟩, hget⟩⟩

/-- Auxiliary permutation stepping along each word `φ a` and transitioning from the end of
`φ a` to the start of `φ (σ a)`. -/
def stepWordPerm {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) : Perm (Σ a : α, Fin (φ a).length) where
  toFun x :=
    if h : x.2.1 + 1 < (φ x.1).length then ⟨x.1, ⟨x.2.1 + 1, h⟩⟩
    else ⟨σ x.1, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty (σ x.1))⟩⟩
  invFun x :=
    if h : 0 < x.2.1 then ⟨x.1, ⟨x.2.1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) x.2.isLt⟩⟩
    else ⟨σ⁻¹ x.1, ⟨(φ (σ⁻¹ x.1)).length - 1,
      Nat.sub_lt (List.length_pos_of_ne_nil (hφ.nonempty (σ⁻¹ x.1))) Nat.zero_lt_one⟩⟩
  left_inv x := by
    rcases x with ⟨a, ⟨i, hi⟩⟩
    dsimp only
    by_cases h1 : i + 1 < (φ a).length
    · rw [dite_eq_left h1]
      dsimp only
      rw [dite_eq_left (Nat.succ_pos i)]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
    · rw [dite_eq_right h1]
      dsimp only
      rw [dite_eq_right (Nat.lt_irrefl 0)]
      have heq : i + 1 = (φ a).length := by omega
      have ha_eq : σ⁻¹ (σ a) = a := by simp
      rw [ha_eq]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
  right_inv x := by
    rcases x with ⟨a, ⟨i, hi⟩⟩
    dsimp only
    by_cases h1 : 0 < i
    · rw [dite_eq_left h1]
      dsimp only
      have h2 : i - 1 + 1 < (φ a).length := by omega
      rw [dite_eq_left h2]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    · rw [dite_eq_right h1]
      dsimp only
      have hlen := List.length_pos_of_ne_nil (hφ.nonempty (σ⁻¹ a))
      have h2 : ¬ ((φ (σ⁻¹ a)).length - 1 + 1 < (φ (σ⁻¹ a)).length) := by omega
      rw [dite_eq_right h2]
      have hi0 : i = 0 := by omega
      subst hi0
      have ha_eq : σ (σ⁻¹ a) = a := by simp
      rw [ha_eq]

/-- Given a permutation `σ : Perm α` and a non-erasing word partition `φ : α → List β`,
`substPerm σ hφ : Perm β` is the permutation obtained by replacing each letter `a` in every
cycle of `σ` with the word `φ a`. -/
noncomputable def substPerm {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) : Perm β :=
  (wordPartitionEquiv hφ).permCongr (stepWordPerm σ hφ)

lemma substPerm_apply_of_succ {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) (a : α) (i : ℕ) (hi : i + 1 < (φ a).length) :
    substPerm σ hφ ((φ a)[i]'(Nat.lt_of_succ_lt hi)) = (φ a)[i + 1]'hi := by
  dsimp [substPerm, Equiv.permCongr_apply]
  have h1 : (wordPartitionEquiv hφ).symm ((φ a)[i]'(Nat.lt_of_succ_lt hi)) =
      ⟨a, ⟨i, Nat.lt_of_succ_lt hi⟩⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h1]
  dsimp [stepWordPerm]
  rw [dite_eq_left hi]
  rfl

lemma substPerm_apply_last {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) (a : α) :
    substPerm σ hφ ((φ a)[(φ a).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (hφ.nonempty a)) Nat.zero_lt_one)) =
      (φ (σ a))[0]'(List.length_pos_of_ne_nil (hφ.nonempty (σ a))) := by
  have hpos := List.length_pos_of_ne_nil (hφ.nonempty a)
  dsimp [substPerm, Equiv.permCongr_apply]
  have h1 :
      (wordPartitionEquiv hφ).symm ((φ a)[(φ a).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
      ⟨a, ⟨(φ a).length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h1]
  dsimp [stepWordPerm]
  have hnot : ¬ ((φ a).length - 1 + 1 < (φ a).length) := by omega
  rw [dite_eq_right hnot]
  rfl

private lemma stepWordPerm_pow_zero {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) (a : α) (k : ℕ) (hk : k < (φ a).length) :
    (stepWordPerm σ hφ ^ k) ⟨a, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty a)⟩⟩ =
      ⟨a, ⟨k, hk⟩⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk)]
    dsimp [stepWordPerm]
    rw [dite_eq_left hk]

private lemma stepWordPerm_pow_length {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) (a : α) :
    (stepWordPerm σ hφ ^ (φ a).length)
        ⟨a, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty a)⟩⟩ =
      ⟨σ a, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty (σ a))⟩⟩ := by
  have hpos := List.length_pos_of_ne_nil (hφ.nonempty a)
  have hsub : (φ a).length = ((φ a).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  conv_lhs => arg 1; rw [hsub, pow_succ']
  rw [Equiv.Perm.mul_apply,
    stepWordPerm_pow_zero σ hφ a ((φ a).length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)]
  dsimp [stepWordPerm]
  rw [dite_eq_right (by omega)]

private lemma sameCycle_stepWordPerm_iff {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) (x y : Σ a : α, Fin (φ a).length) :
    (stepWordPerm σ hφ).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  have hzero : ∀ z : Σ a : α, Fin (φ a).length,
      (stepWordPerm σ hφ).SameCycle
        ⟨z.1, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty z.1)⟩⟩ z := by
    intro ⟨a, ⟨k, hk⟩⟩
    exact ⟨k, by rw [zpow_natCast, stepWordPerm_pow_zero σ hφ a k hk]⟩
  have hstep : ∀ z : Σ a : α, Fin (φ a).length,
      σ.SameCycle z.1 ((stepWordPerm σ hφ) z).1 := by
    intro ⟨a, ⟨i, hi⟩⟩
    dsimp [stepWordPerm]
    split_ifs
    · exact SameCycle.refl _ _
    · exact ⟨1, by simp⟩
  constructor
  · rintro ⟨m, rfl⟩
    induction m using Int.induction_on with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
      exact ih.trans (hstep ((stepWordPerm σ hφ ^ (k : ℤ)) x))
    | pred k ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have hinv := hstep ((stepWordPerm σ hφ)⁻¹ ((stepWordPerm σ hφ ^ (-(k : ℤ))) x))
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hinv
      exact ih.trans hinv.symm
  · rintro ⟨m, hm⟩
    have h0 : ∀ a : α,
        (stepWordPerm σ hφ).SameCycle
          ⟨a, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty a)⟩⟩
          ⟨σ a, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty (σ a))⟩⟩ :=
      fun a ↦ ⟨(φ a).length, by rw [zpow_natCast, stepWordPerm_pow_length]⟩
    have hm0 : (stepWordPerm σ hφ).SameCycle
        ⟨x.1, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty x.1)⟩⟩
        ⟨(σ ^ m) x.1, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty ((σ ^ m) x.1))⟩⟩ := by
      clear hm
      induction m using Int.induction_on with
      | zero => exact SameCycle.refl _ _
      | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
        exact ih.trans (h0 ((σ ^ (k : ℤ)) x.1))
      | pred k ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        have hback := h0 ((σ⁻¹) ((σ ^ (-(k : ℤ))) x.1))
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hback
        exact ih.trans hback.symm
    have hxy0 : (stepWordPerm σ hφ).SameCycle
        ⟨x.1, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty x.1)⟩⟩
        ⟨y.1, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty y.1)⟩⟩ := by
      rw [hm] at hm0
      exact hm0
    exact (hzero x).symm.trans (hxy0.trans (hzero y))

/-- Non-erasing word substitution preserves the number of orbits of a permutation. -/
theorem orbitCount_substPerm {α β : Type*} (σ : Perm α) {φ : α → List β}
    (hφ : IsWordPartition φ) :
    TauCeti.orbitCount (substPerm σ hφ) = TauCeti.orbitCount σ := by
  rw [substPerm, Equiv.orbitCount_permCongr, TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.lift (fun x ↦ Quotient.mk (SameCycle.setoid σ) x.1) fun x y hxy ↦
      Quotient.sound ((sameCycle_stepWordPerm_iff σ hφ x y).mp hxy))
    ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    exact Quotient.sound ((sameCycle_stepWordPerm_iff σ hφ x y).mpr (Quotient.exact hq))
  · induction q using Quotient.ind with | _ a =>
    exact ⟨Quotient.mk _ ⟨a, ⟨0, List.length_pos_of_ne_nil (hφ.nonempty a)⟩⟩, rfl⟩

private lemma nodup_flatMap_of_isWordPartition {α β : Type*} {φ : α → List β}
    (hφ : IsWordPartition φ) {l : List α} (hl : l.Nodup) : (l.flatMap φ).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hφ.nodup a, ih hl.2, fun b hb₁ b₂ hb₂ hbeq ↦ ?_⟩
    subst hbeq
    rw [List.mem_flatMap] at hb₂
    obtain ⟨a', ha', hba'⟩ := hb₂
    exact hφ.disjoint a a' (fun heq ↦ hl.1 (heq ▸ ha')) b hb₁ hba'

private lemma prod_map_formPerm_filter_two {β : Type*} [DecidableEq β] (L : List (List β)) :
    ((L.filter (fun w ↦ 2 ≤ w.length)).map List.formPerm).prod = (L.map List.formPerm).prod := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.filter_cons]
    by_cases hw : 2 ≤ w.length
    · simp only [decide_eq_true hw, ↓reduceIte, List.map_cons, List.prod_cons, ih]
    · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons,
        ih]
      have hlen1 : w = [] ∨ ∃ b, w = [b] := by
        cases w with
        | nil => left; rfl
        | cons b t =>
          cases t with
          | nil => right; exact ⟨b, rfl⟩
          | cons _ _ => simp at hw
      rcases hlen1 with rfl | ⟨b, rfl⟩
      · simp
      · simp

private lemma prod_map_formPerm_apply_of_mem {β : Type*} [DecidableEq β]
    {L : List (List β)} (hflat : L.flatten.Nodup) {w : List β} (hw : w ∈ L)
    {b : β} (hb : b ∈ w) :
    (L.map List.formPerm).prod b = w.formPerm b := by
  induction L with
  | nil => simp at hw
  | cons hd tl ih =>
    rw [List.flatten_cons, List.nodup_append] at hflat
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hw with rfl | hmem
    · have hb_tl : b ∉ tl.flatten := fun h ↦ hflat.2.2 b hb b h rfl
      have hnot : ∀ u ∈ tl, b ∉ u := fun u hu hbu ↦ hb_tl (List.mem_flatten.mpr ⟨u, hu, hbu⟩)
      have hfix : (tl.map List.formPerm).prod b = b := by
        clear hb_tl hflat hb hw ih
        induction tl with
        | nil => simp
        | cons u us ihs =>
          rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
            ihs (fun v hv ↦ hnot v (List.mem_cons_of_mem _ hv)),
            List.formPerm_apply_of_notMem (hnot u (List.mem_cons_self ..))]
      rw [hfix]
    · have hmem_tl : (tl.map List.formPerm).prod b = w.formPerm b := ih hflat.2.1 hmem
      have hbw_in_tl : w.formPerm b ∈ w := (List.formPerm_mem_iff_mem).mpr hb
      have hnot_hd : w.formPerm b ∉ hd := fun h ↦
        hflat.2.2 (w.formPerm b) h (w.formPerm b) (List.mem_flatten.mpr ⟨w, hmem, hbw_in_tl⟩) rfl
      rw [hmem_tl, List.formPerm_apply_of_notMem hnot_hd]

private lemma take_append_getElem_drop {α : Type*} (i : ℕ) (l : List α) (hi : i < l.length) :
    l.take i ++ l[i] :: l.drop (i + 1) = l := by
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

private lemma flatten_map_flatMap {α β : Type*} (p : List (List α)) (φ : α → List β) :
    (p.map (·.flatMap φ)).flatten = p.flatten.flatMap φ := by
  induction p with
  | nil => simp
  | cons l p ih => simp [List.flatMap_append, ih]

private lemma getElem_flatMap_zero {α β : Type*} (φ : α → List β) (l : List α)
    (hl : l ≠ []) (hφ0 : 0 < (φ (l[0]'(List.length_pos_of_ne_nil hl))).length) :
    (l.flatMap φ)[0]'(by
      cases l with
      | nil => exact absurd rfl hl
      | cons hd tl =>
        simp only [List.getElem_cons_zero] at hφ0
        simp [List.flatMap_cons]
        omega) =
      (φ (l[0]'(List.length_pos_of_ne_nil hl)))[0]'hφ0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons hd tl =>
    simp only [List.getElem_cons_zero] at hφ0
    simp only [List.flatMap_cons, List.getElem_cons_zero]
    exact List.getElem_append_left hφ0

private lemma formPerm_flatMap_apply {α β : Type*} [DecidableEq β]
    (σ : Perm α) {φ : α → List β} (hφ : IsWordPartition φ) {l : List α} (hl_nodup : l.Nodup)
    (hl_ne : l ≠ [])
    (hnext : ∀ (i : ℕ) (hi : i < l.length),
      σ (l[i]'hi) = l[(i + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hl_ne)))
    {a : α} (ha : a ∈ l) {b : β} (hb : b ∈ φ a) :
    (l.flatMap φ).formPerm b = substPerm σ hφ b := by
  classical
  have hnd : (l.flatMap φ).Nodup := nodup_flatMap_of_isWordPartition hφ hl_nodup
  obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem ha
  subst ha_eq
  obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem hb
  subst hb_eq
  have hsplit := take_append_getElem_drop ia l hia
  set u := l.take ia
  set v := l.drop (ia + 1)
  have happ : (u ++ l[ia] :: v).flatMap φ = u.flatMap φ ++ φ l[ia] ++ v.flatMap φ := by
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hfl_eq : l.flatMap φ = u.flatMap φ ++ φ l[ia] ++ v.flatMap φ := by
    conv_lhs => rw [← hsplit, happ]
  have hidx_lt : (u.flatMap φ).length + ib < (l.flatMap φ).length := by
    rw [hfl_eq, List.length_append, List.length_append]
    omega
  have hidx_eq : (l.flatMap φ)[(u.flatMap φ).length + ib]'hidx_lt = (φ l[ia])[ib]'hib := by
    simp only [hfl_eq]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  rw [← hidx_eq, List.formPerm_apply_getElem (l.flatMap φ) hnd _ hidx_lt]
  by_cases hib_succ : ib + 1 < (φ l[ia]).length
  · rw [hidx_eq, substPerm_apply_of_succ σ hφ l[ia] ib hib_succ]
    have hmod : ((u.flatMap φ).length + ib + 1) % (l.flatMap φ).length =
        (u.flatMap φ).length + (ib + 1) :=
      Nat.mod_eq_of_lt (by
        rw [hfl_eq, List.length_append, List.length_append]
        omega)
    simp only [hmod]
    simp only [hfl_eq]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  · have hib_last : ib = (φ l[ia]).length - 1 := by omega
    have hsub_last : (l.flatMap φ)[(u.flatMap φ).length + ib]'hidx_lt =
        (φ l[ia])[(φ l[ia]).length - 1]'(Nat.sub_lt
          (List.length_pos_of_ne_nil (hφ.nonempty _)) Nat.zero_lt_one) := by
      rw [hidx_eq]; congr 1
    rw [hsub_last, substPerm_apply_last σ hφ l[ia], hnext ia hia]
    by_cases hia_last : ia + 1 < l.length
    · have hmod_ia : (ia + 1) % l.length = ia + 1 := Nat.mod_eq_of_lt hia_last
      have hmod_idx : ((u.flatMap φ).length + ib + 1) % (l.flatMap φ).length =
          (u.flatMap φ).length + (φ l[ia]).length := by
        rw [show (u.flatMap φ).length + ib + 1 = (u.flatMap φ).length + (φ l[ia]).length by omega]
        apply Nat.mod_eq_of_lt
        rw [hfl_eq, List.length_append, List.length_append]
        have hv_pos : 0 < (v.flatMap φ).length := by
          have hv_ne : v ≠ [] := by
            intro hvn
            have hdrop : (l.drop (ia + 1)).length = l.length - (ia + 1) := List.length_drop
            rw [show l.drop (ia + 1) = v from rfl, hvn] at hdrop
            simp at hdrop; omega
          obtain ⟨hdv, tlv, hv_cons⟩ := List.exists_cons_of_ne_nil hv_ne
          rw [hv_cons, List.flatMap_cons, List.length_append]
          have := List.length_pos_of_ne_nil (hφ.nonempty hdv)
          omega
        omega
      simp only [hmod_ia, hmod_idx]
      have hv_cons : v = l[ia + 1] :: l.drop (ia + 2) := List.drop_eq_getElem_cons hia_last
      simp only [hfl_eq, hv_cons, List.flatMap_cons, List.append_assoc]
      rw [List.getElem_append_right (Nat.le_add_right _ _),
        List.getElem_append_right (by simp)]
      simp only [Nat.add_sub_cancel_left, Nat.sub_self]
      exact List.getElem_append_left (List.length_pos_of_ne_nil (hφ.nonempty _))
    · have hia_eq : ia + 1 = l.length := by omega
      have hv_nil : v = [] := List.drop_of_length_le (by omega : l.length ≤ ia + 1)
      have hmod_ia : (ia + 1) % l.length = 0 := by rw [hia_eq, Nat.mod_self]
      have hlen_l : (l.flatMap φ).length = (u.flatMap φ).length + (φ l[ia]).length := by
        rw [hfl_eq, hv_nil, List.flatMap_nil, List.append_nil, List.length_append]
      have hmod_idx : ((u.flatMap φ).length + ib + 1) % (l.flatMap φ).length = 0 := by
        rw [show (u.flatMap φ).length + ib + 1 = (l.flatMap φ).length from by omega, Nat.mod_self]
      simp only [hmod_ia, hmod_idx]
      exact getElem_flatMap_zero φ l hl_ne (List.length_pos_of_ne_nil (hφ.nonempty _))

/-- Substituting a word partition `φ` across a list of cycles covering `α` yields a disjoint
cycle notation for `substPerm σ hφ` (omitting fixed points). -/
theorem isCycleNotation_flatMap_substPerm {α β : Type*} [DecidableEq β]
    (σ : Perm α) {φ : α → List β} (hφ : IsWordPartition φ) (p : List (List α))
    (hflat_nodup : p.flatten.Nodup)
    (hflat_cov : ∀ a : α, a ∈ p.flatten)
    (hne : ∀ l ∈ p, l ≠ [])
    (hnext : ∀ l, ∀ hl : l ∈ p, ∀ (i : ℕ) (hi : i < l.length),
      σ (l[i]'hi) = l[(i + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil (hne l hl)))) :
    (substPerm σ hφ).IsCycleNotation ((p.map (·.flatMap φ)).filter (fun w ↦ 2 ≤ w.length)) := by
  have hflat_map_nodup : (p.map (·.flatMap φ)).flatten.Nodup := by
    rw [flatten_map_flatMap]
    exact nodup_flatMap_of_isWordPartition hφ hflat_nodup
  have hfilter_sublist : List.Sublist
      ((p.map (·.flatMap φ)).filter (fun w ↦ 2 ≤ w.length)) (p.map (·.flatMap φ)) :=
    List.filter_sublist
  refine ⟨?_, ?_, ?_⟩
  · exact hflat_map_nodup.sublist (List.Sublist.flatten hfilter_sublist)
  · intro w hw
    exact decide_eq_true_eq.mp (List.mem_filter.mp hw).2
  · rw [prod_map_formPerm_filter_two]
    ext b
    obtain ⟨a, hba⟩ := hφ.cover b
    obtain ⟨l, hlp, hal⟩ := List.mem_flatten.mp (hflat_cov a)
    have hbw : b ∈ l.flatMap φ := List.mem_flatMap.mpr ⟨a, hal, hba⟩
    rw [prod_map_formPerm_apply_of_mem hflat_map_nodup (List.mem_map_of_mem hlp) hbw]
    have hl_nodup : l.Nodup := (List.nodup_flatten.mp hflat_nodup).1 l hlp
    exact formPerm_flatMap_apply σ hφ hl_nodup (hne l hlp) (hnext l hlp) hal hba

end Equiv.Perm

end SubstPermTheory

section PivotExistence

variable {n : ℕ} (c : Composition n)

/-- Midpoint characterization of $\lambda_t \ge |s_t|$:
$|s_t| \le \lambda_t \iff 2\,\mathrm{sizeUpTo}(t) \le n \le 2\,\mathrm{sizeUpTo}(t + 1)$. -/
lemma abs_transParam_le_iff_sizeUpTo (t : Fin c.length) :
    |(transParam c) t| ≤ (c.blocksFun t : ℤ) ↔
      2 * c.sizeUpTo t.1 ≤ n ∧ n ≤ 2 * c.sizeUpTo (t.1 + 1) := by
  rw [(transParam_eq_sub_sizeUpTo c) t, abs_le]
  have hsz := (sizeUpTo_add_blocksFun c) t
  have hle : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
  omega

/-- Strict midpoint characterization of $\lambda_t > |s_t|$:
$|s_t| < \lambda_t \iff 2\,\mathrm{sizeUpTo}(t) < n < 2\,\mathrm{sizeUpTo}(t + 1)$. -/
lemma abs_transParam_lt_iff_sizeUpTo (t : Fin c.length) :
    |(transParam c) t| < (c.blocksFun t : ℤ) ↔
      2 * c.sizeUpTo t.1 < n ∧ n < 2 * c.sizeUpTo (t.1 + 1) := by
  rw [(transParam_eq_sub_sizeUpTo c) t, abs_lt]
  have hsz := (sizeUpTo_add_blocksFun c) t
  have hle : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
  omega

/-- Equality characterization for positive translation parameter:
$s_t = \lambda_t \iff 2\,\mathrm{sizeUpTo}(t + 1) = n$. -/
lemma transParam_eq_blocksFun_iff (t : Fin c.length) :
    (transParam c) t = (c.blocksFun t : ℤ) ↔ 2 * c.sizeUpTo (t.1 + 1) = n := by
  rw [(transParam_eq_sub_sizeUpTo c) t]
  have hsz := (sizeUpTo_add_blocksFun c) t
  omega

/-- Equality characterization for negative translation parameter:
$s_t = -\lambda_t \iff 2\,\mathrm{sizeUpTo}(t) = n$. -/
lemma transParam_eq_neg_blocksFun_iff (t : Fin c.length) :
    (transParam c) t = -(c.blocksFun t : ℤ) ↔ 2 * c.sizeUpTo t.1 = n := by
  rw [(transParam_eq_sub_sizeUpTo c) t]
  have hsz := (sizeUpTo_add_blocksFun c) t
  omega

lemma exists_le_two_mul_sizeUpTo_succ (hc : 0 < c.length) :
    ∃ i : ℕ, i < c.length ∧ n ≤ 2 * c.sizeUpTo (i + 1) := by
  refine ⟨c.length - 1, Nat.pred_lt hc.ne', ?_⟩
  have hlen : c.length - 1 + 1 = c.length := Nat.succ_pred_eq_of_pos hc
  rw [hlen, c.sizeUpTo_length]
  omega

/-- **Lemma:** Every nonempty composition $\lambda = (\lambda_1, \dots,
\lambda_r)$ has an index $t \in \llbracket 1, r \rrbracket$ such that $\lambda_t \ge |s_t|$. -/
theorem exists_abs_transParam_le (hc : 0 < c.length) :
    ∃ t : Fin c.length, |(transParam c) t| ≤ (c.blocksFun t : ℤ) := by
  classical
  let k := Nat.find (exists_le_two_mul_sizeUpTo_succ c hc)
  have hk_spec := Nat.find_spec (exists_le_two_mul_sizeUpTo_succ c hc)
  refine ⟨⟨k, hk_spec.1⟩, ((abs_transParam_le_iff_sizeUpTo c) ⟨k, hk_spec.1⟩).mpr ⟨?_, hk_spec.2⟩⟩
  change 2 * c.sizeUpTo k ≤ n
  cases hk_eq : k with
  | zero => simp
  | succ k' =>
    have hlt : ¬ n ≤ 2 * c.sizeUpTo (k' + 1) := by
      intro hmem
      have := Nat.find_min (exists_le_two_mul_sizeUpTo_succ c hc) (m := k') (by omega)
      exact this ⟨by have := hk_spec.1; omega, hmem⟩
    omega

/-- The smallest index $t \in \mathrm{Fin}\, c.\mathrm{length}$ satisfying
$|s_t| \le \lambda_t$. -/
noncomputable def pivotIndex (hc : 0 < c.length) : Fin c.length :=
  let k := Nat.find (exists_le_two_mul_sizeUpTo_succ c hc)
  ⟨k, (Nat.find_spec (exists_le_two_mul_sizeUpTo_succ c hc)).1⟩

lemma abs_transParam_pivotIndex_le (hc : 0 < c.length) :
    |(transParam c) ((pivotIndex c) hc)| ≤ (c.blocksFun ((pivotIndex c) hc) : ℤ) := by
  classical
  dsimp [pivotIndex]
  let k := Nat.find (exists_le_two_mul_sizeUpTo_succ c hc)
  have hk_spec := Nat.find_spec (exists_le_two_mul_sizeUpTo_succ c hc)
  rw [(abs_transParam_le_iff_sizeUpTo c)]
  refine ⟨?_, hk_spec.2⟩
  change 2 * c.sizeUpTo k ≤ n
  cases hk_eq : k with
  | zero => simp
  | succ k' =>
    have hlt : ¬ n ≤ 2 * c.sizeUpTo (k' + 1) := by
      intro hmem
      have := Nat.find_min (exists_le_two_mul_sizeUpTo_succ c hc) (m := k') (by omega)
      exact this ⟨by have := hk_spec.1; omega, hmem⟩
    omega

lemma lt_abs_transParam_of_lt_pivotIndex (hc : 0 < c.length) {j : Fin c.length}
    (hj : j < (pivotIndex c) hc) :
    (c.blocksFun j : ℤ) < |(transParam c) j| := by
  classical
  have hj' : j.1 < Nat.find (exists_le_two_mul_sizeUpTo_succ c hc) := hj
  have hlt : ¬ n ≤ 2 * c.sizeUpTo (j.1 + 1) := by
    intro hmem
    exact Nat.find_min (exists_le_two_mul_sizeUpTo_succ c hc) hj' ⟨j.isLt, hmem⟩
  rw [← not_le, (abs_transParam_le_iff_sizeUpTo c)]
  exact fun h ↦ hlt h.2

/-- **Remark (lines 205–207):** If two distinct indices $t_1 < t_2$ satisfy $|s_t| \le \lambda_t$,
then they are adjacent ($t_2 = t_1 + 1$) with $s_{t_1} = \lambda_{t_1}$ and
$s_{t_2} = -\lambda_{t_2}$. -/
theorem adjacent_of_abs_transParam_le {t₁ t₂ : Fin c.length} (hlt : t₁ < t₂)
    (h1 : |(transParam c) t₁| ≤ (c.blocksFun t₁ : ℤ))
    (h2 : |(transParam c) t₂| ≤ (c.blocksFun t₂ : ℤ)) :
    t₂.1 = t₁.1 + 1 ∧
      (transParam c) t₁ = (c.blocksFun t₁ : ℤ) ∧
      (transParam c) t₂ = -(c.blocksFun t₂ : ℤ) := by
  rw [(abs_transParam_le_iff_sizeUpTo c)] at h1 h2
  have hmono : c.sizeUpTo (t₁.1 + 1) ≤ c.sizeUpTo t₂.1 := c.monotone_sizeUpTo hlt
  have heq_mid : 2 * c.sizeUpTo (t₁.1 + 1) = n := by omega
  have heq_t2 : 2 * c.sizeUpTo t₂.1 = n := by omega
  have ht2_eq : t₂.1 = t₁.1 + 1 := by
    by_contra hne
    have hlt' : t₁.1 + 1 < t₂.1 := by omega
    have hs1 := c.sizeUpTo_strict_mono (by omega : t₁.1 + 1 < c.length)
    have hs2 := c.monotone_sizeUpTo (by omega : t₁.1 + 1 + 1 ≤ t₂.1)
    omega
  refine ⟨ht2_eq, ((transParam_eq_blocksFun_iff c) t₁).mpr heq_mid,
    ((transParam_eq_neg_blocksFun_iff c) t₂).mpr heq_t2⟩

/-- At most two indices $t$ in any composition satisfy $\lambda_t \ge |s_t|$. -/
theorem card_filter_abs_transParam_le_two :
    (Finset.univ.filter
      fun t : Fin c.length ↦ |(transParam c) t| ≤ (c.blocksFun t : ℤ)).card ≤ 2 := by
  classical
  set S := Finset.univ.filter fun t : Fin c.length ↦ |(transParam c) t| ≤ (c.blocksFun t : ℤ)
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    by_cases hab : a = b
    · have hsub : S ⊆ {a} := fun t ht ↦ by
        simp only [Finset.mem_singleton]
        have hle1 : a ≤ t := Finset.min'_le S t ht
        have hle2 : t ≤ b := Finset.le_max' S t ht
        rw [← hab] at hle2
        exact le_antisymm hle2 hle1
      exact (Finset.card_le_card hsub).trans (by simp)
    · have ha : a ∈ S := Finset.min'_mem S hne
      have hb : b ∈ S := Finset.max'_mem S hne
      have hlt : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) hab
      have hadj := (adjacent_of_abs_transParam_le c) hlt
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hsub : S ⊆ {a, b} := fun t ht ↦ by
        have hle1 : a ≤ t := Finset.min'_le S t ht
        have hle2 : t ≤ b := Finset.le_max' S t ht
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end PivotExistence

section RecursiveFunction

/-- Shortlex strict order on compositions (lines 245–247): `c₁ < c₂` when `c₁.length < c₂.length`
or `c₁.length = c₂.length` and `c₁.blocks <_{lex} c₂.blocks`. -/
def ShortlexLT (a b : Σ n, Composition n) : Prop :=
  a.2.length < b.2.length ∨ (a.2.length = b.2.length ∧ List.Lex (· < ·) a.2.blocks b.2.blocks)

private def SameLenLex (l₁ l₂ : List ℕ) : Prop :=
  l₁.length = l₂.length ∧ List.Lex (· < ·) l₁ l₂

private lemma acc_sameLenLex : ∀ (k : ℕ) (l : List ℕ), l.length = k → Acc SameLenLex l
  | 0, l, hl =>
    ⟨l, fun l₁ ⟨hl₁, hlex⟩ ↦ by
      cases l with
      | nil => cases hlex
      | cons _ _ => simp at hl⟩
  | k + 1, l, hl => by
    cases l with
    | nil => simp at hl
    | cons a tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      induction a using Nat.strongRecOn generalizing tl with
      | ind a iha =>
        have htl_acc : Acc SameLenLex tl := acc_sameLenLex k tl hl
        induction htl_acc with
        | intro tl _ ihtl =>
          refine ⟨a :: tl, fun l₁ ⟨hl₁, hlex⟩ ↦ ?_⟩
          cases l₁ with
          | nil => simp at hl₁
          | cons a₁ tl₁ =>
            simp only [List.length_cons, Nat.succ.injEq] at hl₁
            cases hlex with
            | rel hlt => exact iha a₁ hlt tl₁ (hl₁.trans hl)
            | cons hlex' => exact ihtl tl₁ ⟨hl₁, hlex'⟩ (hl₁.trans hl)

/-- The shortlex order on `(Σ n, Composition n)` is well-founded. -/
theorem wellFounded_shortlexLT : WellFounded ShortlexLT := by
  let r : List ℕ → List ℕ → Prop := fun l₁ l₂ ↦ l₁.length < l₂.length ∨ SameLenLex l₁ l₂
  have hwf : WellFounded r := by
    refine ⟨fun l ↦ ?_⟩
    generalize hk : l.length = k
    induction k using Nat.strongRecOn generalizing l with
    | ind k ihk =>
      subst hk
      have hacc_same : Acc SameLenLex l := acc_sameLenLex l.length l rfl
      induction hacc_same with
      | intro l _ ihl =>
        refine ⟨l, fun l₁ hr ↦ ?_⟩
        rcases hr with hlen | hsame
        · exact ihk l₁.length hlen l₁ rfl
        · exact ihl l₁ hsame (fun m hm ↦ ihk m (hsame.1 ▸ hm))
  refine Subrelation.wf (r := InvImage r (fun a : Σ n, Composition n ↦ a.2.blocks))
    (fun {a b} h ↦ h) hwf.onFun

lemma natAbs_lt_of_abs_le_of_ne {z : ℤ} {m : ℕ} (hle : |z| ≤ m) (hne : |z| ≠ m) :
    z.natAbs < m := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hle hne
    have h1 : z < m := lt_of_le_of_ne hle hne
    have h2 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    omega
  · rw [abs_of_nonpos hz] at hle hne
    have h1 : -z < m := lt_of_le_of_ne hle hne
    have h2 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz
    omega

/-- The recursive orbit-counting function $f$ from Equation  (lines 211–219).
Returns $0$ on the empty composition of $0$ and matches all four branches on nonempty compositions:
- $\lambda_1$ if $r = 1$,
- $\lambda_t + f(\lambda \setminus t)$ if $|s_t| = 0$,
- $f(\lambda \setminus t)$ if $\lambda_t = |s_t|$,
- $f(\lambda_1, \dots, \lambda_t - |s_t|, \dots, \lambda_r)$ otherwise. -/
noncomputable def dietOrbitRec : (Σ n, Composition n) → ℕ
  | ⟨n, c⟩ =>
    if hc0 : c.length = 0 then 0
    else if hc1 : c.length = 1 then c.blocksFun ⟨0, by omega⟩
    else
      let t := (pivotIndex c) (Nat.pos_of_ne_zero hc0)
      if hs0 : (transParam c) t = 0 then
        c.blocksFun t + dietOrbitRec ⟨n - c.blocksFun t, (eraseBlock c) t⟩
      else if hseq : |(transParam c) t| = (c.blocksFun t : ℤ) then
        dietOrbitRec ⟨n - c.blocksFun t, (eraseBlock c) t⟩
      else
        dietOrbitRec ⟨n - ((transParam c) t).natAbs,
          (subBlock c) t ((transParam c) t).natAbs
            (natAbs_lt_of_abs_le_of_ne
              ((abs_transParam_pivotIndex_le c) (Nat.pos_of_ne_zero hc0)) hseq)⟩
termination_by a => (a.2.length, a.1)
decreasing_by
  · apply Prod.Lex.left
    rw [(eraseBlock_length c)]
    omega
  · apply Prod.Lex.left
    rw [(eraseBlock_length c)]
    omega
  · have hpos : 0 < ((transParam c) ((pivotIndex c) (Nat.pos_of_ne_zero hc0))).natAbs :=
      Int.natAbs_pos.mpr hs0
    have hle_n : ((transParam c) ((pivotIndex c) (Nat.pos_of_ne_zero hc0))).natAbs ≤ n := by
      have hlt := natAbs_lt_of_abs_le_of_ne
        ((abs_transParam_pivotIndex_le c) (Nat.pos_of_ne_zero hc0)) hseq
      have h2 := c.blocksFun_le ((pivotIndex c) (Nat.pos_of_ne_zero hc0))
      omega
    rw [(subBlock_length c)]
    exact Prod.Lex.right _ (by omega)

private lemma dietOrbitRec_unfold (n : ℕ) (c : Composition n) :
    dietOrbitRec ⟨n, c⟩ =
      if hc0 : c.length = 0 then 0
      else if hc1 : c.length = 1 then c.blocksFun ⟨0, by omega⟩
      else
        let t := (pivotIndex c) (Nat.pos_of_ne_zero hc0)
        if (transParam c) t = 0 then
          c.blocksFun t + dietOrbitRec ⟨n - c.blocksFun t, (eraseBlock c) t⟩
        else if hseq : |(transParam c) t| = (c.blocksFun t : ℤ) then
          dietOrbitRec ⟨n - c.blocksFun t, (eraseBlock c) t⟩
        else
          dietOrbitRec ⟨n - ((transParam c) t).natAbs,
            (subBlock c) t ((transParam c) t).natAbs
              (natAbs_lt_of_abs_le_of_ne
                ((abs_transParam_pivotIndex_le c) (Nat.pos_of_ne_zero hc0)) hseq)⟩ := by
  exact dietOrbitRec.eq_1 n c

@[simp]
lemma dietOrbitRec_zero (c : Composition 0) : dietOrbitRec ⟨0, c⟩ = 0 := by
  rw [dietOrbitRec_unfold]
  have hc0 : c.length = 0 := by
    rcases c with ⟨blocks, hpos, hsum⟩
    cases blocks with
    | nil => rfl
    | cons a l =>
      have ha : 0 < a := hpos List.mem_cons_self
      simp at hsum
      omega
  simp [hc0]

lemma dietOrbitRec_length_one {n : ℕ} (c : Composition n) (hc1 : c.length = 1) :
    dietOrbitRec ⟨n, c⟩ = c.blocksFun ⟨0, by omega⟩ := by
  rw [dietOrbitRec_unfold]
  have hc0 : c.length ≠ 0 := by omega
  simp [hc1]

lemma dietOrbitRec_of_transParam_eq_zero {n : ℕ} (c : Composition n) (hc : 2 ≤ c.length)
    (hs0 : (transParam c) ((pivotIndex c) (by omega)) = 0) :
    dietOrbitRec ⟨n, c⟩ =
      c.blocksFun ((pivotIndex c) (by omega)) +
        dietOrbitRec ⟨n - c.blocksFun ((pivotIndex c) (by omega)),
          (eraseBlock c) ((pivotIndex c) (by omega))⟩ := by
  rw [dietOrbitRec_unfold]
  have hc0 : c.length ≠ 0 := by omega
  have hc1 : c.length ≠ 1 := by omega
  simp [hc0, hc1, hs0]

lemma dietOrbitRec_of_abs_eq {n : ℕ} (c : Composition n) (hc : 2 ≤ c.length)
    (hs0 : (transParam c) ((pivotIndex c) (by omega)) ≠ 0)
    (hseq : |(transParam c) ((pivotIndex c) (by omega))| =
      (c.blocksFun ((pivotIndex c) (by omega)) : ℤ)) :
    dietOrbitRec ⟨n, c⟩ =
      dietOrbitRec ⟨n - c.blocksFun ((pivotIndex c) (by omega)),
        (eraseBlock c) ((pivotIndex c) (by omega))⟩ := by
  rw [dietOrbitRec_unfold]
  have hc0 : c.length ≠ 0 := by omega
  have hc1 : c.length ≠ 1 := by omega
  simp [hc0, hc1, hs0, hseq]

lemma dietOrbitRec_of_abs_lt {n : ℕ} (c : Composition n) (hc : 2 ≤ c.length)
    (hs0 : (transParam c) ((pivotIndex c) (by omega)) ≠ 0)
    (hlt : ((transParam c) ((pivotIndex c) (by omega))).natAbs <
      c.blocksFun ((pivotIndex c) (by omega))) :
    dietOrbitRec ⟨n, c⟩ =
      dietOrbitRec ⟨n - ((transParam c) ((pivotIndex c) (by omega))).natAbs,
        (subBlock c) ((pivotIndex c) (by omega))
          ((transParam c) ((pivotIndex c) (by omega))).natAbs hlt⟩ := by
  rw [dietOrbitRec_unfold]
  have hc0 : c.length ≠ 0 := by omega
  have hc1 : c.length ≠ 1 := by omega
  have hneq : |(transParam c) ((pivotIndex c) (by omega))| ≠
      (c.blocksFun ((pivotIndex c) (by omega)) : ℤ) := by
    intro h_eq
    rcases le_total 0 ((transParam c) ((pivotIndex c) (by omega))) with hz | hz
    · rw [abs_of_nonneg hz] at h_eq
      have : (((transParam c) ((pivotIndex c) (by omega))).natAbs : ℤ) =
          (transParam c) ((pivotIndex c) (by omega)) := Int.natAbs_of_nonneg hz
      omega
    · rw [abs_of_nonpos hz] at h_eq
      have : (((transParam c) ((pivotIndex c) (by omega))).natAbs : ℤ) =
          -(transParam c) ((pivotIndex c) (by omega)) := Int.ofNat_natAbs_of_nonpos hz
      omega
  simp [hc0, hc1, hs0, hneq]

/-- Every recursive step of `dietOrbitRec` strictly decreases the composition in `ShortlexLT`
(line 248). -/
lemma shortlexLT_eraseBlock {n : ℕ} (c : Composition n) (t : Fin c.length) :
    ShortlexLT ⟨n - c.blocksFun t, (eraseBlock c) t⟩ ⟨n, c⟩ := by
  left
  dsimp only
  rw [(eraseBlock_length c)]
  have := t.isLt
  omega

lemma shortlexLT_subBlock {n : ℕ} (c : Composition n) (t : Fin c.length) {k : ℕ}
    (hk0 : 0 < k) (hk : k < c.blocksFun t) :
    ShortlexLT ⟨n - k, (subBlock c) t k hk⟩ ⟨n, c⟩ := by
  right
  refine ⟨(subBlock_length c) t k hk, ?_⟩
  rw [(subBlock_blocks c)]
  have hlex : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length) (x : ℕ) (hx : x < l[i]),
      List.Lex (· < ·) (l.set i x) l := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a l ih =>
      intro i hi x hx
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.getElem_cons_zero] at hx ⊢
        exact List.Lex.rel hx
      | succ i =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simp only [List.getElem_cons_succ] at hx
        simp only [List.set_cons_succ]
        exact List.Lex.cons (ih i hi x hx)
  exact hlex c.blocks t.1 t.isLt (c.blocksFun t - k) (by
    change c.blocks[t.1] - k < c.blocks[t.1]
    have hpos : 0 < c.blocks[t.1] := c.blocks_pos' t.1 t.isLt
    omega)

end RecursiveFunction

section ZeroTranslationLemma

variable {n : ℕ} (c : Composition n)

/-- Order-preserving bijection between the complement `Fin n \ B_t` and
`Fin (n - c.blocksFun t)`. -/
noncomputable def eraseComplEquiv (t : Fin c.length) :
    {x : Fin n // x ∉ (dietBlock c) t} ≃ Fin (n - c.blocksFun t) where
  toFun x := ⟨if x.1.1 < c.sizeUpTo t.1 then x.1.1 else x.1.1 - c.blocksFun t, by
    have hnot : ¬ (c.sizeUpTo t.1 ≤ x.1.1 ∧ x.1.1 < c.sizeUpTo (t.1 + 1)) :=
      fun h ↦ x.2 ((mem_dietBlock_iff_le_lt (c := c)).mpr h)
    have hsz := (sizeUpTo_add_blocksFun c) t
    have hlt := x.1.isLt
    split_ifs with h
    · have hle : c.blocksFun t ≤ n := c.blocksFun_le t
      have hlt2 : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
      omega
    · omega⟩
  invFun y := ⟨⟨if y.1 < c.sizeUpTo t.1 then y.1 else y.1 + c.blocksFun t, by
    have hy := y.isLt
    have hsz := (sizeUpTo_add_blocksFun c) t
    have hlt2 : c.sizeUpTo (t.1 + 1) ≤ n := c.sizeUpTo_le _
    split_ifs <;> omega⟩, by
    rw [mem_dietBlock_iff_le_lt]
    have hsz := (sizeUpTo_add_blocksFun c) t
    split_ifs <;> dsimp <;> omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hnot : ¬ (c.sizeUpTo t.1 ≤ x.1.1 ∧ x.1.1 < c.sizeUpTo (t.1 + 1)) :=
      fun h ↦ x.2 ((mem_dietBlock_iff_le_lt (c := c)).mpr h)
    have hsz := (sizeUpTo_add_blocksFun c) t
    dsimp only
    split_ifs <;> omega
  right_inv y := by
    apply Fin.ext
    have hsz := (sizeUpTo_add_blocksFun c) t
    dsimp only
    split_ifs <;> omega

/-- **Lemma:** If $s_t = 0$, then the symmetric discrete interval exchange
$T_\lambda$ has $\lambda_t + \gamma(T_{\lambda \setminus t})$ orbits. -/
theorem orbitCount_dietPerm_of_transParam_eq_zero (t : Fin c.length) (ht : (transParam c) t = 0) :
    TauCeti.orbitCount (dietPerm c) =
      c.blocksFun t + TauCeti.orbitCount (dietPerm ((eraseBlock c) t)) := by
  classical
  have hfix : ∀ x ∈ (dietBlock c) t, (dietPerm c) x = x := fun x hx ↦ by
    apply Fin.ext
    have h := (dietPerm_apply_of_mem_dietBlock c) hx
    rw [ht, add_zero] at h
    exact Int.ofNat.inj h
  have hstab : ∀ x : Fin n, x ∈ (dietBlock c) t ↔ (dietPerm c) x ∈ (dietBlock c) t := fun x ↦ by
    constructor
    · intro hx; rw [hfix x hx]; exact hx
    · intro hpx
      by_contra hx
      have hfix2 := hfix ((dietPerm c) x) hpx
      exact hx (((dietPerm c).injective hfix2).symm ▸ hpx)
  have hstab_not : ∀ x : Fin n, x ∉ (dietBlock c) t ↔ (dietPerm c) x ∉ (dietBlock c) t :=
    fun x ↦ not_congr (hstab x)
  have hconj : ((eraseComplEquiv c) t).permCongr
      ((dietPerm c).subtypePerm (p := fun x ↦ x ∉ (dietBlock c) t)
        fun x ↦ (hstab_not x).symm) = dietPerm ((eraseBlock c) t) := by
    ext y
    obtain ⟨x, rfl⟩ := ((eraseComplEquiv c) t).surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hnot : ¬ (c.sizeUpTo t.1 ≤ x.1.1 ∧ x.1.1 < c.sizeUpTo (t.1 + 1)) :=
      fun h ↦ x.2 ((mem_dietBlock_iff_le_lt (c := c)).mpr h)
    have hsz_sum : c.sizeUpTo t.1 + c.sizeUpTo (t.1 + 1) = n := by
      rw [(transParam_eq_sub_sizeUpTo c)] at ht
      omega
    have hsz_t : c.sizeUpTo t.1 + c.blocksFun t = c.sizeUpTo (t.1 + 1) :=
      (sizeUpTo_add_blocksFun c) t
    set i := c.index x.1
    have hxi_ge : c.sizeUpTo i.1 ≤ x.1.1 := c.sizeUpTo_index_le x.1
    have hxi_lt : x.1.1 < c.sizeUpTo (i.1 + 1) := by
      simpa [Nat.succ_eq_add_one] using c.lt_sizeUpTo_index_succ x.1
    have hpx_val := (dietPerm_apply_coe c) x.1
    change (((dietPerm c) x.1 : ℕ) : ℤ) = (x.1.1 : ℤ) + (transParam c) i at hpx_val
    have hi_ne : i ≠ t := fun heq ↦ x.2 ((mem_dietBlock_iff (c := c)).mpr heq)
    rcases lt_or_gt_of_ne hi_ne with hit | hti
    · have hx_lt : x.1.1 < c.sizeUpTo t.1 :=
        lt_of_lt_of_le hxi_lt (c.monotone_sizeUpTo hit)
      have hpx_ge : c.sizeUpTo (t.1 + 1) ≤ ((dietPerm c) x.1 : ℕ) := by
        rw [(transParam_eq_sub_sizeUpTo c)] at hpx_val
        have hle : c.sizeUpTo (i.1 + 1) ≤ c.sizeUpTo t.1 := c.monotone_sizeUpTo hit
        omega
      have hy_val : (((eraseComplEquiv c) t x : ℕ)) = x.1.1 := by
        dsimp [eraseComplEquiv]; exact ite_eq_left_iff.mpr fun hnot' ↦ False.elim (hnot' hx_lt)
      have hi_eb : i.1 < ((eraseBlock c) t).length := by
        rw [(eraseBlock_length c)]; have := t.isLt; omega
      have hy_mem : (eraseComplEquiv c) t x ∈
          (dietBlock ((eraseBlock c) t)) ⟨i.1, hi_eb⟩ := by
        rw [mem_dietBlock_iff_le_lt, hy_val, (eraseBlock_sizeUpTo_le c) t hit.le,
          (eraseBlock_sizeUpTo_le c) t (by dsimp only; omega)]
        exact ⟨hxi_ge, hxi_lt⟩
      have hres := (dietPerm_apply_of_mem_dietBlock ((eraseBlock c) t)) hy_mem
      rw [(transParam_eraseBlock_lt c) t _ hit, hy_val] at hres
      have hfin_i : (⟨(⟨i.1, hi_eb⟩ : Fin _).1, by
          have := (eraseBlock_length c) t; dsimp only; omega⟩ : Fin c.length) = i :=
        Fin.ext rfl
      rw [hfin_i] at hres
      have hlhs : (((eraseComplEquiv c) t
          ⟨(dietPerm c) x.1, (hstab_not x.1).mp x.2⟩ : ℕ) : ℤ) =
          (((dietPerm c) x.1 : ℕ) : ℤ) - (c.blocksFun t : ℤ) := by
        have hval_r : (((eraseComplEquiv c) t
            ⟨(dietPerm c) x.1, (hstab_not x.1).mp x.2⟩ : ℕ)) =
            ((dietPerm c) x.1 : ℕ) - c.blocksFun t := by
          dsimp [eraseComplEquiv]
          exact ite_eq_right_iff.mpr fun hlt' ↦ by omega
        have hle_bt : c.blocksFun t ≤ ((dietPerm c) x.1 : ℕ) := by omega
        rw [hval_r, Nat.cast_sub hle_bt]
      have heq_z : (((eraseComplEquiv c) t ⟨(dietPerm c) x.1, (hstab_not x.1).mp x.2⟩ : ℕ) : ℤ) =
          (((dietPerm ((eraseBlock c) t)) ((eraseComplEquiv c) t x) : ℕ) : ℤ) := by
        omega
      exact Int.ofNat.inj heq_z
    · have hx_ge : c.sizeUpTo (t.1 + 1) ≤ x.1.1 :=
        le_trans (c.monotone_sizeUpTo hti) hxi_ge
      have hpx_lt : ((dietPerm c) x.1 : ℕ) < c.sizeUpTo t.1 := by
        rw [(transParam_eq_sub_sizeUpTo c)] at hpx_val
        have hle : c.sizeUpTo (t.1 + 1) ≤ c.sizeUpTo i.1 := c.monotone_sizeUpTo hti
        omega
      have hy_val : (((eraseComplEquiv c) t x : ℕ)) = x.1.1 - c.blocksFun t := by
        dsimp [eraseComplEquiv]
        exact ite_eq_right_iff.mpr fun hlt' ↦ by omega
      have hi1_lt : i.1 - 1 < ((eraseBlock c) t).length := by
        rw [(eraseBlock_length c)]; have := i.isLt; omega
      have hbt_le1 : c.blocksFun t ≤ c.sizeUpTo i.1 := by
        have : c.sizeUpTo (t.1 + 1) ≤ c.sizeUpTo i.1 := c.monotone_sizeUpTo hti
        omega
      have hbt_le2 : c.blocksFun t ≤ c.sizeUpTo (i.1 + 1) :=
        hbt_le1.trans (c.monotone_sizeUpTo (by omega))
      have hy_mem : (eraseComplEquiv c) t x ∈
          (dietBlock ((eraseBlock c) t)) ⟨i.1 - 1, hi1_lt⟩ := by
        rw [mem_dietBlock_iff_le_lt, hy_val,
          (eraseBlock_sizeUpTo_gt c) t (by dsimp only; omega),
          (eraseBlock_sizeUpTo_gt c) t (by dsimp only; omega)]
        dsimp only
        have hi_sub1 : i.1 - 1 + 1 = i.1 := by omega
        simp only [hi_sub1]
        omega
      have hres := (dietPerm_apply_of_mem_dietBlock ((eraseBlock c) t)) hy_mem
      have htp_ge := (transParam_eraseBlock_ge c) t ⟨i.1 - 1, hi1_lt⟩ (by dsimp only; omega)
      have hi_sub : (⟨(⟨i.1 - 1, hi1_lt⟩ : Fin _).1 + 1, by
          have := (eraseBlock_length c) t; dsimp only; omega⟩ : Fin c.length) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hi_sub] at htp_ge
      rw [htp_ge, hy_val] at hres
      have hbt_le_x : c.blocksFun t ≤ x.1.1 := by omega
      have hlhs : (((eraseComplEquiv c) t
          ⟨(dietPerm c) x.1, (hstab_not x.1).mp x.2⟩ : ℕ) : ℤ) =
          (((dietPerm c) x.1 : ℕ) : ℤ) := by
        have hval_l : (((eraseComplEquiv c) t
            ⟨(dietPerm c) x.1, (hstab_not x.1).mp x.2⟩ : ℕ)) = ((dietPerm c) x.1 : ℕ) := by
          dsimp [eraseComplEquiv]
          exact ite_eq_left_iff.mpr fun hnot' ↦ False.elim (hnot' hpx_lt)
        rw [hval_l]
      rw [Nat.cast_sub hbt_le_x] at hres
      have heq_z : (((eraseComplEquiv c) t ⟨(dietPerm c) x.1, (hstab_not x.1).mp x.2⟩ : ℕ) : ℤ) =
          (((dietPerm ((eraseBlock c) t)) ((eraseComplEquiv c) t x) : ℕ) : ℤ) := by
        omega
      exact Int.ofNat.inj heq_z
  have hfull := Equiv.Perm.fullCycleType_eq_add_subtypePerm (dietPerm c)
    (fun x ↦ x ∈ (dietBlock c) t) (fun x ↦ (hstab x).symm)
  have hsub_one : (dietPerm c).subtypePerm (p := fun x ↦ x ∈ (dietBlock c) t)
      (fun x ↦ (hstab x).symm) = 1 := by
    ext ⟨x, hx⟩
    exact congrArg Fin.val (hfix x hx)
  have hcard_Bt : Fintype.card {x : Fin n // x ∈ (dietBlock c) t} = c.blocksFun t := by
    rw [Fintype.card_of_subtype ((dietBlock c) t) (fun _ ↦ Iff.rfl), dietBlock_def]
    rw [Finset.card_image_of_injective _ (c.embedding t).injective, Finset.card_fin]
  have hft_card : ((dietPerm c).subtypePerm (p := fun x ↦ x ∈ (dietBlock c) t)
      fun x ↦ (hstab x).symm).fullCycleType.card =
      Fintype.card {x : Fin n // x ∈ (dietBlock c) t} := by
    have hft := congrArg Equiv.Perm.fullCycleType hsub_one
    rw [Equiv.Perm.fullCycleType_one] at hft
    convert congrArg Multiset.card hft
    simp
  have hcard_tot : TauCeti.orbitCount (dietPerm c) =
      Fintype.card {x : Fin n // x ∈ (dietBlock c) t} +
        TauCeti.orbitCount ((dietPerm c).subtypePerm (p := fun x ↦ x ∉ (dietBlock c) t)
          fun x ↦ (hstab_not x).symm) := by
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition, ← Equiv.Perm.fullCycleType_def, hfull,
      Multiset.card_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · convert hft_card
    · rw [Equiv.Perm.fullCycleType_def, ← Equiv.Perm.orbitCount_eq_card_parts_partition]
  rw [hcard_tot, hcard_Bt, ← Equiv.orbitCount_permCongr ((eraseComplEquiv c) t), hconj]

end ZeroTranslationLemma

end Papers.arxiv_1810_13000

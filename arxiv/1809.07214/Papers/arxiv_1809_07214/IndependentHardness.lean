module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.IndependentHardnessOuter

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of `Independent-Subdivision` (Section 3)

Formalizes Section 3 of arXiv:1809.07214: even-cycle and 9-wheel independence bounds, completeness
on rectangular bounded faces (`ind_complete_rect`), soundness on all bounded rectilinear faces
(`ind_sound_all`), Lemma 3 (`lemma_ind_np_hard`), the all-rectilinear-faces extension
(`lemma_ind_all_faces`), polynomial-time computability of `indReduction`, Theorem 4
(`thm_ind_rect_npHard`), and the all-faces NP-hardness theorem (`thm_ind_all_npHard`).

## Main results

* `lemma_ind_np_hard`: **Lemma 3** (`main.tex:381`) — `φ` is satisfiable iff
  `rectFaces (indSubdivision φ)` admits an independent set of size `n(4m - 1) + 4m`.
* `lemma_ind_all_faces`: Section 3 extension (`main.tex:405-407`) to all bounded rectilinear faces.
* `thm_ind_rect_npHard`: **Theorem 4** (`main.tex:400`) — `IndependentSubdivisionRect` is
  unconditionally NP-hard under standard Lean axioms.
* `thm_ind_all_npHard`: `IndependentSubdivision` (all bounded rectilinear faces) is
  unconditionally NP-hard under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Combinatorial Even-Cycle (`C_{2L}`) and 9-Wheel (`W₉`) Independence Bounds -/

private lemma evenCycle_half_injOn {L : ℕ} {A : Finset (Fin (2 * L))}
    (hind : ∀ u ∈ A, ∀ v ∈ A, (u.1 + 1) % (2 * L) ≠ v.1) :
    Set.InjOn (fun u : Fin (2 * L) => (⟨u.1 / 2, by have := u.isLt; omega⟩ : Fin L))
      (↑A : Set (Fin (2 * L))) := by
  intro u hu v hv heq
  have hd : u.1 / 2 = v.1 / 2 := congrArg Fin.val heq
  by_contra hne
  have hne' : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
  have hu' := u.isLt; have hv' := v.isLt
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hind u hu v hv (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · exact hind v hv u hu (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

private lemma indep_even_cycle_le {L : ℕ} (A : Finset (Fin (2 * L)))
    (hind : ∀ u ∈ A, ∀ v ∈ A, (u.1 + 1) % (2 * L) ≠ v.1) : A.card ≤ L :=
  (Finset.card_image_of_injOn (evenCycle_half_injOn hind)).symm.trans_le
    ((Finset.card_le_univ _).trans (by simp))

private lemma indep_even_cycle_eq_iff {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin (2 * L)))
    (hind : ∀ u ∈ A, ∀ v ∈ A, (u.1 + 1) % (2 * L) ≠ v.1) (hcard : A.card = L) :
    (∀ u : Fin (2 * L), u ∈ A ↔ u.1 % 2 = 0) ∨ (∀ u : Fin (2 * L), u ∈ A ↔ u.1 % 2 = 1) := by
  let f : Fin (2 * L) → Fin L := fun u => ⟨u.1 / 2, by have := u.isLt; omega⟩
  have himg : A.image f = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn (evenCycle_half_injOn hind), hcard, Fintype.card_fin])
  have hpair : ∀ q (hq : q < L),
      ⟨2 * q, by omega⟩ ∈ A ∨ ⟨2 * q + 1, by omega⟩ ∈ A := by
    intro q hq
    have hmem : (⟨q, hq⟩ : Fin L) ∈ A.image f := himg ▸ Finset.mem_univ _
    obtain ⟨u, huA, hfu⟩ := Finset.mem_image.mp hmem
    have hd : u.1 / 2 = q := congrArg Fin.val hfu
    by_cases he : u.1 % 2 = 0
    · left; convert huA using 1; ext; dsimp only; omega
    · right; convert huA using 1; ext; dsimp only; omega
  have hstep_odd : ∀ q (hq : q < L), ⟨2 * q + 1, by omega⟩ ∈ A →
      ⟨(2 * q + 3) % (2 * L), Nat.mod_lt _ (by omega)⟩ ∈ A := by
    intro q hq hodd
    have hnext_not : ⟨(2 * q + 2) % (2 * L), Nat.mod_lt _ (by omega)⟩ ∉ A := fun hmem =>
      hind ⟨2 * q + 1, by omega⟩ hodd _ hmem rfl
    by_cases hql : q + 1 < L
    · rcases hpair (q + 1) hql with hev | hod
      · exfalso; apply hnext_not; convert hev using 1; ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · convert hod using 1; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rcases hpair 0 (by omega) with hev | hod
      · exfalso; apply hnext_not; convert hev using 1; ext; dsimp only
        rw [show 2 * q + 2 = 2 * L by omega, Nat.mod_self]
      · convert hod using 1; ext; dsimp only
        rw [show 2 * q + 3 = 1 + 2 * L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : (⟨0, by omega⟩ : Fin (2 * L)) ∈ A
  · left
    have hno_odd : ∀ q (hq : q < L), ⟨2 * q + 1, by omega⟩ ∉ A := by
      intro q hq
      suffices ∀ d (hd : d ≤ L - 1 - q), ⟨2 * (L - 1 - d) + 1, by omega⟩ ∉ A by
        have := this (L - 1 - q) le_rfl
        convert this using 2; ext; dsimp only; omega
      intro d
      induction d with
      | zero =>
        intro _ hmem
        exact hind ⟨2 * (L - 1 - 0) + 1, by omega⟩ hmem ⟨0, by omega⟩ h0 (by
          dsimp only; rw [show 2 * (L - 1 - 0) + 1 + 1 = 2 * L by omega, Nat.mod_self])
      | succ d ih =>
        intro hd hmem
        have hnxt := hstep_odd (L - 1 - (d + 1)) (by omega) hmem
        apply ih (by omega)
        convert hnxt using 1; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    intro u
    have hu := u.isLt
    constructor
    · intro huA
      by_contra hne
      apply hno_odd (u.1 / 2) (by omega)
      convert huA using 1; ext; dsimp only; omega
    · intro hev
      rcases hpair (u.1 / 2) (by omega) with h1 | h2
      · convert h1 using 1; ext; dsimp only; omega
      · exact (hno_odd (u.1 / 2) (by omega) h2).elim
  · right
    have h1 : (⟨1, by omega⟩ : Fin (2 * L)) ∈ A := (hpair 0 (by omega)).resolve_left h0
    have hall_odd : ∀ q (hq : q < L), ⟨2 * q + 1, by omega⟩ ∈ A := by
      intro q
      induction q with
      | zero => intro _; exact h1
      | succ q ih =>
        intro hq
        have hnxt := hstep_odd q (by omega) (ih (by omega))
        convert hnxt using 1; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    intro u
    have hu := u.isLt
    constructor
    · intro huA
      by_contra hne
      by_cases hu0 : u.1 = 0
      · exact h0 (by convert huA using 1; ext; exact hu0.symm)
      · have hprev := hall_odd ((u.1 - 1) / 2) (by omega)
        exact hind _ hprev u huA (by
          dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · intro hodd
      have := hall_odd (u.1 / 2) (by omega)
      convert this using 1; ext; dsimp only; omega

private lemma indep_even_cycle_avoid_pair_le {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin (2 * L)))
    (hind : ∀ u ∈ A, ∀ v ∈ A, (u.1 + 1) % (2 * L) ≠ v.1)
    {k : ℕ} (hk : k < 2 * L)
    (hk0 : ⟨k, hk⟩ ∉ A)
    (hk1 : ⟨(k + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩ ∉ A) :
    A.card ≤ L - 1 := by
  let shift : ℕ → ℕ := fun x => (x + 2 * L - (k + 2) % (2 * L)) % (2 * L)
  have hshift_lt : ∀ u ∈ A, shift u.1 < 2 * L - 2 := by
    intro u huA
    have hu := u.isLt
    have hne0 : u.1 ≠ k := fun h => hk0 (by convert huA using 1; ext; exact h.symm)
    have hne1 : u.1 ≠ (k + 1) % (2 * L) := fun h => hk1 (by convert huA using 1; ext; exact h.symm)
    dsimp only [shift]
    by_cases hkl : k + 2 < 2 * L
    · rw [Nat.mod_eq_of_lt hkl]
      rw [Nat.mod_eq_of_lt (by omega)] at hne1
      by_cases hge : k + 2 ≤ u.1
      · rw [show u.1 + 2 * L - (k + 2) = (u.1 - (k + 2)) + 2 * L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hk2 : k + 2 = 2 * L
      · rw [hk2, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        rw [Nat.mod_eq_of_lt (by omega)] at hne1; omega
      · have hk_eq : k = 2 * L - 1 := by omega
        have hmod1 : (k + 1) % (2 * L) = 0 := by rw [show k + 1 = 2 * L by omega, Nat.mod_self]
        have hmod2 : (k + 2) % (2 * L) = 1 := by
          rw [show k + 2 = 1 + 2 * L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1] at hne1
        rw [hmod2, show u.1 + 2 * L - 1 = (u.1 - 1) + 2 * L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hL1 : L = 1
  · subst hL1
    have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
      have := hshift_lt u hu; omega
    simp [hA0]
  · have hL2 : 2 ≤ L := by omega
    let g : Fin (2 * L) → Fin (L - 1) := fun u =>
      if h : shift u.1 < 2 * L - 2 then ⟨shift u.1 / 2, by omega⟩ else ⟨0, by omega⟩
    have hlt_mod : (k + 2) % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    set r := (k + 2) % (2 * L)
    have hstep : ∀ x < 2 * L, shift x = if r ≤ x then x - r else x + 2 * L - r := fun x hx => by
      dsimp only [shift, r]
      split_ifs with hrx
      · rw [show x + 2 * L - r = (x - r) + 2 * L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hinj : Set.InjOn g (↑A : Set (Fin (2 * L))) := by
      intro u hu v hv heq
      have hsu := hshift_lt u hu; have hsv := hshift_lt v hv
      have hd : shift u.1 / 2 = shift v.1 / 2 := by
        have h' := congrArg Fin.val heq
        simp only [g, hsu, hsv, ↓reduceDIte] at h'; exact h'
      have hshift_succ : ∀ a b : Fin (2 * L), shift a.1 + 1 = shift b.1 →
          (a.1 + 1) % (2 * L) = b.1 := by
        intro a b hab
        have ha := a.isLt; have hb := b.isLt
        rw [hstep a.1 ha, hstep b.1 hb] at hab
        split_ifs at hab
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases ha1 : a.1 + 1 < 2 * L
          · rw [Nat.mod_eq_of_lt ha1]; omega
          · rw [show a.1 + 1 = 2 * L by omega, Nat.mod_self]; omega
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      by_contra hne
      have hne_s : shift u.1 ≠ shift v.1 := fun hse => by
        have hu' := u.isLt; have hv' := v.isLt
        rw [hstep u.1 hu', hstep v.1 hv'] at hse
        split_ifs at hse <;> exact hne (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · exact hind u hu v hv (hshift_succ u v (by omega))
      · exact hind v hv u hu (hshift_succ v u (by omega))
    calc A.card = (A.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = L - 1 := by simp

private lemma card_pair_le_one {α : Type*} [DecidableEq α] {T : Finset α} {a b : α}
    (h : ¬(a ∈ T ∧ b ∈ T)) : (T ∩ ({a, b} : Finset α)).card ≤ 1 := by
  by_cases ha : a ∈ T
  · have hb : b ∉ T := fun hb => h ⟨ha, hb⟩
    have hsub : T ∩ ({a, b} : Finset α) ⊆ {a} := fun x hx => by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl
      · rfl
      · exact (hb hx.1).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : T ∩ ({a, b} : Finset α) ⊆ {b} := fun x hx => by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl
      · exact (ha hx.1).elim
      · rfl
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Adjacency predicate for the 9-wheel `W₉` on `Fin 10` (`0` = center, `1-4-5-2-6-7-3-9-8-1`). -/
private def IsWheelIndep (T : Finset (Fin 10)) : Prop :=
  (∀ j : Fin 10, j ≠ 0 → ¬(0 ∈ T ∧ j ∈ T)) ∧
  ¬(1 ∈ T ∧ 4 ∈ T) ∧ ¬(4 ∈ T ∧ 5 ∈ T) ∧ ¬(5 ∈ T ∧ 2 ∈ T) ∧
  ¬(2 ∈ T ∧ 6 ∈ T) ∧ ¬(6 ∈ T ∧ 7 ∈ T) ∧ ¬(7 ∈ T ∧ 3 ∈ T) ∧
  ¬(3 ∈ T ∧ 9 ∈ T) ∧ ¬(9 ∈ T ∧ 8 ∈ T) ∧ ¬(8 ∈ T ∧ 1 ∈ T)

private lemma wheel_card_le_of_cover {T : Finset (Fin 10)} {B₁ B₂ B₃ B₄ : Finset (Fin 10)}
    (hcov : T ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄) :
    T.card ≤ (T ∩ B₁).card + (T ∩ B₂).card + (T ∩ B₃).card + (T ∩ B₄).card := by
  have hsub : T ⊆ (T ∩ B₁) ∪ (T ∩ B₂) ∪ (T ∩ B₃) ∪ (T ∩ B₄) := fun x hx => by
    have := hcov hx; simp only [Finset.mem_union, Finset.mem_inter] at this ⊢; tauto
  calc T.card ≤ ((T ∩ B₁) ∪ (T ∩ B₂) ∪ (T ∩ B₃) ∪ (T ∩ B₄)).card := Finset.card_le_card hsub
    _ ≤ ((T ∩ B₁) ∪ (T ∩ B₂) ∪ (T ∩ B₃)).card + (T ∩ B₄).card := Finset.card_union_le _ _
    _ ≤ ((T ∩ B₁) ∪ (T ∩ B₂)).card + (T ∩ B₃).card + (T ∩ B₄).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (T ∩ B₁).card + (T ∩ B₂).card + (T ∩ B₃).card + (T ∩ B₄).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _

private lemma wheel_card_le_one_of_zero {T : Finset (Fin 10)} (hW : IsWheelIndep T)
    (h0 : (0 : Fin 10) ∈ T) : T.card ≤ 1 :=
  (Finset.card_le_card fun x hx => Finset.mem_singleton.mpr
    (by by_contra hne; exact hW.1 x hne ⟨h0, hx⟩)).trans (by simp)

private lemma wheel_card_le_four {T : Finset (Fin 10)} (hW : IsWheelIndep T) : T.card ≤ 4 := by
  by_cases h0 : (0 : Fin 10) ∈ T
  · exact (wheel_card_le_one_of_zero hW h0).trans (by omega)
  · by_cases h1 : (1 : Fin 10) ∈ T
    · have h4 : (4 : Fin 10) ∉ T := fun h => hW.2.1 ⟨h1, h⟩
      have h8 : (8 : Fin 10) ∉ T := fun h => hW.2.2.2.2.2.2.2.2.2 ⟨h, h1⟩
      have := wheel_card_le_of_cover (T := T) (B₁ := {1}) (B₂ := {5, 2}) (B₃ := {6, 7})
        (B₄ := {3, 9}) (fun x hx => by fin_cases x <;> simp_all)
      have c1 : (T ∩ ({1} : Finset (Fin 10))).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      have := card_pair_le_one hW.2.2.2.1; have := card_pair_le_one hW.2.2.2.2.2.1
      have := card_pair_le_one hW.2.2.2.2.2.2.2.1; omega
    · have := wheel_card_le_of_cover (T := T) (B₁ := {4, 5}) (B₂ := {2, 6}) (B₃ := {7, 3})
        (B₄ := {9, 8}) (fun x hx => by fin_cases x <;> simp_all)
      have := card_pair_le_one hW.2.2.1; have := card_pair_le_one hW.2.2.2.2.1
      have := card_pair_le_one hW.2.2.2.2.2.2.1; have := card_pair_le_one hW.2.2.2.2.2.2.2.2.1
      omega

private lemma wheel_card_eq_four_imp_leg {T : Finset (Fin 10)} (hW : IsWheelIndep T)
    (hcard : T.card = 4) : (1 : Fin 10) ∈ T ∨ (2 : Fin 10) ∈ T ∨ (3 : Fin 10) ∈ T := by
  by_contra hno; push Not at hno; rcases hno with ⟨h1, h2, h3⟩
  by_cases h0 : (0 : Fin 10) ∈ T
  · have := wheel_card_le_one_of_zero hW h0; omega
  · have hcov := wheel_card_le_of_cover (T := T) (B₁ := {4, 5}) (B₂ := {6, 7}) (B₃ := {9, 8})
      (B₄ := ∅) (fun x hx => by fin_cases x <;> simp_all)
    simp only [Finset.inter_empty, Finset.card_empty] at hcov
    have := card_pair_le_one hW.2.2.1; have := card_pair_le_one hW.2.2.2.2.2.1
    have := card_pair_le_one hW.2.2.2.2.2.2.2.2.1; omega

private lemma wheel_avoid_left_le_three {T : Finset (Fin 10)} (hW : IsWheelIndep T)
    (h1 : (1 : Fin 10) ∉ T) (h4 : (4 : Fin 10) ∉ T)
    (h5 : (5 : Fin 10) ∉ T) (h2 : (2 : Fin 10) ∉ T) : T.card ≤ 3 := by
  by_cases h0 : (0 : Fin 10) ∈ T
  · exact (wheel_card_le_one_of_zero hW h0).trans (by omega)
  · have hcov := wheel_card_le_of_cover (T := T) (B₁ := {6, 7}) (B₂ := {3, 9}) (B₃ := {8})
      (B₄ := ∅) (fun x hx => by fin_cases x <;> simp_all)
    simp only [Finset.inter_empty, Finset.card_empty] at hcov
    have c3 : (T ∩ ({8} : Finset (Fin 10))).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have := card_pair_le_one hW.2.2.2.2.2.1; have := card_pair_le_one hW.2.2.2.2.2.2.2.1; omega

private lemma wheel_avoid_right_le_three {T : Finset (Fin 10)} (hW : IsWheelIndep T)
    (h2 : (2 : Fin 10) ∉ T) (h6 : (6 : Fin 10) ∉ T)
    (h7 : (7 : Fin 10) ∉ T) (h3 : (3 : Fin 10) ∉ T) : T.card ≤ 3 := by
  by_cases h0 : (0 : Fin 10) ∈ T
  · exact (wheel_card_le_one_of_zero hW h0).trans (by omega)
  · have hcov := wheel_card_le_of_cover (T := T) (B₁ := {1, 4}) (B₂ := {5}) (B₃ := {9, 8})
      (B₄ := ∅) (fun x hx => by fin_cases x <;> simp_all)
    simp only [Finset.inter_empty, Finset.card_empty] at hcov
    have c2 : (T ∩ ({5} : Finset (Fin 10))).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have := card_pair_le_one hW.2.1; have := card_pair_le_one hW.2.2.2.2.2.2.2.2.1; omega

private lemma wheel_avoid_both_le_one {T : Finset (Fin 10)} (hW : IsWheelIndep T)
    (h1 : (1 : Fin 10) ∉ T) (h4 : (4 : Fin 10) ∉ T) (h5 : (5 : Fin 10) ∉ T)
    (h2 : (2 : Fin 10) ∉ T) (h6 : (6 : Fin 10) ∉ T) (h7 : (7 : Fin 10) ∉ T)
    (h3 : (3 : Fin 10) ∉ T) : T.card ≤ 1 := by
  by_cases h0 : (0 : Fin 10) ∈ T
  · exact wheel_card_le_one_of_zero hW h0
  · exact (Finset.card_le_card fun x hx => Finset.mem_inter.mpr ⟨hx, by
      fin_cases x <;> simp_all⟩).trans (card_pair_le_one hW.2.2.2.2.2.2.2.2.1)

/-! ### 2. Geometric Disjointness, Adjacency, and Face-Family Injectivity -/

private lemma intRect_nonempty {a b c d : ℤ} (hx : a ≤ b) (hy : c ≤ d) :
    (intRect a b c d).Nonempty :=
  ⟨((a : ℝ), (c : ℝ)), ⟨le_rfl, by dsimp only; exact_mod_cast hx⟩,
    ⟨le_rfl, by dsimp only; exact_mod_cast hy⟩⟩

private lemma indCycleRect_nonempty {m i k : ℕ} : (indCycleRect m i k).Nonempty := by
  simp only [indCycleRect_eq]; split_ifs <;> exact intRect_nonempty (by omega) (by omega)

private lemma indCycleRect_xBounds {m i k : ℕ} (hm : 1 ≤ m) :
    indCycleRect m i k ⊆ intRect (indX0 m i) (indXR m i + 1) 0 3 := by
  have hxr : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by simp only [indXR_eq]; omega
  simp only [indCycleRect_eq]
  split_ifs with h0 htop hmid
  all_goals
    intro p hp
    simp only [mem_intRect_iff] at hp ⊢
    exact ⟨⟨le_trans (by exact_mod_cast (by omega)) hp.1.1,
      le_trans hp.1.2 (by exact_mod_cast (by omega))⟩,
      ⟨le_trans (by exact_mod_cast (by omega)) hp.2.1,
       le_trans hp.2.2 (by exact_mod_cast (by omega))⟩⟩

private lemma indCycleRect_disjoint_of_var_ne {m i₁ i₂ k₁ k₂ : ℕ} (hm : 1 ≤ m) (hne : i₁ ≠ i₂) :
    Disjoint (indCycleRect m i₁ k₁) (indCycleRect m i₂ k₂) := by
  apply Disjoint.mono (indCycleRect_xBounds hm) (indCycleRect_xBounds hm)
  have hxr1 : indX0 m i₁ < indXR m i₁ + 1 := by simp only [indXR_eq]; omega
  have hxr2 : indX0 m i₂ < indXR m i₂ + 1 := by simp only [indXR_eq]; omega
  rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (indX0_lt_of_lt hlt)
  · exact Or.inr (Or.inl (indX0_lt_of_lt hgt))

private lemma indCycleRect_disjoint_of_parity {m i k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hk₁ : k₁ < 8 * m - 2) (hk₂ : k₂ < 8 * m - 2)
    (hne : k₁ ≠ k₂) (hpar : k₁ % 2 = k₂ % 2) :
    Disjoint (indCycleRect m i k₁) (indCycleRect m i k₂) := by
  have hxr : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by simp only [indXR_eq]; omega
  simp only [indCycleRect_eq]
  split_ifs <;>
    (rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega)

private lemma indCycleRect_inj {m i k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hk₁ : k₁ < 8 * m - 2) (hk₂ : k₂ < 8 * m - 2)
    (heq : indCycleRect m i k₁ = indCycleRect m i k₂) : k₁ = k₂ := by
  have hxr : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by simp only [indXR_eq]; omega
  simp only [indCycleRect_eq] at heq
  split_ifs at heq <;>
    (rw [intRect_eq_iff (by omega) (by omega) (by omega) (by omega)] at heq; omega)

private lemma indR5_ne_indCycleRect {m i k : ℕ} (hm : 1 ≤ m) :
    intRect (indX0 m i + 1) (indXR m i) 1 2 ≠ indCycleRect m i k := by
  have hxr : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by simp only [indXR_eq]; omega
  intro heq; simp only [indCycleRect_eq] at heq
  split_ifs at heq <;>
    (rw [intRect_eq_iff (by omega) (by omega) (by omega) (by omega)] at heq; omega)

private lemma indClauseRect_ne_varRect {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (k : Fin 10) {f : Set (ℝ × ℝ)}
    (hf : IsIndVarRect φ f) : indClauseRect φ c k ≠ f := by
  have hm := hval.2.1
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  simp only [isIndVarRect_iff] at hf
  rcases hf with ⟨i, _, rfl | ⟨j, _, rfl⟩⟩
  · have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by
      simp only [indXR_eq]; omega
    intro heq; simp only [indClauseRect_eq] at heq
    cases hcs : c.side <;> fin_cases k <;>
      (simp only [indClauseRectCoords_eq, hcs] at heq;
       rw [intRect_eq_iff (by omega) (by omega) (by omega) (by omega)] at heq; omega)
  · have hxr : indXR φ.clauses.length i =
        indX0 φ.clauses.length i + 1 + 3 * ((4 * φ.clauses.length - 2 : ℕ) : ℤ) := by
      simp only [indXR_eq]; omega
    intro heq; simp only [indClauseRect_eq] at heq; simp only [indCycleRect_eq] at heq
    cases hcs : c.side <;> fin_cases k <;>
      (simp only [indClauseRectCoords_eq, hcs] at heq;
       split_ifs at heq <;>
         (rw [intRect_eq_iff (by omega) (by omega) (by omega) (by omega)] at heq; omega))

private lemma indClauseRect_inj_k {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {k₁ k₂ : Fin 10}
    (heq : indClauseRect φ c k₁ = indClauseRect φ c k₂) : k₁ = k₂ := by
  by_cases h : k₁ = k₂
  · exact h
  · exfalso
    have hh := (hval.2.2.2.1 c hc).2.2.2
    have hxo := indClause_x_order hval hc
    simp only [indClauseRect_eq] at heq
    cases hcs : c.side <;> fin_cases k₁ <;> fin_cases k₂ <;>
      first
      | exact h rfl
      | (simp only [indClauseRectCoords_eq, hcs] at heq;
         rw [intRect_eq_iff (by omega) (by omega) (by omega) (by omega)] at heq; omega)

private lemma indClauseRect_bbox {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (k : Fin 10) :
    indClauseRect φ c k ⊆
      intRect (indLegX φ c c.v1 c.p1) (indLegX φ c c.v3 c.p3 + 1)
        (if c.side then 3 else -5 * (c.height : ℤ) - 2)
        (if c.side then 5 * (c.height : ℤ) + 5 else 0) := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  simp only [indClauseRect_eq]
  cases hcs : c.side <;> fin_cases k <;>
    (simp only [indClauseRectCoords_eq, hcs, Bool.false_eq_true, ↓reduceIte]; intro p hp;
     simp only [mem_intRect_iff] at hp ⊢;
     exact ⟨⟨le_trans (by exact_mod_cast (by omega)) hp.1.1,
       le_trans hp.1.2 (by exact_mod_cast (by omega))⟩,
       ⟨le_trans (by exact_mod_cast (by omega)) hp.2.1,
        le_trans hp.2.2 (by exact_mod_cast (by omega))⟩⟩)

private lemma indClauseRect_disjoint_lower {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c c' : RP3SATClause} (hc : c ∈ φ.clauses) (hc' : c' ∈ φ.clauses)
    (hside : c'.side = c.side) (hlt : c'.height < c.height) (k k' : Fin 10) :
    Disjoint (indClauseRect φ c k) (indClauseRect φ c' k') := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hh' := (hval.2.2.2.1 c' hc').2.2.2
  have hxo := indClause_x_order hval hc
  have hxo' := indClause_x_order hval hc'
  have h1 := indLeg_outside_lower_clause hval hc' hc hside hlt (v := c.v1)
    (by simp [clauseTouches_eq]) c.p1
  have h2 := indLeg_outside_lower_clause hval hc' hc hside hlt (v := c.v2)
    (by simp [clauseTouches_eq]) c.p2
  have h3 := indLeg_outside_lower_clause hval hc' hc hside hlt (v := c.v3)
    (by simp [clauseTouches_eq]) c.p3
  apply Disjoint.mono_right (indClauseRect_bbox hval hc' k')
  simp only [indClauseRect_eq]
  cases hcs : c.side <;>
    (have hcs' : c'.side = _ := hside.trans hcs; fin_cases k <;>
     (simp only [indClauseRectCoords_eq, hcs, hcs', Bool.false_eq_true, ↓reduceIte];
      rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega))

private lemma indClauseRect_disjoint_otherClause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c c' : RP3SATClause} (hc : c ∈ φ.clauses) (hc' : c' ∈ φ.clauses) (hne : c' ≠ c)
    (k k' : Fin 10) : Disjoint (indClauseRect φ c k) (indClauseRect φ c' k') := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hh' := (hval.2.2.2.1 c' hc').2.2.2
  have hxo := indClause_x_order hval hc
  have hxo' := indClause_x_order hval hc'
  by_cases hside : c.side = c'.side
  · rcases lt_trichotomy c'.height c.height with hlt | heq | hgt
    · exact indClauseRect_disjoint_lower hval hc hc' hside.symm hlt k k'
    · apply Disjoint.mono (indClauseRect_bbox hval hc k) (indClauseRect_bbox hval hc' k')
      have hsep := indClause_sameHeight_sep hval hc' hc hne hside.symm heq
      cases hcs : c.side <;>
        (have hcs' : c'.side = _ := hside.symm.trans hcs;
         simp only [hcs', Bool.false_eq_true, ↓reduceIte];
         rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega)
    · exact (indClauseRect_disjoint_lower hval hc' hc hside hgt k' k).symm
  · apply Disjoint.mono (indClauseRect_bbox hval hc k) (indClauseRect_bbox hval hc' k')
    cases hcs : c.side <;> cases hcs' : c'.side
    · exact (hside (hcs.trans hcs'.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega
    · exact (hside (hcs.trans hcs'.symm)).elim

private lemma indClauseRect_ne_otherClause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c c' : RP3SATClause} (hc : c ∈ φ.clauses) (hc' : c' ∈ φ.clauses) (hne : c' ≠ c)
    (k k' : Fin 10) : indClauseRect φ c k ≠ indClauseRect φ c' k' := by
  intro heq
  have hdisj := indClauseRect_disjoint_otherClause hval hc hc' hne k k'
  rcases (indClauseRect_mem hval hc' k').2 with ⟨x₁, x₂, y₁, y₂, hx, hy, hrect⟩
  have hp : (x₁, y₁) ∈ indClauseRect φ c' k' := by
    rw [hrect]; exact ⟨⟨le_rfl, hx.le⟩, ⟨le_rfl, hy.le⟩⟩
  exact Set.disjoint_left.mp hdisj (heq ▸ hp) hp

/-- Cycle index `k < 8m - 2` of the variable rectangle attached to literal `(v, pol)` of `c`. -/
private def indAttachIdx (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) : ℕ :=
  if c.side then indLegIdx (portRank φ v c) pol + 1
  else 8 * φ.clauses.length - 3 - indLegIdx (portRank φ v c) pol

private lemma indAttachIdx_lt {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (v : ℕ) (pol : Bool) :
    indAttachIdx φ c v pol < 8 * φ.clauses.length - 2 := by
  have hm := hval.2.1
  have hj := indLegIdx_lt (portRank_lt_length hval hc v) pol
  unfold indAttachIdx; split_ifs <;> omega

private lemma indAttachIdx_parity {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (v : ℕ) (pol : Bool) :
    indAttachIdx φ c v pol % 2 = if pol then 1 else 0 := by
  have hm := hval.2.1
  have hp := portRank_lt_length hval hc v
  unfold indAttachIdx; simp only [indLegIdx_eq]
  cases c.side <;> cases pol <;> simp <;> omega

/-- Each leg rectangle `r_c^1, r_c^2, r_c^3` touches its attached variable cycle rectangle. -/
private lemma indClauseLeg_adj_attach {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) :
    (indClauseRect φ c 1 ∩
      indCycleRect φ.clauses.length c.v1 (indAttachIdx φ c c.v1 c.p1)).Nonempty ∧
    (indClauseRect φ c 2 ∩
      indCycleRect φ.clauses.length c.v2 (indAttachIdx φ c c.v2 c.p2)).Nonempty ∧
    (indClauseRect φ c 3 ∩
      indCycleRect φ.clauses.length c.v3 (indAttachIdx φ c c.v3 c.p3)).Nonempty := by
  have hm := hval.2.1
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have haux : ∀ (v : ℕ) (pol : Bool) (y₁ y₂ : ℤ),
      (c.side = true → y₁ = 3 ∧ 3 < y₂) → (c.side = false → y₁ < 0 ∧ y₂ = 0) →
      (intRect (indLegX φ c v pol) (indLegX φ c v pol + 1) y₁ y₂ ∩
        indCycleRect φ.clauses.length v (indAttachIdx φ c v pol)).Nonempty := by
    intro v pol y₁ y₂ ht hf
    have hj := indLegIdx_lt (portRank_lt_length hval hc v) pol
    unfold indAttachIdx; simp only [indCycleRect_eq, indLegX_eq]
    set j := indLegIdx (portRank φ v c) pol
    cases hcs : c.side
    · have hfy := hf hcs
      simp only [Bool.false_eq_true, ↓reduceIte, show 8 * φ.clauses.length - 3 - j ≠ 0 by omega,
        show ¬(8 * φ.clauses.length - 3 - j ≤ 4 * φ.clauses.length - 2) by omega,
        show 8 * φ.clauses.length - 3 - j ≠ 4 * φ.clauses.length - 1 by omega,
        show 8 * φ.clauses.length - 3 - (8 * φ.clauses.length - 3 - j) = j by omega]
      rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
    · have hty := ht hcs
      simp only [↓reduceIte, show j + 1 ≠ 0 by omega,
        show j + 1 ≤ 4 * φ.clauses.length - 2 by omega, Nat.add_sub_cancel]
      rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
  simp only [indClauseRect_eq]
  cases hcs : c.side <;> simp only [indClauseRectCoords_eq, hcs]
  · exact ⟨haux c.v1 c.p1 _ _ (fun h => by simp [hcs] at h) (fun _ => ⟨by omega, rfl⟩),
           haux c.v2 c.p2 _ _ (fun h => by simp [hcs] at h) (fun _ => ⟨by omega, rfl⟩),
           haux c.v3 c.p3 _ _ (fun h => by simp [hcs] at h) (fun _ => ⟨by omega, rfl⟩)⟩
  · exact ⟨haux c.v1 c.p1 _ _ (fun _ => ⟨rfl, by omega⟩) (fun h => by simp [hcs] at h),
           haux c.v2 c.p2 _ _ (fun _ => ⟨rfl, by omega⟩) (fun h => by simp [hcs] at h),
           haux c.v3 c.p3 _ _ (fun _ => ⟨rfl, by omega⟩) (fun h => by simp [hcs] at h)⟩

/-- Body clause rectangles (`k ∉ {1, 2, 3}`) are disjoint from every cycle rectangle; leg `1/2/3` is
disjoint from every cycle rectangle except its own attached cycle rectangle `indAttachIdx`. -/
private lemma indClauseRect_disjoint_cycle {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (k : Fin 10) {i t : ℕ}
    (ht : t < 8 * φ.clauses.length - 2)
    (h1 : k = 1 → i = c.v1 → t ≠ indAttachIdx φ c c.v1 c.p1)
    (h2 : k = 2 → i = c.v2 → t ≠ indAttachIdx φ c c.v2 c.p2)
    (h3 : k = 3 → i = c.v3 → t ≠ indAttachIdx φ c c.v3 c.p3) :
    Disjoint (indClauseRect φ c k) (indCycleRect φ.clauses.length i t) := by
  have hm := hval.2.1
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  have hxr : indXR φ.clauses.length i =
      indX0 φ.clauses.length i + 1 + 3 * ((4 * φ.clauses.length - 2 : ℕ) : ℤ) := by
    simp only [indXR_eq]; omega
  have hleg_disj : ∀ (v : ℕ) (pol : Bool) (y₁ y₂ : ℤ),
      (c.side = true → y₁ = 3 ∧ 3 < y₂) → (c.side = false → y₁ < 0 ∧ y₂ = 0) →
      (i = v → t ≠ indAttachIdx φ c v pol) →
      Disjoint (intRect (indLegX φ c v pol) (indLegX φ c v pol + 1) y₁ y₂)
        (indCycleRect φ.clauses.length i t) := by
    intro v pol y₁ y₂ hyt hyf hne_att
    by_cases hiv : i = v
    · subst hiv
      have hne := hne_att rfl
      have hj := indLegIdx_lt (portRank_lt_length hval hc i) pol
      unfold indAttachIdx at hne
      simp only [indLegX_eq, indCycleRect_eq]
      cases hcs : c.side
      · have := hyf hcs
        simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hne
        split_ifs with ha hb hc_mid <;>
          (rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega)
      · have := hyt hcs
        simp only [hcs, ↓reduceIte] at hne
        split_ifs with ha hb hc_mid <;>
          (rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega)
    · apply Disjoint.mono_right (indCycleRect_xBounds hm)
      have hlb := indLegX_bounds hval hc v pol
      have hxr_v : indX0 φ.clauses.length v < indXR φ.clauses.length v + 1 := by
        simp only [indXR_eq]; omega
      have hylt : y₁ < y₂ := by
        cases hcs : c.side
        · have := hyf hcs; omega
        · have := hyt hcs; omega
      rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]
      rcases lt_or_gt_of_ne hiv with hlt | hgt
      · exact Or.inr (Or.inl (by have := indX0_lt_of_lt (m := φ.clauses.length) hlt; omega))
      · exact Or.inl (by have := indX0_lt_of_lt (m := φ.clauses.length) hgt; omega)
  by_cases hk1 : k = 1
  · subst hk1; simp only [indClauseRect_eq]
    cases hcs : c.side <;> simp only [indClauseRectCoords_eq, hcs]
    · exact hleg_disj c.v1 c.p1 _ _ (by simp [hcs]) (fun _ => ⟨by omega, rfl⟩) (h1 rfl)
    · exact hleg_disj c.v1 c.p1 _ _ (fun _ => ⟨rfl, by omega⟩) (by simp [hcs]) (h1 rfl)
  · by_cases hk2 : k = 2
    · subst hk2; simp only [indClauseRect_eq]
      cases hcs : c.side <;> simp only [indClauseRectCoords_eq, hcs]
      · exact hleg_disj c.v2 c.p2 _ _ (by simp [hcs]) (fun _ => ⟨by omega, rfl⟩) (h2 rfl)
      · exact hleg_disj c.v2 c.p2 _ _ (fun _ => ⟨rfl, by omega⟩) (by simp [hcs]) (h2 rfl)
    · by_cases hk3 : k = 3
      · subst hk3; simp only [indClauseRect_eq]
        cases hcs : c.side <;> simp only [indClauseRectCoords_eq, hcs]
        · exact hleg_disj c.v3 c.p3 _ _ (by simp [hcs]) (fun _ => ⟨by omega, rfl⟩) (h3 rfl)
        · exact hleg_disj c.v3 c.p3 _ _ (fun _ => ⟨rfl, by omega⟩) (by simp [hcs]) (h3 rfl)
      · apply Disjoint.mono_right (indCycleRect_xBounds hm)
        simp only [indClauseRect_eq]
        cases hcs : c.side <;> fin_cases k <;>
          first
          | exact (hk1 rfl).elim | exact (hk2 rfl).elim | exact (hk3 rfl).elim
          | (simp only [indClauseRectCoords_eq, hcs];
             rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega)

/-- Every independent subset of the 10 clause rectangles of `c` satisfies `IsWheelIndep`. -/
private lemma indClause_isWheelIndep {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {S : Finset (Set (ℝ × ℝ))}
    (hind : IsIndependentFaces S) :
    IsWheelIndep (Finset.univ.filter fun k : Fin 10 => indClauseRect φ c k ∈ S) := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  have hnot_pair : ∀ a b : Fin 10, a ≠ b →
      (indClauseRect φ c a ∩ indClauseRect φ c b).Nonempty →
      ¬(a ∈ Finset.univ.filter (fun k : Fin 10 => indClauseRect φ c k ∈ S) ∧
        b ∈ Finset.univ.filter (fun k : Fin 10 => indClauseRect φ c k ∈ S)) := by
    intro a b hab hinter ⟨ha, hb⟩
    exact Set.not_disjoint_iff_nonempty_inter.mpr hinter
      (hind _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
        fun h => hab (indClauseRect_inj_k hval hc h))
  have h0_touch : ∀ j : Fin 10, j ≠ 0 → (indClauseRect φ c 0 ∩ indClauseRect φ c j).Nonempty := by
    intro j hj; simp only [indClauseRect_eq]
    cases hcs : c.side <;> fin_cases j <;>
      first
      | exact (hj rfl).elim
      | (simp only [indClauseRectCoords_eq, hcs];
         rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega)
  have hedge : ∀ a b : Fin 10,
      ((a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ (a = 2 ∧ b = 6) ∨
       (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 3) ∨ (a = 3 ∧ b = 9) ∨ (a = 9 ∧ b = 8) ∨
       (a = 8 ∧ b = 1)) → (indClauseRect φ c a ∩ indClauseRect φ c b).Nonempty := by
    intro a b hp; simp only [indClauseRect_eq]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      cases hcs : c.side <;>
        (simp only [indClauseRectCoords_eq, hcs];
         rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega)
  refine ⟨fun j hj => hnot_pair 0 j hj.symm (h0_touch j hj),
    hnot_pair 1 4 (by decide) (hedge 1 4 (by decide)),
    hnot_pair 4 5 (by decide) (hedge 4 5 (by decide)),
    hnot_pair 5 2 (by decide) (hedge 5 2 (by decide)),
    hnot_pair 2 6 (by decide) (hedge 2 6 (by decide)),
    hnot_pair 6 7 (by decide) (hedge 6 7 (by decide)),
    hnot_pair 7 3 (by decide) (hedge 7 3 (by decide)),
    hnot_pair 3 9 (by decide) (hedge 3 9 (by decide)),
    hnot_pair 9 8 (by decide) (hedge 9 8 (by decide)),
    hnot_pair 8 1 (by decide) (hedge 8 1 (by decide))⟩

/-! ### 3. Completeness on Rectangular Bounded Faces (`rectFaces`) -/

private def indClausePick (σ : ℕ → Bool) (c : RP3SATClause) : Finset (Fin 10) :=
  if σ c.v1 == c.p1 then {1, 5, 6, 9}
  else if σ c.v2 == c.p2 then {2, 4, 7, 8} else {3, 5, 6, 8}

private lemma indClausePick_card (σ : ℕ → Bool) (c : RP3SATClause) :
    (indClausePick σ c).card = 4 := by unfold indClausePick; split_ifs <;> decide

private lemma indClausePick_disjoint {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (σ : ℕ → Bool) {k₁ k₂ : Fin 10}
    (hk₁ : k₁ ∈ indClausePick σ c) (hk₂ : k₂ ∈ indClausePick σ c) (hne : k₁ ≠ k₂) :
    Disjoint (indClauseRect φ c k₁) (indClauseRect φ c k₂) := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  unfold indClausePick at hk₁ hk₂
  simp only [indClauseRect_eq]
  split_ifs at hk₁ hk₂ <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
    rcases hk₁ with rfl | rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (hne rfl).elim
      | (cases hcs : c.side <;>
         (simp only [indClauseRectCoords_eq, hcs];
          rw [intRect_disjoint_iff (by omega) (by omega) (by omega) (by omega)]; omega))

/-- Completeness: any satisfying assignment of `φ` yields an independent set of
`n(4m - 1) + 4m` rectangular bounded faces of `indSubdivision φ`. -/
theorem ind_complete_rect {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    (hsat : IsSatisfiableRP3SAT φ) :
    ∃ F' : Finset (Set (ℝ × ℝ)),
      (↑F' : Set (Set (ℝ × ℝ))) ⊆ rectFaces (indSubdivision φ) ∧
      IsIndependentFaces F' ∧ indTarget φ ≤ F'.card := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let m := φ.clauses.length
  let n := φ.numVars
  have hm : 1 ≤ m := hval.2.1
  let Svar : ℕ → Finset (Set (ℝ × ℝ)) := fun i =>
    (Finset.range (4 * m - 1)).image fun q =>
      indCycleRect m i (if σ i then 2 * q else 2 * q + 1)
  let Scls : RP3SATClause → Finset (Set (ℝ × ℝ)) := fun c =>
    (indClausePick σ c).image (indClauseRect φ c)
  let V : Finset (Set (ℝ × ℝ)) := (Finset.range n).biUnion Svar
  let C : Finset (Set (ℝ × ℝ)) := φ.clauses.toFinset.biUnion Scls
  refine ⟨V ∪ C, ?_, ?_, ?_⟩
  · -- Membership in `rectFaces (indSubdivision φ)`
    intro f hf
    rw [Finset.mem_coe, Finset.mem_union] at hf
    rcases hf with hfV | hfC
    · obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp hfV
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hfi
      exact indCycleRect_mem hval (Finset.mem_range.mp hi)
    · obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.mp hfC
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hfc
      exact indClauseRect_mem hval (List.mem_toFinset.mp hc) k
  · -- Pairwise disjointness (`IsIndependentFaces`)
    have hVC_disj : ∀ f₁ ∈ V, ∀ f₂ ∈ C, Disjoint f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨i, _, hfi⟩ := Finset.mem_biUnion.mp hf₁
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hfi
      have hq' : q < 4 * m - 1 := Finset.mem_range.mp hq
      obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.mp hf₂
      have hc' : c ∈ φ.clauses := List.mem_toFinset.mp hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hfc
      have hev := hσ c hc'
      apply Disjoint.symm
      have hpar_ne : ∀ (v : ℕ) (pol : Bool), σ v = pol →
          (if σ v then 2 * q else 2 * q + 1) ≠ indAttachIdx φ c v pol := by
        intro v pol hvp heq
        have hpar := congrArg (· % 2) heq
        rw [indAttachIdx_parity hval hc'] at hpar
        cases h1 : pol <;> simp [h1, hvp] at hpar
      apply indClauseRect_disjoint_cycle hval hc' k (by split_ifs <;> omega)
      · rintro rfl rfl; apply hpar_ne c.v1 c.p1
        unfold indClausePick at hk
        by_cases hp1 : (σ c.v1 == c.p1) = true
        · exact beq_iff_eq.mp hp1
        · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hk; split_ifs at hk <;> simp at hk
      · rintro rfl rfl; apply hpar_ne c.v2 c.p2
        unfold indClausePick at hk
        by_cases hp1 : (σ c.v1 == c.p1) = true
        · simp only [hp1, ↓reduceIte] at hk; simp at hk
        · by_cases hp2 : (σ c.v2 == c.p2) = true
          · exact beq_iff_eq.mp hp2
          · simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at hk; simp at hk
      · rintro rfl rfl; apply hpar_ne c.v3 c.p3
        unfold indClausePick at hk
        by_cases hp1 : (σ c.v1 == c.p1) = true
        · simp only [hp1, ↓reduceIte] at hk; simp at hk
        · by_cases hp2 : (σ c.v2 == c.p2) = true
          · simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at hk; simp at hk
          · simp only [RP3SATClause.eval_eq] at hev; simp only [Bool.or_eq_true] at hev
            exact beq_iff_eq.mp (by tauto)
    intro f₁ hf₁ f₂ hf₂ hne
    rcases Finset.mem_union.mp hf₁ with h1V | h1C <;>
      rcases Finset.mem_union.mp hf₂ with h2V | h2C
    · obtain ⟨i₁, _, hfi₁⟩ := Finset.mem_biUnion.mp h1V
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hfi₁
      obtain ⟨i₂, _, hfi₂⟩ := Finset.mem_biUnion.mp h2V
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hfi₂
      have hq₁' := Finset.mem_range.mp hq₁; have hq₂' := Finset.mem_range.mp hq₂
      by_cases hii : i₁ = i₂
      · subst hii
        have hneq : (if σ i₁ then 2 * q₁ else 2 * q₁ + 1) ≠
            (if σ i₁ then 2 * q₂ else 2 * q₂ + 1) := fun h => hne (by rw [h])
        exact indCycleRect_disjoint_of_parity hm (by split_ifs <;> omega)
          (by split_ifs <;> omega) hneq (by split_ifs <;> omega)
      · exact indCycleRect_disjoint_of_var_ne hm hii
    · exact hVC_disj f₁ h1V f₂ h2C
    · exact (hVC_disj f₂ h2V f₁ h1C).symm
    · obtain ⟨c₁, hc₁, hfc₁⟩ := Finset.mem_biUnion.mp h1C
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hfc₁
      obtain ⟨c₂, hc₂, hfc₂⟩ := Finset.mem_biUnion.mp h2C
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hfc₂
      by_cases hcc : c₁ = c₂
      · subst hcc
        exact indClausePick_disjoint hval (List.mem_toFinset.mp hc₁) σ hk₁ hk₂
          fun h => hne (by rw [h])
      · exact indClauseRect_disjoint_otherClause hval (List.mem_toFinset.mp hc₁)
          (List.mem_toFinset.mp hc₂) (Ne.symm hcc) k₁ k₂
  · -- Exact cardinality `n * (4 * m - 1) + 4 * m`
    have hV_card : V.card = n * (4 * m - 1) := by
      rw [Finset.card_biUnion]
      · calc ∑ i ∈ Finset.range n, (Svar i).card
            = ∑ _i ∈ Finset.range n, (4 * m - 1) := Finset.sum_congr rfl fun i _ => by
                rw [Finset.card_image_of_injOn, Finset.card_range]
                intro q₁ hq₁ q₂ hq₂ heq
                have hq₁' := Finset.mem_range.mp hq₁; have hq₂' := Finset.mem_range.mp hq₂
                have hk := indCycleRect_inj hm (by split_ifs <;> omega)
                  (by split_ifs <;> omega) heq
                split_ifs at hk <;> omega
          _ = n * (4 * m - 1) := by simp
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hf₁
        obtain ⟨q₂, _, heq⟩ := Finset.mem_image.mp hf₂
        have hdisj := indCycleRect_disjoint_of_var_ne hm (k₁ := if σ i₁ then 2 * q₁ else 2 * q₁ + 1)
          (k₂ := if σ i₂ then 2 * q₂ else 2 * q₂ + 1) hne
        obtain ⟨p, hp⟩ := indCycleRect_nonempty (m := m) (i := i₂)
          (k := if σ i₂ then 2 * q₂ else 2 * q₂ + 1)
        exact Set.disjoint_left.mp hdisj (heq ▸ hp) hp
    have hC_card : C.card = 4 * m := by
      rw [Finset.card_biUnion]
      · calc ∑ c ∈ φ.clauses.toFinset, (Scls c).card
            = ∑ _c ∈ φ.clauses.toFinset, 4 := Finset.sum_congr rfl fun c hc => by
                rw [Finset.card_image_of_injOn, indClausePick_card]
                intro k₁ _ k₂ _ heq
                exact indClauseRect_inj_k hval (List.mem_toFinset.mp hc) heq
          _ = φ.clauses.toFinset.card * 4 := by simp
          _ = 4 * m := by rw [List.toFinset_card_of_nodup hval.2.2.1, mul_comm]
      · intro c₁ hc₁ c₂ hc₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hf₁
        obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hf₂
        exact indClauseRect_ne_otherClause hval (List.mem_toFinset.mp hc₁)
          (List.mem_toFinset.mp hc₂) (Ne.symm hne) k₁ k₂ heq.symm
    have hVC_set_disj : Disjoint V C := by
      rw [Finset.disjoint_left]
      intro f hfV hfC
      obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp hfV
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hfi
      obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.mp hfC
      obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hfc
      have hq' := Finset.mem_range.mp hq
      exact indClauseRect_ne_varRect hval (List.mem_toFinset.mp hc) k
        ⟨i, Finset.mem_range.mp hi, Or.inr ⟨_, by split_ifs <;> omega, rfl⟩⟩ heq
    rw [Finset.card_union_of_disjoint hVC_set_disj, hV_card, hC_card]
    rfl

/-! ### 4. Soundness on All Bounded Rectilinear Faces (`boundedFaces`) -/

/-- Soundness on ALL bounded rectilinear faces: any independent set of at least
`n(4m - 1) + 4m` bounded faces of `indSubdivision φ` induces a satisfying assignment of `φ`. -/
theorem ind_sound_all {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {F' : Finset (Set (ℝ × ℝ))}
    (hsub : (↑F' : Set (Set (ℝ × ℝ))) ⊆ boundedFaces (indSubdivision φ))
    (hind : IsIndependentFaces F') (hcard : indTarget φ ≤ F'.card) :
    IsSatisfiableRP3SAT φ := by
  classical
  let m := φ.clauses.length
  let n := φ.numVars
  let L := 4 * m - 1
  have hm : 1 ≤ m := hval.2.1
  have hL : 1 ≤ L := by omega
  have h2L : 2 * L = 8 * m - 2 := by omega
  -- Partition `F'` into variable faces, clause faces, and outer faces
  let Svar : ℕ → Finset (Set (ℝ × ℝ)) := fun i =>
    F'.filter fun f =>
      f = intRect (indX0 m i + 1) (indXR m i) 1 2 ∨ ∃ k < 8 * m - 2, f = indCycleRect m i k
  let Scls : RP3SATClause → Finset (Set (ℝ × ℝ)) := fun c =>
    F'.filter fun f => ∃ k : Fin 10, f = indClauseRect φ c k
  let Sout : Finset (Set (ℝ × ℝ)) :=
    F'.filter fun f => ¬ IsIndVarRect φ f ∧ ¬ IsIndClauseRect φ f
  -- Map each outer face `O ∈ Sout` to `(c, isRight)` via `ind_outer_contains_strip`
  have hstrip : ∀ f ∈ Sout, ∃ U ∈ boundedOpenFaces (indSubdivision φ),
      closure U = f ∧ ∃ c ∈ φ.clauses, ∃ isRight : Bool, indOuterStrip φ c isRight ⊆ U := by
    intro f hf
    have hf_mem := Finset.mem_filter.mp hf
    obtain ⟨U, hU, rfl⟩ := hsub hf_mem.1
    obtain ⟨c, hc, b, hsub_s⟩ := ind_outer_contains_strip hval hU hf_mem.2.1 hf_mem.2.2
    exact ⟨U, hU, rfl, c, hc, b, hsub_s⟩
  let outU (f : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
    if h : f ∈ Sout then (hstrip f h).choose else ∅
  let outC (f : Set (ℝ × ℝ)) : RP3SATClause :=
    if h : f ∈ Sout then (hstrip f h).choose_spec.2.2.choose else default
  let outB (f : Set (ℝ × ℝ)) : Bool :=
    if h : f ∈ Sout then (hstrip f h).choose_spec.2.2.choose_spec.2.choose else false
  have hout_spec : ∀ f (hf : f ∈ Sout),
      outU f ∈ boundedOpenFaces (indSubdivision φ) ∧ closure (outU f) = f ∧
      outC f ∈ φ.clauses ∧ indOuterStrip φ (outC f) (outB f) ⊆ outU f := by
    intro f hf
    have h1 := (hstrip f hf).choose_spec
    have h2 := h1.2.2.choose_spec
    have h3 := h2.2.choose_spec
    simp only [outU, outC, outB, hf, ↓reduceDIte]
    exact ⟨h1.1, h1.2.1, h2.1, h3⟩
  -- Injectivity of `f ↦ (outC f, outB f)` on `Sout`
  have hout_inj : ∀ f₁ ∈ Sout, ∀ f₂ ∈ Sout,
      outC f₁ = outC f₂ → outB f₁ = outB f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ hCeq hBeq
    obtain ⟨hU₁, hcl₁, hc₁, hs₁⟩ := hout_spec f₁ hf₁
    obtain ⟨hU₂, hcl₂, _, hs₂⟩ := hout_spec f₂ hf₂
    obtain ⟨p, hp⟩ := indOuterHoriz_nonempty hval hc₁ (outB f₁)
    have hp₁ : p ∈ outU f₁ := hs₁ (Or.inl hp)
    have hp₂ : p ∈ outU f₂ := hs₂ (hCeq ▸ hBeq ▸ Or.inl hp)
    have hUeq : outU f₁ = outU f₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_of_mem_boundedOpenFaces hU₁ hU₂ hne) hp₁ hp₂
    rw [← hcl₁, ← hcl₂, hUeq]
  -- Partition `Sout` by clause `c`
  let SoutC : RP3SATClause → Finset (Set (ℝ × ℝ)) := fun c =>
    Sout.filter fun f => outC f = c
  -- Every variable gadget `i` has `|Svar i| ≤ L = 4m - 1`, and if `O ∈ Sout` touches `i`, `≤ L - 1`
  have hSvar_cyc : ∀ i < n,
      (intRect (indX0 m i + 1) (indXR m i) 1 2 ∈ Svar i → (Svar i).card ≤ 1) ∧
      (∀ A : Finset (Fin (2 * L)),
        A = Finset.univ.filter (fun u : Fin (2 * L) => indCycleRect m i u.1 ∈ F') →
        (∀ u ∈ A, ∀ v ∈ A, (u.1 + 1) % (2 * L) ≠ v.1) ∧
        (intRect (indX0 m i + 1) (indXR m i) 1 2 ∉ Svar i → (Svar i).card = A.card)) := by
    intro i hi
    constructor
    · intro hR5
      have hR5F : intRect (indX0 m i + 1) (indXR m i) 1 2 ∈ F' := (Finset.mem_filter.mp hR5).1
      have hsub1 : Svar i ⊆ {intRect (indX0 m i + 1) (indXR m i) 1 2} := fun f hf => by
        rw [Finset.mem_singleton]
        obtain ⟨hfF, rfl | ⟨k, hk, rfl⟩⟩ := Finset.mem_filter.mp hf
        · rfl
        · exfalso
          exact Set.not_disjoint_iff_nonempty_inter.mpr (indR5_adj_cycle hm)
            (hind _ hR5F _ hfF (indR5_ne_indCycleRect hm))
      exact (Finset.card_le_card hsub1).trans (by simp)
    · intro A hA
      constructor
      · intro u hu v hv hnext
        rw [hA] at hu hv
        have huF := (Finset.mem_filter.mp hu).2
        have hvF := (Finset.mem_filter.mp hv).2
        have hv_eq : v.1 = (u.1 + 1) % (8 * m - 2) := by rw [← h2L]; exact hnext.symm
        have hne_u : u.1 ≠ (u.1 + 1) % (8 * m - 2) := by
          have := u.isLt; by_cases hlt : u.1 + 1 < 8 * m - 2
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show u.1 + 1 = 8 * m - 2 by omega, Nat.mod_self]; omega
        have hne_rect : indCycleRect m i u.1 ≠ indCycleRect m i v.1 := fun h =>
          hne_u (by rw [← hv_eq]; exact indCycleRect_inj hm (by omega) (by omega) h)
        exact Set.not_disjoint_iff_nonempty_inter.mpr
          (hv_eq ▸ indCycleRect_adj_next hm (by omega)) (hind _ huF _ hvF hne_rect)
      · intro hnoR5
        have heq_img : Svar i = A.image (fun u : Fin (2 * L) => indCycleRect m i u.1) := by
          ext f
          simp only [Svar, Finset.mem_filter, Finset.mem_image, hA, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hfF, rfl | ⟨k, hk, rfl⟩⟩
            · exact (hnoR5 (Finset.mem_filter.mpr ⟨hfF, Or.inl rfl⟩)).elim
            · exact ⟨⟨k, by omega⟩, hfF, rfl⟩
          · rintro ⟨u, huF, rfl⟩
            exact ⟨huF, Or.inr ⟨u.1, by omega, rfl⟩⟩
        rw [heq_img, Finset.card_image_of_injOn]
        intro u _ v _ heq
        exact Fin.ext (indCycleRect_inj hm (by omega) (by omega) heq)
  have hSvar_le : ∀ i < n, (Svar i).card ≤ L := by
    intro i hi
    by_cases hR5 : intRect (indX0 m i + 1) (indXR m i) 1 2 ∈ Svar i
    · exact ((hSvar_cyc i hi).1 hR5).trans (by omega)
    · set A := Finset.univ.filter fun u : Fin (2 * L) => indCycleRect m i u.1 ∈ F'
      obtain ⟨hA_ind, hA_card⟩ := (hSvar_cyc i hi).2 A rfl
      rw [hA_card hR5]; exact indep_even_cycle_le A hA_ind
  -- Every clause `c` satisfies `(Scls c).card + (SoutC c).card ≤ 4`
  have hScls_eq_card : ∀ c ∈ φ.clauses,
      (Scls c).card = (Finset.univ.filter fun k : Fin 10 => indClauseRect φ c k ∈ F').card := by
    intro c hc
    have heq : Scls c = (Finset.univ.filter fun k : Fin 10 => indClauseRect φ c k ∈ F').image
        (indClauseRect φ c) := by
      ext f
      simp only [Scls, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hfF, k, rfl⟩; exact ⟨k, hfF, rfl⟩
      · rintro ⟨k, hkF, rfl⟩; exact ⟨hkF, k, rfl⟩
    rw [heq, Finset.card_image_of_injOn]
    intro k₁ _ k₂ _ h; exact indClauseRect_inj_k hval hc h
  have hSoutC_le : ∀ c ∈ φ.clauses, (Scls c).card + (SoutC c).card ≤ 4 := by
    intro c hc
    rw [hScls_eq_card c hc]
    set T := Finset.univ.filter fun k : Fin 10 => indClauseRect φ c k ∈ F'
    have hW : IsWheelIndep T := indClause_isWheelIndep hval hc hind
    have hcard_out : (SoutC c).card ≤ 2 := by
      have hinj : Set.InjOn outB (↑(SoutC c) : Set (Set (ℝ × ℝ))) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
        exact hout_inj f₁ h1.1 f₂ h2.1 (h1.2.trans h2.2.symm) heq
      calc (SoutC c).card = ((SoutC c).image outB).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
        _ = 2 := by decide
    have hnot_cls_of_out : ∀ f ∈ SoutC c,
        (outB f = false → (1 : Fin 10) ∉ T ∧ (4 : Fin 10) ∉ T ∧
          (5 : Fin 10) ∉ T ∧ (2 : Fin 10) ∉ T) ∧
        (outB f = true → (2 : Fin 10) ∉ T ∧ (6 : Fin 10) ∉ T ∧
          (7 : Fin 10) ∉ T ∧ (3 : Fin 10) ∉ T) := by
      intro f hf
      have hf1 := (Finset.mem_filter.mp hf).1
      have hfC := (Finset.mem_filter.mp hf).2
      have hfF := (Finset.mem_filter.mp hf1).1
      have hf_not_cls := (Finset.mem_filter.mp hf1).2.2
      obtain ⟨_, hcl, _, hsub_s⟩ := hout_spec f hf1
      rw [hfC] at hsub_s
      have htch := indOuterStrip_touches hval hc (outB f) hsub_s
      rw [hcl] at htch
      have hkill : ∀ k : Fin 10, (f ∩ indClauseRect φ c k).Nonempty → k ∉ T := by
        intro k hinter hkT
        have hkF := (Finset.mem_filter.mp hkT).2
        have hne : f ≠ indClauseRect φ c k := fun h => hf_not_cls ⟨c, hc, k, h⟩
        exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hind _ hfF _ hkF hne)
      exact ⟨fun hbf => let ⟨h1, h4, h5, h2, _⟩ := htch.1 hbf
          ⟨hkill 1 h1, hkill 4 h4, hkill 5 h5, hkill 2 h2⟩,
        fun hbt => let ⟨h2, h6, h7, h3, _⟩ := htch.2 hbt
          ⟨hkill 2 h2, hkill 6 h6, hkill 7 h7, hkill 3 h3⟩⟩
    by_cases h0 : (SoutC c).card = 0
    · rw [h0, Nat.add_zero]; exact wheel_card_le_four hW
    · by_cases h1 : (SoutC c).card = 1
      · obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (SoutC c).card)
        cases hb : outB f
        · obtain ⟨k1, k4, k5, k2⟩ := (hnot_cls_of_out f hf).1 hb
          have := wheel_avoid_left_le_three hW k1 k4 k5 k2; omega
        · obtain ⟨k2, k6, k7, k3⟩ := (hnot_cls_of_out f hf).2 hb
          have := wheel_avoid_right_le_three hW k2 k6 k7 k3; omega
      · have h2 : (SoutC c).card = 2 := by omega
        obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (SoutC c).card)
        have hbne : outB f₁ ≠ outB f₂ := fun heq => hne (hout_inj f₁ (Finset.mem_filter.mp hf₁).1
          f₂ (Finset.mem_filter.mp hf₂).1
          ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm) heq)
        cases hb₁ : outB f₁ <;> cases hb₂ : outB f₂
        · exact (hbne (hb₁.trans hb₂.symm)).elim
        · obtain ⟨k1, k4, k5, k2⟩ := (hnot_cls_of_out f₁ hf₁).1 hb₁
          obtain ⟨_, k6, k7, k3⟩ := (hnot_cls_of_out f₂ hf₂).2 hb₂
          have := wheel_avoid_both_le_one hW k1 k4 k5 k2 k6 k7 k3; omega
        · obtain ⟨k2, k6, k7, k3⟩ := (hnot_cls_of_out f₁ hf₁).2 hb₁
          obtain ⟨k1, k4, k5, _⟩ := (hnot_cls_of_out f₂ hf₂).1 hb₂
          have := wheel_avoid_both_le_one hW k1 k4 k5 k2 k6 k7 k3; omega
        · exact (hbne (hb₁.trans hb₂.symm)).elim
  -- Decompose `F'.card` into variable, clause, and outer sums
  have hSvar_disj : ∀ i₁ ∈ Finset.range n, ∀ i₂ ∈ Finset.range n, i₁ ≠ i₂ →
      Disjoint (Svar i₁) (Svar i₂) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have hbox : ∀ i, (f = intRect (indX0 m i + 1) (indXR m i) 1 2 ∨
        ∃ k < 8 * m - 2, f = indCycleRect m i k) →
        f ⊆ intRect (indX0 m i) (indXR m i + 1) 0 3 ∧ f.Nonempty := by
      intro i hf_i
      have hxr_i : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by
        simp only [indXR_eq]; omega
      rcases hf_i with rfl | ⟨k, _, rfl⟩
      · exact ⟨fun p hp => ⟨⟨le_trans (by exact_mod_cast (by omega)) hp.1.1,
            le_trans hp.1.2 (by exact_mod_cast (by omega))⟩,
            ⟨le_trans (by exact_mod_cast (by omega)) hp.2.1,
             le_trans hp.2.2 (by exact_mod_cast (by omega))⟩⟩,
          intRect_nonempty (by omega) (by omega)⟩
      · exact ⟨indCycleRect_xBounds hm, indCycleRect_nonempty⟩
    obtain ⟨hb₁, p, hp⟩ := hbox i₁ (Finset.mem_filter.mp hf₁).2
    obtain ⟨hb₂, _⟩ := hbox i₂ (Finset.mem_filter.mp hf₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((indXR m i₁ + 1 : ℤ) : ℝ) < (indX0 m i₂ : ℝ) := by
        exact_mod_cast indX0_lt_of_lt (m := m) hlt
      linarith [(hb₁ hp).1.2, (hb₂ hp).1.1]
    · have : ((indXR m i₂ + 1 : ℤ) : ℝ) < (indX0 m i₁ : ℝ) := by
        exact_mod_cast indX0_lt_of_lt (m := m) hgt
      linarith [(hb₂ hp).1.2, (hb₁ hp).1.1]
  have hScls_disj : ∀ c₁ ∈ φ.clauses.toFinset, ∀ c₂ ∈ φ.clauses.toFinset, c₁ ≠ c₂ →
      Disjoint (Scls c₁) (Scls c₂) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨_, k₁, rfl⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨_, k₂, heq⟩ := Finset.mem_filter.mp hf₂
    exact indClauseRect_ne_otherClause hval (List.mem_toFinset.mp hc₁)
      (List.mem_toFinset.mp hc₂) (Ne.symm hne) k₁ k₂ heq
  have hSoutC_disj : ∀ c₁ ∈ φ.clauses.toFinset, ∀ c₂ ∈ φ.clauses.toFinset, c₁ ≠ c₂ →
      Disjoint (SoutC c₁) (SoutC c₂) := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  have hF_card_eq : F'.card =
      (∑ i ∈ Finset.range n, (Svar i).card) +
      (∑ c ∈ φ.clauses.toFinset, ((Scls c).card + (SoutC c).card)) := by
    have hV_eq : F'.filter (IsIndVarRect φ) = (Finset.range n).biUnion Svar := by
      ext f; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Svar,
        isIndVarRect_iff]
      exact ⟨fun ⟨hf, i, hi, h⟩ => ⟨i, hi, hf, h⟩, fun ⟨i, hi, hf, h⟩ => ⟨hf, i, hi, h⟩⟩
    have hC_eq : F'.filter (IsIndClauseRect φ) = φ.clauses.toFinset.biUnion Scls := by
      ext f; simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, Scls,
        isIndClauseRect_iff]
      exact ⟨fun ⟨hf, c, hc, k, h⟩ => ⟨c, hc, hf, k, h⟩, fun ⟨c, hc, hf, k, h⟩ => ⟨hf, c, hc, k, h⟩⟩
    have hO_eq : Sout = φ.clauses.toFinset.biUnion SoutC := by
      ext f; simp only [Finset.mem_biUnion, List.mem_toFinset, SoutC, Finset.mem_filter]
      exact ⟨fun hf => ⟨outC f, (hout_spec f hf).2.2.1, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
    have hF_part : F' = F'.filter (IsIndVarRect φ) ∪ F'.filter (IsIndClauseRect φ) ∪ Sout := by
      ext f; simp only [Finset.mem_union, Finset.mem_filter, Sout]
      by_cases hv : IsIndVarRect φ f <;> by_cases hc : IsIndClauseRect φ f <;> tauto
    have hdVC : Disjoint (F'.filter (IsIndVarRect φ)) (F'.filter (IsIndClauseRect φ)) :=
      Finset.disjoint_left.mpr fun f hv hc => by
        obtain ⟨c, hc', k, rfl⟩ := (Finset.mem_filter.mp hc).2
        exact indClauseRect_ne_varRect hval hc' k (Finset.mem_filter.mp hv).2 rfl
    have hdVCO : Disjoint (F'.filter (IsIndVarRect φ) ∪ F'.filter (IsIndClauseRect φ)) Sout :=
      Finset.disjoint_left.mpr fun f hvc ho => by
        rcases Finset.mem_union.mp hvc with hv | hc
        · exact (Finset.mem_filter.mp ho).2.1 (Finset.mem_filter.mp hv).2
        · exact (Finset.mem_filter.mp ho).2.2 (Finset.mem_filter.mp hc).2
    rw [hF_part, Finset.card_union_of_disjoint hdVCO, Finset.card_union_of_disjoint hdVC,
      hV_eq, hC_eq, hO_eq, Finset.card_biUnion hSvar_disj, Finset.card_biUnion hScls_disj,
      Finset.card_biUnion hSoutC_disj, Finset.sum_add_distrib, Nat.add_assoc]
  -- Exact sum saturation forces `|Svar i| = L` for all `i < n` and `|Scls c| + |SoutC c| = 4`
  have hsumV_le : ∑ i ∈ Finset.range n, (Svar i).card ≤ ∑ _i ∈ Finset.range n, L :=
    Finset.sum_le_sum fun i hi => hSvar_le i (Finset.mem_range.mp hi)
  have hsumC_le : ∑ c ∈ φ.clauses.toFinset, ((Scls c).card + (SoutC c).card) ≤
      ∑ _c ∈ φ.clauses.toFinset, 4 :=
    Finset.sum_le_sum fun c hc => hSoutC_le c (List.mem_toFinset.mp hc)
  have hsumV_rhs : ∑ _i ∈ Finset.range n, L = n * L := by simp
  have hsumC_rhs : ∑ _c ∈ φ.clauses.toFinset, 4 = 4 * m := by
    simp [m, List.toFinset_card_of_nodup hval.2.2.1, mul_comm]
  have htarget : n * L + 4 * m ≤ F'.card := hcard
  have hSvar_eq : ∀ i < n, (Svar i).card = L := fun i hi =>
    (Finset.sum_eq_sum_iff_of_le (fun j hj => hSvar_le j (Finset.mem_range.mp hj))).mp
      (by omega) i (Finset.mem_range.mpr hi)
  -- Prove `Sout = ∅`! Any `f ∈ Sout` touches 2 consecutive cycle rects of `c.v1` or `c.v3` → `< L`
  have hSout_empty : Sout = ∅ := by
    by_contra hne
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hfF := (Finset.mem_filter.mp hf).1
    have hf_not_var := (Finset.mem_filter.mp hf).2.1
    obtain ⟨_, hcl, hc, hsub_s⟩ := hout_spec f hf
    have htch := indOuterStrip_touches hval hc (outB f) hsub_s
    rw [hcl] at htch
    rcases hval.2.2.2.1 (outC f) hc with ⟨hv12, hv23, hv3n, _⟩
    have hkill_var : ∀ (v : ℕ) (hv : v < n) (k : ℕ) (hk : k < 8 * m - 2),
        (f ∩ indCycleRect m v k).Nonempty →
        (f ∩ indCycleRect m v ((k + 1) % (8 * m - 2))).Nonempty → False := by
      intro v hv k hk ht1 ht2
      have hcardv := hSvar_eq v hv
      by_cases hR5 : intRect (indX0 m v + 1) (indXR m v) 1 2 ∈ Svar v
      · have := (hSvar_cyc v hv).1 hR5; omega
      · set A := Finset.univ.filter fun u : Fin (2 * L) => indCycleRect m v u.1 ∈ F'
        obtain ⟨hA_ind, hA_card⟩ := (hSvar_cyc v hv).2 A rfl
        have hk0_not : (⟨k, by omega⟩ : Fin (2 * L)) ∉ A := fun hmA =>
          Set.not_disjoint_iff_nonempty_inter.mpr ht1
            (hind _ hfF _ (Finset.mem_filter.mp hmA).2
              (fun h => hf_not_var ⟨v, hv, Or.inr ⟨k, hk, h⟩⟩))
        have hk1_not : (⟨(k + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩ : Fin (2 * L)) ∉ A := by
          intro hmA
          have hmod : (k + 1) % (2 * L) = (k + 1) % (8 * m - 2) := by rw [h2L]
          rw [← hmod] at ht2
          exact Set.not_disjoint_iff_nonempty_inter.mpr ht2
            (hind _ hfF _ (Finset.mem_filter.mp hmA).2
              (fun h => hf_not_var ⟨v, hv, Or.inr ⟨_, Nat.mod_lt _ (by omega), hmod ▸ h⟩⟩))
        have hle := indep_even_cycle_avoid_pair_le hL A hA_ind (k := k) (by omega) hk0_not hk1_not
        rw [hA_card hR5] at hcardv; omega
    cases hb : outB f
    · obtain ⟨_, _, _, _, k, hk, ht1, ht2⟩ := htch.1 hb
      exact hkill_var (outC f).v1 (by omega) k hk ht1 ht2
    · obtain ⟨_, _, _, _, k, hk, ht1, ht2⟩ := htch.2 hb
      exact hkill_var (outC f).v3 (by omega) k hk ht1 ht2
  -- Therefore `|Scls c| = 4` for every `c ∈ φ.clauses`, and each variable chooses `S^i_1`/`S^i_2`
  have hScls_eq : ∀ c ∈ φ.clauses, (Scls c).card = 4 := fun c hc => by
    have hsum := (Finset.sum_eq_sum_iff_of_le (fun c' hc' =>
      hSoutC_le c' (List.mem_toFinset.mp hc'))).mp (by omega) c (List.mem_toFinset.mpr hc)
    have h0 : (SoutC c).card = 0 := by simp [SoutC, hSout_empty]
    omega
  -- Define `σ i`: true iff `indCycleRect m i 0 ∈ F'` (`S^i_2` = even cycle rectangles)
  let σ : ℕ → Bool := fun i => decide (indCycleRect m i 0 ∈ F')
  have hvar_choice : ∀ i < n, ∀ k < 8 * m - 2,
      indCycleRect m i k ∈ F' ↔ (if σ i then k % 2 = 0 else k % 2 = 1) := by
    intro i hi k hk
    have hcardv := hSvar_eq i hi
    have hnoR5 : intRect (indX0 m i + 1) (indXR m i) 1 2 ∉ Svar i := fun hR5 => by
      have := (hSvar_cyc i hi).1 hR5; omega
    set A := Finset.univ.filter fun u : Fin (2 * L) => indCycleRect m i u.1 ∈ F'
    obtain ⟨hA_ind, hA_card⟩ := (hSvar_cyc i hi).2 A rfl
    have hA_eq : A.card = L := (hA_card hnoR5).symm.trans hcardv
    rcases indep_even_cycle_eq_iff hL A hA_ind hA_eq with heven | hodd
    · have h0 : indCycleRect m i 0 ∈ F' := by
        have := (heven ⟨0, by omega⟩).mpr rfl
        exact (Finset.mem_filter.mp this).2
      have hσt : σ i = true := decide_eq_true h0
      simp only [hσt, ↓reduceIte]
      have := heven ⟨k, by omega⟩
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using this
    · have h0 : indCycleRect m i 0 ∉ F' := by
        intro hmem
        have := (hodd ⟨0, by omega⟩).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        dsimp only at this; omega
      have hσf : σ i = false := decide_eq_false h0
      simp only [hσf, Bool.false_eq_true, ↓reduceIte]
      have := hodd ⟨k, by omega⟩
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using this
  -- Verify `σ` satisfies every clause `c ∈ φ.clauses`!
  refine ⟨σ, fun c hc => ?_⟩
  rcases hval.2.2.2.1 c hc with ⟨hv12, hv23, hv3n, _⟩
  set T := Finset.univ.filter fun k : Fin 10 => indClauseRect φ c k ∈ F'
  have hT_card : T.card = 4 := (hScls_eq_card c hc).symm.trans (hScls_eq c hc)
  have hleg := wheel_card_eq_four_imp_leg (indClause_isWheelIndep hval hc hind) hT_card
  obtain ⟨hadj1, hadj2, hadj3⟩ := indClauseLeg_adj_attach hval hc
  have hsat_lit : ∀ (v : ℕ) (hv : v < n) (pol : Bool) (k : Fin 10),
      indClauseRect φ c k ∈ F' →
      (indClauseRect φ c k ∩ indCycleRect m v (indAttachIdx φ c v pol)).Nonempty →
      σ v = pol := by
    intro v hv pol k hkF hinter
    have hatt_not : indCycleRect m v (indAttachIdx φ c v pol) ∉ F' := fun hcyc =>
      Set.not_disjoint_iff_nonempty_inter.mpr hinter
        (hind _ hkF _ hcyc (indClauseRect_ne_varRect hval hc k
          ⟨v, hv, Or.inr ⟨_, indAttachIdx_lt hval hc v pol, rfl⟩⟩))
    have hiff := hvar_choice v hv _ (indAttachIdx_lt hval hc v pol)
    have hpar := indAttachIdx_parity hval hc v pol
    cases hσv : σ v <;> cases hpol : pol
    · rfl
    · exfalso; apply hatt_not; rw [hiff]; subst hpol; simp [hσv, hpar]
    · exfalso; apply hatt_not; rw [hiff]; subst hpol; simp [hσv, hpar]
    · rfl
  simp only [RP3SATClause.eval_eq]
  rcases hleg with h1 | h2 | h3
  · have := hsat_lit c.v1 (by omega) c.p1 1 (Finset.mem_filter.mp h1).2 hadj1
    simp [this]
  · have := hsat_lit c.v2 (by omega) c.p2 2 (Finset.mem_filter.mp h2).2 hadj2
    simp [this]
  · have := hsat_lit c.v3 (by omega) c.p3 3 (Finset.mem_filter.mp h3).2 hadj3
    simp [this]

/-! ### 5. Lemma 3, Polynomial-Time Reduction, and Theorem 4 -/

/-- **Lemma 3** (Section 3, `main.tex:381`): a valid `RP3SAT` instance `φ` is satisfiable if and
only if `rectFaces (indSubdivision φ)` admits an independent set of size at least
`n(4m - 1) + 4m`. -/
theorem lemma_ind_np_hard {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsSatisfiableRP3SAT φ ↔
      ∃ F' : Finset (Set (ℝ × ℝ)),
        (↑F' : Set (Set (ℝ × ℝ))) ⊆ rectFaces (indSubdivision φ) ∧
        IsIndependentFaces F' ∧ indTarget φ ≤ F'.card := by
  constructor
  · exact ind_complete_rect hval
  · rintro ⟨F', hsub, hind, hcard⟩
    exact ind_sound_all hval (fun f hf => (hsub hf).1) hind hcard

/-- **Section 3 All-Rectilinear-Faces Extension** (`main.tex:405-407`): a valid `RP3SAT` instance
`φ` is satisfiable if and only if `boundedFaces (indSubdivision φ)` admits an independent set of
size at least `n(4m - 1) + 4m`. -/
theorem lemma_ind_all_faces {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsSatisfiableRP3SAT φ ↔
      ∃ F' : Finset (Set (ℝ × ℝ)),
        (↑F' : Set (Set (ℝ × ℝ))) ⊆ boundedFaces (indSubdivision φ) ∧
        IsIndependentFaces F' ∧ indTarget φ ≤ F'.card := by
  constructor
  · intro hsat
    obtain ⟨F', hsub, hind, hcard⟩ := ind_complete_rect hval hsat
    exact ⟨F', fun f hf => (hsub hf).1, hind, hcard⟩
  · rintro ⟨F', hsub, hind, hcard⟩
    exact ind_sound_all hval hsub hind hcard

private lemma computableInPolyTime_indVarSegs :
    ComputableInPolyTime (fun p : ℕ × ℕ => indVarSegs p.1 p.2)
      (encPair encUnary encUnary) (encList encSegmentInput) := by
  let E := encPair encUnary encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) E encUnary := ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) E encUnary := ComputableInPolyTime.snd _ _
  have hmz := ComputableInPolyTime.intBin_natCast_unary.comp hm
  have hiz := ComputableInPolyTime.intBin_natCast_unary.comp hi
  have hx0 : ComputableInPolyTime (fun p : ℕ × ℕ => indX0 p.1 p.2) E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_mul' hiz
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 12) hmz)
          (ComputableInPolyTime.const 10)))
      fun _ => by simp only [indX0_eq, indStride_eq, Function.comp_apply]
  have hx1 := ComputableInPolyTime.intBin_add' hx0 (ComputableInPolyTime.const 1)
  have hxR : ComputableInPolyTime (fun p : ℕ × ℕ => indXR p.1 p.2) E encIntBin :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_add' hx0
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 12) hmz))
        (ComputableInPolyTime.const 5))
      fun _ => by simp only [indXR_eq, Function.comp_apply]
  have hxR1 := ComputableInPolyTime.intBin_add' hxR (ComputableInPolyTime.const 1)
  have c0 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (0 : ℤ)
  have c1 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (1 : ℤ)
  have c2 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (2 : ℤ)
  have c3 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (3 : ℤ)
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ =>
      let x0 := indX0 p.1 p.2; let xR := indXR p.1 p.2
      [vSeg x0 0 3, vSeg (x0 + 1) 0 3, vSeg xR 0 3, vSeg (xR + 1) 0 3,
       hSeg x0 (xR + 1) 0, hSeg (x0 + 1) xR 1, hSeg (x0 + 1) xR 2, hSeg x0 (xR + 1) 3])
      E (encList encSegmentInput) :=
    polyTime_of_fun_eq
      (let vS := fun {fx fy1 fy2 : ℕ × ℕ → ℤ} (hx : ComputableInPolyTime fx E encIntBin)
        (hy1 : ComputableInPolyTime fy1 E encIntBin) (hy2 : ComputableInPolyTime fy2 E encIntBin) =>
        computableInPolyTime_vSeg hx hy1 hy2
       let hS := fun {fx1 fx2 fy : ℕ × ℕ → ℤ} (hx1 : ComputableInPolyTime fx1 E encIntBin)
        (hx2 : ComputableInPolyTime fx2 E encIntBin) (hy : ComputableInPolyTime fy E encIntBin) =>
        computableInPolyTime_hSeg hx1 hx2 hy
       (vS hx0 c0 c3).cons' ((vS hx1 c0 c3).cons' ((vS hxR c0 c3).cons' ((vS hxR1 c0 c3).cons'
        ((hS hx0 hxR1 c0).cons' ((hS hx1 hxR c1).cons' ((hS hx1 hxR c2).cons'
          ((hS hx0 hxR1 c3).cons' (ComputableInPolyTime.const [])))))))))
      fun _ => rfl
  have hdivs : ComputableInPolyTime (fun p : ℕ × ℕ =>
      let x0 := indX0 p.1 p.2
      (List.range (4 * p.1 - 3)).flatMap fun t : ℕ =>
        [vSeg (x0 + 4 + 3 * (t : ℤ)) 2 3, vSeg (x0 + 4 + 3 * (t : ℤ)) 0 1])
      E (encList encSegmentInput) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm)
        (ComputableInPolyTime.const 3)))
    have hxt := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' (hx0.comp (ComputableInPolyTime.fst E encUnary))
        (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.intBin_natCast_unary.comp (ComputableInPolyTime.snd E encUnary)))
    exact polyTime_of_fun_eq
      ((computableInPolyTime_vSeg hxt (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 3)).cons'
        ((computableInPolyTime_vSeg hxt (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.const 1)).cons' (ComputableInPolyTime.const [])))
      fun _ => by simp only [Function.comp_apply]
  exact polyTime_of_fun_eq
    ((ComputableInPolyTime.listAppend encSegmentInput).comp (hbase.prod hdivs))
    fun _ => by simp only [indVarSegs_eq, Function.comp_apply]

private lemma computableInPolyTime_indClauseSegs :
    ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => indClauseSegs p.1 p.2)
      (encPair encRP3SAT encRP3SATClause) (encList encSegmentInput) := by
  let E := encPair encRP3SAT encRP3SATClause
  have hφ : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => p.1) E encRP3SAT :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause => p.2) E encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  have hm := (ComputableInPolyTime.length_list encRP3SATClause).comp
    (computableInPolyTime_rp3_clauses.comp hφ)
  have hmz := ComputableInPolyTime.intBin_natCast_unary.comp hm
  have hstr := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 12) hmz)
    (ComputableInPolyTime.const 10)
  have hleg : ∀ (fv : RP3SATClause → ℕ), ComputableInPolyTime fv encRP3SATClause encUnary →
      ∀ (fp : RP3SATClause → Bool), ComputableInPolyTime fp encRP3SATClause encBool →
      ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause =>
        indLegX p.1 p.2 (fv p.2) (fp p.2)) E encIntBin := fun fv hfv fp hfp => by
    have hv := hfv.comp hc
    have hp := hfp.comp hc
    have hpr := computableInPolyTime_portRank.comp ((hφ.prod hv).prod hc)
    have hidx := ComputableInPolyTime.ite hp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hpr)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hpr)
        (ComputableInPolyTime.const 1))
    exact polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_add'
          (ComputableInPolyTime.intBin_add'
            (ComputableInPolyTime.intBin_mul'
              (ComputableInPolyTime.intBin_natCast_unary.comp hv) hstr)
            (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 3)
            (ComputableInPolyTime.intBin_natCast_unary.comp hidx)))
        (ComputableInPolyTime.const 1))
      fun _ => by simp only [indLegX_eq, indX0_eq, indStride_eq, indLegIdx_eq, Function.comp_apply]
  have hx1L : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause =>
      indLegX p.1 p.2 p.2.v1 p.2.p1) E encIntBin :=
    hleg _ computableInPolyTime_rp3Clause_v1 _ computableInPolyTime_rp3Clause_p1
  have hx2L : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause =>
      indLegX p.1 p.2 p.2.v2 p.2.p2) E encIntBin :=
    hleg _ computableInPolyTime_rp3Clause_v2 _ computableInPolyTime_rp3Clause_p2
  have hx3L : ComputableInPolyTime (fun p : RP3SATInstance × RP3SATClause =>
      indLegX p.1 p.2 p.2.v3 p.2.p3) E encIntBin :=
    hleg _ computableInPolyTime_rp3Clause_v3 _ computableInPolyTime_rp3Clause_p3
  have hx1R := ComputableInPolyTime.intBin_add' hx1L (ComputableInPolyTime.const 1)
  have hx2Lm := ComputableInPolyTime.intBin_sub' hx2L (ComputableInPolyTime.const 1)
  have hx2R := ComputableInPolyTime.intBin_add' hx2L (ComputableInPolyTime.const 1)
  have hx2Rp := ComputableInPolyTime.intBin_add' hx2R (ComputableInPolyTime.const 1)
  have hx3R := ComputableInPolyTime.intBin_add' hx3L (ComputableInPolyTime.const 1)
  have hhz := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_rp3Clause_height.comp hc)
  have h5h := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 5) hhz
  have hm5h := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (-5)) hhz
  have c0 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (0 : ℤ)
  have c3 := ComputableInPolyTime.const (encIn := E) (encOut := encIntBin) (3 : ℤ)
  have yt0 := ComputableInPolyTime.intBin_add' h5h (ComputableInPolyTime.const 2)
  have yt1 := ComputableInPolyTime.intBin_add' h5h (ComputableInPolyTime.const 3)
  have yt2 := ComputableInPolyTime.intBin_add' h5h (ComputableInPolyTime.const 4)
  have yt3 := ComputableInPolyTime.intBin_add' h5h (ComputableInPolyTime.const 5)
  have yb0 := ComputableInPolyTime.intBin_add' hm5h (ComputableInPolyTime.const 1)
  have yb2 := ComputableInPolyTime.intBin_sub' hm5h (ComputableInPolyTime.const 1)
  have yb3 := ComputableInPolyTime.intBin_sub' hm5h (ComputableInPolyTime.const 2)
  have mkList := fun {fa fb fc fd fe ff fg fh fi fj fk fl fm fn : RP3SATInstance × RP3SATClause → ℤ}
      (ha : ComputableInPolyTime fa E encIntBin) (hb : ComputableInPolyTime fb E encIntBin)
      (hc' : ComputableInPolyTime fc E encIntBin) (hd : ComputableInPolyTime fd E encIntBin)
      (he : ComputableInPolyTime fe E encIntBin) (hf : ComputableInPolyTime ff E encIntBin)
      (hg : ComputableInPolyTime fg E encIntBin) (hh : ComputableInPolyTime fh E encIntBin)
      (hi : ComputableInPolyTime fi E encIntBin) (hj : ComputableInPolyTime fj E encIntBin)
      (hk : ComputableInPolyTime fk E encIntBin) (hl : ComputableInPolyTime fl E encIntBin)
      (hm' : ComputableInPolyTime fm E encIntBin) (hn : ComputableInPolyTime fn E encIntBin) =>
    let vS := fun {fx fy1 fy2 : RP3SATInstance × RP3SATClause → ℤ}
      (hx : ComputableInPolyTime fx E encIntBin) (hy1 : ComputableInPolyTime fy1 E encIntBin)
      (hy2 : ComputableInPolyTime fy2 E encIntBin) => computableInPolyTime_vSeg hx hy1 hy2
    let hS := fun {fx1 fx2 fy : RP3SATInstance × RP3SATClause → ℤ}
      (hx1 : ComputableInPolyTime fx1 E encIntBin) (hx2 : ComputableInPolyTime fx2 E encIntBin)
      (hy : ComputableInPolyTime fy E encIntBin) => computableInPolyTime_hSeg hx1 hx2 hy
    (vS hx1L ha hb).cons' ((vS hx1R hc' hd).cons' ((vS hx2Lm he hf).cons'
      ((vS hx2L hg hh).cons' ((vS hx2L hi hj).cons' ((vS hx2R hg hh).cons'
        ((vS hx2Rp he hf).cons' ((vS hx3L hc' hd).cons' ((vS hx3R ha hb).cons'
          ((hS hx1R hx2L hk).cons' ((hS hx2R hx3L hk).cons' ((hS hx1R hx3L hl).cons'
            ((hS hx1L hx3R hm').cons' ((hS hx1R hx3L hn).cons'
              (ComputableInPolyTime.const []))))))))))))))
  have htop := mkList c3 yt2 c3 yt3 yt0 yt1 c3 yt1 yt2 yt3 yt0 yt1 yt2 yt3
  have hbot := mkList yb2 c0 yb3 c0 hm5h yb0 hm5h c0 yb3 yb2 yb0 hm5h yb2 yb3
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite (computableInPolyTime_rp3Clause_side.comp hc) htop hbot)
    fun _ => by simp only [indClauseSegs_eq, Function.comp_apply]

/-- `indReduction` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_indReduction :
    ComputableInPolyTime indReduction encRP3SAT encSubdivisionTarget := by
  have hm := (ComputableInPolyTime.length_list encRP3SATClause).comp
    computableInPolyTime_rp3_clauses
  have hvar1 : ComputableInPolyTime
      (fun p : RP3SATInstance × ℕ => indVarSegs p.1.clauses.length p.2)
      (encPair encRP3SAT encUnary) (encList encSegmentInput) :=
    polyTime_of_fun_eq
      (computableInPolyTime_indVarSegs.comp
        ((hm.comp (ComputableInPolyTime.fst encRP3SAT encUnary)).prod
          (ComputableInPolyTime.snd encRP3SAT encUnary)))
      fun _ => by simp only [Function.comp_apply]
  have hvars : ComputableInPolyTime
      (fun φ : RP3SATInstance => (List.range φ.numVars).flatMap (indVarSegs φ.clauses.length))
      encRP3SAT (encList encSegmentInput) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_rp3_numVars) hvar1
  have hcls : ComputableInPolyTime
      (fun φ : RP3SATInstance => φ.clauses.flatMap (indClauseSegs φ))
      encRP3SAT (encList encSegmentInput) :=
    ComputableInPolyTime.flatMapWithInput computableInPolyTime_rp3_clauses
      computableInPolyTime_indClauseSegs
  have hsegs : ComputableInPolyTime indSubdivision encRP3SAT encSubdivision :=
    computableInPolyTime_subdivision_of_list
      (polyTime_of_fun_eq
        ((ComputableInPolyTime.listAppend encSegmentInput).comp (hvars.prod hcls))
        fun _ => by simp only [indSubdivision_eq, Function.comp_apply])
  have h4m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm
  have hk : ComputableInPolyTime indTarget encRP3SAT encUnary :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' computableInPolyTime_rp3_numVars
          (ComputableInPolyTime.unary_sub' h4m (ComputableInPolyTime.const 1)))
        h4m)
      fun _ => by simp only [indTarget_eq, Function.comp_apply]
  exact polyTime_of_fun_eq
    (ComputableInPolyTime.ite computableInPolyTime_isValidRP3SATBool
      (computableInPolyTime_mkSubdivisionTarget hsegs hk)
      (ComputableInPolyTime.const ⟨unitSquareSegs, 2⟩))
    fun _ => by simp only [indReduction_eq]

private lemma unitSquare_finset_card_le_one {F' : Finset (Set (ℝ × ℝ))}
    (hsub : (↑F' : Set (Set (ℝ × ℝ))) ⊆ boundedFaces unitSquareSegs) : F'.card ≤ 1 := by
  have hsub1 : F' ⊆ {intRect 0 1 0 1} := fun f hf => by
    have hbf := hsub hf
    rw [unitSquare_boundedFaces_subset_singleton, Set.mem_singleton_iff] at hbf
    exact Finset.mem_singleton.mpr hbf
  exact (Finset.card_le_card hsub1).trans (by simp)

/-- **Theorem 4** (Section 3, `main.tex:400`): `Independent-Subdivision` for rectangular bounded
faces (`IndependentSubdivisionRect`) is unconditionally NP-hard under standard Lean axioms. -/
theorem thm_ind_rect_npHard : NPHard encSubdivisionTarget IndependentSubdivisionRect := by
  apply RP3SAT_npHard.trans
  refine ⟨indReduction, computableInPolyTime_indReduction, fun φ => ?_⟩
  simp only [mem_RP3SAT_iff, mem_independentSubdivisionRect_iff, indReduction_eq]
  cases hv : isValidRP3SATBool φ
  · have hnot : ¬IsValidRP3SAT φ := fun h => by
      have := (isValidRP3SATBool_eq_true_iff φ).mpr h; rw [hv] at this; simp at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨hval, _⟩ => (hnot hval).elim, fun ⟨_, F', hsub, _, hcard⟩ => by
      have := unitSquare_finset_card_le_one (fun f hf => (hsub hf).1); omega⟩
  · have hval : IsValidRP3SAT φ := (isValidRP3SATBool_eq_true_iff φ).mp hv
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨indSubdivision_valid hval, (lemma_ind_np_hard hval).mp hsat⟩,
      fun ⟨_, hex⟩ => ⟨hval, (lemma_ind_np_hard hval).mpr hex⟩⟩

/-- **Section 3 All-Rectilinear-Faces Theorem** (`main.tex:405-407`): `Independent-Subdivision`
for all bounded rectilinear faces (`IndependentSubdivision`) is unconditionally NP-hard under
standard Lean axioms. -/
theorem thm_ind_all_npHard : NPHard encSubdivisionTarget IndependentSubdivision := by
  apply RP3SAT_npHard.trans
  refine ⟨indReduction, computableInPolyTime_indReduction, fun φ => ?_⟩
  simp only [mem_RP3SAT_iff, mem_independentSubdivision_iff, indReduction_eq]
  cases hv : isValidRP3SATBool φ
  · have hnot : ¬IsValidRP3SAT φ := fun h => by
      have := (isValidRP3SATBool_eq_true_iff φ).mpr h; rw [hv] at this; simp at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨hval, _⟩ => (hnot hval).elim, fun ⟨_, F', hsub, _, hcard⟩ => by
      have := unitSquare_finset_card_le_one hsub; omega⟩
  · have hval : IsValidRP3SAT φ := (isValidRP3SATBool_eq_true_iff φ).mp hv
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨indSubdivision_valid hval, (lemma_ind_all_faces hval).mp hsat⟩,
      fun ⟨_, hex⟩ => ⟨hval, (lemma_ind_all_faces hval).mpr hex⟩⟩

end Papers.arxiv_1809_07214

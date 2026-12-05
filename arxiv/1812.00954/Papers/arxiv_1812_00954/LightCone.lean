module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00954.CliffordT
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Light-Cone Depth Lower Bound and Literal Theorem 2 Part 2 Disproof

This module proves an unconditional quantum light-cone depth lower bound (`b ≤ 2 ^ C.depth`) for
any layered Clifford+T circuit broadcasting one input qubit to `b` output qubits (with arbitrary
ancillas and arbitrarily entangled intermediate states), and uses it to give a public Case-1
disproof of the literal Theorem 2 Part 2 depth bound `O(√(bN) / λ + log² N)` (`main.tex:630`,
missing the `+ log b` term) at `n = 1, λ = √(2b)`.

## Main definitions

* `layerExpand`, `lightCone`: forward light-cone of a wire set through layered Clifford+T gates.
* `ReducedEqOff`: equality of reduced density matrices outside a wire set `T`.

## Main results

* `card_lightCone_le`: `|lightCone C.layers S| ≤ 2 ^ C.depth * |S|`.
* `reducedEqOff_eval`: reduced density matrix outside `lightCone C.layers S` is invariant.
* `lightCone_broadcast_depth_lower_bound`: `b ≤ 2 ^ C.depth` for 1-to-`b` quantum broadcast.
* `theorem2_part2_literal_disproof`: public disproof of literal `main.tex:630` without `+ log b`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped BigOperators

/-- One-layer forward light-cone expansion: adds every wire of any gate in `L` that touches `S`. -/
def layerExpand {m : ℕ} (L : List (CliffordTGate m)) (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ (L.filter (fun g ↦ ∃ q ∈ g.wireSet, q ∈ S)).foldr (fun g acc ↦ g.wireSet ∪ acc) ∅

/-- Forward light-cone of wire set `S` through a list of parallel Clifford+T layers. -/
def lightCone {m : ℕ} : List (List (CliffordTGate m)) → Finset (Fin m) → Finset (Fin m)
  | [], S => S
  | L :: ls, S => lightCone ls (layerExpand L S)

private theorem mem_layerExpand_iff {m : ℕ} (L : List (CliffordTGate m)) (S : Finset (Fin m))
    (q : Fin m) :
    q ∈ layerExpand L S ↔ q ∈ S ∨ ∃ g ∈ L, (∃ r ∈ g.wireSet, r ∈ S) ∧ q ∈ g.wireSet := by
  simp only [layerExpand, Finset.mem_union]
  have hfold : ∀ gs : List (CliffordTGate m),
      q ∈ gs.foldr (fun g acc ↦ g.wireSet ∪ acc) ∅ ↔ ∃ g ∈ gs, q ∈ g.wireSet := by
    intro gs; induction gs with
    | nil => simp
    | cons g gs ih => simp [ih]
  rw [hfold]
  constructor
  · rintro (h | ⟨g, hg, hqg⟩)
    · exact Or.inl h
    · obtain ⟨hgL, htouch⟩ := List.mem_filter.mp hg
      simp only [decide_eq_true_eq] at htouch
      exact Or.inr ⟨g, hgL, htouch, hqg⟩
  · rintro (h | ⟨g, hgL, htouch, hqg⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, List.mem_filter.mpr ⟨hgL, decide_eq_true htouch⟩, hqg⟩

private theorem card_layerExpand_le {m : ℕ} (L : List (CliffordTGate m))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) (S : Finset (Fin m)) :
    (layerExpand L S).card ≤ 2 * S.card := by
  have haux : ∀ (gs : List (CliffordTGate m)),
      gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) →
      (S ∪ (gs.filter (fun g ↦ ∃ q ∈ g.wireSet, q ∈ S)).foldr (fun g acc ↦ g.wireSet ∪ acc) ∅).card
        ≤ S.card + (S ∩ (gs.foldr (fun g acc ↦ g.wireSet ∪ acc) ∅)).card := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      obtain ⟨hg_disj, hgs_pw⟩ := List.pairwise_cons.mp hgs
      have hrec := ih hgs_pw
      have hg_card : g.wireSet.card ≤ 2 := by
        cases g <;> simp only [CliffordTGate.wireSet_h, CliffordTGate.wireSet_x,
          CliffordTGate.wireSet_z, CliffordTGate.wireSet_s, CliffordTGate.wireSet_sdg,
          CliffordTGate.wireSet_t, CliffordTGate.wireSet_tdg, CliffordTGate.wireSet_cnot]
        all_goals first | exact Nat.le_succ 1 | exact Finset.card_le_two
      have hg_disj_rest : Disjoint g.wireSet (gs.foldr (fun g' acc ↦ g'.wireSet ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro q hqg hqr
        have hfold : ∀ l : List (CliffordTGate m),
            q ∈ l.foldr (fun g' acc ↦ g'.wireSet ∪ acc) ∅ → ∃ g' ∈ l, q ∈ g'.wireSet := by
          intro l; induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.foldr_cons, Finset.mem_union]; rintro (h | h)
            · exact ⟨a, List.mem_cons_self .., h⟩
            · obtain ⟨g', hg', hqg'⟩ := iha h; exact ⟨g', List.mem_cons_of_mem _ hg', hqg'⟩
        obtain ⟨g', hg', hqg'⟩ := hfold gs hqr
        exact Finset.disjoint_left.mp (hg_disj g' hg') hqg hqg'
      simp only [List.filter_cons, List.foldr_cons]
      by_cases htouch : ∃ q ∈ g.wireSet, q ∈ S
      · simp only [decide_eq_true htouch, ↓reduceIte, List.foldr_cons]
        obtain ⟨q₀, hq₀g, hq₀S⟩ := htouch
        set R := (gs.filter (fun g' ↦ ∃ q ∈ g'.wireSet, q ∈ S)).foldr
          (fun g' acc ↦ g'.wireSet ∪ acc) ∅
        set U := gs.foldr (fun g' acc ↦ g'.wireSet ∪ acc) ∅
        have h1 : (S ∪ (g.wireSet ∪ R)).card ≤ (S ∪ R).card + (g.wireSet \ S).card := by
          calc (S ∪ (g.wireSet ∪ R)).card
              = ((S ∪ R) ∪ (g.wireSet \ S)).card := by
                  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            _ ≤ (S ∪ R).card + (g.wireSet \ S).card := Finset.card_union_le _ _
        have h2 : (g.wireSet \ S).card ≤ 1 := by
          have hsub : g.wireSet \ S ⊆ g.wireSet.erase q₀ := by
            intro x hx; rw [Finset.mem_sdiff] at hx
            rw [Finset.mem_erase]; exact ⟨fun h ↦ hx.2 (h ▸ hq₀S), hx.1⟩
          have herase : (g.wireSet.erase q₀).card = g.wireSet.card - 1 :=
            Finset.card_erase_of_mem hq₀g
          have := Finset.card_le_card hsub; omega
        have h3 : 1 + (S ∩ U).card ≤ (S ∩ (g.wireSet ∪ U)).card := by
          have hdisjSU : Disjoint (S ∩ g.wireSet) (S ∩ U) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hg_disj_rest
          have hun : S ∩ (g.wireSet ∪ U) = (S ∩ g.wireSet) ∪ (S ∩ U) :=
            Finset.inter_union_distrib_left ..
          rw [hun, Finset.card_union_of_disjoint hdisjSU]
          have hpos : 1 ≤ (S ∩ g.wireSet).card :=
            Finset.one_le_card.mpr ⟨q₀, Finset.mem_inter.mpr ⟨hq₀S, hq₀g⟩⟩
          omega
        omega
      · simp only [decide_eq_false htouch, Bool.false_eq_true, ↓reduceIte]
        have hsub : S ∩ gs.foldr (fun g' acc ↦ g'.wireSet ∪ acc) ∅ ⊆
            S ∩ (g.wireSet ∪ gs.foldr (fun g' acc ↦ g'.wireSet ∪ acc) ∅) :=
          Finset.inter_subset_inter_left Finset.subset_union_right
        have := Finset.card_le_card hsub; omega
  have h1 := haux L hL
  have h2 : (S ∩ L.foldr (fun g acc ↦ g.wireSet ∪ acc) ∅).card ≤ S.card :=
    Finset.card_le_card Finset.inter_subset_left
  unfold layerExpand
  omega

theorem card_lightCone_le {m : ℕ} (C : LayeredCircuit m) (S : Finset (Fin m)) :
    (lightCone C.layers S).card ≤ 2 ^ C.depth * S.card := by
  have haux : ∀ (ls : List (List (CliffordTGate m))),
      (∀ L ∈ ls, L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) →
      ∀ T : Finset (Fin m), (lightCone ls T).card ≤ 2 ^ ls.length * T.card := by
    intro ls hls
    induction ls with
    | nil => intro T; simp [lightCone]
    | cons L ls ih =>
      intro T
      have hL := hls L (List.mem_cons_self ..)
      have hls' := fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
      simp only [lightCone, List.length_cons, pow_succ]
      calc (lightCone ls (layerExpand L T)).card
          ≤ 2 ^ ls.length * (layerExpand L T).card := ih hls' (layerExpand L T)
        _ ≤ 2 ^ ls.length * (2 * T.card) := Nat.mul_le_mul_left _ (card_layerExpand_le L hL T)
        _ = 2 ^ ls.length * 2 * T.card := by ring
  simpa [LayeredCircuit.layers_length] using haux C.layers C.disjoint S

/-- Equality of reduced density matrices outside wire set `T` (`Tr_T |ψ₁⟩⟨ψ₁| = Tr_T |ψ₂⟩⟨ψ₂|`). -/
def ReducedEqOff {m : ℕ} (T : Finset (Fin m)) (ψ₁ ψ₂ : Qubits m) : Prop :=
  ∀ u v : Fin m → Bool,
    (∑ w : Fin m → Bool,
      if ∀ q, q ∉ T → w q = u q then
        ψ₁.ofLp w * star (ψ₁.ofLp fun q ↦ if q ∈ T then w q else v q)
      else 0) =
    (∑ w : Fin m → Bool,
      if ∀ q, q ∉ T → w q = u q then
        ψ₂.ofLp w * star (ψ₂.ofLp fun q ↦ if q ∈ T then w q else v q)
      else 0)

private theorem reducedEqOff_mono {m : ℕ} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {ψ₁ ψ₂ : Qubits m} (h : ReducedEqOff S ψ₁ ψ₂) : ReducedEqOff T ψ₁ ψ₂ := by
  intro u v
  let ext (z : Fin m → Bool) (a : Fin m → Bool) : Fin m → Bool :=
    fun q ↦ if q ∈ T \ S then z q else a q
  have hdecomp : ∀ (ψ : Qubits m),
      (∑ w : Fin m → Bool,
        if ∀ q, q ∉ T → w q = u q then
          ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ T then w q else v q)
        else 0) =
      ∑ z : Fin m → Bool,
        if ∀ q, q ∉ T \ S → z q = false then
          ∑ w : Fin m → Bool,
            if ∀ q, q ∉ S → w q = ext z u q then
              ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ S then w q else ext z v q)
            else 0
        else 0 := by
    intro ψ
    have hpush : (∑ z : Fin m → Bool,
        if ∀ q, q ∉ T \ S → z q = false then
          ∑ w : Fin m → Bool,
            if ∀ q, q ∉ S → w q = ext z u q then
              ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ S then w q else ext z v q)
            else 0
        else 0) =
      ∑ w : Fin m → Bool, ∑ z : Fin m → Bool,
        if (∀ q, q ∉ T \ S → z q = false) ∧ (∀ q, q ∉ S → w q = ext z u q) then
          ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ S then w q else ext z v q)
        else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : ∀ q, q ∉ T \ S → z q = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : ∀ q, q ∉ S → w q = ext z u q
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hw),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, hw⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hw h'.2))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
        symm; exact Finset.sum_eq_zero fun w _ ↦
          ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hz h'.1))
    rw [hpush]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwT : ∀ q, q ∉ T → w q = u q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwT)]
      set z₀ : Fin m → Bool := fun q ↦ if q ∈ T \ S then w q else false
      rw [Finset.sum_eq_single z₀]
      · have hz₀_off : ∀ q, q ∉ T \ S → z₀ q = false := fun q hq ↦ by
          simp only [z₀, hq, ↓reduceIte]
        have hwS : ∀ q, q ∉ S → w q = ext z₀ u q := fun q hqS ↦ by
          by_cases hqT : q ∈ T
          · have hmem : q ∈ T \ S := Finset.mem_sdiff.mpr ⟨hqT, hqS⟩
            simp only [ext, z₀, hmem, ↓reduceIte]
          · have hnmem : q ∉ T \ S := fun hm ↦ hqT (Finset.mem_sdiff.mp hm).1
            simp only [ext, hnmem, ↓reduceIte, hwT q hqT]
        have hfun : (fun q ↦ if q ∈ S then w q else ext z₀ v q) =
            (fun q ↦ if q ∈ T then w q else v q) := by
          funext q
          by_cases hqS : q ∈ S
          · simp only [hqS, hST hqS, ↓reduceIte]
          · by_cases hqT : q ∈ T
            · have hmem : q ∈ T \ S := Finset.mem_sdiff.mpr ⟨hqT, hqS⟩
              simp only [hqS, hqT, ext, z₀, hmem, ↓reduceIte]
            · have hnmem : q ∉ T \ S := fun hm ↦ hqT (Finset.mem_sdiff.mp hm).1
              simp only [hqS, hqT, ext, hnmem, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hz₀_off, hwS⟩), hfun]
      · intro z _ hz
        split_ifs with hcond
        · exfalso; apply hz; funext q
          by_cases hmem : q ∈ T \ S
          · have hqS : q ∉ S := (Finset.mem_sdiff.mp hmem).2
            have h1 := hcond.2 q hqS
            simp only [ext, hmem, ↓reduceIte] at h1
            simp only [z₀, hmem, ↓reduceIte, h1]
          · simp only [z₀, hmem, ↓reduceIte, hcond.1 q hmem]
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwT)]
      symm; refine Finset.sum_eq_zero fun z _ ↦ ?_
      split_ifs with hcond
      · exfalso; apply hwT; intro q hqT
        have hqS : q ∉ S := fun h ↦ hqT (hST h)
        have hnmem : q ∉ T \ S := fun h ↦ hqT (Finset.mem_sdiff.mp h).1
        have h1 := hcond.2 q hqS
        simp only [ext, hnmem, ↓reduceIte] at h1
        exact h1
      · rfl
  rw [hdecomp ψ₁, hdecomp ψ₂]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · exact h (ext z u) (ext z v)
  · rfl

private theorem reducedEqOff_gate_in {m : ℕ} {T : Finset (Fin m)} (g : CliffordTGate m)
    (hg : g.wireSet ⊆ T) {ψ₁ ψ₂ : Qubits m} (h : ReducedEqOff T ψ₁ ψ₂) :
    ReducedEqOff T (g.toPlacedGate.eval ψ₁) (g.toPlacedGate.eval ψ₂) := by
  intro u v
  set U := g.toPlacedGate.matrix
  have hunit : ∀ (ψ : Qubits m),
      (∑ w : Fin m → Bool,
        if ∀ q, q ∉ T → w q = u q then
          (g.toPlacedGate.eval ψ).ofLp w *
            star ((g.toPlacedGate.eval ψ).ofLp fun q ↦ if q ∈ T then w q else v q)
        else 0) =
      (∑ w : Fin m → Bool,
        if ∀ q, q ∉ T → w q = u q then
          ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ T then w q else v q)
        else 0) := by
    intro ψ
    have heval : ∀ (y : Fin m → Bool),
        (g.toPlacedGate.eval ψ).ofLp y = ∑ a : Fin m → Bool, U.1 y a * ψ.ofLp a := fun y ↦
      congrFun (unitaryEquiv_apply U ψ) y
    have hU_off : ∀ y a : Fin m → Bool, U.1 y a ≠ 0 → ∀ q, q ∉ T → y q = a q := by
      intro y a hne q hqT
      rw [PlacedGate.matrix_apply] at hne
      split_ifs at hne with hoff
      · exact hoff q fun ⟨i, hi⟩ ↦ hqT (hg ((CliffordTGate.mem_wireSet_iff_exists_wire g q).mpr
          ⟨i, hi⟩))
      · exact (hne rfl).elim
    have hU_shift : ∀ y a : Fin m → Bool, (∀ q, q ∉ T → y q = u q) →
        (∀ q, q ∉ T → a q = u q) →
        U.1 (fun q ↦ if q ∈ T then y q else v q) (fun q ↦ if q ∈ T then a q else v q) =
          U.1 y a := by
      intro y a hy ha
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have h1 : ∀ q, (¬∃ i, g.toPlacedGate.wires i = q) →
          ((if q ∈ T then y q else v q) = (if q ∈ T then a q else v q) ↔ y q = a q) := by
        intro q _
        by_cases hqT : q ∈ T
        · simp [hqT]
        · simp [hqT, hy q hqT, ha q hqT]
      have hiff : (∀ q, (¬∃ i, g.toPlacedGate.wires i = q) →
          (if q ∈ T then y q else v q) = (if q ∈ T then a q else v q)) ↔
          (∀ q, (¬∃ i, g.toPlacedGate.wires i = q) → y q = a q) :=
        forall₂_congr fun q hq ↦ h1 q hq
      rw [if_congr hiff rfl rfl]
      split_ifs
      · refine congrArg₂ (fun p q ↦ g.toPlacedGate.gate.1 p q) ?_ ?_
        · funext i
          have hiT : g.toPlacedGate.wires i ∈ T :=
            hg ((CliffordTGate.mem_wireSet_iff_exists_wire g _).mpr ⟨i, rfl⟩)
          simp [hiT]
        · funext i
          have hiT : g.toPlacedGate.wires i ∈ T :=
            hg ((CliffordTGate.mem_wireSet_iff_exists_wire g _).mpr ⟨i, rfl⟩)
          simp [hiT]
      · rfl
    have hU_ortho : ∀ a b : Fin m → Bool, (∀ q, q ∉ T → a q = u q) →
        (∀ q, q ∉ T → b q = u q) →
        (∑ w : Fin m → Bool, if ∀ q, q ∉ T → w q = u q then U.1 w a * star (U.1 w b) else 0) =
          if a = b then 1 else 0 := by
      intro a b ha hb
      have hfull : (∑ w : Fin m → Bool,
            if ∀ q, q ∉ T → w q = u q then U.1 w a * star (U.1 w b) else 0) =
          ∑ w : Fin m → Bool, U.1 w a * star (U.1 w b) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs with hw
        · rfl
        · by_cases hwa : U.1 w a = 0
          · simp [hwa]
          · exfalso; apply hw; intro q hqT
            exact (hU_off w a hwa q hqT).trans (ha q hqT)
      rw [hfull]
      have hUU : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
      have hentry := congrFun (congrFun hUU b) a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
      calc ∑ w : Fin m → Bool, U.1 w a * star (U.1 w b)
          = ∑ w : Fin m → Bool, star (U.1 w b) * U.1 w a :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = if b = a then 1 else 0 := hentry
        _ = if a = b then 1 else 0 := by by_cases h : a = b <;> simp [h, eq_comm]
    have hexpand : (∑ w : Fin m → Bool,
          if ∀ q, q ∉ T → w q = u q then
            (g.toPlacedGate.eval ψ).ofLp w *
              star ((g.toPlacedGate.eval ψ).ofLp fun q ↦ if q ∈ T then w q else v q)
          else 0) =
        ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
          if (∀ q, q ∉ T → a q = u q) ∧ (∀ q, q ∉ T → b q = u q) then
            (∑ w : Fin m → Bool, if ∀ q, q ∉ T → w q = u q then U.1 w a * star (U.1 w b) else 0) *
              (ψ.ofLp a * star (ψ.ofLp fun q ↦ if q ∈ T then b q else v q))
          else 0 := by
      simp_rw [heval]
      trans ∑ w : Fin m → Bool, ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
          if (∀ q, q ∉ T → w q = u q) ∧ (∀ q, q ∉ T → a q = u q) ∧ (∀ q, q ∉ T → b q = u q) then
            (U.1 w a * star (U.1 w b)) *
              (ψ.ofLp a * star (ψ.ofLp fun q ↦ if q ∈ T then b q else v q))
          else 0
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : ∀ q, q ∉ T → w q = u q
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          let sw : (Fin m → Bool) ≃ (Fin m → Bool) :=
            ⟨fun b q ↦ if q ∈ T then b q else b q ^^ (u q ^^ v q),
             fun b q ↦ if q ∈ T then b q else b q ^^ (u q ^^ v q),
             fun b ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp,
             fun b ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp⟩
          rw [← Equiv.sum_comp sw]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : (∀ q, q ∉ T → a q = u q) ∧ (∀ q, q ∉ T → b q = u q)
          · have hsw : sw b = fun q ↦ if q ∈ T then b q else v q := funext fun q ↦ by
              change (if q ∈ T then b q else b q ^^ (u q ^^ v q)) = _
              by_cases hq : q ∈ T
              · simp only [hq, ↓reduceIte]
              · simp only [hq, ↓reduceIte, hab.2 q hq]
                cases u q <;> cases v q <;> rfl
            rw [hsw, hU_shift w b hw hab.2, star_mul',
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, hab.1, hab.2⟩)]
            ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hab ⟨h'.2.1, h'.2.2⟩))]
            by_cases ha : ∀ q, q ∉ T → a q = u q
            · have hb : ¬∀ q, q ∉ T → b q = u q := fun h ↦ hab ⟨ha, h⟩
              have hU0 : U.1 (fun q ↦ if q ∈ T then w q else v q) (sw b) = 0 := by
                by_contra hne
                apply hb; intro q hqT
                have h := hU_off _ _ hne q hqT
                change (if q ∈ T then w q else v q) =
                  (if q ∈ T then b q else b q ^^ (u q ^^ v q)) at h
                simp only [hqT, ↓reduceIte] at h
                cases hbq : b q <;> cases huq : u q <;> cases hvq : v q <;>
                  simp [hbq, huq, hvq] at h ⊢
              simp [hU0]
            · have hU0 : U.1 w a = 0 := by
                by_contra hne; apply ha; intro q hqT
                exact (hU_off w a hne q hqT).symm.trans (hw q hqT)
              simp [hU0]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
          symm; exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hw h'.1))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hab : (∀ q, q ∉ T → a q = u q) ∧ (∀ q, q ∉ T → b q = u q)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hab), Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : ∀ q, q ∉ T → w q = u q
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, hab.1, hab.2⟩),
              ite_eq_left_of_eq_true _ _ (eq_true hw)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hw h'.1)),
              ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
          exact Finset.sum_eq_zero fun w _ ↦
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hab ⟨h'.2.1, h'.2.2⟩))
    rw [hexpand]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : ∀ q, q ∉ T → a q = u q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), Finset.sum_eq_single a]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, ha⟩), hU_ortho a a ha ha,
          ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
      · intro b _ hba
        split_ifs with hb
        · rw [hU_ortho a b ha hb.2, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hba)), zero_mul]
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      exact Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ ha h'.1))
  rw [hunit ψ₁, hunit ψ₂, h u v]

private theorem reducedEqOff_gate_out {m : ℕ} {T : Finset (Fin m)} (g : CliffordTGate m)
    (hg : Disjoint g.wireSet T) {ψ₁ ψ₂ : Qubits m} (h : ReducedEqOff T ψ₁ ψ₂) :
    ReducedEqOff T (g.toPlacedGate.eval ψ₁) (g.toPlacedGate.eval ψ₂) := by
  intro u v
  set U := g.toPlacedGate.matrix
  have hred : ∀ ψ : Qubits m,
      (∑ w : Fin m → Bool,
        if ∀ q, q ∉ T → w q = u q then
          (g.toPlacedGate.eval ψ).ofLp w *
            star ((g.toPlacedGate.eval ψ).ofLp fun q ↦ if q ∈ T then w q else v q)
        else 0) =
      ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
        if (∀ q ∈ T, a q = false) ∧ (∀ q ∈ T, b q = false) then
          U.1 (fun q ↦ if q ∈ T then false else u q) a *
          star (U.1 (fun q ↦ if q ∈ T then false else v q) b) *
          (∑ w : Fin m → Bool,
            if ∀ q, q ∉ T → w q = a q then
              ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ T then w q else b q)
            else 0)
        else 0 := by
    intro ψ
    have heval : ∀ (y : Fin m → Bool),
        (g.toPlacedGate.eval ψ).ofLp y = ∑ a : Fin m → Bool, U.1 y a * ψ.ofLp a := fun y ↦
      congrFun (unitaryEquiv_apply U ψ) y
    have hU_onT : ∀ y a : Fin m → Bool, U.1 y a ≠ 0 → ∀ q ∈ T, y q = a q := by
      intro y a hne q hqT
      rw [PlacedGate.matrix_apply] at hne
      split_ifs at hne with hoff
      · exact hoff q fun ⟨i, hi⟩ ↦ Finset.disjoint_left.mp hg
          ((CliffordTGate.mem_wireSet_iff_exists_wire g q).mpr ⟨i, hi⟩) hqT
      · exact (hne rfl).elim
    have hU_indepT : ∀ (w a : Fin m → Bool) (z : Fin m → Bool),
        (∀ q, q ∉ T → w q = z q) → (∀ q ∈ T, a q = false) →
        U.1 w (fun q ↦ if q ∈ T then w q else a q) =
          U.1 (fun q ↦ if q ∈ T then false else z q) a := by
      intro w a z hw ha
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hiff : (∀ q, (¬∃ i, g.toPlacedGate.wires i = q) →
            w q = if q ∈ T then w q else a q) ↔
          (∀ q, (¬∃ i, g.toPlacedGate.wires i = q) →
            (if q ∈ T then false else z q) = a q) := by
        refine forall₂_congr fun q _ ↦ ?_
        by_cases hqT : q ∈ T
        · simp [hqT, ha q hqT]
        · simp [hqT, hw q hqT]
      rw [if_congr hiff rfl rfl]
      split_ifs
      · refine congrArg₂ (fun p q ↦ g.toPlacedGate.gate.1 p q) ?_ ?_
        · funext i
          have hnT : g.toPlacedGate.wires i ∉ T := fun hT ↦ Finset.disjoint_left.mp hg
            ((CliffordTGate.mem_wireSet_iff_exists_wire g _).mpr ⟨i, rfl⟩) hT
          simp [hnT, hw _ hnT]
        · funext i
          have hnT : g.toPlacedGate.wires i ∉ T := fun hT ↦ Finset.disjoint_left.mp hg
            ((CliffordTGate.mem_wireSet_iff_exists_wire g _).mpr ⟨i, rfl⟩) hT
          simp [hnT]
      · rfl
    symm
    trans ∑ w : Fin m → Bool,
        if ∀ q, q ∉ T → w q = u q then
          (∑ a : Fin m → Bool, if ∀ q ∈ T, a q = false then
            U.1 (fun q ↦ if q ∈ T then false else u q) a *
              ψ.ofLp (fun q ↦ if q ∈ T then w q else a q) else 0) *
          star (∑ b : Fin m → Bool, if ∀ q ∈ T, b q = false then
            U.1 (fun q ↦ if q ∈ T then false else v q) b *
              ψ.ofLp (fun q ↦ if q ∈ T then w q else b q) else 0)
        else 0
    · have hinner : ∀ (a b : Fin m → Bool), (∀ q ∈ T, a q = false) → (∀ q ∈ T, b q = false) →
          (∑ w : Fin m → Bool, if ∀ q, q ∉ T → w q = a q then
            ψ.ofLp w * star (ψ.ofLp fun q ↦ if q ∈ T then w q else b q) else 0) =
          (∑ w : Fin m → Bool, if ∀ q, q ∉ T → w q = u q then
            ψ.ofLp (fun q ↦ if q ∈ T then w q else a q) *
              star (ψ.ofLp fun q ↦ if q ∈ T then w q else b q) else 0) := by
        intro a b _ _
        let sw : (Fin m → Bool) ≃ (Fin m → Bool) :=
          ⟨fun w q ↦ if q ∈ T then w q else w q ^^ (u q ^^ a q),
           fun w q ↦ if q ∈ T then w q else w q ^^ (u q ^^ a q),
           fun w ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp,
           fun w ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp⟩
        rw [← Equiv.sum_comp sw]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hiff : (∀ q, q ∉ T → sw w q = a q) ↔ (∀ q, q ∉ T → w q = u q) := by
          constructor <;> intro h q hq
          · have h1 : sw w q = a q := h q hq
            change (if q ∈ T then w q else w q ^^ (u q ^^ a q)) = a q at h1
            simp only [hq, ↓reduceIte] at h1
            cases hwq : w q <;> cases haq : a q <;> cases huq : u q <;>
              simp [hwq, haq, huq] at h1 ⊢
          · change (if q ∈ T then w q else w q ^^ (u q ^^ a q)) = a q
            simp only [hq, ↓reduceIte, h q hq]
            cases a q <;> cases u q <;> rfl
        rw [if_congr hiff rfl rfl]
        split_ifs with hw
        · have h1 : sw w = fun q ↦ if q ∈ T then w q else a q := funext fun q ↦ by
            change (if q ∈ T then w q else w q ^^ (u q ^^ a q)) = _
            by_cases hq : q ∈ T
            · simp only [hq, ↓reduceIte]
            · simp only [hq, ↓reduceIte, hw q hq]; cases a q <;> cases u q <;> rfl
          have h2 : (fun q ↦ if q ∈ T then sw w q else b q) =
              fun q ↦ if q ∈ T then w q else b q := funext fun q ↦ by
            by_cases hq : q ∈ T <;> simp [sw, hq]
          rw [h2, h1]
        · rfl
      trans ∑ a : Fin m → Bool, ∑ b : Fin m → Bool, ∑ w : Fin m → Bool,
          if (∀ q, q ∉ T → w q = u q) ∧ (∀ q ∈ T, a q = false) ∧ (∀ q ∈ T, b q = false) then
            (U.1 (fun q ↦ if q ∈ T then false else u q) a *
              ψ.ofLp (fun q ↦ if q ∈ T then w q else a q)) *
            star (U.1 (fun q ↦ if q ∈ T then false else v q) b *
              ψ.ofLp (fun q ↦ if q ∈ T then w q else b q))
          else 0
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hab : (∀ q ∈ T, a q = false) ∧ (∀ q ∈ T, b q = false)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hab), hinner a b hab.1 hab.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : ∀ q, q ∉ T → w q = u q
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hw),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, hab.1, hab.2⟩), star_mul']; ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hw h'.1)), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
          symm; exact Finset.sum_eq_zero fun w _ ↦
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hab ⟨h'.2.1, h'.2.2⟩))
      · trans ∑ w : Fin m → Bool, ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
            if (∀ q, q ∉ T → w q = u q) ∧ (∀ q ∈ T, a q = false) ∧ (∀ q ∈ T, b q = false) then
              (U.1 (fun q ↦ if q ∈ T then false else u q) a *
                ψ.ofLp (fun q ↦ if q ∈ T then w q else a q)) *
              star (U.1 (fun q ↦ if q ∈ T then false else v q) b *
                ψ.ofLp (fun q ↦ if q ∈ T then w q else b q))
            else 0
        · rw [Finset.sum_comm]
          trans ∑ a : Fin m → Bool, ∑ w : Fin m → Bool, ∑ b : Fin m → Bool,
              if (∀ q, q ∉ T → w q = u q) ∧ (∀ q ∈ T, a q = false) ∧ (∀ q ∈ T, b q = false) then
                (U.1 (fun q ↦ if q ∈ T then false else u q) a *
                  ψ.ofLp (fun q ↦ if q ∈ T then w q else a q)) *
                star (U.1 (fun q ↦ if q ∈ T then false else v q) b *
                  ψ.ofLp (fun q ↦ if q ∈ T then w q else b q))
              else 0
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : ∀ q, q ∉ T → w q = u q
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : ∀ q ∈ T, a q = false
            · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases hb : ∀ q ∈ T, b q = false
              · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, ha, hb⟩),
                  ite_eq_left_of_eq_true _ _ (eq_true hb)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hb h'.2.2)),
                  ite_eq_right_of_eq_false _ _ (eq_false hb), star_zero, mul_zero]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), zero_mul]
              exact Finset.sum_eq_zero fun b _ ↦
                ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ ha h'.2.1))
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
            exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
              ite_eq_right_of_eq_false _ _ (eq_false (fun h' ↦ hw h'.1))
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · rw [heval w, heval (fun q ↦ if q ∈ T then w q else v q)]
        congr 1
        · let sw : (Fin m → Bool) ≃ (Fin m → Bool) :=
            ⟨fun a q ↦ if q ∈ T then a q ^^ w q else a q,
             fun a q ↦ if q ∈ T then a q ^^ w q else a q,
             fun a ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp,
             fun a ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp⟩
          symm; rw [← Equiv.sum_comp sw]; symm
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : ∀ q ∈ T, a q = false
          · have hsw : sw a = fun q ↦ if q ∈ T then w q else a q := funext fun q ↦ by
              change (if q ∈ T then a q ^^ w q else a q) = _
              by_cases hq : q ∈ T
              · simp only [hq, ↓reduceIte, ha q hq, Bool.false_xor]
              · simp only [hq, ↓reduceIte]
            rw [ite_eq_left_of_eq_true _ _ (eq_true ha), hsw, hU_indepT w a u hw ha]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
            have h0 : U.1 w (sw a) = 0 := by
              by_contra hne; apply ha; intro q hqT
              have h1 := hU_onT w (sw a) hne q hqT
              change w q = (if q ∈ T then a q ^^ w q else a q) at h1
              simp only [hqT, ↓reduceIte] at h1
              cases haq : a q <;> cases hwq : w q <;> simp [haq, hwq] at h1 ⊢
            rw [h0, zero_mul]
        · congr 1
          let sw : (Fin m → Bool) ≃ (Fin m → Bool) :=
            ⟨fun b q ↦ if q ∈ T then b q ^^ w q else b q,
             fun b q ↦ if q ∈ T then b q ^^ w q else b q,
             fun b ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp,
             fun b ↦ funext fun q ↦ by dsimp only; split_ifs <;> simp⟩
          symm; rw [← Equiv.sum_comp sw]; symm
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hb : ∀ q ∈ T, b q = false
          · have hsw : sw b = fun q ↦ if q ∈ T then w q else b q := funext fun q ↦ by
              change (if q ∈ T then b q ^^ w q else b q) = _
              by_cases hq : q ∈ T
              · simp only [hq, ↓reduceIte, hb q hq, Bool.false_xor]
              · simp only [hq, ↓reduceIte]
            have hwv : ∀ q, q ∉ T → (if q ∈ T then w q else v q) = v q := fun q hq ↦ by simp [hq]
            have hsw' : (fun q ↦ if q ∈ T then (if q ∈ T then w q else v q) else b q) =
                fun q ↦ if q ∈ T then w q else b q := funext fun q ↦ by split_ifs <;> rfl
            have hUeq := hU_indepT (fun q ↦ if q ∈ T then w q else v q) b v hwv hb
            rw [hsw'] at hUeq
            rw [ite_eq_left_of_eq_true _ _ (eq_true hb), hsw, hUeq]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
            have h0 : U.1 (fun q ↦ if q ∈ T then w q else v q) (sw b) = 0 := by
              by_contra hne; apply hb; intro q hqT
              have h1 := hU_onT _ _ hne q hqT
              change (if q ∈ T then w q else v q) = (if q ∈ T then b q ^^ w q else b q) at h1
              simp only [hqT, ↓reduceIte] at h1
              cases hbq : b q <;> cases hwq : w q <;> simp [hbq, hwq] at h1 ⊢
            rw [h0, zero_mul]
      · rfl
  rw [hred ψ₁, hred ψ₂]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · rw [h a b]
  · rfl

/-- Quantum light-cone preservation through any layered Clifford+T circuit `C`. -/
theorem reducedEqOff_eval {m : ℕ} (C : LayeredCircuit m) (S : Finset (Fin m))
    {ψ₁ ψ₂ : Qubits m} (h : ReducedEqOff S ψ₁ ψ₂) :
    ReducedEqOff (lightCone C.layers S) (C.eval ψ₁) (C.eval ψ₂) := by
  have haux : ∀ (ls : List (List (CliffordTGate m))),
      (∀ L ∈ ls, L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) →
      ∀ (T : Finset (Fin m)) (φ₁ φ₂ : Qubits m),
      ReducedEqOff T φ₁ φ₂ →
      ReducedEqOff (lightCone ls T)
        (Circuit.eval (ls.flatten.map CliffordTGate.toPlacedGate) φ₁)
        (Circuit.eval (ls.flatten.map CliffordTGate.toPlacedGate) φ₂) := by
    intro ls hls
    induction ls with
    | nil => intro T φ₁ φ₂ hφ; simpa [lightCone] using hφ
    | cons L ls ih =>
      intro T φ₁ φ₂ hφ
      have hL := hls L (List.mem_cons_self ..)
      have hls' := fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
      simp only [lightCone, List.flatten_cons, List.map_append, Circuit.eval_append]
      refine ih hls' (layerExpand L T) _ _ ?_
      have hsub : T ⊆ layerExpand L T := Finset.subset_union_left
      have hφ' : ReducedEqOff (layerExpand L T) φ₁ φ₂ := reducedEqOff_mono hsub hφ
      have hlayer : ∀ (gs : List (CliffordTGate m)),
          (∀ g ∈ gs, g ∈ L) → ∀ a₁ a₂ : Qubits m,
          ReducedEqOff (layerExpand L T) a₁ a₂ →
          ReducedEqOff (layerExpand L T)
            (Circuit.eval (gs.map CliffordTGate.toPlacedGate) a₁)
            (Circuit.eval (gs.map CliffordTGate.toPlacedGate) a₂) := by
        intro gs hgs
        induction gs with
        | nil => intro a₁ a₂ ha; simpa using ha
        | cons g gs ihg =>
          intro a₁ a₂ ha
          simp only [List.map_cons, Circuit.eval_cons]
          refine ihg (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) _ _ ?_
          have hgL := hgs g (List.mem_cons_self ..)
          by_cases htouch : ∃ q ∈ g.wireSet, q ∈ T
          · refine reducedEqOff_gate_in g (fun q hqg ↦ ?_) ha
            exact (mem_layerExpand_iff L T q).mpr (Or.inr ⟨g, hgL, htouch, hqg⟩)
          · refine reducedEqOff_gate_out g ?_ ha
            rw [Finset.disjoint_left]; intro q hqg hqE
            rcases (mem_layerExpand_iff L T q).mp hqE with hqT | ⟨g', hg'L, htouch', hqg'⟩
            · exact htouch ⟨q, hqg, hqT⟩
            · by_cases hgg' : g = g'
              · subst hgg'; exact htouch htouch'
              · have hdisj : Disjoint g.wireSet g'.wireSet := by
                  have : Std.Symm (fun a b : CliffordTGate m ↦
                      Disjoint a.wireSet b.wireSet) := ⟨fun _ _ h ↦ h.symm⟩
                  exact hL.forall hgL hg'L hgg'
                exact Finset.disjoint_left.mp hdisj hqg hqg'
      exact hlayer L (fun _ h ↦ h) φ₁ φ₂ hφ'
  have hev : ∀ φ, C.eval φ = Circuit.eval (C.layers.flatten.map CliffordTGate.toPlacedGate) φ := by
    intro φ; rcases C with ⟨ls, hd⟩; exact LayeredCircuit.eval_mk ls hd φ
  rw [hev ψ₁, hev ψ₂]
  exact haux C.layers C.disjoint S ψ₁ ψ₂ h

/-- **Quantum light-cone depth lower bound**: any Clifford+T circuit `C` (with arbitrary ancillas
and arbitrarily entangled intermediate states) that broadcasts 1 input qubit `q₀` to `b` distinct
output qubits `out : Fin b → Fin m` must satisfy `b ≤ 2 ^ C.depth`. -/
theorem lightCone_broadcast_depth_lower_bound {m b : ℕ} (C : LayeredCircuit m)
    (q₀ : Fin m) (out : Fin b → Fin m) (hout : Function.Injective out)
    (hdisj : ∀ i : Fin b, q₀ ≠ out i)
    (x₀ : Fin m → Bool)
    (h0 : C.eval (ket x₀) = ket x₀)
    (h1 : C.eval (ket (Function.update x₀ q₀ true)) =
      ket (fun q ↦ if q = q₀ then true else if ∃ i : Fin b, out i = q then !x₀ q else x₀ q)) :
    b ≤ 2 ^ C.depth := by
  have hinit : ReducedEqOff {q₀} (ket x₀) (ket (Function.update x₀ q₀ true)) := by
    intro u v
    by_cases hu : ∀ q, q ∉ ({q₀} : Finset (Fin m)) → x₀ q = u q
    · have hu' : ∀ q, q ∉ ({q₀} : Finset (Fin m)) → Function.update x₀ q₀ true q = u q :=
        fun q hq ↦ by
          have hne : q ≠ q₀ := by simpa using hq
          rw [Function.update_of_ne hne]; exact hu q hq
      rw [Finset.sum_eq_single x₀, Finset.sum_eq_single (Function.update x₀ q₀ true)]
      · have hiff : ((fun q ↦ if q ∈ ({q₀} : Finset (Fin m)) then x₀ q else v q) = x₀) ↔
            ((fun q ↦ if q ∈ ({q₀} : Finset (Fin m)) then Function.update x₀ q₀ true q else v q) =
              Function.update x₀ q₀ true) := by
          constructor <;> intro heq <;> funext q <;> by_cases hq : q = q₀
          · subst hq; simp
          · have hq1 := congrFun heq q
            simp only [Finset.mem_singleton, hq, ↓reduceIte, Function.update_of_ne hq] at hq1 ⊢
            exact hq1
          · subst hq; simp
          · have hq1 := congrFun heq q
            simp only [Finset.mem_singleton, hq, ↓reduceIte, Function.update_of_ne hq] at hq1 ⊢
            exact hq1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hu),
          ite_eq_left_of_eq_true _ _ (eq_true hu'), ket_apply,
          ket_apply, ket_apply, ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
          ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, one_mul, if_congr hiff rfl rfl]
      · intro w _ hw; split_ifs <;> simp [ket_apply, hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw; split_ifs <;> simp [ket_apply, hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hL : (∑ w : Fin m → Bool, if ∀ q, q ∉ ({q₀} : Finset (Fin m)) → w q = u q then
          (ket x₀).ofLp w *
            star ((ket x₀).ofLp fun q ↦ if q ∈ ({q₀} : Finset (Fin m)) then w q else v q)
          else 0) = 0 := Finset.sum_eq_zero fun w _ ↦ by
        split_ifs with hw
        · have hne : w ≠ x₀ := fun h ↦ hu (h ▸ hw)
          simp [ket_apply, hne]
        · rfl
      have hR : (∑ w : Fin m → Bool, if ∀ q, q ∉ ({q₀} : Finset (Fin m)) → w q = u q then
          (ket (Function.update x₀ q₀ true)).ofLp w *
            star ((ket (Function.update x₀ q₀ true)).ofLp fun q ↦
              if q ∈ ({q₀} : Finset (Fin m)) then w q else v q)
          else 0) = 0 := Finset.sum_eq_zero fun w _ ↦ by
        split_ifs with hw
        · have hne : w ≠ Function.update x₀ q₀ true := fun h ↦ hu fun q hq ↦ by
            have hne' : q ≠ q₀ := by simpa using hq
            have h1 := (h ▸ hw) q hq
            rwa [Function.update_of_ne hne'] at h1
          simp [ket_apply, hne]
        · rfl
      rw [hL, hR]
  have hfinal := reducedEqOff_eval C {q₀} hinit
  rw [h0, h1] at hfinal
  have hsub : Finset.univ.image out ⊆ lightCone C.layers {q₀} := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    by_contra hnT
    have heq := hfinal x₀ x₀
    have hLHS : (∑ w : Fin m → Bool,
        if ∀ q, q ∉ lightCone C.layers {q₀} → w q = x₀ q then
          (ket x₀).ofLp w * star ((ket x₀).ofLp fun q ↦
            if q ∈ lightCone C.layers {q₀} then w q else x₀ q)
        else 0) = 1 := by
      rw [Finset.sum_eq_single x₀]
      · simp [ket_apply]
      · intro w _ hw; split_ifs <;> simp [ket_apply, hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRHS : (∑ w : Fin m → Bool,
        if ∀ q, q ∉ lightCone C.layers {q₀} → w q = x₀ q then
          (ket (fun q ↦ if q = q₀ then true else
            if ∃ i : Fin b, out i = q then !x₀ q else x₀ q)).ofLp w *
            star ((ket (fun q ↦ if q = q₀ then true else
              if ∃ i : Fin b, out i = q then !x₀ q else x₀ q)).ofLp fun q ↦
              if q ∈ lightCone C.layers {q₀} then w q else x₀ q)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hw
      · have hne : w ≠ (fun q ↦ if q = q₀ then true
            else if ∃ i : Fin b, out i = q then !x₀ q else x₀ q) := by
          intro h
          have hwi := hw (out i) hnT
          have hhi := congrFun h (out i)
          have hqne : out i ≠ q₀ := (hdisj i).symm
          have hex : ∃ j : Fin b, out j = out i := ⟨i, rfl⟩
          simp only [hqne, hex, ↓reduceIte] at hhi
          rw [hwi] at hhi
          cases hx : x₀ (out i) <;> simp [hx] at hhi
        rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
      · rfl
    rw [hLHS, hRHS] at heq
    exact one_ne_zero heq
  have hcard : b = (Finset.univ.image out).card := by
    rw [Finset.card_image_of_injective _ hout, Finset.card_fin]
  calc b = (Finset.univ.image out).card := hcard
    _ ≤ (lightCone C.layers {q₀}).card := Finset.card_le_card hsub
    _ ≤ 2 ^ C.depth * ({q₀} : Finset (Fin m)).card := card_lightCone_le C {q₀}
    _ = 2 ^ C.depth := by simp

/-- **Case-1 Disproof of literal Theorem 2, Part 2 (`main.tex:630`)**: The literal depth bound
`O(√(bN) / λ + log² N)` (omitting `+ log b`) is false as stated for every constant `K : ℕ`:
at `n = 1` (`N = 2`), `b = 2 ^ (2 * K + 1)`, `λ = Nat.sqrt (b * 2)`, and `f(x) = (x₀, ..., x₀)`,
we have `√(bN)/λ + n² = 2`, whereas every valid Clifford+T circuit (with arbitrary ancillas)
must have `depth > 2 * K`. -/
theorem theorem2_part2_literal_disproof (K : ℕ) :
    ∃ (n b lam : ℕ) (f : (Fin n → Bool) → (Fin b → Bool)),
      1 ≤ n ∧ 1 ≤ b ∧ 1 ≤ lam ∧ lam ≤ Nat.sqrt (b * 2 ^ n) ∧
      ∀ (dAnc : ℕ) (C : LayeredCircuit (n + b + dAnc)),
        (∀ x : Fin (n + b + dAnc) → Bool,
          C.eval (ket x) = ket (fun w ↦
            if h : n ≤ w.1 ∧ w.1 < n + b then
              x w ^^ f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
            else x w)) →
        K * (Nat.sqrt (b * 2 ^ n) / lam + n ^ 2) < C.depth := by
  have hpow : 1 ≤ 2 ^ (2 * K + 1) := Nat.one_le_pow (2 * K + 1) 2 (by norm_num)
  refine ⟨1, 2 ^ (2 * K + 1), Nat.sqrt (2 ^ (2 * K + 1) * 2 ^ 1),
    fun x _ ↦ x 0, le_rfl, hpow, ?_, le_rfl, ?_⟩
  · rw [Nat.le_sqrt]; omega
  · intro dAnc C hC
    have hlb := lightCone_broadcast_depth_lower_bound C ⟨0, by omega⟩
      (fun i : Fin (2 ^ (2 * K + 1)) ↦ ⟨1 + i.1, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
      (fun _ ↦ false)
      (by rw [hC]; congr 1; funext w; split_ifs <;> simp)
      (by
        rw [hC]; congr 1; funext w
        by_cases h0 : w = ⟨0, by omega⟩
        · subst h0; simp
        · by_cases h1 : 1 ≤ w.1 ∧ w.1 < 1 + 2 ^ (2 * K + 1)
          · have hex : ∃ i : Fin (2 ^ (2 * K + 1)), (⟨1 + i.1, by omega⟩ : Fin _) = w :=
              ⟨⟨w.1 - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
            simp only [h1, Function.update_of_ne h0, h0, ↓reduceIte, hex,
              Bool.false_xor, Bool.not_false]
            simp [Function.update_self]
          · have hn : ¬∃ i : Fin (2 ^ (2 * K + 1)), (⟨1 + i.1, by omega⟩ : Fin _) = w := by
              rintro ⟨i, hi⟩; have := congrArg Fin.val hi; dsimp only at this; omega
            simp only [h1, ↓reduceDIte, Function.update_of_ne h0, h0, ↓reduceIte, hn])
    have hdep : 2 * K + 1 ≤ C.depth :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hlb
    have hpos : 0 < Nat.sqrt (2 ^ (2 * K + 1) * 2 ^ 1) :=
      Nat.sqrt_pos.mpr (by omega)
    rw [Nat.div_self hpos]
    omega

end Papers.arxiv_1812_00954

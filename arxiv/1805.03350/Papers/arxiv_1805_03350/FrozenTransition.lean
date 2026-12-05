module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03350.FrozenState
import Mathlib.Data.List.OfFn

/-!
# Structural Transition of the Frozen Final List Under a Random Swap

This module characterizes `List.ofFn (frozenFinalList s)` via right-to-left insertion
(`insertRight`) and proves the unified 3-case transition theorem (`FrozenTransition`) describing how
a single random adjacent swap in `l'` updates the frozen final list `l̂_t` (Appendix B of
`main.tex`, `arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.insertLeft`, `insertRight`: insertion-sort inner-loop list insertion.
* `Papers.arxiv_1805_03350.FrozenTransition`: unified 3-case relation (`eq`, `forwardHop`,
  `backwardHop`) between `List.ofFn (frozenFinalList s)` and
  `List.ofFn (frozenFinalList (s.randomSwap r))`.

## Main results

* `ofFn_frozenFinalList_eq`: exact fold characterization of `List.ofFn (frozenFinalList s)`.
* `frozenList_randomSwap_transition`: every random adjacent swap transforms
  `List.ofFn (frozenFinalList s)` via `FrozenTransition`.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### List Insertion (`insertRight`) -/

/-- Insert `x` scanning left-to-right past elements of strictly larger `rank`. -/
def insertLeft {α : Type*} (rank : α → ℕ) : List α → α → List α
  | [], x => [x]
  | y :: ys, x => if rank x < rank y then y :: insertLeft rank ys x else x :: y :: ys

/-- Insert `x` into `xs` from the right by swapping `x` leftward past all immediately preceding
elements of strictly larger `rank` (the exact inner loop of insertion sort). -/
def insertRight {α : Type*} (rank : α → ℕ) (xs : List α) (x : α) : List α :=
  (insertLeft rank xs.reverse x).reverse

theorem insertRight_nil {α : Type*} (rank : α → ℕ) (x : α) :
    insertRight rank [] x = [x] := by rfl

theorem insertRight_snoc {α : Type*} (rank : α → ℕ) (xs : List α) (y x : α) :
    insertRight rank (xs ++ [y]) x =
      if rank x < rank y then insertRight rank xs x ++ [y] else xs ++ [y, x] := by
  unfold insertRight
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, insertLeft]
  split_ifs <;> simp

private theorem insertRight_congr {α : Type*} (rank rank' : α → ℕ) (xs : List α) (z : α)
    (hcmp : ∀ y : α, rank z < rank y ↔ rank' z < rank' y) :
    insertRight rank xs z = insertRight rank' xs z := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs y ih =>
    rw [insertRight_snoc, insertRight_snoc]
    by_cases h : rank z < rank y
    · have h' : rank' z < rank' y := (hcmp y).mp h
      simp [h, h', ih]
    · have h' : ¬ (rank' z < rank' y) := fun h'' ↦ h ((hcmp y).mpr h'')
      simp [h, h']

private theorem insertRight_append_of_forall_gt {α : Type*} (rank : α → ℕ) (xs ys : List α) (x : α)
    (hgt : ∀ y ∈ ys, rank x < rank y) :
    insertRight rank (xs ++ ys) x = insertRight rank xs x ++ ys := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc, insertRight_snoc]
    have hy : rank x < rank y := hgt y (by simp)
    simp only [hy, ↓reduceIte]
    rw [ih (fun z hz ↦ hgt z (by simp [hz])), List.append_assoc]

private theorem insertRight_append_of_exists_le {α : Type*} (rank : α → ℕ) (xs ys : List α)
    (x : α) (hex : ∃ y ∈ ys, rank y ≤ rank x) :
    insertRight rank (xs ++ ys) x = xs ++ insertRight rank ys x := by
  induction ys using List.reverseRecOn with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | append_singleton ys y ih =>
    rw [← List.append_assoc, insertRight_snoc, insertRight_snoc]
    by_cases hy : rank x < rank y
    · simp only [hy, ↓reduceIte]
      have hex' : ∃ z ∈ ys, rank z ≤ rank x := by
        rcases hex with ⟨z, hz, hle⟩
        rcases List.mem_append.mp hz with hzs | hzy
        · exact ⟨z, hzs, hle⟩
        · rw [List.mem_singleton] at hzy; subst hzy; omega
      rw [ih hex', List.append_assoc]
    · simp only [hy, ↓reduceIte, List.append_assoc]

private theorem insertRight_mem_iff {α : Type*} (rank : α → ℕ) (xs : List α) (x z : α) :
    z ∈ insertRight rank xs x ↔ z = x ∨ z ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [insertRight_nil]
  | append_singleton xs y ih =>
    rw [insertRight_snoc]
    split_ifs
    · simp only [List.mem_append, ih, List.mem_singleton]; tauto
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

private theorem insertRight_getLast_lt {α : Type*} (rank : α → ℕ) (xs : List α) (x : α)
    (v : ℕ) (hx : rank x < v) (hxs : ∀ h : xs ≠ [], rank (xs.getLast h) < v) :
    ∀ h : insertRight rank xs x ≠ [], rank ((insertRight rank xs x).getLast h) < v := by
  cases xs using List.reverseRecOn with
  | nil => intro _; simp [insertRight_nil, hx]
  | append_singleton xs y =>
    intro hne
    by_cases hlt : rank x < rank y
    · have heq : insertRight rank (xs ++ [y]) x = insertRight rank xs x ++ [y] := by
        rw [insertRight_snoc]; simp [hlt]
      have hlast : (insertRight rank (xs ++ [y]) x).getLast hne = y := by simp [heq]
      rw [hlast]; simpa using hxs (by simp)
    · have heq : insertRight rank (xs ++ [y]) x = xs ++ [y, x] := by
        rw [insertRight_snoc]; simp [hlt]
      have hlast : (insertRight rank (xs ++ [y]) x).getLast hne = x := by simp [heq]
      rw [hlast]; exact hx

private lemma insertRight_nodup {α : Type*} (rank : α → ℕ) {xs : List α} {x : α}
    (hnd : xs.Nodup) (hx : x ∉ xs) : (insertRight rank xs x).Nodup := by
  induction xs using List.reverseRecOn with
  | nil => simp [insertRight_nil]
  | append_singleton xs y ih =>
    rw [insertRight_snoc]
    have hnd_xs : xs.Nodup := (List.nodup_append.mp hnd).1
    have hy_xs : y ∉ xs := fun hm ↦ (List.nodup_append.mp hnd).2.2 y hm y (by simp) rfl
    have hx_xs : x ∉ xs := fun hm ↦ hx (List.mem_append_left _ hm)
    have hxy : x ≠ y := fun h ↦ hx (by subst h; simp)
    split_ifs
    · rw [List.nodup_append]
      refine ⟨ih hnd_xs hx_xs, List.nodup_singleton y, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb; subst hb
      rw [insertRight_mem_iff] at ha
      rcases ha with rfl | hax
      · exact hxy
      · exact fun h ↦ hy_xs (h ▸ hax)
    · rw [List.nodup_append]
      refine ⟨hnd_xs, by simp [Ne.symm hxy], ?_⟩
      intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact fun h ↦ hy_xs (h ▸ ha)
      · exact fun h ↦ hx_xs (h ▸ ha)

/-! ### Exact Fold Representation of `frozenFinalList` -/

private def frozenFold {n : ℕ} (s : InsState n) : List (Fin n) :=
  ((List.ofFn s.l).drop (s.i + 1)).foldl
    (insertRight fun x ↦ (s.l'.symm x).val)
    (insertRight (fun x ↦ (s.l'.symm x).val) ((List.ofFn s.l).take s.j)
      (s.l ⟨s.j, by have := s.hj_le; have := s.hi_lt; omega⟩) ++
      ((List.ofFn s.l).drop (s.j + 1)).take (s.i - s.j))

private lemma take_ofFn_succ {n : ℕ} (f : Fin n → Fin n) {k : ℕ} (hk : k < n) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.length_take, List.length_ofFn] at h1
    by_cases hmk : m < k
    · rw [List.getElem_take, List.getElem_ofFn, List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_ofFn]
    · have hm : m = k := by omega
      subst hm
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_append_right (by simp)]
      simp [show ((List.ofFn f).take m).length = m by simp; omega]

private lemma drop_ofFn_eq_cons {n : ℕ} (f : Fin n → Fin n) {k : ℕ} (hk : k < n) :
    (List.ofFn f).drop k = f ⟨k, hk⟩ :: (List.ofFn f).drop (k + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_cons_succ]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma take_append_drop_take {α : Type*} (L : List α) {a b : ℕ} (hab : a ≤ b) :
    L.take a ++ (L.drop a).take (b - a) = L.take b := by
  have h1 : (L.take b).take a = L.take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  have h2 : (L.take b).drop a = (L.drop a).take (b - a) := List.drop_take
  rw [← h1, ← h2, List.take_append_drop]

private lemma ofFn_mul_adjSwap_pieces {n : ℕ} (l : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    let L := List.ofFn l
    let L' := List.ofFn (l * adjSwap r)
    L'.take r.val = L.take r.val ∧
    L'.drop (r.val + 2) = L.drop (r.val + 2) ∧
    (l * adjSwap r) ⟨r.val, by omega⟩ = l ⟨r.val + 1, by omega⟩ ∧
    (l * adjSwap r) ⟨r.val + 1, by omega⟩ = l ⟨r.val, by omega⟩ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp
    · intro m h1 h2
      simp only [List.length_take, List.length_ofFn] at h1
      rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn,
        Equiv.Perm.mul_apply, InsState.adjSwap_apply_of_ne r (by dsimp; omega) (by dsimp; omega)]
  · apply List.ext_getElem
    · simp
    · intro m h1 h2
      simp only [List.length_drop, List.length_ofFn] at h1
      rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn,
        Equiv.Perm.mul_apply, InsState.adjSwap_apply_of_ne r (by dsimp; omega) (by dsimp; omega)]
  · rw [Equiv.Perm.mul_apply, InsState.adjSwap_apply_left]
  · rw [Equiv.Perm.mul_apply, InsState.adjSwap_apply_right]

private lemma frozenFold_compStep_fixes_two_le {n : ℕ} (s : InsState n)
    (hf : s.compFixesInv = true) (h2 : 2 ≤ s.j) :
    frozenFold s.compStep = frozenFold s := by
  have hi_lt := s.hi_lt
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  set L := List.ofFn s.l
  have htake_j : L.take s.j = L.take (s.j - 1) ++ [s.l ⟨s.j - 1, by omega⟩] := by
    have h := take_ofFn_succ s.l (k := s.j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj_pos] at h
  have hlt : (s.l'.symm (s.l ⟨s.j, by omega⟩)).val <
      (s.l'.symm (s.l ⟨s.j - 1, by omega⟩)).val := by
    have h := (InsState.compFixesInv_eq_true_iff s).mp hf
    simpa [InsState.perm_apply] using h
  rcases InsState.compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', hj'⟩
  let r : Fin (n - 1) := ⟨s.j - 1, by omega⟩
  have hsw : s.compStep.l = s.l * adjSwap r := InsState.compStep_l_of_fixes s hf
  have hp := ofFn_mul_adjSwap_pieces s.l r
  unfold frozenFold
  simp only [InsState.compStep_l']
  rw [htake_j, insertRight_snoc]
  simp only [hlt, ↓reduceIte]
  have hdrop_eq : (List.ofFn s.compStep.l).drop (s.compStep.i + 1) = L.drop (s.i + 1) := by
    rw [hi', hsw]
    have hsub : s.i + 1 = (r.val + 2) + (s.i - s.j) := by dsimp [r]; omega
    rw [hsub, ← List.drop_drop (i := s.i - s.j), hp.2.1, List.drop_drop]
  have htake_eq : (List.ofFn s.compStep.l).take s.compStep.j = L.take (s.j - 1) := by
    rw [hj', hsw]; exact hp.1
  have hact_eq : s.compStep.l ⟨s.compStep.j, by
      have := s.compStep.hj_le; have := s.compStep.hi_lt; omega⟩ =
      s.l ⟨s.j, by omega⟩ := by
    have hfin_eq : (⟨s.compStep.j, by
        have := s.compStep.hj_le; have := s.compStep.hi_lt; omega⟩ : Fin n) =
        ⟨r.val, by omega⟩ := Fin.ext (by dsimp [r]; omega)
    rw [hfin_eq, hsw, hp.2.2.1]
    congr 1; exact Fin.ext (by dsimp [r]; omega)
  have htail_eq : ((List.ofFn s.compStep.l).drop (s.compStep.j + 1)).take
        (s.compStep.i - s.compStep.j) =
      s.l ⟨s.j - 1, by omega⟩ :: (L.drop (s.j + 1)).take (s.i - s.j) := by
    rw [hi', hj', hsw, show s.j - 1 + 1 = s.j by omega]
    rw [drop_ofFn_eq_cons (s.l * adjSwap r) (k := s.j) (by omega)]
    rw [show s.i - (s.j - 1) = (s.i - s.j) + 1 by omega, List.take_succ_cons]
    congr 1
    · have hidx : (⟨s.j, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hidx]; exact hp.2.2.2
    · have h2eq : s.j + 1 = r.val + 2 := by dsimp [r]; omega
      rw [h2eq, hp.2.1]
  rw [hdrop_eq, htake_eq, hact_eq, htail_eq, List.append_assoc]
  rfl

/-- `List.ofFn (frozenFinalList s)` equals the `insertRight`-fold representation. -/
theorem ofFn_frozenFinalList_eq {n : ℕ} (s : InsState n) :
    List.ofFn (frozenFinalList s) =
      ((List.ofFn s.l).drop (s.i + 1)).foldl
        (insertRight fun x ↦ (s.l'.symm x).val)
        (insertRight (fun x ↦ (s.l'.symm x).val) ((List.ofFn s.l).take s.j)
          (s.l ⟨s.j, by have := s.hj_le; have := s.hi_lt; omega⟩) ++
          ((List.ofFn s.l).drop (s.j + 1)).take (s.i - s.j)) := by
  change List.ofFn (frozenFinalList s) = frozenFold s
  have hi_lt := s.hi_lt
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  set L := List.ofFn s.l
  have htake_j : L.take s.j = L.take (s.j - 1) ++ [s.l ⟨s.j - 1, by omega⟩] := by
    have h := take_ofFn_succ s.l (k := s.j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj_pos] at h
  have hcmp_iff : s.compFixesInv = true ↔
      (s.l'.symm (s.l ⟨s.j, by omega⟩)).val < (s.l'.symm (s.l ⟨s.j - 1, by omega⟩)).val := by
    rw [InsState.compFixesInv_eq_true_iff, InsState.perm_apply, InsState.perm_apply]; rfl
  by_cases hfin : s.compFinishesRound = true
  · rw [frozenFinalList_of_finishes hfin]
    have hfin' := (InsState.compFinishesRound_eq_true_iff s).mp hfin
    cases hf : s.compFixesInv
    · have hin : s.i + 1 = n := hfin'.2 hf
      have hl : s.compStep.l = s.l := InsState.compStep_l_of_not_fixes s hf
      have hnot : ¬ ((s.l'.symm (s.l ⟨s.j, by omega⟩)).val <
          (s.l'.symm (s.l ⟨s.j - 1, by omega⟩)).val) := by
        intro hlt; have := hcmp_iff.mpr hlt; rw [hf] at this; exact Bool.noConfusion this
      rw [hl]
      unfold frozenFold
      have hdrop_nil : L.drop (s.i + 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_ofFn]; omega
      rw [hdrop_nil, List.foldl_nil, htake_j, insertRight_snoc]
      simp only [hnot, ↓reduceIte]
      have h1 : L.take (s.j - 1) ++ [s.l ⟨s.j - 1, by omega⟩, s.l ⟨s.j, by omega⟩] =
          L.take (s.j + 1) := by
        rw [take_ofFn_succ s.l (k := s.j) (by omega), htake_j, List.append_assoc]; rfl
      rw [h1]
      have hsub : s.i + 1 - (s.j + 1) = s.i - s.j := by omega
      rw [← hsub, take_append_drop_take L (by omega)]
      rw [List.take_of_length_le (by simp [L]; omega)]
    · rcases hfin'.1 hf with ⟨hj1, hin⟩
      have hlt : (s.l'.symm (s.l ⟨s.j, by omega⟩)).val <
          (s.l'.symm (s.l ⟨s.j - 1, by omega⟩)).val := hcmp_iff.mp hf
      let r : Fin (n - 1) := ⟨0, by omega⟩
      have hsw : s.compStep.l = s.l * adjSwap r := by
        rw [InsState.compStep_l_of_fixes s hf]
        exact congrArg (s.l * adjSwap ·) (Fin.ext (by dsimp [r]; omega))
      have hp := ofFn_mul_adjSwap_pieces s.l r
      unfold frozenFold
      have hdrop_nil : L.drop (s.i + 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_ofFn]; omega
      rw [hdrop_nil, List.foldl_nil, htake_j, insertRight_snoc]
      simp only [hlt, ↓reduceIte]
      have htake0 : L.take (s.j - 1) = [] := by rw [hj1]; simp
      rw [htake0, insertRight_nil]
      have htail : (L.drop (s.j + 1)).take (s.i - s.j) = L.drop 2 := by
        have hlen : (L.drop 2).length ≤ s.i - s.j := by simp [L]; omega
        rw [show s.j + 1 = 2 by omega, List.take_of_length_le hlen]
      rw [htail, hsw]
      have h0 := drop_ofFn_eq_cons (s.l * adjSwap r) (k := 0) (by omega)
      have h1 := drop_ofFn_eq_cons (s.l * adjSwap r) (k := 1) (by omega)
      rw [List.drop_zero] at h0
      have hL' : List.ofFn (s.l * adjSwap r) =
          (s.l * adjSwap r) ⟨0, by omega⟩ ::
          (s.l * adjSwap r) ⟨1, by omega⟩ ::
          (List.ofFn (s.l * adjSwap r)).drop 2 := by
        conv_lhs => rw [h0, h1]
      rw [hL', hp.2.1, hp.2.2.1, hp.2.2.2]
      have hs0 : (⟨s.j - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hs1 : (⟨s.j, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hs0, hs1]; rfl
  · have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
    have ih := ofFn_frozenFinalList_eq s.compStep
    rw [frozenFinalList_compStep_of_not_finishes hnf] at ih
    rw [ih]
    have hnf' := (InsState.compFinishesRound_eq_false_iff s).mp hnf
    change frozenFold s.compStep = frozenFold s
    rcases hnf' with ⟨hf, h2 | hnext⟩ | ⟨hf, hnext⟩
    · exact frozenFold_compStep_fixes_two_le s hf h2
    · by_cases h2 : 2 ≤ s.j
      · exact frozenFold_compStep_fixes_two_le s hf h2
      · have hj1 : s.j = 1 := by omega
        have hlt : (s.l'.symm (s.l ⟨s.j, by omega⟩)).val <
            (s.l'.symm (s.l ⟨s.j - 1, by omega⟩)).val := hcmp_iff.mp hf
        rcases InsState.compStep_ij_of_fixes_one_lt s hf hj1 hnext with ⟨hi', hj'⟩
        let r : Fin (n - 1) := ⟨0, by omega⟩
        have hsw : s.compStep.l = s.l * adjSwap r := by
          rw [InsState.compStep_l_of_fixes s hf]
          exact congrArg (s.l * adjSwap ·) (Fin.ext (by dsimp [r]; omega))
        have hp := ofFn_mul_adjSwap_pieces s.l r
        unfold frozenFold
        simp only [InsState.compStep_l']
        rw [htake_j, insertRight_snoc]
        simp only [hlt, ↓reduceIte]
        have htake0 : L.take (s.j - 1) = [] := by rw [hj1]; simp
        rw [htake0, insertRight_nil]
        rw [drop_ofFn_eq_cons s.l (k := s.i + 1) hnext, List.foldl_cons]
        have hdrop_eq : (List.ofFn s.compStep.l).drop (s.compStep.i + 1) = L.drop (s.i + 2) := by
          rw [hi', hsw]
          have hsub : s.i + 1 + 1 = (r.val + 2) + s.i := by dsimp [r]; omega
          rw [hsub, ← List.drop_drop (i := s.i), hp.2.1, List.drop_drop]
        have htail_nil : ((List.ofFn s.compStep.l).drop (s.compStep.j + 1)).take
            (s.compStep.i - s.compStep.j) = [] := by
          rw [hi', hj', Nat.sub_self, List.take_zero]
        have hact_eq : s.compStep.l ⟨s.compStep.j, by
            have := s.compStep.hj_le; have := s.compStep.hi_lt; omega⟩ =
            s.l ⟨s.i + 1, hnext⟩ := by
          have hidx : (⟨s.compStep.j, by
              have := s.compStep.hj_le; have := s.compStep.hi_lt; omega⟩ : Fin n) =
              ⟨s.i + 1, hnext⟩ := Fin.ext (by omega)
          rw [hidx, hsw, Equiv.Perm.mul_apply,
            InsState.adjSwap_apply_of_ne r (by dsimp [r]; omega) (by dsimp [r]; omega)]
        have hinit_eq : (List.ofFn s.compStep.l).take s.compStep.j =
            [s.l ⟨s.j, by omega⟩] ++ [s.l ⟨s.j - 1, by omega⟩] ++
              (L.drop (s.j + 1)).take (s.i - s.j) := by
          rw [hj', hsw]
          have h0 := drop_ofFn_eq_cons (s.l * adjSwap r) (k := 0) (by omega)
          have h1 := drop_ofFn_eq_cons (s.l * adjSwap r) (k := 1) (by omega)
          rw [List.drop_zero] at h0
          have hL' : List.ofFn (s.l * adjSwap r) =
              s.l ⟨1, by omega⟩ :: s.l ⟨0, by omega⟩ :: L.drop 2 := by
            rw [h0, h1, hp.2.1, hp.2.2.1, hp.2.2.2]
          rw [hL', show s.i + 1 = (s.i - s.j) + 2 by omega, List.take_succ_cons,
            List.take_succ_cons, show s.j + 1 = 2 by omega]
          have hs0 : (⟨s.j - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          have hs1 : (⟨s.j, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hs0, hs1]; rfl
        rw [hdrop_eq, htail_nil, List.append_nil, hact_eq, hinit_eq]
    · have hnot : ¬ ((s.l'.symm (s.l ⟨s.j, by omega⟩)).val <
          (s.l'.symm (s.l ⟨s.j - 1, by omega⟩)).val) := by
        intro hlt; have := hcmp_iff.mpr hlt; rw [hf] at this; exact Bool.noConfusion this
      have hl : s.compStep.l = s.l := InsState.compStep_l_of_not_fixes s hf
      rcases InsState.compStep_ij_of_not_fixes_lt s hf hnext with ⟨hi', hj'⟩
      unfold frozenFold
      simp only [InsState.compStep_l']
      rw [htake_j, insertRight_snoc]
      simp only [hnot, ↓reduceIte]
      rw [hl, drop_ofFn_eq_cons s.l (k := s.i + 1) hnext, List.foldl_cons]
      have h1 : L.take (s.j - 1) ++ [s.l ⟨s.j - 1, by omega⟩, s.l ⟨s.j, by omega⟩] =
          L.take (s.j + 1) := by
        rw [take_ofFn_succ s.l (k := s.j) (by omega), htake_j, List.append_assoc]; rfl
      rw [h1]
      have hsub : s.i + 1 - (s.j + 1) = s.i - s.j := by omega
      rw [← hsub, take_append_drop_take L (by omega)]
      have hact : s.l ⟨s.compStep.j, by
          have := s.compStep.hj_le; have := s.compStep.hi_lt; omega⟩ =
          s.l ⟨s.i + 1, hnext⟩ := congrArg s.l (Fin.ext hj')
      rw [hact]
      simp only [hi', hj', Nat.sub_self, List.take_zero, List.append_nil, L]
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

/-! ### Unified 3-Case `FrozenTransition` Theorem -/

/-- Unified 3-case structural relation between `List.ofFn (frozenFinalList s)` and
`List.ofFn (frozenFinalList (s.randomSwap r))`, where `u = s.l' r` (rank `v → v + 1`) and
`w = s.l' (r + 1)` (rank `v + 1 → v`). -/
inductive FrozenTransition {n : ℕ} (rank : Fin n → ℕ) (v : ℕ) (u w : Fin n) :
    List (Fin n) → List (Fin n) → Prop
  | eq (L : List (Fin n)) : FrozenTransition rank v u w L L
  | forwardHop (pre B suf : List (Fin n))
      (hB : ∀ x ∈ B, v + 2 ≤ rank x)
      (hpre : ∀ h : pre ≠ [], rank (pre.getLast h) < v) :
      FrozenTransition rank v u w (pre ++ [u] ++ B ++ [w] ++ suf) (pre ++ B ++ [w, u] ++ suf)
  | backwardHop (pre B suf : List (Fin n))
      (hB : ∀ x ∈ B, v + 2 ≤ rank x)
      (hpre : ∀ h : pre ≠ [], rank (pre.getLast h) < v) :
      FrozenTransition rank v u w (pre ++ B ++ [u, w] ++ suf) (pre ++ [w] ++ B ++ [u] ++ suf)

private lemma split_rightmost_lt {α : Type*} (rank : α → ℕ) (v : ℕ) (xs : List α) :
    ∃ pre tail : List α, xs = pre ++ tail ∧
      (∀ x ∈ tail, v ≤ rank x) ∧
      (∀ h : pre ≠ [], rank (pre.getLast h) < v) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, fun h ↦ absurd rfl h⟩
  | append_singleton xs y ih =>
    by_cases hy : rank y < v
    · exact ⟨xs ++ [y], [], by simp, by simp, fun _ ↦ by simpa using hy⟩
    · rcases ih with ⟨pre, tail, heq, htail, hpre⟩
      refine ⟨pre, tail ++ [y], by rw [heq, List.append_assoc], ?_, hpre⟩
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact htail z hz1
      · rw [List.mem_singleton] at hz2; subst hz2; omega

private lemma frozenTransition_insertRight {n : ℕ} (rank rank' : Fin n → ℕ) (v : ℕ)
    (u w : Fin n)
    (hrank_inj : Function.Injective rank)
    (hu : rank u = v) (hw : rank w = v + 1)
    (hu' : rank' u = v + 1) (hw' : rank' w = v)
    (hother : ∀ x, x ≠ u → x ≠ w → rank' x = rank x)
    {L L' : List (Fin n)} (htr : FrozenTransition rank v u w L L')
    {z : Fin n} (hz : z ∉ L) (hnd : L.Nodup) :
    FrozenTransition rank v u w (insertRight rank L z) (insertRight rank' L' z) := by
  have hrank_other : ∀ x, x ≠ u → x ≠ w → rank x ≠ v ∧ rank x ≠ v + 1 := by
    intro x hxu hxw
    exact ⟨fun h ↦ hxu (hrank_inj (h.trans hu.symm)),
           fun h ↦ hxw (hrank_inj (h.trans hw.symm))⟩
  have hcmp_other : ∀ {z : Fin n}, z ≠ u → z ≠ w → ∀ y : Fin n,
      rank z < rank y ↔ rank' z < rank' y := by
    intro z hzu hzw y
    have hz_ne := hrank_other z hzu hzw
    have hz' : rank' z = rank z := hother z hzu hzw
    by_cases hyu : y = u
    · subst hyu; omega
    · by_cases hyw : y = w
      · subst hyw; omega
      · rw [hother y hyu hyw, hz']
  cases htr with
  | eq L =>
    by_cases hzu : z = u
    · subst z
      obtain ⟨pre, tail, heq, htail, hpre⟩ := split_rightmost_lt rank v L
      have hnd_tail : tail.Nodup := by
        rw [heq] at hnd; exact (List.nodup_append.mp hnd).2.1
      have hu_not_tail : u ∉ tail := fun hm ↦ hz (heq ▸ List.mem_append_right pre hm)
      by_cases hw_mem : w ∈ tail
      · obtain ⟨B₁, B₂, htail_eq⟩ := List.append_of_mem hw_mem
        have hB₁₂ : ∀ x ∈ B₁ ++ B₂, v + 2 ≤ rank x := by
          intro x hx
          have hxt : x ∈ tail := by
            rw [htail_eq]
            rcases List.mem_append.mp hx with h1 | h2
            · simp [h1]
            · simp [h2]
          have hge := htail x hxt
          have hxu : x ≠ u := fun h ↦ hu_not_tail (h ▸ hxt)
          have hxw : x ≠ w := by
            rw [htail_eq] at hnd_tail
            intro h; subst h
            rcases List.mem_append.mp hx with h1 | h2
            · exact (List.nodup_append.mp hnd_tail).2.2 x h1 x (by simp) rfl
            · exact (List.nodup_cons.mp (List.nodup_append.mp hnd_tail).2.1).1 h2
          have hne := hrank_other x hxu hxw
          omega
        have hB₁ : ∀ x ∈ B₁, v + 2 ≤ rank x := fun x hx ↦ hB₁₂ x (List.mem_append_left _ hx)
        have hB₂ : ∀ x ∈ B₂, v + 2 ≤ rank x := fun x hx ↦ hB₁₂ x (List.mem_append_right _ hx)
        have hgt_tail : ∀ x ∈ tail, rank u < rank x := by
          intro x hx
          have hge := htail x hx
          have hxu : x ≠ u := fun h ↦ hu_not_tail (h ▸ hx)
          have : rank x ≠ v := fun h ↦ hxu (hrank_inj (h.trans hu.symm))
          omega
        have hins1 : insertRight rank L u = pre ++ [u] ++ B₁ ++ [w] ++ B₂ := by
          rw [heq, insertRight_append_of_forall_gt rank pre tail u hgt_tail]
          have hpre_ins : insertRight rank pre u = pre ++ [u] := by
            cases pre using List.reverseRecOn with
            | nil => simp [insertRight_nil]
            | append_singleton p y =>
              rw [insertRight_snoc]
              have hy : rank y < v := by simpa using hpre (by simp)
              have hnot : ¬ (rank u < rank y) := by omega
              simp [hnot]
          rw [hpre_ins, htail_eq]; simp [List.append_assoc]
        have hins2 : insertRight rank' L u = pre ++ B₁ ++ [w, u] ++ B₂ := by
          rw [heq, htail_eq]
          have hgt_B₂ : ∀ x ∈ B₂, rank' u < rank' x := by
            intro x hx
            have hge := hB₂ x hx
            have hxu : x ≠ u := fun h ↦ by rw [h] at hge; omega
            have hxw : x ≠ w := fun h ↦ by rw [h] at hge; omega
            rw [hother x hxu hxw]; omega
          have hrew : pre ++ (B₁ ++ w :: B₂) = (pre ++ B₁ ++ [w]) ++ B₂ := by
            simp [List.append_assoc]
          rw [hrew, insertRight_append_of_forall_gt rank' _ B₂ u hgt_B₂, insertRight_snoc]
          have hnot : ¬ (rank' u < rank' w) := by omega
          simp [hnot, List.append_assoc]
        rw [hins1, hins2]
        exact FrozenTransition.forwardHop pre B₁ B₂ hB₁ hpre
      · have htail_ge2 : ∀ x ∈ tail, v + 2 ≤ rank x := by
          intro x hx
          have hge := htail x hx
          have hxu : x ≠ u := fun h ↦ hu_not_tail (h ▸ hx)
          have hxw : x ≠ w := fun h ↦ hw_mem (h ▸ hx)
          have hne := hrank_other x hxu hxw
          omega
        have hgt1 : ∀ x ∈ tail, rank u < rank x := fun x hx ↦ by have := htail_ge2 x hx; omega
        have hgt2 : ∀ x ∈ tail, rank' u < rank' x := fun x hx ↦ by
          have hge := htail_ge2 x hx
          have hxu : x ≠ u := fun h ↦ by rw [h] at hge; omega
          have hxw : x ≠ w := fun h ↦ by rw [h] at hge; omega
          rw [hother x hxu hxw]; omega
        have heq_ins : insertRight rank L u = insertRight rank' L u := by
          rw [heq, insertRight_append_of_forall_gt rank pre tail u hgt1,
            insertRight_append_of_forall_gt rank' pre tail u hgt2]
          congr 1
          cases pre using List.reverseRecOn with
          | nil => rfl
          | append_singleton p y =>
            rw [insertRight_snoc, insertRight_snoc]
            have hy : rank y < v := by simpa using hpre (by simp)
            have hyu : y ≠ u := fun h ↦ by rw [h] at hy; omega
            have hyw : y ≠ w := fun h ↦ by rw [h] at hy; omega
            have hy' : rank' y = rank y := hother y hyu hyw
            have hn1 : ¬ (rank u < rank y) := by omega
            have hn2 : ¬ (rank' u < rank' y) := by omega
            simp [hn1, hn2]
        rw [heq_ins]; exact FrozenTransition.eq _
    · by_cases hzw : z = w
      · subst z
        obtain ⟨pre, tail, heq, htail, hpre⟩ := split_rightmost_lt rank v L
        have hnd_tail : tail.Nodup := by
          rw [heq] at hnd; exact (List.nodup_append.mp hnd).2.1
        have hw_not_tail : w ∉ tail := fun hm ↦ hz (heq ▸ List.mem_append_right pre hm)
        by_cases hu_mem : u ∈ tail
        · obtain ⟨B₁, B₂, htail_eq⟩ := List.append_of_mem hu_mem
          have hB₁₂ : ∀ x ∈ B₁ ++ B₂, v + 2 ≤ rank x := by
            intro x hx
            have hxt : x ∈ tail := by
              rw [htail_eq]
              rcases List.mem_append.mp hx with h1 | h2
              · simp [h1]
              · simp [h2]
            have hge := htail x hxt
            have hxw : x ≠ w := fun h ↦ hw_not_tail (h ▸ hxt)
            have hxu : x ≠ u := by
              rw [htail_eq] at hnd_tail
              intro h; subst h
              rcases List.mem_append.mp hx with h1 | h2
              · exact (List.nodup_append.mp hnd_tail).2.2 x h1 x (by simp) rfl
              · exact (List.nodup_cons.mp (List.nodup_append.mp hnd_tail).2.1).1 h2
            have hne := hrank_other x hxu hxw
            omega
          have hB₁ : ∀ x ∈ B₁, v + 2 ≤ rank x := fun x hx ↦ hB₁₂ x (List.mem_append_left _ hx)
          have hB₂ : ∀ x ∈ B₂, v + 2 ≤ rank x := fun x hx ↦ hB₁₂ x (List.mem_append_right _ hx)
          have hins1 : insertRight rank L w = pre ++ B₁ ++ [u, w] ++ B₂ := by
            rw [heq, htail_eq]
            have hgt_B₂ : ∀ x ∈ B₂, rank w < rank x := fun x hx ↦ by have := hB₂ x hx; omega
            have hrew : pre ++ (B₁ ++ u :: B₂) = (pre ++ B₁ ++ [u]) ++ B₂ := by
              simp [List.append_assoc]
            rw [hrew, insertRight_append_of_forall_gt rank _ B₂ w hgt_B₂, insertRight_snoc]
            have hnot : ¬ (rank w < rank u) := by omega
            simp [hnot, List.append_assoc]
          have hins2 : insertRight rank' L w = pre ++ [w] ++ B₁ ++ [u] ++ B₂ := by
            have hgt_tail' : ∀ x ∈ tail, rank' w < rank' x := by
              intro x hx
              have hge := htail x hx
              have hxw : x ≠ w := fun h ↦ hw_not_tail (h ▸ hx)
              by_cases hxu : x = u
              · subst hxu; omega
              · rw [hother x hxu hxw]
                have hne := hrank_other x hxu hxw
                omega
            rw [heq, insertRight_append_of_forall_gt rank' pre tail w hgt_tail']
            have hpre_ins : insertRight rank' pre w = pre ++ [w] := by
              cases pre using List.reverseRecOn with
              | nil => simp [insertRight_nil]
              | append_singleton p y =>
                rw [insertRight_snoc]
                have hy : rank y < v := by simpa using hpre (by simp)
                have hyu : y ≠ u := fun h ↦ by rw [h] at hy; omega
                have hyw : y ≠ w := fun h ↦ by rw [h] at hy; omega
                have hy' : rank' y = rank y := hother y hyu hyw
                have hnot : ¬ (rank' w < rank' y) := by omega
                simp [hnot]
            rw [hpre_ins, htail_eq]; simp [List.append_assoc]
          rw [hins1, hins2]
          exact FrozenTransition.backwardHop pre B₁ B₂ hB₁ hpre
        · have htail_ge2 : ∀ x ∈ tail, v + 2 ≤ rank x := by
            intro x hx
            have hge := htail x hx
            have hxu : x ≠ u := fun h ↦ hu_mem (h ▸ hx)
            have hxw : x ≠ w := fun h ↦ hw_not_tail (h ▸ hx)
            have hne := hrank_other x hxu hxw
            omega
          have hgt1 : ∀ x ∈ tail, rank w < rank x := fun x hx ↦ by have := htail_ge2 x hx; omega
          have hgt2 : ∀ x ∈ tail, rank' w < rank' x := fun x hx ↦ by
            have hge := htail_ge2 x hx
            have hxu : x ≠ u := fun h ↦ by rw [h] at hge; omega
            have hxw : x ≠ w := fun h ↦ by rw [h] at hge; omega
            rw [hother x hxu hxw]; omega
          have heq_ins : insertRight rank L w = insertRight rank' L w := by
            rw [heq, insertRight_append_of_forall_gt rank pre tail w hgt1,
              insertRight_append_of_forall_gt rank' pre tail w hgt2]
            congr 1
            cases pre using List.reverseRecOn with
            | nil => rfl
            | append_singleton p y =>
              rw [insertRight_snoc, insertRight_snoc]
              have hy : rank y < v := by simpa using hpre (by simp)
              have hyu : y ≠ u := fun h ↦ by rw [h] at hy; omega
              have hyw : y ≠ w := fun h ↦ by rw [h] at hy; omega
              have hy' : rank' y = rank y := hother y hyu hyw
              have hn1 : ¬ (rank w < rank y) := by omega
              have hn2 : ¬ (rank' w < rank' y) := by omega
              simp [hn1, hn2]
          rw [heq_ins]; exact FrozenTransition.eq _
      · rw [insertRight_congr rank rank' L z (hcmp_other hzu hzw)]
        exact FrozenTransition.eq _
  | forwardHop pre B suf hB hpre =>
    have hzu : z ≠ u := fun h ↦ hz (by subst h; simp)
    have hzw : z ≠ w := fun h ↦ hz (by subst h; simp)
    have hz_ne := hrank_other z hzu hzw
    have hz' : rank' z = rank z := hother z hzu hzw
    have hcmp := hcmp_other hzu hzw
    by_cases hsuf : ∃ y ∈ suf, rank y ≤ rank z
    · have hsuf' : ∃ y ∈ suf, rank' y ≤ rank' z := by
        rcases hsuf with ⟨y, hy, hle⟩
        refine ⟨y, hy, ?_⟩
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hle ((hcmp y).mpr hgt)
      rw [insertRight_append_of_exists_le rank _ suf z hsuf,
        insertRight_append_of_exists_le rank' _ suf z hsuf',
        ← insertRight_congr rank rank' suf z hcmp]
      exact FrozenTransition.forwardHop pre B (insertRight rank suf z) hB hpre
    · push Not at hsuf
      have hsuf' : ∀ y ∈ suf, rank' z < rank' y := fun y hy ↦ (hcmp y).mp (hsuf y hy)
      rw [insertRight_append_of_forall_gt rank _ suf z hsuf,
        insertRight_append_of_forall_gt rank' _ suf z hsuf']
      by_cases hzv : v + 2 ≤ rank z
      · have h1 : insertRight rank (pre ++ [u] ++ B ++ [w]) z =
            pre ++ [u] ++ B ++ [w] ++ [z] := by
          rw [insertRight_snoc]
          have hnot : ¬ (rank z < rank w) := by omega
          simp [hnot, List.append_assoc]
        have h2 : insertRight rank' (pre ++ B ++ [w, u]) z =
            pre ++ B ++ [w, u] ++ [z] := by
          have : pre ++ B ++ [w, u] = (pre ++ B ++ [w]) ++ [u] := by simp [List.append_assoc]
          rw [this, insertRight_snoc]
          have hnot : ¬ (rank' z < rank' u) := by omega
          simp [hnot, List.append_assoc]
        rw [h1, h2]
        simpa [List.append_assoc] using
          FrozenTransition.forwardHop pre B (z :: suf) hB hpre
      · have hzv_lt : rank z < v := by omega
        have hskip1 : ∀ y ∈ ([u] ++ B ++ [w] : List (Fin n)), rank z < rank y := by
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with (rfl | hyB) | rfl
          · omega
          · have := hB y hyB; omega
          · omega
        have hskip2 : ∀ y ∈ (B ++ [w, u] : List (Fin n)), rank' z < rank' y := by
          intro y hy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hyB | rfl | rfl
          · have hge := hB y hyB
            have hyu : y ≠ u := fun h ↦ by rw [h] at hge; omega
            have hyw : y ≠ w := fun h ↦ by rw [h] at hge; omega
            rw [hother y hyu hyw]; omega
          · omega
          · omega
        have hrew1 : pre ++ [u] ++ B ++ [w] = pre ++ ([u] ++ B ++ [w]) := by
          simp [List.append_assoc]
        have hrew2 : pre ++ B ++ [w, u] = pre ++ (B ++ [w, u]) := by
          simp [List.append_assoc]
        rw [hrew1, insertRight_append_of_forall_gt rank pre _ z hskip1,
          hrew2, insertRight_append_of_forall_gt rank' pre _ z hskip2,
          ← insertRight_congr rank rank' pre z hcmp]
        have hpre' := insertRight_getLast_lt rank pre z v hzv_lt hpre
        simpa [List.append_assoc] using
          FrozenTransition.forwardHop (insertRight rank pre z) B suf hB hpre'
  | backwardHop pre B suf hB hpre =>
    have hzu : z ≠ u := fun h ↦ hz (by subst h; simp)
    have hzw : z ≠ w := fun h ↦ hz (by subst h; simp)
    have hz_ne := hrank_other z hzu hzw
    have hz' : rank' z = rank z := hother z hzu hzw
    have hcmp := hcmp_other hzu hzw
    by_cases hsuf : ∃ y ∈ suf, rank y ≤ rank z
    · have hsuf' : ∃ y ∈ suf, rank' y ≤ rank' z := by
        rcases hsuf with ⟨y, hy, hle⟩
        refine ⟨y, hy, ?_⟩
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hle ((hcmp y).mpr hgt)
      rw [insertRight_append_of_exists_le rank _ suf z hsuf,
        insertRight_append_of_exists_le rank' _ suf z hsuf',
        ← insertRight_congr rank rank' suf z hcmp]
      exact FrozenTransition.backwardHop pre B (insertRight rank suf z) hB hpre
    · push Not at hsuf
      have hsuf' : ∀ y ∈ suf, rank' z < rank' y := fun y hy ↦ (hcmp y).mp (hsuf y hy)
      rw [insertRight_append_of_forall_gt rank _ suf z hsuf,
        insertRight_append_of_forall_gt rank' _ suf z hsuf']
      by_cases hzv : v + 2 ≤ rank z
      · have h1 : insertRight rank (pre ++ B ++ [u, w]) z =
            pre ++ B ++ [u, w] ++ [z] := by
          have : pre ++ B ++ [u, w] = (pre ++ B ++ [u]) ++ [w] := by simp [List.append_assoc]
          rw [this, insertRight_snoc]
          have hnot : ¬ (rank z < rank w) := by omega
          simp [hnot, List.append_assoc]
        have h2 : insertRight rank' (pre ++ [w] ++ B ++ [u]) z =
            pre ++ [w] ++ B ++ [u] ++ [z] := by
          rw [insertRight_snoc]
          have hnot : ¬ (rank' z < rank' u) := by omega
          simp [hnot, List.append_assoc]
        rw [h1, h2]
        simpa [List.append_assoc] using
          FrozenTransition.backwardHop pre B (z :: suf) hB hpre
      · have hzv_lt : rank z < v := by omega
        have hskip1 : ∀ y ∈ (B ++ [u, w] : List (Fin n)), rank z < rank y := by
          intro y hy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hyB | rfl | rfl
          · have := hB y hyB; omega
          · omega
          · omega
        have hskip2 : ∀ y ∈ ([w] ++ B ++ [u] : List (Fin n)), rank' z < rank' y := by
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with (rfl | hyB) | rfl
          · omega
          · have hge := hB y hyB
            have hyu : y ≠ u := fun h ↦ by rw [h] at hge; omega
            have hyw : y ≠ w := fun h ↦ by rw [h] at hge; omega
            rw [hother y hyu hyw]; omega
          · omega
        have hrew1 : pre ++ B ++ [u, w] = pre ++ (B ++ [u, w]) := by simp [List.append_assoc]
        have hrew2 : pre ++ [w] ++ B ++ [u] = pre ++ ([w] ++ B ++ [u]) := by
          simp [List.append_assoc]
        rw [hrew1, insertRight_append_of_forall_gt rank pre _ z hskip1,
          hrew2, insertRight_append_of_forall_gt rank' pre _ z hskip2,
          ← insertRight_congr rank rank' pre z hcmp]
        have hpre' := insertRight_getLast_lt rank pre z v hzv_lt hpre
        simpa [List.append_assoc] using
          FrozenTransition.backwardHop (insertRight rank pre z) B suf hB hpre'

private lemma frozenTransition_append_right {n : ℕ} (rank : Fin n → ℕ) (v : ℕ) (u w : Fin n)
    {L L' : List (Fin n)} (htr : FrozenTransition rank v u w L L') (tail : List (Fin n)) :
    FrozenTransition rank v u w (L ++ tail) (L' ++ tail) := by
  cases htr with
  | eq L => exact FrozenTransition.eq _
  | forwardHop pre B suf hB hpre =>
    simpa [List.append_assoc] using FrozenTransition.forwardHop pre B (suf ++ tail) hB hpre
  | backwardHop pre B suf hB hpre =>
    simpa [List.append_assoc] using FrozenTransition.backwardHop pre B (suf ++ tail) hB hpre

/-- Main structural transition theorem for the frozen final list under `s.randomSwap r`:
every random adjacent swap `r` transforms `List.ofFn (frozenFinalList s)` into
`List.ofFn (frozenFinalList (s.randomSwap r))` via `FrozenTransition` (`eq`, `forwardHop`, or
`backwardHop`). -/
theorem frozenList_randomSwap_transition {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    let rank : Fin n → ℕ := fun x ↦ (s.l'.symm x).val
    let u := s.l' ⟨r.val, by omega⟩
    let w := s.l' ⟨r.val + 1, by omega⟩
    FrozenTransition rank r.val u w
      (List.ofFn (frozenFinalList s))
      (List.ofFn (frozenFinalList (s.randomSwap r))) := by
  intro rank u w
  rw [ofFn_frozenFinalList_eq s, ofFn_frozenFinalList_eq (s.randomSwap r)]
  simp only [InsState.randomSwap_l, InsState.randomSwap_i, InsState.randomSwap_j,
    InsState.randomSwap_l']
  let rank' : Fin n → ℕ := fun x ↦ ((s.l' * adjSwap r).symm x).val
  have hrank'_eq : ∀ x : Fin n, rank' x = (adjSwap r (s.l'.symm x)).val := fun x ↦
    congrArg Fin.val (mul_adjSwap_symm_apply s.l' r x)
  have hrank_inj : Function.Injective rank := fun x y h ↦ s.l'.symm.injective (Fin.ext h)
  have hu : rank u = r.val := by simp [rank, u]
  have hw : rank w = r.val + 1 := by simp [rank, w]
  have hu' : rank' u = r.val + 1 := by
    rw [hrank'_eq]; simp [u, InsState.adjSwap_apply_left]
  have hw' : rank' w = r.val := by
    rw [hrank'_eq]; simp [w, InsState.adjSwap_apply_right]
  have hother : ∀ x, x ≠ u → x ≠ w → rank' x = rank x := by
    intro x hxu hxw
    rw [hrank'_eq]
    have h1 : (s.l'.symm x).val ≠ r.val := fun hv ↦ hxu (by
      have : s.l'.symm x = ⟨r.val, by omega⟩ := Fin.ext hv
      simpa [u] using congrArg s.l' this)
    have h2 : (s.l'.symm x).val ≠ r.val + 1 := fun hv ↦ hxw (by
      have : s.l'.symm x = ⟨r.val + 1, by omega⟩ := Fin.ext hv
      simpa [w] using congrArg s.l' this)
    rw [InsState.adjSwap_apply_of_ne r h1 h2]
  have hi_lt := s.hi_lt
  have hj_le := s.hj_le
  set L := List.ofFn s.l
  have hL_nd : L.Nodup := List.nodup_ofFn.mpr s.l.injective
  set semiInit := L.take s.j
  set active := s.l ⟨s.j, by omega⟩
  set semiTail := (L.drop (s.j + 1)).take (s.i - s.j)
  set unsorted := L.drop (s.i + 1)
  have hdecomp : L = semiInit ++ [active] ++ semiTail ++ unsorted := by
    have h1 : L.take (s.j + 1) = semiInit ++ [active] :=
      take_ofFn_succ s.l (k := s.j) (by omega)
    have h2 : L.take (s.i + 1) = semiInit ++ [active] ++ semiTail := by
      have hsub : s.i + 1 - (s.j + 1) = s.i - s.j := by omega
      dsimp only [semiTail]
      rw [← h1, ← hsub, take_append_drop_take L (by omega)]
    rw [← h2, List.take_append_drop]
  have hnd_all : (semiInit ++ [active] ++ semiTail ++ unsorted).Nodup := hdecomp ▸ hL_nd
  have hnd_init : semiInit.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1
  have hact_not_init : active ∉ semiInit := fun hm ↦
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).2.2
      active hm active (by simp) rfl
  have htr0 : FrozenTransition rank r.val u w
      (insertRight rank semiInit active ++ semiTail)
      (insertRight rank' semiInit active ++ semiTail) :=
    frozenTransition_append_right rank r.val u w
      (frozenTransition_insertRight rank rank' r.val u w hrank_inj hu hw hu' hw' hother
        (FrozenTransition.eq semiInit) hact_not_init hnd_init)
      semiTail
  have hnd0 : (insertRight rank semiInit active ++ semiTail).Nodup := by
    rw [List.nodup_append]
    have hnd_tail : semiTail.Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
    refine ⟨insertRight_nodup rank hnd_init hact_not_init, hnd_tail, ?_⟩
    intro a ha b hb
    rw [insertRight_mem_iff] at ha
    have ha' : a ∈ semiInit ++ [active] := by
      rcases ha with rfl | ha1
      · simp
      · simp [ha1]
    exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 a ha' b hb
  have hdisj0 : ∀ z ∈ unsorted, z ∉ insertRight rank semiInit active ++ semiTail := by
    intro z hzu hm
    have hz_left : z ∈ semiInit ++ [active] ++ semiTail := by
      rcases List.mem_append.mp hm with h1 | h2
      · rw [insertRight_mem_iff] at h1
        rcases h1 with rfl | h1'
        · simp
        · simp [h1']
      · simp [h2]
    exact (List.nodup_append.mp hnd_all).2.2 z hz_left z hzu rfl
  have hnd_uns : unsorted.Nodup := (List.nodup_append.mp hnd_all).2.1
  suffices hfold : ∀ (us cur cur' : List (Fin n)),
      FrozenTransition rank r.val u w cur cur' →
      cur.Nodup → us.Nodup → (∀ z ∈ us, z ∉ cur) →
      FrozenTransition rank r.val u w
        (us.foldl (insertRight rank) cur) (us.foldl (insertRight rank') cur') by
    exact hfold unsorted _ _ htr0 hnd0 hnd_uns hdisj0
  intro us
  induction us with
  | nil => intro cur cur' htr _ _ _; exact htr
  | cons z zs ih =>
    intro cur cur' htr hnd_cur hnd_zs hdisj
    simp only [List.foldl_cons]
    have hz_not : z ∉ cur := hdisj z (by simp)
    have htr' := frozenTransition_insertRight rank rank' r.val u w hrank_inj hu hw hu' hw'
      hother htr hz_not hnd_cur
    have hnd_cur' := insertRight_nodup rank hnd_cur hz_not
    have hnd_zs' := (List.nodup_cons.mp hnd_zs).2
    have hz_notin_zs := (List.nodup_cons.mp hnd_zs).1
    have hdisj' : ∀ y ∈ zs, y ∉ insertRight rank cur z := by
      intro y hy hm
      rw [insertRight_mem_iff] at hm
      rcases hm with rfl | hyc
      · exact hz_notin_zs hy
      · exact hdisj y (by simp [hy]) hyc
    exact ih _ _ htr' hnd_cur' hnd_zs' hdisj'

end Papers.arxiv_1805_03350

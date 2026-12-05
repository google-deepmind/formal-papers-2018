module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.WordRAM.LCPTree
public import Papers.arxiv_1810_02099.WordRAM.RMQ
public import Papers.arxiv_1810_02099.WordRAM.PalDP

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Foundation & Helpers for Hui Colour Set Size on `LCPTree`

Establishes the pure combinatorial identities and Cartesian-tree structural lemmas supporting Hui's
(1992) linear-time colour-set-size algorithm on `LCPTree`:

- `distinctColorsCount_add_prevPairsCount`: for every closed leaf interval `[A, B]`,
  `distinctColorsCount col A B + prevPairsCount col m A B = B - A + 1`.
- `rmq_argmin_mem_lcpTree_iff`: for `a < b ≤ m`, the leftmost minimizer `k*` of `w[a..b-1]` lies in
  `[lcpTreeL w u, lcpTreeR w m u]` iff `lcpTreeL w u ≤ a ∧ b ≤ lcpTreeR w m u + 1`.
- `ColorCountArgs`, `ColorCountValid`, `colorCountValid_of_pres`, and `LCPTree` ancestor/parent
  characterizations.
- Constant-time Word-RAM micro-helpers `ccReadOr`, `ccUpdateDepth`, and `ccWriteChild`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pure Combinatorics of Hui's Colour Set Size on `LCPTree` -/

/-- The largest index `a < ℓ` having the same colour `col a = col ℓ`, or `m + 1` if `ℓ` is the
first occurrence of `col ℓ`. -/
def prevSameCol (col : ℕ → ℕ) (m ℓ : ℕ) : ℕ :=
  match ℓ with
  | 0 => m + 1
  | j + 1 => if col j = col ℓ then j else prevSameColGo col m (col ℓ) j
where
  prevSameColGo (col : ℕ → ℕ) (m target : ℕ) : ℕ → ℕ
    | 0 => m + 1
    | j + 1 => if col j = target then j else prevSameColGo col m target j

private theorem prevSameColGo_spec (col : ℕ → ℕ) (m target : ℕ) :
    ∀ t, (prevSameCol.prevSameColGo col m target t < t ∧
          col (prevSameCol.prevSameColGo col m target t) = target ∧
          ∀ u, prevSameCol.prevSameColGo col m target t < u → u < t → col u ≠ target) ∨
         (prevSameCol.prevSameColGo col m target t = m + 1 ∧ ∀ u < t, col u ≠ target) := by
  intro t
  induction t with
  | zero => exact Or.inr ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    unfold prevSameCol.prevSameColGo
    split_ifs with h
    · exact Or.inl ⟨Nat.lt_succ_self j, h, fun u h1 h2 => by omega⟩
    · rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨by omega, h2, fun u hu1 hu2 => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu2) with rfl | hlt
        · exact h
        · exact h3 u hu1 hlt
      · refine Or.inr ⟨h1, fun u hu => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hlt
        · exact h
        · exact h2 u hlt

/-- Exact specification of `prevSameCol`: either `prev < ℓ` is the strictly largest earlier leaf
with the same colour, or `prev = m + 1` and no earlier leaf has colour `col ℓ`. -/
theorem prevSameCol_spec (col : ℕ → ℕ) (m ℓ : ℕ) :
    (prevSameCol col m ℓ < ℓ ∧ col (prevSameCol col m ℓ) = col ℓ ∧
      ∀ u, prevSameCol col m ℓ < u → u < ℓ → col u ≠ col ℓ) ∨
    (prevSameCol col m ℓ = m + 1 ∧ ∀ u < ℓ, col u ≠ col ℓ) := by
  cases ℓ with
  | zero => exact Or.inr ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ j =>
    unfold prevSameCol; dsimp only
    split_ifs with h
    · exact Or.inl ⟨Nat.lt_succ_self j, h, fun u h1 h2 => by omega⟩
    · rcases prevSameColGo_spec col m (col (j + 1)) j with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨by omega, h2, fun u hu1 hu2 => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu2) with rfl | hlt
        · exact h
        · exact h3 u hu1 hlt
      · refine Or.inr ⟨h1, fun u hu => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hlt
        · exact h
        · exact h2 u hlt

/-- Congruence lemma for `prevSameCol` on prefixes `≤ m`. -/
theorem prevSameCol_congr {col₁ col₂ : ℕ → ℕ} {m ℓ : ℕ} (hℓ : ℓ ≤ m)
    (heq : ∀ j ≤ m, col₁ j = col₂ j) :
    prevSameCol col₁ m ℓ = prevSameCol col₂ m ℓ := by
  have hgo : ∀ t ≤ m, ∀ tgt,
      prevSameCol.prevSameColGo col₁ m tgt t = prevSameCol.prevSameColGo col₂ m tgt t := by
    intro t ht tgt; induction t with
    | zero => rfl
    | succ t ih =>
      unfold prevSameCol.prevSameColGo
      rw [heq t (by omega), ih (by omega)]
  cases ℓ with
  | zero => rfl
  | succ j =>
    unfold prevSameCol; dsimp only
    rw [heq j (by omega), heq (j + 1) hℓ, hgo j (by omega)]

/-- Number of distinct colours appearing on the closed leaf interval `[A, B]`. -/
def distinctColorsCount (col : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ((Finset.Icc A B).image col).card

/-- Cardinality characterization of `distinctColorsCount`. -/
theorem distinctColorsCount_eq_card (col : ℕ → ℕ) (A B : ℕ) :
    distinctColorsCount col A B = ((Finset.Icc A B).image col).card := by
  unfold distinctColorsCount; rfl

/-- Number of duplicate-colour leaves `ℓ ∈ [A, B]` whose previous same-colour occurrence lies in
`[A, ℓ)`. -/
def prevPairsCount (col : ℕ → ℕ) (m A B : ℕ) : ℕ :=
  ((Finset.Icc A B).filter (fun ℓ => A ≤ prevSameCol col m ℓ ∧ prevSameCol col m ℓ < ℓ)).card

/-- Cardinality characterization of `prevPairsCount`. -/
theorem prevPairsCount_eq_card (col : ℕ → ℕ) (m A B : ℕ) :
    prevPairsCount col m A B =
      ((Finset.Icc A B).filter
        (fun ℓ => A ≤ prevSameCol col m ℓ ∧ prevSameCol col m ℓ < ℓ)).card := by
  unfold prevPairsCount; rfl

/-- Trivial upper bound `prevPairsCount col m A B ≤ B - A + 1`. -/
theorem prevPairsCount_le (col : ℕ → ℕ) (m A B : ℕ) :
    prevPairsCount col m A B ≤ B - A + 1 := by
  unfold prevPairsCount
  exact le_trans (Finset.card_filter_le _ _) (by simp; omega)

/-- **Hui's colour-set-size identity**: for every closed leaf interval `[A, B]` (`A ≤ B ≤ m`),
`distinctColorsCount col A B + prevPairsCount col m A B = B - A + 1`. -/
theorem distinctColorsCount_add_prevPairsCount (col : ℕ → ℕ) (m A B : ℕ)
    (hAB : A ≤ B) (hBm : B ≤ m) :
    distinctColorsCount col A B + prevPairsCount col m A B = B - A + 1 := by
  classical
  have hpart :
      ((Finset.Icc A B).filter
        (fun ℓ => ¬ (A ≤ prevSameCol col m ℓ ∧ prevSameCol col m ℓ < ℓ))).card +
      prevPairsCount col m A B = B - A + 1 := by
    unfold prevPairsCount
    rw [Nat.add_comm, Finset.card_filter_add_card_filter_not]
    simpa [Nat.card_Icc] using (show (Finset.Icc A B).card = B - A + 1 by simp; omega)
  suffices hfirst :
      ((Finset.Icc A B).filter
        (fun ℓ => ¬ (A ≤ prevSameCol col m ℓ ∧ prevSameCol col m ℓ < ℓ))).card =
      distinctColorsCount col A B by omega
  unfold distinctColorsCount
  symm
  refine Finset.card_bij
    (fun c hc => ((Finset.Icc A B).filter (fun ℓ => col ℓ = c)).min' (by
      rw [Finset.mem_image] at hc
      obtain ⟨ℓ, hℓ, rfl⟩ := hc
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, rfl⟩⟩))
    ?_ ?_ ?_
  · intro c hc
    set S := (Finset.Icc A B).filter (fun ℓ => col ℓ = c)
    have hne : S.Nonempty := by
      rw [Finset.mem_image] at hc; obtain ⟨ℓ, hℓ, rfl⟩ := hc
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, rfl⟩⟩
    set m0 := S.min' hne
    have hmem := Finset.mem_filter.mp (Finset.min'_mem S hne)
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    rintro ⟨hp1, hp2⟩
    rcases prevSameCol_spec col m m0 with ⟨_, hcol, _⟩ | ⟨hgt, _⟩
    · have hp_mem : prevSameCol col m m0 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, ?_⟩, hcol.trans hmem.2⟩
        have := (Finset.mem_Icc.mp hmem.1).2; dsimp only [m0] at hp2; omega
      have hle := Finset.min'_le S _ hp_mem
      dsimp only [m0] at hp2; omega
    · have := (Finset.mem_Icc.mp hmem.1).2; dsimp only [m0] at hgt hp2; omega
  · intro c₁ hc₁ c₂ hc₂ heq
    set S₁ := (Finset.Icc A B).filter (fun ℓ => col ℓ = c₁)
    set S₂ := (Finset.Icc A B).filter (fun ℓ => col ℓ = c₂)
    have hne₁ : S₁.Nonempty := by
      rw [Finset.mem_image] at hc₁; obtain ⟨ℓ, hℓ, rfl⟩ := hc₁
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, rfl⟩⟩
    have hne₂ : S₂.Nonempty := by
      rw [Finset.mem_image] at hc₂; obtain ⟨ℓ, hℓ, rfl⟩ := hc₂
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, rfl⟩⟩
    have h1 := (Finset.mem_filter.mp (Finset.min'_mem S₁ hne₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.min'_mem S₂ hne₂)).2
    rw [heq] at h1; exact h1.symm.trans h2
  · intro ℓ hℓ
    obtain ⟨hIcc, hnot⟩ := Finset.mem_filter.mp hℓ
    refine ⟨col ℓ, Finset.mem_image.mpr ⟨ℓ, hIcc, rfl⟩, ?_⟩
    set S := (Finset.Icc A B).filter (fun j => col j = col ℓ)
    have hne : S.Nonempty := ⟨ℓ, Finset.mem_filter.mpr ⟨hIcc, rfl⟩⟩
    apply le_antisymm
    · exact Finset.min'_le S ℓ (Finset.mem_filter.mpr ⟨hIcc, rfl⟩)
    · by_contra hlt
      set j := S.min' hne
      have hj := Finset.mem_filter.mp (Finset.min'_mem S hne)
      have hjIcc := Finset.mem_Icc.mp hj.1
      rcases prevSameCol_spec col m ℓ with ⟨hp1, hp2, hp3⟩ | ⟨_, hnone⟩
      · have hA_le_p : A ≤ prevSameCol col m ℓ := by
          by_contra hgt
          exact hp3 j (by omega) (by omega) hj.2
        exact hnot ⟨hA_le_p, hp1⟩
      · exact hnone j (by omega) hj.2

/-- **Cartesian-tree laminar LCA characterization**: if `k*` is the leftmost minimizer of `w` on
`[a, b - 1]` (`a < b ≤ m`), then for every internal node `u < m`:
`lcpTreeL w u ≤ k* ∧ k* ≤ lcpTreeR w m u ↔ lcpTreeL w u ≤ a ∧ b ≤ lcpTreeR w m u + 1`. -/
theorem rmq_argmin_mem_lcpTree_iff {w : ℕ → ℕ} {m a b kStar u : ℕ}
    (hb : b ≤ m) (hmin : IsLeftmostMin w a (b - 1) kStar) (hab : a < b) (hu : u < m) :
    (lcpTreeL w u ≤ kStar ∧ kStar ≤ lcpTreeR w m u) ↔
      (lcpTreeL w u ≤ a ∧ b ≤ lcpTreeR w m u + 1) := by
  have hk_ge : a ≤ kStar := hmin.le_m
  have hk_le : kStar ≤ b - 1 := hmin.m_le
  constructor
  · rintro ⟨hLu, hRu⟩
    have hwu_le : w u ≤ w kStar := lcpTree_min_on_interval hLu hRu
    have hLk_le_a : lcpTreeL w kStar ≤ a := by
      by_contra hgt
      have hLk_le := lcpTreeL_le w kStar
      have hpred := lcpTreeL_spec_pred (w := w) (k := kStar) (by omega)
      have hstrict := hmin.strict_left (lcpTreeL w kStar - 1) (by omega) (by omega)
      omega
    have hb_le_Rk : b - 1 ≤ lcpTreeR w m kStar := by
      by_contra hlt
      have hsucc := lcpTreeR_spec_succ (w := w) (m := m) (k := kStar) (by omega) (by omega)
      have hle := hmin.min_le (lcpTreeR w m kStar + 1) (by have := le_lcpTreeR w m kStar; omega)
        (by omega)
      omega
    have hLu_le_Lk : lcpTreeL w u ≤ lcpTreeL w kStar := by
      by_contra hgt
      have hpred := lcpTreeL_spec_pred (w := w) (k := u) (by omega)
      have hlt := lcpTreeL_spec_lt (w := w) (k := kStar) (j := lcpTreeL w u - 1)
        (by omega) (by omega)
      omega
    have hRk_le_Ru : lcpTreeR w m kStar ≤ lcpTreeR w m u := by
      by_contra hgt
      have hsucc := lcpTreeR_spec_succ (w := w) (m := m) (k := u) hu (by
        have := lcpTreeR_lt (w := w) (m := m) (k := kStar) (by omega); omega)
      have hle := lcpTreeR_spec_le (w := w) (m := m) (k := kStar) (j := lcpTreeR w m u + 1)
        (by omega) (by omega)
      omega
    omega
  · rintro ⟨h1, h2⟩; omega

/-- Uniqueness of the leftmost minimizer on any interval `[l, r]`. -/
theorem isLeftmostMin_unique {w : ℕ → ℕ} {l r m₁ m₂ : ℕ}
    (h₁ : IsLeftmostMin w l r m₁) (h₂ : IsLeftmostMin w l r m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hle := h₁.min_le m₂ h₂.le_m h₂.m_le
    have hlt' := h₂.strict_left m₁ h₁.le_m hlt
    omega
  · rfl
  · have hle := h₂.min_le m₁ h₁.le_m h₁.m_le
    have hlt' := h₁.strict_left m₂ h₂.le_m hgt
    omega

/-- Exact number of consecutive same-colour pairs `(prev(ℓ), ℓ)` (`ℓ < limit`) whose leftmost
RMQ minimizer on `w` equals `u`. -/
noncomputable def corrTarget (w col : ℕ → ℕ) (m limit u : ℕ) : ℕ := by
  classical
  exact ((Finset.range limit).filter (fun ℓ =>
    prevSameCol col m ℓ < ℓ ∧
    IsLeftmostMin w (prevSameCol col m ℓ) (ℓ - 1) u)).card

/-- `corrTarget` at `limit = 0` is `0`. -/
theorem corrTarget_zero (w col : ℕ → ℕ) (m u : ℕ) : corrTarget w col m 0 u = 0 := by
  classical simp [corrTarget]

/-- Step recurrence for `corrTarget` when `prevSameCol col m ℓ < ℓ`. -/
theorem corrTarget_succ_of_lt {w col : ℕ → ℕ} {m ℓ kStar u : ℕ}
    (hplt : prevSameCol col m ℓ < ℓ)
    (hmin : IsLeftmostMin w (prevSameCol col m ℓ) (ℓ - 1) kStar) :
    corrTarget w col m (ℓ + 1) u = corrTarget w col m ℓ u + if u = kStar then 1 else 0 := by
  classical
  unfold corrTarget
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hmem heq heq
  · rw [Finset.card_insert_of_notMem (by simp)]
  · exact False.elim (heq (isLeftmostMin_unique hmem.2 hmin))
  · subst heq; exact False.elim (hmem ⟨hplt, hmin⟩)
  · omega

/-- Step recurrence for `corrTarget` when `¬ prevSameCol col m ℓ < ℓ`. -/
theorem corrTarget_succ_of_ge {w col : ℕ → ℕ} {m ℓ u : ℕ}
    (hge : ¬ prevSameCol col m ℓ < ℓ) :
    corrTarget w col m (ℓ + 1) u = corrTarget w col m ℓ u := by
  classical
  unfold corrTarget
  have hnot : ¬ (prevSameCol col m ℓ < ℓ ∧ IsLeftmostMin w (prevSameCol col m ℓ) (ℓ - 1) u) :=
    fun h => hge h.1
  simp only [Finset.range_add_one, Finset.filter_insert, hnot, ↓reduceIte]

/-- Trivial upper bound `corrTarget w col m limit u ≤ limit`. -/
theorem corrTarget_le (w col : ℕ → ℕ) (m limit u : ℕ) : corrTarget w col m limit u ≤ limit := by
  classical
  unfold corrTarget
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Congruence lemma for `corrTarget` when `w` agrees on `[0, m)` and `col` agrees on `[0, m]`. -/
theorem corrTarget_congr {w₁ w₂ col₁ col₂ : ℕ → ℕ} {m limit u : ℕ} (hlim : limit ≤ m + 1)
    (hw : ∀ j < m, w₁ j = w₂ j) (hcol : ∀ ℓ ≤ m, col₁ ℓ = col₂ ℓ) :
    corrTarget w₁ col₁ m limit u = corrTarget w₂ col₂ m limit u := by
  classical
  unfold corrTarget; congr 1; ext ℓ
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hℓ => ?_
  rw [prevSameCol_congr (by omega) hcol]
  refine and_congr_right fun hplt => ?_
  constructor <;> intro hm <;>
    have hmu := hm.m_le <;>
    refine ⟨hm.le_m, hmu, fun v hv1 hv2 => ?_, fun v hv1 hv2 => ?_⟩
  · rw [← hw u (by omega), ← hw v (by omega)]; exact hm.min_le v hv1 hv2
  · rw [← hw u (by omega), ← hw v (by omega)]; exact hm.strict_left v hv1 hv2
  · rw [hw u (by omega), hw v (by omega)]; exact hm.min_le v hv1 hv2
  · rw [hw u (by omega), hw v (by omega)]; exact hm.strict_left v hv1 hv2

private theorem exists_isLeftmostMin (w : ℕ → ℕ) {l r : ℕ} (hlr : l ≤ r) :
    ∃ m, IsLeftmostMin w l r m := by
  classical
  have hne : (Finset.Icc l r).Nonempty := ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩⟩
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (Finset.Icc l r) w hne
  set M := (Finset.Icc l r).filter (fun u => w u = w x)
  have hneM : M.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  set m := M.min' hneM
  have hm := Finset.mem_filter.mp (Finset.min'_mem M hneM)
  have hmIcc := Finset.mem_Icc.mp hm.1
  refine ⟨m, hmIcc.1, hmIcc.2, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
  · rw [hm.2]; exact hxmin u (Finset.mem_Icc.mpr ⟨hu1, hu2⟩)
  · have hle := hxmin u (Finset.mem_Icc.mpr ⟨hu1, by omega⟩)
    by_contra hge
    rw [hm.2] at hge
    have heq : w u = w x := by omega
    have := Finset.min'_le M u (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, by omega⟩, heq⟩)
    omega

/-- Summing `corrTarget` over `[lcpTreeL w u, lcpTreeR w m u]` yields `prevPairsCount`. -/
theorem sum_corrTarget_eq_prevPairsCount (w col : ℕ → ℕ) {m u : ℕ} (hu : u < m) :
    ∑ j ∈ Finset.Icc (lcpTreeL w u) (lcpTreeR w m u), corrTarget w col m (m + 1) j =
      prevPairsCount col m (lcpTreeL w u) (lcpTreeR w m u + 1) := by
  classical
  unfold corrTarget prevPairsCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext ℓ
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, hℓm, hplt, hmin⟩
      have hiff := (rmq_argmin_mem_lcpTree_iff (by omega) hmin hplt hu).mp ⟨hj1, hj2⟩
      exact ⟨⟨by omega, by omega⟩, hiff.1, hplt⟩
    · rintro ⟨⟨hℓ1, hℓ2⟩, hp1, hplt⟩
      have hRlt : lcpTreeR w m u < m := lcpTreeR_lt hu
      obtain ⟨kStar, hlm⟩ := exists_isLeftmostMin w (l := prevSameCol col m ℓ) (r := ℓ - 1)
        (by omega)
      have hmem := (rmq_argmin_mem_lcpTree_iff (by omega) hlm hplt hu).mpr ⟨hp1, hℓ2⟩
      exact ⟨kStar, hmem, by omega, hplt, hlm⟩
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun ℓ h1 h2 =>
      hne (isLeftmostMin_unique (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)

/-- Every subtree sum of `corrTarget` is bounded by `m + 1`. -/
theorem sum_corrTarget_le (w col : ℕ → ℕ) {m u : ℕ} (hu : u < m) :
    ∑ j ∈ Finset.Icc (lcpTreeL w u) (lcpTreeR w m u), corrTarget w col m (m + 1) j ≤ m + 1 := by
  rw [sum_corrTarget_eq_prevPairsCount w col hu]
  unfold prevPairsCount
  have hRlt : lcpTreeR w m u < m := lcpTreeR_lt hu
  exact le_trans (Finset.card_filter_le _ _) (by simp; omega)

/-- Pure target value of `colorCountProg` at leaf `ℓ`: the maximum `w[u]` over all internal nodes
`u < m` covering `ℓ` (`lcpTreeL w u ≤ ℓ ≤ lcpTreeR w m u + 1`) whose leaf interval has at least
`k'` distinct colours (`0` if none). -/
def maxGoodAncestorWeight (w col : ℕ → ℕ) (m k' ℓ : ℕ) : ℕ :=
  ((Finset.range m).filter (fun u =>
    lcpTreeL w u ≤ ℓ ∧ ℓ ≤ lcpTreeR w m u + 1 ∧
    k' ≤ distinctColorsCount col (lcpTreeL w u) (lcpTreeR w m u + 1))).sup w

/-- Specification of `maxGoodAncestorWeight`. -/
theorem maxGoodAncestorWeight_spec (w col : ℕ → ℕ) (m k' ℓ : ℕ) :
    (∀ u < m, lcpTreeL w u ≤ ℓ → ℓ ≤ lcpTreeR w m u + 1 →
      k' ≤ distinctColorsCount col (lcpTreeL w u) (lcpTreeR w m u + 1) →
      w u ≤ maxGoodAncestorWeight w col m k' ℓ) ∧
    (0 < maxGoodAncestorWeight w col m k' ℓ →
      ∃ u < m, lcpTreeL w u ≤ ℓ ∧ ℓ ≤ lcpTreeR w m u + 1 ∧
        k' ≤ distinctColorsCount col (lcpTreeL w u) (lcpTreeR w m u + 1) ∧
        w u = maxGoodAncestorWeight w col m k' ℓ) := by
  classical
  unfold maxGoodAncestorWeight
  set S := (Finset.range m).filter (fun u =>
    lcpTreeL w u ≤ ℓ ∧ ℓ ≤ lcpTreeR w m u + 1 ∧
    k' ≤ distinctColorsCount col (lcpTreeL w u) (lcpTreeR w m u + 1))
  refine ⟨fun u hu h1 h2 h3 =>
    Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, h1, h2, h3⟩),
    fun hpos => ?_⟩
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty] at hpos
    simp at hpos
  obtain ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_sup S hne w
  obtain ⟨hrm, h1, h2, h3⟩ := Finset.mem_filter.mp huS
  exact ⟨u, Finset.mem_range.mp hrm, h1, h2, h3, hu_eq.symm⟩

/-- Congruence lemma for `lcpTreeL` on weight arrays agreeing on `[0, m)`. -/
theorem lcpTreeL_congr {w₁ w₂ : ℕ → ℕ} {m u : ℕ} (hu : u < m) (heq : ∀ j < m, w₁ j = w₂ j) :
    lcpTreeL w₁ u = lcpTreeL w₂ u := by
  have hle : ∀ (f g : ℕ → ℕ), (∀ j < m, f j = g j) → lcpTreeL f u ≤ lcpTreeL g u := by
    intro f g hfg
    by_contra hgt
    have hf_le := lcpTreeL_le f u
    have hpred := lcpTreeL_spec_pred (w := f) (k := u) (by omega)
    have hlt := lcpTreeL_spec_lt (w := g) (k := u) (j := lcpTreeL f u - 1) (by omega) (by omega)
    rw [hfg u hu, hfg (lcpTreeL f u - 1) (by omega)] at hpred
    omega
  exact le_antisymm (hle w₁ w₂ heq) (hle w₂ w₁ fun j hj => (heq j hj).symm)

/-- Congruence lemma for `lcpTreeR` on weight arrays agreeing on `[0, m)`. -/
theorem lcpTreeR_congr {w₁ w₂ : ℕ → ℕ} {m u : ℕ} (hu : u < m) (heq : ∀ j < m, w₁ j = w₂ j) :
    lcpTreeR w₁ m u = lcpTreeR w₂ m u := by
  have hle : ∀ (f g : ℕ → ℕ), (∀ j < m, f j = g j) → lcpTreeR f m u ≤ lcpTreeR g m u := by
    intro f g hfg
    by_contra hgt
    have hf_lt := lcpTreeR_lt (w := f) (m := m) hu
    have hg_ge := le_lcpTreeR g m u
    have hsucc := lcpTreeR_spec_succ (w := g) (m := m) (k := u) hu (by omega)
    have hle' := lcpTreeR_spec_le (w := f) (m := m) (k := u) (j := lcpTreeR g m u + 1)
      (by omega) (by omega)
    rw [hfg u hu, hfg (lcpTreeR g m u + 1) (by omega)] at hle'
    omega
  exact le_antisymm (hle w₁ w₂ heq) (hle w₂ w₁ fun j hj => (heq j hj).symm)

/-- Congruence lemma for `maxGoodAncestorWeight` when `w` agrees on `[0, m)` and `col` agrees on
`[0, m]`. -/
theorem maxGoodAncestorWeight_congr {w₁ w₂ col₁ col₂ : ℕ → ℕ} {m k' ℓ : ℕ}
    (hw : ∀ j < m, w₁ j = w₂ j) (hcol : ∀ j ≤ m, col₁ j = col₂ j) :
    maxGoodAncestorWeight w₁ col₁ m k' ℓ = maxGoodAncestorWeight w₂ col₂ m k' ℓ := by
  unfold maxGoodAncestorWeight
  have hS :
      (Finset.range m).filter (fun u =>
        lcpTreeL w₁ u ≤ ℓ ∧ ℓ ≤ lcpTreeR w₁ m u + 1 ∧
        k' ≤ distinctColorsCount col₁ (lcpTreeL w₁ u) (lcpTreeR w₁ m u + 1)) =
      (Finset.range m).filter (fun u =>
        lcpTreeL w₂ u ≤ ℓ ∧ ℓ ≤ lcpTreeR w₂ m u + 1 ∧
        k' ≤ distinctColorsCount col₂ (lcpTreeL w₂ u) (lcpTreeR w₂ m u + 1)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hu => ?_
    rw [lcpTreeL_congr hu hw, lcpTreeR_congr hu hw]
    have hRlt := lcpTreeR_lt (w := w₂) (m := m) hu
    have hdc : distinctColorsCount col₁ (lcpTreeL w₂ u) (lcpTreeR w₂ m u + 1) =
        distinctColorsCount col₂ (lcpTreeL w₂ u) (lcpTreeR w₂ m u + 1) := by
      unfold distinctColorsCount; congr 1; apply Finset.image_congr
      intro j hj; exact hcol j (by have := (Finset.mem_Icc.mp hj).2; omega)
    rw [hdc]
  rw [hS]
  exact Finset.sup_congr rfl fun u hu => hw u (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)

/-! ## Arguments, Validity, and Cartesian-Tree Ancestor Lemmas -/

/-- Scratch workspace size required by `colorCountProg`: `4 * m + k` words. -/
abbrev colorCountWsSize (m k : ℕ) : ℕ :=
  4 * m + k

/-- Memory layout arguments for `colorCountProg`. -/
@[ext] structure ColorCountArgs where
  /-- RMQ metadata over `wBase[0..m)`. -/
  rmq : RMQMeta
  /-- Base address of weight array `w[0..m)` (= `lcp[1..m]`). -/
  wBase : ℕ
  /-- Base address of LCP-tree `left[0..m)`. -/
  leftBase : ℕ
  /-- Base address of LCP-tree `right[0..m)`. -/
  rightBase : ℕ
  /-- Base address of LCP-tree postorder `popOrder[0..m)`. -/
  popBase : ℕ
  /-- Base address of leaf colours `leafCol[0..m]` (`< k`). -/
  leafColBase : ℕ
  /-- Number of internal nodes `m` (`1 ≤ m`; there are `m + 1` leaves). -/
  m : ℕ
  /-- Number of colours `k` (`1 ≤ k`). -/
  k : ℕ
  /-- Colour-count threshold `k'` (`2 ≤ k' ≤ k`). -/
  k' : ℕ
  /-- Base address of output `leafGood[0..m]` (`m + 1` words). -/
  leafGoodBase : ℕ
  /-- Base address of scratch workspace (`colorCountWsSize m k` words). -/
  wsBase : ℕ

/-- Tuple encoding of `ColorCountArgs` for `WordEncoding`. -/
@[expose] def ColorCountArgs.equiv :
    ColorCountArgs ≃ RMQMeta × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) where
  toFun a := (a.rmq, (a.wBase, a.leftBase, a.rightBase, a.popBase, a.leafColBase),
    (a.m, a.k, a.k', a.leafGoodBase, a.wsBase))
  invFun := fun (rmq, (w, l, r, p, lc), (m, k, k', lg, ws)) =>
    ⟨rmq, w, l, r, p, lc, m, k, k', lg, ws⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ColorCountArgs := .ofEquiv ColorCountArgs.equiv

/-- Precondition for `colorCountProg`: valid RMQ and LCP-tree metadata plus disjoint output and
scratch workspace regions. -/
structure ColorCountValid (a : ColorCountArgs) (mem : ℕ → ℕ) : Prop where
  m_pos : 1 ≤ a.m
  k_pos : 1 ≤ a.k
  rmq_v : RMQValid a.rmq mem
  rmq_arr : a.rmq.arrBase = a.wBase
  rmq_n : a.rmq.n = a.m
  rmq_bs : a.rmq.blkSigBase + a.rmq.M ≤ a.rmq.blkSigBase + 30 * a.m + 12
  rmq_mt : a.rmq.microTblBase + a.rmq.S * (a.rmq.b * a.rmq.b) ≤ a.rmq.blkSigBase + 30 * a.m + 12
  rmq_st : a.rmq.stBase + a.rmq.K * a.rmq.M ≤ a.rmq.blkSigBase + 30 * a.m + 12
  rmq_log : a.rmq.logBase + a.rmq.M + 1 ≤ a.rmq.blkSigBase + 30 * a.m + 12
  rmq_pow : a.rmq.powBase + a.rmq.K ≤ a.rmq.blkSigBase + 30 * a.m + 12
  rmq_lo_mt : a.rmq.blkSigBase ≤ a.rmq.microTblBase
  rmq_lo_st : a.rmq.blkSigBase ≤ a.rmq.stBase
  rmq_lo_log : a.rmq.blkSigBase ≤ a.rmq.logBase
  rmq_lo_pow : a.rmq.blkSigBase ≤ a.rmq.powBase
  col_lt : ∀ ℓ ≤ a.m, mem (a.leafColBase + ℓ) < a.k
  pop_lt : ∀ p < a.m, mem (a.popBase + p) < a.m
  pop_inj : ∀ p₁ < a.m, ∀ p₂ < a.m, mem (a.popBase + p₁) = mem (a.popBase + p₂) → p₁ = p₂
  pop_surj : ∀ u < a.m, ∃ p < a.m, mem (a.popBase + p) = u
  left_spec : ∀ u < a.m,
    let w := fun j => mem (a.wBase + j)
    let lc := mem (a.leftBase + u)
    lc ≤ a.m ∧
    (lc = a.m → lcpTreeL w u = u) ∧
    (lc < a.m →
      (∃ p' < a.m, mem (a.popBase + p') = lc ∧
        ∀ p < a.m, mem (a.popBase + p) = u → p' < p) ∧
      lcpTreeL w u = lcpTreeL w lc ∧ lcpTreeR w a.m lc + 1 = u)
  right_spec : ∀ p < a.m,
    let w := fun j => mem (a.wBase + j)
    let u := mem (a.popBase + p)
    let rc := mem (a.rightBase + u)
    rc ≤ a.m ∧
    (rc = a.m → lcpTreeR w a.m u = u) ∧
    (rc < a.m →
      (∃ q < p, mem (a.popBase + q) = rc) ∧
      lcpTreeL w rc = u + 1 ∧ lcpTreeR w a.m u = lcpTreeR w a.m rc)
  lg_ws : Disj a.leafGoodBase (a.m + 1) a.wsBase (colorCountWsSize a.m a.k)
  ro_disj : ∀ addr,
    (a.leafGoodBase ≤ addr ∧ addr < a.leafGoodBase + (a.m + 1)) ∨
    (a.wsBase ≤ addr ∧ addr < a.wsBase + colorCountWsSize a.m a.k) →
    (addr < a.wBase ∨ a.wBase + a.m ≤ addr) ∧
    (addr < a.leftBase ∨ a.leftBase + a.m ≤ addr) ∧
    (addr < a.rightBase ∨ a.rightBase + a.m ≤ addr) ∧
    (addr < a.popBase ∨ a.popBase + a.m ≤ addr) ∧
    (addr < a.leafColBase ∨ a.leafColBase + (a.m + 1) ≤ addr) ∧
    (addr < a.rmq.blkSigBase ∨ a.rmq.blkSigBase + 30 * a.m + 12 ≤ addr)

/-- `ColorCountValid` is preserved when memory outside `leafGoodBase` and `wsBase` is unchanged. -/
theorem colorCountValid_of_pres {a : ColorCountArgs} {m1 m2 : ℕ → ℕ}
    (hv : ColorCountValid a m1)
    (hpres : ∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + colorCountWsSize a.m a.k ≤ addr) → m2 addr = m1 addr) :
    ColorCountValid a m2 := by
  have hro : ∀ addr,
      ¬((a.leafGoodBase ≤ addr ∧ addr < a.leafGoodBase + (a.m + 1)) ∨
        (a.wsBase ≤ addr ∧ addr < a.wsBase + colorCountWsSize a.m a.k)) →
      m2 addr = m1 addr := fun addr hnot => hpres addr (by omega) (by omega)
  have hw : ∀ j < a.m, m2 (a.wBase + j) = m1 (a.wBase + j) := fun j hj =>
    hro _ fun h => by have := (hv.ro_disj _ h).1; omega
  have hl : ∀ j < a.m, m2 (a.leftBase + j) = m1 (a.leftBase + j) := fun j hj =>
    hro _ fun h => by have := (hv.ro_disj _ h).2.1; omega
  have hr : ∀ j < a.m, m2 (a.rightBase + j) = m1 (a.rightBase + j) := fun j hj =>
    hro _ fun h => by have := (hv.ro_disj _ h).2.2.1; omega
  have hp : ∀ j < a.m, m2 (a.popBase + j) = m1 (a.popBase + j) := fun j hj =>
    hro _ fun h => by have := (hv.ro_disj _ h).2.2.2.1; omega
  have hc : ∀ j ≤ a.m, m2 (a.leafColBase + j) = m1 (a.leafColBase + j) := fun j hj =>
    hro _ fun h => by have := (hv.ro_disj _ h).2.2.2.2.1; omega
  have hrmq_eq : ∀ addr, a.rmq.blkSigBase ≤ addr → addr < a.rmq.blkSigBase + 30 * a.m + 12 →
      m2 addr = m1 addr := fun addr h1 h2 =>
    hro _ fun h => by have := (hv.ro_disj _ h).2.2.2.2.2; omega
  have hrmq_v : RMQValid a.rmq m2 := rmqValid_of_mem_eq hv.rmq_v
    (fun k hk => by rw [hv.rmq_arr]; exact hw k (by rw [← hv.rmq_n]; exact hk))
    (fun k hk => hrmq_eq _ (by omega) (by have := hv.rmq_bs; omega))
    (fun k hk => hrmq_eq _ (by have := hv.rmq_lo_mt; omega) (by have := hv.rmq_mt; omega))
    (fun k hk => hrmq_eq _ (by have := hv.rmq_lo_st; omega) (by have := hv.rmq_st; omega))
    (fun k hk => hrmq_eq _ (by have := hv.rmq_lo_log; omega) (by have := hv.rmq_log; omega))
    (fun k hk => hrmq_eq _ (by have := hv.rmq_lo_pow; omega) (by have := hv.rmq_pow; omega))
  refine ⟨hv.m_pos, hv.k_pos, hrmq_v, hv.rmq_arr, hv.rmq_n, hv.rmq_bs, hv.rmq_mt, hv.rmq_st,
    hv.rmq_log, hv.rmq_pow, hv.rmq_lo_mt, hv.rmq_lo_st, hv.rmq_lo_log, hv.rmq_lo_pow,
    fun ℓ hℓ => by rw [hc ℓ hℓ]; exact hv.col_lt ℓ hℓ,
    fun p hp' => by rw [hp p hp']; exact hv.pop_lt p hp',
    fun p₁ h1 p₂ h2 heq => hv.pop_inj p₁ h1 p₂ h2 (by rw [← hp p₁ h1, ← hp p₂ h2]; exact heq),
    fun u hu => by
      obtain ⟨p, hpm, hpu⟩ := hv.pop_surj u hu
      exact ⟨p, hpm, (hp p hpm).trans hpu⟩,
    fun u hu => ?_, fun p hp' => ?_, hv.lg_ws, hv.ro_disj⟩
  · have hsp := hv.left_spec u hu
    dsimp only at hsp ⊢
    rw [hl u hu, lcpTreeL_congr hu hw]
    refine ⟨hsp.1, hsp.2.1, fun hlt => ?_⟩
    obtain ⟨⟨p', hp', hpp', hall⟩, hLeq, hReq⟩ := hsp.2.2 hlt
    refine ⟨⟨p', hp', (hp p' hp').trans hpp', fun p hpm heq =>
      hall p hpm ((hp p hpm).symm.trans heq)⟩,
      by rw [lcpTreeL_congr hlt hw]; exact hLeq, by rw [lcpTreeR_congr hlt hw]; exact hReq⟩
  · have hsp := hv.right_spec p hp'
    dsimp only at hsp ⊢
    have hu_lt := hv.pop_lt p hp'
    rw [hp p hp', hr _ hu_lt, lcpTreeR_congr hu_lt hw]
    refine ⟨hsp.1, hsp.2.1, fun hlt => ?_⟩
    obtain ⟨⟨q, hqp, hqeq⟩, hLeq, hReq⟩ := hsp.2.2 hlt
    exact ⟨⟨q, hqp, (hp q (by omega)).trans hqeq⟩,
      by rw [lcpTreeL_congr hlt hw]; exact hLeq, by rw [lcpTreeR_congr hlt hw]; exact hReq⟩

/-- Characterization of strict ancestors of children and leaves of an `LCPTree` internal node. -/
theorem lcpTree_parent_of_strict_ancestor {a : ColorCountArgs} {mem : ℕ → ℕ}
    (hv : ColorCountValid a mem) :
    let w := fun j => mem (a.wBase + j)
    (∀ u < a.m, ∀ p < a.m, mem (a.popBase + p) = u →
      (mem (a.leftBase + u) < a.m →
        ∀ v < a.m, (lcpTreeL w v ≤ mem (a.leftBase + u) ∧
          mem (a.leftBase + u) ≤ lcpTreeR w a.m v ∧ v ≠ mem (a.leftBase + u)) ↔
          (lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v)) ∧
      (mem (a.rightBase + u) < a.m →
        ∀ v < a.m, (lcpTreeL w v ≤ mem (a.rightBase + u) ∧
          mem (a.rightBase + u) ≤ lcpTreeR w a.m v ∧ v ≠ mem (a.rightBase + u)) ↔
          (lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v)) ∧
      (mem (a.leftBase + u) = a.m →
        ∀ v < a.m, (lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v + 1) ↔
          (lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v)) ∧
      (mem (a.rightBase + u) = a.m →
        ∀ v < a.m, (lcpTreeL w v ≤ u + 1 ∧ u + 1 ≤ lcpTreeR w a.m v + 1) ↔
          (lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v))) := by
  intro w u hu p hp hpu
  have hLsp := hv.left_spec u hu
  have hRsp := hv.right_spec p hp
  dsimp only at hLsp hRsp
  rw [hpu] at hRsp
  change _ ≤ a.m ∧ (_ → lcpTreeL w u = u) ∧
    (_ → _ ∧ lcpTreeL w u = lcpTreeL w _ ∧ lcpTreeR w a.m _ + 1 = u) at hLsp
  change _ ≤ a.m ∧ (_ → lcpTreeR w a.m u = u) ∧
    (_ → _ ∧ lcpTreeL w _ = u + 1 ∧ lcpTreeR w a.m u = lcpTreeR w a.m _) at hRsp
  have hlam : ∀ v x, v < a.m → x < a.m → lcpTreeL w v ≤ x → x ≤ lcpTreeR w a.m v →
      lcpTreeL w v ≤ lcpTreeL w x ∧ lcpTreeR w a.m x ≤ lcpTreeR w a.m v := by
    intro v x hv_lt hx_lt h1 h2
    have hwv_le : w v ≤ w x := lcpTree_min_on_interval h1 h2
    refine ⟨?_, ?_⟩
    · by_contra hgt
      have hpred := lcpTreeL_spec_pred (w := w) (k := v) (by omega)
      have hlt := lcpTreeL_spec_lt (w := w) (k := x) (j := lcpTreeL w v - 1) (by omega) (by omega)
      omega
    · by_contra hgt
      have hsucc := lcpTreeR_spec_succ (w := w) (m := a.m) (k := v) hv_lt
        (by have := lcpTreeR_lt (w := w) (m := a.m) (k := x) hx_lt; omega)
      have hle := lcpTreeR_spec_le (w := w) (m := a.m) (k := x) (j := lcpTreeR w a.m v + 1)
        (by omega) (by omega)
      omega
  refine ⟨fun hlc v hv_lt => ?_, fun hrc v hv_lt => ?_,
    fun hlc v hv_lt => ?_, fun hrc v hv_lt => ?_⟩
  · set lc := mem (a.leftBase + u)
    obtain ⟨_, hLeq, hReq⟩ := hLsp.2.2 hlc
    have hlc_lt_u : lc < u := by have := le_lcpTreeR w a.m lc; omega
    constructor
    · rintro ⟨h1, h2, hne⟩
      have ⟨hL_sub, hR_sub⟩ := hlam v lc hv_lt hlc h1 h2
      by_cases hvu : u ≤ lcpTreeR w a.m v
      · exact ⟨by omega, hvu⟩
      · exfalso
        have hRu_eq : lcpTreeR w a.m v = lcpTreeR w a.m lc := by omega
        have hv_in_lc : lcpTreeL w lc ≤ v ∧ v ≤ lcpTreeR w a.m lc := by
          have := lcpTreeL_le w v; have := le_lcpTreeR w a.m v; have := lcpTreeL_le w lc
          by_contra hnot
          have hv_lt_L : v < lcpTreeL w lc := by omega
          have hpred := lcpTreeL_spec_pred (w := w) (k := u) (by omega)
          have hwv_lt : w v ≤ w (lcpTreeL w u - 1) :=
            lcpTree_min_on_interval (w := w) (m := a.m) (k := v) (j := lcpTreeL w u - 1)
              (by omega) (by omega)
          have hsucc := lcpTreeR_spec_succ (w := w) (m := a.m) (k := v) hv_lt (by omega)
          rw [hRu_eq, hReq] at hsucc
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := lcpTreeL_spec_lt (w := w) (k := lc) (j := v) hv_in_lc.1 hlt
          have := lcpTree_min_on_interval h1 h2; omega
        · have := lcpTreeL_spec_lt (w := w) (k := v) (j := lc) h1 hgt
          have := lcpTree_min_on_interval hv_in_lc.1 hv_in_lc.2; omega
    · rintro ⟨h1, h2⟩
      have ⟨hL_sub, hR_sub⟩ := hlam v u hv_lt hu h1 h2
      have hlc_in : lcpTreeL w u ≤ lc ∧ lc ≤ u :=
        ⟨by rw [hLeq]; exact lcpTreeL_le w lc, by omega⟩
      refine ⟨by omega, by omega, ?_⟩
      rintro rfl
      have := hlam lc u hlc hu h1 h2
      omega
  · set rc := mem (a.rightBase + u)
    obtain ⟨_, hLeq, hReq⟩ := hRsp.2.2 hrc
    have hu_lt_rc : u < rc := by have := lcpTreeL_le w rc; omega
    constructor
    · rintro ⟨h1, h2, hne⟩
      have ⟨hL_sub, hR_sub⟩ := hlam v rc hv_lt hrc h1 h2
      by_cases huv : lcpTreeL w v ≤ u
      · exact ⟨huv, by omega⟩
      · exfalso
        have hLv_eq : lcpTreeL w v = u + 1 := by omega
        have hv_in_rc : lcpTreeL w rc ≤ v ∧ v ≤ lcpTreeR w a.m rc := by
          have := lcpTreeL_le w v; have := le_lcpTreeR w a.m v; have := le_lcpTreeR w a.m u
          by_contra hnot
          have hv_gt_R : lcpTreeR w a.m rc < v := by omega
          have hsucc := lcpTreeR_spec_succ (w := w) (m := a.m) (k := u) hu (by omega)
          have hwv_le : w v ≤ w (lcpTreeR w a.m u + 1) :=
            lcpTree_min_on_interval (w := w) (m := a.m) (k := v) (j := lcpTreeR w a.m u + 1)
              (by omega) (by omega)
          have hpred := lcpTreeL_spec_pred (w := w) (k := v) (by omega)
          rw [hLv_eq, Nat.add_sub_cancel] at hpred
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := lcpTreeL_spec_lt (w := w) (k := rc) (j := v) hv_in_rc.1 hlt
          have := lcpTree_min_on_interval h1 h2; omega
        · have := lcpTreeL_spec_lt (w := w) (k := v) (j := rc) h1 hgt
          have := lcpTree_min_on_interval hv_in_rc.1 hv_in_rc.2; omega
    · rintro ⟨h1, h2⟩
      have ⟨hL_sub, hR_sub⟩ := hlam v u hv_lt hu h1 h2
      have hrc_in : u < rc ∧ rc ≤ lcpTreeR w a.m u :=
        ⟨hu_lt_rc, by rw [hReq]; exact le_lcpTreeR w a.m rc⟩
      refine ⟨by omega, by omega, ?_⟩
      rintro rfl
      have := hlam rc u hrc hu h1 h2
      omega
  · have hLu : lcpTreeL w u = u := hLsp.2.1 hlc
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : u ≤ lcpTreeR w a.m v
      · exact ⟨h1, hle⟩
      · exfalso
        have hReq : lcpTreeR w a.m v + 1 = u := by omega
        have hsucc := lcpTreeR_spec_succ (w := w) (m := a.m) (k := v) hv_lt (by omega)
        rw [hReq] at hsucc
        have hpred := lcpTreeL_spec_pred (w := w) (k := u) (by omega)
        have hlv := lcpTreeL_le w v; have hrv := le_lcpTreeR w a.m v
        have hle_v : w v ≤ w (u - 1) :=
          lcpTree_min_on_interval (w := w) (m := a.m) (k := v) (j := u - 1) (by omega) (by omega)
        rw [hLu] at hpred; omega
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · have hRu : lcpTreeR w a.m u = u := hRsp.2.1 hrc
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : lcpTreeL w v ≤ u
      · exact ⟨hle, by omega⟩
      · exfalso
        have hLeq : lcpTreeL w v = u + 1 := by omega
        have hpred := lcpTreeL_spec_pred (w := w) (k := v) (by omega)
        rw [hLeq, Nat.add_sub_cancel] at hpred
        have hlv := lcpTreeL_le w v; have hrv := le_lcpTreeR w a.m v
        have hsucc := lcpTreeR_spec_succ (w := w) (m := a.m) (k := u) hu (by omega)
        rw [hRu] at hsucc
        have hle_v : w v ≤ w (u + 1) :=
          lcpTree_min_on_interval (w := w) (m := a.m) (k := v) (j := u + 1) (by omega) (by omega)
        omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

/-- Strict ancestors appear strictly later in `popOrder`. -/
theorem lcpTree_pop_mono {a : ColorCountArgs} {mem : ℕ → ℕ} (hv : ColorCountValid a mem)
    {v u pv pu : ℕ} (hpv : pv < a.m) (hpu : pu < a.m)
    (hspv : mem (a.popBase + pv) = v) (hspu : mem (a.popBase + pu) = u)
    (h1 : lcpTreeL (fun j => mem (a.wBase + j)) v ≤ u)
    (h2 : u ≤ lcpTreeR (fun j => mem (a.wBase + j)) a.m v) (hne : v ≠ u) : pu < pv := by
  set w := fun j => mem (a.wBase + j)
  have hsub : ∀ pv', pv' < a.m → ∀ x px, px < a.m → mem (a.popBase + px) = x →
      let v' := mem (a.popBase + pv')
      lcpTreeL w v' ≤ x → x ≤ lcpTreeR w a.m v' → x ≠ v' → px < pv' := by
    intro pv'
    induction pv' using Nat.strongRecOn with
    | ind pv' ih =>
      intro hpv' x px hpx hspx v' hx1 hx2 hne'
      have hv'_lt : v' < a.m := hv.pop_lt pv' hpv'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hLsp := hv.left_spec v' hv'_lt; dsimp only at hLsp
        change _ ≤ a.m ∧ (_ → lcpTreeL w v' = v') ∧
          (_ → _ ∧ lcpTreeL w v' = lcpTreeL w _ ∧ lcpTreeR w a.m _ + 1 = v') at hLsp
        have hlc_lt : mem (a.leftBase + v') < a.m := by
          by_contra hge
          have hEq : mem (a.leftBase + v') = a.m := by have := hLsp.1; omega
          have := hLsp.2.1 hEq; omega
        obtain ⟨⟨p', hp', hpp', hall⟩, hLeq, hReq⟩ := hLsp.2.2 hlc_lt
        have hp'_lt : p' < pv' := hall pv' hpv' rfl
        by_cases hxeq : x = mem (a.leftBase + v')
        · have : px = p' := hv.pop_inj px hpx p' hp' (hspx.trans (hxeq.trans hpp'.symm))
          omega
        · have hrec := ih p' hp'_lt hp' x px hpx hspx
          rw [hpp'] at hrec
          exact lt_trans (hrec (by omega) (by omega) hxeq) hp'_lt
      · have hRsp := hv.right_spec pv' hpv'; dsimp only at hRsp
        change mem (a.rightBase + v') ≤ a.m ∧ (_ → lcpTreeR w a.m v' = v') ∧
          (_ → _ ∧ lcpTreeL w (mem (a.rightBase + v')) = v' + 1 ∧
            lcpTreeR w a.m v' = lcpTreeR w a.m (mem (a.rightBase + v'))) at hRsp
        have hrc_lt : mem (a.rightBase + v') < a.m := by
          by_contra hge
          have hEq : mem (a.rightBase + v') = a.m := by have := hRsp.1; omega
          have := hRsp.2.1 hEq; omega
        obtain ⟨⟨q, hqlt, hqq⟩, hLeq, hReq⟩ := hRsp.2.2 hrc_lt
        change mem (a.popBase + q) = mem (a.rightBase + v') at hqq
        by_cases hxeq : x = mem (a.rightBase + v')
        · have : px = q := hv.pop_inj px hpx q (by omega) (hspx.trans (hxeq.trans hqq.symm))
          omega
        · have hrec := ih q hqlt (by omega) x px hpx hspx
          rw [hqq] at hrec
          exact lt_trans (hrec (by omega) (by omega) hxeq) hqlt
  have := hsub pv hpv u pu hpu hspu
  rw [hspv] at this
  exact this h1 h2 hne.symm

/-- Every internal node is either a root (no strict ancestors) or the left/right child of a node. -/
theorem lcpTree_root_or_child {a : ColorCountArgs} {mem : ℕ → ℕ} (hv : ColorCountValid a mem)
    {u : ℕ} :
    (∀ v < a.m, lcpTreeL (fun j => mem (a.wBase + j)) v ≤ u →
      u ≤ lcpTreeR (fun j => mem (a.wBase + j)) a.m v → v = u) ∨
    ∃ v < a.m, mem (a.leftBase + v) = u ∨ mem (a.rightBase + v) = u := by
  set w := fun j => mem (a.wBase + j)
  by_cases hex : ∃ v < a.m, lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ v ≠ u
  · right
    classical
    set S := (Finset.range a.m).filter (fun pv =>
      let v := mem (a.popBase + pv)
      lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ v ≠ u)
    have hneS : S.Nonempty := by
      obtain ⟨v, hvm, h1, h2, h3⟩ := hex
      obtain ⟨pv, hpv, hspv⟩ := hv.pop_surj v hvm
      exact ⟨pv, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpv, by simpa [hspv] using ⟨h1, h2, h3⟩⟩⟩
    set pv := S.min' hneS
    have hpvS := Finset.mem_filter.mp (Finset.min'_mem S hneS)
    have hpv_lt : pv < a.m := Finset.mem_range.mp hpvS.1
    set v := mem (a.popBase + pv)
    have hv_lt : v < a.m := hv.pop_lt pv hpv_lt
    obtain ⟨h1, h2, h3⟩ := hpvS.2
    refine ⟨v, hv_lt, ?_⟩
    rcases lt_or_gt_of_ne h3.symm with hlt | hgt
    · left
      have hLsp := hv.left_spec v hv_lt; dsimp only at hLsp
      change _ ≤ a.m ∧ (_ → lcpTreeL w v = v) ∧
        (_ → _ ∧ lcpTreeL w v = lcpTreeL w _ ∧ lcpTreeR w a.m _ + 1 = v) at hLsp
      have hlc_lt : mem (a.leftBase + v) < a.m := by
        by_contra hge
        have hEq : mem (a.leftBase + v) = a.m := by have := hLsp.1; omega
        have := hLsp.2.1 hEq; omega
      obtain ⟨⟨p', hp', hpp', hall⟩, hLeq, hReq⟩ := hLsp.2.2 hlc_lt
      have hp'_lt : p' < pv := hall pv hpv_lt rfl
      by_contra hne_lc
      have hmem : p' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp', ?_⟩
        dsimp only; rw [hpp']; exact ⟨by omega, by omega, hne_lc⟩
      have := Finset.min'_le S p' hmem; omega
    · right
      have hRsp := hv.right_spec pv hpv_lt; dsimp only at hRsp
      change mem (a.rightBase + v) ≤ a.m ∧ (_ → lcpTreeR w a.m v = v) ∧
        (_ → _ ∧ lcpTreeL w (mem (a.rightBase + v)) = v + 1 ∧
          lcpTreeR w a.m v = lcpTreeR w a.m (mem (a.rightBase + v))) at hRsp
      have hrc_lt : mem (a.rightBase + v) < a.m := by
        by_contra hge
        have hEq : mem (a.rightBase + v) = a.m := by have := hRsp.1; omega
        have := hRsp.2.1 hEq; omega
      obtain ⟨⟨q, hqlt, hqq⟩, hLeq, hReq⟩ := hRsp.2.2 hrc_lt
      change mem (a.popBase + q) = mem (a.rightBase + v) at hqq
      by_contra hne_rc
      have hmem : q ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only; rw [hqq]; exact ⟨by omega, by omega, hne_rc⟩
      have := Finset.min'_le S q hmem; omega
  · left; push Not at hex; intro v hvm h1 h2; exact hex v hvm h1 h2

/-- Every leaf `ℓ ≤ a.m` attaches directly to either `left[ℓ]` or `right[ℓ - 1]`. -/
theorem lcpTree_leaf_parent {a : ColorCountArgs} {mem : ℕ → ℕ} (hv : ColorCountValid a mem)
    {ℓ : ℕ} (hℓ : ℓ ≤ a.m) :
    (ℓ < a.m ∧ mem (a.leftBase + ℓ) = a.m) ∨
    (0 < ℓ ∧ mem (a.rightBase + (ℓ - 1)) = a.m) := by
  set w := fun j => mem (a.wBase + j)
  by_cases h0 : ℓ = 0
  · subst h0; left; refine ⟨hv.m_pos, ?_⟩
    have hLsp := hv.left_spec 0 hv.m_pos; dsimp only at hLsp
    change _ ≤ a.m ∧ (_ → lcpTreeL w 0 = 0) ∧
      (_ → _ ∧ lcpTreeL w 0 = lcpTreeL w _ ∧ lcpTreeR w a.m _ + 1 = 0) at hLsp
    by_contra hne
    have hlt : mem (a.leftBase + 0) < a.m := by have := hLsp.1; omega
    obtain ⟨_, _, hReq⟩ := hLsp.2.2 hlt; omega
  · by_cases hm : ℓ = a.m
    · subst hm; right; refine ⟨hv.m_pos, ?_⟩
      obtain ⟨p, hp, hsp⟩ := hv.pop_surj (a.m - 1) (by omega)
      have hRsp := hv.right_spec p hp; dsimp only at hRsp; rw [hsp] at hRsp
      change _ ≤ a.m ∧ (_ → lcpTreeR w a.m (a.m - 1) = a.m - 1) ∧
        (_ → _ ∧ lcpTreeL w _ = a.m - 1 + 1 ∧ lcpTreeR w a.m (a.m - 1) = lcpTreeR w a.m _) at hRsp
      by_contra hne
      have hlt : mem (a.rightBase + (a.m - 1)) < a.m := by have := hRsp.1; omega
      obtain ⟨_, hLeq, _⟩ := hRsp.2.2 hlt
      have := lcpTreeL_le w (mem (a.rightBase + (a.m - 1))); omega
    · by_cases hcmp : w (ℓ - 1) ≤ w ℓ
      · left; refine ⟨by omega, ?_⟩
        have hLsp := hv.left_spec ℓ (by omega); dsimp only at hLsp
        change _ ≤ a.m ∧ (_ → lcpTreeL w ℓ = ℓ) ∧
          (_ → _ ∧ lcpTreeL w ℓ = lcpTreeL w _ ∧ lcpTreeR w a.m _ + 1 = ℓ) at hLsp
        by_contra hne
        have hlt : mem (a.leftBase + ℓ) < a.m := by have := hLsp.1; omega
        obtain ⟨_, hLeq, hReq⟩ := hLsp.2.2 hlt
        have hL_le : lcpTreeL w ℓ ≤ ℓ - 1 := by
          have := lcpTreeL_le w (mem (a.leftBase + ℓ))
          have := le_lcpTreeR w a.m (mem (a.leftBase + ℓ)); omega
        have := lcpTreeL_spec_lt (w := w) (k := ℓ) (j := ℓ - 1) hL_le (by omega)
        omega
      · right; refine ⟨by omega, ?_⟩
        obtain ⟨p, hp, hsp⟩ := hv.pop_surj (ℓ - 1) (by omega)
        have hRsp := hv.right_spec p hp; dsimp only at hRsp; rw [hsp] at hRsp
        change _ ≤ a.m ∧ (_ → lcpTreeR w a.m (ℓ - 1) = ℓ - 1) ∧
          (_ → _ ∧ lcpTreeL w _ = ℓ - 1 + 1 ∧ lcpTreeR w a.m (ℓ - 1) = lcpTreeR w a.m _) at hRsp
        by_contra hne
        have hlt : mem (a.rightBase + (ℓ - 1)) < a.m := by have := hRsp.1; omega
        obtain ⟨_, hLeq, hReq⟩ := hRsp.2.2 hlt
        have hR_ge : ℓ ≤ lcpTreeR w a.m (ℓ - 1) := by
          have := lcpTreeL_le w (mem (a.rightBase + (ℓ - 1)))
          have := le_lcpTreeR w a.m (mem (a.rightBase + (ℓ - 1))); omega
        have := lcpTreeR_spec_le (w := w) (m := a.m) (k := ℓ - 1) (j := ℓ) (by omega) hR_ge
        omega

/-! ## Word-RAM Micro-Helpers for `colorCountProg` -/

/-- Reads `mem (base + idx)` when `idx ≠ m`, or returns `dflt` when `idx = m`. -/
def ccReadOr (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let base := d.1.1; let m := d.1.2; let idx := d.2.1; let dflt := d.2.2
  if idx = m then pure dflt else Memory.read (base + idx)

/-- Result of `ccReadOr`. -/
theorem clientResult_ccReadOr (base m idx dflt : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (ccReadOr ((base, m), (idx, dflt))) =
      if idx = m then dflt else s.mem (base + idx) := by
  unfold ccReadOr; dsimp only; split_ifs
  · exact clientResult_pure _ _
  · exact clientResult_read _ _ _

/-- State invariance of `ccReadOr`. -/
theorem clientState_ccReadOr (base m idx dflt : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (ccReadOr ((base, m), (idx, dflt))) = s := by
  unfold ccReadOr; dsimp only; split_ifs
  · exact clientState_pure _ _
  · exact clientState_read _ _ _

/-- Tuple-form state invariance of `ccReadOr`. -/
theorem clientState_ccReadOr_arg (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (ccReadOr d) = s :=
  clientState_ccReadOr d.1.1 d.1.2 d.2.1 d.2.2 s

/-- Memory cost bound for `ccReadOr`. -/
theorem memoryCost_ccReadOr_le (base m idx dflt : ℕ) (s : Memory.State) :
    memoryCost (ccReadOr ((base, m), (idx, dflt))) s ≤ 1 := by
  unfold ccReadOr; dsimp only; split_ifs
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_read]

/-- Exact Word-RAM realization of `ccReadOr`. -/
theorem ccReadOr_realizes :
    Realizes .exact ccReadOr (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => d.2.1 ≤ d.1.2 ∧ Fits w (d.1.1 + d.1.2)) (fun _ _ => 0) := by
  unfold ccReadOr
  realize []
  obtain ⟨hle, hf⟩ := h
  exact hf.of_le (by omega)

/-- Admissibility of `ccReadOr`. -/
theorem validHistory_ccReadOr {w base m idx dflt : ℕ} {s : Memory.State}
    (hle : idx ≤ m) (hfr : base + m ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (ccReadOr ((base, m), (idx, dflt)))) := by
  unfold ccReadOr; dsimp only
  exact validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun hne => validHistory_read (by omega))

/-- Updates running maximum good-ancestor weight when `cs + k' ≤ ls`. -/
def ccUpdateDepth (d : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let cur := d.1.1; let ls := d.1.2.1; let cs := d.1.2.2; let k' := d.2.1; let wu := d.2.2
  if cs + k' ≤ ls then progMax (cur, wu) else pure cur

/-- Result of `ccUpdateDepth`. -/
theorem clientResult_ccUpdateDepth (cur ls cs k' wu : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (ccUpdateDepth ((cur, ls, cs), (k', wu))) =
      if cs + k' ≤ ls then max cur wu else cur := by
  unfold ccUpdateDepth; dsimp only; split_ifs
  · exact clientResult_progMax _ _ _
  · exact clientResult_pure _ _

/-- State invariance of `ccUpdateDepth`. -/
theorem clientState_ccUpdateDepth (cur ls cs k' wu : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (ccUpdateDepth ((cur, ls, cs), (k', wu))) = s := by
  unfold ccUpdateDepth; dsimp only; split_ifs
  · exact clientState_progMax _ _ _
  · exact clientState_pure _ _

/-- Memory cost of `ccUpdateDepth` (pure arithmetic, `0` memory operations). -/
theorem memoryCost_ccUpdateDepth (cur ls cs k' wu : ℕ) (s : Memory.State) :
    memoryCost (ccUpdateDepth ((cur, ls, cs), (k', wu))) s = 0 := by
  unfold ccUpdateDepth; dsimp only; split_ifs
  · exact memoryCost_progMax _ _ _
  · exact memoryCost_pure _ _

/-- Exact Word-RAM realization of `ccUpdateDepth`. -/
theorem ccUpdateDepth_realizes :
    Realizes .exact ccUpdateDepth (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.2.2 + d.2.1)) (fun _ _ => 0) := by
  unfold ccUpdateDepth
  realize [progMax_realizes]
  exact h

/-- Admissibility of `ccUpdateDepth`. -/
theorem validHistory_ccUpdateDepth (w cur ls cs k' wu : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (ccUpdateDepth ((cur, ls, cs), (k', wu)))) := by
  unfold ccUpdateDepth; dsimp only
  exact validHistory_ite (fun _ => validHistory_progMax w _ _ _)
    (fun _ => validHistory_pure _ _ _)

/-- Writes `val` to `leafBase + leafIdx` when `child = m`, or to `nodeBase + child` otherwise. -/
def ccWriteChild (d : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog Unit :=
  let nodeBase := d.1.1; let leafBase := d.1.2.1; let m := d.1.2.2
  let child := d.2.1; let leafIdx := d.2.2.1; let val := d.2.2.2
  if child = m then Memory.write (leafBase + leafIdx) val
  else Memory.write (nodeBase + child) val

/-- Resulting state of `ccWriteChild`. -/
theorem clientState_ccWriteChild (nodeBase leafBase m child leafIdx val : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (ccWriteChild ((nodeBase, leafBase, m), (child, leafIdx, val))) =
      if child = m then ⟨Function.update s.mem (leafBase + leafIdx) val, s.frontier⟩
      else ⟨Function.update s.mem (nodeBase + child) val, s.frontier⟩ := by
  unfold ccWriteChild; dsimp only; split_ifs <;> exact clientState_write _ _ _ _

/-- Memory cost of `ccWriteChild`. -/
theorem memoryCost_ccWriteChild (nodeBase leafBase m child leafIdx val : ℕ)
    (s : Memory.State) :
    memoryCost (ccWriteChild ((nodeBase, leafBase, m), (child, leafIdx, val))) s = 1 := by
  unfold ccWriteChild; dsimp only; split_ifs <;> exact memoryCost_write _ _ _

/-- Exact Word-RAM realization of `ccWriteChild`. -/
theorem ccWriteChild_realizes :
    Realizes .exact ccWriteChild (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => d.2.1 ≤ d.1.2.2 ∧ d.2.2.1 ≤ d.1.2.2 ∧
        Fits w (d.1.1 + d.1.2.2) ∧ Fits w (d.1.2.1 + d.1.2.2 + 1)) (fun _ _ => 0) := by
  unfold ccWriteChild
  realize []
  all_goals
    obtain ⟨h1, h2, hfn, hfl⟩ := h
    first | exact hfn.of_le (by omega) | exact hfl.of_le (by omega)

/-- Admissibility of `ccWriteChild`. -/
theorem validHistory_ccWriteChild {w nodeBase leafBase m child leafIdx val : ℕ}
    {s : Memory.State} (hc : child ≤ m) (hl : leafIdx ≤ m)
    (hnode : nodeBase + m ≤ s.frontier) (hleaf : leafBase + m + 1 ≤ s.frontier)
    (hfv : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (ccWriteChild ((nodeBase, leafBase, m), (child, leafIdx, val)))) := by
  unfold ccWriteChild; dsimp only
  exact validHistory_ite (fun _ => validHistory_write (by omega) hfv)
    (fun hne => validHistory_write (by omega) hfv)

end Papers.arxiv_1810_02099

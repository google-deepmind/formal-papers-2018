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

public import Papers.arxiv_1810_02099.Palindromic
public import Papers.arxiv_1810_02099.WordRAM.LCPTree
public import Papers.arxiv_1810_02099.WordRAM.StringProgs

import CslibFrontier.Tactic.Realize

/-!
# Shared Word-RAM Helpers and Bottom-Up LCP-Tree DP for Theorem 3 (`LPALCF`)

Provides reusable Word-RAM arithmetic/LCP helpers (`progMax`, `progMin`,
`lcpLen_le_getElem_lcpArray`, `le_lcpLen_of_forall_le_lcpArray`) together with the bottom-up
LCP Cartesian-tree dynamic program (`palDpLoop`) used by `Theorem3Palindromic.lean` to compute
`maxCrossLcp (oddHalves x) (oddHalves y)` and `maxCrossLcp (evenHalves x) (evenHalves y)` in
`O(|x| + |y|)` Word-RAM operations.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray Cslib.Algorithms.Lean.Palindrome
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Zero-cost Word-RAM `max` and `min` helpers -/

/-- Zero-memory-cost `Memory.Prog` returning `max p.1 p.2`. -/
def progMax (p : ℕ × ℕ) : Memory.Prog ℕ :=
  if p.1 ≤ p.2 then pure p.2 else pure p.1

/-- Zero-memory-cost `Memory.Prog` returning `min p.1 p.2`. -/
def progMin (p : ℕ × ℕ) : Memory.Prog ℕ :=
  if p.1 ≤ p.2 then pure p.1 else pure p.2

/-- `progMax` evaluates to `max a b`. -/
theorem clientResult_progMax (s : Memory.State) (a b : ℕ) :
    (Memory.spec 0).clientResult s (progMax (a, b)) = max a b := by
  unfold progMax; dsimp only
  by_cases h : a ≤ b
  · rw [ite_eq_left h, clientResult_pure, max_eq_right h]
  · rw [ite_eq_right h, clientResult_pure, max_eq_left (Nat.le_of_not_ge h)]

/-- `progMax` does not modify memory state. -/
theorem clientState_progMax (s : Memory.State) (a b : ℕ) :
    (Memory.spec 0).clientState s (progMax (a, b)) = s := by
  unfold progMax; dsimp only
  by_cases h : a ≤ b
  · rw [ite_eq_left h, clientState_pure]
  · rw [ite_eq_right h, clientState_pure]

/-- `progMax` incurs zero memory cost. -/
theorem memoryCost_progMax (s : Memory.State) (a b : ℕ) :
    memoryCost (progMax (a, b)) s = 0 := by
  unfold progMax; dsimp only
  by_cases h : a ≤ b
  · rw [ite_eq_left h, memoryCost_pure]
  · rw [ite_eq_right h, memoryCost_pure]

/-- `progMax` is unconditionally admissible at any word width. -/
theorem validHistory_progMax (w : ℕ) (s : Memory.State) (a b : ℕ) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (progMax (a, b))) := by
  unfold progMax; dsimp only
  exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)

/-- Exact Word-RAM realization of `progMax` with zero work and trivial precondition. -/
theorem progMax_realizes :
    Realizes .exact progMax (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold progMax
  realize

/-- `progMin` evaluates to `min a b`. -/
theorem clientResult_progMin (s : Memory.State) (a b : ℕ) :
    (Memory.spec 0).clientResult s (progMin (a, b)) = min a b := by
  unfold progMin; dsimp only
  by_cases h : a ≤ b
  · rw [ite_eq_left h, clientResult_pure, min_eq_left h]
  · rw [ite_eq_right h, clientResult_pure, min_eq_right (Nat.le_of_not_ge h)]

/-- `progMin` does not modify memory state. -/
theorem clientState_progMin (s : Memory.State) (a b : ℕ) :
    (Memory.spec 0).clientState s (progMin (a, b)) = s := by
  unfold progMin; dsimp only
  by_cases h : a ≤ b
  · rw [ite_eq_left h, clientState_pure]
  · rw [ite_eq_right h, clientState_pure]

/-- `progMin` incurs zero memory cost. -/
theorem memoryCost_progMin (s : Memory.State) (a b : ℕ) :
    memoryCost (progMin (a, b)) s = 0 := by
  unfold progMin; dsimp only
  by_cases h : a ≤ b
  · rw [ite_eq_left h, memoryCost_pure]
  · rw [ite_eq_right h, memoryCost_pure]

/-- `progMin` is unconditionally admissible at any word width. -/
theorem validHistory_progMin (w : ℕ) (s : Memory.State) (a b : ℕ) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (progMin (a, b))) := by
  unfold progMin; dsimp only
  exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)

/-- Exact Word-RAM realization of `progMin` with zero work and trivial precondition. -/
theorem progMin_realizes :
    Realizes .exact progMin (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold progMin
  realize

/-! ## Pure LCP-array interval lemmas -/

/-- Transitivity lower bound for `List.lcpLen`. -/
theorem le_lcpLen_trans {α : Type*} [DecidableEq α] {u v w : List α} {d : ℕ}
    (h1 : d ≤ List.lcpLen u v) (h2 : d ≤ List.lcpLen v w) :
    d ≤ List.lcpLen u w := by
  rw [List.le_lcpLen_iff] at h1 h2 ⊢
  exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem getElem_eq_of_idx_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

/-- In a suffix array `sa` of `T`, the LCP of suffixes at ranks `a < b` is bounded above by every
LCP-array entry `(lcpArray T sa)[k + 1]` for `a ≤ k < b`. -/
theorem lcpLen_le_getElem_lcpArray {T sa : List ℕ} (hsa : IsSuffixArray T sa)
    {a b k : ℕ} (hab : a ≤ k) (hkb : k < b) (hb : b < sa.length) :
    List.lcpLen (T.drop sa[a]) (T.drop sa[b]) ≤
      (lcpArray T sa)[k + 1]'(by rw [length_lcpArray]; omega) := by
  rw [getElem_lcpArray_of_pos T sa (by rw [length_lcpArray]; omega) (Nat.succ_pos k)]
  have h1 : T.drop sa[a] ≤ T.drop sa[k] := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hsa.drop_lt_drop hlt (by omega)).le
  have h2 : T.drop sa[k + 1] ≤ T.drop sa[b] := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkb) with heq | hlt
    · exact le_of_eq (congrArg T.drop (getElem_eq_of_idx_eq (by omega) hb heq))
    · exact (hsa.drop_lt_drop hlt hb).le
  have h3 : T.drop sa[k] ≤ T.drop sa[k + 1] :=
    (hsa.drop_lt_drop (Nat.lt_succ_self k) (by omega)).le
  exact le_trans (List.lcpLen_le_lcpLen_of_le_of_le_right h1 (le_trans h3 h2))
    (List.lcpLen_le_lcpLen_of_le_of_le_left h3 h2)

/-- If every LCP-array entry `(lcpArray T sa)[k + 1]` for `a ≤ k < b` is at least `d`, then
`d ≤ List.lcpLen (T.drop sa[a]) (T.drop sa[b])`. -/
theorem le_lcpLen_of_forall_le_lcpArray {T sa : List ℕ} {a b d : ℕ}
    (hab : a < b) (hb : b < sa.length)
    (hmin : ∀ (k : ℕ), a ≤ k → (hkb : k < b) →
      d ≤ (lcpArray T sa)[k + 1]'(by rw [length_lcpArray]; omega)) :
    d ≤ List.lcpLen (T.drop sa[a]) (T.drop sa[b]) := by
  have hgo : ∀ (t : ℕ) (hlt : a + t + 1 < sa.length),
      (∀ (k : ℕ), a ≤ k → (hkt : k ≤ a + t) →
        d ≤ (lcpArray T sa)[k + 1]'(by rw [length_lcpArray]; omega)) →
      d ≤ List.lcpLen (T.drop sa[a]) (T.drop sa[a + t + 1]) := by
    intro t; induction t with
    | zero =>
      intro hlt hall
      have h0 := hall a le_rfl (by omega)
      rw [getElem_lcpArray_of_pos T sa (by rw [length_lcpArray]; omega) (Nat.succ_pos a)] at h0
      exact h0
    | succ t ih =>
      intro hlt hall
      have h1 := ih (by omega) (fun k hk1 hk2 => hall k hk1 (by omega))
      have h2 := hall (a + t + 1) (by omega) (by omega)
      rw [getElem_lcpArray_of_pos T sa (by rw [length_lcpArray]; omega) (by omega)] at h2
      have h12 : d ≤ List.lcpLen (T.drop sa[a]) (T.drop (sa[a + t + 1 + 1]'(by omega))) :=
        le_lcpLen_trans h1 h2
      have heq : sa[a + (t + 1) + 1]'hlt = sa[a + t + 1 + 1]'(by omega) :=
        getElem_eq_of_idx_eq hlt (by omega) (by omega)
      rwa [heq]
  have hfin := hgo (b - a - 1) (by omega) (fun k hk1 hk2 => hmin k hk1 (by omega))
  have heq : sa[b]'hb = sa[a + (b - a - 1) + 1]'(by omega) :=
    getElem_eq_of_idx_eq hb (by omega) (by omega)
  rwa [heq]

/-! ## Alphabet-compression invariance and Cartesian-tree DP optimality -/

/-- Order/equality-preserving character relabeling preserves `List.lcpLen` of corresponding
factors. -/
theorem lcpLen_extract_eq_of_char_iff {x y x' y' : List ℕ}
    (hxlen : x'.length = x.length) (hylen : y'.length = y.length)
    (hiff : ∀ (i : ℕ) (hi : i < x.length) (j : ℕ) (hj : j < y.length),
      x'[i]'(by omega) = y'[j]'(by omega) ↔ x[i]! = y[j]!)
    {i j rx ry : ℕ} (hrx : i + rx ≤ x.length) (hry : j + ry ≤ y.length) :
    List.lcpLen (x'.extract i (i + rx)) (y'.extract j (j + ry)) =
      List.lcpLen (x.extract i (i + rx)) (y.extract j (j + ry)) := by
  have htake : ∀ k, k ≤ rx → k ≤ ry →
      ((x'.extract i (i + rx)).take k = (y'.extract j (j + ry)).take k ↔
        (x.extract i (i + rx)).take k = (y.extract j (j + ry)).take k) := by
    intro k hkx hky
    have hlen1 : ((x'.extract i (i + rx)).take k).length = k := by
      rw [List.length_take, length_extract_of_le x' (by omega)]; omega
    have hlen2 : ((y'.extract j (j + ry)).take k).length = k := by
      rw [List.length_take, length_extract_of_le y' (by omega)]; omega
    have hlen3 : ((x.extract i (i + rx)).take k).length = k := by
      rw [List.length_take, length_extract_of_le x hrx]; omega
    have hlen4 : ((y.extract j (j + ry)).take k).length = k := by
      rw [List.length_take, length_extract_of_le y hry]; omega
    constructor <;> intro heq <;> apply List.ext_getElem (by omega) <;> intro t ht _
    · have h1 := congrArg (fun l => l[t]?) heq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      have h2 := Option.some.inj h1
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] at h2 ⊢
      have h3 := (hiff (i + t) (by omega) (j + t) (by omega)).mp h2
      simpa [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i + t < x.length),
        List.getElem?_eq_getElem (by omega : j + t < y.length)] using h3
    · have h1 := congrArg (fun l => l[t]?) heq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      have h2 := Option.some.inj h1
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] at h2 ⊢
      have h3 : x[i + t]! = y[j + t]! := by
        simpa [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i + t < x.length),
          List.getElem?_eq_getElem (by omega : j + t < y.length)] using h2
      exact (hiff (i + t) (by omega) (j + t) (by omega)).mpr h3
  apply le_antisymm
  · set k := List.lcpLen (x'.extract i (i + rx)) (y'.extract j (j + ry))
    have hkx : k ≤ rx := by
      have := List.lcpLen_le_length_left (x'.extract i (i + rx)) (y'.extract j (j + ry))
      rw [length_extract_of_le x' (by omega)] at this; omega
    have hky : k ≤ ry := by
      have := List.lcpLen_le_length_right (x'.extract i (i + rx)) (y'.extract j (j + ry))
      rw [length_extract_of_le y' (by omega)] at this; omega
    rw [List.le_lcpLen_iff]
    refine ⟨by rw [length_extract_of_le x hrx]; omega, by rw [length_extract_of_le y hry]; omega,
      (htake k hkx hky).mp (List.le_lcpLen_iff.mp (le_refl k)).2.2⟩
  · set k := List.lcpLen (x.extract i (i + rx)) (y.extract j (j + ry))
    have hkx : k ≤ rx := by
      have := List.lcpLen_le_length_left (x.extract i (i + rx)) (y.extract j (j + ry))
      rw [length_extract_of_le x hrx] at this; omega
    have hky : k ≤ ry := by
      have := List.lcpLen_le_length_right (x.extract i (i + rx)) (y.extract j (j + ry))
      rw [length_extract_of_le y hry] at this; omega
    rw [List.le_lcpLen_iff]
    refine ⟨by rw [length_extract_of_le x' (by omega)]; omega,
      by rw [length_extract_of_le y' (by omega)]; omega,
      (htake k hkx hky).mpr (List.le_lcpLen_iff.mp (le_refl k)).2.2⟩

/-- Maximum over a half-open integer interval `[l, l + len)`. -/
def rangeMax (f : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => max (rangeMax f l len) (f (l + len))

private theorem rangeMax_spec (f : ℕ → ℕ) (l len : ℕ) :
    (∀ t, l ≤ t → t < l + len → f t ≤ rangeMax f l len) ∧
    (rangeMax f l len = 0 ∨ ∃ t, l ≤ t ∧ t < l + len ∧ f t = rangeMax f l len) := by
  induction len with
  | zero => exact ⟨fun _ h1 h2 => by omega, Or.inl rfl⟩
  | succ len ih =>
    unfold rangeMax
    refine ⟨fun t ht1 ht2 => ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt
      · exact le_max_right _ _
      · exact le_trans (ih.1 t ht1 hlt) (le_max_left _ _)
    · rcases le_total (rangeMax f l len) (f (l + len)) with hle | hge
      · rw [max_eq_right hle]
        exact Or.inr ⟨l + len, by omega, by omega, rfl⟩
      · rw [max_eq_left hge]
        rcases ih.2 with h0 | ⟨t, ht1, ht2, hteq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨t, ht1, by omega, hteq⟩

private theorem rangeMax_split (f : ℕ → ℕ) {l mid r : ℕ} (h1 : l ≤ mid) (h2 : mid ≤ r) :
    rangeMax f l (r - l) = max (rangeMax f l (mid - l)) (rangeMax f mid (r - mid)) := by
  apply le_antisymm
  · rcases (rangeMax_spec f l (r - l)).2 with h0 | ⟨t, ht1, ht2, hteq⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [← hteq]
      by_cases htm : t < mid
      · exact le_trans ((rangeMax_spec f l (mid - l)).1 t ht1 (by omega)) (le_max_left _ _)
      · exact le_trans ((rangeMax_spec f mid (r - mid)).1 t (by omega) (by omega))
          (le_max_right _ _)
  · refine max_le ?_ ?_
    · rcases (rangeMax_spec f l (mid - l)).2 with h0 | ⟨t, ht1, ht2, hteq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [← hteq]; exact (rangeMax_spec f l (r - l)).1 t ht1 (by omega)
    · rcases (rangeMax_spec f mid (r - mid)).2 with h0 | ⟨t, ht1, ht2, hteq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [← hteq]; exact (rangeMax_spec f l (r - l)).1 t (by omega) (by omega)

private theorem rangeMax_singleton (f : ℕ → ℕ) (k : ℕ) : rangeMax f k 1 = f k := by
  simp [rangeMax]

/-- Pairwise cross-LCP characterization via LCP Cartesian-tree dynamic programming. -/
theorem lcpTree_dp_eq_maxCrossLcp {x' y' : List ℕ} {s1 s2 : ℕ} {sa : List ℕ}
    {rx ry : ℕ → ℕ}
    (hrx : ∀ i < x'.length, i + rx i ≤ x'.length)
    (hry : ∀ j < y'.length, j + ry j ≤ y'.length)
    (hsa : IsSuffixArray (x' ++ [s1] ++ y' ++ [s2]) sa)
    {best : ℕ} :
    let T := x' ++ [s1] ++ y' ++ [s2]
    let nx := x'.length
    let ny := y'.length
    let M := nx + ny + 2
    let m := nx + ny + 1
    let w : ℕ → ℕ := fun k => if hk : k + 1 < M then
      (lcpArray T sa)[k + 1]'(by
        rw [length_lcpArray, hsa.length_eq]; simp only [List.length_append,
          List.length_singleton]; omega) else 0
    let leafRx : ℕ → ℕ := fun ℓ =>
      if hℓ : ℓ < M then
        let pos := sa[ℓ]'(by
          rw [hsa.length_eq]; simp only [List.length_append, List.length_singleton]; omega)
        if pos < nx then rx pos else 0
      else 0
    let leafRy : ℕ → ℕ := fun ℓ =>
      if hℓ : ℓ < M then
        let pos := sa[ℓ]'(by
          rw [hsa.length_eq]; simp only [List.length_append, List.length_singleton]; omega)
        if nx + 1 ≤ pos ∧ pos < nx + 1 + ny then ry (pos - (nx + 1)) else 0
      else 0
    let nodeVal : ℕ → ℕ := fun u =>
      min (w u) (min (rangeMax leafRx (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u))
        (rangeMax leafRy (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)))
    (∀ u < m, nodeVal u ≤ best) →
    (best = 0 ∨ ∃ u < m, nodeVal u = best) →
    best = maxCrossLcp
      ((List.range nx).map (fun i => x'.extract i (i + rx i)))
      ((List.range ny).map (fun j => y'.extract j (j + ry j))) := by
  intro T nx ny M m w leafRx leafRy nodeVal hle_best hach
  have hTlen : T.length = M := by simp [T, M, nx, ny]; omega
  have hsa_len : sa.length = M := by rw [hsa.length_eq, hTlen]
  have hpair_eq : ∀ i < nx, ∀ j < ny,
      List.lcpLen (x'.extract i (i + rx i)) (y'.extract j (j + ry j)) =
        min (List.lcpLen (T.drop i) (T.drop (nx + 1 + j))) (min (rx i) (ry j)) := fun i hi j hj =>
    lcpLen_extract_eq_min_lcpLen_drop (hrx i hi) (hry j hj)
  apply le_antisymm
  · rcases hach with rfl | ⟨u, hu, hueq⟩
    · exact Nat.zero_le _
    · by_cases hb0 : best = 0
      · rw [hb0]; exact Nat.zero_le _
      · rw [← hueq] at hb0 ⊢
        set L := lcpTreeL w u
        set R := lcpTreeR w m u
        have hLu_le : L ≤ u := lcpTreeL_le w u
        have hu_le_R : u ≤ R := le_lcpTreeR w m u
        have hRu_lt : R < m := lcpTreeR_lt hu
        have hnv : nodeVal u =
            min (w u) (min (rangeMax leafRx L (R + 2 - L)) (rangeMax leafRy L (R + 2 - L))) := rfl
        have hrx_pos : 0 < rangeMax leafRx L (R + 2 - L) := by rw [hnv] at hb0; omega
        have hry_pos : 0 < rangeMax leafRy L (R + 2 - L) := by rw [hnv] at hb0; omega
        obtain ⟨a, ha1, ha2, haeq⟩ :
            ∃ a, L ≤ a ∧ a < L + (R + 2 - L) ∧ leafRx a = rangeMax leafRx L (R + 2 - L) := by
          rcases (rangeMax_spec leafRx L (R + 2 - L)).2 with h0 | h
          · omega
          · exact h
        obtain ⟨b, hb1, hb2, hbeq⟩ :
            ∃ b, L ≤ b ∧ b < L + (R + 2 - L) ∧ leafRy b = rangeMax leafRy L (R + 2 - L) := by
          rcases (rangeMax_spec leafRy L (R + 2 - L)).2 with h0 | h
          · omega
          · exact h
        have haM : a < M := by omega
        have hbM : b < M := by omega
        set i := sa[a]'(by omega)
        set pj := sa[b]'(by omega)
        have hi_lt : i < nx := by
          by_contra hge
          have : leafRx a = 0 := by
            simp only [leafRx, haM, ↓reduceDIte]
            exact ite_eq_right hge
          omega
        have hpj_bd : nx + 1 ≤ pj ∧ pj < nx + 1 + ny := by
          by_contra hnot
          have : leafRy b = 0 := by
            simp only [leafRy, hbM, ↓reduceDIte]
            exact ite_eq_right hnot
          omega
        set j := pj - (nx + 1)
        have hj_lt : j < ny := by omega
        have hpj_eq : pj = nx + 1 + j := by omega
        have hrx_eq : rx i = rangeMax leafRx L (R + 2 - L) := by
          have h1 : leafRx a = rx i := by
            simp only [leafRx, haM, ↓reduceDIte]
            exact ite_eq_left hi_lt
          exact h1.symm.trans haeq
        have hry_eq : ry j = rangeMax leafRy L (R + 2 - L) := by
          have h1 : leafRy b = ry j := by
            simp only [leafRy, hbM, ↓reduceDIte]
            exact ite_eq_left hpj_bd
          exact h1.symm.trans hbeq
        have hab_ne : a ≠ b := fun h => by
          have : i = pj := by simp only [i, pj, h]
          omega
        have hwu_le_lcp : w u ≤ List.lcpLen (T.drop i) (T.drop (nx + 1 + j)) := by
          rcases lt_or_gt_of_ne hab_ne with hlt | hgt
          · have hmin := le_lcpLen_of_forall_le_lcpArray (T := T) (sa := sa) hlt (by omega)
              (fun k hk1 hk2 => by
                have hwk := lcpTree_min_on_interval (w := w) (m := m) (k := u) (j := k)
                  (by omega) (by omega)
                have hkM : k + 1 < M := by omega
                simpa only [w, hkM, ↓reduceDIte] using hwk)
            simpa only [i, pj, hpj_eq] using hmin
          · have hmin := le_lcpLen_of_forall_le_lcpArray (T := T) (sa := sa) hgt (by omega)
              (fun k hk1 hk2 => by
                have hwk := lcpTree_min_on_interval (w := w) (m := m) (k := u) (j := k)
                  (by omega) (by omega)
                have hkM : k + 1 < M := by omega
                simpa only [w, hkM, ↓reduceDIte] using hwk)
            rw [List.lcpLen_comm] at hmin
            simpa only [i, pj, hpj_eq] using hmin
        have hle_pair : nodeVal u ≤
            List.lcpLen (x'.extract i (i + rx i)) (y'.extract j (j + ry j)) := by
          rw [hpair_eq i hi_lt j hj_lt, hnv, ← hrx_eq, ← hry_eq]
          omega
        have hmem_x : x'.extract i (i + rx i) ∈
            (List.range nx).map (fun t => x'.extract t (t + rx t)) :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩
        have hmem_y : y'.extract j (j + ry j) ∈
            (List.range ny).map (fun t => y'.extract t (t + ry t)) :=
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩
        exact le_trans hle_pair (lcpLen_le_maxCrossLcp hmem_x hmem_y)
  · by_cases hpos : maxCrossLcp
        ((List.range nx).map (fun i => x'.extract i (i + rx i)))
        ((List.range ny).map (fun j => y'.extract j (j + ry j))) = 0
    · rw [hpos]; exact Nat.zero_le _
    · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ :=
        exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero hpos)
      rw [← hlcp]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hfy
      rw [List.mem_range] at hi hj
      rw [hpair_eq i hi j hj]
      have hiT : i < T.length := by omega
      have hjT : nx + 1 + j < T.length := by omega
      obtain ⟨a, ha, hasa⟩ := hsa.exists_getElem_eq (i := i) hiT
      obtain ⟨b, hb, hbsa⟩ := hsa.exists_getElem_eq (i := nx + 1 + j) hjT
      have haM : a < M := by omega
      have hbM : b < M := by omega
      have hab_ne : a ≠ b := fun h => by subst h; omega
      have hrx_a : leafRx a = rx i := by simp [leafRx, haM, hasa, hi]
      have hbd_y : nx + 1 ≤ nx + 1 + j ∧ nx + 1 + j < nx + 1 + ny := by omega
      have hry_b : leafRy b = ry j := by
        simp only [leafRy, hbM, ↓reduceDIte, hbsa, hbd_y, and_self, ↓reduceIte,
          Nat.add_sub_cancel_left]
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · obtain ⟨u, hum, hLu, hau, hub, hRu, _⟩ :=
          lcpTree_exists_lca (w := w) hlt (by omega : b ≤ m)
        have hlcp_le : List.lcpLen (T.drop i) (T.drop (nx + 1 + j)) ≤ w u := by
          have h1 := lcpLen_le_getElem_lcpArray (T := T) hsa hau hub (by omega)
          have huM : u + 1 < M := by omega
          simpa only [hasa, hbsa, w, huM, ↓reduceDIte] using h1
        have hrx_le := (rangeMax_spec leafRx (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)).1
          a hLu (by omega)
        have hry_le := (rangeMax_spec leafRy (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)).1
          b (by omega) (by omega)
        rw [hrx_a] at hrx_le; rw [hry_b] at hry_le
        exact le_trans (by dsimp only [nodeVal]; omega) (hle_best u hum)
      · obtain ⟨u, hum, hLu, hbu, hua, hRu, _⟩ :=
          lcpTree_exists_lca (w := w) hgt (by omega : a ≤ m)
        have hlcp_le : List.lcpLen (T.drop i) (T.drop (nx + 1 + j)) ≤ w u := by
          have h1 := lcpLen_le_getElem_lcpArray (T := T) hsa hbu hua (by omega)
          rw [List.lcpLen_comm] at h1
          have huM : u + 1 < M := by omega
          simpa only [hasa, hbsa, w, huM, ↓reduceDIte] using h1
        have hrx_le := (rangeMax_spec leafRx (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)).1
          a (by omega) (by omega)
        have hry_le := (rangeMax_spec leafRy (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)).1
          b hLu (by omega)
        rw [hrx_a] at hrx_le; rw [hry_b] at hry_le
        exact le_trans (by dsimp only [nodeVal]; omega) (hle_best u hum)

/-- Dropping the empty trailing center `evenHalf x x.length = []` preserves `maxCrossLcp`. -/
theorem maxCrossLcp_evenHalves_eq_range (x y : List ℕ) :
    maxCrossLcp (evenHalves x) (evenHalves y) =
      maxCrossLcp
        ((List.range x.length).map (fun i => x.extract i (i + radius x (2 * i))))
        ((List.range y.length).map (fun j => y.extract j (j + radius y (2 * j)))) := by
  apply le_antisymm
  · by_cases h0 : maxCrossLcp (evenHalves x) (evenHalves y) = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
      rw [← hlcp]
      obtain ⟨i, hi, rfl⟩ := mem_evenHalves.mp hfx
      obtain ⟨j, hj, rfl⟩ := mem_evenHalves.mp hfy
      by_cases hix : i < x.length
      · by_cases hjy : j < y.length
        · exact lcpLen_le_maxCrossLcp
            (List.mem_map.mpr ⟨i, List.mem_range.mpr hix, rfl⟩)
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hjy, rfl⟩)
        · have hj_eq : j = y.length := by omega
          subst hj_eq
          have hr : radius y (2 * y.length) = 0 := by
            have := add_radius_le_length y (c := 2 * y.length) (by omega); omega
          simp [hr, List.lcpLen_nil_right]
      · have hi_eq : i = x.length := by omega
        subst hi_eq
        have hr : radius x (2 * x.length) = 0 := by
          have := add_radius_le_length x (c := 2 * x.length) (by omega); omega
        simp [hr, List.lcpLen_nil_left]
  · by_cases h0 : maxCrossLcp
        ((List.range x.length).map (fun i => x.extract i (i + radius x (2 * i))))
        ((List.range y.length).map (fun j => y.extract j (j + radius y (2 * j)))) = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
      rw [← hlcp]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hfy
      rw [List.mem_range] at hi hj
      exact lcpLen_le_maxCrossLcp
        (mem_evenHalves.mpr ⟨i, by omega, rfl⟩)
        (mem_evenHalves.mpr ⟨j, by omega, rfl⟩)

/-! ## Word-RAM bottom-up DP pass (`palLeafRead`, `palChildRead`, `palDpStep`, `palDpLoop`) -/

private def palLeafRead (p : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let nx := p.1.1
  let ny := p.1.2.1
  let base := p.1.2.2
  let leaf := p.2
  let M := nx + ny + 2
  let pos ← Memory.read (base + 6 * M + leaf)
  if pos < nx then do
    let ro ← Memory.read (base + (2 * pos + 1))
    let re ← Memory.read (base + 2 * pos)
    pure ((ro + 1, 0), (re, 0))
  else if nx + 1 ≤ pos then
    if pos < nx + 1 + ny then do
      let j := pos - (nx + 1)
      let ro ← Memory.read (base + 2 * M + (2 * j + 1))
      let re ← Memory.read (base + 2 * M + 2 * j)
      pure ((0, ro + 1), (0, re))
    else
      pure ((0, 0), (0, 0))
  else
    pure ((0, 0), (0, 0))

private def palChildRead (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let nx := p.1.1
  let ny := p.1.2.1
  let base := p.1.2.2
  let child := p.2.1
  let leaf := p.2.2
  let M := nx + ny + 2
  let m := nx + ny + 1
  if child < m then do
    let xO ← Memory.read (base + 12 * M + child)
    let yO ← Memory.read (base + 13 * M + child)
    let xE ← Memory.read (base + 14 * M + child)
    let yE ← Memory.read (base + 15 * M + child)
    pure ((xO, yO), (xE, yE))
  else
    palLeafRead ((nx, ny, base), leaf)

private def palDpStep (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let nx := p.1.1
  let ny := p.1.2.1
  let base := p.1.2.2
  let idx := p.2.1
  let bestOdd := p.2.2.1
  let bestEven := p.2.2.2
  let M := nx + ny + 2
  let k ← Memory.read (base + 11 * M + idx)
  let lc ← Memory.read (base + 9 * M + k)
  let rc ← Memory.read (base + 10 * M + k)
  let lv ← palChildRead ((nx, ny, base), (lc, k))
  let rv ← palChildRead ((nx, ny, base), (rc, k + 1))
  let mxO ← progMax (lv.1.1, rv.1.1)
  let myO ← progMax (lv.1.2, rv.1.2)
  let mxE ← progMax (lv.2.1, rv.2.1)
  let myE ← progMax (lv.2.2, rv.2.2)
  Memory.write (base + 12 * M + k) mxO
  Memory.write (base + 13 * M + k) myO
  Memory.write (base + 14 * M + k) mxE
  Memory.write (base + 15 * M + k) myE
  let depth ← Memory.read (base + 8 * M + 1 + k)
  let minO1 ← progMin (mxO, myO)
  let candO ← progMin (depth, minO1)
  let minE1 ← progMin (mxE, myE)
  let candE ← progMin (depth, minE1)
  let bestOdd' ← progMax (bestOdd, candO)
  let bestEven' ← progMax (bestEven, candE)
  pure (idx + 1, bestOdd', bestEven')

/-- Bottom-up LCP-tree dynamic programming loop computing
`(nx + ny + 1, maxCrossLcp (oddHalves x) (oddHalves y), maxCrossLcp (evenHalves x) (evenHalves y))`.
-/
def palDpLoop (p : ℕ × ℕ × ℕ) : Memory.Prog (ℕ × ℕ × ℕ) :=
  iterate palDpStep p (p.1 + p.2.1 + 1) (0, 0, 0)

private theorem clientState_palChildRead (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (palChildRead p) = s := by
  unfold palChildRead; dsimp only; split_ifs
  · simp only [StateTransitionSpec.clientState, client_simps]
  · unfold palLeafRead; dsimp only; rw [clientState_bind_read]; split_ifs <;>
      simp only [StateTransitionSpec.clientState, client_simps]

private theorem palLeafRead_realizes :
    Realizes .exact palLeafRead (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s =>
        let nx := p.1.1; let ny := p.1.2.1; let base := p.1.2.2; let M := nx + ny + 2
        p.2 < M ∧
        (∀ i < nx, s.mem (base + (2 * i + 1)) ≤ nx) ∧
        (∀ j < ny, s.mem (base + 2 * M + (2 * j + 1)) ≤ ny) ∧
        Fits w (base + 32 * M + 5))
      (fun _ _ => 0) := by
  unfold palLeafRead
  realize
  all_goals
    obtain ⟨hleaf, hrx, hry, hfit⟩ := h
    first
      | exact hfit.of_le (by omega)
      | exact hfit.of_le (by
          have := hrx (s.mem (d.1.2.2 + 6 * (d.1.1 + d.1.2.1 + 2) + d.2)) (by omega); omega)
      | exact hfit.of_le (by
          have := hry (s.mem (d.1.2.2 + 6 * (d.1.1 + d.1.2.1 + 2) + d.2) - (d.1.1 + 1)) (by omega)
          omega)
      | omega

private theorem palChildRead_realizes :
    Realizes .exact palChildRead (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s =>
        let nx := p.1.1; let ny := p.1.2.1; let base := p.1.2.2; let M := nx + ny + 2
        p.2.2 < M ∧
        (∀ i < nx, s.mem (base + (2 * i + 1)) ≤ nx) ∧
        (∀ j < ny, s.mem (base + 2 * M + (2 * j + 1)) ≤ ny) ∧
        Fits w (base + 32 * M + 5))
      (fun _ _ => 0) := by
  unfold palChildRead
  realize [palLeafRead_realizes]
  all_goals
    obtain ⟨hleaf, hrx, hry, hfit⟩ := h
    first
      | exact hleaf | exact hrx | exact hry | exact hfit
      | exact hfit.of_le (by omega)

private theorem palDpStep_realizes :
    Realizes .exact palDpStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p s =>
        let nx := p.1.1; let ny := p.1.2.1; let base := p.1.2.2
        let M := nx + ny + 2; let m := nx + ny + 1
        p.2.1 < m ∧
        s.mem (base + 11 * M + p.2.1) < m ∧
        (∀ i < nx, s.mem (base + (2 * i + 1)) ≤ nx) ∧
        (∀ j < ny, s.mem (base + 2 * M + (2 * j + 1)) ≤ ny) ∧
        Fits w (base + 32 * M + 5))
      (fun _ _ => 0) := by
  unfold palDpStep
  realize [palChildRead_realizes, progMax_realizes, progMin_realizes]
  all_goals
    obtain ⟨hidx, hk, hrx, hry, hfit⟩ := h
    first
      | trivial
      | (intro i hi; rw [clientState_palChildRead]; exact hrx i hi)
      | (intro j hj; rw [clientState_palChildRead]; exact hry j hj)
      | exact hfit.of_le (by omega)
      | omega

/-- Exact Word-RAM realization of `palDpLoop` with `nx + ny + 1` control work. -/
theorem palDpLoop_realizes :
    Realizes .exact palDpLoop (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p s =>
        let nx := p.1; let ny := p.2.1; let base := p.2.2
        let M := nx + ny + 2; let m := nx + ny + 1
        (∀ q < m, s.mem (base + 11 * M + q) < m) ∧
        (∀ i < nx, s.mem (base + (2 * i + 1)) ≤ nx) ∧
        (∀ j < ny, s.mem (base + 2 * M + (2 * j + 1)) ≤ ny) ∧
        Fits w (base + 32 * M + 5))
      (fun p _ => p.1 + p.2.1 + 1) := by
  unfold palDpLoop
  realize [palDpStep_realizes]
  · exact h.2.2.2.of_le (by omega)
  · obtain ⟨hpop, hrx, hry, hfit⟩ := h
    let nx := d.1; let ny := d.2.1; let base := d.2.2
    let M := nx + ny + 2; let m := nx + ny + 1
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ × ℕ) u => st.1 + rem = m ∧
        (∀ addr, (addr < base + 12 * M ∨ base + 16 * M ≤ addr) → u.mem addr = s.mem addr))
      (fun rem st u ⟨hsum, hpres⟩ => ?_) ⟨Nat.zero_add _, fun _ _ => rfl⟩
    have hu_k : u.mem (base + 11 * M + st.1) < m := by
      rw [hpres _ (by omega)]; exact hpop st.1 (by omega)
    dsimp only
    refine ⟨⟨by omega, hu_k, fun i hi => by rw [hpres _ (by omega)]; exact hrx i hi,
      fun j hj => by rw [hpres _ (by omega)]; exact hry j hj, hfit⟩, ?_⟩
    unfold palDpStep; dsimp only
    rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
      clientState_bind_read, clientResult_bind_read, clientState_bind_read,
      clientResult_bind, clientState_bind, clientState_palChildRead,
      clientResult_bind, clientState_bind, clientState_palChildRead,
      clientResult_bind, clientState_bind, clientState_progMax,
      clientResult_bind, clientState_bind, clientState_progMax,
      clientResult_bind, clientState_bind, clientState_progMax,
      clientResult_bind, clientState_bind, clientState_progMax,
      clientResult_bind_write, clientState_bind_write,
      clientResult_bind_write, clientState_bind_write,
      clientResult_bind_write, clientState_bind_write,
      clientResult_bind_write, clientState_bind_write,
      clientResult_bind_read, clientState_bind_read,
      clientResult_bind, clientState_bind, clientState_progMin,
      clientResult_bind, clientState_bind, clientState_progMin,
      clientResult_bind, clientState_bind, clientState_progMin,
      clientResult_bind, clientState_bind, clientState_progMin,
      clientResult_bind, clientState_bind, clientState_progMax,
      clientResult_bind, clientState_bind, clientState_progMax,
      clientResult_pure, clientState_pure]
    refine ⟨by omega, fun addr haddr => ?_⟩
    dsimp only
    rw [Function.update_of_ne (by dsimp only [M, m, nx, ny, base] at hu_k haddr ⊢; omega),
      Function.update_of_ne (by dsimp only [M, m, nx, ny, base] at hu_k haddr ⊢; omega),
      Function.update_of_ne (by dsimp only [M, m, nx, ny, base] at hu_k haddr ⊢; omega),
      Function.update_of_ne (by dsimp only [M, m, nx, ny, base] at hu_k haddr ⊢; omega)]
    exact hpres addr haddr

private theorem palLeafRead_spec {nx ny base leaf : ℕ} {x y : List ℕ} {sa : List ℕ}
    {s : Memory.State}
    (hsa_len : sa.length = nx + ny + 2) (hleaf : leaf < nx + ny + 2)
    (hradX : ∀ c ≤ 2 * nx, s.mem (base + c) = radius x c)
    (hradY : ∀ c ≤ 2 * ny, s.mem (base + 2 * (nx + ny + 2) + c) = radius y c)
    (hsa_mem : ∀ r (hr : r < nx + ny + 2),
      s.mem (base + 6 * (nx + ny + 2) + r) = sa[r]'(by omega)) :
    let pos := sa[leaf]'(by omega)
    let res := (Memory.spec 0).clientResult s (palLeafRead ((nx, ny, base), leaf))
    res = (
      (if pos < nx then radius x (2 * pos + 1) + 1 else 0,
       if nx + 1 ≤ pos ∧ pos < nx + 1 + ny then radius y (2 * (pos - (nx + 1)) + 1) + 1 else 0),
      (if pos < nx then radius x (2 * pos) else 0,
       if nx + 1 ≤ pos ∧ pos < nx + 1 + ny then radius y (2 * (pos - (nx + 1))) else 0)) ∧
    (Memory.spec 0).clientState s (palLeafRead ((nx, ny, base), leaf)) = s ∧
    memoryCost (palLeafRead ((nx, ny, base), leaf)) s ≤ 3 := by
  unfold palLeafRead; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
    clientResult_read, clientState_read, hsa_mem leaf hleaf]
  by_cases h1 : sa[leaf] < nx
  · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read, clientResult_pure,
      clientState_bind_read, clientState_bind_read, clientState_pure,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, memoryCost_pure,
      hradX (2 * sa[leaf] + 1) (by omega), hradX (2 * sa[leaf]) (by omega)]
    have hnot : ¬ (nx + 1 ≤ sa[leaf] ∧ sa[leaf] < nx + 1 + ny) := by omega
    refine ⟨?_, rfl, by omega⟩
    simp only [h1, hnot, ↓reduceIte]
  · rw [ite_eq_right h1]
    by_cases h2 : nx + 1 ≤ sa[leaf]
    · rw [ite_eq_left h2]
      by_cases h3 : sa[leaf] < nx + 1 + ny
      · rw [ite_eq_left h3, clientResult_bind_read, clientResult_bind_read, clientResult_pure,
          clientState_bind_read, clientState_bind_read, clientState_pure,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, memoryCost_pure,
          hradY (2 * (sa[leaf] - (nx + 1)) + 1) (by omega),
          hradY (2 * (sa[leaf] - (nx + 1))) (by omega)]
        have hok : nx + 1 ≤ sa[leaf] ∧ sa[leaf] < nx + 1 + ny := ⟨h2, h3⟩
        refine ⟨?_, rfl, by omega⟩
        simp only [h1, hok, and_self, ↓reduceIte]
      · rw [ite_eq_right h3, clientResult_pure, clientState_pure, memoryCost_pure]
        have hnot : ¬ (nx + 1 ≤ sa[leaf] ∧ sa[leaf] < nx + 1 + ny) := by omega
        refine ⟨?_, rfl, by omega⟩
        simp only [h1, hnot, ↓reduceIte]
    · rw [ite_eq_right h2, clientResult_pure, clientState_pure, memoryCost_pure]
      have hnot : ¬ (nx + 1 ≤ sa[leaf] ∧ sa[leaf] < nx + 1 + ny) := by omega
      refine ⟨?_, rfl, by omega⟩
      simp only [h1, hnot, ↓reduceIte]

/-- Full functional specification and linear cost bound of `palDpLoop`. -/
theorem palDpLoop_spec {nx ny base : ℕ} {x y x' y' sa : List ℕ} {s : Memory.State}
    (hxl : x.length = nx) (hyl : y.length = ny) (hx'l : x'.length = nx) (hy'l : y'.length = ny)
    (hchar_iff : ∀ (i : ℕ) (hi : i < nx) (j : ℕ) (hj : j < ny),
      x'[i]'(by omega) = y'[j]'(by omega) ↔ x[i]! = y[j]!)
    (hsa : IsSuffixArray (x' ++ [nx + ny + 1] ++ y' ++ [nx + ny + 2]) sa)
    (hradX : ∀ c ≤ 2 * nx, s.mem (base + c) = radius x c)
    (hradY : ∀ c ≤ 2 * ny, s.mem (base + 2 * (nx + ny + 2) + c) = radius y c)
    (hsa_mem : ∀ r (hr : r < nx + ny + 2),
      s.mem (base + 6 * (nx + ny + 2) + r) =
        sa[r]'(by rw [hsa.length_eq]; simp [hx'l, hy'l]; omega))
    (hlcp_mem : ∀ k (hk : k < nx + ny + 1),
      s.mem (base + 8 * (nx + ny + 2) + 1 + k) =
        (lcpArray (x' ++ [nx + ny + 1] ++ y' ++ [nx + ny + 2]) sa)[k + 1]'(by
          rw [length_lcpArray, hsa.length_eq]; simp [hx'l, hy'l]; omega))
    (hpop_lt : ∀ p < nx + ny + 1, s.mem (base + 11 * (nx + ny + 2) + p) < nx + ny + 1)
    (hpop_inj : ∀ p₁ < nx + ny + 1, ∀ p₂ < nx + ny + 1,
      s.mem (base + 11 * (nx + ny + 2) + p₁) = s.mem (base + 11 * (nx + ny + 2) + p₂) → p₁ = p₂)
    (hpop_surj : ∀ k < nx + ny + 1, ∃ p < nx + ny + 1, s.mem (base + 11 * (nx + ny + 2) + p) = k)
    (hlt_left : ∀ k < nx + ny + 1,
      let w := fun j => s.mem (base + 8 * (nx + ny + 2) + 1 + j)
      let lc := s.mem (base + 9 * (nx + ny + 2) + k)
      lc ≤ nx + ny + 1 ∧
      (lc = nx + ny + 1 → lcpTreeL w k = k) ∧
      (lc < nx + ny + 1 →
        (∃ p' < nx + ny + 1, s.mem (base + 11 * (nx + ny + 2) + p') = lc ∧
          ∀ p < nx + ny + 1, s.mem (base + 11 * (nx + ny + 2) + p) = k → p' < p) ∧
        lcpTreeL w k = lcpTreeL w lc ∧ lcpTreeR w (nx + ny + 1) lc + 1 = k))
    (hlt_right : ∀ p < nx + ny + 1,
      let w := fun j => s.mem (base + 8 * (nx + ny + 2) + 1 + j)
      let k := s.mem (base + 11 * (nx + ny + 2) + p)
      let rc := s.mem (base + 10 * (nx + ny + 2) + k)
      rc ≤ nx + ny + 1 ∧
      (rc = nx + ny + 1 → lcpTreeR w (nx + ny + 1) k = k) ∧
      (rc < nx + ny + 1 →
        (∃ p' < p, s.mem (base + 11 * (nx + ny + 2) + p') = rc) ∧
        lcpTreeL w rc = k + 1 ∧ lcpTreeR w (nx + ny + 1) k = lcpTreeR w (nx + ny + 1) rc)) :
    let res := (Memory.spec 0).clientResult s (palDpLoop (nx, ny, base))
    res.2.1 = maxCrossLcp (oddHalves x) (oddHalves y) ∧
    res.2.2 = maxCrossLcp (evenHalves x) (evenHalves y) ∧
    memoryCost (palDpLoop (nx, ny, base)) s ≤ 16 * (nx + ny + 1) := by
  subst hx'l; subst hy'l
  let M := x'.length + y'.length + 2
  let m := x'.length + y'.length + 1
  let T := x' ++ [x'.length + y'.length + 1] ++ y' ++ [x'.length + y'.length + 2]
  have hTlen : T.length = M := by simp [T, M]; omega
  have hsa_len : sa.length = M := by rw [hsa.length_eq, hTlen]
  let w : ℕ → ℕ := fun k => if hk : k + 1 < M then
    (lcpArray T sa)[k + 1]'(by rw [length_lcpArray, hsa_len]; exact hk) else 0
  have hw_eq : ∀ k < m, s.mem (base + 8 * M + 1 + k) = w k := fun k hk => by
    have hkM : k + 1 < M := by omega
    rw [hlcp_mem k hk]; simp only [w, hkM, ↓reduceDIte]; rfl
  have hL_eq : ∀ k < m, lcpTreeL (fun j => s.mem (base + 8 * M + 1 + j)) k = lcpTreeL w k :=
    fun k hk => lcpTreeL_eq_of_bounds (lcpTreeL_le _ k)
      (fun j hj1 hj2 => by
        rw [hw_eq k hk, hw_eq j (by omega)]
        exact lcpTreeL_spec_lt hj1 hj2)
      (fun hpos => by
        rw [hw_eq k hk, hw_eq (lcpTreeL w k - 1) (by have := lcpTreeL_le w k; omega)]
        exact lcpTreeL_spec_pred hpos)
  have hR_eq : ∀ k < m, lcpTreeR (fun j => s.mem (base + 8 * M + 1 + j)) m k = lcpTreeR w m k :=
    fun k hk => lcpTreeR_eq_of_bounds (le_lcpTreeR _ m k) (lcpTreeR_lt hk)
      (fun j hj1 hj2 => by
        rw [hw_eq k hk, hw_eq j (by have := lcpTreeR_lt (w := w) hk; omega)]
        exact lcpTreeR_spec_le hj1 hj2)
      (fun hsucc => by
        rw [hw_eq k hk, hw_eq _ hsucc]
        exact lcpTreeR_spec_succ hk hsucc)
  let leafRxO : ℕ → ℕ := fun ℓ =>
    if hℓ : ℓ < M then
      let pos := sa[ℓ]'(by omega)
      if pos < x'.length then radius x (2 * pos + 1) + 1 else 0
    else 0
  let leafRyO : ℕ → ℕ := fun ℓ =>
    if hℓ : ℓ < M then
      let pos := sa[ℓ]'(by omega)
      if x'.length + 1 ≤ pos ∧ pos < x'.length + 1 + y'.length then
        radius y (2 * (pos - (x'.length + 1)) + 1) + 1 else 0
    else 0
  let leafRxE : ℕ → ℕ := fun ℓ =>
    if hℓ : ℓ < M then
      let pos := sa[ℓ]'(by omega)
      if pos < x'.length then radius x (2 * pos) else 0
    else 0
  let leafRyE : ℕ → ℕ := fun ℓ =>
    if hℓ : ℓ < M then
      let pos := sa[ℓ]'(by omega)
      if x'.length + 1 ≤ pos ∧ pos < x'.length + 1 + y'.length then
        radius y (2 * (pos - (x'.length + 1))) else 0
    else 0
  let dpRxO : ℕ → ℕ := fun u => rangeMax leafRxO (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)
  let dpRyO : ℕ → ℕ := fun u => rangeMax leafRyO (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)
  let dpRxE : ℕ → ℕ := fun u => rangeMax leafRxE (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)
  let dpRyE : ℕ → ℕ := fun u => rangeMax leafRyE (lcpTreeL w u) (lcpTreeR w m u + 2 - lcpTreeL w u)
  let candO : ℕ → ℕ := fun u => min (w u) (min (dpRxO u) (dpRyO u))
  let candE : ℕ → ℕ := fun u => min (w u) (min (dpRxE u) (dpRyE u))
  have hdp_inv := iterate_invariant_of palDpStep (x'.length, y'.length, base)
    (fun rem (st : ℕ × ℕ × ℕ) u =>
      st.1 + rem = m ∧
      (∀ q < st.1,
        let node := s.mem (base + 11 * M + q)
        u.mem (base + 12 * M + node) = dpRxO node ∧
        u.mem (base + 13 * M + node) = dpRyO node ∧
        u.mem (base + 14 * M + node) = dpRxE node ∧
        u.mem (base + 15 * M + node) = dpRyE node) ∧
      (∀ q < st.1, candO (s.mem (base + 11 * M + q)) ≤ st.2.1) ∧
      (st.2.1 = 0 ∨ ∃ q < st.1, candO (s.mem (base + 11 * M + q)) = st.2.1) ∧
      (∀ q < st.1, candE (s.mem (base + 11 * M + q)) ≤ st.2.2) ∧
      (st.2.2 = 0 ∨ ∃ q < st.1, candE (s.mem (base + 11 * M + q)) = st.2.2) ∧
      (∀ addr, (addr < base + 12 * M ∨ base + 16 * M ≤ addr) → u.mem addr = s.mem addr))
    (fun rem st u ⟨hsum, hdp, hbO_le, hbO_ach, hbE_le, hbE_ach, hpres⟩ => by
      have hp_lt : st.1 < m := by omega
      have hu_radX : ∀ j ≤ 2 * x'.length, u.mem (base + j) = radius x j := fun j hj =>
        (hpres _ (by omega)).trans (hradX j hj)
      have hu_radY : ∀ j ≤ 2 * y'.length, u.mem (base + 2 * M + j) = radius y j := fun j hj =>
        (hpres _ (by omega)).trans (hradY j hj)
      have hu_sa : ∀ r (hr : r < M), u.mem (base + 6 * M + r) = sa[r]'(by omega) := fun r hr =>
        (hpres _ (by omega)).trans (hsa_mem r hr)
      let k := s.mem (base + 11 * M + st.1)
      have hk_lt : k < m := hpop_lt st.1 hp_lt
      have hu_k : u.mem (base + 11 * M + st.1) = k := hpres _ (by omega)
      let lc := s.mem (base + 9 * M + k)
      let rc := s.mem (base + 10 * M + k)
      have hu_lc : u.mem (base + 9 * M + k) = lc := hpres _ (by omega)
      have hu_rc : u.mem (base + 10 * M + k) = rc := hpres _ (by omega)
      have hu_wk : u.mem (base + 8 * M + 1 + k) = w k := by
        rw [hpres _ (by omega), hw_eq k hk_lt]
      obtain ⟨hlc_le, hlc_m, hlc_lt⟩ := hlt_left k hk_lt
      obtain ⟨hrc_le, hrc_m, hrc_lt⟩ := hlt_right st.1 hp_lt
      have hlv : (Memory.spec 0).clientResult u
          (palChildRead ((x'.length, y'.length, base), (lc, k))) =
          ((rangeMax leafRxO (lcpTreeL w k) (k + 1 - lcpTreeL w k),
            rangeMax leafRyO (lcpTreeL w k) (k + 1 - lcpTreeL w k)),
           (rangeMax leafRxE (lcpTreeL w k) (k + 1 - lcpTreeL w k),
            rangeMax leafRyE (lcpTreeL w k) (k + 1 - lcpTreeL w k))) := by
        unfold palChildRead; dsimp only
        by_cases hltc : lc < m
        · rw [ite_eq_left hltc]
          obtain ⟨⟨ql, hql, hqleq, hql_lt⟩, hLlc, hRlc⟩ := hlc_lt hltc
          have hql_lt_p : ql < st.1 := hql_lt st.1 hp_lt rfl
          have hdp_l := hdp ql hql_lt_p
          dsimp only at hdp_l
          rw [hqleq] at hdp_l
          have hLk_eq : lcpTreeL w k = lcpTreeL w lc := by
            rw [← hL_eq k hk_lt, ← hL_eq lc hltc]; exact hLlc
          have hRlc_eq : lcpTreeR w m lc + 1 = k := by
            rw [← hR_eq lc hltc]; exact hRlc
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
            clientResult_bind_read, clientResult_pure]
          change ((u.mem (base + 12 * M + lc), u.mem (base + 13 * M + lc)),
            (u.mem (base + 14 * M + lc), u.mem (base + 15 * M + lc))) = _
          rw [hdp_l.1, hdp_l.2.1, hdp_l.2.2.1, hdp_l.2.2.2]
          dsimp only [dpRxO, dpRyO, dpRxE, dpRyE]
          rw [hLk_eq, show lcpTreeR w m lc + 2 - lcpTreeL w lc = k + 1 - lcpTreeL w lc by omega]
        · rw [ite_eq_right hltc]
          have hlc_eq : lc = m := by dsimp only [M, m, lc] at hlc_le hltc ⊢; omega
          have hLk_k : lcpTreeL w k = k := by rw [← hL_eq k hk_lt]; exact hlc_m hlc_eq
          have hlr := palLeafRead_spec hsa_len (by omega : k < M) hu_radX hu_radY hu_sa
          rw [hlr.1, hLk_k, show k + 1 - k = 1 by omega, rangeMax_singleton, rangeMax_singleton,
            rangeMax_singleton, rangeMax_singleton]
          simp only [leafRxO, leafRyO, leafRxE, leafRyE, show k < M by omega, ↓reduceDIte]
      have hrv : (Memory.spec 0).clientResult u
          (palChildRead ((x'.length, y'.length, base), (rc, k + 1))) =
          ((rangeMax leafRxO (k + 1) (lcpTreeR w m k + 1 - k),
            rangeMax leafRyO (k + 1) (lcpTreeR w m k + 1 - k)),
           (rangeMax leafRxE (k + 1) (lcpTreeR w m k + 1 - k),
            rangeMax leafRyE (k + 1) (lcpTreeR w m k + 1 - k))) := by
        unfold palChildRead; dsimp only
        by_cases hrtc : rc < m
        · rw [ite_eq_left hrtc]
          obtain ⟨⟨qr, hqr, hqreq⟩, hLrc, hRrc⟩ := hrc_lt hrtc
          have hdp_r := hdp qr hqr
          dsimp only at hdp_r
          rw [hqreq] at hdp_r
          have hLrc_eq : lcpTreeL w rc = k + 1 := by rw [← hL_eq rc hrtc]; exact hLrc
          have hRk_eq : lcpTreeR w m k = lcpTreeR w m rc := by
            rw [← hR_eq k hk_lt, ← hR_eq rc hrtc]; exact hRrc
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
            clientResult_bind_read, clientResult_pure]
          change ((u.mem (base + 12 * M + rc), u.mem (base + 13 * M + rc)),
            (u.mem (base + 14 * M + rc), u.mem (base + 15 * M + rc))) = _
          rw [hdp_r.1, hdp_r.2.1, hdp_r.2.2.1, hdp_r.2.2.2]
          dsimp only [dpRxO, dpRyO, dpRxE, dpRyE]
          rw [hLrc_eq, hRk_eq,
            show lcpTreeR w m rc + 2 - (k + 1) = lcpTreeR w m rc + 1 - k by omega]
        · rw [ite_eq_right hrtc]
          have hrc_eq : rc = m := by dsimp only [M, m, k, rc] at hrc_le hrtc ⊢; omega
          have hRk_k : lcpTreeR w m k = k := by rw [← hR_eq k hk_lt]; exact hrc_m hrc_eq
          have hlr := palLeafRead_spec hsa_len (by omega : k + 1 < M) hu_radX hu_radY hu_sa
          rw [hlr.1, hRk_k, show k + 1 - k = 1 by omega, rangeMax_singleton, rangeMax_singleton,
            rangeMax_singleton, rangeMax_singleton]
          simp only [leafRxO, leafRyO, leafRxE, leafRyE, show k + 1 < M by omega, ↓reduceDIte]
      have hLk_le : lcpTreeL w k ≤ k := lcpTreeL_le w k
      have hk_le_R : k ≤ lcpTreeR w m k := le_lcpTreeR w m k
      have hcomb : ∀ f : ℕ → ℕ,
          max (rangeMax f (lcpTreeL w k) (k + 1 - lcpTreeL w k))
              (rangeMax f (k + 1) (lcpTreeR w m k + 1 - k)) =
            rangeMax f (lcpTreeL w k) (lcpTreeR w m k + 2 - lcpTreeL w k) := fun f => by
        have := rangeMax_split f (l := lcpTreeL w k) (mid := k + 1) (r := lcpTreeR w m k + 2)
          (by omega) (by omega)
        simpa only [show lcpTreeR w m k + 2 - (k + 1) = lcpTreeR w m k + 1 - k by omega] using
          this.symm
      unfold palDpStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hu_k,
        clientResult_bind_read, clientState_bind_read, hu_lc,
        clientResult_bind_read, clientState_bind_read, hu_rc,
        clientResult_bind, clientState_bind, hlv, clientState_palChildRead,
        clientResult_bind, clientState_bind, hrv, clientState_palChildRead,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax]
      simp only [hcomb]
      rw [clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_read, clientState_bind_read]
      dsimp only
      have hwk_after :
          Function.update (Function.update (Function.update (Function.update u.mem
            (base + 12 * M + k) (dpRxO k)) (base + 13 * M + k) (dpRyO k))
            (base + 14 * M + k) (dpRxE k)) (base + 15 * M + k) (dpRyE k)
            (base + 8 * M + 1 + k) = w k := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu_wk]
      rw [hwk_after,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_pure, clientState_pure]
      refine ⟨by omega, fun q hq => ?_, fun q hq => ?_, ?_, fun q hq => ?_, ?_,
        fun addr haddr => ?_⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | hqlt
        · dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_self]
          · rw [Function.update_self]
        · have hne : s.mem (base + 11 * M + q) ≠ k := fun heq => by
            have := hpop_inj q (by omega) st.1 hp_lt heq; omega
          have hqltm : s.mem (base + 11 * M + q) < m := hpop_lt q (by omega)
          have hqdp := hdp q hqlt
          dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hqdp.1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hqdp.2.1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hqdp.2.2.1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hqdp.2.2.2
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | hqlt
        · exact le_max_right _ _
        · exact le_trans (hbO_le q hqlt) (le_max_left _ _)
      · rcases le_total st.2.1 (candO k) with hle | hge
        · rw [max_eq_right hle]; exact Or.inr ⟨st.1, Nat.lt_succ_self _, rfl⟩
        · rw [max_eq_left hge]
          rcases hbO_ach with h0 | ⟨q, hq, hqeq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨q, Nat.lt_succ_of_lt hq, hqeq⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | hqlt
        · exact le_max_right _ _
        · exact le_trans (hbE_le q hqlt) (le_max_left _ _)
      · rcases le_total st.2.2 (candE k) with hle | hge
        · rw [max_eq_right hle]; exact Or.inr ⟨st.1, Nat.lt_succ_self _, rfl⟩
        · rw [max_eq_left hge]
          rcases hbE_ach with h0 | ⟨q, hq, hqeq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨q, Nat.lt_succ_of_lt hq, hqeq⟩
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr haddr)
    (n := m) (a := (0, 0, 0)) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), Or.inl rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), Or.inl rfl, fun _ _ => rfl⟩
  have hdp_cost : memoryCost (palDpLoop (x'.length, y'.length, base)) s ≤ 16 * m := by
    have hchild_cost : ∀ c l u,
        memoryCost (palChildRead ((x'.length, y'.length, base), (c, l))) u ≤ 4 :=
      fun c l u => by
        unfold palChildRead; dsimp only; split_ifs
        · rw [memoryCost_bind', memoryCost_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
        · unfold palLeafRead; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read]
          split_ifs
          · rw [memoryCost_bind', memoryCost_read, clientState_read,
              memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]; omega
          · rw [memoryCost_bind', memoryCost_read, clientState_read,
              memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]; omega
          · rw [memoryCost_pure]; omega
          · rw [memoryCost_pure]; omega
    unfold palDpLoop; dsimp only
    exact memoryCost_iterate_le_of palDpStep 16 (x'.length, y'.length, base) (fun st u => by
      unfold palDpStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', clientState_palChildRead,
        memoryCost_bind', clientState_palChildRead,
        memoryCost_bind', memoryCost_progMax, clientState_progMax,
        memoryCost_bind', memoryCost_progMax, clientState_progMax,
        memoryCost_bind', memoryCost_progMax, clientState_progMax,
        memoryCost_bind', memoryCost_progMax, clientState_progMax,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_progMin, clientState_progMin,
        memoryCost_bind', memoryCost_progMin, clientState_progMin,
        memoryCost_bind', memoryCost_progMin, clientState_progMin,
        memoryCost_bind', memoryCost_progMin, clientState_progMin,
        memoryCost_bind', memoryCost_progMax, clientState_progMax,
        memoryCost_bind', memoryCost_progMax, clientState_progMax,
        memoryCost_pure]
      have hc1 := hchild_cost (u.mem (base + 9 * M + u.mem (base + 11 * M + st.1)))
        (u.mem (base + 11 * M + st.1)) u
      have hc2 := hchild_cost (u.mem (base + 10 * M + u.mem (base + 11 * M + st.1)))
        (u.mem (base + 11 * M + st.1) + 1) u
      dsimp only [M] at hc1 hc2; omega) m (0, 0, 0) s
  let res := (Memory.spec 0).clientResult s
    (iterate palDpStep (x'.length, y'.length, base) m (0, 0, 0))
  have hres1_eq : res.1 = m := by have := hdp_inv.1; omega
  have hodd_eq : res.2.1 = maxCrossLcp (oddHalves x) (oddHalves y) := by
    have h1 := lcpTree_dp_eq_maxCrossLcp (x' := x') (y' := y')
      (s1 := x'.length + y'.length + 1) (s2 := x'.length + y'.length + 2)
      (rx := fun i => radius x (2 * i + 1) + 1) (ry := fun j => radius y (2 * j + 1) + 1)
      (fun i hi => by have := add_radius_le_length x (c := 2 * i + 1) (by omega); omega)
      (fun j hj => by have := add_radius_le_length y (c := 2 * j + 1) (by omega); omega)
      hsa (best := res.2.1)
      (fun u hu => by
        obtain ⟨q, hq, hqeq⟩ := hpop_surj u hu
        have hle := hdp_inv.2.2.1 q (by omega)
        rwa [hqeq] at hle)
      (by
        rcases hdp_inv.2.2.2.1 with h0 | ⟨q, hq, hqeq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨s.mem (base + 11 * M + q), hpop_lt q (by omega), hqeq⟩)
    rw [h1]
    apply le_antisymm
    · by_cases h0 : maxCrossLcp
          ((List.range x'.length).map (fun i => x'.extract i (i + (radius x (2 * i + 1) + 1))))
          ((List.range y'.length).map (fun j => y'.extract j (j + (radius y (2 * j + 1) + 1)))) = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
        rw [← hlcp]
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hfy
        rw [List.mem_range] at hi hj
        rw [lcpLen_extract_eq_of_char_iff (by omega) (by omega) (fun i hi j hj =>
            hchar_iff i (by omega) j (by omega))
          (by have := add_radius_le_length x (c := 2 * i + 1) (by omega); omega)
          (by have := add_radius_le_length y (c := 2 * j + 1) (by omega); omega)]
        exact lcpLen_le_maxCrossLcp
          (mem_oddHalves.mpr ⟨i, by omega, by rw [Nat.add_assoc]⟩)
          (mem_oddHalves.mpr ⟨j, by omega, by rw [Nat.add_assoc]⟩)
    · by_cases h0 : maxCrossLcp (oddHalves x) (oddHalves y) = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
        rw [← hlcp]
        obtain ⟨i, hi, rfl⟩ := mem_oddHalves.mp hfx
        obtain ⟨j, hj, rfl⟩ := mem_oddHalves.mp hfy
        rw [Nat.add_assoc i, Nat.add_assoc j,
          ← lcpLen_extract_eq_of_char_iff (by omega) (by omega) (fun i hi j hj =>
            hchar_iff i (by omega) j (by omega))
          (by have := add_radius_le_length x (c := 2 * i + 1) (by omega); omega)
          (by have := add_radius_le_length y (c := 2 * j + 1) (by omega); omega)]
        exact lcpLen_le_maxCrossLcp
          (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
          (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  have heven_eq : res.2.2 = maxCrossLcp (evenHalves x) (evenHalves y) := by
    have h1 := lcpTree_dp_eq_maxCrossLcp (x' := x') (y' := y')
      (s1 := x'.length + y'.length + 1) (s2 := x'.length + y'.length + 2)
      (rx := fun i => radius x (2 * i)) (ry := fun j => radius y (2 * j))
      (fun i hi => by have := add_radius_le_length x (c := 2 * i) (by omega); omega)
      (fun j hj => by have := add_radius_le_length y (c := 2 * j) (by omega); omega)
      hsa (best := res.2.2)
      (fun u hu => by
        obtain ⟨q, hq, hqeq⟩ := hpop_surj u hu
        have hle := hdp_inv.2.2.2.2.1 q (by omega)
        rwa [hqeq] at hle)
      (by
        rcases hdp_inv.2.2.2.2.2.1 with h0 | ⟨q, hq, hqeq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨s.mem (base + 11 * M + q), hpop_lt q (by omega), hqeq⟩)
    rw [h1, maxCrossLcp_evenHalves_eq_range]
    apply le_antisymm
    · by_cases h0 : maxCrossLcp
          ((List.range x'.length).map (fun i => x'.extract i (i + radius x (2 * i))))
          ((List.range y'.length).map (fun j => y'.extract j (j + radius y (2 * j)))) = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
        rw [← hlcp]
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hfy
        rw [List.mem_range] at hi hj
        rw [lcpLen_extract_eq_of_char_iff (by omega) (by omega) (fun i hi j hj =>
            hchar_iff i (by omega) j (by omega))
          (by have := add_radius_le_length x (c := 2 * i) (by omega); omega)
          (by have := add_radius_le_length y (c := 2 * j) (by omega); omega)]
        exact lcpLen_le_maxCrossLcp
          (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
          (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
    · by_cases h0 : maxCrossLcp
          ((List.range x.length).map (fun i => x.extract i (i + radius x (2 * i))))
          ((List.range y.length).map (fun j => y.extract j (j + radius y (2 * j)))) = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨fx, hfx, fy, hfy, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
        rw [← hlcp]
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hfy
        rw [List.mem_range] at hi hj
        rw [← lcpLen_extract_eq_of_char_iff (by omega) (by omega) (fun i hi j hj =>
            hchar_iff i (by omega) j (by omega))
          (by have := add_radius_le_length x (c := 2 * i) (by omega); omega)
          (by have := add_radius_le_length y (c := 2 * j) (by omega); omega)]
        exact lcpLen_le_maxCrossLcp
          (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
          (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  exact ⟨hodd_eq, heven_eq, hdp_cost⟩

/-- Result components of `palDpLoop` are bounded above by `nx + ny + 2` whenever the LCP array
values are bounded above by `nx + ny + 2`. -/
theorem palDpLoop_res_le {nx ny base : ℕ} {s : Memory.State}
    (hpop_lt : ∀ p < nx + ny + 1, s.mem (base + 11 * (nx + ny + 2) + p) < nx + ny + 1)
    (hlcp_le : ∀ k < nx + ny + 1, s.mem (base + 8 * (nx + ny + 2) + 1 + k) ≤ nx + ny + 2) :
    let res := (Memory.spec 0).clientResult s (palDpLoop (nx, ny, base))
    res.2.1 ≤ nx + ny + 2 ∧ res.2.2 ≤ nx + ny + 2 := by
  let M := nx + ny + 2; let m := nx + ny + 1
  have hinv := iterate_invariant_of palDpStep (nx, ny, base)
    (fun rem (st : ℕ × ℕ × ℕ) u =>
      st.1 + rem = m ∧ st.2.1 ≤ M ∧ st.2.2 ≤ M ∧
      (∀ addr, (addr < base + 12 * M ∨ base + 16 * M ≤ addr) → u.mem addr = s.mem addr))
    (fun rem st u ⟨hsum, hb1, hb2, hpres⟩ => by
      have hk_lt : u.mem (base + 11 * M + st.1) < m := by
        rw [hpres _ (by omega)]; exact hpop_lt st.1 (by omega)
      have hwk : u.mem (base + 8 * M + 1 + u.mem (base + 11 * M + st.1)) ≤ M := by
        rw [hpres _ (by omega)]; exact hlcp_le _ hk_lt
      unfold palDpStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind, clientState_bind, clientState_palChildRead,
        clientResult_bind, clientState_bind, clientState_palChildRead,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_read, clientState_bind_read]
      dsimp only
      rw [Function.update_of_ne (by dsimp only [M, m] at hk_lt ⊢; omega),
        Function.update_of_ne (by dsimp only [M, m] at hk_lt ⊢; omega),
        Function.update_of_ne (by dsimp only [M, m] at hk_lt ⊢; omega),
        Function.update_of_ne (by dsimp only [M, m] at hk_lt ⊢; omega),
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMin, clientState_progMin,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_bind, clientState_bind, clientResult_progMax, clientState_progMax,
        clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, by dsimp only [M, m] at hwk ⊢; omega,
        by dsimp only [M, m] at hwk ⊢; omega, fun addr haddr => ?_⟩
      rw [Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega),
        Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega),
        Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega),
        Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega)]
      exact hpres addr haddr)
    (n := m) (a := (0, 0, 0)) (s := s)
    ⟨Nat.zero_add _, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl⟩
  exact ⟨hinv.2.1, hinv.2.2.1⟩

/-- Admissibility of `palDpLoop`. -/
theorem validHistory_palDpLoop {w nx ny base : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfr : s.frontier = base + (32 * (nx + ny + 2) + 5))
    (hpop_lt : ∀ p < nx + ny + 1, s.mem (base + 11 * (nx + ny + 2) + p) < nx + ny + 1)
    (hrx : ∀ i < nx, s.mem (base + (2 * i + 1)) ≤ nx)
    (hry : ∀ j < ny, s.mem (base + 2 * (nx + ny + 2) + (2 * j + 1)) ≤ ny) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (palDpLoop (nx, ny, base))) := by
  let M := nx + ny + 2; let m := nx + ny + 1
  have hfit : Fits w (base + 32 * M + 5) := hwf.frontier_fits.of_le (by omega)
  have hchild_v : ∀ (u : Memory.State) (ch l : ℕ), u.frontier = base + (32 * M + 5) → l < M →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (palChildRead ((nx, ny, base), (ch, l)))) := by
    intro u ch l hfr_u hl
    unfold palChildRead; dsimp only
    by_cases hch : ch < m
    · rw [ite_eq_left hch]
      exact validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
        (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_pure _ _ _))))
    · rw [ite_eq_right hch]
      unfold palLeafRead; dsimp only
      exact validHistory_read_bind (by omega)
        (validHistory_ite (fun _ => validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_pure _ _ _)))
          (fun _ => validHistory_ite (fun _ => validHistory_ite
            (fun _ => validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega) (validHistory_pure _ _ _)))
            (fun _ => validHistory_pure _ _ _))
            (fun _ => validHistory_pure _ _ _)))
  have hchild_fits : ∀ (u : Memory.State) (ch l : ℕ), Memory.WellFormed w u →
      (∀ i < nx, u.mem (base + (2 * i + 1)) ≤ nx) →
      (∀ j < ny, u.mem (base + 2 * M + (2 * j + 1)) ≤ ny) →
      let r := (Memory.spec 0).clientResult u (palChildRead ((nx, ny, base), (ch, l)))
      Fits w r.1.1 ∧ Fits w r.1.2 ∧ Fits w r.2.1 ∧ Fits w r.2.2 := by
    intro u ch l hwf_u hurx hury
    unfold palChildRead; dsimp only; split_ifs
    · simp only [clientResult_bind_read, clientResult_pure]
      exact ⟨hwf_u.mem_fits _, hwf_u.mem_fits _, hwf_u.mem_fits _, hwf_u.mem_fits _⟩
    · unfold palLeafRead; dsimp only; rw [clientResult_bind_read]; split_ifs
      · simp only [clientResult_bind_read, clientResult_pure]
        exact ⟨hfit.of_le (by
          have := hurx (u.mem (base + 6 * (nx + ny + 2) + l)) (by omega); omega),
          fits_zero w, hwf_u.mem_fits _, fits_zero w⟩
      · simp only [clientResult_bind_read, clientResult_pure]
        exact ⟨fits_zero w,
          hfit.of_le (by
            have := hury (u.mem (base + 6 * (nx + ny + 2) + l) - (nx + 1)) (by omega)
            dsimp only [M] at this; omega),
          fits_zero w, hwf_u.mem_fits _⟩
      · simp only [clientResult_pure]; exact ⟨fits_zero w, fits_zero w, fits_zero w, fits_zero w⟩
      · simp only [clientResult_pure]; exact ⟨fits_zero w, fits_zero w, fits_zero w, fits_zero w⟩
  have haux : ∀ rem (st : ℕ × ℕ × ℕ) (u : Memory.State), st.1 + rem = m →
      Memory.WellFormed w u → u.frontier = base + (32 * M + 5) →
      (∀ addr, (addr < base + 12 * M ∨ base + 16 * M ≤ addr) → u.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate palDpStep (nx, ny, base) rem st)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st u hsum hwf_u hfr_u hpres
      have hk_lt : u.mem (base + 11 * M + st.1) < m := by
        rw [hpres _ (by omega)]; exact hpop_lt st.1 (by omega)
      have hurx : ∀ i < nx, u.mem (base + (2 * i + 1)) ≤ nx := fun i hi => by
        rw [hpres _ (by omega)]; exact hrx i hi
      have hury : ∀ j < ny, u.mem (base + 2 * M + (2 * j + 1)) ≤ ny := fun j hj => by
        rw [hpres _ (by omega)]; exact hry j hj
      have hstep_v : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (palDpStep ((nx, ny, base), st))) := by
        unfold palDpStep; dsimp only
        refine validHistory_read_bind (by dsimp only [M, m] at hfr_u ⊢; omega)
          (validHistory_read_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega)
          (validHistory_read_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega) ?_))
        have hcf1 := hchild_fits u (u.mem (base + 9 * M + u.mem (base + 11 * M + st.1)))
          (u.mem (base + 11 * M + st.1)) hwf_u hurx hury
        refine validHistory_bind_step
          (hchild_v u _ _ hfr_u (by dsimp only [M, m] at hk_lt ⊢; omega)) ?_
        rw [clientState_palChildRead]
        have hcf2 := hchild_fits u (u.mem (base + 10 * M + u.mem (base + 11 * M + st.1)))
          (u.mem (base + 11 * M + st.1) + 1) hwf_u hurx hury
        refine validHistory_bind_step
          (hchild_v u _ _ hfr_u (by dsimp only [M, m] at hk_lt ⊢; omega)) ?_
        rw [clientState_palChildRead]
        have hmax_fit : ∀ a b, Fits w a → Fits w b → Fits w (max a b) := fun a b ha hb => by
          rcases le_total a b with h | h
          · rwa [max_eq_right h]
          · rwa [max_eq_left h]
        refine validHistory_bind_step (validHistory_progMax w u _ _) ?_
        rw [clientResult_progMax, clientState_progMax]
        refine validHistory_bind_step (validHistory_progMax w u _ _) ?_
        rw [clientResult_progMax, clientState_progMax]
        refine validHistory_bind_step (validHistory_progMax w u _ _) ?_
        rw [clientResult_progMax, clientState_progMax]
        refine validHistory_bind_step (validHistory_progMax w u _ _) ?_
        rw [clientResult_progMax, clientState_progMax]
        refine validHistory_write_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega)
          (hmax_fit _ _ hcf1.1 hcf2.1)
          (validHistory_write_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega)
            (hmax_fit _ _ hcf1.2.1 hcf2.2.1)
            (validHistory_write_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega)
              (hmax_fit _ _ hcf1.2.2.1 hcf2.2.2.1)
              (validHistory_write_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega)
                (hmax_fit _ _ hcf1.2.2.2 hcf2.2.2.2)
                (validHistory_read_bind (by dsimp only [M, m] at hk_lt hfr_u ⊢; omega) ?_))))
        refine validHistory_bind_step (validHistory_progMin w _ _ _) ?_
        refine validHistory_bind_step (validHistory_progMin w _ _ _) ?_
        refine validHistory_bind_step (validHistory_progMin w _ _ _) ?_
        refine validHistory_bind_step (validHistory_progMin w _ _ _) ?_
        refine validHistory_bind_step (validHistory_progMax w _ _ _) ?_
        refine validHistory_bind_step (validHistory_progMax w _ _ _) ?_
        exact validHistory_pure _ _ _
      refine validHistory_bind_step hstep_v ?_
      have hwf' := wellFormed_clientState hwf_u hstep_v
      have hstep_rw :
          ((Memory.spec 0).clientResult u (palDpStep ((nx, ny, base), st))).1 = st.1 + 1 ∧
          ((Memory.spec 0).clientState u (palDpStep ((nx, ny, base), st))).frontier =
            base + (32 * M + 5) ∧
          (∀ addr, (addr < base + 12 * M ∨ base + 16 * M ≤ addr) →
            ((Memory.spec 0).clientState u (palDpStep ((nx, ny, base), st))).mem addr =
              s.mem addr) := by
        unfold palDpStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read,
          clientResult_bind, clientState_bind, clientState_palChildRead,
          clientResult_bind, clientState_bind, clientState_palChildRead,
          clientResult_bind, clientState_bind, clientState_progMax,
          clientResult_bind, clientState_bind, clientState_progMax,
          clientResult_bind, clientState_bind, clientState_progMax,
          clientResult_bind, clientState_bind, clientState_progMax,
          clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write,
          clientResult_bind_read, clientState_bind_read,
          clientResult_bind, clientState_bind, clientState_progMin,
          clientResult_bind, clientState_bind, clientState_progMin,
          clientResult_bind, clientState_bind, clientState_progMin,
          clientResult_bind, clientState_bind, clientState_progMin,
          clientResult_bind, clientState_bind, clientState_progMax,
          clientResult_bind, clientState_bind, clientState_progMax,
          clientResult_pure, clientState_pure]
        refine ⟨rfl, hfr_u, fun addr haddr => ?_⟩
        dsimp only
        rw [Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega),
          Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega),
          Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega),
          Function.update_of_ne (by dsimp only [M, m] at hk_lt haddr ⊢; omega)]
        exact hpres addr haddr
      exact ih _ _ (by rw [hstep_rw.1]; omega) hwf' hstep_rw.2.1 hstep_rw.2.2
  unfold palDpLoop; dsimp only
  exact haux m (0, 0, 0) s (Nat.zero_add _) hwf hfr (fun _ _ => rfl)

end Papers.arxiv_1810_02099

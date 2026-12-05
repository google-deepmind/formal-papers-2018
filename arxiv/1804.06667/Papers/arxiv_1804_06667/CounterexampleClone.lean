module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Bartek Klin, "A
   non-regular language of infinite trees that is recognizable by a sort-wise finite algebra",
   arXiv:1804.06667, https://arxiv.org/abs/1804.06667, DOI:
   https://doi.org/10.23638/LMCS-15(4:11)2019. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06667.Classification
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# The Rank-Wise Finite Counterexample $\omega$-Clone and Main Theorem

Formalizes the construction of the counterexample $\omega$-clone `A` and the main theorem of
Bojańczyk and Klin (`arXiv:1804.06667`, Section 4, `main.tex:482-510`):

* The carrier `CounterexampleCarrier`, quotient map `counterexampleMap : Clone BinSym → A`, and
  surjectivity at every rank `n : ℕ`.
* The decision-diagram product `counterexamplePr : Clone A → A` (`main.tex:484-496`), commuting
  square `counterexamplePr_comm`, and the induced rank-wise finite, finitely generated
  $\omega$-clone `counterexampleOmegaClone` via `OmegaClone.ofSurj` (`main.tex:501-508`).
* Recognition of `denselyAntiregularLang`
  (`counterexampleOmegaClone_recognizes_denselyAntiregularLang`) and the main headline theorem
  `exists_nonregular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone` (`main.tex:510`).
* Non-degenerate witnesses showing that `denselyAntiregularLang` is neither empty nor universal,
  and that `IsRegularTreeLanguage` is inhabited by a non-trivial language of infinite binary trees.
-/

namespace Papers.arxiv_1804_06667

public section

/-! ### Carrier `A` and quotient map `h : C{a,b} → A` (`main.tex:333-342`) -/

/-- Carrier of the rank-wise finite $\omega$-clone `A` (`main.tex:333-342`): at rank `n`, it
consists of one element for Kind 1, one for Kind 2, one for Kind 3 (when `0 < n`), and one
distinct element for every Kind-4 term of rank `n`. -/
inductive CounterexampleCarrier : ℕ → Type
  /-- The equivalence class of all Kind-1 terms of rank `n`. -/
  | kind1 (n : ℕ) : CounterexampleCarrier n
  /-- The equivalence class of all Kind-2 terms of rank `n`. -/
  | kind2 (n : ℕ) : CounterexampleCarrier n
  /-- The equivalence class of all Kind-3 terms of positive rank `n`. -/
  | kind3 (n : ℕ) (hn : 0 < n) : CounterexampleCarrier n
  /-- An individual Kind-4 term of rank `n`, retained verbatim. -/
  | kind4 {n : ℕ} (t : Clone BinSym n) (h4 : termKind t = .kind4) : CounterexampleCarrier n

/-- The `TermKind` corresponding to an element of `CounterexampleCarrier n`. -/
def CounterexampleCarrier.kind {n : ℕ} : CounterexampleCarrier n → TermKind
  | .kind1 _ => .kind1
  | .kind2 _ => .kind2
  | .kind3 _ _ => .kind3
  | .kind4 _ _ => .kind4

/-- `CounterexampleCarrier` is rank-wise finite (`main.tex:334`). -/
theorem isRankWiseFinite_counterexampleCarrier : IsRankWiseFinite CounterexampleCarrier := by
  rw [isRankWiseFinite_iff]
  intro n
  have : Finite { t : Clone BinSym n // termKind t = .kind4 } := finite_kind4_terms n
  let enc : CounterexampleCarrier n →
      Fin 3 ⊕ { t : Clone BinSym n // termKind t = .kind4 } := fun c ↦
    match c with
    | .kind1 _ => .inl 0
    | .kind2 _ => .inl 1
    | .kind3 _ _ => .inl 2
    | .kind4 t h4 => .inr ⟨t, h4⟩
  have henc : Function.Injective enc := by
    intro c₁ c₂ heq
    cases c₁ <;> cases c₂ <;> cases heq
    · rfl
    · rfl
    · rfl
    · rfl
  exact Finite.of_injective enc henc

/-- The quotient map `h : Clone BinSym → CounterexampleCarrier` (`main.tex:336-341`), collapsing
Kinds 1, 2, 3 to singletons at each rank and acting as the identity on Kind 4. -/
noncomputable def counterexampleMap : RankedFun (Clone BinSym) CounterexampleCarrier :=
  fun n t ↦
    match h : termKind t with
    | .kind1 => .kind1 n
    | .kind2 => .kind2 n
    | .kind3 => .kind3 n (pos_rank_of_termKind_eq_kind3 h)
    | .kind4 => .kind4 t h

/-- `counterexampleMap` preserves the four-way kind classification. -/
@[simp]
theorem counterexampleMap_kind {n : ℕ} (t : Clone BinSym n) :
    (counterexampleMap n t).kind = termKind t := by
  unfold counterexampleMap
  split <;> rename_i h <;> simp [h, CounterexampleCarrier.kind]

/-- `counterexampleMap n t = .kind1 n` iff `termKind t = .kind1`. -/
theorem counterexampleMap_eq_kind1_iff {n : ℕ} (t : Clone BinSym n) :
    counterexampleMap n t = .kind1 n ↔ termKind t = .kind1 := by
  unfold counterexampleMap
  split <;> rename_i h <;> simp [h]

/-- `counterexampleMap n t = .kind2 n` iff `termKind t = .kind2`. -/
theorem counterexampleMap_eq_kind2_iff {n : ℕ} (t : Clone BinSym n) :
    counterexampleMap n t = .kind2 n ↔ termKind t = .kind2 := by
  unfold counterexampleMap
  split <;> rename_i h <;> simp [h]

/-- `counterexampleMap n t = .kind3 n hn` iff `termKind t = .kind3`. -/
theorem counterexampleMap_eq_kind3_iff {n : ℕ} (t : Clone BinSym n) (hn : 0 < n) :
    counterexampleMap n t = .kind3 n hn ↔ termKind t = .kind3 := by
  unfold counterexampleMap
  split <;> rename_i h <;> simp [h]

/-- `counterexampleMap n t = .kind4 r h4` iff `t = r`. -/
theorem counterexampleMap_eq_kind4_iff {n : ℕ} (t r : Clone BinSym n)
    (h4 : termKind r = .kind4) :
    counterexampleMap n t = .kind4 r h4 ↔ t = r := by
  constructor
  · intro heq
    unfold counterexampleMap at heq
    split at heq <;> cases heq
    rfl
  · rintro rfl
    unfold counterexampleMap
    split <;> rename_i h
    · rw [h] at h4; cases h4
    · rw [h] at h4; cases h4
    · rw [h] at h4; cases h4
    · rfl

/-! ### Explicit binary-tree witnesses and surjectivity of `counterexampleMap` -/

/-- The infinite full binary tree labeled everywhere by `BinSym.a`. -/
def constATree : RankedTree BinSym where
  label u := if ∀ d ∈ u, d < 2 then some ⟨2, BinSym.a⟩ else none
  root_isSome := by simp
  children_iff u i := by
    constructor
    · intro h
      split_ifs at h with hall
      · have hu : ∀ d ∈ u, d < 2 := fun d hd ↦ hall d (List.mem_append_left [i] hd)
        have hi : i < 2 := hall i (List.mem_append_right u (List.mem_singleton_self i))
        exact ⟨2, BinSym.a, by split_ifs; rfl, hi⟩
      · simp at h
    · rintro ⟨k, σ, hu, hi⟩
      split_ifs at hu with hall
      injection hu with hp
      cases hp
      have hall' : ∀ d ∈ u ++ [i], d < 2 := by
        intro d hd
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hall d hd
        · exact hi
      split_ifs
      rfl

/-- Every node of `constATree` has subtree equal to `constATree`. -/
theorem constATree_subtree {u : List ℕ} (hu : constATree.IsNode u) :
    constATree.subtree u hu = constATree := by
  have hu_bin : ∀ d ∈ u, d < 2 := (BinSym.isNode_iff_binary constATree u).mp hu
  apply RankedTree.ext
  funext w
  rw [RankedTree.subtree_label]
  change (if ∀ d ∈ u ++ w, d < 2 then some (⟨2, BinSym.a⟩ : Σ k, BinSym k) else none) =
    if ∀ d ∈ w, d < 2 then some (⟨2, BinSym.a⟩ : Σ k, BinSym k) else none
  have hiff : (∀ d ∈ u ++ w, d < 2) ↔ (∀ d ∈ w, d < 2) := by
    constructor
    · intro h d hd; exact h d (List.mem_append_right u hd)
    · intro h d hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact hu_bin d hd
      · exact h d hd
  simp only [hiff]

/-- `constATree` is a regular tree (it has only one subtree, itself). -/
theorem isRegularTree_constATree : RankedTree.IsRegularTree constATree := by
  rw [RankedTree.isRegularTree_iff]
  have hsub : (Set.range fun u : { u : List ℕ // constATree.IsNode u } ↦
      constATree.subtree u.1 u.2) ⊆ {constATree} := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact constATree_subtree hu
  exact (Set.finite_singleton constATree).subset hsub

/-- `constATree` is not densely antiregular (by Lemma 2, since it is regular). -/
theorem constATree_not_mem_denselyAntiregularLang :
    constATree ∉ denselyAntiregularLang := by
  rw [mem_denselyAntiregularLang_iff]
  exact not_isDenselyAntiregular_of_isRegularTree isRegularTree_constATree

/-- `palindromeTree` belongs to `denselyAntiregularLang` (witnessing non-emptiness). -/
theorem palindromeTree_mem_denselyAntiregularLang :
    palindromeTree ∈ denselyAntiregularLang := by
  rw [mem_denselyAntiregularLang_iff]
  exact isDenselyAntiregular_of_isAntiregular isAntiregular_palindromeTree

/-- Join two binary pre-terms `L, R : PreTerm BinSym n` under a binary root symbol `σ`. -/
private def binJoin {n : ℕ} (σ : BinSym 2) (L R : PreTerm BinSym n) : PreTerm BinSym n where
  label u :=
    match u with
    | [] => some ⟨2, .sym σ⟩
    | 0 :: w => L.label w
    | 1 :: w => R.label w
    | (_ + 2) :: _ => none
  root_isSome := rfl
  children_iff u i := by
    cases u with
    | nil =>
      simp only [List.nil_append]
      match i with
      | 0 =>
        have hL := L.root_isSome
        constructor
        · intro _; exact ⟨2, .sym σ, rfl, by omega⟩
        · intro _; exact hL
      | 1 =>
        have hR := R.root_isSome
        constructor
        · intro _; exact ⟨2, .sym σ, rfl, by omega⟩
        · intro _; exact hR
      | d + 2 =>
        constructor
        · intro h; simp at h
        · rintro ⟨k, s, h, hlt⟩; injection h with hp; cases hp; omega
    | cons d w =>
      match d with
      | 0 => exact L.children_iff w i
      | 1 => exact R.children_iff w i
      | d' + 2 =>
        constructor
        · intro h; simp at h
        · rintro ⟨_, _, h, _⟩; simp at h

/-- Right-leaning finite binary comb using ports `start, start + 1, ..., start + m` in `Fin n`. -/
private def binCombFrom (n : ℕ) : (start m : ℕ) → start + m + 1 ≤ n → PreTerm BinSym n
  | start, 0, h => PreTerm.singlePort ⟨start, by omega⟩
  | start, m + 1, h =>
    binJoin BinSym.a (PreTerm.singlePort ⟨start, by omega⟩) (binCombFrom n (start + 1) m (by omega))

private theorem binCombFrom_has_port_in_range (n start m : ℕ) (h : start + m + 1 ≤ n)
    (i : Fin n) (hlo : start ≤ i.1) (hhi : i.1 ≤ start + m) :
    ∃ u : List ℕ, (binCombFrom n start m h).label u = some ⟨0, .port i⟩ := by
  induction m generalizing start with
  | zero =>
    have hlt : start < n := by omega
    have hi_val : i.1 = start := by omega
    have hi : i = ⟨start, hlt⟩ := Fin.ext hi_val
    rw [hi]
    exact ⟨[], by simp [binCombFrom]⟩
  | succ m ih =>
    by_cases h0 : i.1 = start
    · have hlt : start < n := by omega
      have hi : i = ⟨start, hlt⟩ := Fin.ext h0
      rw [hi]
      exact ⟨[0], by simp [binCombFrom, binJoin]⟩
    · rcases ih (start + 1) (by omega) (by omega) (by omega) with ⟨u, hu⟩
      exact ⟨1 :: u, hu⟩

private theorem binCombFrom_every_subtree_hasPort (n start m : ℕ) (h : start + m + 1 ≤ n)
    (u : List ℕ) (hu : (binCombFrom n start m h).IsNode u) :
    PreTerm.HasPort ((binCombFrom n start m h).subtree u hu) := by
  induction m generalizing start u with
  | zero =>
    cases u with
    | nil =>
      exact (PreTerm.hasPort_iff _).mpr ⟨[], ⟨start, by omega⟩, by
        rw [RankedTree.subtree_label]; simp [binCombFrom]⟩
    | cons d w =>
      have hnone : (binCombFrom n start 0 h).label (d :: w) = none := by
        simp [binCombFrom]
      exact False.elim (RankedTree.not_isNode_of_label_eq_none hnone hu)
  | succ m ih =>
    cases u with
    | nil =>
      exact (PreTerm.hasPort_iff _).mpr ⟨[0], ⟨start, by omega⟩, by
        rw [RankedTree.subtree_label]; simp [binCombFrom, binJoin]⟩
    | cons d w =>
      match d with
      | 0 =>
        cases w with
        | nil =>
          exact (PreTerm.hasPort_iff _).mpr ⟨[], ⟨start, by omega⟩, by
            rw [RankedTree.subtree_label]; simp [binCombFrom, binJoin]⟩
        | cons e es =>
          have hnone : (binCombFrom n start (m + 1) h).label (0 :: e :: es) = none := by
            simp [binCombFrom, binJoin]
          exact False.elim (RankedTree.not_isNode_of_label_eq_none hnone hu)
      | 1 =>
        have hw : (binCombFrom n (start + 1) m (by omega)).IsNode w := by
          rw [RankedTree.isNode_iff_isSome] at hu ⊢
          exact hu
        rcases (PreTerm.hasPort_iff _).mp (ih (start + 1) (by omega) w hw) with ⟨z, i, hz⟩
        rw [RankedTree.subtree_label] at hz
        exact (PreTerm.hasPort_iff _).mpr ⟨z, i, by
          rw [RankedTree.subtree_label]
          exact hz⟩
      | d' + 2 =>
        have hnone : (binCombFrom n start (m + 1) h).label ((d' + 2) :: w) = none := rfl
        exact False.elim (RankedTree.not_isNode_of_label_eq_none hnone hu)

/-- Explicit Kind-1 witness in `Clone BinSym n` for every rank `n : ℕ`. -/
def kind1Witness (n : ℕ) : Clone BinSym n :=
  match n with
  | 0 => rankedTreeEquivCloneZero BinSym constATree
  | m + 1 =>
    { tree := binJoin BinSym.a (PreTerm.ofRankedTree (m + 1) constATree)
        (binCombFrom (m + 1) 0 m (by omega))
      allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun i ↦ by
        rcases binCombFrom_has_port_in_range (m + 1) 0 m (by omega) i (Nat.zero_le _)
          (by omega) with ⟨u, hu⟩
        exact ⟨1 :: u, hu⟩
      root_not_port := (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ by
        simp [binJoin] at hi }

/-- `kind1Witness n` has `termKind = .kind1`. -/
theorem termKind_kind1Witness (n : ℕ) : termKind (kind1Witness n) = .kind1 := by
  cases n with
  | zero =>
    exact (termKind_zero_eq_kind1_iff constATree).mpr
      (not_isDenselyAntiregular_of_isRegularTree isRegularTree_constATree)
  | succ m =>
    rw [termKind_eq_kind1_iff, isKind1_iff]
    have h0 : (kind1Witness (m + 1)).tree.IsNode [0] := by
      rw [RankedTree.isNode_iff_isSome]
      exact (PreTerm.ofRankedTree (m + 1) constATree).root_isSome
    have hsub : (kind1Witness (m + 1)).tree.subtree [0] h0 =
        PreTerm.ofRankedTree (m + 1) constATree := by
      apply RankedTree.ext; funext w
      rw [RankedTree.subtree_label]
      rfl
    have hnp : ¬ PreTerm.HasPort ((kind1Witness (m + 1)).tree.subtree [0] h0) := by
      rw [hsub, PreTerm.hasPort_iff]
      rintro ⟨w, i, hw⟩
      rw [PreTerm.ofRankedTree_label] at hw
      cases hl : constATree.label w with
      | none => simp [hl] at hw
      | some x =>
        rcases x with ⟨k, σ⟩
        simp only [hl, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff] at hw
        rcases hw with ⟨rfl, hsym⟩
        cases hsym
    refine ⟨[0], h0, hnp, ?_⟩
    have hrt : PreTerm.toRankedTree ((kind1Witness (m + 1)).tree.subtree [0] h0) hnp =
        constATree := by
      apply RankedTree.ext; funext w
      cases hl : constATree.label w with
      | none =>
        cases h2 : (PreTerm.toRankedTree ((kind1Witness (m + 1)).tree.subtree [0] h0)
            hnp).label w with
        | none => rfl
        | some x =>
          rcases x with ⟨ar, σ⟩
          have h3 := (PreTerm.toRankedTree_label_eq hnp w).mp h2
          rw [hsub, PreTerm.ofRankedTree_label, hl] at h3; cases h3
      | some x =>
        rcases x with ⟨ar, σ⟩
        rw [(PreTerm.toRankedTree_label_eq hnp w).mpr]
        rw [hsub, PreTerm.ofRankedTree_label, hl]; rfl
    rw [hrt]
    exact not_isDenselyAntiregular_of_isRegularTree isRegularTree_constATree

/-- Explicit Kind-2 witness in `Clone BinSym n` for every rank `n : ℕ`. -/
def kind2Witness (n : ℕ) : Clone BinSym n :=
  match n with
  | 0 => rankedTreeEquivCloneZero BinSym palindromeTree
  | m + 1 =>
    { tree := binJoin BinSym.a (PreTerm.ofRankedTree (m + 1) palindromeTree)
        (binCombFrom (m + 1) 0 m (by omega))
      allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun i ↦ by
        rcases binCombFrom_has_port_in_range (m + 1) 0 m (by omega) i (Nat.zero_le _)
          (by omega) with ⟨u, hu⟩
        exact ⟨1 :: u, hu⟩
      root_not_port := (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ by
        simp [binJoin] at hi }

/-- `kind2Witness n` has `termKind = .kind2`. -/
theorem termKind_kind2Witness (n : ℕ) : termKind (kind2Witness n) = .kind2 := by
  cases n with
  | zero =>
    exact (termKind_zero_eq_kind2_iff palindromeTree).mpr
      (isDenselyAntiregular_of_isAntiregular isAntiregular_palindromeTree)
  | succ m =>
    rw [termKind_eq_kind2_iff, isKind2_iff]
    constructor
    · have h0 : (kind2Witness (m + 1)).tree.IsNode [0] := by
        rw [RankedTree.isNode_iff_isSome]
        exact (PreTerm.ofRankedTree (m + 1) palindromeTree).root_isSome
      refine ⟨[0], h0, ?_⟩
      rw [PreTerm.hasPort_iff]
      rintro ⟨w, i, hw⟩
      rw [RankedTree.subtree_label] at hw
      change (PreTerm.ofRankedTree (m + 1) palindromeTree).label w = some ⟨0, .port i⟩ at hw
      rw [PreTerm.ofRankedTree_label] at hw
      cases hl : palindromeTree.label w with
      | none => simp [hl] at hw
      | some x =>
        rcases x with ⟨k, σ⟩
        simp only [hl, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff] at hw
        rcases hw with ⟨rfl, hsym⟩
        cases hsym
    · intro u hu hnp
      cases u with
      | nil =>
        rcases binCombFrom_has_port_in_range (m + 1) 0 m (by omega) ⟨0, by omega⟩
          (Nat.zero_le _) (Nat.zero_le _) with ⟨w, hw⟩
        exact False.elim (hnp ((PreTerm.hasPort_iff _).mpr ⟨1 :: w, ⟨0, by omega⟩, by
          rw [RankedTree.subtree_label, List.nil_append]; exact hw⟩))
      | cons d w =>
        match d with
        | 0 =>
          have hw_pal : palindromeTree.IsNode w := by
            rw [RankedTree.isNode_iff_isSome] at hu ⊢
            change ((PreTerm.ofRankedTree (m + 1) palindromeTree).label w).isSome = true at hu
            rw [PreTerm.ofRankedTree_label] at hu
            cases hl : palindromeTree.label w with
            | none => simp [hl] at hu
            | some _ => rfl
          have hrt : PreTerm.toRankedTree ((kind2Witness (m + 1)).tree.subtree (0 :: w) hu) hnp =
              palindromeTree.subtree w hw_pal := by
            apply RankedTree.ext; funext q
            cases hl : (palindromeTree.subtree w hw_pal).label q with
            | none =>
              rw [RankedTree.subtree_label] at hl
              cases h2 : (PreTerm.toRankedTree ((kind2Witness (m + 1)).tree.subtree (0 :: w) hu)
                  hnp).label q with
              | none => rfl
              | some x =>
                rcases x with ⟨ar, σ⟩
                have h3 := (PreTerm.toRankedTree_label_eq hnp q).mp h2
                rw [RankedTree.subtree_label] at h3
                change (PreTerm.ofRankedTree (m + 1) palindromeTree).label (w ++ q) = _ at h3
                rw [PreTerm.ofRankedTree_label, hl] at h3; cases h3
            | some x =>
              rcases x with ⟨ar, σ⟩
              rw [RankedTree.subtree_label] at hl
              rw [(PreTerm.toRankedTree_label_eq hnp q).mpr]
              rw [RankedTree.subtree_label]
              change (PreTerm.ofRankedTree (m + 1) palindromeTree).label (w ++ q) = _
              rw [PreTerm.ofRankedTree_label, hl]; rfl
          rw [hrt]
          exact isDenselyAntiregular_of_isAntiregular
            (isAntiregular_subtree isAntiregular_palindromeTree hw_pal)
        | 1 =>
          have hw : (binCombFrom (m + 1) 0 m (by omega)).IsNode w := by
            rw [RankedTree.isNode_iff_isSome] at hu ⊢
            exact hu
          rcases (PreTerm.hasPort_iff _).mp
            (binCombFrom_every_subtree_hasPort (m + 1) 0 m (by omega) w hw) with ⟨z, i, hz⟩
          rw [RankedTree.subtree_label] at hz
          exact False.elim (hnp ((PreTerm.hasPort_iff _).mpr ⟨z, i, by
            rw [RankedTree.subtree_label]; exact hz⟩))
        | d' + 2 =>
          have hnone : (kind2Witness (m + 1)).tree.label ((d' + 2) :: w) = none := rfl
          exact False.elim (RankedTree.not_isNode_of_label_eq_none hnone hu)

/-- Explicit Kind-3 witness in `Clone BinSym (m + 1)` for every `m : ℕ`. -/
def kind3Witness (m : ℕ) : Clone BinSym (m + 1) where
  tree := binJoin BinSym.a (binCombFrom (m + 1) 0 m (by omega))
    (binCombFrom (m + 1) 0 m (by omega))
  allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun i ↦ by
    rcases binCombFrom_has_port_in_range (m + 1) 0 m (by omega) i (Nat.zero_le _)
      (by omega) with ⟨u, hu⟩
    exact ⟨0 :: u, hu⟩
  root_not_port := (PreTerm.rootNotPort_iff _).mpr fun i hi ↦ by
    simp [binJoin] at hi

/-- `kind3Witness m` has `termKind = .kind3`. -/
theorem termKind_kind3Witness (m : ℕ) : termKind (kind3Witness m) = .kind3 := by
  rw [termKind_eq_kind3_iff, isKind3_iff]
  constructor
  · intro u hu
    cases u with
    | nil =>
      rcases binCombFrom_has_port_in_range (m + 1) 0 m (by omega) ⟨0, by omega⟩
        (Nat.zero_le _) (Nat.zero_le _) with ⟨w, hw⟩
      exact (PreTerm.hasPort_iff _).mpr ⟨0 :: w, ⟨0, by omega⟩, by
        rw [RankedTree.subtree_label, List.nil_append]; exact hw⟩
    | cons d w =>
      match d with
      | 0 =>
        have hw : (binCombFrom (m + 1) 0 m (by omega)).IsNode w := by
          rw [RankedTree.isNode_iff_isSome] at hu ⊢
          exact hu
        rcases (PreTerm.hasPort_iff _).mp
          (binCombFrom_every_subtree_hasPort (m + 1) 0 m (by omega) w hw) with ⟨z, i, hz⟩
        rw [RankedTree.subtree_label] at hz
        exact (PreTerm.hasPort_iff _).mpr ⟨z, i, by rw [RankedTree.subtree_label]; exact hz⟩
      | 1 =>
        have hw : (binCombFrom (m + 1) 0 m (by omega)).IsNode w := by
          rw [RankedTree.isNode_iff_isSome] at hu ⊢
          exact hu
        rcases (PreTerm.hasPort_iff _).mp
          (binCombFrom_every_subtree_hasPort (m + 1) 0 m (by omega) w hw) with ⟨z, i, hz⟩
        rw [RankedTree.subtree_label] at hz
        exact (PreTerm.hasPort_iff _).mpr ⟨z, i, by rw [RankedTree.subtree_label]; exact hz⟩
      | d' + 2 =>
        have hnone : (kind3Witness m).tree.label ((d' + 2) :: w) = none := rfl
        exact False.elim (RankedTree.not_isNode_of_label_eq_none hnone hu)
  · rcases binCombFrom_has_port_in_range (m + 1) 0 m (by omega) ⟨0, by omega⟩
      (Nat.zero_le _) (Nat.zero_le _) with ⟨w, hw⟩
    exact (PreTerm.portOccursTwice_iff _).mpr ⟨⟨0, by omega⟩, 0 :: w, 1 :: w, by simp, hw, hw⟩

/-- `counterexampleMap` is surjective at every rank `n : ℕ` (`main.tex:506`). -/
theorem counterexampleMap_surjective (n : ℕ) : Function.Surjective (counterexampleMap n) := by
  intro c
  cases c with
  | kind1 =>
    exact ⟨kind1Witness n, (counterexampleMap_eq_kind1_iff _).mpr (termKind_kind1Witness n)⟩
  | kind2 =>
    exact ⟨kind2Witness n, (counterexampleMap_eq_kind2_iff _).mpr (termKind_kind2Witness n)⟩
  | kind3 hn =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact ⟨kind3Witness m, (counterexampleMap_eq_kind3_iff _ hn).mpr (termKind_kind3Witness m)⟩
  | kind4 r h4 =>
    exact ⟨r, (counterexampleMap_eq_kind4_iff r r h4).mpr rfl⟩

/-! ### Decision-diagram multiplication `mult^A : C A → A` (`main.tex:484-508`) -/

/-- Extract the underlying `Clone BinSym k` from a Kind-4 element of `CounterexampleCarrier k`
(returning `kind1Witness k` on non-Kind-4 elements, unused when all labels are Kind 4). -/
def extractKind4 : RankedFun CounterexampleCarrier (Clone BinSym) :=
  fun k c ↦
    match c with
    | .kind4 r _ => r
    | .kind1 _ => kind1Witness k
    | .kind2 _ => kind1Witness k
    | .kind3 _ _ => kind1Witness k

private theorem extractKind4_counterexampleMap_of_kind4 {k : ℕ} (r : Clone BinSym k)
    (h4 : termKind r = .kind4) :
    extractKind4 k (counterexampleMap k r) = r := by
  rw [(counterexampleMap_eq_kind4_iff r r h4).mpr rfl]
  rfl

private theorem preTerm_map_extractKind4_of_all_kind4 {n : ℕ} (t : PreTerm (Clone BinSym) n)
    (h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.label v = some ⟨k, .sym r⟩ → termKind r = .kind4) :
    PreTerm.map extractKind4 n (PreTerm.map counterexampleMap n t) = t := by
  apply RankedTree.ext; funext u
  rw [PreTerm.map_label, PreTerm.map_label]
  cases hl : t.label u with
  | none => rfl
  | some x =>
    rcases x with ⟨k, s⟩
    cases s with
    | port i => simp [PortSym.map_port]
    | sym r =>
      simp only [Option.map_some, PortSym.map_sym]
      rw [extractKind4_counterexampleMap_of_kind4 r (h4 u k r hl)]

private theorem clone_map_extractKind4_of_all_kind4 {n : ℕ} (t : Clone (Clone BinSym) n)
    (h4 : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4) :
    Clone.map extractKind4 n (Clone.map counterexampleMap n t) = t := by
  apply Clone.ext
  rw [Clone.map_tree, Clone.map_tree]
  exact preTerm_map_extractKind4_of_all_kind4 t.tree h4

/-- Condition `(ii)` of Lemma 6 expressed directly on a port-free pre-term over
`CounterexampleCarrier` (`main.tex:487`). -/
def CarrierConditionII {n : ℕ} (T : PreTerm CounterexampleCarrier n)
    (hnp : ¬ PreTerm.HasPort T) : Prop :=
  ∀ (u : List ℕ), T.IsNode u →
    ∃ (w : List ℕ) (hv : T.IsNode (u ++ w)),
      (∃ (k : ℕ), T.label (u ++ w) = some ⟨k, .sym (.kind2 k)⟩) ∨
      ((∀ (z : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
          (T.subtree (u ++ w) hv).label z = some ⟨k, .sym c⟩ → c.kind = .kind4) ∧
        IsDenselyAntiregular
          (PreTerm.toRankedTree
            (PreTerm.flatten (PreTerm.map extractKind4 n (T.subtree (u ++ w) hv)))
            (by
              rw [hasPort_flatten_iff, hasPort_map_iff]
              intro hp
              rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
              rw [RankedTree.subtree_label] at hz
              exact hnp ((PreTerm.hasPort_iff _).mpr ⟨(u ++ w) ++ z, i, hz⟩))))

/-- Characterization of `CarrierConditionII`. -/
theorem carrierConditionII_iff {n : ℕ} (T : PreTerm CounterexampleCarrier n)
    (hnp : ¬ PreTerm.HasPort T) :
    CarrierConditionII T hnp ↔
      ∀ (u : List ℕ), T.IsNode u →
        ∃ (w : List ℕ) (hv : T.IsNode (u ++ w)),
          (∃ (k : ℕ), T.label (u ++ w) = some ⟨k, .sym (.kind2 k)⟩) ∨
          ((∀ (z : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
              (T.subtree (u ++ w) hv).label z = some ⟨k, .sym c⟩ → c.kind = .kind4) ∧
            IsDenselyAntiregular
              (PreTerm.toRankedTree
                (PreTerm.flatten (PreTerm.map extractKind4 n (T.subtree (u ++ w) hv)))
                (by
                  rw [hasPort_flatten_iff, hasPort_map_iff]
                  intro hp
                  rcases (PreTerm.hasPort_iff _).mp hp with ⟨z, i, hz⟩
                  rw [RankedTree.subtree_label] at hz
                  exact hnp ((PreTerm.hasPort_iff _).mpr ⟨(u ++ w) ++ z, i, hz⟩)))) :=
  Iff.rfl

/-- `CarrierConditionII` on `PreTerm.map counterexampleMap n t` agrees with `ConditionII t`. -/
theorem carrierConditionII_map_iff {n : ℕ} (t : PreTerm (Clone BinSym) n)
    (hnp : ¬ PreTerm.HasPort t) :
    CarrierConditionII (PreTerm.map counterexampleMap n t)
        (by rwa [hasPort_map_iff]) ↔ ConditionII t hnp := by
  rw [carrierConditionII_iff, conditionII_iff]
  have hsym_kind2 : ∀ (v : List ℕ),
      (∃ k : ℕ, (PreTerm.map counterexampleMap n t).label v = some ⟨k, .sym (.kind2 k)⟩) ↔
      (∃ (k : ℕ) (r : Clone BinSym k), t.label v = some ⟨k, .sym r⟩ ∧ termKind r = .kind2) := by
    intro v
    constructor
    · rintro ⟨k, hv⟩
      rw [PreTerm.map_label] at hv
      cases hl : t.label v with
      | none => simp [hl] at hv
      | some x =>
        rcases x with ⟨k', s⟩
        cases s with
        | port _ =>
          simp only [hl, Option.map_some, PortSym.map_port, Option.some.injEq,
            Sigma.mk.inj_iff] at hv
          rcases hv with ⟨rfl, hsym⟩
          cases hsym
        | sym r =>
          simp only [hl, Option.map_some, PortSym.map_sym, Option.some.injEq,
            Sigma.mk.inj_iff] at hv
          rcases hv with ⟨rfl, hsym⟩
          have hcm : counterexampleMap k' r = .kind2 k' := by
            have := eq_of_heq hsym
            injection this
          exact ⟨k', r, rfl, (counterexampleMap_eq_kind2_iff r).mp hcm⟩
    · rintro ⟨k, r, hv, hr2⟩
      refine ⟨k, ?_⟩
      rw [PreTerm.map_label, hv, Option.map_some, PortSym.map_sym,
        (counterexampleMap_eq_kind2_iff r).mpr hr2]
  have hall_k4 : ∀ (v : List ℕ) (hv : t.IsNode v),
      (∀ (z : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
        ((PreTerm.map counterexampleMap n t).subtree v
          ((isNode_map_iff counterexampleMap t v).mpr hv)).label z = some ⟨k, .sym c⟩ →
          c.kind = .kind4) ↔
      (∀ (z : List ℕ) (k : ℕ) (r : Clone BinSym k),
        (t.subtree v hv).label z = some ⟨k, .sym r⟩ → termKind r = .kind4) := by
    intro v hv
    rw [subtree_map counterexampleMap t hv]
    constructor
    · intro h z k r hz
      have h1 := h z k (counterexampleMap k r) (by
        rw [PreTerm.map_label, hz]; simp [PortSym.map_sym])
      rwa [counterexampleMap_kind] at h1
    · intro h z k c hz
      rw [PreTerm.map_label] at hz
      cases hl : (t.subtree v hv).label z with
      | none => rw [hl] at hz; simp at hz
      | some x =>
        rcases x with ⟨k', s⟩
        cases s with
        | port _ =>
          rw [hl] at hz
          simp only [Option.map_some, PortSym.map_port, Option.some.injEq, Sigma.mk.inj_iff] at hz
          rcases hz with ⟨rfl, hsym⟩
          cases hsym
        | sym r =>
          rw [hl] at hz
          simp only [Option.map_some, PortSym.map_sym, Option.some.injEq, Sigma.mk.inj_iff] at hz
          rcases hz with ⟨rfl, hsym⟩
          have hcm : counterexampleMap k' r = c := by
            have := eq_of_heq hsym
            injection this
          rw [← hcm, counterexampleMap_kind]
          exact h z k' r hl
  have hda_eq : ∀ (v : List ℕ) (hv : t.IsNode v)
      (h4 : ∀ (z : List ℕ) (k : ℕ) (r : Clone BinSym k),
        (t.subtree v hv).label z = some ⟨k, .sym r⟩ → termKind r = .kind4)
      (hnp1 : ¬ PreTerm.HasPort (PreTerm.flatten (PreTerm.map extractKind4 n
        ((PreTerm.map counterexampleMap n t).subtree v
          ((isNode_map_iff counterexampleMap t v).mpr hv)))))
      (hnp2 : ¬ PreTerm.HasPort (PreTerm.flatten (t.subtree v hv))),
      PreTerm.toRankedTree (PreTerm.flatten (PreTerm.map extractKind4 n
        ((PreTerm.map counterexampleMap n t).subtree v
          ((isNode_map_iff counterexampleMap t v).mpr hv)))) hnp1 =
      PreTerm.toRankedTree (PreTerm.flatten (t.subtree v hv)) hnp2 := by
    intro v hv h4 hnp1 hnp2
    have htree : PreTerm.map extractKind4 n ((PreTerm.map counterexampleMap n t).subtree v
        ((isNode_map_iff counterexampleMap t v).mpr hv)) = t.subtree v hv := by
      rw [subtree_map]
      exact preTerm_map_extractKind4_of_all_kind4 (t.subtree v hv) h4
    apply RankedTree.ext; funext q
    cases hl : (PreTerm.flatten (t.subtree v hv)).label q with
    | none =>
      have hL : (PreTerm.toRankedTree (PreTerm.flatten (PreTerm.map extractKind4 n
          ((PreTerm.map counterexampleMap n t).subtree v
            ((isNode_map_iff counterexampleMap t v).mpr hv)))) hnp1).label q = none := by
        cases h2 : (PreTerm.toRankedTree (PreTerm.flatten (PreTerm.map extractKind4 n
            ((PreTerm.map counterexampleMap n t).subtree v
              ((isNode_map_iff counterexampleMap t v).mpr hv)))) hnp1).label q with
        | none => rfl
        | some x =>
          rcases x with ⟨ar, σ⟩
          have h3 := (PreTerm.toRankedTree_label_eq hnp1 q).mp h2
          rw [htree, hl] at h3; cases h3
      have hR : (PreTerm.toRankedTree (PreTerm.flatten (t.subtree v hv)) hnp2).label q = none := by
        cases h2 : (PreTerm.toRankedTree (PreTerm.flatten (t.subtree v hv)) hnp2).label q with
        | none => rfl
        | some x =>
          rcases x with ⟨ar, σ⟩
          have h3 := (PreTerm.toRankedTree_label_eq hnp2 q).mp h2
          rw [hl] at h3; cases h3
      rw [hL, hR]
    | some x =>
      rcases x with ⟨ar, s⟩
      cases s with
      | port i => exact False.elim (hnp2 ((PreTerm.hasPort_iff _).mpr ⟨q, i, hl⟩))
      | sym σ =>
        rw [(PreTerm.toRankedTree_label_eq hnp1 q).mpr (by rw [htree]; exact hl),
          (PreTerm.toRankedTree_label_eq hnp2 q).mpr hl]
  constructor
  · intro h u hu
    rcases h u ((isNode_map_iff counterexampleMap t u).mpr hu) with ⟨w, hv_m, hdisj⟩
    have hv : t.IsNode (u ++ w) := (isNode_map_iff counterexampleMap t (u ++ w)).mp hv_m
    refine ⟨w, hv, ?_⟩
    rcases hdisj with h2 | ⟨h4m, hda⟩
    · exact Or.inl ((hsym_kind2 (u ++ w)).mp h2)
    · have h4 := (hall_k4 (u ++ w) hv).mp h4m
      refine Or.inr ⟨h4, ?_⟩
      rwa [← hda_eq (u ++ w) hv h4]
  · intro h u hu_m
    have hu : t.IsNode u := (isNode_map_iff counterexampleMap t u).mp hu_m
    rcases h u hu with ⟨w, hv, hdisj⟩
    have hv_m : (PreTerm.map counterexampleMap n t).IsNode (u ++ w) :=
      (isNode_map_iff counterexampleMap t (u ++ w)).mpr hv
    refine ⟨w, hv_m, ?_⟩
    rcases hdisj with h2 | ⟨h4, hda⟩
    · exact Or.inl ((hsym_kind2 (u ++ w)).mpr h2)
    · refine Or.inr ⟨(hall_k4 (u ++ w) hv).mpr h4, ?_⟩
      rwa [hda_eq (u ++ w) hv h4]

/-- The multiplication `mult^A : Clone CounterexampleCarrier → CounterexampleCarrier` defined by
the decision diagram of Corollary 1 (`main.tex:484-496`). -/
noncomputable def counterexamplePr :
    RankedFun (Clone CounterexampleCarrier) CounterexampleCarrier := fun n T ↦ by
  classical
  exact if _h1 : ∃ (v : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
        T.tree.label v = some ⟨k, .sym c⟩ ∧ c.kind = .kind1 then
      .kind1 n
    else if hall : ∀ (v : List ℕ) (hv : T.tree.IsNode v),
        PreTerm.HasPort (T.tree.subtree v hv) then
      have hn : 0 < n := by
        rcases (PreTerm.hasPort_iff _).mp (hall [] T.tree.isNode_nil) with ⟨_, i, _⟩
        exact Fin.pos i
      if _h2 : ∃ (v : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
          T.tree.label v = some ⟨k, .sym c⟩ ∧ c.kind = .kind2 then
        .kind2 n
      else if _h3 : ∃ (v : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
          T.tree.label v = some ⟨k, .sym c⟩ ∧ c.kind = .kind3 then
        .kind3 n hn
      else if _htw : PreTerm.PortOccursTwice T.tree then
        .kind3 n hn
      else
        let U : Clone (Clone BinSym) n := Clone.map extractKind4 n T
        have h4U : ∀ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
            U.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4 := by
          intro v k r hv
          rw [Clone.map_tree, PreTerm.map_label] at hv
          cases hl : T.tree.label v with
          | none => simp [hl] at hv
          | some x =>
            rcases x with ⟨k', s⟩
            cases s with
            | port _ =>
              simp only [hl, Option.map_some, PortSym.map_port, Option.some.injEq,
                Sigma.mk.inj_iff] at hv
              rcases hv with ⟨rfl, hsym⟩
              cases hsym
            | sym c =>
              simp only [hl, Option.map_some, PortSym.map_sym, Option.some.injEq,
                Sigma.mk.inj_iff] at hv
              rcases hv with ⟨rfl, hsym⟩
              have heq : extractKind4 k' c = r := by
                have := eq_of_heq hsym
                injection this
              cases c with
              | kind1 => exact False.elim (_h1 ⟨v, k', .kind1 k', hl, rfl⟩)
              | kind2 => exact False.elim (_h2 ⟨v, k', .kind2 k', hl, rfl⟩)
              | kind3 hpos => exact False.elim (_h3 ⟨v, k', .kind3 k' hpos, hl, rfl⟩)
              | kind4 r₀ h4₀ =>
                change r₀ = r at heq
                rwa [← heq]
        have hallU : ∀ (v : List ℕ) (hv : U.tree.IsNode v),
            PreTerm.HasPort (U.tree.subtree v hv) := by
          intro v hv
          have hv' : T.tree.IsNode v := by
            rw [Clone.map_tree] at hv
            exact (isNode_map_iff extractKind4 T.tree v).mp hv
          have hsub : U.tree.subtree v hv = PreTerm.map extractKind4 n (T.tree.subtree v hv') := by
            apply RankedTree.ext; funext q
            rw [RankedTree.subtree_label, Clone.map_tree, PreTerm.map_label, PreTerm.map_label,
              RankedTree.subtree_label]
          rw [hsub, hasPort_map_iff]
          exact hall v hv'
        have huniqU : ∀ i : Fin n, ∃! v : List ℕ, U.tree.label v = some ⟨0, .port i⟩ := by
          rw [unique_ports_iff_not_portOccursTwice, Clone.map_tree, portOccursTwice_map_iff]
          exact _htw
        .kind4 (Clone.mu n U) (classification_g U h4U hallU huniqU)
    else
      if _hcond : ∀ (v : List ℕ) (hv : T.tree.IsNode v)
          (hnp : ¬ PreTerm.HasPort (T.tree.subtree v hv)),
          CarrierConditionII (T.tree.subtree v hv) hnp then
        .kind2 n
      else
        .kind1 n

/-- Helper: checking whether some node of `Clone.map counterexampleMap n t` has a given kind. -/
private theorem exists_kind_map_iff {n : ℕ} (t : Clone (Clone BinSym) n) (K : TermKind) :
    (∃ (v : List ℕ) (k : ℕ) (c : CounterexampleCarrier k),
      (Clone.map counterexampleMap n t).tree.label v = some ⟨k, .sym c⟩ ∧ c.kind = K) ↔
    (∃ (v : List ℕ) (k : ℕ) (r : Clone BinSym k),
      t.tree.label v = some ⟨k, .sym r⟩ ∧ termKind r = K) := by
  constructor
  · rintro ⟨v, k, c, hv, hc⟩
    rw [Clone.map_tree, PreTerm.map_label] at hv
    cases hl : t.tree.label v with
    | none => simp [hl] at hv
    | some x =>
      rcases x with ⟨k', s⟩
      cases s with
      | port _ =>
        simp only [hl, Option.map_some, PortSym.map_port, Option.some.injEq,
          Sigma.mk.inj_iff] at hv
        rcases hv with ⟨rfl, hsym⟩
        cases hsym
      | sym r =>
        simp only [hl, Option.map_some, PortSym.map_sym, Option.some.injEq,
          Sigma.mk.inj_iff] at hv
        rcases hv with ⟨rfl, hsym⟩
        have hcm : counterexampleMap k' r = c := by
          have := eq_of_heq hsym
          injection this
        rw [← hcm, counterexampleMap_kind] at hc
        exact ⟨v, k', r, hl, hc⟩
  · rintro ⟨v, k, r, hv, hr⟩
    refine ⟨v, k, counterexampleMap k r, ?_, by rw [counterexampleMap_kind, hr]⟩
    rw [Clone.map_tree, PreTerm.map_label, hv]; simp [PortSym.map_sym]

/-- Helper: every subtree of `Clone.map counterexampleMap n t` has a port iff every subtree of `t`
has a port. -/
private theorem every_subtree_hasPort_map_iff {n : ℕ} (t : Clone (Clone BinSym) n) :
    (∀ (v : List ℕ) (hv : (Clone.map counterexampleMap n t).tree.IsNode v),
      PreTerm.HasPort ((Clone.map counterexampleMap n t).tree.subtree v hv)) ↔
    (∀ (v : List ℕ) (hv : t.tree.IsNode v), PreTerm.HasPort (t.tree.subtree v hv)) := by
  constructor
  · intro h v hv
    have hv' : (Clone.map counterexampleMap n t).tree.IsNode v := by
      rw [Clone.map_tree]; exact (isNode_map_iff counterexampleMap t.tree v).mpr hv
    have h1 := h v hv'
    have hsub : (Clone.map counterexampleMap n t).tree.subtree v hv' =
        PreTerm.map counterexampleMap n (t.tree.subtree v hv) := by
      apply RankedTree.ext; funext q
      rw [RankedTree.subtree_label, Clone.map_tree, PreTerm.map_label, PreTerm.map_label,
        RankedTree.subtree_label]
    rw [hsub, hasPort_map_iff] at h1
    exact h1
  · intro h v hv'
    have hv : t.tree.IsNode v := by
      rw [Clone.map_tree] at hv'; exact (isNode_map_iff counterexampleMap t.tree v).mp hv'
    have hsub : (Clone.map counterexampleMap n t).tree.subtree v hv' =
        PreTerm.map counterexampleMap n (t.tree.subtree v hv) := by
      apply RankedTree.ext; funext q
      rw [RankedTree.subtree_label, Clone.map_tree, PreTerm.map_label, PreTerm.map_label,
        RankedTree.subtree_label]
    rw [hsub, hasPort_map_iff]
    exact h v hv

/-- Commuting square `mult^A ∘ C h = h ∘ μ` (`main.tex:497-500`). -/
theorem counterexamplePr_comm (n : ℕ) (t : Clone (Clone BinSym) n) :
    counterexamplePr n (Clone.map counterexampleMap n t) =
      counterexampleMap n (Clone.mu n t) := by
  unfold counterexamplePr
  split_ifs with h1 hall h2 h3 htw hcond
  · -- Case (a)
    exact ((counterexampleMap_eq_kind1_iff _).mpr
      (classification_a t ((exists_kind_map_iff t .kind1).mp h1))).symm
  · -- Case (d)
    have hno1 : ∀ v k r, t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1 :=
      fun v k r hv hr ↦ h1 ((exists_kind_map_iff t .kind1).mpr ⟨v, k, r, hv, hr⟩)
    have hall_t := (every_subtree_hasPort_map_iff t).mp hall
    have hex2 := (exists_kind_map_iff t .kind2).mp h2
    exact ((counterexampleMap_eq_kind2_iff _).mpr (classification_d t hno1 hall_t hex2)).symm
  · -- Case (e)
    have h34 : ∀ v k r, t.tree.label v = some ⟨k, .sym r⟩ →
        termKind r = .kind3 ∨ termKind r = .kind4 := by
      intro v k r hv
      cases hrk : termKind r with
      | kind1 => exact absurd ((exists_kind_map_iff t .kind1).mpr ⟨v, k, r, hv, hrk⟩) h1
      | kind2 => exact absurd ((exists_kind_map_iff t .kind2).mpr ⟨v, k, r, hv, hrk⟩) h2
      | kind3 => exact Or.inl rfl
      | kind4 => exact Or.inr rfl
    have hall_t := (every_subtree_hasPort_map_iff t).mp hall
    have hex3 := (exists_kind_map_iff t .kind3).mp h3
    exact ((counterexampleMap_eq_kind3_iff _ _).mpr (classification_e t h34 hall_t hex3)).symm
  · -- Case (f)
    have h4 : ∀ v k r, t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4 := by
      intro v k r hv
      cases hrk : termKind r with
      | kind1 => exact absurd ((exists_kind_map_iff t .kind1).mpr ⟨v, k, r, hv, hrk⟩) h1
      | kind2 => exact absurd ((exists_kind_map_iff t .kind2).mpr ⟨v, k, r, hv, hrk⟩) h2
      | kind3 => exact absurd ((exists_kind_map_iff t .kind3).mpr ⟨v, k, r, hv, hrk⟩) h3
      | kind4 => rfl
    have hall_t := (every_subtree_hasPort_map_iff t).mp hall
    have htw_t : PreTerm.PortOccursTwice t.tree := by
      rw [Clone.map_tree, portOccursTwice_map_iff] at htw
      exact htw
    exact ((counterexampleMap_eq_kind3_iff _ _).mpr (classification_f t h4 hall_t htw_t)).symm
  · -- Case (g)
    have h4 : ∀ v k r, t.tree.label v = some ⟨k, .sym r⟩ → termKind r = .kind4 := by
      intro v k r hv
      cases hrk : termKind r with
      | kind1 => exact absurd ((exists_kind_map_iff t .kind1).mpr ⟨v, k, r, hv, hrk⟩) h1
      | kind2 => exact absurd ((exists_kind_map_iff t .kind2).mpr ⟨v, k, r, hv, hrk⟩) h2
      | kind3 => exact absurd ((exists_kind_map_iff t .kind3).mpr ⟨v, k, r, hv, hrk⟩) h3
      | kind4 => rfl
    have hall_t := (every_subtree_hasPort_map_iff t).mp hall
    have htw_t : ¬ PreTerm.PortOccursTwice t.tree := by
      rw [Clone.map_tree, portOccursTwice_map_iff] at htw
      exact htw
    have hU : Clone.map extractKind4 n (Clone.map counterexampleMap n t) = t :=
      clone_map_extractKind4_of_all_kind4 t h4
    have h4_mu : termKind (Clone.mu n t) = .kind4 :=
      classification_g t h4 hall_t ((unique_ports_iff_not_portOccursTwice t).mpr htw_t)
    rw [(counterexampleMap_eq_kind4_iff (Clone.mu n t) (Clone.mu n t) h4_mu).mpr rfl]
    dsimp only
    congr 1
    exact congrArg (Clone.mu n) hU
  · -- Case (c)
    have hno1 : ∀ v k r, t.tree.label v = some ⟨k, .sym r⟩ → termKind r ≠ .kind1 :=
      fun v k r hv hr ↦ h1 ((exists_kind_map_iff t .kind1).mpr ⟨v, k, r, hv, hr⟩)
    have hex_np : ∃ (v : List ℕ) (hv : t.tree.IsNode v),
        ¬ PreTerm.HasPort (t.tree.subtree v hv) := by
      rw [every_subtree_hasPort_map_iff] at hall
      push Not at hall
      exact hall
    have hcond_t : ∀ (v : List ℕ) (hv : t.tree.IsNode v)
        (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)), ConditionII (t.tree.subtree v hv) hnp := by
      intro v hv hnp
      have hv' : (Clone.map counterexampleMap n t).tree.IsNode v := by
        rw [Clone.map_tree]; exact (isNode_map_iff counterexampleMap t.tree v).mpr hv
      have hsub : (Clone.map counterexampleMap n t).tree.subtree v hv' =
          PreTerm.map counterexampleMap n (t.tree.subtree v hv) := by
        apply RankedTree.ext; funext q
        rw [RankedTree.subtree_label, Clone.map_tree, PreTerm.map_label, PreTerm.map_label,
          RankedTree.subtree_label]
      have hnp' : ¬ PreTerm.HasPort ((Clone.map counterexampleMap n t).tree.subtree v hv') := by
        rw [hsub, hasPort_map_iff]; exact hnp
      have hcc := hcond v hv' hnp'
      have hcc' : CarrierConditionII (PreTerm.map counterexampleMap n (t.tree.subtree v hv))
          (by rwa [hasPort_map_iff]) := by
        have hEq := congrArg (fun X ↦ ∀ h : ¬ PreTerm.HasPort X, CarrierConditionII X h) hsub
        exact (hEq.mp (fun _ ↦ hcc)) (by rwa [hasPort_map_iff])
      exact (carrierConditionII_map_iff (t.tree.subtree v hv) hnp).mp hcc'
    exact ((counterexampleMap_eq_kind2_iff _).mpr
      (classification_c t hno1 hex_np hcond_t)).symm
  · -- Case (b)
    have hb : ∃ (v : List ℕ) (hv : t.tree.IsNode v) (hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv)),
        ¬ ConditionII (t.tree.subtree v hv) hnp := by
      by_contra hnot
      push Not at hnot
      apply hcond
      intro v hv' hnp'
      have hv : t.tree.IsNode v := by
        rw [Clone.map_tree] at hv'; exact (isNode_map_iff counterexampleMap t.tree v).mp hv'
      have hsub : (Clone.map counterexampleMap n t).tree.subtree v hv' =
          PreTerm.map counterexampleMap n (t.tree.subtree v hv) := by
        apply RankedTree.ext; funext q
        rw [RankedTree.subtree_label, Clone.map_tree, PreTerm.map_label, PreTerm.map_label,
          RankedTree.subtree_label]
      have hnp : ¬ PreTerm.HasPort (t.tree.subtree v hv) := by
        rwa [hsub, hasPort_map_iff] at hnp'
      have hcc' := (carrierConditionII_map_iff (t.tree.subtree v hv) hnp).mpr (hnot v hv hnp)
      have hEq := congrArg (fun X ↦ ∀ h : ¬ PreTerm.HasPort X, CarrierConditionII X h) hsub.symm
      exact (hEq.mp (fun _ ↦ hcc')) hnp'
    exact ((counterexampleMap_eq_kind1_iff _).mpr (classification_b t hb)).symm

/-! ### The counterexample $\omega$-clone and main theorem (`main.tex:501-510`) -/

/-- The rank-wise finite, finitely generated $\omega$-clone `A` recognizing the non-regular
language `denselyAntiregularLang` (`main.tex:501-510`), constructed via `OmegaClone.ofSurj`. -/
noncomputable def counterexampleOmegaClone : OmegaClone.{0} :=
  OmegaClone.ofSurj (freeOmegaClone BinSym) CounterexampleCarrier counterexampleMap
    counterexampleMap_surjective counterexamplePr counterexamplePr_comm

/-- The canonical surjective $\omega$-clone homomorphism `freeOmegaClone BinSym → A`. -/
noncomputable def counterexampleHom :
    OmegaCloneHom (freeOmegaClone BinSym) counterexampleOmegaClone where
  toFun := counterexampleMap
  map_pr n t := (counterexamplePr_comm n t).symm

/-- `counterexampleOmegaClone` is rank-wise finite (`main.tex:334`). -/
theorem counterexampleOmegaClone_rankWiseFinite :
    IsRankWiseFinite counterexampleOmegaClone.carrier :=
  isRankWiseFinite_counterexampleCarrier

/-- `counterexampleOmegaClone` is generated by the set of all its elements of rank at most `2`
(`main.tex:508`). -/
theorem counterexampleOmegaClone_generated_by_rank_le_two :
    counterexampleOmegaClone.IsGeneratedBy (fun n ↦ { _a | n ≤ 2 }) := by
  let G0 : ∀ n : ℕ, Set (counterexampleOmegaClone.carrier n) :=
    fun n ↦ Set.range (fun σ : BinSym n ↦ counterexampleHom.toFun n (Clone.eta n σ))
  have hG0 : counterexampleOmegaClone.IsGeneratedBy G0 := by
    rw [OmegaClone.isGeneratedBy_iff]
    intro n a
    rcases counterexampleMap_surjective n a with ⟨t, rfl⟩
    refine ⟨Clone.map (fun k σ ↦ ⟨counterexampleHom.toFun k (Clone.eta k σ), ⟨σ, rfl⟩⟩) n t, ?_⟩
    rw [Clone.map_comp]
    calc
      counterexampleOmegaClone.pr n
          (Clone.map (fun k σ ↦ counterexampleHom.toFun k (Clone.eta k σ)) n t)
          = counterexampleOmegaClone.pr n
              (Clone.map counterexampleHom.toFun n (Clone.map Clone.eta n t)) := by
            rw [Clone.map_comp]
      _ = counterexampleHom.toFun n (Clone.mu n (Clone.map Clone.eta n t)) :=
            (counterexampleHom.map_pr n _).symm
      _ = counterexampleHom.toFun n t := by rw [Clone.mu_map_eta]
  refine OmegaClone.isGeneratedBy_mono ?_ hG0
  rintro n a ⟨σ, rfl⟩
  have h2 := BinSym.rank_eq_two σ
  change n ≤ 2
  omega

/-- `counterexampleOmegaClone` is finitely generated (`main.tex:508`). -/
theorem counterexampleOmegaClone_isFinitelyGenerated :
    counterexampleOmegaClone.IsFinitelyGenerated :=
  OmegaClone.isFinitelyGenerated_of_surj_free isFiniteRanked_binSym counterexampleHom
    counterexampleMap_surjective

/-- `counterexampleOmegaClone` recognizes the language `denselyAntiregularLang`
(`main.tex:342, 510`). -/
theorem counterexampleOmegaClone_recognizes_denselyAntiregularLang :
    counterexampleOmegaClone.Recognizes denselyAntiregularLang := by
  rw [OmegaClone.recognizes_iff]
  let acc : Set (counterexampleOmegaClone.carrier 0) :=
    { x : CounterexampleCarrier 0 | x = .kind2 0 }
  refine ⟨counterexampleHom, acc, ?_⟩
  intro t
  rw [mem_denselyAntiregularLang_iff]
  change IsDenselyAntiregular t ↔
    counterexampleMap 0 (rankedTreeEquivCloneZero BinSym t) = .kind2 0
  rw [counterexampleMap_eq_kind2_iff, termKind_zero_eq_kind2_iff]

/-- **Main Theorem** (Title, Abstract, and Section 4, `main.tex:510`): there exists a non-regular
language of infinite trees over the finite binary ranked alphabet `BinSym = {a, b}` that is
recognized by a rank-wise finite, finitely generated $\omega$-clone. -/
theorem exists_nonregular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone :
    ∃ (L : Set (RankedTree BinSym)) (A : OmegaClone.{0}),
      ¬ IsRegularTreeLanguage L ∧
      IsRankWiseFinite A.carrier ∧
      A.IsFinitelyGenerated ∧
      A.Recognizes L :=
  ⟨denselyAntiregularLang, counterexampleOmegaClone,
    denselyAntiregularLang_not_regular,
    counterexampleOmegaClone_rankWiseFinite,
    counterexampleOmegaClone_isFinitelyGenerated,
    counterexampleOmegaClone_recognizes_denselyAntiregularLang⟩

/-! ### Non-vacuity witness for regular binary tree languages -/

/-- A one-state parity tree automaton accepting precisely `{constATree}` (witnessing that
`IsRegularTreeLanguage` over `BinSym` is non-vacuous and inhabited by a non-trivial infinite-tree
language). -/
private def constAAutomaton : ParityTreeAutomaton BinSym where
  finite_alphabet := isFiniteRanked_binSym
  State := Unit
  finite_state := inferInstance
  init := ()
  prio _ := 0
  trans {k} σ _ _ := k = 2 ∧ HEq σ BinSym.a

/-- The singleton language `{constATree}` is a regular tree language over `BinSym`. -/
theorem isRegularTreeLanguage_singleton_constATree :
    IsRegularTreeLanguage ({constATree} : Set (RankedTree BinSym)) := by
  rw [isRegularTreeLanguage_iff]
  refine ⟨constAAutomaton, ?_⟩
  ext t
  rw [ParityTreeAutomaton.mem_language_iff, Set.mem_singleton_iff,
    ParityTreeAutomaton.accepts_iff]
  constructor
  · rintro ⟨ρ, _, _⟩
    apply RankedTree.ext
    funext u
    have hbin : ∀ v, (∀ d ∈ v, d < 2) → t.label v = some ⟨2, BinSym.a⟩ := by
      intro v
      induction v using List.reverseRecOn with
      | nil =>
        intro _
        rcases (t.isNode_iff_exists []).mp t.isNode_nil with ⟨k, σ, hlab⟩
        have htr := ρ.valid [] k σ hlab
        rcases htr with ⟨rfl, hσ⟩
        cases eq_of_heq hσ
        exact hlab
      | append_singleton vs d ih =>
        intro hall
        have hvs : t.label vs = some ⟨2, BinSym.a⟩ :=
          ih fun x hx ↦ hall x (List.mem_append_left [d] hx)
        have hd : d < 2 := hall d (List.mem_append_right vs (List.mem_singleton_self d))
        have hnode : t.IsNode (vs ++ [d]) :=
          (t.isNode_append_singleton_iff vs d).mpr ⟨2, BinSym.a, hvs, hd⟩
        rcases (t.isNode_iff_exists (vs ++ [d])).mp hnode with ⟨k, σ, hlab⟩
        have htr := ρ.valid (vs ++ [d]) k σ hlab
        rcases htr with ⟨rfl, hσ⟩
        cases eq_of_heq hσ
        exact hlab
    by_cases hall : ∀ d ∈ u, d < 2
    · rw [hbin u hall]
      change some (⟨2, BinSym.a⟩ : Σ k, BinSym k) =
        if ∀ d ∈ u, d < 2 then some (⟨2, BinSym.a⟩ : Σ k, BinSym k) else none
      split_ifs
      rfl
    · have hnone : t.label u = none := by
        cases hl : t.label u with
        | none => rfl
        | some x =>
          exact False.elim (hall ((BinSym.isNode_iff_binary t u).mp
            (RankedTree.isNode_of_label_eq_some hl)))
      rw [hnone]
      change none = if ∀ d ∈ u, d < 2 then some (⟨2, BinSym.a⟩ : Σ k, BinSym k) else none
      split_ifs
      rfl
  · rintro rfl
    refine ⟨{ state := fun _ ↦ (), valid := ?_ }, rfl, ?_⟩
    · intro u k σ hlab
      change (if ∀ d ∈ u, d < 2 then some (⟨2, BinSym.a⟩ : Σ k, BinSym k) else none) =
        some (⟨k, σ⟩ : Σ k, BinSym k) at hlab
      split_ifs at hlab with hall
      injection hlab with hp
      rcases Sigma.mk.inj_iff.mp hp with ⟨hk, hσ⟩
      exact ⟨hk.symm, hσ.symm⟩
    · rw [ParityTreeAutomaton.Run.isParity_iff]
      intro β _
      rw [paritySeqWins_iff]
      refine ⟨0, (maxInfOften_iff _ _).mpr
        ⟨fun N ↦ ⟨N, le_refl N, rfl⟩, ⟨0, fun n _ ↦ le_refl 0⟩⟩,
        (Player.ofParity_eq_even_iff 0).mpr Even.zero⟩

end

end Papers.arxiv_1804_06667

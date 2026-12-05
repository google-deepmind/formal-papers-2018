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

public import Papers.arxiv_1804_06667.OmegaClone
public import Papers.arxiv_1804_06667.ParityAutomata
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Densely Antiregular Trees and Structural Classification of Flattening

Formalizes the first part of Section 4 of Bojańczyk and Klin (`arXiv:1804.06667`):

* The binary ranked alphabet `BinSym = {a, b}` (both letters of rank `2`).
* Antiregular trees, dense node sets, densely antiregular trees, and the language
  `denselyAntiregularLang`.
* **Lemma 1** (`lem:exist-antiregular`): existence of an antiregular tree (`palindromeTree`).
* **Lemma 2** (`lem:densely-antiregular-is-not-regular`): `denselyAntiregularLang` is not regular.
* The four-kind classification (`TermKind`) of terms in `Clone BinSym` and rank-wise finiteness
  of kind-4 terms (`finite_kind4_terms`).
* **Lemma 3** (`lem:flattening-subtree`): a Case-1 counterexample to the literal port-leaf case
  (`flattening_subtree_port_leaf_counterexample`), the sharp repaired theorem
  (`flattening_subtree`), and the full three-way trichotomy (`flattening_subtree_trichotomy`).
* **Lemma 4** (`lem:has-a-leaf`), **Lemma 5** (`lem:port-twice`), and
  **Lemma 6** (`lem:antiregular`).

## Main definitions

* `BinSym` : the ranked alphabet `{a, b}` with two symbols of rank `2`.
* `IsAntiregular`, `IsDense`, `IsDenselyAntiregular`, `denselyAntiregularLang` : antiregularity
  and dense antiregularity of binary trees.
* `TermKind`, `termKind` : the four-kind partition of `Clone BinSym n`.
* `ConditionII` : condition (ii) of Lemma `lem:antiregular`.

## Main results

* `exists_antiregular` : Lemma 1 (`lem:exist-antiregular`).
* `denselyAntiregularLang_not_regular` : Lemma 2 (`lem:densely-antiregular-is-not-regular`).
* `finite_kind4_terms` : for every rank `n`, there are finitely many kind-4 terms.
* `flattening_subtree_port_leaf_counterexample`, `flattening_subtree`,
  `flattening_subtree_trichotomy` : Case-1 counterexample and sharp repair of Lemma 3
  (`lem:flattening-subtree`).
* `every_subtree_hasPort_flatten_iff` : Lemma 4 (`lem:has-a-leaf`).
* `port_occurs_twice_flatten_iff` : Lemma 5 (`lem:port-twice`).
* `isDenselyAntiregular_flatten_iff` : Lemma 6 (`lem:antiregular`).
-/

public section

namespace Papers.arxiv_1804_06667

/-! ### The Binary Ranked Alphabet `{a, b}` -/

/-- The binary ranked alphabet `{a, b}` with two symbols, both of rank `2` (`main.tex:294`). -/
inductive BinSym : ℕ → Type
  /-- First binary letter `a` of rank `2`. -/
  | a : BinSym 2
  /-- Second binary letter `b` of rank `2`. -/
  | b : BinSym 2
  deriving DecidableEq

/-- `BinSym` is a finite ranked alphabet (`Σ k, BinSym k` has two elements). -/
theorem isFiniteRanked_binSym : IsFiniteRanked BinSym := by
  rw [isFiniteRanked_iff]
  let f : Bool → Σ k : ℕ, BinSym k := fun c ↦ if c then ⟨2, .a⟩ else ⟨2, .b⟩
  have hf : Function.Surjective f := by
    rintro ⟨k, s⟩
    cases s with
    | a => exact ⟨true, rfl⟩
    | b => exact ⟨false, rfl⟩
  exact Finite.of_surjective f hf

/-- Every symbol in `BinSym k` has rank `k = 2`. -/
theorem BinSym.rank_eq_two {k : ℕ} (σ : BinSym k) : k = 2 := by
  cases σ <;> rfl

/-- In any ranked tree over `BinSym`, every node is a binary word (`∀ d ∈ u, d < 2`), and
conversely every binary word is a node. -/
theorem BinSym.isNode_iff_binary (t : RankedTree BinSym) (u : List ℕ) :
    t.IsNode u ↔ ∀ d ∈ u, d < 2 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton xs d ih =>
    constructor
    · intro h
      have hxs : t.IsNode xs := RankedTree.isNode_of_append_singleton h
      rcases (t.isNode_append_singleton_iff xs d).mp h with ⟨k, σ, _, hlt⟩
      have hk := BinSym.rank_eq_two σ
      subst hk
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.mp hxs x hx
      · exact hlt
    · intro hall
      have hxs : t.IsNode xs := ih.mpr fun x hx ↦ hall x (List.mem_append_left [d] hx)
      have hd : d < 2 := hall d (List.mem_append_right xs (List.mem_singleton_self d))
      rcases (t.isNode_iff_exists xs).mp hxs with ⟨k, σ, hσ⟩
      have hk := BinSym.rank_eq_two σ
      subst hk
      exact (t.isNode_append_singleton_iff xs d).mpr ⟨2, σ, hσ, hd⟩

/-! ### Antiregular and Densely Antiregular Trees (Lemmas 1 and 2) -/

/-- A binary tree `t : RankedTree BinSym` is *antiregular* if every two distinct nodes have
distinct subtrees (`main.tex:294`). -/
def IsAntiregular (t : RankedTree BinSym) : Prop :=
  ∀ (u v : List ℕ) (hu : t.IsNode u) (hv : t.IsNode v), t.subtree u hu = t.subtree v hv → u = v

/-- Characterization of `IsAntiregular`. -/
theorem isAntiregular_iff (t : RankedTree BinSym) :
    IsAntiregular t ↔
      ∀ (u v : List ℕ) (hu : t.IsNode u) (hv : t.IsNode v),
        t.subtree u hu = t.subtree v hv → u = v :=
  Iff.rfl

/-- Every subtree of an antiregular tree is antiregular. -/
theorem isAntiregular_subtree {t : RankedTree BinSym} (h : IsAntiregular t)
    {u : List ℕ} (hu : t.IsNode u) : IsAntiregular (t.subtree u hu) := by
  intro w₁ w₂ hw₁ hw₂ heq
  have huw₁ : t.IsNode (u ++ w₁) := (t.subtree_isNode_iff u hu w₁).mp hw₁
  have huw₂ : t.IsNode (u ++ w₂) := (t.subtree_isNode_iff u hu w₂).mp hw₂
  rw [t.subtree_subtree u hu w₁ hw₁, t.subtree_subtree u hu w₂ hw₂] at heq
  exact List.append_cancel_left (h (u ++ w₁) (u ++ w₂) huw₁ huw₂ heq)

/-- A set `V` of nodes in `t` is *dense* if every node of `t` has a (not necessarily proper)
descendant in `V` (`main.tex:305`). -/
def IsDense (t : RankedTree BinSym) (V : Set (List ℕ)) : Prop :=
  ∀ u : List ℕ, t.IsNode u → ∃ w : List ℕ, t.IsNode (u ++ w) ∧ (u ++ w) ∈ V

/-- Characterization of `IsDense`. -/
theorem isDense_iff (t : RankedTree BinSym) (V : Set (List ℕ)) :
    IsDense t V ↔ ∀ u : List ℕ, t.IsNode u → ∃ w : List ℕ, t.IsNode (u ++ w) ∧ (u ++ w) ∈ V :=
  Iff.rfl

/-- A binary tree `t` is *densely antiregular* if the set of nodes whose subtree is antiregular
is dense in `t` (`main.tex:305`). -/
def IsDenselyAntiregular (t : RankedTree BinSym) : Prop :=
  IsDense t { v : List ℕ | ∃ hv : t.IsNode v, IsAntiregular (t.subtree v hv) }

/-- Direct characterization of `IsDenselyAntiregular`. -/
theorem isDenselyAntiregular_iff (t : RankedTree BinSym) :
    IsDenselyAntiregular t ↔
      ∀ (u : List ℕ), t.IsNode u →
        ∃ (w : List ℕ) (huw : t.IsNode (u ++ w)), IsAntiregular (t.subtree (u ++ w) huw) := by
  unfold IsDenselyAntiregular IsDense
  constructor
  · intro h u hu
    rcases h u hu with ⟨w, _, huw, hant⟩
    exact ⟨w, huw, hant⟩
  · intro h u hu
    rcases h u hu with ⟨w, huw, hant⟩
    exact ⟨w, huw, huw, hant⟩

/-- Every antiregular tree is densely antiregular. -/
theorem isDenselyAntiregular_of_isAntiregular {t : RankedTree BinSym} (h : IsAntiregular t) :
    IsDenselyAntiregular t := by
  rw [isDenselyAntiregular_iff]
  intro u hu
  exact ⟨[], by simpa using hu, by simpa using isAntiregular_subtree h hu⟩

/-- Every densely antiregular tree has an antiregular subtree. -/
theorem isDenselyAntiregular_exists_antiregular {t : RankedTree BinSym}
    (h : IsDenselyAntiregular t) :
    ∃ (z : List ℕ) (hz : t.IsNode z), IsAntiregular (t.subtree z hz) := by
  rcases (isDenselyAntiregular_iff t).mp h [] t.isNode_nil with ⟨z, hz, hant⟩
  simp only [List.nil_append] at hz hant
  exact ⟨z, hz, hant⟩

/-- Every subtree of a densely antiregular tree is densely antiregular. -/
theorem isDenselyAntiregular_subtree {t : RankedTree BinSym} (h : IsDenselyAntiregular t)
    {u : List ℕ} (hu : t.IsNode u) : IsDenselyAntiregular (t.subtree u hu) := by
  rw [isDenselyAntiregular_iff] at h ⊢
  intro w hw
  have huw : t.IsNode (u ++ w) := (t.subtree_isNode_iff u hu w).mp hw
  rcases h (u ++ w) huw with ⟨z, huwz, hant⟩
  have hwz : (t.subtree u hu).IsNode (w ++ z) := by
    rw [t.subtree_isNode_iff, ← List.append_assoc]
    exact huwz
  refine ⟨z, hwz, ?_⟩
  rw [t.subtree_subtree u hu (w ++ z) hwz]
  simpa [List.append_assoc] using hant

/-- The language of densely antiregular trees over `BinSym`. -/
def denselyAntiregularLang : Set (RankedTree BinSym) :=
  { t : RankedTree BinSym | IsDenselyAntiregular t }

/-- Membership in `denselyAntiregularLang`. -/
theorem mem_denselyAntiregularLang_iff (t : RankedTree BinSym) :
    t ∈ denselyAntiregularLang ↔ IsDenselyAntiregular t :=
  Iff.rfl

/-- Helper choosing `a` for palindromes and `b` otherwise. -/
private def palSym (u : List ℕ) : BinSym 2 :=
  if u = u.reverse then .a else .b

/-- The palindrome tree over `BinSym`: binary word `u` is labeled `a` if `u = u.reverse`, and `b`
otherwise (`main.tex:299-301`). -/
def palindromeTree : RankedTree BinSym where
  label u := if ∀ d ∈ u, d < 2 then some ⟨2, palSym u⟩ else none
  root_isSome := by simp
  children_iff u i := by
    constructor
    · intro h
      split_ifs at h with hall
      · have hu : ∀ d ∈ u, d < 2 := fun d hd ↦ hall d (List.mem_append_left [i] hd)
        have hi : i < 2 := hall i (List.mem_append_right u (List.mem_singleton_self i))
        refine ⟨2, palSym u, ?_, hi⟩
        split_ifs
        rfl
      · simp at h
    · rintro ⟨k, σ, hu, hi⟩
      have hk := BinSym.rank_eq_two σ
      subst hk
      split_ifs at hu with hall
      have hall' : ∀ d ∈ u ++ [i], d < 2 := by
        intro d hd
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hall d hd
        · exact hi
      split_ifs
      rfl

/-- Label lookup in `palindromeTree`. -/
theorem palindromeTree_label_of_binary {u : List ℕ} (hu : ∀ d ∈ u, d < 2) :
    palindromeTree.label u = some ⟨2, if u = u.reverse then .a else .b⟩ := by
  unfold palindromeTree palSym
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]

/-- Helper for Lemma 1: distinct binary words `u` and `v` with `u.length ≤ v.length` can be
distinguished by a binary suffix `z` making `u ++ z` a palindrome and `v ++ z` not. -/
private theorem palindrome_distinguish_le {u v : List ℕ}
    (hu : ∀ d ∈ u, d < 2) (hv : ∀ d ∈ v, d < 2) (hne : u ≠ v) (hlen : u.length ≤ v.length) :
    ∃ z : List ℕ, (∀ d ∈ z, d < 2) ∧
      (u ++ z) = (u ++ z).reverse ∧ (v ++ z) ≠ (v ++ z).reverse := by
  by_cases heq : u.length = v.length
  · refine ⟨u.reverse, fun d hd ↦ hu d (List.mem_reverse.mp hd), by simp, ?_⟩
    intro hpal
    rw [List.reverse_append, List.reverse_reverse] at hpal
    have htake := congrArg (fun l ↦ l.take u.length) hpal
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_append_of_le_length le_rfl, List.take_length] at htake
    exact hne htake.symm
  · have hlt : u.length < v.length := Nat.lt_of_le_of_ne hlen heq
    let c := v[u.length]'hlt
    have hc : c < 2 := hv c (List.getElem_mem hlt)
    let d := 1 - c
    have hd : d < 2 := by omega
    have hdc : d ≠ c := by omega
    refine ⟨d :: u.reverse, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hd
      · exact hu x (List.mem_reverse.mp hx)
    · simp [List.reverse_cons, List.append_assoc]
    · intro hpal
      have hidx_l : u.length < (v ++ d :: u.reverse).length := by simp; omega
      have hidx_r : u.length < (v ++ d :: u.reverse).reverse.length := by
        rw [List.length_reverse]; exact hidx_l
      have hget := congrArg (fun l ↦ l[u.length]?) hpal
      rw [List.getElem?_eq_getElem hidx_l, List.getElem?_eq_getElem hidx_r] at hget
      injection hget with hval
      rw [List.getElem_append_left hlt] at hval
      rw [List.getElem_reverse] at hval
      have hpos : (v ++ d :: u.reverse).length - 1 - u.length = v.length := by
        simp only [List.length_append, List.length_cons, List.length_reverse]
        omega
      have hval' : c = (v ++ d :: u.reverse)[v.length]'(by simp) := by
        dsimp only [c]
        simpa [hpos] using hval
      rw [List.getElem_append_right le_rfl] at hval'
      simp only [Nat.sub_self, List.getElem_cons_zero] at hval'
      exact hdc hval'.symm

/-- `palindromeTree` is antiregular. -/
theorem isAntiregular_palindromeTree : IsAntiregular palindromeTree := by
  intro u v hu hv hsub
  by_contra hne
  have hu_bin := (BinSym.isNode_iff_binary palindromeTree u).mp hu
  have hv_bin := (BinSym.isNode_iff_binary palindromeTree v).mp hv
  have hdist : ∃ z : List ℕ, (∀ d ∈ z, d < 2) ∧
      ((u ++ z = (u ++ z).reverse) ↔ ¬ (v ++ z = (v ++ z).reverse)) := by
    rcases le_total u.length v.length with hle | hle
    · rcases palindrome_distinguish_le hu_bin hv_bin hne hle with ⟨z, hz, h1, h2⟩
      exact ⟨z, hz, ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
    · rcases palindrome_distinguish_le hv_bin hu_bin (Ne.symm hne) hle with ⟨z, hz, h1, h2⟩
      exact ⟨z, hz, ⟨fun hu' ↦ absurd hu' h2, fun hv' ↦ absurd h1 hv'⟩⟩
  rcases hdist with ⟨z, hz, hiff⟩
  have hlab := congrArg (fun T : RankedTree BinSym ↦ T.label z) hsub
  rw [RankedTree.subtree_label, RankedTree.subtree_label] at hlab
  have huz : ∀ d ∈ u ++ z, d < 2 := fun d hd ↦
    (List.mem_append.mp hd).elim (hu_bin d) (hz d)
  have hvz : ∀ d ∈ v ++ z, d < 2 := fun d hd ↦
    (List.mem_append.mp hd).elim (hv_bin d) (hz d)
  rw [palindromeTree_label_of_binary huz, palindromeTree_label_of_binary hvz] at hlab
  injection hlab with hsig
  have hsym : (if u ++ z = (u ++ z).reverse then BinSym.a else BinSym.b) =
      (if v ++ z = (v ++ z).reverse then BinSym.a else BinSym.b) := eq_of_heq (Sigma.mk.inj hsig).2
  split_ifs at hsym with hp hq hq
  · exact hiff.mp hp hq
  · exact hp (hiff.mpr hq)

/-- **Lemma 1** (`lem:exist-antiregular`, `main.tex:296-298`): antiregular binary trees exist. -/
theorem exists_antiregular : ∃ t : RankedTree BinSym, IsAntiregular t :=
  ⟨palindromeTree, isAntiregular_palindromeTree⟩

/-- No regular tree over `BinSym` is antiregular. -/
theorem not_isAntiregular_of_isRegularTree {t : RankedTree BinSym} (hreg : t.IsRegularTree) :
    ¬ IsAntiregular t := by
  intro hant
  rw [RankedTree.isRegularTree_iff] at hreg
  have hnode : ∀ n : ℕ, t.IsNode (List.replicate n 0) := fun n ↦
    (BinSym.isNode_iff_binary t _).mpr fun d hd ↦ by
      rw [List.mem_replicate] at hd
      omega
  let f : ℕ → ↑(Set.range (fun u : { u : List ℕ // t.IsNode u } ↦ t.subtree u.1 u.2)) :=
    fun n ↦ ⟨t.subtree (List.replicate n 0) (hnode n), ⟨⟨List.replicate n 0, hnode n⟩, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have heq : t.subtree (List.replicate m 0) (hnode m) =
        t.subtree (List.replicate n 0) (hnode n) := congrArg Subtype.val hmn
    have hlist := hant (List.replicate m 0) (List.replicate n 0) (hnode m) (hnode n) heq
    have hlen := congrArg List.length hlist
    simpa using hlen
  have hfin_sub : Finite ↑(Set.range (fun u : { u : List ℕ // t.IsNode u } ↦ t.subtree u.1 u.2)) :=
    Set.Finite.to_subtype hreg
  have : Finite ℕ := Finite.of_injective f hf_inj
  exact not_finite ℕ

/-- Every subtree of a regular tree is regular. -/
theorem isRegularTree_subtree {S : ℕ → Type*} {t : RankedTree S} (hreg : t.IsRegularTree)
    {u : List ℕ} (hu : t.IsNode u) : (t.subtree u hu).IsRegularTree := by
  rw [RankedTree.isRegularTree_iff] at hreg ⊢
  refine hreg.subset ?_
  rintro s ⟨⟨w, hw⟩, rfl⟩
  exact ⟨⟨u ++ w, (t.subtree_isNode_iff u hu w).mp hw⟩, (t.subtree_subtree u hu w hw).symm⟩

/-- No regular tree over `BinSym` is densely antiregular. -/
theorem not_isDenselyAntiregular_of_isRegularTree {t : RankedTree BinSym}
    (hreg : t.IsRegularTree) : ¬ IsDenselyAntiregular t := by
  intro hda
  rw [isDenselyAntiregular_iff] at hda
  rcases hda [] t.isNode_nil with ⟨w, hw, hant⟩
  exact not_isAntiregular_of_isRegularTree (isRegularTree_subtree hreg hw) hant

/-- **Lemma 2** (`lem:densely-antiregular-is-not-regular`, `main.tex:307-309`): the language of
densely antiregular trees is not regular. -/
theorem denselyAntiregularLang_not_regular : ¬ IsRegularTreeLanguage denselyAntiregularLang := by
  intro hreg
  have hne : denselyAntiregularLang.Nonempty :=
    ⟨palindromeTree, isDenselyAntiregular_of_isAntiregular isAntiregular_palindromeTree⟩
  rcases hreg.exists_regularTree hne with ⟨t, ht_mem, ht_reg⟩
  exact not_isDenselyAntiregular_of_isRegularTree ht_reg ht_mem

/-! ### Four Kinds of Terms and Finiteness of Kind 4 (`main.tex:314-340`) -/

/-- The four mutually exclusive kinds of a term `t : Clone BinSym n` (`main.tex:315-320`). -/
inductive TermKind : Type
  /-- Kind 1: some subtree has no ports and is not densely antiregular. -/
  | kind1 : TermKind
  /-- Kind 2: some subtree has no ports and every subtree without ports is densely antiregular. -/
  | kind2 : TermKind
  /-- Kind 3: every subtree has a port and some port name is used at least twice. -/
  | kind3 : TermKind
  /-- Kind 4: every subtree has a port and every port name is used exactly once. -/
  | kind4 : TermKind
  deriving DecidableEq

/-- Predicate for Kind 1 (`main.tex:316`). -/
def IsKind1 {n : ℕ} (t : Clone BinSym n) : Prop :=
  ∃ (u : List ℕ) (hu : t.tree.IsNode u) (hnp : ¬ PreTerm.HasPort (t.tree.subtree u hu)),
    ¬ IsDenselyAntiregular (PreTerm.toRankedTree (t.tree.subtree u hu) hnp)

/-- Predicate for Kind 2 (`main.tex:317`). -/
def IsKind2 {n : ℕ} (t : Clone BinSym n) : Prop :=
  (∃ (u : List ℕ) (hu : t.tree.IsNode u), ¬ PreTerm.HasPort (t.tree.subtree u hu)) ∧
  ∀ (u : List ℕ) (hu : t.tree.IsNode u) (hnp : ¬ PreTerm.HasPort (t.tree.subtree u hu)),
    IsDenselyAntiregular (PreTerm.toRankedTree (t.tree.subtree u hu) hnp)

/-- Predicate for Kind 3 (`main.tex:318`). -/
def IsKind3 {n : ℕ} (t : Clone BinSym n) : Prop :=
  (∀ (u : List ℕ) (hu : t.tree.IsNode u), PreTerm.HasPort (t.tree.subtree u hu)) ∧
  PreTerm.PortOccursTwice t.tree

/-- Predicate for Kind 4 (`main.tex:319`): every subtree has a port and every port name is used
exactly once (equivalently, no port occurs twice since `t.allPortsUsed`). -/
def IsKind4 {n : ℕ} (t : Clone BinSym n) : Prop :=
  (∀ (u : List ℕ) (hu : t.tree.IsNode u), PreTerm.HasPort (t.tree.subtree u hu)) ∧
  ¬ PreTerm.PortOccursTwice t.tree

/-- Characterization of `IsKind1`. -/
theorem isKind1_iff {n : ℕ} (t : Clone BinSym n) :
    IsKind1 t ↔
      ∃ (u : List ℕ) (hu : t.tree.IsNode u) (hnp : ¬ PreTerm.HasPort (t.tree.subtree u hu)),
        ¬ IsDenselyAntiregular (PreTerm.toRankedTree (t.tree.subtree u hu) hnp) :=
  Iff.rfl

/-- Characterization of `IsKind2`. -/
theorem isKind2_iff {n : ℕ} (t : Clone BinSym n) :
    IsKind2 t ↔
      (∃ (u : List ℕ) (hu : t.tree.IsNode u), ¬ PreTerm.HasPort (t.tree.subtree u hu)) ∧
      ∀ (u : List ℕ) (hu : t.tree.IsNode u) (hnp : ¬ PreTerm.HasPort (t.tree.subtree u hu)),
        IsDenselyAntiregular (PreTerm.toRankedTree (t.tree.subtree u hu) hnp) :=
  Iff.rfl

/-- Characterization of `IsKind3`. -/
theorem isKind3_iff {n : ℕ} (t : Clone BinSym n) :
    IsKind3 t ↔
      (∀ (u : List ℕ) (hu : t.tree.IsNode u), PreTerm.HasPort (t.tree.subtree u hu)) ∧
      PreTerm.PortOccursTwice t.tree :=
  Iff.rfl

/-- Characterization of `IsKind4`. -/
theorem isKind4_iff {n : ℕ} (t : Clone BinSym n) :
    IsKind4 t ↔
      (∀ (u : List ℕ) (hu : t.tree.IsNode u), PreTerm.HasPort (t.tree.subtree u hu)) ∧
      ¬ PreTerm.PortOccursTwice t.tree :=
  Iff.rfl

/-- `IsKind4` is equivalent to every subtree having a port and every port occurring at a unique
node. -/
theorem isKind4_iff_unique_ports {n : ℕ} (t : Clone BinSym n) :
    IsKind4 t ↔
      (∀ (u : List ℕ) (hu : t.tree.IsNode u), PreTerm.HasPort (t.tree.subtree u hu)) ∧
      ∀ i : Fin n, ∃! u : List ℕ, t.tree.label u = some ⟨0, .port i⟩ := by
  rw [isKind4_iff, PreTerm.portOccursTwice_iff]
  constructor
  · rintro ⟨hall, hnot⟩
    refine ⟨hall, fun i ↦ ?_⟩
    rcases (PreTerm.allPortsUsed_iff t.tree).mp t.allPortsUsed i with ⟨u, hu⟩
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    by_contra hne
    exact hnot ⟨i, v, u, hne, hv, hu⟩
  · rintro ⟨hall, huniq⟩
    refine ⟨hall, ?_⟩
    rintro ⟨i, u, v, hne, hu, hv⟩
    rcases huniq i with ⟨w, _, hw⟩
    exact hne ((hw u hu).trans (hw v hv).symm)

/-- Classification map assigning each term `t : Clone BinSym n` its unique `TermKind`. -/
noncomputable def termKind {n : ℕ} (t : Clone BinSym n) : TermKind := by
  classical
  exact if IsKind1 t then .kind1
    else if IsKind2 t then .kind2
    else if IsKind3 t then .kind3
    else .kind4

/-- `termKind t = .kind1 ↔ IsKind1 t`. -/
theorem termKind_eq_kind1_iff {n : ℕ} (t : Clone BinSym n) :
    termKind t = .kind1 ↔ IsKind1 t := by
  unfold termKind
  split_ifs with h1 h2 h3 <;> simp [h1]

/-- `termKind t = .kind2 ↔ IsKind2 t`. -/
theorem termKind_eq_kind2_iff {n : ℕ} (t : Clone BinSym n) :
    termKind t = .kind2 ↔ IsKind2 t := by
  unfold termKind
  split_ifs with h1 h2 h3
  · constructor
    · intro h; cases h
    · intro h2'
      rcases h1 with ⟨u, hu, hnp, hnda⟩
      exact absurd (h2'.2 u hu hnp) hnda
  · simp [h2]
  · simp [h2]
  · simp [h2]

/-- `termKind t = .kind3 ↔ IsKind3 t`. -/
theorem termKind_eq_kind3_iff {n : ℕ} (t : Clone BinSym n) :
    termKind t = .kind3 ↔ IsKind3 t := by
  unfold termKind
  split_ifs with h1 h2 h3
  · constructor
    · intro h; cases h
    · intro h3'
      rcases h1 with ⟨u, hu, hnp, _⟩
      exact absurd (h3'.1 u hu) hnp
  · constructor
    · intro h; cases h
    · intro h3'
      rcases h2.1 with ⟨u, hu, hnp⟩
      exact absurd (h3'.1 u hu) hnp
  · simp [h3]
  · simp [h3]

/-- `termKind t = .kind4 ↔ IsKind4 t`. -/
theorem termKind_eq_kind4_iff {n : ℕ} (t : Clone BinSym n) :
    termKind t = .kind4 ↔ IsKind4 t := by
  unfold termKind
  split_ifs with h1 h2 h3
  · constructor
    · intro h; cases h
    · intro h4'
      rcases h1 with ⟨u, hu, hnp, _⟩
      exact absurd (h4'.1 u hu) hnp
  · constructor
    · intro h; cases h
    · intro h4'
      rcases h2.1 with ⟨u, hu, hnp⟩
      exact absurd (h4'.1 u hu) hnp
  · constructor
    · intro h; cases h
    · intro h4'
      exact absurd h3.2 h4'.2
  · simp only [true_iff]
    have hall : ∀ (u : List ℕ) (hu : t.tree.IsNode u), PreTerm.HasPort (t.tree.subtree u hu) := by
      intro u hu
      by_contra hnp
      by_cases hall_da :
          ∀ (v : List ℕ) (hv : t.tree.IsNode v) (hnpv : ¬ PreTerm.HasPort (t.tree.subtree v hv)),
            IsDenselyAntiregular (PreTerm.toRankedTree (t.tree.subtree v hv) hnpv)
      · exact h2 ⟨⟨u, hu, hnp⟩, hall_da⟩
      · push Not at hall_da
        exact h1 hall_da
    have hnot : ¬ PreTerm.PortOccursTwice t.tree := fun htw ↦ h3 ⟨hall, htw⟩
    exact ⟨hall, hnot⟩

/-- Any term of Kind 3 or Kind 4 has positive rank (`0 < n`). -/
theorem pos_rank_of_termKind_eq_kind3 {n : ℕ} {t : Clone BinSym n} (h : termKind t = .kind3) :
    0 < n := by
  rcases (termKind_eq_kind3_iff t).mp h with ⟨hall, _⟩
  rcases (PreTerm.hasPort_iff _).mp (hall [] t.tree.isNode_nil) with ⟨_, i, _⟩
  exact Fin.pos i

/-- Any term of Kind 4 has positive rank (`0 < n`), in fact `2 ≤ n`! -/
theorem two_le_rank_of_termKind_eq_kind4 {n : ℕ} {t : Clone BinSym n} (h : termKind t = .kind4) :
    2 ≤ n := by
  rcases (termKind_eq_kind4_iff t).mp h with ⟨hall, hnot⟩
  rcases t.root_label_exists_sym with ⟨k, σ, hσ⟩
  have hk := BinSym.rank_eq_two σ
  subst hk
  have h0 : t.tree.IsNode [0] :=
    (t.tree.isNode_append_singleton_iff [] 0).mpr ⟨2, .sym σ, hσ, by omega⟩
  have h1 : t.tree.IsNode [1] :=
    (t.tree.isNode_append_singleton_iff [] 1).mpr ⟨2, .sym σ, hσ, by omega⟩
  rcases (PreTerm.hasPort_iff _).mp (hall [0] h0) with ⟨w0, i0, hi0⟩
  rcases (PreTerm.hasPort_iff _).mp (hall [1] h1) with ⟨w1, i1, hi1⟩
  rw [RankedTree.subtree_label] at hi0 hi1
  have hne : i0 ≠ i1 := by
    intro heq
    subst heq
    exact hnot ((PreTerm.portOccursTwice_iff _).mpr ⟨i0, [0] ++ w0, [1] ++ w1, by simp, hi0, hi1⟩)
  by_contra hlt
  have hle : n ≤ 1 := by omega
  have : i0.1 = i1.1 := by omega
  exact hne (Fin.ext this)

/-- Rank-0 terms of `Clone BinSym 0` are of Kind 2 iff the corresponding binary tree is densely
antiregular (`main.tex:342`). -/
theorem termKind_zero_eq_kind2_iff (t : RankedTree BinSym) :
    termKind (rankedTreeEquivCloneZero BinSym t) = .kind2 ↔ IsDenselyAntiregular t := by
  rw [termKind_eq_kind2_iff, isKind2_iff]
  constructor
  · rintro ⟨_, hall⟩
    have hnp : ¬ PreTerm.HasPort ((rankedTreeEquivCloneZero BinSym t).tree.subtree []
        (rankedTreeEquivCloneZero BinSym t).tree.isNode_nil) := by
      rw [PreTerm.hasPort_iff]
      rintro ⟨_, i, _⟩
      exact Fin.elim0 i
    have hda := hall [] (rankedTreeEquivCloneZero BinSym t).tree.isNode_nil hnp
    have heq : PreTerm.toRankedTree ((rankedTreeEquivCloneZero BinSym t).tree.subtree []
        (rankedTreeEquivCloneZero BinSym t).tree.isNode_nil) hnp = t := by
      apply RankedTree.ext
      funext u
      cases hl : t.label u with
      | none =>
        cases hl' : (PreTerm.toRankedTree _ hnp).label u with
        | none => rfl
        | some x =>
          rcases x with ⟨k, σ⟩
          have h1 := (PreTerm.toRankedTree_label_eq hnp u).mp hl'
          rw [RankedTree.subtree_label, List.nil_append, rankedTreeEquivCloneZero_tree,
            PreTerm.ofRankedTree_label, hl] at h1
          cases h1
      | some x =>
        rcases x with ⟨k, σ⟩
        rw [(PreTerm.toRankedTree_label_eq hnp u).mpr]
        rw [RankedTree.subtree_label, List.nil_append, rankedTreeEquivCloneZero_tree,
          PreTerm.ofRankedTree_label, hl]
        rfl
    rwa [heq] at hda
  · intro hda
    refine ⟨⟨[], (rankedTreeEquivCloneZero BinSym t).tree.isNode_nil, by
      rw [PreTerm.hasPort_iff]; rintro ⟨_, i, _⟩; exact Fin.elim0 i⟩, ?_⟩
    intro u hu hnp
    have hu_t : t.IsNode u := by
      rw [RankedTree.isNode_iff_isSome] at hu ⊢
      rw [rankedTreeEquivCloneZero_tree, PreTerm.ofRankedTree_label] at hu
      cases h : t.label u with
      | none => simp [h] at hu
      | some _ => rfl
    have heq : PreTerm.toRankedTree ((rankedTreeEquivCloneZero BinSym t).tree.subtree u hu) hnp =
        t.subtree u hu_t := by
      apply RankedTree.ext
      funext z
      cases hl : (t.subtree u hu_t).label z with
      | none =>
        rw [RankedTree.subtree_label] at hl
        cases hl' : (PreTerm.toRankedTree _ hnp).label z with
        | none => rfl
        | some x =>
          rcases x with ⟨k, σ⟩
          have h1 := (PreTerm.toRankedTree_label_eq hnp z).mp hl'
          rw [RankedTree.subtree_label, rankedTreeEquivCloneZero_tree,
            PreTerm.ofRankedTree_label, hl] at h1
          cases h1
      | some x =>
        rcases x with ⟨k, σ⟩
        rw [RankedTree.subtree_label] at hl
        rw [(PreTerm.toRankedTree_label_eq hnp z).mpr]
        rw [RankedTree.subtree_label, rankedTreeEquivCloneZero_tree,
          PreTerm.ofRankedTree_label, hl]
        rfl
    rw [heq]
    exact isDenselyAntiregular_subtree hda hu_t

/-- Rank-0 terms of `Clone BinSym 0` are of Kind 1 iff the corresponding binary tree is not
densely antiregular (`main.tex:342`). -/
theorem termKind_zero_eq_kind1_iff (t : RankedTree BinSym) :
    termKind (rankedTreeEquivCloneZero BinSym t) = .kind1 ↔ ¬ IsDenselyAntiregular t := by
  rw [← termKind_zero_eq_kind2_iff]
  cases hk : termKind (rankedTreeEquivCloneZero BinSym t) with
  | kind1 => simp
  | kind2 => simp
  | kind3 => exact absurd (pos_rank_of_termKind_eq_kind3 hk) (by omega)
  | kind4 => exact absurd (two_le_rank_of_termKind_eq_kind4 hk) (by omega)

/-- Depth bound for Kind-4 terms: every node of a Kind-4 term of rank `n` has depth `< n`
(`main.tex:333`). -/
theorem kind4_node_length_lt {n : ℕ} {t : Clone BinSym n} (h4 : termKind t = .kind4)
    {u : List ℕ} (hu : t.tree.IsNode u) : u.length < n := by
  classical
  rcases (termKind_eq_kind4_iff t).mp h4 with ⟨hall, hnot⟩
  let ports : List ℕ → Finset (Fin n) := fun v ↦
    Finset.univ.filter (fun i : Fin n ↦ ∃ w : List ℕ, t.tree.label (v ++ w) = some ⟨0, .port i⟩)
  have hcard_pos : ∀ v, t.tree.IsNode v → 0 < (ports v).card := by
    intro v hv
    rcases (PreTerm.hasPort_iff _).mp (hall v hv) with ⟨w, i, hi⟩
    rw [RankedTree.subtree_label] at hi
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hi⟩⟩
  have hcard_step : ∀ v d, t.tree.IsNode (v ++ [d]) → (ports (v ++ [d])).card < (ports v).card := by
    intro v d hvd
    rcases (t.tree.isNode_append_singleton_iff v d).mp hvd with ⟨k, sym, hv_lab, hdlt⟩
    cases sym with
    | port i => exact absurd hdlt (Nat.not_lt_zero d)
    | sym σ =>
      have hk := BinSym.rank_eq_two σ
      subst hk
      let d' := 1 - d
      have hd' : d' < 2 := by omega
      have hne_d : d' ≠ d := by omega
      have hvd' : t.tree.IsNode (v ++ [d']) :=
        (t.tree.isNode_append_singleton_iff v d').mpr ⟨2, .sym σ, hv_lab, hd'⟩
      rcases Finset.card_pos.mp (hcard_pos (v ++ [d']) hvd') with ⟨i', hi'⟩
      rcases (Finset.mem_filter.mp hi').2 with ⟨w', hw'⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨w, hw⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, d :: w, by simpa [List.append_assoc] using hw⟩
      · intro heq
        have hi'_in : i' ∈ ports v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ i', d' :: w', by simpa [List.append_assoc] using hw'⟩
        rw [← heq] at hi'_in
        rcases (Finset.mem_filter.mp hi'_in).2 with ⟨w, hw⟩
        have hpath_ne : (v ++ [d]) ++ w ≠ (v ++ [d']) ++ w' := by
          intro hpeq
          have h1 : [d] ++ w = [d'] ++ w' :=
            List.append_cancel_left (as := v) (by simpa [List.append_assoc] using hpeq)
          injection h1 with hdd
          exact hne_d hdd.symm
        exact hnot ((PreTerm.portOccursTwice_iff _).mpr ⟨i', _, _, hpath_ne, hw, hw'⟩)
  have hsum : ∀ v, t.tree.IsNode v → (ports v).card + v.length ≤ (ports []).card := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton vs d ih =>
      intro hvd
      have hvs : t.tree.IsNode vs := RankedTree.isNode_of_append_singleton hvd
      have h1 := ih hvs
      have h2 := hcard_step vs d hvd
      simp only [List.length_append, List.length_singleton]
      omega
  have hle_n : (ports []).card ≤ n := by
    calc (ports []).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hpos := hcard_pos u hu
  have hs := hsum u hu
  omega

/-- Every node of a term `t : Clone BinSym n` is a binary word (`∀ d ∈ u, d < 2`). -/
theorem BinSym.clone_isNode_binary {n : ℕ} (t : Clone BinSym n) {u : List ℕ}
    (hu : t.tree.IsNode u) : ∀ d ∈ u, d < 2 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton xs d ih =>
    have hxs : t.tree.IsNode xs := RankedTree.isNode_of_append_singleton hu
    rcases (t.tree.isNode_append_singleton_iff xs d).mp hu with ⟨k, sym, _, hdlt⟩
    have hd : d < 2 := by
      cases sym with
      | port i => exact absurd hdlt (Nat.not_lt_zero d)
      | sym σ => rw [BinSym.rank_eq_two σ] at hdlt; exact hdlt
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih hxs x hx
    · exact hd

/-- For every rank `n`, there are only finitely many Kind-4 terms in `Clone BinSym n`
(`main.tex:333`). -/
theorem finite_kind4_terms (n : ℕ) :
    Finite { t : Clone BinSym n // termKind t = .kind4 } := by
  classical
  -- Encode each Kind-4 term by its label map on binary words of length `< n`.
  let Dom := Σ m : Fin n, Fin m.1 → Fin 2
  let Cod := Option (BinSym 2 ⊕ Fin n)
  let encode : { t : Clone BinSym n // termKind t = .kind4 } → (Dom → Cod) :=
    fun t ⟨m, w⟩ ↦
      match t.1.tree.label (List.ofFn (fun j : Fin m.1 ↦ (w j).1)) with
      | none => none
      | some ⟨0, .port i⟩ => some (Sum.inr i)
      | some ⟨2, .sym σ⟩ => some (Sum.inl σ)
      | some ⟨_, .sym _⟩ => none
  have henc_inj : Function.Injective encode := by
    intro t₁ t₂ heq
    apply Subtype.ext
    apply Clone.ext
    apply RankedTree.ext
    funext u
    by_cases hbin : u.length < n ∧ ∀ d ∈ u, d < 2
    · let m : Fin n := ⟨u.length, hbin.1⟩
      let w : Fin m.1 → Fin 2 := fun j ↦ ⟨u[j.1]'j.2, hbin.2 u[j.1] (List.getElem_mem j.2)⟩
      have hu_eq : List.ofFn (fun j : Fin m.1 ↦ (w j).1) = u := by
        apply List.ext_getElem
        · simp [m]
        · intro i hi₁ hi₂
          simp [w]
      have hval := congrFun heq ⟨m, w⟩
      dsimp only [encode] at hval
      rw [hu_eq] at hval
      cases h1 : t₁.1.tree.label u with
      | none =>
        cases h2 : t₂.1.tree.label u with
        | none => rfl
        | some x₂ =>
          rcases x₂ with ⟨k₂, sym₂⟩
          rw [h1, h2] at hval
          cases sym₂ with
          | port i₂ => simp at hval
          | sym σ₂ =>
            have hk₂ := BinSym.rank_eq_two σ₂
            subst hk₂
            simp at hval
      | some x₁ =>
        rcases x₁ with ⟨k₁, sym₁⟩
        cases h2 : t₂.1.tree.label u with
        | none =>
          rw [h1, h2] at hval
          cases sym₁ with
          | port i₁ => simp at hval
          | sym σ₁ =>
            have hk₁ := BinSym.rank_eq_two σ₁
            subst hk₁
            simp at hval
        | some x₂ =>
          rcases x₂ with ⟨k₂, sym₂⟩
          rw [h1, h2] at hval
          cases sym₁ with
          | port i₁ =>
            cases sym₂ with
            | port i₂ =>
              injection hval with hsum
              injection hsum with hi
              subst hi
              rfl
            | sym σ₂ =>
              have hk₂ := BinSym.rank_eq_two σ₂
              subst hk₂
              cases hval
          | sym σ₁ =>
            have hk₁ := BinSym.rank_eq_two σ₁
            subst hk₁
            cases sym₂ with
            | port i₂ => cases hval
            | sym σ₂ =>
              have hk₂ := BinSym.rank_eq_two σ₂
              subst hk₂
              injection hval with hsum
              injection hsum with hσ
              subst hσ
              rfl
    · have hnone : ∀ (t : { t : Clone BinSym n // termKind t = .kind4 }),
          t.1.tree.label u = none := by
        intro t
        cases h : t.1.tree.label u with
        | none => rfl
        | some _ =>
          have hnode : t.1.tree.IsNode u := RankedTree.isNode_of_label_eq_some h
          exact absurd ⟨kind4_node_length_lt t.2 hnode, BinSym.clone_isNode_binary t.1 hnode⟩ hbin
      rw [hnone t₁, hnone t₂]
  have : Fintype (BinSym 2) :=
    ⟨{BinSym.a, BinSym.b}, fun x ↦ by cases x <;> simp⟩
  have : Finite (Dom → Cod) := Finite.of_fintype (Dom → Cod)
  exact Finite.of_injective encode henc_inj

end Papers.arxiv_1804_06667

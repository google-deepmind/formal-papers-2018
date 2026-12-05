module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1807_11211.SmallCases

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Base Case $n = 7$ and Trace-Complement Construction (`arXiv:1807.11211v1`)

Proves the trace-complement missing-pair Berge-$K_4$ construction and the sharp upper bounds
`#H.edges ≤ 12 = balancedPartiteCount 7` (`Fintype.card V = 7`) and
`#H.edges ≤ 18 = balancedPartiteCount 8` (`Fintype.card V = 8`) for all triple systems `H`
satisfying `¬ ContainsBoundedBergeK4 H 9`, completing the three residue-class base cases
$n \in \{6, 7, 8\}$ needed to launch the $3$-step induction `n → n - 3` across all $n \ge 6$.
-/

@[expose] public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Trace-complement missing-pair Berge-$K_4$ construction -/

section TraceComplementSDR

/-- **Trace-Complement Missing-Pair Lemma**: on a vertex set `V` of size `≤ 9`, given a base triple
`A` and an injective $4$-tuple `g : Fin 4 → {v : V // v ∉ A}`, if for each of the $6$ pairs
`i < j` in `Fin 4` we either have `(traceSimpleGraph H A).Adj (g i) (g j)` or an induced triple in
`V \ A` covering `(g i, g j)` (with at most $2$ pairs using induced triples, represented by distinct
triples when there are $2$), then `ContainsBoundedBergeK4 H 9` holds. -/
theorem containsBoundedBergeK4_of_trace_or_induce {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card V ≤ 9)
    {A : Finset V} {g : Fin 4 → {v : V // v ∉ A}} (hginj : Function.Injective g)
    {miss : List (Fin 4 × Fin 4)}
    (hcov_G : ∀ i j : Fin 4, i < j →
      (i, j) ∈ miss ∨ (traceSimpleGraph H A).Adj (g i) (g j))
    (hcov_M :
      miss = [] ∨
      (∃ p₁, miss = [p₁] ∧ ∃ e₁ ∈ H.edges, e₁ ⊆ univ \ A ∧
        (g p₁.1).1 ∈ e₁ ∧ (g p₁.2).1 ∈ e₁) ∨
      (∃ p₁ p₂, miss = [p₁, p₂] ∧ ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, e₁ ≠ e₂ ∧
        e₁ ⊆ univ \ A ∧ e₂ ⊆ univ \ A ∧
        (g p₁.1).1 ∈ e₁ ∧ (g p₁.2).1 ∈ e₁ ∧
        (g p₂.1).1 ∈ e₂ ∧ (g p₂.2).1 ∈ e₂)) :
    ContainsBoundedBergeK4 H 9 := by
  classical
  have hex_trace : ∀ {i j : Fin 4}, (traceSimpleGraph H A).Adj (g i) (g j) →
      ∃ e ∈ H.edges, (g i).1 ∈ e ∧ (g j).1 ∈ e ∧ e \ A = {(g i).1, (g j).1} := by
    intro i j hadj
    rcases traceSimpleGraph_adj_iff_exists.mp hadj with ⟨hne, e, heH, hi, hj, hc1⟩
    refine ⟨e, heH, hi, hj, ?_⟩
    apply eq_of_subset_of_card_le
    · have hs : ({(g i).1, (g j).1} : Finset V) ⊆ e \ A := by
        intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · exact mem_sdiff.mpr ⟨hi, (g i).2⟩
        · rw [mem_singleton.mp hu']; exact mem_sdiff.mpr ⟨hj, (g j).2⟩
      have hcs := card_sdiff_add_card_inter e A
      rw [H.edge_card e heH, hc1] at hcs
      exact (eq_of_subset_of_card_le hs
        (by rw [card_pair (fun h ↦ hne (Subtype.ext h))]; omega)).symm.subset
    · have hcs := card_sdiff_add_card_inter e A
      rw [H.edge_card e heH, hc1] at hcs
      rw [card_pair (fun h ↦ hne (Subtype.ext h))]
      omega
  have hex_tagged : ∃ (e₁ e₂ : Finset V) (p₁ p₂ : Fin 4 × Fin 4),
      e₁ ≠ e₂ ∧ p₁ ≠ p₂ ∧
      ∀ i j : Fin 4, i < j →
        ∃ e ∈ H.edges, (g i).1 ∈ e ∧ (g j).1 ∈ e ∧
          ((e \ A = {(g i).1, (g j).1} ∧ #(e \ A) = 2) ∨
           (e = e₁ ∧ #(e \ A) = 3 ∧ (i, j) = p₁) ∨
           (e = e₂ ∧ #(e \ A) = 3 ∧ (i, j) = p₂)) := by
    rcases hcov_M with rfl | ⟨p₁, rfl, e₁, he₁H, he₁S, hp₁a, hp₁b⟩ |
        ⟨p₁, p₂, rfl, e₁, he₁H, e₂, he₂H, he12, he₁S, he₂S, hp₁a, hp₁b, hp₂a, hp₂b⟩
    · refine ⟨∅, {(g 0).1}, (0, 0), (0, 1), by simp, by decide, fun i j hij ↦ ?_⟩
      rcases hcov_G i j hij with hmem | hadj
      · simp at hmem
      · rcases hex_trace hadj with ⟨e, heH, hi, hj, hs⟩
        have hne_ij : (g i).1 ≠ (g j).1 := fun h ↦ (ne_of_lt hij) (hginj (Subtype.ext h))
        exact ⟨e, heH, hi, hj, Or.inl ⟨hs, by rw [hs, card_pair hne_ij]⟩⟩
    · have hc3_1 : #(e₁ \ A) = 3 := by
        rw [sdiff_eq_self_of_disjoint (subset_sdiff.mp he₁S).2, H.edge_card e₁ he₁H]
      have hne_e1 : e₁ ≠ ∅ := fun h ↦ by have := H.edge_card e₁ he₁H; simp [h] at this
      have hp_alt : ∃ q : Fin 4 × Fin 4, p₁ ≠ q :=
        if h : p₁ = (0, 0) then ⟨(0, 1), by rw [h]; decide⟩ else ⟨(0, 0), h⟩
      rcases hp_alt with ⟨p₂, hp12⟩
      refine ⟨e₁, ∅, p₁, p₂, hne_e1, hp12, fun i j hij ↦ ?_⟩
      rcases hcov_G i j hij with hmem | hadj
      · have hij_eq : (i, j) = p₁ := List.mem_singleton.mp hmem
        rcases Prod.mk.inj hij_eq with ⟨rfl, rfl⟩
        exact ⟨e₁, he₁H, hp₁a, hp₁b, Or.inr (Or.inl ⟨rfl, hc3_1, rfl⟩)⟩
      · rcases hex_trace hadj with ⟨e, heH, hi, hj, hs⟩
        have hne_ij : (g i).1 ≠ (g j).1 := fun h ↦ (ne_of_lt hij) (hginj (Subtype.ext h))
        exact ⟨e, heH, hi, hj, Or.inl ⟨hs, by rw [hs, card_pair hne_ij]⟩⟩
    · have hc3_1 : #(e₁ \ A) = 3 := by
        rw [sdiff_eq_self_of_disjoint (subset_sdiff.mp he₁S).2, H.edge_card e₁ he₁H]
      have hc3_2 : #(e₂ \ A) = 3 := by
        rw [sdiff_eq_self_of_disjoint (subset_sdiff.mp he₂S).2, H.edge_card e₂ he₂H]
      by_cases hp12 : p₁ = p₂
      · have hp_alt : ∃ q : Fin 4 × Fin 4, p₁ ≠ q :=
          if h : p₁ = (0, 0) then ⟨(0, 1), by rw [h]; decide⟩ else ⟨(0, 0), h⟩
        rcases hp_alt with ⟨q₂, hq12⟩
        refine ⟨e₁, e₂, p₁, q₂, he12, hq12, fun i j hij ↦ ?_⟩
        rcases hcov_G i j hij with hmem | hadj
        · simp only [← hp12, List.mem_cons, List.not_mem_nil, or_false, or_self] at hmem
          rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
          exact ⟨e₁, he₁H, hp₁a, hp₁b, Or.inr (Or.inl ⟨rfl, hc3_1, rfl⟩)⟩
        · rcases hex_trace hadj with ⟨e, heH, hi, hj, hs⟩
          have hne_ij : (g i).1 ≠ (g j).1 := fun h ↦ (ne_of_lt hij) (hginj (Subtype.ext h))
          exact ⟨e, heH, hi, hj, Or.inl ⟨hs, by rw [hs, card_pair hne_ij]⟩⟩
      · refine ⟨e₁, e₂, p₁, p₂, he12, hp12, fun i j hij ↦ ?_⟩
        rcases hcov_G i j hij with hmem | hadj
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hij1 | hij2
          · rcases Prod.mk.inj hij1 with ⟨rfl, rfl⟩
            exact ⟨e₁, he₁H, hp₁a, hp₁b, Or.inr (Or.inl ⟨rfl, hc3_1, rfl⟩)⟩
          · rcases Prod.mk.inj hij2 with ⟨rfl, rfl⟩
            exact ⟨e₂, he₂H, hp₂a, hp₂b, Or.inr (Or.inr ⟨rfl, hc3_2, rfl⟩)⟩
        · rcases hex_trace hadj with ⟨e, heH, hi, hj, hs⟩
          have hne_ij : (g i).1 ≠ (g j).1 := fun h ↦ (ne_of_lt hij) (hginj (Subtype.ext h))
          exact ⟨e, heH, hi, hj, Or.inl ⟨hs, by rw [hs, card_pair hne_ij]⟩⟩
  rcases hex_tagged with ⟨e₁, e₂, p₁, p₂, he12, hp12, hsel⟩
  rcases hsel 0 1 (by decide) with ⟨t₀₁, ht₀₁H, h01a, h01b, ht₀₁_tag⟩
  rcases hsel 0 2 (by decide) with ⟨t₀₂, ht₀₂H, h02a, h02b, ht₀₂_tag⟩
  rcases hsel 0 3 (by decide) with ⟨t₀₃, ht₀₃H, h03a, h03b, ht₀₃_tag⟩
  rcases hsel 1 2 (by decide) with ⟨t₁₂, ht₁₂H, h12a, h12b, ht₁₂_tag⟩
  rcases hsel 1 3 (by decide) with ⟨t₁₃, ht₁₃H, h13a, h13b, ht₁₃_tag⟩
  rcases hsel 2 3 (by decide) with ⟨t₂₃, ht₂₃H, h23a, h23b, ht₂₃_tag⟩
  have htag_ne : ∀ {i₁ j₁ i₂ j₂ : Fin 4} {s₁ s₂ : Finset V},
      i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      ((s₁ \ A = {(g i₁).1, (g j₁).1} ∧ #(s₁ \ A) = 2) ∨
       (s₁ = e₁ ∧ #(s₁ \ A) = 3 ∧ (i₁, j₁) = p₁) ∨
       (s₁ = e₂ ∧ #(s₁ \ A) = 3 ∧ (i₁, j₁) = p₂)) →
      ((s₂ \ A = {(g i₂).1, (g j₂).1} ∧ #(s₂ \ A) = 2) ∨
       (s₂ = e₁ ∧ #(s₂ \ A) = 3 ∧ (i₂, j₂) = p₁) ∨
       (s₂ = e₂ ∧ #(s₂ \ A) = 3 ∧ (i₂, j₂) = p₂)) →
      s₁ ≠ s₂ := by
    intro i₁ j₁ i₂ j₂ s₁ s₂ hlt₁ hlt₂ hne_pair h₁ h₂ hEq
    subst hEq
    rcases h₁ with ⟨hs₁, hc2⟩ | ⟨rfl, hc3, hp₁_eq⟩ | ⟨rfl, hc3, hp₂_eq⟩ <;>
      rcases h₂ with ⟨hs₂, hc2'⟩ | ⟨heq2, hc3', hp₁_eq'⟩ | ⟨heq2, hc3', hp₂_eq'⟩
    · have hpair_eq := hs₁.symm.trans hs₂
      have hi1_in : (g i₁).1 ∈ ({(g i₂).1, (g j₂).1} : Finset V) :=
        hpair_eq ▸ mem_insert_self _ _
      have hj1_in : (g j₁).1 ∈ ({(g i₂).1, (g j₂).1} : Finset V) :=
        hpair_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hi1_in hj1_in
      have hg_eq : ∀ {a b : Fin 4}, (g a).1 = (g b).1 → a = b :=
        fun h ↦ hginj (Subtype.ext h)
      rcases hi1_in with h_ii | h_ij <;> rcases hj1_in with h_ji | h_jj
      · have := congrArg Fin.val (hg_eq h_ii)
        have := congrArg Fin.val (hg_eq h_ji); omega
      · exact hne_pair (Prod.ext (hg_eq h_ii) (hg_eq h_jj))
      · have := congrArg Fin.val (hg_eq h_ij)
        have := congrArg Fin.val (hg_eq h_ji); omega
      · have := congrArg Fin.val (hg_eq h_ij)
        have := congrArg Fin.val (hg_eq h_jj); omega
    · omega
    · omega
    · omega
    · exact hne_pair (hp₁_eq.trans hp₁_eq'.symm)
    · exact he12 heq2
    · omega
    · exact he12 heq2.symm
    · exact hne_pair (hp₂_eq.trans hp₂_eq'.symm)
  have hnd_v : [(g 0).1, (g 1).1, (g 2).1, (g 3).1].Nodup := by
    have h0123 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
    simpa using h0123.map (fun a b h ↦ hginj (Subtype.ext h))
  refine containsBoundedBergeK4_of_six_triples (S := univ) hnd_v
    ⟨ht₀₁H, ht₀₂H, ht₀₃H, ht₁₂H, ht₁₃H, ht₂₃H⟩ ?_
    ⟨⟨h01a, h01b⟩, ⟨h02a, h02b⟩, ⟨h03a, h03b⟩, ⟨h12a, h12b⟩, ⟨h13a, h13b⟩, ⟨h23a, h23b⟩⟩
    ⟨subset_univ _, subset_univ _, subset_univ _, subset_univ _, subset_univ _, subset_univ _⟩
    (by rwa [card_univ])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  exact ⟨⟨htag_ne (by decide) (by decide) (by decide) ht₀₁_tag ht₀₂_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₁_tag ht₀₃_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₁_tag ht₁₂_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₁_tag ht₁₃_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₁_tag ht₂₃_tag⟩,
         ⟨htag_ne (by decide) (by decide) (by decide) ht₀₂_tag ht₀₃_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₂_tag ht₁₂_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₂_tag ht₁₃_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₂_tag ht₂₃_tag⟩,
         ⟨htag_ne (by decide) (by decide) (by decide) ht₀₃_tag ht₁₂_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₃_tag ht₁₃_tag,
          htag_ne (by decide) (by decide) (by decide) ht₀₃_tag ht₂₃_tag⟩,
         ⟨htag_ne (by decide) (by decide) (by decide) ht₁₂_tag ht₁₃_tag,
          htag_ne (by decide) (by decide) (by decide) ht₁₂_tag ht₂₃_tag⟩,
         htag_ne (by decide) (by decide) (by decide) ht₁₃_tag ht₂₃_tag⟩

end TraceComplementSDR

/-! ### 2. Base case $n = 7$ (`#H.edges ≤ 12`) -/

section BaseSeven

private def fixedK4Fin7 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (3, 4, 5), (3, 4, 6)]

private def extraFin7Vec : Fin 10 → (Fin 7 × Fin 7 × Fin 7)
  | 0 => (0, 1, 4) | 1 => (0, 2, 4) | 2 => (1, 2, 4)
  | 3 => (0, 4, 5) | 4 => (1, 4, 5) | 5 => (2, 4, 5)
  | 6 => (0, 4, 6) | 7 => (1, 4, 6) | 8 => (2, 4, 6)
  | 9 => (4, 5, 6)

private def extraFin7List : List (Fin 7 × Fin 7 × Fin 7) :=
  [extraFin7Vec 0, extraFin7Vec 1, extraFin7Vec 2, extraFin7Vec 3, extraFin7Vec 4,
   extraFin7Vec 5, extraFin7Vec 6, extraFin7Vec 7, extraFin7Vec 8, extraFin7Vec 9]

private def coresFin7 : List (Fin 7 × Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4),
   (0, 1, 4, 5), (0, 1, 4, 6), (0, 2, 4, 5), (0, 2, 4, 6), (1, 2, 4, 5), (1, 2, 4, 6),
   (0, 3, 4, 5), (0, 3, 4, 6), (1, 3, 4, 5), (1, 3, 4, 6), (2, 3, 4, 5), (2, 3, 4, 6),
   (3, 4, 5, 6), (0, 4, 5, 6), (1, 4, 5, 6), (2, 4, 5, 6)]

private lemma fin7_k4_three_extra_bool (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : Bool) :
    let bs := [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉]
    (bs.map boolToNat).sum < 3 ||
      checkCoresBK4 coresFin7 (fixedK4Fin7 ++ selectByBools extraFin7List bs) = true := by
  decide +revert

private lemma extraFin7Vec_ordered (i : Fin 10) :
    (extraFin7Vec i).1 < (extraFin7Vec i).2.1 ∧
      (extraFin7Vec i).2.1 < (extraFin7Vec i).2.2 := by
  fin_cases i <;> decide

private lemma sdiff_singleton_eq_insert {α : Type*} [DecidableEq α] {s t : Finset α} {a : α}
    (ha : a ∈ s) (h : s \ {a} = t) : s = insert a t := by
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · rw [mem_insert, or_iff_right hxa, ← h, mem_sdiff, mem_singleton]
    exact ⟨fun hx ↦ ⟨hx, hxa⟩, fun ⟨hx, _⟩ ↦ hx⟩

private lemma fin7_z1_avoid_x_exhaustive (s : Finset (Fin 7)) (hs : #s = 3)
    (h4 : (4 : Fin 7) ∈ s) (hn3 : (3 : Fin 7) ∉ s) :
    ∃ i : Fin 10, tripleFinset (extraFin7Vec i) = s := by
  have hc2 : #(s \ {4}) = 2 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr h4), hs, card_singleton]
  rcases card_eq_two.mp hc2 with ⟨u, v, huv, huv_eq⟩
  have hs_eq : s = {4, u, v} := sdiff_singleton_eq_insert h4 huv_eq
  have hu4 : u ≠ 4 := fun h ↦ (mem_sdiff.mp (huv_eq ▸ mem_insert_self u {v})).2
    (mem_singleton.mpr h)
  have hv4 : v ≠ 4 := fun h ↦ (mem_sdiff.mp (huv_eq ▸ mem_insert_of_mem (mem_singleton_self v))).2
    (mem_singleton.mpr h)
  have hu3 : u ≠ 3 := fun h ↦ hn3 (hs_eq ▸ by simp [h])
  have hv3 : v ≠ 3 := fun h ↦ hn3 (hs_eq ▸ by simp [h])
  subst hs_eq
  have hdec : ∀ a b : Fin 7, a ≠ b → a ≠ 3 → b ≠ 3 → a ≠ 4 → b ≠ 4 →
      ∃ i : Fin 10, tripleFinset (extraFin7Vec i) = {4, a, b} := by
    decide
  exact hdec u v huv hu3 hv3 hu4 hv4

private lemma fin4_three_triples_missing {M : Finset (Finset (Fin 4))}
    (hM_sub : M ⊆ (univ : Finset (Fin 4)).powersetCard 3) (hM_card : #M = 3) :
    ∃ k₀ : Fin 4, ∀ k : Fin 4, k ≠ k₀ → univ \ {k} ∈ M := by
  let K : Finset (Fin 4) := univ.filter (fun k ↦ univ \ {k} ∈ M)
  have hM_img : M ⊆ K.image (fun k ↦ univ \ {k}) := by
    intro t ht
    have hc3 : #t = 3 := (mem_powersetCard.mp (hM_sub ht)).2
    have hc1 : #(univ \ t) = 1 := by
      rw [card_sdiff_of_subset (subset_univ t), card_univ, Fintype.card_fin, hc3]
    rcases card_eq_one.mp hc1 with ⟨k, hk_eq⟩
    have ht_eq : univ \ {k} = t := by
      ext x
      have hx_iff : x ∈ univ \ t ↔ x = k := by rw [hk_eq, mem_singleton]
      simp only [mem_sdiff, mem_univ, true_and, mem_singleton] at hx_iff ⊢
      tauto
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, ht_eq ▸ ht⟩, ht_eq⟩
  have hK_ge3 : 3 ≤ #K := (hM_card ▸ card_le_card hM_img).trans card_image_le
  have hrem_le1 : #(univ \ K) ≤ 1 := by
    have hc := card_sdiff_of_subset (subset_univ K)
    rw [card_univ, Fintype.card_fin] at hc
    omega
  by_cases hemp : univ \ K = ∅
  · refine ⟨0, fun k _ ↦ ?_⟩
    have hkK : k ∈ K := by
      by_contra hnk
      exact notMem_empty k (hemp ▸ mem_sdiff.mpr ⟨mem_univ k, hnk⟩)
    exact (mem_filter.mp hkK).2
  · rcases nonempty_iff_ne_empty.mpr hemp with ⟨k₀, hk₀⟩
    refine ⟨k₀, fun k hne ↦ ?_⟩
    have hkK : k ∈ K := by
      by_contra hnk
      exact hne (card_le_one.mp hrem_le1 k (mem_sdiff.mpr ⟨mem_univ k, hnk⟩) k₀ hk₀)
    exact (mem_filter.mp hkK).2

private lemma fin4_two_pairs_sdr {M : Finset (Finset (Fin 4))}
    (hM_sub : M ⊆ (univ : Finset (Fin 4)).powersetCard 3) (hM_card : #M = 3)
    {i₁ j₁ i₂ j₂ : Fin 4} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ∃ t₁ ∈ M, ∃ t₂ ∈ M, t₁ ≠ t₂ ∧ i₁ ∈ t₁ ∧ j₁ ∈ t₁ ∧ i₂ ∈ t₂ ∧ j₂ ∈ t₂ := by
  rcases fin4_three_triples_missing hM_sub hM_card with ⟨k₀, hkM⟩
  have hp_ne : ({i₁, j₁} : Finset (Fin 4)) ≠ {i₂, j₂} := fun hEq ↦ hne (by
    have hm1 : i₁ ∈ ({i₂, j₂} : Finset (Fin 4)) := hEq ▸ mem_insert_self _ _
    have hm2 : j₁ ∈ ({i₂, j₂} : Finset (Fin 4)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
    · exact absurd rfl (ne_of_lt h₁)
    · rfl
    · exact absurd h₁ (asymm h₂)
    · exact absurd rfl (ne_of_lt h₁))
  have hc_c1 : #(univ \ ({i₁, j₁} : Finset (Fin 4))) = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair (ne_of_lt h₁)]
  have hc_c2 : #(univ \ ({i₂, j₂} : Finset (Fin 4))) = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair (ne_of_lt h₂)]
  rcases card_eq_two.mp hc_c1 with ⟨k₁, k₂, hk12, hk_eq⟩
  rcases card_eq_two.mp hc_c2 with ⟨l₁, l₂, hl12, hl_eq⟩
  have hkl_ne : ({k₁, k₂} : Finset (Fin 4)) ≠ {l₁, l₂} := fun hEq ↦ hp_ne (by
    ext x
    have hx : x ∉ ({i₁, j₁} : Finset (Fin 4)) ↔ x ∉ ({i₂, j₂} : Finset (Fin 4)) := by
      simpa [← hk_eq, ← hl_eq] using congrArg (x ∈ ·) hEq
    tauto)
  have hcov_k : ∀ k ∈ ({k₁, k₂} : Finset (Fin 4)), i₁ ∈ univ \ {k} ∧ j₁ ∈ univ \ {k} := by
    intro k hk
    have hnot : k ∉ ({i₁, j₁} : Finset (Fin 4)) := (mem_sdiff.mp (hk_eq ▸ hk)).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨mem_sdiff.mpr ⟨mem_univ _, mem_singleton.not.mpr (Ne.symm hnot.1)⟩,
      mem_sdiff.mpr ⟨mem_univ _, mem_singleton.not.mpr (Ne.symm hnot.2)⟩⟩
  have hcov_l : ∀ l ∈ ({l₁, l₂} : Finset (Fin 4)), i₂ ∈ univ \ {l} ∧ j₂ ∈ univ \ {l} := by
    intro l hl
    have hnot : l ∉ ({i₂, j₂} : Finset (Fin 4)) := (mem_sdiff.mp (hl_eq ▸ hl)).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨mem_sdiff.mpr ⟨mem_univ _, mem_singleton.not.mpr (Ne.symm hnot.1)⟩,
      mem_sdiff.mpr ⟨mem_univ _, mem_singleton.not.mpr (Ne.symm hnot.2)⟩⟩
  have hsdiff_ne : ∀ {a b : Fin 4}, a ≠ b → (univ : Finset (Fin 4)) \ {a} ≠ univ \ {b} :=
    fun {a b} hab hEq ↦ hab (by
      have hm : a ∉ (univ : Finset (Fin 4)) \ {b} := hEq ▸ fun h ↦
        (mem_sdiff.mp h).2 (mem_singleton_self a)
      simpa using hm)
  by_cases hk0_in : k₀ ∈ ({k₁, k₂} : Finset (Fin 4))
  · obtain ⟨k, hk_mem, hk_ne0, hk_pair⟩ :
        ∃ k ∈ ({k₁, k₂} : Finset (Fin 4)), k ≠ k₀ ∧ ({k₁, k₂} : Finset (Fin 4)) = {k₀, k} := by
      rcases mem_insert.mp hk0_in with rfl | hk02
      · exact ⟨k₂, by simp, hk12.symm, rfl⟩
      · rw [mem_singleton.mp hk02]
        exact ⟨k₁, by simp, hk12, by ext x; simp [or_comm]⟩
    have hnot_sub : ¬ ({l₁, l₂} : Finset (Fin 4)) ⊆ {k₀, k} := fun hsub ↦
      hkl_ne (hk_pair.trans (eq_of_subset_of_card_le hsub
        (by rw [← hk_pair, card_pair hl12, card_pair hk12])).symm)
    obtain ⟨l, hl_mem, hl_not⟩ :
        ∃ l ∈ ({l₁, l₂} : Finset (Fin 4)), l ∉ ({k₀, k} : Finset (Fin 4)) :=
      not_subset.mp hnot_sub
    simp only [mem_insert, mem_singleton, not_or] at hl_not
    exact ⟨univ \ {k}, hkM k hk_ne0, univ \ {l}, hkM l hl_not.1,
      hsdiff_ne (Ne.symm hl_not.2), (hcov_k k hk_mem).1, (hcov_k k hk_mem).2,
      (hcov_l l hl_mem).1, (hcov_l l hl_mem).2⟩
  · obtain ⟨l, hl_mem, hl_ne0⟩ : ∃ l ∈ ({l₁, l₂} : Finset (Fin 4)), l ≠ k₀ := by
      by_cases hl1 : l₁ = k₀
      · exact ⟨l₂, by simp, hl1 ▸ hl12.symm⟩
      · exact ⟨l₁, by simp, hl1⟩
    obtain ⟨k, hk_mem, hk_nel⟩ : ∃ k ∈ ({k₁, k₂} : Finset (Fin 4)), k ≠ l := by
      by_cases hk1 : k₁ = l
      · exact ⟨k₂, by simp, hk1 ▸ hk12.symm⟩
      · exact ⟨k₁, by simp, hk1⟩
    have hk_ne0 : k ≠ k₀ := fun h ↦ hk0_in (h ▸ hk_mem)
    exact ⟨univ \ {k}, hkM k hk_ne0, univ \ {l}, hkM l hl_ne0,
      hsdiff_ne hk_nel, (hcov_k k hk_mem).1, (hcov_k k hk_mem).2,
      (hcov_l l hl_mem).1, (hcov_l l hl_mem).2⟩

private lemma fin4_one_pair_sdr {M : Finset (Finset (Fin 4))}
    (hM_sub : M ⊆ (univ : Finset (Fin 4)).powersetCard 3) (hM_card : #M = 3)
    {i₁ j₁ : Fin 4} (h₁ : i₁ < j₁) :
    ∃ t₁ ∈ M, i₁ ∈ t₁ ∧ j₁ ∈ t₁ := by
  rcases fin4_three_triples_missing hM_sub hM_card with ⟨k₀, hkM⟩
  have hc_c1 : #(univ \ ({i₁, j₁} : Finset (Fin 4))) = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair (ne_of_lt h₁)]
  rcases card_eq_two.mp hc_c1 with ⟨k₁, k₂, hk12, hk_eq⟩
  obtain ⟨k, hk_mem, hk_ne0⟩ : ∃ k ∈ ({k₁, k₂} : Finset (Fin 4)), k ≠ k₀ := by
    by_cases hk1 : k₁ = k₀
    · exact ⟨k₂, by simp, hk1 ▸ hk12.symm⟩
    · exact ⟨k₁, by simp, hk1⟩
  have hnot : k ∉ ({i₁, j₁} : Finset (Fin 4)) := (mem_sdiff.mp (hk_eq ▸ hk_mem)).2
  simp only [mem_insert, mem_singleton, not_or] at hnot
  exact ⟨univ \ {k}, hkM k hk_ne0,
    mem_sdiff.mpr ⟨mem_univ _, mem_singleton.not.mpr (Ne.symm hnot.1)⟩,
    mem_sdiff.mpr ⟨mem_univ _, mem_singleton.not.mpr (Ne.symm hnot.2)⟩⟩

private lemma componentBound_split_four {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 4) :
    componentBound a + componentBound b ≤ 8 := by
  have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- On $7$ vertices, any triple system `H` without a Berge-$K_4$ spanning at most $9$ vertices has
at most $12 = f(7)$ hyperedges. -/
theorem card_edges_le_twelve_of_card_eq_seven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card V = 7)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    #H.edges ≤ 12 := by
  classical
  by_contra hgt
  have hge13 : 13 ≤ #H.edges := by omega
  have hmin_deg5 : ∀ v : V, 5 ≤ H.degree v := by
    intro v
    have hpart := card_edges_eq_degree_add_induce_sdiff_singleton H v
    have hc6 : Fintype.card ↥(univ \ {v} : Finset V) = 6 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hcard, card_singleton]
    have hle8 := card_edges_le_eight_of_card_eq_six hc6
      (fun hb ↦ hfree (containsBoundedBergeK4_of_restrictToFinset hb))
    rw [card_edges_restrictToFinset] at hle8
    omega
  by_cases hk4 : completeTripleFour.Embeds H
  · rcases exists_k4_base_isolated hfree hk4 with
      ⟨a, b, c, d, hnd4, hd_not, habc, habd, hacd, hbcd, hiso_d, htr_le⟩
    have htr9 : #(traceEdges H {a, b, c}) ≤ 9 := by
      rw [hcard] at htr_le
      exact htr_le.trans (by decide)
    have hpart := card_edges_eq_one_add_traceEdges_of_mem habc
    have hind_ge3 : 3 ≤ #(H.induce (univ \ {a, b, c})).edges := by omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd4
    rcases hnd4 with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
    have hc4 : #({a, b, c, d} : Finset V) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    let Zset := (univ : Finset V) \ {a, b, c, d}
    have hrem3 : #Zset = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, hc4]
    let IndEdges := (H.induce (univ \ {a, b, c})).edges
    have hd_avoid_le1 : #(IndEdges.filter (fun e ↦ d ∉ e)) ≤ 1 := by
      have hsub_Z : IndEdges.filter (fun e ↦ d ∉ e) ⊆ {Zset} := by
        intro e he
        rcases mem_filter.mp he with ⟨heI, hdn⟩
        rcases mem_induce_edges_iff.mp heI with ⟨heH, he_sub⟩
        rw [mem_singleton]
        refine eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [hrem3, H.edge_card e heH])
        have hu_abc := he_sub hu
        simp only [Zset, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
          not_or] at hu_abc ⊢
        exact ⟨hu_abc.1, hu_abc.2.1, hu_abc.2.2, fun hud ↦ hdn (hud ▸ hu)⟩
      exact (card_le_card hsub_Z).trans_eq (card_singleton Zset)
    have hd_with_ge2 : 2 ≤ #(IndEdges.filter (fun e ↦ d ∈ e)) := by
      have hp := card_filter_add_card_filter_not (s := IndEdges) (p := fun e ↦ d ∈ e)
      change #(IndEdges.filter (fun e ↦ d ∈ e)) + #(IndEdges.filter (fun e ↦ d ∉ e)) =
        #(H.induce (univ \ {a, b, c})).edges at hp
      omega
    rcases one_lt_card.mp (by omega : 1 < #(IndEdges.filter (fun e ↦ d ∈ e))) with
      ⟨ed₁, hed₁, ed₂, hed₂, hne_ed⟩
    rcases mem_filter.mp hed₁ with ⟨hed₁I, hd_ed₁⟩
    rcases mem_filter.mp hed₂ with ⟨hed₂I, hd_ed₂⟩
    rcases mem_induce_edges_iff.mp hed₁I with ⟨he1H, hed₁_sub⟩
    rcases mem_induce_edges_iff.mp hed₂I with ⟨he2H, hed₂_sub⟩
    have hed₁_subZ : ed₁ \ {d} ⊆ Zset := fun u hu ↦ by
      rcases mem_sdiff.mp hu with ⟨hu_e, hud⟩
      have hu_abc := hed₁_sub hu_e
      simp only [Zset, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
        not_or] at hu_abc hud ⊢
      exact ⟨hu_abc.1, hu_abc.2.1, hu_abc.2.2, hud⟩
    have hed₂_subZ : ed₂ \ {d} ⊆ Zset := fun u hu ↦ by
      rcases mem_sdiff.mp hu with ⟨hu_e, hud⟩
      have hu_abc := hed₂_sub hu_e
      simp only [Zset, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
        not_or] at hu_abc hud ⊢
      exact ⟨hu_abc.1, hu_abc.2.1, hu_abc.2.2, hud⟩
    have hc_ed₁ : #(ed₁ \ {d}) = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hd_ed₁), H.edge_card ed₁ he1H,
        card_singleton]
    have hc_ed₂ : #(ed₂ \ {d}) = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hd_ed₂), H.edge_card ed₂ he2H,
        card_singleton]
    have hinter_pos : 1 ≤ #((ed₁ \ {d}) ∩ (ed₂ \ {d})) := by
      have hne_sd : ed₁ \ {d} ≠ ed₂ \ {d} := fun hEq ↦ hne_ed
        ((sdiff_singleton_eq_insert hd_ed₁ hEq).trans
          (sdiff_singleton_eq_insert hd_ed₂ rfl).symm)
      have hu_gt2 : 2 < #((ed₁ \ {d}) ∪ (ed₂ \ {d})) := by
        by_contra hle2
        have heq_u : (ed₁ \ {d}) ∪ (ed₂ \ {d}) = ed₁ \ {d} :=
          (eq_of_subset_of_card_le subset_union_left (by omega)).symm
        have heq_u2 : (ed₁ \ {d}) ∪ (ed₂ \ {d}) = ed₂ \ {d} :=
          (eq_of_subset_of_card_le subset_union_right (by omega)).symm
        exact hne_sd (heq_u.symm.trans heq_u2)
      have hu_le3 : #((ed₁ \ {d}) ∪ (ed₂ \ {d})) ≤ 3 :=
        (card_le_card (union_subset hed₁_subZ hed₂_subZ)).trans_eq hrem3
      have hiu := card_union_add_card_inter (ed₁ \ {d}) (ed₂ \ {d})
      omega
    rcases card_pos.mp hinter_pos with ⟨z₁, hz₁_int⟩
    have hz₁Z : z₁ ∈ Zset := hed₁_subZ (mem_inter.mp hz₁_int).1
    have hz_rem2 : #(Zset \ {z₁}) = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hz₁Z), hrem3, card_singleton]
    rcases card_eq_two.mp hz_rem2 with ⟨z₂, z₃, hz23, hz23_eq⟩
    have hZ_triple : Zset = {z₁, z₂, z₃} :=
      sdiff_singleton_eq_insert hz₁Z hz23_eq
    have hz₁_not : z₁ ∉ ({a, b, c, d} : Finset V) := (mem_sdiff.mp hz₁Z).2
    have hz₂_not : z₂ ∉ ({a, b, c, d} : Finset V) :=
      (mem_sdiff.mp (hZ_triple.symm.subset (by simp))).2
    have hz₃_not : z₃ ∉ ({a, b, c, d} : Finset V) :=
      (mem_sdiff.mp (hZ_triple.symm.subset (by simp))).2
    have hz12 : z₁ ≠ z₂ := fun h ↦ by
      have hm : z₁ ∈ Zset \ {z₁} := by rw [hz23_eq, h]; simp
      exact (mem_sdiff.mp hm).2 (mem_singleton_self z₁)
    have hz13 : z₁ ≠ z₃ := fun h ↦ by
      have hm : z₁ ∈ Zset \ {z₁} := by rw [hz23_eq, h]; simp
      exact (mem_sdiff.mp hm).2 (mem_singleton_self z₁)
    have hz1_ne_d : z₁ ∉ ({d} : Finset V) :=
      fun h ↦ hz₁_not (by simp [mem_singleton.mp h])
    have hed_pair : ∀ ed ∈ ({ed₁, ed₂} : Finset (Finset V)),
        ed = {d, z₁, z₂} ∨ ed = {d, z₁, z₃} := by
      intro ed hed_mem
      obtain ⟨hd_ed, hz₁_ed, hsubZ_ed, hc2_ed⟩ :
          d ∈ ed ∧ z₁ ∈ ed ∧ ed \ {d} ⊆ Zset ∧ #(ed \ {d}) = 2 := by
        rcases mem_insert.mp hed_mem with rfl | hed'
        · exact ⟨hd_ed₁, (mem_sdiff.mp (mem_inter.mp hz₁_int).1).1, hed₁_subZ, hc_ed₁⟩
        · rw [mem_singleton.mp hed']
          exact ⟨hd_ed₂, (mem_sdiff.mp (mem_inter.mp hz₁_int).2).1, hed₂_subZ, hc_ed₂⟩
      have hc1_rem : #((ed \ {d}) \ {z₁}) = 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hz₁_ed, hz1_ne_d⟩)),
          hc2_ed, card_singleton]
      rcases card_eq_one.mp hc1_rem with ⟨u, hu_eq⟩
      have hu_in : u ∈ Zset \ {z₁} := by
        have hm : u ∈ (ed \ {d}) \ {z₁} := hu_eq ▸ mem_singleton_self u
        exact mem_sdiff.mpr ⟨hsubZ_ed (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2⟩
      rw [hz23_eq] at hu_in
      have hed_eq : ed = {d, z₁, u} := by
        have hs1 : ed \ {d} = {z₁, u} :=
          sdiff_singleton_eq_insert (mem_sdiff.mpr ⟨hz₁_ed, hz1_ne_d⟩) hu_eq
        exact sdiff_singleton_eq_insert hd_ed hs1
      rcases mem_insert.mp hu_in with rfl | hu3
      · exact Or.inl hed_eq
      · rw [mem_singleton.mp hu3] at hed_eq; exact Or.inr hed_eq
    have hdz12_H : ({d, z₁, z₂} : Finset V) ∈ H.edges ∧ ({d, z₁, z₃} : Finset V) ∈ H.edges := by
      have h1 := hed_pair ed₁ (by simp)
      have h2 := hed_pair ed₂ (by simp)
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hne_ed
      · exact ⟨h1a ▸ he1H, h2b ▸ he2H⟩
      · exact ⟨h2a ▸ he2H, h1b ▸ he1H⟩
      · exact absurd (h1b.trans h2b.symm) hne_ed
    have hdz1_le2 : #((H.incEdges z₁).filter (fun e ↦ d ∈ e)) ≤ 2 := by
      have hsub_pair : (H.incEdges z₁).filter (fun e ↦ d ∈ e) ⊆
          {{d, z₁, z₂}, {d, z₁, z₃}} := by
        intro e he
        rcases mem_filter.mp he with ⟨heI, hde⟩
        rw [incEdges_def] at heI
        rcases mem_filter.mp heI with ⟨heH, hz₁e⟩
        have hdisj_abc : e ∩ {a, b, c} = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro p hp
          have hz1_not_abc : z₁ ∉ ({a, b, c} : Finset V) := fun h ↦ hz₁_not (by
            simp only [mem_insert, mem_singleton] at h ⊢; tauto)
          have hdz1_ne : (⟨d, hd_not⟩ : {v : V // v ∉ ({a, b, c} : Finset V)}) ≠
              ⟨z₁, hz1_not_abc⟩ := fun hEq ↦ hz₁_not (by
            have hv : d = z₁ := congrArg Subtype.val hEq; simp [hv.symm])
          apply hiso_d ⟨z₁, hz1_not_abc⟩
          refine traceSimpleGraph_adj_iff_exists.mpr ⟨hdz1_ne, e, heH, hde, hz₁e, ?_⟩
          have hc_all := card_sdiff_add_card_inter e {a, b, c}
          have hsub2 : ({d, z₁} : Finset V) ⊆ e \ {a, b, c} := by
            intro u hu; rcases mem_insert.mp hu with rfl | hu'
            · exact mem_sdiff.mpr ⟨hde, hd_not⟩
            · rw [mem_singleton.mp hu']; exact mem_sdiff.mpr ⟨hz₁e, hz1_not_abc⟩
          have hge2 : 2 ≤ #(e \ {a, b, c}) :=
            (card_pair (fun h ↦ hdz1_ne (Subtype.ext h))) ▸ card_le_card hsub2
          have hge1 : 1 ≤ #(e ∩ {a, b, c}) := card_pos.mpr ⟨p, hp⟩
          rw [H.edge_card e heH] at hc_all
          omega
        have he_subZ : e \ {d} ⊆ Zset := fun u hu ↦ by
          rcases mem_sdiff.mp hu with ⟨hue, hud⟩
          refine mem_sdiff.mpr ⟨mem_univ u, ?_⟩
          simp only [mem_insert, mem_singleton, not_or]
          have hnot_abc : u ∉ ({a, b, c} : Finset V) :=
            fun hm ↦ notMem_empty u (hdisj_abc ▸ mem_inter.mpr ⟨hue, hm⟩)
          simp only [mem_insert, mem_singleton, not_or] at hnot_abc
          exact ⟨hnot_abc.1, hnot_abc.2.1, hnot_abc.2.2, mem_singleton.not.mp hud⟩
        have hc2_e : #(e \ {d}) = 2 := by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr hde), H.edge_card e heH,
            card_singleton]
        have hc1_e : #((e \ {d}) \ {z₁}) = 1 := by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hz₁e, hz1_ne_d⟩)),
            hc2_e, card_singleton]
        rcases card_eq_one.mp hc1_e with ⟨u, hu_eq⟩
        have hu_in : u ∈ Zset \ {z₁} := by
          have hm : u ∈ (e \ {d}) \ {z₁} := hu_eq ▸ mem_singleton_self u
          exact mem_sdiff.mpr ⟨he_subZ (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2⟩
        rw [hz23_eq] at hu_in
        have he_eq : e = {d, z₁, u} := by
          have hs1 : e \ {d} = {z₁, u} :=
            sdiff_singleton_eq_insert (mem_sdiff.mpr ⟨hz₁e, hz1_ne_d⟩) hu_eq
          exact sdiff_singleton_eq_insert hde hs1
        rcases mem_insert.mp hu_in with rfl | hu3
        · rw [he_eq]; simp
        · rw [mem_singleton.mp hu3] at he_eq; rw [he_eq]; simp
      exact (card_le_card hsub_pair).trans ((card_insert_le _ _).trans (by simp))
    let S_z1 := (H.incEdges z₁).filter (fun e ↦ d ∉ e)
    have hSz1_ge3 : 3 ≤ #S_z1 := by
      have h5 := hmin_deg5 z₁
      rw [degree_def] at h5
      have hp := card_filter_add_card_filter_not (s := H.incEdges z₁) (p := fun e ↦ d ∈ e)
      change #((H.incEdges z₁).filter (fun e ↦ d ∈ e)) + #S_z1 = #(H.incEdges z₁) at hp
      omega
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hz₁_not hz₂_not hz₃_not
    let f7 : Fin 7 → V := ![a, b, c, d, z₁, z₂, z₃]
    have hf7 : Function.Injective f7 := by
      apply vec7_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hab, hac, had, hz₁_not.1.symm, hz₂_not.1.symm, hz₃_not.1.symm⟩,
        ⟨hbc, hbd, hz₁_not.2.1.symm, hz₂_not.2.1.symm, hz₃_not.2.1.symm⟩,
        ⟨hcd, hz₁_not.2.2.1.symm, hz₂_not.2.2.1.symm, hz₃_not.2.2.1.symm⟩,
        ⟨hz₁_not.2.2.2.symm, hz₂_not.2.2.2.symm, hz₃_not.2.2.2.symm⟩,
        ⟨hz12, hz13⟩, hz23⟩
    have hf7_surj : (univ : Finset (Fin 7)).image f7 = univ :=
      eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ, hcard, card_image_of_injective _ hf7, card_univ, Fintype.card_fin])
    let vec : Fin 10 → Finset V := fun i ↦ (tripleFinset (extraFin7Vec i)).image f7
    have hvinj : Function.Injective vec := by
      intro i j hij
      have htf := image_injective hf7 hij
      have htup := ordered_triple_eq_of_tripleFinset_eq
        (extraFin7Vec_ordered i) (extraFin7Vec_ordered j) htf
      revert htup; fin_cases i <;> fin_cases j <;> decide
    have hSz1_subH : S_z1 ⊆ H.edges := by
      intro e he
      have hI := (mem_filter.mp he).1
      rw [incEdges_def] at hI
      exact (mem_filter.mp hI).1
    have hrange : ∀ e ∈ S_z1, ∃ i : Fin 10, vec i = e := by
      intro e heS
      rcases mem_filter.mp heS with ⟨heI, hdn⟩
      rw [incEdges_def] at heI
      rcases mem_filter.mp heI with ⟨heH, hz₁e⟩
      let s : Finset (Fin 7) := univ.filter (fun idx ↦ f7 idx ∈ e)
      have hs_img : s.image f7 = e := by
        apply Subset.antisymm
        · intro v hv; rcases mem_image.mp hv with ⟨idx, hidx, rfl⟩
          exact (mem_filter.mp hidx).2
        · intro v hv
          have hvu : v ∈ (univ : Finset (Fin 7)).image f7 := hf7_surj ▸ mem_univ v
          rcases mem_image.mp hvu with ⟨idx, _, rfl⟩
          exact mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ idx, hv⟩, rfl⟩
      have hs3 : #s = 3 := by
        have := H.edge_card e heH
        rwa [← hs_img, card_image_of_injective _ hf7] at this
      have h4s : (4 : Fin 7) ∈ s := mem_filter.mpr ⟨mem_univ 4, hz₁e⟩
      have hn3s : (3 : Fin 7) ∉ s := fun h3 ↦ hdn (mem_filter.mp h3).2
      rcases fin7_z1_avoid_x_exhaustive s hs3 h4s hn3s with ⟨i, hi⟩
      exact ⟨i, by dsimp only [vec]; rw [hi, hs_img]⟩
    have hsum := sum_bool_vec10_ge hvinj hSz1_subH hrange
    change #S_z1 ≤ _ at hsum
    have hchk := fin7_k4_three_extra_bool
      (decide (vec 0 ∈ H.edges)) (decide (vec 1 ∈ H.edges)) (decide (vec 2 ∈ H.edges))
      (decide (vec 3 ∈ H.edges)) (decide (vec 4 ∈ H.edges)) (decide (vec 5 ∈ H.edges))
      (decide (vec 6 ∈ H.edges)) (decide (vec 7 ∈ H.edges)) (decide (vec 8 ∈ H.edges))
      (decide (vec 9 ∈ H.edges))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt3 | hbk4
    · omega
    · refine hfree (containsBoundedBergeK4_of_checkCoresBK4 (by decide : 7 ≤ 9) hf7 ?_ ?_ hbk4)
      · intro t ht
        rcases List.mem_append.mp ht with hfix | hsel
        · simp only [fixedK4Fin7, List.mem_cons, List.not_mem_nil, or_false] at hfix
          rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · have hmt := mem_selectByBools_sub hsel
          simp only [extraFin7List, List.mem_cons, List.not_mem_nil, or_false] at hmt
          rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · intro t ht
        rcases List.mem_append.mp ht with hfix | hsel
        · simp only [fixedK4Fin7, List.mem_cons, List.not_mem_nil, or_false] at hfix
          rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [tripleFinset_def, f7, image_insert, image_singleton] using habc
          · simpa [tripleFinset_def, f7, image_insert, image_singleton] using habd
          · simpa [tripleFinset_def, f7, image_insert, image_singleton] using hacd
          · simpa [tripleFinset_def, f7, image_insert, image_singleton] using hbcd
          · simpa [tripleFinset_def, f7, image_insert, image_singleton] using hdz12_H.1
          · simpa [tripleFinset_def, f7, image_insert, image_singleton] using hdz12_H.2
        · exact mem_selectByBools_ten_true extraFin7Vec
            (fun s ↦ (tripleFinset s).image f7 ∈ H.edges) hsel
  · by_cases hk4m : k4MinusEdge.Embeds H
    · rcases BergeTriangle.exists_of_k4MinusEdge hk4m with ⟨B, hxy⟩
      have hind_le3 : #(H.induce (univ \ B.base)).edges ≤ 3 := by
        by_contra hgt3
        have hc4 : #(univ \ B.base) = 4 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, B.card_base]
        have hsub4 : (H.induce (univ \ B.base)).edges ⊆ (univ \ B.base).powersetCard 3 :=
          fun e he ↦ mem_powersetCard.mpr
            ⟨(mem_induce_edges_iff.mp he).2, H.edge_card e (mem_induce_edges_iff.mp he).1⟩
        have hall : (H.induce (univ \ B.base)).edges = (univ \ B.base).powersetCard 3 :=
          eq_of_subset_of_card_le hsub4
            (by rw [card_powersetCard, hc4]; change 4 ≤ _; omega)
        have hc_sub4 : Fintype.card ↥(univ \ B.base) = 4 := by rw [Fintype.card_coe, hc4]
        let ψ : Fin 4 ≃ ↥(univ \ B.base) := (Fintype.equivFinOfCardEq hc_sub4).symm
        apply hk4
        refine embeds_iff.mpr ⟨fun i ↦ (ψ i).1, isEmbed_iff.mpr
          ⟨fun a b h ↦ ψ.injective (Subtype.ext h), isHom_iff.mpr fun t ht ↦ ?_⟩⟩
        rw [completeTripleFour_def, mem_edges_complete] at ht
        have hm_p : t.image (fun i ↦ (ψ i).1) ∈ (univ \ B.base).powersetCard 3 :=
          mem_powersetCard.mpr
            ⟨fun u hu ↦ by rcases mem_image.mp hu with ⟨i, _, rfl⟩; exact (ψ i).2,
             by rw [card_image_of_injective _ (fun a b h ↦ ψ.injective (Subtype.ext h)), ht]⟩
        rw [← hall] at hm_p
        exact (mem_induce_edges_iff.mp hm_p).1
      have hpart := card_edges_eq_one_add_traceEdges_of_mem (A := B.base) B.base_mem
      suffices htr8 : #(traceEdges H B.base) ≤ 8 by omega
      let x₀ : {v : V // v ∉ B.base} := ⟨B.x, B.x_not_mem⟩
      set C₀ := (univ : Finset {v : V // v ∉ B.base}).filter
        (fun w ↦ (traceSimpleGraph H B.base).Reachable x₀ w)
      have hxC₀ : x₀ ∈ C₀ := mem_filter.mpr ⟨mem_univ x₀, SimpleGraph.Reachable.refl x₀⟩
      have hC₀_comp : IsTraceComponent H B.base C₀ := by
        refine ⟨⟨x₀, hxC₀⟩, fun u hu w ↦ ?_⟩
        have hxu := (mem_filter.mp hu).2
        exact ⟨fun huw ↦ mem_filter.mpr ⟨mem_univ w, hxu.trans huw⟩,
          fun hw ↦ hxu.symm.trans (mem_filter.mp hw).2⟩
      have hc_univ4 : #(univ : Finset {v : V // v ∉ B.base}) = 4 := by
        rw [card_traceVerts_univ, hcard, B.card_base]
      by_cases hC₀_univ : C₀ = univ
      · have hsurp5 : traceSurplus H B.base univ ≤ 5 := by
          have hs := (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4
            hfree hC₀_comp).2 hxC₀
          rwa [hC₀_univ, hc_univ4] at hs
        by_cases hind3 : #(H.induce (univ \ B.base)).edges = 3
        · suffices hsimp3 : #(traceSimpleSubEdges H B.base univ) ≤ 3 by
            rw [← traceSubEdges_univ, card_traceSubEdges_eq_simple_add_surplus]; omega
          by_contra hsimp_gt3
          have hsimp_ge4 : 4 ≤ #(traceSimpleSubEdges H B.base univ) := by omega
          have hf_card4 : Fintype.card {v : V // v ∉ B.base} = 4 := by
            rw [← card_univ, hc_univ4]
          let g : Fin 4 ≃ {v : V // v ∉ B.base} := (Fintype.equivFinOfCardEq hf_card4).symm
          have hginj_val : Function.Injective (fun i : Fin 4 ↦ (g i).1) :=
            fun a b h ↦ g.injective (Subtype.ext h)
          let pull4 : Finset V → Finset (Fin 4) :=
            fun e ↦ univ.filter (fun i ↦ (g i).1 ∈ e)
          have hpull4_inv : ∀ {e : Finset V}, e ∈ (H.induce (univ \ B.base)).edges →
              (pull4 e).image (fun i ↦ (g i).1) = e := by
            intro e he
            have hsub := (mem_induce_edges_iff.mp he).2
            apply Subset.antisymm
            · intro u hu; rcases mem_image.mp hu with ⟨i, hi, rfl⟩
              exact (mem_filter.mp hi).2
            · intro u hu
              have hu_not : u ∉ B.base := (mem_sdiff.mp (hsub hu)).2
              let i := g.symm ⟨u, hu_not⟩
              have hgi : (g i).1 = u := by simp [i]
              exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hgi ▸ hu⟩, hgi⟩
          let M : Finset (Finset (Fin 4)) := (H.induce (univ \ B.base)).edges.image pull4
          have hM_card : #M = 3 := by
            rw [card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEq ↦ by
              rw [← hpull4_inv he₁, hEq, hpull4_inv he₂]), hind3]
          have hM_sub : M ⊆ (univ : Finset (Fin 4)).powersetCard 3 := by
            intro s hs
            rcases mem_image.mp hs with ⟨e, he, rfl⟩
            refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
            have hc3 := H.edge_card e (mem_induce_edges_iff.mp he).1
            rwa [← hpull4_inv he, card_image_of_injective _ hginj_val] at hc3
          have hM_memH : ∀ {t : Finset (Fin 4)}, t ∈ M →
              t.image (fun i ↦ (g i).1) ∈ H.edges ∧
              t.image (fun i ↦ (g i).1) ⊆ univ \ B.base := by
            intro t ht
            rcases mem_image.mp ht with ⟨e, he, rfl⟩
            rw [hpull4_inv he]
            exact mem_induce_edges_iff.mp he
          let allPairs4 : Finset (Fin 4 × Fin 4) :=
            {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
          set adjPairs := allPairs4.filter
            (fun p ↦ (traceSimpleGraph H B.base).Adj (g p.1) (g p.2))
          set nonAdjPairs := allPairs4.filter
            (fun p ↦ ¬ (traceSimpleGraph H B.base).Adj (g p.1) (g p.2))
          have hall6 : #allPairs4 = 6 := by decide
          have hmem_allPairs4 : ∀ {a b : Fin 4}, a < b → (a, b) ∈ allPairs4 := by
            intro a b hlt; revert hlt b a; decide
          have hallPairs4_lt : ∀ {p : Fin 4 × Fin 4}, p ∈ allPairs4 → p.1 < p.2 := by
            intro p hp; revert hp p; decide
          have hadj_ge4 : 4 ≤ #adjPairs := by
            have hsub_sym : traceSimpleSubEdges H B.base univ ⊆
                adjPairs.image (fun p ↦ s(g p.1, g p.2)) := by
              intro s hs
              refine Sym2.ind (fun u w hs' ↦ ?_) s hs
              rcases mem_filter.mp hs' with ⟨hnd_s, hm1⟩
              have huw_ne : u ≠ w := by
                simpa [Sym2.mk_isDiag_iff] using (mem_filter.mp hnd_s).2
              rw [edgeMultSym2_mk] at hm1
              simp only [huw_ne, ↓reduceIte] at hm1
              have hadj_uw : (traceSimpleGraph H B.base).Adj u w := ⟨huw_ne, hm1⟩
              let i := g.symm u; let j := g.symm w
              have hij_ne : i ≠ j := fun h ↦ huw_ne (by
                have := congrArg g h; simpa [i, j] using this)
              rcases lt_trichotomy i j with hlt | hEq | hgt
              · refine mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨hmem_allPairs4 hlt, ?_⟩, ?_⟩
                · simpa [i, j] using hadj_uw
                · simp [i, j]
              · exact absurd hEq hij_ne
              · refine mem_image.mpr ⟨(j, i), mem_filter.mpr ⟨hmem_allPairs4 hgt, ?_⟩, ?_⟩
                · simpa [i, j] using hadj_uw.symm
                · rw [Sym2.eq_swap]; simp [i, j]
            exact (hsimp_ge4.trans (card_le_card hsub_sym)).trans card_image_le
          have hnonAdj_le2 : #nonAdjPairs ≤ 2 := by
            have hp := card_filter_add_card_filter_not (s := allPairs4)
              (p := fun p ↦ (traceSimpleGraph H B.base).Adj (g p.1) (g p.2))
            change #adjPairs + #nonAdjPairs = #allPairs4 at hp
            omega
          have hcov_or : ∀ (S_na : Finset (Fin 4 × Fin 4)), S_na = nonAdjPairs →
              ∀ i j : Fin 4, i < j →
                (i, j) ∈ S_na ∨ (traceSimpleGraph H B.base).Adj (g i) (g j) := by
            intro S_na hEq i j hij
            by_cases hadj : (traceSimpleGraph H B.base).Adj (g i) (g j)
            · exact Or.inr hadj
            · exact Or.inl (hEq ▸ mem_filter.mpr ⟨hmem_allPairs4 hij, hadj⟩)
          have hc_cases : #nonAdjPairs = 0 ∨ #nonAdjPairs = 1 ∨ #nonAdjPairs = 2 := by omega
          rcases hc_cases with hc0 | hc1 | hc2
          · have hemp : nonAdjPairs = ∅ := card_eq_zero.mp hc0
            exact hfree (containsBoundedBergeK4_of_trace_or_induce (by omega) g.injective
              (miss := [])
              (fun i j hij ↦ by
                rcases hcov_or ∅ hemp.symm i j hij with hm | hadj
                · exact absurd hm (notMem_empty _)
                · exact Or.inr hadj)
              (Or.inl rfl))
          · rcases card_eq_one.mp hc1 with ⟨p₁, hp₁_eq⟩
            have hp₁_lt : p₁.1 < p₁.2 :=
              hallPairs4_lt (mem_filter.mp (hp₁_eq ▸ mem_singleton_self p₁)).1
            rcases fin4_one_pair_sdr hM_sub hM_card hp₁_lt with ⟨t₁, ht₁M, hi₁, hj₁⟩
            rcases hM_memH ht₁M with ⟨he₁H, he₁S⟩
            exact hfree (containsBoundedBergeK4_of_trace_or_induce (by omega) g.injective
              (miss := [p₁])
              (fun i j hij ↦ by
                rcases hcov_or {p₁} hp₁_eq.symm i j hij with hm | hadj
                · exact Or.inl (List.mem_singleton.mpr (mem_singleton.mp hm))
                · exact Or.inr hadj)
              (Or.inr (Or.inl ⟨p₁, rfl, t₁.image (fun i ↦ (g i).1), he₁H, he₁S,
                mem_image_of_mem _ hi₁, mem_image_of_mem _ hj₁⟩)))
          · rcases card_eq_two.mp hc2 with ⟨p₁, p₂, hp12, hp_eq⟩
            have hp₁_lt : p₁.1 < p₁.2 :=
              hallPairs4_lt (mem_filter.mp (hp_eq.symm.subset (by simp))).1
            have hp₂_lt : p₂.1 < p₂.2 :=
              hallPairs4_lt (mem_filter.mp (hp_eq.symm.subset (by simp))).1
            rcases fin4_two_pairs_sdr hM_sub hM_card hp₁_lt hp₂_lt hp12 with
              ⟨t₁, ht₁M, t₂, ht₂M, ht12, hi₁, hj₁, hi₂, hj₂⟩
            rcases hM_memH ht₁M with ⟨he₁H, he₁S⟩
            rcases hM_memH ht₂M with ⟨he₂H, he₂S⟩
            exact hfree (containsBoundedBergeK4_of_trace_or_induce (by omega) g.injective
              (miss := [p₁, p₂])
              (fun i j hij ↦ by
                rcases hcov_or {p₁, p₂} hp_eq.symm i j hij with hm | hadj
                · simp only [mem_insert, mem_singleton] at hm
                  simpa using Or.inl hm
                · exact Or.inr hadj)
              (Or.inr (Or.inr ⟨p₁, p₂, rfl,
                t₁.image (fun i ↦ (g i).1), he₁H, t₂.image (fun i ↦ (g i).1), he₂H,
                fun hEq ↦ ht12 (image_injective hginj_val hEq),
                he₁S, he₂S, mem_image_of_mem _ hi₁, mem_image_of_mem _ hj₁,
                mem_image_of_mem _ hi₂, mem_image_of_mem _ hj₂⟩)))
        · exfalso
          have htr_le9 := card_traceSubEdges_le_componentBound_of_closed
            (U := (univ : Finset {v : V // v ∉ B.base})) (fun _ _ _ _ ↦ mem_univ _)
            (fun C hC _ ↦
              (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4 hfree hC).1)
          rw [traceSubEdges_univ, hc_univ4, componentBound_eq_traceBound (by decide)] at htr_le9
          have htb9 : traceBound 4 = 9 := by decide
          omega
      · set R₀ := (univ : Finset {v : V // v ∉ B.base}) \ C₀
        have hC₀_pos : 1 ≤ #C₀ := card_pos.mpr ⟨x₀, hxC₀⟩
        have hR₀_pos : 1 ≤ #R₀ := card_pos.mpr (sdiff_nonempty.mpr
          fun hsub_u ↦ hC₀_univ (Subset.antisymm (subset_univ _) hsub_u))
        have hdisj : Disjoint C₀ R₀ := disjoint_sdiff_self_right
        have hunion : C₀ ∪ R₀ = univ := union_sdiff_of_subset (subset_univ _)
        have hno_cross : ∀ u ∈ C₀, ∀ w ∈ R₀, ¬ (traceSimpleGraph H B.base).Adj u w :=
          fun u hu w hwR hadj ↦ (mem_sdiff.mp hwR).2 ((hC₀_comp.2 u hu w).mp hadj.reachable)
        have hR₀_closed : ∀ u ∈ R₀, ∀ w, (traceSimpleGraph H B.base).Adj u w → w ∈ R₀ :=
          fun u huR w hadj ↦ mem_sdiff.mpr ⟨mem_univ w, fun hwC ↦ hno_cross w hwC u huR hadj.symm⟩
        have hC₀_le :=
          (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4 hfree hC₀_comp).1
        have hR₀_le := card_traceSubEdges_le_componentBound_of_closed hR₀_closed fun C hC _ ↦
          (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4 hfree hC).1
        have hsplit := card_traceSubEdges_union_of_no_cross_edge H B.base hdisj hno_cross
        rw [hunion, traceSubEdges_univ] at hsplit
        have hsum4 : #C₀ + #R₀ = 4 := by
          rw [← hc_univ4, ← hunion, card_union_of_disjoint hdisj]
        have h8 := componentBound_split_four hC₀_pos hR₀_pos hsum4
        omega
    · have hf7_eq : balancedPartiteCount (Fintype.card V) = 12 := by rw [hcard]; decide
      have hn6 : 6 ≤ Fintype.card V := by omega
      have he13 : balancedPartiteCount (Fintype.card V) + 1 ≤ #H.edges := by omega
      rcases exists_k4MinusEdge_or_tightPath hn6 he13 with hk4m' | hp5
      · exact absurd hk4m' hk4m
      · rcases exists_base_traceEdges_le_of_k4MinusEdge_free hn6 hk4m hfree hp5 with
          ⟨A, hA, htr⟩
        have htb9 : traceBound (Fintype.card V - 3) = 9 := by rw [hcard]; decide
        have hind_le2 : #(H.induce (univ \ A)).edges ≤ 2 := by
          by_contra hgt2
          have hc4 : Fintype.card ↥(univ \ A) = 4 := by
            rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ A), card_univ, hcard,
              H.edge_card A hA]
          let ψ : Fin 4 ≃ ↥(univ \ A) := (Fintype.equivFinOfCardEq hc4).symm
          have hψ_inj : Function.Injective (fun i : Fin 4 ↦ (ψ i).1) :=
            fun a b h ↦ ψ.injective (Subtype.ext h)
          let pullA : Finset V → Finset (Fin 4) := fun e ↦ univ.filter (fun i ↦ (ψ i).1 ∈ e)
          have hpullA_inv : ∀ {e : Finset V}, e ∈ (H.induce (univ \ A)).edges →
              (pullA e).image (fun i ↦ (ψ i).1) = e := by
            intro e he
            have hsub := (mem_induce_edges_iff.mp he).2
            apply Subset.antisymm
            · intro u hu; rcases mem_image.mp hu with ⟨i, hi, rfl⟩
              exact (mem_filter.mp hi).2
            · intro u hu
              let i := ψ.symm ⟨u, hsub hu⟩
              have hgi : (ψ i).1 = u := by simp [i]
              exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hgi ▸ hu⟩, hgi⟩
          let E₀ : Finset (Finset (Fin 4)) := (H.induce (univ \ A)).edges.image pullA
          have hE₀_ge3 : 3 ≤ #E₀ := by
            rw [card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEq ↦ by
              rw [← hpullA_inv he₁, hEq, hpullA_inv he₂])]
            omega
          have hE₀_sub : E₀ ⊆ (univ : Finset (Fin 4)).powersetCard 3 := fun s hs ↦ by
            rcases mem_image.mp hs with ⟨e, he, rfl⟩
            refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
            have hc3 := H.edge_card e (mem_induce_edges_iff.mp he).1
            rwa [← hpullA_inv he, card_image_of_injective _ hψ_inj] at hc3
          rcases exists_subset_card_eq hE₀_ge3 with ⟨E₁, hE₁_sub, hE₁_card⟩
          have hfin_k4m : HasFinK4MinusEdge E₁ := by
            rcases fin4_three_triples_missing (hE₁_sub.trans hE₀_sub) hE₁_card with ⟨k₀, hkM⟩
            fin_cases k₀
            · refine ⟨1, 0, 2, 3, by decide, ?_, ?_, ?_⟩
              · rw [show ({1, 0, 2} : Finset (Fin 4)) = univ \ {3} by decide]
                exact hkM 3 (by decide)
              · rw [show ({1, 0, 3} : Finset (Fin 4)) = univ \ {2} by decide]
                exact hkM 2 (by decide)
              · rw [show ({0, 2, 3} : Finset (Fin 4)) = univ \ {1} by decide]
                exact hkM 1 (by decide)
            · refine ⟨0, 1, 2, 3, by decide, ?_, ?_, ?_⟩
              · rw [show ({0, 1, 2} : Finset (Fin 4)) = univ \ {3} by decide]
                exact hkM 3 (by decide)
              · rw [show ({0, 1, 3} : Finset (Fin 4)) = univ \ {2} by decide]
                exact hkM 2 (by decide)
              · rw [show ({1, 2, 3} : Finset (Fin 4)) = univ \ {0} by decide]
                exact hkM 0 (by decide)
            · refine ⟨0, 2, 1, 3, by decide, ?_, ?_, ?_⟩
              · rw [show ({0, 2, 1} : Finset (Fin 4)) = univ \ {3} by decide]
                exact hkM 3 (by decide)
              · rw [show ({0, 2, 3} : Finset (Fin 4)) = univ \ {1} by decide]
                exact hkM 1 (by decide)
              · rw [show ({2, 1, 3} : Finset (Fin 4)) = univ \ {0} by decide]
                exact hkM 0 (by decide)
            · refine ⟨0, 3, 1, 2, by decide, ?_, ?_, ?_⟩
              · rw [show ({0, 3, 1} : Finset (Fin 4)) = univ \ {2} by decide]
                exact hkM 2 (by decide)
              · rw [show ({0, 3, 2} : Finset (Fin 4)) = univ \ {1} by decide]
                exact hkM 1 (by decide)
              · rw [show ({3, 1, 2} : Finset (Fin 4)) = univ \ {0} by decide]
                exact hkM 0 (by decide)
          apply hk4m
          refine embeds_k4MinusEdge_of_hasFinK4MinusEdge hψ_inj (fun t ht ↦ ?_) hfin_k4m
          rcases mem_image.mp (hE₁_sub ht) with ⟨e, he, rfl⟩
          rw [hpullA_inv he]
          exact (mem_induce_edges_iff.mp he).1
        have hpart := card_edges_eq_one_add_traceEdges_of_mem hA
        omega

end BaseSeven


end Papers.arxiv_1807_11211

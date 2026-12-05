module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v2 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Papers.arxiv_1808_03157.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Bounds, Clique Motivation, and Concluding Remarks for Book Ramsey Numbers

This module formalizes the classical bounds and clique-Ramsey motivation from Section 1 together
with the multicolour and $s$-uniform hypergraph book Ramsey lower bounds from Section 4
("Concluding remarks") of David Conlon's paper *"The Ramsey number of books"*
(`arXiv:1808.03157v2`, *Advances in Combinatorics* 2019:3), proved under standard Lean axioms.

## Main declarations

- **Small-$k$ book Ramsey evaluations and bounds** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.genBookGraph_zero_isContained_of_le_card`,
    `Papers.arxiv_1808_03157.bookRamsey_zero_left`,
    `Papers.arxiv_1808_03157.bookRamsey_zero_zero`: exact identity $r(B_n^{(0)}) = n$ for all $n \in
    \mathbb{N}$
    (in particular $r(B_0^{(0)}) = 0$).
  - `Papers.arxiv_1808_03157.bookRamsey_one_left_le`,
    `Papers.arxiv_1808_03157.two_mul_sub_one_le_bookRamsey_one_left`:
    tight star-Ramsey bounds $2n - 1 \le r(B_n^{(1)}) \le 2n$ for $n \ge 1$.
- **Classical neighbourhood-chasing upper bound and random-graph lower bound** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.offDiag_genBookGraph_ramsey_le_choose_mul`: off-diagonal spine
    recurrence bound
    $r(B_n^{(a)}, B_n^{(b)}) \le \binom{a + b}{a} n$ for $n \ge 1$.
  - `Papers.arxiv_1808_03157.bookRamsey_le_centralBinom_mul`,
    `Papers.arxiv_1808_03157.bookRamsey_le_four_pow_mul`:
    diagonal upper bounds $r(B_n^{(k)}) \le \binom{2k}{k} n \le 4^k n$ for $n \ge 1$.
  - `Papers.arxiv_1808_03157.exists_nat_two_pow_sub_mul_le_bookRamsey`: asymptotic random-graph
    lower bound
    $r(B_n^{(k)}) \ge (2^k - \varepsilon) n$ for every $k \in \mathbb{N}$, $\varepsilon > 0$, and
    sufficiently large $n$.
- **Clique-Ramsey reduction via books** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.cliqueRamsey_le_bookRamsey_cliqueRamsey`: reduction bound
    $r(K_t) \le r(B_{r(K_{t-k}, K_t)}^{(k)})$ for $k \le t$.
  - `Papers.arxiv_1808_03157.cliqueRamsey_sub_le_choose`: companion Erdős–Szekeres binomial estimate
    $r(K_{t-k}, K_t) \le \binom{2t - k}{t - k}$ for $k \le t$.
- **Multicolour and $s$-uniform hypergraph book Ramsey lower bounds** (`SimpleGraph`, `Finset`):
  - `Papers.arxiv_1808_03157.add_le_multicolorBookRamsey`,
    `Papers.arxiv_1808_03157.mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey`: $(q +
    1)$-colour blow-up
    lower bound $r(B_n^{(k)}; q + 1) \ge (r(k; q) - 1) n$.
  - `Papers.arxiv_1808_03157.uniformBookEdges`, `Papers.arxiv_1808_03157.IsUniformBookRamsey₂`,
    `Papers.arxiv_1808_03157.uniformBookRamsey₂`:
    the $s$-uniform book hypergraph $B_n^{(k, s)}$, its two-colour Ramsey arrow predicate, and its
    Ramsey number $r(B_n^{(k, s)})$, with arity-$2$ consistency
    `Papers.arxiv_1808_03157.uniformBookRamsey₂_two_eq_bookRamsey`.
  - `Papers.arxiv_1808_03157.mul_pred_hypergraphRamsey₂_le_uniformBookRamsey₂`: Conlon's hypergraph
    blow-up lower
    bound $r(B_n^{(k, s)}) \ge (r(K_{k/s}^{(s)}) - 1) n$ whenever $s \ge 3$ and $s \mid k$.

## Source correspondence

Source file: `Books.tex`:
- Section 1 (lines 113–123): $2^k n + o_k(n) \le r(B_n^{(k)}) \le 4^k n$
  (`Papers.arxiv_1808_03157.offDiag_genBookGraph_ramsey_le_choose_mul`,
  `Papers.arxiv_1808_03157.bookRamsey_le_centralBinom_mul`,
  `Papers.arxiv_1808_03157.bookRamsey_le_four_pow_mul`,
  `Papers.arxiv_1808_03157.exists_nat_two_pow_sub_mul_le_bookRamsey`) together with $k \in \{0, 1\}$
  boundary
  values (`Papers.arxiv_1808_03157.genBookGraph_zero_isContained_of_le_card`,
  `Papers.arxiv_1808_03157.bookRamsey_zero_left`, `Papers.arxiv_1808_03157.bookRamsey_zero_zero`,
  `Papers.arxiv_1808_03157.bookRamsey_one_left_le`,
  `Papers.arxiv_1808_03157.two_mul_sub_one_le_bookRamsey_one_left`).
- Section 1 (lines 125–127): $r(K_t) \le r(B_n^{(k)})$ for $n = r(K_{t-k}, K_t) \le
  \binom{2t - k}{t - k}$ (`Papers.arxiv_1808_03157.cliqueRamsey_le_bookRamsey_cliqueRamsey`,
  `Papers.arxiv_1808_03157.cliqueRamsey_sub_le_choose`).
- Section 4 (lines 298–299): $r(B_n^{(k)}; q + 1) \ge (r(k; q) - 1) n$
  (`Papers.arxiv_1808_03157.add_le_multicolorBookRamsey`,
  `Papers.arxiv_1808_03157.mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey`).
- Section 4 (lines 300–304): $B_n^{(k, s)}$ and $r(B_n^{(k, s)}) \ge (r(K_{k/s}^{(s)}) - 1) n$ for
  $s \ge 3$ and $s \mid k$ (`Papers.arxiv_1808_03157.uniformBookEdges`,
  `Papers.arxiv_1808_03157.uniformBookEdges_def`,
  `Papers.arxiv_1808_03157.mem_uniformBookEdges`,
  `Papers.arxiv_1808_03157.mem_uniformBookEdges_iff_spine_or_page`,
  `Papers.arxiv_1808_03157.IsUniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.isUniformBookRamsey₂_def`,
  `Papers.arxiv_1808_03157.isUniformBookRamsey₂_iff`,
  `Papers.arxiv_1808_03157.IsUniformBookRamsey₂.of_embedding`,
  `Papers.arxiv_1808_03157.Equiv.isUniformBookRamsey₂_iff`,
  `Papers.arxiv_1808_03157.IsHypergraphRamsey₂.isUniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.exists_isUniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.uniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.uniformBookRamsey₂_def`,
  `Papers.arxiv_1808_03157.isUniformBookRamsey₂_uniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.uniformBookRamsey₂_le_iff`,
  `Papers.arxiv_1808_03157.lt_uniformBookRamsey₂_iff`,
  `Papers.arxiv_1808_03157.add_le_uniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.uniformBookRamsey₂_le_hypergraphRamsey₂`,
  `Papers.arxiv_1808_03157.isUniformBookRamsey₂_two_iff_isEdgeRamsey₂_top`,
  `Papers.arxiv_1808_03157.uniformBookRamsey₂_two_eq_bookRamsey`,
  `Papers.arxiv_1808_03157.mul_pred_hypergraphRamsey₂_le_uniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.uniformBookEdges_and_ramsey_witness`).

-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

/-! ### 1. Small-`k` Book Ramsey Values (`k = 0` and `k = 1`) -/

section SmallSpine

private lemma card_neighborFinset_add_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    #(G.neighborFinset v) + #(Gᶜ.neighborFinset v) + 1 = Fintype.card V := by
  classical
  have hpart :
      #((Finset.univ.erase v).filter (G.Adj v)) +
        #((Finset.univ.erase v).filter fun u ↦ ¬ G.Adj v u) + 1 = Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one (Finset.mem_univ v),
      Finset.card_univ]
  have hd0 : #((Finset.univ.erase v).filter (G.Adj v)) = #(G.neighborFinset v) := by
    congr 1; ext u
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne.symm, h⟩⟩
  have hd1 : #((Finset.univ.erase v).filter fun u ↦ ¬ G.Adj v u) = #(Gᶜ.neighborFinset v) := by
    congr 1; ext u
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset, compl_adj]
    exact and_congr_left' ne_comm
  omega

/-- Every finite graph `G` on at least `n` vertices contains the `0`-spine book `genBookGraph 0 n`
($I_n$). -/
theorem genBookGraph_zero_isContained_of_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : n ≤ Fintype.card V) :
    genBookGraph 0 n ⊑ G := by
  classical
  rw [genBookGraph_isContained_iff_exists_isNClique]
  refine ⟨∅, by simp, ?_⟩
  simpa [cliqueExtFinset_empty] using hn

/-- For every natural number `n`, the `0`-spine book Ramsey number satisfies
`bookRamsey 0 n = n`. -/
@[simp, grind =]
theorem bookRamsey_zero_left (n : ℕ) : bookRamsey 0 n = n := by
  apply le_antisymm
  · rw [bookRamsey_le_iff_forall_compl]
    intro G _
    exact Or.inl (genBookGraph_zero_isContained_of_le_card G (by simp))
  · simpa using add_le_bookRamsey 0 n

/-- At `k = 0` and `n = 0`, `bookRamsey 0 0 = 0`. -/
theorem bookRamsey_zero_zero : bookRamsey 0 0 = 0 :=
  bookRamsey_zero_left 0

/-- Upper bound for `1`-spine books (stars $K_{1, n}$): for `1 ≤ n`, `bookRamsey 1 n ≤ 2 * n`. -/
theorem bookRamsey_one_left_le {n : ℕ} (hn : 1 ≤ n) : bookRamsey 1 n ≤ 2 * n := by
  rw [bookRamsey_le_iff_forall_compl]
  intro G _
  classical
  let v₀ : Fin (2 * n) := ⟨0, by omega⟩
  have hdeg := card_neighborFinset_add_compl G v₀
  rw [Fintype.card_fin] at hdeg
  by_cases hG : n ≤ #(G.neighborFinset v₀)
  · left
    rw [genBookGraph_isContained_iff_exists_isNClique]
    exact ⟨{v₀}, isNClique_singleton.mpr rfl, by simpa [cliqueExtFinset_singleton] using hG⟩
  · right
    have hGc : n ≤ #(Gᶜ.neighborFinset v₀) := by omega
    rw [genBookGraph_isContained_iff_exists_isNClique]
    exact ⟨{v₀}, isNClique_singleton.mpr rfl, by simpa [cliqueExtFinset_singleton] using hGc⟩

/-- Lower bound for `1`-spine books (stars $K_{1, n}$): for `1 ≤ n`,
`2 * n - 1 ≤ bookRamsey 1 n`, witnessed on `2 * (n - 1)` vertices by $K_{n-1, n-1}$. -/
theorem two_mul_sub_one_le_bookRamsey_one_left {n : ℕ} (hn : 1 ≤ n) :
    2 * n - 1 ≤ bookRamsey 1 n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h := add_le_bookRamsey 1 1; omega
  · set m := n - 1
    have hn_eq : n = m + 1 := by omega
    rw [hn_eq]
    suffices hlt : 2 * m < bookRamsey 1 (m + 1) by omega
    rw [lt_bookRamsey_iff, isEdgeRamsey₂_top_genBookGraph_iff]
    intro hAll
    let G : SimpleGraph (Fin (2 * m)) :=
      { Adj := fun u v ↦ decide (u.1 < m) ≠ decide (v.1 < m)
        symm := ⟨fun _ _ h ↦ Ne.symm h⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ }
    classical
    have hleft_card : #(Finset.univ.filter fun u : Fin (2 * m) ↦ u.1 < m) = m := by
      refine (Finset.card_bij
        (fun (u : Fin (2 * m)) hu ↦ (⟨u.1, (mem_filter.mp hu).2⟩ : Fin m))
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)).trans (by simp)
    have hright_card : #(Finset.univ.filter fun u : Fin (2 * m) ↦ ¬ u.1 < m) = m := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * m)))) (fun u : Fin (2 * m) ↦ u.1 < m)
      rw [hleft_card, card_univ, Fintype.card_fin] at htot
      omega
    have hno : ∀ (H : SimpleGraph (Fin (2 * m))) [DecidableRel H.Adj],
        (∀ v : Fin (2 * m), #(H.neighborFinset v) ≤ m) → ¬ (genBookGraph 1 (m + 1) ⊑ H) := by
      intro H _ hdeg hcont
      obtain ⟨S, hScl, hSext⟩ := genBookGraph_isContained_iff_exists_isNClique.mp hcont
      obtain ⟨v, rfl⟩ := card_eq_one.mp hScl.card_eq
      rw [cliqueExtFinset_singleton] at hSext
      exact absurd (hSext.trans (hdeg v)) (by omega)
    rcases hAll G with hG | hGc
    · refine hno G (fun v ↦ ?_) hG
      by_cases hv : v.1 < m
      · refine (card_le_card fun u hu ↦ ?_).trans hright_card.le
        have hadj : decide (v.1 < m) ≠ decide (u.1 < m) := (mem_neighborFinset G v u).mp hu
        exact mem_filter.mpr ⟨mem_univ u, fun hu' ↦ hadj (by simp [hv, hu'])⟩
      · refine (card_le_card fun u hu ↦ ?_).trans hleft_card.le
        have hadj : decide (v.1 < m) ≠ decide (u.1 < m) := (mem_neighborFinset G v u).mp hu
        exact mem_filter.mpr ⟨mem_univ u, by by_contra hu'; exact hadj (by simp [hv, hu'])⟩
    · refine hno Gᶜ (fun v ↦ ?_) hGc
      by_cases hv : v.1 < m
      · refine (card_le_card fun u hu ↦ ?_).trans hleft_card.le
        obtain ⟨_, hnotadj⟩ := (compl_adj G v u).mp ((mem_neighborFinset Gᶜ v u).mp hu)
        exact mem_filter.mpr ⟨mem_univ u, by by_contra hu'; exact hnotadj (by simp [G, hv, hu'])⟩
      · refine (card_le_card fun u hu ↦ ?_).trans hright_card.le
        obtain ⟨_, hnotadj⟩ := (compl_adj G v u).mp ((mem_neighborFinset Gᶜ v u).mp hu)
        exact mem_filter.mpr ⟨mem_univ u, fun hu' ↦ hnotadj (by simp [G, hv, hu'])⟩

end SmallSpine

/-! ### 2. Neighbourhood-Chasing Upper Bound (`r(B_n^{(k)}) ≤ 4^k n`) -/

section NeighbourhoodChasing

private lemma induce_compl_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext u v; simp [Subtype.ext_iff]

private lemma genBookGraph_succ_isContained_of_induce_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v₀ : V) {a n : ℕ}
    (h : genBookGraph a n ⊑ G.induce (G.neighborFinset v₀ : Set V)) :
    genBookGraph (a + 1) n ⊑ G := by
  classical
  obtain ⟨S', hS'cl, hS'ext⟩ := genBookGraph_isContained_iff_exists_isNClique.mp h
  let emb : (G.neighborFinset v₀ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset V := insert v₀ (S'.map emb)
  have hScl : G.IsNClique (a + 1) S := by
    refine isNClique_insert_of_adj (isNClique_map_induce hS'cl) fun u hu ↦ ?_
    obtain ⟨w, -, rfl⟩ := mem_map.mp hu
    exact (mem_neighborFinset G v₀ w.1).mp w.2
  have hext_sub : (cliqueExtFinset (G.induce (G.neighborFinset v₀ : Set V)) S').map emb ⊆
      cliqueExtFinset G S := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
    refine mem_cliqueExtFinset.mpr fun u hu ↦ ?_
    rcases mem_insert.mp hu with huv | hu'
    · rw [huv]; exact (mem_neighborFinset G v₀ w.1).mp w.2
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp hu'
      exact (mem_cliqueExtFinset.mp hw) y hy
  exact genBookGraph_isContained_iff_exists_isNClique.mpr
    ⟨S, hScl, hS'ext.trans ((card_map emb).symm.trans_le (card_le_card hext_sub))⟩

private lemma genBookGraph_or_compl_of_choose_mul_le :
    ∀ (a b : ℕ) {n : ℕ} (_hn : 1 ≤ n) {V : Type*} [Fintype V] (G : SimpleGraph V),
      (a + b).choose a * n ≤ Fintype.card V →
      genBookGraph a n ⊑ G ∨ genBookGraph b n ⊑ Gᶜ
  | 0, _, _, _, _, _, G, hcard =>
      Or.inl (genBookGraph_zero_isContained_of_le_card G (by simpa using hcard))
  | _ + 1, 0, _, _, _, _, G, hcard =>
      Or.inr (genBookGraph_zero_isContained_of_le_card Gᶜ (by simpa using hcard))
  | a + 1, b + 1, n, hn, V, _, G, hcard => by
      classical
      have hpascal : ((a + 1) + (b + 1)).choose (a + 1) * n =
          (a + (b + 1)).choose a * n + ((a + 1) + b).choose (a + 1) * n := by
        have hch : ((a + 1) + (b + 1)).choose (a + 1) =
            (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by
          calc ((a + 1) + (b + 1)).choose (a + 1)
              = (a + (b + 1) + 1).choose (a + 1) := by congr 1; omega
            _ = (a + (b + 1)).choose a + (a + (b + 1)).choose (a + 1) :=
                Nat.choose_succ_succ _ _
            _ = (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by congr 2; omega
        rw [hch, Nat.add_mul]
      have hpos_prod : 0 < (a + (b + 1)).choose a * n :=
        Nat.mul_pos (Nat.choose_pos (by omega)) hn
      obtain ⟨v₀⟩ := (Fintype.card_pos_iff (α := V)).mp (by omega)
      have hdeg := card_neighborFinset_add_compl G v₀
      by_cases hG : (a + (b + 1)).choose a * n ≤ #(G.neighborFinset v₀)
      · rcases genBookGraph_or_compl_of_choose_mul_le a (b + 1) hn
            (G.induce (G.neighborFinset v₀ : Set V))
            (hG.trans_eq (Fintype.card_coe _).symm) with h0 | h1
        · exact Or.inl (genBookGraph_succ_isContained_of_induce_neighborFinset v₀ h0)
        · rw [induce_compl_eq] at h1
          exact Or.inr (h1.trans (Copy.induce Gᶜ (G.neighborFinset v₀ : Set V)).isContained)
      · have hGc : ((a + 1) + b).choose (a + 1) * n ≤ #(Gᶜ.neighborFinset v₀) := by omega
        rcases genBookGraph_or_compl_of_choose_mul_le (a + 1) b hn
            (G.induce (Gᶜ.neighborFinset v₀ : Set V))
            (hGc.trans_eq (Fintype.card_coe _).symm) with h0 | h1
        · exact Or.inl (h0.trans (Copy.induce G (Gᶜ.neighborFinset v₀ : Set V)).isContained)
        · rw [induce_compl_eq] at h1
          exact Or.inr (genBookGraph_succ_isContained_of_induce_neighborFinset (G := Gᶜ) v₀ h1)

/-- **Off-diagonal book Ramsey binomial upper bound**: for all `a, b : ℕ` and `1 ≤ n`,
`edgeRamseyNumber₂ (genBookGraph a n) (genBookGraph b n) ≤ (a + b).choose a * n`. -/
theorem offDiag_genBookGraph_ramsey_le_choose_mul (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (genBookGraph a n) (genBookGraph b n) ≤ (a + b).choose a * n := by
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_top_iff_forall_compl]
  intro G _
  exact genBookGraph_or_compl_of_choose_mul_le a b hn G (by simp)

/-- **Central-binomial upper bound for diagonal book Ramsey numbers**: for every `k : ℕ` and
`1 ≤ n`, `bookRamsey k n ≤ (2 * k).choose k * n`. -/
theorem bookRamsey_le_centralBinom_mul (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    bookRamsey k n ≤ (2 * k).choose k * n := by
  rw [bookRamsey_def, two_mul]
  exact offDiag_genBookGraph_ramsey_le_choose_mul k k hn

/-- **Classical $4^k n$ upper bound for diagonal book Ramsey numbers**: for every `k : ℕ` and
`1 ≤ n`, `bookRamsey k n ≤ 4 ^ k * n`. -/
theorem bookRamsey_le_four_pow_mul (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    bookRamsey k n ≤ 4 ^ k * n := by
  refine (bookRamsey_le_centralBinom_mul k hn).trans (Nat.mul_le_mul_right n ?_)
  calc (2 * k).choose k
      ≤ ∑ i ∈ range (2 * k + 1), (2 * k).choose i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * k) := Nat.sum_range_choose (2 * k)
    _ = (2 ^ 2) ^ k := pow_mul 2 2 k
    _ = 4 ^ k := by norm_num

end NeighbourhoodChasing

/-! ### 3. Random-Graph Lower Bound (`r(B_n^{(k)}) ≥ 2^k n + o_k(n)`) -/

section RandomGraphLowerBound

private lemma sum_exp_cliqueExtFinset_labelGraph {N k : ℕ} {S : Finset (Fin N)} (hS : #S = k)
    (col : Fin 2) (t : ℝ) :
    ∑ C : TopEdgeLabeling (Fin N) (Fin 2),
        Real.exp (t * (#(by classical exact cliqueExtFinset (C.labelGraph col) S) : ℝ)) =
      (Fintype.card (TopEdgeLabeling (Fin N) (Fin 2)) : ℝ) *
        (1 + (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1)) ^ (N - k) := by
  classical
  let E := (⊤ : SimpleGraph (Fin N)).edgeSet
  let R : Finset (Fin N) := Finset.univ \ S
  have hR_card : #R = N - k := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
  let P : E → Prop := fun e ↦ ∃ v ∈ R, ∃ u ∈ S, e.1 = s(u, v)
  let mkCross : R × S → {e : E // P e} := fun p ↦
    ⟨⟨s(p.2.1, p.1.1), fun h ↦ by
        have heq : p.2.1 = p.1.1 := h
        exact (mem_sdiff.mp p.1.2).2 (heq ▸ p.2.2)⟩,
      ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hmk_bij : Function.Bijective mkCross := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨e, v, hv, u, hu, he⟩ ↦ ?_⟩
    · have hsym : s(p₁.2.1, p₁.1.1) = s(p₂.2.1, p₂.1.1) :=
        congrArg (fun x : {e : E // P e} ↦ x.1.1) h
      rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨huv, _⟩
      · exact Prod.ext (Subtype.ext hv) (Subtype.ext hu)
      · exact False.elim ((mem_sdiff.mp p₂.1.2).2 (huv ▸ p₁.2.2))
    · exact ⟨(⟨v, hv⟩, ⟨u, hu⟩), Subtype.ext (Subtype.ext he.symm)⟩
  let eCross : R × S ≃ {e : E // P e} := Equiv.ofBijective mkCross hmk_bij
  let Φ : TopEdgeLabeling (Fin N) (Fin 2) ≃ ((R → S → Fin 2) × ({e : E // ¬ P e} → Fin 2)) :=
    (Equiv.arrowCongr (Equiv.sumCompl P) (Equiv.refl (Fin 2))).symm.trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr ((Equiv.arrowCongr eCross.symm (Equiv.refl (Fin 2))).trans
          (Equiv.curry R S (Fin 2))) (Equiv.refl _)))
  have hcard_ext : ∀ C : TopEdgeLabeling (Fin N) (Fin 2),
      (#(cliqueExtFinset (C.labelGraph col) S) : ℝ) =
        ∑ v : R, if (Φ C).1 v = (fun _ ↦ col) then (1 : ℝ) else 0 := by
    intro C
    have hext_eq : cliqueExtFinset (C.labelGraph col) S =
        R.filter fun v ↦ ∀ u ∈ S, (C.labelGraph col).Adj u v := by
      ext v
      simp only [R, mem_cliqueExtFinset, mem_filter, mem_sdiff, mem_univ, true_and]
      refine ⟨fun h ↦ ⟨fun hvS ↦ (C.labelGraph col).loopless.irrefl v (h v hvS), h⟩, fun h ↦ h.2⟩
    rw [hext_eq, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort R]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff : (∀ u ∈ S, (C.labelGraph col).Adj u v.1) ↔ (Φ C).1 v = (fun _ ↦ col) := by
      rw [funext_iff]
      refine ⟨fun h u ↦ ((TopEdgeLabeling.labelGraph_adj u.1 v.1).mp (h u.1 u.2)).2,
        fun h u hu ↦ (TopEdgeLabeling.labelGraph_adj u v.1).mpr
          ⟨fun heq ↦ (mem_sdiff.mp v.2).2 (heq ▸ hu), h ⟨u, hu⟩⟩⟩
    split_ifs with h1 h2 h2
    · simp
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · simp
  have hsum_equiv :
      ∑ C : TopEdgeLabeling (Fin N) (Fin 2),
          Real.exp (t * (#(cliqueExtFinset (C.labelGraph col) S) : ℝ)) =
        ∑ p : (R → S → Fin 2) × ({e : E // ¬ P e} → Fin 2),
          ∏ v : R, Real.exp (if p.1 v = (fun _ ↦ col) then t else 0) := by
    refine Fintype.sum_equiv Φ _ _ fun C ↦ ?_
    rw [hcard_ext C, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1; split_ifs <;> ring
  rw [hsum_equiv, Fintype.sum_prod_type_right]
  have hinner_one : ∀ v : R,
      ∑ h : S → Fin 2, Real.exp (if h = (fun _ ↦ col) then t else 0) =
        (2 : ℝ) ^ k * (1 + (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1)) := by
    intro _
    have hrew : ∀ h : S → Fin 2,
        Real.exp (if h = (fun _ ↦ col) then t else 0) =
          1 + (if h = (fun _ ↦ col) then Real.exp t - 1 else 0) := by
      intro h; split_ifs <;> simp
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, hS, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ]
    simp only [mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_add, mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  have hprod_sum :
      ∑ f : R → S → Fin 2, ∏ v : R, Real.exp (if f v = (fun _ ↦ col) then t else 0) =
        ((2 : ℝ) ^ k) ^ (N - k) * (1 + (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1)) ^ (N - k) := by
    rw [← Fintype.prod_sum (f := fun (_ : R) (h : S → Fin 2) ↦
          Real.exp (if h = (fun _ ↦ col) then t else 0)),
      Finset.prod_congr rfl fun v _ ↦ hinner_one v, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hR_card, mul_pow]
  have hcard_top :
      (Fintype.card (TopEdgeLabeling (Fin N) (Fin 2)) : ℝ) =
        ((2 : ℝ) ^ k) ^ (N - k) * (Fintype.card ({e : E // ¬ P e} → Fin 2) : ℝ) := by
    have heq := Fintype.card_congr Φ
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, hS,
      Fintype.card_coe, hR_card, Fintype.card_fin] at heq
    exact_mod_cast heq
  dsimp only
  simp_rw [hprod_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_top]
  ring

private lemma lt_bookRamsey_of_two_mul_choose_mul_exp_lt {N k n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : 2 * (N.choose k : ℝ) *
      Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ)) < 1) :
    N < bookRamsey k n := by
  classical
  rw [lt_bookRamsey_iff]
  intro hR
  let 𝒜 : Finset (Finset (Fin N)) := Finset.univ.powersetCard k
  let bad (col : Fin 2) (S : Finset (Fin N)) : Finset (TopEdgeLabeling (Fin N) (Fin 2)) :=
    Finset.univ.filter fun C ↦ n ≤ #(cliqueExtFinset (C.labelGraph col) S)
  have hcov : (Finset.univ : Finset (TopEdgeLabeling (Fin N) (Fin 2))) ⊆
      𝒜.biUnion (bad 0) ∪ 𝒜.biUnion (bad 1) := by
    intro C _
    rw [mem_union, mem_biUnion, mem_biUnion]
    rcases isEdgeRamsey₂_iff.mp hR C with h0 | h1
    · obtain ⟨S, hScl, hSext⟩ := genBookGraph_isContained_iff_exists_isNClique.mp h0
      exact Or.inl ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hScl.card_eq⟩,
        mem_filter.mpr ⟨mem_univ _, hSext⟩⟩
    · obtain ⟨S, hScl, hSext⟩ := genBookGraph_isContained_iff_exists_isNClique.mp h1
      exact Or.inr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hScl.card_eq⟩,
        mem_filter.mpr ⟨mem_univ _, hSext⟩⟩
  let M : ℝ := (Fintype.card (TopEdgeLabeling (Fin N) (Fin 2)) : ℝ)
  have hM_pos : 0 < M := by
    dsimp only [M]; exact_mod_cast Fintype.card_pos (α := TopEdgeLabeling (Fin N) (Fin 2))
  have hmarkov : ∀ (col : Fin 2) {S : Finset (Fin N)}, S ∈ 𝒜 →
      (#(bad col S) : ℝ) ≤
        M * Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ)) := by
    intro col S hS
    have hScard : #S = k := (mem_powersetCard.mp hS).2
    have h1 : (#(bad col S) : ℝ) * Real.exp (t * (n : ℝ)) ≤
        ∑ C : TopEdgeLabeling (Fin N) (Fin 2),
          Real.exp (t * (#(cliqueExtFinset (C.labelGraph col) S) : ℝ)) := by
      calc (#(bad col S) : ℝ) * Real.exp (t * (n : ℝ))
          = ∑ _C ∈ bad col S, Real.exp (t * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ C ∈ bad col S, Real.exp (t * (#(cliqueExtFinset (C.labelGraph col) S) : ℝ)) :=
            Finset.sum_le_sum fun C hC ↦ Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_filter.mp hC).2) ht)
        _ ≤ ∑ C : TopEdgeLabeling (Fin N) (Fin 2),
              Real.exp (t * (#(cliqueExtFinset (C.labelGraph col) S) : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [sum_exp_cliqueExtFinset_labelGraph hScard col t] at h1
    have hu_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) :=
      mul_nonneg (by positivity) (by linarith [Real.one_le_exp ht])
    have hpow_le : (1 + (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1)) ^ (N - k) ≤
        Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ)) := by
      calc (1 + (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1)) ^ (N - k)
          ≤ (Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1))) ^ (N - k) :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1))]) (N - k)
        _ ≤ (Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1))) ^ N :=
            pow_le_pow_right₀ (Real.one_le_exp hu_nonneg) (Nat.sub_le N k)
        _ = Real.exp ((N : ℝ) * ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1))) :=
            (Real.exp_nat_mul _ N).symm
        _ = Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ)) := by ring_nf
    have h2 : (#(bad col S) : ℝ) * Real.exp (t * (n : ℝ)) ≤
        M * Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left hpow_le hM_pos.le)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t * (n : ℝ)))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at h3
    exact h3
  have hcol_bound : ∀ col : Fin 2,
      (#(𝒜.biUnion (bad col)) : ℝ) ≤
        (N.choose k : ℝ) * M *
          Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ)) := by
    intro col
    calc (#(𝒜.biUnion (bad col)) : ℝ)
        ≤ ∑ S ∈ 𝒜, (#(bad col S) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ 𝒜, M * Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ)) :=
          Finset.sum_le_sum fun S hS ↦ hmarkov col hS
      _ = (N.choose k : ℝ) * M *
            Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have htot : M ≤ 2 * (N.choose k : ℝ) *
      Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ)) * M := by
    have hc : Fintype.card (TopEdgeLabeling (Fin N) (Fin 2)) ≤
        #(𝒜.biUnion (bad 0)) + #(𝒜.biUnion (bad 1)) :=
      (Finset.card_univ (α := TopEdgeLabeling (Fin N) (Fin 2))).symm.trans_le
        ((card_le_card hcov).trans (card_union_le _ _))
    have hcR : M ≤ ((#(𝒜.biUnion (bad 0)) + #(𝒜.biUnion (bad 1)) : ℕ) : ℝ) := by
      dsimp only [M]; exact_mod_cast hc
    rw [Nat.cast_add] at hcR
    linarith [hcol_bound 0, hcol_bound 1]
  linarith [mul_lt_mul_of_pos_right h hM_pos]

private lemma exp_sub_one_le_add_two_sq {t : ℝ} (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ t + 2 * t ^ 2 := by
  have h1 : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        = (-t + 1) * Real.exp t := by ring
      _ ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have h2 : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by nlinarith
  nlinarith [h1.trans h2]

/-- **Random-graph asymptotic lower bound for diagonal book Ramsey numbers**: for every natural
number `k` and every `ε > 0`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`,
`((2 : ℝ) ^ k - ε) * (n : ℝ) ≤ (bookRamsey k n : ℝ)`. -/
theorem exists_nat_two_pow_sub_mul_le_bookRamsey (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ((2 : ℝ) ^ k - ε) * (n : ℝ) ≤ (bookRamsey k n : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [bookRamsey_zero_left, pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hα : (2 : ℝ) ^ k - ε ≤ 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg n)).trans (Nat.cast_nonneg _)
  push Not at hα
  let α : ℝ := (2 : ℝ) ^ k - ε
  let δ : ℝ := ε * (2 : ℝ)⁻¹ ^ k
  have hδ_pos : 0 < δ := by positivity
  let t : ℝ := min (1 / 2) (δ / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_δ : t ≤ δ / 4 := min_le_right _ _
  let c : ℝ := t * δ / 2
  have hc_pos : 0 < c := by positivity
  let r : ℝ := c / ((k + 1 : ℕ) : ℝ)
  have hr_pos : 0 < r := by positivity
  let B : ℝ := 2 * ((2 : ℝ) ^ k) ^ k / r ^ (k + 1)
  refine ⟨max 1 (⌊B⌋₊ + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnB : B < (n : ℝ) :=
    (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast (le_max_right 1 (⌊B⌋₊ + 1)).trans hn)
  let N : ℕ := ⌊α * (n : ℝ)⌋₊
  have hN_le : (N : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hN_lt_add : α * (n : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  suffices hN_ramsey : N < bookRamsey k n by
    have hle_real : (N : ℝ) + 1 ≤ (bookRamsey k n : ℝ) := by
      exact_mod_cast (show N + 1 ≤ bookRamsey k n from hN_ramsey)
    linarith
  apply lt_bookRamsey_of_two_mul_choose_mul_exp_lt ht_pos.le
  have hexp_t : Real.exp t - 1 ≤ t * (1 + 2 * t) := by linarith [exp_sub_one_le_add_two_sq ht_half]
  have h2pow_α : (2 : ℝ)⁻¹ ^ k * α = 1 - δ := by
    have h2pow_cancel : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    dsimp only [α, δ]; rw [mul_sub, h2pow_cancel]; ring
  have hexp_arg : (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ) ≤ -(c * (n : ℝ)) := by
    have hnonneg : 0 ≤ (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) :=
      mul_nonneg (by positivity) (by linarith [Real.one_le_exp ht_pos.le])
    have hstep1 : (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) ≤
        t * ((1 + 2 * t) * (1 - δ)) * (n : ℝ) := by
      calc (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ)
          ≤ (2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (α * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hN_le hnonneg
        _ ≤ (2 : ℝ)⁻¹ ^ k * (t * (1 + 2 * t)) * (α * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t (by positivity))
              (by positivity)
        _ = t * (1 + 2 * t) * ((2 : ℝ)⁻¹ ^ k * α) * (n : ℝ) := by ring
        _ = t * ((1 + 2 * t) * (1 - δ)) * (n : ℝ) := by rw [h2pow_α]; ring
    have hstep2 : t * ((1 + 2 * t) * (1 - δ)) * (n : ℝ) ≤ t * (1 - δ / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) ht_pos.le)
        (Nat.cast_nonneg n)
    dsimp only [c]; linarith
  have hchoose_le : (N.choose k : ℝ) ≤ ((2 : ℝ) ^ k) ^ k * (n : ℝ) ^ k := by
    have hnat : N.choose k ≤ N ^ k :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
        ((Nat.descFactorial_eq_factorial_mul_choose N k).symm.trans_le
          (Nat.descFactorial_le_pow N k))
    have hN_pow2 : (N : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) :=
      hN_le.trans (mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (Nat.cast_nonneg n))
    exact ((Nat.cast_le.mpr hnat).trans (Nat.cast_pow N k).le).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg N) hN_pow2 k).trans_eq (mul_pow _ _ _))
  have hexp_dom : 2 * ((2 : ℝ) ^ k) ^ k * (n : ℝ) ^ k < Real.exp (c * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmul_lt : 2 * ((2 : ℝ) ^ k) ^ k < r ^ (k + 1) * (n : ℝ) := by
      have hdiv := (div_lt_iff₀ (pow_pos hr_pos (k + 1))).mp hnB
      linarith
    have hpow_lt : 2 * ((2 : ℝ) ^ k) ^ k * (n : ℝ) ^ k < (r * (n : ℝ)) ^ (k + 1) := by
      calc 2 * ((2 : ℝ) ^ k) ^ k * (n : ℝ) ^ k
          < (r ^ (k + 1) * (n : ℝ)) * (n : ℝ) ^ k :=
            mul_lt_mul_of_pos_right hmul_lt (pow_pos hn_pos k)
        _ = (r * (n : ℝ)) ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
    have hexp_lower : (r * (n : ℝ)) ^ (k + 1) ≤ Real.exp (c * (n : ℝ)) := by
      have h1 : r * (n : ℝ) ≤ Real.exp (r * (n : ℝ)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (r * (n : ℝ)))
      calc (r * (n : ℝ)) ^ (k + 1)
          ≤ (Real.exp (r * (n : ℝ))) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h1 (k + 1)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (r * (n : ℝ))) := (Real.exp_nat_mul _ (k + 1)).symm
        _ = Real.exp (c * (n : ℝ)) := by congr 1; dsimp only [r]; field_simp
    exact hpow_lt.trans_le hexp_lower
  calc 2 * (N.choose k : ℝ) *
        Real.exp ((2 : ℝ)⁻¹ ^ k * (Real.exp t - 1) * (N : ℝ) - t * (n : ℝ))
      ≤ 2 * (((2 : ℝ) ^ k) ^ k * (n : ℝ) ^ k) * Real.exp (-(c * (n : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hchoose_le zero_le_two)
          (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    _ = (2 * ((2 : ℝ) ^ k) ^ k * (n : ℝ) ^ k) * Real.exp (-(c * (n : ℝ))) := by ring
    _ < Real.exp (c * (n : ℝ)) * Real.exp (-(c * (n : ℝ))) :=
        mul_lt_mul_of_pos_right hexp_dom (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end RandomGraphLowerBound

/-! ### 4. Clique-Ramsey Motivation Bound (`r(K_t) ≤ r(B_n^{(k)})` for `n = r(K_{t-k}, K_t)`) -/

section CliqueRamseyMotivation

private lemma top_or_compl_of_genBookGraph_cliqueRamsey {V : Type*} [Finite V]
    {H : SimpleGraph V} {k t : ℕ} (hkt : k ≤ t)
    (hbook : genBookGraph k (cliqueRamsey (t - k) t) ⊑ H) :
    (⊤ : SimpleGraph (Fin t)) ⊑ H ∨ (⊤ : SimpleGraph (Fin t)) ⊑ Hᶜ := by
  classical
  cases nonempty_fintype V
  obtain ⟨S, hScl, hSext⟩ := genBookGraph_isContained_iff_exists_isNClique.mp hbook
  let P := cliqueExtFinset H S
  have hcard : Fintype.card (Fin (cliqueRamsey (t - k) t)) ≤ Fintype.card P := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hSext
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let embV : Fin (cliqueRamsey (t - k) t) ↪ V := emb.trans (Function.Embedding.subtype _)
  have hcomap_compl : (H.comap embV)ᶜ = Hᶜ.comap embV := by
    ext x y; simp [compl_adj, embV.injective.ne_iff]
  rcases isEdgeRamsey₂_top_iff_forall_compl.mp (isEdgeRamsey₂_top_cliqueRamsey (t - k) t)
      (H.comap embV) with h0 | h1
  · obtain ⟨g⟩ := h0
    let T : Finset V := Finset.univ.map (g.toEmbedding.trans embV)
    have hTsub : T ⊆ P := fun w hw ↦ by
      obtain ⟨x, -, rfl⟩ := mem_map.mp hw; exact (emb (g x)).2
    have hdisj : Disjoint S T := (disjoint_cliqueExtFinset H S).mono_right hTsub
    have hTcl : H.IsNClique (t - k) T := by
      refine ⟨fun a ha b hb hab ↦ ?_, by simp [T]⟩
      simp only [T, coe_map, Set.mem_image, mem_coe, mem_univ, true_and] at ha hb
      obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
      exact g.toHom.map_adj fun hxy ↦ hab (congrArg (g.toEmbedding.trans embV) hxy)
    have hSUcl : H.IsNClique t (S ∪ T) := by
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
        · exact hScl.isClique haS hbS hab
        · exact (mem_cliqueExtFinset.mp (hTsub hbT)) a haS
        · exact ((mem_cliqueExtFinset.mp (hTsub haT)) b hbS).symm
        · exact hTcl.isClique haT hbT hab
      · rw [card_union_of_disjoint hdisj, hScl.card_eq, hTcl.card_eq]; omega
    exact Or.inl ((not_cliqueFree_iff_top_isContained t).mp hSUcl.not_cliqueFree)
  · rw [hcomap_compl] at h1
    exact Or.inr (h1.trans ⟨⟨⟨embV, fun h ↦ h⟩, embV.injective⟩⟩)

/-- **Clique-Ramsey reduction to book Ramsey numbers**: for `k ≤ t`,
`cliqueRamsey t t ≤ bookRamsey k (cliqueRamsey (t - k) t)`. -/
theorem cliqueRamsey_le_bookRamsey_cliqueRamsey {k t : ℕ} (hkt : k ≤ t) :
    cliqueRamsey t t ≤ bookRamsey k (cliqueRamsey (t - k) t) := by
  set n := cliqueRamsey (t - k) t
  rw [cliqueRamsey_le_iff, isEdgeRamsey₂_top_iff_forall_compl]
  intro G _
  rcases isEdgeRamsey₂_top_genBookGraph_iff.mp (isEdgeRamsey₂_top_bookRamsey k n) G with hG | hGc
  · exact top_or_compl_of_genBookGraph_cliqueRamsey hkt hG
  · rcases top_or_compl_of_genBookGraph_cliqueRamsey hkt hGc with h1 | h0
    · exact Or.inr h1
    · rw [compl_compl] at h0; exact Or.inl h0

/-- **Binomial upper bound on `cliqueRamsey (t - k) t`**: for `k ≤ t`,
`cliqueRamsey (t - k) t ≤ (2 * t - k).choose (t - k)`. -/
theorem cliqueRamsey_sub_le_choose {k t : ℕ} (hkt : k ≤ t) :
    cliqueRamsey (t - k) t ≤ (2 * t - k).choose (t - k) := by
  rcases eq_or_lt_of_le hkt with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le (show 1 ≤ t by omega) with rfl | ht2
    · obtain rfl : k = 0 := by omega
      rw [Nat.sub_zero, cliqueRamsey_one_left le_rfl]; decide
    · calc cliqueRamsey (t - k) t
          ≤ ((t - k) + t - 2).choose (t - k - 1) := cliqueRamsey_le_choose (by omega) (by omega)
        _ = (2 * t - k - 2).choose (t - k - 1) := by congr 1; omega
        _ ≤ (2 * t - k - 1).choose (t - k) := by
            rw [show 2 * t - k - 1 = (2 * t - k - 2) + 1 by omega,
              show t - k = (t - k - 1) + 1 by omega, Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
        _ ≤ (2 * t - k).choose (t - k) := by
            rw [show 2 * t - k = (2 * t - k - 1) + 1 by omega,
              show t - k = (t - k - 1) + 1 by omega, Nat.choose_succ_succ]
            exact Nat.le_add_left _ _

end CliqueRamseyMotivation

/-! ### 5. Section 4 Multicolour Graph Book Ramsey Lower Bound -/

section MulticolourBookLowerBound

/-- Vertex-count lower bound for multicolour book Ramsey numbers: when `1 ≤ q`,
`k + n ≤ multicolorBookRamsey q k n`. -/
theorem add_le_multicolorBookRamsey {q : ℕ} (hq : 1 ≤ q) (k n : ℕ) :
    k + n ≤ multicolorBookRamsey q k n := by
  obtain ⟨_, ⟨f⟩⟩ := isEdgeRamsey_iff.mp
    (isEdgeRamsey_top_multicolorBookRamsey q k n) (fun _ ↦ ⟨0, hq⟩)
  simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- **Multicolour blow-up lower bound for book Ramsey numbers**: for all `q, k, n : ℕ`,
`(multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1) * n ≤ multicolorBookRamsey (q + 1) k n`. -/
theorem mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey (q k n : ℕ) :
    (multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1) * n ≤
      multicolorBookRamsey (q + 1) k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [multicolorCliqueRamsey_isEmpty]
    have hadd : k + n ≤ multicolorBookRamsey (0 + 1) k n :=
      add_le_multicolorBookRamsey (Nat.le_refl 1) k n
    omega
  set r := multicolorCliqueRamsey (fun _ : Fin q ↦ k)
  rcases le_or_gt r 1 with hr1 | hr2
  · simp [show r - 1 = 0 by omega]
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have h0 : r = 0 := multicolorCliqueRamsey_eq_zero_of_exists_eq_zero ⟨⟨0, hq⟩, rfl⟩; omega
    · have h1 : r = 1 :=
        multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl) ⟨⟨0, hq⟩, rfl⟩; omega
  set t := r - 1
  suffices hstrict : t * n < multicolorBookRamsey (q + 1) k n by omega
  rw [lt_multicolorBookRamsey_iff]
  have ht_lt : t < multicolorCliqueRamsey (fun _ : Fin q ↦ k) := by omega
  have hnotR := lt_multicolorCliqueRamsey_iff.mp ht_lt
  rw [isEdgeRamsey_iff] at hnotR
  push Not at hnotR
  obtain ⟨χ, hχ⟩ := hnotR
  intro hR_prod
  have hR : (⊤ : SimpleGraph (Fin t × Fin n)).IsEdgeRamsey
      (fun _ : Fin (q + 1) ↦ genBookGraph k n) :=
    (Iso.completeGraph finProdFinEquiv).isEdgeRamsey_iff.mpr hR_prod
  let C : TopEdgeLabeling (Fin t × Fin n) (Fin (q + 1)) :=
    EdgeLabeling.mk
      (fun u v _ ↦ if h : u.1 = v.1 then Fin.last q else (χ ⟨s(u.1, v.1), h⟩).castSucc)
      (fun u v _ ↦ by
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 h1.symm)
        · exact False.elim (h1 h2.symm)
        · exact congrArg Fin.castSucc (congrArg χ (Subtype.ext Sym2.eq_swap)))
  obtain ⟨c, ⟨g⟩⟩ := isEdgeRamsey_iff.mp hR C
  refine Fin.lastCases ?_ (fun c₀ ↦ ?_) c g
  · intro gLast
    let i₀ : Fin k := ⟨0, by omega⟩
    have hsame_adj : ∀ x y : Fin k ⊕ Fin n, (genBookGraph k n).Adj x y →
        (gLast x).1 = (gLast y).1 := by
      intro x y hxy
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (gLast x) (gLast y)).mp
        (gLast.toHom.map_adj hxy)
      rw [EdgeLabeling.get_mk] at hget
      split_ifs at hget with hsame
      · exact hsame
      · exact False.elim (Fin.castSucc_ne_last _ hget)
    have hsame : ∀ x : Fin k ⊕ Fin n, (gLast x).1 = (gLast (.inl i₀)).1 := by
      rintro (i | j)
      · by_cases hi : i = i₀
        · rw [hi]
        · exact hsame_adj (.inl i) (.inl i₀) (genBookGraph_adj_inl.mpr hi)
      · exact hsame_adj (.inr j) (.inl i₀) (genBookGraph_adj_inr_inl j i₀)
    have hinj2 : Function.Injective (fun x : Fin k ⊕ Fin n ↦ (gLast x).2) :=
      fun x y h2 ↦ gLast.injective (Prod.ext ((hsame x).trans (hsame y).symm) h2)
    have hcard := Fintype.card_le_of_injective _ hinj2
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  · intro gCol
    refine (hχ c₀).false ⟨⟨fun i : Fin k ↦ (gCol (.inl i)).1, fun {i₁ i₂} hi ↦ ?_⟩,
      fun i₁ i₂ hfi ↦ ?_⟩
    · obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (gCol (.inl i₁)) (gCol (.inl i₂))).mp
        (gCol.toHom.map_adj (genBookGraph_adj_inl.mpr hi))
      rw [EdgeLabeling.get_mk] at hget
      split_ifs at hget with hsame
      · exact False.elim (Fin.castSucc_ne_last c₀ hget.symm)
      · exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hsame, Fin.castSucc_injective q hget⟩
    · by_contra hne
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (gCol (.inl i₁)) (gCol (.inl i₂))).mp
        (gCol.toHom.map_adj (genBookGraph_adj_inl.mpr hne))
      rw [EdgeLabeling.get_mk] at hget
      split_ifs at hget with hsame
      · exact Fin.castSucc_ne_last c₀ hget.symm
      · exact hsame hfi

end MulticolourBookLowerBound

/-! ### 6. Section 4 `s`-Uniform Hypergraph Books and Blow-Up Lower Bound -/

section UniformHypergraphBooks

/-- The hyperedge finset of the $s$-uniform book $B_n^{(k, s)}$ on `Fin k ⊕ Fin n` (`k` spine
vertices and `n` page vertices), consisting of all $s$-element subsets containing at most one page
vertex (`Sum.inr j`), i.e., $n$ copies of $K_{k+1}^{(s)}$ sharing a common $K_k^{(s)}$. -/
def uniformBookEdges (s k n : ℕ) : Finset {e : Finset (Fin k ⊕ Fin n) // e.card = s} :=
  univ.filter fun e ↦ (e.1.filter fun v ↦ v.isRight = true).card ≤ 1

/-- Definitional unfolding of `Papers.arxiv_1808_03157.uniformBookEdges`. -/
lemma uniformBookEdges_def (s k n : ℕ) :
    uniformBookEdges s k n =
      univ.filter fun e ↦ (e.1.filter fun v ↦ v.isRight = true).card ≤ 1 := by rfl

@[simp, grind =]
lemma mem_uniformBookEdges {s k n : ℕ} {e : {e : Finset (Fin k ⊕ Fin n) // e.card = s}} :
    e ∈ uniformBookEdges s k n ↔ (e.1.filter fun v ↦ v.isRight = true).card ≤ 1 := by
  simp [uniformBookEdges_def]

/-- Structural characterization of `Papers.arxiv_1808_03157.uniformBookEdges`: an $s$-subset of `Fin
k ⊕ Fin n`
belongs to $B_n^{(k, s)}$ if and only if either it lies entirely in the spine `Fin k` or there is a
page `j : Fin n` such that every element lies in `Fin k ∪ {j}`. -/
theorem mem_uniformBookEdges_iff_spine_or_page {s k n : ℕ}
    {e : {e : Finset (Fin k ⊕ Fin n) // e.card = s}} :
    e ∈ uniformBookEdges s k n ↔
      (∀ v ∈ e.1, ∃ i : Fin k, v = Sum.inl i) ∨
        ∃ j : Fin n, ∀ v ∈ e.1, (∃ i : Fin k, v = Sum.inl i) ∨ v = Sum.inr j := by
  rw [mem_uniformBookEdges]
  constructor
  · intro hle
    rcases (by omega : (e.1.filter fun v ↦ v.isRight = true).card = 0 ∨
        (e.1.filter fun v ↦ v.isRight = true).card = 1) with h0 | h1
    · left
      rw [card_eq_zero] at h0
      intro v hv
      rcases v with i | j
      · exact ⟨i, rfl⟩
      · have : Sum.inr j ∈ e.1.filter (fun v ↦ v.isRight = true) := mem_filter.mpr ⟨hv, rfl⟩
        rw [h0] at this
        exact False.elim (notMem_empty _ this)
    · right
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hx_mem : x ∈ e.1.filter (fun v ↦ v.isRight = true) := hx ▸ mem_singleton_self x
      rcases x with i | j
      · exact False.elim (by simpa using (mem_filter.mp hx_mem).2)
      · refine ⟨j, fun v hv ↦ ?_⟩
        rcases v with i | j'
        · exact Or.inl ⟨i, rfl⟩
        · have hv_mem : Sum.inr j' ∈ e.1.filter (fun v ↦ v.isRight = true) :=
            mem_filter.mpr ⟨hv, rfl⟩
          rw [hx] at hv_mem
          exact Or.inr (mem_singleton.mp hv_mem)
  · rintro (hspine | ⟨j, hpage⟩)
    · have hempty : (e.1.filter fun v ↦ v.isRight = true) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨i, rfl⟩ := hspine v (mem_filter.mp hv).1
        simpa using (mem_filter.mp hv).2
      simp [hempty]
    · refine (card_le_card (t := {Sum.inr j}) fun v hv ↦ ?_).trans (by simp)
      rcases hpage v (mem_filter.mp hv).1 with ⟨i, rfl⟩ | rfl
      · exact False.elim (by simpa using (mem_filter.mp hv).2)
      · exact mem_singleton_self _

/-- Two-colour $s$-uniform book Ramsey predicate: every `Fin 2`-colouring of the $s$-element subsets
of `V` admits a colour `col : Fin 2` and an injective embedding `f : Fin k ⊕ Fin n ↪ V` under which
every hyperedge of `uniformBookEdges s k n` has colour `col`. -/
def IsUniformBookRamsey₂ (s k n : ℕ) (V : Type*) : Prop :=
  ∀ c : {e : Finset V // e.card = s} → Fin 2,
    ∃ (col : Fin 2) (f : Fin k ⊕ Fin n ↪ V),
      ∀ e ∈ uniformBookEdges s k n, c ⟨e.1.map f, (card_map f).trans e.2⟩ = col

/-- Definitional unfolding of `Papers.arxiv_1808_03157.IsUniformBookRamsey₂`. -/
lemma isUniformBookRamsey₂_def (s k n : ℕ) (V : Type*) :
    IsUniformBookRamsey₂ s k n V =
      (∀ c : {e : Finset V // e.card = s} → Fin 2,
        ∃ (col : Fin 2) (f : Fin k ⊕ Fin n ↪ V),
          ∀ e ∈ uniformBookEdges s k n, c ⟨e.1.map f, (card_map f).trans e.2⟩ = col) := by rfl

@[simp, grind =]
lemma isUniformBookRamsey₂_iff {s k n : ℕ} {V : Type*} :
    IsUniformBookRamsey₂ s k n V ↔
      ∀ c : {e : Finset V // e.card = s} → Fin 2,
        ∃ (col : Fin 2) (f : Fin k ⊕ Fin n ↪ V),
          ∀ e ∈ uniformBookEdges s k n, c ⟨e.1.map f, (card_map f).trans e.2⟩ = col := by rfl

/-- Upward functoriality of `Papers.arxiv_1808_03157.IsUniformBookRamsey₂` along an embedding `g : V
↪ V'`. -/
theorem IsUniformBookRamsey₂.of_embedding {s k n : ℕ} {V V' : Type*} (g : V ↪ V')
    (h : IsUniformBookRamsey₂ s k n V) : IsUniformBookRamsey₂ s k n V' := by
  rw [isUniformBookRamsey₂_iff] at h ⊢
  intro c
  obtain ⟨col, f, hf⟩ := h (fun e ↦ c ⟨e.1.map g, (card_map g).trans e.2⟩)
  refine ⟨col, f.trans g, fun e he ↦ ?_⟩
  have hmap : (e.1.map f).map g = e.1.map (f.trans g) := map_map f g e.1
  exact (congrArg c (Subtype.ext hmap.symm)).trans (hf e he)

/-- Invariance of `Papers.arxiv_1808_03157.IsUniformBookRamsey₂` under bijections of the host vertex
type. -/
theorem Equiv.isUniformBookRamsey₂_iff {s k n : ℕ} {V V' : Type*} (e : V ≃ V') :
    IsUniformBookRamsey₂ s k n V ↔ IsUniformBookRamsey₂ s k n V' :=
  ⟨IsUniformBookRamsey₂.of_embedding e.toEmbedding,
    IsUniformBookRamsey₂.of_embedding e.symm.toEmbedding⟩

/-- Any host type satisfying `IsHypergraphRamsey₂ s V (k + n) (k + n)` also satisfies
`IsUniformBookRamsey₂ s k n V` since $B_n^{(k, s)}$ is a subhypergraph of $K_{k + n}^{(s)}$. -/
theorem IsHypergraphRamsey₂.isUniformBookRamsey₂ {s k n : ℕ} {V : Type*}
    (h : IsHypergraphRamsey₂ s V (k + n) (k + n)) : IsUniformBookRamsey₂ s k n V := by
  rw [isUniformBookRamsey₂_iff]
  intro c
  have hmono : ∃ (col : Fin 2) (S : Finset V), S.card = k + n ∧ IsUniformMono s c col S := by
    rcases isHypergraphRamsey₂_iff.mp h c with ⟨S, hSc, hSm⟩ | ⟨T, hTc, hTm⟩
    exacts [⟨0, S, hSc, hSm⟩, ⟨1, T, hTc, hTm⟩]
  obtain ⟨col, S, hScard, hSmono⟩ := hmono
  let eS : Fin k ⊕ Fin n ≃ S :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_fin, hScard])
  let f : Fin k ⊕ Fin n ↪ V := eS.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨col, f, fun e _ ↦ ?_⟩
  refine isUniformMono_iff.mp hSmono (e.1.map f) ((card_map f).trans e.2) fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := mem_map.mp hx
  exact (eS y).2

/-- Finiteness of two-colour $s$-uniform book Ramsey numbers: for all `s, k, n : ℕ`, there exists
`N : ℕ` such that `IsUniformBookRamsey₂ s k n (Fin N)` holds. -/
theorem exists_isUniformBookRamsey₂ (s k n : ℕ) :
    ∃ N : ℕ, IsUniformBookRamsey₂ s k n (Fin N) := by
  obtain ⟨N, hN⟩ := exists_isHypergraphRamsey₂ s (k + n) (k + n)
  exact ⟨N, IsHypergraphRamsey₂.isUniformBookRamsey₂ hN⟩

/-- The two-colour $s$-uniform book Ramsey number $r(B_n^{(k, s)})$, defined as the least
`N : ℕ` such that `Fin N` satisfies `IsUniformBookRamsey₂ s k n (Fin N)`. -/
noncomputable def uniformBookRamsey₂ (s k n : ℕ) : ℕ :=
  sInf {N : ℕ | IsUniformBookRamsey₂ s k n (Fin N)}

/-- Definitional unfolding of `Papers.arxiv_1808_03157.uniformBookRamsey₂`. -/
lemma uniformBookRamsey₂_def (s k n : ℕ) :
    uniformBookRamsey₂ s k n = sInf {N : ℕ | IsUniformBookRamsey₂ s k n (Fin N)} := by rfl

/-- Attainment of `Papers.arxiv_1808_03157.uniformBookRamsey₂` on `Fin (uniformBookRamsey₂ s k n)`.
-/
theorem isUniformBookRamsey₂_uniformBookRamsey₂ (s k n : ℕ) :
    IsUniformBookRamsey₂ s k n (Fin (uniformBookRamsey₂ s k n)) := by
  rw [uniformBookRamsey₂_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsUniformBookRamsey₂ s k n (Fin N)})
    (exists_isUniformBookRamsey₂ s k n)

/-- Threshold characterization of `Papers.arxiv_1808_03157.uniformBookRamsey₂`. -/
@[simp, grind =]
theorem uniformBookRamsey₂_le_iff {s k n N : ℕ} :
    uniformBookRamsey₂ s k n ≤ N ↔ IsUniformBookRamsey₂ s k n (Fin N) := by
  refine ⟨fun hle ↦
      (isUniformBookRamsey₂_uniformBookRamsey₂ s k n).of_embedding (Fin.castLEEmb hle),
    fun h ↦ ?_⟩
  rw [uniformBookRamsey₂_def]
  exact Nat.sInf_le h

/-- Strict lower-bound characterization of `Papers.arxiv_1808_03157.uniformBookRamsey₂`. -/
theorem lt_uniformBookRamsey₂_iff {s k n N : ℕ} :
    N < uniformBookRamsey₂ s k n ↔ ¬ IsUniformBookRamsey₂ s k n (Fin N) := by
  rw [← not_le, uniformBookRamsey₂_le_iff]

/-- Vertex-count lower bound: `k + n ≤ uniformBookRamsey₂ s k n` for all `s, k, n : ℕ`. -/
theorem add_le_uniformBookRamsey₂ (s k n : ℕ) :
    k + n ≤ uniformBookRamsey₂ s k n := by
  obtain ⟨_, f, _⟩ := isUniformBookRamsey₂_iff.mp
    (isUniformBookRamsey₂_uniformBookRamsey₂ s k n) (fun _ ↦ 0)
  simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- Complete-hypergraph upper bound:
`uniformBookRamsey₂ s k n ≤ hypergraphRamsey₂ s (k + n) (k + n)`. -/
theorem uniformBookRamsey₂_le_hypergraphRamsey₂ (s k n : ℕ) :
    uniformBookRamsey₂ s k n ≤ hypergraphRamsey₂ s (k + n) (k + n) :=
  uniformBookRamsey₂_le_iff.mpr
    (IsHypergraphRamsey₂.isUniformBookRamsey₂
      (isHypergraphRamsey₂_hypergraphRamsey₂ s (k + n) (k + n)))

private lemma pair_mem_uniformBookEdges_iff_adj {k n : ℕ} {u v : Fin k ⊕ Fin n} (huv : u ≠ v) :
    (⟨{u, v}, card_pair huv⟩ : {e : Finset (Fin k ⊕ Fin n) // e.card = 2}) ∈
        uniformBookEdges 2 k n ↔
      (SimpleGraph.genBookGraph k n).Adj u v := by
  rw [mem_uniformBookEdges]
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · have hfilt : (({Sum.inl i₁, Sum.inl i₂} : Finset (Fin k ⊕ Fin n)).filter
        fun w ↦ w.isRight = true) = ∅ := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> simp
    rw [hfilt, card_empty, SimpleGraph.genBookGraph_adj_inl]
    exact ⟨fun _ h ↦ huv (congrArg Sum.inl h), fun _ ↦ Nat.zero_le 1⟩
  · have hfilt : (({Sum.inl i₁, Sum.inr j₂} : Finset (Fin k ⊕ Fin n)).filter
        fun w ↦ w.isRight = true) = {Sum.inr j₂} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]
      refine ⟨?_, fun hx ↦ ⟨Or.inr hx, by subst hx; rfl⟩⟩
      rintro ⟨rfl | rfl, hr⟩
      · simp at hr
      · rfl
    simp [hfilt]
  · have hfilt : (({Sum.inr j₁, Sum.inl i₂} : Finset (Fin k ⊕ Fin n)).filter
        fun w ↦ w.isRight = true) = {Sum.inr j₁} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]
      refine ⟨?_, fun hx ↦ ⟨Or.inl hx, by subst hx; rfl⟩⟩
      rintro ⟨rfl | rfl, hr⟩
      · rfl
      · simp at hr
    simp [hfilt]
  · have hfilt : (({Sum.inr j₁, Sum.inr j₂} : Finset (Fin k ⊕ Fin n)).filter
        fun w ↦ w.isRight = true) = {Sum.inr j₁, Sum.inr j₂} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> rfl
    rw [hfilt, card_pair huv, SimpleGraph.genBookGraph_adj_inr]
    decide

/-- Arity-`2` equivalence between `Papers.arxiv_1808_03157.IsUniformBookRamsey₂` and two-colour
graph edge-Ramsey
arrows for `SimpleGraph.genBookGraph k n`. -/
theorem isUniformBookRamsey₂_two_iff_isEdgeRamsey₂_top {V : Type*} {k n : ℕ} :
    IsUniformBookRamsey₂ 2 k n V ↔
      (⊤ : SimpleGraph V).IsEdgeRamsey₂
        (SimpleGraph.genBookGraph k n) (SimpleGraph.genBookGraph k n) := by
  rw [isUniformBookRamsey₂_iff, SimpleGraph.isEdgeRamsey₂_iff]
  refine ⟨fun hU C ↦ ?_, fun hE c ↦ ?_⟩
  · classical
    let c : {e : Finset V // e.card = 2} → Fin 2 := fun e ↦
      let h := card_eq_two.mp e.2
      C ⟨s(h.choose, h.choose_spec.choose), by simpa using h.choose_spec.choose_spec.1⟩
    obtain ⟨col, f, hf⟩ := hU c
    have hcont : SimpleGraph.IsContained (SimpleGraph.genBookGraph k n) (C.labelGraph col) := by
      refine ⟨⟨⟨f, fun {u v} hadj ↦ ?_⟩, f.injective⟩⟩
      have huv : u ≠ v := (SimpleGraph.genBookGraph k n).ne_of_adj hadj
      have hfuv : f u ≠ f v := f.injective.ne huv
      refine (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f u) (f v)).mpr ⟨hfuv, ?_⟩
      have he_mem : (⟨{u, v}, card_pair huv⟩ : {e : Finset _ // e.card = 2}) ∈
          uniformBookEdges 2 k n := (pair_mem_uniformBookEdges_iff_adj huv).mpr hadj
      have hcol := hf ⟨{u, v}, card_pair huv⟩ he_mem
      have hmap_pair : ({u, v} : Finset (Fin k ⊕ Fin n)).map f = {f u, f v} := by ext z; simp
      have hc_pair : c ⟨{f u, f v}, card_pair hfuv⟩ = col :=
        (congrArg c (Subtype.ext hmap_pair.symm)).trans hcol
      have hspec := (card_eq_two.mp (card_pair hfuv)).choose_spec.choose_spec
      let x₀ := (card_eq_two.mp (card_pair hfuv)).choose
      let y₀ := (card_eq_two.mp (card_pair hfuv)).choose_spec.choose
      have hsym : s(f u, f v) = s(x₀, y₀) := by
        have hx : x₀ ∈ ({f u, f v} : Finset V) := by rw [hspec.2]; simp [x₀]
        have hy : y₀ ∈ ({f u, f v} : Finset V) := by rw [hspec.2]; simp [y₀]
        simp only [mem_insert, mem_singleton] at hx hy
        rw [Sym2.eq_iff]
        rcases hx with h1 | h1 <;> rcases hy with h2 | h2
        · exact False.elim (hspec.1 (h1.trans h2.symm))
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact False.elim (hspec.1 (h1.trans h2.symm))
      exact (congrArg C (Subtype.ext hsym)).trans hc_pair
    fin_cases col
    exacts [Or.inl hcont, Or.inr hcont]
  · let pairV (x y : V) (hxy : x ≠ y) : {e : Finset V // e.card = 2} :=
      ⟨cons x {y} (by rw [mem_singleton]; exact hxy), by simp⟩
    let C : SimpleGraph.TopEdgeLabeling V (Fin 2) :=
      SimpleGraph.EdgeLabeling.mk (fun x y hxy ↦ c (pairV x y (by simpa using hxy)))
        (fun x y hxy ↦ congrArg c (Subtype.ext (by ext z; simp [pairV, or_comm])))
    have hex : ∃ (col : Fin 2) (g : SimpleGraph.Copy (SimpleGraph.genBookGraph k n)
        (C.labelGraph col)), True := by
      rcases hE C with h0 | h1
      · obtain ⟨g⟩ := h0; exact ⟨0, g, trivial⟩
      · obtain ⟨g⟩ := h1; exact ⟨1, g, trivial⟩
    obtain ⟨col, g, -⟩ := hex
    refine ⟨col, g.toEmbedding, fun e he ↦ ?_⟩
    obtain ⟨u, v, huv, he_eq⟩ := card_eq_two.mp e.2
    have he_sub : e = ⟨{u, v}, card_pair huv⟩ := Subtype.ext he_eq
    have hadj : (SimpleGraph.genBookGraph k n).Adj u v :=
      (pair_mem_uniformBookEdges_iff_adj huv).mp (he_sub ▸ he)
    obtain ⟨hguv, hC⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp
      (g.toHom.map_adj hadj)
    rw [SimpleGraph.EdgeLabeling.get_mk] at hC
    have hsub_eq : (⟨e.1.map g.toEmbedding, (card_map g.toEmbedding).trans e.2⟩ :
        {e' : Finset V // e'.card = 2}) = pairV (g u) (g v) hguv := by
      apply Subtype.ext; ext z; simp [he_eq, pairV, eq_comm]; rfl
    exact (congrArg c hsub_eq).trans hC

/-- At arity `s = 2`, `Papers.arxiv_1808_03157.uniformBookRamsey₂ 2 k n` coincides unconditionally
with
`Papers.arxiv_1808_03157.bookRamsey k n`. -/
@[simp]
theorem uniformBookRamsey₂_two_eq_bookRamsey (k n : ℕ) :
    uniformBookRamsey₂ 2 k n = bookRamsey k n := by
  rw [uniformBookRamsey₂_def, bookRamsey_def, SimpleGraph.edgeRamseyNumber₂_def]
  congr 1; ext N
  exact isUniformBookRamsey₂_two_iff_isEdgeRamsey₂_top

private def hypergraphBlowUpColoring {s t n : ℕ}
    (χ : {e : Finset (Fin t) // e.card = s} → Fin 2) :
    {e : Finset (Fin t × Fin n) // e.card = s} → Fin 2 := fun e ↦
  let I : Finset (Fin t) := e.1.image Prod.fst
  if I.card = 1 then 0
  else if hI : I.card = s then χ ⟨I, hI⟩
  else 1

private lemma exists_heavy_spine_part_of_blowUp {s m k t n : ℕ} (hs : 3 ≤ s) (hm : 1 ≤ m)
    (hk_eq : k = m * s) {χ : {e : Finset (Fin t) // e.card = s} → Fin 2} {col : Fin 2}
    (hχ_no : ∀ M : Finset (Fin t), M.card = m → ¬ IsUniformMono s χ col M)
    {f : Fin k ⊕ Fin n ↪ Fin t × Fin n}
    (hf : ∀ e ∈ uniformBookEdges s k n,
      hypergraphBlowUpColoring χ ⟨e.1.map f, (card_map f).trans e.2⟩ = col) :
    ∃ (i₀ : Fin t) (A : Finset (Fin k)), A.card = s ∧ ∀ a ∈ A, (f (.inl a)).1 = i₀ := by
  let spinePart : Fin k → Fin t := fun a ↦ (f (.inl a)).1
  let S_part : Finset (Fin t) := univ.image spinePart
  have hS_part_mono : IsUniformMono s χ col S_part := by
    rw [isUniformMono_iff]
    intro J hJ hJsub
    have hex_sec : ∀ i : Fin t, i ∈ S_part → ∃ a : Fin k, spinePart a = i := fun i hi ↦ by
      obtain ⟨a, -, ha⟩ := mem_image.mp hi; exact ⟨a, ha⟩
    choose sec hsec using hex_sec
    let embJ : {x // x ∈ J} ↪ Fin k ⊕ Fin n :=
      ⟨fun x ↦ Sum.inl (sec x.1 (hJsub x.2)), fun x y hxy ↦ by
        have hseq : sec x.1 (hJsub x.2) = sec y.1 (hJsub y.2) := Sum.inl.inj hxy
        exact Subtype.ext ((hsec x.1 (hJsub x.2)).symm.trans
          ((congrArg spinePart hseq).trans (hsec y.1 (hJsub y.2))))⟩
    let e_spine : Finset (Fin k ⊕ Fin n) := J.attach.map embJ
    have he_card : e_spine.card = s := by rw [card_map, card_attach, hJ]
    have he_mem : ⟨e_spine, he_card⟩ ∈ uniformBookEdges s k n := by
      rw [mem_uniformBookEdges]
      have hempty : (e_spine.filter fun v ↦ v.isRight = true) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨x, -, hx⟩ := mem_map.mp (mem_filter.mp hv).1
        have hxr := (mem_filter.mp hv).2
        have hxeq : embJ x = Sum.inl (sec x.1 (hJsub x.2)) := rfl
        rw [← hx, hxeq] at hxr; simp at hxr
      simp [hempty]
    have hcol_e := hf ⟨e_spine, he_card⟩ he_mem
    have hI_eq : (e_spine.map f).image Prod.fst = J := by
      ext i
      constructor
      · intro hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hp
        obtain ⟨x, -, rfl⟩ := mem_map.mp hv
        have hx_eq : (f (embJ x)).1 = x.1 := hsec x.1 (hJsub x.2)
        exact hx_eq ▸ x.2
      · intro hi
        refine mem_image.mpr ⟨f (embJ ⟨i, hi⟩),
          mem_map.mpr ⟨embJ ⟨i, hi⟩, mem_map.mpr ⟨⟨i, hi⟩, mem_attach J ⟨i, hi⟩, rfl⟩, rfl⟩, ?_⟩
        exact hsec i (hJsub hi)
    have hc_eval :
        hypergraphBlowUpColoring χ ⟨e_spine.map f, (card_map f).trans he_card⟩ = χ ⟨J, hJ⟩ := by
      dsimp only [hypergraphBlowUpColoring]
      have hne1 : ((e_spine.map f).image Prod.fst).card ≠ 1 := by rw [hI_eq, hJ]; omega
      have hcards : ((e_spine.map f).image Prod.fst).card = s := by rw [hI_eq, hJ]
      split_ifs with h1
      · exact False.elim (hne1 h1)
      · exact congrArg χ (Subtype.ext hI_eq)
    exact hc_eval.symm.trans hcol_e
  have hS_part_lt : S_part.card < m := by
    by_contra! hge
    obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq hge
    exact hχ_no M hMcard (hS_part_mono.subset hMsub)
  have hex_heavy : ∃ i₀ ∈ S_part, s ≤ (univ.filter fun a : Fin k ↦ spinePart a = i₀).card := by
    by_contra! hlight
    have hsum_eq : ∑ i ∈ S_part, (univ.filter fun a : Fin k ↦ spinePart a = i).card = k := by
      simpa using (card_eq_sum_card_fiberwise
        (f := spinePart) (s := (univ : Finset (Fin k))) (t := S_part)
        (fun a _ ↦ mem_image_of_mem spinePart (mem_univ a))).symm
    have hsum_le : ∑ i ∈ S_part, (univ.filter fun a : Fin k ↦ spinePart a = i).card ≤
        S_part.card * (s - 1) := by
      calc ∑ i ∈ S_part, (univ.filter fun a : Fin k ↦ spinePart a = i).card
          ≤ ∑ _i ∈ S_part, (s - 1) := sum_le_sum fun i hi ↦ by have := hlight i hi; omega
        _ = S_part.card * (s - 1) := by rw [sum_const, smul_eq_mul]
    have hprod_lt : S_part.card * (s - 1) < m * s := by
      calc S_part.card * (s - 1)
          ≤ (m - 1) * (s - 1) := Nat.mul_le_mul_right (s - 1) (by omega)
        _ < (m - 1) * s + s := by
            have : (m - 1) * (s - 1) ≤ (m - 1) * s := Nat.mul_le_mul_left _ (by omega)
            omega
        _ = m * s := by
            rw [show (m - 1) * s + s = (m - 1 + 1) * s by ring, show m - 1 + 1 = m by omega]
    omega
  obtain ⟨i₀, -, hi₀_card⟩ := hex_heavy
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hi₀_card
  exact ⟨i₀, A, hAcard, fun a ha ↦ (mem_filter.mp (hAsub ha)).2⟩

/-- **Conlon's hypergraph blow-up lower bound for $s$-uniform books**: for `3 ≤ s`, `s ∣ k`, and
every `n : ℕ`,
`(Finset.hypergraphRamsey₂ s (k / s) (k / s) - 1) * n ≤ uniformBookRamsey₂ s k n`. -/
theorem mul_pred_hypergraphRamsey₂_le_uniformBookRamsey₂ {s k : ℕ} (hs : 3 ≤ s)
    (hdvd : s ∣ k) (n : ℕ) :
    (Finset.hypergraphRamsey₂ s (k / s) (k / s) - 1) * n ≤
      uniformBookRamsey₂ s k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hk_div := Nat.div_mul_cancel hdvd
  generalize hm_def : k / s = m at hk_div ⊢
  have hk_eq : k = m * s := hk_div.symm
  rcases m with _ | _ | m'
  · have hr0 : hypergraphRamsey₂ s 0 0 = 0 := by
      simpa using hypergraphRamsey₂_eq_min_of_lt (r := s) (s := 0) (t := 0) (Or.inl (by omega))
    simp [hr0]
  · have hr1 : hypergraphRamsey₂ s 1 1 = 1 := by
      simpa using hypergraphRamsey₂_eq_min_of_lt (r := s) (s := 1) (t := 1) (Or.inl (by omega))
    simp [hr1]
  set m := m' + 2
  set r := hypergraphRamsey₂ s m m
  rcases le_or_gt r 1 with hr1 | hr2
  · simp [show r - 1 = 0 by omega]
  set t := r - 1
  suffices hstrict : t * n < uniformBookRamsey₂ s k n by omega
  rw [lt_uniformBookRamsey₂_iff]
  have ht_lt : t < hypergraphRamsey₂ s m m := by omega
  have hnotR : ¬ IsHypergraphRamsey₂ s (Fin t) m m := by
    rwa [← hypergraphRamsey₂_le_iff, not_le]
  rw [isHypergraphRamsey₂_iff] at hnotR
  push Not at hnotR
  obtain ⟨χ, hχ⟩ := hnotR
  have hχ_no : ∀ (col : Fin 2) (M : Finset (Fin t)), M.card = m → ¬ IsUniformMono s χ col M := by
    intro col M hM hmono
    fin_cases col
    exacts [(hχ.1 M hM) hmono, (hχ.2 M hM) hmono]
  intro hU_fin
  have hU : IsUniformBookRamsey₂ s k n (Fin t × Fin n) :=
    (Equiv.isUniformBookRamsey₂_iff finProdFinEquiv).mpr hU_fin
  obtain ⟨col, f, hf⟩ := isUniformBookRamsey₂_iff.mp hU (hypergraphBlowUpColoring χ)
  obtain ⟨i₀, A, hAcard, hA_part⟩ :=
    exists_heavy_spine_part_of_blowUp hs (by omega : 1 ≤ m) hk_eq (hχ_no col) hf
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < A.card)
  have hcol_zero : col = 0 := by
    let eA : Finset (Fin k ⊕ Fin n) := A.map Function.Embedding.inl
    have heA_card : eA.card = s := (card_map _).trans hAcard
    have heA_mem : ⟨eA, heA_card⟩ ∈ uniformBookEdges s k n := by
      rw [mem_uniformBookEdges]
      have hempty : (eA.filter fun v ↦ v.isRight = true) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨a, _, ha⟩ := mem_map.mp (mem_filter.mp hv).1
        rw [← ha] at hv; simpa using (mem_filter.mp hv).2
      simp [hempty]
    have hcol_eA := hf ⟨eA, heA_card⟩ heA_mem
    have hI_singleton : (eA.map f).image Prod.fst = {i₀} := by
      ext i
      simp only [eA, mem_image, mem_map, mem_singleton, Function.Embedding.inl_apply]
      refine ⟨?_, fun hi ↦ ?_⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact hA_part a ha
      · subst hi; exact ⟨f (.inl a₀), ⟨.inl a₀, ⟨a₀, ha₀, rfl⟩, rfl⟩, hA_part a₀ ha₀⟩
    have hc0 : hypergraphBlowUpColoring χ ⟨eA.map f, (card_map f).trans heA_card⟩ = 0 := by
      dsimp only [hypergraphBlowUpColoring]
      have hcard1 : ((eA.map f).image Prod.fst).card = 1 := by rw [hI_singleton]; simp
      split_ifs; rfl
    exact hcol_eA.symm.trans hc0
  let B : Finset (Fin k) := A.erase a₀
  have hBcard : B.card = s - 1 := by rw [card_erase_of_mem ha₀, hAcard]
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := one_lt_card.mp (by omega : 1 < B.card)
  have hB_part : ∀ b ∈ B, (f (.inl b)).1 = i₀ := fun b hb ↦ hA_part b (mem_of_mem_erase hb)
  have hall_i₀ : ∀ x : Fin k ⊕ Fin n, (f x).1 = i₀ := by
    intro x
    by_cases hxB : x ∈ B.map Function.Embedding.inl
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp hxB; exact hB_part b hb
    · by_contra hx_ne
      let ex : Finset (Fin k ⊕ Fin n) := insert x (B.map Function.Embedding.inl)
      have hex_card : ex.card = s := by rw [card_insert_of_notMem hxB, card_map, hBcard]; omega
      have hex_mem : ⟨ex, hex_card⟩ ∈ uniformBookEdges s k n := by
        rw [mem_uniformBookEdges]
        refine (card_le_card (t := {x}) fun v hv ↦ ?_).trans (card_singleton x).le
        obtain ⟨hv_ex, hv_r⟩ := mem_filter.mp hv
        rcases mem_insert.mp hv_ex with rfl | hvB
        · exact mem_singleton_self v
        · obtain ⟨b, _, rfl⟩ := mem_map.mp hvB; simp at hv_r
      have hcol_ex : hypergraphBlowUpColoring χ ⟨ex.map f, (card_map f).trans hex_card⟩ = 0 :=
        (hf ⟨ex, hex_card⟩ hex_mem).trans hcol_zero
      let Ix : Finset (Fin t) := (ex.map f).image Prod.fst
      have hfb₁ : f (.inl b₁) ∈ ex.map f :=
        mem_map.mpr ⟨.inl b₁, mem_insert_of_mem (mem_map.mpr ⟨b₁, hb₁, rfl⟩), rfl⟩
      have hfb₂ : f (.inl b₂) ∈ ex.map f :=
        mem_map.mpr ⟨.inl b₂, mem_insert_of_mem (mem_map.mpr ⟨b₂, hb₂, rfl⟩), rfl⟩
      have hfx : f x ∈ ex.map f := mem_map.mpr ⟨x, mem_insert_self x _, rfl⟩
      have hIx_gt1 : 1 < Ix.card := by
        refine one_lt_card.mpr ⟨i₀, ?_, (f x).1, mem_image_of_mem Prod.fst hfx, Ne.symm hx_ne⟩
        rw [← hB_part b₁ hb₁]; exact mem_image_of_mem Prod.fst hfb₁
      have hIx_lt_s : Ix.card < s := by
        have himg_erase : Ix = ((ex.map f).erase (f (.inl b₁))).image Prod.fst := by
          ext j; simp only [Ix, mem_image, mem_erase]
          refine ⟨?_, fun ⟨p, ⟨_, hp⟩, hpj⟩ ↦ ⟨p, hp, hpj⟩⟩
          rintro ⟨p, hp, rfl⟩
          by_cases hp1 : p = f (.inl b₁)
          · subst hp1
            refine ⟨f (.inl b₂), ⟨fun h ↦ hb12 (Sum.inl.inj (f.injective h.symm)), hfb₂⟩, ?_⟩
            rw [hB_part b₂ hb₂, hB_part b₁ hb₁]
          · exact ⟨p, ⟨hp1, hp⟩, rfl⟩
        rw [himg_erase]
        calc (((ex.map f).erase (f (.inl b₁))).image Prod.fst).card
            ≤ ((ex.map f).erase (f (.inl b₁))).card := card_image_le
          _ = (ex.map f).card - 1 := card_erase_of_mem hfb₁
          _ = s - 1 := by rw [card_map, hex_card]
          _ < s := by omega
      have hc1 : hypergraphBlowUpColoring χ ⟨ex.map f, (card_map f).trans hex_card⟩ = 1 := by
        dsimp only [hypergraphBlowUpColoring]
        have hne1 : ((ex.map f).image Prod.fst).card ≠ 1 := by change Ix.card ≠ 1; omega
        have hnes : ((ex.map f).image Prod.fst).card ≠ s := by change Ix.card ≠ s; omega
        split_ifs with h1
        · exact False.elim (hne1 h1)
        · rfl
      exact absurd (hc1.symm.trans hcol_ex) (by decide)
  have hinj2 : Function.Injective (fun x : Fin k ⊕ Fin n ↦ (f x).2) :=
    fun x y h2 ↦ f.injective (Prod.ext ((hall_i₀ x).trans (hall_i₀ y).symm) h2)
  have hcard := Fintype.card_le_of_injective _ hinj2
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  omega

/-- Concrete positive and negative benchmark witnesses for
`Papers.arxiv_1808_03157.uniformBookEdges` and
`Papers.arxiv_1808_03157.IsUniformBookRamsey₂` at arity `s = 3`, spine `k = 3`, and pages `n = 2`.
-/
theorem uniformBookEdges_and_ramsey_witness :
    let e_good : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inr 0}
    let e_bad : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0, Sum.inr 1}
    (⟨e_good, by decide⟩ ∈ uniformBookEdges 3 3 2) ∧
      (⟨e_bad, by decide⟩ ∉ uniformBookEdges 3 3 2) ∧
      IsUniformBookRamsey₂ 3 3 2 (Fin (hypergraphRamsey₂ 3 5 5)) ∧
      ¬ IsUniformBookRamsey₂ 3 3 2 (Fin 4) := by
  refine ⟨by rw [mem_uniformBookEdges]; decide, by rw [mem_uniformBookEdges]; decide,
    IsHypergraphRamsey₂.isUniformBookRamsey₂ (isHypergraphRamsey₂_hypergraphRamsey₂ 3 5 5), ?_⟩
  rw [← lt_uniformBookRamsey₂_iff]
  calc 4 < 3 + 2 := by omega
    _ ≤ uniformBookRamsey₂ 3 3 2 := add_le_uniformBookRamsey₂ 3 3 2

end UniformHypergraphBooks

end Papers.arxiv_1808_03157

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v3 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1808_03157.Defs

import Papers.arxiv_1808_03157.BoundsAndRemarks
import Papers.arxiv_1808_03157.SectionThreeUpper

/-!
# The Ramsey Number of Books: Main Theorem and Corollaries

This module assembles the unconditional main asymptotic results and corollaries of David Conlon's
paper *"The Ramsey number of books"* (`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3),
proved under standard Lean axioms for all natural numbers $k \in \mathbb{N}$:

1. **Zero-page spine specialization and boundary sharpness**: the $0$-page book $B_0^{(k)}$ is
   isomorphic to the complete graph $K_k$, giving $r(B_0^{(k)}) = r(K_k)$ for all $k \in \mathbb{N}$
   and showing that the hypothesis $n \ge 1$ in the classical upper bound $r(B_n^{(k)}) \le 4^k n$
   is necessary whenever $k \ge 1$.
2. **Asymptotic formula for book Ramsey numbers**: for every natural number $k \in \mathbb{N}$,
   $r(B_n^{(k)}) = 2^k n + o_k(n)$, formulated as an explicit $\varepsilon$-$n_0$ upper bound,
   two-sided absolute-error bound $|r(B_n^{(k)}) - 2^k n| \le \varepsilon n$, Landau little-$o$
   estimate `(fun n ↦ (bookRamsey k n : ℝ) - 2 ^ k * n) =o[atTop] (fun n ↦ (n : ℝ))`, and quotient
   limit $r(B_n^{(k)}) / n \to 2^k$ as $n \to \infty$.
3. **Local Ramsey multiplicity ($K_{k+1}$ extensions of a monochromatic $K_k$) and optimality**:
   for every $k \in \mathbb{N}$ and $\gamma > 0$, every two-colouring of $K_N$ ($N \ge N_0$)
   contains a monochromatic $K_k$ extending to at least $(1 - \gamma) 2^{-k} N$ monochromatic
   copies of $K_{k+1}$, and conversely there exist two-colourings of $K_N$ in which every
   monochromatic $K_k$ extends to strictly fewer than $(1 + \gamma) 2^{-k} N$ monochromatic copies
   of $K_{k+1}$.
4. **Clique-Ramsey reduction chain**: for every $k \in \mathbb{N}$ and sufficiently large $t$,
   $r(K_t) \le r(B_{r(K_{t-k}, K_t)}^{(k)}) \le 2^{k+1} r(K_{t-k}, K_t) \le
   2^{k+1} \binom{2t - k}{t - k}$.
5. **Concrete $k = 2$ summary**: joint instantiation at $k = 2$ (classical triangle-books
   $B_n = B_n^{(2)}$) combining $r(B_0^{(2)}) = 2$, $r(B_n^{(2)}) = 4n + o(n)$, two-sided
   $(1 \pm \gamma)\frac{1}{4}N$ monochromatic triangle-extension bounds, and the $k = 2$
   clique-Ramsey chain.

## Main declarations

- `Papers.arxiv_1808_03157.genBookGraphZeroRightIsoTop`,
  `Papers.arxiv_1808_03157.bookRamsey_zero_right`,
  `Papers.arxiv_1808_03157.not_bookRamsey_le_four_pow_mul_zero`: zero-page isomorphism
  $B_0^{(k)} \simeq_g K_k$, identity $r(B_0^{(k)}) = r(K_k)$, and failure of $r(B_0^{(k)}) \le
  4^k \cdot 0$ for $k \ge 1$.
- `Papers.arxiv_1808_03157.exists_nat_bookRamsey_le_two_pow_add_mul`,
  `Papers.arxiv_1808_03157.exists_nat_abs_bookRamsey_sub_two_pow_mul_le`,
  `Papers.arxiv_1808_03157.bookRamsey_sub_two_pow_mul_isLittleO`,
  `Papers.arxiv_1808_03157.tendsto_bookRamsey_div_atTop`: unconditional asymptotic formula
  $r(B_n^{(k)}) = 2^k n + o_k(n)$ and limit $r(B_n^{(k)}) / n \to 2^k$ for all $k \in \mathbb{N}$.
- `Papers.arxiv_1808_03157.exists_card_mono_cliqueExtFinset_ge`,
  `Papers.arxiv_1808_03157.exists_card_labelGraph_cliqueExtFinset_ge`,
  `Papers.arxiv_1808_03157.exists_topEdgeLabeling_forall_card_cliqueExtFinset_lt`: unconditional
  monochromatic
  $K_k$-extension lower bound (in graph/complement and `TopEdgeLabeling` forms) and matching
  random-colouring asymptotic optimality upper bound.
- `Papers.arxiv_1808_03157.exists_cliqueRamsey_le_two_pow_succ_mul_choose`: complete
  off-diagonal-to-diagonal
  clique-Ramsey inequality chain via book Ramsey numbers.
- `Papers.arxiv_1808_03157.bookRamsey_two_main_summary`: concrete $k = 2$ joint summary theorem.

## Source correspondence

Source file: `Books.tex`:
- Abstract (line 102) and Section 1 (lines 130–132): local Ramsey multiplicity lower bound and
  random-colouring asymptotic optimality
  (`Papers.arxiv_1808_03157.exists_card_mono_cliqueExtFinset_ge`,
  `Papers.arxiv_1808_03157.exists_card_labelGraph_cliqueExtFinset_ge`,
  `Papers.arxiv_1808_03157.exists_topEdgeLabeling_forall_card_cliqueExtFinset_lt`).
- Section 1 (lines 111–115): zero-page boundary $B_0^{(k)} \cong K_k$ and necessity of $n \ge 1$
  in $r(B_n^{(k)}) \le 4^k n$ (`Papers.arxiv_1808_03157.genBookGraphZeroRightIsoTop`,
  `Papers.arxiv_1808_03157.bookRamsey_zero_right`,
  `Papers.arxiv_1808_03157.not_bookRamsey_le_four_pow_mul_zero`).
- Section 1, Theorem 1 (lines 120–123) and Section 3 (lines 251–295):
  $r(B_n^{(k)}) = 2^k n + o_k(n)$ for every natural number $k$
  (`Papers.arxiv_1808_03157.exists_nat_bookRamsey_le_two_pow_add_mul`,
  `Papers.arxiv_1808_03157.exists_nat_abs_bookRamsey_sub_two_pow_mul_le`,
  `Papers.arxiv_1808_03157.bookRamsey_sub_two_pow_mul_isLittleO`,
  `Papers.arxiv_1808_03157.tendsto_bookRamsey_div_atTop`,
  `Papers.arxiv_1808_03157.bookRamsey_two_main_summary`).
- Section 1 (lines 125–127): $r(K_t) \le r(B_n^{(k)}) \le 2^{k+1} r(K_{t-k}, K_t) \le
  2^{k+1} \binom{2t - k}{t - k}$ for $n = r(K_{t-k}, K_t)$ and sufficiently large $t$
  (`Papers.arxiv_1808_03157.exists_cliqueRamsey_le_two_pow_succ_mul_choose`).

-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

universe u

/-! ### 1. Zero-Page Spine Specialization and Sharpness of `1 ≤ n` -/

section ZeroPages

/-- Graph isomorphism between the $0$-page generalized book $B_0^{(k)}$ (`genBookGraph k 0`) and
the complete graph $K_k$ (`⊤ : SimpleGraph (Fin k)`). -/
def genBookGraphZeroRightIsoTop (k : ℕ) :
    genBookGraph k 0 ≃g (⊤ : SimpleGraph (Fin k)) where
  toEquiv := Equiv.sumEmpty (Fin k) (Fin 0)
  map_rel_iff' := by
    rintro (u | v) (w | z)
    · simp
    · exact Fin.elim0 z
    · exact Fin.elim0 v
    · exact Fin.elim0 v

@[simp]
theorem genBookGraphZeroRightIsoTop_apply_inl (k : ℕ) (i : Fin k) :
    genBookGraphZeroRightIsoTop k (Sum.inl i) = i := by rfl

@[simp]
theorem genBookGraphZeroRightIsoTop_symm_apply (k : ℕ) (i : Fin k) :
    (genBookGraphZeroRightIsoTop k).symm i = Sum.inl i := by rfl

/-- For every natural number $k$, the $0$-page book Ramsey number $r(B_0^{(k)})$ equals the
diagonal clique Ramsey number $r(K_k)$. -/
@[simp, grind =]
theorem bookRamsey_zero_right (k : ℕ) : bookRamsey k 0 = cliqueRamsey k k := by
  have hiso := genBookGraphZeroRightIsoTop k
  apply le_antisymm
  · rw [bookRamsey_le_iff, isEdgeRamsey₂_iff_of_target_iso hiso hiso]
    exact isEdgeRamsey₂_top_cliqueRamsey k k
  · rw [cliqueRamsey_le_iff, ← isEdgeRamsey₂_iff_of_target_iso hiso hiso]
    exact isEdgeRamsey₂_top_bookRamsey k 0

/-- For every $k \ge 1$, the $0$-page book Ramsey number satisfies $r(B_0^{(k)}) > 0 = 4^k \cdot 0$,
confirming that the hypothesis $1 \le n$ in `bookRamsey_le_four_pow_mul` cannot be dropped. -/
theorem not_bookRamsey_le_four_pow_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ bookRamsey k 0 ≤ 4 ^ k * 0 := by
  have h := add_le_bookRamsey k 0
  omega

end ZeroPages

/-! ### 2. Unconditional Main Asymptotic Theorem (`r(B_n^{(k)}) = 2^k n + o_k(n)`) -/

section MainAsymptotics

/-- **Unconditional asymptotic upper bound for diagonal book Ramsey numbers**: for every natural
number $k$ and every $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}$ such that
$r(B_n^{(k)}) \le (2^k + \varepsilon) n$ for all $n \ge n_0$. -/
theorem exists_nat_bookRamsey_le_two_pow_add_mul (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (bookRamsey k n : ℝ) ≤ ((2 : ℝ) ^ k + ε) * (n : ℝ) := by
  rcases k with _ | _ | k
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [bookRamsey_zero_left, pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · refine ⟨1, fun n hn ↦ ?_⟩
    have hle : (bookRamsey 1 n : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast bookRamsey_one_left_le hn
    rw [pow_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · exact exists_nat_bookRamsey_le_two_pow_add_mul_of_two_le (by omega) hε

/-- **Two-sided asymptotic error bound for diagonal book Ramsey numbers**: for every natural number
$k$ and every $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}$ such that
$|r(B_n^{(k)}) - 2^k n| \le \varepsilon n$ for all $n \ge n_0$. -/
theorem exists_nat_abs_bookRamsey_sub_two_pow_mul_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |(bookRamsey k n : ℝ) - (2 : ℝ) ^ k * (n : ℝ)| ≤ ε * (n : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_two_pow_sub_mul_le_bookRamsey k hε
  obtain ⟨n₂, hn₂⟩ := exists_nat_bookRamsey_le_two_pow_add_mul k hε
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have hlo := hn₁ n ((le_max_left _ _).trans hn)
  have hhi := hn₂ n ((le_max_right _ _).trans hn)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Asymptotic formula for the Ramsey number of books**: for every natural number $k$,
$r(B_n^{(k)}) - 2^k n = o(n)$ as $n \to \infty$. -/
theorem bookRamsey_sub_two_pow_mul_isLittleO (k : ℕ) :
    (fun n : ℕ ↦ (bookRamsey k n : ℝ) - (2 : ℝ) ^ k * (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_abs_bookRamsey_sub_two_pow_mul_le k hε
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hn₀ n hn

/-- **Asymptotic ratio limit for diagonal book Ramsey numbers**: for every natural number $k$,
$r(B_n^{(k)}) / n \to 2^k$ as $n \to \infty$. -/
theorem tendsto_bookRamsey_div_atTop (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (bookRamsey k n : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((2 : ℝ) ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_abs_bookRamsey_sub_two_pow_mul_le k (half_pos hε)
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_right n₀ 1).trans hn
  have habs := hn₀ n ((le_max_left n₀ 1).trans hn)
  rw [Real.dist_eq]
  have hsub : (bookRamsey k n : ℝ) / (n : ℝ) - (2 : ℝ) ^ k =
      ((bookRamsey k n : ℝ) - (2 : ℝ) ^ k * (n : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hsub, abs_div, abs_of_pos hn_pos]
  exact ((div_le_iff₀ hn_pos).mpr habs).trans_lt (half_lt_self hε)

end MainAsymptotics

/-! ### 3. Unconditional Local Ramsey Multiplicity Theorem and Asymptotic Optimality -/

section LocalRamseyMultiplicity

private lemma card_neighborFinset_add_compl_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.neighborFinset v) + #(Gᶜ.neighborFinset v) + 1 = Fintype.card V := by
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

/-- **Unconditional monochromatic $K_k$-extension theorem (graph/complement form)**: for every
natural number $k$ and every $\gamma > 0$, there exists $N_0 \in \mathbb{N}$ such that for every
finite graph $G$ on $N \ge N_0$ vertices, either $G$ or its complement $G^c$ contains a $k$-clique
with at least $(1 - \gamma) 2^{-k} N$ common neighbors in the same graph. -/
theorem exists_card_mono_cliqueExtFinset_ge (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (∃ S : Finset V, G.IsNClique k S ∧
        (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset G S) : ℝ)) ∨
      (∃ S : Finset V, Gᶜ.IsNClique k S ∧
        (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset Gᶜ S) : ℝ)) := by
  rcases k with _ | _ | k
  · refine ⟨0, fun {V} _ _ G _ _ ↦ Or.inl ⟨∅, by simp, ?_⟩⟩
    rw [cliqueExtFinset_empty, card_univ, pow_zero, mul_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  · refine ⟨max 1 ⌈1 / γ⌉₊, fun {V} _ _ G _ hN ↦ ?_⟩
    have hcard_pos : 0 < Fintype.card V := (le_max_left 1 _).trans hN
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcard_pos
    have hγN : 1 ≤ γ * (Fintype.card V : ℝ) := by
      have hceil : 1 / γ ≤ (Fintype.card V : ℝ) :=
        (Nat.le_ceil (1 / γ)).trans (by exact_mod_cast (le_max_right 1 ⌈1 / γ⌉₊).trans hN)
      exact ((div_le_iff₀ hγ).mp hceil).trans_eq (mul_comm _ _)
    have hdeg : (#(G.neighborFinset v) : ℝ) + (#(Gᶜ.neighborFinset v) : ℝ) + 1 =
        (Fintype.card V : ℝ) := by
      exact_mod_cast card_neighborFinset_add_compl_eq G v
    rw [pow_one]
    rcases le_or_gt ((1 - γ) * (2 : ℝ)⁻¹ * (Fintype.card V : ℝ))
        (#(G.neighborFinset v) : ℝ) with hG | hG_lt
    · exact Or.inl ⟨{v}, isNClique_singleton.mpr rfl, by simpa [cliqueExtFinset_singleton] using hG⟩
    · have hGc : (1 - γ) * (2 : ℝ)⁻¹ * (Fintype.card V : ℝ) ≤ (#(Gᶜ.neighborFinset v) : ℝ) := by
        linarith
      exact Or.inr ⟨{v}, isNClique_singleton.mpr rfl,
        by simpa [cliqueExtFinset_singleton] using hGc⟩
  · let γ' : ℝ := min γ (1 / 2)
    have hγ'0 : 0 < γ' := lt_min hγ (by norm_num)
    have hγ'1 : γ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hγ'_le : γ' ≤ γ := min_le_left _ _
    obtain ⟨N₀, hN₀⟩ :=
      exists_card_mono_cliqueExtFinset_ge_of_two_le.{u} (k := k + 2) (by omega) hγ'0 hγ'1
    refine ⟨N₀, fun {V} _ _ G _ hN ↦ ?_⟩
    have hmono : (1 - γ) * (2 : ℝ)⁻¹ ^ (k + 2) * (Fintype.card V : ℝ) ≤
        (1 - γ') * (2 : ℝ)⁻¹ ^ (k + 2) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (Nat.cast_nonneg _)
    rcases hN₀ G hN with ⟨S, hScl, hSext⟩ | ⟨S, hScl, hSext⟩
    · exact Or.inl ⟨S, hScl, hmono.trans hSext⟩
    · exact Or.inr ⟨S, hScl, hmono.trans hSext⟩

/-- **Unconditional monochromatic $K_k$-extension theorem (`TopEdgeLabeling` form)**: for every
natural number $k$ and every $\gamma > 0$, there exists $N_0 \in \mathbb{N}$ such that in every
two-colouring `C : TopEdgeLabeling V (Fin 2)` of the edges of a complete graph on $N \ge N_0$
vertices, some colour $c \in \{0, 1\}$ admits a $k$-clique $S$ in `C.labelGraph c` extending to at
least $(1 - \gamma) 2^{-k} N$ monochromatic copies of $K_{k+1}$. -/
theorem exists_card_labelGraph_cliqueExtFinset_ge (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V →
      ∀ (C : TopEdgeLabeling V (Fin 2)),
        ∃ (c : Fin 2) (S : Finset V), (C.labelGraph c).IsNClique k S ∧
          (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤
            (#(cliqueExtFinset (C.labelGraph c) S) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_card_mono_cliqueExtFinset_ge.{u} k hγ
  refine ⟨N₀, fun {V} _ _ hN C ↦ ?_⟩
  rcases hN₀ (C.labelGraph 0) hN with ⟨S, hScl, hSext⟩ | ⟨S, hScl, hSext⟩
  · exact ⟨0, S, hScl, hSext⟩
  · rw [← TopEdgeLabeling.labelGraph_one_eq_compl] at hScl
    rw [cliqueExtFinset_congr (TopEdgeLabeling.labelGraph_one_eq_compl (C := C)).symm S] at hSext
    exact ⟨1, S, hScl, hSext⟩

/-- **Asymptotic optimality of the monochromatic $K_k$-extension bound**: for every natural number
$k$ and every $\gamma > 0$, there exists $N_0 \in \mathbb{N}$ such that for every $N \ge N_0$, some
two-colouring `C : TopEdgeLabeling (Fin N) (Fin 2)` of $K_N$ satisfies
`#((C.labelGraph c).cliqueExtFinset S) < (1 + γ) * 2⁻¹ ^ k * N` for every colour $c \in \{0, 1\}$
and every $k$-clique $S$ in `C.labelGraph c`. -/
theorem exists_topEdgeLabeling_forall_card_cliqueExtFinset_lt (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ C : TopEdgeLabeling (Fin N) (Fin 2),
      ∀ (c : Fin 2) (S : Finset (Fin N)), (C.labelGraph c).IsNClique k S →
        (#(cliqueExtFinset (C.labelGraph c) S) : ℝ) < (1 + γ) * (2 : ℝ)⁻¹ ^ k * (N : ℝ) := by
  let δ : ℝ := γ / 2
  have hδ : 0 < δ := half_pos hγ
  have h1δ : 0 < 1 + δ := by linarith
  let ε : ℝ := (2 : ℝ) ^ k * δ / (1 + δ)
  have hε : 0 < ε := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_two_pow_sub_mul_le_bookRamsey k hε
  let α : ℝ := (1 + δ) * (2 : ℝ)⁻¹ ^ k
  have hα : 0 < α := by positivity
  refine ⟨max ⌈(2 : ℝ) ^ k / δ⌉₊ ⌈(n₀ : ℝ) / α⌉₊, fun N hN ↦ ?_⟩
  let n : ℕ := ⌊α * (N : ℝ)⌋₊ + 1
  have hαN_lt : α * (N : ℝ) < (n : ℝ) := by
    dsimp [n]
    exact_mod_cast Nat.lt_floor_add_one (α * (N : ℝ))
  have hn_le_add1 : (n : ℝ) ≤ α * (N : ℝ) + 1 := by
    dsimp [n]
    push_cast
    linarith [Nat.floor_le (mul_nonneg hα.le (Nat.cast_nonneg N))]
  have hn₀_le : n₀ ≤ n := by
    have hceil : (n₀ : ℝ) / α ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    have hmul : (n₀ : ℝ) ≤ α * (N : ℝ) := ((div_le_iff₀ hα).mp hceil).trans_eq (mul_comm _ _)
    exact Nat.le_of_lt (by exact_mod_cast hmul.trans_lt hαN_lt)
  have h1_le_δN : 1 ≤ δ * (2 : ℝ)⁻¹ ^ k * (N : ℝ) := by
    have hceil : (2 : ℝ) ^ k / δ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    have h2pow : (2 : ℝ) ^ k ≤ δ * (N : ℝ) := ((div_le_iff₀ hδ).mp hceil).trans_eq (mul_comm _ _)
    have hmul := mul_le_mul_of_nonneg_left h2pow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
    have hinv : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linarith [show (2 : ℝ)⁻¹ ^ k * (δ * (N : ℝ)) = δ * (2 : ℝ)⁻¹ ^ k * (N : ℝ) by ring]
  have hn_upper : (n : ℝ) ≤ (1 + γ) * (2 : ℝ)⁻¹ ^ k * (N : ℝ) := by
    have hsplit : (1 + γ) * (2 : ℝ)⁻¹ ^ k * (N : ℝ) =
        α * (N : ℝ) + δ * (2 : ℝ)⁻¹ ^ k * (N : ℝ) := by
      dsimp [α, δ]; ring
    linarith
  have hN_lt_ramsey : N < bookRamsey k n := by
    have h2sub_pos : 0 < (2 : ℝ) ^ k / (1 + δ) := by positivity
    have h2sub_eq : (2 : ℝ) ^ k - ε = (2 : ℝ) ^ k / (1 + δ) := by
      dsimp [ε]; field_simp [h1δ.ne']; ring
    have hprod_one : ((2 : ℝ) ^ k - ε) * α = 1 := by
      rw [h2sub_eq]
      dsimp [α]
      have hinv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
      calc ((2 : ℝ) ^ k / (1 + δ)) * ((1 + δ) * (2 : ℝ)⁻¹ ^ k)
          = (((2 : ℝ) ^ k / (1 + δ)) * (1 + δ)) * (2 : ℝ)⁻¹ ^ k := by ring
        _ = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by rw [div_mul_cancel₀ _ h1δ.ne']
        _ = 1 := hinv
    have hN_lt_real : (N : ℝ) < (bookRamsey k n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hαN_lt (h2sub_eq.symm ▸ h2sub_pos)
      rw [← mul_assoc, hprod_one, one_mul] at hmul
      exact hmul.trans_le (hn₀ n hn₀_le)
    exact_mod_cast hN_lt_real
  have hnotR := lt_bookRamsey_iff.mp hN_lt_ramsey
  rw [isEdgeRamsey₂_iff, not_forall] at hnotR
  obtain ⟨C, hC⟩ := hnotR
  rw [not_or] at hC
  obtain ⟨hC0, hC1⟩ := hC
  refine ⟨C, fun c S hScl ↦ ?_⟩
  have hnot_cont : ¬ (genBookGraph k n ⊑ C.labelGraph c) := by
    fin_cases c
    exacts [hC0, hC1]
  have hcard_lt : #(cliqueExtFinset (C.labelGraph c) S) < n := by
    by_contra! hge
    exact hnot_cont (genBookGraph_isContained_iff_exists_isNClique.mpr ⟨S, hScl, hge⟩)
  exact (show (#(cliqueExtFinset (C.labelGraph c) S) : ℝ) < (n : ℝ) by
    exact_mod_cast hcard_lt).trans_le hn_upper

end LocalRamseyMultiplicity

/-! ### 4. Complete Clique-Ramsey Reduction Chain via Books -/

section CliqueRamseyChain

/-- **Asymptotic clique-Ramsey upper-bound chain via book Ramsey numbers**: for every natural number
$k$, there exists $t_0 \in \mathbb{N}$ such that for all $t \ge t_0$, $k \le t$ and
$$r(K_t) \le r(B_{r(K_{t-k}, K_t)}^{(k)}) \le 2^{k+1} r(K_{t-k}, K_t)
  \le 2^{k+1} \binom{2t - k}{t - k}.$$ -/
theorem exists_cliqueRamsey_le_two_pow_succ_mul_choose (k : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      k ≤ t ∧
      cliqueRamsey t t ≤ bookRamsey k (cliqueRamsey (t - k) t) ∧
      bookRamsey k (cliqueRamsey (t - k) t) ≤ 2 ^ (k + 1) * cliqueRamsey (t - k) t ∧
      2 ^ (k + 1) * cliqueRamsey (t - k) t ≤ 2 ^ (k + 1) * (2 * t - k).choose (t - k) := by
  obtain ⟨n₀, hn₀⟩ :=
    exists_nat_bookRamsey_le_two_pow_add_mul k (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)
  refine ⟨max (k + 2) n₀, fun t ht ↦ ?_⟩
  have hkt : k ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  have htk2 : 2 ≤ t - k := by omega
  set n : ℕ := cliqueRamsey (t - k) t
  have hn₀_le : n₀ ≤ n :=
    calc n₀ ≤ max (k + 2) n₀ := le_max_right _ _
      _ ≤ t := ht
      _ = cliqueRamsey 2 t := (cliqueRamsey_two_left ht1).symm
      _ ≤ n := cliqueRamsey_mono htk2 le_rfl
  have hbook_le : bookRamsey k n ≤ 2 ^ (k + 1) * n := by
    have hreal := hn₀ n hn₀_le
    have hpow : ((2 : ℝ) ^ k + (2 : ℝ) ^ k) * (n : ℝ) = ((2 ^ (k + 1) * n : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    exact_mod_cast hreal.trans_eq hpow
  exact ⟨hkt, cliqueRamsey_le_bookRamsey_cliqueRamsey hkt, hbook_le,
    Nat.mul_le_mul_left (2 ^ (k + 1)) (cliqueRamsey_sub_le_choose hkt)⟩

end CliqueRamseyChain

/-! ### 5. Concrete Joint Summary at `k = 2` (Classical Triangle-Books) -/

section ConcreteTwoSpineSummary

/-- **Joint concrete summary for $2$-spine triangle-books $B_n = B_n^{(2)}$**:
1. Exact zero-page value $r(B_0^{(2)}) = 2$;
2. Asymptotic formula $r(B_n^{(2)}) - 4n = o(n)$ and limit $r(B_n^{(2)}) / n \to 4$;
3. Two-sided local triangle-extension bounds $(1 \pm \gamma)\frac{1}{4}N$ on $K_N$ for every
   $\gamma > 0$ and all sufficiently large $N$;
4. Diagonal-to-off-diagonal clique-Ramsey chain $r(K_t) \le r(B_{r(K_{t-2}, K_t)}^{(2)}) \le
   8\,r(K_{t-2}, K_t) \le 8\binom{2t - 2}{t - 2}$ for sufficiently large $t$. -/
theorem bookRamsey_two_main_summary :
    bookRamsey 2 0 = 2 ∧
    ((fun n : ℕ ↦ (bookRamsey 2 n : ℝ) - 4 * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    Filter.Tendsto (fun n : ℕ ↦ (bookRamsey 2 n : ℝ) / (n : ℝ)) Filter.atTop (nhds 4) ∧
    (∀ {γ : ℝ}, 0 < γ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ C : TopEdgeLabeling (Fin N) (Fin 2),
        ∃ (c : Fin 2) (S : Finset (Fin N)), (C.labelGraph c).IsNClique 2 S ∧
          (1 - γ) * (1 / 4 : ℝ) * (N : ℝ) ≤ (#(cliqueExtFinset (C.labelGraph c) S) : ℝ)) ∧
      (∃ C : TopEdgeLabeling (Fin N) (Fin 2),
        ∀ (c : Fin 2) (S : Finset (Fin N)), (C.labelGraph c).IsNClique 2 S →
          (#(cliqueExtFinset (C.labelGraph c) S) : ℝ) < (1 + γ) * (1 / 4 : ℝ) * (N : ℝ))) ∧
    (∃ t₀ : ℕ, ∀ t ≥ t₀,
      2 ≤ t ∧
      cliqueRamsey t t ≤ bookRamsey 2 (cliqueRamsey (t - 2) t) ∧
      bookRamsey 2 (cliqueRamsey (t - 2) t) ≤ 8 * cliqueRamsey (t - 2) t ∧
      8 * cliqueRamsey (t - 2) t ≤ 8 * (2 * t - 2).choose (t - 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bookRamsey_zero_right, cliqueRamsey_two_left (by decide)]
  · simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using bookRamsey_sub_two_pow_mul_isLittleO 2
  · simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using tendsto_bookRamsey_div_atTop 2
  · intro γ hγ
    obtain ⟨N₁, hN₁⟩ := exists_card_labelGraph_cliqueExtFinset_ge.{0} 2 hγ
    obtain ⟨N₂, hN₂⟩ := exists_topEdgeLabeling_forall_card_cliqueExtFinset_lt 2 hγ
    refine ⟨max N₁ N₂, fun N hN ↦ ⟨fun C ↦ ?_, ?_⟩⟩
    · have hN₁' : N₁ ≤ Fintype.card (Fin N) := by
        simpa [Fintype.card_fin] using (le_max_left N₁ N₂).trans hN
      obtain ⟨c, S, hScl, hSext⟩ := hN₁ hN₁' C
      refine ⟨c, S, hScl, ?_⟩
      simpa [Fintype.card_fin, show (2 : ℝ)⁻¹ ^ (2 : ℕ) = 1 / 4 by norm_num] using hSext
    · obtain ⟨C, hC⟩ := hN₂ N ((le_max_right N₁ N₂).trans hN)
      refine ⟨C, fun c S hScl ↦ ?_⟩
      simpa [show (2 : ℝ)⁻¹ ^ (2 : ℕ) = 1 / 4 by norm_num] using hC c S hScl
  · simpa [show 2 ^ (2 + 1) = 8 by decide] using exists_cliqueRamsey_le_two_pow_succ_mul_choose 2

end ConcreteTwoSpineSummary

end Papers.arxiv_1808_03157

end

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

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_1808_03157.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Regularity.Uniform

/-!
# Partite Clique Counting and Extension Lemmas

Regularity counting lemmas for labeled $k$-cliques across (not necessarily distinct or disjoint)
vertex subsets $U_1, \dots, U_k$ and their $(k + 1)$-clique extensions in David Conlon's paper
*"The Ramsey number of books"* (`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3),
formalized under standard Lean axioms.

## Main declarations

- **Quantitative and $\varepsilon$-regular $k$-clique counting** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.abs_card_partiteCliques_sub_le_of_isUniform`: explicit $\binom{k}{2}
    \varepsilon$
    counting bound for `G.partiteCliques U` under strict pairwise `SimpleGraph.IsUniform`.
  - `Papers.arxiv_1808_03157.abs_card_partiteCliques_sub_le_of_isEpsRegular`: transfer of the
    explicit
    $\binom{k}{2} \eta$ counting bound to non-strict `Papers.arxiv_1808_03157.IsEpsRegular`.
  - `Papers.arxiv_1808_03157.exists_eta_abs_card_partiteCliques_sub_le`: existence of $\eta > 0$
    controlling
    the count of labeled $K_k$ copies across $U_1, \dots, U_k$ within $\pm \delta \prod_i |U_i|$.
- **Averaged $K_{k+1}$ extension lemmas** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge`: indexed $K_{k+1}$
    extension
    lower bound $\sum_{j=1}^\ell (\prod_{i=1}^k d(U_i, W_j) - \delta) |W_j| \le
    \sum_{j=1}^\ell |\mathrm{ext}(x, W_j)|$ with unrestricted (possibly overlapping) families $U$
    and $W$.
  - `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge_of_two_le`:
    specialization of
    the indexed extension bound to $k \ge 2$, deriving nonemptiness of every $U_i$ automatically
    from $d(U_i, U_{i'}) \ge \delta > 0$.
  - `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge`: union $K_{k+1}$
    extension
    lower bound in $\bigcup_{j=1}^\ell W_j$ when the extension sets $W_1, \dots, W_\ell$ are
    pairwise disjoint while the spine sets $U_1, \dots, U_k$ remain unrestricted.
  - `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le`:
    specialization
    of the pairwise-disjoint union extension bound to $k \ge 2$ without explicit nonemptiness
    hypotheses on $U_i$.
- **Sharpness counterexample for overlapping extension sets** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.completeEquipartiteGraph_three_ten_extensions_counterexample`: on
    $K_{10, 10, 10}$ (`completeEquipartiteGraph 3 10`) with $k = 2$, $\ell = 2$, $\delta = 1 / 4$,
    $U_0, U_1$ equal to the first two parts, and $W_0 = W_1$ equal to the third part, every pair is
    $\eta$-regular of density $1$ for all $\eta > 0$, yet every $2$-clique has $10$ extensions in
    $W_0 \cup W_1$ whereas $\sum_{j=1}^2 (\prod_{i=1}^2 d(U_i, W_j) - 1 / 4) |W_j| = 15$.
  - `Papers.arxiv_1808_03157.not_exists_eta_cliqueExtensions_union_without_disjoint`: formal
    refutation of the
    set-union extension lower bound when pairwise disjointness of $W_1, \dots, W_\ell$ is omitted.

## Source correspondence

Source file: `Books.tex`:
- Subsection 2.1, Lemma 4 (lines 165–169):
  `Papers.arxiv_1808_03157.abs_card_partiteCliques_sub_le_of_isUniform`,
  `Papers.arxiv_1808_03157.abs_card_partiteCliques_sub_le_of_isEpsRegular`, and
  `Papers.arxiv_1808_03157.exists_eta_abs_card_partiteCliques_sub_le`.
- Subsection 2.1, Lemma 5 (lines 173–190) and its five applications in
  Section 3 (lines 257–294):
  `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge`,
  `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge_of_two_le`,
  `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge`,
  `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le`,
  `Papers.arxiv_1808_03157.completeEquipartiteGraph_three_ten_extensions_counterexample`, and
  `Papers.arxiv_1808_03157.not_exists_eta_cliqueExtensions_union_without_disjoint`.

## Formalization notes

In `Books.tex`, Lemma 5 (lines 173–190) allows
$U_1, \dots, U_k, U_{k+1}, \dots, U_{k+\ell}$ to be "(not necessarily distinct) vertex sets" while
concluding that some copy of $K_k$ in $U_1 \times \dots \times U_k$ extends to at least
$\sum_{j=1}^\ell (\prod_{i=1}^k d_{i, k+j} - \delta) |U_{k+j}|$ copies of $K_{k+1}$ with
$(k + 1)$-st vertex in the set-theoretic union $\bigcup_{j=1}^\ell U_{k+j}$. In the proof (lines
182–188), $(k + 1)$-cliques are summed across $j = 1, \dots, \ell$; when the extension sets
$U_{k+1}, \dots, U_{k+\ell}$ overlap, vertices in multiple $U_{k+j}$ are counted with multiplicity
in the sum but only once in $\bigcup_{j=1}^\ell U_{k+j}$
(`Papers.arxiv_1808_03157.completeEquipartiteGraph_three_ten_extensions_counterexample` and
`Papers.arxiv_1808_03157.not_exists_eta_cliqueExtensions_union_without_disjoint`). In all five
applications of
Lemma 5 in Section 3 (lines 257–294), while the spine sets $U_1, \dots, U_k$ frequently coincide,
the extension sets $U_{k+1}, \dots, U_{k+\ell}$ are distinct parts of an equitable vertex partition
and are therefore pairwise disjoint. Both sharp formulations hold: the indexed sum bound without
disjointness on $W$ (`Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge`,
`Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge_of_two_le`) and the union
bound for
pairwise disjoint extension sets $W_1, \dots, W_\ell$ with unrestricted spine sets
$U_1, \dots, U_k$ (`Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge`,
`Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le`).

As a routine formalization note, `(∀ i, (U i).Nonempty)` makes explicit the standard nonemptiness
convention for edge density $d(U, V) = e(U, V) / (|U||V|)$ when $k \le 1$, and is automatic from
$d_{i, i'} \ge \delta > 0$ when $k \ge 2$.
-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

/-! ### 1. Quantitative and `ε`-Regular Partite Clique Counting -/

section CountingLemma

private def upperPairLeftEmb (k : ℕ) : (Fin k × Fin k) ↪ (Fin (k + 1) × Fin (k + 1)) :=
  ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun _ _ h ↦
    Prod.ext (Fin.castSucc_injective k (Prod.mk.inj h).1)
      (Fin.castSucc_injective k (Prod.mk.inj h).2)⟩

private def upperPairLastEmb (k : ℕ) : Fin k ↪ (Fin (k + 1) × Fin (k + 1)) :=
  ⟨fun i ↦ (i.castSucc, Fin.last k), fun _ _ h ↦ Fin.castSucc_injective k (Prod.mk.inj h).1⟩

private lemma filter_lt_succ_eq_union (k : ℕ) :
    Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2) =
      (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).map (upperPairLeftEmb k) ∪
        Finset.univ.map (upperPairLastEmb k) := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, upperPairLeftEmb,
    upperPairLastEmb, Prod.ext_iff]
  constructor
  · revert a
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · exact Fin.lastCases (fun hab ↦ (lt_irrefl _ hab).elim) (fun i _ ↦ Or.inr ⟨i, rfl, rfl⟩)
    · refine Fin.lastCases (fun hab ↦ (not_lt_of_gt (Fin.castSucc_lt_last j) hab).elim)
        fun i hab ↦ Or.inl ⟨(i, j), Fin.castSucc_lt_castSucc_iff.mp hab, rfl, rfl⟩
  · rintro (⟨⟨i, j⟩, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact Fin.castSucc_lt_castSucc_iff.mpr hij
    · exact Fin.castSucc_lt_last i

private lemma disjoint_upperPair_maps (k : ℕ) :
    Disjoint
      ((Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).map (upperPairLeftEmb k))
      (Finset.univ.map (upperPairLastEmb k)) := by
  refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
  obtain ⟨p, -, rfl⟩ := mem_map.mp hq₁
  obtain ⟨_, -, hi⟩ := mem_map.mp hq₂
  exact Fin.castSucc_ne_last p.2 (Prod.mk.inj hi).2.symm

private lemma prod_filter_lt_succ {M : Type*} [CommMonoid M] (k : ℕ)
    (f : Fin (k + 1) × Fin (k + 1) → M) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2), f p) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        f (p.1.castSucc, p.2.castSucc)) *
      ∏ i : Fin k, f (i.castSucc, Fin.last k) := by
  rw [filter_lt_succ_eq_union k, Finset.prod_union (disjoint_upperPair_maps k),
    Finset.prod_map, Finset.prod_map]
  rfl

private lemma card_filter_lt (k : ℕ) :
    #(Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [filter_lt_succ_eq_union k, Finset.card_union_of_disjoint (disjoint_upperPair_maps k),
      Finset.card_map, Finset.card_map, ih, card_univ, Fintype.card_fin,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma prod_boole_adj_eq_ite {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} (s : Finset ι) (f g : ι → V) [Decidable (∀ i ∈ s, G.Adj (f i) (g i))] :
    (∏ i ∈ s, (if G.Adj (f i) (g i) then (1 : ℝ) else 0)) =
      if ∀ i ∈ s, G.Adj (f i) (g i) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi ↦ ite_eq_left (h i hi)
  · push Not at h
    obtain ⟨i, hi, hna⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hna)

private lemma partiteCliques_eq_filter_upper {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (U : Fin k → Finset V) :
    partiteCliques G U =
      (Fintype.piFinset U).filter fun x ↦
        ∀ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), G.Adj (x p.1) (x p.2) := by
  ext x
  rw [mem_partiteCliques_iff_lt, mem_filter, Fintype.mem_piFinset]
  refine and_congr_right' ⟨fun h p hp ↦ h p.1 p.2 (mem_filter.mp hp).2,
    fun h i j hij ↦ h (i, j) (mem_filter.mpr ⟨mem_univ _, hij⟩)⟩

private lemma sum_partiteCliques_eq_sum_piFinset {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (U : Fin k → Finset V) (F : (Fin k → V) → ℝ) :
    ∑ x ∈ partiteCliques G U, F x =
      ∑ x ∈ Fintype.piFinset U,
        (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) * F x := by
  classical
  rw [partiteCliques_eq_filter_upper, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := prod_boole_adj_eq_ite G
    (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)) (fun p ↦ x p.1) (fun p ↦ x p.2)
  rw [h]
  split_ifs <;> ring

private lemma card_partiteCliques_eq_sum_piFinset {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (U : Fin k → Finset V) :
    ((partiteCliques G U).card : ℝ) =
      ∑ x ∈ Fintype.piFinset U,
        ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0) := by
  simpa using sum_partiteCliques_eq_sum_piFinset G U (fun _ ↦ (1 : ℝ))

private lemma card_cliqueExtensionsIn_eq_sum {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (x : Fin k → V) (W : Finset V) :
    (#(cliqueExtensionsIn G x W) : ℝ) =
      ∑ w ∈ W, ∏ i : Fin k, (if G.Adj (x i) w then (1 : ℝ) else 0) := by
  classical
  rw [cliqueExtensionsIn_def G, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h := prod_boole_adj_eq_ite G (Finset.univ : Finset (Fin k)) x (fun _ ↦ w)
  simp only [mem_univ, forall_true_left] at h
  rw [h]
  split_ifs <;> simp

private lemma prod_sub_prod_fin :
    ∀ {k : ℕ} (A B : Fin k → ℝ),
      (∏ i : Fin k, A i) - (∏ i : Fin k, B i) =
        ∑ m : Fin k,
          (∏ i ∈ Finset.univ.filter (· < m), B i) * (A m - B m) *
            (∏ i ∈ Finset.univ.filter (m < ·), A i)
  | 0, _, _ => by simp
  | k + 1, A, B => by
    have hlast_lt :
        Finset.univ.filter (fun i : Fin (k + 1) ↦ i < Fin.last k) =
          Finset.univ.map Fin.castSuccEmb := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.coe_castSuccEmb]
      exact Fin.lastCases (by simp)
        (fun j ↦ ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ Fin.castSucc_lt_last j⟩) i
    have hlast_gt : Finset.univ.filter (fun i : Fin (k + 1) ↦ Fin.last k < i) = ∅ := by
      ext i; simp [Fin.le_last]
    have hcast_lt (m₀ : Fin k) :
        Finset.univ.filter (fun i : Fin (k + 1) ↦ i < m₀.castSucc) =
          (Finset.univ.filter (· < m₀)).map Fin.castSuccEmb := by
      ext i
      exact Fin.lastCases (by simp [not_lt_of_gt (Fin.castSucc_lt_last m₀)])
        (fun _ ↦ by simp [Fin.castSucc_lt_castSucc_iff]) i
    have hcast_gt (m₀ : Fin k) :
        Finset.univ.filter (fun i : Fin (k + 1) ↦ m₀.castSucc < i) =
          insert (Fin.last k) ((Finset.univ.filter (m₀ < ·)).map Fin.castSuccEmb) := by
      ext i
      exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
        (fun _ ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]) i
    have hnotMem (m₀ : Fin k) :
        Fin.last k ∉ (Finset.univ.filter (m₀ < ·)).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [Fin.prod_univ_castSucc A, Fin.prod_univ_castSucc B, Fin.sum_univ_castSucc,
      hlast_lt, hlast_gt, Finset.prod_map, Finset.prod_empty]
    have hsum :
        (∑ m₀ : Fin k,
          (∏ i ∈ Finset.univ.filter (· < m₀.castSucc), B i) *
            (A m₀.castSucc - B m₀.castSucc) *
            (∏ i ∈ Finset.univ.filter (m₀.castSucc < ·), A i)) =
          ((∏ i : Fin k, A i.castSucc) - (∏ i : Fin k, B i.castSucc)) * A (Fin.last k) := by
      rw [prod_sub_prod_fin (fun i : Fin k ↦ A i.castSucc) (fun i : Fin k ↦ B i.castSucc),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
      rw [hcast_lt m₀, hcast_gt m₀, Finset.prod_insert (hnotMem m₀), Finset.prod_map,
        Finset.prod_map]
      simp only [Fin.coe_castSuccEmb]
      ring
    rw [hsum]
    simp only [Fin.coe_castSuccEmb]
    ring

private def glueCoord {V : Type*} {k : ℕ} (m : Fin k)
    (z : {i : Fin k // i ≠ m} → V) (u : V) (i : Fin k) : V :=
  if h : i = m then u else z ⟨i, h⟩

private lemma sum_piFinset_split_coord {V : Type*} {k : ℕ} (U : Fin k → Finset V) (m : Fin k)
    (H : (Fin k → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset U, H x =
      ∑ z ∈ Fintype.piFinset (fun j : {i : Fin k // i ≠ m} ↦ U j.1),
        ∑ u ∈ U m, H (glueCoord m z u) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun x _ ↦ (fun j ↦ x j.1, x m))
    (fun p _ ↦ glueCoord m p.1 p.2)
    (fun x hx ↦ ?_)
    (fun p hp ↦ ?_)
    (fun x _ ↦ ?_)
    (fun p _ ↦ ?_)
    (fun x _ ↦ ?_)
  · rw [Fintype.mem_piFinset] at hx
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hx j.1, hx m⟩
  · obtain ⟨hz, hu⟩ := mem_product.mp hp
    rw [Fintype.mem_piFinset] at hz ⊢
    intro i
    by_cases h : i = m
    · subst h; simpa [glueCoord] using hu
    · simpa [glueCoord, h] using hz ⟨i, h⟩
  · funext i
    by_cases h : i = m
    · subst h; simp [glueCoord]
    · simp [glueCoord, h]
  · refine Prod.ext (funext fun j ↦ ?_) (by simp [glueCoord])
    simp [glueCoord, j.2]
  · congr 1; funext i
    by_cases h : i = m
    · subst h; simp [glueCoord]
    · simp [glueCoord, h]

private lemma card_piFinset_split_coord {V : Type*} {k : ℕ} (U : Fin k → Finset V) (m : Fin k) :
    (#(Fintype.piFinset (fun j : {i : Fin k // i ≠ m} ↦ U j.1)) : ℝ) * (#(U m) : ℝ) =
      ∏ i : Fin k, (#(U i) : ℝ) := by
  have h := sum_piFinset_split_coord U m (fun _ ↦ (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [Fintype.card_piFinset U, Nat.cast_prod] at h
  exact h.symm

private lemma abs_step_discrepancy_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ε : ℝ} (U_init : Fin k → Finset V) (W : Finset V) (m : Fin k)
    (hreg : G.IsUniform ε (U_init m) W) :
    |∑ x ∈ Fintype.piFinset U_init, ∑ w ∈ W,
        (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
        ((if G.Adj (x m) w then (1 : ℝ) else 0) - (G.edgeDensity (U_init m) W : ℝ)) *
        (∏ i ∈ Finset.univ.filter (m < ·), (if G.Adj (x i) w then (1 : ℝ) else 0))| ≤
      ε * (∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ) := by
  rw [sum_piFinset_split_coord U_init m]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hinner (z : {i : Fin k // i ≠ m} → V) :
      |∑ u ∈ U_init m, ∑ w ∈ W,
          (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (if G.Adj (glueCoord m z u p.1) (glueCoord m z u p.2) then (1 : ℝ) else 0)) *
          ((if G.Adj (glueCoord m z u m) w then (1 : ℝ) else 0) -
            (G.edgeDensity (U_init m) W : ℝ)) *
          (∏ i ∈ Finset.univ.filter (m < ·),
            (if G.Adj (glueCoord m z u i) w then (1 : ℝ) else 0))| ≤
        ε * (#(U_init m) : ℝ) * (#W : ℝ) := by
    let f : V → ℝ := fun u ↦
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (if G.Adj (glueCoord m z u p.1) (glueCoord m z u p.2) then (1 : ℝ) else 0)
    let g : V → ℝ := fun w ↦
      ∏ j ∈ Finset.univ.filter (fun j : {i : Fin k // i ≠ m} ↦ m < j.1),
        (if G.Adj (z j) w then (1 : ℝ) else 0)
    have hf₀ : ∀ u ∈ U_init m, 0 ≤ f u := fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hf₁ : ∀ u ∈ U_init m, f u ≤ 1 := fun _ _ ↦
      Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num)
    have hg₀ : ∀ w ∈ W, 0 ≤ g w := fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hg₁ : ∀ w ∈ W, g w ≤ 1 := fun _ _ ↦
      Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num)
    have hprod_eq (u w : V) :
        (∏ i ∈ Finset.univ.filter (m < ·),
          (if G.Adj (glueCoord m z u i) w then (1 : ℝ) else 0)) = g w := by
      refine Finset.prod_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).2.ne'⟩)
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j hj ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)
        (fun i hi ↦ ?_)
      have hne : i ≠ m := (mem_filter.mp hi).2.ne'
      simp [glueCoord, hne]
    have heq_sum :
        (∑ u ∈ U_init m, ∑ w ∈ W,
          (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (if G.Adj (glueCoord m z u p.1) (glueCoord m z u p.2) then (1 : ℝ) else 0)) *
          ((if G.Adj (glueCoord m z u m) w then (1 : ℝ) else 0) -
            (G.edgeDensity (U_init m) W : ℝ)) *
          (∏ i ∈ Finset.univ.filter (m < ·),
            (if G.Adj (glueCoord m z u i) w then (1 : ℝ) else 0))) =
        ∑ u ∈ U_init m, ∑ w ∈ W,
          f u * g w * ((if G.Adj u w then (1 : ℝ) else 0) - (G.edgeDensity (U_init m) W : ℝ)) := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hm : glueCoord m z u m = u := dite_eq_left rfl
      rw [hprod_eq u w, hm]
      change f u * ((if G.Adj u w then (1 : ℝ) else 0) - (G.edgeDensity (U_init m) W : ℝ)) * g w =
        f u * g w * ((if G.Adj u w then (1 : ℝ) else 0) - (G.edgeDensity (U_init m) W : ℝ))
      ring
    rw [heq_sum]
    exact hreg.abs_sum_sum_mul_sub_le hf₀ hf₁ hg₀ hg₁
  calc
    (∑ z ∈ Fintype.piFinset (fun j : {i : Fin k // i ≠ m} ↦ U_init j.1),
        |∑ u ∈ U_init m, ∑ w ∈ W,
            (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
              (if G.Adj (glueCoord m z u p.1) (glueCoord m z u p.2) then (1 : ℝ) else 0)) *
            ((if G.Adj (glueCoord m z u m) w then (1 : ℝ) else 0) -
              (G.edgeDensity (U_init m) W : ℝ)) *
            (∏ i ∈ Finset.univ.filter (m < ·),
              (if G.Adj (glueCoord m z u i) w then (1 : ℝ) else 0))|)
      ≤ ∑ _z ∈ Fintype.piFinset (fun j : {i : Fin k // i ≠ m} ↦ U_init j.1),
          (ε * (#(U_init m) : ℝ) * (#W : ℝ)) :=
        Finset.sum_le_sum fun z _ ↦ hinner z
    _ = (#(Fintype.piFinset (fun j : {i : Fin k // i ≠ m} ↦ U_init j.1)) : ℝ) *
          (ε * (#(U_init m) : ℝ) * (#W : ℝ)) := by simp [nsmul_eq_mul]
    _ = ε * ((#(Fintype.piFinset (fun j : {i : Fin k // i ≠ m} ↦ U_init j.1)) : ℝ) *
          (#(U_init m) : ℝ)) * (#W : ℝ) := by ring
    _ = ε * (∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ) := by rw [card_piFinset_split_coord]

private lemma abs_snoc_telescoping_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ε : ℝ} (U_init : Fin k → Finset V) (W : Finset V)
    (hreg_last : ∀ m : Fin k, G.IsUniform ε (U_init m) W) :
    |((partiteCliques G (Fin.snoc U_init W)).card : ℝ) -
        ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) *
          ∏ i : Fin k, (G.edgeDensity (U_init i) W : ℝ)| ≤
      (k : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by
  let d : Fin k → ℝ := fun i ↦ (G.edgeDensity (U_init i) W : ℝ)
  let D_W : ℝ := ∏ i : Fin k, d i
  have hd_nonneg (i : Fin k) : 0 ≤ d i := by
    dsimp only [d]; exact_mod_cast G.edgeDensity_nonneg (U_init i) W
  have hd_le_one (i : Fin k) : d i ≤ 1 := by
    dsimp only [d]; exact_mod_cast G.edgeDensity_le_one (U_init i) W
  have hcard_exp :
      ((partiteCliques G (Fin.snoc U_init W)).card : ℝ) =
        ∑ x ∈ Fintype.piFinset U_init,
          (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
          ∑ w ∈ W, ∏ i : Fin k, (if G.Adj (x i) w then (1 : ℝ) else 0) := by
    rw [card_partiteCliques_snoc G, Nat.cast_sum, sum_partiteCliques_eq_sum_piFinset]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [card_cliqueExtensionsIn_eq_sum]
  let mid : ℝ :=
    ∑ x ∈ Fintype.piFinset U_init,
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
      ∑ _w ∈ W, D_W
  have hmid_eq : mid = ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W := by
    simp only [mid, sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      ← card_partiteCliques_eq_sum_piFinset]
    ring
  change |((partiteCliques G (Fin.snoc U_init W)).card : ℝ) -
      ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W| ≤ _
  rw [← hmid_eq, hcard_exp]
  have htel :
      (∑ x ∈ Fintype.piFinset U_init,
          (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
          ∑ w ∈ W, ∏ i : Fin k, (if G.Adj (x i) w then (1 : ℝ) else 0)) - mid =
        ∑ m : Fin k,
          (∏ i ∈ Finset.univ.filter (· < m), d i) *
          ∑ x ∈ Fintype.piFinset U_init, ∑ w ∈ W,
            (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
              (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
            ((if G.Adj (x m) w then (1 : ℝ) else 0) - d m) *
            (∏ i ∈ Finset.univ.filter (m < ·),
              (if G.Adj (x i) w then (1 : ℝ) else 0)) := by
    simp only [mid, ← Finset.sum_sub_distrib, ← mul_sub]
    have hinner_eq (x : Fin k → V) :
        (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
          ∑ w ∈ W, ((∏ i : Fin k, (if G.Adj (x i) w then (1 : ℝ) else 0)) - D_W) =
        ∑ m : Fin k, ∑ w ∈ W,
          (∏ i ∈ Finset.univ.filter (· < m), d i) *
          ((∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
              (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
            ((if G.Adj (x m) w then (1 : ℝ) else 0) - d m) *
            (∏ i ∈ Finset.univ.filter (m < ·),
              (if G.Adj (x i) w then (1 : ℝ) else 0))) := by
      rw [Finset.mul_sum, ← Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change _ * ((∏ i : Fin k, _) - (∏ i : Fin k, d i)) = _
      rw [prod_sub_prod_fin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ m : Fin k,
        |(∏ i ∈ Finset.univ.filter (· < m), d i) *
          ∑ x ∈ Fintype.piFinset U_init, ∑ w ∈ W,
            (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
              (if G.Adj (x p.1) (x p.2) then (1 : ℝ) else 0)) *
            ((if G.Adj (x m) w then (1 : ℝ) else 0) - d m) *
            (∏ i ∈ Finset.univ.filter (m < ·),
              (if G.Adj (x i) w then (1 : ℝ) else 0))|)
      ≤ ∑ _m : Fin k, (ε * (∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hpref₀ : 0 ≤ ∏ i ∈ Finset.univ.filter (· < m), d i :=
          Finset.prod_nonneg fun i _ ↦ hd_nonneg i
        have hpref₁ : (∏ i ∈ Finset.univ.filter (· < m), d i) ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ hd_nonneg i) (fun i _ ↦ hd_le_one i)
        rw [abs_mul, abs_of_nonneg hpref₀]
        exact (mul_le_of_le_one_left (abs_nonneg _) hpref₁).trans
          (abs_step_discrepancy_le G U_init W m (hreg_last m))
    _ = (k : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Quantitative $K_k$ counting bound under strict pairwise uniformity: for any $k \in \mathbb{N}$
and any (not necessarily distinct or disjoint) family $U : \mathrm{Fin}\,k \to \mathrm{Finset}\,V$
such that $(U_i, U_{i'})$ is strictly $\varepsilon$-uniform (`SimpleGraph.IsUniform`) whenever
$i < i'$, the number of labeled $k$-cliques in $G$ with $i$-th vertex in $U_i$ differs from
$\bigl(\prod_{i < i'} d(U_i, U_{i'})\bigr) \prod_{i=1}^k |U_i|$ by at most
$\binom{k}{2} \varepsilon \prod_{i=1}^k |U_i|$. -/
theorem abs_card_partiteCliques_sub_le_of_isUniform {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {ε : ℝ} (U : Fin k → Finset V)
    (hreg : ∀ i i' : Fin k, i < i' → G.IsUniform ε (U i) (U i')) :
    |((partiteCliques G U).card : ℝ) -
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (G.edgeDensity (U p.1) (U p.2) : ℝ)) * ∏ i : Fin k, (#(U i) : ℝ)| ≤
      (k.choose 2 : ℝ) * ε * ∏ i : Fin k, (#(U i) : ℝ) := by
  induction k with
  | zero => simp [card_partiteCliques_zero G U]
  | succ k ih =>
    let U_init : Fin k → Finset V := fun i ↦ U i.castSucc
    let W : Finset V := U (Fin.last k)
    have hsnoc : Fin.snoc U_init W = U := by
      funext i; exact Fin.lastCases (by simp [W]) (fun _ ↦ by simp [U_init]) i
    rcases eq_or_ne k 0 with rfl | hk0
    · have hcard1 : ((partiteCliques G U).card : ℝ) = (#(U 0) : ℝ) := by
        rw [← hsnoc, card_partiteCliques_snoc G]
        have hzero : partiteCliques G U_init = {Fin.elim0} := by
          ext x
          simp only [mem_partiteCliques, mem_singleton]
          exact ⟨fun _ ↦ Subsingleton.elim _ _,
            fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
        have hext0 : cliqueExtensionsIn G Fin.elim0 W = W := by
          ext w; simp [mem_cliqueExtensionsIn]
        rw [hzero, Finset.sum_singleton, hext0]
        rfl
      have hfilt0 : Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2) = ∅ := by
        ext ⟨a, b⟩; simp [Subsingleton.elim a b]
      simp [hcard1, hfilt0]
    have hε_pos : 0 < ε :=
      (hreg ⟨0, Nat.zero_lt_succ _⟩ (Fin.last k)
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero hk0))).pos
    have hreg_init : ∀ i i' : Fin k, i < i' → G.IsUniform ε (U_init i) (U_init i') :=
      fun i i' hii' ↦ hreg i.castSucc i'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hii')
    have hreg_last : ∀ m : Fin k, G.IsUniform ε (U_init m) W :=
      fun m ↦ hreg m.castSucc (Fin.last k) (Fin.castSucc_lt_last m)
    let D_init : ℝ :=
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (G.edgeDensity (U_init p.1) (U_init p.2) : ℝ)
    let D_W : ℝ := ∏ i : Fin k, (G.edgeDensity (U_init i) W : ℝ)
    have hDW_nonneg : 0 ≤ D_W :=
      Finset.prod_nonneg fun i _ ↦ by exact_mod_cast G.edgeDensity_nonneg (U_init i) W
    have hDW_le_one : D_W ≤ 1 :=
      Finset.prod_le_one₀
        (fun i _ ↦ by exact_mod_cast G.edgeDensity_nonneg (U_init i) W)
        (fun i _ ↦ by exact_mod_cast G.edgeDensity_le_one (U_init i) W)
    have hdiff₁ :
        |((partiteCliques G U).card : ℝ) -
            ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W| ≤
          (k : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by
      rw [← hsnoc]
      exact abs_snoc_telescoping_le G U_init W hreg_last
    have hdiff₂ :
        |((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W -
            (D_init * D_W) * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ))| ≤
          (k.choose 2 : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by
      have hrew :
          ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W -
              (D_init * D_W) * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) =
            (D_W * (#W : ℝ)) *
              (((partiteCliques G U_init).card : ℝ) -
                D_init * ∏ i : Fin k, (#(U_init i) : ℝ)) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hDW_nonneg (Nat.cast_nonneg _))]
      have hih := ih U_init hreg_init
      have hih_nonneg : 0 ≤ (k.choose 2 : ℝ) * ε * ∏ i : Fin k, (#(U_init i) : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε_pos.le)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      calc
        (D_W * (#W : ℝ)) *
            |((partiteCliques G U_init).card : ℝ) -
              D_init * ∏ i : Fin k, (#(U_init i) : ℝ)|
          ≤ (1 * (#W : ℝ)) *
              ((k.choose 2 : ℝ) * ε * ∏ i : Fin k, (#(U_init i) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hDW_le_one (Nat.cast_nonneg _)) hih
              (abs_nonneg _) (by positivity)
        _ = (k.choose 2 : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by ring
    have hprod_dens :
        (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
          (G.edgeDensity (U p.1) (U p.2) : ℝ)) = D_init * D_W := by
      rw [prod_filter_lt_succ]
    have hprod_card :
        (∏ i : Fin (k + 1), (#(U i) : ℝ)) = (∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ) :=
      Fin.prod_univ_castSucc fun i ↦ (#(U i) : ℝ)
    have hchoose : ((k + 1).choose 2 : ℝ) = (k.choose 2 : ℝ) + (k : ℝ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    rw [hprod_dens, hprod_card, hchoose]
    calc
      |((partiteCliques G U).card : ℝ) -
          (D_init * D_W) * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ))|
        = |(((partiteCliques G U).card : ℝ) -
              ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W) +
            (((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W -
              (D_init * D_W) * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)))| := by ring_nf
      _ ≤ |((partiteCliques G U).card : ℝ) -
              ((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W| +
            |((partiteCliques G U_init).card : ℝ) * (#W : ℝ) * D_W -
              (D_init * D_W) * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ))| :=
          abs_add_le _ _
      _ ≤ (k : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) +
            (k.choose 2 : ℝ) * ε * ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) :=
          add_le_add hdiff₁ hdiff₂
      _ = ((k.choose 2 : ℝ) + (k : ℝ)) * ε *
            ((∏ i : Fin k, (#(U_init i) : ℝ)) * (#W : ℝ)) := by ring

/-- Quantitative $K_k$ counting bound under non-strict pairwise $\eta$-regularity: for any
$k \in \mathbb{N}$ and any (not necessarily distinct or disjoint) family
$U : \mathrm{Fin}\,k \to \mathrm{Finset}\,V$ such that $(U_i, U_{i'})$ is $\eta$-regular
(`Papers.arxiv_1808_03157.IsEpsRegular`) whenever $i < i'$, the number of labeled $k$-cliques in $G$
with
$i$-th vertex in $U_i$ differs from $\bigl(\prod_{i < i'} d(U_i, U_{i'})\bigr) \prod_{i=1}^k |U_i|$
by at most $\binom{k}{2} \eta \prod_{i=1}^k |U_i|$. -/
theorem abs_card_partiteCliques_sub_le_of_isEpsRegular {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {η : ℝ} (U : Fin k → Finset V)
    (hreg : ∀ i i' : Fin k, i < i' → IsEpsRegular G η (U i) (U i')) :
    |((partiteCliques G U).card : ℝ) -
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (G.edgeDensity (U p.1) (U p.2) : ℝ)) * ∏ i : Fin k, (#(U i) : ℝ)| ≤
      (k.choose 2 : ℝ) * η * ∏ i : Fin k, (#(U i) : ℝ) := by
  let K : ℝ := (k.choose 2 : ℝ) * ∏ i : Fin k, (#(U i) : ℝ)
  have hK : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · have hunif : ∀ i i' : Fin k, i < i' → G.IsUniform (η + 1) (U i) (U i') :=
      fun i i' hii' ↦ (hreg i i' hii').isUniform_of_lt (by linarith)
    have hb := abs_card_partiteCliques_sub_le_of_isUniform G U hunif
    have hrew : (k.choose 2 : ℝ) * (η + 1) * ∏ i : Fin k, (#(U i) : ℝ) = (η + 1) * K := by
      dsimp [K]; ring
    have hrew2 : (k.choose 2 : ℝ) * η * ∏ i : Fin k, (#(U i) : ℝ) = η * K := by
      dsimp [K]; ring
    rw [hrew, ← hK0, mul_zero] at hb
    rw [hrew2, ← hK0, mul_zero]
    linarith
  · let ε' : ℝ := γ / K
    have hε' : 0 < ε' := div_pos hγ hKpos
    have hunif : ∀ i i' : Fin k, i < i' → G.IsUniform (η + ε') (U i) (U i') :=
      fun i i' hii' ↦ (hreg i i' hii').isUniform_of_lt (lt_add_of_pos_right η hε')
    have hb := abs_card_partiteCliques_sub_le_of_isUniform G U hunif
    have hrew :
        (k.choose 2 : ℝ) * (η + ε') * ∏ i : Fin k, (#(U i) : ℝ) =
          (k.choose 2 : ℝ) * η * (∏ i : Fin k, (#(U i) : ℝ)) + γ := by
      have hε'K : ε' * K = γ := div_mul_cancel₀ γ hKpos.ne'
      calc
        (k.choose 2 : ℝ) * (η + ε') * ∏ i : Fin k, (#(U i) : ℝ)
          = (k.choose 2 : ℝ) * η * (∏ i : Fin k, (#(U i) : ℝ)) + ε' * K := by dsimp [K]; ring
        _ = (k.choose 2 : ℝ) * η * (∏ i : Fin k, (#(U i) : ℝ)) + γ := by rw [hε'K]
    rwa [hrew] at hb

/-- Partite $K_k$ counting lemma: for every $\delta > 0$ and $k \in \mathbb{N}$, there exists
$\eta > 0$ such that for any graph $G$ and any (not necessarily distinct) vertex subsets
$U_1, \dots, U_k$ with $(U_i, U_{i'})$ $\eta$-regular for all $1 \le i < i' \le k$, the number of
labeled copies of $K_k$ with $i$-th vertex in $U_i$ lies within $\pm \delta \prod_{i=1}^k |U_i|$ of
$\bigl(\prod_{i < i'} d(U_i, U_{i'})\bigr) \prod_{i=1}^k |U_i|$. -/
theorem exists_eta_abs_card_partiteCliques_sub_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ η > 0, ∀ {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : Fin k → Finset V),
      (∀ i i' : Fin k, i < i' → IsEpsRegular G η (U i) (U i')) →
      |((partiteCliques G U).card : ℝ) -
        (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (G.edgeDensity (U p.1) (U p.2) : ℝ)) * ∏ i : Fin k, (#(U i) : ℝ)| ≤
        δ * ∏ i : Fin k, (#(U i) : ℝ) := by
  let η : ℝ := δ / ((k.choose 2 : ℝ) + 1)
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun {V} G _ U hreg ↦
    (abs_card_partiteCliques_sub_le_of_isEpsRegular G U hreg).trans ?_⟩
  have hcoef : (k.choose 2 : ℝ) * η ≤ δ := by
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  exact mul_le_mul_of_nonneg_right hcoef (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

end CountingLemma

/-! ### 2. Repaired `K_{k+1}` Extension Lemmas (Indexed and Pairwise-Disjoint Union Forms) -/

section ExtensionCountingLemma

private lemma nonempty_of_two_le_of_edgeDensity_ge {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k) (U : Fin k → Finset V)
    (hd : ∀ i i' : Fin k, i < i' → δ ≤ (G.edgeDensity (U i) (U i') : ℝ)) (i : Fin k) :
    (U i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · let i' : Fin k := ⟨1, by omega⟩
    have hle := hd i i' (Fin.lt_def.mpr (by simp [i', hi0]))
    rw [h, edgeDensity_empty_left] at hle
    norm_num at hle
    linarith
  · let i₀ : Fin k := ⟨0, by omega⟩
    have hle := hd i₀ i (Fin.lt_def.mpr hipos)
    rw [h, edgeDensity_empty_right] at hle
    norm_num at hle
    linarith

private lemma sum_cliqueExtensionsIn_snoc_ge {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {δ' η₁ : ℝ} (U : Fin k → Finset V) (Wj : Finset V)
    (hcount₁ : ∀ (U' : Fin (k + 1) → Finset V),
      (∀ a b : Fin (k + 1), a < b → IsEpsRegular G η₁ (U' a) (U' b)) →
      |((partiteCliques G U').card : ℝ) -
        (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
          (G.edgeDensity (U' p.1) (U' p.2) : ℝ)) * ∏ a : Fin (k + 1), (#(U' a) : ℝ)| ≤
        δ' * ∏ a : Fin (k + 1), (#(U' a) : ℝ))
    (hregU : ∀ i i' : Fin k, i < i' → IsEpsRegular G η₁ (U i) (U i'))
    (hregW : ∀ i : Fin k, IsEpsRegular G η₁ (U i) Wj) :
    (((∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (G.edgeDensity (U p.1) (U p.2) : ℝ)) *
        (∏ i : Fin k, (G.edgeDensity (U i) Wj : ℝ)) - δ') *
      (#Wj : ℝ) * ∏ i : Fin k, (#(U i) : ℝ)) ≤
      ∑ x ∈ partiteCliques G U, (#(cliqueExtensionsIn G x Wj) : ℝ) := by
  let U' : Fin (k + 1) → Finset V := Fin.snoc U Wj
  have hregU' : ∀ a b : Fin (k + 1), a < b → IsEpsRegular G η₁ (U' a) (U' b) := by
    intro a b
    refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
    · intro hab
      exact False.elim (not_lt_of_ge (Fin.le_last b) hab)
    · refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
      · intro _
        dsimp only [U']
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hregW a₀
      · intro hab
        dsimp only [U']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hregU a₀ b₀ (Fin.castSucc_lt_castSucc_iff.mp hab)
  have hcountU' := hcount₁ U' hregU'
  have hcardU' :
      ((partiteCliques G U').card : ℝ) =
        ∑ x ∈ partiteCliques G U, (#(cliqueExtensionsIn G x Wj) : ℝ) := by
    dsimp only [U']; rw [card_partiteCliques_snoc G, Nat.cast_sum]
  have hprod_cardU' :
      (∏ a : Fin (k + 1), (#(U' a) : ℝ)) = (∏ i : Fin k, (#(U i) : ℝ)) * (#Wj : ℝ) := by
    rw [Fin.prod_univ_castSucc]; simp only [U', Fin.snoc_castSucc, Fin.snoc_last]
  have hprod_densU' :
      (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
        (G.edgeDensity (U' p.1) (U' p.2) : ℝ)) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (G.edgeDensity (U p.1) (U p.2) : ℝ)) *
      ∏ i : Fin k, (G.edgeDensity (U i) Wj : ℝ) := by
    rw [prod_filter_lt_succ]; simp only [U', Fin.snoc_castSucc, Fin.snoc_last]
  rw [hcardU', hprod_densU', hprod_cardU'] at hcountU'
  have hlow := (abs_sub_le_iff.mp hcountU').2
  linarith [show
    ((∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (G.edgeDensity (U p.1) (U p.2) : ℝ)) *
        (∏ i : Fin k, (G.edgeDensity (U i) Wj : ℝ))) *
      ((∏ i : Fin k, (#(U i) : ℝ)) * (#Wj : ℝ)) -
      δ' * ((∏ i : Fin k, (#(U i) : ℝ)) * (#Wj : ℝ)) =
    (((∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
          (G.edgeDensity (U p.1) (U p.2) : ℝ)) *
        (∏ i : Fin k, (G.edgeDensity (U i) Wj : ℝ)) - δ') *
      (#Wj : ℝ) * ∏ i : Fin k, (#(U i) : ℝ)) by ring]

/-- Indexed $K_{k+1}$ extension counting lemma (repaired Form B without disjointness on $W$): for
every $\delta > 0$ and $k \in \mathbb{N}$, there exists $\eta > 0$ such that for any graph $G$, any
nonempty vertex subsets $U_1, \dots, U_k$, and any (not necessarily distinct or disjoint) extension
subsets $W_1, \dots, W_\ell$, if $(U_i, U_{i'})$ is $\eta$-regular of density at least $\delta$ for
all $1 \le i < i' \le k$ and $(U_i, W_j)$ is $\eta$-regular for all $i$ and $j$, then there exists
$x \in G.\mathrm{partiteCliques}\,U$ whose indexed extension counts satisfy
$\sum_{j=1}^\ell (\prod_{i=1}^k d(U_i, W_j) - \delta) |W_j| \le
\sum_{j=1}^\ell |\mathrm{cliqueExtensionsIn}(x, W_j)|$. -/
theorem exists_eta_exists_partiteClique_sum_extensions_ge {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ η > 0, ∀ {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
      {ℓ : ℕ} (U : Fin k → Finset V) (W : Fin ℓ → Finset V),
      (∀ i : Fin k, (U i).Nonempty) →
      (∀ i i' : Fin k, i < i' → IsEpsRegular G η (U i) (U i')) →
      (∀ (i : Fin k) (j : Fin ℓ), IsEpsRegular G η (U i) (W j)) →
      (∀ i i' : Fin k, i < i' → δ ≤ (G.edgeDensity (U i) (U i') : ℝ)) →
      ∃ x ∈ partiteCliques G U,
        (∑ j : Fin ℓ,
          ((∏ i : Fin k, (G.edgeDensity (U i) (W j) : ℝ)) - δ) * (#(W j) : ℝ)) ≤
          ∑ j : Fin ℓ, (#(cliqueExtensionsIn G x (W j)) : ℝ) := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · refine ⟨1, zero_lt_one, ?_⟩
    intro V G _ ℓ U W hUne _ _ hd
    rcases k with _ | _ | k
    · refine ⟨Fin.elim0, mem_partiteCliques.mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
        Finset.sum_le_sum fun j _ ↦ ?_⟩
      have hle0 : ((∏ i : Fin 0, (G.edgeDensity (U i) (W j) : ℝ)) - δ) * (#(W j) : ℝ) ≤ 0 := by
        simp only [univ_eq_empty, prod_empty]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      exact hle0.trans (Nat.cast_nonneg _)
    · obtain ⟨v₀, hv₀⟩ := hUne 0
      have hx : (fun _ : Fin 1 ↦ v₀) ∈ partiteCliques G U :=
        mem_partiteCliques.mpr
          ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hv₀,
            fun i i' hij ↦ False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero i').symm))⟩
      refine ⟨fun _ ↦ v₀, hx, Finset.sum_le_sum fun j _ ↦ ?_⟩
      have hd_le : (∏ i : Fin 1, (G.edgeDensity (U i) (W j) : ℝ)) ≤ 1 := by
        rw [Fin.prod_univ_one]
        exact_mod_cast G.edgeDensity_le_one (U 0) (W j)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
        (Nat.cast_nonneg _)
    · have h01 : δ ≤ (G.edgeDensity (U 0) (U 1) : ℝ) :=
        hd 0 1 (Fin.lt_def.mpr Nat.zero_lt_one)
      have hle1 : (G.edgeDensity (U 0) (U 1) : ℝ) ≤ 1 := by
        exact_mod_cast G.edgeDensity_le_one (U 0) (U 1)
      linarith
  · let δ' : ℝ := δ ^ (k.choose 2 + 1) / 2
    have hδ' : 0 < δ' := by positivity
    obtain ⟨η₀, hη₀, hcount₀⟩ := exists_eta_abs_card_partiteCliques_sub_le hδ' k
    obtain ⟨η₁, hη₁, hcount₁⟩ := exists_eta_abs_card_partiteCliques_sub_le hδ' (k + 1)
    refine ⟨min η₀ η₁, lt_min hη₀ hη₁, ?_⟩
    intro V G _ ℓ U W hUne hregU hregW hd
    let Q : ℝ := ∏ i : Fin k, (#(U i) : ℝ)
    let P : ℝ :=
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (G.edgeDensity (U p.1) (U p.2) : ℝ)
    let A : Fin ℓ → ℝ := fun j ↦ ∏ i : Fin k, (G.edgeDensity (U i) (W j) : ℝ)
    have hQ_pos : 0 < Q :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hUne i).card_pos
    have hP_ge : δ ^ k.choose 2 ≤ P := by
      have hpow : δ ^ k.choose 2 =
          ∏ _p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), δ := by
        rw [Finset.prod_const, card_filter_lt]
      rw [hpow]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun p hp ↦ hd p.1 p.2 (mem_filter.mp hp).2
    have hA_le_one (j : Fin ℓ) : A j ≤ 1 :=
      Finset.prod_le_one₀
        (fun i _ ↦ by exact_mod_cast G.edgeDensity_nonneg (U i) (W j))
        (fun i _ ↦ by exact_mod_cast G.edgeDensity_le_one (U i) (W j))
    have hδ'_lt_P : δ' < P := by
      have hpow_pos : 0 < δ ^ k.choose 2 := by positivity
      have hpow_le : δ ^ (k.choose 2 + 1) ≤ δ ^ k.choose 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right hpow_pos.le hδ1
      have hlt_half : δ' < δ ^ k.choose 2 := by dsimp [δ']; linarith
      exact hlt_half.trans_le hP_ge
    have hcountU :=
      hcount₀ G U fun i i' hii' ↦ (hregU i i' hii').mono (min_le_left _ _)
    have hclq_upper : ((partiteCliques G U).card : ℝ) ≤ (P + δ') * Q := by
      have h := (abs_sub_le_iff.mp hcountU).1; dsimp [P, Q]; linarith
    have hclq_lower : (P - δ') * Q ≤ ((partiteCliques G U).card : ℝ) := by
      have h := (abs_sub_le_iff.mp hcountU).2; dsimp [P, Q]; linarith
    have hclq_ne : (partiteCliques G U).Nonempty :=
      Finset.card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <|
        (mul_pos (sub_pos.mpr hδ'_lt_P) hQ_pos).trans_le hclq_lower
    have hext_lower (j : Fin ℓ) :
        (P * A j - δ') * (#(W j) : ℝ) * Q ≤
          ∑ x ∈ partiteCliques G U, (#(cliqueExtensionsIn G x (W j)) : ℝ) :=
      sum_cliqueExtensionsIn_snoc_ge G U (W j) (hcount₁ G)
        (fun i i' hii' ↦ (hregU i i' hii').mono (min_le_right _ _))
        (fun i ↦ (hregW i j).mono (min_le_right _ _))
    let target : ℝ := ∑ j : Fin ℓ, (A j - δ) * (#(W j) : ℝ)
    rcases le_or_gt target 0 with htarget0 | htarget_pos
    · obtain ⟨x, hx⟩ := hclq_ne
      exact ⟨x, hx, htarget0.trans (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)⟩
    · have hpt (j : Fin ℓ) :
          (P + δ') * (A j - δ) * ((#(W j) : ℝ) * Q) ≤
            (P * A j - δ') * (#(W j) : ℝ) * Q := by
        have h2δ' : 2 * δ' ≤ P * δ := by
          have h1 : 2 * δ' = δ ^ k.choose 2 * δ := by dsimp [δ']; rw [pow_succ]; ring
          rw [h1]; exact mul_le_mul_of_nonneg_right hP_ge hδ.le
        have h1Aj : 0 ≤ δ' * (1 - A j) :=
          mul_nonneg hδ'.le (sub_nonneg.mpr (hA_le_one j))
        have hδδ' : 0 ≤ δ * δ' := by positivity
        have hcoef : (P + δ') * (A j - δ) ≤ P * A j - δ' := by
          linarith [show (P * A j - δ') - (P + δ') * (A j - δ) =
            (P * δ - 2 * δ') + δ' * (1 - A j) + δ * δ' by ring]
        calc
          (P + δ') * (A j - δ) * ((#(W j) : ℝ) * Q)
            ≤ (P * A j - δ') * ((#(W j) : ℝ) * Q) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (P * A j - δ') * (#(W j) : ℝ) * Q := by ring
      have hsum_ge :
          (∑ _x ∈ partiteCliques G U, target) ≤
            ∑ x ∈ partiteCliques G U, ∑ j : Fin ℓ, (#(cliqueExtensionsIn G x (W j)) : ℝ) := by
        calc
          (∑ _x ∈ partiteCliques G U, target)
            = ((partiteCliques G U).card : ℝ) * target := by simp [nsmul_eq_mul]
          _ ≤ ((P + δ') * Q) * target :=
                mul_le_mul_of_nonneg_right hclq_upper htarget_pos.le
          _ = ∑ j : Fin ℓ, (P + δ') * (A j - δ) * ((#(W j) : ℝ) * Q) := by
                dsimp [target]; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ j : Fin ℓ, (P * A j - δ') * (#(W j) : ℝ) * Q :=
                Finset.sum_le_sum fun j _ ↦ hpt j
          _ ≤ ∑ j : Fin ℓ,
                ∑ x ∈ partiteCliques G U, (#(cliqueExtensionsIn G x (W j)) : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ hext_lower j
          _ = ∑ x ∈ partiteCliques G U,
                ∑ j : Fin ℓ, (#(cliqueExtensionsIn G x (W j)) : ℝ) := Finset.sum_comm
      by_contra! hlt
      exact (Finset.sum_lt_sum_of_nonempty hclq_ne hlt).not_ge hsum_ge

/-- Indexed $K_{k+1}$ extension counting lemma for $k \ge 2$: since $d(U_i, U_{i'}) \ge \delta > 0$
for all $1 \le i < i' \le k$ forces every $U_i$ to be nonempty whenever $k \ge 2$, no explicit
nonemptiness hypothesis on $U_i$ is needed. -/
theorem exists_eta_exists_partiteClique_sum_extensions_ge_of_two_le {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ η > 0, ∀ {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
      {ℓ : ℕ} (U : Fin k → Finset V) (W : Fin ℓ → Finset V),
      (∀ i i' : Fin k, i < i' → IsEpsRegular G η (U i) (U i')) →
      (∀ (i : Fin k) (j : Fin ℓ), IsEpsRegular G η (U i) (W j)) →
      (∀ i i' : Fin k, i < i' → δ ≤ (G.edgeDensity (U i) (U i') : ℝ)) →
      ∃ x ∈ partiteCliques G U,
        (∑ j : Fin ℓ,
          ((∏ i : Fin k, (G.edgeDensity (U i) (W j) : ℝ)) - δ) * (#(W j) : ℝ)) ≤
          ∑ j : Fin ℓ, (#(cliqueExtensionsIn G x (W j)) : ℝ) := by
  obtain ⟨η, hη, hB⟩ := exists_eta_exists_partiteClique_sum_extensions_ge hδ k
  exact ⟨η, hη, fun {V} G _ {ℓ} U W hregU hregW hd ↦
    hB G U W (nonempty_of_two_le_of_edgeDensity_ge G hδ hk U hd) hregU hregW hd⟩

/-- Pairwise-disjoint union $K_{k+1}$ extension counting lemma (repaired Form A): for every
$\delta > 0$ and $k \in \mathbb{N}$, there exists $\eta > 0$ such that for any graph $G$, any
nonempty (not necessarily distinct or disjoint) spine subsets $U_1, \dots, U_k$, and any pairwise
disjoint extension subsets $W_1, \dots, W_\ell$, if $(U_i, U_{i'})$ is $\eta$-regular of density at
least $\delta$ for all $1 \le i < i' \le k$ and $(U_i, W_j)$ is $\eta$-regular for all $i$ and $j$,
then some $x \in G.\mathrm{partiteCliques}\,U$ has at least
$\sum_{j=1}^\ell (\prod_{i=1}^k d(U_i, W_j) - \delta) |W_j|$ extensions in $\bigcup_{j=1}^\ell W_j$.
-/
theorem exists_eta_exists_partiteClique_extensions_biUnion_ge {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ η > 0, ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {ℓ : ℕ} (U : Fin k → Finset V) (W : Fin ℓ → Finset V),
      (∀ i : Fin k, (U i).Nonempty) →
      Pairwise (fun j₁ j₂ : Fin ℓ ↦ Disjoint (W j₁) (W j₂)) →
      (∀ i i' : Fin k, i < i' → IsEpsRegular G η (U i) (U i')) →
      (∀ (i : Fin k) (j : Fin ℓ), IsEpsRegular G η (U i) (W j)) →
      (∀ i i' : Fin k, i < i' → δ ≤ (G.edgeDensity (U i) (U i') : ℝ)) →
      ∃ x ∈ partiteCliques G U,
        (∑ j : Fin ℓ,
          ((∏ i : Fin k, (G.edgeDensity (U i) (W j) : ℝ)) - δ) * (#(W j) : ℝ)) ≤
          (#(cliqueExtensionsIn G x (Finset.univ.biUnion W)) : ℝ) := by
  obtain ⟨η, hη, hB⟩ := exists_eta_exists_partiteClique_sum_extensions_ge hδ k
  refine ⟨η, hη, ?_⟩
  intro V _ G _ ℓ U W hUne hDisj hregU hregW hd
  obtain ⟨x, hx, hsum⟩ := hB G U W hUne hregU hregW hd
  refine ⟨x, hx, ?_⟩
  rw [card_cliqueExtensionsIn_biUnion_of_pairwiseDisjoint G x hDisj, Nat.cast_sum]
  exact hsum

/-- Pairwise-disjoint union $K_{k+1}$ extension counting lemma for $k \ge 2$: for $k \ge 2$ and
$\delta > 0$, the pairwise density lower bound $d(U_i, U_{i'}) \ge \delta$ automatically ensures
that every $U_i$ is nonempty, so no explicit nonemptiness hypothesis on $U_i$ is required. -/
theorem exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ η > 0, ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {ℓ : ℕ} (U : Fin k → Finset V) (W : Fin ℓ → Finset V),
      Pairwise (fun j₁ j₂ : Fin ℓ ↦ Disjoint (W j₁) (W j₂)) →
      (∀ i i' : Fin k, i < i' → IsEpsRegular G η (U i) (U i')) →
      (∀ (i : Fin k) (j : Fin ℓ), IsEpsRegular G η (U i) (W j)) →
      (∀ i i' : Fin k, i < i' → δ ≤ (G.edgeDensity (U i) (U i') : ℝ)) →
      ∃ x ∈ partiteCliques G U,
        (∑ j : Fin ℓ,
          ((∏ i : Fin k, (G.edgeDensity (U i) (W j) : ℝ)) - δ) * (#(W j) : ℝ)) ≤
          (#(cliqueExtensionsIn G x (Finset.univ.biUnion W)) : ℝ) := by
  obtain ⟨η, hη, hA⟩ := exists_eta_exists_partiteClique_extensions_biUnion_ge hδ k
  exact ⟨η, hη, fun {V} _ G _ {ℓ} U W hDisj hregU hregW hd ↦
    hA G U W (nonempty_of_two_le_of_edgeDensity_ge G hδ hk U hd) hDisj hregU hregW hd⟩

end ExtensionCountingLemma

/-! ### 3. Counterexample to Set-Union Extension Counting Without Disjointness on `W` -/

section Counterexample

private def equipartitePart (c : Fin 3) : Finset (Fin 3 × Fin 10) :=
  Finset.univ.map ⟨fun x : Fin 10 ↦ (c, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private lemma mem_equipartitePart {c : Fin 3} {v : Fin 3 × Fin 10} :
    v ∈ equipartitePart c ↔ v.1 = c := by
  simp only [equipartitePart, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨_, hx⟩ ↦ hx ▸ rfl, fun hv ↦ ⟨v.2, Prod.ext hv.symm rfl⟩⟩

private lemma card_equipartitePart (c : Fin 3) : #(equipartitePart c) = 10 := by
  simp [equipartitePart]

private lemma nonempty_equipartitePart (c : Fin 3) : (equipartitePart c).Nonempty := by
  rw [← Finset.card_pos, card_equipartitePart]; omega

private lemma disjoint_equipartitePart {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) :
    Disjoint (equipartitePart c₁) (equipartitePart c₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hc ((mem_equipartitePart.mp hv₁).symm.trans (mem_equipartitePart.mp hv₂))

private lemma edgeDensity_subset_equipartitePart_eq_one {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂)
    {A B : Finset (Fin 3 × Fin 10)} (hA : A ⊆ equipartitePart c₁) (hB : B ⊆ equipartitePart c₂)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (completeEquipartiteGraph 3 10).edgeDensity A B = 1 := by
  have hinter : (completeEquipartiteGraph 3 10).interedges A B = A ×ˢ B := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mem_interedges_iff, mem_product, completeEquipartiteGraph_adj]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, by
      rw [mem_equipartitePart.mp (hA ha), mem_equipartitePart.mp (hB hb)]
      exact hc⟩⟩
  have hAB_pos : (0 : ℚ) < (#A : ℚ) * (#B : ℚ) :=
    mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
  rw [SimpleGraph.edgeDensity_def, hinter, Finset.card_product, Nat.cast_mul,
    div_self hAB_pos.ne']

private lemma isEpsRegular_equipartitePart {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) {η : ℝ} (hη : 0 < η) :
    IsEpsRegular (completeEquipartiteGraph 3 10) η (equipartitePart c₁) (equipartitePart c₂) := by
  rw [isEpsRegular_iff]
  intro A hA B hB hAcard hBcard
  have hAne : A.Nonempty := by
    refine Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp ?_)
    have hpos : (0 : ℝ) < η * (#(equipartitePart c₁) : ℝ) := by
      rw [card_equipartitePart]; positivity
    exact hpos.trans_le hAcard
  have hBne : B.Nonempty := by
    refine Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp ?_)
    have hpos : (0 : ℝ) < η * (#(equipartitePart c₂) : ℝ) := by
      rw [card_equipartitePart]; positivity
    exact hpos.trans_le hBcard
  rw [edgeDensity_subset_equipartitePart_eq_one hc hA hB hAne hBne,
    edgeDensity_subset_equipartitePart_eq_one hc Subset.rfl Subset.rfl
      (nonempty_equipartitePart c₁) (nonempty_equipartitePart c₂)]
  simpa using hη.le

/-- Concrete sharpness counterexample on $K_{10, 10, 10}$ (`completeEquipartiteGraph 3 10`) when the
extension sets $W_0, W_1$ repeat: taking $U_0, U_1$ to be the first two parts of size $10$ and
$W_0 = W_1$ to be the third part of size $10$, we have $\delta = 1 / 4 > 0$ and for every
$\eta > 0$:
1. $U_0, U_1, W_0, W_1$ are nonempty (each of cardinality $10$),
2. $(U_i, U_{i'})$ is $\eta$-regular of density $1 \ge 1 / 4$ for $i < i'$,
3. $(U_i, W_j)$ is $\eta$-regular of density $1$ for all $i, j \in \{0, 1\}$,
4. yet no $x \in G.\mathrm{partiteCliques}\,U$ has at least
   $\sum_{j=0}^1 (\prod_{i=0}^1 d(U_i, W_j) - 1 / 4) |W_j| = 15$ extensions in
   $W_0 \cup W_1$ (since $|W_0 \cup W_1| = 10$). -/
theorem completeEquipartiteGraph_three_ten_extensions_counterexample :
    let G := completeEquipartiteGraph 3 10
    let U : Fin 2 → Finset (Fin 3 × Fin 10) := fun i ↦
      if i = 0 then Finset.univ.map ⟨fun x ↦ (0, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      else Finset.univ.map ⟨fun x ↦ (1, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let W : Fin 2 → Finset (Fin 3 × Fin 10) := fun _ ↦
      Finset.univ.map ⟨fun x ↦ (2, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    (0 : ℝ) < 1 / 4 ∧
      ∀ {η : ℝ}, 0 < η →
        ((U 0).Nonempty ∧ (U 1).Nonempty ∧ (W 0).Nonempty ∧ (W 1).Nonempty) ∧
        (∀ i i' : Fin 2, i < i' →
          IsEpsRegular G η (U i) (U i') ∧ (1 / 4 : ℝ) ≤ (G.edgeDensity (U i) (U i') : ℝ)) ∧
        (∀ (i : Fin 2) (j : Fin 2), IsEpsRegular G η (U i) (W j)) ∧
        ¬ ∃ x ∈ partiteCliques G U,
          (∑ j : Fin 2,
            ((∏ i : Fin 2, (G.edgeDensity (U i) (W j) : ℝ)) - 1 / 4) * (#(W j) : ℝ)) ≤
            (#(cliqueExtensionsIn G x (Finset.univ.biUnion W)) : ℝ) := by
  dsimp only
  let G := completeEquipartiteGraph 3 10
  let U : Fin 2 → Finset (Fin 3 × Fin 10) := fun i ↦
    if i = 0 then equipartitePart 0 else equipartitePart 1
  let W : Fin 2 → Finset (Fin 3 × Fin 10) := fun _ ↦ equipartitePart 2
  refine ⟨by norm_num, fun {η} hη ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨nonempty_equipartitePart 0, nonempty_equipartitePart 1,
      nonempty_equipartitePart 2, nonempty_equipartitePart 2⟩
  · intro i i' hii'
    have hi0 : i = 0 := by omega
    have hi1 : i' = 1 := by omega
    subst hi0 hi1
    change IsEpsRegular G η (equipartitePart 0) (equipartitePart 1) ∧
      (1 / 4 : ℝ) ≤ (G.edgeDensity (equipartitePart 0) (equipartitePart 1) : ℝ)
    refine ⟨isEpsRegular_equipartitePart (by decide) hη, ?_⟩
    rw [edgeDensity_subset_equipartitePart_eq_one (c₁ := 0) (c₂ := 1) (by decide)
      Subset.rfl Subset.rfl (nonempty_equipartitePart 0) (nonempty_equipartitePart 1)]
    norm_num
  · intro i _
    fin_cases i
    · exact isEpsRegular_equipartitePart (c₁ := 0) (c₂ := 2) (by decide) hη
    · exact isEpsRegular_equipartitePart (c₁ := 1) (c₂ := 2) (by decide) hη
  · rintro ⟨x, -, hle⟩
    change (∑ j : Fin 2, ((∏ i : Fin 2, (G.edgeDensity (U i) (W j) : ℝ)) - 1 / 4) * (#(W j) : ℝ)) ≤
      (#(cliqueExtensionsIn G x (Finset.univ.biUnion W)) : ℝ) at hle
    have hdUW (i j : Fin 2) : (G.edgeDensity (U i) (W j) : ℝ) = 1 := by
      fin_cases i
      · change (G.edgeDensity (equipartitePart 0) (equipartitePart 2) : ℝ) = 1
        rw [edgeDensity_subset_equipartitePart_eq_one (c₁ := 0) (c₂ := 2) (by decide)
          Subset.rfl Subset.rfl (nonempty_equipartitePart 0) (nonempty_equipartitePart 2)]
        norm_num
      · change (G.edgeDensity (equipartitePart 1) (equipartitePart 2) : ℝ) = 1
        rw [edgeDensity_subset_equipartitePart_eq_one (c₁ := 1) (c₂ := 2) (by decide)
          Subset.rfl Subset.rfl (nonempty_equipartitePart 1) (nonempty_equipartitePart 2)]
        norm_num
    have hlhs :
        (∑ j : Fin 2,
          ((∏ i : Fin 2, (G.edgeDensity (U i) (W j) : ℝ)) - 1 / 4) * (#(W j) : ℝ)) = 15 := by
      have hWj (j : Fin 2) : (#(W j) : ℝ) = 10 := by
        change (#(equipartitePart 2) : ℝ) = 10
        rw [card_equipartitePart]
        norm_num
      simp only [hdUW, hWj, prod_const_one]
      norm_num
    have hsub : cliqueExtensionsIn G x (Finset.univ.biUnion W) ⊆ equipartitePart 2 := by
      intro v hv
      obtain ⟨_, -, hv2⟩ := mem_biUnion.mp (mem_cliqueExtensionsIn.mp hv).1
      exact hv2
    have hrhs : (#(cliqueExtensionsIn G x (Finset.univ.biUnion W)) : ℝ) ≤ 10 := by
      have hnat : #(cliqueExtensionsIn G x (Finset.univ.biUnion W)) ≤ 10 :=
        (Finset.card_le_card hsub).trans_eq (card_equipartitePart 2)
      exact_mod_cast hnat
    linarith

/-- Without pairwise disjointness of the extension sets $W_1, \dots, W_\ell$, there is no
$\eta > 0$ for which the set-union extension lower bound in $\bigcup_{j=1}^\ell W_j$ holds even on
$G = K_{10, 10, 10}$ (`completeEquipartiteGraph 3 10`) with $k = 2$, $\ell = 2$, $\delta = 1 / 4$,
nonempty $U_i$ and $W_j$, and pairwise disjoint spine sets $U_0, U_1$. -/
theorem not_exists_eta_cliqueExtensions_union_without_disjoint :
    ¬ ∃ η > 0,
      let G := completeEquipartiteGraph 3 10
      ∀ (U W : Fin 2 → Finset (Fin 3 × Fin 10)),
        (∀ i : Fin 2, (U i).Nonempty) →
        (∀ j : Fin 2, (W j).Nonempty) →
        Pairwise (fun i₁ i₂ : Fin 2 ↦ Disjoint (U i₁) (U i₂)) →
        (∀ i i' : Fin 2, i < i' → IsEpsRegular G η (U i) (U i')) →
        (∀ (i : Fin 2) (j : Fin 2), IsEpsRegular G η (U i) (W j)) →
        (∀ i i' : Fin 2, i < i' → (1 / 4 : ℝ) ≤ (G.edgeDensity (U i) (U i') : ℝ)) →
        ∃ x ∈ partiteCliques G U,
          (∑ j : Fin 2,
            ((∏ i : Fin 2, (G.edgeDensity (U i) (W j) : ℝ)) - 1 / 4) * (#(W j) : ℝ)) ≤
            (#(cliqueExtensionsIn G x (Finset.univ.biUnion W)) : ℝ) := by
  rintro ⟨η, hη, hall⟩
  obtain ⟨-, hcounter⟩ := completeEquipartiteGraph_three_ten_extensions_counterexample
  obtain ⟨⟨hU0, hU1, hW0, hW1⟩, hUU, hUW, hno⟩ := hcounter hη
  let U : Fin 2 → Finset (Fin 3 × Fin 10) := fun i ↦
    if i = 0 then equipartitePart 0 else equipartitePart 1
  let W : Fin 2 → Finset (Fin 3 × Fin 10) := fun _ ↦ equipartitePart 2
  refine hno (hall U W ?_ ?_ ?_ ?_ hUW ?_)
  · intro i; fin_cases i <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂
    · exact False.elim (hne rfl)
    · exact disjoint_equipartitePart (by decide)
    · exact disjoint_equipartitePart (by decide)
    · exact False.elim (hne rfl)
  · exact fun i i' hii' ↦ (hUU i i' hii').1
  · exact fun i i' hii' ↦ (hUU i i' hii').2

end Counterexample

end Papers.arxiv_1808_03157

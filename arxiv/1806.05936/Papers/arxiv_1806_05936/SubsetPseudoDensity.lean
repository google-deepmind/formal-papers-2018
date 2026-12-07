module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v2,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.ComputableScaling

import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.KolmogorovComplexity.Symmetry
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Subset Pseudo-Density Preservation and Hypergraph Witness Predicates

This module formalizes Lemma 3.4 (`lem:subset-e(U)`) of `arXiv:1806.05936v2`, showing that every
`k`-uniform multi-hypergraph admits vertex subsets of any sufficiently large prescribed size
preserving at least `99 / 100` of its edge pseudo-density, together with the hypergraph witness
conditions `HasHypergraphWitnessB` and `HasHypergraphWitnessC` and the purely combinatorial
equivalences `(c) ⇒ (b)` and `(b) ⇒ (c)` of Theorem 3.5 (`thm:graph-correspondence`).

## Main declarations

- `Papers.arxiv_1806_05936.lem_subset_edgeCount`: Lemma 3.4 (`lem:subset-e(U)`), existence of a
  `u`-vertex subset preserving at least `99 / 100` of the hypergraph edge pseudo-density.
- `Papers.arxiv_1806_05936.HasHypergraphWitnessB`,
  `Papers.arxiv_1806_05936.HasHypergraphWitnessC`: conditions `(b)` and `(c)` of Theorem 3.5 on
  canonical `MultiHypergraph (Fin (2 ^ n)) E` families.
- `Papers.arxiv_1806_05936.hasHypergraphWitnessB_of_C`,
  `Papers.arxiv_1806_05936.exists_hasHypergraphWitnessC_of_B`: combinatorial implications
  `(c) ⇒ (b)` and `(b) ⇒ (c)` of Theorem 3.5 preserving the witness function `f`.

## Source correspondence

- `dimension_extractors_6.tex`:
  - Lemma 3.4 (lines 410–422):
    `Papers.arxiv_1806_05936.lem_subset_edgeCount`.
  - Theorem 3.5 (lines 435–436 and 455–462):
    `Papers.arxiv_1806_05936.HasHypergraphWitnessB`,
    `Papers.arxiv_1806_05936.HasHypergraphWitnessC`,
    `Papers.arxiv_1806_05936.hasHypergraphWitnessB_of_C`,
    `Papers.arxiv_1806_05936.exists_hasHypergraphWitnessC_of_B`.
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- In Theorem 3.5 (lines 435–436, 460):
  1. A `k`-uniform hypergraph on `2 ^ n` vertices exists only when `k ≤ 2 ^ n`, so conditions `(b)`
     and `(c)` quantify over `n` satisfying `k ≤ 2 ^ n`.
  2. Line 460 writes `|U| ^ 2` and `|U'| ^ 2` in place of `|U| ^ k` and `|U'| ^ k`; proved here
     with the general `k`-th power.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability
open scoped Finset

section SubsetPseudoDensity

private lemma bernoulli_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma choose_ratio_ge_pow {n u k : ℕ} (hku : k ≤ u) (hun : u ≤ n) :
    ((u - k : ℕ) : ℝ) ^ k * (n.choose u : ℝ) ≤ (n : ℝ) ^ k * ((n - k).choose (u - k) : ℝ) := by
  induction k generalizing n u with
  | zero => simp
  | succ k ih =>
    have hu1 : 1 ≤ u := by omega
    have hn1 : 1 ≤ n := by omega
    have hku' : k ≤ u - 1 := by omega
    have hun' : u - 1 ≤ n - 1 := by omega
    have ih' := ih hku' hun'
    have hsub_n : n - 1 - k = n - (k + 1) := by omega
    have hsub_u : u - 1 - k = u - (k + 1) := by omega
    rw [hsub_n, hsub_u] at ih'
    have hch_nat : u * n.choose u = n * (n - 1).choose (u - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (u - 1)
      rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hu1, mul_comm (n.choose u) u] at h
      exact h.symm
    have hch : (u : ℝ) * (n.choose u : ℝ) = (n : ℝ) * ((n - 1).choose (u - 1) : ℝ) := by
      exact_mod_cast hch_nat
    have hstep1R : ((u - (k + 1) : ℕ) : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast (show u - (k + 1) ≤ u by omega)
    have hstep2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    have hpow_u : ((u - (k + 1) : ℕ) : ℝ) ^ (k + 1) ≤
        (u : ℝ) * ((u - (k + 1) : ℕ) : ℝ) ^ k := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hstep1R (by positivity)
    have hpow_n : ((n - 1 : ℕ) : ℝ) ^ k ≤ (n : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hstep2 k
    calc
      ((u - (k + 1) : ℕ) : ℝ) ^ (k + 1) * (n.choose u : ℝ)
        ≤ (u : ℝ) * ((u - (k + 1) : ℕ) : ℝ) ^ k * (n.choose u : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_u (by positivity)
      _ = ((u - (k + 1) : ℕ) : ℝ) ^ k * ((u : ℝ) * (n.choose u : ℝ)) := by ring
      _ = ((u - (k + 1) : ℕ) : ℝ) ^ k * ((n : ℝ) * ((n - 1).choose (u - 1) : ℝ)) := by rw [hch]
      _ = (n : ℝ) * (((u - (k + 1) : ℕ) : ℝ) ^ k * ((n - 1).choose (u - 1) : ℝ)) := by ring
      _ ≤ (n : ℝ) * (((n - 1 : ℕ) : ℝ) ^ k * ((n - (k + 1)).choose (u - (k + 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
      _ ≤ (n : ℝ) * ((n : ℝ) ^ k * ((n - (k + 1)).choose (u - (k + 1)) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hpow_n (by positivity)
      _ = (n : ℝ) ^ (k + 1) * ((n - (k + 1)).choose (u - (k + 1)) : ℝ) := by
          rw [pow_succ']; ring

private lemma card_superset_powersetCard {V : Type*} [DecidableEq V]
    {S A : Finset V} {u k : ℕ} (hAS : A ⊆ S) (hAk : #A = k) (hku : k ≤ u) :
    #(S.powersetCard u |>.filter (fun U ↦ A ⊆ U)) = (#S - k).choose (u - k) := by
  have hbij : #(S.powersetCard u |>.filter (fun U ↦ A ⊆ U)) =
      #((S \ A).powersetCard (u - k)) := by
    symm
    refine Finset.card_bij (fun W _ ↦ A ∪ W) (fun W hW ↦ ?_) (fun W₁ hW₁ W₂ hW₂ hEq ↦ ?_)
      (fun U hU ↦ ?_)
    · rw [Finset.mem_powersetCard] at hW
      have hdisj : Disjoint A W :=
        Finset.disjoint_left.mpr fun x hxA hxW ↦ (Finset.mem_sdiff.mp (hW.1 hxW)).2 hxA
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset hAS (hW.1.trans Finset.sdiff_subset), ?_⟩,
        Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hAk, hW.2]
      omega
    · rw [Finset.mem_powersetCard] at hW₁ hW₂
      have hd₁ : Disjoint A W₁ :=
        Finset.disjoint_left.mpr fun x hxA hxW ↦ (Finset.mem_sdiff.mp (hW₁.1 hxW)).2 hxA
      have hd₂ : Disjoint A W₂ :=
        Finset.disjoint_left.mpr fun x hxA hxW ↦ (Finset.mem_sdiff.mp (hW₂.1 hxW)).2 hxA
      have hs := congrArg (fun X ↦ X \ A) hEq
      simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using hs
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
      refine ⟨U \ A, Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hU.1.1 Finset.Subset.rfl, ?_⟩,
        Finset.union_sdiff_of_subset hU.2⟩
      rw [Finset.card_sdiff_of_subset hU.2, hU.1.2, hAk]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAS, hAk]

private lemma sum_edgeCount_powersetCard {V E : Type*}
    (G : MultiHypergraph V E) {k u : ℕ} (hU : G.IsUniform k) (hku : k ≤ u) :
    ∑ U ∈ G.verts.powersetCard u, edgeCount G U =
      #G.edges * (#G.verts - k).choose (u - k) := by
  classical
  have heq : ∀ U ∈ G.verts.powersetCard u,
      edgeCount G U = ∑ e ∈ G.edges, if G.inc e ⊆ U then 1 else 0 := by
    intro U _
    rw [edgeCount_def, ← Finset.card_filter]
    congr 1
    ext e
    simp [mem_inducedEdges_iff]
  rw [Finset.sum_congr rfl heq, Finset.sum_comm]
  have hinner : ∀ e ∈ G.edges,
      (∑ U ∈ G.verts.powersetCard u, if G.inc e ⊆ U then 1 else 0) =
        (#G.verts - k).choose (u - k) := by
    intro e he
    rw [← Finset.card_filter]
    exact card_superset_powersetCard (G.inc_subset_verts he) (hU e he) hku
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- For every `k ≥ 2`, there is a constant `c_k ≥ k` such that for any `k`-uniform multi-hypergraph
`G` and any `u` with `c_k ≤ u ≤ #G.verts`, there exists a subset `U ⊆ G.verts` of cardinality `u`
satisfying `(99 / 100) * pseudoDensity G k * u ^ k ≤ edgeCount G U`. -/
theorem lem_subset_edgeCount {k : ℕ} (hk : 2 ≤ k) :
    ∃ c_k : ℕ, k ≤ c_k ∧ ∀ {V E : Type*} [DecidableEq V] [DecidableEq E]
      (G : MultiHypergraph V E), G.IsUniform k → ∀ {u : ℕ},
      c_k ≤ u → u ≤ #G.verts →
      ∃ U ⊆ G.verts, #U = u ∧
        (99 / 100 : ℝ) * pseudoDensity G k * ((u : ℝ) ^ k) ≤ (edgeCount G U : ℝ) := by
  let c_k : ℕ := 100 * k ^ 2 + k
  refine ⟨c_k, by dsimp [c_k]; omega, fun {V E} _ _ G hU {u} hcu hun ↦ ?_⟩
  have hku : k ≤ u := le_trans (by dsimp [c_k]; omega) hcu
  have hu_pos : 0 < u := by omega
  have hn_pos : 0 < #G.verts := lt_of_lt_of_le hu_pos hun
  have hnR_pos : (0 : ℝ) < (#G.verts : ℝ) := by exact_mod_cast hn_pos
  have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hpow_nonempty : (G.verts.powersetCard u).Nonempty := by
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hun
    exact ⟨U₀, Finset.mem_powersetCard.mpr ⟨hU₀_sub, hU₀_card⟩⟩
  have hsum_nat := sum_edgeCount_powersetCard G hU hku
  have hsum_real :
      ∑ U ∈ G.verts.powersetCard u, (edgeCount G U : ℝ) =
        (#G.edges : ℝ) * ((#G.verts - k).choose (u - k) : ℝ) := by
    exact_mod_cast hsum_nat
  have hch_pos : 0 < (#G.verts).choose u := Nat.choose_pos hun
  have hchR_pos : (0 : ℝ) < ((#G.verts).choose u : ℝ) := by exact_mod_cast hch_pos
  have hbern : (99 / 100 : ℝ) * (u : ℝ) ^ k ≤ ((u - k : ℕ) : ℝ) ^ k := by
    have hdiv_le : (k : ℝ) / (u : ℝ) ≤ 1 := (div_le_one huR_pos).mpr (by exact_mod_cast hku)
    have hb := bernoulli_one_sub_pow hdiv_le k
    have hk2_u : 100 * (k : ℝ) ^ 2 ≤ (u : ℝ) := by
      have hc_nat : 100 * k ^ 2 ≤ u := le_trans (by dsimp [c_k]; omega) hcu
      exact_mod_cast hc_nat
    have h99 : (99 / 100 : ℝ) ≤ 1 - (k : ℝ) * ((k : ℝ) / (u : ℝ)) := by
      rw [le_sub_comm, mul_div_assoc', ← sq, div_le_iff₀ huR_pos]
      linarith
    have h1 : (99 / 100 : ℝ) ≤ (1 - (k : ℝ) / (u : ℝ)) ^ k := h99.trans hb
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ k)
    refine hmul.trans_eq ?_
    rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ huR_pos.ne', Nat.cast_sub hku]
  have hchoose := choose_ratio_ge_pow hku hun
  have htarget_sum :
      (#(G.verts.powersetCard u) : ℝ) *
          ((99 / 100 : ℝ) * pseudoDensity G k * ((u : ℝ) ^ k)) ≤
        ∑ U ∈ G.verts.powersetCard u, (edgeCount G U : ℝ) := by
    rw [Finset.card_powersetCard, pseudoDensity_def, hsum_real]
    have hstep1 :
        (99 / 100 : ℝ) * (u : ℝ) ^ k * ((#G.verts).choose u : ℝ) ≤
          (#G.verts : ℝ) ^ k * ((#G.verts - k).choose (u - k) : ℝ) :=
      (mul_le_mul_of_nonneg_right hbern hchR_pos.le).trans hchoose
    have hnk_pos : (0 : ℝ) < (#G.verts : ℝ) ^ k := pow_pos hnR_pos k
    calc
      ((#G.verts).choose u : ℝ) *
          ((99 / 100 : ℝ) * ((#G.edges : ℝ) / (#G.verts : ℝ) ^ k) * (u : ℝ) ^ k)
        = ((#G.edges : ℝ) / (#G.verts : ℝ) ^ k) *
            ((99 / 100 : ℝ) * (u : ℝ) ^ k * ((#G.verts).choose u : ℝ)) := by ring
      _ ≤ ((#G.edges : ℝ) / (#G.verts : ℝ) ^ k) *
            ((#G.verts : ℝ) ^ k * ((#G.verts - k).choose (u - k) : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (#G.edges : ℝ) * ((#G.verts - k).choose (u - k) : ℝ) := by
          field_simp [hnk_pos.ne']
  by_contra hcon
  push Not at hcon
  have hsum_lt :
      ∑ U ∈ G.verts.powersetCard u, (edgeCount G U : ℝ) <
        ∑ _U ∈ G.verts.powersetCard u,
          ((99 / 100 : ℝ) * pseudoDensity G k * ((u : ℝ) ^ k)) :=
    Finset.sum_lt_sum_of_nonempty hpow_nonempty fun U hU_mem ↦ hcon U
      (Finset.mem_powersetCard.mp hU_mem).1 (Finset.mem_powersetCard.mp hU_mem).2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  linarith

end SubsetPseudoDensity

section HypergraphWitnessPredicates

/-- Shifted-subset hypergraph extractor witness predicate: `f : ℕ → ℕ` is a computable injective
function satisfying `(β / α) * n - O(1) ≤ f(n)`, and for every `n` with `k ≤ 2 ^ n` there exists a
`k`-uniform multi-hypergraph `G` on `Fin (2 ^ n)` with `2 ^ f(n)` hyperedges such that
`edgeCount G U < 2 ^ (α * f(n) + d)` whenever `#U ≤ 2 ^ (β * n - d)`. -/
def HasHypergraphWitnessB (k : ℕ) (α β : ℝ) (f : ℕ → ℕ) (d : ℕ) : Prop :=
  Computable f ∧ Function.Injective f ∧
  (∃ C : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C ≤ (f n : ℝ)) ∧
  ∀ n : ℕ, k ≤ 2 ^ n →
    ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
      G.verts = Finset.univ ∧ G.IsUniform k ∧ #G.edges = 2 ^ f n ∧
      ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) →
        (edgeCount G U : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ))

/-- Definitional unfolding for `HasHypergraphWitnessB`. -/
theorem HasHypergraphWitnessB_def (k : ℕ) (α β : ℝ) (f : ℕ → ℕ) (d : ℕ) :
    HasHypergraphWitnessB k α β f d =
      (Computable f ∧ Function.Injective f ∧
      (∃ C : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C ≤ (f n : ℝ)) ∧
      ∀ n : ℕ, k ≤ 2 ^ n →
        ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
          G.verts = Finset.univ ∧ G.IsUniform k ∧ #G.edges = 2 ^ f n ∧
          ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) →
            (edgeCount G U : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ))) := by rfl

/-- Unshifted-subset hypergraph extractor witness predicate: `f : ℕ → ℕ` is a computable injective
function satisfying `(β / α) * n - O(1) ≤ f(n)`, and for every `n` with `k ≤ 2 ^ n` there exists a
`k`-uniform multi-hypergraph `G` on `Fin (2 ^ n)` with `2 ^ f(n)` hyperedges such that
`edgeCount G U < 2 ^ (α * f(n) + d)` whenever `#U ≤ 2 ^ (β * n)`. -/
def HasHypergraphWitnessC (k : ℕ) (α β : ℝ) (f : ℕ → ℕ) (d : ℕ) : Prop :=
  Computable f ∧ Function.Injective f ∧
  (∃ C : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C ≤ (f n : ℝ)) ∧
  ∀ n : ℕ, k ≤ 2 ^ n →
    ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
      G.verts = Finset.univ ∧ G.IsUniform k ∧ #G.edges = 2 ^ f n ∧
      ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
        (edgeCount G U : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ))

/-- Definitional unfolding for `HasHypergraphWitnessC`. -/
theorem HasHypergraphWitnessC_def (k : ℕ) (α β : ℝ) (f : ℕ → ℕ) (d : ℕ) :
    HasHypergraphWitnessC k α β f d =
      (Computable f ∧ Function.Injective f ∧
      (∃ C : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C ≤ (f n : ℝ)) ∧
      ∀ n : ℕ, k ≤ 2 ^ n →
        ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
          G.verts = Finset.univ ∧ G.IsUniform k ∧ #G.edges = 2 ^ f n ∧
          ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
            (edgeCount G U : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ))) := by rfl

/-- Monotonicity from `HasHypergraphWitnessC` to `HasHypergraphWitnessB` for the same parameters
`(k, α, β, f, d)`. -/
theorem hasHypergraphWitnessB_of_C {k : ℕ} {α β : ℝ} {f : ℕ → ℕ} {d : ℕ}
    (hC : HasHypergraphWitnessC k α β f d) : HasHypergraphWitnessB k α β f d := by
  rcases hC with ⟨hf, hinj, hlb, hG⟩
  refine ⟨hf, hinj, hlb, fun n hn ↦ ?_⟩
  obtain ⟨E, G, hv, hu, he, hU⟩ := hG n hn
  refine ⟨E, G, hv, hu, he, fun U hU_le ↦ hU U (hU_le.trans ?_)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- Upgrading `HasHypergraphWitnessB` to `HasHypergraphWitnessC` via subset pseudo-density
preservation while keeping the same witness function `f`. -/
theorem exists_hasHypergraphWitnessC_of_B {k : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {f : ℕ → ℕ} {d : ℕ}
    (hB : HasHypergraphWitnessB k α β f d) :
    ∃ d' : ℕ, HasHypergraphWitnessC k α β f d' := by
  rcases hB with ⟨hf, hinj, hlb, hG⟩
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · refine ⟨d, hf, hinj, hlb, fun n hn ↦ ?_⟩
    obtain ⟨E, G, hv, hu, he, _⟩ := hG n hn
    refine ⟨E, G, hv, hu, he, fun U hU_le ↦ ?_⟩
    have hU1 : (#U : ℝ) ≤ 1 := by simpa using hU_le
    have hU_lt : #U < k := by
      have h1 : #U ≤ 1 := by exact_mod_cast hU1
      omega
    rw [edgeCount_eq_zero_of_isUniform_of_card_lt hu hU_lt, Nat.cast_zero]
    positivity
  · obtain ⟨c_k, hkc, hc_k⟩ := lem_subset_edgeCount hk
    let N₀ : ℕ := Nat.ceil (((Nat.clog 2 c_k : ℝ) + (d : ℝ)) / β)
    let M₀ : ℕ := ∑ n ∈ Finset.range N₀, 2 ^ f n
    obtain ⟨K, hK⟩ := exists_nat_gt ((100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1)))
    let d' : ℕ := max (d + K) (M₀ + 1)
    refine ⟨d', hf, hinj, hlb, fun n hn ↦ ?_⟩
    obtain ⟨E, G, hv, hu, he, hU_small⟩ := hG n hn
    refine ⟨E, G, hv, hu, he, fun U hU_le ↦ ?_⟩
    by_cases hn_lt : n < N₀
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn_lt
      have he_le : 2 ^ f n ≤ M₀ :=
        Finset.single_le_sum (f := fun i ↦ 2 ^ f i) (fun _ _ ↦ Nat.zero_le _) hmem
      have hed_le : edgeCount G U ≤ M₀ :=
        (edgeCount_le_card_edges G U).trans (he.le.trans he_le)
      have hM_lt : (M₀ : ℝ) < (2 : ℝ) ^ (d' : ℝ) := by
        have hd_ge : M₀ + 1 ≤ d' := le_max_right _ _
        have hnat : M₀ < 2 ^ d' := ((Nat.lt_succ_self M₀).trans_le hd_ge).trans Nat.lt_two_pow_self
        rw [Real.rpow_natCast]
        exact_mod_cast hnat
      have hpow_le : (2 : ℝ) ^ (d' : ℝ) ≤ (2 : ℝ) ^ (α * (f n : ℝ) + (d' : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hnn : 0 ≤ α * (f n : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg _)
        linarith
      exact ((by exact_mod_cast hed_le : (edgeCount G U : ℝ) ≤ (M₀ : ℝ)).trans_lt hM_lt).trans_le
        hpow_le
    · push Not at hn_lt
      by_cases hU_small_case : (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ))
      · refine (hU_small U hU_small_case).trans_le ?_
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hd_le : (d : ℝ) ≤ (d' : ℝ) := by
          exact_mod_cast (Nat.le_add_right d K).trans (le_max_left _ _)
        linarith
      · push Not at hU_small_case
        let u' : ℕ := Nat.floor ((2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)))
        have hexp_ge : (Nat.clog 2 c_k : ℝ) ≤ β * (n : ℝ) - (d : ℝ) := by
          have h1 : ((Nat.clog 2 c_k : ℝ) + (d : ℝ)) / β ≤ (N₀ : ℝ) := Nat.le_ceil _
          have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lt
          have h3 := (div_le_iff₀ hβ_pos).mp (h1.trans h2)
          linarith
        have hc_le_pow : (c_k : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
          have h1 : (c_k : ℝ) ≤ ((2 ^ Nat.clog 2 c_k : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pow_clog (by decide) c_k
          have h2 : ((2 ^ Nat.clog 2 c_k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
          exact h1.trans h2
        have hc_le_u' : c_k ≤ u' := Nat.le_floor hc_le_pow
        have hu'_le_U : u' ≤ #U :=
          (Nat.floor_le (by positivity)).trans hU_small_case.le |> fun h ↦ by exact_mod_cast h
        have hverts_ind : (G.induce U).verts = U := by
          ext v
          rw [MultiHypergraph.mem_induce_verts_iff, hv]
          simp
        have hu_ind : (G.induce U).IsUniform k := by
          intro e he
          rw [MultiHypergraph.induce_inc_of_mem he]
          exact hu e (MultiHypergraph.mem_induce_edges_iff.mp he).1
        have : DecidableEq E := Classical.decEq E
        obtain ⟨U', hU'_sub_ind, hU'_card, hU'_dense⟩ :=
          hc_k (G.induce U) hu_ind hc_le_u' (hverts_ind.symm ▸ hu'_le_U)
        have hU'_sub_U : U' ⊆ U := hverts_ind ▸ hU'_sub_ind
        have hed_eq : edgeCount (G.induce U) U' = edgeCount G U' := by
          rw [edgeCount_def, inducedEdges_def, MultiHypergraph.induce_induce hU'_sub_U,
            ← inducedEdges_def, ← edgeCount_def]
        rw [hed_eq, pseudoDensity_def, hverts_ind, ← inducedEdges_def, ← edgeCount_def] at hU'_dense
        have hu'_gt : (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ) - 1) ≤ (u' : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)))
          have h2_ge : 2 ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
            have hc2 : (2 : ℝ) ≤ (c_k : ℝ) := by exact_mod_cast hk.trans hkc
            exact hc2.trans hc_le_pow
          have hhalf :
              (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ) - 1) =
                (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) / 2 := by
            rw [sub_eq_add_neg _ 1, Real.rpow_add (by norm_num),
              show (-1 : ℝ) = -(1 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
            ring
          change _ < (u' : ℝ) + 1 at hlt
          linarith
        have hratio_ge :
            (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)) ≤ ((u' : ℝ) / (#U : ℝ)) ^ k := by
          have hU_pos : (0 : ℝ) < (#U : ℝ) := lt_of_lt_of_le (by positivity) hU_small_case.le
          have hdiv_ge : (2 : ℝ) ^ (-(d : ℝ) - 1) ≤ (u' : ℝ) / (#U : ℝ) := by
            rw [le_div_iff₀ hU_pos]
            calc
              (2 : ℝ) ^ (-(d : ℝ) - 1) * (#U : ℝ)
                ≤ (2 : ℝ) ^ (-(d : ℝ) - 1) * (2 : ℝ) ^ (β * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hU_le (by positivity)
              _ = (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ) - 1) := by
                  rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              _ ≤ (u' : ℝ) := hu'_gt
          have hpow := pow_le_pow_left₀ (by positivity) hdiv_ge k
          refine le_trans ?_ hpow
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(d : ℝ) - 1)) k, ← Real.rpow_mul (by norm_num)]
          exact le_of_eq (by congr 1; ring)
        have hU_pos_k : (0 : ℝ) < (#U : ℝ) ^ k :=
          pow_pos (lt_of_lt_of_le (by positivity) hU_small_case.le) k
        have hd_rewrite :
            (99 / 100 : ℝ) * ((edgeCount G U : ℝ) / (#U : ℝ) ^ k) * ((u' : ℝ) ^ k) =
              (99 / 100 : ℝ) * (edgeCount G U : ℝ) * (((u' : ℝ) / (#U : ℝ)) ^ k) := by
          rw [div_pow]
          field_simp [hU_pos_k.ne']
        rw [hd_rewrite] at hU'_dense
        have hlow :
            (99 / 100 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)) * (edgeCount G U : ℝ) ≤
              (edgeCount G U' : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hratio_ge
            (by positivity : 0 ≤ (99 / 100 : ℝ) * (edgeCount G U : ℝ))
          linarith
        have hU'_lt : (edgeCount G U' : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ)) :=
          hU_small U' (Nat.floor_le (by positivity) |> fun h ↦ hU'_card ▸ h)
        have hcomb := hlow.trans_lt hU'_lt
        have hed_lt :
            (edgeCount G U : ℝ) <
              ((100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1))) *
                (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ)) := by
          have h1 :
              ((100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1))) *
                ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1))) = 1 := by
            have hp :
                (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1)) *
                  (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)) = 1 := by
              rw [← Real.rpow_add (by norm_num)]
              simp
            calc
              ((100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1))) *
                  ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)))
                = ((100 : ℝ) / 99 * (99 / 100 : ℝ)) *
                    ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1)) *
                      (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1))) := by ring
              _ = 1 := by rw [hp]; norm_num
          have hm := mul_lt_mul_of_pos_left hcomb
            (by positivity : 0 < (100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1)))
          rwa [← mul_assoc, h1, one_mul] at hm
        have hK_pow :
            (100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1)) ≤ (2 : ℝ) ^ (K : ℝ) := by
          have h1 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
            rw [Real.rpow_natCast]
            exact_mod_cast Nat.lt_two_pow_self.le
          exact hK.le.trans h1
        have hd'_ge : (d : ℝ) + (K : ℝ) ≤ (d' : ℝ) := by
          exact_mod_cast le_max_left (d + K) (M₀ + 1)
        refine hed_lt.trans_le ?_
        calc
          ((100 : ℝ) / 99 * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + 1))) *
              (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ))
            ≤ (2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hK_pow (by positivity)
          _ = (2 : ℝ) ^ (α * (f n : ℝ) + ((d : ℝ) + (K : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (α * (f n : ℝ) + (d' : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- An injective function `f : ℕ → ℕ` attains arbitrarily large values on `[N, ∞)`. -/
lemma exists_ge_of_injective {f : ℕ → ℕ} (hinj : Function.Injective f) (N M : ℕ) :
    ∃ n ≥ N, M ≤ f n := by
  by_contra hcon
  push Not at hcon
  let g : Fin (M + 1) → ℕ := fun i ↦ f (N + i.1)
  have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext (by
    have := hinj hij; omega)
  have hsub : Finset.univ.image g ⊆ Finset.range M := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (hcon (N + i.1) (by omega))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin,
    Finset.card_range] at hcard
  omega

private def extractSelfDelim (u : List Bool) : List Bool :=
  match decodeWithIndex u with
  | some mr => mr.2.take mr.1
  | none => []

private lemma primrec_extractSelfDelim : Primrec extractSelfDelim := by
  refine (Primrec.option_casesOn primrec_decodeWithIndex (Primrec.const [])
    (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun u ↦ ?_
  dsimp [extractSelfDelim]
  cases decodeWithIndex u <;> rfl

/-- No positive target dimension `β > 0` can be extracted from source dimension `α = 0`. -/
lemma not_mem_EXT_zero_of_pos {k : ℕ} {β : ℝ} (hβ0 : 0 < β) : ((0 : ℝ), β) ∉ EXT k := by
  rw [mem_EXT_iff]
  rintro ⟨_, _, _, f, Γ, d, hf, hinj, hΓ, hspec⟩
  obtain ⟨c_ext, hc_ext⟩ := exists_complexity_map_le primrec_extractSelfDelim.to_comp
  let L : ℕ := d + c_ext
  obtain ⟨p₀, hp₀_len, hp₀_C⟩ := exists_length_eq_and_le_plainComplexity L
  let padF (n : ℕ) : List Bool :=
    encodeWithIndex L (p₀ ++ natAsString (f n - (2 * L + 1)))
  have hpad_comp : Computable padF := by
    have hrep := computable_natAsString.comp
      (Primrec.nat_sub.to_comp.comp hf (Computable.const (2 * L + 1)))
    exact primrec_encodeWithIndex.to_comp.comp
      ((Computable.const L).pair (Primrec.list_append.to_comp.comp (Computable.const p₀) hrep))
  have hΓpad : ∀ i : Fin k, ∃ ci : ℕ, ∀ n : ℕ,
      plainComplexity (Γ i (padF n)) ≤ plainComplexityNat n + ci := fun i ↦ by
    have hgi : Computable (fun s : List Bool ↦ Γ i (padF s.length)) :=
      (hΓ i).comp (hpad_comp.comp Primrec.list_length.to_comp)
    obtain ⟨ci, hci⟩ := exists_complexity_map_le hgi
    exact ⟨ci, fun n ↦ by simpa [length_natAsString, plainComplexityNat_def] using
      (hci (natAsString n) []).2.1⟩
  choose cs hcs using hΓpad
  let C_max : ℕ := Finset.univ.sup cs
  obtain ⟨c_log, hc_log⟩ := plainComplexityNat_le_log2
  obtain ⟨K, hK⟩ := exists_nat_two_pow_linear_dom β hβ0 ((C_max + c_log + d + 1 : ℕ) : ℝ)
  let N₁ : ℕ := max (2 ^ K) 1
  obtain ⟨n, hn_ge, hfn_ge⟩ := exists_ge_of_injective hinj N₁ (2 * L + 1)
  have hlen_pad : (padF n).length = f n := by
    simp only [padF, length_encodeWithIndex, List.length_append, hp₀_len, length_natAsString]
    omega
  have hext_pad : extractSelfDelim (padF n) = p₀ := by
    simp [extractSelfDelim, padF, decodeWithIndex_encodeWithIndex, hp₀_len]
  have hd_le_C : d ≤ plainComplexity (padF n) := by
    have hle := (hc_ext (padF n) []).2.1
    rw [hext_pad] at hle
    omega
  obtain ⟨hlenΓ, himp⟩ := hspec n (padF n) hlen_pad
  obtain ⟨i, hi⟩ := himp (by simp only [zero_mul, zero_add]; exact_mod_cast hd_le_C)
  rw [hlenΓ i] at hi
  have hCi_le : plainComplexity (Γ i (padF n)) ≤ Nat.log2 n + c_log + C_max :=
    (hcs i n).trans (Nat.add_le_add (hc_log n) (Finset.le_sup (Finset.mem_univ i)))
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  have hlogK : K ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr ((le_max_left _ _).trans hn_ge)
  have hdom := hK (Nat.log2 n) hlogK
  have hpow_le : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  have hβ_pow : β * ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hpow_le hβ0.le
  have hCi_R : (plainComplexity (Γ i (padF n)) : ℝ) ≤
      (Nat.log2 n : ℝ) + (c_log : ℝ) + (C_max : ℝ) := by exact_mod_cast hCi_le
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hdom
  linarith

/-- At `α = 0` with `k ≥ 2` and `β ≥ 0`, `HasHypergraphWitnessB k 0 β f d` is satisfiable if and
only if `β = 0`. -/
lemma exists_hasHypergraphWitnessB_zero_iff {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) :
    (∃ f d, HasHypergraphWitnessB k 0 β f d) ↔ β = 0 := by
  refine ⟨fun ⟨f, d, hB⟩ ↦ ?_, fun hβ_eq ↦ ?_⟩
  · by_contra hne
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hne)
    rw [HasHypergraphWitnessB_def] at hB
    rcases hB with ⟨_, hinj, _, hG⟩
    let M : ℕ := k * 2 ^ d
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((M + d + 1 : ℕ) : ℝ) / β)
    let N₁ : ℕ := max k N₀
    obtain ⟨n, hn_ge, hfn_ge⟩ := exists_ge_of_injective hinj N₁ d
    have hkn : k ≤ 2 ^ n := ((le_max_left k N₀).trans hn_ge).trans Nat.lt_two_pow_self.le
    obtain ⟨E, G, _, hu, he, hU_upper⟩ := hG n hkn
    have hsub_ex : 2 ^ d ≤ #G.edges := by
      rw [he]; exact Nat.pow_le_pow_right (by norm_num) hfn_ge
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsub_ex
    let U : Finset (Fin (2 ^ n)) := S.biUnion G.inc
    have hU_card_nat : #U ≤ M := by
      calc #U ≤ ∑ e ∈ S, #(G.inc e) := Finset.card_biUnion_le
        _ = ∑ _e ∈ S, k := Finset.sum_congr rfl fun e he ↦ hu e (hS_sub he)
        _ = #S * k := by rw [Finset.sum_const, smul_eq_mul]
        _ = M := by rw [hS_card]; dsimp [M]; ring
    have hU_le_pow : (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
      have hn_gt : ((M + d + 1 : ℕ) : ℝ) / β < (n : ℝ) :=
        hN₀.trans_le (by exact_mod_cast (le_max_right k N₀).trans hn_ge)
      have hmul : ((M + d + 1 : ℕ) : ℝ) < β * (n : ℝ) :=
        mul_comm (n : ℝ) β ▸ (div_lt_iff₀ hβ_pos).mp hn_gt
      have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
      have hpow_mono : (2 : ℝ) ^ (M : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast at hmul; linarith
      exact (show (#U : ℝ) ≤ (M : ℝ) by exact_mod_cast hU_card_nat).trans
        (hM_le_pow.trans hpow_mono)
    have hS_ind : S ⊆ inducedEdges G U := fun e he ↦
      mem_inducedEdges_iff.mpr ⟨hS_sub he, Finset.subset_biUnion_of_mem G.inc he⟩
    have hed_ge : 2 ^ d ≤ edgeCount G U := by
      rw [← hS_card, edgeCount_def]; exact Finset.card_le_card hS_ind
    have hed_lt := hU_upper U hU_le_pow
    simp only [zero_mul, zero_add, Real.rpow_natCast] at hed_lt
    exact not_lt_of_ge (by exact_mod_cast hed_ge) hed_lt
  · subst hβ_eq
    refine ⟨id, 1, ?_⟩
    rw [HasHypergraphWitnessB_def]
    refine ⟨Computable.id, Function.injective_id, ⟨0, fun n ↦ by simp⟩, fun n hkn ↦ ?_⟩
    have hcard_univ : k ≤ #(Finset.univ : Finset (Fin (2 ^ n))) := by
      simpa [Finset.card_univ, Fintype.card_fin] using hkn
    obtain ⟨e₀, _, he₀_card⟩ := Finset.exists_subset_card_eq hcard_univ
    let G : MultiHypergraph (Fin (2 ^ n)) (Fin (2 ^ n)) :=
      { verts := Finset.univ
        edges := Finset.univ
        inc := fun _ ↦ e₀
        inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
    refine ⟨Fin (2 ^ n), G, rfl, fun _ _ ↦ he₀_card, by simp [G], fun U hU_le ↦ ?_⟩
    have hU_lt1 : (#U : ℝ) ≤ 1 := by
      refine hU_le.trans ?_
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    have hU_lt_k : #U < k := by
      have h1 : #U ≤ 1 := by exact_mod_cast hU_lt1
      omega
    have hed0 : edgeCount G U = 0 :=
      edgeCount_eq_zero_of_isUniform_of_card_lt (fun _ _ ↦ he₀_card) hU_lt_k
    simp [hed0]

/-- At `α = 0` with `k ≥ 2` and `β ≥ 0`, `HasHypergraphWitnessC k 0 β f d` is satisfiable if and
only if `β = 0`. -/
lemma exists_hasHypergraphWitnessC_zero_iff {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) :
    (∃ f d, HasHypergraphWitnessC k 0 β f d) ↔ β = 0 :=
  ⟨fun ⟨f, d, hC⟩ ↦ (exists_hasHypergraphWitnessB_zero_iff hk hβ0).mp
    ⟨f, d, hasHypergraphWitnessB_of_C hC⟩,
    fun hβ_eq ↦ let ⟨f, _, hB⟩ := (exists_hasHypergraphWitnessB_zero_iff hk hβ0).mpr hβ_eq
      ⟨f, exists_hasHypergraphWitnessC_of_B hk le_rfl hβ0 hB⟩⟩

end HypergraphWitnessPredicates

end Papers.arxiv_1806_05936

end

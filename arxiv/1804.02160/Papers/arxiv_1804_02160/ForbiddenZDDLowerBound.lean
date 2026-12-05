module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02160.ForbiddenZDD

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise

/-!
# Asymptotic Counterexample to Literal Lemma 1 (`arXiv:1804.02160`, Section 3.2)

Lemma 1 of Nakahata, Kawahara, and Kasahara (`arXiv:1804.02160`, `main.tex:322-324`) asserts that
the width `W` of the ZDD `Z_𝒮` representing `forbiddenComponents G p L` is `O(B_f L)`, where `f`
is the maximum frontier width and `B_f` is the `f`-th Bell number. Because single-component
subgraphs must distinguish untouched frontier vertices from active component blocks (partitions of
subsets `U ⊆ F`, counted by `B_{f+1}` rather than `B_f`), the true width bound is `Θ(B_{f+1} L)`
(proved in `ForbiddenZDD.lean` as `forbiddenZDD_width_le`).

This module proves unconditionally that the literal `O(B_f L)` bound is false for **every** ZDD
representing `forbiddenComponents`:

- `lowerBoundGraph f ℓ` with edge order `lbEdgeOrder f ℓ` has exact maximum frontier width `f`
  (`lbEdgeOrder_maxFrontierWidth`), strictly positive integer weights (`lbWeight_pos`), and
  threshold `lbThreshold f ℓ = 2 * f + 1 + 2 * 2 ^ (ℓ - 1) ≤ 3 * 2 ^ (ℓ - 1)`.
- `lowerBoundGraph_zdd_width_ge`: **every** `Z : ZDD.{u} (lbEdgeCount f ℓ)` with
  `Z.family = forbiddenComponents` has `(Nat.bell (f + 1) - 1) * 2 ^ (ℓ - 1) ≤ Z.width`.
- `literal_lemma1_false`: combining `lowerBoundGraph_zdd_width_ge` with `exists_bell_succ_gt_mul`
  (via `Cslib.SetPartition.pow_le_card_setoid`) refutes `∃ C, ∀ ..., Z.width ≤ C * B_f * L`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

universe u

/-! ### Vertex Type, Weights, and Edge Ordering of the Lower-Bound Graph Family -/

/-- Vertex set of the lower-bound graph family `lowerBoundGraph f ℓ`:
- `front j` (`j : Fin f`): the `f` frontier vertices at the central cut `c`.
- `pend j` (`j : Fin f`): degree-1 pendant vertices creating isolated singleton frontier blocks.
- `leftHub` and `leftBit r` (`r : Fin ℓ`): binary weight gadget before the cut.
- `rightHub` and `rightBit r` (`r : Fin ℓ`): binary weight and hitting-set gadget after the cut. -/
inductive LBVert (f ℓ : ℕ) : Type
  | front (j : Fin f)
  | pend (j : Fin f)
  | leftHub
  | leftBit (r : Fin ℓ)
  | rightHub
  | rightBit (r : Fin ℓ)
  deriving DecidableEq

instance (f ℓ : ℕ) : Fintype (LBVert f ℓ) :=
  Fintype.ofEquiv (((Fin f ⊕ Fin f) ⊕ Unit) ⊕ (Fin ℓ ⊕ (Unit ⊕ Fin ℓ)))
    { toFun
        | .inl (.inl (.inl j)) => .front j
        | .inl (.inl (.inr j)) => .pend j
        | .inl (.inr ()) => .leftHub
        | .inr (.inl r) => .leftBit r
        | .inr (.inr (.inl ())) => .rightHub
        | .inr (.inr (.inr r)) => .rightBit r
      invFun
        | .front j => .inl (.inl (.inl j))
        | .pend j => .inl (.inl (.inr j))
        | .leftHub => .inl (.inr ())
        | .leftBit r => .inr (.inl r)
        | .rightHub => .inr (.inr (.inl ()))
        | .rightBit r => .inr (.inr (.inr r))
      left_inv x := by rcases x with (⟨j | j⟩ | ⟨⟩) | (r | ⟨⟨⟩ | r⟩) <;> rfl
      right_inv v := by cases v <;> rfl }

/-- Strictly positive integer vertex weights for `lowerBoundGraph f ℓ`: powers of `2` on the
binary-gadget leaves and `1` elsewhere. -/
def lbWeight (f ℓ : ℕ) : LBVert f ℓ → ℕ
  | .front _ => 1
  | .pend _ => 1
  | .leftHub => 1
  | .leftBit r => 2 ^ r.1
  | .rightHub => 1
  | .rightBit r => 2 ^ r.1

theorem lbWeight_pos (f ℓ : ℕ) (v : LBVert f ℓ) : 1 ≤ lbWeight f ℓ v := by
  cases v with
  | front _ => exact le_rfl
  | pend _ => exact le_rfl
  | leftHub => exact le_rfl
  | leftBit r => exact Nat.one_le_two_pow
  | rightHub => exact le_rfl
  | rightBit r => exact Nat.one_le_two_pow

/-- Lower-bound threshold `L = 2f + 1 + 2 · 2^(ℓ - 1)` for `lowerBoundGraph f ℓ`. -/
def lbThreshold (f ℓ : ℕ) : ℕ :=
  2 * f + 1 + 2 * 2 ^ (ℓ - 1)

theorem lbThreshold_pos (f ℓ : ℕ) : 1 ≤ lbThreshold f ℓ := by
  unfold lbThreshold; omega

private def lbEdges1 (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  (List.finRange ℓ).map fun r ↦ s(.leftHub, .leftBit r)

private def lbEdges2 (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  (List.finRange f).map fun j ↦ s(.leftHub, .front j)

private def lbEdges3 (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  (List.finRange f).map fun j ↦ s(.front j, .pend j)

private def lbEdges4 (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  (List.finRange f).flatMap fun a ↦
    (List.finRange f).filterMap fun b ↦
      if a.1 < b.1 then some s(.front a, .front b) else none

private def lbEdges5 (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  (List.finRange f).map fun j ↦ s(.rightHub, .front j)

private def lbEdges6 (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  (List.finRange ℓ).map fun r ↦ s(.rightHub, .rightBit r)

/-- Prefix edges before the central cut `c`: binary left gadget, leftHub–front star, pendants,
and frontier clique. -/
private def lbPrefixEdges (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  lbEdges1 f ℓ ++ lbEdges2 f ℓ ++ lbEdges3 f ℓ ++ lbEdges4 f ℓ

/-- Suffix edges at and after the central cut `c`: rightHub–front star and binary right gadget. -/
private def lbSuffixEdges (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  lbEdges5 f ℓ ++ lbEdges6 f ℓ

/-- Complete ordered edge list of `lowerBoundGraph f ℓ`. -/
private def lbEdgeList (f ℓ : ℕ) : List (Sym2 (LBVert f ℓ)) :=
  lbPrefixEdges f ℓ ++ lbSuffixEdges f ℓ

/-- Number of edges in `lowerBoundGraph f ℓ`. -/
def lbEdgeCount (f ℓ : ℕ) : ℕ :=
  (lbEdgeList f ℓ).length

/-- Index of the central cut `c` where the frontier is `{front 0, ..., front (f - 1)}`. -/
private def lbCutIndex (f ℓ : ℕ) : ℕ :=
  (lbPrefixEdges f ℓ).length

/-- The lower-bound simple graph `lowerBoundGraph f ℓ`. -/
def lowerBoundGraph (f ℓ : ℕ) : SimpleGraph (LBVert f ℓ) :=
  SimpleGraph.fromEdgeSet (lbEdgeList f ℓ).toFinset

private theorem lbEdges1_mem {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ lbEdges1 f ℓ ↔ ∃ r : Fin ℓ, s(.leftHub, .leftBit r) = e := by
  simp [lbEdges1]

private theorem lbEdges2_mem {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ lbEdges2 f ℓ ↔ ∃ j : Fin f, s(.leftHub, .front j) = e := by
  simp [lbEdges2]

private theorem lbEdges3_mem {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ lbEdges3 f ℓ ↔ ∃ j : Fin f, s(.front j, .pend j) = e := by
  simp [lbEdges3]

private theorem lbEdges4_mem {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ lbEdges4 f ℓ ↔ ∃ a b : Fin f, a.1 < b.1 ∧ s(.front a, .front b) = e := by
  simp [lbEdges4]

private theorem lbEdges5_mem {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ lbEdges5 f ℓ ↔ ∃ j : Fin f, s(.rightHub, .front j) = e := by
  simp [lbEdges5]

private theorem lbEdges6_mem {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ lbEdges6 f ℓ ↔ ∃ r : Fin ℓ, s(.rightHub, .rightBit r) = e := by
  simp [lbEdges6]

private theorem lbEdgeList_not_isDiag {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)}
    (he : e ∈ lbEdgeList f ℓ) : ¬ e.IsDiag := by
  simp only [lbEdgeList, lbPrefixEdges, lbSuffixEdges, List.mem_append, lbEdges1_mem, lbEdges2_mem,
    lbEdges3_mem, lbEdges4_mem, lbEdges5_mem, lbEdges6_mem] at he
  rcases he with ((((⟨r, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨a, b, hab, rfl⟩) |
    (⟨j, rfl⟩ | ⟨r, rfl⟩)) <;>
    simp only [Sym2.mk_isDiag_iff]
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; injection h with h'; exact Nat.ne_of_lt hab (congrArg Fin.val h')
  · intro h; cases h
  · intro h; cases h

private theorem lbEdgeList_nodup (f ℓ : ℕ) : (lbEdgeList f ℓ).Nodup := by
  have hnd1 : (lbEdges1 f ℓ).Nodup := by
    refine (List.nodup_finRange ℓ).map ?_
    intro r₁ r₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · injection h
    · cases h
  have hnd2 : (lbEdges2 f ℓ).Nodup := by
    refine (List.nodup_finRange f).map ?_
    intro j₁ j₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · injection h
    · cases h
  have hnd3 : (lbEdges3 f ℓ).Nodup := by
    refine (List.nodup_finRange f).map ?_
    intro j₁ j₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · injection h
    · cases h
  have hnd4 : (lbEdges4 f ℓ).Nodup := by
    rw [lbEdges4, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      refine List.Nodup.filterMap ?_ (List.nodup_finRange f)
      intro b₁ b₂ e h₁ h₂
      split_ifs at h₁ with hlt₁
      · split_ifs at h₂ with hlt₂
        · injection h₁ with he₁; injection h₂ with he₂
          have hEq := he₁.trans he₂.symm
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h₁', h₂'⟩
          · injection h
          · injection h₁' with ha; injection h₂' with hb
            have : a.1 = b₂.1 := congrArg Fin.val ha
            have : b₁.1 = a.1 := congrArg Fin.val hb
            omega
        · simp at h₂
      · simp at h₁
    · refine (List.nodup_finRange f).imp ?_
      intro a₁ a₂ hne e he₁ he₂
      simp only [List.mem_filterMap, List.mem_finRange, true_and] at he₁ he₂
      rcases he₁ with ⟨b₁, h1⟩
      rcases he₂ with ⟨b₂, h2⟩
      split_ifs at h1 with hlt1
      split_ifs at h2 with hlt2
      injection h1 with h1'
      injection h2 with h2'
      have hEq := h1'.trans h2'.symm
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact hne (by injection ha)
      · injection ha with ha'; injection hb with hb'
        have : a₁.1 = b₂.1 := congrArg Fin.val ha'
        have : b₁.1 = a₂.1 := congrArg Fin.val hb'
        omega
  have hnd5 : (lbEdges5 f ℓ).Nodup := by
    refine (List.nodup_finRange f).map ?_
    intro j₁ j₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · injection h
    · cases h
  have hnd6 : (lbEdges6 f ℓ).Nodup := by
    refine (List.nodup_finRange ℓ).map ?_
    intro r₁ r₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · injection h
    · cases h
  have h12 : List.Disjoint (lbEdges1 f ℓ) (lbEdges2 f ℓ) := by
    intro e h1 h2
    rcases lbEdges1_mem.mp h1 with ⟨r, rfl⟩
    rcases lbEdges2_mem.mp h2 with ⟨j, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  have h123 : List.Disjoint (lbEdges1 f ℓ ++ lbEdges2 f ℓ) (lbEdges3 f ℓ) := by
    intro e h12' h3
    rcases lbEdges3_mem.mp h3 with ⟨j, rfl⟩
    rcases List.mem_append.mp h12' with h1 | h2
    · rcases lbEdges1_mem.mp h1 with ⟨r, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases lbEdges2_mem.mp h2 with ⟨j', h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have h1234 : List.Disjoint (lbEdges1 f ℓ ++ lbEdges2 f ℓ ++ lbEdges3 f ℓ) (lbEdges4 f ℓ) := by
    intro e h123' h4
    rcases lbEdges4_mem.mp h4 with ⟨a, b, _, rfl⟩
    simp only [List.mem_append, lbEdges1_mem, lbEdges2_mem, lbEdges3_mem] at h123'
    rcases h123' with (⟨r, h⟩ | ⟨j, h⟩) | ⟨j, h⟩ <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  have h56 : List.Disjoint (lbEdges5 f ℓ) (lbEdges6 f ℓ) := by
    intro e h5 h6
    rcases lbEdges5_mem.mp h5 with ⟨j, rfl⟩
    rcases lbEdges6_mem.mp h6 with ⟨r, h⟩
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  have hps : List.Disjoint (lbPrefixEdges f ℓ) (lbSuffixEdges f ℓ) := by
    intro e hp hs
    simp only [lbPrefixEdges, List.mem_append, lbEdges1_mem, lbEdges2_mem, lbEdges3_mem,
      lbEdges4_mem] at hp
    simp only [lbSuffixEdges, List.mem_append, lbEdges5_mem, lbEdges6_mem] at hs
    rcases hs with ⟨j, rfl⟩ | ⟨r, rfl⟩
    · rcases hp with ((⟨r', h⟩ | ⟨j', h⟩) | ⟨j', h⟩) | ⟨a, b, _, h⟩ <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h)
    · rcases hp with ((⟨r', h⟩ | ⟨j', h⟩) | ⟨j', h⟩) | ⟨a, b, _, h⟩ <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h)
  have hdisj_ne : ∀ {l₁ l₂ : List (Sym2 (LBVert f ℓ))}, List.Disjoint l₁ l₂ →
      ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b :=
    fun hd a ha b hb h ↦ hd ha (h ▸ hb)
  rw [lbEdgeList, List.nodup_append]
  refine ⟨?_, ?_, hdisj_ne hps⟩
  · rw [lbPrefixEdges, List.nodup_append]
    refine ⟨?_, hnd4, hdisj_ne h1234⟩
    rw [List.nodup_append]
    refine ⟨?_, hnd3, hdisj_ne h123⟩
    exact List.nodup_append.mpr ⟨hnd1, hnd2, hdisj_ne h12⟩
  · exact List.nodup_append.mpr ⟨hnd5, hnd6, hdisj_ne h56⟩

private theorem mem_lowerBoundGraph_edgeSet {f ℓ : ℕ} {e : Sym2 (LBVert f ℓ)} :
    e ∈ (lowerBoundGraph f ℓ).edgeSet ↔ e ∈ lbEdgeList f ℓ := by
  rw [lowerBoundGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hd ↦ lbEdgeList_not_isDiag h hd⟩⟩

/-- Edge enumeration `Fin (lbEdgeCount f ℓ) ≃ (lowerBoundGraph f ℓ).edgeSet` induced by
`lbEdgeList f ℓ`. -/
noncomputable def lbEdgeOrder (f ℓ : ℕ) : Fin (lbEdgeCount f ℓ) ≃ (lowerBoundGraph f ℓ).edgeSet :=
  Equiv.ofBijective
    (fun i ↦ ⟨(lbEdgeList f ℓ)[i.1], mem_lowerBoundGraph_edgeSet.mpr (List.getElem_mem _)⟩)
    ⟨by
      intro i j hij
      have hget : (lbEdgeList f ℓ)[i.1] = (lbEdgeList f ℓ)[j.1] := congrArg Subtype.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff (lbEdgeList_nodup f ℓ)).mp hget),
     by
      rintro ⟨e, he⟩
      have hmem : e ∈ lbEdgeList f ℓ := mem_lowerBoundGraph_edgeSet.mp he
      rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
      exact ⟨⟨k, hk⟩, Subtype.ext hget⟩⟩

private theorem edgeAt_lbEdgeOrder (f ℓ : ℕ) (i : Fin (lbEdgeCount f ℓ)) :
    edgeAt (lbEdgeOrder f ℓ) i = (lbEdgeList f ℓ)[i.1] := by
  rw [edgeAt_eq_val]; rfl

private theorem lbCutIndex_lt (f ℓ : ℕ) (hf : 1 ≤ f) : lbCutIndex f ℓ < lbEdgeCount f ℓ := by
  simp only [lbCutIndex, lbEdgeCount, lbEdgeList, lbSuffixEdges, lbEdges5, List.length_append,
    List.length_map, List.length_finRange]
  omega

private theorem edgeAt_lbCutIndex (f ℓ : ℕ) (hf : 1 ≤ f) :
    edgeAt (lbEdgeOrder f ℓ) ⟨lbCutIndex f ℓ, lbCutIndex_lt f ℓ hf⟩ =
      s(.rightHub, .front ⟨0, hf⟩) := by
  rw [edgeAt_lbEdgeOrder]
  simp only [lbCutIndex, lbEdgeList]
  rw [List.getElem_append_right (le_refl _)]
  simp only [Nat.sub_self, lbSuffixEdges, lbEdges5]
  rw [List.getElem_append_left (by simp; omega)]
  simp

/-! ### Exact Frontier Width `maxFrontierWidth (lbEdgeOrder f ℓ) = f` -/

private theorem lbEdgeList_unique_deg1 {f ℓ : ℕ} {i j : Fin (lbEdgeCount f ℓ)}
    {v : LBVert f ℓ} (hv : (∃ r, v = .leftBit r) ∨ (∃ t, v = .pend t) ∨ (∃ r, v = .rightBit r))
    (hi : v ∈ edgeAt (lbEdgeOrder f ℓ) i) (hj : v ∈ edgeAt (lbEdgeOrder f ℓ) j) :
    i = j := by
  have hmem : ∀ a : Fin (lbEdgeCount f ℓ), edgeAt (lbEdgeOrder f ℓ) a ∈ lbEdgeList f ℓ := by
    intro a; rw [edgeAt_lbEdgeOrder]; exact List.getElem_mem _
  apply edgeAt_injective (lbEdgeOrder f ℓ)
  rcases hv with ⟨r, rfl⟩ | ⟨t, rfl⟩ | ⟨r, rfl⟩
  · have h : ∀ a, LBVert.leftBit r ∈ edgeAt (lbEdgeOrder f ℓ) a →
        edgeAt (lbEdgeOrder f ℓ) a = s(.leftHub, .leftBit r) := by
      intro a ha
      have hm := hmem a
      simp only [lbEdgeList, lbPrefixEdges, lbSuffixEdges, List.mem_append, lbEdges1_mem,
        lbEdges2_mem, lbEdges3_mem, lbEdges4_mem, lbEdges5_mem, lbEdges6_mem] at hm
      rcases hm with ((((⟨r', he⟩ | ⟨_, he⟩) | ⟨_, he⟩) | ⟨_, _, _, he⟩) | (⟨_, he⟩ | ⟨_, he⟩)) <;>
        (rw [← he, Sym2.mem_iff] at ha; rcases ha with h1 | h1 <;> cases h1)
      exact he.symm
    rw [h i hi, h j hj]
  · have h : ∀ a, LBVert.pend t ∈ edgeAt (lbEdgeOrder f ℓ) a →
        edgeAt (lbEdgeOrder f ℓ) a = s(.front t, .pend t) := by
      intro a ha
      have hm := hmem a
      simp only [lbEdgeList, lbPrefixEdges, lbSuffixEdges, List.mem_append, lbEdges1_mem,
        lbEdges2_mem, lbEdges3_mem, lbEdges4_mem, lbEdges5_mem, lbEdges6_mem] at hm
      rcases hm with ((((⟨_, he⟩ | ⟨_, he⟩) | ⟨t', he⟩) | ⟨_, _, _, he⟩) | (⟨_, he⟩ | ⟨_, he⟩)) <;>
        (rw [← he, Sym2.mem_iff] at ha; rcases ha with h1 | h1 <;> cases h1)
      exact he.symm
    rw [h i hi, h j hj]
  · have h : ∀ a, LBVert.rightBit r ∈ edgeAt (lbEdgeOrder f ℓ) a →
        edgeAt (lbEdgeOrder f ℓ) a = s(.rightHub, .rightBit r) := by
      intro a ha
      have hm := hmem a
      simp only [lbEdgeList, lbPrefixEdges, lbSuffixEdges, List.mem_append, lbEdges1_mem,
        lbEdges2_mem, lbEdges3_mem, lbEdges4_mem, lbEdges5_mem, lbEdges6_mem] at hm
      rcases hm with ((((⟨_, he⟩ | ⟨_, he⟩) | ⟨_, he⟩) | ⟨_, _, _, he⟩) | (⟨_, he⟩ | ⟨r', he⟩)) <;>
        (rw [← he, Sym2.mem_iff] at ha; rcases ha with h1 | h1 <;> cases h1)
      exact he.symm
    rw [h i hi, h j hj]

private theorem leftHub_mem_edgeAt_lt {f ℓ : ℕ} {i : Fin (lbEdgeCount f ℓ)}
    (hi : LBVert.leftHub ∈ edgeAt (lbEdgeOrder f ℓ) i) : i.1 < ℓ + f := by
  by_contra hge
  have hge' : (lbEdges1 f ℓ ++ lbEdges2 f ℓ).length ≤ i.1 := by
    simp only [List.length_append, lbEdges1, lbEdges2, List.length_map, List.length_finRange]
    omega
  have hmem : edgeAt (lbEdgeOrder f ℓ) i ∈ lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ := by
    rw [edgeAt_lbEdgeOrder]
    have hsplit : lbEdgeList f ℓ =
        (lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++ (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ) := by
      simp [lbEdgeList, lbPrefixEdges, List.append_assoc]
    have hlen : i.1 < ((lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
        (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ)).length := by
      rw [← hsplit]; exact i.2
    have hget : (lbEdgeList f ℓ)[i.1] =
        ((lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
          (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ))[i.1]'hlen := by
      congr 1
    rw [hget, List.getElem_append_right hge']
    exact List.getElem_mem _
  simp only [lbSuffixEdges, List.mem_append, lbEdges3_mem, lbEdges4_mem, lbEdges5_mem,
    lbEdges6_mem] at hmem
  rcases hmem with ((⟨t, h⟩ | ⟨a, b, _, h⟩) | (⟨t, h⟩ | ⟨r, h⟩)) <;>
    (rw [← h, Sym2.mem_iff] at hi; rcases hi with h' | h' <;> cases h')

private theorem rightHub_mem_edgeAt_ge {f ℓ : ℕ} {i : Fin (lbEdgeCount f ℓ)}
    (hi : LBVert.rightHub ∈ edgeAt (lbEdgeOrder f ℓ) i) : lbCutIndex f ℓ ≤ i.1 := by
  by_contra hlt
  have hmem : edgeAt (lbEdgeOrder f ℓ) i ∈ lbPrefixEdges f ℓ := by
    rw [edgeAt_lbEdgeOrder]
    have hlt' : i.1 < (lbPrefixEdges f ℓ).length := Nat.lt_of_not_ge hlt
    have hget : (lbEdgeList f ℓ)[i.1] = (lbPrefixEdges f ℓ)[i.1]'hlt' := by
      simp only [lbEdgeList]
      exact List.getElem_append_left hlt'
    rw [hget]
    exact List.getElem_mem _
  simp only [lbPrefixEdges, List.mem_append, lbEdges1_mem, lbEdges2_mem, lbEdges3_mem,
    lbEdges4_mem] at hmem
  rcases hmem with ((⟨r, h⟩ | ⟨t, h⟩) | ⟨t, h⟩) | ⟨a, b, _, h⟩ <;>
    (rw [← h, Sym2.mem_iff] at hi; rcases hi with h' | h' <;> cases h')

private theorem front_last_mem_edgeAt_ge {f ℓ : ℕ} (hf : 1 ≤ f) {i : Fin (lbEdgeCount f ℓ)}
    (hi : LBVert.front ⟨f - 1, by omega⟩ ∈ edgeAt (lbEdgeOrder f ℓ) i) : ℓ + f - 1 ≤ i.1 := by
  by_contra hlt
  have hlt12 : i.1 < (lbEdges1 f ℓ ++ lbEdges2 f ℓ).length := by
    simp only [List.length_append, lbEdges1, lbEdges2, List.length_map, List.length_finRange]
    omega
  have hsplit : lbEdgeList f ℓ =
      (lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++ (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ) := by
    simp [lbEdgeList, lbPrefixEdges, List.append_assoc]
  have hget : (lbEdgeList f ℓ)[i.1] = (lbEdges1 f ℓ ++ lbEdges2 f ℓ)[i.1]'hlt12 := by
    have hlen : i.1 < ((lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
        (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ)).length := by
      rw [← hsplit]; exact i.2
    have h1 : (lbEdgeList f ℓ)[i.1] =
        ((lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
          (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ))[i.1]'hlen := by congr 1
    rw [h1, List.getElem_append_left hlt12]
  rw [edgeAt_lbEdgeOrder, hget] at hi
  by_cases hi1 : i.1 < (lbEdges1 f ℓ).length
  · rw [List.getElem_append_left hi1] at hi
    have hmem : (lbEdges1 f ℓ)[i.1]'hi1 ∈ lbEdges1 f ℓ := List.getElem_mem _
    rcases lbEdges1_mem.mp hmem with ⟨r, hr⟩
    rw [← hr, Sym2.mem_iff] at hi
    rcases hi with h | h <;> cases h
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi1)] at hi
    have hlen1 : (lbEdges1 f ℓ).length = ℓ := by simp [lbEdges1]
    have hlt2 : i.1 - (lbEdges1 f ℓ).length < f := by omega
    have hget2 : (lbEdges2 f ℓ)[i.1 - (lbEdges1 f ℓ).length]'(by simp [lbEdges2]; omega) =
        s(.leftHub, .front ⟨i.1 - (lbEdges1 f ℓ).length, hlt2⟩) := by
      simp [lbEdges2]
    rw [hget2, Sym2.mem_iff] at hi
    rcases hi with h | h
    · cases h
    · injection h with h'
      have hval := congrArg Fin.val h'
      dsimp only at hval
      omega

private theorem front_zero_mem_edgeAt_le {f ℓ : ℕ} (hf : 1 ≤ f) {i : Fin (lbEdgeCount f ℓ)}
    (hi : LBVert.front ⟨0, hf⟩ ∈ edgeAt (lbEdgeOrder f ℓ) i) : i.1 ≤ lbCutIndex f ℓ := by
  by_contra hgt
  have hge : lbCutIndex f ℓ + 1 ≤ i.1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hge_c : (lbPrefixEdges f ℓ).length ≤ i.1 := Nat.le_of_succ_le hge
  have hget : (lbEdgeList f ℓ)[i.1] = (lbSuffixEdges f ℓ)[i.1 - lbCutIndex f ℓ]'(by
      have := i.2; simp only [lbEdgeCount, lbEdgeList, lbCutIndex, List.length_append] at this ⊢
      omega) := by
    simp only [lbEdgeList, lbCutIndex]
    exact List.getElem_append_right hge_c
  rw [edgeAt_lbEdgeOrder, hget] at hi
  unfold lbSuffixEdges at hi
  by_cases hi5 : i.1 - lbCutIndex f ℓ < (lbEdges5 f ℓ).length
  · rw [List.getElem_append_left hi5] at hi
    have hlt5 : i.1 - lbCutIndex f ℓ < f := by simpa [lbEdges5] using hi5
    have hget5 : (lbEdges5 f ℓ)[i.1 - lbCutIndex f ℓ]'hi5 =
        s(.rightHub, .front ⟨i.1 - lbCutIndex f ℓ, hlt5⟩) := by
      simp [lbEdges5]
    rw [hget5, Sym2.mem_iff] at hi
    rcases hi with h | h
    · cases h
    · injection h with h'
      have hval := congrArg Fin.val h'
      dsimp only at hval
      omega
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi5)] at hi
    have hlen_i : i.1 < (lbPrefixEdges f ℓ).length +
        ((lbEdges5 f ℓ).length + (lbEdges6 f ℓ).length) := by
      simpa [lbEdgeCount, lbEdgeList, lbSuffixEdges] using i.2
    have hmem : (lbEdges6 f ℓ)[i.1 - lbCutIndex f ℓ - (lbEdges5 f ℓ).length]'(by
        unfold lbCutIndex at *; omega) ∈ lbEdges6 f ℓ := List.getElem_mem _
    rcases lbEdges6_mem.mp hmem with ⟨r, hr⟩
    rw [← hr, Sym2.mem_iff] at hi
    rcases hi with h | h <;> cases h

/-- Every frontier of `lbEdgeOrder f ℓ` has cardinality at most `f`, and the central cut
`lbCutIndex f ℓ` achieves cardinality `f`, so `maxFrontierWidth (lbEdgeOrder f ℓ) = f`. -/
theorem lbEdgeOrder_maxFrontierWidth (f ℓ : ℕ) (hf : 1 ≤ f) :
    maxFrontierWidth (lbEdgeOrder f ℓ) = f := by
  have hle : maxFrontierWidth (lbEdgeOrder f ℓ) ≤ f := by
    rw [maxFrontierWidth_le_iff]
    intro k _
    have hcut_ge : ℓ + f ≤ lbCutIndex f ℓ := by
      simp only [lbCutIndex, lbPrefixEdges, lbEdges1, lbEdges2, List.length_append, List.length_map,
        List.length_finRange]
      omega
    have hno_deg1 : ∀ v ∈ frontier (lbEdgeOrder f ℓ) k,
        v = .leftHub ∨ v = .rightHub ∨ ∃ j : Fin f, v = .front j := by
      intro v hv
      rcases (mem_frontier_iff (lbEdgeOrder f ℓ)).mp hv with ⟨⟨i, hik, hvi⟩, ⟨j, hjk, hvj⟩⟩
      cases v with
      | front t => exact Or.inr (Or.inr ⟨t, rfl⟩)
      | leftHub => exact Or.inl rfl
      | rightHub => exact Or.inr (Or.inl rfl)
      | leftBit r =>
        have hij := lbEdgeList_unique_deg1 (Or.inl ⟨r, rfl⟩) hvi hvj
        have : i.1 = j.1 := congrArg Fin.val hij; omega
      | pend t =>
        have hij := lbEdgeList_unique_deg1 (Or.inr (Or.inl ⟨t, rfl⟩)) hvi hvj
        have : i.1 = j.1 := congrArg Fin.val hij; omega
      | rightBit r =>
        have hij := lbEdgeList_unique_deg1 (Or.inr (Or.inr ⟨r, rfl⟩)) hvi hvj
        have : i.1 = j.1 := congrArg Fin.val hij; omega
    by_cases hk1 : k ≤ ℓ + f - 1
    · let dom : Finset (LBVert f ℓ) :=
        insert .leftHub ((Finset.univ.erase ⟨f - 1, by omega⟩).image .front)
      have hsub : frontier (lbEdgeOrder f ℓ) k ⊆ dom := by
        intro v hv
        rcases (mem_frontier_iff (lbEdgeOrder f ℓ)).mp hv with ⟨⟨i, hik, hvi⟩, _⟩
        rcases hno_deg1 v hv with rfl | rfl | ⟨t, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exfalso; have := rightHub_mem_edgeAt_ge hvi; omega
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩, rfl⟩
          intro ht
          subst ht
          have := front_last_mem_edgeAt_ge hf hvi
          omega
      have hcard : dom.card ≤ f := by
        calc
          dom.card ≤ ((Finset.univ.erase (⟨f - 1, by omega⟩ : Fin f)).image
              (LBVert.front (ℓ := ℓ))).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ.erase (⟨f - 1, by omega⟩ : Fin f)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
          _ = f := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
      exact (Finset.card_le_card hsub).trans hcard
    · by_cases hk2 : k ≤ lbCutIndex f ℓ
      · let dom : Finset (LBVert f ℓ) := Finset.univ.image .front
        have hsub : frontier (lbEdgeOrder f ℓ) k ⊆ dom := by
          intro v hv
          rcases (mem_frontier_iff (lbEdgeOrder f ℓ)).mp hv with ⟨⟨i, hik, hvi⟩, ⟨j, hjk, hvj⟩⟩
          rcases hno_deg1 v hv with rfl | rfl | ⟨t, rfl⟩
          · exfalso; have := leftHub_mem_edgeAt_lt hvj; omega
          · exfalso; have := rightHub_mem_edgeAt_ge hvi; omega
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
        calc
          (frontier (lbEdgeOrder f ℓ) k).card ≤ dom.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin f)).card := Finset.card_image_le
          _ = f := by rw [Finset.card_univ, Fintype.card_fin]
      · let dom : Finset (LBVert f ℓ) :=
          insert .rightHub ((Finset.univ.erase ⟨0, hf⟩).image .front)
        have hsub : frontier (lbEdgeOrder f ℓ) k ⊆ dom := by
          intro v hv
          rcases (mem_frontier_iff (lbEdgeOrder f ℓ)).mp hv with ⟨_, ⟨j, hjk, hvj⟩⟩
          rcases hno_deg1 v hv with rfl | rfl | ⟨t, rfl⟩
          · exfalso; have := leftHub_mem_edgeAt_lt hvj; omega
          · exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩, rfl⟩
            intro ht
            subst ht
            have := front_zero_mem_edgeAt_le hf hvj
            omega
        have hcard : dom.card ≤ f := by
          calc
            dom.card ≤ ((Finset.univ.erase (⟨0, hf⟩ : Fin f)).image
                (LBVert.front (ℓ := ℓ))).card + 1 := Finset.card_insert_le _ _
            _ ≤ (Finset.univ.erase (⟨0, hf⟩ : Fin f)).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
            _ = f := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
        exact (Finset.card_le_card hsub).trans hcard
  have hge : f ≤ maxFrontierWidth (lbEdgeOrder f ℓ) := by
    have hcut_le : lbCutIndex f ℓ ≤ lbEdgeCount f ℓ := le_of_lt (lbCutIndex_lt f ℓ hf)
    have hsub : (Finset.univ : Finset (Fin f)).image (LBVert.front (ℓ := ℓ)) ⊆
        frontier (lbEdgeOrder f ℓ) (lbCutIndex f ℓ) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
      rw [mem_frontier_iff]
      constructor
      · have hidx : ℓ + t.1 < lbEdgeCount f ℓ := by
          simp only [lbEdgeCount, lbEdgeList, lbPrefixEdges, lbSuffixEdges, lbEdges1, lbEdges2,
            List.length_append, List.length_map, List.length_finRange]
          omega
        refine ⟨⟨ℓ + t.1, hidx⟩, ?_, ?_⟩
        · simp only [lbCutIndex, lbPrefixEdges, lbEdges1, lbEdges2, List.length_append,
            List.length_map, List.length_finRange]
          omega
        · rw [edgeAt_lbEdgeOrder]
          have h12 : lbEdgeList f ℓ =
              (lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
                (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ) := by
            simp [lbEdgeList, lbPrefixEdges, List.append_assoc]
          have hlen12 : ℓ + t.1 < (lbEdges1 f ℓ ++ lbEdges2 f ℓ).length := by
            simp [lbEdges1, lbEdges2]
          have hget : (lbEdgeList f ℓ)[ℓ + t.1]'hidx =
              (lbEdges1 f ℓ ++ lbEdges2 f ℓ)[ℓ + t.1]'hlen12 := by
            have hlen : ℓ + t.1 < ((lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
                (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ)).length := by
              rw [← h12]; exact hidx
            have h1 : (lbEdgeList f ℓ)[ℓ + t.1]'hidx =
                ((lbEdges1 f ℓ ++ lbEdges2 f ℓ) ++
                  (lbEdges3 f ℓ ++ lbEdges4 f ℓ ++ lbSuffixEdges f ℓ))[ℓ + t.1]'hlen := by congr 1
            rw [h1, List.getElem_append_left hlen12]
          change LBVert.front t ∈ (lbEdgeList f ℓ)[ℓ + t.1]'hidx
          rw [hget, List.getElem_append_right (by simp [lbEdges1])]
          simp [lbEdges1, lbEdges2]
      · have hidx : lbCutIndex f ℓ + t.1 < lbEdgeCount f ℓ := by
          simp only [lbEdgeCount, lbEdgeList, lbSuffixEdges, lbEdges5, lbCutIndex,
            List.length_append, List.length_map, List.length_finRange]
          omega
        refine ⟨⟨lbCutIndex f ℓ + t.1, hidx⟩, Nat.le_add_right _ _, ?_⟩
        rw [edgeAt_lbEdgeOrder]
        simp only [lbEdgeList, lbCutIndex]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left, lbSuffixEdges]
        rw [List.getElem_append_left (by simp [lbEdges5])]
        simp [lbEdges5]
    have hcard_img :
        ((Finset.univ : Finset (Fin f)).image (LBVert.front (ℓ := ℓ))).card = f := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
        Finset.card_univ, Fintype.card_fin]
    calc
      f = ((Finset.univ : Finset (Fin f)).image (LBVert.front (ℓ := ℓ))).card := hcard_img.symm
      _ ≤ (frontier (lbEdgeOrder f ℓ) (lbCutIndex f ℓ)).card := Finset.card_le_card hsub
      _ ≤ maxFrontierWidth (lbEdgeOrder f ℓ) :=
        card_frontier_le_maxFrontierWidth (lbEdgeOrder f ℓ) hcut_le
  exact le_antisymm hle hge

/-! ### Prefix/Suffix Construction and Myhill–Nerode Width Lower Bound -/

/-- Binary sum identity: `∑_{r : Fin ℓ, D.testBit r} 2 ^ r = D` for `D < 2 ^ ℓ`. -/
private theorem sum_pow_two_testBit (ℓ : ℕ) :
    ∀ D < 2 ^ ℓ, ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ D.testBit r.1), 2 ^ r.1 = D := by
  induction ℓ with
  | zero =>
    intro D hD
    simp only [pow_zero] at hD
    have hD0 : D = 0 := by omega
    subst hD0
    simp
  | succ k ih =>
    intro D hD
    have hdiv : D / 2 < 2 ^ k := by rw [pow_succ] at hD; omega
    have hih := ih (D / 2) hdiv
    let S := Finset.univ.filter (fun r : Fin (k + 1) ↦ D.testBit r.1)
    let S' := Finset.univ.filter (fun r : Fin k ↦ (D / 2).testBit r.1)
    have hS_eq : S = (if D.testBit 0 then {(0 : Fin (k + 1))} else ∅) ∪ S'.image Fin.succ := by
      ext r
      refine Fin.cases ?_ ?_ r
      · simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false]
        split_ifs with h0 <;> simp [h0]
      · intro r'
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Fin.val_succ, Nat.testBit_succ, Fin.succ_inj, exists_eq_right]
        split_ifs with h0
        · simp [Fin.succ_ne_zero]
        · simp
    have hdisj : Disjoint (if D.testBit 0 then {(0 : Fin (k + 1))} else ∅)
        (S'.image Fin.succ) := by
      split_ifs
      · rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨r', _, hr'⟩
        exact Fin.succ_ne_zero r' hr'
      · exact Finset.disjoint_empty_left _
    have hsum_img : ∑ r ∈ S'.image Fin.succ, 2 ^ r.1 = 2 * ∑ r ∈ S', 2 ^ r.1 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective k h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.val_succ, pow_succ, mul_comm]
    change ∑ r ∈ S, 2 ^ r.1 = D
    rw [hS_eq, Finset.sum_union hdisj, hsum_img, hih]
    have hmod : D % 2 = if D.testBit 0 then 1 else 0 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one D with h | h <;> simp [h]
    have hdiv_mod := Nat.div_add_mod D 2
    split_ifs at hmod ⊢ <;> simp <;> omega

/-- Prefix edge subset (as a `Finset (Sym2 (LBVert f ℓ))`) realizing a nonempty subset-partition
`(U, π)` of `Fin f` and total weight `W`. -/
private def lbPrefixEdgeSet (f ℓ : ℕ) (U : Finset (Fin f)) (hU : U.Nonempty)
    (π : Finpartition U) (W : ℕ) : Finset (Sym2 (LBVert f ℓ)) :=
  let j₀ : Fin f := U.min' hU
  let starEdges : Finset (Sym2 (LBVert f ℓ)) :=
    π.parts.biUnion fun B ↦
      if hB : B.Nonempty then
        let a := B.min' hB
        (B.erase a).image fun b ↦ s(.front a, .front b)
      else ∅
  let pendVerts : Finset (Fin f) :=
    U.filter fun j ↦ π.part j = {j} ∧ j ≠ j₀
  let pendEdges : Finset (Sym2 (LBVert f ℓ)) :=
    pendVerts.image fun j ↦ s(.front j, .pend j)
  let baseWeight : ℕ := 1 + U.card + pendVerts.card
  let Δ : ℕ := W - baseWeight
  let bitEdges : Finset (Sym2 (LBVert f ℓ)) :=
    (Finset.univ.filter fun r : Fin ℓ ↦ Δ.testBit r.1).image fun r ↦ s(.leftHub, .leftBit r)
  insert s(.leftHub, .front j₀) (starEdges ∪ pendEdges ∪ bitEdges)

/-- Suffix edge subset (as a `Finset (Sym2 (LBVert f ℓ))`) determined by a hitting set
`S ⊆ Fin f` and binary weight `D < 2 ^ ℓ`. -/
private def lbSuffixEdgeSet (f ℓ : ℕ) (S : Finset (Fin f)) (D : ℕ) :
    Finset (Sym2 (LBVert f ℓ)) :=
  (S.image fun j ↦ s(.rightHub, .front j)) ∪
  ((Finset.univ.filter fun r : Fin ℓ ↦ D.testBit r.1).image fun r ↦ s(.rightHub, .rightBit r))

private theorem lbPrefixEdgeSet_subset_prefix {f ℓ : ℕ} (U : Finset (Fin f)) (hU : U.Nonempty)
    (π : Finpartition U) (W : ℕ) :
    lbPrefixEdgeSet f ℓ U hU π W ⊆ edgesBefore (lbEdgeOrder f ℓ) (lbCutIndex f ℓ) := by
  have hmem_pre : ∀ e ∈ lbPrefixEdges f ℓ, e ∈ edgesBefore (lbEdgeOrder f ℓ) (lbCutIndex f ℓ) := by
    intro e he
    rcases List.getElem_of_mem he with ⟨k, hk, hget⟩
    have hkm : k < lbEdgeCount f ℓ := by
      simp only [lbEdgeCount, lbEdgeList, List.length_append]; omega
    refine (mem_edgesBefore_iff (lbEdgeOrder f ℓ)).mpr ⟨⟨k, hkm⟩, hk, ?_⟩
    rw [edgeAt_lbEdgeOrder]
    simp only [lbEdgeList]
    rw [List.getElem_append_left hk, hget]
  intro e he
  apply hmem_pre
  unfold lbPrefixEdgeSet at he
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [lbPrefixEdges, List.mem_append, lbEdges1_mem, lbEdges2_mem, lbEdges3_mem,
    lbEdges4_mem]
  rcases he with rfl | ((⟨B, _, hB⟩ | ⟨j, _, rfl⟩) | ⟨r, _, rfl⟩)
  · left; left; right; exact ⟨U.min' hU, rfl⟩
  · split_ifs at hB with hBne
    · rcases Finset.mem_image.mp hB with ⟨b, hb, rfl⟩
      rcases Finset.mem_erase.mp hb with ⟨hbne, hbB⟩
      have hle : B.min' hBne ≤ b := Finset.min'_le B b hbB
      have hlt : (B.min' hBne).1 < b.1 :=
        lt_of_le_of_ne hle (fun h ↦ hbne (Fin.ext h).symm)
      right; exact ⟨B.min' hBne, b, hlt, rfl⟩
    · exact absurd hB (Finset.notMem_empty _)
  · left; right; exact ⟨j, rfl⟩
  · left; left; left; exact ⟨r, rfl⟩

private theorem lbSuffixEdgeSet_subset_suffix {f ℓ : ℕ} (S : Finset (Fin f)) (D : ℕ) :
    lbSuffixEdgeSet f ℓ S D ⊆ edgesFrom (lbEdgeOrder f ℓ) (lbCutIndex f ℓ) := by
  have hmem_suf : ∀ e ∈ lbSuffixEdges f ℓ, e ∈ edgesFrom (lbEdgeOrder f ℓ) (lbCutIndex f ℓ) := by
    intro e he
    rcases List.getElem_of_mem he with ⟨k, hk, hget⟩
    have hkm : lbCutIndex f ℓ + k < lbEdgeCount f ℓ := by
      simp only [lbEdgeCount, lbEdgeList, lbCutIndex, List.length_append]; omega
    refine (mem_edgesFrom_iff (lbEdgeOrder f ℓ)).mpr
      ⟨⟨lbCutIndex f ℓ + k, hkm⟩, Nat.le_add_right _ _, ?_⟩
    rw [edgeAt_lbEdgeOrder]
    simp only [lbEdgeList, lbCutIndex]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, hget]
  intro e he
  apply hmem_suf
  unfold lbSuffixEdgeSet at he
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [lbSuffixEdges, List.mem_append, lbEdges5_mem, lbEdges6_mem]
  rcases he with ⟨j, _, rfl⟩ | ⟨r, _, rfl⟩
  · left; exact ⟨j, rfl⟩
  · right; exact ⟨r, rfl⟩

private theorem edgeDom_lbPrefixEdgeSet {f ℓ : ℕ} (U : Finset (Fin f)) (hU : U.Nonempty)
    (π : Finpartition U) (W : ℕ) :
    let j₀ := U.min' hU
    let pendVerts := U.filter fun j ↦ π.part j = {j} ∧ j ≠ j₀
    let Δ := W - (1 + U.card + pendVerts.card)
    edgeDom (lbPrefixEdgeSet f ℓ U hU π W) =
      insert .leftHub
        ((U.image .front) ∪ (pendVerts.image .pend) ∪
          ((Finset.univ.filter fun r : Fin ℓ ↦ Δ.testBit r.1).image .leftBit)) := by
  intro j₀ pendVerts Δ
  ext v
  simp only [mem_edgeDom, lbPrefixEdgeSet, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, hve⟩
    rcases he with rfl | ((⟨B, hB, hBe⟩ | ⟨j, hj, rfl⟩) | ⟨r, hr, rfl⟩)
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨j₀, Finset.min'_mem U hU, rfl⟩))
    · split_ifs at hBe with hBne
      · rcases Finset.mem_image.mp hBe with ⟨b, hb, rfl⟩
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact Or.inr (Or.inl (Or.inl ⟨B.min' hBne, π.subset hB (Finset.min'_mem B hBne), rfl⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨b, π.subset hB (Finset.mem_of_mem_erase hb), rfl⟩))
      · exact absurd hBe (Finset.notMem_empty _)
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inr (Or.inl (Or.inl ⟨j, hj.1, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨j, Finset.mem_filter.mpr hj, rfl⟩))
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  · rintro (rfl | ((⟨j, hjU, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨r, hr, rfl⟩))
    · exact ⟨s(.leftHub, .front j₀), Or.inl rfl, Sym2.mem_mk_left _ _⟩
    · by_cases hjj0 : j = j₀
      · rw [hjj0]
        exact ⟨s(.leftHub, .front j₀), Or.inl rfl, Sym2.mem_mk_right _ _⟩
      · by_cases hsing : π.part j = {j}
        · exact ⟨s(.front j, .pend j), Or.inr (Or.inl (Or.inr ⟨j, ⟨hjU, hsing, hjj0⟩, rfl⟩)),
            Sym2.mem_mk_left _ _⟩
        · have hjB : j ∈ π.part j := π.mem_part_self.mpr hjU
          have hBmem : π.part j ∈ π.parts := π.part_mem.mpr hjU
          have hBne : (π.part j).Nonempty := ⟨j, hjB⟩
          have h2 : ∃ k ∈ π.part j, k ≠ j := by
            by_contra h
            push Not at h
            apply hsing
            ext x
            simp only [Finset.mem_singleton]
            exact ⟨h x, fun hx ↦ hx ▸ hjB⟩
          set a := (π.part j).min' hBne
          by_cases hja : j = a
          · rcases h2 with ⟨k, hkB, hkj⟩
            refine ⟨s(.front a, .front k),
              Or.inr (Or.inl (Or.inl ⟨π.part j, hBmem, ?_⟩)),
              by rw [hja]; exact Sym2.mem_mk_left _ _⟩
            simp only [hBne, ↓reduceDIte, Finset.mem_image]
            exact ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hkj (h.trans hja.symm), hkB⟩, rfl⟩
          · refine ⟨s(.front a, .front j),
              Or.inr (Or.inl (Or.inl ⟨π.part j, hBmem, ?_⟩)), Sym2.mem_mk_right _ _⟩
            simp only [hBne, ↓reduceDIte, Finset.mem_image]
            exact ⟨j, Finset.mem_erase.mpr ⟨hja, hjB⟩, rfl⟩
    · exact ⟨s(.front j, .pend j),
        Or.inr (Or.inl (Or.inr ⟨j, Finset.mem_filter.mp hj, rfl⟩)), Sym2.mem_mk_right _ _⟩
    · exact ⟨s(.leftHub, .leftBit r), Or.inr (Or.inr ⟨r, hr, rfl⟩), Sym2.mem_mk_right _ _⟩

private theorem edgeDom_lbSuffixEdgeSet {f ℓ : ℕ} (S : Finset (Fin f)) (hS : S.Nonempty) (D : ℕ) :
    edgeDom (lbSuffixEdgeSet f ℓ S D) =
      insert .rightHub
        ((S.image .front) ∪
          ((Finset.univ.filter fun r : Fin ℓ ↦ D.testBit r.1).image .rightBit)) := by
  ext v
  simp only [mem_edgeDom, lbSuffixEdgeSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨j, hjS, rfl⟩ | ⟨r, hr, rfl⟩, hve⟩
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, hjS, rfl⟩)
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  · rintro (rfl | ⟨j, hjS, rfl⟩ | ⟨r, hr, rfl⟩)
    · obtain ⟨j, hjS⟩ := hS
      exact ⟨s(.rightHub, .front j), Or.inl ⟨j, hjS, rfl⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨s(.rightHub, .front j), Or.inl ⟨j, hjS, rfl⟩, Sym2.mem_mk_right _ _⟩
    · exact ⟨s(.rightHub, .rightBit r), Or.inr ⟨r, hr, rfl⟩, Sym2.mem_mk_right _ _⟩

/-- Exact total weight of `lbPrefixEdgeSet ∪ lbSuffixEdgeSet`: equals `W + 1 + (S \ U).card + D`
whenever `2 * f + 1 ≤ W`, `W - (1 + U.card + pendVerts.card) < 2 ^ ℓ`, `S.Nonempty`, and
`D < 2 ^ ℓ`. -/
private theorem edgeDomWeight_lbPrefix_union_suffix {f ℓ : ℕ}
    (U : Finset (Fin f)) (hU : U.Nonempty) (π : Finpartition U) (W : ℕ)
    (hW_lo : 2 * f + 1 ≤ W) (hW_hi : W < 2 ^ ℓ)
    (S : Finset (Fin f)) (hS : S.Nonempty) (D : ℕ) (hD : D < 2 ^ ℓ) :
    edgeDomWeight (lbWeight f ℓ) (lbPrefixEdgeSet f ℓ U hU π W ∪ lbSuffixEdgeSet f ℓ S D) =
      W + 1 + (S \ U).card + D := by
  let j₀ := U.min' hU
  let pendVerts := U.filter fun j ↦ π.part j = {j} ∧ j ≠ j₀
  let baseWeight := 1 + U.card + pendVerts.card
  let Δ := W - baseWeight
  let LBits := Finset.univ.filter fun r : Fin ℓ ↦ Δ.testBit r.1
  let RBits := Finset.univ.filter fun r : Fin ℓ ↦ D.testBit r.1
  have hbase_le : baseWeight ≤ W := by
    have hUcard : U.card ≤ f := (Finset.card_le_univ U).trans (by rw [Fintype.card_fin])
    have hpcard : pendVerts.card ≤ U.card := Finset.card_filter_le _ _
    omega
  have hΔ_lt : Δ < 2 ^ ℓ := by omega
  have hdom :
      edgeDom (lbPrefixEdgeSet f ℓ U hU π W ∪ lbSuffixEdgeSet f ℓ S D) =
        ({.leftHub, .rightHub} : Finset (LBVert f ℓ)) ∪
        ((U ∪ (S \ U)).image .front) ∪
        (pendVerts.image .pend) ∪
        (LBits.image .leftBit) ∪
        (RBits.image .rightBit) := by
    rw [edgeDom_union, edgeDom_lbPrefixEdgeSet, edgeDom_lbSuffixEdgeSet S hS D]
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_sdiff]
    constructor
    · rintro ((rfl | ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨r, hr, rfl⟩)) |
        (rfl | ⟨j, hj, rfl⟩ | ⟨r, hr, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, Or.inl hj, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))
      · exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
      · by_cases hjU : j ∈ U
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, Or.inl hjU, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, Or.inr ⟨hj, hjU⟩, rfl⟩)))
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro (((((rfl | rfl) | ⟨j, hj | ⟨hj, _⟩, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨r, hr, rfl⟩) |
        ⟨r, hr, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨j, hj, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨r, hr, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
  rw [edgeDomWeight_eq_sum, hdom]
  have hd1 : Disjoint ({.leftHub, .rightHub} : Finset (LBVert f ℓ))
      ((U ∪ (S \ U)).image .front) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases Finset.mem_image.mp hv2 with ⟨_, _, rfl⟩
    rcases hv1 with h | h <;> cases h
  have hd2 : Disjoint (({.leftHub, .rightHub} : Finset (LBVert f ℓ)) ∪
      ((U ∪ (S \ U)).image .front)) (pendVerts.image .pend) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hv1
    rcases hv1 with (h | h) | ⟨_, _, h⟩ <;> cases h
  have hd3 : Disjoint (({.leftHub, .rightHub} : Finset (LBVert f ℓ)) ∪
      ((U ∪ (S \ U)).image .front) ∪ (pendVerts.image .pend)) (LBits.image .leftBit) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hv1
    rcases hv1 with ((h | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  have hd4 : Disjoint (({.leftHub, .rightHub} : Finset (LBVert f ℓ)) ∪
      ((U ∪ (S \ U)).image .front) ∪ (pendVerts.image .pend) ∪ (LBits.image .leftBit))
      (RBits.image .rightBit) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hv1
    rcases hv1 with (((h | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hs_hubs : ∑ v ∈ ({.leftHub, .rightHub} : Finset (LBVert f ℓ)), lbWeight f ℓ v = 2 := by
    rw [Finset.sum_pair (by intro h; cases h)]; rfl
  have hs_front : ∑ v ∈ (U ∪ (S \ U)).image (LBVert.front (ℓ := ℓ)), lbWeight f ℓ v =
      U.card + (S \ U).card := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by injection h)]
    simp only [lbWeight, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
  have hs_pend : ∑ v ∈ pendVerts.image (LBVert.pend (ℓ := ℓ)), lbWeight f ℓ v = pendVerts.card := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by injection h)]
    simp [lbWeight]
  have hs_lbits : ∑ v ∈ LBits.image (LBVert.leftBit (f := f)), lbWeight f ℓ v = Δ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by injection h)]
    exact sum_pow_two_testBit ℓ Δ hΔ_lt
  have hs_rbits : ∑ v ∈ RBits.image (LBVert.rightBit (f := f)), lbWeight f ℓ v = D := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by injection h)]
    exact sum_pow_two_testBit ℓ D hD
  rw [hs_hubs, hs_front, hs_pend, hs_lbits, hs_rbits]
  omega

/-- Exact connectivity criterion for `lbPrefixEdgeSet ∪ lbSuffixEdgeSet`: connected iff `S` hits
every block of `π`. -/
private theorem isConnected_lbPrefix_union_suffix_iff {f ℓ : ℕ}
    (U : Finset (Fin f)) (hU : U.Nonempty) (π : Finpartition U) (W : ℕ)
    (S : Finset (Fin f)) (hS : S.Nonempty) (D : ℕ) :
    IsConnectedEdgeSet (lowerBoundGraph f ℓ)
      (lbPrefixEdgeSet f ℓ U hU π W ∪ lbSuffixEdgeSet f ℓ S D) ↔
      ∀ B ∈ π.parts, (B ∩ S).Nonempty := by
  let E_p := lbPrefixEdgeSet f ℓ U hU π W
  let E_s := lbSuffixEdgeSet f ℓ S D
  let E := E_p ∪ E_s
  have hE_sub : E ⊆ graphEdges (lowerBoundGraph f ℓ) :=
    Finset.union_subset
      ((lbPrefixEdgeSet_subset_prefix U hU π W).trans
        (edgesBefore_subset_graphEdges (lbEdgeOrder f ℓ) _))
      ((lbSuffixEdgeSet_subset_suffix S D).trans
        (edgesFrom_subset_graphEdges (lbEdgeOrder f ℓ) _))
  have hadj_of_mem : ∀ {x y : LBVert f ℓ}, s(x, y) ∈ E → x ≠ y → (partitionGraph E).Adj x y :=
    fun h hne ↦ partitionGraph_adj.mpr ⟨h, hne⟩
  -- Every vertex in a block `B ∈ π.parts` is connected within `E_p` to every other vertex in `B`.
  have hblock_conn : ∀ B ∈ π.parts, ∀ x ∈ B, ∀ y ∈ B,
      (partitionGraph E).Reachable (.front x) (.front y) := by
    intro B hB x hx y hy
    have hBne : B.Nonempty := ⟨x, hx⟩
    set a := B.min' hBne
    have hax : ∀ z ∈ B, (partitionGraph E).Reachable (.front a) (.front z) := by
      intro z hz
      by_cases hza : z = a
      · subst hza; exact SimpleGraph.Reachable.refl _
      · apply SimpleGraph.Adj.reachable
        apply hadj_of_mem _ (fun h ↦ hza (by injection h with h'; exact h'.symm))
        apply Finset.mem_union_left
        unfold E_p lbPrefixEdgeSet
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨B, hB, ?_⟩
        simp only [hBne, ↓reduceDIte, Finset.mem_image]
        exact ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩, rfl⟩
    exact (hax x hx).symm.trans (hax y hy)
  -- Every vertex in `E_s` reaches `.rightHub`.
  have hsuf_reach : ∀ v ∈ edgeDom E_s, (partitionGraph E).Reachable v .rightHub := by
    intro v hv
    rw [edgeDom_lbSuffixEdgeSet S hS D] at hv
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv
    rcases hv with rfl | ⟨j, hjS, rfl⟩ | ⟨r, hr, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Reachable.symm
      apply SimpleGraph.Adj.reachable
      apply hadj_of_mem _ (by intro h; cases h)
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hjS))
    · apply SimpleGraph.Reachable.symm
      apply SimpleGraph.Adj.reachable
      apply hadj_of_mem _ (by intro h; cases h)
      exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ r, hr⟩)))
  rw [isConnectedEdgeSet_iff]
  constructor
  · rintro ⟨_, hconn⟩ B hB
    obtain ⟨x, hxB⟩ := π.nonempty_of_mem_parts hB
    have hfront_x : LBVert.front x ∈ edgeDom E := by
      rw [edgeDom_union]
      apply Finset.mem_union_left
      rw [edgeDom_lbPrefixEdgeSet]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (π.subset hB hxB))))
    have hrh : LBVert.rightHub ∈ edgeDom E := by
      rw [edgeDom_union]
      apply Finset.mem_union_right
      rw [edgeDom_lbSuffixEdgeSet S hS D]
      exact Finset.mem_insert_self _ _
    have hreach : (partitionGraph E).Reachable (.front x) .rightHub := hconn _ hfront_x _ hrh
    -- Define the closed region `R B` containing all prefix vertices attached to block `B`.
    let j₀ := U.min' hU
    let R : LBVert f ℓ → Prop := fun v ↦
      match v with
      | .front t => t ∈ B
      | .pend t => t ∈ B
      | .leftHub => j₀ ∈ B
      | .leftBit _ => j₀ ∈ B
      | .rightHub => False
      | .rightBit _ => False
    -- Walk from `.front x` (in `R`) to `.rightHub` (not in `R`) must cross an edge leaving `R`,
    -- which can only be `s(.rightHub, .front t)` with `t ∈ B ∩ S`!
    have hstep_exit : ∀ {u v : LBVert f ℓ}, (partitionGraph E).Walk u v → R u → ¬ R v →
        ∃ t ∈ B, t ∈ S := by
      intro u v w
      induction w with
      | nil => intro hu hnu; exact absurd hu hnu
      | @cons u z v hadj _ ih =>
        intro hu hnv
        by_cases hz : R z
        · exact ih hz hnv
        · rw [partitionGraph_adj] at hadj
          have hmem := hadj.1
          rcases Finset.mem_union.mp hmem with hEp | hEs
          · exfalso
            unfold E_p lbPrefixEdgeSet at hEp
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and] at hEp
            rcases hEp with heq | ((⟨C, hC, hCe⟩ | ⟨t, _, heq⟩) | ⟨r, _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hz hu
            · split_ifs at hCe with hCne
              · rcases Finset.mem_image.mp hCe with ⟨b, hb, heq⟩
                have haC : C.min' hCne ∈ C := Finset.min'_mem C hCne
                have hbC : b ∈ C := Finset.mem_of_mem_erase hb
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hCB : C = B := π.eq_of_mem_parts hC hB haC hu
                  exact hz (show b ∈ B from hCB ▸ hbC)
                · have hCB : C = B := π.eq_of_mem_parts hC hB hbC hu
                  exact hz (show C.min' hCne ∈ B from hCB ▸ haC)
              · exact Finset.notMem_empty _ hCe
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hz hu
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hz hu
          · unfold E_s lbSuffixEdgeSet at hEs
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and] at hEs
            rcases hEs with ⟨t, htS, heq⟩ | ⟨r, _, heq⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim hu
              · exact ⟨t, hu, htS⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim hu
    rcases hreach with ⟨w⟩
    obtain ⟨t, htB, htS⟩ := hstep_exit w hxB (fun h ↦ h)
    exact ⟨t, Finset.mem_inter.mpr ⟨htB, htS⟩⟩
  · intro hhit
    refine ⟨hE_sub, ?_⟩
    -- Suffices to show every `v ∈ edgeDom E` reaches `.rightHub`.
    have hall_rh : ∀ v ∈ edgeDom E, (partitionGraph E).Reachable v .rightHub := by
      intro v hv
      rw [edgeDom_union, Finset.mem_union] at hv
      rcases hv with hv_p | hv_s
      · have hfront_rh : ∀ t ∈ U, (partitionGraph E).Reachable (.front t) .rightHub := by
          intro t htU
          have hBmem : π.part t ∈ π.parts := π.part_mem.mpr htU
          obtain ⟨s, hs⟩ := hhit (π.part t) hBmem
          rcases Finset.mem_inter.mp hs with ⟨hsB, hsS⟩
          have hts : (partitionGraph E).Reachable (.front t) (.front s) :=
            hblock_conn (π.part t) hBmem t (π.mem_part_self.mpr htU) s hsB
          have hs_rh : (partitionGraph E).Reachable (.front s) .rightHub :=
            hsuf_reach (.front s) (by
              rw [edgeDom_lbSuffixEdgeSet S hS D]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ hsS)))
          exact hts.trans hs_rh
        have hlh_rh : (partitionGraph E).Reachable .leftHub .rightHub := by
          have h1 : (partitionGraph E).Reachable .leftHub (.front (U.min' hU)) :=
            SimpleGraph.Adj.reachable (hadj_of_mem
              (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) (by intro h; cases h))
          exact h1.trans (hfront_rh _ (Finset.min'_mem U hU))
        rw [edgeDom_lbPrefixEdgeSet] at hv_p
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hv_p
        rcases hv_p with rfl | ((⟨t, htU, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨r, hr, rfl⟩)
        · exact hlh_rh
        · exact hfront_rh t htU
        · have h1 : (partitionGraph E).Reachable (.pend t) (.front t) := by
            apply SimpleGraph.Reachable.symm
            apply SimpleGraph.Adj.reachable
            apply hadj_of_mem _ (by intro h; cases h)
            apply Finset.mem_union_left
            unfold E_p lbPrefixEdgeSet
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_left
            apply Finset.mem_union_right
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht.1, ht.2⟩)
          exact h1.trans (hfront_rh t ht.1)
        · have h1 : (partitionGraph E).Reachable (.leftBit r) .leftHub := by
            apply SimpleGraph.Reachable.symm
            apply SimpleGraph.Adj.reachable
            apply hadj_of_mem _ (by intro h; cases h)
            apply Finset.mem_union_left
            unfold E_p lbPrefixEdgeSet
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_right
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
          exact h1.trans hlh_rh
      · exact hsuf_reach v hv_s
    intro u hu v hv
    exact (hall_rh u hu).trans (hall_rh v hv).symm

/-- **Universal ZDD Width Lower Bound** (`arXiv:1804.02160`, Section 3.2):
For `f ≥ 1`, `ℓ ≥ 1`, `2 * f + 1 ≤ 2 ^ (ℓ - 1)`, **every** ZDD `Z` representing
`forbiddenComponents (lowerBoundGraph f ℓ) (lbWeight f ℓ) (lbThreshold f ℓ)` under
`lbEdgeOrder f ℓ` has width at least `(Nat.bell (f + 1) - 1) * 2 ^ (ℓ - 1)`. -/
theorem lowerBoundGraph_zdd_width_ge (f ℓ : ℕ) (hf : 1 ≤ f) (hℓ : 1 ≤ ℓ)
    (hM : 2 * f + 1 ≤ 2 ^ (ℓ - 1)) (Z : ZDD.{u} (lbEdgeCount f ℓ))
    (hZ : ∀ A : Finset (Fin (lbEdgeCount f ℓ)),
      A ∈ Z.family ↔
        edgeSetOf (lbEdgeOrder f ℓ) A ∈
          forbiddenComponents (lowerBoundGraph f ℓ) (lbWeight f ℓ) (lbThreshold f ℓ)) :
    (Nat.bell (f + 1) - 1) * 2 ^ (ℓ - 1) ≤ Z.width := by
  let M : ℕ := 2 ^ (ℓ - 1)
  have h2M : 2 * M = 2 ^ ℓ := by
    change 2 * 2 ^ (ℓ - 1) = 2 ^ ℓ
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hℓ]
  let c : ℕ := lbCutIndex f ℓ
  let cFin : Fin (lbEdgeCount f ℓ) := ⟨c, lbCutIndex_lt f ℓ hf⟩
  let Dom := (Σ U : ((Finset.univ : Finset (Fin f)).powerset.erase ∅), Finpartition U.1) × Fin M
  let P_of : Dom → Finset (Fin (lbEdgeCount f ℓ)) := fun ⟨⟨⟨U, hU⟩, π⟩, k⟩ ↦
    have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
    indexSetOf (lbEdgeOrder f ℓ) (lbPrefixEdgeSet f ℓ U hUne π (2 * f + 1 + k.1))
  let Q_of : Finset (Fin f) → ℕ → Finset (Fin (lbEdgeCount f ℓ)) := fun S D ↦
    indexSetOf (lbEdgeOrder f ℓ) (lbSuffixEdgeSet f ℓ S D)
  have hP_lt : ∀ d : Dom, ∀ i ∈ P_of d, i.1 < c := by
    rintro ⟨⟨⟨U, hU⟩, π⟩, k⟩ i hi
    have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
    have hmem : edgeAt (lbEdgeOrder f ℓ) i ∈ lbPrefixEdgeSet f ℓ U hUne π (2 * f + 1 + k.1) :=
      (mem_indexSetOf (lbEdgeOrder f ℓ)).mp hi
    have hpre := lbPrefixEdgeSet_subset_prefix U hUne π (2 * f + 1 + k.1) hmem
    rcases (mem_edgesBefore_iff (lbEdgeOrder f ℓ)).mp hpre with ⟨j, hj, hij⟩
    have := edgeAt_injective (lbEdgeOrder f ℓ) hij
    subst this; exact hj
  have hQ_ge : ∀ S D, ∀ i ∈ Q_of S D, c ≤ i.1 := by
    intro S D i hi
    have hmem : edgeAt (lbEdgeOrder f ℓ) i ∈ lbSuffixEdgeSet f ℓ S D :=
      (mem_indexSetOf (lbEdgeOrder f ℓ)).mp hi
    have hsuf := lbSuffixEdgeSet_subset_suffix S D hmem
    rcases (mem_edgesFrom_iff (lbEdgeOrder f ℓ)).mp hsuf with ⟨j, hj, hij⟩
    have := edgeAt_injective (lbEdgeOrder f ℓ) hij
    subst this; exact hj
  -- Exact acceptance characterization for `P_of d ∪ Q_of S D`.
  have hmem_iff : ∀ (d : Dom) (S : Finset (Fin f)) (hS : S.Nonempty) (D : ℕ), D < 2 ^ ℓ →
      (Z.AcceptPath (Z.evalPrefix c (P_of d)) (Q_of S D) ↔
        (∀ B ∈ d.1.2.parts, (B ∩ S).Nonempty) ∧
        (2 * f + 1 + d.2.1) + 1 + (S \ d.1.1.1).card + D < lbThreshold f ℓ) := by
    rintro ⟨⟨⟨U, hU⟩, π⟩, k⟩ S hS D hD
    have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
    rw [← Z.mem_family_union_iff_evalPrefix c (hP_lt (⟨⟨U, hU⟩, π⟩, k)) (hQ_ge S D), hZ,
      mem_forbiddenComponents_iff]
    have hE_eq : edgeSetOf (lbEdgeOrder f ℓ) (P_of ⟨⟨⟨U, hU⟩, π⟩, k⟩ ∪ Q_of S D) =
        lbPrefixEdgeSet f ℓ U hUne π (2 * f + 1 + k.1) ∪ lbSuffixEdgeSet f ℓ S D := by
      have hU_eq : edgeSetOf (lbEdgeOrder f ℓ) (P_of (⟨⟨U, hU⟩, π⟩, k) ∪ Q_of S D) =
          edgeSetOf (lbEdgeOrder f ℓ) (P_of (⟨⟨U, hU⟩, π⟩, k)) ∪
            edgeSetOf (lbEdgeOrder f ℓ) (Q_of S D) := by
        ext e
        simp only [mem_edgeSetOf_iff, Finset.mem_union, or_and_right, exists_or]
      rw [hU_eq, edgeSetOf_indexSetOf (lbEdgeOrder f ℓ)
            ((lbPrefixEdgeSet_subset_prefix U hUne π _).trans
              (edgesBefore_subset_graphEdges (lbEdgeOrder f ℓ) _)),
          edgeSetOf_indexSetOf (lbEdgeOrder f ℓ)
            ((lbSuffixEdgeSet_subset_suffix S D).trans
              (edgesFrom_subset_graphEdges (lbEdgeOrder f ℓ) _))]
    rw [hE_eq]
    have hne : (lbPrefixEdgeSet f ℓ U hUne π (2 * f + 1 + k.1) ∪
        lbSuffixEdgeSet f ℓ S D).Nonempty := by
      apply Finset.Nonempty.inl
      unfold lbPrefixEdgeSet
      exact Finset.insert_nonempty _ _
    have hW_lt : 2 * f + 1 + k.1 < 2 ^ ℓ := by
      have hk := k.2; omega
    rw [isConnected_lbPrefix_union_suffix_iff U hUne π _ S hS D,
      edgeDomWeight_lbPrefix_union_suffix U hUne π _ (by omega) hW_lt S hS D hD]
    simp [hne]
  -- Every `d : Dom` reaches a level-`cFin` node (witnessed by `Q_of Finset.univ 0`, which contains
  -- `cFin = s(.rightHub, .front ⟨0, hf⟩)`).
  have hnode : ∀ d : Dom, ∃ α ∈ Z.levelNodes cFin, Z.evalPrefix c (P_of d) = .nonTerm α := by
    intro d
    have huniv_ne : (Finset.univ : Finset (Fin f)).Nonempty := ⟨⟨0, hf⟩, Finset.mem_univ _⟩
    have hc_mem : cFin ∈ Q_of Finset.univ 0 := by
      rw [mem_indexSetOf, edgeAt_lbCutIndex f ℓ hf]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hacc : Z.AcceptPath (Z.evalPrefix c (P_of d)) (Q_of Finset.univ 0) := by
      rw [hmem_iff d Finset.univ huniv_ne 0 (by positivity)]
      refine ⟨fun B hB ↦ ?_, ?_⟩
      · obtain ⟨x, hx⟩ := d.1.2.nonempty_of_mem_parts hB
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_univ x⟩⟩
      · have hcard : (Finset.univ \ d.1.1.1).card ≤ f :=
          (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
        have hk := d.2.2
        unfold lbThreshold
        omega
    obtain ⟨α, hαeq, hαlab⟩ := Z.exists_levelNode_of_evalPrefix cFin hc_mem hacc
    exact ⟨α, ZDD.mem_levelNodes.mpr hαlab, hαeq⟩
  choose φ hφ_mem hφ_eq using hnode
  have hinj : Function.Injective φ := by
    rintro d₁ d₂ hφ
    have heval : Z.evalPrefix c (P_of d₁) = Z.evalPrefix c (P_of d₂) := by
      rw [hφ_eq d₁, hφ_eq d₂, hφ]
    -- Step 1: Equal hitting-set families (`D = 0`) imply `d₁.1 = d₂.1`.
    have hhit_eq : ∀ (S : Finset (Fin f)), S.Nonempty →
        ((∀ B ∈ d₁.1.2.parts, (B ∩ S).Nonempty) ↔ (∀ B ∈ d₂.1.2.parts, (B ∩ S).Nonempty)) := by
      intro S hS
      have h1 := hmem_iff d₁ S hS 0 (by positivity)
      have h2 := hmem_iff d₂ S hS 0 (by positivity)
      have hw1 : (2 * f + 1 + d₁.2.1) + 1 + (S \ d₁.1.1.1).card < lbThreshold f ℓ := by
        have hc : (S \ d₁.1.1.1).card ≤ f :=
          (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
        have hk := d₁.2.2; unfold lbThreshold; omega
      have hw2 : (2 * f + 1 + d₂.2.1) + 1 + (S \ d₂.1.1.1).card < lbThreshold f ℓ := by
        have hc : (S \ d₂.1.1.1).card ≤ f :=
          (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
        have hk := d₂.2.2; unfold lbThreshold; omega
      rw [heval] at h1
      have heqv := h1.symm.trans h2
      simpa only [Nat.add_zero, hw1, hw2, and_true] using heqv
    have hsub_parts : ∀ (x y : Σ U : ((Finset.univ : Finset (Fin f)).powerset.erase ∅),
        Finpartition U.1),
        (∀ S : Finset (Fin f), S.Nonempty →
          ((∀ B ∈ x.2.parts, (B ∩ S).Nonempty) ↔ (∀ B ∈ y.2.parts, (B ∩ S).Nonempty))) →
        x.2.parts ⊆ y.2.parts := by
      intro x y hxy B hB
      by_cases hBuniv : B = Finset.univ
      · subst hBuniv
        have hy_all : ∀ j : Fin f, ∀ C ∈ y.2.parts, j ∈ C := by
          intro j C hC
          have hx_sing : ∀ A ∈ x.2.parts, (A ∩ {j}).Nonempty := by
            intro A hA
            have hAeq : A = Finset.univ := by
              by_contra hne
              obtain ⟨t, ht⟩ := x.2.nonempty_of_mem_parts hA
              exact Finset.disjoint_left.mp (x.2.disjoint hA hB hne) ht (Finset.mem_univ t)
            subst hAeq
            exact ⟨j, by simp⟩
          obtain ⟨t, ht⟩ := (hxy {j} (Finset.singleton_nonempty j)).mp hx_sing C hC
          rcases Finset.mem_inter.mp ht with ⟨htC, htj⟩
          rw [Finset.mem_singleton.mp htj] at htC
          exact htC
        have hy_ne : y.1.1.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp y.1.2).1
        obtain ⟨j₀, hj₀⟩ := hy_ne
        have hC_mem : y.2.part j₀ ∈ y.2.parts := y.2.part_mem.mpr hj₀
        have hC_eq : y.2.part j₀ = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true]; exact hy_all j _ hC_mem
        exact Eq.subst (motive := fun S ↦ S ∈ y.2.parts) hC_eq hC_mem
      · have hSne : (Finset.univ \ B).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          exact hBuniv (Finset.Subset.antisymm (Finset.subset_univ _) h)
        have hnx : ¬ ∀ A ∈ x.2.parts, (A ∩ (Finset.univ \ B)).Nonempty := by
          intro hall
          obtain ⟨t, ht⟩ := hall B hB
          rcases Finset.mem_inter.mp ht with ⟨htB, htS⟩
          exact (Finset.mem_sdiff.mp htS).2 htB
        have hny : ¬ ∀ C ∈ y.2.parts, (C ∩ (Finset.univ \ B)).Nonempty :=
          fun hy ↦ hnx ((hxy _ hSne).mpr hy)
        push Not at hny
        rcases hny with ⟨C, hCy, hCempty⟩
        have hCsubB : C ⊆ B := by
          intro t htC
          by_contra htB
          have : t ∈ C ∩ (Finset.univ \ B) :=
            Finset.mem_inter.mpr ⟨htC, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htB⟩⟩
          rw [hCempty] at this
          exact Finset.notMem_empty t this
        have hCne_univ : C ≠ Finset.univ := fun h ↦
          hBuniv (Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ hCsubB))
        have hSneC : (Finset.univ \ C).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          exact hCne_univ (Finset.Subset.antisymm (Finset.subset_univ _) h)
        have hnyC : ¬ ∀ D ∈ y.2.parts, (D ∩ (Finset.univ \ C)).Nonempty := by
          intro hall
          obtain ⟨t, ht⟩ := hall C hCy
          rcases Finset.mem_inter.mp ht with ⟨htC, htS⟩
          exact (Finset.mem_sdiff.mp htS).2 htC
        have hnxC : ¬ ∀ A ∈ x.2.parts, (A ∩ (Finset.univ \ C)).Nonempty :=
          fun hx ↦ hnyC ((hxy _ hSneC).mp hx)
        push Not at hnxC
        rcases hnxC with ⟨A, hAx, hAempty⟩
        have hAsubC : A ⊆ C := by
          intro t htA
          by_contra htC
          have : t ∈ A ∩ (Finset.univ \ C) :=
            Finset.mem_inter.mpr ⟨htA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩⟩
          rw [hAempty] at this
          exact Finset.notMem_empty t this
        have hAB : A = B := by
          by_contra hne
          obtain ⟨t, htA⟩ := x.2.nonempty_of_mem_parts hAx
          exact Finset.disjoint_left.mp (x.2.disjoint hAx hB hne) htA (hCsubB (hAsubC htA))
        have hBC : B = C := Finset.Subset.antisymm (hAB ▸ hAsubC) hCsubB
        rwa [hBC]
    have hparts_eq : d₁.1.2.parts = d₂.1.2.parts :=
      Finset.Subset.antisymm (hsub_parts d₁.1 d₂.1 hhit_eq)
        (hsub_parts d₂.1 d₁.1 (fun S hS ↦ (hhit_eq S hS).symm))
    have hU_eq : d₁.1.1.1 = d₂.1.1.1 := by
      rw [← d₁.1.2.biUnion_parts, ← d₂.1.2.biUnion_parts, hparts_eq]
    have hd1_eq : d₁.1 = d₂.1 := by
      refine Sigma.ext (Subtype.ext hU_eq) ?_
      have hheq : ∀ (U₁ U₂ : Finset (Fin f)) (hU : U₁ = U₂) (P₁ : Finpartition U₁)
          (P₂ : Finpartition U₂), P₁.parts = P₂.parts → HEq P₁ P₂ := by
        rintro U₁ _ rfl P₁ P₂ hp
        exact heq_of_eq (Finpartition.ext hp)
      exact hheq _ _ hU_eq _ _ hparts_eq
    -- Step 2: Equal weights via threshold suffix `Q_of U (L - 1 - W_max)`.
    have hk_eq : d₁.2 = d₂.2 := by
      by_contra hkne
      have hval_ne : d₁.2.1 ≠ d₂.2.1 := fun h ↦ hkne (Fin.ext h)
      have hcmp : ∀ (a b : Dom), a.1 = b.1 → Z.evalPrefix c (P_of a) = Z.evalPrefix c (P_of b) →
          ¬ a.2.1 < b.2.1 := by
        intro a b hab hev hlt
        set U := a.1.1.1
        have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp a.1.1.2).1
        have hbk : b.2.1 < M := b.2.2
        have hL_eq : lbThreshold f ℓ = 2 * f + 1 + 2 * M := rfl
        let D : ℕ := 2 * M - 1 - b.2.1
        have hD_lt : D < 2 ^ ℓ := by dsimp only [D]; omega
        have h1 := hmem_iff a U hUne D hD_lt
        have h2 := hmem_iff b U hUne D hD_lt
        rw [hev] at h1
        have heqv := h1.symm.trans h2
        have hhit_a : ∀ B ∈ a.1.2.parts, (B ∩ U).Nonempty := by
          intro B hB
          obtain ⟨t, ht⟩ := a.1.2.nonempty_of_mem_parts hB
          exact ⟨t, Finset.mem_inter.mpr ⟨ht, a.1.2.subset hB ht⟩⟩
        have hwa : (2 * f + 1 + a.2.1) + 1 + (U \ a.1.1.1).card + D < lbThreshold f ℓ := by
          have hs0 : (U \ a.1.1.1).card = 0 := by simp [U]
          rw [hs0, hL_eq]; dsimp only [D]; omega
        have hwb : ¬ (2 * f + 1 + b.2.1) + 1 + (U \ b.1.1.1).card + D < lbThreshold f ℓ := by
          have hUb : U = b.1.1.1 := congrArg (fun x ↦ x.1.1) hab
          have hs0 : (U \ b.1.1.1).card = 0 := by rw [hUb]; simp
          rw [hs0, hL_eq]; dsimp only [D]; omega
        exact hwb (heqv.mp ⟨hhit_a, hwa⟩).2
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hcmp d₁ d₂ hd1_eq heval hlt
      · exact hcmp d₂ d₁ hd1_eq.symm heval.symm hgt
    exact Prod.ext hd1_eq hk_eq
  calc
    (Nat.bell (f + 1) - 1) * 2 ^ (ℓ - 1)
        = Fintype.card Dom := by
          rw [Fintype.card_prod,
            card_nonempty_subset_finpartition_eq (Finset.univ : Finset (Fin f)),
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    _ = Fintype.card {α : Z.Node // α ∈ Finset.univ.image φ} := by
          have h1 : (Finset.univ.image φ).card = Fintype.card Dom := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          rw [Fintype.card_coe, h1]
    _ ≤ (Z.levelNodes cFin).card := by
          rw [Fintype.card_coe]
          refine Finset.card_le_card fun α hα ↦ ?_
          rcases Finset.mem_image.mp hα with ⟨d, _, rfl⟩
          exact hφ_mem d
    _ ≤ Z.width := Z.card_levelNodes_le_width cFin

/-- **Refutation of Literal Lemma 1** (`arXiv:1804.02160`, Section 3.2, `main.tex:322-324`):
No constant `C : ℕ` satisfies `Z.width ≤ C * Nat.bell (maxFrontierWidth edgeOrder) * L` across all
finite graphs, edge orderings, positive integer vertex weights, thresholds `1 ≤ L`, and ZDDs `Z`
representing `forbiddenComponents G p L`. -/
theorem literal_lemma1_false :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (m : ℕ) (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ),
      (∀ v, 1 ≤ p v) →
      ∀ (L : ℕ), 1 ≤ L →
      ∀ (Z : ZDD.{0} m),
        (∀ A : Finset (Fin m), A ∈ Z.family ↔ edgeSetOf edgeOrder A ∈ forbiddenComponents G p L) →
        Z.width ≤ C * Nat.bell (maxFrontierWidth edgeOrder) * L := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf1, hBell⟩ := exists_bell_succ_gt_mul (4 * C + 2)
  let ℓ : ℕ := 2 * f + 2
  have hℓ1 : 1 ≤ ℓ := by omega
  have hM : 2 * f + 1 ≤ 2 ^ (ℓ - 1) := by
    have hlt : 2 * f + 1 < 2 ^ (2 * f + 1) := Nat.lt_two_pow_self
    exact le_of_lt (by simpa [ℓ] using hlt)
  let Z := forbiddenZDD (lbEdgeOrder f ℓ) (lbWeight f ℓ) (lbThreshold f ℓ)
  have hupper := hC (LBVert f ℓ) (lowerBoundGraph f ℓ) (lbEdgeCount f ℓ) (lbEdgeOrder f ℓ)
    (lbWeight f ℓ) (lbWeight_pos f ℓ) (lbThreshold f ℓ) (lbThreshold_pos f ℓ) Z
    (forbiddenZDD_mem_family_iff (lbEdgeOrder f ℓ) (lbWeight f ℓ) (lbThreshold f ℓ))
  rw [lbEdgeOrder_maxFrontierWidth f ℓ hf1] at hupper
  have hlower := lowerBoundGraph_zdd_width_ge f ℓ hf1 hℓ1 hM Z
    (forbiddenZDD_mem_family_iff (lbEdgeOrder f ℓ) (lbWeight f ℓ) (lbThreshold f ℓ))
  have hL_le : lbThreshold f ℓ ≤ 3 * 2 ^ (ℓ - 1) := by
    unfold lbThreshold; omega
  have hBell_pos : 1 ≤ Nat.bell f := by
    have := bell_mono (Nat.zero_le f)
    rwa [Nat.bell_zero] at this
  have hstrict : 3 * C * Nat.bell f < Nat.bell (f + 1) - 1 := by
    have hsplit : (4 * C + 2) * Nat.bell f = 3 * C * Nat.bell f + (C + 2) * Nat.bell f := by ring
    have hge2 : 2 ≤ (C + 2) * Nat.bell f :=
      calc
        2 = 2 * 1 := by omega
        _ ≤ (C + 2) * Nat.bell f := Nat.mul_le_mul (by omega) hBell_pos
    omega
  have hM_pos : 0 < 2 ^ (ℓ - 1) := by positivity
  have h1 : C * Nat.bell f * lbThreshold f ℓ ≤ (3 * C * Nat.bell f) * 2 ^ (ℓ - 1) := by
    calc
      C * Nat.bell f * lbThreshold f ℓ ≤ C * Nat.bell f * (3 * 2 ^ (ℓ - 1)) :=
        Nat.mul_le_mul_left _ hL_le
      _ = (3 * C * Nat.bell f) * 2 ^ (ℓ - 1) := by ring
  have h2 : (3 * C * Nat.bell f) * 2 ^ (ℓ - 1) < (Nat.bell (f + 1) - 1) * 2 ^ (ℓ - 1) :=
    Nat.mul_lt_mul_of_pos_right hstrict hM_pos
  have hlt := lt_of_le_of_lt h1 h2
  omega

/-- Unconditional non-vacuity witness for the lower-bound family (`f = 1, ℓ = 3`):
`maxFrontierWidth = 1`, positive weights, `L = 11`, and `Z.width ≥ 4`. -/
theorem lowerBoundGraph_nonvacuity_witness :
    maxFrontierWidth (lbEdgeOrder 1 3) = 1 ∧
      (∀ v, 1 ≤ lbWeight 1 3 v) ∧
      lbThreshold 1 3 = 11 ∧
      4 ≤ (forbiddenZDD (lbEdgeOrder 1 3) (lbWeight 1 3) (lbThreshold 1 3)).width := by
  refine ⟨lbEdgeOrder_maxFrontierWidth 1 3 le_rfl, lbWeight_pos 1 3, by decide, ?_⟩
  have h := lowerBoundGraph_zdd_width_ge 1 3 le_rfl (by omega) (by decide)
    (forbiddenZDD (lbEdgeOrder 1 3) (lbWeight 1 3) (lbThreshold 1 3))
    (forbiddenZDD_mem_family_iff (lbEdgeOrder 1 3) (lbWeight 1 3) (lbThreshold 1 3))
  simpa [Nat.bell_two] using h

end Papers.arxiv_1804_02160

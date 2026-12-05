module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Blair D. Sullivan, Andrew van
   der Poel, "Mining Maximal Induced Bicliques using Odd Cycle Transversals", arXiv:1810.11421,
   https://arxiv.org/abs/1810.11421. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11421.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Bipartite Graph Family for Zhang et al.'s `iMBEA` Algorithm

This module formalizes Appendix A (`app:zhang`, Figure 5 `fig:mbeafamily`, `main.tex:799-837`) of
Kloster, Sullivan, and van der Poel (`arXiv:1810.11421`): the bipartite family `mbeaExtremalGraph k`
consisting of a matching of size `k` (`a_i — b_i`) together with an apex vertex `b_k` adjacent to
every `a_i`.

## Main definitions

- `Papers.arxiv_1810_11421.mbeaExtremalGraph`: the bipartite graph on `Fin k ⊕ Fin (k + 1)`
  consisting of a matching plus an apex vertex adjacent to the smaller side.
- `Papers.arxiv_1810_11421.imbeaExpansionLeaves`: the set of pruned search-tree expansion pairs
  `(i, j)` (`0 < i < k - 1`, `i < j < k`) where `iMBEA` expands `{a_i} × {b_i, b_k}` with `a_j`.

## Main results

- `Papers.arxiv_1810_11421.mbeaExtremalGraph_isBipartiteWith`: bipartiteness with side sizes
  `k` and `k + 1`.
- `Papers.arxiv_1810_11421.mibCount_mbeaExtremalGraph`: for `k ≥ 2`, the graph has exactly
  `k + 1` maximal induced bicliques.
- `Papers.arxiv_1810_11421.card_imbeaExpansionLeaves`: the number of pruned search-tree leaves is
  `(k - 2) * (k - 1) / 2`.
- `Papers.arxiv_1810_11421.imbeaExpansionLeaves_omega_bound`: for every `k ≥ 4`,
  `16 * #(imbeaExpansionLeaves k) ≥ mibCount (mbeaExtremalGraph k) * |V|`, establishing the
  `Ω(B * n)` leaf lower bound (and hence the corrected `O(B * n * m)` complexity of `iMBEA`).
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph

/-- The extremal bipartite graph from Appendix A (`fig:mbeafamily`) with `k` left vertices
`a_0, …, a_{k-1}` and `k + 1` right vertices `b_0, …, b_k`: each `a_i` is adjacent to `b_i` and to
the apex `b_k`. -/
def mbeaExtremalGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin (k + 1)) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j => j = i.castSucc ∨ j = Fin.last k
    | .inr j, .inl i => j = i.castSucc ∨ j = Fin.last k
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Adjacency characterization for `mbeaExtremalGraph k`. -/
theorem mbeaExtremalGraph_adj_iff (k : ℕ) (u v : Fin k ⊕ Fin (k + 1)) :
    (mbeaExtremalGraph k).Adj u v ↔
      match u, v with
      | .inl i, .inr j => j = i.castSucc ∨ j = Fin.last k
      | .inr j, .inl i => j = i.castSucc ∨ j = Fin.last k
      | _, _ => False := by
  rfl

instance instDecidableRelMbeaExtremalGraph (k : ℕ) :
    DecidableRel (mbeaExtremalGraph k).Adj := fun u v ↦ by
  rw [mbeaExtremalGraph_adj_iff]
  cases u <;> cases v <;> infer_instance

/-- Left side `{a_0, …, a_{k-1}}` of `mbeaExtremalGraph k`. -/
def mbeaLeft (k : ℕ) : Finset (Fin k ⊕ Fin (k + 1)) :=
  Finset.univ.image Sum.inl

/-- Right side `{b_0, …, b_k}` of `mbeaExtremalGraph k`. -/
def mbeaRight (k : ℕ) : Finset (Fin k ⊕ Fin (k + 1)) :=
  Finset.univ.image Sum.inr

theorem mbeaExtremalGraph_isBipartiteWith (k : ℕ) :
    (mbeaExtremalGraph k).IsBipartiteWith (mbeaLeft k : Set _) (mbeaRight k : Set _) where
  disjoint := Set.disjoint_left.mpr fun x hxL hxR => by
    simp only [mbeaLeft, mbeaRight, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hxL hxR
    obtain ⟨_, rfl⟩ := hxL
    obtain ⟨_, h⟩ := hxR
    exact Sum.inr_ne_inl h
  mem_of_adj := fun u v huv => by
    cases u with
    | inl i =>
      cases v with
      | inl _ => exact False.elim huv
      | inr j =>
        left
        simp [mbeaLeft, mbeaRight]
    | inr j =>
      cases v with
      | inl i =>
        right
        simp [mbeaLeft, mbeaRight]
      | inr _ => exact False.elim huv

theorem card_mbeaLeft (k : ℕ) : (mbeaLeft k).card = k := by
  rw [mbeaLeft, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin]

theorem card_mbeaRight (k : ℕ) : (mbeaRight k).card = k + 1 := by
  rw [mbeaRight, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_fin]

/-- Every vertex `a_i` has exactly two neighbors: `b_i` and the apex `b_k`. -/
theorem neighborFinset_mbeaExtremalGraph_inl (k : ℕ) (i : Fin k) :
    (mbeaExtremalGraph k).neighborFinset (.inl i) = {.inr i.castSucc, .inr (Fin.last k)} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases v with
  | inl _ => simp [mbeaExtremalGraph]
  | inr j => simp [mbeaExtremalGraph]

/-- `mbeaExtremalGraph k` has exactly `2 * k` edges. -/
theorem card_edgeFinset_mbeaExtremalGraph (k : ℕ) :
    (mbeaExtremalGraph k).edgeFinset.card = 2 * k := by
  have hbip := mbeaExtremalGraph_isBipartiteWith k
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
  rw [← hsum]
  calc ∑ v ∈ mbeaLeft k, (mbeaExtremalGraph k).degree v
      = ∑ i : Fin k, (mbeaExtremalGraph k).degree (.inl i) := by
          rw [mbeaLeft, Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
    _ = ∑ _i : Fin k, 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← (mbeaExtremalGraph k).card_neighborFinset_eq_degree,
            neighborFinset_mbeaExtremalGraph_inl, Finset.card_pair]
          intro h
          have hfin : i.castSucc = Fin.last k := Sum.inr_injective h
          have hlt := i.isLt
          have hval := congrArg Fin.val hfin
          simp at hval
          omega
    _ = 2 * k := by simp [mul_comm]

/-- The matching MIB `{a_i} × {b_i, b_k}` for each `i : Fin k`. -/
def mbeaMatchingMib (k : ℕ) (i : Fin k) : Sym2 (Finset (Fin k ⊕ Fin (k + 1))) :=
  s({.inl i}, {.inr i.castSucc, .inr (Fin.last k)})

/-- The apex MIB `{a_0, …, a_{k-1}} × {b_k}`. -/
def mbeaApexMib (k : ℕ) : Sym2 (Finset (Fin k ⊕ Fin (k + 1))) :=
  s(mbeaLeft k, {.inr (Fin.last k)})

theorem mbeaMatchingMib_isMIB (k : ℕ) (i : Fin k) :
    IsMaximalInducedBiclique (mbeaExtremalGraph k)
      {.inl i} {.inr i.castSucc, .inr (Fin.last k)} := by
  rw [isMaximalInducedBiclique_iff]
  refine ⟨⟨Finset.singleton_nonempty _, Finset.insert_nonempty _ _, by simp, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact False.elim hadj
  · intro a ha b hb
    rw [Finset.mem_singleton.mp ha]
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hb']; exact Or.inr rfl
  · intro v hvA _ hvCB
    have hadj1 : (mbeaExtremalGraph k).Adj v (.inr i.castSucc) :=
      mem_commonNeigh.mp hvCB _ (Finset.mem_insert_self _ _)
    cases v with
    | inr _ => exact False.elim hadj1
    | inl i' =>
      rcases hadj1 with h1 | h2
      · have heq : i = i' := Fin.ext (by simpa using congrArg Fin.val h1)
        exact hvA (by simp [heq])
      · have hval := congrArg Fin.val h2
        simp at hval
        omega
  · intro v hvB _ hvCA
    have hadj : (mbeaExtremalGraph k).Adj v (.inl i) :=
      mem_commonNeigh.mp hvCA _ (Finset.mem_singleton_self _)
    cases v with
    | inl _ => exact False.elim hadj
    | inr j =>
      rcases hadj with rfl | rfl
      · exact hvB (Finset.mem_insert_self _ _)
      · exact hvB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem mbeaApexMib_isMIB {k : ℕ} (hk : 2 ≤ k) :
    IsMaximalInducedBiclique (mbeaExtremalGraph k) (mbeaLeft k) {.inr (Fin.last k)} := by
  rw [isMaximalInducedBiclique_iff]
  have hne : (mbeaLeft k).Nonempty := ⟨.inl ⟨0, by omega⟩, by simp [mbeaLeft]⟩
  refine ⟨⟨hne, Finset.singleton_nonempty _, ?_, by simp, ?_⟩, ?_, ?_⟩
  · intro x hx y hy _ hadj
    simp only [mbeaLeft, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hx hy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact False.elim hadj
  · intro a ha b hb
    rw [Finset.mem_singleton.mp hb]
    simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    exact Or.inr rfl
  · intro v hvA _ hvCB
    have hadj : (mbeaExtremalGraph k).Adj v (.inr (Fin.last k)) :=
      mem_commonNeigh.mp hvCB _ (Finset.mem_singleton_self _)
    cases v with
    | inr _ => exact False.elim hadj
    | inl i => exact hvA (by simp [mbeaLeft])
  · intro v hvB _ hvCA
    cases v with
    | inl _ =>
      have hadj := mem_commonNeigh.mp hvCA (.inl ⟨0, by omega⟩) (by simp [mbeaLeft])
      exact False.elim hadj
    | inr j =>
      have hjne : j ≠ Fin.last k := fun h ↦ hvB (by simp [h])
      have hjval : j.1 ≠ k := fun h ↦ hjne (Fin.ext (by simpa using h))
      have hjlt : j.1 < k := by have := j.isLt; omega
      by_cases h0 : j.1 = 0
      · have hadj := mem_commonNeigh.mp hvCA (.inl ⟨1, by omega⟩) (by simp [mbeaLeft])
        rcases hadj with h1 | h2
        · have hval : j.1 = 1 := by simpa only [Fin.val_castSucc] using congrArg Fin.val h1
          omega
        · exact hjne h2
      · have hadj := mem_commonNeigh.mp hvCA (.inl ⟨0, by omega⟩) (by simp [mbeaLeft])
        rcases hadj with h1 | h2
        · have hval : j.1 = 0 := by simpa only [Fin.val_castSucc] using congrArg Fin.val h1
          omega
        · exact hjne h2

/-- Complete classification of MIBs of `mbeaExtremalGraph k` for `k ≥ 2`: they are exactly the
`k` matching MIBs and the single apex MIB. -/
theorem mibSet_mbeaExtremalGraph {k : ℕ} (hk : 2 ≤ k) :
    mibSet (mbeaExtremalGraph k) =
      insert (mbeaApexMib k) (Finset.univ.image (mbeaMatchingMib k)) := by
  ext e
  induction e using Sym2.ind with
  | _ A B =>
    rw [mem_mibSet]
    constructor
    · intro hM
      -- Since the graph is bipartite, one side is contained in mbeaLeft and the other in mbeaRight
      obtain ⟨a₀, ha₀⟩ := hM.biclique.left_nonempty
      obtain ⟨b₀, hb₀⟩ := hM.biclique.right_nonempty
      have hside : (A ⊆ mbeaLeft k ∧ B ⊆ mbeaRight k) ∨
          (A ⊆ mbeaRight k ∧ B ⊆ mbeaLeft k) := by
        cases a₀ with
        | inl i₀ =>
          left
          have hB : B ⊆ mbeaRight k := fun b hb => by
            have hadj := hM.biclique.complete (.inl i₀) ha₀ b hb
            cases b with
            | inl _ => exact False.elim hadj
            | inr _ => simp [mbeaRight]
          have hA : A ⊆ mbeaLeft k := fun a ha => by
            have hb₀R := hB hb₀
            simp only [mbeaRight, Finset.mem_image, Finset.mem_univ, true_and] at hb₀R
            obtain ⟨j₀, hj₀⟩ := hb₀R
            have hadj := hM.biclique.complete a ha b₀ hb₀
            rw [← hj₀] at hadj
            cases a with
            | inl _ => simp [mbeaLeft]
            | inr _ => exact False.elim hadj
          exact ⟨hA, hB⟩
        | inr j₀ =>
          right
          have hB : B ⊆ mbeaLeft k := fun b hb => by
            have hadj := hM.biclique.complete (.inr j₀) ha₀ b hb
            cases b with
            | inr _ => exact False.elim hadj
            | inl _ => simp [mbeaLeft]
          have hA : A ⊆ mbeaRight k := fun a ha => by
            have hb₀L := hB hb₀
            simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at hb₀L
            obtain ⟨i₀, hi₀⟩ := hb₀L
            have hadj := hM.biclique.complete a ha b₀ hb₀
            rw [← hi₀] at hadj
            cases a with
            | inr _ => simp [mbeaRight]
            | inl _ => exact False.elim hadj
          exact ⟨hA, hB⟩
      have hclassify : ∀ X Y : Finset (Fin k ⊕ Fin (k + 1)),
          IsMaximalInducedBiclique (mbeaExtremalGraph k) X Y →
          X ⊆ mbeaLeft k → Y ⊆ mbeaRight k →
          s(X, Y) = mbeaApexMib k ∨ ∃ i : Fin k, s(X, Y) = mbeaMatchingMib k i := by
        intro X Y hXY hXL hYR
        by_cases hcard : X.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
          have hxL : x ∈ mbeaLeft k := hXL (Finset.mem_singleton_self x)
          simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at hxL
          obtain ⟨i, rfl⟩ := hxL
          right
          refine ⟨i, ?_⟩
          have hYeq : Y = {.inr i.castSucc, .inr (Fin.last k)} := by
            apply Finset.Subset.antisymm
            · intro y hy
              have hadj := hXY.biclique.complete (.inl i) (Finset.mem_singleton_self _) y hy
              rw [← neighborFinset_mbeaExtremalGraph_inl]
              exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
            · intro y hy
              by_contra hyY
              have hno := (isMaximalInducedBiclique_iff.mp hXY).2.2 y hyY
              refine hno (mem_indepFrom.mpr fun u hu hadj => ?_)
                (mem_commonNeigh.mpr fun a ha => ?_)
              · have huR := hYR hu
                simp only [mbeaRight, Finset.mem_image, Finset.mem_univ, true_and] at huR
                obtain ⟨_, rfl⟩ := huR
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact False.elim hadj
                · rw [Finset.mem_singleton.mp hy'] at hadj; exact False.elim hadj
              · rw [Finset.mem_singleton.mp ha]
                exact ((SimpleGraph.mem_neighborFinset _ _ _).mp
                  ((neighborFinset_mbeaExtremalGraph_inl k i).symm ▸ hy)).symm
          rw [hYeq, mbeaMatchingMib]
        · left
          have hgt : 1 < X.card := by
            have hpos := hXY.biclique.left_nonempty.card_pos
            omega
          obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hgt
          have hx₁L := hXL hx₁
          have hx₂L := hXL hx₂
          simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at hx₁L hx₂L
          obtain ⟨i₁, rfl⟩ := hx₁L
          obtain ⟨i₂, rfl⟩ := hx₂L
          have hi_ne : i₁ ≠ i₂ := fun h => hne (congrArg Sum.inl h)
          have hYeq : Y = {.inr (Fin.last k)} := by
            apply Finset.Subset.antisymm
            · intro y hy
              have h1 := hXY.biclique.complete (.inl i₁) hx₁ y hy
              have h2 := hXY.biclique.complete (.inl i₂) hx₂ y hy
              cases y with
              | inl _ => exact False.elim h1
              | inr j =>
                rcases h1 with rfl | rfl
                · rcases h2 with h2' | h2'
                  · exfalso
                    exact hi_ne (Fin.ext (by simpa using congrArg Fin.val h2'))
                  · exfalso
                    have hval := congrArg Fin.val h2'
                    simp at hval; omega
                · exact Finset.mem_singleton_self _
            · intro y hy
              rw [Finset.mem_singleton.mp hy]
              by_contra hnot
              have hno := (isMaximalInducedBiclique_iff.mp hXY).2.2 _ hnot
              refine hno (mem_indepFrom.mpr fun u hu hadj => ?_)
                (mem_commonNeigh.mpr fun a ha => ?_)
              · have huR := hYR hu
                simp only [mbeaRight, Finset.mem_image, Finset.mem_univ, true_and] at huR
                obtain ⟨_, rfl⟩ := huR
                exact False.elim hadj
              · have haL := hXL ha
                simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at haL
                obtain ⟨i, rfl⟩ := haL
                exact Or.inr rfl
          have hXeq : X = mbeaLeft k := by
            apply Finset.Subset.antisymm hXL
            intro x hx
            by_contra hxX
            have hno := (isMaximalInducedBiclique_iff.mp hXY).2.1 x hxX
            refine hno (mem_indepFrom.mpr fun u hu hadj => ?_)
              (mem_commonNeigh.mpr fun b hb => ?_)
            · have huL := hXL hu
              simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at hx huL
              obtain ⟨_, rfl⟩ := hx
              obtain ⟨_, rfl⟩ := huL
              exact False.elim hadj
            · rw [hYeq, Finset.mem_singleton] at hb
              rw [hb]
              simp only [mbeaLeft, Finset.mem_image, Finset.mem_univ, true_and] at hx
              obtain ⟨_, rfl⟩ := hx
              exact Or.inr rfl
          rw [hXeq, hYeq, mbeaApexMib]
      rcases hside with ⟨hAL, hBR⟩ | ⟨hAR, hBL⟩
      · rcases hclassify A B hM hAL hBR with heq | ⟨i, heq⟩
        · exact Finset.mem_insert.mpr (Or.inl heq)
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
      · rcases hclassify B A hM.symm hBL hAR with heq | ⟨i, heq⟩
        · rw [Sym2.eq_swap]; exact Finset.mem_insert.mpr (Or.inl heq)
        · rw [Sym2.eq_swap]
          exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · rw [mbeaApexMib, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mbeaApexMib_isMIB hk
        · exact (mbeaApexMib_isMIB hk).symm
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hmem'
        rw [mbeaMatchingMib, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mbeaMatchingMib_isMIB k i
        · exact (mbeaMatchingMib_isMIB k i).symm

/-- Exact MIB count for `mbeaExtremalGraph k` (`main.tex:804`): `B = k + 1` for `k ≥ 2`. -/
theorem mibCount_mbeaExtremalGraph {k : ℕ} (hk : 2 ≤ k) :
    mibCount (mbeaExtremalGraph k) = k + 1 := by
  rw [mibCount_eq_card, mibSet_mbeaExtremalGraph hk, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [mbeaMatchingMib, mbeaMatchingMib, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl_injective (Finset.singleton_injective h1)
    · exfalso
      have hcard := congrArg Finset.card h1
      rw [Finset.card_singleton, Finset.card_pair] at hcard
      · omega
      · intro h
        have hval := congrArg Fin.val (Sum.inr_injective h)
        simp at hval; omega
  · intro hmem
    obtain ⟨i, _, hij⟩ := Finset.mem_image.mp hmem
    rw [mbeaMatchingMib, mbeaApexMib, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hcard := congrArg Finset.card h1
      rw [Finset.card_singleton, card_mbeaLeft] at hcard
      omega
    · have hmemL : Sum.inl i ∈ ({.inr (Fin.last k)} : Finset (Fin k ⊕ Fin (k + 1))) :=
        h1 ▸ Finset.mem_singleton_self _
      exact Sum.inl_ne_inr (Finset.mem_singleton.mp hmemL)

/-- The set of search-tree leaf pairs `(i, j)` created by `iMBEA` (`main.tex:804`): in 0-based
indexing, `0 < i < k - 1` (corresponding to `1 < i < n_a` in 1-based indexing) and `i < j < k`. -/
def imbeaExpansionLeaves (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => 0 < p.1.1 ∧ p.1.1 + 1 < k ∧ p.1.1 < p.2.1

/-- For every `(i, j) ∈ imbeaExpansionLeaves k`, expanding `{a_i} × {b_i, b_k}` with `a_j` yields
common right neighborhood `{b_k}`, which is already completely connected to the previously
processed vertex `a_0` (`0 < i`), causing `iMBEA` to prune and terminate at a search-tree leaf. -/
theorem imbeaExpansionLeaves_pruned_by_zero {k : ℕ} {p : Fin k × Fin k}
    (hp : p ∈ imbeaExpansionLeaves k) :
    let G := mbeaExtremalGraph k
    (G.neighborFinset (.inl p.1) ∩ G.neighborFinset (.inl p.2)) = {.inr (Fin.last k)} ∧
      (⟨0, by
        simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        omega⟩ : Fin k) < p.1 ∧
      Sum.inl (⟨0, by
        simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        omega⟩ : Fin k) ∈ commonNeigh G {.inr (Fin.last k)} := by
  simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hpos, _, hij⟩ := hp
  refine ⟨?_, hpos, ?_⟩
  · rw [neighborFinset_mbeaExtremalGraph_inl, neighborFinset_mbeaExtremalGraph_inl]
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h2 | h2⟩
      · exfalso
        have hval := congrArg Fin.val (Sum.inr_injective h2)
        simp at hval; omega
      · exfalso
        have hval := congrArg Fin.val (Sum.inr_injective h2)
        simp at hval; omega
      · rfl
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inr rfl⟩
  · rw [mem_commonNeigh]
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact Or.inr rfl

/-- Exact number of pruned search-tree leaves (`main.tex:804`):
`∑_{i=2}^{k-1} (k - i) = (k - 2) * (k - 1) / 2`. -/
theorem card_imbeaExpansionLeaves (k : ℕ) :
    (imbeaExpansionLeaves k).card = (k - 2) * (k - 1) / 2 := by
  -- Bijection with 2-element subsets of `Finset.Ico 1 k` (cardinality `k - 1`)
  have hbij : (imbeaExpansionLeaves k).card = ((Finset.Ico 1 k).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1.1, p.2.1} : Finset ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro x hx
      rw [Finset.mem_Ico]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨hp.1, p.1.isLt⟩
      · rw [Finset.mem_singleton.mp hx']
        exact ⟨by omega, p.2.isLt⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hmin₁ : ({p₁.1.1, p₁.2.1} : Finset ℕ).min' (Finset.insert_nonempty _ _) = p₁.1.1 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hx']; omega
      have hmin₂ : ({p₂.1.1, p₂.2.1} : Finset ℕ).min' (Finset.insert_nonempty _ _) = p₂.1.1 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hx']; omega
      have hmax₁ : ({p₁.1.1, p₁.2.1} : Finset ℕ).max' (Finset.insert_nonempty _ _) = p₁.2.1 := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · rw [Finset.mem_singleton.mp hx']
        · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hmax₂ : ({p₂.1.1, p₂.2.1} : Finset ℕ).max' (Finset.insert_nonempty _ _) = p₂.2.1 := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · rw [Finset.mem_singleton.mp hx']
        · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h1 : p₁.1.1 = p₂.1.1 := by rw [← hmin₁, ← hmin₂]; congr 1
      have h2 : p₁.2.1 = p₂.2.1 := by rw [← hmax₁, ← hmax₂]; congr 1
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨hsub, hcard⟩ := hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have ha := Finset.mem_Ico.mp (hsub (Finset.mem_insert_self a {b}))
      have hb := Finset.mem_Ico.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(⟨a, ha.2⟩, ⟨b, hb.2⟩), ?_, rfl⟩
        simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · refine ⟨(⟨b, hb.2⟩, ⟨a, ha.2⟩), ?_, Finset.pair_comm b a⟩
        simp only [imbeaExpansionLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
  rw [hbij, Finset.card_powersetCard, Nat.card_Ico, Nat.choose_two_right]
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub, Nat.mul_comm]

/-- Extremal lower bound (`main.tex:804`): for all `k ≥ 4`, the `iMBEA` search tree creates
`Ω(B * n)` leaves, specifically `16 * #(imbeaExpansionLeaves k) ≥ B * n`. -/
theorem imbeaExpansionLeaves_omega_bound {k : ℕ} (hk : 4 ≤ k) :
    mibCount (mbeaExtremalGraph k) * Fintype.card (Fin k ⊕ Fin (k + 1)) ≤
      16 * (imbeaExpansionLeaves k).card := by
  rw [mibCount_mbeaExtremalGraph (by omega), card_imbeaExpansionLeaves, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  have heven : 2 ∣ (k - 2) * (k - 1) := by
    rcases Nat.even_or_odd (k - 2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (k - 1), ?_⟩
      rw [ht]; ring
    · refine ⟨(k - 2) * (t + 1), ?_⟩
      have h1 : k - 1 = 2 * (t + 1) := by omega
      rw [h1]; ring
  have h16 : 16 * ((k - 2) * (k - 1) / 2) = 8 * ((k - 2) * (k - 1)) := by
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_div_right _ (by decide : 0 < 2)]
    ring
  rw [h16]
  set m := k - 2
  have hk_eq : k = m + 2 := by omega
  have hk1_eq : k - 1 = m + 1 := by omega
  rw [hk1_eq, hk_eq]
  have h1 : (m + 2 + 1) * (m + 2 + (m + 2 + 1)) = 2 * m * m + 11 * m + 15 := by ring
  have h2 : 8 * (m * (m + 1)) = 8 * m * m + 8 * m := by ring
  rw [h1, h2]
  have hm2 : 2 ≤ m := by omega
  nlinarith

/-- Concrete Figure 5 witness (`main.tex:804, 806-836`): `k = 4` has `n_a = 4`, `n_b = 5`,
`B = 5` MIBs, `m = 8` edges, and `3` expansion leaves. -/
theorem fig5_mbea_witness :
    (mbeaLeft 4).card = 4 ∧
    (mbeaRight 4).card = 5 ∧
    (mbeaExtremalGraph 4).edgeFinset.card = 8 ∧
    mibCount (mbeaExtremalGraph 4) = 5 ∧
    (imbeaExpansionLeaves 4).card = 3 := by
  refine ⟨card_mbeaLeft 4, card_mbeaRight 4, card_edgeFinset_mbeaExtremalGraph 4,
    mibCount_mbeaExtremalGraph (by decide), ?_⟩
  rw [card_imbeaExpansionLeaves]

end Papers.arxiv_1810_11421

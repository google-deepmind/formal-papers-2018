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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1810_11421.Defs
import Mathlib.Tactic.Ring

/-!
# Lexicographic Order on Bicliques and the `leastBiclique` Subroutine

This module formalizes the lexicographic vertex-set order and the `O(n^2)` greedy
`leastBiclique` subroutine used in Section 3 (`sec:dias`, `main.tex:287-381`) of Kloster,
Sullivan, and van der Poel (`arXiv:1810.11421`).

## Main definitions

- `Papers.arxiv_1810_11421.lexLt`: the strict lexicographic order on finite vertex subsets
  `Finset (Fin n)` (`S < T` iff the smallest vertex in `S ∆ T` belongs to `S`).
- `Papers.arxiv_1810_11421.bicLexLt`: lexicographic comparison of biclique pairs by `A ∪ B`.
- `Papers.arxiv_1810_11421.leastBiclique`: greedy `O(n^2)` `TimeM`-instrumented subroutine
  finding the lexicographically least MIB extending `(A, B)`.
- `Papers.arxiv_1810_11421.leastBicliqueOfGraph`: finds the globally lexicographically least MIB
  of a graph `G`, or `none` if `G` has no edges.

## Main results

- `Papers.arxiv_1810_11421.lexLt_irrefl`, `Papers.arxiv_1810_11421.lexLt_asymm`,
  `Papers.arxiv_1810_11421.lexLt_trans`, `Papers.arxiv_1810_11421.lexLt_trichotomous`: strict
  total order properties of `lexLt`.
- `Papers.arxiv_1810_11421.leastBiclique_time_le`: `leastBiclique` runs in at most `n^2 + n`
  operations (`O(n^2)`).
- `Papers.arxiv_1810_11421.leastBiclique_spec`, `Papers.arxiv_1810_11421.leastBiclique_sound`:
  correctness and lexicographic minimality of `leastBiclique`.
- `Papers.arxiv_1810_11421.leastBicliqueOfGraph_spec`: correctness and global minimality of
  `leastBicliqueOfGraph`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section LexOrder

/-- Lexicographic order on finite vertex sets `S, T : Finset (Fin n)`: `S < T` iff at the
smallest vertex `v` distinguishing `S` and `T`, we have `v ∈ S` and `v ∉ T`. -/
def lexLt {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  ∃ v : Fin n, v ∈ S ∧ v ∉ T ∧ ∀ u : Fin n, u < v → (u ∈ S ↔ u ∈ T)

/-- Defining equivalence for `lexLt`. -/
theorem lexLt_iff {n : ℕ} {S T : Finset (Fin n)} :
    lexLt S T ↔ ∃ v : Fin n, v ∈ S ∧ v ∉ T ∧ ∀ u : Fin n, u < v → (u ∈ S ↔ u ∈ T) := by rfl

instance instDecidableLexLt {n : ℕ} (S T : Finset (Fin n)) : Decidable (lexLt S T) :=
  decidable_of_iff _ lexLt_iff.symm

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl {n : ℕ} (S : Finset (Fin n)) : ¬ lexLt S S := by
  rintro ⟨v, hvS, hvNot, _⟩
  exact hvNot hvS

/-- `lexLt` is asymmetric. -/
theorem lexLt_asymm {n : ℕ} {S T : Finset (Fin n)} (h : lexLt S T) : ¬ lexLt T S := by
  rintro ⟨w, hwT, hwNotS, hagreeW⟩
  obtain ⟨v, hvS, hvNotT, hagreeV⟩ := h
  rcases lt_trichotomy v w with hlt | rfl | hgt
  · exact hvNotT ((hagreeW v hlt).mpr hvS)
  · exact hvNotT hwT
  · exact hwNotS ((hagreeV w hgt).mpr hwT)

/-- `lexLt` is transitive. -/
theorem lexLt_trans {n : ℕ} {S T U : Finset (Fin n)} (h1 : lexLt S T) (h2 : lexLt T U) :
    lexLt S U := by
  obtain ⟨v, hvS, hvNotT, hST⟩ := h1
  obtain ⟨w, hwT, hwNotU, hTU⟩ := h2
  rcases lt_trichotomy v w with hlt | rfl | hgt
  · refine ⟨v, hvS, ?_, fun u huv ↦ (hST u huv).trans (hTU u (huv.trans hlt))⟩
    intro hvU
    exact hvNotT ((hTU v hlt).mpr hvU)
  · exact absurd hwT hvNotT
  · refine ⟨w, (hST w hgt).mpr hwT, hwNotU,
      fun u huw ↦ (hST u (huw.trans hgt)).trans (hTU u huw)⟩

/-- `lexLt` is trichotomous on distinct sets. -/
theorem lexLt_trichotomous {n : ℕ} {S T : Finset (Fin n)} (hne : S ≠ T) :
    lexLt S T ∨ lexLt T S := by
  let D : Finset (Fin n) := Finset.univ.filter fun u ↦ ¬ (u ∈ S ↔ u ∈ T)
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext u
    by_contra hdiff
    have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdiff⟩
    exact Finset.notMem_empty u (hemp ▸ huD)
  let v := D.min' hDne
  have hvD : v ∈ D := Finset.min'_mem D hDne
  have hvdiff : ¬ (v ∈ S ↔ v ∈ T) := (Finset.mem_filter.mp hvD).2
  have hagree : ∀ u : Fin n, u < v → (u ∈ S ↔ u ∈ T) := by
    intro u huv
    by_contra hdiff
    have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdiff⟩
    exact not_le_of_gt huv (Finset.min'_le D u huD)
  by_cases hvS : v ∈ S
  · left
    exact ⟨v, hvS, fun hvT ↦ hvdiff ⟨fun _ ↦ hvT, fun _ ↦ hvS⟩, hagree⟩
  · right
    have hvT : v ∈ T := by
      by_contra hvNotT
      exact hvdiff ⟨fun h ↦ absurd h hvS, fun h ↦ absurd h hvNotT⟩
    exact ⟨v, hvT, hvS, fun u huv ↦ (hagree u huv).symm⟩

/-- Lexicographic comparison on biclique pairs by vertex set `A ∪ B`. -/
def bicLexLt {n : ℕ} (p q : Finset (Fin n) × Finset (Fin n)) : Prop :=
  lexLt (p.1 ∪ p.2) (q.1 ∪ q.2)

/-- Defining equivalence for `bicLexLt`. -/
theorem bicLexLt_iff {n : ℕ} {p q : Finset (Fin n) × Finset (Fin n)} :
    bicLexLt p q ↔ lexLt (p.1 ∪ p.2) (q.1 ∪ q.2) := by rfl

instance instDecidableBicLexLt {n : ℕ} (p q : Finset (Fin n) × Finset (Fin n)) :
    Decidable (bicLexLt p q) :=
  decidable_of_iff _ bicLexLt_iff.symm

end LexOrder

section LeastBiclique

/-- One greedy step of `leastBiclique` testing vertex `v` against partial biclique `(A, B)`,
charging `n` ticks. -/
@[expose] def leastBicliqueStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (st : Finset (Fin n) × Finset (Fin n)) (v : Fin n) :
    TimeM ℕ (Finset (Fin n) × Finset (Fin n)) := do
  TimeM.tick n
  let (A, B) := st
  if v ∈ A ∨ v ∈ B then
    pure (A, B)
  else if (∀ a ∈ A, ¬ G.Adj v a) ∧
      (if B = ∅ then (commonNeigh G (insert v A)).Nonempty else ∀ b ∈ B, G.Adj v b) then
    pure (insert v A, B)
  else if (∀ a ∈ A, G.Adj v a) ∧ (∀ b ∈ B, ¬ G.Adj v b) then
    pure (A, insert v B)
  else
    pure (A, B)

/-- Greedy fold of `leastBicliqueStep` over an ordered vertex list. -/
@[expose] def leastBicliqueFold {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) → Finset (Fin n) × Finset (Fin n) → TimeM ℕ (Finset (Fin n) × Finset (Fin n))
  | [], st => pure st
  | v :: vs, st => do
      let st' ← leastBicliqueStep G st v
      leastBicliqueFold G vs st'

/-- Greedy `O(n^2)` subroutine of Dias et al. (`main.tex:290, 308, 373`): given a partial biclique
`(A, B)` with `A` nonempty, finds the lexicographically least MIB containing `(A, B)` (with `A`
on one side and `B` on the other), or `none` if no biclique extends `(A, B)`. -/
@[expose] def leastBiclique {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : TimeM ℕ (Option (Finset (Fin n) × Finset (Fin n))) := do
  TimeM.tick n
  if B = ∅ ∧ commonNeigh G A = ∅ then
    pure none
  else
    let res ← leastBicliqueFold G (List.finRange n) (A, B)
    pure (some res)

/-- Finds the lexicographically least MIB of `G`, or `none` if `G` has no edges. -/
@[expose] def leastBicliqueOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TimeM ℕ (Option (Finset (Fin n) × Finset (Fin n))) := do
  TimeM.tick n
  match (List.finRange n).find? fun v ↦ (G.neighborFinset v).Nonempty with
  | none => pure none
  | some v₀ => leastBiclique G {v₀} ∅

private theorem leastBicliqueFold_time {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vs : List (Fin n)) (st : Finset (Fin n) × Finset (Fin n)) :
    (leastBicliqueFold G vs st).time = vs.length * n := by
  induction vs generalizing st with
  | nil => simp [leastBicliqueFold]
  | cons v vs ih =>
    simp only [leastBicliqueFold, TimeM.time_bind, ih, List.length_cons]
    have hstep : (leastBicliqueStep G st v).time = n := by
      dsimp [leastBicliqueStep]
      split_ifs <;> simp
    rw [hstep]; ring

/-- `leastBiclique` runs in at most `n^2 + n` operations (`O(n^2)`). -/
theorem leastBiclique_time_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) :
    (leastBiclique G A B).time ≤ n * n + n := by
  dsimp [leastBiclique]
  by_cases h : B = ∅ ∧ commonNeigh G A = ∅
  · simp only [h, and_self, ↓reduceIte, TimeM.time_pure]
    omega
  · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure,
      leastBicliqueFold_time, List.length_finRange]
    omega

/-- `leastBicliqueOfGraph` runs in at most `n^2 + 2 * n` operations (`O(n^2)`). -/
theorem leastBicliqueOfGraph_time_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (leastBicliqueOfGraph G).time ≤ n * n + 2 * n := by
  dsimp [leastBicliqueOfGraph]
  cases (List.finRange n).find? fun v ↦ decide (G.neighborFinset v).Nonempty with
  | none => simp; omega
  | some v₀ =>
    dsimp only
    have h := leastBiclique_time_le G {v₀} ∅
    omega

/-- Valid partial biclique condition: `A` is nonempty and independent, `B` is independent, every
vertex in `A` is adjacent to every vertex in `B`, and if `B = ∅` then `C(A)` is nonempty. -/
private def IsExtendablePair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ G.IsIndepSet (A : Set (Fin n)) ∧ G.IsIndepSet (B : Set (Fin n)) ∧
    (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧ (B = ∅ → (commonNeigh G A).Nonempty)

private theorem leastBicliqueStep_preserves {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hext : IsExtendablePair G A B) (v : Fin n) :
    let res := (leastBicliqueStep G (A, B) v).ret
    IsExtendablePair G res.1 res.2 ∧ A ⊆ res.1 ∧ B ⊆ res.2 ∧
      (v ∉ res.1 → v ∉ res.2 →
        ¬ (v ∈ indepFrom G res.1 ∧
            (if res.2 = ∅ then (commonNeigh G (insert v res.1)).Nonempty
             else v ∈ commonNeigh G res.2)) ∧
        ¬ (v ∈ commonNeigh G res.1 ∧ v ∈ indepFrom G res.2)) := by
  obtain ⟨hAne, hAind, hBind, hcomp, hBemp⟩ := hext
  dsimp [leastBicliqueStep]
  by_cases hvAB : v ∈ A ∨ v ∈ B
  · simp only [hvAB, ↓reduceIte, TimeM.ret_pure]
    refine ⟨⟨hAne, hAind, hBind, hcomp, hBemp⟩, Finset.Subset.rfl, Finset.Subset.rfl,
      fun h1 h2 ↦ (hvAB.elim h1 h2).elim⟩
  · simp only [hvAB, ↓reduceIte]
    push Not at hvAB
    by_cases haddA : (∀ a ∈ A, ¬ G.Adj v a) ∧
        (if B = ∅ then (commonNeigh G (insert v A)).Nonempty else ∀ b ∈ B, G.Adj v b)
    · simp only [eq_true haddA, ↓reduceIte, TimeM.ret_pure]
      refine ⟨⟨Finset.insert_nonempty v A, ?_, hBind, ?_, ?_⟩,
        Finset.subset_insert v A, Finset.Subset.rfl,
        fun h1 _ ↦ absurd (Finset.mem_insert_self v A) h1⟩
      · intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy rfl
        · exact haddA.1 y hy hadj
        · exact haddA.1 x hx hadj.symm
        · exact hAind hx hy hxy hadj
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | ha
        · have hBne : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨b, hb⟩
          have h2 := haddA.2
          simp only [hBne, ↓reduceIte] at h2
          exact h2 b hb
        · exact hcomp a ha b hb
      · intro hBe
        have h2 := haddA.2
        simpa [hBe] using h2
    · simp only [haddA, ↓reduceIte]
      by_cases haddB : (∀ a ∈ A, G.Adj v a) ∧ (∀ b ∈ B, ¬ G.Adj v b)
      · simp only [eq_true haddB, ↓reduceIte, TimeM.ret_pure]
        refine ⟨⟨hAne, hAind, ?_, ?_, fun h ↦ absurd h (Finset.insert_ne_empty v B)⟩,
          Finset.Subset.rfl, Finset.subset_insert v B,
          fun _ h2 ↦ absurd (Finset.mem_insert_self v B) h2⟩
        · intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact haddB.2 y hy hadj
          · exact haddB.2 x hx hadj.symm
          · exact hBind hx hy hxy hadj
        · intro a ha b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (haddB.1 a ha).symm
          · exact hcomp a ha b hb
      · simp only [haddB, ↓reduceIte, TimeM.ret_pure]
        refine ⟨⟨hAne, hAind, hBind, hcomp, hBemp⟩, Finset.Subset.rfl, Finset.Subset.rfl,
          fun _ _ ↦ ⟨?_, ?_⟩⟩
        · rintro ⟨hvIA, h2⟩
          apply haddA
          refine ⟨fun a ha ↦ mem_indepFrom.mp hvIA a ha, ?_⟩
          by_cases hBe : B = ∅
          · simpa [hBe] using h2
          · simp only [hBe, ↓reduceIte] at h2 ⊢
            exact fun b hb ↦ mem_commonNeigh.mp h2 b hb
        · rintro ⟨hvCA, hvIB⟩
          exact haddB ⟨fun a ha ↦ mem_commonNeigh.mp hvCA a ha,
            fun b hb ↦ mem_indepFrom.mp hvIB b hb⟩

/-- Invariant for `leastBicliqueFold` over a suffix `vs`: preserves `IsExtendablePair`, grows both
sides monotonically, and makes every `v ∈ vs` maximal. -/
private theorem leastBicliqueFold_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vs : List (Fin n)) (st : Finset (Fin n) × Finset (Fin n))
    (hext : IsExtendablePair G st.1 st.2) :
    let res := (leastBicliqueFold G vs st).ret
    IsExtendablePair G res.1 res.2 ∧ st.1 ⊆ res.1 ∧ st.2 ⊆ res.2 ∧
      (∀ v ∈ vs, v ∉ res.1 → v ∉ res.2 →
        ¬ (v ∈ indepFrom G res.1 ∧
            (if res.2 = ∅ then (commonNeigh G (insert v res.1)).Nonempty
             else v ∈ commonNeigh G res.2)) ∧
        ¬ (v ∈ commonNeigh G res.1 ∧ v ∈ indepFrom G res.2)) := by
  induction vs generalizing st with
  | nil =>
    simp only [leastBicliqueFold, TimeM.ret_pure, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨hext, Finset.Subset.rfl, Finset.Subset.rfl⟩
  | cons v vs ih =>
    have hstep := leastBicliqueStep_preserves G hext v
    set st1 := (leastBicliqueStep G st v).ret
    have hrec := ih st1 hstep.1
    have hret : (leastBicliqueFold G (v :: vs) st).ret = (leastBicliqueFold G vs st1).ret := by
      simp [leastBicliqueFold, st1]
    rw [hret]
    set res := (leastBicliqueFold G vs st1).ret
    refine ⟨hrec.1, hstep.2.1.trans hrec.2.1, hstep.2.2.1.trans hrec.2.2.1, fun w hw hw1 hw2 ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hv1 : w ∉ st1.1 := fun h ↦ hw1 (hrec.2.1 h)
      have hv2 : w ∉ st1.2 := fun h ↦ hw2 (hrec.2.2.1 h)
      have hbad := hstep.2.2.2 hv1 hv2
      refine ⟨?_, ?_⟩
      · rintro ⟨hvIA, hcond⟩
        apply hbad.1
        refine ⟨indepFrom_anti hrec.2.1 hvIA, ?_⟩
        by_cases hst2 : st1.2 = ∅
        · simp only [hst2, ↓reduceIte]
          by_cases hres2 : res.2 = ∅
          · simp only [hres2, ↓reduceIte] at hcond
            exact hcond.mono (commonNeigh_anti (Finset.insert_subset_insert w hrec.2.1))
          · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hres2
            simp only [hres2, ↓reduceIte] at hcond
            refine ⟨b, mem_commonNeigh.mpr fun a ha ↦ ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact (mem_commonNeigh.mp hcond b hb).symm
            · exact (hrec.1.2.2.2.1 a (hrec.2.1 ha') b hb).symm
        · have hres2 : res.2 ≠ ∅ := by
            intro h
            exact hst2 (Finset.subset_empty.mp (h ▸ hrec.2.2.1))
          simp only [hst2, ↓reduceIte]
          simp only [hres2, ↓reduceIte] at hcond
          exact commonNeigh_anti hrec.2.2.1 hcond
      · rintro ⟨hvCA, hvIB⟩
        exact hbad.2 ⟨commonNeigh_anti hrec.2.1 hvCA, indepFrom_anti hrec.2.2.1 hvIB⟩
    · exact hrec.2.2.2 w hw' hw1 hw2

private theorem mem_leastBicliqueStep_union_of_ne {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (st : Finset (Fin n) × Finset (Fin n)) {u v : Fin n} (huv : u ≠ v) :
    u ∈ (leastBicliqueStep G st v).ret.1 ∪ (leastBicliqueStep G st v).ret.2 ↔
      u ∈ st.1 ∪ st.2 := by
  dsimp [leastBicliqueStep]
  by_cases h1 : v ∈ st.1 ∨ v ∈ st.2
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (∀ a ∈ st.1, ¬ G.Adj v a) ∧
        (if st.2 = ∅ then (commonNeigh G (insert v st.1)).Nonempty else ∀ b ∈ st.2, G.Adj v b)
    · simp [eq_true h2, huv]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (∀ a ∈ st.1, G.Adj v a) ∧ (∀ b ∈ st.2, ¬ G.Adj v b)
      · simp [eq_true h3, huv]
      · simp [h3]

private theorem mem_leastBicliqueFold_union_of_not_mem {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ws : List (Fin n)) {u : Fin n} (hnot : ∀ w ∈ ws, u ≠ w)
    (st : Finset (Fin n) × Finset (Fin n)) :
    u ∈ (leastBicliqueFold G ws st).ret.1 ∪ (leastBicliqueFold G ws st).ret.2 ↔
      u ∈ st.1 ∪ st.2 := by
  induction ws generalizing st with
  | nil => simp [leastBicliqueFold]
  | cons w ws ih =>
    have hfold : (leastBicliqueFold G (w :: ws) st).ret =
        (leastBicliqueFold G ws (leastBicliqueStep G st w).ret).ret := by
      simp [leastBicliqueFold]
    rw [hfold, ih (fun x hx ↦ hnot x (List.mem_cons_of_mem w hx)),
      mem_leastBicliqueStep_union_of_ne G st (hnot w List.mem_cons_self)]

/-- If `st` is contained in an MIB `(A*, B*)` and every vertex smaller than all of `vs` already
has the same membership in `st.1 ∪ st.2` and `A* ∪ B*`, then `(leastBicliqueFold G vs st).ret`
either equals `(A*, B*)` or is strictly lexicographically smaller than `A* ∪ B*`. -/
private theorem leastBicliqueFold_lex_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Astar Bstar : Finset (Fin n)} (hM : IsMaximalInducedBiclique G Astar Bstar) :
    ∀ k : ℕ, k ≤ n → ∀ st : Finset (Fin n) × Finset (Fin n),
      IsExtendablePair G st.1 st.2 →
      st.1 ⊆ Astar → st.2 ⊆ Bstar →
      (∀ u : Fin n, u.1 < k → (u ∈ st.1 ∪ st.2 ↔ u ∈ Astar ∪ Bstar)) →
      let res := (leastBicliqueFold G ((List.finRange n).drop k) st).ret
      res.1 ∪ res.2 = Astar ∪ Bstar ∨ lexLt (res.1 ∪ res.2) (Astar ∪ Bstar) := by
  intro k hk
  have haux : ∀ d : ℕ, ∀ k : ℕ, n - k = d → k ≤ n →
      ∀ st : Finset (Fin n) × Finset (Fin n),
        IsExtendablePair G st.1 st.2 → st.1 ⊆ Astar → st.2 ⊆ Bstar →
        (∀ u : Fin n, u.1 < k → (u ∈ st.1 ∪ st.2 ↔ u ∈ Astar ∪ Bstar)) →
        let res := (leastBicliqueFold G ((List.finRange n).drop k) st).ret
        res.1 ∪ res.2 = Astar ∪ Bstar ∨ lexLt (res.1 ∪ res.2) (Astar ∪ Bstar) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk st _ _ _ hagree
      have hkeq : k = n := by omega
      subst k
      have hdrop : (List.finRange n).drop n = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]
      rw [hdrop, leastBicliqueFold]
      left
      ext u
      exact hagree u u.isLt
    | succ d ih =>
      intro k hd hk st hext h1 h2 hagree
      have hklt : k < n := by omega
      let vk : Fin n := ⟨k, hklt⟩
      have hdrop : (List.finRange n).drop k = vk :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hklt)]
        simp [vk]
      rw [hdrop]
      set st1 := (leastBicliqueStep G st vk).ret
      have hstep := leastBicliqueStep_preserves G hext vk
      have hret : (leastBicliqueFold G (vk :: (List.finRange n).drop (k + 1)) st).ret =
          (leastBicliqueFold G ((List.finRange n).drop (k + 1)) st1).ret := by
        simp [leastBicliqueFold, st1]
      rw [hret]
      set res := (leastBicliqueFold G ((List.finRange n).drop (k + 1)) st1).ret
      have hrec_spec := leastBicliqueFold_spec G ((List.finRange n).drop (k + 1)) st1 hstep.1
      by_cases hvk_star : vk ∈ Astar ∪ Bstar
      · have hst1_sub : st1.1 ⊆ Astar ∧ st1.2 ⊆ Bstar ∧ vk ∈ st1.1 ∪ st1.2 := by
          dsimp [st1, leastBicliqueStep]
          by_cases hvmem : vk ∈ st.1 ∨ vk ∈ st.2
          · simp only [hvmem, ↓reduceIte, TimeM.ret_pure]
            exact ⟨h1, h2, Finset.mem_union.mpr hvmem⟩
          · simp only [hvmem, ↓reduceIte]
            rcases Finset.mem_union.mp hvk_star with hvA | hvB
            · have haddA : (∀ a ∈ st.1, ¬ G.Adj vk a) ∧
                  (if st.2 = ∅ then (commonNeigh G (insert vk st.1)).Nonempty
                   else ∀ b ∈ st.2, G.Adj vk b) := by
                refine ⟨fun a ha hadj ↦ hM.biclique.left_indep hvA (h1 ha)
                    (G.ne_of_adj hadj) hadj, ?_⟩
                split_ifs with hst2
                · obtain ⟨b, hb⟩ := hM.biclique.right_nonempty
                  refine ⟨b, mem_commonNeigh.mpr fun a ha ↦ ?_⟩
                  rcases Finset.mem_insert.mp ha with rfl | ha'
                  · exact (hM.biclique.complete vk hvA b hb).symm
                  · exact (hM.biclique.complete a (h1 ha') b hb).symm
                · exact fun b hb ↦ hM.biclique.complete vk hvA b (h2 hb)
              simp only [eq_true haddA, ↓reduceIte, TimeM.ret_pure]
              exact ⟨Finset.insert_subset_iff.mpr ⟨hvA, h1⟩, h2,
                Finset.mem_union_left _ (Finset.mem_insert_self vk st.1)⟩
            · have hnotA : ¬ ((∀ a ∈ st.1, ¬ G.Adj vk a) ∧
                  (if st.2 = ∅ then (commonNeigh G (insert vk st.1)).Nonempty
                   else ∀ b ∈ st.2, G.Adj vk b)) := by
                rintro ⟨hno, _⟩
                obtain ⟨a, ha⟩ := hext.1
                exact hno a ha (hM.biclique.complete a (h1 ha) vk hvB).symm
              have haddB : (∀ a ∈ st.1, G.Adj vk a) ∧ (∀ b ∈ st.2, ¬ G.Adj vk b) :=
                ⟨fun a ha ↦ (hM.biclique.complete a (h1 ha) vk hvB).symm,
                 fun b hb hadj ↦ hM.biclique.right_indep hvB (h2 hb) (G.ne_of_adj hadj) hadj⟩
              simp only [hnotA, eq_true haddB, ↓reduceIte, TimeM.ret_pure]
              exact ⟨h1, Finset.insert_subset_iff.mpr ⟨hvB, h2⟩,
                Finset.mem_union_right _ (Finset.mem_insert_self vk st.2)⟩
        refine ih (k + 1) (by omega) (by omega) st1 hstep.1 hst1_sub.1 hst1_sub.2.1 ?_
        intro u huk
        by_cases hlt : u.1 < k
        · have hune : u ≠ vk := fun h ↦ by
            have := congrArg Fin.val h; simp [vk] at this; omega
          rw [mem_leastBicliqueStep_union_of_ne G st hune]
          exact hagree u hlt
        · have hueq : u = vk := Fin.ext (by dsimp [vk]; omega)
          subst hueq
          exact ⟨fun _ ↦ hvk_star, fun _ ↦ hst1_sub.2.2⟩
      · by_cases hvk_st1 : vk ∈ st1.1 ∪ st1.2
        · right
          refine ⟨vk, Finset.union_subset_union hrec_spec.2.1 hrec_spec.2.2.1 hvk_st1, hvk_star,
            fun u huv ↦ ?_⟩
          have hult : u.1 < k := huv
          have hne_all : ∀ w ∈ vk :: (List.finRange n).drop (k + 1), u ≠ w := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ne_of_lt huv
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
              rw [List.getElem_drop]
              intro heq
              have hval := congrArg Fin.val heq
              simp only [List.getElem_finRange, Fin.val_cast] at hval
              have huv' : u.1 < k := huv
              omega
          have hsame : u ∈ res.1 ∪ res.2 ↔ u ∈ st.1 ∪ st.2 := by
            simpa [res, hret] using
              mem_leastBicliqueFold_union_of_not_mem G (vk :: (List.finRange n).drop (k + 1))
                hne_all st
          rw [hsame]
          exact hagree u hult
        · have hst1_eq : st1 = st := by
            dsimp [st1, leastBicliqueStep] at hvk_st1 ⊢
            by_cases h1' : vk ∈ st.1 ∨ vk ∈ st.2
            · simp [h1']
            · simp only [h1', ↓reduceIte] at hvk_st1 ⊢
              by_cases h2' : (∀ a ∈ st.1, ¬ G.Adj vk a) ∧
                  (if st.2 = ∅ then (commonNeigh G (insert vk st.1)).Nonempty
                   else ∀ b ∈ st.2, G.Adj vk b)
              · exfalso
                simp only [eq_true h2', ↓reduceIte, TimeM.ret_pure, Finset.mem_union,
                  Finset.mem_insert, true_or] at hvk_st1
                exact hvk_st1 trivial
              · simp only [h2', ↓reduceIte] at hvk_st1 ⊢
                by_cases h3' : (∀ a ∈ st.1, G.Adj vk a) ∧ (∀ b ∈ st.2, ¬ G.Adj vk b)
                · exfalso
                  simp only [eq_true h3', ↓reduceIte, TimeM.ret_pure, Finset.mem_union,
                    Finset.mem_insert, true_or, or_true] at hvk_st1
                  exact hvk_st1 trivial
                · simp [h3']
          refine ih (k + 1) (by omega) (by omega) st1 hstep.1 (hst1_eq ▸ h1) (hst1_eq ▸ h2) ?_
          intro u huk
          by_cases hlt : u.1 < k
          · rw [hst1_eq]; exact hagree u hlt
          · have hueq : u = vk := Fin.ext (by dsimp [vk]; omega)
            subst hueq
            exact ⟨fun h ↦ absurd h hvk_st1, fun h ↦ absurd h hvk_star⟩
  exact haux (n - k) k rfl hk

/-- Full specification of `leastBiclique`: when `(A, B)` is an extendable partial biclique,
`leastBiclique G A B` returns `some (A*, B*)` where `(A*, B*)` is the unique lexicographically
least MIB extending `(A, B)`. -/
theorem leastBiclique_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAne : A.Nonempty) (hAind : G.IsIndepSet (A : Set (Fin n)))
    (hBind : G.IsIndepSet (B : Set (Fin n))) (hcomp : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    (∃ A' B', A ⊆ A' ∧ B ⊆ B' ∧ IsMaximalInducedBiclique G A' B') →
      ∃ Astar Bstar,
        (leastBiclique G A B).ret = some (Astar, Bstar) ∧
        A ⊆ Astar ∧ B ⊆ Bstar ∧
        IsMaximalInducedBiclique G Astar Bstar ∧
        ∀ A' B', A ⊆ A' → B ⊆ B' → IsMaximalInducedBiclique G A' B' →
          Astar ∪ Bstar = A' ∪ B' ∨ lexLt (Astar ∪ Bstar) (A' ∪ B') := by
  rintro ⟨A₀, B₀, hA₀, hB₀, hM₀⟩
  have hBemp : B = ∅ → (commonNeigh G A).Nonempty := by
    intro _
    obtain ⟨b, hb⟩ := hM₀.biclique.right_nonempty
    exact ⟨b, mem_commonNeigh.mpr fun a ha ↦ (hM₀.biclique.complete a (hA₀ ha) b hb).symm⟩
  have hnotbad : ¬ (B = ∅ ∧ commonNeigh G A = ∅) := by
    rintro ⟨hBe, hCe⟩
    obtain ⟨b, hb⟩ := hBemp hBe
    exact Finset.notMem_empty b (hCe ▸ hb)
  have hext : IsExtendablePair G A B := ⟨hAne, hAind, hBind, hcomp, hBemp⟩
  set res := (leastBicliqueFold G (List.finRange n) (A, B)).ret
  have hfold := leastBicliqueFold_spec G (List.finRange n) (A, B) hext
  have hBne : res.2.Nonempty := by
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty] at hBe
    obtain ⟨w, hw⟩ := hfold.1.2.2.2.2 hBe
    have hw1 : w ∉ res.1 := Finset.disjoint_right.mp disjoint_commonNeigh_self hw
    have hw2 : w ∉ res.2 := hBe ▸ Finset.notMem_empty w
    have hbad := hfold.2.2.2 w (List.mem_finRange w) hw1 hw2
    exact hbad.2 ⟨hw, by rw [hBe]; simp⟩
  have hbic : IsInducedBiclique G res.1 res.2 :=
    ⟨hfold.1.1, hBne, hfold.1.2.1, hfold.1.2.2.1, hfold.1.2.2.2.1⟩
  have hMres : IsMaximalInducedBiclique G res.1 res.2 := by
    rw [isMaximalInducedBiclique_iff]
    refine ⟨hbic, ?_, ?_⟩
    · intro v hv1 hvIA hvCB
      have hv2 : v ∉ res.2 := fun hv2 ↦
        let ⟨a, ha⟩ := hbic.left_nonempty
        mem_indepFrom.mp hvIA a ha (hbic.complete a ha v hv2).symm
      have hbad := (hfold.2.2.2 v (List.mem_finRange v) hv1 hv2).1
      have hne2 : res.2 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hBne
      dsimp only [res] at hne2 hvCB
      exact hbad ⟨hvIA, by simp only [hne2, ↓reduceIte]; exact hvCB⟩
    · intro v hv2 hvIB hvCA
      have hv1 : v ∉ res.1 := fun hv1 ↦
        let ⟨b, hb⟩ := hbic.right_nonempty
        mem_indepFrom.mp hvIB b hb (hbic.complete v hv1 b hb)
      exact (hfold.2.2.2 v (List.mem_finRange v) hv1 hv2).2 ⟨hvCA, hvIB⟩
  refine ⟨res.1, res.2, ?_, hfold.2.1, hfold.2.2.1, hMres, ?_⟩
  · dsimp [leastBiclique]
    simp [hnotbad, res]
  · intro A' B' hA' hB' hM'
    have hlex := leastBicliqueFold_lex_le G hM' 0 (Nat.zero_le n) (A, B) hext hA' hB'
      (fun u hu ↦ absurd hu (Nat.not_lt_zero _))
    simpa [res] using hlex

/-- If `leastBiclique G A B` returns `some (A*, B*)` on a valid partial pair (where `A` is
nonempty independent, `B` independent, complete between `A` and `B`), then `(A*, B*)` is an MIB
extending `(A, B)`. -/
theorem leastBiclique_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B Astar Bstar : Finset (Fin n)} (hAne : A.Nonempty)
    (hAind : G.IsIndepSet (A : Set (Fin n))) (hBind : G.IsIndepSet (B : Set (Fin n)))
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hsome : (leastBiclique G A B).ret = some (Astar, Bstar)) :
    A ⊆ Astar ∧ B ⊆ Bstar ∧ IsMaximalInducedBiclique G Astar Bstar := by
  have hnotbad : ¬ (B = ∅ ∧ commonNeigh G A = ∅) := by
    intro hbad
    dsimp [leastBiclique] at hsome
    simp [hbad] at hsome
  have hex : ∃ A' B', A ⊆ A' ∧ B ⊆ B' ∧ IsMaximalInducedBiclique G A' B' := by
    by_cases hBe : B = ∅
    · have hCne : (commonNeigh G A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hCe; exact hnotbad ⟨hBe, hCe⟩
      obtain ⟨b, hb⟩ := hCne
      have hbic : IsInducedBiclique G A {b} :=
        ⟨hAne, Finset.singleton_nonempty b, hAind, by simp, fun a ha x hx ↦ by
          rw [Finset.mem_singleton.mp hx]; exact (mem_commonNeigh.mp hb a ha).symm⟩
      obtain ⟨A', B', hA', hB', hM'⟩ := exists_isMaximalInducedBiclique_superset G hbic
      exact ⟨A', B', hA', hBe ▸ Finset.empty_subset B', hM'⟩
    · have hbic : IsInducedBiclique G A B :=
        ⟨hAne, Finset.nonempty_iff_ne_empty.mpr hBe, hAind, hBind, hcomp⟩
      exact exists_isMaximalInducedBiclique_superset G hbic
  obtain ⟨A₁, B₁, hret, hA1, hB1, hM1, _⟩ := leastBiclique_spec G hAne hAind hBind hcomp hex
  rw [hsome] at hret
  have hpair := Option.some.inj hret
  cases hpair
  exact ⟨hA1, hB1, hM1⟩

/-- `leastBicliqueOfGraph G` returns the globally lexicographically least MIB of `G` whenever
`G` has at least one MIB (i.e. at least one edge). -/
theorem leastBicliqueOfGraph_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnonempty : ∃ A B : Finset (Fin n), IsMaximalInducedBiclique G A B) :
    ∃ A0 B0,
      (leastBicliqueOfGraph G).ret = some (A0, B0) ∧
      IsMaximalInducedBiclique G A0 B0 ∧
      ∀ A' B', IsMaximalInducedBiclique G A' B' →
        A0 ∪ B0 = A' ∪ B' ∨ lexLt (A0 ∪ B0) (A' ∪ B') := by
  obtain ⟨Ae, Be, hMe⟩ := hnonempty
  obtain ⟨a₀, ha₀⟩ := hMe.biclique.left_nonempty
  obtain ⟨b₀, hb₀⟩ := hMe.biclique.right_nonempty
  have hex_deg : ∃ v ∈ List.finRange n, (G.neighborFinset v).Nonempty :=
    ⟨a₀, List.mem_finRange a₀, b₀, (G.mem_neighborFinset a₀ b₀).mpr
      (hMe.biclique.complete a₀ ha₀ b₀ hb₀)⟩
  have hfind : ∃ v₀, ((List.finRange n).find? fun v ↦ (G.neighborFinset v).Nonempty) = some v₀ := by
    cases hf : (List.finRange n).find? (fun v ↦ decide (G.neighborFinset v).Nonempty) with
    | none =>
      exfalso
      obtain ⟨v, hv, hne⟩ := hex_deg
      have hfalse := List.find?_eq_none.mp hf v hv
      exact hfalse (decide_eq_true hne)
    | some v₀ => exact ⟨v₀, rfl⟩
  obtain ⟨v₀, hv₀⟩ := hfind
  have hv₀b : decide (G.neighborFinset v₀).Nonempty = true :=
    List.find?_some (p := fun v ↦ decide (G.neighborFinset v).Nonempty) hv₀
  have hv₀ne : (G.neighborFinset v₀).Nonempty := of_decide_eq_true hv₀b
  have hv₀min : ∀ u : Fin n, u < v₀ → G.neighborFinset u = ∅ := by
    intro u huv
    by_contra hne
    have hne' : (G.neighborFinset u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hidx : ∃ i, ∃ hi : i < (List.finRange n).length,
        (List.finRange n)[i] = v₀ ∧
        ∀ j < i, ∀ hj : j < (List.finRange n).length,
          decide ((G.neighborFinset (List.finRange n)[j]).Nonempty) = false := by
      have := List.find?_eq_some_iff_getElem.mp hv₀
      obtain ⟨_, i, hi, heq, hprev⟩ := this
      exact ⟨i, hi, heq, fun j hji _ ↦ by simpa using hprev j hji⟩
    obtain ⟨i, hi, heq, hprev⟩ := hidx
    have hieq : i = v₀.1 := by
      have := congrArg Fin.val heq
      simpa using this
    have hu_lt_i : u.1 < i := hieq ▸ huv
    have hfalse := hprev u.1 hu_lt_i (by rw [List.length_finRange]; exact u.isLt)
    have hget : (List.finRange n)[u.1]'(by rw [List.length_finRange]; exact u.isLt) = u := by
      ext; simp
    rw [hget] at hfalse
    exact absurd (decide_eq_true hne') (by rw [hfalse]; decide)
  obtain ⟨w₀, hw₀⟩ := hv₀ne
  have hbic0 : IsInducedBiclique G {v₀} {w₀} :=
    ⟨Finset.singleton_nonempty v₀, Finset.singleton_nonempty w₀, by simp, by simp,
     fun a ha b hb ↦ by
       rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
       exact (G.mem_neighborFinset v₀ w₀).mp hw₀⟩
  obtain ⟨A₁, B₁, hA1, _, hM1⟩ := exists_isMaximalInducedBiclique_superset G hbic0
  obtain ⟨A0, B0, hret0, hA0sub, _, hM0, hmin0⟩ :=
    leastBiclique_spec G (Finset.singleton_nonempty v₀) (by simp) (by simp)
      (fun _ _ _ hb ↦ absurd hb (Finset.notMem_empty _))
      ⟨A₁, B₁, hA1, Finset.empty_subset B₁, hM1⟩
  refine ⟨A0, B0, ?_, hM0, ?_⟩
  · dsimp [leastBicliqueOfGraph]
    simp [hv₀, hret0]
  · intro A' B' hM'
    by_cases hv₀in : v₀ ∈ A' ∪ B'
    · rcases Finset.mem_union.mp hv₀in with hvA' | hvB'
      · exact hmin0 A' B' (Finset.singleton_subset_iff.mpr hvA') (Finset.empty_subset _) hM'
      · have hsym := hmin0 B' A' (Finset.singleton_subset_iff.mpr hvB') (Finset.empty_subset _)
          hM'.symm
        simpa [Finset.union_comm B' A'] using hsym
    · right
      refine ⟨v₀, Finset.mem_union_left B0 (hA0sub (Finset.mem_singleton_self v₀)), hv₀in,
        fun u huv ↦ ?_⟩
      have hdeg0 := hv₀min u huv
      have hu0 : u ∉ A0 ∪ B0 := by
        intro hu
        rcases Finset.mem_union.mp hu with huA | huB
        · obtain ⟨b, hb⟩ := hM0.biclique.right_nonempty
          exact Finset.notMem_empty b (hdeg0 ▸ (G.mem_neighborFinset u b).mpr
            (hM0.biclique.complete u huA b hb))
        · obtain ⟨a, ha⟩ := hM0.biclique.left_nonempty
          exact Finset.notMem_empty a (hdeg0 ▸ (G.mem_neighborFinset u a).mpr
            (hM0.biclique.complete a ha u huB).symm)
      have hu' : u ∉ A' ∪ B' := by
        intro hu
        rcases Finset.mem_union.mp hu with huA | huB
        · obtain ⟨b, hb⟩ := hM'.biclique.right_nonempty
          exact Finset.notMem_empty b (hdeg0 ▸ (G.mem_neighborFinset u b).mpr
            (hM'.biclique.complete u huA b hb))
        · obtain ⟨a, ha⟩ := hM'.biclique.left_nonempty
          exact Finset.notMem_empty a (hdeg0 ▸ (G.mem_neighborFinset u a).mpr
            (hM'.biclique.complete a ha u huB).symm)
      exact ⟨fun h ↦ absurd h hu0, fun h ↦ absurd h hu'⟩

/-- Soundness of `leastBicliqueOfGraph`: if it returns `some B0`, then `B0` is an MIB. -/
theorem leastBicliqueOfGraph_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B0 : Finset (Fin n) × Finset (Fin n)}
    (hsome : (leastBicliqueOfGraph G).ret = some B0) :
    IsMaximalInducedBiclique G B0.1 B0.2 := by
  dsimp [leastBicliqueOfGraph] at hsome
  cases hf : (List.finRange n).find? (fun v ↦ decide (G.neighborFinset v).Nonempty) with
  | none => rw [hf] at hsome; simp at hsome
  | some v₀ =>
    rw [hf] at hsome
    exact (leastBiclique_sound G (Finset.singleton_nonempty v₀) (by simp) (by simp)
      (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)) hsome).2.2

end LeastBiclique

end Papers.arxiv_1810_11421

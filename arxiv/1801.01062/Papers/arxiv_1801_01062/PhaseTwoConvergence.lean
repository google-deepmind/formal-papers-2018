module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_1801_01062.PhaseTwoAlgorithm

import Mathlib.Order.KonigLemma

/-!
# Convergence and Non-Convergence Criteria for Phase 2 of the Extending Window Method

Equivalent characterizations of non-convergence of Phase 2 via Kőnig's infinity lemma, stability of
Phase 2 candidate families, the constant-block stabilization and non-convergence test, the Phase 2
Rauzy digraph and infinite-walk / cycle criteria, and concrete convergent and non-convergent
numeration-system witnesses from Jan Legerský and Milena Svobodová, *Construction of Algorithms for
Parallel Addition* (`arXiv:1801.01062v2`, Sections 5.2 and 6), proved under standard Lean axioms.

Because `IsPhaseTwoFamily`, `IsStablePhaseTwo`, and `rauzyDigraph` operate over arbitrary digit
subsets of `ℂ`, all results apply directly both in `ℤ[β]` (Section 5.2) and in `ℤ[ω]` for any
algebraic integer `ω` with `β ∈ ℤ[ω]` (Section 6).

## Main declarations

- **Non-convergence equivalences**: `tfae_phaseTwo_not_converges`.
- **Stability and constant-block test**: `IsStablePhaseTwo`, `constBlockSet`,
  `constBlockSet_eq_of_stable`, `card_constBlockSet_eq_of_stable`,
  `not_phaseTwoConverges_of_constBlockSet_eq`.
- **Rauzy digraph and cycle criteria**: `RauzyVertex`, `RauzyVertex.finite`, `rauzyDigraph`,
  `IsInfiniteWalk`, `not_phaseTwoConverges_of_infiniteWalk_rauzyDigraph`,
  `exists_eventuallyPeriodic_infiniteWalk_from_iff`,
  `exists_infiniteWalk_from_iff_exists_reachable_cycle`,
  `exists_infiniteWalk_iff_not_isAcyclic`,
  `not_phaseTwoConverges_of_exists_reachable_cycle_rauzyDigraph`.
- **Concrete witnesses**: `chowRobertson_phaseTwo_converges`, `binaryCarry_phaseTwo_not_converges`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 5.2 (Lemma 5.8, Definitions 5.9 and 5.11, Theorems 5.10 and 5.12)**:
  `tfae_phaseTwo_not_converges`, `IsStablePhaseTwo`, `constBlockSet`, `constBlockSet_eq_of_stable`,
  `card_constBlockSet_eq_of_stable`, `not_phaseTwoConverges_of_constBlockSet_eq`, `RauzyVertex`,
  `rauzyDigraph`, `IsInfiniteWalk`, `not_phaseTwoConverges_of_infiniteWalk_rauzyDigraph`,
  `exists_eventuallyPeriodic_infiniteWalk_from_iff`,
  `exists_infiniteWalk_from_iff_exists_reachable_cycle`, `exists_infiniteWalk_iff_not_isAcyclic`,
  `not_phaseTwoConverges_of_exists_reachable_cycle_rauzyDigraph`.
- **Section 6**: all Phase 2 stability and Rauzy-graph theorems apply without restriction to
  `β ∈ ℤ[ω]` and `A, B ⊆ ℤ[ω]`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Relation

section NonConvergenceTFAE

/-- Any monotonically non-increasing sequence of natural numbers is eventually constant. -/
private lemma antitone_nat_eventually_const {c : ℕ → ℕ} (hc : ∀ k, c (k + 1) ≤ c k) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, c k = c k₀ := by
  have hS_ne : (Set.range c).Nonempty := ⟨c 0, 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ := Nat.sInf_mem hS_ne
  refine ⟨k₀, fun k hk ↦ le_antisymm ?_ ?_⟩
  · induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hc k).trans ih
  · rw [hk₀]
    exact Nat.sInf_le ⟨k, rfl⟩

/-- Equivalent characterizations of non-convergence of Phase 2: for a finite input alphabet `B`,
nonempty initial set `Q₀`, and any Phase 2 family `Qset`, the following are equivalent:
1. Phase 2 does not converge (`¬ PhaseTwoConverges B Qset`);
2. for every `k : ℕ`, there exists `w : Fin (k + 1) → ℂ` in `B` with `2 ≤ (Qset k w).card`;
3. there exists an infinite `B`-sequence `w : ℕ → ℂ` and `1 ≤ k₀` such that for all `k ≥ k₀`,
   `(Qset k (fun i ↦ w i.1)).card = (Qset (k - 1) (fun i ↦ w i.1)).card` and
   `2 ≤ (Qset k (fun i ↦ w i.1)).card`. -/
theorem tfae_phaseTwo_not_converges {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hB : B.Finite) (hQ₀ : Q₀.Nonempty) (hP : IsPhaseTwoFamily β A B Q₀ Qset) :
    List.TFAE
      [¬ PhaseTwoConverges B Qset,
       ∀ k : ℕ, ∃ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ B) ∧ 2 ≤ (Qset k w).card,
       ∃ w : ℕ → ℂ, (∀ j, w j ∈ B) ∧
         ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
           (Qset k (fun i ↦ w i.1)).card = (Qset (k - 1) (fun i ↦ w i.1)).card ∧
           2 ≤ (Qset k (fun i ↦ w i.1)).card] := by
  tfae_have 1 → 2 := by
    intro hnc k
    simp only [phaseTwoConverges_iff, phaseTwoConvergesAt_iff] at hnc
    push Not at hnc
    obtain ⟨w, hw, hne⟩ := hnc k
    have hpos : 1 ≤ (Qset k w).card := (hP.nonempty hQ₀ k w hw).card_pos
    exact ⟨w, hw, by omega⟩
  tfae_have 2 → 3 := by
    intro hall
    let α : ℕ → Type := fun k ↦ { u : Fin (k + 1) → ℂ // (∀ i, u i ∈ B) ∧ 2 ≤ (Qset k u).card }
    have hfinB : Finite B := hB.to_subtype
    have hfin0 : Finite (α 0) := by
      refine Finite.of_injective (fun a : α 0 ↦ (⟨a.1 0, a.2.1 0⟩ : B)) fun a b hab ↦ ?_
      exact Subtype.ext (funext fun i ↦ Fin.eq_zero i ▸ congrArg Subtype.val hab)
    have hne : ∀ k : ℕ, Nonempty (α k) := fun k ↦ let ⟨w, hw, hc⟩ := hall k; ⟨⟨w, hw, hc⟩⟩
    let π : {i j : ℕ} → (hij : i ≤ j) → α j → α i := fun {i j} hij a ↦
      ⟨fun m ↦ a.1 ⟨m.1, by omega⟩, fun m ↦ a.2.1 ⟨m.1, by omega⟩,
        a.2.2.trans (Finset.card_le_card (hP.subset_of_le hij a.1 a.2.1))⟩
    have hπ_refl : ∀ ⦃i⦄ (a : α i), π rfl.le a = a := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
    have hπ_trans : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (a : α k),
        π hij (π hjk a) = π (hij.trans hjk) a := fun _ _ _ _ _ _ ↦ rfl
    have hfin_fiber : ∀ (i : ℕ) (a : α i),
        {b : α (i + 1) | π (Nat.le_add_right i 1) b = a}.Finite := by
      intro i a
      refine Set.finite_coe_iff.mp (Finite.of_injective
        (fun b : {b : α (i + 1) | π (Nat.le_add_right i 1) b = a} ↦
          (⟨b.1.1 (Fin.last (i + 1)), b.1.2.1 (Fin.last (i + 1))⟩ : B)) fun b₁ b₂ hbeq ↦ ?_)
      have hproj : π (Nat.le_add_right i 1) b₁.1 = π (Nat.le_add_right i 1) b₂.1 :=
        b₁.2.trans b₂.2.symm
      apply Subtype.ext; apply Subtype.ext; ext m
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp m.isLt) with hm | hm
      · exact congrFun (congrArg Subtype.val hproj) ⟨m.1, hm⟩
      · exact (Fin.ext hm : m = Fin.last (i + 1)) ▸ congrArg Subtype.val hbeq
    obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π hπ_refl hπ_trans hfin_fiber
    let w : ℕ → ℂ := fun j ↦ (f j).1 (Fin.last j)
    have hwB : ∀ j, w j ∈ B := fun j ↦ (f j).2.1 (Fin.last j)
    have hf_eq : ∀ (k : ℕ), (f k).1 = fun i : Fin (k + 1) ↦ w i.1 := fun k ↦
      funext fun i ↦ congrFun (congrArg Subtype.val (hf (Nat.lt_succ_iff.mp i.isLt))) (Fin.last i.1)
    let c : ℕ → ℕ := fun k ↦ (Qset k (fun i ↦ w i.1)).card
    have hc_anti : ∀ k, c (k + 1) ≤ c k := fun k ↦ by
      have hsub := hP.subset_succ (fun i : Fin (k + 2) ↦ hwB i.1)
      have hfun : (fun i : Fin (k + 1) ↦ w (i.castSucc : Fin (k + 2)).1) = fun i ↦ w i.1 :=
        funext fun i ↦ congrArg w (Fin.val_castSucc i)
      rw [hfun] at hsub
      exact Finset.card_le_card hsub
    obtain ⟨k₀, hk₀⟩ := antitone_nat_eventually_const hc_anti
    refine ⟨w, hwB, k₀ + 1, Nat.le_add_left 1 k₀, fun k hk ↦ ⟨?_, ?_⟩⟩
    · exact (hk₀ k (by omega)).trans (hk₀ (k - 1) (by omega)).symm
    · have hc2 := (f k).2.2
      rwa [hf_eq k] at hc2
  tfae_have 3 → 1 := by
    rintro ⟨w, hw, k₀, _, hconst⟩ ⟨k, hconv⟩
    let k' : ℕ := max k k₀
    have h2 : 2 ≤ (Qset k' (fun i ↦ w i.1)).card := (hconst k' (le_max_right k k₀)).2
    have hsub := hP.subset_of_le (le_max_left k k₀) (fun i : Fin (k' + 1) ↦ w i.1) (fun i ↦ hw i.1)
    have h1 : (Qset k' (fun i ↦ w i.1)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (hconv _ fun i ↦ hw i.1)
    omega
  tfae_finish

end NonConvergenceTFAE

section StabilityAndBBB

/-- Stability of Phase 2: for every `k : ℕ` and every tuple `w : Fin (k + 3) → ℂ` in `B`,
equality of the right-tail sets `Qset (k + 1) (w ∘ succ) = Qset k (w ∘ succ ∘ castSucc)`
implies `Qset (k + 2) w = Qset (k + 1) (w ∘ castSucc)`. -/
def IsStablePhaseTwo (B : Set ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) : Prop :=
  ∀ k : ℕ, ∀ w : Fin (k + 3) → ℂ, (∀ i, w i ∈ B) →
    Qset (k + 1) (fun i ↦ w i.succ) = Qset k (fun i ↦ w i.succ.castSucc) →
    Qset (k + 2) w = Qset (k + 1) (fun i ↦ w i.castSucc)

lemma isStablePhaseTwo_def (B : Set ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) :
    IsStablePhaseTwo B Qset =
      ∀ k : ℕ, ∀ w : Fin (k + 3) → ℂ, (∀ i, w i ∈ B) →
        Qset (k + 1) (fun i ↦ w i.succ) = Qset k (fun i ↦ w i.succ.castSucc) →
        Qset (k + 2) w = Qset (k + 1) (fun i ↦ w i.castSucc) := rfl

@[simp, grind =] theorem isStablePhaseTwo_iff {B : Set ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} :
    IsStablePhaseTwo B Qset ↔
      ∀ k : ℕ, ∀ w : Fin (k + 3) → ℂ, (∀ i, w i ∈ B) →
        Qset (k + 1) (fun i ↦ w i.succ) = Qset k (fun i ↦ w i.succ.castSucc) →
        Qset (k + 2) w = Qset (k + 1) (fun i ↦ w i.castSucc) := .rfl

/-- Constant-block weight coefficient set `Q_{[b, ..., b]}` for block length `m` (for `1 ≤ m`). -/
def constBlockSet (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (b : ℂ) (m : ℕ) :
    Finset ℂ :=
  Qset (m - 1) (fun _ ↦ b)

lemma constBlockSet_def (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (b : ℂ) (m : ℕ) :
    constBlockSet Qset b m = Qset (m - 1) (fun _ ↦ b) := rfl

@[simp, grind =] theorem constBlockSet_succ
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (b : ℂ) (m : ℕ) :
    constBlockSet Qset b (m + 1) = Qset m (fun _ ↦ b) := rfl

/-- In a stable Phase 2 family, if `constBlockSet Qset b m₀` and `constBlockSet Qset b (m₀ - 1)`
have the same cardinality for some `2 ≤ m₀` and `b ∈ B`, then `constBlockSet Qset b m` equals
`constBlockSet Qset b m₀` for every `m ≥ m₀ - 1`. -/
theorem constBlockSet_eq_of_stable {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hstab : IsStablePhaseTwo B Qset)
    {b : ℂ} (hb : b ∈ B) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (heq : (constBlockSet Qset b m₀).card = (constBlockSet Qset b (m₀ - 1)).card) :
    ∀ m, m₀ - 1 ≤ m → constBlockSet Qset b m = constBlockSet Qset b m₀ := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hm₀
  have hsub₀ : constBlockSet Qset b (k₀ + 2) ⊆ constBlockSet Qset b (k₀ + 1) := by
    simpa only [constBlockSet_succ] using hP.subset_succ (k := k₀) (w := fun _ ↦ b) (fun _ ↦ hb)
  have heq₀ : constBlockSet Qset b (k₀ + 2) = constBlockSet Qset b (k₀ + 1) :=
    Finset.eq_of_subset_of_card_le hsub₀ heq.ge
  have hstep : ∀ n : ℕ,
      constBlockSet Qset b (k₀ + n + 2) = constBlockSet Qset b (k₀ + n + 1) := by
    intro n
    induction n with
    | zero => exact heq₀
    | succ n ih =>
      have h := hstab (k₀ + n) (fun _ ↦ b) (fun _ ↦ hb)
      simp only [constBlockSet_succ] at ih ⊢
      exact h ih
  have hconst : ∀ n : ℕ, constBlockSet Qset b (k₀ + n + 2) = constBlockSet Qset b (k₀ + 2) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      calc constBlockSet Qset b (k₀ + (n + 1) + 2)
          = constBlockSet Qset b (k₀ + (n + 1) + 1) := hstep (n + 1)
        _ = constBlockSet Qset b (k₀ + n + 2) := rfl
        _ = constBlockSet Qset b (k₀ + 2) := ih
  intro m hm
  have hlt_or_eq : m = k₀ + 1 ∨ k₀ + 2 ≤ m := by omega
  rcases hlt_or_eq with rfl | hle
  · exact heq₀.symm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa only [Nat.add_right_comm] using hconst n

/-- Constant-block cardinality stabilization: under stability, once
`(constBlockSet Qset b m₀).card = (constBlockSet Qset b (m₀ - 1)).card` for `2 ≤ m₀` and
`b ∈ B`, the cardinality remains equal to `(constBlockSet Qset b m₀).card` for all `m ≥ m₀ - 1`. -/
theorem card_constBlockSet_eq_of_stable {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hstab : IsStablePhaseTwo B Qset)
    {b : ℂ} (hb : b ∈ B) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (heq : (constBlockSet Qset b m₀).card = (constBlockSet Qset b (m₀ - 1)).card) :
    ∀ m, m₀ - 1 ≤ m → (constBlockSet Qset b m).card = (constBlockSet Qset b m₀).card :=
  fun m hm ↦ congrArg Finset.card (constBlockSet_eq_of_stable hP hstab hb hm₀ heq m hm)

/-- Constant-block non-convergence criterion: if Phase 2 is stable and `constBlockSet Qset b m₀`
and `constBlockSet Qset b (m₀ - 1)` have equal cardinality at least `2` for some `b ∈ B` and
`2 ≤ m₀`, then Phase 2 does not converge. -/
theorem not_phaseTwoConverges_of_constBlockSet_eq {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hstab : IsStablePhaseTwo B Qset)
    {b : ℂ} (hb : b ∈ B) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (heq : (constBlockSet Qset b m₀).card = (constBlockSet Qset b (m₀ - 1)).card)
    (hge : 2 ≤ (constBlockSet Qset b m₀).card) :
    ¬ PhaseTwoConverges B Qset := by
  rintro ⟨k, hconv⟩
  let m : ℕ := max m₀ (k + 1)
  have hm_ge : m₀ - 1 ≤ m := by omega
  have hk_le : k ≤ m - 1 := by omega
  have hcard_eq := card_constBlockSet_eq_of_stable hP hstab hb hm₀ heq m hm_ge
  have hsub := hP.subset_of_le hk_le (fun _ ↦ b) (fun _ ↦ hb)
  have hle : (constBlockSet Qset b m).card ≤ 1 := by
    rw [constBlockSet_def]
    exact (Finset.card_le_card hsub).trans_eq (hconv (fun _ ↦ b) (fun _ ↦ hb))
  omega

end StabilityAndBBB

section RauzyGraph

/-- Vertex type `V_k` of the Rauzy graph for length `k ≥ 2`: `k`-tuples `u : Fin k → ℂ` in `B`
whose weight-coefficient set size did not decrease from prefix length `k - 1` to `k`. -/
def RauzyVertex (B : Set ℂ) (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ)
    (k : ℕ) (hk : 2 ≤ k) : Type :=
  { u : Fin k → ℂ // (∀ i, u i ∈ B) ∧
    (Qset (k - 1) (fun i ↦ u ⟨i.1, by omega⟩)).card =
      (Qset (k - 2) (fun i ↦ u ⟨i.1, by omega⟩)).card }

@[ext] theorem RauzyVertex.ext {B : Set ℂ} {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    {k : ℕ} {hk : 2 ≤ k} {u v : RauzyVertex B Qset k hk} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Finiteness of `RauzyVertex B Qset k hk` when `B` is finite. -/
theorem RauzyVertex.finite {B : Set ℂ} (hB : B.Finite)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) (hk : 2 ≤ k) :
    Finite (RauzyVertex B Qset k hk) := by
  have hfinB : Finite B := hB.to_subtype
  refine Finite.of_injective
    (fun u : RauzyVertex B Qset k hk ↦ fun i : Fin k ↦ (⟨u.1 i, u.2.1 i⟩ : B)) fun u v huv ↦ ?_
  exact RauzyVertex.ext (funext fun i ↦ congrArg Subtype.val (congrFun huv i))

/-- Typeclass finiteness of `RauzyVertex B Qset k hk` when `Finite B` is available. -/
instance RauzyVertex.instFinite {B : Set ℂ} [Finite B]
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) (hk : 2 ≤ k) :
    Finite (RauzyVertex B Qset k hk) :=
  RauzyVertex.finite (Set.finite_coe_iff.mp ‹Finite B›) Qset k hk

/-- Rauzy digraph `G_k = (V_k, E_k)` for length `k ≥ 2`: an arc `u → v` exists precisely when
the `(k - 1)`-suffix of `u` equals the `(k - 1)`-prefix of `v`. -/
def rauzyDigraph (B : Set ℂ) (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ)
    (k : ℕ) (hk : 2 ≤ k) : Digraph (RauzyVertex B Qset k hk) where
  Adj u v := ∀ i : Fin (k - 1), u.1 ⟨i.1 + 1, by omega⟩ = v.1 ⟨i.1, by omega⟩

lemma rauzyDigraph_def (B : Set ℂ) (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ)
    (k : ℕ) (hk : 2 ≤ k) :
    rauzyDigraph B Qset k hk =
      ⟨fun u v ↦ ∀ i : Fin (k - 1), u.1 ⟨i.1 + 1, by omega⟩ = v.1 ⟨i.1, by omega⟩⟩ := rfl

@[simp, grind =] theorem rauzyDigraph_adj (B : Set ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) (hk : 2 ≤ k)
    (u v : RauzyVertex B Qset k hk) :
    (rauzyDigraph B Qset k hk).Adj u v ↔
      ∀ i : Fin (k - 1), u.1 ⟨i.1 + 1, by omega⟩ = v.1 ⟨i.1, by omega⟩ := .rfl

/-- An infinite directed walk `p : ℕ → V` in a digraph `G` satisfies `G.Adj (p i) (p (i + 1))`
for every `i : ℕ`. -/
def IsInfiniteWalk {V : Type*} (G : Digraph V) (p : ℕ → V) : Prop :=
  ∀ i : ℕ, G.Adj (p i) (p (i + 1))

lemma isInfiniteWalk_def {V : Type*} (G : Digraph V) (p : ℕ → V) :
    IsInfiniteWalk G p = ∀ i : ℕ, G.Adj (p i) (p (i + 1)) := rfl

@[simp, grind =] theorem isInfiniteWalk_iff {V : Type*} {G : Digraph V} {p : ℕ → V} :
    IsInfiniteWalk G p ↔ ∀ i : ℕ, G.Adj (p i) (p (i + 1)) := .rfl

/-- Every step of an infinite walk is an arc of `G`. -/
theorem IsInfiniteWalk.adj {V : Type*} {G : Digraph V} {p : ℕ → V}
    (hp : IsInfiniteWalk G p) (i : ℕ) : G.Adj (p i) (p (i + 1)) := hp i

/-- Shifting an infinite walk by `n` steps yields an infinite walk. -/
theorem IsInfiniteWalk.shift {V : Type*} {G : Digraph V} {p : ℕ → V}
    (hp : IsInfiniteWalk G p) (n : ℕ) : IsInfiniteWalk G (fun i ↦ p (i + n)) :=
  fun i ↦ by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hp (i + n)

/-- Reachability along an infinite walk: `a ≤ b` implies `ReflTransGen G.Adj (p a) (p b)`. -/
theorem IsInfiniteWalk.reflTransGen_of_le {V : Type*} {G : Digraph V} {p : ℕ → V}
    (hp : IsInfiniteWalk G p) {a b : ℕ} (hab : a ≤ b) : ReflTransGen G.Adj (p a) (p b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ b _ ih => exact ih.tail (hp b)

/-- Positive-length reachability along an infinite walk: `a < b` implies
`TransGen G.Adj (p a) (p b)`. -/
theorem IsInfiniteWalk.transGen_of_lt {V : Type*} {G : Digraph V} {p : ℕ → V}
    (hp : IsInfiniteWalk G p) {a b : ℕ} (hab : a < b) : TransGen G.Adj (p a) (p b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d with
  | zero => exact .single (hp a)
  | succ d ih => simpa only [Nat.add_assoc] using ih.tail (hp (a + d + 1))

/-- Rauzy-graph criterion for non-convergence: if Phase 2 is stable and there exist `k₀ ≥ 2`,
`w : Fin (k₀ + 1) → ℂ` in `B` with `1 < (Qset (k₀ - 1) (fun i ↦ w ⟨i.1, by omega⟩)).card`, and
an infinite walk in `rauzyDigraph B Qset k₀ hk₀` starting at `fun i ↦ w i.succ`, then Phase 2
does not converge. -/
theorem not_phaseTwoConverges_of_infiniteWalk_rauzyDigraph
    {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hstab : IsStablePhaseTwo B Qset)
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (w : Fin (k₀ + 1) → ℂ) (hw : ∀ i, w i ∈ B)
    (hlt : 1 < (Qset (k₀ - 1) (fun i ↦ w ⟨i.1, by omega⟩)).card)
    (hwalk : ∃ p : ℕ → RauzyVertex B Qset k₀ hk₀,
      IsInfiniteWalk (rauzyDigraph B Qset k₀ hk₀) p ∧ (p 0).1 = fun i : Fin k₀ ↦ w i.succ) :
    ¬ PhaseTwoConverges B Qset := by
  obtain ⟨m, hk₀_eq⟩ := Nat.exists_eq_add_of_le' hk₀; subst hk₀_eq
  obtain ⟨p, hp, hp0⟩ := hwalk
  let seq : ℕ → ℂ := fun j ↦ match j with | 0 => w 0 | n + 1 => (p n).1 ⟨0, by omega⟩
  have hseqB : ∀ j, seq j ∈ B := fun j ↦
    match j with | 0 => hw 0 | n + 1 => (p n).2.1 ⟨0, by omega⟩
  have hp_shift : ∀ (ℓ r : ℕ) (hr : r < m + 2),
      (p ℓ).1 ⟨r, hr⟩ = (p (ℓ + r)).1 ⟨0, by omega⟩ := by
    intro ℓ r; induction r generalizing ℓ with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      calc (p ℓ).1 ⟨r + 1, hr⟩ = (p (ℓ + 1)).1 ⟨r, by omega⟩ := hp ℓ ⟨r, by omega⟩
        _ = (p (ℓ + 1 + r)).1 ⟨0, by omega⟩ := ih (ℓ + 1) (by omega)
        _ = (p (ℓ + (r + 1))).1 ⟨0, by omega⟩ := by rw [show ℓ + 1 + r = ℓ + (r + 1) by omega]
  have hp_seq : ∀ (ℓ r : ℕ) (hr : r < m + 2), (p ℓ).1 ⟨r, hr⟩ = seq (ℓ + 1 + r) := fun ℓ r hr ↦ by
    rw [hp_shift ℓ r hr, show ℓ + 1 + r = (ℓ + r) + 1 by omega]
  have hvertex_eq : ∀ ℓ : ℕ,
      Qset (m + 1) (fun i ↦ seq (ℓ + 1 + i.1)) = Qset m (fun i ↦ seq (ℓ + 1 + i.1)) := by
    intro ℓ
    have hv : (Qset (m + 1) (fun i : Fin (m + 2) ↦ (p ℓ).1 ⟨i.1, by omega⟩)).card =
        (Qset m (fun i : Fin (m + 1) ↦ (p ℓ).1 ⟨i.1, by omega⟩)).card := (p ℓ).2.2
    rw [show (fun i : Fin (m + 2) ↦ (p ℓ).1 ⟨i.1, by omega⟩) =
        fun i : Fin (m + 2) ↦ seq (ℓ + 1 + i.1) from funext fun i ↦ hp_seq ℓ i.1 (by omega),
      show (fun i : Fin (m + 1) ↦ (p ℓ).1 ⟨i.1, by omega⟩) =
        fun i : Fin (m + 1) ↦ seq (ℓ + 1 + i.1) from funext fun i ↦ hp_seq ℓ i.1 (by omega)] at hv
    have hsub := hP.subset_succ (k := m) (w := fun i ↦ seq (ℓ + 1 + i.1)) (fun _ ↦ hseqB _)
    exact Finset.eq_of_subset_of_card_le hsub hv.ge
  have hstep_all : ∀ j s : ℕ, 1 ≤ s + j →
      Qset (m + j + 1) (fun i ↦ seq (s + i.1)) = Qset (m + j) (fun i ↦ seq (s + i.1)) := by
    intro j; induction j with
    | zero =>
      intro s hs
      obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
      exact hvertex_eq ℓ
    | succ j ih =>
      intro s _
      have h := hstab (m + j) (fun i ↦ seq (s + i.1)) (fun _ ↦ hseqB _)
      rw [show (fun i : Fin (m + j + 2) ↦ seq (s + i.succ.1)) =
            fun i : Fin (m + j + 1 + 1) ↦ seq (s + 1 + i.1) from
            funext fun i ↦ congrArg seq
              ((Nat.add_assoc s i.1 1).symm.trans (Nat.add_right_comm s 1 i.1).symm),
          show (fun i : Fin (m + j + 1) ↦ seq (s + i.succ.castSucc.1)) =
            fun i : Fin (m + j + 1) ↦ seq (s + 1 + i.1) from
            funext fun i ↦ congrArg seq
              ((Nat.add_assoc s i.1 1).symm.trans (Nat.add_right_comm s 1 i.1).symm)] at h
      have hcast : (fun i : Fin (m + j + 2) ↦ seq (s + i.castSucc.1)) =
          fun i : Fin (m + j + 2) ↦ seq (s + i.1) := rfl
      have hres := h (ih (s + 1) (by omega))
      rw [hcast] at hres
      exact hres
  have hconst_all : ∀ j : ℕ,
      Qset (m + j + 1) (fun i ↦ seq i.1) = Qset (m + 1) (fun i ↦ seq i.1) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      have hs := hstep_all (j + 1) 0 (by omega)
      simp only [Nat.zero_add] at hs
      exact hs.trans ih
  have hinit_eq : (fun i : Fin (m + 2) ↦ seq i.1) = fun i : Fin (m + 2) ↦ w ⟨i.1, by omega⟩ := by
    ext i
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; rfl
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
      have hp_s := hp_seq 0 r (by omega)
      rw [show 0 + 1 + r = i.1 by omega] at hp_s
      rw [← hp_s, hp0]
      exact congrArg w (Fin.ext (by simp only [Fin.val_succ]; omega))
  have hlt' : 1 < (Qset (m + 1) (fun i ↦ seq i.1)).card := by rw [hinit_eq]; exact hlt
  rintro ⟨k, hconv⟩
  have hsub := hP.subset_of_le (by omega : k ≤ m + k + 1)
    (fun i : Fin (m + k + 1 + 1) ↦ seq i.1) (fun _ ↦ hseqB _)
  have hle : (Qset (m + k + 1) (fun i ↦ seq i.1)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans_eq (hconv _ fun _ ↦ hseqB _)
  rw [← hconst_all k] at hlt'
  omega

private theorem exists_finiteWalk_of_reflTransGen {V : Type*} {G : Digraph V} {v u : V}
    (h : ReflTransGen G.Adj v u) :
    ∃ (L : ℕ) (f : ℕ → V), f 0 = v ∧ f L = u ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ v, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | @tail x y _ hxy ih =>
    obtain ⟨L, f, hf0, hfL, hfadj⟩ := ih
    refine ⟨L + 1, fun i ↦ if i ≤ L then f i else y, by simp only [Nat.zero_le, ↓reduceIte, hf0],
      by simp only [Nat.not_succ_le_self, ↓reduceIte], fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · dsimp only; split_ifs <;> first | exact hfadj i hilt | omega
    · dsimp only; split_ifs <;> first | (rw [hfL]; exact hxy) | omega

private theorem exists_closedWalk_of_transGen {V : Type*} {G : Digraph V} {u : V}
    (h : TransGen G.Adj u u) :
    ∃ (L : ℕ) (f : ℕ → V), 1 ≤ L ∧ f 0 = u ∧ f L = u ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨y, huy, hyu⟩ := TransGen.head'_iff.mp h
  obtain ⟨L, f, hf0, hfL, hfadj⟩ := exists_finiteWalk_of_reflTransGen hyu
  refine ⟨L + 1, fun i ↦ match i with | 0 => u | n + 1 => f n, Nat.le_add_left 1 L, rfl, hfL,
    fun i hi ↦ ?_⟩
  cases i with
  | zero => change G.Adj u (f 0); rw [hf0]; exact huy
  | succ n => exact hfadj n (Nat.lt_of_succ_lt_succ hi)

private theorem exists_reachable_cycle_of_infiniteWalk {V : Type*} [Finite V] {G : Digraph V}
    {v₀ : V} {p : ℕ → V} (hp : IsInfiniteWalk G p) (hp0 : p 0 = v₀) :
    ∃ u : V, ReflTransGen G.Adj v₀ u ∧ TransGen G.Adj u u := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite p
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨p i, hp0 ▸ hp.reflTransGen_of_le (Nat.zero_le i),
      by simpa only [hij] using hp.transGen_of_lt hlt⟩
  · exact ⟨p j, hp0 ▸ hp.reflTransGen_of_le (Nat.zero_le j),
      by simpa only [hij] using hp.transGen_of_lt hgt⟩

/-- In any finite digraph `G`, an eventually periodic infinite walk starting at `v₀` exists if
and only if `v₀` can reach a directed cycle (`∃ u, ReflTransGen G.Adj v₀ u ∧ TransGen G.Adj u u`).
-/
theorem exists_eventuallyPeriodic_infiniteWalk_from_iff {V : Type*} [Finite V]
    (G : Digraph V) (v₀ : V) :
    (∃ p : ℕ → V, IsInfiniteWalk G p ∧ p 0 = v₀ ∧
        ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, p (n + T) = p n) ↔
      ∃ u : V, ReflTransGen G.Adj v₀ u ∧ TransGen G.Adj u u := by
  constructor
  · rintro ⟨p, hp, hp0, -⟩; exact exists_reachable_cycle_of_infiniteWalk hp hp0
  · rintro ⟨u, hvu, huu⟩
    obtain ⟨L₁, f₁, hf₁0, hf₁L, hf₁adj⟩ := exists_finiteWalk_of_reflTransGen hvu
    obtain ⟨L₂, f₂, hL₂pos, hf₂0, hf₂L, hf₂adj⟩ := exists_closedWalk_of_transGen huu
    let g : ℕ → V := fun n ↦ f₂ (n % L₂)
    have hg0 : g 0 = u := by dsimp only [g]; rw [Nat.zero_mod, hf₂0]
    have hg_adj : ∀ n, G.Adj (g n) (g (n + 1)) := by
      intro n; dsimp only [g]
      rcases eq_or_lt_of_le hL₂pos with hL₂1 | hL₂gt1
      · have hL₂eq : L₂ = 1 := hL₂1.symm; subst hL₂eq
        simp only [Nat.mod_one]
        simpa only [hf₂0, hf₂L] using hf₂adj 0 (by omega)
      · have hmod : n % L₂ < L₂ := Nat.mod_lt n hL₂pos
        rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt hmod) with hlt | heq
        · rw [show (n + 1) % L₂ = n % L₂ + 1 by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hL₂gt1, Nat.mod_eq_of_lt hlt]]
          exact hf₂adj (n % L₂) hmod
        · rw [show (n + 1) % L₂ = 0 by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hL₂gt1, heq, Nat.mod_self], hf₂0, ← hf₂L]
          have h01 := hf₂adj (n % L₂) hmod; rwa [heq] at h01
    let p : ℕ → V := fun n ↦ if n ≤ L₁ then f₁ n else g (n - L₁)
    refine ⟨p, fun n ↦ ?_, ?_, L₁, L₂, hL₂pos, fun n hn ↦ ?_⟩
    · dsimp only [p]; split_ifs with h₁ h₂
      · exact hf₁adj n (by omega)
      · obtain rfl : n = L₁ := by omega
        rw [hf₁L, ← hg0]; convert hg_adj 0 using 2; omega
      · omega
      · convert hg_adj (n - L₁) using 2; omega
    · dsimp only [p]; split_ifs <;> [exact hf₁0; omega]
    · have hp_ge : ∀ m ≥ L₁, p m = g (m - L₁) := fun m hm ↦ by
        dsimp only [p]; split_ifs with h
        · obtain rfl : m = L₁ := by omega
          rw [tsub_self, hf₁L, hg0]
        · rfl
      rw [hp_ge (n + L₂) (by omega), hp_ge n hn]
      dsimp only [g]; rw [show n + L₂ - L₁ = (n - L₁) + L₂ by omega, Nat.add_mod_right]

/-- In any finite digraph `G`, an infinite walk starting at `v₀` exists if and only if `v₀` can
reach a directed cycle (`∃ u, ReflTransGen G.Adj v₀ u ∧ TransGen G.Adj u u`). -/
theorem exists_infiniteWalk_from_iff_exists_reachable_cycle {V : Type*} [Finite V]
    (G : Digraph V) (v₀ : V) :
    (∃ p : ℕ → V, IsInfiniteWalk G p ∧ p 0 = v₀) ↔
      ∃ u : V, ReflTransGen G.Adj v₀ u ∧ TransGen G.Adj u u :=
  ⟨fun ⟨_, hp, hp0⟩ ↦ exists_reachable_cycle_of_infiniteWalk hp hp0,
   fun h ↦ by
     obtain ⟨p, hp, hp0, -⟩ := (exists_eventuallyPeriodic_infiniteWalk_from_iff G v₀).mpr h
     exact ⟨p, hp, hp0⟩⟩

/-- In any finite digraph `G`, an infinite walk exists if and only if `G` is not acyclic. -/
theorem exists_infiniteWalk_iff_not_isAcyclic {V : Type*} [Finite V] (G : Digraph V) :
    (∃ p : ℕ → V, IsInfiniteWalk G p) ↔ ¬ G.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; push Not
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨u, huu⟩ ↦ ?_⟩
  · obtain ⟨u, -, huu⟩ :=
      (exists_infiniteWalk_from_iff_exists_reachable_cycle G (p 0)).mp ⟨p, hp, rfl⟩
    exact ⟨u, huu⟩
  · obtain ⟨p, hp, -⟩ :=
      (exists_infiniteWalk_from_iff_exists_reachable_cycle G u).mpr ⟨u, .refl, huu⟩
    exact ⟨p, hp⟩

/-- Finite-graph Rauzy criterion: when `B` is finite and Phase 2 is stable, if `w` in `B` has
`1 < (Qset (k₀ - 1) (w_0, ..., w_{-(k₀ - 1)})).card` and the vertex `v₀` corresponding to
`(w_{-1}, ..., w_{-k₀})` can reach a directed cycle in `rauzyDigraph B Qset k₀ hk₀`, then
Phase 2 does not converge. -/
theorem not_phaseTwoConverges_of_exists_reachable_cycle_rauzyDigraph
    {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hB : B.Finite) (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hstab : IsStablePhaseTwo B Qset)
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (w : Fin (k₀ + 1) → ℂ) (hw : ∀ i, w i ∈ B)
    (hlt : 1 < (Qset (k₀ - 1) (fun i ↦ w ⟨i.1, by omega⟩)).card)
    (v₀ : RauzyVertex B Qset k₀ hk₀) (hv₀ : v₀.1 = fun i : Fin k₀ ↦ w i.succ)
    (hcyc : ∃ u : RauzyVertex B Qset k₀ hk₀,
      ReflTransGen (rauzyDigraph B Qset k₀ hk₀).Adj v₀ u ∧
      TransGen (rauzyDigraph B Qset k₀ hk₀).Adj u u) :
    ¬ PhaseTwoConverges B Qset := by
  have hfin : Finite (RauzyVertex B Qset k₀ hk₀) := RauzyVertex.finite hB Qset k₀ hk₀
  obtain ⟨p, hp, hp0⟩ :=
    (exists_infiniteWalk_from_iff_exists_reachable_cycle
      (rauzyDigraph B Qset k₀ hk₀) v₀).mpr hcyc
  exact not_phaseTwoConverges_of_infiniteWalk_rauzyDigraph hP hstab hk₀ w hw hlt
    ⟨p, hp, (congrArg Subtype.val hp0).trans hv₀⟩

end RauzyGraph

section Witnesses

private noncomputable def chowRobertsonQset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ
  | 0, w => by
    classical
    exact if w 0 = 2 then {1} else if w 0 = 1 then {0, 1}
      else if w 0 = 0 then {0} else if w 0 = -1 then {-1, 0} else {-1}
  | _ + 1, w => by
    classical
    exact if w 0 = 2 then {1}
      else if w 0 = 1 then (if w 1 = 1 ∨ w 1 = 2 then {1} else {0})
      else if w 0 = 0 then {0}
      else if w 0 = -1 then (if w 1 = -2 ∨ w 1 = -1 then {-1} else {0})
      else {-1}

private lemma chowRobertson_pos_sub {k : ℕ} {w : Fin (k + 1) → ℂ} (hw : w 0 = 1 ∨ w 0 = 2) :
    chowRobertsonQset k w ⊆ {0, 1} := by
  classical
  cases k with
  | zero => rcases hw with h | h <;> simp only [chowRobertsonQset, h] <;> norm_num
  | succ k =>
    rcases hw with h | h <;> simp only [chowRobertsonQset, h] <;> norm_num
    split_ifs <;> simp

private lemma chowRobertson_nonpos_sub {k : ℕ} {w : Fin (k + 1) → ℂ}
    (hw : w 0 = -2 ∨ w 0 = -1 ∨ w 0 = 0) :
    chowRobertsonQset k w ⊆ {-1, 0} := by
  classical
  cases k with
  | zero => rcases hw with h | h | h <;> simp only [chowRobertsonQset, h] <;> norm_num
  | succ k =>
    rcases hw with h | h | h <;> simp only [chowRobertsonQset, h] <;> norm_num
    split_ifs <;> simp

private lemma chowRobertson_zero_eq {k : ℕ} {w : Fin (k + 1) → ℂ} (hw : w 0 = 0) :
    chowRobertsonQset k w = {0} := by
  classical
  cases k <;> simp only [chowRobertsonQset, hw] <;> norm_num

private lemma chowRobertson_sub_Q0 {k : ℕ} {w : Fin (k + 1) → ℂ}
    (hw : w 0 ∈ ({-2, -1, 0, 1, 2} : Set ℂ)) :
    chowRobertsonQset k w ⊆ {-1, 0, 1} := by
  have h1 : ({-1, 0} : Finset ℂ) ⊆ {-1, 0, 1} := by simp
  have h2 : ({0, 1} : Finset ℂ) ⊆ {-1, 0, 1} := by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with h | h | h | h | h
  · exact (chowRobertson_nonpos_sub (Or.inl h)).trans h1
  · exact (chowRobertson_nonpos_sub (Or.inr (Or.inl h))).trans h1
  · exact (chowRobertson_nonpos_sub (Or.inr (Or.inr h))).trans h1
  · exact (chowRobertson_pos_sub (Or.inl h)).trans h2
  · exact (chowRobertson_pos_sub (Or.inr h)).trans h2

private lemma chowRobertson_cover_one {k : ℕ} {w : Fin (k + 2) → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 ∈ ({-2, -1, 0, 1, 2} : Set ℂ))
    {q : ℂ} (hq : q ∈ chowRobertsonQset k (fun i ↦ w i.succ)) :
    ∃ qCur ∈ chowRobertsonQset (k + 1) w, w 0 + q - 2 * qCur ∈ ({-1, 0, 1} : Set ℂ) := by
  classical
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
  have hsplit : (w 1 = 1 ∨ w 1 = 2) ∨ (w 1 = -2 ∨ w 1 = -1 ∨ w 1 = 0) := by tauto
  rcases hsplit with h1 | h1
  · have hq' := chowRobertson_pos_sub h1 hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    refine ⟨1, by simp only [chowRobertsonQset, hw0, h1, ↓reduceIte]; norm_num, ?_⟩
    rcases hq' with rfl | rfl <;> norm_num [hw0]
  · have hnot : ¬ (w 1 = 1 ∨ w 1 = 2) := by rcases h1 with h | h | h <;> rw [h] <;> norm_num
    have hq' := chowRobertson_nonpos_sub h1 hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    refine ⟨0, by simp only [chowRobertsonQset, hw0]; norm_num; simp [hnot], ?_⟩
    rcases hq' with rfl | rfl <;> norm_num [hw0]

private lemma chowRobertson_cover_neg_one {k : ℕ} {w : Fin (k + 2) → ℂ}
    (hw0 : w 0 = -1) (hw1 : w 1 ∈ ({-2, -1, 0, 1, 2} : Set ℂ))
    {q : ℂ} (hq : q ∈ chowRobertsonQset k (fun i ↦ w i.succ)) :
    ∃ qCur ∈ chowRobertsonQset (k + 1) w, w 0 + q - 2 * qCur ∈ ({-1, 0, 1} : Set ℂ) := by
  classical
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
  have hsplit : (w 1 = -2 ∨ w 1 = -1) ∨ w 1 = 0 ∨ (w 1 = 1 ∨ w 1 = 2) := by tauto
  rcases hsplit with h1 | h1 | h1
  · have h1' : w 1 = -2 ∨ w 1 = -1 ∨ w 1 = 0 := by tauto
    have hq' := chowRobertson_nonpos_sub h1' hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    refine ⟨-1, by simp only [chowRobertsonQset, hw0, h1, ↓reduceIte]; norm_num, ?_⟩
    rcases hq' with rfl | rfl <;> norm_num [hw0]
  · have hnot : ¬ (w 1 = -2 ∨ w 1 = -1) := by rw [h1]; norm_num
    have hq' : q = 0 := by
      simpa only [chowRobertson_zero_eq (w := fun i ↦ w i.succ) h1, Finset.mem_singleton] using hq
    refine ⟨0, by simp only [chowRobertsonQset, hw0]; norm_num; simp [hnot], ?_⟩
    norm_num [hw0, hq']
  · have hnot : ¬ (w 1 = -2 ∨ w 1 = -1) := by rcases h1 with h | h <;> rw [h] <;> norm_num
    have hq' := chowRobertson_pos_sub h1 hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    refine ⟨0, by simp only [chowRobertsonQset, hw0]; norm_num; simp [hnot], ?_⟩
    rcases hq' with rfl | rfl <;> norm_num [hw0]

/-- Non-vacuity witness on a convergent numeration system (Chow–Robertson binary signed-digit
addition: `β = 2`, `A = {-1, 0, 1}`, `B = {-2, -1, 0, 1, 2}`): there exists a Phase 2 family
converging at depth `k = 1`, whose extracted weight function maps `(0, 0)` to `0` and satisfies
the local digit conversion condition. -/
theorem chowRobertson_phaseTwo_converges :
    let A : Set ℂ := {-1, 0, 1}
    let B : Set ℂ := {-2, -1, 0, 1, 2}
    let Q₀ : Finset ℂ := {-1, 0, 1}
    ∃ Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ,
      IsPhaseTwoFamily 2 A B Q₀ Qset ∧
      PhaseTwoConvergesAt B Qset 1 ∧
      phaseTwoWeightFunction Qset 1 (fun _ ↦ 0) = 0 := by
  classical
  dsimp only
  have hP : IsPhaseTwoFamily 2 {-1, 0, 1} {-2, -1, 0, 1, 2} {-1, 0, 1}
      chowRobertsonQset := by
    refine ⟨fun w hw ↦ ⟨chowRobertson_sub_Q0 hw, fun q hq ↦ ?_⟩, fun k w hw ↦ ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hw with h | h | h | h | h
      · refine ⟨-1, by simp only [chowRobertsonQset, h]; norm_num, ?_⟩
        rcases hq with rfl | rfl | rfl <;> norm_num [h]
      · rcases hq with rfl | rfl | rfl
        · exact ⟨-1, by simp only [chowRobertsonQset, h]; norm_num, by norm_num [h]⟩
        · exact ⟨0, by simp only [chowRobertsonQset, h]; norm_num, by norm_num [h]⟩
        · exact ⟨0, by simp only [chowRobertsonQset, h]; norm_num, by norm_num [h]⟩
      · refine ⟨0, by simp only [chowRobertsonQset, h]; norm_num, ?_⟩
        rcases hq with rfl | rfl | rfl <;> norm_num [h]
      · rcases hq with rfl | rfl | rfl
        · exact ⟨0, by simp only [chowRobertsonQset, h]; norm_num, by norm_num [h]⟩
        · exact ⟨0, by simp only [chowRobertsonQset, h]; norm_num, by norm_num [h]⟩
        · exact ⟨1, by simp only [chowRobertsonQset, h]; norm_num, by norm_num [h]⟩
      · refine ⟨1, by simp only [chowRobertsonQset, h]; norm_num, ?_⟩
        rcases hq with rfl | rfl | rfl <;> norm_num [h]
    · have hsub : chowRobertsonQset (k + 1) w ⊆
          chowRobertsonQset k (fun i ↦ w i.castSucc) := by
        cases k with
        | zero =>
          have hw0 := hw 0
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0
          rcases hw0 with h0 | h0 | h0 | h0 | h0 <;>
            simp only [chowRobertsonQset, Fin.castSucc_zero, h0] <;> norm_num
          · split_ifs <;> simp
          · split_ifs <;> simp
        | succ k => rfl
      refine ⟨hsub, fun q hq ↦ ?_⟩
      have hw0 := hw 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0
      rcases hw0 with h0 | h0 | h0 | h0 | h0
      · have hq0 := chowRobertson_sub_Q0 (hw 1) hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq0
        refine ⟨-1, by simp only [chowRobertsonQset, h0]; norm_num, ?_⟩
        rcases hq0 with rfl | rfl | rfl <;> norm_num [h0]
      · exact chowRobertson_cover_neg_one h0 (hw 1) hq
      · have hq0 := chowRobertson_sub_Q0 (hw 1) hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq0
        refine ⟨0, by simp only [chowRobertsonQset, h0]; norm_num, ?_⟩
        rcases hq0 with rfl | rfl | rfl <;> norm_num [h0]
      · exact chowRobertson_cover_one h0 (hw 1) hq
      · have hq0 := chowRobertson_sub_Q0 (hw 1) hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq0
        refine ⟨1, by simp only [chowRobertsonQset, h0]; norm_num, ?_⟩
        rcases hq0 with rfl | rfl | rfl <;> norm_num [h0]
  have hconv : PhaseTwoConvergesAt {-2, -1, 0, 1, 2} chowRobertsonQset 1 := by
    intro w hw
    have hw0 := hw 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0
    rcases hw0 with h0 | h0 | h0 | h0 | h0 <;> simp only [chowRobertsonQset, h0] <;> norm_num
    · split_ifs <;> simp
    · split_ifs <;> simp
  have h0B : (0 : ℂ) ∈ ({-2, -1, 0, 1, 2} : Set ℂ) := by simp
  have h0Q : (0 : ℂ) ∈ chowRobertsonQset 1 (fun _ ↦ 0) := by
    simp only [chowRobertsonQset]; norm_num
  exact ⟨chowRobertsonQset, hP, hconv, (phaseTwoWeightFunction_sound hP hconv).2.2 h0B h0Q⟩

private noncomputable def binaryCarryQset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ
  | _, w => by
    classical
    exact if w 0 = 0 then {0} else if w 0 = 2 then {1} else {0, 1}

/-- Non-vacuity witness for Phase 2 non-convergence: in non-redundant binary addition
(`β = 2`, `A = {0, 1}`, `B = {0, 1, 2}`, `Q₀ = {0, 1}`), there exists a stable Phase 2 family
whose constant-`1` block stays of size `2`, failing Phase 2 convergence. -/
theorem binaryCarry_phaseTwo_not_converges :
    let A : Set ℂ := {0, 1}
    let B : Set ℂ := {0, 1, 2}
    let Q₀ : Finset ℂ := {0, 1}
    ∃ Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ,
      IsPhaseTwoFamily 2 A B Q₀ Qset ∧
      IsStablePhaseTwo B Qset ∧
      ¬ PhaseTwoConverges B Qset := by
  classical
  dsimp only
  have hsubQ0 : ∀ {k} {w : Fin (k + 1) → ℂ}, binaryCarryQset k w ⊆ {0, 1} := by
    intro k w x hx
    simp only [binaryCarryQset] at hx
    split_ifs at hx <;> simp_all
  have hcover : ∀ {k} (w : Fin (k + 1) → ℂ), w 0 ∈ ({0, 1, 2} : Set ℂ) →
      ∀ q ∈ ({0, 1} : Finset ℂ),
        ∃ qCur ∈ binaryCarryQset k w, w 0 + q - 2 * qCur ∈ ({0, 1} : Set ℂ) := by
    intro k w hw q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hw with h0 | h0 | h0
    · refine ⟨0, by simp only [binaryCarryQset, h0]; norm_num, ?_⟩
      rcases hq with rfl | rfl <;> simp [h0]
    · rcases hq with rfl | rfl
      · exact ⟨0, by simp only [binaryCarryQset, h0]; norm_num, by simp [h0]⟩
      · exact ⟨1, by simp only [binaryCarryQset, h0]; norm_num, by simp [h0]; norm_num⟩
    · refine ⟨1, by simp only [binaryCarryQset, h0]; norm_num, ?_⟩
      rcases hq with rfl | rfl <;> simp [h0]
  have hP : IsPhaseTwoFamily 2 {0, 1} {0, 1, 2} {0, 1} binaryCarryQset :=
    ⟨fun w hw ↦ ⟨hsubQ0, hcover w hw⟩,
     fun _ w hw ↦ ⟨rfl.subset, fun q hq ↦ hcover w (hw 0) q (hsubQ0 hq)⟩⟩
  have hstab : IsStablePhaseTwo {0, 1, 2} binaryCarryQset := fun _ _ _ _ ↦ rfl
  have hb1 : (1 : ℂ) ∈ ({0, 1, 2} : Set ℂ) := by simp
  have heq : (constBlockSet binaryCarryQset 1 2).card =
      (constBlockSet binaryCarryQset 1 1).card := rfl
  have hge : 2 ≤ (constBlockSet binaryCarryQset 1 2).card := by
    simp only [constBlockSet, binaryCarryQset]
    norm_num
  exact ⟨binaryCarryQset, hP, hstab,
    not_phaseTwoConverges_of_constBlockSet_eq hP hstab hb1 (le_refl 2) heq hge⟩

end Witnesses

end Papers.arxiv_1801_01062

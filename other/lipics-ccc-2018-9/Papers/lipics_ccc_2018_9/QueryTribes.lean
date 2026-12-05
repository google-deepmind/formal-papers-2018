module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2018_9.QueryTribesUpper

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Query Complexity of Tribes (§1.2 & §3)

This module formalizes the randomized query lower bound, combined Theorem 2, the
$\mathrm{TRIBES}_{2,m}$
upper bound, and a concrete non-vacuity witness for Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018), using
`PaperLib`'s canonical `QueryComplexity.RandDTree` and `RandDTree.relQueryComplexity`:

- `theorem_2_lower`:
  `(1 / 2) * √ε * m ≤`
  `RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z)`
  for `0 ≤ ε ≤ 1 / 2`.
- `tribes_two_upper`:
  $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{2, m}) \le 12 \sqrt{\varepsilon} m$
  for `0 ≤ ε ≤ 1 / 2` and `√ε * m ≥ 1`.
- `theorem_2` and `theorem_2_nonvacuity_witness`: combined two-sided Theorem 2 and a concrete
  non-vacuity witness at $m = 4, \varepsilon = 1/4$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity QueryComplexity

namespace Papers.lipics_ccc_2018_9

/-! ### Query Lower Bound for Tribes (§3) -/

/-- Prune a deterministic decision tree against a partial assignment `env : I → Option Bool`
by skipping any coordinate whose value is already fixed by `env`. -/
private def pruneDTree {I O : Type*} [DecidableEq I] :
    (I → Option Bool) → DTree I Bool O → DTree I Bool O
  | _, .leaf o => .leaf o
  | env, .node i k =>
    match env i with
    | some b => pruneDTree env (k b)
    | none => .node i fun b ↦ pruneDTree (Function.update env i (some b)) (k b)

/-- A deterministic decision tree has no redundant queries relative to `seen` if every query node
queries a coordinate outside `seen`, recursively adding the queried coordinate. -/
private def NoRedundantQueriesFrom {I O : Type*} [DecidableEq I] :
    Finset I → DTree I Bool O → Prop
  | _, .leaf _ => True
  | seen, .node i k => i ∉ seen ∧ ∀ b : Bool, NoRedundantQueriesFrom (insert i seen) (k b)

private lemma pruneDTree_depth_le {I O : Type*} [DecidableEq I]
    (env : I → Option Bool) (t : DTree I Bool O) :
    (pruneDTree env t).depth ≤ t.depth := by
  induction t generalizing env with
  | leaf _ => simp [pruneDTree]
  | node i k ih =>
    simp only [pruneDTree, DTree.depth_node]
    cases h : env i
    · simp only [DTree.depth_node]
      refine Nat.add_le_add_left (Finset.sup_le fun b _ ↦ ?_) 1
      exact (ih b _).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ b))
    · exact (ih _ _).trans ((Finset.le_sup (f := fun a ↦ (k a).depth)
        (Finset.mem_univ _)).trans (Nat.le_add_left _ 1))

private lemma pruneDTree_eval {I O : Type*} [DecidableEq I]
    (env : I → Option Bool) (t : DTree I Bool O) (z : I → Bool)
    (hagree : ∀ i b, env i = some b → z i = b) :
    (pruneDTree env t).eval z = t.eval z := by
  induction t generalizing env with
  | leaf o => simp [pruneDTree]
  | node i k ih =>
    simp only [pruneDTree, DTree.eval_node]
    cases h : env i with
    | none =>
      simp only [DTree.eval_node]; apply ih; intro j b hj
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; exact hj
      · rw [Function.update_of_ne hji] at hj; exact hagree j b hj
    | some b => rw [hagree i b h]; exact ih b env hagree

private lemma noRedundantQueriesFrom_pruneDTree {I O : Type*} [DecidableEq I]
    (env : I → Option Bool) (seen : Finset I) (t : DTree I Bool O)
    (hseen : ∀ i ∈ seen, (env i).isSome = true) :
    NoRedundantQueriesFrom seen (pruneDTree env t) := by
  induction t generalizing env seen with
  | leaf o => simp [pruneDTree, NoRedundantQueriesFrom]
  | node i k ih =>
    simp only [pruneDTree]
    cases h : env i with
    | some b => exact ih b env seen hseen
    | none =>
      refine ⟨fun hi ↦ ?_, fun b ↦ ih b _ (insert i seen) fun j hj ↦ ?_⟩
      · have := hseen i hi; simp [h] at this
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp
        · by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, hseen j hj']

/-- Number of `true` values read by `t` when executed on `z`. -/
private def onesRead {I O : Type*} : DTree I Bool O → (I → Bool) → ℕ
  | .leaf _, _ => 0
  | .node i k, z => (if z i then 1 else 0) + onesRead (k (z i)) z

/-- List of coordinates queried by `t` when executed on `z`. -/
private def queriedCoords {I O : Type*} : DTree I Bool O → (I → Bool) → List I
  | .leaf _, _ => []
  | .node i k, z => i :: queriedCoords (k (z i)) z

/-- List of coordinates queried by `t` on the all-`false` input. -/
private def zeroPath {I O : Type*} (t : DTree I Bool O) : List I :=
  queriedCoords t (fun _ ↦ false)

private lemma queriedCoords_disjoint {I O : Type*} [DecidableEq I] {seen : Finset I}
    {t : DTree I Bool O} (ht : NoRedundantQueriesFrom seen t) (z : I → Bool) :
    ∀ p ∈ queriedCoords t z, p ∉ seen := by
  induction t generalizing seen with
  | leaf _ => simp [queriedCoords]
  | node i k ih =>
    rcases ht with ⟨hi, hk⟩; intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hi
    · exact fun hmem ↦ ih (z i) (hk (z i)) p hp' (Finset.mem_insert_of_mem hmem)

private lemma queriedCoords_nodup {I O : Type*} [DecidableEq I] {seen : Finset I}
    {t : DTree I Bool O} (ht : NoRedundantQueriesFrom seen t) (z : I → Bool) :
    (queriedCoords t z).Nodup := by
  induction t generalizing seen with
  | leaf _ => simp [queriedCoords]
  | node i k ih =>
    rcases ht with ⟨_, hk⟩
    rw [queriedCoords, List.nodup_cons]
    exact ⟨fun hmem ↦ queriedCoords_disjoint (hk (z i)) z i hmem (Finset.mem_insert_self i seen),
      ih (z i) (hk (z i))⟩

private lemma queriedCoords_length_le_depth {I O : Type*} (t : DTree I Bool O) (z : I → Bool) :
    (queriedCoords t z).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [queriedCoords]
  | node i k ih =>
    simp only [queriedCoords, List.length_cons, DTree.depth_node]
    have h1 := (ih (z i)).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ (z i)))
    omega

private lemma onesRead_eq_countP {I O : Type*} (t : DTree I Bool O) (z : I → Bool) :
    onesRead t z = (queriedCoords t z).countP (fun i ↦ z i) := by
  induction t with
  | leaf _ => simp [onesRead, queriedCoords]
  | node i k ih =>
    simp only [onesRead, queriedCoords, List.countP_cons]
    cases z i <;> simp [ih, Nat.add_comm]

private lemma onesRead_le_two_of_support {I O : Type*} [DecidableEq I]
    {t : DTree I Bool O} (ht : NoRedundantQueriesFrom ∅ t) {z : I → Bool} {a b : I}
    (hsupp : ∀ p, z p = true → p = a ∨ p = b) : onesRead t z ≤ 2 := by
  rw [onesRead_eq_countP, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((queriedCoords_nodup ht z).filter _)]
  have hsub : ((queriedCoords t z).filter fun i ↦ z i).toFinset ⊆ ({a, b} : Finset I) := by
    intro p hp; simp only [List.mem_toFinset, List.mem_filter] at hp
    rcases hsupp p hp.2 with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma onesRead_eq_zero_iff {I O : Type*} (t : DTree I Bool O) (z : I → Bool) :
    onesRead t z = 0 ↔ ∀ p ∈ zeroPath t, z p = false := by
  induction t with
  | leaf _ => simp [onesRead, zeroPath, queriedCoords]
  | node i k ih =>
    simp only [onesRead, zeroPath, queriedCoords, List.mem_cons]
    cases hz : z i
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih false]
      exact ⟨fun h p hp ↦ hp.elim (fun heq ↦ heq ▸ hz) (h p), fun h p hp' ↦ h p (Or.inr hp')⟩
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, false_iff, not_forall]
      exact ⟨i, Or.inl rfl, by simp [hz]⟩

private lemma eval_eq_of_onesRead_eq_zero {I O : Type*} (t : DTree I Bool O) (z : I → Bool)
    (h0 : onesRead t z = 0) : t.eval z = t.eval (fun _ ↦ false) := by
  induction t with
  | leaf _ => rfl
  | node i k ih =>
    simp only [onesRead] at h0
    cases hz : z i
    · rw [hz] at h0; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h0
      simp only [DTree.eval_node, hz]; exact ih false h0
    · rw [hz] at h0; simp at h0

/-- Branches corresponding to the first `true` read along `zeroPath t`. -/
private def oneBranches {I O : Type*} :
    DTree I Bool O → List (List I × I × DTree I Bool O)
  | .leaf _ => []
  | .node i k =>
    ([], i, k true) :: (oneBranches (k false)).map (fun b ↦ (i :: b.1, b.2.1, b.2.2))

private def branchCoords {I O : Type*} (b : List I × I × DTree I Bool O) : List I :=
  b.1 ++ b.2.1 :: zeroPath b.2.2

private lemma oneBranches_length_le_depth {I O : Type*} (t : DTree I Bool O) :
    (oneBranches t).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [oneBranches]
  | node i k ih =>
    simp only [oneBranches, List.length_cons, List.length_map, DTree.depth_node]
    have h1 := (ih false).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ false))
    omega

private lemma branchCoords_length_le_depth {I O : Type*} (t : DTree I Bool O)
    {b : List I × I × DTree I Bool O} (hb : b ∈ oneBranches t) :
    (branchCoords b).length ≤ t.depth := by
  induction t generalizing b with
  | leaf _ => simp [oneBranches] at hb
  | node i k ih =>
    simp only [oneBranches, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨b', hb', rfl⟩
    · simp only [branchCoords, List.nil_append, List.length_cons, DTree.depth_node]
      have h1 : (zeroPath (k true)).length ≤ Finset.univ.sup (fun a ↦ (k a).depth) :=
        (queriedCoords_length_le_depth (k true) _).trans
          (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ true))
      omega
    · have ih' := ih false hb'
      simp only [branchCoords, List.cons_append, List.length_cons, DTree.depth_node] at ih' ⊢
      have h1 := ih'.trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ false))
      omega

private lemma branchCoords_nodup {I O : Type*} [DecidableEq I] {seen : Finset I}
    {t : DTree I Bool O} (ht : NoRedundantQueriesFrom seen t)
    {b : List I × I × DTree I Bool O} (hb : b ∈ oneBranches t) :
    (∀ p ∈ branchCoords b, p ∉ seen) ∧ (branchCoords b).Nodup := by
  induction t generalizing seen b with
  | leaf _ => simp [oneBranches] at hb
  | node i k ih =>
    rcases ht with ⟨hi, hk⟩
    simp only [oneBranches, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨b', hb', rfl⟩
    · refine ⟨fun p hp ↦ ?_, ?_⟩
      · simp only [branchCoords, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hi
        · exact fun hmem ↦ queriedCoords_disjoint (hk true) _ p hp' (Finset.mem_insert_of_mem hmem)
      · simp only [branchCoords, List.nil_append, List.nodup_cons]
        exact ⟨fun hmem ↦ queriedCoords_disjoint (hk true) _ i hmem (Finset.mem_insert_self i seen),
          queriedCoords_nodup (hk true) _⟩
    · obtain ⟨hdisj, hnodup⟩ := ih false (hk false) hb'
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · simp only [branchCoords, List.cons_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hi
        · exact fun hmem ↦ hdisj p hp' (Finset.mem_insert_of_mem hmem)
      · simp only [branchCoords, List.cons_append, List.nodup_cons]
        exact ⟨fun hmem ↦ hdisj i hmem (Finset.mem_insert_self i seen), hnodup⟩

private lemma oneBranches_pairwise_disjoint {I O : Type*} (t : DTree I Bool O) :
    (oneBranches t).Pairwise fun b₁ b₂ ↦
      ∀ z : I → Bool, ¬ (((∀ p ∈ b₁.1, z p = false) ∧ z b₁.2.1 = true) ∧
        ((∀ p ∈ b₂.1, z p = false) ∧ z b₂.2.1 = true)) := by
  induction t with
  | leaf _ => simp [oneBranches]
  | node i k ih =>
    simp only [oneBranches, List.pairwise_cons, List.mem_map]
    refine ⟨?_, (ih false).map _ fun b₁ b₂ h z ⟨⟨h1, hz1⟩, ⟨h2, hz2⟩⟩ ↦
      h z ⟨⟨fun p hp ↦ h1 p (List.mem_cons_of_mem i hp), hz1⟩,
        ⟨fun p hp ↦ h2 p (List.mem_cons_of_mem i hp), hz2⟩⟩⟩
    rintro b₂ ⟨b', _, rfl⟩ z ⟨⟨_, hzi⟩, ⟨h2, _⟩⟩
    exact Bool.false_ne_true ((h2 i List.mem_cons_self).symm.trans hzi)

private lemma onesRead_eq_one_iff {I O : Type*} (t : DTree I Bool O) (z : I → Bool) (o : O) :
    (onesRead t z = 1 ∧ t.eval z = o) ↔
      ∃ b ∈ oneBranches t, b.2.2.eval (fun _ ↦ false) = o ∧
        (∀ p ∈ b.1, z p = false) ∧ z b.2.1 = true ∧ (∀ p ∈ zeroPath b.2.2, z p = false) := by
  induction t with
  | leaf _ => simp [onesRead, oneBranches]
  | node i k ih =>
    simp only [onesRead, DTree.eval_node, oneBranches, List.mem_cons, List.mem_map]
    cases hz : z i
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih false]
      constructor
      · rintro ⟨b, hb, hev, hp1, hp2, hp3⟩
        exact ⟨(i :: b.1, b.2.1, b.2.2), Or.inr ⟨b, hb, rfl⟩, hev,
          fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hz) (hp1 p), hp2, hp3⟩
      · rintro ⟨b, hb, hev, hp1, hp2, hp3⟩
        rcases hb with rfl | ⟨b', hb', rfl⟩
        · exact absurd (hz.symm.trans hp2) Bool.false_ne_true
        · exact ⟨b', hb', hev, fun p hp ↦ hp1 p (List.mem_cons_of_mem i hp), hp2, hp3⟩
    · simp only [↓reduceIte]
      constructor
      · rintro ⟨h1, hev⟩
        have h0 : onesRead (k true) z = 0 := by omega
        exact ⟨([], i, k true), Or.inl rfl,
          (eval_eq_of_onesRead_eq_zero (k true) z h0).symm.trans hev,
          fun _ h ↦ by simp at h, hz, (onesRead_eq_zero_iff (k true) z).mp h0⟩
      · rintro ⟨b, hb, hev, hp1, _, hp3⟩
        rcases hb with rfl | ⟨b', _, rfl⟩
        · have h0 := (onesRead_eq_zero_iff (k true) z).mpr hp3
          exact ⟨by omega, (eval_eq_of_onesRead_eq_zero (k true) z h0).trans hev⟩
        · exact absurd ((hp1 i List.mem_cons_self).symm.trans hz) Bool.false_ne_true

private lemma onesRead_eq_two_imp {I O : Type*} (t : DTree I Bool O) (z : I → Bool)
    (h2 : onesRead t z = 2) :
    ∃ b ∈ oneBranches t,
      (∀ p ∈ b.1, z p = false) ∧ z b.2.1 = true ∧ ∃ p ∈ zeroPath b.2.2, z p = true := by
  induction t with
  | leaf _ => simp [onesRead] at h2
  | node i k ih =>
    simp only [onesRead] at h2
    cases hz : z i
    · rw [hz] at h2; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h2
      obtain ⟨b, hb, h1, h2', h3⟩ := ih false h2
      exact ⟨(i :: b.1, b.2.1, b.2.2), by simp [oneBranches, hb],
        fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hz) (h1 p), h2', h3⟩
    · rw [hz] at h2; simp only [↓reduceIte] at h2
      have hnz : ¬ (∀ p ∈ zeroPath (k true), z p = false) := fun hall ↦ by
        have h0 := (onesRead_eq_zero_iff (k true) z).mpr hall; omega
      push Not at hnz; rcases hnz with ⟨p, hp, hzp⟩
      exact ⟨([], i, k true), by simp [oneBranches], fun _ h ↦ by simp at h, hz, p, hp,
        Bool.eq_true_of_not_eq_false hzp⟩

/-- Hard `0`-input distribution family for Theorem 2 lower bound (§3). -/
private def z0 {m : ℕ} (i : Fin 2) (j k : Fin m) : Fin 2 × Fin m → Bool :=
  fun p ↦ decide (p = (i, j) ∨ p = (i, k))

/-- Hard `1`-input distribution family for Theorem 2 lower bound (§3). -/
private def z1 {m : ℕ} (j k : Fin m) : Fin 2 × Fin m → Bool :=
  fun p ↦ decide (p = (0, j) ∨ p = (1, k))

private lemma tribesOuter_z0 {m : ℕ} (i : Fin 2) (j k : Fin m) :
    tribesOuter m (z0 i j k) = false := by
  apply Bool.eq_false_iff.mpr; intro h
  rw [tribesOuter_eq_true_iff] at h
  rcases h with ⟨⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩⟩
  simp only [z0, decide_eq_true_eq] at hj₀ hj₁
  fin_cases i
  · rcases hj₁ with h | h <;> simp at h
  · rcases hj₀ with h | h <;> simp at h

private lemma tribesOuter_z1 {m : ℕ} (j k : Fin m) :
    tribesOuter m (z1 j k) = true := by
  rw [tribesOuter_eq_true_iff]; exact ⟨⟨j, by simp [z1]⟩, ⟨k, by simp [z1]⟩⟩

private def probD1 (m : ℕ) (P : (Fin 2 × Fin m → Bool) → Prop) : ℝ :=
  (∑ j : Fin m, ∑ k : Fin m, @ite ℝ (P (z1 j k)) (Classical.propDecidable _) 1 0) /
    ((m : ℝ) * (m : ℝ))

private def probD0 (m : ℕ) (P : (Fin 2 × Fin m → Bool) → Prop) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
      @ite ℝ (P (z0 i j k)) (Classical.propDecidable _) 1 0) / (2 * (m : ℝ) * (m : ℝ))

private lemma probD0_nonneg (m : ℕ) (P : (Fin 2 × Fin m → Bool) → Prop) : 0 ≤ probD0 m P := by
  unfold probD0; positivity

private lemma probD1_eq_zero {m : ℕ} {P : (Fin 2 × Fin m → Bool) → Prop}
    (h : ∀ j k, ¬ P (z1 j k)) : probD1 m P = 0 := by unfold probD1; simp [h]

private lemma probD0_eq_zero {m : ℕ} {P : (Fin 2 × Fin m → Bool) → Prop}
    (h : ∀ i j k, ¬ P (z0 i j k)) : probD0 m P = 0 := by unfold probD0; simp [h]

private lemma probD1_mono {m : ℕ} {P Q : (Fin 2 × Fin m → Bool) → Prop}
    (h : ∀ j k, P (z1 j k) → Q (z1 j k)) : probD1 m P ≤ probD1 m Q := by
  unfold probD1
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  by_cases hp : P (z1 j k)
  · simp [hp, h j k hp]
  · simp only [hp, ite_false]; positivity

private lemma probD1_eq_sum_ite {m : ℕ} {P : (Fin 2 × Fin m → Bool) → Prop}
    [∀ z, Decidable (P z)] :
    probD1 m P =
      (∑ j : Fin m, ∑ k : Fin m, if P (z1 j k) then (1 : ℝ) else 0) / ((m : ℝ) * (m : ℝ)) := by
  unfold probD1; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : P (z1 j k) <;> simp [h]

private lemma probD0_eq_sum_ite {m : ℕ} {P : (Fin 2 × Fin m → Bool) → Prop}
    [∀ z, Decidable (P z)] :
    probD0 m P = (∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m, if P (z0 i j k) then (1 : ℝ) else 0) /
      (2 * (m : ℝ) * (m : ℝ)) := by
  unfold probD0; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : P (z0 i j k) <;> simp [h]

private lemma probD1_or_le {m : ℕ} (A B : (Fin 2 × Fin m → Bool) → Prop) :
    probD1 m (fun z ↦ A z ∨ B z) ≤ probD1 m A + probD1 m B := by
  unfold probD1; rw [← add_div]; simp only [← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  by_cases ha : A (z1 j k) <;> by_cases hb : B (z1 j k) <;> simp [ha, hb]

private lemma probD1_le_sum_list {m : ℕ} {α : Type*} (L : List α)
    (P : (Fin 2 × Fin m → Bool) → Prop) (G : α → (Fin 2 × Fin m → Bool) → Prop)
    (h : ∀ j k, P (z1 j k) → ∃ a ∈ L, G a (z1 j k)) :
    probD1 m P ≤ (L.map fun a ↦ probD1 m (G a)).sum := by
  refine (probD1_mono (Q := fun z ↦ ∃ a ∈ L, G a z) h).trans ?_
  clear h
  induction L with
  | nil => simp [probD1_eq_zero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have heq : probD1 m (fun z ↦ ∃ x ∈ a :: as, G x z) =
        probD1 m (fun z ↦ G a z ∨ ∃ b ∈ as, G b z) := by
      congr 1; ext z; simp [List.mem_cons]
    rw [heq]
    exact (probD1_or_le (G a) (fun z ↦ ∃ b ∈ as, G b z)).trans (add_le_add le_rfl ih)

private lemma probD1_le_div_of_imp {m : ℕ} {P : (Fin 2 × Fin m → Bool) → Prop}
    {Q : Fin m → Fin m → Prop} [∀ j k, Decidable (Q j k)] (h : ∀ j k, P (z1 j k) → Q j k) :
    probD1 m P ≤ (∑ j : Fin m, ∑ k : Fin m, if Q j k then (1 : ℝ) else 0) /
      ((m : ℝ) * (m : ℝ)) := by
  unfold probD1
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  by_cases hp : P (z1 j k)
  · simp [hp, h j k hp]
  · simp only [hp, ite_false]; positivity

private lemma probD0_ge_div_of_imp {m : ℕ} {P : (Fin 2 × Fin m → Bool) → Prop}
    (ib : Fin 2) {Q : Fin m → Fin m → Prop} [∀ j k, Decidable (Q j k)]
    (h : ∀ j k, Q j k → P (z0 ib j k)) :
    (∑ j : Fin m, ∑ k : Fin m, if Q j k then (1 : ℝ) else 0) /
      (2 * (m : ℝ) * (m : ℝ)) ≤ probD0 m P := by
  unfold probD0
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f : Fin 2 → ℝ := fun i ↦
    ∑ j : Fin m, ∑ k : Fin m, @ite ℝ (P (z0 i j k)) (Classical.propDecidable _) 1 0
  have hsingle : f ib ≤ ∑ i : Fin 2, f i :=
    Finset.single_le_sum (f := f) (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ ib)
  refine le_trans ?_ hsingle
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hq : Q j k
  · simp [hq, h j k hq]
  · simp only [hq, ite_false]; positivity

private lemma sum_partition_le_two {γ : Type*} {m : ℕ} (s : Finset γ)
    (zOf : γ → (Fin 2 × Fin m → Bool))
    (P : (Fin 2 × Fin m → Bool) → Prop) (f : (Fin 2 × Fin m → Bool) → ℕ)
    (hbound : ∀ x ∈ s, f (zOf x) ≤ 2) :
    (∑ x ∈ s, @ite ℝ (P (zOf x)) (Classical.propDecidable _) 1 0) =
      (∑ x ∈ s, @ite ℝ (f (zOf x) = 0 ∧ P (zOf x)) (Classical.propDecidable _) 1 0) +
      (∑ x ∈ s, @ite ℝ (f (zOf x) = 1 ∧ P (zOf x)) (Classical.propDecidable _) 1 0) +
      (∑ x ∈ s, @ite ℝ (f (zOf x) = 2 ∧ P (zOf x)) (Classical.propDecidable _) 1 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hle := hbound x hx
  have hcases : f (zOf x) = 0 ∨ f (zOf x) = 1 ∨ f (zOf x) = 2 := by omega
  by_cases hp : P (zOf x)
  · rcases hcases with h0 | h1 | h2
    · simp [hp, h0]
    · simp [hp, h1]
    · simp [hp, h2]
  · simp [hp]

private lemma probD1_add_partition {m : ℕ} (P : (Fin 2 × Fin m → Bool) → Prop)
    (f : (Fin 2 × Fin m → Bool) → ℕ) (hbound : ∀ j k, f (z1 j k) ≤ 2) :
    probD1 m P =
      probD1 m (fun z ↦ f z = 0 ∧ P z) + probD1 m (fun z ↦ f z = 1 ∧ P z) +
        probD1 m (fun z ↦ f z = 2 ∧ P z) := by
  unfold probD1; simp only [← add_div]
  congr 1
  have h := sum_partition_le_two (Finset.univ : Finset (Fin m × Fin m))
    (fun p ↦ z1 p.1 p.2) P f fun p _ ↦ hbound p.1 p.2
  simp only [Fintype.sum_prod_type] at h
  exact h

private lemma probD0_add_partition {m : ℕ} (P : (Fin 2 × Fin m → Bool) → Prop)
    (f : (Fin 2 × Fin m → Bool) → ℕ) (hbound : ∀ i j k, f (z0 i j k) ≤ 2) :
    probD0 m P =
      probD0 m (fun z ↦ f z = 0 ∧ P z) + probD0 m (fun z ↦ f z = 1 ∧ P z) +
        probD0 m (fun z ↦ f z = 2 ∧ P z) := by
  unfold probD0; simp only [← add_div]
  congr 1
  have h := sum_partition_le_two (Finset.univ : Finset (Fin 2 × Fin m × Fin m))
    (fun p ↦ z0 p.1 p.2.1 p.2.2) P f fun p _ ↦ hbound p.1 p.2.1 p.2.2
  simp only [Fintype.sum_prod_type] at h
  exact h

private lemma sum_ite_eq_sum_list {γ α : Type*} {m : ℕ} (s : Finset γ) (L : List α)
    (zOf : γ → (Fin 2 × Fin m → Bool)) (P : (Fin 2 × Fin m → Bool) → Prop)
    (G : α → (Fin 2 × Fin m → Bool) → Prop)
    (hiff : ∀ x ∈ s, P (zOf x) ↔ ∃ a ∈ L, G a (zOf x))
    (hpair : L.Pairwise fun a₁ a₂ ↦ ∀ z, ¬ (G a₁ z ∧ G a₂ z)) :
    (∑ x ∈ s, @ite ℝ (P (zOf x)) (Classical.propDecidable _) 1 0) =
      (L.map fun a ↦
        ∑ x ∈ s, @ite ℝ (G a (zOf x)) (Classical.propDecidable _) 1 0).sum := by
  induction L generalizing P with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun x hx ↦ by simp [(hiff x hx).not.mpr (by simp)]
  | cons a as ih =>
    rw [List.pairwise_cons] at hpair; simp only [List.map_cons, List.sum_cons]
    have hsplit :
        (∑ x ∈ s, @ite ℝ (P (zOf x)) (Classical.propDecidable _) 1 0) =
        (∑ x ∈ s, @ite ℝ (G a (zOf x)) (Classical.propDecidable _) 1 0) +
        (∑ x ∈ s, @ite ℝ (∃ b ∈ as, G b (zOf x)) (Classical.propDecidable _) 1 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hiff x hx]
      by_cases ha : G a (zOf x)
      · have hnone : ¬ ∃ b ∈ as, G b (zOf x) := fun ⟨b, hb, hgb⟩ ↦ hpair.1 b hb _ ⟨ha, hgb⟩
        simp [ha, hnone]
      · by_cases has : ∃ b ∈ as, G b (zOf x)
        · simp [ha, has]
        · simp [ha, has]
    rw [hsplit]
    congr 1
    exact ih (fun z ↦ ∃ b ∈ as, G b z) (fun _ _ ↦ Iff.rfl) hpair.2

private lemma probD1_eq_sum_list {m : ℕ} {α : Type*} (L : List α)
    (P : (Fin 2 × Fin m → Bool) → Prop) (G : α → (Fin 2 × Fin m → Bool) → Prop)
    (hiff : ∀ j k, P (z1 j k) ↔ ∃ a ∈ L, G a (z1 j k))
    (hpair : L.Pairwise fun a₁ a₂ ↦ ∀ z, ¬ (G a₁ z ∧ G a₂ z)) :
    probD1 m P = (L.map fun a ↦ probD1 m (G a)).sum := by
  unfold probD1
  have h := sum_ite_eq_sum_list (Finset.univ : Finset (Fin m × Fin m)) L
    (fun p ↦ z1 p.1 p.2) P G (fun p _ ↦ hiff p.1 p.2) hpair
  simp only [Fintype.sum_prod_type] at h
  rw [h]; clear h hiff hpair
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

private lemma probD0_eq_sum_list {m : ℕ} {α : Type*} (L : List α)
    (P : (Fin 2 × Fin m → Bool) → Prop) (G : α → (Fin 2 × Fin m → Bool) → Prop)
    (hiff : ∀ i j k, P (z0 i j k) ↔ ∃ a ∈ L, G a (z0 i j k))
    (hpair : L.Pairwise fun a₁ a₂ ↦ ∀ z, ¬ (G a₁ z ∧ G a₂ z)) :
    probD0 m P = (L.map fun a ↦ probD0 m (G a)).sum := by
  unfold probD0
  have h := sum_ite_eq_sum_list (Finset.univ : Finset (Fin 2 × Fin m × Fin m)) L
    (fun p ↦ z0 p.1 p.2.1 p.2.2) P G (fun p _ ↦ hiff p.1 p.2.1 p.2.2) hpair
  simp only [Fintype.sum_prod_type] at h
  rw [h]; clear h hiff hpair
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

private lemma sum_ite_not_mem {m : ℕ} (S : Finset (Fin m)) :
    (∑ j : Fin m, if j ∉ S then (1 : ℝ) else 0) = (m : ℝ) - (S.card : ℝ) := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcomp : (Finset.univ.filter fun j : Fin m ↦ j ∉ S) = Sᶜ := by ext; simp
  rw [hcomp, Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using S.card_le_univ)]

private lemma card_filter_row_le {m : ℕ} (i : Fin 2) (L : List (Fin 2 × Fin m)) :
    ((Finset.univ.filter fun j : Fin m ↦ (i, j) ∈ L).card : ℝ) ≤ (L.length : ℝ) := by
  have hsub : (Finset.univ.filter fun j : Fin m ↦ (i, j) ∈ L).map
      ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ ⊆ L.toFinset := by
    intro p hp
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact List.mem_toFinset.mpr hj
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_map] at hle1
  exact_mod_cast hle1.trans (List.toFinset_card_le L)

private lemma probD1_diff_r0 {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (t : DTree (Fin 2 × Fin m) Bool Bool) :
    probD1 m (fun z ↦ onesRead t z = 0 ∧ t.eval z = true) -
      probD0 m (fun z ↦ onesRead t z = 0 ∧ t.eval z = true) ≤ ε / 4 := by
  classical
  by_cases hev : t.eval (fun _ ↦ false) = true
  · let S₀ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (0, j) ∈ zeroPath t
    let S₁ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (1, j) ∈ zeroPath t
    have hz1_iff : ∀ j k : Fin m,
        (onesRead t (z1 j k) = 0 ∧ t.eval (z1 j k) = true) ↔ j ∉ S₀ ∧ k ∉ S₁ := by
      intro j k
      refine ⟨fun ⟨h0, _⟩ ↦ ?_, fun ⟨hj, hk⟩ ↦ ?_⟩
      · rw [onesRead_eq_zero_iff] at h0
        exact ⟨fun hj ↦ by simpa [z1] using h0 (0, j) (Finset.mem_filter.mp hj).2,
          fun hk ↦ by simpa [z1] using h0 (1, k) (Finset.mem_filter.mp hk).2⟩
      · have h0 : onesRead t (z1 j k) = 0 := by
          rw [onesRead_eq_zero_iff]; rintro ⟨i', p'⟩ hp
          fin_cases i'
          · simp [z1, show p' ≠ j from
              fun heq ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hp⟩)]
          · simp [z1, show p' ≠ k from
              fun heq ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hp⟩)]
        exact ⟨h0, (eval_eq_of_onesRead_eq_zero t (z1 j k) h0).trans hev⟩
    have hz0_iff : ∀ (i₀ : Fin 2) (S : Finset (Fin m)),
        S = (Finset.univ.filter fun j : Fin m ↦ (i₀, j) ∈ zeroPath t) →
        ∀ j k : Fin m, (onesRead t (z0 i₀ j k) = 0 ∧ t.eval (z0 i₀ j k) = true) ↔
          j ∉ S ∧ k ∉ S := by
      intro i₀ S hS j k
      subst hS
      refine ⟨fun ⟨h0, _⟩ ↦ ?_, fun ⟨hj, hk⟩ ↦ ?_⟩
      · rw [onesRead_eq_zero_iff] at h0
        exact ⟨fun hj ↦ by simpa [z0] using h0 (i₀, j) (Finset.mem_filter.mp hj).2,
          fun hk ↦ by simpa [z0] using h0 (i₀, k) (Finset.mem_filter.mp hk).2⟩
      · have h0 : onesRead t (z0 i₀ j k) = 0 := by
          rw [onesRead_eq_zero_iff]; rintro ⟨i', p'⟩ hp
          by_cases hi' : i' = i₀
          · subst hi'
            simp [z0,
              show p' ≠ j from fun heq ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hp⟩),
              show p' ≠ k from fun heq ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hp⟩)]
          · simp [z0, hi']
        exact ⟨h0, (eval_eq_of_onesRead_eq_zero t (z0 i₀ j k) h0).trans hev⟩
    have hsum_prod : ∀ (A B : Finset (Fin m)) (Q : Fin m → Fin m → Prop) [∀ j k, Decidable (Q j k)],
        (∀ j k, Q j k ↔ j ∉ A ∧ k ∉ B) →
        (∑ j : Fin m, ∑ k : Fin m, if Q j k then (1 : ℝ) else 0) =
          ((m : ℝ) - (A.card : ℝ)) * ((m : ℝ) - (B.card : ℝ)) := by
      intro A B Q _ hiff
      have hcongr : ∀ j k : Fin m, (if Q j k then (1 : ℝ) else 0) =
          (if j ∉ A then (1 : ℝ) else 0) * (if k ∉ B then (1 : ℝ) else 0) := by
        intro j k; by_cases hj : j ∉ A <;> by_cases hk : k ∉ B <;> simp [hiff j k, hj, hk]
      simp_rw [hcongr, ← Finset.mul_sum, ← Finset.sum_mul, sum_ite_not_mem]
    have hD1 : probD1 m (fun z ↦ onesRead t z = 0 ∧ t.eval z = true) =
        ((m : ℝ) - (S₀.card : ℝ)) * ((m : ℝ) - (S₁.card : ℝ)) / ((m : ℝ) * (m : ℝ)) := by
      rw [probD1_eq_sum_ite, hsum_prod S₀ S₁ _ hz1_iff]
    have hD0 : probD0 m (fun z ↦ onesRead t z = 0 ∧ t.eval z = true) =
        (((m : ℝ) - (S₀.card : ℝ)) ^ 2 + ((m : ℝ) - (S₁.card : ℝ)) ^ 2) /
          (2 * (m : ℝ) * (m : ℝ)) := by
      rw [probD0_eq_sum_ite, Fin.sum_univ_two,
        hsum_prod S₀ S₀ _ (hz0_iff 0 S₀ rfl), hsum_prod S₁ S₁ _ (hz0_iff 1 S₁ rfl), sq, sq]
    have hm_ne : (m : ℝ) ≠ 0 := (by exact_mod_cast hm : (0 : ℝ) < m).ne'
    have hdiff_le : probD1 m (fun z ↦ onesRead t z = 0 ∧ t.eval z = true) -
        probD0 m (fun z ↦ onesRead t z = 0 ∧ t.eval z = true) ≤ 0 := by
      rw [hD1, hD0]
      have hid :
          ((m : ℝ) - (S₀.card : ℝ)) * ((m : ℝ) - (S₁.card : ℝ)) / ((m : ℝ) * (m : ℝ)) -
            (((m : ℝ) - (S₀.card : ℝ)) ^ 2 + ((m : ℝ) - (S₁.card : ℝ)) ^ 2) /
              (2 * (m : ℝ) * (m : ℝ)) =
          - (((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2) / (2 * (m : ℝ) * (m : ℝ)) := by
        field_simp [hm_ne]; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    linarith
  · rw [probD1_eq_zero (fun j k ⟨hread,
      hte⟩ ↦ hev ((eval_eq_of_onesRead_eq_zero t _ hread).symm.trans hte)),
      probD0_eq_zero (fun i j k ⟨hread,
        hte⟩ ↦ hev ((eval_eq_of_onesRead_eq_zero t _ hread).symm.trans hte)),
      sub_zero]
    linarith

private lemma probD1_diff_r1 {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 ≤ ε)
    {t : DTree (Fin 2 × Fin m) Bool Bool} (ht : NoRedundantQueriesFrom ∅ t)
    (hdepth : (t.depth : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) :
    probD1 m (fun z ↦ onesRead t z = 1 ∧ t.eval z = true) -
      probD0 m (fun z ↦ onesRead t z = 1 ∧ t.eval z = true) ≤ ε / 4 := by
  classical
  let Pbranch (b : List (Fin 2 × Fin m) × (Fin 2 × Fin m) × DTree (Fin 2 × Fin m) Bool Bool)
      (z : Fin 2 × Fin m → Bool) : Prop :=
    b.2.2.eval (fun _ ↦ false) = true ∧
      (∀ p ∈ b.1, z p = false) ∧ z b.2.1 = true ∧ (∀ p ∈ zeroPath b.2.2, z p = false)
  have hdisj : (oneBranches t).Pairwise fun b₁ b₂ ↦ ∀ z, ¬ (Pbranch b₁ z ∧ Pbranch b₂ z) :=
    (oneBranches_pairwise_disjoint t).imp fun h z hpair ↦
      h z ⟨⟨hpair.1.2.1, hpair.1.2.2.1⟩, ⟨hpair.2.2.1, hpair.2.2.2.1⟩⟩
  have hD1_eq := probD1_eq_sum_list (oneBranches t) (fun z ↦ onesRead t z = 1 ∧ t.eval z = true)
    Pbranch (fun j k ↦ onesRead_eq_one_iff t (z1 j k) true) hdisj
  have hD0_eq := probD0_eq_sum_list (oneBranches t) (fun z ↦ onesRead t z = 1 ∧ t.eval z = true)
    Pbranch (fun i j k ↦ onesRead_eq_one_iff t (z0 i j k) true) hdisj
  have hbranch_bound : ∀ b ∈ oneBranches t,
      probD1 m (Pbranch b) - probD0 m (Pbranch b) ≤ Real.sqrt ε / (2 * (m : ℝ)) := by
    intro b hb
    have hnodup := (branchCoords_nodup ht hb).2
    have hlen : (branchCoords b).length ≤ t.depth := branchCoords_length_le_depth t hb
    by_cases hbeval : b.2.2.eval (fun _ ↦ false) = true
    · rcases b with ⟨b_pref, ⟨ib, hb_idx⟩, b_sub⟩
      let b' := (b_pref, (ib, hb_idx), b_sub)
      let S_same : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (ib, j) ∈ branchCoords b'
      have hS_le : (S_same.card : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) :=
        (card_filter_row_le ib (branchCoords b')).trans
          ((by exact_mod_cast hlen : ((branchCoords b').length : ℝ) ≤ (t.depth : ℝ)).trans hdepth)
      have hb_notin_rest : (ib, hb_idx) ∉ b_pref ++ zeroPath b_sub := by
        have hperm := List.nodup_append.mp hnodup
        intro hmem
        rcases List.mem_append.mp hmem with hmem1 | hmem2
        · exact hperm.2.2 (ib, hb_idx) hmem1 (ib, hb_idx) List.mem_cons_self rfl
        · exact (List.nodup_cons.mp hperm.2.1).1 hmem2
      have hb_in_S : hb_idx ∈ S_same :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [branchCoords, b']⟩
      have hm_ne : (m : ℝ) ≠ 0 := (by exact_mod_cast hm : (0 : ℝ) < m).ne'
      have hprob1 : probD1 m (Pbranch b') ≤ 1 / (m : ℝ) := by
        have hP1_imp : ∀ j k : Fin m, Pbranch b' (z1 j k) → (if ib = 0 then j else k) = hb_idx := by
          intro j k ⟨_, _, hp2, _⟩
          simp only [b', z1, decide_eq_true_eq, Prod.mk.injEq] at hp2
          fin_cases ib
          · rcases hp2 with ⟨_, rfl⟩ | ⟨h, _⟩ <;> simp_all
          · rcases hp2 with ⟨h, _⟩ | ⟨_, rfl⟩ <;> simp_all
        have hle := probD1_le_div_of_imp hP1_imp
        have hsum_eq : (∑ j : Fin m, ∑ k : Fin m,
            (if (if ib = 0 then j else k) = hb_idx then (1 : ℝ) else 0)) = (m : ℝ) := by
          fin_cases ib <;> simp [Finset.sum_ite_eq']
        rw [hsum_eq] at hle
        exact hle.trans_eq (by field_simp [hm_ne])
      have hP0_of : ∀ j k : Fin m,
          ((j = hb_idx ∧ k ∉ S_same) ∨ (k = hb_idx ∧ j ∉ S_same)) → Pbranch b' (z0 ib j k) := by
        intro j k hjk
        have hnot_in : ∀ p ∈ b_pref ++ zeroPath b_sub, z0 ib j k p = false := fun p hp ↦ by
          by_cases hpeq : p = (ib, j) ∨ p = (ib, k)
          · exfalso
            have hpin : p ∈ branchCoords b' := by
              simp only [b', branchCoords, List.mem_append, List.mem_cons]
              exact (List.mem_append.mp hp).elim Or.inl (fun h ↦ Or.inr (Or.inr h))
            have hne_b : p ≠ (ib, hb_idx) := fun heq ↦ hb_notin_rest (heq ▸ hp)
            rcases hjk with ⟨rfl, hk0⟩ | ⟨rfl, hj0⟩
            · rcases hpeq with rfl | rfl
              · exact hne_b rfl
              · exact hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpin⟩)
            · rcases hpeq with rfl | rfl
              · exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpin⟩)
              · exact hne_b rfl
          · simp [z0, hpeq]
        refine ⟨hbeval, fun p hp ↦ hnot_in p (List.mem_append.mpr (Or.inl hp)), ?_,
          fun p hp ↦ hnot_in p (List.mem_append.mpr (Or.inr hp))⟩
        rcases hjk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [b', z0]
      have hprob0 : (1 - (S_same.card : ℝ) / (m : ℝ)) / (m : ℝ) ≤ probD0 m (Pbranch b') := by
        have hge := probD0_ge_div_of_imp ib hP0_of
        have hsum_exact : (∑ j : Fin m, ∑ k : Fin m, if (j = hb_idx ∧ k ∉ S_same) ∨
            (k = hb_idx ∧ j ∉ S_same) then (1 : ℝ) else 0) =
            2 * ((m : ℝ) - (S_same.card : ℝ)) := by
          have hcongr : ∀ j k : Fin m,
              (if (j = hb_idx ∧ k ∉ S_same) ∨ (k = hb_idx ∧ j ∉ S_same) then (1 : ℝ) else 0) =
                (if j = hb_idx then (1 : ℝ) else 0) * (if k ∉ S_same then (1 : ℝ) else 0) +
                (if j ∉ S_same then (1 : ℝ) else 0) * (if k = hb_idx then (1 : ℝ) else 0) :=
            fun j k ↦ by by_cases hj : j = hb_idx <;> by_cases hk : k = hb_idx <;>
              by_cases hjs : j ∈ S_same <;> by_cases hks : k ∈ S_same <;>
              simp [hj, hk, hjs, hks, hb_in_S]
          simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul, mul_one, sum_ite_not_mem]
          ring
        rw [hsum_exact] at hge
        have hid : (1 - (S_same.card : ℝ) / (m : ℝ)) / (m : ℝ) =
            2 * ((m : ℝ) - (S_same.card : ℝ)) / (2 * (m : ℝ) * (m : ℝ)) := by field_simp [hm_ne]
        exact hid.le.trans hge
      have hgap : 1 / (m : ℝ) - (1 - (S_same.card : ℝ) / (m : ℝ)) / (m : ℝ) ≤
          Real.sqrt ε / (2 * (m : ℝ)) := by
        have hid : 1 / (m : ℝ) - (1 - (S_same.card : ℝ) / (m : ℝ)) / (m : ℝ) =
            (S_same.card : ℝ) / ((m : ℝ) * (m : ℝ)) := by field_simp [hm_ne]; ring
        rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hS_le]
      linarith
    · rw [probD1_eq_zero (fun _ _ h ↦ hbeval h.1), probD0_eq_zero (fun _ _ _ h ↦ hbeval h.1),
        sub_zero]
      positivity
  have hdiff_eq :
      probD1 m (fun z ↦ onesRead t z = 1 ∧ t.eval z = true) -
        probD0 m (fun z ↦ onesRead t z = 1 ∧ t.eval z = true) =
        ((oneBranches t).map fun b ↦ probD1 m (Pbranch b) - probD0 m (Pbranch b)).sum := by
    rw [hD1_eq, hD0_eq]
    induction oneBranches t with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith [ih]
  rw [hdiff_eq]
  have hsum_le : ((oneBranches t).map fun b ↦ probD1 m (Pbranch b) - probD0 m (Pbranch b)).sum ≤
      ((oneBranches t).length : ℝ) * (Real.sqrt ε / (2 * (m : ℝ))) := by
    have hmap := List.sum_le_length_nsmul
      ((oneBranches t).map fun b ↦ probD1 m (Pbranch b) - probD0 m (Pbranch b))
      (Real.sqrt ε / (2 * (m : ℝ))) fun r hr ↦ by
        rw [List.mem_map] at hr; rcases hr with ⟨b, hb, rfl⟩; exact hbranch_bound b hb
    simpa [nsmul_eq_mul, List.length_map] using hmap
  have hlen_le : ((oneBranches t).length : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) :=
    (by exact_mod_cast oneBranches_length_le_depth t :
      ((oneBranches t).length : ℝ) ≤ (t.depth : ℝ)).trans hdepth
  have hm_ne : (m : ℝ) ≠ 0 := (by exact_mod_cast hm : (0 : ℝ) < m).ne'
  have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
  have hprod : ((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) * (Real.sqrt ε / (2 * (m : ℝ))) = ε / 4 := by
    field_simp [hm_ne]; nlinarith [hsqrt_sq]
  calc ((oneBranches t).map fun b ↦ probD1 m (Pbranch b) - probD0 m (Pbranch b)).sum
      ≤ ((oneBranches t).length : ℝ) * (Real.sqrt ε / (2 * (m : ℝ))) := hsum_le
    _ ≤ ((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) * (Real.sqrt ε / (2 * (m : ℝ))) := by gcongr
    _ = ε / 4 := hprod

private lemma probD1_diff_r2 {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 ≤ ε)
    {t : DTree (Fin 2 × Fin m) Bool Bool} (ht : NoRedundantQueriesFrom ∅ t)
    (hdepth : (t.depth : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) :
    probD1 m (fun z ↦ onesRead t z = 2 ∧ t.eval z = true) -
      probD0 m (fun z ↦ onesRead t z = 2 ∧ t.eval z = true) ≤ ε / 4 := by
  have hnonneg : 0 ≤ probD0 m (fun z ↦ onesRead t z = 2 ∧ t.eval z = true) := probD0_nonneg m _
  let P2 (b : List (Fin 2 × Fin m) × (Fin 2 × Fin m) × DTree (Fin 2 × Fin m) Bool Bool)
      (z : Fin 2 × Fin m → Bool) : Prop :=
    (∀ p ∈ b.1, z p = false) ∧ z b.2.1 = true ∧ ∃ p ∈ zeroPath b.2.2, z p = true
  have hle_sum : probD1 m (fun z ↦ onesRead t z = 2 ∧ t.eval z = true) ≤
      ((oneBranches t).map fun b ↦ probD1 m (P2 b)).sum :=
    probD1_le_sum_list (oneBranches t) _ P2 fun j k ⟨h2, _⟩ ↦ onesRead_eq_two_imp t (z1 j k) h2
  have hbranch_bound : ∀ b ∈ oneBranches t,
      probD1 m (P2 b) ≤ (t.depth : ℝ) / ((m : ℝ) * (m : ℝ)) := by
    intro b hb
    have hnodup := (branchCoords_nodup ht hb).2
    have hzero_len : (zeroPath b.2.2).length ≤ t.depth := by
      have h1 : (zeroPath b.2.2).length ≤ (branchCoords b).length := by
        simp only [branchCoords, List.length_append, List.length_cons]; omega
      exact h1.trans (branchCoords_length_le_depth t hb)
    have hb_notin_zero : b.2.1 ∉ zeroPath b.2.2 := by
      rw [branchCoords] at hnodup
      exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
    rcases b with ⟨b_pref, ⟨ib, hb_idx⟩, b_sub⟩
    let b' := (b_pref, (ib, hb_idx), b_sub)
    let other : Fin 2 := if ib = 0 then 1 else 0
    let S_other : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ (other, x) ∈ zeroPath b_sub
    have hS_le : (S_other.card : ℝ) ≤ (t.depth : ℝ) :=
      (card_filter_row_le other (zeroPath b_sub)).trans (by exact_mod_cast hzero_len)
    have hP2_imp : ∀ j k : Fin m, P2 b' (z1 j k) →
        (if ib = 0 then j else k) = hb_idx ∧ (if ib = 0 then k else j) ∈ S_other := by
      intro j k ⟨_, hp2, p, hp3, hzp⟩
      simp only [b', z1, decide_eq_true_eq] at hp2 hzp
      have hne_b : p ≠ (ib, hb_idx) := fun heq ↦ hb_notin_zero (heq ▸ hp3)
      fin_cases ib
      · have hj : j = hb_idx := by
          rcases hp2 with h | h
          · exact (Prod.ext_iff.mp h).2.symm
          · simp at h
        refine ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rcases hzp with h0 | h1
        · exact absurd (by simpa [hj] using h0) hne_b
        · simpa [other, ← h1] using hp3
      · have hk : k = hb_idx := by
          rcases hp2 with h | h
          · simp at h
          · exact (Prod.ext_iff.mp h).2.symm
        refine ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rcases hzp with h0 | h1
        · simpa [other, ← h0] using hp3
        · exact absurd (by simpa [hk] using h1) hne_b
    have hle := probD1_le_div_of_imp hP2_imp
    have hsum_eq : (∑ j : Fin m, ∑ k : Fin m,
        (if (if ib = 0 then j else k) = hb_idx ∧
          (if ib = 0 then k else j) ∈ S_other then (1 : ℝ) else 0)) = (S_other.card : ℝ) := by
      have hcard_eq : (∑ j : Fin m, ∑ k : Fin m,
          if j = hb_idx ∧ k ∈ S_other then (1 : ℝ) else 0) = (S_other.card : ℝ) := by
        have hc : ∀ j k : Fin m, (if j = hb_idx ∧ k ∈ S_other then (1 : ℝ) else 0) =
            (if j = hb_idx then (1 : ℝ) else 0) * (if k ∈ S_other then (1 : ℝ) else 0) :=
          fun j k ↦ by by_cases hj : j = hb_idx <;> by_cases hk : k ∈ S_other <;> simp [hj, hk]
        simp_rw [hc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, one_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      fin_cases ib
      · simpa using hcard_eq
      · dsimp only
        rw [Finset.sum_comm]
        simpa using hcard_eq
    rw [hsum_eq] at hle
    exact hle.trans (div_le_div_of_nonneg_right hS_le (by positivity))
  have hsum_le : ((oneBranches t).map fun b ↦ probD1 m (P2 b)).sum ≤
      ((oneBranches t).length : ℝ) * ((t.depth : ℝ) / ((m : ℝ) * (m : ℝ))) := by
    have hmap := List.sum_le_length_nsmul
      ((oneBranches t).map fun b ↦ probD1 m (P2 b))
      ((t.depth : ℝ) / ((m : ℝ) * (m : ℝ))) fun r hr ↦ by
        rw [List.mem_map] at hr; rcases hr with ⟨b, hb, rfl⟩; exact hbranch_bound b hb
    simpa [nsmul_eq_mul, List.length_map] using hmap
  have hlen_le : ((oneBranches t).length : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) :=
    (by exact_mod_cast oneBranches_length_le_depth t :
      ((oneBranches t).length : ℝ) ≤ (t.depth : ℝ)).trans hdepth
  have hm_ne : (m : ℝ) ≠ 0 := (by exact_mod_cast hm : (0 : ℝ) < m).ne'
  have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
  have hprod : ((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) *
      (((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) / ((m : ℝ) * (m : ℝ))) = ε / 4 := by
    field_simp [hm_ne]; nlinarith [hsqrt_sq]
  have hbound : probD1 m (fun z ↦ onesRead t z = 2 ∧ t.eval z = true) ≤ ε / 4 := by
    calc probD1 m (fun z ↦ onesRead t z = 2 ∧ t.eval z = true)
        ≤ ((oneBranches t).length : ℝ) * ((t.depth : ℝ) / ((m : ℝ) * (m : ℝ))) :=
          hle_sum.trans hsum_le
      _ ≤ ((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) *
            (((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) / ((m : ℝ) * (m : ℝ))) := by gcongr
      _ = ε / 4 := hprod
  linarith

private lemma dtree_adv_bound {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 ≤ ε)
    {t : DTree (Fin 2 × Fin m) Bool Bool} (ht : NoRedundantQueriesFrom ∅ t)
    (hdepth : (t.depth : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ)) :
    probD1 m (fun z ↦ t.eval z = true) - probD0 m (fun z ↦ t.eval z = true) ≤ 3 * ε / 4 := by
  have hsplit1 := probD1_add_partition (fun z ↦ t.eval z = true) (onesRead t) fun j k ↦
    onesRead_le_two_of_support ht fun p hp ↦ by simp only [z1, decide_eq_true_eq] at hp; exact hp
  have hsplit0 := probD0_add_partition (fun z ↦ t.eval z = true) (onesRead t) fun i j k ↦
    onesRead_le_two_of_support ht fun p hp ↦ by simp only [z0, decide_eq_true_eq] at hp; exact hp
  rw [hsplit1, hsplit0]
  linarith [probD1_diff_r0 hm hε0 t, probD1_diff_r1 hm hε0 ht hdepth,
    probD1_diff_r2 hm hε0 ht hdepth]

/-- Lower bound of Theorem 2 (§3):
$\frac{1}{2} \sqrt{\varepsilon} m \le
\mathrm{R}_{1/2 + \varepsilon}^{\mathrm{dt}}(\mathrm{AND}_2 \circ \mathrm{OR}_m^2)$
whenever $0 \le \varepsilon \le 1/2$. -/
theorem theorem_2_lower (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) ≤
      (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hεz : ε = 0
  · subst hεz; simp
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
  let R : (Fin 2 × Fin m → Bool) → Bool → Prop := fun z o ↦ o = tribesOuter m z
  have hR_tot : ∀ z, ∃ o, R z o := fun z ↦ ⟨tribesOuter m z, rfl⟩
  have hex : ∃ A_tree : RandDTree (Fin 2 × Fin m) Bool Bool,
      A_tree.ComputesRelWithError (1 / 2 - ε) R := by
    obtain ⟨T₀, hT₀, _⟩ := DTree.exists_computesRel_of_total hR_tot
    exact ⟨RandDTree.ofDTree T₀, RandDTree.computesRelWithError_ofDTree (by linarith) hT₀⟩
  let D_weight (z : Fin 2 × Fin m → Bool) : ℝ :=
    (1 / 2 : ℝ) * ((∑ j : Fin m, ∑ k : Fin m, if z = z1 j k then (1 : ℝ) else 0) /
        ((m : ℝ) * (m : ℝ))) +
    (1 / 2 : ℝ) * ((∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m, if z = z0 i j k then (1 : ℝ) else 0) /
        (2 * (m : ℝ) * (m : ℝ)))
  have hD_nonneg : ∀ z, 0 ≤ D_weight z := fun z ↦ by dsimp [D_weight]; positivity
  have hD_sum : ∑ z : Fin 2 × Fin m → Bool, D_weight z = 1 := by
    dsimp [D_weight]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h1 : (∑ j : Fin m, ∑ z : Fin 2 × Fin m → Bool, ∑ k : Fin m,
        if z = z1 j k then (1 : ℝ) else 0) = (m : ℝ) * (m : ℝ) := by
      refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have h0 : (∑ z : Fin 2 × Fin m → Bool, ∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
        if z = z0 i j k then (1 : ℝ) else 0) = 2 * (m : ℝ) * (m : ℝ) := by
      rw [Finset.sum_comm]
      have ha : ∀ i : Fin 2, (∑ z : Fin 2 × Fin m → Bool, ∑ j : Fin m, ∑ k : Fin m,
          if z = z0 i j k then (1 : ℝ) else 0) = (m : ℝ) * (m : ℝ) := fun i ↦ by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
        simp [Finset.sum_const, nsmul_eq_mul]
      simp_rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1, h0, div_self (by positivity), div_self (by positivity)]; ring
  have hD_prob : IsProbVec D_weight := ⟨hD_nonneg, hD_sum⟩
  let k : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ))
  have hk_ge : (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  suffices hmin : k ≤ RandDTree.relQueryComplexity (1 / 2 - ε) R by
    exact hk_ge.trans (by exact_mod_cast hmin)
  refine yao_minimax_lower_bound hD_prob (fun T hTd ↦ ?_) hex
  have hT_lt : (T.depth : ℝ) < (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) := by
    by_contra hge; push Not at hge
    have hk_le : k ≤ T.depth := Nat.ceil_le.mpr hge
    omega
  let p := pruneDTree (fun _ ↦ none) T
  have hpeval : ∀ z, p.eval z = T.eval z := fun z ↦
    pruneDTree_eval (fun _ ↦ none) T z (fun _ _ h ↦ by simp at h)
  have hp_depth : (p.depth : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) :=
    (Nat.cast_le.mpr (pruneDTree_depth_le (fun _ ↦ none) T)).trans hT_lt.le
  have hadv := dtree_adv_bound hm hε0
    (noRedundantQueriesFrom_pruneDTree _ ∅ _ fun _ h ↦ by simp at h) hp_depth
  have hdist_eq : T.distError D_weight R =
      (1 / 2 : ℝ) * (1 - probD1 m (fun z ↦ p.eval z = true)) +
      (1 / 2 : ℝ) * probD0 m (fun z ↦ p.eval z = true) := by
    rw [DTree.distError_eq_sum_ite]
    have hsplit_term : ∀ z : Fin 2 × Fin m → Bool,
        (if R z (T.eval z) then (0 : ℝ) else D_weight z) =
          (1 / 2 : ℝ) * ((∑ j : Fin m, ∑ k : Fin m,
              if z = z1 j k then (if T.eval z = true then (0 : ℝ) else 1) else 0) /
              ((m : ℝ) * (m : ℝ))) +
          (1 / 2 : ℝ) * ((∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
              if z = z0 i j k then (if T.eval z = true then (1 : ℝ) else 0) else 0) /
              (2 * (m : ℝ) * (m : ℝ))) := fun z ↦ by
      by_cases hRz : R z (T.eval z)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hRz h]
        dsimp only [R] at hRz
        have s1 : (∑ j : Fin m, ∑ k : Fin m,
            if z = z1 j k then (if T.eval z = true then (0 : ℝ) else 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hz hT
          · rfl
          · exact absurd (hRz.trans (by rw [hz, tribesOuter_z1])) hT
          · rfl
        have s0 : (∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
            if z = z0 i j k then (if T.eval z = true then (1 : ℝ) else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hz hT
          · exfalso; exact Bool.false_ne_true (by rw [← hT, hRz, hz, tribesOuter_z0])
          · rfl
          · rfl
        rw [s1, s0]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hRz]
        dsimp only [R] at hRz
        dsimp only [D_weight]
        congr 2
        · congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hz hT
          · exfalso; apply hRz; rw [hT, hz, tribesOuter_z1]
          · rfl
          · rfl
        · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hz hT
          · rfl
          · exfalso; apply hRz
            have hTf : T.eval z = false := Bool.eq_false_iff.mpr hT
            rw [hTf, hz, tribesOuter_z0]
          · rfl
    simp_rw [hsplit_term, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hD1_sum : (∑ z : Fin 2 × Fin m → Bool, ∑ j : Fin m, ∑ k : Fin m,
          if z = z1 j k then (if T.eval z = true then (0 : ℝ) else 1) else 0) /
          ((m : ℝ) * (m : ℝ)) = 1 - probD1 m (fun z ↦ p.eval z = true) := by
      rw [Finset.sum_comm]
      have h1 : (∑ j : Fin m, ∑ z : Fin 2 × Fin m → Bool, ∑ k : Fin m,
          if z = z1 j k then (if T.eval z = true then (0 : ℝ) else 1) else 0) =
          ∑ j : Fin m, ∑ k : Fin m, if p.eval (z1 j k) = true then (0 : ℝ) else 1 := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_ite_eq' Finset.univ (z1 j k)]
        simp [hpeval (z1 j k)]
      rw [h1]
      have hsub : (∑ j : Fin m, ∑ k : Fin m, if p.eval (z1 j k) = true then (0 : ℝ) else 1) =
          (m : ℝ) * (m : ℝ) -
            ∑ j : Fin m, ∑ k : Fin m, if p.eval (z1 j k) = true then (1 : ℝ) else 0 := by
        have hsum_const : (m : ℝ) * (m : ℝ) = ∑ _j : Fin m, ∑ _k : Fin m, (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_const, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      rw [hsub, sub_div, div_self (by positivity), probD1_eq_sum_ite]
    have hD0_sum : (∑ z : Fin 2 × Fin m → Bool, ∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
          if z = z0 i j k then (if T.eval z = true then (1 : ℝ) else 0) else 0) /
          (2 * (m : ℝ) * (m : ℝ)) = probD0 m (fun z ↦ p.eval z = true) := by
      rw [Finset.sum_comm]
      have h0 : (∑ i : Fin 2, ∑ z : Fin 2 × Fin m → Bool, ∑ j : Fin m, ∑ k : Fin m,
          if z = z0 i j k then (if T.eval z = true then (1 : ℝ) else 0) else 0) =
          ∑ i : Fin 2, ∑ j : Fin m, ∑ k : Fin m,
            if p.eval (z0 i j k) = true then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_ite_eq' Finset.univ (z0 i j k)]
        simp [hpeval (z0 i j k)]
      rw [h0, probD0_eq_sum_ite]
    rw [hD1_sum, hD0_sum]
  rw [hdist_eq]
  linarith

/-! ### Combined Theorem 2, `TRIBES_{2, m}` Corollary, and Non-Vacuity -/

/-- Upper bound on randomized communication complexity of $\mathrm{TRIBES}_{2, m}$ (§1.2):
$\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{2, m}) \le 12 \sqrt{\varepsilon} m$
whenever $0 \le \varepsilon \le 1/2$ and $\sqrt{\varepsilon} m \ge 1$. -/
theorem tribes_two_upper (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hm : 1 ≤ Real.sqrt ε * (m : ℝ)) :
    (randCC (1 / 2 + ε) (tribes 2 m) : ℝ) ≤ 12 * Real.sqrt ε * (m : ℝ) := by
  have hdt := theorem_2_upper m hε0 hε hm
  have hcc : (randCC (1 / 2 + ε) (tribes 2 m) : ℝ) ≤
      2 * (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) := by
    have h := randCC_tribes_two_le m (δ := 1 / 2 - ε) (by linarith)
    rw [show (1 : ℝ) - (1 / 2 - ε) = 1 / 2 + ε by ring] at h
    exact_mod_cast h
  linarith

/-- Theorem 2 (§1.2 & §3): for $0 \le \varepsilon \le 1/2$ and $\sqrt{\varepsilon} m \ge 1$,
$\frac{1}{2} \sqrt{\varepsilon} m \le
\mathrm{R}_{1/2+\varepsilon}^{\mathrm{dt}}(\mathrm{AND}_2 \circ \mathrm{OR}_m^2) \le
6 \sqrt{\varepsilon} m$. -/
theorem theorem_2 (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hm : 1 ≤ Real.sqrt ε * (m : ℝ)) :
    (1 / 2 : ℝ) * Real.sqrt ε * (m : ℝ) ≤
      (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) ∧
    (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) ≤
      6 * Real.sqrt ε * (m : ℝ) :=
  ⟨theorem_2_lower m hε0 hε, theorem_2_upper m hε0 hε hm⟩

/-- Unconditional non-vacuity witness for Theorem 2 and `tribes_two_upper` at
$m = 4, \varepsilon = 1 / 4$. -/
theorem theorem_2_nonvacuity_witness :
    (0 : ℝ) ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 / 2 ∧
    (1 : ℝ) ≤ Real.sqrt (1 / 4 : ℝ) * (4 : ℝ) ∧
    (1 : ℝ) ≤ (RandDTree.relQueryComplexity (1 / 4 : ℝ) (fun z o ↦ o = tribesOuter 4 z) : ℝ) ∧
    (RandDTree.relQueryComplexity (1 / 4 : ℝ) (fun z o ↦ o = tribesOuter 4 z) : ℝ) ≤ 12 ∧
    (randCC (3 / 4 : ℝ) (tribes 2 4) : ℝ) ≤ 24 := by
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm : (1 : ℝ) ≤ Real.sqrt (1 / 4 : ℝ) * (4 : ℝ) := by rw [hsqrt]; norm_num
  have h2 := theorem_2 4 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hm
  have hcc := tribes_two_upper 4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hm
  rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at h2
  rw [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at hcc
  rw [hsqrt] at h2 hcc
  norm_num at h2 hcc ⊢
  exact ⟨h2.1, h2.2, hcc⟩

end Papers.lipics_ccc_2018_9

end
end

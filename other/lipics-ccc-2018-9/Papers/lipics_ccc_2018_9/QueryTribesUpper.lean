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

public import Papers.lipics_ccc_2018_9.Defs
public import PaperLib.Computability.QueryComplexity.RelationalYao

import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Query Upper Bound for Tribes and Decision-Tree-to-Communication Simulation (§1.2)

This module formalizes the query upper bound of Theorem 2 and the decision-tree-to-communication
simulation from Thomas Watson's *Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

- `theorem_2_upper`:
  `RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) ≤ 6 * √ε * m`
  whenever `0 ≤ ε ≤ 1 / 2` and `√ε * m ≥ 1`.
- `simulateDTreeAnd2`, `simulateRandDTreeTribes`, and `randCC_tribes_two_le`: simulating any
  `QueryComplexity.RandDTree` over $\mathrm{AND}_2$ gadgets yields
  $\mathrm{R}_{1-\delta}(\mathrm{TRIBES}_{2, m}) \le 2 \mathrm{R}_{1-\delta}^{\mathrm{dt}}
  (\mathrm{AND}_2 \circ \mathrm{OR}_m^2)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity QueryComplexity

namespace Papers.lipics_ccc_2018_9

private lemma sum_toReal_of_tsum_one {α : Type*} (P : PMF α) :
    ∑' a : α, (P a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]

private lemma randDTree_successProb_eq_tsum {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (R : (I → A) → O → Prop) (x : I → A)
    [DecidablePred fun T : DTree I A O ↦ R x (T.eval x)] :
    1 - A_tree.errorProb R x =
      ∑' T : DTree I A O, if R x (T.eval x) then (A_tree.dist T).toReal else 0 := by
  have hp_sum : Summable fun T : DTree I A O ↦ (A_tree.dist T).toReal :=
    ENNReal.summable_toReal A_tree.dist.tsum_coe_ne_top
  have hp_one : (∑' T : DTree I A O, (A_tree.dist T).toReal) = 1 :=
    sum_toReal_of_tsum_one A_tree.dist
  have h1 :
      Summable fun T : DTree I A O ↦ if R x (T.eval x) then (A_tree.dist T).toReal else 0 :=
    Summable.of_nonneg_of_le (fun T ↦ by split_ifs <;> positivity)
      (fun T ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]) hp_sum
  have h2 :
      Summable fun T : DTree I A O ↦ if R x (T.eval x) then 0 else (A_tree.dist T).toReal :=
    Summable.of_nonneg_of_le (fun T ↦ by split_ifs <;> positivity)
      (fun T ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]) hp_sum
  have hadd : (∑' T : DTree I A O, if R x (T.eval x) then (A_tree.dist T).toReal else 0) +
      (∑' T : DTree I A O, if R x (T.eval x) then 0 else (A_tree.dist T).toReal) = 1 := by
    rw [← Summable.tsum_add h1 h2]
    refine (tsum_congr fun T ↦ ?_).trans hp_one
    by_cases h : R x (T.eval x) <;> simp [h]
  have herr : A_tree.errorProb R x =
      ∑' T : DTree I A O, if R x (T.eval x) then 0 else (A_tree.dist T).toReal := by
    rw [RandDTree.errorProb_def, PMF.toOuterMeasure_apply,
      ENNReal.tsum_toReal_eq fun T ↦ ne_of_lt (lt_of_le_of_lt
        (Set.indicator_apply_le fun _ ↦ le_rfl) (A_tree.dist.apply_lt_top T))]
    refine tsum_congr fun T ↦ ?_
    by_cases h : R x (T.eval x) <;> simp [Set.mem_ofPred_eq, h]
  linarith

private lemma randDTree_bddDepth_of_map {α I A O : Type*} [Fintype A]
    (D : PMF α) (f : α → DTree I A O) (d : ℕ) (hd : ∀ a, (f a).depth ≤ d) :
    BddAbove (DTree.depth '' (D.map f).support) := by
  refine ⟨d, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  rw [PMF.support_map] at hT
  rcases hT with ⟨a, _, rfl⟩
  exact hd a

/-! ### Deterministic Query Trees for Rows and Upper Bound (§1.2) -/

/-- Query coordinates `(i, j)` for `j` in `l`, invoking `cont true` upon seeing the first `true`,
and `cont false` if every coordinate in `l` evaluates to `false`. -/
private def queryListOr {m : ℕ} (i : Fin 2) :
    List (Fin m) → (Bool → DTree (Fin 2 × Fin m) Bool Bool) → DTree (Fin 2 × Fin m) Bool Bool
  | [], cont => cont false
  | j :: js, cont => .node (i, j) fun b ↦ if b then cont true else queryListOr i js cont

private lemma queryListOr_eval {m : ℕ} (i : Fin 2) (l : List (Fin m))
    (cont : Bool → DTree (Fin 2 × Fin m) Bool Bool) (z : Fin 2 × Fin m → Bool) :
    (queryListOr i l cont).eval z =
      (cont (decide (∃ j ∈ l, z (i, j) = true))).eval z := by
  induction l with
  | nil => simp [queryListOr]
  | cons j js ih =>
    simp only [queryListOr, DTree.eval_node]
    cases hz : z (i, j)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      congr 2
      exact decide_eq_decide.mpr (by simp [hz])
    · simp only [↓reduceIte, List.mem_cons, exists_eq_or_imp, hz, true_or, decide_true]

private lemma queryListOr_depth {m : ℕ} (i : Fin 2) (l : List (Fin m))
    (cont : Bool → DTree (Fin 2 × Fin m) Bool Bool) :
    (queryListOr i l cont).depth ≤ l.length + max (cont false).depth (cont true).depth := by
  induction l with
  | nil =>
    simp only [queryListOr, List.length_nil, zero_add]
    exact le_max_left _ _
  | cons j js ih =>
    simp only [queryListOr, DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun b : Bool ↦
        (if b then cont true else queryListOr i js cont).depth) ≤
        js.length + max (cont false).depth (cont true).depth := by
      refine Finset.sup_le fun b _ ↦ ?_
      cases b
      · simpa using ih
      · simp only [↓reduceIte]
        exact (le_max_right _ _).trans (Nat.le_add_left _ _)
    omega

/-- Query coordinates in `l₀` on row `0` and `l₁` on row `1`, returning `true` iff both
lists contain at least one `true` coordinate. -/
private def queryTwoLists {m : ℕ} (l₀ l₁ : List (Fin m)) : DTree (Fin 2 × Fin m) Bool Bool :=
  queryListOr 0 l₀ fun b₀ ↦ if b₀ then queryListOr 1 l₁ DTree.leaf else .leaf false

private lemma queryTwoLists_eval {m : ℕ} (l₀ l₁ : List (Fin m)) (z : Fin 2 × Fin m → Bool) :
    (queryTwoLists l₀ l₁).eval z =
      (decide (∃ j ∈ l₀, z (0, j) = true) && decide (∃ j ∈ l₁, z (1, j) = true)) := by
  simp only [queryTwoLists, queryListOr_eval]
  cases decide (∃ j ∈ l₀, z (0, j) = true)
  · simp [DTree.eval_leaf]
  · simp [queryListOr_eval, DTree.eval_leaf]

private lemma queryTwoLists_depth {m : ℕ} (l₀ l₁ : List (Fin m)) :
    (queryTwoLists l₀ l₁).depth ≤ l₀.length + l₁.length := by
  have h1 : (queryListOr 1 l₁ DTree.leaf).depth ≤ l₁.length := by
    simpa [DTree.depth_leaf] using queryListOr_depth 1 l₁ DTree.leaf
  have h0 := queryListOr_depth 0 l₀ fun b₀ ↦
    if b₀ then queryListOr 1 l₁ DTree.leaf else .leaf false
  simp only [Bool.false_eq_true, ↓reduceIte, DTree.depth_leaf, Nat.zero_max] at h0
  change (queryListOr 0 l₀ fun b₀ ↦
    if b₀ then queryListOr 1 l₁ DTree.leaf else .leaf false).depth ≤ l₀.length + l₁.length
  omega

/-- First `k` image elements of a permutation `σ : Equiv.Perm (Fin m)` when `k ≤ m`. -/
private def firstK {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) : List (Fin m) :=
  (List.finRange k).map fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hk⟩

private lemma firstK_length {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) :
    (firstK σ k hk).length = k := by simp [firstK]

private lemma mem_firstK_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k ≤ m)
    (j : Fin m) : j ∈ firstK σ k hk ↔ (σ.symm j).1 < k := by
  simp only [firstK, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    have h1 : (⟨r.1, lt_of_lt_of_le r.2 hk⟩ : Fin m) = σ.symm j := by
      rw [← hr, Equiv.symm_apply_apply]
    have h2 : r.1 = (σ.symm j).1 := congrArg Fin.val h1
    rw [← h2]; exact r.2
  · intro hlt
    exact ⟨⟨(σ.symm j).1, hlt⟩, by simp⟩

private lemma card_perm_apply_eq {m : ℕ} (j r₁ r₂ : Fin m) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ σ j = r₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ σ j = r₂).card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap r₁ r₂ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp [Equiv.Perm.mul_apply, hσ]
  · intro _ _ _ _ h; exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨Equiv.swap r₁ r₂ * σ, ?_, by simp [← mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hσ,
      Equiv.swap_apply_right]

private lemma card_perm_mem_firstK {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ m) (j : Fin m) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ j ∈ firstK σ k hk).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (k : ℝ) / (m : ℝ) := by
  let r₀ : Fin m := ⟨0, hm⟩
  let c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ σ j = r₀).card
  have hfiber : ∀ r : Fin m,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ σ j = r).card = c :=
    fun r ↦ card_perm_apply_eq j r r₀
  have htot : Fintype.card (Equiv.Perm (Fin m)) = m * c := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s :=
      (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := (Finset.univ : Finset (Fin m))) (f := fun σ ↦ σ j) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    rw [hpart]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hinv : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ j ∈ firstK σ k hk).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ (σ j).1 < k).card := by
    refine Finset.card_bij (fun σ _ ↦ σ.symm) ?_ ?_ ?_
    · intro σ hσ; simpa [mem_firstK_iff] using hσ
    · intro _ _ _ _ h; exact Equiv.symm_bijective.injective h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨σ.symm, by simpa [mem_firstK_iff] using hσ, by simp⟩
  have hlt : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ (σ j).1 < k).card = k * c := by
    let T : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ r.1 < k
    have hTcard : T.card = k := by
      rw [← Fintype.card_fin k, ← Finset.card_univ]
      refine Finset.card_bij (fun (r : Fin m) hr ↦ (⟨r.1,
          (Finset.mem_filter.mp hr).2⟩ : Fin k)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ (σ j).1 < k)
      (t := T) (f := fun σ ↦ σ j) fun σ hσ ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hσ
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩)
    have hsum : ∑ r ∈ T, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ (σ j).1 < k).filter
        fun σ ↦ σ j = r).card = ∑ _ ∈ T, c := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← hfiber r]; congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hr ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [h] using hr, h⟩⟩
    rw [hpart, hsum, Finset.sum_const, smul_eq_mul, hTcard]
  have hc_pos : 0 < c := by
    have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
    rw [htot] at hcard_pos
    exact Nat.pos_of_mul_pos_left hcard_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  rw [hinv, hlt, htot]; push_cast; field_simp [hm_ne, hc_ne]

/-- Upper bound of Theorem 2 (§1.2):
$\mathrm{R}_{1/2 + \varepsilon}^{\mathrm{dt}}(\mathrm{AND}_2 \circ \mathrm{OR}_m^2)
\le 6 \sqrt{\varepsilon} m$ whenever $0 \le \varepsilon \le 1/2$ and
$\sqrt{\varepsilon} m \ge 1$. -/
theorem theorem_2_upper (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hm : 1 ≤ Real.sqrt ε * (m : ℝ)) :
    (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) ≤
      6 * Real.sqrt ε * (m : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt ε := by
    by_contra hle; push Not at hle
    have hzero : Real.sqrt ε = 0 := le_antisymm hle (Real.sqrt_nonneg ε)
    rw [hzero, zero_mul] at hm; linarith
  have hm_pos_r : (0 : ℝ) < m := by
    by_contra hle; push Not at hle
    have : Real.sqrt ε * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le hle
    linarith
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  by_cases hbig : 1 ≤ 2 * Real.sqrt ε
  · let t : DTree (Fin 2 × Fin m) Bool Bool := queryTwoLists (List.finRange m) (List.finRange m)
    have hcomp : t.ComputesRel (fun z o ↦ o = tribesOuter m z) := fun z ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [t, queryTwoLists_eval, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_finRange, true_and, tribesOuter_eq_true_iff]
    let A_tree : RandDTree (Fin 2 × Fin m) Bool Bool := RandDTree.ofDTree t
    have hcorr : A_tree.ComputesRelWithError (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) :=
      RandDTree.computesRelWithError_ofDTree (by linarith) hcomp
    have hdepth : A_tree.maxDepth ≤ 2 * m := by
      rw [RandDTree.maxDepth_ofDTree]
      simpa [t, List.length_finRange, two_mul] using
        queryTwoLists_depth (List.finRange m) (List.finRange m)
    have hcast :
        (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) ≤
          2 * (m : ℝ) := by
      exact_mod_cast (RandDTree.relQueryComplexity_le_of_computesRelWithError hcorr).trans hdepth
    nlinarith [hm_pos_r, hsqrt_pos]
  · push Not at hbig
    let k : ℕ := min m ⌈2 * Real.sqrt ε * (m : ℝ)⌉₊
    have hk_le_m : k ≤ m := min_le_left _ _
    have hk_lower : 2 * Real.sqrt ε * (m : ℝ) ≤ (k : ℝ) := by
      simp only [k]
      by_cases hmc : m ≤ ⌈2 * Real.sqrt ε * (m : ℝ)⌉₊
      · rw [min_eq_left hmc]; nlinarith [hm_pos_r, hbig]
      · push Not at hmc; rw [min_eq_right hmc.le]; exact Nat.le_ceil _
    have hk_upper : (k : ℝ) ≤ 3 * Real.sqrt ε * (m : ℝ) := by
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt ε * (m : ℝ))
      have hk1 : (k : ℝ) ≤ (⌈2 * Real.sqrt ε * (m : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast min_le_right m ⌈2 * Real.sqrt ε * (m : ℝ)⌉₊
      linarith [hk1, hceil, hm]
    let P := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
    let N : ℕ := Fintype.card P
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    let e : Fin N ≃ P := (Fintype.equivFin P).symm
    let p0 : ℝ := 1 / 2 - ε
    let p1 : ℝ := (1 / 2 + ε) / (N : ℝ)
    have hp0_nonneg : 0 ≤ p0 := by dsimp [p0]; linarith
    have hp1_nonneg : 0 ≤ p1 := by dsimp [p1]; positivity
    let distFun : Fin (N + 1) → ℝ≥0∞ :=
      Fin.cases (ENNReal.ofReal p0) (fun _ ↦ ENNReal.ofReal p1)
    have hdist_sum : ∑ s : Fin (N + 1), distFun s = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [distFun, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add hp0_nonneg (by positivity)]
      have hsum1 : p0 + (N : ℝ) * p1 = 1 := by simp only [p0, p1]; field_simp [hN_ne]; ring
      simp [nsmul_eq_mul, hsum1]
    let distS : PMF (Fin (N + 1)) := PMF.ofFintype distFun hdist_sum
    let qt (p : P) := queryTwoLists (firstK p.1 k hk_le_m) (firstK p.2 k hk_le_m)
    let treeS : Fin (N + 1) → DTree (Fin 2 × Fin m) Bool Bool :=
      Fin.cases (.leaf true) fun i ↦ qt (e i)
    have htreeS_depth : ∀ s : Fin (N + 1), (treeS s).depth ≤ 2 * k := fun s ↦ by
      refine Fin.cases (by simp [treeS, DTree.depth_leaf]) (fun i ↦ ?_) s
      change (qt (e i)).depth ≤ 2 * k
      simpa [qt, firstK_length, two_mul] using
        queryTwoLists_depth (firstK (e i).1 k hk_le_m) (firstK (e i).2 k hk_le_m)
    let A_tree : RandDTree (Fin 2 × Fin m) Bool Bool :=
      { dist := distS.map treeS
        bddDepth := randDTree_bddDepth_of_map distS treeS (2 * k) htreeS_depth }
    have hdepth : A_tree.maxDepth ≤ 2 * k := by
      rw [RandDTree.maxDepth_le_iff]
      intro t ht
      change t ∈ (distS.map treeS).support at ht
      rw [PMF.support_map] at ht
      rcases ht with ⟨s, _, rfl⟩
      exact htreeS_depth s
    have hcorr : A_tree.ComputesRelWithError (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) := by
      intro z
      let R : (Fin 2 × Fin m → Bool) → Bool → Prop := fun w o ↦ o = tribesOuter m w
      have hsucc : 1 - A_tree.errorProb R z =
          ∑ s : Fin (N + 1),
            if (treeS s).eval z = tribesOuter m z then (distFun s).toReal else 0 := by
        rw [randDTree_successProb_eq_tsum A_tree R z]
        have hts : (∑' t : DTree (Fin 2 × Fin m) Bool Bool,
            if t.eval z = tribesOuter m z then ((distS.map treeS) t).toReal else 0) =
            ∑ s : Fin (N + 1),
              if (treeS s).eval z = tribesOuter m z then (distS s).toReal else 0 := by
          have hfin : (∑' t : DTree (Fin 2 × Fin m) Bool Bool,
              if t.eval z = tribesOuter m z then ((distS.map treeS) t).toReal else 0) =
              ((distS.map treeS).toOuterMeasure {t | t.eval z = tribesOuter m z}).toReal := by
            rw [PMF.toOuterMeasure_apply,
              ENNReal.tsum_toReal_eq fun t ↦ ne_of_lt (lt_of_le_of_lt
                (Set.indicator_apply_le fun _ ↦ le_rfl) ((distS.map treeS).apply_lt_top t))]
            refine tsum_congr fun t ↦ ?_
            by_cases h : t.eval z = tribesOuter m z <;> simp [Set.mem_ofPred_eq, h]
          rw [hfin, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
            ENNReal.toReal_sum (fun s _ ↦ ne_of_lt (lt_of_le_of_lt
              (Set.indicator_apply_le fun _ ↦ le_rfl) (distS.apply_lt_top s)))]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases h : (treeS s).eval z = tribesOuter m z <;> simp [h]
        change (∑' t : DTree (Fin 2 × Fin m) Bool Bool,
          if R z (t.eval z) then ((distS.map treeS) t).toReal else 0) = _
        have hR_eq : ∀ t : DTree (Fin 2 × Fin m) Bool Bool,
            R z (t.eval z) ↔ t.eval z = tribesOuter m z :=
          fun _ ↦ Iff.rfl
        simp_rw [hR_eq, hts, distS, PMF.ofFintype_apply]
      have hsucc_ge : 1 / 2 + ε ≤ 1 - A_tree.errorProb R z := by
        rw [hsucc, Fin.sum_univ_succ]
        simp only [treeS, Fin.cases_zero, Fin.cases_succ, distFun, DTree.eval_leaf]
        have h0_toReal : (ENNReal.ofReal p0).toReal = p0 := ENNReal.toReal_ofReal hp0_nonneg
        have h1_toReal : (ENNReal.ofReal p1).toReal = p1 := ENNReal.toReal_ofReal hp1_nonneg
        cases hz : tribesOuter m z
        · have hnone : ∀ i : Fin N, (qt (e i)).eval z = false := fun i ↦ by
            by_contra hne
            have ht := Bool.eq_true_of_not_eq_false hne
            rw [queryTwoLists_eval, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht
            exact Bool.false_ne_true (hz.symm.trans ((tribesOuter_eq_true_iff m z).mpr
              ⟨⟨ht.1.choose, ht.1.choose_spec.2⟩, ⟨ht.2.choose, ht.2.choose_spec.2⟩⟩))
          simp only [Bool.true_eq_false, ↓reduceIte, hnone, h1_toReal, zero_add,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsum1 : (N : ℝ) * p1 = 1 / 2 + ε := by simp only [p1]; field_simp [hN_ne]
          linarith
        · rw [tribesOuter_eq_true_iff] at hz; rcases hz with ⟨⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩⟩
          have hperm_sum : (1 / 2 + ε) * (((k : ℝ) / (m : ℝ)) * ((k : ℝ) / (m : ℝ))) ≤
                ∑ i : Fin N,
                  if (qt (e i)).eval z = true then (ENNReal.ofReal p1).toReal else 0 := by
            rw [h1_toReal, Equiv.sum_comp e fun p ↦ if (qt p).eval z = true then p1 else 0]
            have hsub : ∑ p : P, (if j₀ ∈ firstK p.1 k hk_le_m ∧ j₁ ∈ firstK p.2 k hk_le_m
                  then p1 else 0) ≤
                ∑ p : P, if (qt p).eval z = true then p1 else 0 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              split_ifs with hmem hev hev
              · exact le_rfl
              · exfalso; apply hev
                rw [queryTwoLists_eval, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                exact ⟨⟨j₀, hmem.1, hj₀⟩, ⟨j₁, hmem.2, hj₁⟩⟩
              · exact hp1_nonneg
              · exact le_rfl
            have hcount :
                (∑ p : P,
                    if j₀ ∈ firstK p.1 k hk_le_m ∧ j₁ ∈ firstK p.2 k hk_le_m then p1 else 0) =
                  (1 / 2 + ε) * (((k : ℝ) / (m : ℝ)) * ((k : ℝ) / (m : ℝ))) := by
              rw [Fintype.sum_prod_type]
              have hsplit : ∀ σ₀ σ₁ : Equiv.Perm (Fin m),
                  (if j₀ ∈ firstK σ₀ k hk_le_m ∧ j₁ ∈ firstK σ₁ k hk_le_m then p1 else 0) =
                    (if j₀ ∈ firstK σ₀ k hk_le_m then (1 : ℝ) else 0) *
                      (if j₁ ∈ firstK σ₁ k hk_le_m then (1 : ℝ) else 0) * p1 := fun σ₀ σ₁ ↦ by
                by_cases h0 : j₀ ∈ firstK σ₀ k hk_le_m <;>
                  by_cases h1 : j₁ ∈ firstK σ₁ k hk_le_m <;> simp [h0, h1]
              simp_rw [hsplit, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
                Finset.sum_boole]
              have hM : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
              have hNsq : (N : ℝ) = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
                  (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
                simp [N, P, Fintype.card_prod, Nat.cast_mul]
              simp only [p1]; rw [hNsq]
              calc ↑(Finset.univ.filter fun σ₀ ↦ j₀ ∈ firstK σ₀ k hk_le_m).card *
                    ↑(Finset.univ.filter fun σ₁ ↦ j₁ ∈ firstK σ₁ k hk_le_m).card *
                      ((1 / 2 + ε) / ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
                        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)))
                  = (1 / 2 + ε) *
                      ((↑(Finset.univ.filter fun σ₀ ↦ j₀ ∈ firstK σ₀ k hk_le_m).card /
                        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) *
                       (↑(Finset.univ.filter fun σ₁ ↦ j₁ ∈ firstK σ₁ k hk_le_m).card /
                        (Fintype.card (Equiv.Perm (Fin m)) : ℝ))) := by field_simp [hM]
                _ = (1 / 2 + ε) * (((k : ℝ) / (m : ℝ)) * ((k : ℝ) / (m : ℝ))) := by
                    rw [card_perm_mem_firstK hm_pos hk_le_m j₀,
                      card_perm_mem_firstK hm_pos hk_le_m j₁]
            exact hcount.symm.le.trans hsub
          have hkm : 2 * Real.sqrt ε ≤ (k : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos_r).mpr hk_lower
          have hsq : 4 * ε ≤ ((k : ℝ) / (m : ℝ)) * ((k : ℝ) / (m : ℝ)) := by
            have hsq' := mul_self_le_mul_self (by positivity : 0 ≤ 2 * Real.sqrt ε) hkm
            have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
            nlinarith
          have hmain : (1 / 2 - ε) + (1 / 2 + ε) * (4 * ε) ≤
              (1 / 2 - ε) + (1 / 2 + ε) * (((k : ℝ) / (m : ℝ)) * ((k : ℝ) / (m : ℝ))) := by gcongr
          simp only [↓reduceIte, h0_toReal]
          calc 1 / 2 + ε ≤ 1 / 2 + ε + 4 * (ε * ε) := by linarith [mul_self_nonneg ε]
            _ = (1 / 2 - ε) + (1 / 2 + ε) * (4 * ε) := by ring
            _ ≤ (1 / 2 - ε) + (1 / 2 + ε) * (((k : ℝ) / (m : ℝ)) * ((k : ℝ) / (m : ℝ))) := hmain
            _ ≤ p0 + ∑ i : Fin N, if (qt (e i)).eval z = true then
                  (ENNReal.ofReal p1).toReal else 0 := by dsimp only [p0]; linarith [hperm_sum]
      linarith
    have hcast :
        (RandDTree.relQueryComplexity (1 / 2 - ε) (fun z o ↦ o = tribesOuter m z) : ℝ) ≤
          2 * (k : ℝ) := by
      exact_mod_cast (RandDTree.relQueryComplexity_le_of_computesRelWithError hcorr).trans hdepth
    linarith

/-! ### Decision-Tree Simulation over $\mathrm{AND}_2$ and $\mathrm{TRIBES}_{2, m}$ Upper Bound -/

/-- Simulate a deterministic decision tree `t : DTree I Bool Bool` by a two-party communication
protocol where each query `i` is answered by Alice sending `x i` and Bob (if needed) sending `y i`,
evaluating `t` on `fun i ↦ x i && y i` (§1.2). -/
@[expose]
def simulateDTreeAnd2 {I : Type*} : DTree I Bool Bool → CommTree (I → Bool) (I → Bool) Bool
  | .leaf b => .leaf b
  | .node i k =>
    .alice (fun x ↦ x i)
      (simulateDTreeAnd2 (k false))
      (.bob (fun y ↦ y i) (simulateDTreeAnd2 (k false)) (simulateDTreeAnd2 (k true)))

@[simp]
lemma simulateDTreeAnd2_leaf {I : Type*} (b : Bool) :
    simulateDTreeAnd2 (.leaf b : DTree I Bool Bool) = .leaf b := rfl

lemma simulateDTreeAnd2_depth {I : Type*} (t : DTree I Bool Bool) :
    (simulateDTreeAnd2 t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf b => simp
  | node i k ih =>
    simp only [simulateDTreeAnd2, CommTree.depth_alice, CommTree.depth_bob, DTree.depth_node]
    have h0 := (ih false).trans (Nat.mul_le_mul_left 2
      (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ false)))
    have h1 := (ih true).trans (Nat.mul_le_mul_left 2
      (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ true)))
    omega

@[simp]
lemma simulateDTreeAnd2_reachLabel {I : Type*} (t : DTree I Bool Bool) (x y : I → Bool) :
    (simulateDTreeAnd2 t).reachLabel x y = t.eval (fun i ↦ x i && y i) := by
  induction t with
  | leaf b => simp
  | node i k ih =>
    simp only [simulateDTreeAnd2, CommTree.reachLabel_alice, CommTree.reachLabel_bob,
      DTree.eval_node]
    cases hx : x i <;> cases hy : y i <;> simp [ih]

/-- Lift a canonical `QueryComplexity.RandDTree` on `Fin 2 × Fin m` (via `BoundedDTree`)
to a two-party randomized communication protocol for `Fin 2 → Fin m → Bool`. -/
def simulateRandDTreeTribes (m : ℕ) (A_tree : RandDTree (Fin 2 × Fin m) Bool Bool) :
    RandCommProtocol (Fin 2 → Fin m → Bool) (Fin 2 → Fin m → Bool) Bool :=
  let d := A_tree.maxDepth
  let B := BoundedDTree (Fin 2 × Fin m) Bool Bool d
  let toBdd : DTree (Fin 2 × Fin m) Bool Bool → B :=
    fun t ↦ if h : t.depth ≤ d then t.toBoundedDTree d h else .leaf false
  let μ : PMF B := A_tree.dist.map toBdd
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  { nPub := Fintype.card B
    nPub_pos := Fintype.card_pos
    pubDist := μ.map e.symm
    nAlice := 1
    nAlice_pos := Nat.one_pos
    aliceDist := PMF.pure 0
    nBob := 1
    nBob_pos := Nat.one_pos
    bobDist := PMF.pure 0
    tree := fun r ↦ (simulateDTreeAnd2 (e r).toDTree).restrict
      (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)
      (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1) }

lemma simulateRandDTreeTribes_worstCaseCost (m : ℕ)
    (A_tree : RandDTree (Fin 2 × Fin m) Bool Bool) :
    (simulateRandDTreeTribes m A_tree).worstCaseCost ≤ 2 * A_tree.maxDepth := by
  rw [RandCommProtocol.worstCaseCost_le_iff]; intro r
  dsimp only [simulateRandDTreeTribes]
  rw [CommTree.depth_restrict]
  exact (simulateDTreeAnd2_depth _).trans
    (Nat.mul_le_mul_left 2 (BoundedDTree.depth_toDTree_le _))

lemma simulateRandDTreeTribes_outputProb (m : ℕ)
    (A_tree : RandDTree (Fin 2 × Fin m) Bool Bool)
    (x y : Fin 2 → Fin m → Bool) (b : Bool) :
    (simulateRandDTreeTribes m A_tree).outputProb x y b =
      ∑' t : DTree (Fin 2 × Fin m) Bool Bool,
        if t.eval (fun p ↦ x p.1 p.2 && y p.1 p.2) = b then (A_tree.dist t).toReal else 0 := by
  let d := A_tree.maxDepth
  let B := BoundedDTree (Fin 2 × Fin m) Bool Bool d
  let toBdd : DTree (Fin 2 × Fin m) Bool Bool → B :=
    fun t ↦ if h : t.depth ≤ d then t.toBoundedDTree d h else .leaf false
  let μ : PMF B := A_tree.dist.map toBdd
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let z : Fin 2 × Fin m → Bool := fun p ↦ x p.1 p.2 && y p.1 p.2
  have hz_eq : (fun p : Fin 2 × Fin m ↦ Function.uncurry x p && Function.uncurry y p) = z := by
    ext ⟨i, j⟩; rfl
  rw [RandCommProtocol.outputProb_eq_sum]
  have hsum_B :
      (∑ r : Fin (Fintype.card B), ∑ rA : Fin 1, ∑ rB : Fin 1,
        if ((simulateDTreeAnd2 (e r).toDTree).restrict
            (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)
            (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)).reachLabel
            (x, rA) (y, rB) = b then
          ((μ.map e.symm) r).toReal * ((PMF.pure 0) rA).toReal * ((PMF.pure 0) rB).toReal
        else 0) =
      ∑ t : B, if t.toDTree.eval z = b then (μ t).toReal else 0 := by
    have hr_simp : ∀ r : Fin (Fintype.card B),
        (∑ rA : Fin 1, ∑ rB : Fin 1,
          if ((simulateDTreeAnd2 (e r).toDTree).restrict
              (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)
              (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)).reachLabel
              (x, rA) (y, rB) = b then
            ((μ.map e.symm) r).toReal * ((PMF.pure 0) rA).toReal * ((PMF.pure 0) rB).toReal
          else 0) =
        if (e r).toDTree.eval z = b then (μ (e r)).toReal else 0 := fun r ↦ by
      have hmap_apply : (μ.map e.symm) r = μ (e r) := by
        rw [PMF.map_apply, tsum_eq_single (e r)]
        · simp
        · intro b' hb'
          have hne : r ≠ e.symm b' := fun h ↦ hb' (by subst h; simp)
          simp [hne]
      simp only [Fin.sum_univ_one, CommTree.reachLabel_restrict, simulateDTreeAnd2_reachLabel,
        PMF.pure_apply_self, ENNReal.toReal_one, mul_one, hz_eq, hmap_apply]
    simp_rw [hr_simp]
    exact Equiv.sum_comp e fun t : B ↦ if t.toDTree.eval z = b then (μ t).toReal else 0
  change (∑ r : Fin (Fintype.card B), ∑ rA : Fin 1, ∑ rB : Fin 1,
      if ((simulateDTreeAnd2 (e r).toDTree).restrict
          (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)
          (fun (p : (Fin 2 → Fin m → Bool) × Fin 1) ↦ Function.uncurry p.1)).reachLabel
          (x, rA) (y, rB) = b then
        ((μ.map e.symm) r).toReal * ((PMF.pure 0) rA).toReal * ((PMF.pure 0) rB).toReal
      else 0) =
      ∑' t : DTree (Fin 2 × Fin m) Bool Bool, if t.eval z = b then (A_tree.dist t).toReal else 0
  rw [hsum_B]
  have houter_B : (∑ t : B, if t.toDTree.eval z = b then (μ t).toReal else 0) =
      (μ.toOuterMeasure {t : B | t.toDTree.eval z = b}).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun t _ ↦ ne_of_lt (lt_of_le_of_lt
        (Set.indicator_apply_le fun _ ↦ le_rfl) (μ.apply_lt_top t)))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : t.toDTree.eval z = b <;> simp [Set.mem_ofPred_eq, h]
  have houter_eq : μ.toOuterMeasure {t : B | t.toDTree.eval z = b} =
      A_tree.dist.toOuterMeasure {t : DTree (Fin 2 × Fin m) Bool Bool | t.eval z = b} := by
    dsimp only [μ]
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    congr 1; ext t
    by_cases ht : t ∈ A_tree.dist.support
    · have hd : t.depth ≤ d := (RandDTree.maxDepth_le_iff A_tree).mp le_rfl t ht
      have htb : (toBdd t).toDTree = t := by
        dsimp only [toBdd]; split_ifs; exact t.toDTree_toBoundedDTree d hd
      by_cases hte : t.eval z = b <;> simp [htb, hte]
    · have h0 : A_tree.dist t = 0 := by rwa [PMF.mem_support_iff, not_not] at ht
      simp [Set.indicator_apply, h0]
  rw [houter_B, houter_eq, PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun t ↦ ne_of_lt (lt_of_le_of_lt
      (Set.indicator_apply_le fun _ ↦ le_rfl) (A_tree.dist.apply_lt_top t))]
  refine tsum_congr fun t ↦ ?_
  by_cases h : t.eval z = b <;> simp [Set.mem_ofPred_eq, h]

lemma simulateRandDTreeTribes_isCorrect {m : ℕ} {p : ℝ}
    {A_tree : RandDTree (Fin 2 × Fin m) Bool Bool}
    (hA : A_tree.ComputesRelWithError (1 - p) (fun z o ↦ o = tribesOuter m z)) :
    (simulateRandDTreeTribes m A_tree).IsCorrect p (tribes 2 m) := by
  rw [RandCommProtocol.isCorrect_iff]
  intro ⟨x, y⟩ _
  rw [simulateRandDTreeTribes_outputProb, tribes_eval]
  let z : Fin 2 × Fin m → Bool := fun p ↦ x p.1 p.2 && y p.1 p.2
  have heq : (tribesOuter m z) =
      decide (∀ i : Fin 2, ∃ j : Fin m, x i j = true ∧ y i j = true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [z, tribesOuter_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_two]
  rw [← heq]
  have hsucc := randDTree_successProb_eq_tsum A_tree (fun z o ↦ o = tribesOuter m z) z
  have hts_eq : (∑' t : DTree (Fin 2 × Fin m) Bool Bool,
      if t.eval z = tribesOuter m z then (A_tree.dist t).toReal else 0) =
      1 - A_tree.errorProb (fun z o ↦ o = tribesOuter m z) z := hsucc.symm
  rw [hts_eq]
  linarith [hA z]

/-- Communication complexity of $\mathrm{TRIBES}_{2, m}$ at correctness `1 - δ` is at most
twice the `δ`-error query complexity of $\mathrm{AND}_2 \circ \mathrm{OR}_m^2$. -/
theorem randCC_tribes_two_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    randCC (1 - δ) (tribes 2 m) ≤
      2 * RandDTree.relQueryComplexity δ (fun z o ↦ o = tribesOuter m z) := by
  have hex : ∃ A_tree : RandDTree (Fin 2 × Fin m) Bool Bool,
      A_tree.ComputesRelWithError δ (fun z o ↦ o = tribesOuter m z) := by
    obtain ⟨T₀, hT₀, _⟩ := DTree.exists_computesRel_of_total
      (R := fun (z : Fin 2 × Fin m → Bool) (o : Bool) ↦ o = tribesOuter m z)
      fun z ↦ ⟨tribesOuter m z, rfl⟩
    exact ⟨RandDTree.ofDTree T₀, RandDTree.computesRelWithError_ofDTree hδ hT₀⟩
  obtain ⟨A₀, hA₀⟩ := hex
  have hne : {d : ℕ | ∃ A_tree : RandDTree (Fin 2 × Fin m) Bool Bool,
      A_tree.ComputesRelWithError δ (fun z o ↦ o = tribesOuter m z) ∧
      A_tree.maxDepth ≤ d}.Nonempty :=
    ⟨A₀.maxDepth, A₀, hA₀, le_rfl⟩
  obtain ⟨A_tree, hA, hd⟩ := Nat.sInf_mem hne
  have hA' : A_tree.ComputesRelWithError (1 - (1 - δ)) (fun z o ↦ o = tribesOuter m z) := by
    simpa [sub_sub_cancel] using hA
  have hcc : randCC (1 - δ) (tribes 2 m) ≤ 2 * A_tree.maxDepth :=
    (randCC_le_of_isCorrect (simulateRandDTreeTribes m A_tree)
      (simulateRandDTreeTribes_isCorrect hA')).trans
      (simulateRandDTreeTribes_worstCaseCost m A_tree)
  exact hcc.trans (Nat.mul_le_mul_left 2 hd)

end Papers.lipics_ccc_2018_9

end
end

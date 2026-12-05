module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01726.Reroot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Amortized Complexity Analysis of `Reroot` (`lem:reroot` and `lem:reroot2`)

This module proves the amortized running-time bounds for Algorithm 1 (`Reroot`) from the
`RerootInv` segment-log invariant (`Reroot.rerootExec_log_spec`), establishing:

- Unified step bounds for arbitrary `ShallowPathDecomp` (`height = d`) and arbitrary `RerootGraph`
  with explicit fault-skip accounting (`rerootExec_steps_le_noFC`, `rerootExec_steps_le_FC`),
  consumed directly by `FaultTolerant` and `DynamicDFS`.
- **Lemma `lem:reroot`** (`main.tex:295-298`): `O(m + n)` space and preprocessing, `O(n log³ n)`
  rerooting without fractional cascading (`lemma_reroot`).
- **Lemma `lem:reroot2`** (`main.tex:322-325`): `O(m + n)` space and preprocessing with
  fractionally cascaded `D`, `O(n d log n)` rerooting for any shallow tree of height `d`
  (`lemma_reroot2`).

## Main definitions

- `Papers.arxiv_1810_01726.totalDisallowed`: total number of disallowed entries in an ancestor
  array `D(u)`.
- `Papers.arxiv_1810_01726.totalDisallowedSum`: sum of `totalDisallowed` over active vertices.
- `Papers.arxiv_1810_01726.rerootFullTree`: concrete DFS rerooting on `G` itself via
  `RerootGraph.ofFullGraph`.

## Main results

- `Papers.arxiv_1810_01726.rerootExec_steps_le_noFC`: general
  `O(n d log² n + D_skip + |E| + |extra|)` step bound without fractional cascading.
- `Papers.arxiv_1810_01726.rerootExec_steps_le_FC`: general
  `O(n d log n + D_skip + |E| + |extra|)` step bound with fractional cascading.
- `Papers.arxiv_1810_01726.lemma_reroot`: **Lemma `lem:reroot`** (`main.tex:295-298`).
- `Papers.arxiv_1810_01726.lemma_reroot2`: **Lemma `lem:reroot2`** (`main.tex:322-325`).

## References

- Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan, *Fault Tolerant and Fully Dynamic DFS in
  Undirected Graphs: Simple Yet Efficient*, arXiv:1810.01726 (2018), Section 4.2.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Disjoint-Interval Counting and Disallowed-Entry Accounting -/

section CombinatorialBounds

/-- Total number of disallowed entries in `Du`. -/
@[expose] def totalDisallowed (Du : Array ℕ) (isAllowed : ℕ → Bool) : ℕ :=
  (Du.toList.filter (fun d ↦ !isAllowed d)).length

theorem totalDisallowed_eq_length (Du : Array ℕ) (isAllowed : ℕ → Bool) :
    totalDisallowed Du isAllowed = (Du.toList.filter (fun d ↦ !isAllowed d)).length :=
  rfl

/-- Sum of `totalDisallowed` over all vertices in `active`. -/
@[expose] noncomputable def totalDisallowedSum {V : Type*} [Fintype V]
    {G T : SimpleGraph V} {r : V} (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (active : Finset V) (isAllowed : ℕ → ℕ → Bool) : ℕ :=
  ∑ u ∈ active, totalDisallowed (ancestorDfnArray G hDFS hld u) (isAllowed (hld.dfnVal u))

theorem totalDisallowedSum_eq_sum {V : Type*} [Fintype V]
    {G T : SimpleGraph V} {r : V} (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (active : Finset V) (isAllowed : ℕ → ℕ → Bool) :
    totalDisallowedSum hDFS hld active isAllowed =
      ∑ u ∈ active, totalDisallowed (ancestorDfnArray G hDFS hld u) (isAllowed (hld.dfnVal u)) :=
  rfl

/-- For pairwise-disjoint closed intervals `ivs`, any point `x` belongs to at most one interval. -/
private lemma sum_mem_interval_le_one (x : ℕ) (ivs : List (ℕ × ℕ))
    (hpw : ivs.Pairwise (fun a b ↦ a.2 < b.1 ∨ b.2 < a.1)) :
    (ivs.map (fun iv ↦ if iv.1 ≤ x ∧ x ≤ iv.2 then 1 else 0)).sum ≤ 1 := by
  induction ivs with
  | nil => simp
  | cons iv rest ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.sum_cons]
    by_cases hx : iv.1 ≤ x ∧ x ≤ iv.2
    · simp only [hx, and_self, ↓reduceIte]
      have hzero : (rest.map (fun iv' ↦ if iv'.1 ≤ x ∧ x ≤ iv'.2 then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro k hk
        obtain ⟨iv', hiv', rfl⟩ := List.mem_map.mp hk
        have hdisj := hpw.1 iv' hiv'
        have hnot : ¬ (iv'.1 ≤ x ∧ x ≤ iv'.2) := by omega
        simp [hnot]
      omega
    · simp only [hx, ↓reduceIte, zero_add]
      exact ih hpw.2

/-- Summing `disallowedInRange` over pairwise-disjoint intervals `ivs` never exceeds
`totalDisallowed`. -/
theorem sum_disallowedInRange_le_of_pairwise (Du : Array ℕ) (isAllowed : ℕ → Bool)
    (ivs : List (ℕ × ℕ)) (hpw : ivs.Pairwise (fun a b ↦ a.2 < b.1 ∨ b.2 < a.1)) :
    (ivs.map (fun iv ↦ disallowedInRange Du isAllowed iv.1 iv.2)).sum ≤
      totalDisallowed Du isAllowed := by
  simp_rw [disallowedInRange_eq_length]
  unfold totalDisallowed
  suffices h : ∀ (l : List ℕ),
      (ivs.map (fun iv ↦
        (l.filter (fun d ↦ decide (iv.1 ≤ d ∧ d ≤ iv.2) && !isAllowed d)).length)).sum ≤
      (l.filter (fun d ↦ !isAllowed d)).length from h Du.toList
  intro l
  induction l with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    have h0 : (ivs.map (fun _ ↦ 0)).sum = 0 := by simp
    exact le_of_eq h0
  | cons x xs ih =>
    have hsplit : ∀ (iv : ℕ × ℕ),
        ((x :: xs).filter (fun d ↦ decide (iv.1 ≤ d ∧ d ≤ iv.2) && !isAllowed d)).length =
        (if (iv.1 ≤ x ∧ x ≤ iv.2) ∧ isAllowed x = false then 1 else 0) +
        (xs.filter (fun d ↦ decide (iv.1 ≤ d ∧ d ≤ iv.2) && !isAllowed d)).length := by
      intro iv
      rw [List.filter_cons]
      by_cases h1 : iv.1 ≤ x ∧ x ≤ iv.2 <;> cases h2 : isAllowed x <;> simp [h1, Nat.add_comm]
    have hsum_add : ∀ (l' : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ),
        (l'.map (fun iv ↦ f iv + g iv)).sum = (l'.map f).sum + (l'.map g).sum := by
      intro l' f g
      induction l' with
      | nil => simp
      | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; omega
    have hmap_eq : ivs.map (fun iv ↦
        ((x :: xs).filter (fun d ↦ decide (iv.1 ≤ d ∧ d ≤ iv.2) && !isAllowed d)).length) =
        ivs.map (fun iv ↦
          (if (iv.1 ≤ x ∧ x ≤ iv.2) ∧ isAllowed x = false then 1 else 0) +
          (xs.filter (fun d ↦ decide (iv.1 ≤ d ∧ d ≤ iv.2) && !isAllowed d)).length) :=
      List.map_congr_left (fun iv _ ↦ hsplit iv)
    rw [hmap_eq, hsum_add, List.filter_cons]
    cases hx : isAllowed x with
    | true =>
      have hz : (ivs.map (fun iv ↦
          if (iv.1 ≤ x ∧ x ≤ iv.2) ∧ isAllowed x = false then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro k hk
        obtain ⟨iv, _, rfl⟩ := List.mem_map.mp hk
        simp [hx]
      simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz ⊢
      omega
    | false =>
      have h1 : (ivs.map (fun iv ↦
          if (iv.1 ≤ x ∧ x ≤ iv.2) ∧ isAllowed x = false then 1 else 0)).sum ≤ 1 := by
        have hm : ivs.map (fun iv ↦
            if (iv.1 ≤ x ∧ x ≤ iv.2) ∧ isAllowed x = false then 1 else 0) =
            ivs.map (fun iv ↦ if iv.1 ≤ x ∧ x ≤ iv.2 then 1 else 0) := by
          apply List.map_congr_left
          intro iv _
          simp [hx]
        rw [hm]
        exact sum_mem_interval_le_one x ivs hpw
      simp only [hx, Bool.not_false, ↓reduceIte, List.length_cons] at h1 ⊢
      omega

/-- Sum of lengths of pairwise-disjoint closed intervals inside `[0, n - 1]` is at most `n`. -/
private lemma sum_disjoint_intervals_le (n : ℕ) (ivs : List (ℕ × ℕ))
    (hbounds : ∀ iv ∈ ivs, iv.1 ≤ iv.2 ∧ iv.2 < n)
    (hpw : ivs.Pairwise (fun a b ↦ a.2 < b.1 ∨ b.2 < a.1)) :
    (ivs.map (fun iv ↦ iv.2 - iv.1 + 1)).sum ≤ n := by
  have h1 : ∀ iv ∈ ivs, iv.2 - iv.1 + 1 =
      ∑ x ∈ Finset.range n, if iv.1 ≤ x ∧ x ≤ iv.2 then 1 else 0 := by
    intro iv hiv
    have ⟨h12, h2n⟩ := hbounds iv hiv
    have hfilt : (Finset.range n).filter (fun x ↦ iv.1 ≤ x ∧ x ≤ iv.2) =
        Finset.Icc iv.1 iv.2 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc]
    omega
  have hmap : ivs.map (fun iv ↦ iv.2 - iv.1 + 1) =
      ivs.map (fun iv ↦ ∑ x ∈ Finset.range n, if iv.1 ≤ x ∧ x ≤ iv.2 then 1 else 0) :=
    List.map_congr_left h1
  rw [hmap]
  have hswap : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ → ℕ),
      (l.map (fun iv ↦ ∑ x ∈ Finset.range n, f iv x)).sum =
      ∑ x ∈ Finset.range n, (l.map (fun iv ↦ f iv x)).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons, iht, Finset.sum_add_distrib]
  rw [hswap]
  calc ∑ x ∈ Finset.range n, (ivs.map (fun iv ↦ if iv.1 ≤ x ∧ x ≤ iv.2 then 1 else 0)).sum
      ≤ ∑ _x ∈ Finset.range n, 1 := Finset.sum_le_sum (fun x _ ↦ sum_mem_interval_le_one x ivs hpw)
    _ = n := by simp

/-- Partitioning a list `l` by key `key : α → ℕ`: its length equals the sum of fiber lengths over
`(l.map key).toFinset`. -/
private lemma list_length_eq_sum_filter_fiber {α : Type*} (l : List α) (key : α → ℕ) :
    l.length = ∑ k ∈ (l.map key).toFinset, (l.filter (fun x ↦ decide (key x = k))).length := by
  classical
  have haux : ∀ (S : Finset ℕ), (∀ x ∈ l, key x ∈ S) →
      l.length = ∑ k ∈ S, (l.filter (fun x ↦ decide (key x = k))).length := by
    intro S hS
    induction l with
    | nil => simp
    | cons a t ih =>
      have haS : key a ∈ S := hS a (by simp)
      have iht := ih (fun x hx ↦ hS x (List.mem_cons_of_mem a hx))
      rw [List.length_cons, iht]
      have hterm : ∀ k ∈ S,
          ((a :: t).filter (fun x ↦ decide (key x = k))).length =
          (if key a = k then 1 else 0) + (t.filter (fun x ↦ decide (key x = k))).length := by
        intro k _
        rw [List.filter_cons]
        by_cases hka : key a = k
        · simp [hka]; omega
        · simp [hka]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : (∑ k ∈ S, if key a = k then 1 else 0) = 1 := by
        simp [haS]
      omega
  exact haux (l.map key).toFinset (fun x hx ↦ List.mem_toFinset.mpr (List.mem_map_of_mem hx))

/-- For any simple graph `G` on `V` (`n = Fintype.card V`),
`Nat.log 2 (2 * m) ≤ 2 * Nat.log 2 n + 1`. -/
theorem natLog2_two_mul_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.log 2 (2 * G.edgeFinset.card) ≤ 2 * Nat.log 2 (Fintype.card V) + 1 := by
  have hm : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
    have hdeg := G.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
      Finset.sum_le_sum (fun v _ ↦ le_of_lt (G.degree_lt_card_verts v))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  by_cases hn : Fintype.card V = 0
  · have h0 : 2 * G.edgeFinset.card = 0 := by rw [hn] at hm; omega
    simp [h0]
  · have hlt : Fintype.card V < 2 ^ (Nat.log 2 (Fintype.card V) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have hsq : Fintype.card V * Fintype.card V <
        2 ^ (2 * Nat.log 2 (Fintype.card V) + 2) := by
      have hpow : 2 ^ (2 * Nat.log 2 (Fintype.card V) + 2) =
          2 ^ (Nat.log 2 (Fintype.card V) + 1) * 2 ^ (Nat.log 2 (Fintype.card V) + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact Nat.mul_lt_mul'' hlt hlt
    have h2m_lt : 2 * G.edgeFinset.card < 2 ^ ((2 * Nat.log 2 (Fintype.card V) + 1) + 1) := by
      have hexp : (2 * Nat.log 2 (Fintype.card V) + 1) + 1 = 2 * Nat.log 2 (Fintype.card V) + 2 :=
        by omega
      rw [hexp]
      omega
    by_cases h2m0 : 2 * G.edgeFinset.card = 0
    · simp [h2m0]
    · have hlog := Nat.log_lt_of_lt_pow h2m0 h2m_lt
      omega

end CombinatorialBounds

/-! ### Segment-Log Sum Bounds from `RerootInv` -/

section SegLogBounds

variable {V E : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}

/-- Total path steps across all logged segments is at most `Fintype.card V`. -/
private lemma sum_pathSteps_le_card {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    {spd : ShallowPathDecomp hDFS hld active isAllowed}
    {rg : RerootGraph hDFS hld active isAllowed E}
    {useFC : Bool} {fc : FractionalCascading ℕ (Fintype.card V)}
    {r' : {v : V // v ∈ active} ⊕ E} {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hinv : RerootInv spd rg useFC fc r' st) :
    (st.segLog.map (·.pathSteps)).sum ≤ Fintype.card V := by
  have hmap : st.segLog.map (·.pathSteps) =
      (st.segLog.map (fun rec ↦ (rec.lo, rec.hi))).map (fun iv ↦ iv.2 - iv.1 + 1) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro rec hrec
    obtain ⟨_, _, _, _, hps, _, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
    exact hps
  rw [hmap]
  apply sum_disjoint_intervals_le (Fintype.card V)
  · intro iv hiv
    obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hiv
    obtain ⟨hnd, _, hhi_nd, hlo_hi, _, _, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
    exact ⟨hlo_hi, lt_of_le_of_lt hhi_nd (spd.hi_lt rec.node hnd)⟩
  · exact List.pairwise_map.mpr hinv.2.2.2.2.2.2.1

/-- Number of logged segments is at most `Fintype.card V`. -/
private lemma segLog_length_le_card {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    {spd : ShallowPathDecomp hDFS hld active isAllowed}
    {rg : RerootGraph hDFS hld active isAllowed E}
    {useFC : Bool} {fc : FractionalCascading ℕ (Fintype.card V)}
    {r' : {v : V // v ∈ active} ⊕ E} {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hinv : RerootInv spd rg useFC fc r' st) :
    st.segLog.length ≤ Fintype.card V := by
  have h1 : st.segLog.length ≤ (st.segLog.map (·.pathSteps)).sum := by
    have hge1 : ∀ rec ∈ st.segLog, 1 ≤ rec.pathSteps := by
      intro rec hrec
      obtain ⟨_, _, _, _, hps, _, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
      omega
    have hgo : ∀ (l : List SegRecord), (∀ rec ∈ l, 1 ≤ rec.pathSteps) →
        l.length ≤ (l.map (·.pathSteps)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro h
        have ha := h a (by simp)
        have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact hgo st.segLog hge1
  exact le_trans h1 (sum_pathSteps_le_card hinv)

/-- Double-counting bound on total descendant-query widths across all segments (`main.tex:290-292`):
`∑ rec ∈ segLog, (lastDfn(lo) + 1 - (hi + 1)) ≤ n * spd.height * (Nat.log 2 n + 1)`. -/
private lemma sum_descLen_le {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    {spd : ShallowPathDecomp hDFS hld active isAllowed}
    {rg : RerootGraph hDFS hld active isAllowed E}
    {useFC : Bool} {fc : FractionalCascading ℕ (Fintype.card V)}
    {r' : {v : V // v ∈ active} ⊕ E} {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hinv : RerootInv spd rg useFC fc r' st) :
    (st.segLog.map (fun rec ↦
      if hlo : rec.lo < Fintype.card V then
        hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)
      else 0)).sum ≤
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1) := by
  classical
  let hit (rec : SegRecord) (u : Fin (Fintype.card V)) : Bool :=
    if hlo : rec.lo < Fintype.card V then
      decide (rec.hi + 1 ≤ u.val ∧ u.val ≤ hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩))
    else false
  have hrec_eq : ∀ rec ∈ st.segLog,
      (if hlo : rec.lo < Fintype.card V then
        hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)
      else 0) = ∑ u : Fin (Fintype.card V), if hit rec u then 1 else 0 := by
    intro rec hrec
    obtain ⟨hnd, _, hhi_nd, hlo_hi, _, _, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
    have hlo_lt : rec.lo < Fintype.card V :=
      lt_of_le_of_lt (le_trans hlo_hi hhi_nd) (spd.hi_lt rec.node hnd)
    simp only [hlo_lt, ↓reduceDIte, hit]
    have hlast_lt : hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) < Fintype.card V :=
      hld.lastDfn_lt_card _
    have hsum_range : (∑ u : Fin (Fintype.card V),
        if decide (rec.hi + 1 ≤ u.val ∧ u.val ≤ hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩)) =
          true then 1 else 0) =
        ∑ d ∈ Finset.range (Fintype.card V),
          if rec.hi + 1 ≤ d ∧ d ≤ hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) then 1 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun d ↦
        if rec.hi + 1 ≤ d ∧ d ≤ hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) then 1 else 0)]
      apply Finset.sum_congr rfl
      intro u _
      simp
    rw [hsum_range, Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range (Fintype.card V)).filter
        (fun d ↦ rec.hi + 1 ≤ d ∧ d ≤ hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩)) =
        Finset.Icc (rec.hi + 1) (hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    rw [hfilt, Nat.card_Icc]
  rw [List.map_congr_left hrec_eq]
  have hswap : ∀ (l : List SegRecord),
      (l.map (fun rec ↦ ∑ u : Fin (Fintype.card V), if hit rec u then 1 else 0)).sum =
      ∑ u : Fin (Fintype.card V), (l.filter (fun rec ↦ hit rec u)).length := by
    intro l
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons, iht, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [List.filter_cons]
      cases hit a u <;> simp [Nat.add_comm]
  rw [hswap]
  have hu_bound : ∀ u : Fin (Fintype.card V),
      (st.segLog.filter (fun rec ↦ hit rec u)).length ≤
      spd.height * (Nat.log 2 (Fintype.card V) + 1) := by
    intro u
    set Lu := st.segLog.filter (fun rec ↦ hit rec u)
    rw [list_length_eq_sum_filter_fiber Lu (·.node)]
    set Su := (Lu.map (·.node)).toFinset
    have hSu_card : Su.card ≤ spd.height := by
      apply spd.ancestors_card_le (hld.vertexOfDfn u) Su
      intro ν hνS
      rw [List.mem_toFinset, List.mem_map] at hνS
      obtain ⟨rec, hrecLu, rfl⟩ := hνS
      rw [List.mem_filter] at hrecLu
      obtain ⟨hrecLog, hhit⟩ := hrecLu
      obtain ⟨hnd, hlo_nd, hhi_nd, hlo_hi, _, _, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrecLog
      have hlo_lt : rec.lo < Fintype.card V :=
        lt_of_le_of_lt (le_trans hlo_hi hhi_nd) (spd.hi_lt rec.node hnd)
      have hν_lt : rec.node < Fintype.card V := spd.nodes_lt rec.node hnd
      simp only [hit, hlo_lt, ↓reduceDIte, decide_eq_true_eq] at hhit
      have hanc1 : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨rec.node, hν_lt⟩)
          (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) :=
        (spd.isAncestor_of_le_in_node hnd le_rfl hlo_nd (le_trans hlo_hi hhi_nd)).1
      have hanc2 : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩)
          (hld.vertexOfDfn u) := by
        rw [hld.dfn_subtree_iff, hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]
        dsimp only
        exact ⟨by omega, hhit.2⟩
      exact ⟨hnd, hν_lt, hDFS.isTree.isAncestor_trans hanc1 hanc2⟩
    have hfiber : ∀ ν ∈ Su,
        (Lu.filter (fun rec ↦ decide (rec.node = ν))).length ≤
          Nat.log 2 (Fintype.card V) + 1 := by
      intro ν hνS
      rw [List.mem_toFinset, List.mem_map] at hνS
      obtain ⟨rec0, hrec0, rfl⟩ := hνS
      obtain ⟨hnd, _, _, _, _, _, _, _, _, _⟩ :=
        hinv.2.2.2.2.2.1 rec0 (List.mem_filter.mp hrec0).1
      have hle_all : (Lu.filter (fun rec ↦ decide (rec.node = rec0.node))).length ≤
          (st.segLog.filter (fun rec ↦ decide (rec.node = rec0.node))).length := by
        have hgo : ∀ (l : List SegRecord) (p q : SegRecord → Bool),
            ((l.filter p).filter q).length ≤ (l.filter q).length := by
          intro l p q
          induction l with
          | nil => simp
          | cons a t ih =>
            rw [List.filter_cons, List.filter_cons]
            cases hp : p a <;> cases hq : q a
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [List.filter_cons, hq, ↓reduceIte, List.length_cons]; omega
        exact hgo st.segLog _ _
      have hnv := hinv.2.2.2.2.2.2.2 rec0.node hnd
      have h5 := hinv.2.2.2.2.1 rec0.node hnd
      dsimp only at h5
      have hlog_le : Nat.log 2 (spd.hiDfn rec0.node - rec0.node + 1) ≤
          Nat.log 2 (Fintype.card V) := by
        have hhi_lt := spd.hi_lt rec0.node hnd
        exact Nat.log_mono_right (by omega)
      have hvis_le : st.nodeVisits rec0.node ≤
          Nat.log 2 (spd.hiDfn rec0.node - rec0.node + 1) + 1 := by
        cases hrm : st.pathRem rec0.node with
        | none =>
          rw [hrm] at h5
          exact h5.2.2.1 rfl
        | some ab =>
          rw [hrm] at h5
          have := h5.2.2.2 (Nat.zero_lt_succ _)
          omega
      omega
    calc ∑ ν ∈ Su, (Lu.filter (fun rec ↦ decide (rec.node = ν))).length
        ≤ ∑ _ν ∈ Su, (Nat.log 2 (Fintype.card V) + 1) := Finset.sum_le_sum hfiber
      _ = Su.card * (Nat.log 2 (Fintype.card V) + 1) := by simp
      _ ≤ spd.height * (Nat.log 2 (Fintype.card V) + 1) := Nat.mul_le_mul_right _ hSu_card
  calc ∑ u : Fin (Fintype.card V), (st.segLog.filter (fun rec ↦ hit rec u)).length
      ≤ ∑ _u : Fin (Fintype.card V), spd.height * (Nat.log 2 (Fintype.card V) + 1) :=
        Finset.sum_le_sum (fun u _ ↦ hu_bound u)
    _ = Fintype.card V * (spd.height * (Nat.log 2 (Fintype.card V) + 1)) := by simp
    _ = Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1) := by ring

/-- Total ancestor-query disallowed skips across all segments is at most `totalDisallowedSum`. -/
private lemma sum_ancSkips_le {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    {spd : ShallowPathDecomp hDFS hld active isAllowed}
    {rg : RerootGraph hDFS hld active isAllowed E}
    {useFC : Bool} {fc : FractionalCascading ℕ (Fintype.card V)}
    {r' : {v : V // v ∈ active} ⊕ E} {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hinv : RerootInv spd rg useFC fc r' st) :
    (st.segLog.map (fun rec ↦
      ((segDfns rec.lo rec.hi rec.movingDown).map (fun d ↦
        if hd : d < Fintype.card V then
          (rec.ancIntervals.map (fun iv ↦
            disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
        else 0)).sum)).sum ≤
      totalDisallowedSum hDFS hld active isAllowed := by
  classical
  let fDfn (d : ℕ) : ℕ :=
    if hd : d < Fintype.card V then
      if hld.vertexOfDfn ⟨d, hd⟩ ∈ active then
        totalDisallowed (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d)
      else 0
    else 0
  have hrec_le : ∀ rec ∈ st.segLog,
      ((segDfns rec.lo rec.hi rec.movingDown).map (fun d ↦
        if hd : d < Fintype.card V then
          (rec.ancIntervals.map (fun iv ↦
            disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
        else 0)).sum ≤
      ∑ u : Fin (Fintype.card V),
        if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0 := by
    intro rec hrec
    obtain ⟨hnd, hlo_nd, hhi_nd, hlo_hi, _, _, _, _, _, hpw_anc⟩ := hinv.2.2.2.2.2.1 rec hrec
    have hpt : ∀ d ∈ segDfns rec.lo rec.hi rec.movingDown,
        (if hd : d < Fintype.card V then
          (rec.ancIntervals.map (fun iv ↦
            disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
        else 0) ≤ fDfn d := by
      intro d hd_mem
      have ⟨hd1, hd2⟩ := (mem_segDfns_iff hlo_hi rec.movingDown).mp hd_mem
      have hd_lt : d < Fintype.card V :=
        lt_of_le_of_lt (le_trans hd2 hhi_nd) (spd.hi_lt rec.node hnd)
      have hact : hld.vertexOfDfn ⟨d, hd_lt⟩ ∈ active :=
        spd.mem_active_of_in_node rec.node hnd d (le_trans hlo_nd hd1) (le_trans hd2 hhi_nd) hd_lt
      simp only [fDfn, hd_lt, ↓reduceDIte, hact, ↓reduceIte]
      exact sum_disallowedInRange_le_of_pairwise _ _ _ hpw_anc
    have h1 : ((segDfns rec.lo rec.hi rec.movingDown).map (fun d ↦
        if hd : d < Fintype.card V then
          (rec.ancIntervals.map (fun iv ↦
            disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
        else 0)).sum ≤ ((segDfns rec.lo rec.hi rec.movingDown).map fDfn).sum := by
      have hgo : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ d ∈ l, f d ≤ g d) →
          (l.map f).sum ≤ (l.map g).sum := by
        intro l f g
        induction l with
        | nil => intro _; simp
        | cons a t iht =>
          intro h
          have ha := h a (by simp)
          have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
          simp only [List.map_cons, List.sum_cons]
          omega
      exact hgo _ _ _ hpt
    have h2 : ((segDfns rec.lo rec.hi rec.movingDown).map fDfn).sum =
        ∑ u : Fin (Fintype.card V),
          if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0 := by
      rw [← List.sum_toFinset _ (nodup_segDfns rec.lo rec.hi rec.movingDown)]
      rw [Fin.sum_univ_eq_sum_range (fun d ↦ if rec.lo ≤ d ∧ d ≤ rec.hi then fDfn d else 0)]
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [List.mem_toFinset, mem_segDfns_iff hlo_hi rec.movingDown, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro h
        exact ⟨lt_of_le_of_lt (le_trans h.2 hhi_nd) (spd.hi_lt rec.node hnd), h⟩
      · intro h; exact h.2
    omega
  have hsum_le : (st.segLog.map (fun rec ↦
      ((segDfns rec.lo rec.hi rec.movingDown).map (fun d ↦
        if hd : d < Fintype.card V then
          (rec.ancIntervals.map (fun iv ↦
            disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
        else 0)).sum)).sum ≤
      (st.segLog.map (fun rec ↦
        ∑ u : Fin (Fintype.card V),
          if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0)).sum := by
    have hgo : ∀ (l : List SegRecord) (f g : SegRecord → ℕ), (∀ x ∈ l, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := by
      intro l f g
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro h
        have ha := h a (by simp)
        have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hgo st.segLog _ _ hrec_le
  have hswap : ∀ (l : List SegRecord),
      (l.map (fun rec ↦ ∑ u : Fin (Fintype.card V),
        if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0)).sum =
      ∑ u : Fin (Fintype.card V),
        (l.map (fun rec ↦ if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons, iht, Finset.sum_add_distrib]
  have hu_le : ∀ u : Fin (Fintype.card V),
      (st.segLog.map (fun rec ↦
        if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0)).sum ≤ fDfn u.val := by
    intro u
    have hfactor : ∀ (l : List SegRecord),
        (l.map (fun rec ↦ if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0)).sum =
        (l.map (fun rec ↦ if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then 1 else 0)).sum * fDfn u.val := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, iht]
        split_ifs <;> ring
    rw [hfactor]
    have hone : (st.segLog.map (fun rec ↦
        if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then 1 else 0)).sum ≤ 1 := by
      have hm : st.segLog.map (fun rec ↦ if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then 1 else 0) =
          (st.segLog.map (fun rec ↦ (rec.lo, rec.hi))).map
            (fun iv ↦ if iv.1 ≤ u.val ∧ u.val ≤ iv.2 then 1 else 0) := by
        rw [List.map_map]; rfl
      rw [hm]
      exact sum_mem_interval_le_one u.val _ (List.pairwise_map.mpr hinv.2.2.2.2.2.2.1)
    calc _ ≤ 1 * fDfn u.val := Nat.mul_le_mul_right _ hone
      _ = fDfn u.val := one_mul _
  have hfin_eq : (∑ u : Fin (Fintype.card V), fDfn u.val) =
      totalDisallowedSum hDFS hld active isAllowed := by
    unfold totalDisallowedSum
    have hfilt : (Finset.univ.filter (fun v : V ↦ v ∈ active)) = active := by
      ext v; simp
    rw [Fintype.sum_equiv hld.vertexOfDfn (fun i ↦ fDfn i.val)
      (fun v ↦ if v ∈ active then
        totalDisallowed (ancestorDfnArray G hDFS hld v) (isAllowed (hld.dfnVal v)) else 0)]
    · rw [← Finset.sum_filter, hfilt]
    · intro i
      simp only [fDfn, i.isLt, ↓reduceDIte, dfnIndexedD_eq, hld.dfnVal_vertexOfDfn]
  calc _ ≤ ∑ u : Fin (Fintype.card V),
          (st.segLog.map (fun rec ↦
            if rec.lo ≤ u.val ∧ u.val ≤ rec.hi then fDfn u.val else 0)).sum := by
        rw [← hswap]; exact hsum_le
    _ ≤ ∑ u : Fin (Fintype.card V), fDfn u.val := Finset.sum_le_sum (fun u _ ↦ hu_le u)
    _ = totalDisallowedSum hDFS hld active isAllowed := hfin_eq

/-- Per-segment descendant-query disallowed skip count. -/
private noncomputable def segDescSkip (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (isActiveDfn : ℕ → Bool)
    (isAllowed : ℕ → ℕ → Bool) (rec : SegRecord) : ℕ :=
  if hlo : rec.lo < Fintype.card V then
    ∑ j : Fin (hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)),
      if isActiveDfn (rec.hi + 1 + j.val) then
        disallowedInRange
          (dfnIndexedD hDFS hld ⟨rec.hi + 1 + j.val, by
            have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨rec.lo, hlo⟩)
            have := j.isLt; omega⟩)
          (isAllowed (rec.hi + 1 + j.val)) rec.lo rec.hi
      else 0
  else 0

/-- Total descendant-query disallowed skips across all segments is at most `totalDisallowedSum`. -/
private lemma sum_descSkips_le {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    {spd : ShallowPathDecomp hDFS hld active isAllowed}
    {rg : RerootGraph hDFS hld active isAllowed E}
    {useFC : Bool} {fc : FractionalCascading ℕ (Fintype.card V)}
    {r' : {v : V // v ∈ active} ⊕ E} {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hinv : RerootInv spd rg useFC fc r' st) :
    let isActiveDfn : ℕ → Bool := fun d ↦
      if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
    (st.segLog.map (segDescSkip hDFS hld isActiveDfn isAllowed)).sum ≤
      totalDisallowedSum hDFS hld active isAllowed := by
  classical
  intro isActiveDfn
  have hrec_le : ∀ rec ∈ st.segLog,
      segDescSkip hDFS hld isActiveDfn isAllowed rec ≤
      ∑ u : Fin (Fintype.card V),
        if isActiveDfn u.val then
          disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
        else 0 := by
    intro rec _
    unfold segDescSkip
    by_cases hlo : rec.lo < Fintype.card V
    · simp only [hlo, ↓reduceDIte]
      have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨rec.lo, hlo⟩)
      let emb : Fin (hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)) ↪
          Fin (Fintype.card V) :=
        ⟨fun j ↦ ⟨rec.hi + 1 + j.val, by have := j.isLt; omega⟩,
         fun j1 j2 h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      calc _ = ∑ j ∈ Finset.univ.map emb,
              (if isActiveDfn j.val then
                disallowedInRange (dfnIndexedD hDFS hld j) (isAllowed j.val) rec.lo rec.hi
              else 0) := by
            rw [Finset.sum_map]
            rfl
        _ ≤ ∑ u ∈ Finset.univ,
              (if isActiveDfn u.val then
                disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
              else 0) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · simp only [hlo, ↓reduceDIte]
      exact Nat.zero_le _
  have hsum_le : (st.segLog.map (segDescSkip hDFS hld isActiveDfn isAllowed)).sum ≤
      (st.segLog.map (fun rec ↦
        ∑ u : Fin (Fintype.card V),
          if isActiveDfn u.val then
            disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
          else 0)).sum := by
    have hgo : ∀ (l : List SegRecord) (f g : SegRecord → ℕ), (∀ x ∈ l, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := by
      intro l f g
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro h
        have ha := h a (by simp)
        have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hgo st.segLog _ _ hrec_le
  have hswap : ∀ (l : List SegRecord),
      (l.map (fun rec ↦ ∑ u : Fin (Fintype.card V),
        if isActiveDfn u.val then
          disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
        else 0)).sum =
      ∑ u : Fin (Fintype.card V),
        (l.map (fun rec ↦
          if isActiveDfn u.val then
            disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
          else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons, iht, Finset.sum_add_distrib]
  have hu_le : ∀ u : Fin (Fintype.card V),
      (st.segLog.map (fun rec ↦
        if isActiveDfn u.val then
          disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
        else 0)).sum ≤
      if hld.vertexOfDfn u ∈ active then
        totalDisallowed (dfnIndexedD hDFS hld u) (isAllowed u.val)
      else 0 := by
    intro u
    by_cases hua : hld.vertexOfDfn u ∈ active
    · have hact : isActiveDfn u.val = true := by
        simp [isActiveDfn, u.isLt, hua]
      simp only [hua, ↓reduceIte, hact]
      have hm : st.segLog.map (fun rec ↦
          disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi) =
          (st.segLog.map (fun rec ↦ (rec.lo, rec.hi))).map
            (fun iv ↦ disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) iv.1 iv.2) := by
        rw [List.map_map]; rfl
      rw [hm]
      exact sum_disallowedInRange_le_of_pairwise _ _ _
        (List.pairwise_map.mpr hinv.2.2.2.2.2.2.1)
    · have hact : isActiveDfn u.val = false := by
        simp [isActiveDfn, u.isLt, hua]
      simp [hua, hact]
  have hfin_eq : (∑ u : Fin (Fintype.card V),
      if hld.vertexOfDfn u ∈ active then
        totalDisallowed (dfnIndexedD hDFS hld u) (isAllowed u.val)
      else 0) = totalDisallowedSum hDFS hld active isAllowed := by
    unfold totalDisallowedSum
    rw [Fintype.sum_equiv hld.vertexOfDfn _
      (fun v ↦ if v ∈ active then
        totalDisallowed (ancestorDfnArray G hDFS hld v) (isAllowed (hld.dfnVal v)) else 0)]
    · rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (fun v : V ↦ v ∈ active)) = active := by ext v; simp
      rw [hfilt]
    · intro i
      simp only [dfnIndexedD_eq, hld.dfnVal_vertexOfDfn]
  calc _ ≤ ∑ u : Fin (Fintype.card V),
          (st.segLog.map (fun rec ↦
            if isActiveDfn u.val then
              disallowedInRange (dfnIndexedD hDFS hld u) (isAllowed u.val) rec.lo rec.hi
            else 0)).sum := by
        rw [← hswap]; exact hsum_le
    _ ≤ ∑ u : Fin (Fintype.card V),
          (if hld.vertexOfDfn u ∈ active then
            totalDisallowed (dfnIndexedD hDFS hld u) (isAllowed u.val)
          else 0) := Finset.sum_le_sum (fun u _ ↦ hu_le u)
    _ = totalDisallowedSum hDFS hld active isAllowed := hfin_eq

end SegLogBounds

/-! ### Unified Step Bounds for `rerootExec` (`useFC = false` and `useFC = true`) -/

section UnifiedStepBounds

variable {V E : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}

/-- Shared bound on `rec.pathSteps * rec.ancIntervals.length` and `stF.visited` contributions. -/
private lemma sum_pathSteps_mul_ancLen_le {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    {spd : ShallowPathDecomp hDFS hld active isAllowed}
    {rg : RerootGraph hDFS hld active isAllowed E}
    {useFC : Bool} {fc : FractionalCascading ℕ (Fintype.card V)}
    {r' : {v : V // v ∈ active} ⊕ E} {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hinv : RerootInv spd rg useFC fc r' st) :
    (st.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum ≤
      Fintype.card V * spd.height := by
  have h1 : (st.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum ≤
      (st.segLog.map (fun rec ↦ rec.pathSteps * spd.height)).sum := by
    have hgo : ∀ (l : List SegRecord), (∀ rec ∈ l, rec.ancIntervals.length ≤ spd.height) →
        (l.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum ≤
        (l.map (fun rec ↦ rec.pathSteps * spd.height)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro h
        have ha := Nat.mul_le_mul_left a.pathSteps (h a (by simp))
        have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hgo st.segLog (fun rec hrec ↦ (hinv.2.2.2.2.2.1 rec hrec).2.2.2.2.2.2.2.1)
  have h2 : (st.segLog.map (fun rec ↦ rec.pathSteps * spd.height)).sum =
      (st.segLog.map (·.pathSteps)).sum * spd.height := by
    induction st.segLog with
    | nil => simp
    | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
  rw [h2] at h1
  exact le_trans h1 (Nat.mul_le_mul_right _ (sum_pathSteps_le_card hinv))

/-- **Unified step bound without fractional cascading (`useFC = false`, `main.tex:288-298`)**:
`steps ≤ 2 * n * d * (log₂ n + 2)² + 2 * totalDisallowedSum + n + |E| + ∑ |extraAdj|`. -/
theorem rerootExec_steps_le_noFC [Fintype E] [DecidableEq E] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (r' : {v : V // v ∈ active} ⊕ E) :
    let fc := (buildCascadedD hDFS hld).1
    let stF := rerootExec spd rg false fc r'
    stF.steps ≤
      2 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) ^ 2 +
      2 * totalDisallowedSum hDFS hld active isAllowed +
      Fintype.card V + Fintype.card E +
      ∑ w : {v : V // v ∈ active} ⊕ E, (rg.extraAdj w).length := by
  classical
  intro fc stF
  obtain ⟨hinv, hbud⟩ := rerootExec_log_spec spd rg false r'
  let isActiveDfn : ℕ → Bool := fun d ↦
    if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
  let descLen (rec : SegRecord) : ℕ :=
    if hlo : rec.lo < Fintype.card V then
      hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)
    else 0
  let ancSkip (rec : SegRecord) : ℕ :=
    ((segDfns rec.lo rec.hi rec.movingDown).map (fun d ↦
      if hd : d < Fintype.card V then
        (rec.ancIntervals.map (fun iv ↦
          disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
      else 0)).sum
  let descSkip : SegRecord → ℕ := segDescSkip hDFS hld isActiveDfn isAllowed
  have hseg_le : ∀ rec ∈ stF.segLog,
      segBudget hld rec ≤
        rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) +
        descLen rec * (Nat.log 2 (Fintype.card V) + 3) +
        ancSkip rec + descSkip rec := by
    intro rec hrec
    obtain ⟨hnd, _, hhi_nd, hlo_hi, hps, hqs, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
    have hlo_lt : rec.lo < Fintype.card V :=
      lt_of_le_of_lt (le_trans hlo_hi hhi_nd) (spd.hi_lt rec.node hnd)
    have hds_lt : ∀ d ∈ segDfns rec.lo rec.hi rec.movingDown, d < Fintype.card V := by
      intro d hd
      have ⟨_, hd2⟩ := (mem_segDfns_iff hlo_hi rec.movingDown).mp hd
      exact lt_of_le_of_lt (le_trans hd2 hhi_nd) (spd.hi_lt rec.node hnd)
    have hanc := processAncestors_steps_le (E := E) spd rec.ancIntervals
      (segDfns rec.lo rec.hi rec.movingDown) hds_lt
    rw [length_segDfns, ← hps] at hanc
    have hdesc := processDescendants_steps_le (E := E) spd false isActiveDfn (hi := rec.hi)
      hlo_lt rec.movingDown
    simp only [Bool.false_eq_true, ↓reduceIte] at hdesc
    have hqs_eq : rec.querySteps =
        (processAncestors spd E rec.ancIntervals (segDfns rec.lo rec.hi rec.movingDown)).2 +
        (processDescendants spd E false (buildCascadedD hDFS hld).1 isActiveDfn
          rec.lo rec.hi rec.movingDown).2 := by
      rw [hqs]; rfl
    rw [segBudget_eq]
    dsimp only [descLen, ancSkip, descSkip, segDescSkip]
    simp only [hlo_lt, ↓reduceDIte]
    have h1 : rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) =
        rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 2) +
        rec.pathSteps * rec.ancIntervals.length := by ring
    have h2 : (hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) + 1 - (rec.hi + 1)) *
          (Nat.log 2 (Fintype.card V) + 3) =
        (hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) + 1 - (rec.hi + 1)) *
          (Nat.log 2 (Fintype.card V) + 2) +
        (hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo_lt⟩) + 1 - (rec.hi + 1)) := by ring
    omega
  have hsum_seg : (stF.segLog.map (segBudget hld)).sum ≤
      (stF.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
        (Nat.log 2 (Fintype.card V) + 3) +
      (stF.segLog.map descLen).sum * (Nat.log 2 (Fintype.card V) + 3) +
      (stF.segLog.map ancSkip).sum + (stF.segLog.map descSkip).sum := by
    have hgo : ∀ (l : List SegRecord),
        (∀ rec ∈ l, segBudget hld rec ≤
          rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) +
          descLen rec * (Nat.log 2 (Fintype.card V) + 3) +
          ancSkip rec + descSkip rec) →
        (l.map (segBudget hld)).sum ≤
          (l.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
            (Nat.log 2 (Fintype.card V) + 3) +
          (l.map descLen).sum * (Nat.log 2 (Fintype.card V) + 3) +
          (l.map ancSkip).sum + (l.map descSkip).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro h
        have ha := h a (by simp)
        have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        omega
    exact hgo stF.segLog hseg_le
  have hpa : (stF.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum ≤
      Fintype.card V * spd.height := sum_pathSteps_mul_ancLen_le hinv
  have hdl : (stF.segLog.map descLen).sum ≤
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1) := sum_descLen_le hinv
  have has : (stF.segLog.map ancSkip).sum ≤ totalDisallowedSum hDFS hld active isAllowed :=
    sum_ancSkips_le hinv
  have hds : (stF.segLog.map descSkip).sum ≤ totalDisallowedSum hDFS hld active isAllowed :=
    sum_descSkips_le hinv
  have hvis : stF.visited.card ≤ Fintype.card V + Fintype.card E := by
    calc stF.visited.card ≤ Fintype.card ({v : V // v ∈ active} ⊕ E) := Finset.card_le_univ _
      _ = Fintype.card {v : V // v ∈ active} + Fintype.card E := Fintype.card_sum
      _ = active.card + Fintype.card E := by rw [Fintype.card_coe]
      _ ≤ Fintype.card V + Fintype.card E := Nat.add_le_add_right (Finset.card_le_univ active) _
  have hext : ∑ w ∈ stF.visited, (rg.extraAdj w).length ≤
      ∑ w : {v : V // v ∈ active} ⊕ E, (rg.extraAdj w).length :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hbud_eq : stateBudget rg stF =
      (stF.segLog.map (segBudget hld)).sum + stF.visited.card +
      ∑ w ∈ stF.visited, (rg.extraAdj w).length := rfl
  change stF.steps ≤ stateBudget rg stF at hbud
  have hmul1 : (stF.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
        (Nat.log 2 (Fintype.card V) + 3) ≤
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 3) :=
    Nat.mul_le_mul_right _ hpa
  have hmul2 : (stF.segLog.map descLen).sum * (Nat.log 2 (Fintype.card V) + 3) ≤
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1) *
        (Nat.log 2 (Fintype.card V) + 3) :=
    Nat.mul_le_mul_right _ hdl
  have halg : Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 3) +
        Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1) *
          (Nat.log 2 (Fintype.card V) + 3) ≤
      2 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) ^ 2 := by
    set n := Fintype.card V
    set d := spd.height
    set L := Nat.log 2 n
    have hL : (L + 3) + (L + 1) * (L + 3) ≤ 2 * (L + 2) ^ 2 := by
      have : 2 * (L + 2) ^ 2 = (L + 3) + (L + 1) * (L + 3) + (L ^ 2 + 3 * L + 2) := by ring
      omega
    calc n * d * (L + 3) + n * d * (L + 1) * (L + 3)
        = n * d * ((L + 3) + (L + 1) * (L + 3)) := by ring
      _ ≤ n * d * (2 * (L + 2) ^ 2) := Nat.mul_le_mul_left _ hL
      _ = 2 * n * d * (L + 2) ^ 2 := by ring
  omega

/-- **Unified step bound with fractional cascading (`useFC = true`, `main.tex:313-325`)**:
`steps ≤ 10 * n * d * (log₂ n + 2) + 2 * totalDisallowedSum + |E| + ∑ |extraAdj|`. -/
theorem rerootExec_steps_le_FC [Fintype E] [DecidableEq E] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (r' : {v : V // v ∈ active} ⊕ E) :
    let fc := (buildCascadedD hDFS hld).1
    let stF := rerootExec spd rg true fc r'
    stF.steps ≤
      10 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) +
      2 * totalDisallowedSum hDFS hld active isAllowed +
      Fintype.card E +
      ∑ w : {v : V // v ∈ active} ⊕ E, (rg.extraAdj w).length := by
  classical
  intro fc stF
  obtain ⟨hinv, hbud⟩ := rerootExec_log_spec spd rg true r'
  let isActiveDfn : ℕ → Bool := fun d ↦
    if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
  let descLen (rec : SegRecord) : ℕ :=
    if hlo : rec.lo < Fintype.card V then
      hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)
    else 0
  let ancSkip (rec : SegRecord) : ℕ :=
    ((segDfns rec.lo rec.hi rec.movingDown).map (fun d ↦
      if hd : d < Fintype.card V then
        (rec.ancIntervals.map (fun iv ↦
          disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
      else 0)).sum
  let descSkip : SegRecord → ℕ := segDescSkip hDFS hld isActiveDfn isAllowed
  have hlog2m := natLog2_two_mul_edges_le G
  have hseg_le : ∀ rec ∈ stF.segLog,
      segBudget hld rec ≤
        rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) +
        (2 * Nat.log 2 (Fintype.card V) + 4) +
        5 * descLen rec +
        ancSkip rec + descSkip rec := by
    intro rec hrec
    obtain ⟨hnd, _, hhi_nd, hlo_hi, hps, hqs, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
    have hlo_lt : rec.lo < Fintype.card V :=
      lt_of_le_of_lt (le_trans hlo_hi hhi_nd) (spd.hi_lt rec.node hnd)
    have hds_lt : ∀ d ∈ segDfns rec.lo rec.hi rec.movingDown, d < Fintype.card V := by
      intro d hd
      have ⟨_, hd2⟩ := (mem_segDfns_iff hlo_hi rec.movingDown).mp hd
      exact lt_of_le_of_lt (le_trans hd2 hhi_nd) (spd.hi_lt rec.node hnd)
    have hanc := processAncestors_steps_le (E := E) spd rec.ancIntervals
      (segDfns rec.lo rec.hi rec.movingDown) hds_lt
    rw [length_segDfns, ← hps] at hanc
    have hdesc := processDescendants_steps_le (E := E) spd true isActiveDfn (hi := rec.hi)
      hlo_lt rec.movingDown
    simp only [↓reduceIte] at hdesc
    have hqs_eq : rec.querySteps =
        (processAncestors spd E rec.ancIntervals (segDfns rec.lo rec.hi rec.movingDown)).2 +
        (processDescendants spd E true (buildCascadedD hDFS hld).1 isActiveDfn
          rec.lo rec.hi rec.movingDown).2 := by
      rw [hqs]; rfl
    rw [segBudget_eq]
    dsimp only [descLen, ancSkip, descSkip, segDescSkip]
    simp only [hlo_lt, ↓reduceDIte]
    have h1 : rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) =
        rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 2) +
        rec.pathSteps * rec.ancIntervals.length := by ring
    split_ifs at hdesc <;> omega
  have hsum_seg : (stF.segLog.map (segBudget hld)).sum ≤
      (stF.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
        (Nat.log 2 (Fintype.card V) + 3) +
      stF.segLog.length * (2 * Nat.log 2 (Fintype.card V) + 4) +
      5 * (stF.segLog.map descLen).sum +
      (stF.segLog.map ancSkip).sum + (stF.segLog.map descSkip).sum := by
    have hgo : ∀ (l : List SegRecord),
        (∀ rec ∈ l, segBudget hld rec ≤
          rec.pathSteps * rec.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) +
          (2 * Nat.log 2 (Fintype.card V) + 4) +
          5 * descLen rec + ancSkip rec + descSkip rec) →
        (l.map (segBudget hld)).sum ≤
          (l.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
            (Nat.log 2 (Fintype.card V) + 3) +
          l.length * (2 * Nat.log 2 (Fintype.card V) + 4) +
          5 * (l.map descLen).sum +
          (l.map ancSkip).sum + (l.map descSkip).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro h
        have ha := h a (by simp)
        have ht := iht (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hm1 : (a.pathSteps * a.ancIntervals.length +
            (t.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum) *
              (Nat.log 2 (Fintype.card V) + 3) =
            a.pathSteps * a.ancIntervals.length * (Nat.log 2 (Fintype.card V) + 3) +
            (t.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
              (Nat.log 2 (Fintype.card V) + 3) := Nat.add_mul _ _ _
        have hm2 : (t.length + 1) * (2 * Nat.log 2 (Fintype.card V) + 4) =
            t.length * (2 * Nat.log 2 (Fintype.card V) + 4) +
            (2 * Nat.log 2 (Fintype.card V) + 4) := by ring
        have hm3 : 5 * (descLen a + (t.map descLen).sum) =
            5 * descLen a + 5 * (t.map descLen).sum := Nat.mul_add _ _ _
        omega
    exact hgo stF.segLog hseg_le
  have hpa : (stF.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum ≤
      Fintype.card V * spd.height := sum_pathSteps_mul_ancLen_le hinv
  have hlen : stF.segLog.length ≤ Fintype.card V := segLog_length_le_card hinv
  have hdl : (stF.segLog.map descLen).sum ≤
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1) := sum_descLen_le hinv
  have has : (stF.segLog.map ancSkip).sum ≤ totalDisallowedSum hDFS hld active isAllowed :=
    sum_ancSkips_le hinv
  have hds : (stF.segLog.map descSkip).sum ≤ totalDisallowedSum hDFS hld active isAllowed :=
    sum_descSkips_le hinv
  have hvis : stF.visited.card ≤ Fintype.card V + Fintype.card E := by
    calc stF.visited.card ≤ Fintype.card ({v : V // v ∈ active} ⊕ E) := Finset.card_le_univ _
      _ = Fintype.card {v : V // v ∈ active} + Fintype.card E := Fintype.card_sum
      _ = active.card + Fintype.card E := by rw [Fintype.card_coe]
      _ ≤ Fintype.card V + Fintype.card E := Nat.add_le_add_right (Finset.card_le_univ active) _
  have hext : ∑ w ∈ stF.visited, (rg.extraAdj w).length ≤
      ∑ w : {v : V // v ∈ active} ⊕ E, (rg.extraAdj w).length :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hbud_eq : stateBudget rg stF =
      (stF.segLog.map (segBudget hld)).sum + stF.visited.card +
      ∑ w ∈ stF.visited, (rg.extraAdj w).length := rfl
  change stF.steps ≤ stateBudget rg stF at hbud
  have hmul1 : (stF.segLog.map (fun rec ↦ rec.pathSteps * rec.ancIntervals.length)).sum *
        (Nat.log 2 (Fintype.card V) + 3) ≤
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 3) :=
    Nat.mul_le_mul_right _ hpa
  have hmul2 : stF.segLog.length * (2 * Nat.log 2 (Fintype.card V) + 4) ≤
      Fintype.card V * (2 * Nat.log 2 (Fintype.card V) + 4) :=
    Nat.mul_le_mul_right _ hlen
  have hmul3 : 5 * (stF.segLog.map descLen).sum ≤
      5 * (Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1)) :=
    Nat.mul_le_mul_left 5 hdl
  have halg :
      Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 3) +
      Fintype.card V * (2 * Nat.log 2 (Fintype.card V) + 4) +
      5 * (Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 1)) +
      Fintype.card V ≤
      10 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) := by
    set n := Fintype.card V
    set d := spd.height
    set L := Nat.log 2 n
    have hd1 : 1 ≤ d := spd.height_pos
    have ht1 : n * (2 * L + 4) ≤ n * d * (2 * L + 4) := by
      have : n ≤ n * d := Nat.le_mul_of_pos_right n hd1
      exact Nat.mul_le_mul_right (2 * L + 4) this
    have ht2 : n ≤ n * d * (L + 2) := by
      have : n ≤ n * d := Nat.le_mul_of_pos_right n hd1
      calc n ≤ n * d := this
        _ ≤ n * d * (L + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hcoeff : (L + 3) + (2 * L + 4) + 5 * (L + 1) + (L + 2) ≤ 10 * (L + 2) := by omega
    calc n * d * (L + 3) + n * (2 * L + 4) + 5 * (n * d * (L + 1)) + n
        ≤ n * d * (L + 3) + n * d * (2 * L + 4) + 5 * (n * d * (L + 1)) + n * d * (L + 2) := by
          omega
      _ = n * d * ((L + 3) + (2 * L + 4) + 5 * (L + 1) + (L + 2)) := by ring
      _ ≤ n * d * (10 * (L + 2)) := Nat.mul_le_mul_left _ hcoeff
      _ = 10 * n * d * (L + 2) := by ring
  omega

end UnifiedStepBounds

/-! ### Full-Graph Rerooting, Lemma `lem:reroot`, and Lemma `lem:reroot2` -/

/-- Canonical equivalence between `V` and `{v : V // v ∈ Finset.univ} ⊕ Empty`. -/
@[expose] def univSumEmptyEquiv (V : Type*) [Fintype V] :
    V ≃ ({v : V // v ∈ (Finset.univ : Finset V)} ⊕ Empty) where
  toFun v := Sum.inl ⟨v, Finset.mem_univ v⟩
  invFun
    | Sum.inl ⟨v, _⟩ => v
    | Sum.inr e => Empty.elim e
  left_inv _ := rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr e => Empty.elim e

section FullGraphReroot

variable {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}

/-- The `RerootGraph` instance for rerooting the full graph `G` without faults or extra vertices. -/
@[expose] def RerootGraph.ofFullGraph (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    RerootGraph hDFS hld Finset.univ (fun _ _ ↦ true) Empty where
  G' := SimpleGraph.comap (univSumEmptyEquiv V).symm G
  extraAdj := fun _ ↦ []
  orig_adj_of_allowed := fun _ _ hadj _ ↦ hadj
  extraAdj_adj := fun _ _ h ↦ (List.not_mem_nil h).elim
  adj_cases_orig := fun _ _ hadj ↦ Or.inl ⟨hadj, rfl⟩
  adj_extra_left := fun e _ _ ↦ Empty.elim e
  adj_extra_right := fun _ e _ ↦ Empty.elim e
  isAllowed_symm := fun _ _ ↦ rfl

/-- The rerooted DFS tree `T*` on `V` computed by Algorithm 1 (`Reroot`) from a given shallow path
decomposition `spd` and new root `r'`. -/
noncomputable def rerootFullTree (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r)
    (spd : ShallowPathDecomp hDFS hld Finset.univ (fun _ _ ↦ true))
    (useFC : Bool) (r' : V) : SimpleGraph V × ℕ :=
  let rg := RerootGraph.ofFullGraph hDFS hld
  let fc := (buildCascadedD hDFS hld).1
  let e := univSumEmptyEquiv V
  let stF := rerootExec spd rg useFC fc (e r')
  ((rerootTree spd rg useFC fc (e r')).map e.symm.toEmbedding, stF.steps)

omit [DecidableEq V] in
private lemma fullGraph_connected (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    (RerootGraph.ofFullGraph hDFS hld).G'.Connected := by
  have hGconn : G.Connected := hDFS.isTree.1.mono hDFS.le
  have : Nonempty ({v : V // v ∈ (Finset.univ : Finset V)} ⊕ Empty) :=
    ⟨univSumEmptyEquiv V r⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨w⟩ := hGconn ((univSumEmptyEquiv V).symm x) ((univSumEmptyEquiv V).symm y)
  have hmap : ∀ {a b : V}, G.Walk a b →
      (RerootGraph.ofFullGraph hDFS hld).G'.Walk
        (univSumEmptyEquiv V a) (univSumEmptyEquiv V b) := by
    intro a b q
    induction q with
    | nil => exact Walk.nil
    | @cons u v w hadj _ ih =>
      exact Walk.cons (by simpa [RerootGraph.ofFullGraph] using hadj) ih
  have hw := hmap w
  exact ⟨by simpa only [Equiv.apply_symm_apply] using hw⟩

/-- **Lemma `lem:reroot`** (`main.tex:295-298`): given a DFS tree `T` of an undirected graph `G`
(`n = |V|`, `m = |E|`), the data structure `(hld, D)` occupies `m` words for `D` (plus `O(n)` for
HLD/shallow tree), builds in `n + 2m = O(m + n)` steps, and computes a valid DFS tree `T*` of `G`
rooted at any vertex `r'` in `≤ 3 n (log₂ n + 2)³ = O(n log³ n)` steps. -/
theorem lemma_reroot [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r) :
    ∃ (hld : HeavyLightDecomp hDFS.isTree r),
      (∑ u : V, ((buildAncestorArrays hDFS hld).1 u).size = G.edgeFinset.card) ∧
      (buildAncestorArrays hDFS hld).2 = Fintype.card V + 2 * G.edgeFinset.card ∧
      ∀ (r' : V),
        let spd := ShallowPathDecomp.ofHLD hDFS hld
        let (Tstar, steps) := rerootFullTree hDFS hld spd false r'
        G.IsDFSTreeAt Tstar r' ∧
        steps ≤ 3 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 2) ^ 3 := by
  obtain ⟨hld⟩ := exists_heavyLightDecomp hDFS.isTree r
  refine ⟨hld, ?_, ?_, ?_⟩
  · exact (theorem_D hDFS hld).1
  · exact (theorem_D hDFS hld).2.1
  · intro r'
    let spd := ShallowPathDecomp.ofHLD hDFS hld
    let rg := RerootGraph.ofFullGraph hDFS hld
    let fc := (buildCascadedD hDFS hld).1
    let e := univSumEmptyEquiv V
    have hDFS' : rg.G'.IsDFSTreeAt (rerootTree spd rg false fc (e r')) (e r') :=
      rerootExec_isDFSTreeAt spd rg false (fullGraph_connected hDFS hld) (e r')
    have hDFS_V : G.IsDFSTreeAt (rerootFullTree hDFS hld spd false r').1 r' :=
      isDFSTreeAt_of_equiv e.symm (G₁ := rg.G') (G₂ := G)
        (fun _ _ ↦ Iff.rfl) hDFS'
    have hsteps : (rerootExec spd rg false fc (e r')).steps ≤
        2 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) ^ 2 +
        2 * totalDisallowedSum hDFS hld Finset.univ (fun _ _ ↦ true) +
        Fintype.card V + Fintype.card Empty +
        ∑ w : {v : V // v ∈ (Finset.univ : Finset V)} ⊕ Empty, (rg.extraAdj w).length :=
      rerootExec_steps_le_noFC spd rg (e r')
    have hskip0 : totalDisallowedSum hDFS hld Finset.univ (fun _ _ ↦ true) = 0 := by
      simp [totalDisallowedSum, totalDisallowed]
    have hext0 : (∑ w : {v : V // v ∈ (Finset.univ : Finset V)} ⊕ Empty,
        (rg.extraAdj w).length) = 0 := by
      simp [rg, RerootGraph.ofFullGraph]
    have hcardE : Fintype.card Empty = 0 := Fintype.card_empty
    have hht : spd.height = Nat.log 2 (Fintype.card V) + 1 :=
      ShallowPathDecomp.ofHLD_height hDFS hld
    refine ⟨hDFS_V, ?_⟩
    change (rerootExec spd rg false fc (e r')).steps ≤ _
    rw [hskip0, hext0, hcardE, hht] at hsteps
    have hcube : 2 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) *
          (Nat.log 2 (Fintype.card V) + 2) ^ 2 + Fintype.card V ≤
        3 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 2) ^ 3 := by
      set n := Fintype.card V
      set L := Nat.log 2 n
      have h1 : 2 * (L + 1) * (L + 2) ^ 2 + 1 ≤ 3 * (L + 2) ^ 3 := by
        have : 3 * (L + 2) ^ 3 = 2 * (L + 1) * (L + 2) ^ 2 + 1 +
            (L ^ 3 + 8 * L ^ 2 + 20 * L + 15) := by ring
        omega
      calc 2 * n * (L + 1) * (L + 2) ^ 2 + n
          = n * (2 * (L + 1) * (L + 2) ^ 2 + 1) := by ring
        _ ≤ n * (3 * (L + 2) ^ 3) := Nat.mul_le_mul_left n h1
        _ = 3 * n * (L + 2) ^ 3 := by ring
    omega

/-- **Lemma `lem:reroot2`** (`main.tex:322-325`): given an undirected graph `G` with DFS tree `T`,
HLD `hld`, and any shallow path decomposition `spd` of height `d = spd.height`, the fractionally
cascaded data structure `(D, fc)` occupies `≤ 7m + n = O(m + n)` words, builds in
`≤ 15m + 2n = O(m + n)` steps, and computes a valid DFS tree `T*` of `G` rooted at any vertex `r'`
in `≤ 10 n d (log₂ n + 2) = O(n d log n)` steps. -/
theorem lemma_reroot2 [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r)
    (spd : ShallowPathDecomp hDFS hld Finset.univ (fun _ _ ↦ true)) :
    let (D, dSteps) := buildAncestorArrays hDFS hld
    let (fc, fcSteps) := buildCascadedD hDFS hld
    (∑ u : V, (D u).size) + fc.wordSize ≤ 7 * G.edgeFinset.card + Fintype.card V ∧
    dSteps + fcSteps ≤ 15 * G.edgeFinset.card + 2 * Fintype.card V ∧
    ∀ (r' : V),
      let (Tstar, steps) := rerootFullTree hDFS hld spd true r'
      G.IsDFSTreeAt Tstar r' ∧
      steps ≤ 10 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) := by
  have hD := theorem_D hDFS hld
  have hFC := buildCascadedD_bounds hDFS hld
  dsimp only at hD hFC ⊢
  refine ⟨by omega, by omega, fun r' ↦ ?_⟩
  let rg := RerootGraph.ofFullGraph hDFS hld
  let fc := (buildCascadedD hDFS hld).1
  let e := univSumEmptyEquiv V
  have hDFS' : rg.G'.IsDFSTreeAt (rerootTree spd rg true fc (e r')) (e r') :=
    rerootExec_isDFSTreeAt spd rg true (fullGraph_connected hDFS hld) (e r')
  have hDFS_V : G.IsDFSTreeAt (rerootFullTree hDFS hld spd true r').1 r' :=
    isDFSTreeAt_of_equiv e.symm (G₁ := rg.G') (G₂ := G)
      (fun _ _ ↦ Iff.rfl) hDFS'
  have hsteps : (rerootExec spd rg true fc (e r')).steps ≤
      10 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) +
      2 * totalDisallowedSum hDFS hld Finset.univ (fun _ _ ↦ true) +
      Fintype.card Empty +
      ∑ w : {v : V // v ∈ (Finset.univ : Finset V)} ⊕ Empty, (rg.extraAdj w).length :=
    rerootExec_steps_le_FC spd rg (e r')
  have hskip0 : totalDisallowedSum hDFS hld Finset.univ (fun _ _ ↦ true) = 0 := by
    simp [totalDisallowedSum, totalDisallowed]
  have hext0 : (∑ w : {v : V // v ∈ (Finset.univ : Finset V)} ⊕ Empty,
      (rg.extraAdj w).length) = 0 := by
    simp [rg, RerootGraph.ofFullGraph]
  have hcardE : Fintype.card Empty = 0 := Fintype.card_empty
  refine ⟨hDFS_V, ?_⟩
  change (rerootExec spd rg true fc (e r')).steps ≤ _
  rw [hskip0, hext0, hcardE] at hsteps
  omega

end FullGraphReroot

end Papers.arxiv_1810_01726

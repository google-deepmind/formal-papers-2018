module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1809_07214.RP3SATSound

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Unconditional NP-Hardness of Rectilinear Planar 3SAT (`RP3SAT`)

Constructs the polynomial-time many-one reduction `threeSATToRP3SAT` from
`Cslib.Complexity.ThreeSAT` to `RP3SAT` and proves `RP3SAT_npHard` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 8. Clause Normalization, Swap Routing, and `ThreeSAT → RP3SAT` Reduction -/

/-- Trivially satisfiable valid `RP3SATInstance` (for empty `3-SAT` input). -/
private def trivSatRP3SAT : RP3SATInstance :=
  ⟨4, forceFalseClauses 0⟩

/-- Trivially unsatisfiable valid `RP3SATInstance` (for syntactically invalid or empty-clause
`3-SAT` inputs): forces variable `0` to be both `false` and `true`. -/
private def trivUnsatRP3SAT : RP3SATInstance :=
  ⟨7, forceFalseClauses 0 ++
    [ ⟨0, 4, 5, true, true, true, true, 3⟩,
      ⟨0, 4, 5, true, false, true, false, 3⟩,
      ⟨0, 5, 6, true, false, true, true, 4⟩,
      ⟨0, 5, 6, true, false, false, false, 4⟩ ]⟩

/-- Local decidability instance for `ClauseValid`. -/
local instance instDecidableClauseValidR (n : ℕ) (c : RP3SATClause) :
    Decidable (ClauseValid n c) := by
  unfold ClauseValid; infer_instance

/-- Local decidability instance for `ClausesNonCrossing`. -/
local instance instDecidableClausesNonCrossingR (c1 c2 : RP3SATClause) :
    Decidable (ClausesNonCrossing c1 c2) := by
  unfold ClausesNonCrossing; infer_instance

private lemma nodup_of_pw_nc {n : ℕ} {l : List RP3SATClause}
    (hcv : ∀ c ∈ l, ClauseValid n c) (hpw : l.Pairwise ClausesNonCrossing) : l.Nodup :=
  hpw.imp_of_mem fun {c1 c2} h1 _ hnc heq => by
    subst heq
    rcases hcv c1 h1 with ⟨_, _, _, _⟩
    rcases hnc with hs | hd1 | hd2 | h12 | h21
    · exact hs rfl
    · omega
    · omega
    · omega
    · omega

private lemma trivSatRP3SAT_valid : IsValidRP3SAT trivSatRP3SAT := by
  have hcv : ∀ c ∈ trivSatRP3SAT.clauses, ClauseValid trivSatRP3SAT.numVars c := by decide
  have hpw : trivSatRP3SAT.clauses.Pairwise ClausesNonCrossing := by decide
  exact ⟨by decide, by decide, nodup_of_pw_nc hcv hpw, hcv, hpw⟩

private lemma trivSatRP3SAT_sat : IsSatisfiableRP3SAT trivSatRP3SAT :=
  ⟨fun _ => false, fun c hc => eval_forceFalse_of_false rfl c hc⟩

private lemma trivUnsatRP3SAT_valid : IsValidRP3SAT trivUnsatRP3SAT := by
  have hcv : ∀ c ∈ trivUnsatRP3SAT.clauses, ClauseValid trivUnsatRP3SAT.numVars c := by decide
  have hpw : trivUnsatRP3SAT.clauses.Pairwise ClausesNonCrossing := by decide
  exact ⟨by decide, by decide, nodup_of_pw_nc hcv hpw, hcv, hpw⟩

private lemma trivUnsatRP3SAT_unsat : ¬IsSatisfiableRP3SAT trivUnsatRP3SAT := by
  rintro ⟨σ, hσ⟩
  have h0 : σ 0 = false := eval_forceFalse_sound fun c hc => hσ c (List.mem_append_left _ hc)
  have h1 : (⟨0, 4, 5, true, true, true, true, 3⟩ : RP3SATClause).eval σ = true :=
    hσ _ (by simp [trivUnsatRP3SAT])
  have h2 : (⟨0, 4, 5, true, false, true, false, 3⟩ : RP3SATClause).eval σ = true :=
    hσ _ (by simp [trivUnsatRP3SAT])
  have h3 : (⟨0, 5, 6, true, false, true, true, 4⟩ : RP3SATClause).eval σ = true :=
    hσ _ (by simp [trivUnsatRP3SAT])
  have h4 : (⟨0, 5, 6, true, false, false, false, 4⟩ : RP3SATClause).eval σ = true :=
    hσ _ (by simp [trivUnsatRP3SAT])
  simp only [RP3SATClause.eval_eq, h0] at h1 h2 h3 h4
  cases h4' : σ 4 <;> cases h5' : σ 5 <;> cases h6' : σ 6 <;> simp_all

/-- Six initial `eval` steps on `(0, 1, 2)` forcing padding variables `0` and `1` to `false`. -/
private def initDummyOps : List RP3Op :=
  [ mkEvalOp false false true,
    mkEvalOp false false false,
    mkEvalOp false true true,
    mkEvalOp false true false,
    mkEvalOp true false true,
    mkEvalOp true false false ]

private lemma initDummyOps_sound {α : ℕ → Bool}
    (h : ∀ s (hs : s < initDummyOps.length),
      let op := initDummyOps[s]'hs
      ((α 0 == opPa op) || (α 1 == opPb op) || (α 2 == opPc op)) = true) :
    α 0 = false ∧ α 1 = false := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  simp only [initDummyOps, opPa_mkEvalOp, opPb_mkEvalOp, opPc_mkEvalOp, List.getElem_cons_zero,
    List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5
  cases ha0 : α 0 <;> cases ha1 : α 1 <;> cases ha2 : α 2 <;> simp_all

/-- Slide a wire from index `dst + dist` down to index `dst` using adjacent swaps
`dst + dist - 1, ..., dst`. -/
private def slideDownSwaps (dst dist : ℕ) : List ℕ :=
  ((List.range dist).reverse).map (· + dst)

private lemma applyOps_slideDownSwaps (dst dist : ℕ) (π : ℕ → ℕ) :
    applyOps ((slideDownSwaps dst dist).map mkSwapOp) π dst = π (dst + dist) ∧
    (∀ j < dst, applyOps ((slideDownSwaps dst dist).map mkSwapOp) π j = π j) ∧
    (∀ j, dst + dist < j → applyOps ((slideDownSwaps dst dist).map mkSwapOp) π j = π j) := by
  induction dist generalizing π with
  | zero => simp [slideDownSwaps]
  | succ d ih =>
    have hcons : slideDownSwaps dst (d + 1) = (d + dst) :: slideDownSwaps dst d := by
      simp [slideDownSwaps, List.range_succ]
    rw [hcons, List.map_cons, applyOps_cons]
    have hstep := ih (applyOp (mkSwapOp (d + dst)) π)
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep.1, applyOp_mkSwapOp]
      have heq : dst + d = d + dst := by omega
      simp only [heq, ↓reduceIte]
      congr 1; omega
    · intro j hj
      rw [hstep.2.1 j hj, applyOp_mkSwapOp]
      have h1 : j ≠ d + dst := by omega
      have h2 : j ≠ d + dst + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
    · intro j hj
      rw [hstep.2.2 j (by omega), applyOp_mkSwapOp]
      have h1 : j ≠ d + dst := by omega
      have h2 : j ≠ d + dst + 1 := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Adjacent-swap sequence bringing strictly ordered wires `a < b < c` to slots `(0, 1, 2)`. -/
private def moveSwaps (a b c : ℕ) : List ℕ :=
  slideDownSwaps 0 a ++ slideDownSwaps 1 (b - 1) ++ slideDownSwaps 2 (c - 2)

private lemma applyOps_moveSwaps {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    let π := applyOps ((moveSwaps a b c).map mkSwapOp) id
    π 0 = a ∧ π 1 = b ∧ π 2 = c := by
  dsimp only [moveSwaps]
  rw [List.map_append, List.map_append, applyOps_append, applyOps_append]
  have h1 := applyOps_slideDownSwaps 0 a id
  have h2 := applyOps_slideDownSwaps 1 (b - 1) (applyOps ((slideDownSwaps 0 a).map mkSwapOp) id)
  have h3 := applyOps_slideDownSwaps 2 (c - 2)
    (applyOps ((slideDownSwaps 1 (b - 1)).map mkSwapOp)
      (applyOps ((slideDownSwaps 0 a).map mkSwapOp) id))
  refine ⟨?_, ?_, ?_⟩
  · rw [h3.2.1 0 (by omega), h2.2.1 0 (by omega), h1.1]; simp
  · rw [h3.2.1 1 (by omega), h2.1, show 1 + (b - 1) = b by omega, h1.2.2 b (by omega)]; rfl
  · rw [h3.1, show 2 + (c - 2) = c by omega, h2.2.2 c (by omega), h1.2.2 c (by omega)]; rfl

private lemma mem_moveSwaps_lt {n a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c < n) :
    ∀ k ∈ moveSwaps a b c, k + 1 < n := by
  intro k hk
  simp only [moveSwaps, slideDownSwaps, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_range] at hk
  rcases hk with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> omega

/-- Sort two `(var, polarity)` pairs in ascending order of `var`. -/
private def sort2 (p : (ℕ × Bool) × (ℕ × Bool)) : (ℕ × Bool) × (ℕ × Bool) :=
  if decide (p.1.1 ≤ p.2.1) then (p.1, p.2) else (p.2, p.1)

private lemma sort2_spec (x y : ℕ × Bool) :
    let p := sort2 (x, y)
    p.1.1 ≤ p.2.1 ∧ (x.1 ≠ y.1 → p.1.1 < p.2.1) ∧
    (∀ u : ℕ × Bool, (u = p.1 ∨ u = p.2) ↔ (u = x ∨ u = y)) := by
  unfold sort2
  by_cases h : x.1 ≤ y.1
  · simp only [decide_eq_true h, ↓reduceIte]
    exact ⟨h, fun hne => by omega, fun _ => trivial⟩
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, fun _ => by omega, fun _ => or_comm⟩

/-- Sort three `(var, polarity)` pairs in ascending order of `var`. -/
private def sort3 (x y z : ℕ × Bool) : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  let p1 := sort2 (x, y)
  let p2 := sort2 (p1.2, z)
  let p3 := sort2 (p1.1, p2.1)
  (p3.1, p3.2, p2.2)

private lemma sort3_spec (x y z : ℕ × Bool) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
    let t := sort3 x y z
    t.1.1 < t.2.1.1 ∧ t.2.1.1 < t.2.2.1 ∧
    ∀ u : ℕ × Bool, (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ↔ (u = x ∨ u = y ∨ u = z) := by
  dsimp only [sort3]
  set p1 := sort2 (x, y)
  set p2 := sort2 (p1.2, z)
  set p3 := sort2 (p1.1, p2.1)
  have h1 := sort2_spec x y
  have h2 := sort2_spec p1.2 z
  have h3 := sort2_spec p1.1 p2.1
  change p1.1.1 ≤ p1.2.1 ∧ (x.1 ≠ y.1 → p1.1.1 < p1.2.1) ∧
    (∀ u, (u = p1.1 ∨ u = p1.2) ↔ (u = x ∨ u = y)) at h1
  change p2.1.1 ≤ p2.2.1 ∧ (p1.2.1 ≠ z.1 → p2.1.1 < p2.2.1) ∧
    (∀ u, (u = p2.1 ∨ u = p2.2) ↔ (u = p1.2 ∨ u = z)) at h2
  change p3.1.1 ≤ p3.2.1 ∧ (p1.1.1 ≠ p2.1.1 → p3.1.1 < p3.2.1) ∧
    (∀ u, (u = p3.1 ∨ u = p3.2) ↔ (u = p1.1 ∨ u = p2.1)) at h3
  have h1_lt : p1.1.1 < p1.2.1 := h1.2.1 hxy
  have h12_mem : p1.2 = x ∨ p1.2 = y := (h1.2.2 _).mp (Or.inr rfl)
  have h11_mem : p1.1 = x ∨ p1.1 = y := (h1.2.2 _).mp (Or.inl rfl)
  have h2_ne : p1.2.1 ≠ z.1 := by rcases h12_mem with h | h <;> rw [h] <;> omega
  have h2_lt : p2.1.1 < p2.2.1 := h2.2.1 h2_ne
  have h21_mem : p2.1 = p1.2 ∨ p2.1 = z := (h2.2.2 _).mp (Or.inl rfl)
  have h22_mem : p2.2 = p1.2 ∨ p2.2 = z := (h2.2.2 _).mp (Or.inr rfl)
  have h3_ne : p1.1.1 ≠ p2.1.1 := by
    rcases h21_mem with h | h <;> rw [h]
    · omega
    · rcases h11_mem with h' | h' <;> rw [h'] <;> omega
  have h3_lt : p3.1.1 < p3.2.1 := h3.2.1 h3_ne
  have h32_mem : p3.2 = p1.1 ∨ p3.2 = p2.1 := (h3.2.2 _).mp (Or.inr rfl)
  have h22_ge : p1.2.1 ≤ p2.2.1 := by
    rcases h22_mem with h | h
    · rw [h]
    · rcases h21_mem with h' | h'
      · rw [← h']; exact h2.1
      · exfalso; rw [h', h] at h2_lt; exact lt_irrefl _ h2_lt
  refine ⟨h3_lt, ?_, fun u => ?_⟩
  · rcases h32_mem with h | h <;> rw [h] <;> omega
  · have hu3 := h3.2.2 u
    have hu2 := h2.2.2 u
    have hu1 := h1.2.2 u
    constructor
    · rintro (h | h | h)
      · rcases hu3.mp (Or.inl h) with h' | h'
        · rcases hu1.mp (Or.inl h') with h'' | h'' <;> simp [h'']
        · rcases hu2.mp (Or.inl h') with h'' | h''
          · rcases hu1.mp (Or.inr h'') with h''' | h''' <;> simp [h''']
          · exact Or.inr (Or.inr h'')
      · rcases hu3.mp (Or.inr h) with h' | h'
        · rcases hu1.mp (Or.inl h') with h'' | h'' <;> simp [h'']
        · rcases hu2.mp (Or.inl h') with h'' | h''
          · rcases hu1.mp (Or.inr h'') with h''' | h''' <;> simp [h''']
          · exact Or.inr (Or.inr h'')
      · rcases hu2.mp (Or.inr h) with h' | h'
        · rcases hu1.mp (Or.inr h') with h'' | h'' <;> simp [h'']
        · exact Or.inr (Or.inr h')
    · rintro (h | h | h)
      · rcases hu1.mpr (Or.inl h) with h' | h'
        · rcases hu3.mpr (Or.inl h') with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
        · rcases hu2.mpr (Or.inl h') with h'' | h''
          · rcases hu3.mpr (Or.inr h'') with h''' | h'''
            · exact Or.inl h'''
            · exact Or.inr (Or.inl h''')
          · exact Or.inr (Or.inr h'')
      · rcases hu1.mpr (Or.inr h) with h' | h'
        · rcases hu3.mpr (Or.inl h') with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
        · rcases hu2.mpr (Or.inl h') with h'' | h''
          · rcases hu3.mpr (Or.inr h'') with h''' | h'''
            · exact Or.inl h'''
            · exact Or.inr (Or.inl h''')
          · exact Or.inr (Or.inr h'')
      · rcases hu2.mpr (Or.inr h) with h' | h'
        · rcases hu3.mpr (Or.inr h') with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h')

/-- Normalize and sort a non-tautological clause into three distinct ordered `(wire, polarity)`
literals using dummy `false` wires `0` and `1` for padding. -/
private def paddedClauseTriple (V : List ℕ) (c : Clause ℕ) :
    (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  let uniq := c.eraseDupsBy (fun a b => decide (a = b))
  let mapped := uniq.map fun l => (V.idxOf l.1 + 2, l.2)
  let padded := (mapped ++ [(0, true), (1, true)]).take 3
  sort3 (padded.getD 0 (0, true)) (padded.getD 1 (1, true)) (padded.getD 2 (2, true))

/-- Normalize a nonempty `≤ 3`-literal clause over variable list `V` into macro-steps that evaluate
the clause and return the wire permutation to the identity. -/
private def clauseToOps (V : List ℕ) (c : Clause ℕ) : List RP3Op :=
  if c.any fun l => c.contains (l.1, !l.2) then
    []
  else
    let t := paddedClauseTriple V c
    let sw := (moveSwaps t.1.1 t.2.1.1 t.2.2.1).map mkSwapOp
    sw ++ [mkEvalOp t.1.2 t.2.1.2 t.2.2.2] ++ sw.reverse

private lemma paddedClauseTriple_spec {V : List ℕ} {c : Clause ℕ}
    (hlen : 1 ≤ c.length ∧ c.length ≤ 3) (hV : ∀ l ∈ c, l.1 ∈ V)
    (hnot_opp : ∀ l ∈ c, (l.1, !l.2) ∉ c) :
    let t := paddedClauseTriple V c
    t.1.1 < t.2.1.1 ∧ t.2.1.1 < t.2.2.1 ∧ t.2.2.1 < V.length + 2 ∧
    (∀ α : ℕ → Bool, α 0 = false → α 1 = false →
      (((α t.1.1 == t.1.2) || (α t.2.1.1 == t.2.1.2) || (α t.2.2.1 == t.2.2.2)) = true ↔
        c.eval (fun v => α (V.idxOf v + 2)) = true)) := by
  dsimp only [paddedClauseTriple]
  let uniq := c.eraseDupsBy (fun a b => decide (a = b))
  have huniq_nd : uniq.Nodup := List.nodup_eraseDupsBy_eq _
  have huniq_mem : ∀ l, l ∈ uniq ↔ l ∈ c := fun l => List.mem_eraseDupsBy_eq
  have huniq_len_pos : 1 ≤ uniq.length := by
    cases hc : c with
    | nil => simp [hc] at hlen
    | cons x xs =>
      have hx : x ∈ uniq := (huniq_mem x).mpr (by simp [hc])
      exact List.length_pos_of_mem hx
  have huniq_len_le : uniq.length ≤ 3 :=
    (List.eraseDupsBy_sublist _).length_le.trans hlen.2
  have huniq_var_inj : uniq.Pairwise (fun l1 l2 => l1.1 ≠ l2.1) := by
    apply huniq_nd.imp_of_mem
    intro l1 l2 h1 h2 hne hv
    have h1c := (huniq_mem l1).mp h1
    have h2c := (huniq_mem l2).mp h2
    have hpol : l2.2 = !l1.2 := by
      cases h1b : l1.2 <;> cases h2b : l2.2
      · exact absurd (Prod.ext hv (h1b.trans h2b.symm)) hne
      · rfl
      · rfl
      · exact absurd (Prod.ext hv (h1b.trans h2b.symm)) hne
    have h2eq : l2 = (l1.1, !l1.2) := Prod.ext hv.symm hpol
    exact hnot_opp l1 h1c (h2eq ▸ h2c)
  let mapped := uniq.map fun l => (V.idxOf l.1 + 2, l.2)
  have hmapped_lt : ∀ p ∈ mapped, 2 ≤ p.1 ∧ p.1 < V.length + 2 := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have hlV := hV l ((huniq_mem l).mp hl)
    have hidx := List.idxOf_lt_length_iff.mpr hlV
    exact ⟨by omega, by omega⟩
  have hmapped_pw : mapped.Pairwise (fun p1 p2 => p1.1 ≠ p2.1) := by
    rw [List.pairwise_map]
    apply huniq_var_inj.imp_of_mem
    intro l1 l2 h1 h2 hne heq
    have h1V := hV l1 ((huniq_mem l1).mp h1)
    have h2V := hV l2 ((huniq_mem l2).mp h2)
    have hidx_eq : V.idxOf l1.1 = V.idxOf l2.1 := by omega
    exact hne ((List.idxOf_inj h1V).mp hidx_eq)
  let padded := (mapped ++ [(0, true), (1, true)]).take 3
  have hpad_len : padded.length = 3 := by
    simp only [padded, mapped, List.length_take, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    omega
  have hpad_pw : padded.Pairwise (fun p1 p2 => p1.1 ≠ p2.1) := by
    apply List.Pairwise.take
    rw [List.pairwise_append]
    refine ⟨hmapped_pw, by decide, fun p1 h1 p2 h2 => ?_⟩
    have h1b := hmapped_lt p1 h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl <;> omega
  have hpad_lt : ∀ p ∈ padded, p.1 < V.length + 2 := by
    intro p hp
    have hp' := List.mem_of_mem_take hp
    rcases List.mem_append.mp hp' with h1 | h2
    · exact (hmapped_lt p h1).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> omega
  let l0 := padded.getD 0 (0, true)
  let l1 := padded.getD 1 (1, true)
  let l2 := padded.getD 2 (2, true)
  have hl0 : l0 = padded[0]'(by omega) := by simp [l0, List.getD_eq_getElem?_getD, hpad_len]
  have hl1 : l1 = padded[1]'(by omega) := by simp [l1, List.getD_eq_getElem?_getD, hpad_len]
  have hl2 : l2 = padded[2]'(by omega) := by simp [l2, List.getD_eq_getElem?_getD, hpad_len]
  have hpw_get := List.pairwise_iff_getElem.mp hpad_pw
  have h01 : l0.1 ≠ l1.1 := by rw [hl0, hl1]; exact hpw_get 0 1 (by omega) (by omega) (by omega)
  have h02 : l0.1 ≠ l2.1 := by rw [hl0, hl2]; exact hpw_get 0 2 (by omega) (by omega) (by omega)
  have h12 : l1.1 ≠ l2.1 := by rw [hl1, hl2]; exact hpw_get 1 2 (by omega) (by omega) (by omega)
  obtain ⟨hab, hbd, hsort_mem⟩ := sort3_spec l0 l1 l2 h01 h02 h12
  refine ⟨hab, hbd, ?_, fun α hα0 hα1 => ?_⟩
  · have hmem_t : (sort3 l0 l1 l2).2.2 = l0 ∨ (sort3 l0 l1 l2).2.2 = l1 ∨
        (sort3 l0 l1 l2).2.2 = l2 := (hsort_mem _).mp (Or.inr (Or.inr rfl))
    rcases hmem_t with h | h | h <;> rw [h]
    · rw [hl0]; exact hpad_lt _ (List.getElem_mem _)
    · rw [hl1]; exact hpad_lt _ (List.getElem_mem _)
    · rw [hl2]; exact hpad_lt _ (List.getElem_mem _)
  · let t := sort3 l0 l1 l2
    have h1 : ((α t.1.1 == t.1.2) || (α t.2.1.1 == t.2.1.2) || (α t.2.2.1 == t.2.2.2)) = true ↔
        ∃ u, (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧ α u.1 = u.2 := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ((h | h) | h)
        · exact ⟨t.1, Or.inl rfl, h⟩
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), h⟩
        · exact ⟨t.2.2, Or.inr (Or.inr rfl), h⟩
      · rintro ⟨u, rfl | rfl | rfl, h⟩ <;> simp [h]
    rw [h1, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨u, hu, huval⟩
      have hu_l : u = l0 ∨ u = l1 ∨ u = l2 := (hsort_mem u).mp hu
      have hu_pad : u ∈ padded := by
        rcases hu_l with rfl | rfl | rfl
        · rw [hl0]; exact List.getElem_mem _
        · rw [hl1]; exact List.getElem_mem _
        · rw [hl2]; exact List.getElem_mem _
      rcases List.mem_append.mp (List.mem_of_mem_take hu_pad) with hm | hdummy
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
        exact ⟨l, (huniq_mem l).mp hl, huval⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdummy
        rcases hdummy with rfl | rfl
        · simp [hα0] at huval
        · simp [hα1] at huval
    · rintro ⟨l, hlc, hlval⟩
      have hl_map : (V.idxOf l.1 + 2, l.2) ∈ mapped :=
        List.mem_map.mpr ⟨l, (huniq_mem l).mpr hlc, rfl⟩
      have hmlen : mapped.length ≤ 3 := by simp [mapped, huniq_len_le]
      have hl_pad : (V.idxOf l.1 + 2, l.2) ∈ padded := by
        have hidx := List.idxOf_lt_length_iff.mpr hl_map
        have hlt3 : mapped.idxOf (V.idxOf l.1 + 2, l.2) < 3 := by omega
        have hget : padded[mapped.idxOf (V.idxOf l.1 + 2, l.2)]'(by omega) =
            (V.idxOf l.1 + 2, l.2) := by
          simp only [padded, List.getElem_take, List.getElem_append_left hidx,
            List.getElem_idxOf]
        rw [← hget]
        exact List.getElem_mem _
      have hmem3 : ∀ u ∈ padded, u = l0 ∨ u = l1 ∨ u = l2 := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        rw [hpad_len] at hi
        interval_cases i
        · exact Or.inl hl0.symm
        · exact Or.inr (Or.inl hl1.symm)
        · exact Or.inr (Or.inr hl2.symm)
      exact ⟨(V.idxOf l.1 + 2, l.2), (hsort_mem _).mpr (hmem3 _ hl_pad), hlval⟩

private lemma clauseToOps_body_spec {n a b d : ℕ} {pa pb pc : Bool}
    (hab : a < b) (hbd : b < d) (hd : d < n) :
    let sw := (moveSwaps a b d).map mkSwapOp
    let ops := sw ++ [mkEvalOp pa pb pc] ++ sw.reverse
    (∀ op ∈ ops, opValid n op) ∧ applyOps ops id = id ∧
    (∀ α : ℕ → Bool,
      (∀ (s : ℕ) (hs : s < ops.length),
        let op := ops[s]'hs
        let π := applyOps (ops.take s) id
        opIsEval op = true →
        ((α (π 0) == opPa op) || (α (π 1) == opPb op) || (α (π 2) == opPc op)) = true) ↔
      ((α a == pa) || (α b == pb) || (α d == pc)) = true) := by
  dsimp only
  set sw := (moveSwaps a b d).map mkSwapOp with hsw_def
  have hsw_val : ∀ op ∈ sw, opValid n op := by
    rw [hsw_def]
    intro op hop
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hop
    exact Or.inr (mem_moveSwaps_lt hab hbd hd k hk)
  refine ⟨?_, ?_, ?_⟩
  · intro op hop
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hop
    rcases hop with (h | rfl) | h
    · exact hsw_val op h
    · exact Or.inl rfl
    · exact hsw_val op h
  · simp only [applyOps_append, applyOps_cons, applyOps_nil, applyOp_mkEvalOp]
    rw [← applyOps_append, hsw_def]
    exact applyOps_swaps_reverse (moveSwaps a b d) id
  · intro α
    have hsw_eval : ∀ op ∈ sw, opIsEval op = false := by
      rw [hsw_def]
      intro op hop; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hop; rfl
    have hmove : applyOps sw id 0 = a ∧ applyOps sw id 1 = b ∧ applyOps sw id 2 = d :=
      hsw_def ▸ applyOps_moveSwaps hab hbd
    constructor
    · intro hall
      have hs_lt : sw.length < (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse).length := by simp
      have hres := hall sw.length hs_lt
      have hget : (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse)[sw.length]'hs_lt =
          mkEvalOp pa pb pc := by
        simp only [List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self]
        rfl
      have htake : (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse).take sw.length = sw := by
        rw [List.append_assoc, List.take_left]
      rw [hget, htake] at hres
      simpa [hmove.1, hmove.2.1, hmove.2.2] using hres rfl
    · intro hsat s hs hev
      by_cases hlt : s < sw.length
      · have hget : (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse)[s]'hs = sw[s]'hlt := by
          simp only [List.append_assoc, List.getElem_append_left hlt]
        rw [hget] at hev
        have hf := hsw_eval _ (List.getElem_mem hlt)
        rw [hf] at hev; exact absurd hev (by decide)
      · by_cases heq : s = sw.length
        · subst heq
          have hget : (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse)[sw.length]'hs =
              mkEvalOp pa pb pc := by
            simp only [List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self]
            rfl
          have htake : (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse).take sw.length = sw := by
            rw [List.append_assoc, List.take_left]
          rw [hget, htake]
          simpa [hmove.1, hmove.2.1, hmove.2.2] using hsat
        · have hgt : sw.length + 1 ≤ s := by omega
          have hs_rev : s - (sw.length + 1) < sw.reverse.length := by
            simp only [List.length_append, List.length_singleton, List.length_reverse] at hs ⊢
            omega
          have hget : (sw ++ [mkEvalOp pa pb pc] ++ sw.reverse)[s]'hs =
              sw.reverse[s - (sw.length + 1)]'hs_rev := by
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp
          rw [hget] at hev
          have hmem : sw.reverse[s - (sw.length + 1)]'hs_rev ∈ sw :=
            List.mem_reverse.mp (List.getElem_mem hs_rev)
          have hf := hsw_eval _ hmem
          rw [hf] at hev; exact absurd hev (by decide)

private lemma clauseToOps_spec {V : List ℕ} {c : Clause ℕ}
    (hlen : 1 ≤ c.length ∧ c.length ≤ 3) (hV : ∀ l ∈ c, l.1 ∈ V) :
    (∀ op ∈ clauseToOps V c, opValid (V.length + 2) op) ∧
    applyOps (clauseToOps V c) id = id ∧
    (∀ α : ℕ → Bool, α 0 = false → α 1 = false →
      ((∀ (s : ℕ) (hs : s < (clauseToOps V c).length),
        let op := (clauseToOps V c)[s]'hs
        let π := applyOps ((clauseToOps V c).take s) id
        opIsEval op = true →
        ((α (π 0) == opPa op) || (α (π 1) == opPb op) || (α (π 2) == opPc op)) = true) ↔
        c.eval (fun v => α (V.idxOf v + 2)) = true)) := by
  unfold clauseToOps
  by_cases htaut : (c.any fun l => c.contains (l.1, !l.2)) = true
  · simp only [htaut, ↓reduceIte]
    refine ⟨fun _ h => by simp at h, rfl, fun α _ _ => ⟨fun _ => ?_, fun _ _ hs => by simp at hs⟩⟩
    simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at htaut
    obtain ⟨l, hl1, hl2⟩ := htaut
    rw [Clause.eval_eq_true_iff]
    cases hv : α (V.idxOf l.1 + 2) == l.2
    · refine ⟨(l.1, !l.2), hl2, ?_⟩
      cases h2 : α (V.idxOf l.1 + 2) <;> cases h3 : l.2 <;> simp_all
    · refine ⟨l, hl1, ?_⟩
      simpa using hv
  · simp only [htaut, Bool.false_eq_true, ↓reduceIte]
    have hnot_opp : ∀ l ∈ c, (l.1, !l.2) ∉ c := by
      intro l hl hmem
      apply htaut
      rw [List.any_eq_true]
      exact ⟨l, hl, by simpa using hmem⟩
    obtain ⟨hab, hbd, ht_lt, hpad_iff⟩ := paddedClauseTriple_spec hlen hV hnot_opp
    have hbody := clauseToOps_body_spec (pa := (paddedClauseTriple V c).1.2)
      (pb := (paddedClauseTriple V c).2.1.2) (pc := (paddedClauseTriple V c).2.2.2) hab hbd ht_lt
    refine ⟨hbody.1, hbody.2.1, fun α hα0 hα1 => (hbody.2.2 α).trans (hpad_iff α hα0 hα1)⟩

/-- Polynomial-time compiler from arbitrary `3-SAT` instances (`CNF ℕ`) to `RP3SATInstance`. -/
def threeSATToRP3SAT (φ : CNF ℕ) : RP3SATInstance :=
  if !(φ.all fun c => decide (c.length ≤ 3)) || φ.any fun c => c.isEmpty then
    trivUnsatRP3SAT
  else if φ.isEmpty then
    trivSatRP3SAT
  else
    let V := CNF.distinctVars φ
    let ops := initDummyOps ++ φ.flatMap (clauseToOps V)
    compileOps (V.length + 2) ops

/-- Every output of `threeSATToRP3SAT` is a valid nested Rectilinear Planar 3SAT instance. -/
theorem threeSATToRP3SAT_valid (φ : CNF ℕ) : IsValidRP3SAT (threeSATToRP3SAT φ) := by
  unfold threeSATToRP3SAT
  split_ifs with hbad hemp
  · exact trivUnsatRP3SAT_valid
  · exact trivSatRP3SAT_valid
  · simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.isEmpty_iff, not_or, Bool.not_eq_false] at hbad hemp
    obtain ⟨hw, hne_c'⟩ := hbad
    have hne_c : ∀ c ∈ φ, c ≠ [] := fun c hc h => hne_c' ⟨c, hc, h⟩
    have hVne : CNF.distinctVars φ ≠ [] := by
      cases hφ : φ with
      | nil => exact (hemp hφ).elim
      | cons c rest =>
        have hcne : c ≠ [] := hne_c c (by simp [hφ])
        cases hc : c with
        | nil => exact (hcne hc).elim
        | cons l ls =>
          intro hVe
          have hmem : l.1 ∈ CNF.distinctVars φ := by
            rw [CNF.mem_distinctVars, CNF.mem_vars]
            exact ⟨c, by simp [hφ], l.2, by simp [hc]⟩
          rw [hφ, hc] at hmem
          rw [hVe] at hmem; simp at hmem
    have hn : 3 ≤ (CNF.distinctVars φ).length + 2 := by
      have := List.length_pos_of_ne_nil hVne; omega
    apply compileOps_valid hn (by simp [initDummyOps])
    intro op hop
    rcases List.mem_append.mp hop with h1 | h2
    · simp only [initDummyOps, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
    · obtain ⟨c, hc, hopc⟩ := List.mem_flatMap.mp h2
      have hlen : 1 ≤ c.length ∧ c.length ≤ 3 :=
        ⟨List.length_pos_of_ne_nil (hne_c c hc), hw c hc⟩
      have hV : ∀ l ∈ c, l.1 ∈ CNF.distinctVars φ := fun l hl => by
        rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc, l.2, hl⟩
      exact (clauseToOps_spec hlen hV).1 op hopc

/-- Exact satisfiability equivalence of `threeSATToRP3SAT`. -/
theorem threeSATToRP3SAT_mem_RP3SAT_iff (φ : CNF ℕ) :
    threeSATToRP3SAT φ ∈ RP3SAT ↔ φ ∈ ThreeSAT := by
  have hval := threeSATToRP3SAT_valid φ
  rw [mem_RP3SAT_iff, and_iff_right hval]
  unfold threeSATToRP3SAT
  split_ifs with hbad hemp
  · simp only [trivUnsatRP3SAT_unsat, false_iff]
    intro h3
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.isEmpty_iff] at hbad
    rcases hbad with hwide | ⟨c, hc, rfl⟩
    · simp only [List.all_eq_false, decide_eq_true_eq] at hwide
      obtain ⟨c, hc, hgt⟩ := hwide
      exact hgt (h3.1 c hc)
    · obtain ⟨σ, hσ⟩ := h3.2
      have hnil := (CNF.eval_eq_true_iff σ φ).mp hσ [] hc
      simp at hnil
  · simp only [trivSatRP3SAT_sat, true_iff]
    rw [List.isEmpty_iff] at hemp
    subst hemp
    exact ⟨fun _ h => by simp at h, ⟨fun _ => false, by simp⟩⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.isEmpty_iff, not_or, Bool.not_eq_false] at hbad hemp
    obtain ⟨hw, hne_c'⟩ := hbad
    have hne_c : ∀ c ∈ φ, c ≠ [] := fun c hc h => hne_c' ⟨c, hc, h⟩
    let V := CNF.distinctVars φ
    have hVne : V ≠ [] := by
      cases hφ : φ with
      | nil => exact (hemp hφ).elim
      | cons c rest =>
        have hcne : c ≠ [] := hne_c c (by simp [hφ])
        cases hc : c with
        | nil => exact (hcne hc).elim
        | cons l ls =>
          intro hVe
          have hmem : l.1 ∈ V := by
            rw [CNF.mem_distinctVars, CNF.mem_vars]
            exact ⟨c, by simp [hφ], l.2, by simp [hc]⟩
          rw [hVe] at hmem; simp at hmem
    have hn : 3 ≤ V.length + 2 := by have := List.length_pos_of_ne_nil hVne; omega
    let ops := initDummyOps ++ φ.flatMap (clauseToOps V)
    have hne_ops : ops ≠ [] := by simp [ops, initDummyOps]
    have hops_val : ∀ op ∈ ops, opValid (V.length + 2) op := by
      intro op hop
      rcases List.mem_append.mp hop with h1 | h2
      · simp only [initDummyOps, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
      · obtain ⟨c, hc, hopc⟩ := List.mem_flatMap.mp h2
        exact (clauseToOps_spec ⟨List.length_pos_of_ne_nil (hne_c c hc), hw c hc⟩
          (fun l hl => by rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc, l.2, hl⟩)).1
          op hopc
    have hflat_id : ∀ (cs : List (Clause ℕ)), (∀ c ∈ cs, c ∈ φ) →
        applyOps (cs.flatMap (clauseToOps V)) id = id := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        rw [List.flatMap_cons, applyOps_append]
        have hc := hcs c List.mem_cons_self
        have hid := (clauseToOps_spec ⟨List.length_pos_of_ne_nil (hne_c c hc), hw c hc⟩
          (fun l hl => by rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc, l.2, hl⟩)).2.1
        rw [hid]
        exact ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    have hinit_id : ∀ π, applyOps initDummyOps π = π := fun π => by
      simp [initDummyOps]
    have hret : applyOps ops id = id := by
      simp only [ops, applyOps_append, hinit_id]
      exact hflat_id φ fun _ h => h
    -- Helper: flatMap block decomposition for eval steps
    have htake_init : ∀ s ≤ initDummyOps.length, applyOps (ops.take s) id = id := by
      intro s hs
      have heq : ops.take s = initDummyOps.take s := List.take_append_of_le_length hs
      rw [heq]
      have : ∀ (l : List RP3Op), (∀ op ∈ l, opIsEval op = true) → applyOps l id = id := by
        intro l hl
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l op ih =>
          simp only [applyOps_append, applyOps_cons, applyOps_nil]
          rw [ih fun x hx => hl x (by simp [hx]), applyOp_of_isEval (hl op (by simp))]
      exact this _ fun op hop => by
        have h := List.mem_of_mem_take hop
        simp only [initDummyOps, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hblock_decomp : ∀ (cs : List (Clause ℕ)) (hcs : ∀ c ∈ cs, c ∈ φ) (s : ℕ)
        (hs : s < (cs.flatMap (clauseToOps V)).length),
        ∃ c ∈ cs, ∃ (t : ℕ) (ht : t < (clauseToOps V c).length),
          (cs.flatMap (clauseToOps V))[s]'hs = (clauseToOps V c)[t]'ht ∧
          applyOps ((cs.flatMap (clauseToOps V)).take s) id =
            applyOps ((clauseToOps V c).take t) id := by
      intro cs
      induction cs with
      | nil => intro _ _ hs; simp at hs
      | cons c rest ih =>
        intro hcs s hs
        simp only [List.flatMap_cons] at hs ⊢
        by_cases hlt : s < (clauseToOps V c).length
        · refine ⟨c, List.mem_cons_self, s, hlt, List.getElem_append_left hlt, ?_⟩
          rw [List.take_append_of_le_length hlt.le]
        · have hs' : s - (clauseToOps V c).length < (rest.flatMap (clauseToOps V)).length := by
            rw [List.length_append] at hs; omega
          obtain ⟨c', hc', t, ht, hget, htake⟩ :=
            ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) (s - (clauseToOps V c).length) hs'
          refine ⟨c', List.mem_cons_of_mem _ hc', t, ht, ?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]; exact hget
          · rw [List.take_append, applyOps_append]
            have hc_mem := hcs c List.mem_cons_self
            have hc_id : applyOps (clauseToOps V c) id = id :=
              (clauseToOps_spec ⟨List.length_pos_of_ne_nil (hne_c c hc_mem),
                hw c hc_mem⟩ (fun l hl => by
                  rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc_mem, l.2, hl⟩)).2.1
            rw [List.take_of_length_le (l := clauseToOps V c) (Nat.le_of_not_lt hlt), hc_id]
            exact htake
    have hblock_loc : ∀ (cs : List (Clause ℕ)) (hcs : ∀ c ∈ cs, c ∈ φ) {c : Clause ℕ} (hc : c ∈ cs),
        ∃ off : ℕ, off + (clauseToOps V c).length ≤ (cs.flatMap (clauseToOps V)).length ∧
          ∀ (t : ℕ) (ht : t < (clauseToOps V c).length)
              (hlt : off + t < (cs.flatMap (clauseToOps V)).length),
            (cs.flatMap (clauseToOps V))[off + t]'hlt = (clauseToOps V c)[t]'ht ∧
            applyOps ((cs.flatMap (clauseToOps V)).take (off + t)) id =
              applyOps ((clauseToOps V c).take t) id := by
      intro cs
      induction cs with
      | nil => intro _ _ hc; simp at hc
      | cons c0 rest ih =>
        intro hcs c hc
        simp only [List.flatMap_cons]
        rcases List.mem_cons.mp hc with rfl | hcr
        · refine ⟨0, by simp, fun t ht hlt => ?_⟩
          simp only [Nat.zero_add] at hlt ⊢
          exact ⟨List.getElem_append_left ht, by rw [List.take_append_of_le_length ht.le]⟩
        · obtain ⟨off, hoff, hspec⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hcr
          refine ⟨(clauseToOps V c0).length + off, by simp only [List.length_append]; omega,
            fun t ht hlt => ?_⟩
          have hc0 := hcs c0 List.mem_cons_self
          have hc0_id : applyOps (clauseToOps V c0) id = id :=
            (clauseToOps_spec ⟨List.length_pos_of_ne_nil (hne_c c0 hc0),
              hw c0 hc0⟩ (fun l hl => by
                rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c0, hc0, l.2, hl⟩)).2.1
          have hlt' : off + t < (rest.flatMap (clauseToOps V)).length := by omega
          constructor
          · rw [List.getElem_append_right (by omega)]
            have hidx_eq : (clauseToOps V c0).length + off + t - (clauseToOps V c0).length =
                off + t := by omega
            simp only [hidx_eq]
            exact (hspec t ht hlt').1
          · rw [Nat.add_assoc, List.take_append, applyOps_append,
              List.take_of_length_le (l := clauseToOps V c0) (Nat.le_add_right _ _), hc0_id]
            simpa using (hspec t ht hlt').2
    constructor
    · intro hsat
      obtain ⟨α, hα⟩ := compileOps_sat_sound hn hne_ops hops_val hret hsat
      have hα01 : α 0 = false ∧ α 1 = false := by
        apply initDummyOps_sound
        intro s hs
        have hs' : s < ops.length := by simp only [ops, List.length_append]; omega
        have hget : ops[s]'hs' = initDummyOps[s]'hs := List.getElem_append_left hs
        have hres := hα s hs'
        dsimp only at hres
        rw [hget, htake_init s hs.le] at hres
        have hev : opIsEval (initDummyOps[s]'hs) = true := by
          have hs6 : s < 6 := hs
          interval_cases s <;> rfl
        exact hres hev
      refine ⟨hw, ⟨fun v => α (V.idxOf v + 2), ?_⟩⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨off, hoff, hloc⟩ := hblock_loc φ (fun _ h => h) hc
      have hspec := (clauseToOps_spec ⟨List.length_pos_of_ne_nil (hne_c c hc), hw c hc⟩
        (fun l hl => by rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc, l.2, hl⟩)).2.2
        α hα01.1 hα01.2
      rw [← hspec]
      intro t ht
      dsimp only
      intro hev
      have htV : t < (clauseToOps V c).length := ht
      have hlt_flat : off + t < (φ.flatMap (clauseToOps V)).length := by omega
      have hs : initDummyOps.length + (off + t) < ops.length := by
        simp only [ops, List.length_append]; omega
      have hres := hα (initDummyOps.length + (off + t)) hs
      dsimp only at hres
      have hget : ops[initDummyOps.length + (off + t)]'hs = (clauseToOps V c)[t]'htV := by
        simp only [ops]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa using (hloc t htV hlt_flat).1
      have htake : applyOps (ops.take (initDummyOps.length + (off + t))) id =
          applyOps ((clauseToOps V c).take t) id := by
        simp only [ops]
        rw [List.take_append, applyOps_append,
          List.take_of_length_le (l := initDummyOps) (Nat.le_add_right _ _), hinit_id]
        simpa using (hloc t htV hlt_flat).2
      rw [hget, htake] at hres
      exact hres hev
    · rintro ⟨_, ⟨σ, hσ⟩⟩
      let α : ℕ → Bool := fun i => if i < 2 then false else σ (V.getD (i - 2) 0)
      have hα0 : α 0 = false := rfl
      have hα1 : α 1 = false := rfl
      apply compileOps_sat_complete hn hne_ops hops_val hret (α := α)
      intro s hs
      dsimp only
      intro hev
      by_cases hinit : s < initDummyOps.length
      · have hget : ops[s]'hs = initDummyOps[s]'hinit := List.getElem_append_left hinit
        rw [hget, htake_init s hinit.le]
        have hs6 : s < 6 := hinit
        interval_cases s <;> simp [initDummyOps, hα0, hα1]
      · have hs' : s - initDummyOps.length < (φ.flatMap (clauseToOps V)).length := by
          simp only [ops, List.length_append] at hs; omega
        obtain ⟨c, hc, t, ht, hget', htake'⟩ := hblock_decomp φ (fun _ h => h) _ hs'
        have hget : ops[s]'hs = (clauseToOps V c)[t]'ht := by
          simp only [ops]
          rw [List.getElem_append_right (by omega)]
          exact hget'
        have htake : applyOps (ops.take s) id = applyOps ((clauseToOps V c).take t) id := by
          simp only [ops]
          rw [List.take_append, applyOps_append,
            List.take_of_length_le (l := initDummyOps) (Nat.le_of_not_lt hinit), hinit_id]
          exact htake'
        rw [hget] at hev ⊢
        rw [htake]
        have hspec := (clauseToOps_spec ⟨List.length_pos_of_ne_nil (hne_c c hc), hw c hc⟩
          (fun l hl => by rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc, l.2, hl⟩)).2.2
          α hα0 hα1
        have hceval : c.eval (fun v => α (V.idxOf v + 2)) = true := by
          have hσc := (CNF.eval_eq_true_iff σ φ).mp hσ c hc
          rw [Clause.eval_eq_true_iff] at hσc ⊢
          obtain ⟨l, hl, hlv⟩ := hσc
          refine ⟨l, hl, ?_⟩
          have hlV : l.1 ∈ V := by rw [CNF.mem_distinctVars, CNF.mem_vars]; exact ⟨c, hc, l.2, hl⟩
          have hidx := List.idxOf_lt_length_iff.mpr hlV
          dsimp only [α]
          have hnot2 : ¬(V.idxOf l.1 + 2 < 2) := by omega
          simp only [hnot2, ↓reduceIte]
          rw [show V.idxOf l.1 + 2 - 2 = V.idxOf l.1 by omega,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
            List.getElem_idxOf]
          exact hlv
        exact hspec.mpr hceval t ht hev

/-! ### 9. Polynomial-Time Complexity of `threeSATToRP3SAT` and `RP3SAT_npHard` -/

private lemma computableInPolyTime_forceFalseClauses :
    ComputableInPolyTime forceFalseClauses encUnary (encList encRP3SATClause) := by
  change ComputableInPolyTime (fun u => forceFalseClauses u) encUnary (encList encRP3SATClause)
  simp_rw [forceFalseClauses_eq]
  have hu : ComputableInPolyTime (fun u : ℕ => u) encUnary encUnary := ComputableInPolyTime.id'
  have hu1 : ComputableInPolyTime (fun u : ℕ => u + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hu (ComputableInPolyTime.const 1)
  have hu2 : ComputableInPolyTime (fun u : ℕ => u + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hu (ComputableInPolyTime.const 2)
  have hu3 : ComputableInPolyTime (fun u : ℕ => u + 3) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hu (ComputableInPolyTime.const 3)
  have c1 := computableInPolyTime_rp3Clause_mk hu hu1 hu2 (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
    (ComputableInPolyTime.const true) (ComputableInPolyTime.const true)
  have c2 := computableInPolyTime_rp3Clause_mk hu hu1 hu2 (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
  have c3 := computableInPolyTime_rp3Clause_mk hu hu2 hu3 (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true) (ComputableInPolyTime.const true)
  have c4 := computableInPolyTime_rp3Clause_mk hu hu2 hu3 (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const false)
  exact c1.cons' (c2.cons' (c3.cons' (c4.cons' (ComputableInPolyTime.const []))))

private lemma computableInPolyTime_shiftClause :
    ComputableInPolyTime (fun p : ℕ × RP3SATClause => shiftClause p.1 p.2)
      (encPair encUnary encRP3SATClause) encRP3SATClause := by
  let E := encPair encUnary encRP3SATClause
  have hb : ComputableInPolyTime (fun p : ℕ × RP3SATClause => p.1) E encUnary :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : ℕ × RP3SATClause => p.2) E encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  simp_rw [shiftClause_eq]
  exact computableInPolyTime_rp3Clause_mk
    (ComputableInPolyTime.unary_add' hb (computableInPolyTime_rp3Clause_v1.comp hc))
    (ComputableInPolyTime.unary_add' hb (computableInPolyTime_rp3Clause_v2.comp hc))
    (ComputableInPolyTime.unary_add' hb (computableInPolyTime_rp3Clause_v3.comp hc))
    (computableInPolyTime_rp3Clause_height.comp hc)
    (computableInPolyTime_rp3Clause_p1.comp hc)
    (computableInPolyTime_rp3Clause_p2.comp hc)
    (computableInPolyTime_rp3Clause_p3.comp hc)
    (computableInPolyTime_rp3Clause_side.comp hc)

private lemma computableInPolyTime_crossoverClauses :
    ComputableInPolyTime crossoverClauses encUnary (encList encRP3SATClause) := by
  have heq : crossoverClauses = fun b => crossoverTemplate.map (shiftClause b) :=
    funext crossoverClauses_eq_map
  rw [heq]
  exact ComputableInPolyTime.mapWith computableInPolyTime_shiftClause
    ComputableInPolyTime.id' (ComputableInPolyTime.const crossoverTemplate)

private lemma computableInPolyTime_evalBoxClauses :
    ComputableInPolyTime
      (fun p : ℕ × (Bool × (Bool × Bool)) => evalBoxClauses p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encBool (encPair encBool encBool))) (encList encRP3SATClause) := by
  let E := encPair encUnary (encPair encBool (encPair encBool encBool))
  have hb : ComputableInPolyTime (fun p : ℕ × (Bool × (Bool × Bool)) => p.1) E encUnary :=
    ComputableInPolyTime.fst _ _
  have hpa : ComputableInPolyTime (fun p : ℕ × (Bool × (Bool × Bool)) => p.2.1) E encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpb : ComputableInPolyTime (fun p : ℕ × (Bool × (Bool × Bool)) => p.2.2.1) E encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hpc : ComputableInPolyTime (fun p : ℕ × (Bool × (Bool × Bool)) => p.2.2.2) E encBool :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hff1 := computableInPolyTime_forceFalseClauses.comp
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 2))
  have hcr := computableInPolyTime_crossoverClauses.comp
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 6))
  have hff2 := computableInPolyTime_forceFalseClauses.comp
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 55))
  have hc1 := computableInPolyTime_rp3Clause_mk
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 6))
    (ComputableInPolyTime.const 3) hpa (ComputableInPolyTime.const false) hpb
    (ComputableInPolyTime.const true)
  have hc2 := computableInPolyTime_rp3Clause_mk
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 16))
    (ComputableInPolyTime.const 15) (ComputableInPolyTime.const true)
    (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const false)
  have hc3 := computableInPolyTime_rp3Clause_mk
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 40))
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 55))
    (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 59))
    (ComputableInPolyTime.const 15) (ComputableInPolyTime.const true)
    (ComputableInPolyTime.const true) hpc (ComputableInPolyTime.const true)
  have htail := hc1.cons' (hc2.cons' (hc3.cons' (ComputableInPolyTime.const [])))
  have happ := ComputableInPolyTime.listAppend encRP3SATClause
  simp_rw [evalBoxClauses_eq]
  exact happ.comp ((happ.comp ((happ.comp (hff1.prod hcr)).prod hff2)).prod htail)

private lemma computableInPolyTime_evenBotVar :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => evenBotVar p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encRP3Op) encUnary) encUnary := by
  let E := encPair (encPair (encPair encUnary encUnary) encRP3Op) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.1.1.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.1.1.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.1.2) E encRP3Op :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hstr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => 60 + 10 * p.1.1.1)
      E encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn)
  have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => stepBase p.1.1.1 p.1.1.2)
      E encUnary := ComputableInPolyTime.unary_mul' hs hstr
  have hev : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => opIsEval p.1.2) E encBool :=
    (ComputableInPolyTime.fst _ _).comp hop
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => opSwapIdx p.1.2) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hop)
  simp_rw [evenBotVar_eq]
  refine ComputableInPolyTime.ite hev ?_ ?_
  · refine (ComputableInPolyTime.ite (hj.decide_eq' (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.ite (hj.decide_eq' (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 54))
        (ComputableInPolyTime.ite (hj.decide_eq' (ComputableInPolyTime.const 2))
          (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 59))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 60))
            (ComputableInPolyTime.unary_sub' hj (ComputableInPolyTime.const 3)))))).of_enc_eq
      fun p => by simp only [decide_eq_true_eq]
  · refine (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj hk)
      (ComputableInPolyTime.unary_add' hb hj)
      (ComputableInPolyTime.ite (hj.decide_eq' hk)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hb hk) (ComputableInPolyTime.const 10))
        (ComputableInPolyTime.ite
          (hj.decide_eq' (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb hk) (ComputableInPolyTime.const 48))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 47)) hj)))).of_enc_eq
      fun p => by simp only [decide_eq_true_eq]

private lemma computableInPolyTime_evenTopVar :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => evenTopVar p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encRP3Op) encUnary) encUnary := by
  let E := encPair (encPair (encPair encUnary encUnary) encRP3Op) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.1.1.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.1.1.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.1.2) E encRP3Op :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hstr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => 60 + 10 * p.1.1.1)
      E encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn)
  have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => stepBase p.1.1.1 p.1.1.2)
      E encUnary := ComputableInPolyTime.unary_mul' hs hstr
  have hev : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => opIsEval p.1.2) E encBool :=
    (ComputableInPolyTime.fst _ _).comp hop
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RP3Op) × ℕ => opSwapIdx p.1.2) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hop)
  simp_rw [evenTopVar_eq]
  refine ComputableInPolyTime.ite hev ?_ ?_
  · refine (ComputableInPolyTime.ite (hj.decide_eq' (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.ite (hj.decide_eq' (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 6))
        (ComputableInPolyTime.ite (hj.decide_eq' (ComputableInPolyTime.const 2))
          (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 59))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 60))
            (ComputableInPolyTime.unary_sub' hj (ComputableInPolyTime.const 3)))))).of_enc_eq
      fun p => by simp only [decide_eq_true_eq]
  · refine (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj hk)
      (ComputableInPolyTime.unary_add' hb hj)
      (ComputableInPolyTime.ite (hj.decide_eq' hk)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hb hk) (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.ite
          (hj.decide_eq' (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb hk) (ComputableInPolyTime.const 34))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 47)) hj)))).of_enc_eq
      fun p => by simp only [decide_eq_true_eq]

private lemma computableInPolyTime_compileOps :
    ComputableInPolyTime (fun p : ℕ × List RP3Op => compileOps p.1 p.2)
      (encPair encUnary (encList encRP3Op)) encRP3SAT := by
  let E := encPair encUnary (encList encRP3Op)
  have hn : ComputableInPolyTime (fun p : ℕ × List RP3Op => p.1) E encUnary :=
    ComputableInPolyTime.fst _ _
  have hops : ComputableInPolyTime (fun p : ℕ × List RP3Op => p.2) E (encList encRP3Op) :=
    ComputableInPolyTime.snd _ _
  have hS : ComputableInPolyTime (fun p : ℕ × List RP3Op => p.2.length) E encUnary :=
    (ComputableInPolyTime.length_list encRP3Op).comp hops
  have hnv : ComputableInPolyTime (fun p : ℕ × List RP3Op => p.2.length * stepStride p.1)
      E encUnary :=
    ComputableInPolyTime.unary_mul' hS
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn))
  have hzip : ComputableInPolyTime (fun p : ℕ × List RP3Op => p.2.zipIdx)
      E (encList (encPair encRP3Op encUnary)) :=
    (ComputableInPolyTime.zipIdx encRP3Op).comp hops
  have hdropzip : ComputableInPolyTime (fun p : ℕ × List RP3Op => (p.2.drop 1).zipIdx)
      E (encList (encPair encRP3Op encUnary)) :=
    (ComputableInPolyTime.zipIdx encRP3Op).comp
      (ComputableInPolyTime.listDropWithInput hops (ComputableInPolyTime.const 1))
  have hop0 : ComputableInPolyTime
      (fun p : ℕ × List RP3Op => p.2.headD (mkEvalOp false false false)) E encRP3Op :=
    (ComputableInPolyTime.headD (encL := encList encRP3Op) _).comp hops
  have hint : ComputableInPolyTime
      (fun p : ℕ × List RP3Op => p.2.zipIdx.flatMap fun q => stepInternalClauses p.1 q.2 q.1)
      E (encList encRP3SATClause) := by
    apply ComputableInPolyTime.flatMapWithInput hzip
    let E1 := encPair E (encPair encRP3Op encUnary)
    have hn1 : ComputableInPolyTime (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) => r.1.1) E1 encUnary :=
      hn.comp (ComputableInPolyTime.fst _ _)
    have hs1 : ComputableInPolyTime (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) => r.2.2) E1 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hop1 :
        ComputableInPolyTime (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) => r.2.1) E1 encRP3Op :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hb1 : ComputableInPolyTime
        (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) => stepBase r.1.1 r.2.2) E1 encUnary :=
      ComputableInPolyTime.unary_mul' hs1
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn1))
    have hev_cls : ComputableInPolyTime
        (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) =>
          if opIsEval r.2.1 then evalBoxClauses (stepBase r.1.1 r.2.2)
            (opPa r.2.1) (opPb r.2.1) (opPc r.2.1)
          else crossoverClauses (stepBase r.1.1 r.2.2 + opSwapIdx r.2.1))
        E1 (encList encRP3SATClause) :=
      ComputableInPolyTime.ite ((ComputableInPolyTime.fst _ _).comp hop1)
        (computableInPolyTime_evalBoxClauses.comp
          (hb1.prod ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp hop1))))
        (computableInPolyTime_crossoverClauses.comp
          (ComputableInPolyTime.unary_add' hb1
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hop1))))
    have hodd_cls : ComputableInPolyTime
        (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) =>
          (List.range r.1.1).flatMap fun j =>
            forceFalseClauses (oddFTVar r.1.1 r.2.2 j) ++
            forceFalseClauses (oddFBVar r.1.1 r.2.2 j))
        E1 (encList encRP3SATClause) := by
      apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn1)
      let E2 := encPair E1 encUnary
      have hb2 := hb1.comp (ComputableInPolyTime.fst E1 encUnary)
      have hn2 := hn1.comp (ComputableInPolyTime.fst E1 encUnary)
      have hj2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.2)
          E2 encUnary := ComputableInPolyTime.snd _ _
      have hft : ComputableInPolyTime
          (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => oddFTVar q.1.1.1 q.1.2.2 q.2)
          E2 encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hb2 (ComputableInPolyTime.const 60)) hn2)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hj2)
      have hfb : ComputableInPolyTime
          (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => oddFBVar q.1.1.1 q.1.2.2 q.2)
          E2 encUnary :=
        ComputableInPolyTime.unary_add' hft (ComputableInPolyTime.const 5)
      exact (ComputableInPolyTime.listAppend encRP3SATClause).comp
        ((computableInPolyTime_forceFalseClauses.comp hft).prod
          (computableInPolyTime_forceFalseClauses.comp hfb))
    exact (ComputableInPolyTime.listAppend encRP3SATClause).comp (hev_cls.prod hodd_cls)
  have htop : ComputableInPolyTime
      (fun p : ℕ × List RP3Op => p.2.zipIdx.flatMap fun q => stepTopRainbow p.1 q.2 q.1)
      E (encList encRP3SATClause) := by
    apply ComputableInPolyTime.flatMapWithInput hzip
    let E1 := encPair E (encPair encRP3Op encUnary)
    have hn1 : ComputableInPolyTime (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) => r.1.1) E1 encUnary :=
      hn.comp (ComputableInPolyTime.fst _ _)
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn1)
    let E2 := encPair E1 encUnary
    have hn2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.1.1.1)
        E2 encUnary := hn1.comp (ComputableInPolyTime.fst E1 encUnary)
    have hs2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.1.2.2)
        E2 encUnary := ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
          (ComputableInPolyTime.fst E1 encUnary)
    have hop2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.1.2.1)
        E2 encRP3Op := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
          (ComputableInPolyTime.fst E1 encUnary)
    have hk2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.2)
        E2 encUnary := ComputableInPolyTime.snd E1 encUnary
    have hb2 := ComputableInPolyTime.unary_mul' hs2
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn2))
    have hidx := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hn2 (ComputableInPolyTime.const 1)) hk2
    have hv1 := computableInPolyTime_evenTopVar.comp (((hn2.prod hs2).prod hop2).prod hidx)
    have hv2 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hb2 (ComputableInPolyTime.const 60)) hn2)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hk2)
    have hv3 := ComputableInPolyTime.unary_add' hv2 (ComputableInPolyTime.const 4)
    have hh := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 20) hk2
    exact computableInPolyTime_rp3Clause_mk hv1 hv2 hv3 hh
      (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const true)
  have hbot : ComputableInPolyTime
      (fun p : ℕ × List RP3Op => (p.2.drop 1).zipIdx.flatMap fun q => stepBotRainbow p.1 q.2 q.1)
      E (encList encRP3SATClause) := by
    apply ComputableInPolyTime.flatMapWithInput hdropzip
    let E1 := encPair E (encPair encRP3Op encUnary)
    have hn1 : ComputableInPolyTime (fun r : (ℕ × List RP3Op) × (RP3Op × ℕ) => r.1.1) E1 encUnary :=
      hn.comp (ComputableInPolyTime.fst _ _)
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn1)
    let E2 := encPair E1 encUnary
    have hn2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.1.1.1)
        E2 encUnary := hn1.comp (ComputableInPolyTime.fst E1 encUnary)
    have hs2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.1.2.2)
        E2 encUnary := ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
          (ComputableInPolyTime.fst E1 encUnary)
    have hop2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.1.2.1)
        E2 encRP3Op := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
          (ComputableInPolyTime.fst E1 encUnary)
    have hk2 : ComputableInPolyTime (fun q : ((ℕ × List RP3Op) × (RP3Op × ℕ)) × ℕ => q.2)
        E2 encUnary := ComputableInPolyTime.snd E1 encUnary
    have hb2 := ComputableInPolyTime.unary_mul' hs2
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn2))
    have hidx := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hn2 (ComputableInPolyTime.const 1)) hk2
    have hft := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hb2 (ComputableInPolyTime.const 60)) hn2)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hidx)
    have hv1 := ComputableInPolyTime.unary_add' hft (ComputableInPolyTime.const 4)
    have hv2 := ComputableInPolyTime.unary_add' hft (ComputableInPolyTime.const 5)
    have hs2' := ComputableInPolyTime.unary_add' hs2 (ComputableInPolyTime.const 1)
    have hv3 := computableInPolyTime_evenBotVar.comp (((hn2.prod hs2').prod hop2).prod hk2)
    have hh := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 20) hk2
    exact computableInPolyTime_rp3Clause_mk hv1 hv2 hv3 hh
      (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
  have hclose : ComputableInPolyTime
      (fun p : ℕ × List RP3Op =>
        closingBotRainbow p.1 p.2.length (p.2.headD (mkEvalOp false false false)))
      E (encList encRP3SATClause) := by
    simp_rw [closingBotRainbow_eq]
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    let E1 := encPair E encUnary
    have hn1 : ComputableInPolyTime (fun q : (ℕ × List RP3Op) × ℕ => q.1.1) E1 encUnary :=
      hn.comp (ComputableInPolyTime.fst E encUnary)
    have hS1 : ComputableInPolyTime (fun q : (ℕ × List RP3Op) × ℕ => q.1.2.length) E1 encUnary :=
      hS.comp (ComputableInPolyTime.fst E encUnary)
    have hop01 : ComputableInPolyTime
        (fun q : (ℕ × List RP3Op) × ℕ => q.1.2.headD (mkEvalOp false false false)) E1 encRP3Op :=
      hop0.comp (ComputableInPolyTime.fst E encUnary)
    have hk1 : ComputableInPolyTime (fun q : (ℕ × List RP3Op) × ℕ => q.2) E1 encUnary :=
      ComputableInPolyTime.snd E encUnary
    have hidx := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hn1 (ComputableInPolyTime.const 1)) hk1
    have hv1 := computableInPolyTime_evenBotVar.comp
      (((hn1.prod (ComputableInPolyTime.const 0)).prod hop01).prod hidx)
    have hSsub := ComputableInPolyTime.unary_sub' hS1 (ComputableInPolyTime.const 1)
    have hb_last := ComputableInPolyTime.unary_mul' hSsub
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 60)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hn1))
    have hv2 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hb_last (ComputableInPolyTime.const 60)) hn1)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hk1)
    have hv3 := ComputableInPolyTime.unary_add' hv2 (ComputableInPolyTime.const 4)
    have hh := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 20) hn1) hk1
    exact computableInPolyTime_rp3Clause_mk hv1 hv2 hv3 hh
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const false) (ComputableInPolyTime.const false)
  have happ := ComputableInPolyTime.listAppend encRP3SATClause
  have hall := happ.comp ((happ.comp ((happ.comp (hint.prod htop)).prod hbot)).prod hclose)
  exact computableInPolyTime_rp3_mk hnv hall

private lemma computableInPolyTime_slideDownSwaps :
    ComputableInPolyTime (fun p : ℕ × ℕ => slideDownSwaps p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  unfold slideDownSwaps
  apply ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)))
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_sort2 :
    ComputableInPolyTime sort2
      (encPair (encPair encUnary encBool) (encPair encUnary encBool))
      (encPair (encPair encUnary encBool) (encPair encUnary encBool)) := by
  let encU := encPair encUnary encBool
  let E := encPair encU encU
  have hx : ComputableInPolyTime (fun p : (ℕ × Bool) × (ℕ × Bool) => p.1) E encU :=
    ComputableInPolyTime.fst _ _
  have hy : ComputableInPolyTime (fun p : (ℕ × Bool) × (ℕ × Bool) => p.2) E encU :=
    ComputableInPolyTime.snd _ _
  unfold sort2
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_le' ((ComputableInPolyTime.fst _ _).comp hx)
      ((ComputableInPolyTime.fst _ _).comp hy))
    (hx.prod hy) (hy.prod hx)

private lemma computableInPolyTime_sort3 :
    ComputableInPolyTime
      (fun t : (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)) => sort3 t.1 t.2.1 t.2.2)
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool)))
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
  let encU := encPair encUnary encBool
  let Es := encPair encU (encPair encU encU)
  have hx : ComputableInPolyTime (fun t : (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)) => t.1)
      Es encU := ComputableInPolyTime.fst _ _
  have hy : ComputableInPolyTime (fun t : (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)) => t.2.1)
      Es encU := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hz : ComputableInPolyTime (fun t : (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)) => t.2.2)
      Es encU := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hp1 := computableInPolyTime_sort2.comp (hx.prod hy)
  have hp2 := computableInPolyTime_sort2.comp (((ComputableInPolyTime.snd _ _).comp hp1).prod hz)
  have hp3 := computableInPolyTime_sort2.comp
    (((ComputableInPolyTime.fst _ _).comp hp1).prod ((ComputableInPolyTime.fst _ _).comp hp2))
  unfold sort3
  exact ((ComputableInPolyTime.fst _ _).comp hp3).prod
    (((ComputableInPolyTime.snd _ _).comp hp3).prod ((ComputableInPolyTime.snd _ _).comp hp2))

private lemma polyTime_of_fun_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encIn encOut :=
  (funext h) ▸ hg

private lemma computableInPolyTime_paddedClauseTriple :
    ComputableInPolyTime (fun p : List ℕ × Clause ℕ => paddedClauseTriple p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
  let encL := encPair encNat encBool
  let encU := encPair encUnary encBool
  let E := encPair (encList encNat) (encList encL)
  have hV : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => p.1) E (encList encNat) :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => p.2) E (encList encL) :=
    ComputableInPolyTime.snd _ _
  have huniq : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ => p.2.eraseDupsBy (fun a b => decide (a = b)))
      E (encList encL) := by
    apply ComputableInPolyTime.eraseDupsByWithInput hc
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).decide_eq'
      (ComputableInPolyTime.snd _ _)
  have hmapped : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ =>
        (p.2.eraseDupsBy (fun a b => decide (a = b))).map fun l => (p.1.idxOf l.1 + 2, l.2))
      E (encList encU) := by
    apply ComputableInPolyTime.mapWithInput huniq
    let E1 := encPair E encL
    have hV1 := hV.comp (ComputableInPolyTime.fst E encL)
    have hl1 : ComputableInPolyTime (fun q : (List ℕ × Clause ℕ) × Literal ℕ => q.2) E1 encL :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.idxOfWithInput hV1 ((ComputableInPolyTime.fst _ _).comp hl1))
      (ComputableInPolyTime.const 2)).prod ((ComputableInPolyTime.snd _ _).comp hl1)
  let fpad : List ℕ × Clause ℕ → List (ℕ × Bool) := fun p =>
    (((p.2.eraseDupsBy (fun a b => decide (a = b))).map
      fun l : Literal ℕ => (p.1.idxOf l.1 + 2, l.2)) ++ [(0, true), (1, true)]).take 3
  have hpadded : ComputableInPolyTime fpad E (encList encU) :=
    ComputableInPolyTime.listTakeWithInput
      ((ComputableInPolyTime.listAppend encU).comp
        (hmapped.prod (ComputableInPolyTime.const [(0, true), (1, true)])))
      (ComputableInPolyTime.const 3)
  have hl0 := ComputableInPolyTime.listGetDWithInput hpadded (ComputableInPolyTime.const 0)
    (0, true)
  have hl1 := ComputableInPolyTime.listGetDWithInput hpadded (ComputableInPolyTime.const 1)
    (1, true)
  have hl2 := ComputableInPolyTime.listGetDWithInput hpadded (ComputableInPolyTime.const 2)
    (2, true)
  exact polyTime_of_fun_eq (computableInPolyTime_sort3.comp (hl0.prod (hl1.prod hl2))) fun p => by
    simp only [paddedClauseTriple, fpad, Function.comp_apply]

private lemma computableInPolyTime_clauseToOps :
    ComputableInPolyTime (fun p : List ℕ × Clause ℕ => clauseToOps p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encBool))) (encList encRP3Op) := by
  let encL := encPair encNat encBool
  let E := encPair (encList encNat) (encList encL)
  have hc : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => p.2) E (encList encL) :=
    ComputableInPolyTime.snd _ _
  have htaut : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ => p.2.any fun l => p.2.contains (l.1, !l.2)) E encBool := by
    apply ComputableInPolyTime.anyWithInput hc
    let E1 := encPair E encL
    have hc1 := hc.comp (ComputableInPolyTime.fst E encL)
    have hl1 : ComputableInPolyTime (fun q : (List ℕ × Clause ℕ) × Literal ℕ => q.2) E1 encL :=
      ComputableInPolyTime.snd _ _
    have hopp : ComputableInPolyTime
        (fun q : (List ℕ × Clause ℕ) × Literal ℕ => (q.2.1, !q.2.2)) E1 encL :=
      ((ComputableInPolyTime.fst _ _).comp hl1).prod
        (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd _ _).comp hl1))
    exact ComputableInPolyTime.contains hc1 hopp
  have hsort := computableInPolyTime_paddedClauseTriple
  have ha1 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hsort)
  have ha2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hsort)
  have hb1 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsort))
  have hb2 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsort))
  have hd1 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hsort))
  have hd2 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hsort))
  have hsw_nat : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ =>
        let t := paddedClauseTriple p.1 p.2
        moveSwaps t.1.1 t.2.1.1 t.2.2.1) E (encList encUnary) := by
    have h1 := computableInPolyTime_slideDownSwaps.comp ((ComputableInPolyTime.const 0).prod ha1)
    have h2 := computableInPolyTime_slideDownSwaps.comp
      ((ComputableInPolyTime.const 1).prod
        (ComputableInPolyTime.unary_sub' hb1 (ComputableInPolyTime.const 1)))
    have h3 := computableInPolyTime_slideDownSwaps.comp
      ((ComputableInPolyTime.const 2).prod
        (ComputableInPolyTime.unary_sub' hd1 (ComputableInPolyTime.const 2)))
    have happN := ComputableInPolyTime.listAppend encUnary
    exact polyTime_of_fun_eq (happN.comp ((happN.comp (h1.prod h2)).prod h3)) fun p => by
      simp only [moveSwaps, Function.comp_apply]
  have hmkSwap : ComputableInPolyTime mkSwapOp encUnary encRP3Op :=
    ((ComputableInPolyTime.const false).prod
      (ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const false))))).of_enc_eq
      fun _ => rfl
  have hsw : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ =>
        let t := paddedClauseTriple p.1 p.2
        (moveSwaps t.1.1 t.2.1.1 t.2.2.1).map mkSwapOp) E (encList encRP3Op) :=
    ComputableInPolyTime.mapWithInput (f := fun _ => mkSwapOp) hsw_nat
      (polyTime_of_fun_eq (hmkSwap.comp (ComputableInPolyTime.snd E encUnary)) fun _ => rfl)
  have hevOp : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ =>
        let t := paddedClauseTriple p.1 p.2
        [mkEvalOp t.1.2 t.2.1.2 t.2.2.2]) E (encList encRP3Op) := by
    have hmk : ComputableInPolyTime
        (fun p : List ℕ × Clause ℕ =>
          let t := paddedClauseTriple p.1 p.2
          mkEvalOp t.1.2 t.2.1.2 t.2.2.2) E encRP3Op :=
      ((ComputableInPolyTime.const (encOut := encBool) true).prod
        ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
          (ha2.prod (hb2.prod hd2)))).of_enc_eq fun _ => rfl
    exact hmk.cons' (ComputableInPolyTime.const [])
  have hsw_rev := (ComputableInPolyTime.listReverse encRP3Op).comp hsw
  have happO := ComputableInPolyTime.listAppend encRP3Op
  have hbody := happO.comp ((happO.comp (hsw.prod hevOp)).prod hsw_rev)
  have hite := ComputableInPolyTime.ite htaut (ComputableInPolyTime.const []) hbody
  exact polyTime_of_fun_eq hite fun p => by
    simp only [clauseToOps, Function.comp_apply]

/-- `threeSATToRP3SAT` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_threeSATToRP3SAT :
    ComputableInPolyTime threeSATToRP3SAT encCNF encRP3SAT := by
  have hcnf_list : ComputableInPolyTime (fun φ : CNF ℕ => φ)
      encCNF (encList (encList (encPair encNat encBool))) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hwide : ComputableInPolyTime
      (fun φ : CNF ℕ => !(φ.all fun c => decide (c.length ≤ 3))) encCNF encBool :=
    polyTime_of_fun_eq (ComputableInPolyTime.bool_not.comp (computableInPolyTime_all_length_le 3))
      fun _ => rfl
  have hemp_c :
      ComputableInPolyTime (fun φ : CNF ℕ => φ.any fun c => c.isEmpty) encCNF encBool := by
    apply ComputableInPolyTime.anyWithInput hcnf_list
    exact polyTime_of_fun_eq
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encCNF (encList (encPair encNat encBool))))
      fun _ => rfl
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool :=
    polyTime_of_fun_eq
      ((ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))).comp hcnf_list)
      fun _ => rfl
  have hV := SAT.computableInPolyTime_distinctVars
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => (CNF.distinctVars φ).length + 2)
      encCNF encUnary :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list encNat).comp hV) (ComputableInPolyTime.const 2))
      fun _ => rfl
  have hflat : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.flatMap (clauseToOps (CNF.distinctVars φ))) encCNF (encList encRP3Op) :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.flatMapWith computableInPolyTime_clauseToOps hV hcnf_list)
      fun _ => rfl
  have hops : ComputableInPolyTime
      (fun φ : CNF ℕ => initDummyOps ++ φ.flatMap (clauseToOps (CNF.distinctVars φ)))
      encCNF (encList encRP3Op) :=
    polyTime_of_fun_eq
      ((ComputableInPolyTime.listAppend encRP3Op).comp
        ((ComputableInPolyTime.const initDummyOps).prod hflat))
      fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        compileOps ((CNF.distinctVars φ).length + 2)
          (initDummyOps ++ φ.flatMap (clauseToOps (CNF.distinctVars φ))))
      encCNF encRP3SAT :=
    polyTime_of_fun_eq (computableInPolyTime_compileOps.comp (hn.prod hops)) fun _ => rfl
  have hite := ComputableInPolyTime.ite (hwide.bool_or' hemp_c)
    (ComputableInPolyTime.const trivUnsatRP3SAT)
    (ComputableInPolyTime.ite hemp (ComputableInPolyTime.const trivSatRP3SAT) hbody)
  exact polyTime_of_fun_eq hite fun φ => by
    unfold threeSATToRP3SAT
    rfl

/-- Polynomial-time many-one reduction from `ThreeSAT` to `RP3SAT`. -/
theorem polyTimeReducible_ThreeSAT_RP3SAT :
    PolyTimeReducible encCNF encRP3SAT ThreeSAT RP3SAT :=
  ⟨threeSATToRP3SAT, computableInPolyTime_threeSATToRP3SAT,
    fun φ => (threeSATToRP3SAT_mem_RP3SAT_iff φ).symm⟩

/-- **Knuth–Raghunathan (1992)**: Rectilinear Planar 3SAT (`RP3SAT`) is unconditionally NP-hard
under standard Lean axioms. -/
theorem RP3SAT_npHard : NPHard encRP3SAT RP3SAT :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_RP3SAT

end Papers.arxiv_1809_07214

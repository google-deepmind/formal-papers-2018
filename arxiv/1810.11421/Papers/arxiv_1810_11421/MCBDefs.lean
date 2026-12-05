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

public import Papers.arxiv_1810_11421.Tsukiyama
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Crossing Biclique Enumeration (`MCB`): Definitions and Bag Invariants

This module defines the `MCB` algorithm (Appendix C, `app:mcb`, `main.tex:969-1051`) of Kloster,
Sullivan, and van der Poel (`arXiv:1810.11421`) together with its exact bag invariant,
prefix-antichain invariant, and single-bag expansion specification. Headline correctness and
complexity theorems (`thm:mcb-correctness`, `thm:mcb-complexity`) are proved in
`Papers.arxiv_1810_11421.MCB`.

## Main definitions

- `Papers.arxiv_1810_11421.MCBBlueprint`, `Papers.arxiv_1810_11421.MCBBag`,
  `Papers.arxiv_1810_11421.MCBResult`: blueprint, bag, and result records for `MCB`.
- `Papers.arxiv_1810_11421.mcbNextIdx`, `Papers.arxiv_1810_11421.mcbFutureMax`,
  `Papers.arxiv_1810_11421.mcbExpandBps`, `Papers.arxiv_1810_11421.mcbExpandBagAux`,
  `Papers.arxiv_1810_11421.mcbWorklist`, `Papers.arxiv_1810_11421.mcbFilterInit`,
  `Papers.arxiv_1810_11421.mcbInitAux`, `Papers.arxiv_1810_11421.mcbRun`:
  `TimeM`-instrumented `MCB` implementation.
- `Papers.arxiv_1810_11421.ValidMCBBag`, `Papers.arxiv_1810_11421.PrefixAntichain`:
  exact structural bag and worklist invariants.

## Main results

- `Papers.arxiv_1810_11421.validMCBBag_bp_canonical`: canonical MCB associated to any blueprint
  in a valid bag.
- `Papers.arxiv_1810_11421.mcbExpandBagAux_spec`: exact single-bag expansion specification.
- `Papers.arxiv_1810_11421.mcbWorklist_time_eq`: exact tick accounting for the worklist phase.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section MCBDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A blueprint inside an `MCB` bag (`main.tex:986, 995`), storing `CC_I`, `CC_O`, and the
`next` index in the enclosing bag's candidate list `S_W` (`none` represents `∞`). -/
@[ext] structure MCBBlueprint (V : Type*) where
  /-- Current right-side vertex set `CC_I ⊆ Y ∩ C(S_I)`. -/
  ccI : Finset V
  /-- Excluded common neighbors `CC_O = (Y ∩ C(S_I)) \ CC_I`. -/
  ccO : Finset V
  /-- First index in `S_W` completely connected to `CC_I` (`none` for `∞`). -/
  nextIdx : Option ℕ
  deriving DecidableEq

/-- A bag in `MCB` (`main.tex:985, 991`), sharing `S_I`, `S_W`, and `S_P` across all blueprints
it holds. -/
@[ext] structure MCBBag (V : Type*) where
  /-- Ordered left-side vertices `S_I` in the fixed ordering `xs` of `X`. -/
  sI : List V
  /-- Remaining candidate suffix `S_W` of `xs` after `S_I`. -/
  sW : List V
  /-- Previously considered vertices `S_P = X \ (S_I ∪ S_W)`. -/
  sP : Finset V
  /-- Future-maximal blueprints stored at this bag. -/
  bps : List (MCBBlueprint V)

/-- Output and resource-accounting record returned by `mcbRun`. -/
@[ext] structure MCBResult (V : Type*) where
  /-- Enumerated maximal crossing bicliques `(A, B)` with `A ⊆ X`, `B ⊆ Y`. -/
  mcbs : List (Finset V × Finset V)
  /-- Maximum number of blueprints simultaneously stored in the worklist `T`. -/
  peakBlueprints : ℕ
  /-- Total number of non-pruned blueprint expansion steps executed. -/
  totalExpansions : ℕ

/-- Index in `sW` of the first vertex completely connected to `ccI` (`none` represents `∞`). -/
def mcbNextIdx (G : SimpleGraph V) [DecidableRel G.Adj] (sW : List V) (ccI : Finset V) : Option ℕ :=
  sW.findIdx? fun w ↦ decide (w ∈ commonNeigh G ccI)

/-- Future-maximality test for `MCB` (`main.tex:873-877, 988`): conditions (i) `S_P ∩ C(CC_I) = ∅`
and (ii) `CC_O ∩ I(CC_I) = ∅`. -/
def mcbFutureMax (G : SimpleGraph V) [DecidableRel G.Adj] (sP ccI ccO : Finset V) : Bool :=
  decide (∀ x ∈ sP, x ∉ commonNeigh G ccI) && decide (∀ y ∈ ccO, y ∉ indepFrom G ccI)

/-- Expand all blueprints in a bag with a single vertex `w = sW[j]` (`main.tex:995-1002`),
pruning blueprints with `next < j`, deduplicating `CC_I'` via `seen`, and charging `costExp`
ticks per non-pruned expansion. -/
def mcbExpandBps (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' : Finset V) (j : ℕ) :
    List (MCBBlueprint V) → Finset (Finset V) →
    TimeM ℕ (List (MCBBlueprint V) × List (Finset V × Finset V) × ℕ)
  | [], _ => pure ([], [], 0)
  | P :: Ps, seen =>
    let skip : Bool :=
      match P.nextIdx with
      | none => false
      | some j₀ => decide (j₀ < j)
    if skip then
      mcbExpandBps G costExp sI w sW' sP' j Ps seen
    else do
      TimeM.tick costExp
      let ccI' := P.ccI.filter fun y ↦ G.Adj w y
      let ccO' := P.ccO.filter fun y ↦ G.Adj w y
      if ccI'.Nonempty ∧ mcbFutureMax G sP' ccI' ccO' = true ∧ ccI' ∉ seen then
        let next' := mcbNextIdx G sW' ccI'
        let bp' : MCBBlueprint V := ⟨ccI', ccO', next'⟩
        let (bpsRest, outRest, expRest) ←
          mcbExpandBps G costExp sI w sW' sP' j Ps (insert ccI' seen)
        let out' := if next' = none then (insert w sI.toFinset, ccI') :: outRest else outRest
        pure (bp' :: bpsRest, out', expRest + 1)
      else
        let (bpsRest, outRest, expRest) ←
          mcbExpandBps G costExp sI w sW' sP' j Ps seen
        pure (bpsRest, outRest, expRest + 1)

/-- Branch on a bag with every vertex in its remaining suffix `rem` (`main.tex:991-1003`). -/
def mcbExpandBagAux (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (MCBBlueprint V)) :
    List V → ℕ → Finset V →
    TimeM ℕ (List (MCBBag V) × List (Finset V × Finset V) × ℕ)
  | [], _, _ => pure ([], [], 0)
  | w :: ws, j, sPcur => do
      let (cbps, out1, exp1) ← mcbExpandBps G costExp sI w ws sPcur j bps ∅
      let (cbags, out2, exp2) ← mcbExpandBagAux G costExp sI bps ws (j + 1) (insert w sPcur)
      let bags := if cbps.isEmpty then cbags else ⟨sI ++ [w], ws, sPcur, cbps⟩ :: cbags
      pure (bags, out1 ++ out2, exp1 + exp2)

/-- Each bag expansion strictly decreases the exponential suffix-length weight `∑ 2 ^ |S_W|`. -/
theorem mcbExpandBagAux_weight_lt (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (MCBBlueprint V)) :
    ∀ (rem : List V) (j : ℕ) (sPcur : Finset V),
      ((mcbExpandBagAux G costExp sI bps rem j sPcur).ret.1.map fun b ↦ 2 ^ b.sW.length).sum <
        2 ^ rem.length := by
  intro rem
  induction rem with
  | nil =>
    intro j sPcur
    simp [mcbExpandBagAux]
  | cons w ws ih =>
    intro j sPcur
    dsimp [mcbExpandBagAux]
    have hrec := ih (j + 1) (insert w sPcur)
    split_ifs
    · have hpow : 2 ^ ws.length ≤ 2 ^ (ws.length + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      omega
    · simp only [List.map_cons, List.sum_cons, pow_succ]
      omega

/-- Worklist expansion loop of `MCB` (`main.tex:991-1003`). Terminates because replacing a bag of
weight `2 ^ |S_W|` by its child bags strictly decreases `∑ 2 ^ |S_W|`. -/
def mcbWorklist (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (T : List (MCBBag V)) : TimeM ℕ (MCBResult V) :=
  match T with
  | [] => pure ⟨[], 0, 0⟩
  | H :: Trest =>
    let step := mcbExpandBagAux G costExp H.sI H.bps H.sW 0 H.sP
    let res2 := mcbWorklist G costExp (step.ret.1 ++ Trest)
    let curBps := ((H :: Trest).map fun b ↦ b.bps.length).sum
    ⟨⟨step.ret.2.1 ++ res2.ret.mcbs,
      max curBps res2.ret.peakBlueprints,
      step.ret.2.2 + res2.ret.totalExpansions⟩,
     step.time + res2.time⟩
termination_by (T.map fun b ↦ 2 ^ b.sW.length).sum
decreasing_by
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have hlt := mcbExpandBagAux_weight_lt G costExp H.sI H.bps H.sW 0 H.sP
  omega

/-- Reduction lemma for `mcbWorklist` on the empty worklist. -/
theorem mcbWorklist_nil (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ) :
    mcbWorklist G costExp ([] : List (MCBBag V)) = pure ⟨[], 0, 0⟩ := by
  rw [mcbWorklist]

/-- Reduction lemma for `mcbWorklist` on a nonempty worklist `H :: Trest`. -/
theorem mcbWorklist_cons (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (H : MCBBag V) (Trest : List (MCBBag V)) :
    let step := mcbExpandBagAux G costExp H.sI H.bps H.sW 0 H.sP
    let res2 := mcbWorklist G costExp (step.ret.1 ++ Trest)
    let curBps := ((H :: Trest).map fun b ↦ b.bps.length).sum
    mcbWorklist G costExp (H :: Trest) =
      ⟨⟨step.ret.2.1 ++ res2.ret.mcbs,
        max curBps res2.ret.peakBlueprints,
        step.ret.2.2 + res2.ret.totalExpansions⟩,
       step.time + res2.time⟩ := by
  dsimp only
  conv_lhs => rw [mcbWorklist]

/-- Filter Tsukiyama MISs of `Y ∩ N(v)` for future-maximality during initialization
(`main.tex:988`). -/
def mcbFilterInit (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (sW : List V) (sP neighYset : Finset V) :
    List (Finset V) → List (MCBBlueprint V) × List (Finset V × Finset V)
  | [] => ([], [])
  | I :: Is =>
      let (bps, outs) := mcbFilterInit G v sW sP neighYset Is
      if I.Nonempty ∧ ∀ x ∈ sP, x ∉ commonNeigh G I then
        let nextIdx := mcbNextIdx G sW I
        let bp : MCBBlueprint V := ⟨I, neighYset \ I, nextIdx⟩
        let outs' := if nextIdx = none then ({v}, I) :: outs else outs
        (bp :: bps, outs')
      else
        (bps, outs)

/-- Initialization phase of `MCB` (`main.tex:985-989`): for each `v ∈ xs` in order, enumerate all
MISs of `G[Y ∩ N(v)]` via `tsukiyamaMIS` and build initial bag `r_v`. -/
def mcbInitAux (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ) (ys : List V) :
    List V → Finset V → TimeM ℕ (List (MCBBag V) × List (Finset V × Finset V))
  | [], _ => pure ([], [])
  | v :: vs, sPcur => do
      let neighY := ys.filter fun y ↦ decide (G.Adj v y)
      let misList ← tsukiyamaMIS G costStep neighY
      let (bps, out1) := mcbFilterInit G v vs sPcur neighY.toFinset misList
      let (bags2, out2) ← mcbInitAux G costStep ys vs (insert v sPcur)
      let bags := if bps.isEmpty then bags2 else ⟨[v], vs, sPcur, bps⟩ :: bags2
      pure (bags, out1 ++ out2)

/-- Reduction lemma for `mcbInitAux` on the empty list. -/
theorem mcbInitAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    (ys : List V) (sPcur : Finset V) :
    mcbInitAux G costStep ys [] sPcur = pure ([], []) := by
  simp [mcbInitAux]

/-- Reduction lemma for `mcbInitAux` on a cons list. -/
theorem mcbInitAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    (ys : List V) (v : V) (vs : List V) (sPcur : Finset V) :
    mcbInitAux G costStep ys (v :: vs) sPcur =
      (do
        let neighY := ys.filter fun y ↦ decide (G.Adj v y)
        let misList ← tsukiyamaMIS G costStep neighY
        let (bps, out1) := mcbFilterInit G v vs sPcur neighY.toFinset misList
        let (bags2, out2) ← mcbInitAux G costStep ys vs (insert v sPcur)
        let bags := if bps.isEmpty then bags2 else ⟨[v], vs, sPcur, bps⟩ :: bags2
        pure (bags, out1 ++ out2)) := by
  rw [mcbInitAux]

/-- Full `MCB` algorithm (Appendix C, `main.tex:982-1003`) on instance
`(G, xs.toFinset, ys.toFinset)` using Tsukiyama step cost `costStep` and blueprint expansion cost
`costExp`. -/
def mcbRun (G : SimpleGraph V) [DecidableRel G.Adj] (costStep costExp : ℕ)
    (xs ys : List V) : TimeM ℕ (MCBResult V) := do
  let (initBags, initOut) ← mcbInitAux G costStep ys xs ∅
  let res ← mcbWorklist G costExp initBags
  pure ⟨initOut ++ res.mcbs, res.peakBlueprints, res.totalExpansions⟩

/-- Return-value decomposition of `mcbRun` into initialization and worklist phases. -/
theorem mcbRun_ret (G : SimpleGraph V) [DecidableRel G.Adj] (costStep costExp : ℕ)
    (xs ys : List V) :
    let initOut := mcbInitAux G costStep ys xs ∅
    let res := mcbWorklist G costExp initOut.ret.1
    (mcbRun G costStep costExp xs ys).ret =
      ⟨initOut.ret.2 ++ res.ret.mcbs, res.ret.peakBlueprints, res.ret.totalExpansions⟩ := by
  dsimp [mcbRun]

/-- Time decomposition of `mcbRun` into initialization and worklist phases. -/
theorem mcbRun_time (G : SimpleGraph V) [DecidableRel G.Adj] (costStep costExp : ℕ)
    (xs ys : List V) :
    let initOut := mcbInitAux G costStep ys xs ∅
    (mcbRun G costStep costExp xs ys).time =
      initOut.time + (mcbWorklist G costExp initOut.ret.1).time := by
  dsimp [mcbRun]

end MCBDefs

section MCBInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Exact time accounting for expansion phase -/

private theorem mcbExpandBps_time_eq (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' : Finset V) (j : ℕ) :
    ∀ (bps : List (MCBBlueprint V)) (seen : Finset (Finset V)),
      (mcbExpandBps G costExp sI w sW' sP' j bps seen).time =
        (mcbExpandBps G costExp sI w sW' sP' j bps seen).ret.2.2 * costExp := by
  intro bps
  induction bps with
  | nil => intro seen; simp [mcbExpandBps]
  | cons P Ps ih =>
    intro seen
    dsimp [mcbExpandBps]
    by_cases hskip : (match P.nextIdx with | none => false | some j₀ => decide (j₀ < j)) = true
    · simp only [hskip, ↓reduceIte]
      exact ih seen
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      set ccI' := P.ccI.filter fun y ↦ G.Adj w y
      set ccO' := P.ccO.filter fun y ↦ G.Adj w y
      by_cases hgood : ccI'.Nonempty ∧ mcbFutureMax G sP' ccI' ccO' = true ∧ ccI' ∉ seen
      · simp only [eq_true hgood, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
          TimeM.time_pure, TimeM.ret_pure, TimeM.time_tick, add_zero]
        have hrec := ih (insert ccI' seen)
        rw [hrec]; ring
      · simp only [hgood, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
          TimeM.time_pure, TimeM.ret_pure, TimeM.time_tick, add_zero]
        have hrec := ih seen
        rw [hrec]; ring

private theorem mcbExpandBagAux_time_eq (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (MCBBlueprint V)) :
    ∀ (rem : List V) (j : ℕ) (sPcur : Finset V),
      (mcbExpandBagAux G costExp sI bps rem j sPcur).time =
        (mcbExpandBagAux G costExp sI bps rem j sPcur).ret.2.2 * costExp := by
  intro rem
  induction rem with
  | nil => intro j sPcur; simp [mcbExpandBagAux]
  | cons w ws ih =>
    intro j sPcur
    dsimp [mcbExpandBagAux]
    rw [mcbExpandBps_time_eq, ih (j + 1) (insert w sPcur)]
    ring

/-- Exact tick count of `mcbWorklist`: every non-pruned blueprint expansion costs `costExp`. -/
theorem mcbWorklist_time_eq (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ) :
    ∀ (W : ℕ) (T : List (MCBBag V)), (T.map fun b ↦ 2 ^ b.sW.length).sum ≤ W →
      (mcbWorklist G costExp T).time = (mcbWorklist G costExp T).ret.totalExpansions * costExp := by
  intro W
  induction W with
  | zero =>
    intro T hW
    cases T with
    | nil => rw [mcbWorklist_nil]; simp
    | cons H Trest =>
      exfalso
      simp only [List.map_cons, List.sum_cons] at hW
      have hpos : 0 < 2 ^ H.sW.length := Nat.pos_of_ne_zero (by positivity)
      omega
  | succ W ih =>
    intro T hW
    cases T with
    | nil => rw [mcbWorklist_nil]; simp
    | cons H Trest =>
      rw [mcbWorklist_cons]
      dsimp only
      have hlt := mcbExpandBagAux_weight_lt G costExp H.sI H.bps H.sW 0 H.sP
      simp only [List.map_cons, List.sum_cons] at hW
      have hW' : (((mcbExpandBagAux G costExp H.sI H.bps H.sW 0 H.sP).ret.1 ++ Trest).map
          fun b ↦ 2 ^ b.sW.length).sum ≤ W := by
        simp only [List.map_append, List.sum_append]; omega
      rw [mcbExpandBagAux_time_eq, ih _ hW']
      ring

/-! ### List prefix and `findIdx?` helpers -/

/-- `List.findIdx? p l = none` iff `p` is `false` on every element of `l`. -/
theorem findIdx?_eq_none_iff {α : Type*} (p : α → Bool) (l : List α) :
    l.findIdx? p = none ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.findIdx?_cons]
    cases hpa : p a with
    | true => simp [hpa]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, hpa, true_and]
      cases hrec : l.findIdx? p with
      | none => simpa [hrec] using ih
      | some _ =>
        constructor
        · intro h; simp at h
        · intro hall
          have hnone := ih.mpr hall
          rw [hnone] at hrec
          simp at hrec

/-- `List.findIdx? p l = some k` iff `k` is the first index in `l` where `p` holds. -/
theorem findIdx?_eq_some_iff {α : Type*} (p : α → Bool) (l : List α) (k : ℕ) :
    l.findIdx? p = some k ↔
      ∃ hk : k < l.length, p (l[k]'hk) = true ∧
        ∀ j (hj : j < k), p (l[j]'(hj.trans hk)) = false := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    simp only [List.findIdx?_cons]
    cases hpa : p a with
    | true =>
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.zero_lt_succ _, hpa, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨hk, hpk, hprev⟩
        by_contra hne
        have h0lt : 0 < k := Nat.pos_of_ne_zero (Ne.symm hne)
        have hfalse := hprev 0 h0lt
        simp [hpa] at hfalse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero =>
        constructor
        · intro h; cases l.findIdx? p <;> simp at h
        · rintro ⟨_, hpk, _⟩; simp [hpa] at hpk
      | succ k =>
        simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right]
        rw [ih k]
        constructor
        · rintro ⟨hk, hpk, hprev⟩
          refine ⟨Nat.succ_lt_succ hk, hpk, fun j hj ↦ ?_⟩
          cases j with
          | zero => exact hpa
          | succ j => exact hprev j (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hk, hpk, hprev⟩
          refine ⟨Nat.lt_of_succ_lt_succ hk, hpk, fun j hj ↦ ?_⟩
          exact hprev (j + 1) (Nat.succ_lt_succ hj)

/-- Splitting `l.filter p` at its first matching element `l[k]` found by `List.findIdx?`. -/
theorem filter_eq_cons_of_findIdx?_eq_some {α : Type*} (p : α → Bool) {l : List α} {k : ℕ}
    (hf : l.findIdx? p = some k) :
    ∃ hk : k < l.length, l.filter p = l[k]'hk :: (l.drop (k + 1)).filter p := by
  obtain ⟨hk, hpk, hprev⟩ := (findIdx?_eq_some_iff p l k).mp hf
  refine ⟨hk, ?_⟩
  have hsplit : l = l.take k ++ l[k]'hk :: l.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons, hpk]
  have htake : (l.take k).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjlt : j < k := by rw [List.length_take] at hj; omega
    have hget : (l.take k)[j] = l[j]'(hjlt.trans hk) := List.getElem_take
    rw [hget, hprev j hjlt]
    decide
  rw [htake, List.nil_append]
  rfl

/-- Two prefixes of the same list are comparable under the prefix order. -/
theorem prefix_or_prefix_of_prefix_same {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  obtain ⟨t₁, rfl⟩ := h₁
  induction l₁ generalizing l₂ with
  | nil => exact Or.inl List.nil_prefix
  | cons a as ih =>
    cases l₂ with
    | nil => exact Or.inr List.nil_prefix
    | cons b bs =>
      obtain ⟨t₂, ht₂⟩ := h₂
      simp only [List.cons_append, List.cons.injEq] at ht₂
      obtain ⟨rfl, htail⟩ := ht₂
      rcases ih ⟨t₂, htail⟩ with h | h
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

/-- A prefix of `l₂ ++ [a]` is either a prefix of `l₂` or equal to `l₂ ++ [a]`. -/
theorem prefix_append_singleton_iff {α : Type*} {l₁ l₂ : List α} {a : α} :
    l₁ <+: l₂ ++ [a] ↔ l₁ <+: l₂ ∨ l₁ = l₂ ++ [a] := by
  constructor
  · intro ⟨t, ht⟩
    cases t with
    | nil => right; simpa using ht
    | cons b bs =>
      left
      have hlen : l₁.length ≤ l₂.length := by
        have := congrArg List.length ht
        simp at this; omega
      have htake := congrArg (List.take l₂.length) ht
      have hrhs : (l₂ ++ [a]).take l₂.length = l₂ := List.take_left
      rw [List.take_append, List.take_of_length_le hlen, hrhs] at htake
      exact ⟨(b :: bs).take (l₂.length - l₁.length), htake⟩
  · rintro (⟨t, rfl⟩ | rfl)
    · exact ⟨t ++ [a], by rw [List.append_assoc]⟩
    · exact List.prefix_refl _

/-! ### Exact bag invariant and prefix-antichain invariant -/

/-- Position in `xs` of the last vertex of `H.sI`, uniquely determined from `xs.length` and
`H.sW.length`. -/
@[expose] def mcbBagIdx (xs : List V) (H : MCBBag V) : ℕ :=
  xs.length - H.sW.length - 1

/-- Exact structural and mathematical invariant for every bag `H` created by `MCB`
(`main.tex:985-1003`). -/
structure ValidMCBBag (G : SimpleGraph V) [DecidableRel G.Adj]
    (xs : List V) (Y : Finset V) (H : MCBBag V) : Prop where
  /-- `S_I` is nonempty. -/
  sI_ne : H.sI ≠ []
  /-- `S_W` is a proper suffix of `xs`. -/
  sW_lt : H.sW.length < xs.length
  /-- `S_W` is the suffix of `xs` strictly after `mcbBagIdx xs H`. -/
  sW_eq : H.sW = xs.drop (mcbBagIdx xs H + 1)
  /-- `S_I` is contained in the prefix `xs.take (mcbBagIdx xs H + 1)`. -/
  sI_sub : H.sI.toFinset ⊆ (xs.take (mcbBagIdx xs H + 1)).toFinset
  /-- The last index `mcbBagIdx xs H` lies in `H.sI`. -/
  last_mem : ∀ hlt : mcbBagIdx xs H < xs.length, xs[mcbBagIdx xs H]'hlt ∈ H.sI
  /-- `S_I` is ordered consistently with `xs`. -/
  sI_eq_filter :
    H.sI = (xs.take (mcbBagIdx xs H + 1)).filter fun u ↦ decide (u ∈ H.sI.toFinset)
  /-- `S_P` consists of all vertices in `xs.take (mcbBagIdx xs H + 1)` outside `S_I`. -/
  sP_eq : H.sP = (xs.take (mcbBagIdx xs H + 1)).toFinset \ H.sI.toFinset
  /-- All blueprints in the bag have distinct `CC_I` sets. -/
  bps_nodup : (H.bps.map (·.ccI)).Nodup
  /-- Each blueprint's `CC_O` and `nextIdx` match their definitions. -/
  bps_fields : ∀ P ∈ H.bps,
    P.ccO = (Y ∩ commonNeigh G H.sI.toFinset) \ P.ccI ∧
    P.nextIdx = mcbNextIdx G H.sW P.ccI
  /-- The bag stores precisely the nonempty MISs `I` of `Y ∩ C(S_I)` with `S_P ∩ C(I) = ∅`. -/
  bps_iff : ∀ I : Finset V, (∃ P ∈ H.bps, P.ccI = I) ↔
    I.Nonempty ∧ IsMaximalIndepIn G (Y ∩ commonNeigh G H.sI.toFinset) I ∧
      ∀ x ∈ H.sP, x ∉ commonNeigh G I

/-- For a valid bag `H`, `mcbBagIdx xs H < xs.length`. -/
theorem ValidMCBBag.idx_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} {Y : Finset V} {H : MCBBag V} (hH : ValidMCBBag G xs Y H) :
    mcbBagIdx xs H < xs.length := by
  have := hH.sW_lt
  dsimp [mcbBagIdx]
  omega

omit [Fintype V] [DecidableEq V] in
/-- When `H.sW = xs.drop (k + 1)` with `k < xs.length`, `mcbBagIdx xs H = k`. -/
theorem mcbBagIdx_eq_of_sW_drop {xs : List V} {H : MCBBag V} {k : ℕ}
    (hk : k < xs.length) (hW : H.sW = xs.drop (k + 1)) : mcbBagIdx xs H = k := by
  dsimp [mcbBagIdx]; rw [hW, List.length_drop]; omega

/-- Prefix-antichain invariant on the worklist `T`: no two bags in `T` have one's `sI` a prefix
of the other's `sI`. -/
@[expose] def PrefixAntichain (T : List (MCBBag V)) : Prop :=
  T.Pairwise fun H₁ H₂ ↦ ¬ (H₁.sI <+: H₂.sI) ∧ ¬ (H₂.sI <+: H₁.sI)

omit [Fintype V] [DecidableEq V] in
/-- The empty bag worklist trivially satisfies `PrefixAntichain`. -/
theorem prefixAntichain_nil : PrefixAntichain ([] : List (MCBBag V)) := List.Pairwise.nil

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `PrefixAntichain` on a `cons` worklist. -/
theorem prefixAntichain_cons {H : MCBBag V} {T : List (MCBBag V)} :
    PrefixAntichain (H :: T) ↔
      (∀ K ∈ T, ¬ (H.sI <+: K.sI) ∧ ¬ (K.sI <+: H.sI)) ∧ PrefixAntichain T :=
  List.pairwise_cons

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `PrefixAntichain` on an appended worklist. -/
theorem prefixAntichain_append {T₁ T₂ : List (MCBBag V)} :
    PrefixAntichain (T₁ ++ T₂) ↔
      PrefixAntichain T₁ ∧ PrefixAntichain T₂ ∧
        ∀ C ∈ T₁, ∀ K ∈ T₂, ¬ (C.sI <+: K.sI) ∧ ¬ (K.sI <+: C.sI) :=
  List.pairwise_append

/-- Partition and nodup consequences of `ValidMCBBag`. -/
theorem validMCBBag_partition {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (hxs : xs.Nodup) {Y : Finset V} {H : MCBBag V}
    (hH : ValidMCBBag G xs Y H) :
    H.sI.toFinset ⊆ xs.toFinset ∧
    H.sW.toFinset ⊆ xs.toFinset ∧
    H.sP ⊆ xs.toFinset ∧
    H.sI.toFinset ∪ H.sW.toFinset ∪ H.sP = xs.toFinset ∧
    Disjoint H.sI.toFinset H.sW.toFinset ∧
    Disjoint H.sP H.sW.toFinset ∧
    H.sI.Nodup ∧ H.sW.Nodup := by
  have htake_sub : (xs.take (mcbBagIdx xs H + 1)).toFinset ⊆ xs.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hdrop_sub : (xs.drop (mcbBagIdx xs H + 1)).toFinset ⊆ xs.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hdisj_td :
      Disjoint (xs.take (mcbBagIdx xs H + 1)).toFinset
        (xs.drop (mcbBagIdx xs H + 1)).toFinset := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hnd := hxs
    rw [← List.take_append_drop (mcbBagIdx xs H + 1) xs, List.nodup_append] at hnd
    exact hnd.2.2 x (List.mem_toFinset.mp h1) x (List.mem_toFinset.mp h2) rfl
  refine ⟨hH.sI_sub.trans htake_sub, hH.sW_eq ▸ hdrop_sub,
    hH.sP_eq ▸ Finset.sdiff_subset.trans htake_sub, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, hH.sW_eq, hH.sP_eq, Finset.mem_sdiff]
    have hsplit : xs.toFinset =
        (xs.take (mcbBagIdx xs H + 1)).toFinset ∪ (xs.drop (mcbBagIdx xs H + 1)).toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    rw [hsplit, Finset.mem_union]
    have hsub := hH.sI_sub
    tauto
  · rw [hH.sW_eq]; exact Disjoint.mono_left hH.sI_sub hdisj_td
  · rw [hH.sW_eq, hH.sP_eq]; exact Disjoint.mono_left Finset.sdiff_subset hdisj_td
  · rw [hH.sI_eq_filter]
    exact hxs.take.filter _
  · rw [hH.sW_eq]; exact hxs.drop

/-- Every blueprint `P` in a valid bag `H` maps to a canonical maximal crossing biclique
`(X ∩ C(P.ccI), P.ccI)`, with `xs.filter (· ∈ A) = H.sI ++ H.sW.filter (· ∈ A)`. -/
theorem validMCBBag_bp_canonical {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (hxs : xs.Nodup) (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {Y : Finset V}
    {H : MCBBag V} (hH : ValidMCBBag G xs Y H) {P : MCBBlueprint V} (hP : P ∈ H.bps) :
    let A := xs.toFinset ∩ commonNeigh G P.ccI
    IsMaximalCrossingBiclique G xs.toFinset Y A P.ccI ∧
    xs.filter (fun u ↦ decide (u ∈ A)) = H.sI ++ H.sW.filter (fun u ↦ decide (u ∈ A)) ∧
    H.sI <+: xs.filter (fun u ↦ decide (u ∈ A)) ∧
    (P.nextIdx = none ↔ H.sI.toFinset = A) ∧
    (∀ j₀, P.nextIdx = some j₀ → ∃ hj₀ : j₀ < H.sW.length,
      xs.filter (fun u ↦ decide (u ∈ A)) =
        H.sI ++ H.sW[j₀]'hj₀ :: (H.sW.drop (j₀ + 1)).filter (fun u ↦ decide (u ∈ A))) := by
  have hpart := validMCBBag_partition hxs hH
  obtain ⟨hccNe, hccMIS, hnoP⟩ := (hH.bps_iff P.ccI).mp ⟨P, hP, rfl⟩
  obtain ⟨_, hnextEq⟩ := hH.bps_fields P hP
  set A := xs.toFinset ∩ commonNeigh G P.ccI
  have hsI_sub_A : H.sI.toFinset ⊆ A := by
    intro a ha
    refine Finset.mem_inter.mpr ⟨hpart.1 ha, mem_commonNeigh.mpr fun b hb ↦ ?_⟩
    exact (mem_commonNeigh.mp (Finset.mem_inter.mp (hccMIS.subset hb)).2 a ha).symm
  have hAne : A.Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil H.sI hH.sI_ne
    exact ⟨v, hsI_sub_A (List.mem_toFinset.mpr hv)⟩
  have hM : IsMaximalCrossingBiclique G xs.toFinset Y A P.ccI := by
    rw [isMaximalCrossingBiclique_iff hXind]
    refine ⟨hAne, hccNe, rfl, ?_, hccMIS.isIndep, ?_⟩
    · intro b hb
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hccMIS.subset hb)).1,
        mem_commonNeigh.mpr fun a ha ↦
          (mem_commonNeigh.mp (Finset.mem_inter.mp ha).2 b hb).symm⟩
    · intro v hv hvB
      have hvYC : v ∈ Y ∩ commonNeigh G H.sI.toFinset :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
          commonNeigh_anti hsI_sub_A (Finset.mem_inter.mp hv).2⟩
      exact hccMIS.exists_adj v hvYC hvB
  have htake_filt : (xs.take (mcbBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ A)) = H.sI := by
    rw [hH.sI_eq_filter]
    refine List.filter_congr fun u hu ↦ ?_
    simp only [decide_eq_decide]
    constructor
    · intro huA
      by_contra huNot
      have huP : u ∈ H.sP := hH.sP_eq ▸ Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hu, huNot⟩
      exact hnoP u huP (Finset.mem_inter.mp huA).2
    · exact fun huI ↦ hsI_sub_A huI
  have hfilt_eq : xs.filter (fun u ↦ decide (u ∈ A)) =
      H.sI ++ H.sW.filter (fun u ↦ decide (u ∈ A)) := by
    conv_lhs => rw [← List.take_append_drop (mcbBagIdx xs H + 1) xs]
    rw [List.filter_append, htake_filt, ← hH.sW_eq]
  have hp_eq_sW : ∀ w ∈ H.sW, decide (w ∈ commonNeigh G P.ccI) = decide (w ∈ A) := by
    intro w hw
    simp only [decide_eq_decide, A, Finset.mem_inter]
    exact ⟨fun h ↦ ⟨hpart.2.1 (List.mem_toFinset.mpr hw), h⟩, fun h ↦ h.2⟩
  have hnext_filt : mcbNextIdx G H.sW P.ccI = H.sW.findIdx? (fun w ↦ decide (w ∈ A)) := by
    dsimp [mcbNextIdx]
    have hcongr : ∀ (l : List V) (p q : V → Bool), (∀ x ∈ l, p x = q x) →
        l.findIdx? p = l.findIdx? q := by
      intro l p q h
      induction l with
      | nil => rfl
      | cons a l ihl =>
        simp only [List.findIdx?_cons, h a List.mem_cons_self,
          ihl (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
    exact hcongr H.sW _ _ hp_eq_sW
  refine ⟨hM, hfilt_eq, ⟨_, hfilt_eq.symm⟩, ?_, ?_⟩
  · rw [hnextEq, hnext_filt, findIdx?_eq_none_iff]
    constructor
    · intro hall
      apply Finset.Subset.antisymm hsI_sub_A
      intro a ha
      have ha_mem : a ∈ xs.filter (fun u ↦ decide (u ∈ A)) :=
        List.mem_filter.mpr ⟨List.mem_toFinset.mp (Finset.mem_inter.mp ha).1, decide_eq_true ha⟩
      rw [hfilt_eq, List.mem_append] at ha_mem
      rcases ha_mem with haI | haW
      · exact List.mem_toFinset.mpr haI
      · have htrue := (List.mem_filter.mp haW).2
        have hfalse := hall a (List.mem_filter.mp haW).1
        rw [hfalse] at htrue; simp at htrue
    · intro heq w hw
      rw [decide_eq_false_iff_not, ← heq]
      exact Finset.disjoint_right.mp hpart.2.2.2.2.1 (List.mem_toFinset.mpr hw)
  · intro j₀ hj₀
    rw [hnextEq, hnext_filt] at hj₀
    obtain ⟨hlt, hcons⟩ := filter_eq_cons_of_findIdx?_eq_some _ hj₀
    exact ⟨hlt, by rw [hfilt_eq, hcons]⟩

/-! ### Exact invariant for `mcbExpandBps` and `mcbExpandBagAux` -/

private theorem mcbExpandBps_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' : Finset V) (j : ℕ) :
    ∀ (bps : List (MCBBlueprint V)) (seen : Finset (Finset V)),
      let r := (mcbExpandBps G costExp sI w sW' sP' j bps seen).ret
      (∀ P' ∈ r.1, P'.ccI ∉ seen ∧ P'.ccI.Nonempty ∧
        mcbFutureMax G sP' P'.ccI P'.ccO = true ∧
        P'.nextIdx = mcbNextIdx G sW' P'.ccI ∧
        ∃ P ∈ bps, (∀ j₀, P.nextIdx = some j₀ → j ≤ j₀) ∧
          P'.ccI = P.ccI.filter (G.Adj w ·) ∧ P'.ccO = P.ccO.filter (G.Adj w ·)) ∧
      (r.1.map (·.ccI)).Nodup ∧
      (∀ P ∈ bps, (∀ j₀, P.nextIdx = some j₀ → j ≤ j₀) →
        let ccI' := P.ccI.filter (G.Adj w ·)
        let ccO' := P.ccO.filter (G.Adj w ·)
        ccI'.Nonempty → mcbFutureMax G sP' ccI' ccO' = true → ccI' ∉ seen →
          ∃ P' ∈ r.1, P'.ccI = ccI') ∧
      (∀ p, p ∈ r.2.1 ↔ ∃ P' ∈ r.1, P'.nextIdx = none ∧ p = (insert w sI.toFinset, P'.ccI)) ∧
      r.2.1.Nodup ∧
      r.2.2 = (bps.filter fun P ↦
        match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).length := by
  intro bps
  induction bps with
  | nil =>
    intro seen
    simp [mcbExpandBps]
  | cons P Ps ih =>
    intro seen
    dsimp [mcbExpandBps]
    by_cases hskip : (match P.nextIdx with | none => false | some j₀ => decide (j₀ < j)) = true
    · simp only [hskip, ↓reduceIte]
      have hskip' : ∃ j₀, P.nextIdx = some j₀ ∧ j₀ < j := by
        cases hpn : P.nextIdx with
        | none => rw [hpn] at hskip; simp at hskip
        | some j₀ =>
          rw [hpn] at hskip
          exact ⟨j₀, rfl, of_decide_eq_true hskip⟩
      have hfiltFalse :
          (match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)) = false := by
        obtain ⟨j₀, hpn, hlt⟩ := hskip'
        rw [hpn, decide_eq_false_iff_not]; omega
      have hrec := ih seen
      refine ⟨fun P' hP' ↦ ?_, hrec.2.1, fun Q hQ hle hne hfm hns ↦ ?_,
        hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      · obtain ⟨h1, h2, h3, h4, Q, hQ, hle, h5, h6⟩ := hrec.1 P' hP'
        exact ⟨h1, h2, h3, h4, Q, List.mem_cons_of_mem P hQ, hle, h5, h6⟩
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · obtain ⟨j₀, hpn, hlt⟩ := hskip'
          have := hle j₀ hpn; omega
        · exact hrec.2.2.1 Q hQ' hle hne hfm hns
      · simp only [List.filter_cons, hfiltFalse]
        exact hrec.2.2.2.2.2
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hnoskip : ∀ j₀, P.nextIdx = some j₀ → j ≤ j₀ := by
        intro j₀ hpn
        rw [hpn] at hskip
        by_contra hlt
        exact hskip (decide_eq_true (by omega))
      have hfiltTrue :
          (match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)) = true := by
        cases hpn : P.nextIdx with
        | none => rfl
        | some j₀ => exact decide_eq_true (hnoskip j₀ hpn)
      set ccI' := P.ccI.filter fun y ↦ G.Adj w y
      set ccO' := P.ccO.filter fun y ↦ G.Adj w y
      by_cases hgood : ccI'.Nonempty ∧ mcbFutureMax G sP' ccI' ccO' = true ∧ ccI' ∉ seen
      · simp only [eq_true hgood, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hrec := ih (insert ccI' seen)
        set next' := mcbNextIdx G sW' ccI'
        set bp' : MCBBlueprint V := ⟨ccI', ccO', next'⟩
        refine ⟨fun P' hP' ↦ ?_, ?_, fun Q hQ hle hne hfm hns ↦ ?_, fun p ↦ ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hP' with rfl | hP'r
          · exact ⟨hgood.2.2, hgood.1, hgood.2.1, rfl, P, List.mem_cons_self, hnoskip, rfl, rfl⟩
          · obtain ⟨hns', hne', hfm', hnx', Q, hQ, hle, h5, h6⟩ := hrec.1 P' hP'r
            exact ⟨fun hs ↦ hns' (Finset.mem_insert_of_mem hs), hne', hfm', hnx', Q,
              List.mem_cons_of_mem P hQ, hle, h5, h6⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hrec.2.1⟩
          intro hmem
          obtain ⟨P', hP'r, hccEq⟩ := List.mem_map.mp hmem
          exact (hrec.1 P' hP'r).1 (hccEq ▸ Finset.mem_insert_self ccI' seen)
        · rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact ⟨bp', List.mem_cons_self, rfl⟩
          · by_cases hsame : Q.ccI.filter (G.Adj w ·) = ccI'
            · exact ⟨bp', List.mem_cons_self, hsame.symm⟩
            · obtain ⟨P', hP'r, hP'eq⟩ :=
                hrec.2.2.1 Q hQ' hle hne hfm (by simp [hns, hsame])
              exact ⟨P', List.mem_cons_of_mem bp' hP'r, hP'eq⟩
        · by_cases hnx : next' = none
          · simp only [hnx, ↓reduceIte]
            rw [List.mem_cons]
            constructor
            · rintro (rfl | hp)
              · exact ⟨bp', List.mem_cons_self, hnx, rfl⟩
              · obtain ⟨P', hP'r, hP'nx, rfl⟩ := (hrec.2.2.2.1 p).mp hp
                exact ⟨P', List.mem_cons_of_mem bp' hP'r, hP'nx, rfl⟩
            · rintro ⟨P', hP', hP'nx, rfl⟩
              rcases List.mem_cons.mp hP' with rfl | hP'r
              · exact Or.inl rfl
              · exact Or.inr ((hrec.2.2.2.1 _).mpr ⟨P', hP'r, hP'nx, rfl⟩)
          · simp only [hnx, ↓reduceIte]
            constructor
            · intro hp
              obtain ⟨P', hP'r, hP'nx, rfl⟩ := (hrec.2.2.2.1 p).mp hp
              exact ⟨P', List.mem_cons_of_mem bp' hP'r, hP'nx, rfl⟩
            · rintro ⟨P', hP', hP'nx, rfl⟩
              rcases List.mem_cons.mp hP' with rfl | hP'r
              · exact absurd hP'nx hnx
              · exact (hrec.2.2.2.1 _).mpr ⟨P', hP'r, hP'nx, rfl⟩
        · by_cases hnx : next' = none
          · simp only [hnx, ↓reduceIte, List.nodup_cons]
            refine ⟨?_, hrec.2.2.2.2.1⟩
            intro hmem
            obtain ⟨P', hP'r, _, hpair⟩ := (hrec.2.2.2.1 _).mp hmem
            have hccEq : ccI' = P'.ccI := congrArg Prod.snd hpair
            exact (hrec.1 P' hP'r).1 (hccEq ▸ Finset.mem_insert_self ccI' seen)
          · simp only [hnx, ↓reduceIte]
            exact hrec.2.2.2.2.1
        · simp only [List.filter_cons, hfiltTrue, ↓reduceIte, List.length_cons]
          exact congrArg (· + 1) hrec.2.2.2.2.2
      · simp only [hgood, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hrec := ih seen
        refine ⟨fun P' hP' ↦ ?_, hrec.2.1, fun Q hQ hle hne hfm hns ↦ ?_,
          hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
        · obtain ⟨h1, h2, h3, h4, Q, hQ, hle, h5, h6⟩ := hrec.1 P' hP'
          exact ⟨h1, h2, h3, h4, Q, List.mem_cons_of_mem P hQ, hle, h5, h6⟩
        · rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact absurd ⟨hne, hfm, hns⟩ hgood
          · exact hrec.2.2.1 Q hQ' hle hne hfm hns
        · simp only [List.filter_cons, hfiltTrue, ↓reduceIte, List.length_cons]
          exact congrArg (· + 1) hrec.2.2.2.2.2

/-- Backward-lifting child-bag validity: for any valid bag `H` and any `w = H.sW[j]`, the
blueprints created by `mcbExpandBps` satisfy the exact bag invariant at `H.sI ++ [w]`. -/
private theorem mcbExpandBps_valid_child {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {xs : List V} (hxs : xs.Nodup) {Y : Finset V} {H : MCBBag V} (hH : ValidMCBBag G xs Y H)
    {j : ℕ} (hj : j < H.sW.length) :
    let w := H.sW[j]'hj
    let sW' := H.sW.drop (j + 1)
    let sP' := H.sP ∪ (H.sW.take j).toFinset
    let r := (mcbExpandBps G costExp H.sI w sW' sP' j H.bps ∅).ret
    (r.1 ≠ [] → ValidMCBBag G xs Y ⟨H.sI ++ [w], sW', sP', r.1⟩) ∧
    (∀ I : Finset V, (∃ P' ∈ r.1, P'.ccI = I) ↔
      I.Nonempty ∧ IsMaximalIndepIn G (Y ∩ commonNeigh G (H.sI ++ [w]).toFinset) I ∧
        ∀ x ∈ sP', x ∉ commonNeigh G I) := by
  set w := H.sW[j]'hj
  set sW' := H.sW.drop (j + 1)
  set sP' := H.sP ∪ (H.sW.take j).toFinset
  set r := (mcbExpandBps G costExp H.sI w sW' sP' j H.bps ∅).ret
  have hspec := mcbExpandBps_spec (G := G) costExp H.sI w sW' sP' j H.bps ∅
  have hidx' : mcbBagIdx xs H + 1 + j < xs.length := by
    rw [hH.sW_eq, List.length_drop] at hj; omega
  have hw_eq : w = xs[mcbBagIdx xs H + 1 + j]'hidx' := by
    simp only [w, hH.sW_eq, List.getElem_drop]
  have hsI'_toFinset : (H.sI ++ [w]).toFinset = insert w H.sI.toFinset := by
    ext x; simp [or_comm]
  have hCN_eq : Y ∩ commonNeigh G (H.sI ++ [w]).toFinset =
      (Y ∩ commonNeigh G H.sI.toFinset).filter (G.Adj w ·) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, mem_commonNeigh, hsI'_toFinset,
      Finset.mem_insert]
    constructor
    · rintro ⟨hyY, hall⟩
      exact ⟨⟨hyY, fun u hu ↦ hall u (Or.inr hu)⟩, (hall w (Or.inl rfl)).symm⟩
    · rintro ⟨⟨hyY, hall⟩, hwy⟩
      refine ⟨hyY, fun u hu ↦ ?_⟩
      rcases hu with rfl | hu'
      · exact hwy.symm
      · exact hall u hu'
  have hbps_fields : ∀ P' ∈ r.1,
      P'.ccO = (Y ∩ commonNeigh G (H.sI ++ [w]).toFinset) \ P'.ccI ∧
      P'.nextIdx = mcbNextIdx G sW' P'.ccI := by
    intro P' hP'
    obtain ⟨_, _, _, hnx, P, hP, _, hccI', hccO'⟩ := hspec.1 P' hP'
    refine ⟨?_, hnx⟩
    have hPccO := (hH.bps_fields P hP).1
    rw [hccO', hccI', hPccO, hCN_eq]
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hbps_iff : ∀ I : Finset V, (∃ P' ∈ r.1, P'.ccI = I) ↔
      I.Nonempty ∧ IsMaximalIndepIn G (Y ∩ commonNeigh G (H.sI ++ [w]).toFinset) I ∧
        ∀ x ∈ sP', x ∉ commonNeigh G I := by
    intro I
    constructor
    · rintro ⟨P', hP', rfl⟩
      obtain ⟨_, hne', hfm', _, P, hP, _, hccI', _⟩ := hspec.1 P' hP'
      obtain ⟨_, hPmis, _⟩ := (hH.bps_iff P.ccI).mp ⟨P, hP, rfl⟩
      have hfm'' : (∀ x ∈ sP', x ∉ commonNeigh G P'.ccI) ∧
          (∀ y ∈ P'.ccO, y ∉ indepFrom G P'.ccI) := by
        simpa [mcbFutureMax] using hfm'
      have hP'ccO := (hbps_fields P' hP').1
      refine ⟨hne', ⟨?_, ?_, ?_⟩, hfm''.1⟩
      · rw [hccI', hCN_eq]
        exact Finset.filter_subset_filter _ hPmis.subset
      · rw [hccI']
        exact hPmis.isIndep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      · intro v hv hvnot
        have hvO : v ∈ P'.ccO := hP'ccO ▸ Finset.mem_sdiff.mpr ⟨hv, hvnot⟩
        have hnotInd := hfm''.2 v hvO
        rw [mem_indepFrom] at hnotInd
        push Not at hnotInd
        exact hnotInd
    · rintro ⟨hIne, hImis, hnoP'⟩
      have hsub_parent : Y ∩ commonNeigh G (H.sI ++ [w]).toFinset ⊆
          Y ∩ commonNeigh G H.sI.toFinset := by
        rw [hCN_eq]; exact Finset.filter_subset _ _
      obtain ⟨J, hIJ, hJmis⟩ := exists_isMaximalIndepIn_superset G
        (hImis.subset.trans hsub_parent) hImis.isIndep
      have hJne : J.Nonempty := hIne.mono hIJ
      have hJnoP : ∀ x ∈ H.sP, x ∉ commonNeigh G J := fun x hx hCN ↦
        hnoP' x (Finset.mem_union_left _ hx) (commonNeigh_anti hIJ hCN)
      obtain ⟨P, hP, hPccI⟩ := (hH.bps_iff J).mpr ⟨hJne, hJmis, hJnoP⟩
      have hPnoSkip : ∀ j₀, P.nextIdx = some j₀ → j ≤ j₀ := by
        intro j₀ hpn
        by_contra hlt
        have hj₀_lt : j₀ < j := by omega
        have hnx := (hH.bps_fields P hP).2
        rw [hpn] at hnx
        obtain ⟨hj₀w, htrue, _⟩ := (findIdx?_eq_some_iff _ H.sW j₀).mp hnx.symm
        have hwj₀_mem : H.sW[j₀]'hj₀w ∈ (H.sW.take j).toFinset := by
          rw [List.mem_toFinset]
          have hlen : j₀ < (H.sW.take j).length := by rw [List.length_take]; omega
          have hget : (H.sW.take j)[j₀] = H.sW[j₀]'hj₀w := List.getElem_take
          exact hget ▸ List.getElem_mem hlen
        have hwj₀_CN : H.sW[j₀]'hj₀w ∈ commonNeigh G I :=
          commonNeigh_anti hIJ (hPccI ▸ of_decide_eq_true htrue)
        exact hnoP' _ (Finset.mem_union_right _ hwj₀_mem) hwj₀_CN
      have hfiltJ : P.ccI.filter (G.Adj w ·) = I := by
        rw [hPccI]
        have hinter := inter_eq_of_isMaximalIndepIn hImis hJmis.isIndep hIJ
        rw [← hinter, hCN_eq]
        ext y
        simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hyJ, hwy⟩; exact ⟨hyJ, Finset.mem_inter.mp (hJmis.subset hyJ), hwy⟩
        · rintro ⟨hyJ, _, hwy⟩; exact ⟨hyJ, hwy⟩
      have hfiltO : P.ccO.filter (G.Adj w ·) =
          (Y ∩ commonNeigh G (H.sI ++ [w]).toFinset) \ I := by
        rw [(hH.bps_fields P hP).1, ← hfiltJ, hCN_eq, hPccI]
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      have hfm : mcbFutureMax G sP' (P.ccI.filter (G.Adj w ·))
          (P.ccO.filter (G.Adj w ·)) = true := by
        rw [hfiltJ, hfiltO]
        simp only [mcbFutureMax, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hnoP', fun y hy hind ↦ ?_⟩
        obtain ⟨hyU, hyNot⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨u, huI, hadj⟩ := hImis.exists_adj y hyU hyNot
        exact mem_indepFrom.mp hind u huI hadj
      obtain ⟨P', hP'r, hP'eq⟩ :=
        hspec.2.2.1 P hP hPnoSkip (hfiltJ ▸ hIne) hfm (Finset.notMem_empty _)
      exact ⟨P', hP'r, hP'eq.trans hfiltJ⟩
  refine ⟨fun _ ↦ ?_, hbps_iff⟩
  have hsW'_len : sW'.length = H.sW.length - (j + 1) := List.length_drop
  have hsW_lt := hH.sW_lt
  have hbagIdx_eq : mcbBagIdx xs ⟨H.sI ++ [w], sW', sP', r.1⟩ = mcbBagIdx xs H + 1 + j := by
    dsimp [mcbBagIdx]
    rw [hsW'_len]
    omega
  have htake_split : xs.take (mcbBagIdx xs H + 1 + j + 1) =
      xs.take (mcbBagIdx xs H + 1) ++ H.sW.take j ++ [w] := by
    have h1 : xs.take (mcbBagIdx xs H + 1 + j) = xs.take (mcbBagIdx xs H + 1) ++ H.sW.take j := by
      rw [hH.sW_eq, List.take_add]
    rw [List.take_add_one, List.getElem?_eq_getElem hidx', Option.toList_some, ← hw_eq, h1]
  have hpart := validMCBBag_partition hxs hH
  have htake_fin : (xs.take (mcbBagIdx xs H + 1 + j + 1)).toFinset =
      insert w ((xs.take (mcbBagIdx xs H + 1)).toFinset ∪ (H.sW.take j).toFinset) := by
    rw [htake_split]
    ext x; simp
  have hsW_take_disj_sI : Disjoint (H.sW.take j).toFinset H.sI.toFinset := by
    refine Disjoint.mono_left (fun x hx ↦ ?_) hpart.2.2.2.2.1.symm
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hw_not_take_sW : w ∉ (H.sW.take j).toFinset := by
    intro hm
    obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    have htlt : t < j := by rw [List.length_take] at ht; omega
    have hget : (H.sW.take j)[t] = H.sW[t]'(htlt.trans hj) := List.getElem_take
    rw [hget] at heq
    have := (List.Nodup.getElem_inj_iff hpart.2.2.2.2.2.2.2).mp heq
    omega
  have hw_not_take_xs : w ∉ (xs.take (mcbBagIdx xs H + 1)).toFinset := by
    intro hm
    have hnd := hxs
    rw [← List.take_append_drop (mcbBagIdx xs H + 1) xs, List.nodup_append] at hnd
    exact hnd.2.2 w (List.mem_toFinset.mp hm) w (hH.sW_eq ▸ List.getElem_mem hj) rfl
  refine {
    sI_ne := by simp
    sW_lt := by rw [hsW'_len]; omega
    sW_eq := by
      rw [hbagIdx_eq]
      dsimp [sW']; rw [hH.sW_eq, List.drop_drop]; congr 1
    sI_sub := by
      rw [hbagIdx_eq, hsI'_toFinset, htake_fin]
      exact Finset.insert_subset_insert w (hH.sI_sub.trans Finset.subset_union_left)
    last_mem := fun hlt ↦ by
      have heq : xs[mcbBagIdx xs ⟨H.sI ++ [w], sW', sP', r.1⟩]'hlt = w := by
        rw [hw_eq]; congr 1
      rw [heq]; simp
    sI_eq_filter := by
      rw [hbagIdx_eq, htake_split, List.filter_append, List.filter_append]
      have h1 : (xs.take (mcbBagIdx xs H + 1)).filter
          (fun u ↦ decide (u ∈ (H.sI ++ [w]).toFinset)) = H.sI := by
        conv_rhs => rw [hH.sI_eq_filter]
        refine List.filter_congr fun u hu ↦ ?_
        simp only [hsI'_toFinset, Finset.mem_insert, decide_eq_decide]
        have hne : u ≠ w := fun h ↦ hw_not_take_xs (h ▸ List.mem_toFinset.mpr hu)
        tauto
      have h2 : (H.sW.take j).filter (fun u ↦ decide (u ∈ (H.sI ++ [w]).toFinset)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        rw [decide_eq_true_eq, hsI'_toFinset, Finset.mem_insert]
        push Not
        exact ⟨fun h ↦ hw_not_take_sW (h ▸ List.mem_toFinset.mpr hu),
          Finset.disjoint_left.mp hsW_take_disj_sI (List.mem_toFinset.mpr hu)⟩
      have h3 : [w].filter (fun u ↦ decide (u ∈ (H.sI ++ [w]).toFinset)) = [w] := by simp
      rw [h1, h2, h3, List.append_nil]
    sP_eq := by
      rw [hbagIdx_eq, htake_fin, hsI'_toFinset]
      ext x
      simp only [sP', hH.sP_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
      have hdisj := Finset.disjoint_left.mp hsW_take_disj_sI
      constructor
      · rintro (⟨hx1, hx2⟩ | hxW)
        · exact ⟨Or.inr (Or.inl hx1), fun h ↦ h.elim (fun hxw ↦ hw_not_take_xs (hxw ▸ hx1)) hx2⟩
        · exact ⟨Or.inr (Or.inr hxW),
            fun h ↦ h.elim (fun hxw ↦ hw_not_take_sW (hxw ▸ hxW)) (hdisj hxW)⟩
      · rintro ⟨rfl | (hx1 | hxW), hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact Or.inl ⟨hx1, fun hxI ↦ hnot (Or.inr hxI)⟩
        · exact Or.inr hxW
    bps_nodup := hspec.2.1
    bps_fields := hbps_fields
    bps_iff := hbps_iff
  }

/-- Exact specification of `mcbExpandBagAux` starting from suffix offset `k`. -/
theorem mcbExpandBagAux_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {xs : List V} (hxs : xs.Nodup) (hXind : G.IsIndepSet (xs.toFinset : Set V))
    {Y : Finset V}
    {H : MCBBag V} (hH : ValidMCBBag G xs Y H) :
    ∀ (k : ℕ), k ≤ H.sW.length →
      let rem := H.sW.drop k
      let sPcur := H.sP ∪ (H.sW.take k).toFinset
      let res := (mcbExpandBagAux G costExp H.sI H.bps rem k sPcur).ret
      (∀ C ∈ res.1, ValidMCBBag G xs Y C ∧
        ∃ j, ∃ hj : j < H.sW.length, k ≤ j ∧ C.sI = H.sI ++ [H.sW[j]'hj] ∧ C.bps ≠ []) ∧
      PrefixAntichain res.1 ∧
      (∀ C ∈ res.1, H.sI <+: C.sI ∧ H.sI ≠ C.sI) ∧
      (∀ (j : ℕ) (hj : j < H.sW.length), k ≤ j →
        ∀ I : Finset V, I.Nonempty →
          IsMaximalIndepIn G (Y ∩ commonNeigh G (H.sI ++ [H.sW[j]'hj]).toFinset) I →
          (∀ x ∈ H.sP ∪ (H.sW.take j).toFinset, x ∉ commonNeigh G I) →
          ∃ C ∈ res.1, C.sI = H.sI ++ [H.sW[j]'hj] ∧ ∃ P' ∈ C.bps, P'.ccI = I) ∧
      (∀ p, p ∈ res.2.1 ↔
        IsMaximalCrossingBiclique G xs.toFinset Y p.1 p.2 ∧
        ∃ j, ∃ hj : j < H.sW.length, k ≤ j ∧
          xs.filter (fun u ↦ decide (u ∈ p.1)) = H.sI ++ [H.sW[j]'hj]) ∧
      res.2.1.Nodup ∧
      res.2.2 = (Finset.Ico k H.sW.length).sum fun j ↦
        (H.bps.filter fun P ↦
          match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).length := by
  have hpart := validMCBBag_partition hxs hH
  intro k hk
  have haux : ∀ d : ℕ, ∀ k : ℕ, H.sW.length - k = d → k ≤ H.sW.length →
      let rem := H.sW.drop k
      let sPcur := H.sP ∪ (H.sW.take k).toFinset
      let res := (mcbExpandBagAux G costExp H.sI H.bps rem k sPcur).ret
      (∀ C ∈ res.1, ValidMCBBag G xs Y C ∧
        ∃ j, ∃ hj : j < H.sW.length, k ≤ j ∧ C.sI = H.sI ++ [H.sW[j]'hj] ∧ C.bps ≠ []) ∧
      PrefixAntichain res.1 ∧
      (∀ C ∈ res.1, H.sI <+: C.sI ∧ H.sI ≠ C.sI) ∧
      (∀ (j : ℕ) (hj : j < H.sW.length), k ≤ j →
        ∀ I : Finset V, I.Nonempty →
          IsMaximalIndepIn G (Y ∩ commonNeigh G (H.sI ++ [H.sW[j]'hj]).toFinset) I →
          (∀ x ∈ H.sP ∪ (H.sW.take j).toFinset, x ∉ commonNeigh G I) →
          ∃ C ∈ res.1, C.sI = H.sI ++ [H.sW[j]'hj] ∧ ∃ P' ∈ C.bps, P'.ccI = I) ∧
      (∀ p, p ∈ res.2.1 ↔
        IsMaximalCrossingBiclique G xs.toFinset Y p.1 p.2 ∧
        ∃ j, ∃ hj : j < H.sW.length, k ≤ j ∧
          xs.filter (fun u ↦ decide (u ∈ p.1)) = H.sI ++ [H.sW[j]'hj]) ∧
      res.2.1.Nodup ∧
      res.2.2 = (Finset.Ico k H.sW.length).sum fun j ↦
        (H.bps.filter fun P ↦
          match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).length := by
    intro d
    induction d with
    | zero =>
      intro k hd hk
      have hkeq : k = H.sW.length := by omega
      subst hkeq
      have hdrop : H.sW.drop H.sW.length = [] := List.drop_length
      dsimp only
      rw [hdrop, mcbExpandBagAux]
      simp only [TimeM.ret_pure, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        PrefixAntichain, List.Pairwise.nil, Finset.Ico_self, Finset.sum_empty, List.nodup_nil,
        true_and, and_true, false_iff, not_and, not_exists]
      refine ⟨fun j hj hge ↦ by omega, fun p _ j hj hge ↦ by omega⟩
    | succ d ih =>
      intro k hd hk
      have hklt : k < H.sW.length := by omega
      set w := H.sW[k]'hklt
      set ws := H.sW.drop (k + 1)
      set sPcur := H.sP ∪ (H.sW.take k).toFinset
      have hdrop : H.sW.drop k = w :: ws := List.drop_eq_getElem_cons hklt
      have hins : insert w sPcur = H.sP ∪ (H.sW.take (k + 1)).toFinset := by
        have htk : (H.sW.take (k + 1)).toFinset = insert w (H.sW.take k).toFinset := by
          ext x
          simp only [List.mem_toFinset, Finset.mem_insert, List.take_add_one,
            List.getElem?_eq_getElem hklt, Option.toList_some, List.mem_append, List.mem_singleton]
          tauto
        rw [htk]; ext x; simp [sPcur]
      have hrec := ih (k + 1) (by omega) (by omega)
      have hbpsSpec := mcbExpandBps_spec (G := G) costExp H.sI w ws sPcur k H.bps ∅
      have hchild := mcbExpandBps_valid_child costExp hxs hH hklt
      set r1 := (mcbExpandBps G costExp H.sI w ws sPcur k H.bps ∅).ret
      set r2 := (mcbExpandBagAux G costExp H.sI H.bps ws (k + 1)
        (H.sP ∪ (H.sW.take (k + 1)).toFinset)).ret
      have hstep_ret : (mcbExpandBagAux G costExp H.sI H.bps (H.sW.drop k) k sPcur).ret =
          (if r1.1.isEmpty then r2.1 else ⟨H.sI ++ [w], ws, sPcur, r1.1⟩ :: r2.1,
           r1.2.1 ++ r2.2.1, r1.2.2 + r2.2.2) := by
        rw [hdrop, mcbExpandBagAux]
        simp only [TimeM.ret_bind, TimeM.ret_pure, hins, r1, r2]
      dsimp only
      rw [hstep_ret]
      set C0 : MCBBag V := ⟨H.sI ++ [w], ws, sPcur, r1.1⟩
      have hr1_out_iff : ∀ p, p ∈ r1.2.1 ↔
          IsMaximalCrossingBiclique G xs.toFinset Y p.1 p.2 ∧
          xs.filter (fun u ↦ decide (u ∈ p.1)) = H.sI ++ [w] := by
        intro p
        rw [hbpsSpec.2.2.2.1 p]
        constructor
        · rintro ⟨P', hP'r, hnx, rfl⟩
          have hr1ne : r1.1 ≠ [] := List.ne_nil_of_mem hP'r
          have hVC0 : ValidMCBBag G xs Y C0 := hchild.1 hr1ne
          have hcan := validMCBBag_bp_canonical hxs hXind hVC0 hP'r
          have hAeq : xs.toFinset ∩ commonNeigh G P'.ccI = insert w H.sI.toFinset := by
            have := hcan.2.2.2.1.mp hnx
            rw [← this]
            ext x; simp [C0, or_comm]
          refine ⟨hAeq ▸ hcan.1, ?_⟩
          have hfilt := hcan.2.1
          have hnil :
              ws.filter (fun u ↦ decide (u ∈ xs.toFinset ∩ commonNeigh G P'.ccI)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro u hu
            rw [decide_eq_true_eq, hAeq]
            have hdisjW := (validMCBBag_partition hxs hVC0).2.2.2.2.1
            have huNot : u ∉ C0.sI.toFinset :=
              Finset.disjoint_right.mp hdisjW (List.mem_toFinset.mpr hu)
            simpa [C0, or_comm] using huNot
          rw [← hAeq, hfilt, hnil, List.append_nil]
        · rintro ⟨hM, hfilt⟩
          obtain ⟨hAne, hBne, hAchar, hBmis0⟩ := (isMaximalCrossingBiclique_iff hXind).mp hM
          have hAeq : p.1 = (H.sI ++ [w]).toFinset := by
            ext u
            have h1 : u ∈ p.1 ↔ u ∈ xs.filter (fun x ↦ decide (x ∈ p.1)) := by
              rw [List.mem_filter, List.mem_toFinset.symm]
              exact ⟨fun hu ↦ ⟨(hAchar ▸ Finset.inter_subset_left) hu, decide_eq_true hu⟩,
                fun ⟨_, h⟩ ↦ of_decide_eq_true h⟩
            rw [h1, hfilt, List.mem_toFinset]
          have hBmis : IsMaximalIndepIn G (Y ∩ commonNeigh G (H.sI ++ [w]).toFinset) p.2 :=
            hAeq ▸ hBmis0
          have hnoP' : ∀ x ∈ sPcur, x ∉ commonNeigh G p.2 := by
            intro x hx hCN
            have hxX : x ∈ xs.toFinset := by
              rcases Finset.mem_union.mp hx with hxP | hxW
              · exact hpart.2.2.1 hxP
              · exact hpart.2.1 (List.mem_toFinset.mpr
                  (List.mem_of_mem_take (List.mem_toFinset.mp hxW)))
            have hxA : x ∈ p.1 := hAchar.symm ▸ Finset.mem_inter.mpr ⟨hxX, hCN⟩
            rw [hAeq] at hxA
            rcases Finset.mem_union.mp hx with hxP | hxW
            · simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hxA
              rcases hxA with hxI' | rfl
              · exact (Finset.mem_sdiff.mp (hH.sP_eq ▸ hxP)).2 (List.mem_toFinset.mpr hxI')
              · exact Finset.disjoint_left.mp hpart.2.2.2.2.2.1 hxP
                  (List.mem_toFinset.mpr (List.getElem_mem hklt))
            · simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hxA
              rcases hxA with hxI' | rfl
              · exact Finset.disjoint_left.mp hpart.2.2.2.2.1 (List.mem_toFinset.mpr hxI')
                  (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hxW)))
              · obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxW)
                have htlt : t < k := by rw [List.length_take] at ht; omega
                have hget : (H.sW.take k)[t] = H.sW[t]'(htlt.trans hklt) := List.getElem_take
                rw [hget] at heq
                have := (List.Nodup.getElem_inj_iff hpart.2.2.2.2.2.2.2).mp heq
                omega
          obtain ⟨P', hP'r, hP'cc⟩ := (hchild.2 p.2).mpr ⟨hBne, hBmis, hnoP'⟩
          have hVC0 : ValidMCBBag G xs Y C0 := hchild.1 (List.ne_nil_of_mem hP'r)
          have hcan := validMCBBag_bp_canonical hxs hXind hVC0 hP'r
          have hnx : P'.nextIdx = none :=
            hcan.2.2.2.1.mpr (by rw [hP'cc, ← hAchar, hAeq])
          refine ⟨P', hP'r, hnx, Prod.ext ?_ hP'cc.symm⟩
          rw [hAeq]; ext x; simp [or_comm]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro C hC
        by_cases hemp : r1.1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hC
          obtain ⟨hVC, j, hj, hle, hsI, hne⟩ := hrec.1 C hC
          exact ⟨hVC, j, hj, by omega, hsI, hne⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hC
          have hr1ne : r1.1 ≠ [] := by
            intro h; simp [h] at hemp
          rcases hC with rfl | hC2
          · exact ⟨hchild.1 hr1ne, k, hklt, le_rfl, rfl, hr1ne⟩
          · obtain ⟨hVC, j, hj, hle, hsI, hne⟩ := hrec.1 C hC2
            exact ⟨hVC, j, hj, by omega, hsI, hne⟩
      · by_cases hemp : r1.1.isEmpty = true
        · simp only [hemp, ↓reduceIte]; exact hrec.2.1
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, PrefixAntichain, List.pairwise_cons]
          refine ⟨fun C hC ↦ ?_, hrec.2.1⟩
          obtain ⟨_, j, hj, hle, hCsI, _⟩ := hrec.1 C hC
          have hne : w ≠ H.sW[j]'hj := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hpart.2.2.2.2.2.2.2).mp h
            omega
          rw [hCsI]
          constructor
          · intro hp
            have h1 : [w] <+: [H.sW[j]'hj] := (List.prefix_append_right_inj H.sI).mp hp
            obtain ⟨t, ht⟩ := h1
            simp only [List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1
          · intro hp
            have h1 : [H.sW[j]'hj] <+: [w] := (List.prefix_append_right_inj H.sI).mp hp
            obtain ⟨t, ht⟩ := h1
            simp only [List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1.symm
      · intro C hC
        by_cases hemp : r1.1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hC; exact hrec.2.2.1 C hC
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hC
          rcases hC with rfl | hC2
          · exact ⟨⟨[w], rfl⟩, fun h ↦ by have := congrArg List.length h; simp [C0] at this⟩
          · exact hrec.2.2.1 C hC2
      · intro j hj hle I hIne hImis hnoP'
        rcases eq_or_lt_of_le hle with rfl | hlt
        · obtain ⟨P', hP'r, hP'cc⟩ := (hchild.2 I).mpr ⟨hIne, hImis, hnoP'⟩
          have hemp : r1.1.isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hP'r)
          simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          exact ⟨C0, List.mem_cons_self, rfl, P', hP'r, hP'cc⟩
        · obtain ⟨C, hC, hCsI, P', hP', hP'cc⟩ := hrec.2.2.2.1 j hj hlt I hIne hImis hnoP'
          by_cases hemp : r1.1.isEmpty = true
          · simp only [hemp, ↓reduceIte]; exact ⟨C, hC, hCsI, P', hP', hP'cc⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            exact ⟨C, List.mem_cons_of_mem C0 hC, hCsI, P', hP', hP'cc⟩
      · intro p
        rw [List.mem_append, hr1_out_iff p, hrec.2.2.2.2.1 p]
        constructor
        · rintro (⟨hM, hfilt⟩ | ⟨hM, j, hj, hle, hfilt⟩)
          · exact ⟨hM, k, hklt, le_rfl, hfilt⟩
          · exact ⟨hM, j, hj, by omega, hfilt⟩
        · rintro ⟨hM, j, hj, hle, hfilt⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl ⟨hM, hfilt⟩
          · exact Or.inr ⟨hM, j, hj, hlt, hfilt⟩
      · rw [List.nodup_append]
        refine ⟨hbpsSpec.2.2.2.2.1, hrec.2.2.2.2.2.1, fun p hp1 q hq2 hpq ↦ ?_⟩
        subst hpq
        have h1 := ((hr1_out_iff p).mp hp1).2
        obtain ⟨_, j, hj, hlt, h2⟩ := (hrec.2.2.2.2.1 p).mp hq2
        have heq : H.sI ++ [w] = H.sI ++ [H.sW[j]'hj] := h1.symm.trans h2
        have hwj : w = H.sW[j]'hj := by simpa using List.append_cancel_left heq
        have := (List.Nodup.getElem_inj_iff hpart.2.2.2.2.2.2.2).mp hwj
        omega
      · rw [hbpsSpec.2.2.2.2.2, hrec.2.2.2.2.2.2, Finset.sum_eq_sum_Ico_succ_bot hklt]
  exact haux (H.sW.length - k) k rfl hk

/-- Exact specification of `mcbFilterInit` on a duplicate-free list of MISs. -/
theorem mcbFilterInit_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (sW : List V) (sP neighYset : Finset V) :
    ∀ misList : List (Finset V), misList.Nodup →
      let r := mcbFilterInit G v sW sP neighYset misList
      (∀ P ∈ r.1, P.ccI ∈ misList ∧ P.ccI.Nonempty ∧
        (∀ x ∈ sP, x ∉ commonNeigh G P.ccI) ∧
        P.ccO = neighYset \ P.ccI ∧ P.nextIdx = mcbNextIdx G sW P.ccI) ∧
      (∀ I ∈ misList, I.Nonempty → (∀ x ∈ sP, x ∉ commonNeigh G I) →
        ∃ P ∈ r.1, P.ccI = I) ∧
      (r.1.map (·.ccI)).Nodup ∧
      (∀ p, p ∈ r.2 ↔ ∃ P ∈ r.1, P.nextIdx = none ∧ p = ({v}, P.ccI)) ∧
      r.2.Nodup := by
  intro misList
  induction misList with
  | nil => intro _; simp [mcbFilterInit]
  | cons I Is ih =>
    intro hnd
    obtain ⟨hInot, hIsnd⟩ := List.nodup_cons.mp hnd
    have hrec := ih hIsnd
    dsimp [mcbFilterInit]
    by_cases hgood : I.Nonempty ∧ ∀ x ∈ sP, x ∉ commonNeigh G I
    · simp only [eq_true hgood, ↓reduceIte]
      set nextIdx := mcbNextIdx G sW I
      set bp : MCBBlueprint V := ⟨I, neighYset \ I, nextIdx⟩
      refine ⟨fun P hP ↦ ?_, fun J hJ hJne hJnoP ↦ ?_, ?_, fun p ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hP with rfl | hPr
        · exact ⟨List.mem_cons_self, hgood.1, hgood.2, rfl, rfl⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hrec.1 P hPr
          exact ⟨List.mem_cons_of_mem I h1, h2, h3, h4, h5⟩
      · rcases List.mem_cons.mp hJ with rfl | hJr
        · exact ⟨bp, List.mem_cons_self, rfl⟩
        · obtain ⟨P, hPr, hPcc⟩ := hrec.2.1 J hJr hJne hJnoP
          exact ⟨P, List.mem_cons_of_mem bp hPr, hPcc⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hrec.2.2.1⟩
        intro hm
        obtain ⟨P, hPr, hcc⟩ := List.mem_map.mp hm
        dsimp [bp] at hcc
        exact hInot (hcc ▸ (hrec.1 P hPr).1)
      · by_cases hnx : nextIdx = none
        · simp only [hnx, ↓reduceIte]
          rw [List.mem_cons]
          constructor
          · rintro (rfl | hp)
            · exact ⟨bp, List.mem_cons_self, hnx, rfl⟩
            · obtain ⟨P, hPr, hPnx, rfl⟩ := (hrec.2.2.2.1 p).mp hp
              exact ⟨P, List.mem_cons_of_mem bp hPr, hPnx, rfl⟩
          · rintro ⟨P, hP, hPnx, rfl⟩
            rcases List.mem_cons.mp hP with rfl | hPr
            · exact Or.inl rfl
            · exact Or.inr ((hrec.2.2.2.1 _).mpr ⟨P, hPr, hPnx, rfl⟩)
        · simp only [hnx, ↓reduceIte]
          constructor
          · intro hp
            obtain ⟨P, hPr, hPnx, rfl⟩ := (hrec.2.2.2.1 p).mp hp
            exact ⟨P, List.mem_cons_of_mem bp hPr, hPnx, rfl⟩
          · rintro ⟨P, hP, hPnx, rfl⟩
            rcases List.mem_cons.mp hP with rfl | hPr
            · exact absurd hPnx hnx
            · exact (hrec.2.2.2.1 _).mpr ⟨P, hPr, hPnx, rfl⟩
      · by_cases hnx : nextIdx = none
        · simp only [hnx, ↓reduceIte, List.nodup_cons]
          refine ⟨?_, hrec.2.2.2.2⟩
          intro hm
          obtain ⟨P, hPr, _, heq⟩ := (hrec.2.2.2.1 _).mp hm
          have hcc : I = P.ccI := congrArg Prod.snd heq
          exact hInot (hcc ▸ (hrec.1 P hPr).1)
        · simp only [hnx, ↓reduceIte]; exact hrec.2.2.2.2
    · simp only [hgood, ↓reduceIte]
      refine ⟨fun P hP ↦ ?_, fun J hJ hJne hJnoP ↦ ?_,
        hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hrec.1 P hP
        exact ⟨List.mem_cons_of_mem I h1, h2, h3, h4, h5⟩
      · rcases List.mem_cons.mp hJ with rfl | hJr
        · exact absurd ⟨hJne, hJnoP⟩ hgood
        · exact hrec.2.1 J hJr hJne hJnoP

end MCBInvariants

end Papers.arxiv_1810_11421

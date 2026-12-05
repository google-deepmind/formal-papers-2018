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

public import Papers.arxiv_1810_11421.MCB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `OCT-MIB` Algorithm: Definitions, Blueprints, and Bag Invariants

This module defines the `OCT-MIB` algorithm (Sections 4–5 and Appendix B, `sec:octmib`,
`main.tex:466-511, 845-908`) of Kloster, Sullivan, and van der Poel (`arXiv:1810.11421`),
including its blueprint and bag data structures, bipartite phase, 3-round initialization phase,
worklist expansion phase with `next`-pruning and `(CC_I', IF_I')` deduplication, exact soundness
bag invariant, canonical oriented MIB map, and single-bag expansion specification.

Soundness, partial completeness, and Theorem `thm:octmibcomplexity` (`O(M m n n_O^2 I_O)` time
and `O(M n)` space) are proved in `Papers.arxiv_1810_11421.OctMIB`; counterexamples to
Theorem `thm:octmibcorrect` and the sharp complexity-preserving repair `octmibRepaired` are proved
in `Papers.arxiv_1810_11421.OctMIBCounterexample`.

## Main definitions

- `Papers.arxiv_1810_11421.OctBlueprint`, `Papers.arxiv_1810_11421.OctBag`,
  `Papers.arxiv_1810_11421.OctMIBResult`: blueprint, bag, and result records for `OCT-MIB`.
- `Papers.arxiv_1810_11421.octNextIdx`, `Papers.arxiv_1810_11421.octFutureMax`,
  `Papers.arxiv_1810_11421.octIsMaximal`: blueprint checks (`main.tex:861, 872-878`).
- `Papers.arxiv_1810_11421.octExpandBps`, `Papers.arxiv_1810_11421.octExpandBagAux`,
  `Papers.arxiv_1810_11421.octWorklist`, `Papers.arxiv_1810_11421.octFilterInit`,
  `Papers.arxiv_1810_11421.octInitAux`, `Papers.arxiv_1810_11421.octRunForMIS`,
  `Papers.arxiv_1810_11421.octBipartitePhase`, `Papers.arxiv_1810_11421.octmib`:
  `TimeM`-instrumented literal `OCT-MIB` algorithm.
- `Papers.arxiv_1810_11421.SoundOctBag`, `Papers.arxiv_1810_11421.OctPrefixAntichain`,
  `Papers.arxiv_1810_11421.octCanonMIB`: bag invariant and canonical MIB injection.

## Main results

- `Papers.arxiv_1810_11421.soundOctBag_bp_canonical`: canonical oriented MIB associated to any
  future-maximal blueprint in a sound `OCT-MIB` bag.
- `Papers.arxiv_1810_11421.octExpandBagAux_spec`: single-bag expansion soundness,
  prefix-antichain preservation, and exact expansion count.
- `Papers.arxiv_1810_11421.octWorklist_time_eq`: exact tick accounting for `octWorklist`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section OctMIBDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A blueprint inside an `OCT-MIB` bag (`main.tex:845-862`), storing `IF_I`, `CC_I`, `IF_O`,
`CC_O`, and the `next` index in `S_W` (`none` represents `∞`). -/
@[ext] structure OctBlueprint (V : Type*) where
  /-- Independent-from `S_I` left-side vertices `IF_I ⊆ (L ∪ R) ∩ I(S_I)`. -/
  ifI : Finset V
  /-- Completely-connected right-side vertices `CC_I ⊆ C(S_I)`. -/
  ccI : Finset V
  /-- Excluded independent-from vertices `IF_O = ((L ∪ R) ∩ I(S_I)) \ IF_I`. -/
  ifO : Finset V
  /-- Excluded common neighbors `CC_O = C(S_I) \ CC_I`. -/
  ccO : Finset V
  /-- First index in `S_W ∩ I(IF_I) ∩ C(CC_I)` (`none` for `∞`). -/
  nextIdx : Option ℕ
  deriving DecidableEq

/-- A bag in `OCT-MIB` (`main.tex:845-860, 898`), sharing `S_I`, `S_W`, `S_P`, and `O_IF` across
all blueprints it holds. -/
@[ext] structure OctBag (V : Type*) where
  /-- Ordered left-side vertices `S_I` in the ordering `xs` of the current MIS `S ⊆ O`. -/
  sI : List V
  /-- Remaining candidate suffix `S_W` of `xs` after `S_I`. -/
  sW : List V
  /-- Previously considered vertices `S_P = S \ (S_I ∪ S_W)`. -/
  sP : Finset V
  /-- Outside OCT vertices `O_IF = (O \ S) ∩ I(S_I)`. -/
  oIF : Finset V
  /-- Future-maximal blueprints stored at this bag. -/
  bps : List (OctBlueprint V)

/-- Output and resource-accounting record returned by `octmib` and its phases. -/
@[ext] structure OctMIBResult (V : Type*) where
  /-- Emitted bicliques `(A, B)`. -/
  mibs : List (Finset V × Finset V)
  /-- Maximum number of blueprints simultaneously stored in any active worklist. -/
  peakBlueprints : ℕ
  /-- Total number of non-pruned blueprint expansion steps executed in `OCT-MIB`'s worklist. -/
  totalExpansions : ℕ

/-- `next` index of a blueprint in `sW` (`main.tex:861, 896, 907`): the first index in
`S_W ∩ I(IF_I) ∩ C(CC_I)`, or `none` (`∞`) if none exists. -/
def octNextIdx (G : SimpleGraph V) [DecidableRel G.Adj]
    (sW : List V) (ifI ccI : Finset V) : Option ℕ :=
  sW.findIdx? fun w ↦ decide (w ∈ commonNeigh G ccI ∧ w ∈ indepFrom G ifI)

/-- Characterization of `octNextIdx = none`. -/
theorem octNextIdx_eq_none_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (sW : List V) (ifI ccI : Finset V) :
    octNextIdx G sW ifI ccI = none ↔
      ∀ w ∈ sW, ¬ (w ∈ commonNeigh G ccI ∧ w ∈ indepFrom G ifI) := by
  rw [octNextIdx, findIdx?_eq_none_iff]
  simp only [decide_eq_false_iff_not]

/-- Characterization of `octNextIdx = some j`. -/
theorem octNextIdx_eq_some_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (sW : List V) (ifI ccI : Finset V) (j : ℕ) :
    octNextIdx G sW ifI ccI = some j ↔
      ∃ (hj : j < sW.length),
        (sW[j] ∈ commonNeigh G ccI ∧ sW[j] ∈ indepFrom G ifI) ∧
        ∀ i (hi : i < j),
          ¬ (sW[i]'(hi.trans hj) ∈ commonNeigh G ccI ∧
            sW[i]'(hi.trans hj) ∈ indepFrom G ifI) := by
  rw [octNextIdx, findIdx?_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]

/-- Future-maximality check for `OCT-MIB` (`main.tex:873-877`): none of (i)
`S_P ∩ C(CC_I) ∩ I(IF_I)`, (ii) `CC_O ∩ I(CC_I) ∩ C(IF_I)`, or (iii)
`IF_O ∩ I(IF_I) ∩ C(CC_I)` is nonempty. -/
def octFutureMax (G : SimpleGraph V) [DecidableRel G.Adj]
    (sP ifI ccI ifO ccO : Finset V) : Bool :=
  decide (∀ x ∈ sP, ¬ (x ∈ commonNeigh G ccI ∧ x ∈ indepFrom G ifI)) &&
  decide (∀ y ∈ ccO, ¬ (y ∈ indepFrom G ccI ∧ y ∈ commonNeigh G ifI)) &&
  decide (∀ z ∈ ifO, ¬ (z ∈ indepFrom G ifI ∧ z ∈ commonNeigh G ccI))

/-- Characterization of `octFutureMax = true`. -/
theorem octFutureMax_eq_true_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (sP ifI ccI ifO ccO : Finset V) :
    octFutureMax G sP ifI ccI ifO ccO = true ↔
      (∀ x ∈ sP, ¬ (x ∈ commonNeigh G ccI ∧ x ∈ indepFrom G ifI)) ∧
      (∀ y ∈ ccO, ¬ (y ∈ indepFrom G ccI ∧ y ∈ commonNeigh G ifI)) ∧
      (∀ z ∈ ifO, ¬ (z ∈ indepFrom G ifI ∧ z ∈ commonNeigh G ccI)) := by
  simp only [octFutureMax, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Global maximality check for a future-maximal `OCT-MIB` blueprint (`main.tex:878`):
`(S_W ∪ O_IF) ∩ (C(CC_I) ∩ I(IF_I)) = ∅`. -/
def octIsMaximal (G : SimpleGraph V) [DecidableRel G.Adj]
    (sW : List V) (oIF ifI ccI : Finset V) : Bool :=
  decide (octNextIdx G sW ifI ccI = none ∧
    ∀ o ∈ oIF, ¬ (o ∈ commonNeigh G ccI ∧ o ∈ indepFrom G ifI))

/-- Characterization of `octIsMaximal = true`. -/
theorem octIsMaximal_eq_true_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (sW : List V) (oIF ifI ccI : Finset V) :
    octIsMaximal G sW oIF ifI ccI = true ↔
      octNextIdx G sW ifI ccI = none ∧
      ∀ o ∈ oIF, ¬ (o ∈ commonNeigh G ccI ∧ o ∈ indepFrom G ifI) := by
  simp only [octIsMaximal, decide_eq_true_eq]

/-- Expand all blueprints in an `OCT-MIB` bag with a single vertex `w = sW[j]`
(`main.tex:900-908`), pruning blueprints with `next < j`, deduplicating `(CC_I', IF_I')` via
`seen`, and charging `costExp` ticks per non-pruned expansion. -/
def octExpandBps (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' : Finset V) (j : ℕ) :
    List (OctBlueprint V) → Finset (Finset V × Finset V) →
    TimeM ℕ (List (OctBlueprint V) × List (Finset V × Finset V) × ℕ)
  | [], _ => pure ([], [], 0)
  | P :: Ps, seen =>
    let skip : Bool :=
      match P.nextIdx with
      | none => false
      | some j₀ => decide (j₀ < j)
    if skip then
      octExpandBps G costExp sI w sW' sP' oIF' j Ps seen
    else do
      TimeM.tick costExp
      let ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
      let ccI' := P.ccI.filter fun y ↦ G.Adj w y
      let ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
      let ccO' := P.ccO.filter fun y ↦ G.Adj w y
      if ccI'.Nonempty ∧ octFutureMax G sP' ifI' ccI' ifO' ccO' = true ∧
          (ccI', ifI') ∉ seen then
        let next' := octNextIdx G sW' ifI' ccI'
        let bp' : OctBlueprint V := ⟨ifI', ccI', ifO', ccO', next'⟩
        let (bpsRest, outRest, expRest) ←
          octExpandBps G costExp sI w sW' sP' oIF' j Ps (insert (ccI', ifI') seen)
        let out' :=
          if octIsMaximal G sW' oIF' ifI' ccI' = true then
            (insert w sI.toFinset ∪ ifI', ccI') :: outRest
          else outRest
        pure (bp' :: bpsRest, out', expRest + 1)
      else
        let (bpsRest, outRest, expRest) ←
          octExpandBps G costExp sI w sW' sP' oIF' j Ps seen
        pure (bpsRest, outRest, expRest + 1)

/-- Reduction lemma for `octExpandBps` on an empty blueprint list. -/
theorem octExpandBps_nil (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' : Finset V) (j : ℕ)
    (seen : Finset (Finset V × Finset V)) :
    octExpandBps G costExp sI w sW' sP' oIF' j [] seen = pure ([], [], 0) := by
  rfl

/-- Reduction lemma for `octExpandBps` on a nonempty blueprint list. -/
theorem octExpandBps_cons (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' : Finset V) (j : ℕ)
    (P : OctBlueprint V) (Ps : List (OctBlueprint V)) (seen : Finset (Finset V × Finset V)) :
    octExpandBps G costExp sI w sW' sP' oIF' j (P :: Ps) seen =
      (let skip : Bool :=
        match P.nextIdx with
        | none => false
        | some j₀ => decide (j₀ < j)
      if skip then
        octExpandBps G costExp sI w sW' sP' oIF' j Ps seen
      else do
        TimeM.tick costExp
        let ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
        let ccI' := P.ccI.filter fun y ↦ G.Adj w y
        let ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
        let ccO' := P.ccO.filter fun y ↦ G.Adj w y
        if ccI'.Nonempty ∧ octFutureMax G sP' ifI' ccI' ifO' ccO' = true ∧
            (ccI', ifI') ∉ seen then
          let next' := octNextIdx G sW' ifI' ccI'
          let bp' : OctBlueprint V := ⟨ifI', ccI', ifO', ccO', next'⟩
          let (bpsRest, outRest, expRest) ←
            octExpandBps G costExp sI w sW' sP' oIF' j Ps (insert (ccI', ifI') seen)
          let out' :=
            if octIsMaximal G sW' oIF' ifI' ccI' = true then
              (insert w sI.toFinset ∪ ifI', ccI') :: outRest
            else outRest
          pure (bp' :: bpsRest, out', expRest + 1)
        else
          let (bpsRest, outRest, expRest) ←
            octExpandBps G costExp sI w sW' sP' oIF' j Ps seen
          pure (bpsRest, outRest, expRest + 1)) := by
  rfl

/-- Branch on an `OCT-MIB` bag with every vertex in its remaining suffix `rem`
(`main.tex:898-908`). -/
def octExpandBagAux (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V) :
    List V → ℕ → Finset V →
    TimeM ℕ (List (OctBag V) × List (Finset V × Finset V) × ℕ)
  | [], _, _ => pure ([], [], 0)
  | w :: ws, j, sPcur => do
      let oIF' := oIF.filter fun u ↦ ¬ G.Adj w u
      let (cbps, out1, exp1) ← octExpandBps G costExp sI w ws sPcur oIF' j bps ∅
      let (cbags, out2, exp2) ←
        octExpandBagAux G costExp sI bps oIF ws (j + 1) (insert w sPcur)
      let bags :=
        if cbps.isEmpty then cbags else ⟨sI ++ [w], ws, sPcur, oIF', cbps⟩ :: cbags
      pure (bags, out1 ++ out2, exp1 + exp2)

/-- Reduction lemma for `octExpandBagAux` on an empty suffix. -/
theorem octExpandBagAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V) (j : ℕ) (sPcur : Finset V) :
    octExpandBagAux G costExp sI bps oIF [] j sPcur = pure ([], [], 0) := by
  rfl

/-- Reduction lemma for `octExpandBagAux` on a nonempty suffix. -/
theorem octExpandBagAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V)
    (w : V) (ws : List V) (j : ℕ) (sPcur : Finset V) :
    octExpandBagAux G costExp sI bps oIF (w :: ws) j sPcur =
      (do
        let oIF' := oIF.filter fun u ↦ ¬ G.Adj w u
        let (cbps, out1, exp1) ← octExpandBps G costExp sI w ws sPcur oIF' j bps ∅
        let (cbags, out2, exp2) ←
          octExpandBagAux G costExp sI bps oIF ws (j + 1) (insert w sPcur)
        let bags :=
          if cbps.isEmpty then cbags else ⟨sI ++ [w], ws, sPcur, oIF', cbps⟩ :: cbags
        pure (bags, out1 ++ out2, exp1 + exp2)) := by
  rfl

/-- Each `OCT-MIB` bag expansion strictly decreases the exponential suffix-length weight
`∑ 2 ^ |S_W|`. -/
theorem octExpandBagAux_weight_lt (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V) :
    ∀ (rem : List V) (j : ℕ) (sPcur : Finset V),
      ((octExpandBagAux G costExp sI bps oIF rem j sPcur).ret.1.map
          fun b ↦ 2 ^ b.sW.length).sum < 2 ^ rem.length := by
  intro rem
  induction rem with
  | nil => intro j sPcur; simp [octExpandBagAux]
  | cons w ws ih =>
    intro j sPcur
    dsimp [octExpandBagAux]
    have hrec := ih (j + 1) (insert w sPcur)
    split_ifs
    · have hpow : 2 ^ ws.length ≤ 2 ^ (ws.length + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      omega
    · simp only [List.map_cons, List.sum_cons, pow_succ]
      omega

/-- Worklist expansion loop of `OCT-MIB` (`main.tex:898-908`). Terminates because replacing a bag
of weight `2 ^ |S_W|` by its child bags strictly decreases `∑ 2 ^ |S_W|`. -/
def octWorklist (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (T : List (OctBag V)) : TimeM ℕ (OctMIBResult V) :=
  match T with
  | [] => pure ⟨[], 0, 0⟩
  | H :: Trest =>
    let step := octExpandBagAux G costExp H.sI H.bps H.oIF H.sW 0 H.sP
    let res2 := octWorklist G costExp (step.ret.1 ++ Trest)
    let curBps := ((H :: Trest).map fun b ↦ b.bps.length).sum
    ⟨⟨step.ret.2.1 ++ res2.ret.mibs,
      max curBps res2.ret.peakBlueprints,
      step.ret.2.2 + res2.ret.totalExpansions⟩,
     step.time + res2.time⟩
termination_by (T.map fun b ↦ 2 ^ b.sW.length).sum
decreasing_by
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have hlt := octExpandBagAux_weight_lt G costExp H.sI H.bps H.oIF H.sW 0 H.sP
  omega

/-- Reduction lemma for `octWorklist` on the empty worklist. -/
theorem octWorklist_nil (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ) :
    octWorklist G costExp ([] : List (OctBag V)) = pure ⟨[], 0, 0⟩ := by
  rw [octWorklist]

/-- Reduction lemma for `octWorklist` on a nonempty worklist `H :: Trest`. -/
theorem octWorklist_cons (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (H : OctBag V) (Trest : List (OctBag V)) :
    let step := octExpandBagAux G costExp H.sI H.bps H.oIF H.sW 0 H.sP
    let res2 := octWorklist G costExp (step.ret.1 ++ Trest)
    let curBps := ((H :: Trest).map fun b ↦ b.bps.length).sum
    octWorklist G costExp (H :: Trest) =
      ⟨⟨step.ret.2.1 ++ res2.ret.mibs,
        max curBps res2.ret.peakBlueprints,
        step.ret.2.2 + res2.ret.totalExpansions⟩,
       step.time + res2.time⟩ := by
  dsimp only
  conv_lhs => rw [octWorklist]

/-- Filter and deduplicate candidate `(IF_I, CC_I)` blueprints produced during the three
initialization rounds for a vertex `v ∈ S` (`main.tex:896`). -/
def octFilterInit (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (sW : List V) (sP oIF neighSet lrNonNeigh : Finset V) :
    List (Finset V × Finset V) → Finset (Finset V × Finset V) →
    List (OctBlueprint V) × List (Finset V × Finset V)
  | [], _ => ([], [])
  | (ifI, ccI) :: rest, seen =>
      let ifO := lrNonNeigh \ ifI
      let ccO := neighSet \ ccI
      if ccI.Nonempty ∧ octFutureMax G sP ifI ccI ifO ccO = true ∧
          (ccI, ifI) ∉ seen then
        let nextIdx := octNextIdx G sW ifI ccI
        let bp : OctBlueprint V := ⟨ifI, ccI, ifO, ccO, nextIdx⟩
        let (bpsRest, outRest) :=
          octFilterInit G v sW sP oIF neighSet lrNonNeigh rest (insert (ccI, ifI) seen)
        let outs' :=
          if octIsMaximal G sW oIF ifI ccI = true then
            (insert v ifI, ccI) :: outRest
          else outRest
        (bp :: bpsRest, outs')
      else
        octFilterInit G v sW sP oIF neighSet lrNonNeigh rest seen

/-- Initialization phase of `OCT-MIB` for a single MIS `S = xs.toFinset` of `O`
(`main.tex:883-896`): executes Rounds 1, 2, and 3 for each vertex `s_i` in `xs` in order. -/
def octInitAux (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (S : Finset V) :
    List V → Finset V →
    TimeM ℕ (List (OctBag V) × List (Finset V × Finset V) × ℕ)
  | [], _ => pure ([], [], 0)
  | v :: vs, sPcur => do
      let oIF := (D.O \ S).filter fun u ↦ ¬ G.Adj v u
      let lrNonNeigh := (D.L ∪ D.R) \ G.neighborFinset v
      -- Round 1: Tsukiyama MIS on N(v)
      let nV := (ls ++ rs ++ os).filter fun u ↦ decide (G.Adj v u)
      let r1MIS ← tsukiyamaMIS G costStep nV
      let cands1 : List (Finset V × Finset V) :=
        (r1MIS.filter fun I ↦ decide (I.Nonempty ∧ ∀ u ∈ lrNonNeigh, u ∉ commonNeigh G I)).map
          fun I ↦ (∅, I)
      -- Round 2: MCB on (N̄_L(v), (R ∩ N(v)) ++ (O ∩ N(v)))
      let x2 := ls.filter fun u ↦ decide (¬ G.Adj v u)
      let y2 := (rs.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
      let r2Res ← mcbRun G costStep costExp x2 y2
      let cands2 : List (Finset V × Finset V) :=
        r2Res.mcbs.map fun p ↦
          let nRplus := (D.R \ G.neighborFinset v).filter fun r ↦
            r ∈ indepFrom G p.1 ∧ r ∈ commonNeigh G p.2
          (p.1 ∪ nRplus, p.2)
      -- Round 3: MCB on (N̄_R(v), (L ∩ N(v)) ++ (O ∩ N(v)))
      let x3 := rs.filter fun u ↦ decide (¬ G.Adj v u)
      let y3 := (ls.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
      let r3Res ← mcbRun G costStep costExp x3 y3
      let cands3 : List (Finset V × Finset V) :=
        r3Res.mcbs.filter fun p ↦
          decide (∀ l ∈ D.L \ G.neighborFinset v, ¬ (l ∈ indepFrom G p.1 ∧ l ∈ commonNeigh G p.2))
      let (bps, out1) := octFilterInit G v vs sPcur oIF (G.neighborFinset v) lrNonNeigh
        (cands1 ++ cands2 ++ cands3) ∅
      let (bags2, out2, peak2) ← octInitAux G D costStep costExp ls rs os S vs (insert v sPcur)
      let bags := if bps.isEmpty then bags2 else ⟨[v], vs, sPcur, oIF, bps⟩ :: bags2
      let peak := max (max r2Res.peakBlueprints r3Res.peakBlueprints) peak2
      pure (bags, out1 ++ out2, peak)

/-- Reduction lemma for `octInitAux` on the empty list. -/
theorem octInitAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (S : Finset V) (sPcur : Finset V) :
    octInitAux G D costStep costExp ls rs os S [] sPcur = pure ([], [], 0) := by
  simp [octInitAux]

/-- Reduction lemma for `octInitAux` on a cons list. -/
theorem octInitAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (S : Finset V)
    (v : V) (vs : List V) (sPcur : Finset V) :
    octInitAux G D costStep costExp ls rs os S (v :: vs) sPcur =
      (do
        let oIF := (D.O \ S).filter fun u ↦ ¬ G.Adj v u
        let lrNonNeigh := (D.L ∪ D.R) \ G.neighborFinset v
        let nV := (ls ++ rs ++ os).filter fun u ↦ decide (G.Adj v u)
        let r1MIS ← tsukiyamaMIS G costStep nV
        let cands1 : List (Finset V × Finset V) :=
          (r1MIS.filter fun I ↦ decide (I.Nonempty ∧ ∀ u ∈ lrNonNeigh, u ∉ commonNeigh G I)).map
            fun I ↦ (∅, I)
        let x2 := ls.filter fun u ↦ decide (¬ G.Adj v u)
        let y2 := (rs.filter fun u ↦ decide (G.Adj v u)) ++
          (os.filter fun u ↦ decide (G.Adj v u))
        let r2Res ← mcbRun G costStep costExp x2 y2
        let cands2 : List (Finset V × Finset V) :=
          r2Res.mcbs.map fun p ↦
            let nRplus := (D.R \ G.neighborFinset v).filter fun r ↦
              r ∈ indepFrom G p.1 ∧ r ∈ commonNeigh G p.2
            (p.1 ∪ nRplus, p.2)
        let x3 := rs.filter fun u ↦ decide (¬ G.Adj v u)
        let y3 := (ls.filter fun u ↦ decide (G.Adj v u)) ++
          (os.filter fun u ↦ decide (G.Adj v u))
        let r3Res ← mcbRun G costStep costExp x3 y3
        let cands3 : List (Finset V × Finset V) :=
          r3Res.mcbs.filter fun p ↦
            decide (∀ l ∈ D.L \ G.neighborFinset v,
              ¬ (l ∈ indepFrom G p.1 ∧ l ∈ commonNeigh G p.2))
        let (bps, out1) := octFilterInit G v vs sPcur oIF (G.neighborFinset v) lrNonNeigh
          (cands1 ++ cands2 ++ cands3) ∅
        let (bags2, out2, peak2) ←
          octInitAux G D costStep costExp ls rs os S vs (insert v sPcur)
        let bags := if bps.isEmpty then bags2 else ⟨[v], vs, sPcur, oIF, bps⟩ :: bags2
        let peak := max (max r2Res.peakBlueprints r3Res.peakBlueprints) peak2
        pure (bags, out1 ++ out2, peak)) := by
  rw [octInitAux]

/-- Execute the initialization and expansion phases of `OCT-MIB` for a single MIS `S = xs.toFinset`
of `O` (`main.tex:883-908`). -/
def octRunForMIS (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os xs : List V) : TimeM ℕ (OctMIBResult V) := do
  let (initBags, initOut, initPeak) ← octInitAux G D costStep costExp ls rs os xs.toFinset xs ∅
  let res ← octWorklist G costExp initBags
  pure ⟨initOut ++ res.mibs, max initPeak res.peakBlueprints, res.totalExpansions⟩

/-- Return-value decomposition of `octRunForMIS`. -/
theorem octRunForMIS_ret (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os xs : List V) :
    let initOut := octInitAux G D costStep costExp ls rs os xs.toFinset xs ∅
    let res := octWorklist G costExp initOut.ret.1
    (octRunForMIS G D costStep costExp ls rs os xs).ret =
      ⟨initOut.ret.2.1 ++ res.ret.mibs, max initOut.ret.2.2 res.ret.peakBlueprints,
        res.ret.totalExpansions⟩ := by
  dsimp [octRunForMIS]

/-- Time decomposition of `octRunForMIS`. -/
theorem octRunForMIS_time (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os xs : List V) :
    let initOut := octInitAux G D costStep costExp ls rs os xs.toFinset xs ∅
    (octRunForMIS G D costStep costExp ls rs os xs).time =
      initOut.time + (octWorklist G costExp initOut.ret.1).time := by
  dsimp [octRunForMIS]

/-- Check each bipartite MCB for `O`-maximality, charging `costCheck` ticks per MCB
(`main.tex:881`). -/
def octFilterBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V) (costCheck : ℕ) :
    List (Finset V × Finset V) → TimeM ℕ (List (Finset V × Finset V))
  | [] => pure []
  | (A, B) :: rest => do
      TimeM.tick costCheck
      let tail ← octFilterBipartite G O costCheck rest
      if (∀ o ∈ O, ¬ (o ∈ commonNeigh G B ∧ o ∈ indepFrom G A)) ∧
          (∀ o ∈ O, ¬ (o ∈ commonNeigh G A ∧ o ∈ indepFrom G B)) then
        pure ((A, B) :: tail)
      else
        pure tail

/-- Reduction lemma for `octFilterBipartite` on the empty list. -/
theorem octFilterBipartite_nil (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : Finset V) (costCheck : ℕ) :
    octFilterBipartite G O costCheck [] = pure [] := by
  rfl

/-- Reduction lemma for `octFilterBipartite` on a nonempty list. -/
theorem octFilterBipartite_cons (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : Finset V) (costCheck : ℕ) (A B : Finset V) (rest : List (Finset V × Finset V)) :
    octFilterBipartite G O costCheck ((A, B) :: rest) =
      (do
        TimeM.tick costCheck
        let tail ← octFilterBipartite G O costCheck rest
        if (∀ o ∈ O, ¬ (o ∈ commonNeigh G B ∧ o ∈ indepFrom G A)) ∧
            (∀ o ∈ O, ¬ (o ∈ commonNeigh G A ∧ o ∈ indepFrom G B)) then
          pure ((A, B) :: tail)
        else
          pure tail) := by
  rfl

/-- Bipartite phase of `OCT-MIB` (`main.tex:880-881`): runs `mcbRun` on `G[L, R]` and retains
bicliques that cannot be extended by any OCT vertex. -/
def octBipartitePhase (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs : List V) : TimeM ℕ (OctMIBResult V) := do
  let bRes ← mcbRun G costStep costExp ls rs
  let filtered ← octFilterBipartite G D.O costCheck bRes.mcbs
  pure ⟨filtered, bRes.peakBlueprints, bRes.totalExpansions⟩

/-- Return-value decomposition of `octBipartitePhase`. -/
theorem octBipartitePhase_ret (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs : List V) :
    let bRes := mcbRun G costStep costExp ls rs
    let filtered := octFilterBipartite G D.O costCheck bRes.ret.mcbs
    (octBipartitePhase G D costStep costExp costCheck ls rs).ret =
      ⟨filtered.ret, bRes.ret.peakBlueprints, bRes.ret.totalExpansions⟩ := by
  dsimp [octBipartitePhase]

/-- Time decomposition of `octBipartitePhase`. -/
theorem octBipartitePhase_time (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs : List V) :
    let bRes := mcbRun G costStep costExp ls rs
    (octBipartitePhase G D costStep costExp costCheck ls rs).time =
      bRes.time + (octFilterBipartite G D.O costCheck bRes.ret.mcbs).time := by
  dsimp [octBipartitePhase]

/-- Loop over a list of MISs of `O`, running `octRunForMIS` on each using ordering `ordS`. -/
def octRunAllMIS (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (ordS : Finset V → List V) :
    List (Finset V) → TimeM ℕ (OctMIBResult V)
  | [] => pure ⟨[], 0, 0⟩
  | S :: Ss => do
      let r1 ← octRunForMIS G D costStep costExp ls rs os (ordS S)
      let r2 ← octRunAllMIS G D costStep costExp ls rs os ordS Ss
      pure ⟨r1.mibs ++ r2.mibs, max r1.peakBlueprints r2.peakBlueprints,
        r1.totalExpansions + r2.totalExpansions⟩

/-- Reduction lemma for `octRunAllMIS` on the empty list. -/
theorem octRunAllMIS_nil (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (ordS : Finset V → List V) :
    octRunAllMIS G D costStep costExp ls rs os ordS [] = pure ⟨[], 0, 0⟩ := by
  rfl

/-- Return-value decomposition of `octRunAllMIS` on a nonempty list. -/
theorem octRunAllMIS_cons_ret (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (ordS : Finset V → List V)
    (S : Finset V) (Ss : List (Finset V)) :
    let r1 := octRunForMIS G D costStep costExp ls rs os (ordS S)
    let r2 := octRunAllMIS G D costStep costExp ls rs os ordS Ss
    (octRunAllMIS G D costStep costExp ls rs os ordS (S :: Ss)).ret =
      ⟨r1.ret.mibs ++ r2.ret.mibs, max r1.ret.peakBlueprints r2.ret.peakBlueprints,
        r1.ret.totalExpansions + r2.ret.totalExpansions⟩ := by
  dsimp [octRunAllMIS]

/-- Time decomposition of `octRunAllMIS` on a nonempty list. -/
theorem octRunAllMIS_cons_time (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp : ℕ) (ls rs os : List V) (ordS : Finset V → List V)
    (S : Finset V) (Ss : List (Finset V)) :
    (octRunAllMIS G D costStep costExp ls rs os ordS (S :: Ss)).time =
      (octRunForMIS G D costStep costExp ls rs os (ordS S)).time +
      (octRunAllMIS G D costStep costExp ls rs os ordS Ss).time := by
  dsimp [octRunAllMIS]

/-- Full literal `OCT-MIB` algorithm (`alg:losemibpseudo`, `sec:octmib`, `main.tex:466-490,
880-908`): bipartite phase followed by Tsukiyama MIS enumeration on `O` and per-MIS
initialization + expansion using vertex orderings `ordS`. -/
def octmib (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs os : List V)
    (ordS : Finset V → List V) : TimeM ℕ (OctMIBResult V) := do
  let bip ← octBipartitePhase G D costStep costExp costCheck ls rs
  let misList ← tsukiyamaMIS G costStep os
  let octRes ← octRunAllMIS G D costStep costExp ls rs os ordS misList
  pure ⟨bip.mibs ++ octRes.mibs, max bip.peakBlueprints octRes.peakBlueprints,
    bip.totalExpansions + octRes.totalExpansions⟩

/-- Return-value decomposition of `octmib`. -/
theorem octmib_ret (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs os : List V) (ordS : Finset V → List V) :
    let bip := octBipartitePhase G D costStep costExp costCheck ls rs
    let misList := tsukiyamaMIS G costStep os
    let octRes := octRunAllMIS G D costStep costExp ls rs os ordS misList.ret
    (octmib G D costStep costExp costCheck ls rs os ordS).ret =
      ⟨bip.ret.mibs ++ octRes.ret.mibs, max bip.ret.peakBlueprints octRes.ret.peakBlueprints,
        bip.ret.totalExpansions + octRes.ret.totalExpansions⟩ := by
  dsimp [octmib]

/-- Time decomposition of `octmib`. -/
theorem octmib_time (G : SimpleGraph V) [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ) (ls rs os : List V) (ordS : Finset V → List V) :
    let bip := octBipartitePhase G D costStep costExp costCheck ls rs
    let misList := tsukiyamaMIS G costStep os
    let octRes := octRunAllMIS G D costStep costExp ls rs os ordS misList.ret
    (octmib G D costStep costExp costCheck ls rs os ordS).time =
      bip.time + misList.time + octRes.time := by
  dsimp [octmib]; ring

end OctMIBDefs

section OctMIBInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Exact time accounting for `octWorklist` -/

private theorem octExpandBps_time_eq (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' : Finset V) (j : ℕ) :
    ∀ (bps : List (OctBlueprint V)) (seen : Finset (Finset V × Finset V)),
      (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).time =
        (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret.2.2 * costExp := by
  intro bps
  induction bps with
  | nil => intro seen; simp [octExpandBps]
  | cons P Ps ih =>
    intro seen
    dsimp [octExpandBps]
    by_cases hskip : (match P.nextIdx with | none => false | some j₀ => decide (j₀ < j)) = true
    · simp only [hskip, ↓reduceIte]
      exact ih seen
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      set ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
      set ccI' := P.ccI.filter fun y ↦ G.Adj w y
      set ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
      set ccO' := P.ccO.filter fun y ↦ G.Adj w y
      by_cases hgood : ccI'.Nonempty ∧ octFutureMax G sP' ifI' ccI' ifO' ccO' = true ∧
          (ccI', ifI') ∉ seen
      · simp only [eq_true hgood, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
          TimeM.time_pure, TimeM.ret_pure, TimeM.time_tick, add_zero]
        have hrec := ih (insert (ccI', ifI') seen)
        rw [hrec]; ring
      · simp only [hgood, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
          TimeM.time_pure, TimeM.ret_pure, TimeM.time_tick, add_zero]
        have hrec := ih seen
        rw [hrec]; ring

private theorem octExpandBagAux_time_eq (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V) :
    ∀ (rem : List V) (j : ℕ) (sPcur : Finset V),
      (octExpandBagAux G costExp sI bps oIF rem j sPcur).time =
        (octExpandBagAux G costExp sI bps oIF rem j sPcur).ret.2.2 * costExp := by
  intro rem
  induction rem with
  | nil => intro j sPcur; simp [octExpandBagAux]
  | cons w ws ih =>
    intro j sPcur
    dsimp [octExpandBagAux]
    rw [octExpandBps_time_eq, ih (j + 1) (insert w sPcur)]
    ring

/-- Exact tick count of `octWorklist`: every non-pruned blueprint expansion costs `costExp`. -/
theorem octWorklist_time_eq (G : SimpleGraph V) [DecidableRel G.Adj] (costExp : ℕ) :
    ∀ (W : ℕ) (T : List (OctBag V)), (T.map fun b ↦ 2 ^ b.sW.length).sum ≤ W →
      (octWorklist G costExp T).time = (octWorklist G costExp T).ret.totalExpansions * costExp := by
  intro W
  induction W with
  | zero =>
    intro T hW
    cases T with
    | nil => rw [octWorklist_nil]; simp
    | cons H Trest =>
      exfalso
      simp only [List.map_cons, List.sum_cons] at hW
      have hpos : 0 < 2 ^ H.sW.length := Nat.pos_of_ne_zero (by positivity)
      omega
  | succ W ih =>
    intro T hW
    cases T with
    | nil => rw [octWorklist_nil]; simp
    | cons H Trest =>
      rw [octWorklist_cons]
      dsimp only
      have hlt := octExpandBagAux_weight_lt G costExp H.sI H.bps H.oIF H.sW 0 H.sP
      simp only [List.map_cons, List.sum_cons] at hW
      have hW' : (((octExpandBagAux G costExp H.sI H.bps H.oIF H.sW 0 H.sP).ret.1 ++ Trest).map
          fun b ↦ 2 ^ b.sW.length).sum ≤ W := by
        simp only [List.map_append, List.sum_append]; omega
      rw [octExpandBagAux_time_eq, ih _ hW']
      ring

/-! ### Exact `SoundOctBag` invariant and canonical MIB mapping -/

/-- Position in `xs` of the last vertex of `H.sI`, uniquely determined from `xs.length` and
`H.sW.length`. -/
@[expose] def octBagIdx (xs : List V) (H : OctBag V) : ℕ :=
  xs.length - H.sW.length - 1

/-- Structural and mathematical soundness invariant satisfied by every bag `H` created by
`OCT-MIB` (`main.tex:845-908`). -/
structure SoundOctBag (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OctDecomposition G) (xs : List V) (H : OctBag V) : Prop where
  /-- `S_I` is nonempty. -/
  sI_ne : H.sI ≠ []
  /-- `S_W` is a proper suffix of `xs`. -/
  sW_lt : H.sW.length < xs.length
  /-- `S_W` is the suffix of `xs` strictly after `octBagIdx xs H`. -/
  sW_eq : H.sW = xs.drop (octBagIdx xs H + 1)
  /-- `S_I` is contained in `xs.take (octBagIdx xs H + 1)`. -/
  sI_sub : H.sI.toFinset ⊆ (xs.take (octBagIdx xs H + 1)).toFinset
  /-- The last index `octBagIdx xs H` lies in `H.sI`. -/
  last_mem : ∀ hlt : octBagIdx xs H < xs.length, xs[octBagIdx xs H]'hlt ∈ H.sI
  /-- `S_I` is ordered consistently with `xs`. -/
  sI_eq_filter :
    H.sI = (xs.take (octBagIdx xs H + 1)).filter fun u ↦ decide (u ∈ H.sI.toFinset)
  /-- `S_P` consists of all vertices in `xs.take (octBagIdx xs H + 1)` outside `S_I`. -/
  sP_eq : H.sP = (xs.take (octBagIdx xs H + 1)).toFinset \ H.sI.toFinset
  /-- `O_IF = (O \ S) ∩ I(S_I)`. -/
  oIF_eq : H.oIF = (D.O \ xs.toFinset) ∩ indepFrom G H.sI.toFinset
  /-- All blueprints in the bag have distinct `(CC_I, IF_I)` pairs. -/
  bps_nodup : (H.bps.map fun P ↦ (P.ccI, P.ifI)).Nodup
  /-- Every blueprint in the bag is a valid, future-maximal blueprint of `OCT-MIB`. -/
  bps_sound : ∀ P ∈ H.bps,
    P.ccI.Nonempty ∧
    P.ccI ⊆ commonNeigh G H.sI.toFinset ∧
    P.ccO = commonNeigh G H.sI.toFinset \ P.ccI ∧
    P.ifI ⊆ (D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset ∧
    P.ifO = ((D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset) \ P.ifI ∧
    IsInducedBiclique G (H.sI.toFinset ∪ P.ifI) P.ccI ∧
    octFutureMax G H.sP P.ifI P.ccI P.ifO P.ccO = true ∧
    P.nextIdx = octNextIdx G H.sW P.ifI P.ccI

/-- For a sound `OCT-MIB` bag `H`, `octBagIdx xs H < xs.length`. -/
theorem SoundOctBag.idx_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} {H : OctBag V} (hH : SoundOctBag G D xs H) :
    octBagIdx xs H < xs.length := by
  have := hH.sW_lt
  dsimp [octBagIdx]
  omega

omit [Fintype V] [DecidableEq V] in
/-- When `H.sW = xs.drop (k + 1)` with `k < xs.length`, `octBagIdx xs H = k`. -/
theorem octBagIdx_eq_of_sW_drop {xs : List V} {H : OctBag V} {k : ℕ}
    (hk : k < xs.length) (hW : H.sW = xs.drop (k + 1)) : octBagIdx xs H = k := by
  dsimp [octBagIdx]; rw [hW, List.length_drop]; omega

/-- Prefix-antichain invariant on the `OCT-MIB` worklist `T`. -/
@[expose] def OctPrefixAntichain (T : List (OctBag V)) : Prop :=
  T.Pairwise fun H₁ H₂ ↦ ¬ (H₁.sI <+: H₂.sI) ∧ ¬ (H₂.sI <+: H₁.sI)

omit [Fintype V] [DecidableEq V] in
/-- The empty `OCT-MIB` bag worklist trivially satisfies `OctPrefixAntichain`. -/
theorem octPrefixAntichain_nil : OctPrefixAntichain ([] : List (OctBag V)) := List.Pairwise.nil

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `OctPrefixAntichain` on a `cons` worklist. -/
theorem octPrefixAntichain_cons {H : OctBag V} {T : List (OctBag V)} :
    OctPrefixAntichain (H :: T) ↔
      (∀ K ∈ T, ¬ (H.sI <+: K.sI) ∧ ¬ (K.sI <+: H.sI)) ∧ OctPrefixAntichain T :=
  List.pairwise_cons

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `OctPrefixAntichain` on an appended worklist. -/
theorem octPrefixAntichain_append {T₁ T₂ : List (OctBag V)} :
    OctPrefixAntichain (T₁ ++ T₂) ↔
      OctPrefixAntichain T₁ ∧ OctPrefixAntichain T₂ ∧
        ∀ C ∈ T₁, ∀ K ∈ T₂, ¬ (C.sI <+: K.sI) ∧ ¬ (K.sI <+: C.sI) :=
  List.pairwise_append

/-- Partition and nodup consequences of `SoundOctBag`. -/
theorem soundOctBag_partition {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup) {H : OctBag V}
    (hH : SoundOctBag G D xs H) :
    H.sI.toFinset ⊆ xs.toFinset ∧
    H.sW.toFinset ⊆ xs.toFinset ∧
    H.sP ⊆ xs.toFinset ∧
    H.sI.toFinset ∪ H.sW.toFinset ∪ H.sP = xs.toFinset ∧
    Disjoint H.sI.toFinset H.sW.toFinset ∧
    Disjoint H.sP H.sW.toFinset ∧
    H.sI.Nodup ∧ H.sW.Nodup := by
  have htake_sub : (xs.take (octBagIdx xs H + 1)).toFinset ⊆ xs.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hdrop_sub : (xs.drop (octBagIdx xs H + 1)).toFinset ⊆ xs.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hdisj_td :
      Disjoint (xs.take (octBagIdx xs H + 1)).toFinset
        (xs.drop (octBagIdx xs H + 1)).toFinset := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hnd := hxs
    rw [← List.take_append_drop (octBagIdx xs H + 1) xs, List.nodup_append] at hnd
    exact hnd.2.2 x (List.mem_toFinset.mp h1) x (List.mem_toFinset.mp h2) rfl
  refine ⟨hH.sI_sub.trans htake_sub, hH.sW_eq ▸ hdrop_sub,
    hH.sP_eq ▸ Finset.sdiff_subset.trans htake_sub, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, hH.sW_eq, hH.sP_eq, Finset.mem_sdiff]
    have hsplit : xs.toFinset =
        (xs.take (octBagIdx xs H + 1)).toFinset ∪ (xs.drop (octBagIdx xs H + 1)).toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    rw [hsplit, Finset.mem_union]
    have hsub := hH.sI_sub
    tauto
  · rw [hH.sW_eq]; exact Disjoint.mono_left hH.sI_sub hdisj_td
  · rw [hH.sW_eq, hH.sP_eq]; exact Disjoint.mono_left Finset.sdiff_subset hdisj_td
  · rw [hH.sI_eq_filter]; exact hxs.take.filter _
  · rw [hH.sW_eq]; exact hxs.drop

/-- Helper: when a future-maximal `OCT-MIB` blueprint satisfies `octIsMaximal`, its represented
biclique `(H.sI ∪ P.ifI) × P.ccI` is a genuine maximal induced biclique of `G`. -/
theorem soundOctBag_bp_isMIB_of_isMaximal {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    {H : OctBag V} (hH : SoundOctBag G D xs H) {P : OctBlueprint V} (hP : P ∈ H.bps)
    (hmax : octIsMaximal G H.sW H.oIF P.ifI P.ccI = true) :
    IsMaximalInducedBiclique G (H.sI.toFinset ∪ P.ifI) P.ccI := by
  have hpart := soundOctBag_partition hxs hH
  obtain ⟨_, _, hccO, _, hifO, hbic, hfm, _⟩ := hH.bps_sound P hP
  simp only [octFutureMax, Bool.and_eq_true, decide_eq_true_eq] at hfm
  obtain ⟨⟨hfm1, hfm2⟩, hfm3⟩ := hfm
  simp only [octIsMaximal, decide_eq_true_eq] at hmax
  obtain ⟨hnextNone, hoIFNone⟩ := hmax
  have hsWNone : ∀ w ∈ H.sW, ¬ (w ∈ commonNeigh G P.ccI ∧ w ∈ indepFrom G P.ifI) := by
    intro w hw
    have hf := (findIdx?_eq_none_iff _ H.sW).mp hnextNone w hw
    simpa [decide_eq_false_iff_not] using hf
  rw [isMaximalInducedBiclique_iff]
  refine ⟨hbic, fun v hvNot hvInd hvCN ↦ ?_, fun v hvNot hvInd hvCN ↦ ?_⟩
  · have hvCNcc : v ∈ commonNeigh G P.ccI := hvCN
    have hvIndI : v ∈ indepFrom G H.sI.toFinset :=
      mem_indepFrom.mpr fun a ha hadj ↦ mem_indepFrom.mp hvInd a (Finset.mem_union_left _ ha) hadj
    have hvIndIf : v ∈ indepFrom G P.ifI :=
      mem_indepFrom.mpr fun a ha hadj ↦ mem_indepFrom.mp hvInd a (Finset.mem_union_right _ ha) hadj
    have hcov : v ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hcov with hvLR | hvO
    · have hvIfO : v ∈ P.ifO := by
        rw [hifO]
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_inter.mpr ⟨hvLR, hvIndI⟩, fun h ↦ hvNot (Finset.mem_union_right _ h)⟩
      exact hfm3 v hvIfO ⟨hvIndIf, hvCNcc⟩
    · by_cases hvS : v ∈ xs.toFinset
      · rw [← hpart.2.2.2.1] at hvS
        rcases Finset.mem_union.mp hvS with hvIW | hvP
        · rcases Finset.mem_union.mp hvIW with hvI | hvW
          · exact hvNot (Finset.mem_union_left _ hvI)
          · exact hsWNone v (List.mem_toFinset.mp hvW) ⟨hvCNcc, hvIndIf⟩
        · exact hfm1 v hvP ⟨hvCNcc, hvIndIf⟩
      · have hvOIF : v ∈ H.oIF := by
          rw [hH.oIF_eq]
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvO, hvS⟩, hvIndI⟩
        exact hoIFNone v hvOIF ⟨hvCNcc, hvIndIf⟩
  · have hvCNsI : v ∈ commonNeigh G H.sI.toFinset :=
      mem_commonNeigh.mpr fun a ha ↦ mem_commonNeigh.mp hvCN a (Finset.mem_union_left _ ha)
    have hvCNif : v ∈ commonNeigh G P.ifI :=
      mem_commonNeigh.mpr fun a ha ↦ mem_commonNeigh.mp hvCN a (Finset.mem_union_right _ ha)
    have hvCCo : v ∈ P.ccO := hccO ▸ Finset.mem_sdiff.mpr ⟨hvCNsI, hvNot⟩
    exact hfm2 v hvCCo ⟨hvInd, hvCNif⟩

/-- Deterministic canonical oriented MIB associated to any pair `(ifI, ccI)` for a fixed MIS `S`
of `O`. When `(ifI, ccI)` comes from a future-maximal blueprint in a sound `OCT-MIB` bag, this
oriented MIB uniquely recovers `(ifI, ccI)` and satisfies `A ∩ S = S ∩ C(ccI) ∩ I(ifI)`. -/
noncomputable def octCanonMIB (G : SimpleGraph V) [DecidableRel G.Adj]
    (S ifI ccI : Finset V) : Finset V × Finset V :=
  let A_S := S ∩ commonNeigh G ccI ∩ indepFrom G ifI
  let A0 := A_S ∪ ifI
  if h : A0 ⊆ commonNeigh G ccI ∧ G.IsIndepSet (A0 : Set V) then
    ((exists_isMaximalIndepIn_superset G h.1 h.2).choose, ccI)
  else
    (A0, ccI)

/-- Every blueprint `P` in a sound `OCT-MIB` bag `H` maps via `octCanonMIB` (which depends ONLY
on `(P.ifI, P.ccI)`, NOT on `H`) to a genuine oriented MIB `(A, B)` of `G` with `B = P.ccI`,
`A ∩ (L ∪ R) = P.ifI`, `A ∩ S = S ∩ C(P.ccI) ∩ I(P.ifI)`, and
`xs.filter (· ∈ A) = H.sI ++ H.sW.filter (· ∈ A)`. -/
theorem soundOctBag_bp_canonical {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {H : OctBag V} (hH : SoundOctBag G D xs H) {P : OctBlueprint V} (hP : P ∈ H.bps) :
    let q := octCanonMIB G xs.toFinset P.ifI P.ccI
    IsMaximalInducedBiclique G q.1 q.2 ∧
    q.2 = P.ccI ∧
    q.1 ∩ (D.L ∪ D.R) = P.ifI ∧
    xs.filter (fun u ↦ decide (u ∈ q.1)) = H.sI ++ H.sW.filter (fun u ↦ decide (u ∈ q.1)) ∧
    H.sI <+: xs.filter (fun u ↦ decide (u ∈ q.1)) ∧
    (P.nextIdx = none → H.sW.filter (fun u ↦ decide (u ∈ q.1)) = []) ∧
    (∀ j₀, P.nextIdx = some j₀ → ∃ hj₀ : j₀ < H.sW.length,
      xs.filter (fun u ↦ decide (u ∈ q.1)) =
        H.sI ++ H.sW[j₀]'hj₀ :: (H.sW.drop (j₀ + 1)).filter (fun u ↦ decide (u ∈ q.1))) := by
  have hpart := soundOctBag_partition hxs hH
  obtain ⟨hccNe, _, hccO, hifSub, hifO, hbic, hfm, hnextEq⟩ := hH.bps_sound P hP
  simp only [octFutureMax, Bool.and_eq_true, decide_eq_true_eq] at hfm
  obtain ⟨⟨hfm1, hfm2⟩, hfm3⟩ := hfm
  set A_S := xs.toFinset ∩ commonNeigh G P.ccI ∩ indepFrom G P.ifI
  set A0 := A_S ∪ P.ifI
  have hsI_sub_AS : H.sI.toFinset ⊆ A_S := by
    intro a ha
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hpart.1 ha, ?_⟩, ?_⟩
    · exact mem_commonNeigh.mpr fun b hb ↦ hbic.complete a (Finset.mem_union_left _ ha) b hb
    · exact mem_indepFrom.mpr fun u hu hadj ↦
        hbic.left_indep (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hu)
          (G.ne_of_adj hadj) hadj
  have hA0_sub_CN : A0 ⊆ commonNeigh G P.ccI := by
    intro a ha
    rcases Finset.mem_union.mp ha with haS | haIf
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp haS).1).2
    · exact mem_commonNeigh.mpr fun b hb ↦ hbic.complete a (Finset.mem_union_right _ haIf) b hb
  have hA0_indep : G.IsIndepSet (A0 : Set V) := by
    intro a ha b hb hab hadj
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_union.mp ha with haS | haIf <;> rcases Finset.mem_union.mp hb with hbS | hbIf
    · exact hSind (Finset.mem_inter.mp (Finset.mem_inter.mp haS).1).1
        (Finset.mem_inter.mp (Finset.mem_inter.mp hbS).1).1 hab hadj
    · exact mem_indepFrom.mp (Finset.mem_inter.mp haS).2 b hbIf hadj
    · exact mem_indepFrom.mp (Finset.mem_inter.mp hbS).2 a haIf hadj.symm
    · exact hbic.left_indep (Finset.mem_union_right _ haIf) (Finset.mem_union_right _ hbIf)
        hab hadj
  have hcond : A0 ⊆ commonNeigh G P.ccI ∧ G.IsIndepSet (A0 : Set V) := ⟨hA0_sub_CN, hA0_indep⟩
  have hq_eq : octCanonMIB G xs.toFinset P.ifI P.ccI =
      ((exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose, P.ccI) := by
    dsimp [octCanonMIB]
    split_ifs with h'
    · rfl
    · exact absurd hcond h'
  set A := (exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose
  have hA_spec := (exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose_spec
  have hA0_sub_A : A0 ⊆ A := hA_spec.1
  have hAmis : IsMaximalIndepIn G (commonNeigh G P.ccI) A := hA_spec.2
  have hsI_sub_A : H.sI.toFinset ⊆ A :=
    hsI_sub_AS.trans (Finset.subset_union_left.trans hA0_sub_A)
  have hifI_sub_A : P.ifI ⊆ A := Finset.subset_union_right.trans hA0_sub_A
  have hAne : A.Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil H.sI hH.sI_ne
    exact ⟨v, hsI_sub_A (List.mem_toFinset.mpr hv)⟩
  have hMIB : IsMaximalInducedBiclique G A P.ccI := by
    rw [isMaximalInducedBiclique_iff]
    refine ⟨⟨hAne, hccNe, hAmis.isIndep, hbic.right_indep, fun a ha b hb ↦ ?_⟩,
      fun v hvNot hvInd hvCN ↦ ?_, fun v hvNot hvInd hvCN ↦ ?_⟩
    · exact mem_commonNeigh.mp (hAmis.subset ha) b hb
    · obtain ⟨u, huA, hadj⟩ := hAmis.exists_adj v hvCN hvNot
      exact mem_indepFrom.mp hvInd u huA hadj
    · have hvCNsI : v ∈ commonNeigh G H.sI.toFinset :=
        mem_commonNeigh.mpr fun a ha ↦ mem_commonNeigh.mp hvCN a (hsI_sub_A ha)
      have hvCNif : v ∈ commonNeigh G P.ifI :=
        mem_commonNeigh.mpr fun a ha ↦ mem_commonNeigh.mp hvCN a (hifI_sub_A ha)
      have hvCCo : v ∈ P.ccO := hccO ▸ Finset.mem_sdiff.mpr ⟨hvCNsI, hvNot⟩
      exact hfm2 v hvCCo ⟨hvInd, hvCNif⟩
  have hA_inter_LR : A ∩ (D.L ∪ D.R) = P.ifI := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨hzA, hzLR⟩ := Finset.mem_inter.mp hz
      by_contra hzNot
      have hzIndI : z ∈ indepFrom G H.sI.toFinset := mem_indepFrom.mpr fun a ha hadj ↦
        hAmis.isIndep hzA (hsI_sub_A ha) (G.ne_of_adj hadj) hadj
      have hzIndIf : z ∈ indepFrom G P.ifI := mem_indepFrom.mpr fun a ha hadj ↦
        hAmis.isIndep hzA (hifI_sub_A ha) (G.ne_of_adj hadj) hadj
      have hzCN : z ∈ commonNeigh G P.ccI := hAmis.subset hzA
      have hzIfO : z ∈ P.ifO := hifO ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hzLR, hzIndI⟩, hzNot⟩
      exact hfm3 z hzIfO ⟨hzIndIf, hzCN⟩
    · intro z hz
      exact Finset.mem_inter.mpr ⟨hifI_sub_A hz, (Finset.mem_inter.mp (hifSub hz)).1⟩
  have hA_inter_S : A ∩ xs.toFinset = A_S := by
    apply Finset.Subset.antisymm
    · intro u hu
      obtain ⟨huA, huS⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huS, hAmis.subset huA⟩, ?_⟩
      exact mem_indepFrom.mpr fun z hz hadj ↦
        hAmis.isIndep huA (hifI_sub_A hz) (G.ne_of_adj hadj) hadj
    · intro u hu
      exact Finset.mem_inter.mpr
        ⟨hA0_sub_A (Finset.mem_union_left _ hu), (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1⟩
  have htake_filt : (xs.take (octBagIdx xs H + 1)).filter (fun u ↦ decide (u ∈ A)) = H.sI := by
    rw [hH.sI_eq_filter]
    refine List.filter_congr fun u hu ↦ ?_
    simp only [decide_eq_decide]
    constructor
    · intro huA
      by_contra huNot
      have huP : u ∈ H.sP := hH.sP_eq ▸ Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hu, huNot⟩
      have huAS : u ∈ A_S := hA_inter_S ▸ Finset.mem_inter.mpr ⟨huA, hpart.2.2.1 huP⟩
      exact hfm1 u huP ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp huAS).1).2,
        (Finset.mem_inter.mp huAS).2⟩
    · exact fun huI ↦ hsI_sub_A huI
  have hfilt_eq : xs.filter (fun u ↦ decide (u ∈ A)) =
      H.sI ++ H.sW.filter (fun u ↦ decide (u ∈ A)) := by
    conv_lhs => rw [← List.take_append_drop (octBagIdx xs H + 1) xs]
    rw [List.filter_append, htake_filt, ← hH.sW_eq]
  have hp_eq_sW : ∀ w ∈ H.sW,
      decide (w ∈ commonNeigh G P.ccI ∧ w ∈ indepFrom G P.ifI) = decide (w ∈ A) := by
    intro w hw
    simp only [decide_eq_decide]
    have hwS : w ∈ xs.toFinset := hpart.2.1 (List.mem_toFinset.mpr hw)
    constructor
    · rintro ⟨hCN, hInd⟩
      exact hA0_sub_A (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwS, hCN⟩, hInd⟩))
    · intro hwA
      have hwAS : w ∈ A_S := hA_inter_S ▸ Finset.mem_inter.mpr ⟨hwA, hwS⟩
      exact ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hwAS).1).2,
        (Finset.mem_inter.mp hwAS).2⟩
  have hnext_filt : octNextIdx G H.sW P.ifI P.ccI = H.sW.findIdx? (fun w ↦ decide (w ∈ A)) := by
    dsimp [octNextIdx]
    have hcongr : ∀ (l : List V) (p q : V → Bool), (∀ x ∈ l, p x = q x) →
        l.findIdx? p = l.findIdx? q := by
      intro l p q h
      induction l with
      | nil => rfl
      | cons a l ihl =>
        simp only [List.findIdx?_cons, h a List.mem_cons_self,
          ihl (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
    exact hcongr H.sW _ _ hp_eq_sW
  dsimp only
  rw [hq_eq]
  refine ⟨hMIB, rfl, hA_inter_LR, hfilt_eq, ⟨_, hfilt_eq.symm⟩, ?_, ?_⟩
  · intro hnx
    rw [hnextEq, hnext_filt, findIdx?_eq_none_iff] at hnx
    exact List.filter_eq_nil_iff.mpr fun w hw ↦ by rw [hnx w hw]; decide
  · intro j₀ hj₀
    rw [hnextEq, hnext_filt] at hj₀
    obtain ⟨hlt, hcons⟩ := filter_eq_cons_of_findIdx?_eq_some _ hj₀
    exact ⟨hlt, by rw [hfilt_eq, hcons]⟩

/-! ### Exact specifications for `octExpandBps`, `octExpandBagAux`, and `octFilterInit` -/

private theorem octExpandBps_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' : Finset V) (j : ℕ) :
    ∀ (bps : List (OctBlueprint V)) (seen : Finset (Finset V × Finset V)),
      let r := (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret
      (∀ P' ∈ r.1, (P'.ccI, P'.ifI) ∉ seen ∧ P'.ccI.Nonempty ∧
        octFutureMax G sP' P'.ifI P'.ccI P'.ifO P'.ccO = true ∧
        P'.nextIdx = octNextIdx G sW' P'.ifI P'.ccI ∧
        ∃ P ∈ bps, (∀ j₀, P.nextIdx = some j₀ → j ≤ j₀) ∧
          P'.ifI = P.ifI.filter (¬ G.Adj w ·) ∧ P'.ccI = P.ccI.filter (G.Adj w ·) ∧
          P'.ifO = P.ifO.filter (¬ G.Adj w ·) ∧ P'.ccO = P.ccO.filter (G.Adj w ·)) ∧
      (r.1.map fun P ↦ (P.ccI, P.ifI)).Nodup ∧
      (∀ P ∈ bps, (∀ j₀, P.nextIdx = some j₀ → j ≤ j₀) →
        let ifI' := P.ifI.filter (¬ G.Adj w ·)
        let ccI' := P.ccI.filter (G.Adj w ·)
        let ifO' := P.ifO.filter (¬ G.Adj w ·)
        let ccO' := P.ccO.filter (G.Adj w ·)
        ccI'.Nonempty → octFutureMax G sP' ifI' ccI' ifO' ccO' = true →
          (ccI', ifI') ∉ seen → ∃ P' ∈ r.1, P'.ccI = ccI' ∧ P'.ifI = ifI') ∧
      (∀ p, p ∈ r.2.1 ↔ ∃ P' ∈ r.1, octIsMaximal G sW' oIF' P'.ifI P'.ccI = true ∧
        p = (insert w sI.toFinset ∪ P'.ifI, P'.ccI)) ∧
      r.2.2 = (bps.filter fun P ↦
        match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).length := by
  intro bps
  induction bps with
  | nil => intro seen; simp [octExpandBps]
  | cons P Ps ih =>
    intro seen
    dsimp [octExpandBps]
    by_cases hskip : (match P.nextIdx with | none => false | some j₀ => decide (j₀ < j)) = true
    · simp only [hskip, ↓reduceIte]
      have hskip' : ∃ j₀, P.nextIdx = some j₀ ∧ j₀ < j := by
        cases hpn : P.nextIdx with
        | none => rw [hpn] at hskip; simp at hskip
        | some j₀ => rw [hpn] at hskip; exact ⟨j₀, rfl, of_decide_eq_true hskip⟩
      have hfiltFalse :
          (match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)) = false := by
        obtain ⟨j₀, hpn, hlt⟩ := hskip'
        rw [hpn, decide_eq_false_iff_not]; omega
      have hrec := ih seen
      refine ⟨fun P' hP' ↦ ?_, hrec.2.1, fun Q hQ hle hne hfm hns ↦ ?_, hrec.2.2.2.1, ?_⟩
      · obtain ⟨h1, h2, h3, h4, Q, hQ, hle, h5, h6, h7, h8⟩ := hrec.1 P' hP'
        exact ⟨h1, h2, h3, h4, Q, List.mem_cons_of_mem P hQ, hle, h5, h6, h7, h8⟩
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · obtain ⟨j₀, hpn, hlt⟩ := hskip'; have := hle j₀ hpn; omega
        · exact hrec.2.2.1 Q hQ' hle hne hfm hns
      · simp only [List.filter_cons, hfiltFalse]
        exact hrec.2.2.2.2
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
      set ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
      set ccI' := P.ccI.filter fun y ↦ G.Adj w y
      set ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
      set ccO' := P.ccO.filter fun y ↦ G.Adj w y
      by_cases hgood : ccI'.Nonempty ∧ octFutureMax G sP' ifI' ccI' ifO' ccO' = true ∧
          (ccI', ifI') ∉ seen
      · simp only [eq_true hgood, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hrec := ih (insert (ccI', ifI') seen)
        set next' := octNextIdx G sW' ifI' ccI'
        set bp' : OctBlueprint V := ⟨ifI', ccI', ifO', ccO', next'⟩
        refine ⟨fun P' hP' ↦ ?_, ?_, fun Q hQ hle hne hfm hns ↦ ?_, fun p ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hP' with rfl | hP'r
          · exact ⟨hgood.2.2, hgood.1, hgood.2.1, rfl, P, List.mem_cons_self, hnoskip,
              rfl, rfl, rfl, rfl⟩
          · obtain ⟨hns', hne', hfm', hnx', Q, hQ, hle, h5, h6, h7, h8⟩ := hrec.1 P' hP'r
            exact ⟨fun hs ↦ hns' (Finset.mem_insert_of_mem hs), hne', hfm', hnx', Q,
              List.mem_cons_of_mem P hQ, hle, h5, h6, h7, h8⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hrec.2.1⟩
          intro hmem
          obtain ⟨P', hP'r, hpairEq⟩ := List.mem_map.mp hmem
          dsimp [bp'] at hpairEq
          exact (hrec.1 P' hP'r).1 (hpairEq ▸ Finset.mem_insert_self (ccI', ifI') seen)
        · rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact ⟨bp', List.mem_cons_self, rfl, rfl⟩
          · by_cases hsame : (Q.ccI.filter (G.Adj w ·), Q.ifI.filter (¬ G.Adj w ·)) = (ccI', ifI')
            · exact ⟨bp', List.mem_cons_self,
                (congrArg Prod.fst hsame).symm, (congrArg Prod.snd hsame).symm⟩
            · obtain ⟨P', hP'r, h1, h2⟩ :=
                hrec.2.2.1 Q hQ' hle hne hfm (by simp [hns, hsame])
              exact ⟨P', List.mem_cons_of_mem bp' hP'r, h1, h2⟩
        · by_cases hmx : octIsMaximal G sW' oIF' ifI' ccI' = true
          · simp only [hmx, ↓reduceIte]
            rw [List.mem_cons]
            constructor
            · rintro (rfl | hp)
              · exact ⟨bp', List.mem_cons_self, hmx, rfl⟩
              · obtain ⟨P', hP'r, hP'mx, rfl⟩ := (hrec.2.2.2.1 p).mp hp
                exact ⟨P', List.mem_cons_of_mem bp' hP'r, hP'mx, rfl⟩
            · rintro ⟨P', hP', hP'mx, rfl⟩
              rcases List.mem_cons.mp hP' with rfl | hP'r
              · exact Or.inl rfl
              · exact Or.inr ((hrec.2.2.2.1 _).mpr ⟨P', hP'r, hP'mx, rfl⟩)
          · simp only [hmx]
            constructor
            · intro hp
              obtain ⟨P', hP'r, hP'mx, rfl⟩ := (hrec.2.2.2.1 p).mp hp
              exact ⟨P', List.mem_cons_of_mem bp' hP'r, hP'mx, rfl⟩
            · rintro ⟨P', hP', hP'mx, rfl⟩
              rcases List.mem_cons.mp hP' with rfl | hP'r
              · exact absurd hP'mx hmx
              · exact (hrec.2.2.2.1 _).mpr ⟨P', hP'r, hP'mx, rfl⟩
        · simp only [List.filter_cons, hfiltTrue, ↓reduceIte, List.length_cons]
          exact congrArg (· + 1) hrec.2.2.2.2
      · simp only [hgood, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hrec := ih seen
        refine ⟨fun P' hP' ↦ ?_, hrec.2.1, fun Q hQ hle hne hfm hns ↦ ?_, hrec.2.2.2.1, ?_⟩
        · obtain ⟨h1, h2, h3, h4, Q, hQ, hle, h5, h6, h7, h8⟩ := hrec.1 P' hP'
          exact ⟨h1, h2, h3, h4, Q, List.mem_cons_of_mem P hQ, hle, h5, h6, h7, h8⟩
        · rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact absurd ⟨hne, hfm, hns⟩ hgood
          · exact hrec.2.2.1 Q hQ' hle hne hfm hns
        · simp only [List.filter_cons, hfiltTrue, ↓reduceIte, List.length_cons]
          exact congrArg (· + 1) hrec.2.2.2.2

/-- Soundness preservation for a single child bag produced by `octExpandBps`. -/
private theorem octExpandBps_sound_child {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {H : OctBag V} (hH : SoundOctBag G D xs H)
    {j : ℕ} (hj : j < H.sW.length) :
    let w := H.sW[j]'hj
    let sW' := H.sW.drop (j + 1)
    let sP' := H.sP ∪ (H.sW.take j).toFinset
    let oIF' := H.oIF.filter fun u ↦ ¬ G.Adj w u
    let r := (octExpandBps G costExp H.sI w sW' sP' oIF' j H.bps ∅).ret
    r.1 ≠ [] → SoundOctBag G D xs ⟨H.sI ++ [w], sW', sP', oIF', r.1⟩ := by
  dsimp only
  intro _
  set w := H.sW[j]'hj
  set sW' := H.sW.drop (j + 1)
  set sP' := H.sP ∪ (H.sW.take j).toFinset
  set oIF' := H.oIF.filter fun u ↦ ¬ G.Adj w u
  set r := (octExpandBps G costExp H.sI w sW' sP' oIF' j H.bps ∅).ret
  have hspec := octExpandBps_spec (G := G) costExp H.sI w sW' sP' oIF' j H.bps ∅
  have hpart := soundOctBag_partition hxs hH
  have hwS : w ∈ xs.toFinset := hpart.2.1 (List.mem_toFinset.mpr (List.getElem_mem hj))
  have hidx' : octBagIdx xs H + 1 + j < xs.length := by
    rw [hH.sW_eq, List.length_drop] at hj; omega
  have hw_eq : w = xs[octBagIdx xs H + 1 + j]'hidx' := by
    simp only [w, hH.sW_eq, List.getElem_drop]
  have hsI'_toFinset : (H.sI ++ [w]).toFinset = insert w H.sI.toFinset := by
    ext x; simp [or_comm]
  have hCN_eq : commonNeigh G (H.sI ++ [w]).toFinset =
      (commonNeigh G H.sI.toFinset).filter (G.Adj w ·) := by
    ext y
    simp only [Finset.mem_filter, mem_commonNeigh, hsI'_toFinset, Finset.mem_insert]
    exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inr hu), (h w (Or.inl rfl)).symm⟩,
      fun ⟨h, hwy⟩ u hu ↦ hu.elim (fun h' ↦ h' ▸ hwy.symm) (h u)⟩
  have hInd_LR_eq : (D.L ∪ D.R) ∩ indepFrom G (H.sI ++ [w]).toFinset =
      ((D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset).filter (¬ G.Adj w ·) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, mem_indepFrom, hsI'_toFinset,
      Finset.mem_insert]
    exact ⟨fun ⟨hLR, h⟩ ↦ ⟨⟨hLR, fun a ha ↦ h a (Or.inr ha)⟩, fun hwu ↦ h w (Or.inl rfl) hwu.symm⟩,
      fun ⟨⟨hLR, h⟩, hnw⟩ ↦ ⟨hLR, fun a ha ↦ ha.elim (fun h' hadj ↦ hnw (h' ▸ hadj).symm) (h a)⟩⟩
  have hsW'_len : sW'.length = H.sW.length - (j + 1) := List.length_drop
  have hsW_lt := hH.sW_lt
  have hbagIdx_eq : octBagIdx xs ⟨H.sI ++ [w], sW', sP', oIF', r.1⟩ = octBagIdx xs H + 1 + j := by
    dsimp [octBagIdx]; rw [hsW'_len]; omega
  have htake_split : xs.take (octBagIdx xs H + 1 + j + 1) =
      xs.take (octBagIdx xs H + 1) ++ H.sW.take j ++ [w] := by
    have h1 : xs.take (octBagIdx xs H + 1 + j) = xs.take (octBagIdx xs H + 1) ++ H.sW.take j := by
      rw [hH.sW_eq, List.take_add]
    rw [List.take_add_one, List.getElem?_eq_getElem hidx', Option.toList_some, ← hw_eq, h1]
  have htake_fin : (xs.take (octBagIdx xs H + 1 + j + 1)).toFinset =
      insert w ((xs.take (octBagIdx xs H + 1)).toFinset ∪ (H.sW.take j).toFinset) := by
    rw [htake_split]; ext x; simp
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
  have hw_not_take_xs : w ∉ (xs.take (octBagIdx xs H + 1)).toFinset := by
    intro hm
    have hnd := hxs
    rw [← List.take_append_drop (octBagIdx xs H + 1) xs, List.nodup_append] at hnd
    exact hnd.2.2 w (List.mem_toFinset.mp hm) w (hH.sW_eq ▸ List.getElem_mem hj) rfl
  refine {
    sI_ne := by simp
    sW_lt := by rw [hsW'_len]; omega
    sW_eq := by
      rw [hbagIdx_eq]; dsimp [sW']; rw [hH.sW_eq, List.drop_drop]; congr 1
    sI_sub := by
      rw [hbagIdx_eq, hsI'_toFinset, htake_fin]
      exact Finset.insert_subset_insert w (hH.sI_sub.trans Finset.subset_union_left)
    last_mem := fun hlt ↦ by
      have heq : xs[octBagIdx xs ⟨H.sI ++ [w], sW', sP', oIF', r.1⟩]'hlt = w := by
        rw [hw_eq]; congr 1
      rw [heq]; simp
    sI_eq_filter := by
      rw [hbagIdx_eq, htake_split, List.filter_append, List.filter_append]
      have h1 : (xs.take (octBagIdx xs H + 1)).filter
          (fun u ↦ decide (u ∈ (H.sI ++ [w]).toFinset)) = H.sI := by
        conv_rhs => rw [hH.sI_eq_filter]
        refine List.filter_congr fun u hu ↦ ?_
        simp only [hsI'_toFinset, Finset.mem_insert, decide_eq_decide]
        have hne' : u ≠ w := fun h ↦ hw_not_take_xs (h ▸ List.mem_toFinset.mpr hu)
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
    oIF_eq := by
      ext u
      simp only [oIF', hH.oIF_eq, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff,
        mem_indepFrom, hsI'_toFinset, Finset.mem_insert]
      exact ⟨fun ⟨⟨hOS, hInd⟩, hnw⟩ ↦
          ⟨hOS, fun a ha ↦ ha.elim (fun h' hadj ↦ hnw (h' ▸ hadj).symm) (hInd a)⟩,
        fun ⟨hOS, hInd⟩ ↦
          ⟨⟨hOS, fun a ha ↦ hInd a (Or.inr ha)⟩, fun hwu ↦ hInd w (Or.inl rfl) hwu.symm⟩⟩
    bps_nodup := hspec.2.1
    bps_sound := fun P' hP' ↦ by
      obtain ⟨_, hne', hfm', hnx', P, hP, _, hifI', hccI', hifO', hccO'⟩ := hspec.1 P' hP'
      obtain ⟨_, hPccSub, hPccO, hPifSub, hPifO, hPbic, _, _⟩ := hH.bps_sound P hP
      refine ⟨hne', ?_, ?_, ?_, ?_, ?_, hfm', hnx'⟩
      · rw [hccI', hCN_eq]; exact Finset.filter_subset_filter _ hPccSub
      · rw [hccO', hccI', hPccO, hCN_eq]; ext y; simp; tauto
      · rw [hifI', hInd_LR_eq]; exact Finset.filter_subset_filter _ hPifSub
      · rw [hifO', hifI', hPifO, hInd_LR_eq]; ext u; simp; tauto
      · refine ⟨⟨w, Finset.mem_union_left _ (by simp)⟩, hne', ?_, ?_, ?_⟩
        · intro a ha b hb hab hadj
          rw [Finset.mem_coe, Finset.mem_union, hsI'_toFinset, Finset.mem_insert] at ha hb
          rcases ha with (rfl | haI) | haIf <;> rcases hb with (rfl | hbI) | hbIf
          · exact hab rfl
          · exact hSind hwS (hpart.1 hbI) hab hadj
          · rw [hifI', Finset.mem_filter] at hbIf; exact hbIf.2 hadj
          · exact hSind (hpart.1 haI) hwS hab hadj
          · exact hPbic.left_indep (Finset.mem_union_left _ haI)
              (Finset.mem_union_left _ hbI) hab hadj
          · rw [hifI', Finset.mem_filter] at hbIf
            exact hPbic.left_indep (Finset.mem_union_left _ haI)
              (Finset.mem_union_right _ hbIf.1) hab hadj
          · rw [hifI', Finset.mem_filter] at haIf; exact haIf.2 hadj.symm
          · rw [hifI', Finset.mem_filter] at haIf
            exact hPbic.left_indep (Finset.mem_union_right _ haIf.1)
              (Finset.mem_union_left _ hbI) hab hadj
          · rw [hifI', Finset.mem_filter] at haIf hbIf
            exact hPbic.left_indep (Finset.mem_union_right _ haIf.1)
              (Finset.mem_union_right _ hbIf.1) hab hadj
        · rw [hccI']
          exact hPbic.right_indep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        · intro a ha b hb
          rw [hccI', Finset.mem_filter] at hb
          rw [Finset.mem_union, hsI'_toFinset, Finset.mem_insert] at ha
          rcases ha with (rfl | haI) | haIf
          · exact hb.2
          · exact hPbic.complete a (Finset.mem_union_left _ haI) b hb.1
          · rw [hifI', Finset.mem_filter] at haIf
            exact hPbic.complete a (Finset.mem_union_right _ haIf.1) b hb.1
  }

/-- Single-bag expansion specification for `octExpandBagAux`. -/
theorem octExpandBagAux_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {H : OctBag V} (hH : SoundOctBag G D xs H) :
    ∀ (k : ℕ), k ≤ H.sW.length →
      let rem := H.sW.drop k
      let sPcur := H.sP ∪ (H.sW.take k).toFinset
      let res := (octExpandBagAux G costExp H.sI H.bps H.oIF rem k sPcur).ret
      (∀ C ∈ res.1, SoundOctBag G D xs C ∧
        ∃ j, ∃ hj : j < H.sW.length, k ≤ j ∧ C.sI = H.sI ++ [H.sW[j]'hj] ∧ C.bps ≠ []) ∧
      OctPrefixAntichain res.1 ∧
      (∀ C ∈ res.1, H.sI <+: C.sI ∧ H.sI ≠ C.sI) ∧
      (∀ p ∈ res.2.1, IsMaximalInducedBiclique G p.1 p.2) ∧
      res.2.2 = (Finset.Ico k H.sW.length).sum fun j ↦
        (H.bps.filter fun P ↦
          match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).length := by
  have hpart := soundOctBag_partition hxs hH
  intro k hk
  have haux : ∀ d : ℕ, ∀ k : ℕ, H.sW.length - k = d → k ≤ H.sW.length →
      let rem := H.sW.drop k
      let sPcur := H.sP ∪ (H.sW.take k).toFinset
      let res := (octExpandBagAux G costExp H.sI H.bps H.oIF rem k sPcur).ret
      (∀ C ∈ res.1, SoundOctBag G D xs C ∧
        ∃ j, ∃ hj : j < H.sW.length, k ≤ j ∧ C.sI = H.sI ++ [H.sW[j]'hj] ∧ C.bps ≠ []) ∧
      OctPrefixAntichain res.1 ∧
      (∀ C ∈ res.1, H.sI <+: C.sI ∧ H.sI ≠ C.sI) ∧
      (∀ p ∈ res.2.1, IsMaximalInducedBiclique G p.1 p.2) ∧
      res.2.2 = (Finset.Ico k H.sW.length).sum fun j ↦
        (H.bps.filter fun P ↦
          match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).length := by
    intro d
    induction d with
    | zero =>
      intro k hd hk
      have hkeq : k = H.sW.length := by omega
      subst hkeq
      dsimp only
      rw [List.drop_length, octExpandBagAux]
      simp [OctPrefixAntichain]
    | succ d ih =>
      intro k hd hk
      have hklt : k < H.sW.length := by omega
      set w := H.sW[k]'hklt
      set ws := H.sW.drop (k + 1)
      set sPcur := H.sP ∪ (H.sW.take k).toFinset
      set oIF' := H.oIF.filter fun u ↦ ¬ G.Adj w u
      have hdrop : H.sW.drop k = w :: ws := List.drop_eq_getElem_cons hklt
      have hins : insert w sPcur = H.sP ∪ (H.sW.take (k + 1)).toFinset := by
        have htk : (H.sW.take (k + 1)).toFinset = insert w (H.sW.take k).toFinset := by
          ext x
          simp only [List.mem_toFinset, Finset.mem_insert, List.take_add_one,
            List.getElem?_eq_getElem hklt, Option.toList_some, List.mem_append, List.mem_singleton]
          tauto
        rw [htk]; ext x; simp [sPcur]
      have hrec := ih (k + 1) (by omega) (by omega)
      have hbpsSpec := octExpandBps_spec (G := G) costExp H.sI w ws sPcur oIF' k H.bps ∅
      have hchild := octExpandBps_sound_child costExp hxs hSind hH hklt
      set r1 := (octExpandBps G costExp H.sI w ws sPcur oIF' k H.bps ∅).ret
      set r2 := (octExpandBagAux G costExp H.sI H.bps H.oIF ws (k + 1)
        (H.sP ∪ (H.sW.take (k + 1)).toFinset)).ret
      have hstep_ret : (octExpandBagAux G costExp H.sI H.bps H.oIF (H.sW.drop k) k sPcur).ret =
          (if r1.1.isEmpty then r2.1 else ⟨H.sI ++ [w], ws, sPcur, oIF', r1.1⟩ :: r2.1,
           r1.2.1 ++ r2.2.1, r1.2.2 + r2.2.2) := by
        rw [hdrop, octExpandBagAux]
        simp only [TimeM.ret_bind, TimeM.ret_pure, hins, r1, r2, oIF']
      dsimp only
      rw [hstep_ret]
      set C0 : OctBag V := ⟨H.sI ++ [w], ws, sPcur, oIF', r1.1⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro C hC
        by_cases hemp : r1.1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hC
          obtain ⟨hSC, j, hj, hle, hsI, hne⟩ := hrec.1 C hC
          exact ⟨hSC, j, hj, by omega, hsI, hne⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hC
          have hr1ne : r1.1 ≠ [] := fun h ↦ by simp [h] at hemp
          rcases hC with rfl | hC2
          · exact ⟨hchild hr1ne, k, hklt, le_rfl, rfl, hr1ne⟩
          · obtain ⟨hSC, j, hj, hle, hsI, hne⟩ := hrec.1 C hC2
            exact ⟨hSC, j, hj, by omega, hsI, hne⟩
      · by_cases hemp : r1.1.isEmpty = true
        · simp only [hemp, ↓reduceIte]; exact hrec.2.1
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, OctPrefixAntichain, List.pairwise_cons]
          refine ⟨fun C hC ↦ ?_, hrec.2.1⟩
          obtain ⟨_, j, hj, hle, hCsI, _⟩ := hrec.1 C hC
          have hne : w ≠ H.sW[j]'hj := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hpart.2.2.2.2.2.2.2).mp h; omega
          rw [hCsI]
          constructor
          · intro hp
            obtain ⟨t, ht⟩ := (List.prefix_append_right_inj H.sI).mp hp
            simp only [List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1
          · intro hp
            obtain ⟨t, ht⟩ := (List.prefix_append_right_inj H.sI).mp hp
            simp only [List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1.symm
      · intro C hC
        by_cases hemp : r1.1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hC; exact hrec.2.2.1 C hC
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hC
          rcases hC with rfl | hC2
          · exact ⟨⟨[w], rfl⟩, fun h ↦ by have := congrArg List.length h; simp [C0] at this⟩
          · exact hrec.2.2.1 C hC2
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨P', hP'r, hmx, rfl⟩ := (hbpsSpec.2.2.2.1 p).mp hp1
          have hSC0 : SoundOctBag G D xs C0 := hchild (List.ne_nil_of_mem hP'r)
          have hMIB := soundOctBag_bp_isMIB_of_isMaximal hxs hSC0 hP'r hmx
          have hAeq : C0.sI.toFinset ∪ P'.ifI = insert w H.sI.toFinset ∪ P'.ifI := by
            congr 1; ext x; simp [C0, or_comm]
          exact hAeq ▸ hMIB
        · exact hrec.2.2.2.1 p hp2
      · rw [hbpsSpec.2.2.2.2, hrec.2.2.2.2, Finset.sum_eq_sum_Ico_succ_bot hklt]
  exact haux (H.sW.length - k) k rfl hk

/-- Exact specification of `octFilterInit`. -/
theorem octFilterInit_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (sW : List V) (sP oIF neighSet lrNonNeigh : Finset V) :
    ∀ (cands : List (Finset V × Finset V)) (seen : Finset (Finset V × Finset V)),
      let r := octFilterInit G v sW sP oIF neighSet lrNonNeigh cands seen
      (∀ P ∈ r.1, (P.ccI, P.ifI) ∉ seen ∧ (P.ifI, P.ccI) ∈ cands ∧ P.ccI.Nonempty ∧
        octFutureMax G sP P.ifI P.ccI P.ifO P.ccO = true ∧
        P.ifO = lrNonNeigh \ P.ifI ∧ P.ccO = neighSet \ P.ccI ∧
        P.nextIdx = octNextIdx G sW P.ifI P.ccI) ∧
      (r.1.map fun P ↦ (P.ccI, P.ifI)).Nodup ∧
      (∀ q ∈ cands, q.2.Nonempty →
        octFutureMax G sP q.1 q.2 (lrNonNeigh \ q.1) (neighSet \ q.2) = true →
        (q.2, q.1) ∉ seen → ∃ P ∈ r.1, P.ifI = q.1 ∧ P.ccI = q.2) ∧
      (∀ p, p ∈ r.2 ↔ ∃ P ∈ r.1, octIsMaximal G sW oIF P.ifI P.ccI = true ∧
        p = (insert v P.ifI, P.ccI)) := by
  intro cands
  induction cands with
  | nil => intro seen; simp [octFilterInit]
  | cons q qs ih =>
    intro seen
    rcases q with ⟨ifI, ccI⟩
    dsimp [octFilterInit]
    by_cases hgood : ccI.Nonempty ∧
        octFutureMax G sP ifI ccI (lrNonNeigh \ ifI) (neighSet \ ccI) = true ∧
        (ccI, ifI) ∉ seen
    · simp only [eq_true hgood, ↓reduceIte]
      have hrec := ih (insert (ccI, ifI) seen)
      set nextIdx := octNextIdx G sW ifI ccI
      set bp : OctBlueprint V := ⟨ifI, ccI, lrNonNeigh \ ifI, neighSet \ ccI, nextIdx⟩
      refine ⟨fun P hP ↦ ?_, ?_, fun c hc hne hfm hns ↦ ?_, fun p ↦ ?_⟩
      · rcases List.mem_cons.mp hP with rfl | hPr
        · exact ⟨hgood.2.2, List.mem_cons_self, hgood.1, hgood.2.1, rfl, rfl, rfl⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrec.1 P hPr
          exact ⟨fun hs ↦ h1 (Finset.mem_insert_of_mem hs), List.mem_cons_of_mem _ h2,
            h3, h4, h5, h6, h7⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hrec.2.1⟩
        intro hm
        obtain ⟨P, hPr, hpair⟩ := List.mem_map.mp hm
        dsimp [bp] at hpair
        exact (hrec.1 P hPr).1 (hpair ▸ Finset.mem_insert_self (ccI, ifI) seen)
      · rcases List.mem_cons.mp hc with rfl | hcr
        · exact ⟨bp, List.mem_cons_self, rfl, rfl⟩
        · by_cases hsame : (c.2, c.1) = (ccI, ifI)
          · exact ⟨bp, List.mem_cons_self,
              (congrArg Prod.snd hsame).symm, (congrArg Prod.fst hsame).symm⟩
          · obtain ⟨P, hPr, h1, h2⟩ := hrec.2.2.1 c hcr hne hfm (by simp [hns, hsame])
            exact ⟨P, List.mem_cons_of_mem bp hPr, h1, h2⟩
      · by_cases hmx : octIsMaximal G sW oIF ifI ccI = true
        · simp only [hmx, ↓reduceIte]
          rw [List.mem_cons]
          constructor
          · rintro (rfl | hp)
            · exact ⟨bp, List.mem_cons_self, hmx, rfl⟩
            · obtain ⟨P, hPr, hPmx, rfl⟩ := (hrec.2.2.2 p).mp hp
              exact ⟨P, List.mem_cons_of_mem bp hPr, hPmx, rfl⟩
          · rintro ⟨P, hP, hPmx, rfl⟩
            rcases List.mem_cons.mp hP with rfl | hPr
            · exact Or.inl rfl
            · exact Or.inr ((hrec.2.2.2 _).mpr ⟨P, hPr, hPmx, rfl⟩)
        · simp only [hmx]
          constructor
          · intro hp
            obtain ⟨P, hPr, hPmx, rfl⟩ := (hrec.2.2.2 p).mp hp
            exact ⟨P, List.mem_cons_of_mem bp hPr, hPmx, rfl⟩
          · rintro ⟨P, hP, hPmx, rfl⟩
            rcases List.mem_cons.mp hP with rfl | hPr
            · exact absurd hPmx hmx
            · exact (hrec.2.2.2 _).mpr ⟨P, hPr, hPmx, rfl⟩
    · simp only [hgood, ↓reduceIte]
      have hrec := ih seen
      refine ⟨fun P hP ↦ ?_, hrec.2.1, fun c hc hne hfm hns ↦ ?_, hrec.2.2.2⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrec.1 P hP
        exact ⟨h1, List.mem_cons_of_mem _ h2, h3, h4, h5, h6, h7⟩
      · rcases List.mem_cons.mp hc with rfl | hcr
        · exact absurd ⟨hne, hfm, hns⟩ hgood
        · exact hrec.2.2.1 c hcr hne hfm hns

end OctMIBInvariants

end Papers.arxiv_1810_11421

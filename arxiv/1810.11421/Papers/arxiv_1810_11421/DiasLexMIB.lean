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

public import Papers.arxiv_1810_11421.LeastBiclique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic Enumeration: `Dias` and Correctness/Complexity of `LexMIB`

This module formalizes Section 3 (`sec:dias`, `main.tex:287-381`), Algorithm 1 (`alg:diaspseudo`),
and Section 3.1 (`Modified Dias` / `LexMIB`) of Kloster, Sullivan, and van der Poel
(`arXiv:1810.11421`). The concrete Figure 1 counterexample (`fig:diascounterexample`) is formalized
in `Papers.arxiv_1810_11421.DiasCounterexample`.

## Main definitions

- `Papers.arxiv_1810_11421.canExtendWith`: Line 11 check of Algorithm 1 testing whether
  `X'_j ∪ Y'_j ∪ {l}` extends to a biclique.
- `Papers.arxiv_1810_11421.dias`, `Papers.arxiv_1810_11421.lexMIB`: `TimeM`-instrumented
  implementations of original `Dias` (Algorithm 1) and the corrected algorithm `LexMIB`
  (Section 3.1).

## Main results

- `Papers.arxiv_1810_11421.lexMIB_sound`, `Papers.arxiv_1810_11421.lexMIB_complete`,
  `Papers.arxiv_1810_11421.lexMIB_sorted`, `Papers.arxiv_1810_11421.lexMIB_length`:
  `LexMIB` outputs every maximal induced biclique of `G` in strictly increasing lexicographic
  order without duplicates.
- `Papers.arxiv_1810_11421.lexMIB_time_bound`: `LexMIB` runs in `O(M * n^4)` time.
- `Papers.arxiv_1810_11421.dias_mem_of_closed`: closure invariant for `dias` used to establish
  that original `Dias` misses `{1, 3} × {5}` on the Figure 1 graph.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section DiasAndLexMIB

/-- Line 11 check of Algorithm 1 (`alg:diaspseudo`): whether `X'_j ∪ Y'_j ∪ {l}` extends to a
biclique of `G` (by adding `l` to either `X'_j` or `Y'_j`). -/
@[expose] def canExtendWith {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Xp Yp : Finset (Fin n)) (l : Fin n) : Prop :=
  ((∀ x ∈ Xp, ¬ G.Adj l x) ∧
    (if Yp = ∅ then (commonNeigh G (insert l Xp)).Nonempty else ∀ y ∈ Yp, G.Adj l y)) ∨
  ((∀ x ∈ Xp, G.Adj l x) ∧ (∀ y ∈ Yp, ¬ G.Adj l y))

/-- Defining equivalence for `canExtendWith`. -/
theorem canExtendWith_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Xp Yp : Finset (Fin n)} {l : Fin n} :
    canExtendWith G Xp Yp l ↔
      ((∀ x ∈ Xp, ¬ G.Adj l x) ∧
        (if Yp = ∅ then (commonNeigh G (insert l Xp)).Nonempty else ∀ y ∈ Yp, G.Adj l y)) ∨
      ((∀ x ∈ Xp, G.Adj l x) ∧ (∀ y ∈ Yp, ¬ G.Adj l y)) := by rfl

instance instDecidableCanExtendWith {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Xp Yp : Finset (Fin n)) (l : Fin n) :
    Decidable (canExtendWith G Xp Yp l) :=
  decidable_of_iff _ canExtendWith_iff.symm

/-- Auxiliary neighbor loop for the modified `LexMIB` `else if` branch (`main.tex:372-373`). -/
@[expose] def diasOneSide.loopN {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Xp : Finset (Fin n)) : List (Fin n) → TimeM ℕ (List (Finset (Fin n) × Finset (Fin n)))
  | [] => pure []
  | v :: vs => do
      let r1 ← leastBiclique G (Xp.filter fun u ↦ G.Adj v u) {v}
      let r2 ← diasOneSide.loopN G Xp vs
      match r1 with
      | some Bp2 => pure (Bp2 :: r2)
      | none => pure r2

/-- Single orientation step (Lines 8–14 of Algorithm 1, with `useMod = true` adding the Section 3.1
modifications `|Y_j| = 0` and the `else if B' = ∅ and Y'_j = ∅` loop over `v ∈ N_j`). -/
@[expose] def diasOneSide {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (useMod : Bool)
    (Xside Yside : Finset (Fin n)) (j : Fin n) :
    TimeM ℕ (List (Finset (Fin n) × Finset (Fin n))) := do
  TimeM.tick (n * n)
  let Xj := Xside.filter fun u ↦ u ≤ j
  let Yj := Yside.filter fun u ↦ u ≤ j
  let Bset := Xside ∪ Yside
  let cond9 : Bool :=
    decide (∃ x ∈ Xj, G.Adj x j) || decide (∃ y ∈ Yj, ¬ G.Adj y j) ||
      (useMod && decide (Yj = ∅))
  if cond9 then
    let Xp := insert j (Xj.filter fun u ↦ ¬ G.Adj u j)
    let Yp := Yj.filter fun u ↦ G.Adj u j
    let blocked : Bool :=
      decide (∃ l : Fin n, l < j ∧ l ∉ Bset ∧ canExtendWith G Xp Yp l)
    if blocked then
      pure []
    else
      let bOpt ← leastBiclique G Xp Yp
      match bOpt with
      | some Bp => pure [Bp]
      | none =>
        if useMod && decide (Yp = ∅) then
          diasOneSide.loopN G Xp ((List.finRange n).filter fun v ↦ decide (G.Adj j v))
        else
          pure []
  else
    pure []

/-- Auxiliary vertex loop for `diasExpand` over candidate vertices `js`. -/
@[expose] def diasExpand.loopJ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) (B : Finset (Fin n) × Finset (Fin n)) :
    List (Fin n) → TimeM ℕ (List (Finset (Fin n) × Finset (Fin n)))
  | [] => pure []
  | j :: js => do
      let c1 ← diasOneSide G useMod B.1 B.2 j
      let c2 ← diasOneSide G useMod B.2 B.1 j
      let rest ← diasExpand.loopJ G useMod B js
      pure (c1 ++ c2 ++ rest)

/-- Return-value step for `diasExpand.loopJ` on a nonempty vertex list. -/
theorem diasExpand_loopJ_ret_cons {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {useMod : Bool} {B : Finset (Fin n) × Finset (Fin n)} {j : Fin n} {js : List (Fin n)} :
    (diasExpand.loopJ G useMod B (j :: js)).ret = (diasOneSide G useMod B.1 B.2 j).ret ++
      (diasOneSide G useMod B.2 B.1 j).ret ++ (diasExpand.loopJ G useMod B js).ret := by
  simp [diasExpand.loopJ]

/-- Full expansion of a popped biclique `(X, Y)` over all `j ∈ V \ (X ∪ Y)` and both
orientations. -/
@[expose] def diasExpand {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (useMod : Bool)
    (B : Finset (Fin n) × Finset (Fin n)) :
    TimeM ℕ (List (Finset (Fin n) × Finset (Fin n))) :=
  diasExpand.loopJ G useMod B ((List.finRange n).filter fun j ↦ decide (j ∉ B.1 ∪ B.2))

/-- Pop the `bicLexLt`-minimum biclique from a nonempty queue `Q`. -/
def popMinLex {n : ℕ} :
    List (Finset (Fin n) × Finset (Fin n)) →
      Option ((Finset (Fin n) × Finset (Fin n)) × List (Finset (Fin n) × Finset (Fin n)))
  | [] => none
  | [x] => some (x, [])
  | x :: xs =>
      match popMinLex xs with
      | none => some (x, [])
      | some (m, rest) =>
        if bicLexLt x m then some (x, m :: rest) else some (m, x :: rest)

/-- Insert unseen candidates into the queue `Q` and `seen` set. -/
def enqueueUnseen {n : ℕ} :
    List (Finset (Fin n) × Finset (Fin n)) →
      List (Finset (Fin n) × Finset (Fin n)) →
      Finset (Sym2 (Finset (Fin n))) →
      List (Finset (Fin n) × Finset (Fin n)) × Finset (Sym2 (Finset (Fin n)))
  | [], Q, seen => (Q, seen)
  | c :: cs, Q, seen =>
      if s(c.1, c.2) ∈ seen then
        enqueueUnseen cs Q seen
      else
        enqueueUnseen cs (c :: Q) (insert s(c.1, c.2) seen)

/-- Main priority-queue loop shared by `Dias` (`useMod = false`) and `LexMIB` (`useMod = true`). -/
def diasLoop {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (useMod : Bool)
    (Q : List (Finset (Fin n) × Finset (Fin n)))
    (seen popped : Finset (Sym2 (Finset (Fin n)))) :
    TimeM ℕ (List (Finset (Fin n) × Finset (Fin n))) :=
  match popMinLex Q with
  | none => pure []
  | some (B, Qrest) =>
      if _h : s(B.1, B.2) ∈ popped then
        pure []
      else do
        let cands ← diasExpand G useMod B
        let (Q', seen') := enqueueUnseen cands Qrest seen
        let rest ← diasLoop G useMod Q' seen' (insert s(B.1, B.2) popped)
        pure (B :: rest)
termination_by (Finset.univ \ popped).card
decreasing_by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq ↦ ?_⟩
  have hmem : s(B.1, B.2) ∈ Finset.univ \ popped :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, _h⟩
  rw [← heq] at hmem
  exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)

/-- Original `Dias` algorithm (Algorithm 1, `alg:diaspseudo`, `main.tex:293-320`). -/
def dias {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TimeM ℕ (List (Finset (Fin n) × Finset (Fin n))) := do
  let b0 ← leastBicliqueOfGraph G
  match b0 with
  | none => pure []
  | some B0 => diasLoop G false [B0] {s(B0.1, B0.2)} ∅

/-- Modified `LexMIB` algorithm (Section 3.1, `main.tex:363-381`). -/
def lexMIB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TimeM ℕ (List (Finset (Fin n) × Finset (Fin n))) := do
  let b0 ← leastBicliqueOfGraph G
  match b0 with
  | none => pure []
  | some B0 => diasLoop G true [B0] {s(B0.1, B0.2)} ∅

/-! ### Queue, symmetry, and time helper lemmas -/

private theorem popMinLex_ne_nil {n : ℕ} :
    ∀ {Q : List (Finset (Fin n) × Finset (Fin n))}, Q ≠ [] → ∃ p, popMinLex Q = some p
  | [], h => absurd rfl h
  | [x], _ => ⟨(x, []), rfl⟩
  | x :: y :: xs, _ => by
      obtain ⟨⟨m, rest⟩, hrec⟩ := popMinLex_ne_nil (Q := y :: xs) (List.cons_ne_nil _ _)
      dsimp [popMinLex]
      rw [hrec]
      dsimp only
      split_ifs <;> exact ⟨_, rfl⟩

private theorem popMinLex_eq_none_iff {n : ℕ} (Q : List (Finset (Fin n) × Finset (Fin n))) :
    popMinLex Q = none ↔ Q = [] := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨p, hp⟩ := popMinLex_ne_nil hne
    rw [hp] at h
    simp at h
  · rintro rfl; rfl

private theorem popMinLex_spec {n : ℕ} :
    ∀ Q : List (Finset (Fin n) × Finset (Fin n)),
      ∀ B Qrest, popMinLex Q = some (B, Qrest) →
        Q.Perm (B :: Qrest) ∧ ∀ x ∈ Qrest, ¬ bicLexLt x B
  | [], _, _, h => by simp [popMinLex] at h
  | [x], B, Qrest, h => by
      simp only [popMinLex, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.Perm.refl _, fun _ hx ↦ absurd hx List.not_mem_nil⟩
  | x :: y :: xs, B, Qrest, h => by
      dsimp [popMinLex] at h
      obtain ⟨⟨m, rest⟩, hrec⟩ := popMinLex_ne_nil (Q := y :: xs) (List.cons_ne_nil _ _)
      rw [hrec] at h
      obtain ⟨hperm, hmin⟩ := popMinLex_spec (y :: xs) m rest hrec
      by_cases hlt : bicLexLt x m
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hperm.cons x, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · rw [bicLexLt_iff] at hlt ⊢; exact lexLt_asymm hlt
        · intro hzx
          rw [bicLexLt_iff] at hlt hzx
          exact hmin z hz' (bicLexLt_iff.mpr (lexLt_trans hzx hlt))
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨(hperm.cons x).trans (List.Perm.swap m x rest), fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hlt
        · exact hmin z hz'

private theorem enqueueUnseen_spec {n : ℕ}
    (cs Q : List (Finset (Fin n) × Finset (Fin n)))
    (seen : Finset (Sym2 (Finset (Fin n)))) :
    let (Q', seen') := enqueueUnseen cs Q seen
    (∀ x ∈ Q', x ∈ Q ∨ x ∈ cs) ∧
    (∀ x ∈ Q, x ∈ Q') ∧
    (∀ c ∈ cs, s(c.1, c.2) ∈ seen') ∧
    (∀ e ∈ seen, e ∈ seen') ∧
    (∀ e ∈ seen', e ∈ seen ∨ ∃ c ∈ cs, s(c.1, c.2) = e) ∧
    (∀ c ∈ cs, s(c.1, c.2) ∉ seen → ∃ c' ∈ Q', s(c'.1, c'.2) = s(c.1, c.2)) ∧
    (((Q.map fun p ↦ s(p.1, p.2)).Nodup ∧ ∀ x ∈ Q, s(x.1, x.2) ∈ seen) →
      (Q'.map fun p ↦ s(p.1, p.2)).Nodup) := by
  induction cs generalizing Q seen with
  | nil =>
    exact ⟨fun _ h ↦ Or.inl h, fun _ h ↦ h, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ h,
      fun _ h ↦ Or.inl h, fun _ h _ ↦ absurd h List.not_mem_nil, fun ⟨h, _⟩ ↦ h⟩
  | cons c cs ih =>
    dsimp [enqueueUnseen]
    by_cases hc : s(c.1, c.2) ∈ seen
    · simp only [hc, ↓reduceIte]
      have hrec := ih Q seen
      refine ⟨fun x hx ↦ (hrec.1 x hx).imp id (List.mem_cons_of_mem c),
        hrec.2.1,
        fun x hx ↦ ?_,
        hrec.2.2.2.1,
        fun e he ↦ ?_,
        fun x hx hnot ↦ ?_,
        hrec.2.2.2.2.2.2⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrec.2.2.2.1 _ hc
        · exact hrec.2.2.1 x hx'
      · rcases hrec.2.2.2.2.1 e he with h1 | ⟨d, hd, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨d, List.mem_cons_of_mem c hd, rfl⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hc hnot
        · exact hrec.2.2.2.2.2.1 x hx' hnot
    · simp only [hc, ↓reduceIte]
      have hrec := ih (c :: Q) (insert s(c.1, c.2) seen)
      refine ⟨fun x hx ↦ ?_,
        fun x hx ↦ hrec.2.1 x (List.mem_cons_of_mem c hx),
        fun x hx ↦ ?_,
        fun e he ↦ hrec.2.2.2.1 e (Finset.mem_insert_of_mem he),
        fun e he ↦ ?_,
        fun x hx hnot ↦ ?_,
        fun ⟨hnd, hQs⟩ ↦ ?_⟩
      · rcases hrec.1 x hx with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem c h2)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrec.2.2.2.1 _ (Finset.mem_insert_self _ _)
        · exact hrec.2.2.1 x hx'
      · rcases hrec.2.2.2.2.1 e he with h1 | ⟨d, hd, rfl⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
          · exact Or.inl h1'
        · exact Or.inr ⟨d, List.mem_cons_of_mem c hd, rfl⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨x, hrec.2.1 x List.mem_cons_self, rfl⟩
        · by_cases hsame : s(x.1, x.2) = s(c.1, c.2)
          · exact ⟨c, hrec.2.1 c List.mem_cons_self, hsame.symm⟩
          · exact hrec.2.2.2.2.2.1 x hx' (by simp [hnot, hsame])
      · refine hrec.2.2.2.2.2.2 ⟨?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          obtain ⟨y, hyQ, hyeq⟩ := List.mem_map.mp hmem
          exact hc (hyeq ▸ hQs y hyQ)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hQs x hx')

/-- `diasExpand` produces the same set of candidate bicliques regardless of side orientation. -/
theorem mem_diasExpand_swap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) (X Y : Finset (Fin n)) (C : Finset (Fin n) × Finset (Fin n)) :
    C ∈ (diasExpand G useMod (X, Y)).ret ↔ C ∈ (diasExpand G useMod (Y, X)).ret := by
  have hloop : ∀ js : List (Fin n),
      C ∈ (diasExpand.loopJ G useMod (X, Y) js).ret ↔
      C ∈ (diasExpand.loopJ G useMod (Y, X) js).ret := by
    intro js
    induction js with
    | nil => simp [diasExpand.loopJ]
    | cons j js ih =>
      simp only [diasExpand.loopJ, TimeM.ret_bind, TimeM.ret_pure, List.mem_append, ih]
      tauto
  dsimp [diasExpand]
  have hfilt : ((List.finRange n).filter fun j ↦ decide (j ∉ X ∪ Y)) =
      ((List.finRange n).filter fun j ↦ decide (j ∉ Y ∪ X)) := by
    congr 1; funext j; rw [Finset.union_comm]
  rw [hfilt]
  exact hloop _

private theorem diasOneSide_time_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) (Xside Yside : Finset (Fin n)) (j : Fin n) :
    (diasOneSide G useMod Xside Yside j).time ≤ (n + 1) ^ 3 := by
  have hloopN_time : ∀ (Xp : Finset (Fin n)) (vs : List (Fin n)),
      (diasOneSide.loopN G Xp vs).time ≤ vs.length * (n * n + n) := by
    intro Xp vs
    induction vs with
    | nil => simp [diasOneSide.loopN]
    | cons v vs ih =>
      dsimp [diasOneSide.loopN]
      have h1 := leastBiclique_time_le G (Xp.filter fun u ↦ G.Adj v u) {v}
      cases (leastBiclique G (Xp.filter fun u ↦ G.Adj v u) {v}).ret <;>
        simp only [TimeM.time_pure, add_zero] <;> nlinarith
  have hcube : n * n + ((n * n + n) + n * (n * n + n)) ≤ (n + 1) ^ 3 := by nlinarith
  dsimp [diasOneSide]
  set Xj := Xside.filter fun u ↦ u ≤ j
  set Yj := Yside.filter fun u ↦ u ≤ j
  set Xp := insert j (Xj.filter fun u ↦ ¬ G.Adj u j)
  set Yp := Yj.filter fun u ↦ G.Adj u j
  by_cases hc9 : (decide (∃ x ∈ Xj, G.Adj x j) || decide (∃ y ∈ Yj, ¬ G.Adj y j) ||
      (useMod && decide (Yj = ∅))) = true
  · simp only [hc9, ↓reduceIte]
    by_cases hbl : decide (∃ l : Fin n, l < j ∧ l ∉ Xside ∪ Yside ∧ canExtendWith G Xp Yp l) = true
    · simp only [hbl, ↓reduceIte, TimeM.time_pure]; omega
    · simp only [hbl, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
      have hlb := leastBiclique_time_le G Xp Yp
      cases (leastBiclique G Xp Yp).ret with
      | some Bp => simp only [TimeM.time_pure, add_zero]; omega
      | none =>
        by_cases hmod : (useMod && decide (Yp = ∅)) = true
        · simp only [hmod, ↓reduceIte]
          have hln := hloopN_time Xp ((List.finRange n).filter fun v ↦ decide (G.Adj j v))
          have hlen : ((List.finRange n).filter fun v ↦ decide (G.Adj j v)).length ≤ n :=
            (List.length_filter_le _ _).trans (by rw [List.length_finRange])
          have hln' : (diasOneSide.loopN G Xp
              ((List.finRange n).filter fun v ↦ decide (G.Adj j v))).time ≤ n * (n * n + n) :=
            hln.trans (Nat.mul_le_mul_right _ hlen)
          omega
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure, add_zero]; omega
  · simp only [hc9, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]; omega

private theorem diasExpand_time_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) (B : Finset (Fin n) × Finset (Fin n)) :
    (diasExpand G useMod B).time ≤ 2 * (n + 1) ^ 4 := by
  have hloop : ∀ js : List (Fin n),
      (diasExpand.loopJ G useMod B js).time ≤ js.length * (2 * (n + 1) ^ 3) := by
    intro js
    induction js with
    | nil => simp [diasExpand.loopJ]
    | cons j js ih =>
      dsimp [diasExpand.loopJ]
      have h1 := diasOneSide_time_le G useMod B.1 B.2 j
      have h2 := diasOneSide_time_le G useMod B.2 B.1 j
      nlinarith
  dsimp [diasExpand]
  have hlen : ((List.finRange n).filter fun j ↦ decide (j ∉ B.1 ∪ B.2)).length ≤ n :=
    (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  have h1 := (hloop _).trans (Nat.mul_le_mul_right _ hlen)
  have h2 : n * (2 * (n + 1) ^ 3) ≤ 2 * (n + 1) ^ 4 := by
    have hle : n ≤ n + 1 := Nat.le_succ n
    calc n * (2 * (n + 1) ^ 3) = 2 * (n * (n + 1) ^ 3) := by ring
      _ ≤ 2 * ((n + 1) * (n + 1) ^ 3) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hle)
      _ = 2 * (n + 1) ^ 4 := by ring
  exact h1.trans h2

/-! ### Soundness of `diasOneSide`, `diasExpand`, and `diasLoop` -/

private theorem diasOneSide_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) {Xside Yside : Finset (Fin n)} (hbic : IsInducedBiclique G Xside Yside)
    (j : Fin n) :
    ∀ C ∈ (diasOneSide G useMod Xside Yside j).ret, IsMaximalInducedBiclique G C.1 C.2 := by
  dsimp [diasOneSide]
  set Xj := Xside.filter fun u ↦ u ≤ j
  set Yj := Yside.filter fun u ↦ u ≤ j
  set Xp := insert j (Xj.filter fun u ↦ ¬ G.Adj u j)
  set Yp := Yj.filter fun u ↦ G.Adj u j
  have hXp_ne : Xp.Nonempty := Finset.insert_nonempty _ _
  have hXp_ind : G.IsIndepSet (Xp : Set (Fin n)) := by
    intro x hx y hy hxy hadj
    simp only [Xp, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_filter] at hx hy
    rcases hx with rfl | ⟨hxXj, hxnadj⟩ <;> rcases hy with rfl | ⟨hyXj, hynadj⟩
    · exact hxy rfl
    · exact hynadj hadj.symm
    · exact hxnadj hadj
    · exact hbic.left_indep (Finset.mem_filter.mp hxXj).1 (Finset.mem_filter.mp hyXj).1 hxy hadj
  have hYp_ind : G.IsIndepSet (Yp : Set (Fin n)) :=
    hbic.right_indep.mono (Finset.coe_subset.mpr
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  have hcomp : ∀ a ∈ Xp, ∀ b ∈ Yp, G.Adj a b := by
    intro a ha b hb
    obtain ⟨hbYj, hbadj⟩ := Finset.mem_filter.mp hb
    have hbY : b ∈ Yside := (Finset.mem_filter.mp hbYj).1
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hbadj.symm
    · exact hbic.complete a (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).1 b hbY
  by_cases hc9 : (decide (∃ x ∈ Xj, G.Adj x j) || decide (∃ y ∈ Yj, ¬ G.Adj y j) ||
      (useMod && decide (Yj = ∅))) = true
  · simp only [hc9, ↓reduceIte]
    by_cases hbl : decide (∃ l : Fin n, l < j ∧ l ∉ Xside ∪ Yside ∧ canExtendWith G Xp Yp l) = true
    · simp only [hbl, ↓reduceIte, TimeM.ret_pure]
      intro C hC; exact absurd hC List.not_mem_nil
    · simp only [hbl, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      intro C hC
      cases hopt : (leastBiclique G Xp Yp).ret with
      | some Bp =>
        rw [hopt] at hC
        simp only [TimeM.ret_pure, List.mem_singleton] at hC
        subst hC
        exact (leastBiclique_sound G hXp_ne hXp_ind hYp_ind hcomp hopt).2.2
      | none =>
        rw [hopt] at hC
        by_cases hmod : (useMod && decide (Yp = ∅)) = true
        · simp only [hmod, ↓reduceIte] at hC
          have hloopN : ∀ vs : List (Fin n), (∀ v ∈ vs, G.Adj j v) →
              ∀ C ∈ (diasOneSide.loopN G Xp vs).ret, IsMaximalInducedBiclique G C.1 C.2 := by
            intro vs
            induction vs with
            | nil => intro _ C hC; exact absurd hC List.not_mem_nil
            | cons v vs ihv =>
              intro hvadj C hC
              dsimp [diasOneSide.loopN] at hC
              have hvj : G.Adj j v := hvadj v List.mem_cons_self
              have hXv_ne : (Xp.filter fun u ↦ G.Adj v u).Nonempty :=
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hvj.symm⟩⟩
              have hXv_ind :
                  G.IsIndepSet ((Xp.filter fun u ↦ G.Adj v u : Finset (Fin n)) : Set _) :=
                hXp_ind.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
              have hXv_comp : ∀ a ∈ Xp.filter (fun u ↦ G.Adj v u),
                  ∀ b ∈ ({v} : Finset (Fin n)), G.Adj a b := fun a ha b hb ↦ by
                rw [Finset.mem_singleton.mp hb]; exact (Finset.mem_filter.mp ha).2.symm
              cases hr1 : (leastBiclique G (Xp.filter fun u ↦ G.Adj v u) {v}).ret with
              | some Bp2 =>
                rw [hr1] at hC
                simp only [TimeM.ret_pure] at hC
                rcases List.mem_cons.mp hC with rfl | hC'
                · exact (leastBiclique_sound G hXv_ne hXv_ind (by simp) hXv_comp hr1).2.2
                · exact ihv (fun w hw ↦ hvadj w (List.mem_cons_of_mem v hw)) C hC'
              | none =>
                rw [hr1] at hC
                simp only [TimeM.ret_pure] at hC
                exact ihv (fun w hw ↦ hvadj w (List.mem_cons_of_mem v hw)) C hC
          exact hloopN _ (fun v hv ↦ of_decide_eq_true (List.mem_filter.mp hv).2) C hC
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure] at hC
          exact absurd hC List.not_mem_nil
  · simp only [hc9, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
    intro C hC; exact absurd hC List.not_mem_nil

private theorem diasExpand_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) {B : Finset (Fin n) × Finset (Fin n)} (hbic : IsInducedBiclique G B.1 B.2) :
    ∀ C ∈ (diasExpand G useMod B).ret, IsMaximalInducedBiclique G C.1 C.2 := by
  have hloop : ∀ js : List (Fin n),
      ∀ C ∈ (diasExpand.loopJ G useMod B js).ret, IsMaximalInducedBiclique G C.1 C.2 := by
    intro js
    induction js with
    | nil => intro C hC; exact absurd hC List.not_mem_nil
    | cons j js ih =>
      intro C hC
      dsimp [diasExpand.loopJ] at hC
      simp only [List.mem_append] at hC
      rcases hC with (h1 | h2) | h3
      · exact diasOneSide_sound G useMod hbic j C h1
      · exact diasOneSide_sound G useMod hbic.symm j C h2
      · exact ih C h3
  exact hloop _

/-! ### Key parent-generation lemma for `LexMIB` -/

/-- Key parent-generation lemma for `LexMIB` (Section 3.1, `main.tex:325, 365-378`):
for any MIB `(A*, B*)` strictly lexicographically larger than some earlier MIB, there exists an
earlier MIB `(A, B)` with `lexLt (A ∪ B) (A* ∪ B*)` such that `(A*, B*)` (up to side swap) is
generated in `(diasExpand G true (A, B)).ret`. -/
theorem lexMIB_exists_earlier_parent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Astar Bstar : Finset (Fin n)} (hM' : IsMaximalInducedBiclique G Astar Bstar)
    (hnotLeast : ∃ A0 B0, IsMaximalInducedBiclique G A0 B0 ∧
      lexLt (A0 ∪ B0) (Astar ∪ Bstar)) :
    ∃ A B : Finset (Fin n),
      IsMaximalInducedBiclique G A B ∧
      lexLt (A ∪ B) (Astar ∪ Bstar) ∧
      ∃ C ∈ (diasExpand G true (A, B)).ret, s(C.1, C.2) = s(Astar, Bstar) := by
  let Ustar := Astar ∪ Bstar
  let Good (j : Fin n) : Prop :=
    j ∈ Ustar ∧ ∃ A B : Finset (Fin n),
      IsMaximalInducedBiclique G A B ∧
      j ∉ A ∪ B ∧
      (∀ u : Fin n, u < j → u ∈ Ustar → u ∈ A ∪ B) ∧
      (∃ l : Fin n, l < j ∧ l ∈ A ∪ B ∧ l ∉ Ustar)
  have hGood_nonempty : ∃ j : Fin n, Good j := by
    obtain ⟨A0, B0, hM0, hlex0⟩ := hnotLeast
    obtain ⟨l0, hl0_in, hl0_not, hagree0⟩ := lexLt_iff.mp hlex0
    have hdiff_ne : (Ustar \ (A0 ∪ B0)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : Ustar ⊆ A0 ∪ B0 := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have heq := hM'.maximal A0 B0 hM0.biclique hsub
      exact hl0_not (heq ▸ hl0_in : l0 ∈ Astar ∪ Bstar)
    let j0 := (Ustar \ (A0 ∪ B0)).min' hdiff_ne
    have hj0_mem := Finset.min'_mem (Ustar \ (A0 ∪ B0)) hdiff_ne
    obtain ⟨hj0_star, hj0_not0⟩ := Finset.mem_sdiff.mp hj0_mem
    have hl0_lt_j0 : l0 < j0 := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hlt | rfl
      · exact hj0_not0 ((hagree0 j0 hlt).mpr hj0_star)
      · exact hl0_not hj0_star
    refine ⟨j0, hj0_star, A0, B0, hM0, hj0_not0, fun u huj huStar ↦ ?_,
      l0, hl0_lt_j0, hl0_in, hl0_not⟩
    by_contra huNot0
    exact not_le_of_gt huj (Finset.min'_le _ u (Finset.mem_sdiff.mpr ⟨huStar, huNot0⟩))
  classical
  let goodSet : Finset (Fin n) := Finset.univ.filter fun j ↦ Good j
  have hgoodNe : goodSet.Nonempty := by
    obtain ⟨j, hj⟩ := hGood_nonempty
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j := goodSet.max' hgoodNe
  have hjGood : Good j := (Finset.mem_filter.mp (Finset.max'_mem goodSet hgoodNe)).2
  have hjMax : ∀ j' : Fin n, Good j' → j' ≤ j := fun j' hj' ↦
    Finset.le_max' goodSet j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩)
  obtain ⟨hjStar, A, B, hM, hjNotAB, hprefAB, l, hlj, hlAB, hlNotStar⟩ := hjGood
  have hnoExtra : ∀ A'' B'' : Finset (Fin n), IsMaximalInducedBiclique G A'' B'' →
      (∀ u : Fin n, u ≤ j → u ∈ Ustar → u ∈ A'' ∪ B'') →
      ∀ w : Fin n, w ∈ A'' ∪ B'' → w ∉ Ustar →
        (∀ u : Fin n, u < w → u ∈ Ustar → u ∈ A'' ∪ B'') → False := by
    intro A'' B'' hM'' hsub w hwIn hwNotStar hpreW
    have hdiff : (Ustar \ (A'' ∪ B'')).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have heq := hM'.maximal A'' B'' hM''.biclique (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      exact hwNotStar (heq ▸ hwIn : w ∈ Astar ∪ Bstar)
    let j' := (Ustar \ (A'' ∪ B'')).min' hdiff
    obtain ⟨hj'Star, hj'Not⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ hdiff)
    have hjj' : j < j' := by
      by_contra hle; push Not at hle; exact hj'Not (hsub j' hle hj'Star)
    have hw_lt_j' : w < j' := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hlt | rfl
      · exact hj'Not (hpreW j' hlt hj'Star)
      · exact hwNotStar hj'Star
    have hj'Good : Good j' :=
      ⟨hj'Star, A'', B'', hM'', hj'Not,
       fun u huj' huS ↦ by
         by_contra huN
         exact not_le_of_gt huj' (Finset.min'_le _ u (Finset.mem_sdiff.mpr ⟨huS, huN⟩)),
       w, hw_lt_j', hwIn, hwNotStar⟩
    exact not_le_of_gt hjj' (hjMax j' hj'Good)
  have hnoBetter : ∀ A'' B'' : Finset (Fin n), IsMaximalInducedBiclique G A'' B'' →
      (∀ u : Fin n, u ≤ j → u ∈ Ustar → u ∈ A'' ∪ B'') →
      ¬ ∃ w : Fin n, w < j ∧ w ∈ A'' ∪ B'' ∧ w ∉ Ustar := by
    rintro A'' B'' hM'' hsub ⟨w, hwj, hwIn, hwNotStar⟩
    exact hnoExtra A'' B'' hM'' hsub w hwIn hwNotStar fun u huw huS ↦
      hsub u (le_of_lt (huw.trans hwj)) huS
  have hnoLexLess : ∀ A'' B'' : Finset (Fin n), IsMaximalInducedBiclique G A'' B'' →
      (∀ u : Fin n, u ≤ j → u ∈ Ustar → u ∈ A'' ∪ B'') →
      ¬ lexLt (A'' ∪ B'') Ustar := by
    intro A'' B'' hM'' hsub hlex
    obtain ⟨w, hwIn, hwNotStar, hagree⟩ := lexLt_iff.mp hlex
    exact hnoExtra A'' B'' hM'' hsub w hwIn hwNotStar fun u huw huS ↦ (hagree u huw).mpr huS
  have hAB_lex : lexLt (A ∪ B) Ustar := by
    let D := Finset.univ.filter fun u ↦ u < j ∧ u ∈ A ∪ B ∧ u ∉ Ustar
    have hDne : D.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlj, hlAB, hlNotStar⟩⟩
    let d := D.min' hDne
    have hd := (Finset.mem_filter.mp (Finset.min'_mem D hDne)).2
    rw [lexLt_iff]
    refine ⟨d, hd.2.1, hd.2.2,
      fun u hud ↦ ⟨fun huAB ↦ ?_, fun huS ↦ hprefAB u (hud.trans hd.1) huS⟩⟩
    by_contra huNotS
    exact not_le_of_gt hud (Finset.min'_le D u
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hud.trans hd.1, huAB, huNotS⟩))
  refine ⟨A, B, hM, hAB_lex, ?_⟩
  have honeSide : ∀ (Xside Yside Xstar Ystar : Finset (Fin n)),
      IsMaximalInducedBiclique G Xside Yside →
      IsMaximalInducedBiclique G Xstar Ystar →
      Xside ∪ Yside = A ∪ B →
      Xstar ∪ Ystar = Ustar →
      j ∈ Xstar →
      (∀ u : Fin n, u < j → u ∈ Xstar → u ∈ Xside) →
      (∀ u : Fin n, u < j → u ∈ Ystar → u ∈ Yside) →
      ∃ C ∈ (diasOneSide G true Xside Yside j).ret, s(C.1, C.2) = s(Xstar, Ystar) := by
    intro Xside Yside Xstar Ystar hMxy hMxs hxyEq hxsEq hjX hXsub hYsub
    let Xj := Xside.filter fun u ↦ u ≤ j
    let Yj := Yside.filter fun u ↦ u ≤ j
    let Xp := insert j (Xj.filter fun u ↦ ¬ G.Adj u j)
    let Yp := Yj.filter fun u ↦ G.Adj u j
    have hXstar_sub_Xp : ∀ u : Fin n, u ≤ j → u ∈ Xstar → u ∈ Xp := by
      intro u huj huX
      rcases lt_or_eq_of_le huj with hlt | rfl
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hXsub u hlt huX, huj⟩, ?_⟩)
        exact fun hadj ↦ hMxs.biclique.left_indep huX hjX (ne_of_lt hlt) hadj
      · exact Finset.mem_insert_self j _
    have hYstar_sub_Yp : ∀ u : Fin n, u ≤ j → u ∈ Ystar → u ∈ Yp := by
      intro u huj huY
      have hne : u ≠ j := fun h ↦ Finset.disjoint_left.mp hMxs.biclique.disjoint hjX (h ▸ huY)
      have hlt : u < j := lt_of_le_of_ne huj hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hYsub u hlt huY, huj⟩,
        (hMxs.biclique.complete j hjX u huY).symm⟩
    have hUstar_sub_XYp : ∀ u : Fin n, u ≤ j → u ∈ Ustar → u ∈ Xp ∪ Yp := by
      intro u huj hu
      rw [← hxsEq] at hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact Finset.mem_union_left Yp (hXstar_sub_Xp u huj h1)
      · exact Finset.mem_union_right Xp (hYstar_sub_Yp u huj h2)
    have hXp_ind : G.IsIndepSet (Xp : Set (Fin n)) := by
      intro x hx y hy hxy hadj
      simp only [Xp, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        Finset.mem_filter] at hx hy
      rcases hx with rfl | ⟨hxXj, hxn⟩ <;> rcases hy with rfl | ⟨hyXj, hyn⟩
      · exact hxy rfl
      · exact hyn hadj.symm
      · exact hxn hadj
      · exact hMxy.biclique.left_indep (Finset.mem_filter.mp hxXj).1
          (Finset.mem_filter.mp hyXj).1 hxy hadj
    have hYp_ind : G.IsIndepSet (Yp : Set (Fin n)) :=
      hMxy.biclique.right_indep.mono (Finset.coe_subset.mpr
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have hXYp_comp : ∀ a ∈ Xp, ∀ b ∈ Yp, G.Adj a b := by
      intro a ha b hb
      obtain ⟨hbYj, hbadj⟩ := Finset.mem_filter.mp hb
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hbadj.symm
      · exact hMxy.biclique.complete a (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).1 b
          (Finset.mem_filter.mp hbYj).1
    have hcond9 : (decide (∃ x ∈ Xj, G.Adj x j) || decide (∃ y ∈ Yj, ¬ G.Adj y j) ||
        (true && decide (Yj = ∅))) = true := by
      by_contra hfalse
      simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hfalse
      push Not at hfalse
      obtain ⟨⟨hnoX, hnoY⟩, hYne⟩ := hfalse
      have hbic_new : IsInducedBiclique G (insert j Xj) Yj := {
        left_nonempty := Finset.insert_nonempty j Xj
        right_nonempty := hYne
        left_indep := by
          intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact hnoX y hy hadj.symm
          · exact hnoX x hx hadj
          · exact hMxy.biclique.left_indep (Finset.mem_filter.mp hx).1
              (Finset.mem_filter.mp hy).1 hxy hadj
        right_indep := hMxy.biclique.right_indep.mono
          (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        complete := fun a ha b hb ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact (hnoY b hb).symm
          · exact hMxy.biclique.complete a (Finset.mem_filter.mp ha').1 b
              (Finset.mem_filter.mp hb).1 }
      obtain ⟨A'', B'', hA'', hB'', hM''⟩ := exists_isMaximalInducedBiclique_superset G hbic_new
      have hsub'' : ∀ u : Fin n, u ≤ j → u ∈ Ustar → u ∈ A'' ∪ B'' := by
        intro u huj hu
        rcases lt_or_eq_of_le huj with hlt | rfl
        · have huAB : u ∈ Xside ∪ Yside := hxyEq.symm ▸ hprefAB u hlt hu
          rcases Finset.mem_union.mp huAB with huX | huY
          · exact Finset.mem_union_left B'' (hA'' (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨huX, huj⟩)))
          · exact Finset.mem_union_right A'' (hB'' (Finset.mem_filter.mpr ⟨huY, huj⟩))
        · exact Finset.mem_union_left B'' (hA'' (Finset.mem_insert_self j Xj))
      have hlIn : l ∈ A'' ∪ B'' := by
        have hlXY : l ∈ Xside ∪ Yside := hxyEq.symm ▸ hlAB
        rcases Finset.mem_union.mp hlXY with hlX | hlY
        · exact Finset.mem_union_left B'' (hA'' (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hlX, le_of_lt hlj⟩)))
        · exact Finset.mem_union_right A'' (hB'' (Finset.mem_filter.mpr ⟨hlY, le_of_lt hlj⟩))
      exact hnoBetter A'' B'' hM'' hsub'' ⟨l, hlj, hlIn, hlNotStar⟩
    have hnotBlocked : decide (∃ l' : Fin n, l' < j ∧ l' ∉ Xside ∪ Yside ∧
        canExtendWith G Xp Yp l') = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨l', hl'j, hl'notAB, hext'⟩
      have hl'notStar : l' ∉ Ustar := fun h ↦ hl'notAB (hxyEq.symm ▸ hprefAB l' hl'j h)
      have hexMIB : ∃ A'' B'', Xp ⊆ A'' ∧ Yp ⊆ B'' ∧ l' ∈ A'' ∪ B'' ∧
          IsMaximalInducedBiclique G A'' B'' := by
        rcases hext' with ⟨hnoX, hcond⟩ | ⟨hallX, hnoY⟩
        · have hXp'_ind : G.IsIndepSet ((insert l' Xp : Finset (Fin n)) : Set _) := by
            intro x hx y hy hxy hadj
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact hxy rfl
            · exact hnoX y hy hadj
            · exact hnoX x hx hadj.symm
            · exact hXp_ind hx hy hxy hadj
          by_cases hYpe : Yp = ∅
          · simp only [hYpe, ↓reduceIte] at hcond
            obtain ⟨b, hb⟩ := hcond
            have hbic' : IsInducedBiclique G (insert l' Xp) {b} :=
              ⟨Finset.insert_nonempty _ _, Finset.singleton_nonempty b, hXp'_ind, by simp,
               fun a ha x hx ↦ by
                 rw [Finset.mem_singleton.mp hx]; exact (mem_commonNeigh.mp hb a ha).symm⟩
            obtain ⟨A'', B'', hA'', _, hM''⟩ := exists_isMaximalInducedBiclique_superset G hbic'
            exact ⟨A'', B'', (Finset.subset_insert _ _).trans hA'', hYpe ▸ Finset.empty_subset _,
              Finset.mem_union_left B'' (hA'' (Finset.mem_insert_self _ _)), hM''⟩
          · simp only [hYpe, ↓reduceIte] at hcond
            have hbic' : IsInducedBiclique G (insert l' Xp) Yp :=
              ⟨Finset.insert_nonempty _ _, Finset.nonempty_iff_ne_empty.mpr hYpe, hXp'_ind,
               hYp_ind, fun a ha b hb ↦ by
                 rcases Finset.mem_insert.mp ha with rfl | ha'
                 · exact hcond b hb
                 · exact hXYp_comp a ha' b hb⟩
            obtain ⟨A'', B'', hA'', hB'', hM''⟩ := exists_isMaximalInducedBiclique_superset G hbic'
            exact ⟨A'', B'', (Finset.subset_insert _ _).trans hA'', hB'',
              Finset.mem_union_left B'' (hA'' (Finset.mem_insert_self _ _)), hM''⟩
        · have hYp'_ind : G.IsIndepSet ((insert l' Yp : Finset (Fin n)) : Set _) := by
            intro x hx y hy hxy hadj
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact hxy rfl
            · exact hnoY y hy hadj
            · exact hnoY x hx hadj.symm
            · exact hYp_ind hx hy hxy hadj
          have hbic' : IsInducedBiclique G Xp (insert l' Yp) :=
            ⟨Finset.insert_nonempty _ _, Finset.insert_nonempty _ _, hXp_ind, hYp'_ind,
             fun a ha b hb ↦ by
               rcases Finset.mem_insert.mp hb with rfl | hb'
               · exact (hallX a ha).symm
               · exact hXYp_comp a ha b hb'⟩
          obtain ⟨A'', B'', hA'', hB'', hM''⟩ := exists_isMaximalInducedBiclique_superset G hbic'
          exact ⟨A'', B'', hA'', (Finset.subset_insert _ _).trans hB'',
            Finset.mem_union_right A'' (hB'' (Finset.mem_insert_self _ _)), hM''⟩
      obtain ⟨A'', B'', hA'', hB'', hl'In, hM''⟩ := hexMIB
      exact hnoBetter A'' B'' hM''
        (fun u huj hu ↦ Finset.union_subset_union hA'' hB'' (hUstar_sub_XYp u huj hu))
        ⟨l', hl'j, hl'In, hl'notStar⟩
    dsimp [diasOneSide]
    change ∃ C ∈ (if (decide (∃ x ∈ Xj, G.Adj x j) || decide (∃ y ∈ Yj, ¬ G.Adj y j) ||
          (true && decide (Yj = ∅))) = true then
        if decide (∃ l' : Fin n, l' < j ∧ l' ∉ Xside ∪ Yside ∧ canExtendWith G Xp Yp l') = true
        then pure []
        else (do
          let bOpt ← leastBiclique G Xp Yp
          match bOpt with
          | some Bp => pure [Bp]
          | none =>
            if (true && decide (Yp = ∅)) = true then
              diasOneSide.loopN G Xp ((List.finRange n).filter fun v ↦ decide (G.Adj j v))
            else pure [])
      else pure []).ret, s(C.1, C.2) = s(Xstar, Ystar)
    simp only [hcond9, hnotBlocked, ↓reduceIte, Bool.false_eq_true, TimeM.ret_bind]
    cases hopt : (leastBiclique G Xp Yp).ret with
    | some Bp =>
      simp only [TimeM.ret_pure]
      obtain ⟨hXp_Bp, hYp_Bp, hMBp⟩ :=
        leastBiclique_sound G (Finset.insert_nonempty _ _) hXp_ind hYp_ind hXYp_comp hopt
      have hXp_sub_Xstar : Xp ⊆ Xstar := by
        intro u hu
        by_cases huj : u = j
        · exact huj ▸ hjX
        · have huXj : u ∈ Xj :=
            (Finset.mem_filter.mp ((Finset.mem_insert.mp hu).resolve_left huj)).1
          have hult : u < j := lt_of_le_of_ne (Finset.mem_filter.mp huXj).2 huj
          by_contra huNotX
          have huNotStar : u ∉ Ustar := by
            intro huS
            rw [← hxsEq] at huS
            have huY : u ∈ Ystar := (Finset.mem_union.mp huS).resolve_left huNotX
            exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hu).resolve_left huj)).2
              (hMxs.biclique.complete j hjX u huY).symm
          exact hnoBetter Bp.1 Bp.2 hMBp
            (fun w hwj hw ↦ Finset.union_subset_union hXp_Bp hYp_Bp (hUstar_sub_XYp w hwj hw))
            ⟨u, hult, Finset.mem_union_left Bp.2 (hXp_Bp hu), huNotStar⟩
      have hYp_sub_Ystar : Yp ⊆ Ystar := by
        intro u hu
        have huYj : u ∈ Yj := (Finset.mem_filter.mp hu).1
        have hult : u < j := lt_of_le_of_ne (Finset.mem_filter.mp huYj).2
          (fun h ↦ hjNotAB (hxyEq ▸ Finset.mem_union_right Xside
            (h ▸ (Finset.mem_filter.mp huYj).1)))
        by_contra huNotY
        have huNotStar : u ∉ Ustar := by
          intro huS
          rw [← hxsEq] at huS
          have huX : u ∈ Xstar := (Finset.mem_union.mp huS).resolve_right huNotY
          exact hMxs.biclique.left_indep huX hjX (ne_of_lt hult) (Finset.mem_filter.mp hu).2
        exact hnoBetter Bp.1 Bp.2 hMBp
          (fun w hwj hw ↦ Finset.union_subset_union hXp_Bp hYp_Bp (hUstar_sub_XYp w hwj hw))
          ⟨u, hult, Finset.mem_union_right Bp.1 (hYp_Bp hu), huNotStar⟩
      obtain ⟨A₁, B₁, hret₁, _, _, _, hmin₁⟩ :=
        leastBiclique_spec G (Finset.insert_nonempty _ _) hXp_ind hYp_ind hXYp_comp
          ⟨Xstar, Ystar, hXp_sub_Xstar, hYp_sub_Ystar, hMxs⟩
      rw [hopt] at hret₁
      have hBpeq := Option.some.inj hret₁
      subst hBpeq
      have hlexOr := hmin₁ Xstar Ystar hXp_sub_Xstar hYp_sub_Ystar hMxs
      have hUeq : A₁ ∪ B₁ = Xstar ∪ Ystar := hlexOr.resolve_right fun hlt ↦
        hnoLexLess A₁ B₁ hMBp
          (fun w hwj hw ↦ Finset.union_subset_union hXp_Bp hYp_Bp (hUstar_sub_XYp w hwj hw))
          (hxsEq ▸ hlt)
      exact ⟨(A₁, B₁), List.mem_singleton_self _,
        hMBp.biclique.sym2_eq_of_union_eq hMxs.biclique hUeq⟩
    | none =>
      dsimp only
      have hYpe : Yp = ∅ := by
        by_contra hYpne
        have hbic' : IsInducedBiclique G Xp Yp :=
          ⟨Finset.insert_nonempty _ _, Finset.nonempty_iff_ne_empty.mpr hYpne, hXp_ind, hYp_ind,
           hXYp_comp⟩
        obtain ⟨A₁, B₁, hret₁, _⟩ := leastBiclique_spec G (Finset.insert_nonempty _ _) hXp_ind
          hYp_ind hXYp_comp (exists_isMaximalInducedBiclique_superset G hbic')
        rw [hopt] at hret₁
        simp at hret₁
      simp only [hYpe, decide_true, Bool.and_self, ↓reduceIte]
      obtain ⟨v₁, hv₁Y⟩ := hMxs.biclique.right_nonempty
      have hjv₁ : G.Adj j v₁ := hMxs.biclique.complete j hjX v₁ hv₁Y
      let Xv := Xp.filter fun u ↦ G.Adj v₁ u
      have hXv_ne : Xv.Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hjv₁.symm⟩⟩
      have hXv_ind : G.IsIndepSet (Xv : Set (Fin n)) :=
        hXp_ind.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hXv_comp : ∀ a ∈ Xv, ∀ b ∈ ({v₁} : Finset (Fin n)), G.Adj a b := fun a ha b hb ↦ by
        rw [Finset.mem_singleton.mp hb]; exact (Finset.mem_filter.mp ha).2.symm
      have hbic_v : IsInducedBiclique G Xv {v₁} :=
        ⟨hXv_ne, Finset.singleton_nonempty v₁, hXv_ind, by simp, hXv_comp⟩
      obtain ⟨Av, Bv, hretv, hXv_Av, _, hMv, hminv⟩ :=
        leastBiclique_spec G hXv_ne hXv_ind (by simp) hXv_comp
          (exists_isMaximalInducedBiclique_superset G hbic_v)
      have hUstar_sub_Xv : ∀ u : Fin n, u ≤ j → u ∈ Ustar → u ∈ Xv := by
        intro u huj hu
        rw [← hxsEq] at hu
        rcases Finset.mem_union.mp hu with huX | huY
        · exact Finset.mem_filter.mpr
            ⟨hXstar_sub_Xp u huj huX, (hMxs.biclique.complete u huX v₁ hv₁Y).symm⟩
        · exfalso
          exact Finset.notMem_empty u (hYpe ▸ hYstar_sub_Yp u huj huY)
      have hXv_sub_Xstar : Xv ⊆ Xstar := by
        intro u hu
        by_cases huj : u = j
        · exact huj ▸ hjX
        · have huXp := (Finset.mem_filter.mp hu).1
          have huXj := (Finset.mem_filter.mp ((Finset.mem_insert.mp huXp).resolve_left huj)).1
          have hult : u < j := lt_of_le_of_ne (Finset.mem_filter.mp huXj).2 huj
          by_contra huNotX
          have huNotStar : u ∉ Ustar := by
            intro huS
            rw [← hxsEq] at huS
            have huY : u ∈ Ystar := (Finset.mem_union.mp huS).resolve_left huNotX
            exact Finset.notMem_empty u (hYpe ▸ hYstar_sub_Yp u (le_of_lt hult) huY)
          exact hnoBetter Av Bv hMv
            (fun w hwj hw ↦ Finset.mem_union_left Bv (hXv_Av (hUstar_sub_Xv w hwj hw)))
            ⟨u, hult, Finset.mem_union_left Bv (hXv_Av hu), huNotStar⟩
      have hlexOr := hminv Xstar Ystar hXv_sub_Xstar (Finset.singleton_subset_iff.mpr hv₁Y) hMxs
      have hUeq : Av ∪ Bv = Xstar ∪ Ystar := hlexOr.resolve_right fun hlt ↦
        hnoLexLess Av Bv hMv
          (fun w hwj hw ↦ Finset.mem_union_left Bv (hXv_Av (hUstar_sub_Xv w hwj hw)))
          (hxsEq ▸ hlt)
      have hmem_loopN : ∀ vs : List (Fin n), v₁ ∈ vs →
          (Av, Bv) ∈ (diasOneSide.loopN G Xp vs).ret := by
        intro vs
        induction vs with
        | nil => intro h; exact absurd h List.not_mem_nil
        | cons v vs ihv =>
          intro hmem
          dsimp [diasOneSide.loopN]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [hretv]; exact List.mem_cons_self
          · cases (leastBiclique G (Xp.filter fun u ↦ G.Adj v u) {v}).ret with
            | none => exact ihv hmem'
            | some _ => exact List.mem_cons_of_mem _ (ihv hmem')
      refine ⟨(Av, Bv), hmem_loopN _ ?_, hMv.biclique.sym2_eq_of_union_eq hMxs.biclique hUeq⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange v₁, decide_eq_true hjv₁⟩
  have horient : ∀ (Xstar Ystar : Finset (Fin n)),
      IsMaximalInducedBiclique G Xstar Ystar → Xstar ∪ Ystar = Ustar →
      ((∀ u : Fin n, u < j → u ∈ Xstar → u ∈ A) ∧ (∀ u : Fin n, u < j → u ∈ Ystar → u ∈ B)) ∨
      ((∀ u : Fin n, u < j → u ∈ Xstar → u ∈ B) ∧ (∀ u : Fin n, u < j → u ∈ Ystar → u ∈ A)) := by
    intro Xstar Ystar hMxs hxsEq
    have hXside : (∀ u : Fin n, u < j → u ∈ Xstar → u ∈ A) ∨
        (∀ u : Fin n, u < j → u ∈ Xstar → u ∈ B) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨u₁, hu₁j, hu₁X, hu₁notA⟩, ⟨u₂, hu₂j, hu₂X, hu₂notB⟩⟩ := hboth
      have hu₁B : u₁ ∈ B := (Finset.mem_union.mp
        (hprefAB u₁ hu₁j (hxsEq ▸ Finset.mem_union_left Ystar hu₁X))).resolve_left hu₁notA
      have hu₂A : u₂ ∈ A := (Finset.mem_union.mp
        (hprefAB u₂ hu₂j (hxsEq ▸ Finset.mem_union_left Ystar hu₂X))).resolve_right hu₂notB
      have hadj := hM.biclique.complete u₂ hu₂A u₁ hu₁B
      exact hMxs.biclique.left_indep hu₂X hu₁X (G.ne_of_adj hadj) hadj
    have hYside : (∀ u : Fin n, u < j → u ∈ Ystar → u ∈ A) ∨
        (∀ u : Fin n, u < j → u ∈ Ystar → u ∈ B) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨u₁, hu₁j, hu₁Y, hu₁notA⟩, ⟨u₂, hu₂j, hu₂Y, hu₂notB⟩⟩ := hboth
      have hu₁B : u₁ ∈ B := (Finset.mem_union.mp
        (hprefAB u₁ hu₁j (hxsEq ▸ Finset.mem_union_right Xstar hu₁Y))).resolve_left hu₁notA
      have hu₂A : u₂ ∈ A := (Finset.mem_union.mp
        (hprefAB u₂ hu₂j (hxsEq ▸ Finset.mem_union_right Xstar hu₂Y))).resolve_right hu₂notB
      have hadj := hM.biclique.complete u₂ hu₂A u₁ hu₁B
      exact hMxs.biclique.right_indep hu₂Y hu₁Y (G.ne_of_adj hadj) hadj
    rcases hXside with hXA | hXB <;> rcases hYside with hYA | hYB
    · by_cases hxne : ∃ u : Fin n, u < j ∧ u ∈ Xstar
      · left
        refine ⟨hXA, fun v hvj hvY ↦ ?_⟩
        obtain ⟨u, huj, huX⟩ := hxne
        exfalso
        exact hM.biclique.left_indep (hXA u huj huX) (hYA v hvj hvY)
          (G.ne_of_adj (hMxs.biclique.complete u huX v hvY)) (hMxs.biclique.complete u huX v hvY)
      · right
        push Not at hxne
        exact ⟨fun u huj huX ↦ absurd huX (hxne u huj), hYA⟩
    · exact Or.inl ⟨hXA, hYB⟩
    · exact Or.inr ⟨hXB, hYA⟩
    · by_cases hxne : ∃ u : Fin n, u < j ∧ u ∈ Xstar
      · right
        refine ⟨hXB, fun v hvj hvY ↦ ?_⟩
        obtain ⟨u, huj, huX⟩ := hxne
        exfalso
        exact hM.biclique.right_indep (hXB u huj huX) (hYB v hvj hvY)
          (G.ne_of_adj (hMxs.biclique.complete u huX v hvY)) (hMxs.biclique.complete u huX v hvY)
      · left
        push Not at hxne
        exact ⟨fun u huj huX ↦ absurd huX (hxne u huj), hYB⟩
  have hmem_expand : ∀ C,
      (C ∈ (diasOneSide G true A B j).ret ∨ C ∈ (diasOneSide G true B A j).ret) →
      C ∈ (diasExpand G true (A, B)).ret := by
    intro C hC
    have hloop : ∀ js : List (Fin n), j ∈ js → C ∈ (diasExpand.loopJ G true (A, B) js).ret := by
      intro js
      induction js with
      | nil => intro h; exact absurd h List.not_mem_nil
      | cons j' js ih =>
        intro hjmem
        dsimp [diasExpand.loopJ]
        simp only [List.mem_append]
        rcases List.mem_cons.mp hjmem with rfl | hrest
        · exact Or.inl hC
        · exact Or.inr (ih hrest)
    exact hloop _ (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjNotAB⟩)
  rcases Finset.mem_union.mp hjStar with hjA | hjB
  · rcases horient Astar Bstar hM' rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨C, hC, hsym⟩ := honeSide A B Astar Bstar hM hM' rfl rfl hjA h1 h2
      exact ⟨C, hmem_expand C (Or.inl hC), hsym⟩
    · obtain ⟨C, hC, hsym⟩ := honeSide B A Astar Bstar hM.symm hM' (Finset.union_comm B A) rfl
        hjA h1 h2
      exact ⟨C, hmem_expand C (Or.inr hC), hsym⟩
  · rcases horient Bstar Astar hM'.symm (Finset.union_comm Bstar Astar) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨C, hC, hsym⟩ := honeSide A B Bstar Astar hM hM'.symm rfl
        (Finset.union_comm Bstar Astar) hjB h1 h2
      exact ⟨C, hmem_expand C (Or.inl hC), hsym.trans Sym2.eq_swap⟩
    · obtain ⟨C, hC, hsym⟩ := honeSide B A Bstar Astar hM.symm hM'.symm (Finset.union_comm B A)
        (Finset.union_comm Bstar Astar) hjB h1 h2
      exact ⟨C, hmem_expand C (Or.inr hC), hsym.trans Sym2.eq_swap⟩

/-! ### Full invariant of `diasLoop` for soundness, completeness, sorting, and runtime -/

private theorem diasLoop_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) (P : Finset (Fin n) × Finset (Fin n) → Prop)
    (hclosed : ∀ B, P B → ∀ c ∈ (diasExpand G useMod B).ret, P c) :
    ∀ k : ℕ, ∀ Q : List (Finset (Fin n) × Finset (Fin n)),
      ∀ seen popped : Finset (Sym2 (Finset (Fin n))),
      (Finset.univ \ popped).card ≤ k →
      (∀ x ∈ Q, P x) →
      ∀ C ∈ (diasLoop G useMod Q seen popped).ret, P C := by
  intro k
  induction k with
  | zero =>
    intro Q seen popped hk _ C hC
    have hemp : Finset.univ \ popped = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    rw [diasLoop] at hC
    cases hpop : popMinLex Q with
    | none => rw [hpop] at hC; exact absurd hC List.not_mem_nil
    | some p =>
      obtain ⟨B, Qrest⟩ := p
      rw [hpop] at hC
      have hBpop : s(B.1, B.2) ∈ popped := by
        by_contra hnot
        exact Finset.notMem_empty _ (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      simp only [hBpop, ↓reduceDIte, TimeM.ret_pure] at hC
      exact absurd hC List.not_mem_nil
  | succ k ih =>
    intro Q seen popped hk hQ C hC
    rw [diasLoop] at hC
    cases hpop : popMinLex Q with
    | none => rw [hpop] at hC; exact absurd hC List.not_mem_nil
    | some p =>
      obtain ⟨B, Qrest⟩ := p
      rw [hpop] at hC
      by_cases hBpop : s(B.1, B.2) ∈ popped
      · simp only [hBpop, ↓reduceDIte, TimeM.ret_pure] at hC
        exact absurd hC List.not_mem_nil
      · simp only [hBpop, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure] at hC
        obtain ⟨hperm, _⟩ := popMinLex_spec Q B Qrest hpop
        have hPB : P B := hQ B (hperm.mem_iff.mpr List.mem_cons_self)
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact hPB
        · have hlt : (Finset.univ \ insert s(B.1, B.2) popped).card ≤ k := by
            have hcard : (Finset.univ \ insert s(B.1, B.2) popped).card <
                (Finset.univ \ popped).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _),
                fun heq ↦ ?_⟩
              have hmem : s(B.1, B.2) ∈ Finset.univ \ popped :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBpop⟩
              rw [← heq] at hmem
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
            omega
          have hQ' : ∀ x ∈ (enqueueUnseen (diasExpand G useMod B).ret Qrest seen).1, P x := by
            intro x hx
            rcases (enqueueUnseen_spec _ _ _).1 x hx with h1 | h2
            · exact hQ x (hperm.mem_iff.mpr (List.mem_cons_of_mem B h1))
            · exact hclosed B hPB x h2
          exact ih _ _ _ hlt hQ' C hC'

/-- Complete inductive invariant for `diasLoop G true`: outputs all remaining MIBs in strictly
increasing `bicLexLt` order, with exact length `|mibSet G \ popped|` and time bound
`≤ |mibSet G \ popped| * 2 * (n + 1)^4`. -/
private theorem lexMIB_loop_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ k : ℕ, ∀ Q : List (Finset (Fin n) × Finset (Fin n)),
      ∀ seen popped : Finset (Sym2 (Finset (Fin n))),
      (mibSet G \ popped).card ≤ k →
      (Q.map fun p ↦ s(p.1, p.2)).Nodup →
      (∀ x ∈ Q, IsMaximalInducedBiclique G x.1 x.2) →
      (∀ x ∈ Q, s(x.1, x.2) ∈ seen ∧ s(x.1, x.2) ∉ popped) →
      (∀ e ∈ seen, e ∈ mibSet G) →
      (∀ e ∈ seen, e ∉ popped → ∃ x ∈ Q, s(x.1, x.2) = e) →
      (∀ e ∈ popped, e ∈ seen) →
      (∀ A B, IsMaximalInducedBiclique G A B → s(A, B) ∈ popped →
        ∀ A' B', IsMaximalInducedBiclique G A' B' → s(A', B') ∉ popped →
          lexLt (A ∪ B) (A' ∪ B')) →
      (∀ A B, IsMaximalInducedBiclique G A B → s(A, B) ∈ popped →
        ∀ C ∈ (diasExpand G true (A, B)).ret, s(C.1, C.2) ∈ seen) →
      (popped = ∅ → ∀ A0 B0, IsMaximalInducedBiclique G A0 B0 →
        (∀ A' B', IsMaximalInducedBiclique G A' B' →
          A0 ∪ B0 = A' ∪ B' ∨ lexLt (A0 ∪ B0) (A' ∪ B')) →
        s(A0, B0) ∈ seen) →
      let out := diasLoop G true Q seen popped
      (∀ A B, IsMaximalInducedBiclique G A B → s(A, B) ∉ popped →
        ∃ C ∈ out.ret, s(C.1, C.2) = s(A, B)) ∧
      out.ret.Pairwise bicLexLt ∧
      (∀ C ∈ out.ret, ∀ A B, IsMaximalInducedBiclique G A B → s(A, B) ∈ popped →
        lexLt (A ∪ B) (C.1 ∪ C.2)) ∧
      out.ret.length = (mibSet G \ popped).card ∧
      out.time ≤ (mibSet G \ popped).card * (2 * (n + 1) ^ 4) := by
  intro k
  induction k with
  | zero =>
    intro Q seen popped hk _ hQ hQsp _ _ _ _ _ _
    have hemp : mibSet G \ popped = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have hQnil : Q = [] := by
      cases Q with
      | nil => rfl
      | cons x _ =>
        exfalso
        exact Finset.notMem_empty _ (hemp ▸ Finset.mem_sdiff.mpr
          ⟨mem_mibSet.mpr (hQ x List.mem_cons_self), (hQsp x List.mem_cons_self).2⟩)
    subst hQnil
    rw [diasLoop, popMinLex]
    refine ⟨fun A B hM hnp ↦
      absurd (hemp ▸ Finset.mem_sdiff.mpr ⟨mem_mibSet.mpr hM, hnp⟩) (Finset.notMem_empty _),
      List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil, by simp [hemp], by simp [hemp]⟩
  | succ k ih =>
    intro Q seen popped hk hQnd hQ hQsp hseenM hQcov hpopS hpopLt hpopExp hinit0
    by_cases hemp : mibSet G \ popped = ∅
    · have hQnil : Q = [] := by
        cases Q with
        | nil => rfl
        | cons x _ =>
          exfalso
          exact Finset.notMem_empty _ (hemp ▸ Finset.mem_sdiff.mpr
            ⟨mem_mibSet.mpr (hQ x List.mem_cons_self), (hQsp x List.mem_cons_self).2⟩)
      subst hQnil
      rw [diasLoop, popMinLex]
      refine ⟨fun A B hM hnp ↦
        absurd (hemp ▸ Finset.mem_sdiff.mpr ⟨mem_mibSet.mpr hM, hnp⟩) (Finset.notMem_empty _),
        List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil, by simp [hemp], by simp [hemp]⟩
    · have hne_rem : (mibSet G \ popped).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hexMin : ∃ Astar Bstar, IsMaximalInducedBiclique G Astar Bstar ∧
          s(Astar, Bstar) ∉ popped ∧
          ∀ A' B', IsMaximalInducedBiclique G A' B' → s(A', B') ∉ popped →
            Astar ∪ Bstar = A' ∪ B' ∨ lexLt (Astar ∪ Bstar) (A' ∪ B') := by
        let remPairs := (orientedMibFinset G).filter fun p ↦ s(p.1, p.2) ∉ popped
        have hremNe : remPairs.Nonempty := by
          obtain ⟨e, he⟩ := hne_rem
          obtain ⟨heM, henp⟩ := Finset.mem_sdiff.mp he
          induction e using Sym2.ind with
          | _ A B =>
            exact ⟨(A, B), Finset.mem_filter.mpr
              ⟨mem_orientedMibFinset.mpr (mem_mibSet.mp heM), henp⟩⟩
        have hfindMin : ∀ S : Finset (Finset (Fin n) × Finset (Fin n)), S.Nonempty →
            ∃ p ∈ S, ∀ q ∈ S, p.1 ∪ p.2 = q.1 ∪ q.2 ∨ lexLt (p.1 ∪ p.2) (q.1 ∪ q.2) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | @insert a s _ ihs =>
            intro _
            by_cases hse : s = ∅
            · subst hse
              exact ⟨a, Finset.mem_singleton_self a, fun q hq ↦
                Or.inl (by rw [Finset.mem_singleton.mp hq])⟩
            · obtain ⟨p, hp, hmin⟩ := ihs (Finset.nonempty_iff_ne_empty.mpr hse)
              by_cases heq : a.1 ∪ a.2 = p.1 ∪ p.2
              · refine ⟨p, Finset.mem_insert_of_mem hp, fun q hq ↦ ?_⟩
                rcases Finset.mem_insert.mp hq with rfl | hq'
                · exact Or.inl heq.symm
                · exact hmin q hq'
              · rcases lexLt_trichotomous heq with hlt | hgt
                · refine ⟨a, Finset.mem_insert_self a s, fun q hq ↦ ?_⟩
                  rcases Finset.mem_insert.mp hq with rfl | hq'
                  · exact Or.inl rfl
                  · rcases hmin q hq' with hqp | hqp
                    · exact Or.inr (hqp ▸ hlt)
                    · exact Or.inr (lexLt_trans hlt hqp)
                · refine ⟨p, Finset.mem_insert_of_mem hp, fun q hq ↦ ?_⟩
                  rcases Finset.mem_insert.mp hq with rfl | hq'
                  · exact Or.inr hgt
                  · exact hmin q hq'
        obtain ⟨⟨Astar, Bstar⟩, hp, hmin⟩ := hfindMin remPairs hremNe
        obtain ⟨hM', hnp'⟩ := Finset.mem_filter.mp hp
        refine ⟨Astar, Bstar, mem_orientedMibFinset.mp hM', hnp', fun A' B' hMA' hnpA' ↦ ?_⟩
        exact hmin (A', B') (Finset.mem_filter.mpr ⟨mem_orientedMibFinset.mpr hMA', hnpA'⟩)
      obtain ⟨Astar, Bstar, hMstar, hstarNotPop, hstarMin⟩ := hexMin
      have hstarSeen : s(Astar, Bstar) ∈ seen := by
        by_cases hpopEmp : popped = ∅
        · refine hinit0 hpopEmp Astar Bstar hMstar fun A' B' hMA' ↦ ?_
          exact hstarMin A' B' hMA' (hpopEmp ▸ Finset.notMem_empty _)
        · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hpopEmp
          have hnotLeast : ∃ A0 B0, IsMaximalInducedBiclique G A0 B0 ∧
              lexLt (A0 ∪ B0) (Astar ∪ Bstar) := by
            have he0M : e0 ∈ mibSet G := hseenM e0 (hpopS e0 he0)
            induction e0 using Sym2.ind with
            | _ A0 B0 =>
              have hM0 := mem_mibSet.mp he0M
              exact ⟨A0, B0, hM0, hpopLt A0 B0 hM0 he0 Astar Bstar hMstar hstarNotPop⟩
          obtain ⟨Ap, Bp, hMp, hplex, C, hCmem, hCsym⟩ :=
            lexMIB_exists_earlier_parent G hMstar hnotLeast
          have hpPop : s(Ap, Bp) ∈ popped := by
            by_contra hpNotPop
            rcases hstarMin Ap Bp hMp hpNotPop with heq | hlt
            · exact lexLt_irrefl _ (heq ▸ hplex)
            · exact lexLt_asymm hlt hplex
          exact hCsym ▸ hpopExp Ap Bp hMp hpPop C hCmem
      obtain ⟨xStar, hxStarQ, hxStarSym⟩ := hQcov s(Astar, Bstar) hstarSeen hstarNotPop
      have hQne : Q ≠ [] := fun h ↦ absurd (h ▸ hxStarQ) List.not_mem_nil
      obtain ⟨⟨B, Qrest⟩, hpop⟩ := popMinLex_ne_nil hQne
      obtain ⟨hperm, hminQ⟩ := popMinLex_spec Q B Qrest hpop
      have hBQ : B ∈ Q := hperm.mem_iff.mpr List.mem_cons_self
      have hMB : IsMaximalInducedBiclique G B.1 B.2 := hQ B hBQ
      have hBnotPop : s(B.1, B.2) ∉ popped := (hQsp B hBQ).2
      have hBseen : s(B.1, B.2) ∈ seen := (hQsp B hBQ).1
      have hB_eq_star : s(B.1, B.2) = s(Astar, Bstar) := by
        have hUeq : B.1 ∪ B.2 = Astar ∪ Bstar := by
          rcases hstarMin B.1 B.2 hMB hBnotPop with heq | hlt
          · exact heq.symm
          · exfalso
            have hxU : xStar.1 ∪ xStar.2 = Astar ∪ Bstar := by
              rcases Sym2.eq_iff.mp hxStarSym with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
              · rw [h1, h2, Finset.union_comm]
            rcases List.mem_cons.mp (hperm.mem_iff.mp hxStarQ) with rfl | hxRest
            · exact lexLt_irrefl _ (hxU ▸ hlt)
            · exact hminQ xStar hxRest (by rw [bicLexLt_iff, hxU]; exact hlt)
        exact hMB.biclique.sym2_eq_of_union_eq hMstar.biclique hUeq
      have hB_Ueq : B.1 ∪ B.2 = Astar ∪ Bstar := by
        rcases Sym2.eq_iff.mp hB_eq_star with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Finset.union_comm]
      have hnd_split := List.nodup_cons.mp
        (((hperm.map fun p ↦ s(p.1, p.2)).nodup_iff).mp hQnd)
      have hBnotRest : s(B.1, B.2) ∉ Qrest.map fun p ↦ s(p.1, p.2) := hnd_split.1
      have hQrest_nd : (Qrest.map fun p ↦ s(p.1, p.2)).Nodup := hnd_split.2
      set cands := (diasExpand G true B).ret
      set resEnq := enqueueUnseen cands Qrest seen
      set Q' := resEnq.1
      set seen' := resEnq.2
      set popped' := insert s(B.1, B.2) popped
      have henq := enqueueUnseen_spec cands Qrest seen
      have hBmem_rem : s(B.1, B.2) ∈ mibSet G \ popped :=
        Finset.mem_sdiff.mpr ⟨mem_mibSet.mpr hMB, hBnotPop⟩
      have hsdiff_eq : mibSet G \ popped' = (mibSet G \ popped).erase s(B.1, B.2) := by
        ext e; simp only [popped', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hcard_rem : (mibSet G \ popped').card + 1 = (mibSet G \ popped).card := by
        rw [hsdiff_eq, Finset.card_erase_add_one hBmem_rem]
      have hQrest_mem : ∀ x ∈ Qrest, x ∈ Q := fun x hx ↦
        hperm.mem_iff.mpr (List.mem_cons_of_mem B hx)
      have hQ'_nd : (Q'.map fun p ↦ s(p.1, p.2)).Nodup :=
        henq.2.2.2.2.2.2 ⟨hQrest_nd, fun x hx ↦ (hQsp x (hQrest_mem x hx)).1⟩
      have hQ'_mib : ∀ x ∈ Q', IsMaximalInducedBiclique G x.1 x.2 := by
        intro x hx
        rcases henq.1 x hx with h1 | h2
        · exact hQ x (hQrest_mem x h1)
        · exact diasExpand_sound G true hMB.biclique x h2
      have hQ'_sp : ∀ x ∈ Q', s(x.1, x.2) ∈ seen' ∧ s(x.1, x.2) ∉ popped' := by
        intro x hx
        rcases henq.1 x hx with h1 | h2
        · refine ⟨henq.2.2.2.1 _ (hQsp x (hQrest_mem x h1)).1, ?_⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hpop_x
          · exact hBnotRest (List.mem_map.mpr ⟨x, h1, heq⟩)
          · exact (hQsp x (hQrest_mem x h1)).2 hpop_x
        · refine ⟨henq.2.2.1 x h2, ?_⟩
          have hx_new : x ∈ Qrest ∨ s(x.1, x.2) ∉ seen := by
            have haux : ∀ (cs' Q0 : List (Finset (Fin n) × Finset (Fin n)))
                (s0 : Finset (Sym2 (Finset (Fin n)))),
                ∀ y ∈ (enqueueUnseen cs' Q0 s0).1, y ∈ Q0 ∨ s(y.1, y.2) ∉ s0 := by
              intro cs'
              induction cs' with
              | nil => intro Q0 s0 y hy; exact Or.inl hy
              | cons c cs'' ihc =>
                intro Q0 s0 y hy
                dsimp [enqueueUnseen] at hy
                split_ifs at hy with hc
                · exact ihc Q0 s0 y hy
                · rcases ihc (c :: Q0) (insert s(c.1, c.2) s0) y hy with h1' | h2'
                  · rcases List.mem_cons.mp h1' with rfl | hQ0
                    · exact Or.inr hc
                    · exact Or.inl hQ0
                  · exact Or.inr (fun hs0 ↦ h2' (Finset.mem_insert_of_mem hs0))
            exact haux cands Qrest seen x hx
          rcases hx_new with h1 | hnotSeen
          · intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hpop_x
            · exact hBnotRest (List.mem_map.mpr ⟨x, h1, heq⟩)
            · exact (hQsp x (hQrest_mem x h1)).2 hpop_x
          · intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hpop_x
            · exact hnotSeen (heq ▸ hBseen)
            · exact hnotSeen (hpopS _ hpop_x)
      have hseen'_mib : ∀ e ∈ seen', e ∈ mibSet G := by
        intro e he
        rcases henq.2.2.2.2.1 e he with h1 | ⟨c, hc, rfl⟩
        · exact hseenM e h1
        · exact mem_mibSet.mpr (diasExpand_sound G true hMB.biclique c hc)
      have hQ'_cov : ∀ e ∈ seen', e ∉ popped' → ∃ x ∈ Q', s(x.1, x.2) = e := by
        intro e he henp
        have heneB : e ≠ s(B.1, B.2) := fun h ↦ henp (h ▸ Finset.mem_insert_self _ _)
        have henp0 : e ∉ popped := fun h ↦ henp (Finset.mem_insert_of_mem h)
        rcases henq.2.2.2.2.1 e he with h1 | ⟨c, hc, rfl⟩
        · obtain ⟨x, hxQ, hxe⟩ := hQcov e h1 henp0
          rcases List.mem_cons.mp (hperm.mem_iff.mp hxQ) with rfl | hxRest
          · exact absurd hxe.symm heneB
          · exact ⟨x, henq.2.1 x hxRest, hxe⟩
        · by_cases hcSeen : s(c.1, c.2) ∈ seen
          · obtain ⟨x, hxQ, hxe⟩ := hQcov s(c.1, c.2) hcSeen henp0
            rcases List.mem_cons.mp (hperm.mem_iff.mp hxQ) with rfl | hxRest
            · exact absurd hxe.symm heneB
            · exact ⟨x, henq.2.1 x hxRest, hxe⟩
          · exact henq.2.2.2.2.2.1 c hc hcSeen
      have hpop'_seen : ∀ e ∈ popped', e ∈ seen' := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he0
        · exact henq.2.2.2.1 _ hBseen
        · exact henq.2.2.2.1 _ (hpopS e he0)
      have hpop'_lt : ∀ A1 B1, IsMaximalInducedBiclique G A1 B1 → s(A1, B1) ∈ popped' →
          ∀ A' B', IsMaximalInducedBiclique G A' B' → s(A', B') ∉ popped' →
            lexLt (A1 ∪ B1) (A' ∪ B') := by
        intro A1 B1 hM1 h1 A' B' hM' hnp'
        have hnp0 : s(A', B') ∉ popped := fun h ↦ hnp' (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp h1 with heq | h10
        · have hU1 : A1 ∪ B1 = Astar ∪ Bstar := by
            rw [← hB_Ueq]
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.union_comm _ _
          rw [hU1]
          rcases hstarMin A' B' hM' hnp0 with hUeq | hlt
          · exfalso
            have hsym := hMstar.biclique.sym2_eq_of_union_eq hM'.biclique hUeq
            exact hnp' (by rw [← hsym, ← hB_eq_star]; exact Finset.mem_insert_self _ _)
          · exact hlt
        · exact hpopLt A1 B1 hM1 h10 A' B' hM' hnp0
      have hpop'_exp : ∀ A1 B1, IsMaximalInducedBiclique G A1 B1 → s(A1, B1) ∈ popped' →
          ∀ C ∈ (diasExpand G true (A1, B1)).ret, s(C.1, C.2) ∈ seen' := by
        intro A1 B1 hM1 h1 C hC
        rcases Finset.mem_insert.mp h1 with heq | h10
        · rcases Sym2.eq_iff.mp heq with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
          · rw [hA1, hB1] at hC
            exact henq.2.2.1 C hC
          · rw [hA1, hB1, mem_diasExpand_swap] at hC
            exact henq.2.2.1 C hC
        · exact henq.2.2.2.1 _ (hpopExp A1 B1 hM1 h10 C hC)
      have hrec := ih Q' seen' popped' (by omega) hQ'_nd hQ'_mib hQ'_sp hseen'_mib hQ'_cov
        hpop'_seen hpop'_lt hpop'_exp (fun h ↦ absurd h (Finset.insert_ne_empty _ _))
      have hstep : diasLoop G true Q seen popped =
          (do
            let cands0 ← diasExpand G true B
            let res0 := enqueueUnseen cands0 Qrest seen
            let rest ← diasLoop G true res0.1 res0.2 (insert s(B.1, B.2) popped)
            pure (B :: rest)) := by
        conv_lhs => rw [diasLoop]
        simp only [hpop, hBnotPop, ↓reduceDIte]
      have hret_eq : (diasLoop G true Q seen popped).ret =
          B :: (diasLoop G true Q' seen' popped').ret := by
        rw [hstep]; simp only [TimeM.ret_bind, TimeM.ret_pure]; rfl
      have htime_eq : (diasLoop G true Q seen popped).time =
          (diasExpand G true B).time + (diasLoop G true Q' seen' popped').time := by
        rw [hstep]; simp only [TimeM.time_bind, TimeM.time_pure, add_zero]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro A1 B1 hM1 hnp1
        rw [hret_eq]
        by_cases heq : s(A1, B1) = s(B.1, B.2)
        · exact ⟨B, List.mem_cons_self, heq.symm⟩
        · have hnp' : s(A1, B1) ∉ popped' := by simp [popped', heq, hnp1]
          obtain ⟨C, hC, hCsym⟩ := hrec.1 A1 B1 hM1 hnp'
          exact ⟨C, List.mem_cons_of_mem B hC, hCsym⟩
      · rw [hret_eq, List.pairwise_cons]
        refine ⟨fun C hC ↦ ?_, hrec.2.1⟩
        exact bicLexLt_iff.mpr (hrec.2.2.1 C hC B.1 B.2 hMB (Finset.mem_insert_self _ _))
      · intro C hC A1 B1 hM1 h1
        rw [hret_eq] at hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact hpopLt A1 B1 hM1 h1 C.1 C.2 hMB hBnotPop
        · exact hrec.2.2.1 C hC' A1 B1 hM1 (Finset.mem_insert_of_mem h1)
      · rw [hret_eq, List.length_cons, hrec.2.2.2.1, hcard_rem]
      · rw [htime_eq, ← hcard_rem]
        have hexp_t := diasExpand_time_le G true B
        have hrec_t := hrec.2.2.2.2
        calc (diasExpand G true B).time + (diasLoop G true Q' seen' popped').time
            ≤ 2 * (n + 1) ^ 4 + (mibSet G \ popped').card * (2 * (n + 1) ^ 4) :=
              Nat.add_le_add hexp_t hrec_t
          _ = ((mibSet G \ popped').card + 1) * (2 * (n + 1) ^ 4) := by ring

/-! ### Headline theorems for `LexMIB` (Section 3.1) -/

/-- Every biclique output by `lexMIB` is a genuine maximal induced biclique of `G`. -/
theorem lexMIB_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ C ∈ (lexMIB G).ret, IsMaximalInducedBiclique G C.1 C.2 := by
  intro C hC
  dsimp [lexMIB] at hC
  cases hb0 : (leastBicliqueOfGraph G).ret with
  | none =>
    rw [hb0] at hC; exact absurd hC List.not_mem_nil
  | some B0 =>
    rw [hb0] at hC
    have hMB0 := leastBicliqueOfGraph_sound G hb0
    exact diasLoop_inv G true (fun p ↦ IsMaximalInducedBiclique G p.1 p.2)
      (fun B hMB c hc ↦ diasExpand_sound G true hMB.biclique c hc) _
      [B0] {s(B0.1, B0.2)} ∅ le_rfl
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hMB0) C hC

private theorem lexMIB_full_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ A B, IsMaximalInducedBiclique G A B →
      ∃ C ∈ (lexMIB G).ret, s(C.1, C.2) = s(A, B)) ∧
    (lexMIB G).ret.Pairwise bicLexLt ∧
    (lexMIB G).ret.length = mibCount G ∧
    (lexMIB G).time ≤ n * n + 2 * n + mibCount G * (2 * (n + 1) ^ 4) := by
  by_cases hex : ∃ A B : Finset (Fin n), IsMaximalInducedBiclique G A B
  · obtain ⟨A0, B0, hret0, hM0, hmin0⟩ := leastBicliqueOfGraph_spec G hex
    have hspec := lexMIB_loop_spec G (mibSet G \ ∅).card [(A0, B0)] {s(A0, B0)} ∅ le_rfl
      (by simp)
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hM0)
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨Finset.mem_singleton_self _, by simp⟩)
      (fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact mem_mibSet.mpr hM0)
      (fun e he _ ↦ ⟨(A0, B0), List.mem_singleton_self _, (Finset.mem_singleton.mp he).symm⟩)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ A1 B1 hM1 hmin1 ↦ by
        rw [Finset.mem_singleton]
        have hUeq : A1 ∪ B1 = A0 ∪ B0 := by
          rcases hmin0 A1 B1 hM1 with h | hlt
          · exact h.symm
          · rcases hmin1 A0 B0 hM0 with h | hgt
            · exact h
            · exact absurd hgt (lexLt_asymm hlt)
        exact hM1.biclique.sym2_eq_of_union_eq hM0.biclique hUeq)
    have hret_eq : (lexMIB G).ret = (diasLoop G true [(A0, B0)] {s(A0, B0)} ∅).ret := by
      dsimp [lexMIB]; simp only [hret0]
    have htime_eq : (lexMIB G).time =
        (leastBicliqueOfGraph G).time + (diasLoop G true [(A0, B0)] {s(A0, B0)} ∅).time := by
      dsimp [lexMIB]; simp only [hret0]
    rw [hret_eq, htime_eq]
    have hcard_eq : (mibSet G \ ∅).card = mibCount G := by rw [Finset.sdiff_empty, mibCount_eq_card]
    refine ⟨fun A B hM ↦ hspec.1 A B hM (Finset.notMem_empty _), hspec.2.1,
      hspec.2.2.2.1.trans hcard_eq, ?_⟩
    have ht0 := leastBicliqueOfGraph_time_le G
    have ht1 := hcard_eq ▸ hspec.2.2.2.2
    omega
  · have hnone : (leastBicliqueOfGraph G).ret = none := by
      cases hr : (leastBicliqueOfGraph G).ret with
      | none => rfl
      | some B0 => exact absurd ⟨B0.1, B0.2, leastBicliqueOfGraph_sound G hr⟩ hex
    have hcnt0 : mibCount G = 0 := by
      rw [mibCount_eq_card, Finset.card_eq_zero]
      ext e
      induction e using Sym2.ind with
      | _ A B =>
        simp only [mem_mibSet, Finset.notMem_empty, iff_false]
        exact fun hM ↦ hex ⟨A, B, hM⟩
    have hret_eq : (lexMIB G).ret = [] := by
      dsimp [lexMIB]; simp only [hnone, TimeM.ret_pure]
    have htime_eq : (lexMIB G).time = (leastBicliqueOfGraph G).time := by
      dsimp [lexMIB]; simp only [hnone, TimeM.time_pure, add_zero]
    rw [hret_eq, htime_eq, hcnt0]
    refine ⟨fun A B hM ↦ absurd ⟨A, B, hM⟩ hex, List.Pairwise.nil, rfl, ?_⟩
    have ht0 := leastBicliqueOfGraph_time_le G
    omega

/-- Completeness of `LexMIB` (Section 3.1, `main.tex:288, 365`): every maximal induced biclique
of `G` is output (up to side symmetry). -/
theorem lexMIB_complete {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hM : IsMaximalInducedBiclique G A B) :
    ∃ C ∈ (lexMIB G).ret, s(C.1, C.2) = s(A, B) :=
  (lexMIB_full_spec G).1 A B hM

/-- Lexicographic ordering of `LexMIB` (Section 3.1, `main.tex:288, 380`): output bicliques appear
in strictly increasing lexicographic order (hence without duplicates). -/
theorem lexMIB_sorted {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (lexMIB G).ret.Pairwise bicLexLt :=
  (lexMIB_full_spec G).2.1

/-- `LexMIB` outputs exactly `mibCount G` bicliques (zero duplicates). -/
theorem lexMIB_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (lexMIB G).ret.length = mibCount G :=
  (lexMIB_full_spec G).2.2.1

/-- Complexity of `LexMIB` (`main.tex:288, 380`): on any graph with at least one edge, `LexMIB`
runs in `O(M * n^4)` time, specifically `≤ 3 * M * (n + 1)^4`. -/
theorem lexMIB_time_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpos : 0 < mibCount G) :
    (lexMIB G).time ≤ 3 * mibCount G * (n + 1) ^ 4 := by
  have ht := (lexMIB_full_spec G).2.2.2
  have h1 : n * n + 2 * n ≤ (n + 1) ^ 4 := by nlinarith
  have h2 : (n + 1) ^ 4 ≤ mibCount G * (n + 1) ^ 4 := Nat.le_mul_of_pos_left _ hpos
  calc (lexMIB G).time
      ≤ n * n + 2 * n + mibCount G * (2 * (n + 1) ^ 4) := ht
    _ ≤ mibCount G * (n + 1) ^ 4 + mibCount G * (2 * (n + 1) ^ 4) :=
        Nat.add_le_add_right (h1.trans h2) _
    _ = 3 * mibCount G * (n + 1) ^ 4 := by ring

/-! ### Closure invariant for `dias` -/

/-- Closure invariant for original `dias`: if a set `inv` of bicliques contains the least MIB
(when present) and is closed under `diasExpand G false`, then every biclique output by `dias G`
lies in `inv`. -/
theorem dias_mem_of_closed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (inv : Finset (Sym2 (Finset (Fin n))))
    (hinit : ∀ B0, (leastBicliqueOfGraph G).ret = some B0 → s(B0.1, B0.2) ∈ inv)
    (hclosed : ∀ B : Finset (Fin n) × Finset (Fin n),
      s(B.1, B.2) ∈ inv → IsMaximalInducedBiclique G B.1 B.2 →
      ∀ c ∈ (diasExpand G false B).ret, s(c.1, c.2) ∈ inv) :
    ∀ C ∈ (dias G).ret, s(C.1, C.2) ∈ inv := by
  intro C hC
  dsimp [dias] at hC
  cases hb0 : (leastBicliqueOfGraph G).ret with
  | none => rw [hb0] at hC; exact absurd hC List.not_mem_nil
  | some B0 =>
    rw [hb0] at hC
    have hM0 := leastBicliqueOfGraph_sound G hb0
    exact (diasLoop_inv G false
      (fun p ↦ IsMaximalInducedBiclique G p.1 p.2 ∧ s(p.1, p.2) ∈ inv)
      (fun B ⟨hMB, hBinv⟩ c hc ↦
        ⟨diasExpand_sound G false hMB.biclique c hc, hclosed B hBinv hMB c hc⟩)
      _ [B0] {s(B0.1, B0.2)} ∅ le_rfl
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨hM0, hinit B0 hb0⟩) C hC).2

end DiasAndLexMIB

end Papers.arxiv_1810_11421

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cliff Liu, Robert E. Tarjan, "Simple
   Concurrent Labeling Algorithms for Connected Components", arXiv:1812.06177,
   https://arxiv.org/abs/1812.06177. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_06177.Algorithms

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `Θ(lg² n)` Bounds for Algorithms `S` and `SA`

This module formalizes Theorem 5 and its matching `Ω(lg² n)` lower-bound
construction (Section 3, lines 315–363) of S. Cliff Liu and Robert E. Tarjan, *Simple Concurrent
Labeling Algorithms for Connected Components* (`arXiv:1812.06177`).

## Main definitions

* `roundShortcutSteps`, `totalStepsS`, `totalStepsSA`: exact step counts for algorithms `S` and
  `SA`, accounting for the inner `repeat shortcut until no parent changes` loop in each round.
* `compRootsS`: the set of roots of `S` within a given connected component after `k` rounds.
* `pathGraph`, `genGraph`, `genGraphIter`, `saHardVert`, `saHardGraph`: the generator operation
  `g(G)`, its iterate `g^r(P)`, and the disjoint-union hard instance `P ⊔ g(P) ⊔ ... ⊔ g^{k-1}(P)`
  on `2 ^ (2 * k) - 1` vertices and `2 ^ (2 * k) - k - 1` edges.

## Main results

* `two_rounds_halve_compRootsS`: if a connected component has at least two trees in algorithm `S`,
  two outer rounds at least halve its number of trees.
* `upper_bound_S`, `upper_bound_SA`: algorithms `S` and `SA` take at most
  `2 * Nat.clog 2 n + 1` outer rounds and `O(lg² n)` concurrent steps.
* `sa_lower_bound`, `s_lower_bound`: for every `k ≥ 2`, on `saHardGraph k` (with
  `n = 2 ^ (2 * k) - 1` vertices and `2 ^ (2 * k) - k - 1` edges), algorithms `SA` and `S` take
  at least `k * (k + 1)` shortcut steps (`≥ (Real.logb 2 n) ^ 2 / 4`).
-/

public section

namespace Papers.arxiv_1812_06177

/-! ### Section 3.6: Step Counts and `O(lg² n)` Upper Bound for `S` and `SA` -/

section UpperBound

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Number of `\textsc{shortcut}` iterations executed by the inner repeat-until-unchanged loop
in round `r` of algorithm `alg` (`shortcutStepsToFlat` flattening steps plus one final check). -/
def roundShortcutSteps (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : ℕ :=
  shortcutStepsToFlat (connectStep alg (runRounds alg G r false)) + 1

/-- Total concurrent steps executed by Algorithm `S` on `G`: in each round, 2 steps for
`parent-connect` and `root-update` plus `roundShortcutSteps .S G r` shortcut steps. -/
noncomputable def totalStepsS (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ r ∈ Finset.range (totalRounds .S G), (roundShortcutSteps .S G r + 2)

/-- Total concurrent steps executed by Algorithm `SA` on `G`: in each round, 3 steps for
`connect`, `root-update`, and `alter` plus `roundShortcutSteps .SA G r` shortcut steps. -/
noncomputable def totalStepsSA (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ r ∈ Finset.range (totalRounds .SA G), (roundShortcutSteps .SA G r + 3)

lemma totalRounds_S_eq_SA (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalRounds .S G = totalRounds .SA G := by
  rw [totalRounds_eq_succ_stableRound .S G false, totalRounds_eq_succ_stableRound .SA G false]
  congr 1
  exact stableRound_eq_of_parent_eq .S .SA G false false (fun k ↦ (algoS_eq_algoSA G k).1)

lemma roundShortcutSteps_S_eq_SA (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    roundShortcutSteps .S G r = roundShortcutSteps .SA G r := by
  simp only [roundShortcutSteps, (algoS_eq_algoSA G r).2.1]

/-- In Algorithm `S`, every label tree is flat at the start of every round. -/
lemma isFlat_runRounds_S (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    isFlat (runRounds .S G k false).parent := by
  cases k with
  | zero =>
    rw [runRounds_zero, initState_parent, isFlat_iff]
    intro v; rfl
  | succ k =>
    rw [runRounds_succ .S k false, roundStep_parent, shortcutStep_S]
    exact isFlat_flatten (isMinLabeling_connectStep .S (isMinLabeling_runRounds .S G k false))

/-- The set of roots of Algorithm `S` in the connected component of vertex `c` after `k` rounds. -/
noncomputable def compRootsS (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ isRoot (runRounds .S G k false).parent v ∧ G.Reachable c v)

lemma mem_compRootsS {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {c v : V} :
    v ∈ compRootsS G k c ↔ isRoot (runRounds .S G k false).parent v ∧ G.Reachable c v := by
  classical
  simp [compRootsS]

lemma compRootsS_anti {G : SimpleGraph V} [DecidableRel G.Adj] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (c : V) :
    compRootsS G k₂ c ⊆ compRootsS G k₁ c := by
  intro v hv
  rw [mem_compRootsS] at hv ⊢
  refine ⟨?_, hv.2⟩
  by_contra hnr
  have hchild : isChild (runRounds .S G k₁ false).parent v := by
    rw [isChild_iff]; exact fun hr ↦ hnr (isRoot_iff.mpr hr)
  have hchild2 := (parent_monotone .S G false v).2 k₁ k₂ h hchild
  exact (isChild_iff.mp hchild2) (isRoot_iff.mp hv.1)

/-- **Key halving claim (Theorem 5 proof, lines 321–329):** If a connected component has at least
two trees at the start of round `k + 1` of Algorithm `S`, then two rounds of `S` at least halve
its number of roots. -/
theorem two_rounds_halve_compRootsS (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V)
    (hge : 2 ≤ (compRootsS G k c).card) :
    2 * (compRootsS G (k + 2) c).card ≤ (compRootsS G k c).card := by
  classical
  set s := runRounds .S G k false
  set p := s.parent
  set p_conn := connectStep .S s
  set s₁ := runRounds .S G (k + 1) false
  set p₁ := s₁.parent
  set R := compRootsS G k c
  have hp_min : IsMinLabeling p := isMinLabeling_runRounds .S G k false
  have hp_flat : isFlat p := isFlat_runRounds_S G k
  have hp_flat' : ∀ v, p (p v) = p v := isFlat_iff.mp hp_flat
  have hs_edges : s.edges = G.edgeFinset :=
    runRounds_edges_of_not_usesAlter .S usesAlter_S G k false
  have hp_pres : PreservesComponents G s := preservesComponents_runRounds .S G k false
  have hp_conn_min : IsMinLabeling p_conn := isMinLabeling_connectStep .S hp_min
  have hp₁_eq : ∀ v, p₁ v = treeRoot p_conn v := fun v ↦ by
    have hstep : s₁ = roundStep .S false s := runRounds_succ .S k false
    rw [show p₁ = s₁.parent from rfl, hstep, roundStep_parent, shortcutStep_S]
    exact flatten_eq_treeRoot hp_conn_min v
  -- Minimal roots: those `x ∈ R` with no edge connecting `x`'s tree to a smaller-root tree.
  let isMinRoot (x : V) : Prop :=
    ∀ a b : V, s(a, b) ∈ G.edgeFinset → p a = x → p b ≠ x → x < p b
  let M := R.filter (fun x ↦ isMinRoot x)
  -- Step 1: Every non-minimal root in `R \ M` becomes a non-root in round `k + 1`.
  have hnonmin_drop : ∀ z ∈ R \ M, p_conn z < z := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz
    rcases hz with ⟨hzR, hnotM⟩
    have hnotMin : ¬ isMinRoot z := fun hmin ↦ hnotM ⟨hzR, hmin⟩
    simp only [isMinRoot, not_forall, not_lt] at hnotMin
    rcases hnotMin with ⟨a, b, hab, hpa, hpb_ne, hpb_le⟩
    have hpb_lt : p b < z := lt_of_le_of_ne hpb_le hpb_ne
    have hrz : p z = z := isRoot_iff.mp (mem_compRootsS.mp hzR).1
    have hmsg : p b ∈ parentConnectMsgs s.edges p z := by
      rw [hs_edges, mem_parentConnectMsgs]
      exact ⟨hpb_lt.le, a, b, hab, by rw [hpa, Sym2.eq_swap]⟩
    have hle : p_conn z ≤ p b := by
      rw [show p_conn = connectStep .S s from rfl, connectStep_S,
        rootUpdateParents_of_root _ _ hrz]
      exact updateParents_le_of_mem _ _ hmsg
    exact hle.trans_lt hpb_lt
  have hsubM : compRootsS G (k + 1) c ⊆ M := by
    intro v hv
    have hvR : v ∈ R := compRootsS_anti (Nat.le_succ k) c hv
    by_contra hnotM
    have hlt := hnonmin_drop v (Finset.mem_sdiff.mpr ⟨hvR, hnotM⟩)
    have hr1 : p₁ v = v := isRoot_iff.mp (mem_compRootsS.mp hv).1
    have hle1 : p₁ v ≤ p_conn v := by
      rw [hp₁_eq v, ← treeRoot_parent hp_conn_min v]
      exact treeRoot_le hp_conn_min (p_conn v)
    rw [hr1] at hle1
    exact not_lt_of_ge hle1 hlt
  -- Step 2: Every minimal root stays a root after round `k + 1`!
  have hmin_stays : ∀ x ∈ M, p_conn x = x ∧ p₁ x = x := by
    intro x hx
    have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
    have hxmin : isMinRoot x := (Finset.mem_filter.mp hx).2
    have hrx : p x = x := isRoot_iff.mp (mem_compRootsS.mp hxR).1
    have hcx : p_conn x = x := by
      apply le_antisymm (connectStep_le .S s x |>.trans hrx.le)
      rw [connectStep_S, rootUpdateParents_of_root _ _ hrx, le_updateParents_iff]
      refine ⟨hrx.ge, fun w hw ↦ ?_⟩
      rw [hs_edges, mem_parentConnectMsgs] at hw
      rcases hw with ⟨hwx, a, b, hab, hmap⟩
      by_cases heq : w = x
      · exact heq.ge
      · rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change p a = w at h1; change p b = x at h2
          have hlt := hxmin b a (by rwa [Sym2.eq_swap]) h2 (by rw [h1]; exact heq)
          rw [h1] at hlt; exact hlt.le
        · change p a = x at h1; change p b = w at h2
          have hlt := hxmin a b hab h1 (by rw [h2]; exact heq)
          rw [h2] at hlt; exact hlt.le
    refine ⟨hcx, ?_⟩
    rw [hp₁_eq x, treeRoot_of_isRoot hp_conn_min hcx]
  -- Case 1: `2 * M.card ≤ R.card`.
  by_cases hMsmall : 2 * M.card ≤ R.card
  · have hsub2 : compRootsS G (k + 2) c ⊆ M :=
      (compRootsS_anti (Nat.le_succ (k + 1)) c).trans hsubM
    have hcard := Finset.card_le_card hsub2
    omega
  -- Case 2: `R.card < 2 * M.card`. Split `M` into `M₁` (those getting a new child from `R \ M`)
  -- and `M₂ = M \ M₁`.
  let M₁ := M.filter (fun x ↦ ∃ z ∈ R \ M, p_conn z = x)
  -- `M₁.card ≤ (R \ M).card` by injecting each `x ∈ M₁` to its witness `z ∈ R \ M`.
  have hM₁_le : M₁.card ≤ (R \ M).card := by
    let f : V → V := fun x ↦ if hx : ∃ z ∈ R \ M, p_conn z = x then hx.choose else x
    have hf_maps' : ∀ x ∈ M₁, f x ∈ R \ M := by
      intro x hx
      have hex : ∃ z ∈ R \ M, p_conn z = x := (Finset.mem_filter.mp hx).2
      change (if hx' : ∃ z ∈ R \ M, p_conn z = x then hx'.choose else x) ∈ R \ M
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec.1
    have hf_inj : Set.InjOn f (M₁ : Set V) := by
      intro x hx y hy hxy
      have hex : ∃ z ∈ R \ M, p_conn z = x := (Finset.mem_filter.mp hx).2
      have hey : ∃ z ∈ R \ M, p_conn z = y := (Finset.mem_filter.mp hy).2
      change (if hx' : ∃ z ∈ R \ M, p_conn z = x then hx'.choose else x) =
        (if hy' : ∃ z ∈ R \ M, p_conn z = y then hy'.choose else y) at hxy
      rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hey)] at hxy
      rw [← hex.choose_spec.2, hxy, hey.choose_spec.2]
    exact Finset.card_le_card_of_injOn f (fun x hx ↦ hf_maps' x hx) hf_inj
  -- Every `x ∈ M \ M₁` becomes a non-root in round `k + 2`!
  have hM₂_drop : compRootsS G (k + 2) c ⊆ M₁ := by
    intro x hx2
    have hxM : x ∈ M := hsubM (compRootsS_anti (Nat.le_succ (k + 1)) c hx2)
    by_contra hnotM₁
    have hxR : x ∈ R := (Finset.mem_filter.mp hxM).1
    have hxmin : isMinRoot x := (Finset.mem_filter.mp hxM).2
    have hrx : p x = x := isRoot_iff.mp (mem_compRootsS.mp hxR).1
    have hcx : p_conn x = x := (hmin_stays x hxM).1
    have hr1x : p₁ x = x := (hmin_stays x hxM).2
    -- Since `|R| ≥ 2`, pick another root `r' ∈ R` with `r' ≠ x`.
    have hex_other : ∃ r' ∈ R, r' ≠ x := by
      have hne_sdiff : (R.erase x).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := Finset.card_erase_of_mem hxR
        rw [hemp, Finset.card_empty] at hc
        omega
      rcases hne_sdiff with ⟨r', hr'⟩
      exact ⟨r', Finset.mem_of_mem_erase hr', Finset.ne_of_mem_erase hr'⟩
    rcases hex_other with ⟨r', hr'R, hr'ne⟩
    have hreach_xr' : G.Reachable x r' :=
      (mem_compRootsS.mp hxR).2.symm.trans (mem_compRootsS.mp hr'R).2
    -- Find an edge `s(a, b)` crossing out of `x`'s tree (`p a = x`, `p b ≠ x`).
    have hcross : ∃ a b : V, s(a, b) ∈ G.edgeFinset ∧ p a = x ∧ p b ≠ x := by
      have hrr' : p r' = r' := isRoot_iff.mp (mem_compRootsS.mp hr'R).1
      rcases hreach_xr' with ⟨w⟩
      have hwalk : ∀ {u v : V} (q : G.Walk u v), p u = x → p v ≠ x →
          ∃ a b : V, s(a, b) ∈ G.edgeFinset ∧ p a = x ∧ p b ≠ x := by
        intro u v q
        induction q with
        | nil => intro hu hv; exact (hv hu).elim
        | @cons u₁ u₂ v hadj _ ih =>
          intro hu₁ hv
          by_cases hu₂ : p u₂ = x
          · exact ih hu₂ hv
          · exact ⟨u₁, u₂, SimpleGraph.mem_edgeFinset.mpr hadj, hu₁, hu₂⟩
      exact hwalk w hrx (by rw [hrr']; exact hr'ne)
    rcases hcross with ⟨a, b, hab, hpa, hpb_ne⟩
    set y := p b
    have hxy : x < y := hxmin a b hab hpa hpb_ne
    have hyR : y ∈ R := by
      rw [mem_compRootsS]
      refine ⟨isRoot_iff.mpr (hp_flat' b), ?_⟩
      have hxa : G.Reachable x a := by
        have ha : G.Reachable a (p a) := hp_pres.parent_reachable a
        rw [hpa] at ha
        exact ha.symm
      have hab_r : G.Reachable a b := (SimpleGraph.mem_edgeFinset.mp hab).reachable
      exact (mem_compRootsS.mp hxR).2.trans (hxa.trans (hab_r.trans (hp_pres.parent_reachable b)))
    have hy_not_M : y ∉ M := by
      intro hyM
      have hymin := (Finset.mem_filter.mp hyM).2
      have hyx := hymin b a (by rwa [Sym2.eq_swap]) rfl (by rw [hpa]; exact hxy.ne)
      rw [hpa] at hyx
      exact not_lt_of_gt hxy hyx
    have hy_sdiff : y ∈ R \ M := Finset.mem_sdiff.mpr ⟨hyR, hy_not_M⟩
    -- In round `k + 1`, `y` receives `x` via edge `s(a, b)`, so `p_conn y ≤ x`.
    have hry : p y = y := hp_flat' b
    have hpy_le_x : p_conn y ≤ x := by
      rw [show p_conn = connectStep .S s from rfl, connectStep_S,
        rootUpdateParents_of_root _ _ hry]
      refine updateParents_le_of_mem _ _ ?_
      rw [hs_edges, mem_parentConnectMsgs]
      exact ⟨hxy.le, a, b, hab, by rw [show s.parent = p from rfl, hpa]⟩
    -- Since `x ∉ M₁`, `p_conn y ≠ x`, hence `p_conn y < x`!
    have hpy_lt_x : p_conn y < x := by
      refine lt_of_le_of_ne hpy_le_x fun heq ↦ hnotM₁ ?_
      exact Finset.mem_filter.mpr ⟨hxM, y, hy_sdiff, heq⟩
    -- After flattening in round `k + 1`: `p₁ a = x` and `p₁ b < x`!
    have hp₁a : p₁ a = x := by
      rw [hp₁_eq a]
      by_cases hra : p a = a
      · have hax : a = x := hra.symm.trans hpa
        rw [hax, treeRoot_of_isRoot hp_conn_min hcx]
      · have hca : p_conn a = x := by
          rw [show p_conn = connectStep .S s from rfl, connectStep_S,
            rootUpdateParents_eq_of_not_root _ _ hra, hpa]
        rw [← treeRoot_parent hp_conn_min a, hca, treeRoot_of_isRoot hp_conn_min hcx]
    have hp₁b : p₁ b < x := by
      rw [hp₁_eq b]
      by_cases hrb : p b = b
      · have hby : b = y := hrb.symm
        rw [hby, ← treeRoot_parent hp_conn_min y]
        exact (treeRoot_le hp_conn_min (p_conn y)).trans_lt hpy_lt_x
      · have hcb : p_conn b = y := by
          rw [show p_conn = connectStep .S s from rfl, connectStep_S,
            rootUpdateParents_eq_of_not_root _ _ hrb]
        rw [← treeRoot_parent hp_conn_min b, hcb, ← treeRoot_parent hp_conn_min y]
        exact (treeRoot_le hp_conn_min (p_conn y)).trans_lt hpy_lt_x
    -- In round `k + 2`, edge `s(a, b)` sends `p₁ b < x` to `p₁ a = x`, making `x` a non-root!
    have hs₁_edges : s₁.edges = G.edgeFinset :=
      runRounds_edges_of_not_usesAlter .S usesAlter_S G (k + 1) false
    have hconn2 : connectStep .S s₁ x ≤ p₁ b := by
      rw [connectStep_S, rootUpdateParents_of_root _ _ hr1x]
      refine updateParents_le_of_mem _ _ ?_
      rw [hs₁_edges, mem_parentConnectMsgs]
      exact ⟨hp₁b.le, a, b, hab, by rw [show s₁.parent = p₁ from rfl, hp₁a, Sym2.eq_swap]⟩
    have hp₂_le : (runRounds .S G (k + 2) false).parent x ≤ p₁ b := by
      rw [show k + 2 = (k + 1) + 1 by rfl, runRounds_succ, roundStep_parent]
      exact (shortcutStep_le .S (isMinLabeling_connectStep .S
        (isMinLabeling_runRounds .S G (k + 1) false)) x).trans hconn2
    have hr2x := isRoot_iff.mp (mem_compRootsS.mp hx2).1
    rw [hr2x] at hp₂_le
    exact not_lt_of_ge hp₂_le hp₁b
  have hcard2 : (compRootsS G (k + 2) c).card ≤ M₁.card := Finset.card_le_card hM₂_drop
  have hsdiff_card : (R \ M).card = R.card - M.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  omega

/-- After `2 * t` rounds of Algorithm `S`, every connected component has at most
`max 1 (n / 2 ^ t)` roots (in fact `(compRootsS G (2 * t) c).card * 2 ^ t ≤ n` whenever
`2 ≤ (compRootsS G (2 * t) c).card`). -/
lemma card_compRootsS_two_mul_le (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (t : ℕ) :
    (compRootsS G (2 * t) c).card ≤ 1 ∨
      2 ^ t * (compRootsS G (2 * t) c).card ≤ (compRootsS G 0 c).card := by
  induction t with
  | zero =>
    exact Or.inr (by simp)
  | succ t ih =>
    rcases ih with hle1 | hpow
    · left
      exact (Finset.card_le_card (compRootsS_anti (by omega : 2 * t ≤ 2 * (t + 1)) c)).trans hle1
    · by_cases hge2 : 2 ≤ (compRootsS G (2 * t) c).card
      · right
        have hhalve := two_rounds_halve_compRootsS G (2 * t) c hge2
        have heq : 2 * (t + 1) = 2 * t + 2 := by ring
        rw [heq, pow_succ]
        nlinarith
      · left
        have h1 : (compRootsS G (2 * t) c).card ≤ 1 := by omega
        exact (Finset.card_le_card (compRootsS_anti (by omega : 2 * t ≤ 2 * (t + 1)) c)).trans h1

/-- **Theorem 5, outer-round bound:** Algorithm `S` (and hence `SA`)
terminates in at most `2 * Nat.clog 2 n + 1` outer rounds. -/
theorem totalRounds_S_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalRounds .S G ≤ 2 * Nat.clog 2 (Fintype.card V) + 1 := by
  set t := Nat.clog 2 (Fintype.card V)
  refine totalRounds_le_of_eq .S G false ?_
  refine runRounds_parent_eq_of_eq_min .S G (2 * t) false fun u v huv ↦ ?_
  have hp_min := isMinLabeling_runRounds .S G (2 * t) false
  have hp_flat := isFlat_iff.mp (isFlat_runRounds_S G (2 * t))
  have hp_pres := preservesComponents_runRounds .S G (2 * t) false
  have hu_mem : (runRounds .S G (2 * t) false).parent u ∈ compRootsS G (2 * t) u :=
    mem_compRootsS.mpr ⟨isRoot_iff.mpr (hp_flat u), hp_pres.parent_reachable u⟩
  have hv_mem : (runRounds .S G (2 * t) false).parent v ∈ compRootsS G (2 * t) u :=
    mem_compRootsS.mpr ⟨isRoot_iff.mpr (hp_flat v), huv.trans (hp_pres.parent_reachable v)⟩
  have hcard1 : (compRootsS G (2 * t) u).card ≤ 1 := by
    rcases card_compRootsS_two_mul_le G u t with h1 | hpow
    · exact h1
    · have h0_le : (compRootsS G 0 u).card ≤ Fintype.card V := Finset.card_le_univ _
      have h2t : Fintype.card V ≤ 2 ^ t :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl
      have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
      by_contra hgt
      have hge2 : 2 ≤ (compRootsS G (2 * t) u).card := by omega
      have h2le : 2 ^ t * 2 ≤ 2 ^ t * (compRootsS G (2 * t) u).card :=
        Nat.mul_le_mul_left _ hge2
      have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
  have heq : (runRounds .S G (2 * t) false).parent u = (runRounds .S G (2 * t) false).parent v :=
    Finset.card_le_one.mp hcard1 _ hu_mem _ hv_mem
  rw [heq]
  exact hp_min.le v

/-- **Theorem 5, step bound for Algorithm `S`:** Algorithm `S` takes
at most `(2 * ⌈lg n⌉ + 1) * (⌈lg n⌉ + 3) = O(lg² n)` concurrent steps. -/
theorem upper_bound_S (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalStepsS G ≤
      (2 * Nat.clog 2 (Fintype.card V) + 1) * (Nat.clog 2 (Fintype.card V) + 3) := by
  unfold totalStepsS
  calc ∑ r ∈ Finset.range (totalRounds .S G), (roundShortcutSteps .S G r + 2)
      ≤ ∑ _r ∈ Finset.range (totalRounds .S G), (Nat.clog 2 (Fintype.card V) + 3) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hstep := shortcutStepsToFlat_le_clog
          (isMinLabeling_connectStep .S (isMinLabeling_runRounds .S G r false))
        unfold roundShortcutSteps
        omega
    _ = totalRounds .S G * (Nat.clog 2 (Fintype.card V) + 3) := by
        simp
    _ ≤ (2 * Nat.clog 2 (Fintype.card V) + 1) * (Nat.clog 2 (Fintype.card V) + 3) :=
        Nat.mul_le_mul_right _ (totalRounds_S_le G)

/-- **Theorem 5, step bound for Algorithm `SA`:** Algorithm `SA` takes
at most `(2 * ⌈lg n⌉ + 1) * (⌈lg n⌉ + 4) = O(lg² n)` concurrent steps. -/
theorem upper_bound_SA (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalStepsSA G ≤
      (2 * Nat.clog 2 (Fintype.card V) + 1) * (Nat.clog 2 (Fintype.card V) + 4) := by
  unfold totalStepsSA
  rw [← totalRounds_S_eq_SA G]
  calc ∑ r ∈ Finset.range (totalRounds .S G), (roundShortcutSteps .SA G r + 3)
      ≤ ∑ _r ∈ Finset.range (totalRounds .S G), (Nat.clog 2 (Fintype.card V) + 4) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [← roundShortcutSteps_S_eq_SA G r]
        have hstep := shortcutStepsToFlat_le_clog
          (isMinLabeling_connectStep .S (isMinLabeling_runRounds .S G r false))
        unfold roundShortcutSteps
        omega
    _ = totalRounds .S G * (Nat.clog 2 (Fintype.card V) + 4) := by simp
    _ ≤ (2 * Nat.clog 2 (Fintype.card V) + 1) * (Nat.clog 2 (Fintype.card V) + 4) :=
        Nat.mul_le_mul_right _ (totalRounds_S_le G)

end UpperBound

/-! ### Section 3.7: Tight `Ω(lg² n)` Lower Bound Construction for `SA` (and `S`) -/

section LowerBoundSA

/-- Undirected path graph `0 - 1 - ... - (m - 1)` on `Fin m`. -/
def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

instance instDecidableRelPathGraph (m : ℕ) : DecidableRel (pathGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

lemma pathGraph_adj_iff {m : ℕ} {u v : Fin m} :
    (pathGraph m).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
  Iff.rfl

/-- Generator graph `g(G)` on `Fin (2 * m)` (Section 3, lines 341–346):
for each `i < m`, add an edge `(i, i + m)`, and for each edge `(i, j)` of `G`, add
`(i + m, j + m)`. -/
def genGraph {m : ℕ} (G : SimpleGraph (Fin m)) : SimpleGraph (Fin (2 * m)) where
  Adj u v :=
    (u.val < m ∧ v.val = u.val + m) ∨
    (v.val < m ∧ u.val = v.val + m) ∨
    (∃ (hu : m ≤ u.val) (hv : m ≤ v.val),
      G.Adj ⟨u.val - m, by omega⟩ ⟨v.val - m, by omega⟩)
  symm := ⟨fun u v h ↦ by
    rcases h with h1 | h2 | ⟨hu, hv, hadj⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨hv, hu, hadj.symm⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hu, _, hadj⟩
    · omega
    · omega
    · exact G.loopless.irrefl _ hadj⟩

lemma genGraph_adj_iff {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin (2 * m)} :
    (genGraph G).Adj u v ↔
      (u.val < m ∧ v.val = u.val + m) ∨
      (v.val < m ∧ u.val = v.val + m) ∨
      (∃ (hu : m ≤ u.val) (hv : m ≤ v.val),
        G.Adj ⟨u.val - m, by omega⟩ ⟨v.val - m, by omega⟩) :=
  Iff.rfl

instance instDecidableRelGenGraph {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    DecidableRel (genGraph G).Adj :=
  fun _ _ ↦ decidable_of_iff' _ genGraph_adj_iff

/-- Embedding of `Fin m` into the lower half `{0, ..., m - 1}` of `Fin (2 * m)`. -/
def lowerEmb {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨i.val, by omega⟩

/-- Embedding of `Fin m` into the upper half `{m, ..., 2 * m - 1}` of `Fin (2 * m)`. -/
def upperEmb {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨i.val + m, by omega⟩

lemma lowerEmb_val {m : ℕ} (i : Fin m) : (lowerEmb i).val = i.val := by rfl

lemma upperEmb_val {m : ℕ} (i : Fin m) : (upperEmb i).val = i.val + m := by rfl

/-- Key one-round reduction for `SA` on `g(G)` (Section 3, lines 348–352):
after 1 round of `SA` on `g(G)`, every lower vertex `i` stays a root, every upper vertex
`i + m` has parent `i`, and the current non-loop edges are precisely the image of `G`'s edges
under `lowerEmb`. -/
lemma runRounds_SA_one_genGraph {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    (∀ i : Fin m, (runRounds .SA (genGraph G) 1 false).parent (lowerEmb i) = lowerEmb i) ∧
    (∀ i : Fin m, (runRounds .SA (genGraph G) 1 false).parent (upperEmb i) = lowerEmb i) ∧
    (runRounds .SA (genGraph G) 1 false).edges = G.edgeFinset.image (Sym2.map lowerEmb) := by
  set gG := genGraph G
  have hconn_lo : ∀ i : Fin m,
      connectStep .SA (initState gG) (lowerEmb i) = lowerEmb i := by
    intro i
    apply le_antisymm
    · have hle := connectStep_le .SA (initState gG) (lowerEmb i)
      rwa [initState_parent] at hle
    · rw [connectStep_SA, initState_parent, initState_edges,
        rootUpdateParents_of_root _ _ rfl, le_updateParents_iff]
      refine ⟨le_rfl, fun w hw ↦ ?_⟩
      rcases mem_connectMsgs.mp hw with ⟨hwle, he⟩
      have hadj : gG.Adj w (lowerEmb i) := SimpleGraph.mem_edgeFinset.mp he
      rw [genGraph_adj_iff] at hadj
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, hv, _⟩
      · rw [lowerEmb_val] at h2; omega
      · rw [lowerEmb_val] at h2; simp only [Fin.le_def, lowerEmb_val] at hwle ⊢; omega
      · rw [lowerEmb_val] at hv; omega
  have hconn_hi : ∀ i : Fin m,
      connectStep .SA (initState gG) (upperEmb i) = lowerEmb i := by
    intro i
    apply le_antisymm
    · rw [connectStep_SA, initState_parent, initState_edges,
        rootUpdateParents_of_root _ _ rfl]
      refine updateParents_le_of_mem _ _ ?_
      rw [mem_connectMsgs]
      refine ⟨by simp [lowerEmb_val, upperEmb_val, Fin.le_def], SimpleGraph.mem_edgeFinset.mpr ?_⟩
      rw [SimpleGraph.mem_edgeSet, genGraph_adj_iff]
      exact Or.inl ⟨i.isLt, by rw [lowerEmb_val, upperEmb_val]⟩
    · rw [connectStep_SA, initState_parent, initState_edges,
        rootUpdateParents_of_root _ _ rfl, le_updateParents_iff]
      refine ⟨by simp [lowerEmb_val, upperEmb_val, Fin.le_def], fun w hw ↦ ?_⟩
      rcases mem_connectMsgs.mp hw with ⟨_, he⟩
      have hadj : gG.Adj w (upperEmb i) := SimpleGraph.mem_edgeFinset.mp he
      rw [genGraph_adj_iff] at hadj
      rcases hadj with ⟨hwlt, h2⟩ | ⟨h1, _⟩ | ⟨hwge, _, _⟩
      · rw [upperEmb_val] at h2; simp only [lowerEmb_val, Fin.le_def]; omega
      · rw [upperEmb_val] at h1; omega
      · simp only [lowerEmb_val, Fin.le_def]; omega
  have hp_conn_min : IsMinLabeling (connectStep .SA (initState gG)) :=
    isMinLabeling_connectStep .SA (by rw [initState_parent]; exact isMinLabeling_id)
  have hflat : isFlat (connectStep .SA (initState gG)) := by
    rw [isFlat_iff]
    intro v
    by_cases hv : v.val < m
    · have hv_eq : v = lowerEmb ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv_eq, hconn_lo, hconn_lo]
    · have hv_eq : v = upperEmb ⟨v.val - m, by omega⟩ :=
        Fin.ext (by rw [upperEmb_val]; dsimp only; omega)
      rw [hv_eq, hconn_hi, hconn_lo]
  have hp1_eq : (runRounds .SA gG 1 false).parent = connectStep .SA (initState gG) := by
    rw [runRounds_succ .SA 0 false, runRounds_zero, roundStep_parent, shortcutStep_SA]
    funext v
    rw [flatten_eq_treeRoot hp_conn_min v,
      ← (isFlat_iff_parent_eq_treeRoot hp_conn_min).mp hflat v]
  refine ⟨fun i ↦ by rw [hp1_eq, hconn_lo], fun i ↦ by rw [hp1_eq, hconn_hi], ?_⟩
  rw [runRounds_succ .SA 0 false, runRounds_zero, roundStep_edges, alterStep_SA, initState_edges]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hp1' : (roundStep .SA false (initState gG)).parent = connectStep .SA (initState gG) := by
    simpa [runRounds_succ .SA 0 false, runRounds_zero] using hp1_eq
  rw [hp1']
  ext e
  simp only [mem_alterEdges, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he', rfl⟩, hnd⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj : gG.Adj u v := SimpleGraph.mem_edgeFinset.mp he'
      rw [genGraph_adj_iff] at hadj
      rcases hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv, hadjG⟩
      · set ju : Fin m := ⟨u.val, hu⟩
        have hu' : u = lowerEmb ju := Fin.ext rfl
        have hv' : v = upperEmb ju := Fin.ext (by rw [upperEmb_val]; exact hv)
        rw [hu', hv', Sym2.map_mk, hconn_lo, hconn_hi] at hnd
        exact (hnd (Sym2.mk_isDiag_iff.mpr rfl)).elim
      · set jv : Fin m := ⟨v.val, hv⟩
        have hv' : v = lowerEmb jv := Fin.ext rfl
        have hu' : u = upperEmb jv := Fin.ext (by rw [upperEmb_val]; exact hu)
        rw [hu', hv', Sym2.map_mk, hconn_hi, hconn_lo] at hnd
        exact (hnd (Sym2.mk_isDiag_iff.mpr rfl)).elim
      · set ju : Fin m := ⟨u.val - m, by omega⟩
        set jv : Fin m := ⟨v.val - m, by omega⟩
        have hu' : u = upperEmb ju := Fin.ext (by rw [upperEmb_val]; dsimp only [ju]; omega)
        have hv' : v = upperEmb jv := Fin.ext (by rw [upperEmb_val]; dsimp only [jv]; omega)
        refine ⟨s(ju, jv), SimpleGraph.mem_edgeFinset.mpr hadjG, ?_⟩
        rw [hu', hv', Sym2.map_mk, Sym2.map_mk, hconn_hi, hconn_hi]
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ i j =>
      have hadjG : G.Adj i j := SimpleGraph.mem_edgeFinset.mp he'
      refine ⟨⟨s(upperEmb i, upperEmb j), SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩, ?_⟩
      · rw [SimpleGraph.mem_edgeSet, genGraph_adj_iff]
        right; right
        refine ⟨by rw [upperEmb_val]; omega, by rw [upperEmb_val]; omega, ?_⟩
        have hi : (⟨(upperEmb i).val - m, by omega⟩ : Fin m) = i := by
          ext; simp [upperEmb_val]
        have hj : (⟨(upperEmb j).val - m, by omega⟩ : Fin m) = j := by
          ext; simp [upperEmb_val]
        simpa [hi, hj] using hadjG
      · rw [Sym2.map_mk, Sym2.map_mk, hconn_hi, hconn_hi]
      · rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        intro heq
        have hval := congrArg Fin.val heq
        rw [lowerEmb_val, lowerEmb_val] at hval
        exact G.loopless.irrefl i ((Fin.ext hval) ▸ hadjG)

/-- If an algorithm state `s` on `Fin (2 * m)` has all edges supported in the lower half
`lowerEmb`, every lower vertex `i` agrees with a state `t` on `Fin m`, and every upper vertex
is a non-root, then one round of `SA` preserves this correspondence! -/
private lemma roundStep_SA_lower_simulation {m : ℕ}
    {s : AlgState (Fin (2 * m))} {t : AlgState (Fin m)}
    (hp_lo : ∀ i : Fin m, s.parent (lowerEmb i) = lowerEmb (t.parent i))
    (hp_hi : ∀ i : Fin m, s.parent (upperEmb i) ≠ upperEmb i)
    (hE : s.edges = t.edges.image (Sym2.map lowerEmb))
    (ht_min : IsMinLabeling t.parent) (hs_min : IsMinLabeling s.parent) :
    (∀ i : Fin m, connectStep .SA s (lowerEmb i) = lowerEmb (connectStep .SA t i)) ∧
    (∀ i : Fin m, (roundStep .SA false s).parent (lowerEmb i) =
      lowerEmb ((roundStep .SA false t).parent i)) ∧
    (∀ i : Fin m, (roundStep .SA false s).parent (upperEmb i) ≠ upperEmb i) ∧
    (roundStep .SA false s).edges =
      (roundStep .SA false t).edges.image (Sym2.map lowerEmb) := by
  have hlo_inj : Function.Injective (lowerEmb (m := m)) := fun i j h ↦ by
    have hval := congrArg Fin.val h
    rw [lowerEmb_val, lowerEmb_val] at hval
    exact Fin.ext hval
  have hlo_le : ∀ i j : Fin m, lowerEmb i ≤ lowerEmb j ↔ i ≤ j := fun _ _ ↦ Iff.rfl
  have hconn_lo : ∀ i : Fin m,
      connectStep .SA s (lowerEmb i) = lowerEmb (connectStep .SA t i) := by
    intro i
    by_cases hri : t.parent i = i
    · have hrsi : s.parent (lowerEmb i) = lowerEmb i := by rw [hp_lo i, hri]
      rw [connectStep_SA, connectStep_SA,
        rootUpdateParents_of_root _ _ hrsi, rootUpdateParents_of_root _ _ hri]
      apply le_antisymm
      · rcases updateParents_mem t.parent (connectMsgs t.edges) i with h | h
        · rw [h, hri]
          exact (updateParents_le_self s.parent (connectMsgs s.edges) (lowerEmb i)).trans hrsi.le
        · rcases mem_connectMsgs.mp h with ⟨hle, he⟩
          refine updateParents_le_of_mem _ _ ?_
          rw [mem_connectMsgs, hE]
          exact ⟨(hlo_le _ _).mpr hle, Finset.mem_image.mpr ⟨_, he, rfl⟩⟩
      · rw [le_updateParents_iff]
        refine ⟨by
            calc lowerEmb (updateParents t.parent (connectMsgs t.edges) i)
                ≤ lowerEmb (t.parent i) :=
                  (hlo_le _ _).mpr (updateParents_le_self t.parent (connectMsgs t.edges) i)
              _ = s.parent (lowerEmb i) := by rw [hri, hrsi],
          fun w hw ↦ ?_⟩
        rcases mem_connectMsgs.mp hw with ⟨hle, he⟩
        rw [hE] at he
        rcases Finset.mem_image.mp he with ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hbi : b = i := hlo_inj h2
            subst hbi; rw [← h1]
            have hal : a ≤ b := (hlo_le _ _).mp (h1 ▸ hle)
            exact (hlo_le _ _).mpr
              (updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hal, he'⟩))
          · have hai : a = i := hlo_inj h1
            subst hai; rw [← h2]
            have hbl : b ≤ a := (hlo_le _ _).mp (h2 ▸ hle)
            exact (hlo_le _ _).mpr
              (updateParents_le_of_mem _ _
                (mem_connectMsgs.mpr ⟨hbl, by rwa [Sym2.eq_swap]⟩))
    · have hrsi : s.parent (lowerEmb i) ≠ lowerEmb i := by
        rw [hp_lo i]; exact fun h ↦ hri (hlo_inj h)
      rw [connectStep_SA, connectStep_SA,
        rootUpdateParents_eq_of_not_root _ _ hrsi,
        rootUpdateParents_eq_of_not_root _ _ hri, hp_lo i]
  have hsc_lo : ∀ k (i : Fin m),
      (connectStep .SA s)^[k] (lowerEmb i) = lowerEmb ((connectStep .SA t)^[k] i) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconn_lo]
  have hcs_min := isMinLabeling_connectStep .SA hs_min
  have hct_min := isMinLabeling_connectStep .SA ht_min
  have hp_next_lo : ∀ i : Fin m,
      (roundStep .SA false s).parent (lowerEmb i) =
        lowerEmb ((roundStep .SA false t).parent i) := by
    intro i
    rw [roundStep_parent, roundStep_parent, shortcutStep_SA, shortcutStep_SA]
    rw [flatten_eq_treeRoot hcs_min, flatten_eq_treeRoot hct_min]
    have hlt : treeDepth (connectStep .SA t) i ≤ Fintype.card (Fin m) :=
      (treeDepth_lt_card hct_min i).le
    have hlt2 : treeDepth (connectStep .SA t) i ≤ Fintype.card (Fin (2 * m)) := by
      simp only [Fintype.card_fin] at hlt ⊢; omega
    have hroot_t : (connectStep .SA t)^[Fintype.card (Fin (2 * m))] i =
        treeRoot (connectStep .SA t) i := by
      rw [treeRoot_eq_iterate_treeDepth hct_min i]
      exact iterate_eq_of_ge_treeDepth hct_min hlt2
    rw [treeRoot_eq_iterate_card, hsc_lo, hroot_t]
  have hp_next_hi : ∀ i : Fin m,
      (roundStep .SA false s).parent (upperEmb i) ≠ upperEmb i := by
    intro i hr
    have hr_prev := isRoot_before_of_isRoot_roundStep .SA false hs_min (isRoot_iff.mpr hr)
    exact hp_hi i (isRoot_iff.mp hr_prev)
  have hE_next : (roundStep .SA false s).edges =
      (roundStep .SA false t).edges.image (Sym2.map lowerEmb) := by
    rw [roundStep_edges, roundStep_edges, alterStep_SA, alterStep_SA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hE]
    ext e
    simp only [mem_alterEdges, Finset.mem_image]
    constructor
    · rintro ⟨⟨e₁, ⟨e₂, he₂, rfl⟩, rfl⟩, hnd⟩
      induction e₂ using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.map_mk, hp_next_lo, hp_next_lo] at hnd ⊢
        refine ⟨s((roundStep .SA false t).parent a, (roundStep .SA false t).parent b),
          ⟨⟨s(a, b), he₂, rfl⟩, ?_⟩, rfl⟩
        rw [Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun h ↦ hnd (congrArg lowerEmb h)
    · rintro ⟨e₁, ⟨⟨e₂, he₂, rfl⟩, hnd⟩, rfl⟩
      induction e₂ using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at hnd ⊢
        rw [Sym2.map_mk]
        refine ⟨⟨s(lowerEmb a, lowerEmb b), ⟨s(a, b), he₂, rfl⟩, ?_⟩, ?_⟩
        · rw [Sym2.map_mk, hp_next_lo, hp_next_lo]
        · rw [Sym2.mk_isDiag_iff] at hnd ⊢
          exact fun h ↦ hnd (hlo_inj h)
  exact ⟨hconn_lo, hp_next_lo, hp_next_hi, hE_next⟩

/-- After `r + 1` rounds of `SA` on `g(G)`, the lower half agrees with `SA` on `G` after `r`
rounds! -/
lemma runRounds_SA_succ_genGraph {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : ℕ) :
    (∀ i : Fin m, (runRounds .SA (genGraph G) (r + 1) false).parent (lowerEmb i) =
      lowerEmb ((runRounds .SA G r false).parent i)) ∧
    (∀ i : Fin m, (runRounds .SA (genGraph G) (r + 1) false).parent (upperEmb i) ≠ upperEmb i) ∧
    (runRounds .SA (genGraph G) (r + 1) false).edges =
      (runRounds .SA G r false).edges.image (Sym2.map lowerEmb) ∧
    (∀ i : Fin m, connectStep .SA (runRounds .SA (genGraph G) (r + 1) false) (lowerEmb i) =
      lowerEmb (connectStep .SA (runRounds .SA G r false) i)) := by
  have hbase := runRounds_SA_one_genGraph G
  have hind : ∀ t,
      (∀ i : Fin m, (runRounds .SA (genGraph G) (t + 1) false).parent (lowerEmb i) =
        lowerEmb ((runRounds .SA G t false).parent i)) ∧
      (∀ i : Fin m, (runRounds .SA (genGraph G) (t + 1) false).parent (upperEmb i) ≠ upperEmb i) ∧
      (runRounds .SA (genGraph G) (t + 1) false).edges =
        (runRounds .SA G t false).edges.image (Sym2.map lowerEmb) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i ↦ by rw [runRounds_zero, initState_parent]; exact hbase.1 i, fun i h ↦ ?_,
        by rw [runRounds_zero, initState_edges]; exact hbase.2.2⟩
      rw [hbase.2.1 i] at h
      have hval := congrArg Fin.val h
      rw [lowerEmb_val, upperEmb_val] at hval
      omega
    | succ t ih =>
      rcases ih with ⟨ihlo, ihhi, ihE⟩
      have hsim := roundStep_SA_lower_simulation ihlo ihhi ihE
        (isMinLabeling_runRounds .SA G t false)
        (isMinLabeling_runRounds .SA (genGraph G) (t + 1) false)
      have hsucc1 := runRounds_succ .SA (t + 1) false (G := genGraph G)
      have hsucc2 := runRounds_succ .SA t false (G := G)
      refine ⟨fun i ↦ by rw [hsucc1, hsucc2]; exact hsim.2.1 i,
        fun i ↦ by rw [hsucc1]; exact hsim.2.2.1 i,
        by rw [hsucc1, hsucc2]; exact hsim.2.2.2⟩
  rcases hind r with ⟨hlo, hhi, hE⟩
  have hsim := roundStep_SA_lower_simulation hlo hhi hE
    (isMinLabeling_runRounds .SA G r false) (isMinLabeling_runRounds .SA (genGraph G) (r + 1) false)
  exact ⟨hlo, hhi, hE, hsim.1⟩

/-- Iterated generator `g^r(G)` on `Fin (m * 2 ^ r)`. -/
def genGraphIter : (r : ℕ) → {m : ℕ} → SimpleGraph (Fin m) → SimpleGraph (Fin (m * 2 ^ r))
  | 0, _, G => G.map (Fin.castOrderIso (by simp)).toEmbedding
  | r + 1, m, G =>
    let G' := genGraph (genGraphIter r G)
    G'.map (Fin.castOrderIso (by ring)).toEmbedding

/-- Computable decidable adjacency for `genGraphIter`. -/
@[instance_reducible]
def decidableGenGraphIter :
    (r : ℕ) → {m : ℕ} → (G : SimpleGraph (Fin m)) → [DecidableRel G.Adj] →
      DecidableRel (genGraphIter r G).Adj
  | 0, _, G, _ => by
    intro u v
    unfold genGraphIter
    dsimp [SimpleGraph.map]
    infer_instance
  | r + 1, m, G, _ => by
    have : DecidableRel (genGraphIter r G).Adj := decidableGenGraphIter r G
    intro u v
    unfold genGraphIter
    dsimp [SimpleGraph.map]
    infer_instance

attribute [local instance] decidableGenGraphIter

/-- Transporting `runRounds` along an order isomorphism `e : V ≃o W`. -/
lemma runRounds_orderIso_map {V W : Type*} [Fintype V] [LinearOrder V]
    [Fintype W] [LinearOrder W] (e : V ≃o W)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G.map e.toEmbedding).Adj]
    (k : ℕ) :
    (∀ v : V, (runRounds .SA (G.map e.toEmbedding) k false).parent (e v) =
      e ((runRounds .SA G k false).parent v)) ∧
    (runRounds .SA (G.map e.toEmbedding) k false).edges =
      (runRounds .SA G k false).edges.image (Sym2.map e) ∧
    (∀ v : V, connectStep .SA (runRounds .SA (G.map e.toEmbedding) k false) (e v) =
      e (connectStep .SA (runRounds .SA G k false) v)) := by
  have hstep : ∀ {s : AlgState V} {t : AlgState W},
      (∀ v, t.parent (e v) = e (s.parent v)) →
      t.edges = s.edges.image (Sym2.map e) →
      IsMinLabeling s.parent → IsMinLabeling t.parent →
      (∀ v, connectStep .SA t (e v) = e (connectStep .SA s v)) ∧
      (∀ v, (roundStep .SA false t).parent (e v) = e ((roundStep .SA false s).parent v)) ∧
      (roundStep .SA false t).edges = (roundStep .SA false s).edges.image (Sym2.map e) := by
    intro s t hp hE hs_min ht_min
    have hconn : ∀ v, connectStep .SA t (e v) = e (connectStep .SA s v) := by
      intro v
      by_cases hrv : s.parent v = v
      · have hrt : t.parent (e v) = e v := by rw [hp v, hrv]
        rw [connectStep_SA, connectStep_SA,
          rootUpdateParents_of_root _ _ hrt, rootUpdateParents_of_root _ _ hrv]
        apply le_antisymm
        · rcases updateParents_mem s.parent (connectMsgs s.edges) v with h | h
          · rw [h, hrv]
            exact (updateParents_le_self t.parent (connectMsgs t.edges) (e v)).trans hrt.le
          · rcases mem_connectMsgs.mp h with ⟨hle, he⟩
            refine updateParents_le_of_mem _ _ ?_
            rw [mem_connectMsgs, hE]
            exact ⟨e.monotone hle, Finset.mem_image.mpr ⟨_, he, rfl⟩⟩
        · rw [le_updateParents_iff]
          refine ⟨by
              calc e (updateParents s.parent (connectMsgs s.edges) v)
                  ≤ e (s.parent v) :=
                    e.monotone (updateParents_le_self s.parent (connectMsgs s.edges) v)
                _ = t.parent (e v) := by rw [hrv, hrt],
            fun w hw ↦ ?_⟩
          rcases mem_connectMsgs.mp hw with ⟨hle, he⟩
          rw [hE] at he
          rcases Finset.mem_image.mp he with ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk] at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hbv : b = v := e.injective h2
              subst hbv; rw [← h1]
              have hab : a ≤ b := e.le_iff_le.mp (h1 ▸ hle)
              exact e.monotone (updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hab, he'⟩))
            · have hav : a = v := e.injective h1
              subst hav; rw [← h2]
              have hba : b ≤ a := e.le_iff_le.mp (h2 ▸ hle)
              exact e.monotone (updateParents_le_of_mem _ _
                (mem_connectMsgs.mpr ⟨hba, by rwa [Sym2.eq_swap]⟩))
      · have hrt : t.parent (e v) ≠ e v := by
          rw [hp v]; exact fun h ↦ hrv (e.injective h)
        rw [connectStep_SA, connectStep_SA,
          rootUpdateParents_eq_of_not_root _ _ hrt,
          rootUpdateParents_eq_of_not_root _ _ hrv, hp v]
    have hiter : ∀ j v, (connectStep .SA t)^[j] (e v) = e ((connectStep .SA s)^[j] v) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconn]
    have hcs_min := isMinLabeling_connectStep .SA hs_min
    have hct_min := isMinLabeling_connectStep .SA ht_min
    have hnext : ∀ v, (roundStep .SA false t).parent (e v) =
        e ((roundStep .SA false s).parent v) := by
      intro v
      rw [roundStep_parent, roundStep_parent, shortcutStep_SA, shortcutStep_SA]
      rw [flatten_eq_treeRoot hct_min, flatten_eq_treeRoot hcs_min]
      have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
      rw [treeRoot_eq_iterate_card, treeRoot_eq_iterate_card, hcard, hiter]
    have hEnext : (roundStep .SA false t).edges =
        (roundStep .SA false s).edges.image (Sym2.map e) := by
      rw [roundStep_edges, roundStep_edges, alterStep_SA, alterStep_SA]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hE]
      ext x
      simp only [mem_alterEdges, Finset.mem_image]
      constructor
      · rintro ⟨⟨e₁, ⟨e₂, he₂, rfl⟩, rfl⟩, hnd⟩
        induction e₂ using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.map_mk, hnext, hnext] at hnd ⊢
          refine ⟨s((roundStep .SA false s).parent a, (roundStep .SA false s).parent b),
            ⟨⟨s(a, b), he₂, rfl⟩, ?_⟩, rfl⟩
          rw [Sym2.mk_isDiag_iff] at hnd ⊢
          exact fun h ↦ hnd (congrArg e h)
      · rintro ⟨e₁, ⟨⟨e₂, he₂, rfl⟩, hnd⟩, rfl⟩
        induction e₂ using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hnd ⊢
          rw [Sym2.map_mk]
          refine ⟨⟨s(e a, e b), ⟨s(a, b), he₂, rfl⟩, ?_⟩, ?_⟩
          · rw [Sym2.map_mk, hnext, hnext]
          · rw [Sym2.mk_isDiag_iff] at hnd ⊢
            exact fun h ↦ hnd (e.injective h)
    exact ⟨hconn, hnext, hEnext⟩
  have hind : ∀ j,
      (∀ v, (runRounds .SA (G.map e.toEmbedding) j false).parent (e v) =
        e ((runRounds .SA G j false).parent v)) ∧
      (runRounds .SA (G.map e.toEmbedding) j false).edges =
        (runRounds .SA G j false).edges.image (Sym2.map e) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ ↦ by
        rw [runRounds_zero, runRounds_zero, initState_parent, initState_parent]; rfl, ?_⟩
      ext x
      simp only [runRounds_zero, initState_edges, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      induction x using Sym2.ind with
      | _ w₁ w₂ =>
        constructor
        · intro h
          rcases h with ⟨_, a, b, hab, ha, hb⟩
          change e a = w₁ at ha; change e b = w₂ at hb
          exact ⟨s(a, b), hab, by rw [Sym2.map_mk, ha, hb]⟩
        · rintro ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk] at hmap
            have hab : G.Adj a b := he'
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨fun hEq ↦ hab.ne (e.injective (h1.trans (hEq.trans h2.symm))),
                a, b, hab, h1, h2⟩
            · refine ⟨fun hEq ↦ hab.symm.ne (e.injective (h2.trans (hEq.trans h1.symm))),
                b, a, hab.symm, h2, h1⟩
    | succ j ih =>
      have hs := hstep ih.1 ih.2 (isMinLabeling_runRounds .SA G j false)
        (isMinLabeling_runRounds .SA (G.map e.toEmbedding) j false)
      rw [runRounds_succ .SA j false, runRounds_succ .SA j false]
      exact ⟨hs.2.1, hs.2.2⟩
  have hs := hstep (hind k).1 (hind k).2 (isMinLabeling_runRounds .SA G k false)
    (isMinLabeling_runRounds .SA (G.map e.toEmbedding) k false)
  exact ⟨(hind k).1, (hind k).2, hs.1⟩

/-- Lower-copy embedding `Fin m → Fin (m * 2 ^ r)`. -/
def iterLowerEmb (r : ℕ) {m : ℕ} (i : Fin m) : Fin (m * 2 ^ r) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right m (Nat.two_pow_pos r))⟩

lemma iterLowerEmb_val (r : ℕ) {m : ℕ} (i : Fin m) :
    (iterLowerEmb r i).val = i.val := by
  rfl

/-- After `r` rounds of `SA` on `g^r(G)`, the connect step in round `r` on the lower `m`
vertices matches the initial connect step of `SA` on `G`! -/
lemma connectStep_SA_genGraphIter {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : ℕ) :
    ∀ i : Fin m,
      connectStep .SA (runRounds .SA (genGraphIter r G) r false) (iterLowerEmb r i) =
        iterLowerEmb r (connectStep .SA (initState G) i) := by
  induction r with
  | zero =>
    intro i
    let e : Fin m ≃o Fin (m * 2 ^ 0) := Fin.castOrderIso (by simp)
    have h := (runRounds_orderIso_map e G 0).2.2 i
    have he_eq : ∀ j : Fin m, e j = iterLowerEmb 0 j := fun j ↦ by ext; simp [e, iterLowerEmb]
    have hdec : @runRounds _ _ _ .SA (genGraphIter 0 G) (decidableGenGraphIter 0 G) 0 false =
        @runRounds _ _ _ .SA (G.map e.toEmbedding) _ 0 false := by congr
    rw [hdec, ← he_eq i, ← he_eq (connectStep .SA (initState G) i)]
    simpa only [runRounds_zero .SA false] using h
  | succ r ih =>
    intro i
    let e : Fin (2 * (m * 2 ^ r)) ≃o Fin (m * 2 ^ (r + 1)) := Fin.castOrderIso (by ring)
    have hmap := (runRounds_orderIso_map e (genGraph (genGraphIter r G)) (r + 1)).2.2
      (lowerEmb (iterLowerEmb r i))
    have hgen := (runRounds_SA_succ_genGraph (genGraphIter r G) r).2.2.2 (iterLowerEmb r i)
    have he_lo : ∀ j : Fin m, e (lowerEmb (iterLowerEmb r j)) = iterLowerEmb (r + 1) j := by
      intro j; ext; simp [e, lowerEmb_val, iterLowerEmb]
    rw [he_lo i] at hmap
    have hdec : @runRounds _ _ _ .SA (genGraphIter (r + 1) G)
        (decidableGenGraphIter (r + 1) G) (r + 1) false =
        @runRounds _ _ _ .SA ((genGraph (genGraphIter r G)).map e.toEmbedding) _ (r + 1) false := by
      congr
    rw [hdec, hmap, hgen, ih i, he_lo]

/-- On the path graph `P = pathGraph (2 ^ k + 1)`, the initial connect step of `SA` produces a
chain of depth `2 ^ k` (`p(0) = 0`, `p(i + 1) = i`). -/
lemma treeDepth_connectStep_pathGraph (k : ℕ) :
    treeDepth (connectStep .SA (initState (pathGraph (2 ^ k + 1))))
      (Fin.last (2 ^ k)) = 2 ^ k := by
  set m := 2 ^ k + 1
  set P := pathGraph m
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hp0 : connectStep .SA (initState P) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply le_antisymm
    · have hle := connectStep_le .SA (initState P) ⟨0, by omega⟩
      rwa [initState_parent] at hle
    · exact Fin.zero_le _
  have hpsucc : ∀ j : ℕ, (hj : j + 1 < m) →
      connectStep .SA (initState P) ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := by
    intro j hj
    apply le_antisymm
    · rw [connectStep_SA, initState_parent, initState_edges, rootUpdateParents_of_root _ _ rfl]
      refine updateParents_le_of_mem _ _ ?_
      rw [mem_connectMsgs]
      exact ⟨by simp [Fin.le_def], SimpleGraph.mem_edgeFinset.mpr (Or.inl rfl)⟩
    · rw [connectStep_SA, initState_parent, initState_edges,
        rootUpdateParents_of_root _ _ rfl, le_updateParents_iff]
      refine ⟨by simp [Fin.le_def], fun w hw ↦ ?_⟩
      rcases mem_connectMsgs.mp hw with ⟨hle, he⟩
      have hadj : P.Adj w ⟨j + 1, hj⟩ := SimpleGraph.mem_edgeFinset.mp he
      rw [pathGraph_adj_iff] at hadj
      simp only [Fin.le_def] at hle hadj ⊢
      omega
  have hmin : IsMinLabeling (connectStep .SA (initState P)) :=
    isMinLabeling_connectStep .SA (by rw [initState_parent]; exact isMinLabeling_id)
  have hdepth : ∀ j : ℕ, (hj : j < m) →
      treeDepth (connectStep .SA (initState P)) ⟨j, hj⟩ = j := by
    intro j
    induction j with
    | zero => intro hj; exact treeDepth_of_isRoot hp0
    | succ j ih =>
      intro hj
      have hne : connectStep .SA (initState P) ⟨j + 1, hj⟩ ≠ ⟨j + 1, hj⟩ := by
        rw [hpsucc j hj]
        intro h
        have := congrArg Fin.val h
        dsimp only at this
        omega
      rw [treeDepth_of_ne hmin hne, hpsucc j hj, ih (by omega)]
  exact hdepth (2 ^ k) (by omega)

/-- Vertex type of the `SA` hard instance for parameter `k`: disjoint union of the vertex sets of
`P, g(P), ..., g^{k-1}(P)` where `P = pathGraph (2 ^ k + 1)`, ordered lexicographically. -/
@[ext]
structure SaHardVert (k : ℕ) where
  /-- Component index `r ∈ {0, ..., k - 1}` selecting `g^r(P)`. -/
  comp : Fin k
  /-- Vertex index inside `g^r(P)`. -/
  vert : Fin ((2 ^ k + 1) * 2 ^ comp.val)

/-- Equivalence between `SaHardVert k` and the corresponding sigma type. -/
def saHardVertEquiv (k : ℕ) :
    SaHardVert k ≃ Σ r : Fin k, Fin ((2 ^ k + 1) * 2 ^ r.val) where
  toFun x := ⟨x.comp, x.vert⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance instFintypeSaHardVert (k : ℕ) : Fintype (SaHardVert k) :=
  Fintype.ofEquiv _ (saHardVertEquiv k).symm

/-- Lexicographic linear order on `SaHardVert k` preserving the vertex order within each
component `g^r(P)` (Section 3, line 358). -/
instance instLinearOrderSaHardVert (k : ℕ) : LinearOrder (SaHardVert k) :=
  LinearOrder.lift' (fun x : SaHardVert k ↦ toLex (x.comp, x.vert.val)) (by
    intro ⟨r₁, v₁⟩ ⟨r₂, v₂⟩ h
    have h' := Equiv.injective toLex h
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, hv⟩
    exact SaHardVert.ext rfl (heq_of_eq (Fin.ext hv)))

/-- The hard disjoint-union graph `P ⊔ g(P) ⊔ ... ⊔ g^{k-1}(P)` of Section 3 (lines 357–362). -/
def saHardGraph (k : ℕ) : SimpleGraph (SaHardVert k) where
  Adj u v :=
    ∃ h : u.comp = v.comp, (genGraphIter u.comp.val (pathGraph (2 ^ k + 1))).Adj u.vert (h ▸ v.vert)
  symm := ⟨fun ⟨r₁, v₁⟩ ⟨r₂, v₂⟩ ⟨h, hadj⟩ ↦ by
    dsimp only at h hadj
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun ⟨r, v⟩ ⟨_, hadj⟩ ↦
    (genGraphIter r.val (pathGraph (2 ^ k + 1))).loopless.irrefl v hadj⟩

lemma saHardGraph_adj_iff {k : ℕ} (u v : SaHardVert k) :
    (saHardGraph k).Adj u v ↔
      ∃ h : u.comp = v.comp,
        (genGraphIter u.comp.val (pathGraph (2 ^ k + 1))).Adj u.vert (h ▸ v.vert) := by
  rfl

instance instDecidableRelSaHardGraph (k : ℕ) : DecidableRel (saHardGraph k).Adj :=
  fun ⟨r₁, v₁⟩ ⟨r₂, v₂⟩ ↦
    if h : r₁ = r₂ then
      let _ : Decidable ((genGraphIter r₁.val (pathGraph (2 ^ k + 1))).Adj v₁ (h ▸ v₂)) :=
        decidableGenGraphIter r₁.val (pathGraph (2 ^ k + 1)) v₁ (h ▸ v₂)
      decidable_of_iff _ ⟨fun ha ↦ (saHardGraph_adj_iff _ _).mpr ⟨h, ha⟩,
        fun ha ↦ by rcases (saHardGraph_adj_iff _ _).mp ha with ⟨_, ha'⟩; exact ha'⟩
    else
      isFalse fun ha ↦ h ((saHardGraph_adj_iff _ _).mp ha).1

/-- Exact vertex count of `saHardGraph k`: `n = (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1`. -/
theorem card_saHardVert (k : ℕ) :
    Fintype.card (SaHardVert k) = 2 ^ (2 * k) - 1 := by
  rw [Fintype.card_congr (saHardVertEquiv k), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.mul_sum]
  have hsum : ∑ r : Fin k, 2 ^ r.val = 2 ^ k - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
  rw [hsum]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  rw [hsq]
  have hpos2 : 1 ≤ 2 ^ k * 2 ^ k := Nat.mul_pos hpos hpos
  zify [hpos, hpos2]
  ring

/-- Reachability in `saHardGraph k` stays within the same component index `r : Fin k`. -/
lemma saHardGraph_comp_eq_of_reachable {k : ℕ} {a b : SaHardVert k}
    (h : (saHardGraph k).Reachable a b) : a.comp = b.comp := by
  rcases h with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

/-- Component independence of `SA` on `saHardGraph k`: running `SA` on the disjoint union
operates identically and independently on each component `g^r(P)`. -/
lemma runRounds_SA_saHardGraph_component (k : ℕ) (r : Fin k) (t : ℕ) :
    (∀ v, (runRounds .SA (saHardGraph k) t false).parent ⟨r, v⟩ =
      ⟨r, (runRounds .SA (genGraphIter r.val (pathGraph (2 ^ k + 1))) t false).parent v⟩) ∧
    (∀ u v, s(⟨r, u⟩, ⟨r, v⟩) ∈ (runRounds .SA (saHardGraph k) t false).edges ↔
      s(u, v) ∈ (runRounds .SA (genGraphIter r.val (pathGraph (2 ^ k + 1))) t false).edges) ∧
    (∀ v, connectStep .SA (runRounds .SA (saHardGraph k) t false) ⟨r, v⟩ =
      ⟨r, connectStep .SA
        (runRounds .SA (genGraphIter r.val (pathGraph (2 ^ k + 1))) t false) v⟩) := by
  set Gr := genGraphIter r.val (pathGraph (2 ^ k + 1))
  set H := saHardGraph k
  have hcomp_ord : ∀ u v : Fin ((2 ^ k + 1) * 2 ^ r.val),
      (⟨r, u⟩ : SaHardVert k) ≤ ⟨r, v⟩ ↔ u ≤ v := by
    intro u v
    change toLex (r, u.val) ≤ toLex (r, v.val) ↔ u ≤ v
    rw [Prod.Lex.le_iff]
    simp
  have hpres_all : ∀ j,
      (∀ x, ((runRounds .SA H j false).parent x).comp = x.comp) ∧
      (∀ a b, s(a, b) ∈ (runRounds .SA H j false).edges → a.comp = b.comp) := fun j ↦
    ⟨fun x ↦ (saHardGraph_comp_eq_of_reachable
        ((preservesComponents_runRounds .SA H j false).parent_reachable x)).symm,
     fun a b hab ↦ saHardGraph_comp_eq_of_reachable
        ((preservesComponents_runRounds .SA H j false).edge_reachable hab)⟩
  have hstep : ∀ j,
      (∀ v, (runRounds .SA H j false).parent ⟨r, v⟩ = ⟨r, (runRounds .SA Gr j false).parent v⟩) →
      (∀ u v, s(⟨r, u⟩, ⟨r, v⟩) ∈ (runRounds .SA H j false).edges ↔
        s(u, v) ∈ (runRounds .SA Gr j false).edges) →
      (∀ v, connectStep .SA (runRounds .SA H j false) ⟨r, v⟩ =
        ⟨r, connectStep .SA (runRounds .SA Gr j false) v⟩) ∧
      (∀ v, (runRounds .SA H (j + 1) false).parent ⟨r, v⟩ =
        ⟨r, (runRounds .SA Gr (j + 1) false).parent v⟩) ∧
      (∀ u v, s(⟨r, u⟩, ⟨r, v⟩) ∈ (runRounds .SA H (j + 1) false).edges ↔
        s(u, v) ∈ (runRounds .SA Gr (j + 1) false).edges) := by
    intro j hp hEr
    set sH := runRounds .SA H j false
    set sG := runRounds .SA Gr j false
    have hEsame : ∀ a b, s(a, b) ∈ sH.edges → a.comp = b.comp := (hpres_all j).2
    have hminH := isMinLabeling_runRounds .SA H j false
    have hminG := isMinLabeling_runRounds .SA Gr j false
    have hconn : ∀ v, connectStep .SA sH ⟨r, v⟩ = ⟨r, connectStep .SA sG v⟩ := by
      intro v
      by_cases hrv : sG.parent v = v
      · have hrH : sH.parent ⟨r, v⟩ = ⟨r, v⟩ := by rw [hp v, hrv]
        rw [connectStep_SA, connectStep_SA,
          rootUpdateParents_of_root _ _ hrH, rootUpdateParents_of_root _ _ hrv]
        apply le_antisymm
        · rcases updateParents_mem sG.parent (connectMsgs sG.edges) v with h | h
          · rw [h, hrv]
            exact (updateParents_le_self sH.parent (connectMsgs sH.edges) ⟨r, v⟩).trans hrH.le
          · rcases mem_connectMsgs.mp h with ⟨hle, he⟩
            refine updateParents_le_of_mem _ _ ?_
            rw [mem_connectMsgs]
            exact ⟨(hcomp_ord _ _).mpr hle, (hEr _ _).mpr he⟩
        · rw [le_updateParents_iff]
          refine ⟨by
              calc (⟨r, updateParents sG.parent (connectMsgs sG.edges) v⟩ : SaHardVert k)
                  ≤ ⟨r, sG.parent v⟩ :=
                    (hcomp_ord _ _).mpr (updateParents_le_self sG.parent (connectMsgs sG.edges) v)
                _ = sH.parent ⟨r, v⟩ := by rw [hrv, hrH],
            fun w hw ↦ ?_⟩
          rcases mem_connectMsgs.mp hw with ⟨hle, he⟩
          have hwr : w.comp = r := hEsame w ⟨r, v⟩ he
          rcases w with ⟨rw', wv⟩
          dsimp only at hwr; subst hwr
          have hle' : wv ≤ v := (hcomp_ord _ _).mp hle
          have he' : s(wv, v) ∈ sG.edges := (hEr _ _).mp he
          exact (hcomp_ord _ _).mpr
            (updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hle', he'⟩))
      · have hrH : sH.parent ⟨r, v⟩ ≠ ⟨r, v⟩ := by
          rw [hp v]; intro h; exact hrv (eq_of_heq (SaHardVert.mk.inj h).2)
        rw [connectStep_SA, connectStep_SA,
          rootUpdateParents_eq_of_not_root _ _ hrH,
          rootUpdateParents_eq_of_not_root _ _ hrv, hp v]
    have hiter : ∀ m v, (connectStep .SA sH)^[m] ⟨r, v⟩ = ⟨r, (connectStep .SA sG)^[m] v⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconn]
    have hcsH := isMinLabeling_connectStep .SA hminH
    have hcsG := isMinLabeling_connectStep .SA hminG
    have hcard_le : Fintype.card (Fin ((2 ^ k + 1) * 2 ^ r.val)) ≤ Fintype.card (SaHardVert k) := by
      have hinj : Function.Injective (fun v : Fin ((2 ^ k + 1) * 2 ^ r.val) ↦
          (⟨r, v⟩ : SaHardVert k)) := fun _ _ h ↦ eq_of_heq (SaHardVert.mk.inj h).2
      exact Fintype.card_le_of_injective _ hinj
    have hnext : ∀ v, (runRounds .SA H (j + 1) false).parent ⟨r, v⟩ =
        ⟨r, (runRounds .SA Gr (j + 1) false).parent v⟩ := by
      intro v
      rw [runRounds_succ .SA j false, runRounds_succ .SA j false,
        roundStep_parent, roundStep_parent, shortcutStep_SA, shortcutStep_SA]
      rw [flatten_eq_treeRoot hcsH, flatten_eq_treeRoot hcsG]
      rw [treeRoot_eq_iterate_card, treeRoot_eq_iterate_card, hiter]
      congr 1
      have hd : treeDepth (connectStep .SA sG) v ≤ Fintype.card (Fin ((2 ^ k + 1) * 2 ^ r.val)) :=
        (treeDepth_lt_card hcsG v).le
      rw [iterate_eq_of_ge_treeDepth hcsG (hd.trans hcard_le),
        iterate_eq_of_ge_treeDepth hcsG hd]
    have hEnext : ∀ u v, s(⟨r, u⟩, ⟨r, v⟩) ∈ (runRounds .SA H (j + 1) false).edges ↔
        s(u, v) ∈ (runRounds .SA Gr (j + 1) false).edges := by
      intro u v
      rw [runRounds_succ .SA j false, runRounds_succ .SA j false,
        roundStep_edges, roundStep_edges, alterStep_SA, alterStep_SA]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpH' : (roundStep .SA false sH).parent = (runRounds .SA H (j + 1) false).parent := by
        rw [runRounds_succ .SA j false]
      have hpG' : (roundStep .SA false sG).parent = (runRounds .SA Gr (j + 1) false).parent := by
        rw [runRounds_succ .SA j false]
      rw [hpH', hpG', mem_alterEdges, mem_alterEdges]
      have hdiag : (¬ s((⟨r, u⟩ : SaHardVert k), ⟨r, v⟩).IsDiag) ↔ ¬ s(u, v).IsDiag := by
        simp only [Sym2.mk_isDiag_iff]
        constructor
        · intro h heq; exact h (by rw [heq])
        · intro h heq; exact h (eq_of_heq (SaHardVert.mk.inj heq).2)
      refine and_congr ?_ hdiag
      constructor
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hmap
          have hpa_fst := (hpres_all (j + 1)).1 a
          have hpb_fst := (hpres_all (j + 1)).1 b
          have hab_fst : a.comp = b.comp := hEsame a b he'
          have har : a.comp = r := by
            rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [← hpa_fst, h1]
            · rw [hab_fst, ← hpb_fst, h2]
          rcases a with ⟨ra, av⟩; rcases b with ⟨rb, bv⟩
          dsimp only at har hab_fst
          have hbr : rb = r := hab_fst.symm.trans har
          subst ra; subst rb
          rw [hnext av, hnext bv] at hmap
          refine ⟨s(av, bv), (hEr av bv).mp he', ?_⟩
          rw [Sym2.map_mk]
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [eq_of_heq (SaHardVert.mk.inj h1).2, eq_of_heq (SaHardVert.mk.inj h2).2]
          · rw [eq_of_heq (SaHardVert.mk.inj h1).2, eq_of_heq (SaHardVert.mk.inj h2).2,
              Sym2.eq_swap]
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hmap
          refine ⟨s(⟨r, a⟩, ⟨r, b⟩), (hEr a b).mpr he', ?_⟩
          rw [Sym2.map_mk, hnext a, hnext b]
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
    exact ⟨hconn, hnext, hEnext⟩
  have hind : ∀ j,
      (∀ v, (runRounds .SA H j false).parent ⟨r, v⟩ = ⟨r, (runRounds .SA Gr j false).parent v⟩) ∧
      (∀ u v, s(⟨r, u⟩, ⟨r, v⟩) ∈ (runRounds .SA H j false).edges ↔
        s(u, v) ∈ (runRounds .SA Gr j false).edges) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ ↦ by
        rw [runRounds_zero, runRounds_zero, initState_parent, initState_parent]; rfl,
        fun u v ↦ ?_⟩
      simp only [runRounds_zero, initState_edges, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨h, hadj⟩; exact hadj
      · intro hadj; exact ⟨rfl, hadj⟩
    | succ j ih =>
      have hs := hstep j ih.1 ih.2
      exact ⟨hs.2.1, hs.2.2⟩
  exact ⟨(hind t).1, (hind t).2, (hstep t (hind t).1 (hind t).2).1⟩

/-- Helper: injecting a parent-map subsystem preserves `treeDepth`! -/
private lemma treeDepth_eq_of_emb {V W : Type*} [Fintype V] [LinearOrder V]
    [Fintype W] [LinearOrder W] {pV : V → V} {pW : W → W} {f : V → W}
    (hf : Function.Injective f) (hpV : IsMinLabeling pV) (hpW : IsMinLabeling pW)
    (hcomm : ∀ v, pW (f v) = f (pV v)) (v : V) :
    treeDepth pW (f v) = treeDepth pV v := by
  have hgen : ∀ d (u : V), treeDepth pV u = d → treeDepth pW (f u) = d := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hr : pV u = u := (treeDepth_eq_zero_iff hpV).mp hu
      exact treeDepth_of_isRoot (by rw [hcomm u, hr])
    | succ d ih =>
      intro u hu
      have hne : pV u ≠ u := by
        intro hr; rw [treeDepth_of_isRoot hr] at hu; omega
      have hneW : pW (f u) ≠ f u := by
        rw [hcomm u]; exact fun h ↦ hne (hf h)
      have hpu : treeDepth pV (pV u) = d := by
        rw [treeDepth_of_ne hpV hne] at hu; omega
      rw [treeDepth_of_ne hpW hneW, hcomm u, ih (pV u) hpu]
  exact hgen (treeDepth pV v) v rfl

/-- In every round `r < k`, Algorithm `SA` on `saHardGraph k` executes at least `k + 1` inner
`\textsc{shortcut}` iterations and changes at least one parent! -/
lemma roundShortcutSteps_saHardGraph_ge (k : ℕ) (hk : 1 ≤ k) (r : Fin k) :
    k + 1 ≤ roundShortcutSteps .SA (saHardGraph k) r.val ∧
      (runRounds .SA (saHardGraph k) (r.val + 1) false).parent ≠
        (runRounds .SA (saHardGraph k) r.val false).parent := by
  set H := saHardGraph k
  set P := pathGraph (2 ^ k + 1)
  set Gr := genGraphIter r.val P
  have hcomp := runRounds_SA_saHardGraph_component k r r.val
  have hgen := connectStep_SA_genGraphIter P r.val
  let emb : Fin (2 ^ k + 1) → SaHardVert k := fun i ↦ ⟨r, iterLowerEmb r.val i⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ by
    have h2 : iterLowerEmb r.val i = iterLowerEmb r.val j := eq_of_heq (SaHardVert.mk.inj h).2
    have hval := congrArg Fin.val h2
    rw [iterLowerEmb_val, iterLowerEmb_val] at hval
    exact Fin.ext hval
  set sHr := runRounds .SA H r.val false
  have hcomm : ∀ i : Fin (2 ^ k + 1),
      connectStep .SA sHr (emb i) = emb (connectStep .SA (initState P) i) := fun i ↦ by
    change connectStep .SA sHr ⟨r, iterLowerEmb r.val i⟩ =
      ⟨r, iterLowerEmb r.val (connectStep .SA (initState P) i)⟩
    rw [hcomp.2.2, hgen]
  have hpP : IsMinLabeling (connectStep .SA (initState P)) :=
    isMinLabeling_connectStep .SA (by rw [initState_parent]; exact isMinLabeling_id)
  have hpH := isMinLabeling_connectStep .SA (isMinLabeling_runRounds .SA H r.val false)
  have hdepth_eq : treeDepth (connectStep .SA sHr) (emb (Fin.last (2 ^ k))) = 2 ^ k := by
    rw [treeDepth_eq_of_emb hemb_inj hpP hpH hcomm, treeDepth_connectStep_pathGraph k]
  have hmax_ge : 2 ^ k ≤ maxTreeHeight (connectStep .SA sHr) :=
    hdepth_eq ▸ treeDepth_le_maxTreeHeight _
  have hsteps_ge : k ≤ shortcutStepsToFlat (connectStep .SA sHr) := by
    rw [shortcutStepsToFlat_eq]
    have hclog := Nat.clog_mono_right 2 hmax_ge
    have hclog_pow : Nat.clog 2 (2 ^ k) = k := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr le_rfl
      · by_contra hlt
        have hle : Nat.clog 2 (2 ^ k) ≤ k - 1 := by omega
        have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp hle
        have hlt2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
    omega
  refine ⟨by unfold roundShortcutSteps; exact Nat.succ_le_succ hsteps_ge, ?_⟩
  -- Also prove that round `r` actually changes some parent!
  intro hstable
  have hchar := fixedPoint_characterization .SA H r.val false hstable
  have hconn_eq : connectStep .SA sHr = sHr.parent := by
    funext v
    have h1 : (runRounds .SA H (r.val + 1) false).parent v ≤ connectStep .SA sHr v := by
      rw [runRounds_succ .SA r.val false, roundStep_parent]
      exact shortcutStep_le .SA hpH v
    have h2 := connectStep_le .SA sHr v
    have h3 := congrFun hstable v
    exact le_antisymm h2 (h3 ▸ h1)
  have hflat_conn : isFlat (connectStep .SA sHr) := by rw [hconn_eq]; exact hchar.1
  have hd_le_one : treeDepth (connectStep .SA sHr) (emb (Fin.last (2 ^ k))) ≤ 1 :=
    (isFlat_iff_treeDepth_le_one hpH).mp hflat_conn _
  rw [hdepth_eq] at hd_le_one
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- **Tightness of Theorem 5 (Section 3, lines 332–363) for Algorithm `SA`:**
For every integer `k ≥ 2`, on the hard graph `saHardGraph k` with `n = 2 ^ (2 * k) - 1` vertices,
Algorithm `SA` runs for more than `k` rounds and executes at least `k * (k + 4)` concurrent steps
(including at least `k * (k + 1) ≥ k ^ 2` shortcut steps), establishing the matching `Ω(lg² n)`
lower bound (`(Real.logb 2 n) ^ 2 / 4 ≤ totalStepsSA (saHardGraph k)`). -/
theorem sa_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (SaHardVert k) = 2 ^ (2 * k) - 1 ∧
      k < totalRounds .SA (saHardGraph k) ∧
      k * (k + 1) ≤ totalStepsSA (saHardGraph k) ∧
      (Real.logb 2 (Fintype.card (SaHardVert k) : ℝ)) ^ 2 / 4 ≤
        (totalStepsSA (saHardGraph k) : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hcard := card_saHardVert k
  have hstable_ge : k ≤ stableRound .SA (saHardGraph k) false := by
    by_contra hlt
    push Not at hlt
    have hne := (roundShortcutSteps_saHardGraph_ge k hk1
      ⟨stableRound .SA (saHardGraph k) false, hlt⟩).2
    exact hne (stableRound_spec .SA (saHardGraph k) false)
  have hrds_gt : k < totalRounds .SA (saHardGraph k) := by
    rw [totalRounds_eq_succ_stableRound .SA (saHardGraph k) false]; omega
  have hsteps_ge : k * (k + 1) ≤ totalStepsSA (saHardGraph k) := by
    unfold totalStepsSA
    have hsub : Finset.range k ⊆ Finset.range (totalRounds .SA (saHardGraph k)) :=
      Finset.range_mono hrds_gt.le
    calc k * (k + 1)
        = ∑ _r ∈ Finset.range k, (k + 1) := by simp
      _ ≤ ∑ r ∈ Finset.range k, (roundShortcutSteps .SA (saHardGraph k) r + 3) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hge := (roundShortcutSteps_saHardGraph_ge k hk1
            ⟨r, Finset.mem_range.mp hr⟩).1
          dsimp only at hge
          omega
      _ ≤ ∑ r ∈ Finset.range (totalRounds .SA (saHardGraph k)),
            (roundShortcutSteps .SA (saHardGraph k) r + 3) :=
          Finset.sum_le_sum_of_subset hsub
  have hlog : (Real.logb 2 (Fintype.card (SaHardVert k) : ℝ)) ^ 2 / 4 ≤
      (totalStepsSA (saHardGraph k) : ℝ) := by
    have hcard_lt : (Fintype.card (SaHardVert k) : ℝ) < (2 : ℝ) ^ (2 * k) := by
      rw [hcard]
      have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
      exact_mod_cast (by omega : 2 ^ (2 * k) - 1 < 2 ^ (2 * k))
    have hcard_pos : (0 : ℝ) < (Fintype.card (SaHardVert k) : ℝ) := by
      rw [hcard]
      have h4 : 4 ≤ 2 ^ (2 * k) := by
        calc 4 = 2 ^ 2 := by ring
          _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (by omega : 0 < 2 ^ (2 * k) - 1)
    have hlog_lt : Real.logb 2 (Fintype.card (SaHardVert k) : ℝ) < (2 * k : ℝ) := by
      have h1 : Real.logb 2 (Fintype.card (SaHardVert k) : ℝ) < ((2 * k : ℕ) : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hcard_pos, Real.rpow_natCast]
        exact hcard_lt
      simpa using h1
    have hlog_nonneg : 0 ≤ Real.logb 2 (Fintype.card (SaHardVert k) : ℝ) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      rw [hcard]
      have h4 : 4 ≤ 2 ^ (2 * k) := by
        calc 4 = 2 ^ 2 := by ring
          _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (by omega : 1 ≤ 2 ^ (2 * k) - 1)
    have hsq : (Real.logb 2 (Fintype.card (SaHardVert k) : ℝ)) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by
      nlinarith
    have hsteps_r : ((k * (k + 1) : ℕ) : ℝ) ≤ (totalStepsSA (saHardGraph k) : ℝ) := by
      exact_mod_cast hsteps_ge
    push_cast at hsteps_r
    nlinarith
  exact ⟨hcard, hrds_gt, hsteps_ge, hlog⟩

/-- **Tightness of Theorem 5 for Algorithm `S`:** By equivalence of `S` and `SA`, Algorithm `S`
also satisfies the matching `Ω(lg² n)` lower bound on `saHardGraph k`. -/
theorem s_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (SaHardVert k) = 2 ^ (2 * k) - 1 ∧
      k < totalRounds .S (saHardGraph k) ∧
      k * (k + 1) ≤ totalStepsS (saHardGraph k) ∧
      (Real.logb 2 (Fintype.card (SaHardVert k) : ℝ)) ^ 2 / 4 ≤
        (totalStepsS (saHardGraph k) : ℝ) := by
  have hSA := sa_lower_bound k hk
  have hrds := totalRounds_S_eq_SA (saHardGraph k)
  have hsteps_ge : k * (k + 1) ≤ totalStepsS (saHardGraph k) := by
    unfold totalStepsS
    rw [hrds]
    have hsub : Finset.range k ⊆ Finset.range (totalRounds .SA (saHardGraph k)) :=
      Finset.range_mono hSA.2.1.le
    calc k * (k + 1)
        = ∑ _r ∈ Finset.range k, (k + 1) := by simp
      _ ≤ ∑ r ∈ Finset.range k, (roundShortcutSteps .S (saHardGraph k) r + 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [roundShortcutSteps_S_eq_SA]
          have hge := (roundShortcutSteps_saHardGraph_ge k (by omega)
            ⟨r, Finset.mem_range.mp hr⟩).1
          dsimp only at hge
          omega
      _ ≤ ∑ r ∈ Finset.range (totalRounds .SA (saHardGraph k)),
            (roundShortcutSteps .S (saHardGraph k) r + 2) :=
          Finset.sum_le_sum_of_subset hsub
  have hlog : (Real.logb 2 (Fintype.card (SaHardVert k) : ℝ)) ^ 2 / 4 ≤
      (totalStepsS (saHardGraph k) : ℝ) := by
    have h4 : 4 ≤ 2 ^ (2 * k) := by
      calc 4 = 2 ^ 2 := by ring
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcard_lt : (Fintype.card (SaHardVert k) : ℝ) < (2 : ℝ) ^ (2 * k) := by
      rw [hSA.1]; exact_mod_cast (by omega : 2 ^ (2 * k) - 1 < 2 ^ (2 * k))
    have hcard_pos : (0 : ℝ) < (Fintype.card (SaHardVert k) : ℝ) := by
      rw [hSA.1]; exact_mod_cast (by omega : 0 < 2 ^ (2 * k) - 1)
    have hlog_lt : Real.logb 2 (Fintype.card (SaHardVert k) : ℝ) < (2 * k : ℝ) := by
      have h1 : Real.logb 2 (Fintype.card (SaHardVert k) : ℝ) < ((2 * k : ℕ) : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hcard_pos, Real.rpow_natCast]
        exact hcard_lt
      simpa using h1
    have hlog_nonneg : 0 ≤ Real.logb 2 (Fintype.card (SaHardVert k) : ℝ) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      rw [hSA.1]; exact_mod_cast (by omega : 1 ≤ 2 ^ (2 * k) - 1)
    have hsteps_r : ((k * (k + 1) : ℕ) : ℝ) ≤ (totalStepsS (saHardGraph k) : ℝ) := by
      exact_mod_cast hsteps_ge
    push_cast at hsteps_r
    nlinarith
  exact ⟨hSA.1, hrds ▸ hSA.2.1, hsteps_ge, hlog⟩

end LowerBoundSA

end Papers.arxiv_1812_06177

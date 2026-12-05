module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_00483.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# CoBüchi Partial Breakpoint Construction and `{0, 1, 2}`-Parity GFG Game (Sections 7.3–7.4)

This module formalizes the full Miyano–Hayashi breakpoint determinisation (`MH84`), the
$k$-breakpoint construction $\mathcal{A}_k$ of Section 7.3, Lemmas `lem:numbreak` and
`lem:breakpoint_k`, and the 3-priority `{0, 1, 2}`-parity game (`ν X. μ Y. ν Z`) characterizing
GFG-ness of complete coBüchi automata for Section 7.4 of Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`).

## Main definitions

* `BreakpointState`, `BoundedBreakpointState`: states `(X, Y)` with `Y ⊆ X` (and `|X| ≤ k`).
* `fullBreakpoint`: Miyano–Hayashi deterministic coBüchi breakpoint construction (`MH84`).
* `partialBreakpoint`: the $k$-breakpoint NCA $\mathcal{A}_k$ (`main.tex:1404–1418`).
* `p2CPre`, `p2Op`, `p2Inner`, `p2Mid`, `p2Win`: `{0, 1, 2}`-parity game winning region
  `ν X. μ Y. ν Z. F(X, Y, Z)` for deciding GFG-ness of complete coBüchi automata.

## Main results

* `omegaLanguage_fullBreakpoint`: correctness of the full breakpoint construction (`MH84`).
* `card_boundedBreakpointState`, `factorial_mul_card_boundedBreakpointState_le`,
  `card_boundedBreakpointState_le_div`: **Lemma `lem:numbreak`** (`main.tex:1421–1427`).
* `omegaLanguage_partialBreakpoint`, `widthInfLe_coBuchi_iff_partialBreakpoint_isGFG`:
  **Lemma `lem:breakpoint_k`** (`main.tex:1429–1488`).
* `p2Win_iff_isGFGOmega`: sound and complete `{0, 1, 2}`-parity fixed-point characterization of
  coBüchi GFG-ness against a deterministic coBüchi automaton.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Set Cslib

universe u v

/-! ### Breakpoint States and Exact Cardinality (Lemma `lem:numbreak`) -/

/-- A full breakpoint state `(reach, good)` with `good ⊆ reach` (`MH84`, Section 7.3). -/
@[ext]
structure BreakpointState (Q : Type u) where
  /-- Current powerset component `X`. -/
  reach : Finset Q
  /-- Current good-state tracking component `Y ⊆ X`. -/
  good : Finset Q
  /-- Invariant `Y ⊆ X`. -/
  good_subset : good ⊆ reach
  deriving DecidableEq

/-- A $k$-bounded breakpoint state `(reach, good)` with `good ⊆ reach` and `|reach| ≤ k`
(`arXiv:1811.00483`, Section 7.3, `main.tex:1406`). -/
@[ext]
structure BoundedBreakpointState (Q : Type u) (k : ℕ) where
  /-- Current bounded subset `X ∈ Q^{\le k}`. -/
  reach : Finset Q
  /-- Current good-state subset `Y ⊆ X`. -/
  good : Finset Q
  /-- Cardinality bound `|X| ≤ k`. -/
  card_le : reach.card ≤ k
  /-- Invariant `Y ⊆ X`. -/
  good_subset : good ⊆ reach
  deriving DecidableEq

noncomputable instance instFintypeBreakpointState (Q : Type u) [Fintype Q] :
    Fintype (BreakpointState Q) := by
  classical
  exact Fintype.ofEquiv {p : Finset Q × Finset Q // p.2 ⊆ p.1}
    { toFun := fun ⟨⟨X, Y⟩, h⟩ => ⟨X, Y, h⟩
      invFun := fun s => ⟨⟨s.reach, s.good⟩, s.good_subset⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

noncomputable instance instFintypeBoundedBreakpointState (Q : Type u) [Fintype Q] (k : ℕ) :
    Fintype (BoundedBreakpointState Q k) := by
  classical
  exact Fintype.ofEquiv {p : Finset Q × Finset Q // p.1.card ≤ k ∧ p.2 ⊆ p.1}
    { toFun := fun ⟨⟨X, Y⟩, h1, h2⟩ => ⟨X, Y, h1, h2⟩
      invFun := fun s => ⟨⟨s.reach, s.good⟩, s.card_le, s.good_subset⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- **Lemma `lem:numbreak` (exact count, `arXiv:1811.00483`, `main.tex:1421–1425`)**:
the number of states of $\mathcal{A}_k$ is $\sum_{i=0}^k \binom{|Q|}{i} 2^i$. -/
theorem card_boundedBreakpointState (Q : Type u) [Fintype Q] (k : ℕ) :
    Fintype.card (BoundedBreakpointState Q k) =
      ∑ i ∈ range (k + 1), (Fintype.card Q).choose i * 2 ^ i := by
  classical
  let e : BoundedBreakpointState Q k ≃
      Σ X : {X : Finset Q // X.card ≤ k}, {Y : Finset Q // Y ⊆ X.1} :=
    { toFun := fun s => ⟨⟨s.reach, s.card_le⟩, ⟨s.good, s.good_subset⟩⟩
      invFun := fun ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ => ⟨X, Y, hX, hY⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hinner : ∀ X : {X : Finset Q // X.card ≤ k},
      Fintype.card {Y : Finset Q // Y ⊆ X.1} = 2 ^ X.1.card := fun X => by
    have h1 : Fintype.card {Y : Finset Q // Y ⊆ X.1} = (X.1.powerset).card := by
      rw [Fintype.card_subtype]
      congr 1; ext Y; simp
    rw [h1, Finset.card_powerset]
  simp_rw [hinner]
  have hsum : (∑ X : {X : Finset Q // X.card ≤ k}, 2 ^ X.1.card) =
      ∑ X ∈ Finset.univ.filter (fun X : Finset Q => X.card ≤ k), 2 ^ X.card := by
    refine (Finset.sum_subtype (Finset.univ.filter fun X : Finset Q => X.card ≤ k)
      (fun X => by simp) (fun X => 2 ^ X.card)).symm
  rw [hsum]
  have hdecomp : Finset.univ.filter (fun X : Finset Q => X.card ≤ k) =
      (range (k + 1)).biUnion (fun i => (Finset.univ : Finset Q).powersetCard i) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨X.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨i, hi, hEq⟩ => by omega⟩
  rw [hdecomp, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∀ X ∈ (Finset.univ : Finset Q).powersetCard i, 2 ^ X.card = 2 ^ i := by
      intro X hX; rw [(Finset.mem_powersetCard.1 hX).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X hXi hXj
    exact hij ((Finset.mem_powersetCard.1 hXi).2.symm.trans (Finset.mem_powersetCard.1 hXj).2)

private theorem choose_mul_factorial_le_pow_bk (n i : ℕ) :
    n.choose i * i.factorial ≤ n ^ i := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc ∏ j ∈ range i, (n - j) ≤ ∏ _j ∈ range i, n :=
        Finset.prod_le_prod fun j _ => Nat.sub_le n j
    _ = n ^ i := by simp

private theorem choose_mul_kfactorial_le_pow {n i k : ℕ} (hi : i ≤ k) (hkn : k ≤ n) :
    n.choose i * k.factorial ≤ n ^ k := by
  have hfac : ∀ m, i ≤ m → m ≤ n → n ^ i * m.factorial ≤ n ^ m * i.factorial := by
    intro m him hmn
    induction m with
    | zero =>
      have : i = 0 := by omega
      subst this; simp
    | succ m ih =>
      by_cases heq : i = m + 1
      · subst heq; exact le_rfl
      · have hle : i ≤ m := by omega
        have hstep := ih hle (by omega)
        calc n ^ i * (m + 1).factorial = (n ^ i * m.factorial) * (m + 1) := by
              rw [Nat.factorial_succ]; ring
          _ ≤ (n ^ m * i.factorial) * (m + 1) := Nat.mul_le_mul_right _ hstep
          _ ≤ (n ^ m * i.factorial) * n := Nat.mul_le_mul_left _ hmn
          _ = n ^ (m + 1) * i.factorial := by rw [pow_succ]; ring
  have h1 := choose_mul_factorial_le_pow_bk n i
  have h2 := hfac k hi hkn
  have hpos : 0 < i.factorial := Nat.factorial_pos i
  have hmul : (n.choose i * k.factorial) * i.factorial ≤ (n ^ k) * i.factorial := by
    calc (n.choose i * k.factorial) * i.factorial
        = (n.choose i * i.factorial) * k.factorial := by ring
      _ ≤ n ^ i * k.factorial := Nat.mul_le_mul_right _ h1
      _ ≤ n ^ k * i.factorial := h2
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Lemma `lem:numbreak` (`ℕ` form, `arXiv:1811.00483`, `main.tex:1426`)**:
for `k ≤ |Q|`, `k! * |Q_{A_k}| ≤ 2^{k+1} * |Q|^k`. -/
theorem factorial_mul_card_boundedBreakpointState_le (Q : Type u) [Fintype Q] {k : ℕ}
    (hkn : k ≤ Fintype.card Q) :
    k.factorial * Fintype.card (BoundedBreakpointState Q k) ≤
      2 ^ (k + 1) * (Fintype.card Q) ^ k := by
  rw [card_boundedBreakpointState, Finset.mul_sum]
  have hterm : ∀ i ∈ range (k + 1),
      k.factorial * ((Fintype.card Q).choose i * 2 ^ i) ≤ (Fintype.card Q) ^ k * 2 ^ i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc k.factorial * ((Fintype.card Q).choose i * 2 ^ i)
        = ((Fintype.card Q).choose i * k.factorial) * 2 ^ i := by ring
      _ ≤ (Fintype.card Q) ^ k * 2 ^ i :=
          Nat.mul_le_mul_right _ (choose_mul_kfactorial_le_pow hik hkn)
  have hsum2 : ∑ i ∈ range (k + 1), 2 ^ i < 2 ^ (k + 1) := by
    have haux : ∀ m, ∑ i ∈ range (m + 1), 2 ^ i < 2 ^ (m + 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    exact haux k
  calc ∑ i ∈ range (k + 1), k.factorial * ((Fintype.card Q).choose i * 2 ^ i)
      ≤ ∑ i ∈ range (k + 1), (Fintype.card Q) ^ k * 2 ^ i := Finset.sum_le_sum hterm
    _ = (Fintype.card Q) ^ k * ∑ i ∈ range (k + 1), 2 ^ i := by rw [← Finset.mul_sum]
    _ ≤ (Fintype.card Q) ^ k * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hsum2.le
    _ = 2 ^ (k + 1) * (Fintype.card Q) ^ k := Nat.mul_comm _ _

/-- **Lemma `lem:numbreak` (`ℝ` form, `arXiv:1811.00483`, `main.tex:1421–1426`)**:
for `k ≤ |Q|`, `|Q_{A_k}| ≤ 2^{k+1} * |Q|^k / k!`. -/
theorem card_boundedBreakpointState_le_div (Q : Type u) [Fintype Q] {k : ℕ}
    (hkn : k ≤ Fintype.card Q) :
    (Fintype.card (BoundedBreakpointState Q k) : ℝ) ≤
      (2 ^ (k + 1) * (Fintype.card Q : ℝ) ^ k) / (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  exact_mod_cast factorial_mul_card_boundedBreakpointState_le Q hkn

/-! ### König's Lemma Helper for CoBüchi Breakpoint Runs -/

/-- König's lemma for finite-branching predecessor-closed nonempty sequences `S : ℕ → Finset Q`:
produces an infinite run of `A` along the tail `fun m => w (N + m)` staying inside `S`. -/
private theorem exists_tail_run_in_finsets {Q : Type u} {α : Type v} [Finite Q]
    (A : PointedNA Q α) (w : ωSequence α) (N : ℕ) (S : ℕ → Finset Q)
    (hne : ∀ m, (S m).Nonempty)
    (hpred : ∀ m q, q ∈ S (m + 1) → ∃ p ∈ S m, q ∈ A.step p (w (N + m))) :
    ∃ ρ : ℕ → Q, (∀ m, ρ m ∈ S m) ∧ ∀ m, ρ (m + 1) ∈ A.step (ρ m) (w (N + m)) := by
  have : Fintype Q := Fintype.ofFinite Q
  classical
  let HasExt (m : ℕ) (q : Q) : Prop :=
    q ∈ S m ∧ ∀ l : ℕ, ∃ r : Fin (l + 1) → Q,
      r 0 = q ∧
      (∀ i : Fin l, r i.succ ∈ A.step (r i.castSucc) (w (N + m + i.val))) ∧
      (∀ i : Fin (l + 1), r i ∈ S (m + i.val))
  have hbuild : ∀ (l : ℕ) (q : Q), q ∈ S l →
      ∃ r : Fin (l + 1) → Q,
        (∀ i : Fin l, r i.succ ∈ A.step (r i.castSucc) (w (N + i.val))) ∧
        (∀ i : Fin (l + 1), r i ∈ S i.val) ∧
        r (Fin.last l) = q := by
    intro l
    induction l with
    | zero =>
      intro q hq
      exact ⟨fun _ => q, fun i => i.elim0, fun i => by simpa [Fin.eq_zero i] using hq, rfl⟩
    | succ l ih =>
      intro q hq
      obtain ⟨p, hp, hpq⟩ := hpred l q hq
      obtain ⟨r, hrstep, hrmem, hrlast⟩ := ih p hp
      refine ⟨Fin.snoc r q, ?_, ?_, Fin.snoc_last (α := fun _ => Q) q r⟩
      · intro i
        by_cases hi : i.val < l
        · have hc : i.castSucc = (⟨i.val, hi⟩ : Fin l).castSucc.castSucc := Fin.ext rfl
          have hs : i.succ = (⟨i.val + 1, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hrstep ⟨i.val, hi⟩
        · have hi' : i.val = l := by omega
          have hc : i.castSucc = (Fin.last l).castSucc := Fin.ext (by simp [hi'])
          have hs : i.succ = Fin.last (l + 1) := Fin.ext (by simp [hi'])
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last, hrlast, hi']
          exact hpq
      · intro i
        by_cases hi : i.val ≤ l
        · have hc : i = (⟨i.val, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          rw [hc, Fin.snoc_castSucc]
          exact hrmem ⟨i.val, by omega⟩
        · have hl : i = Fin.last (l + 1) := Fin.ext (by simp; omega)
          rw [hl, Fin.snoc_last, Fin.val_last]
          exact hq
  have h0 : ∃ q, HasExt 0 q := by
    by_contra hnone; push Not at hnone
    have hbad : ∀ q ∈ S 0, ∃ l : ℕ, ¬ ∃ r : Fin (l + 1) → Q, r 0 = q ∧
        (∀ i : Fin l, r i.succ ∈ A.step (r i.castSucc) (w (N + 0 + i.val))) ∧
        (∀ i : Fin (l + 1), r i ∈ S (0 + i.val)) := fun q hq => by
      have h := hnone q; simp only [HasExt, hq, true_and, not_forall] at h; exact h
    let fM : Q → ℕ := fun q => if h : q ∈ S 0 then (hbad q h).choose else 0
    let M : ℕ := (S 0).sup fM
    obtain ⟨qM, hqM⟩ := hne M
    obtain ⟨r, hrstep, hrmem, _⟩ := hbuild M qM hqM
    have hr0 : r 0 ∈ S 0 := hrmem 0
    have hle : (hbad (r 0) hr0).choose ≤ M := by
      simpa only [fM, hr0, ↓reduceDIte] using Finset.le_sup (f := fM) hr0
    exact (hbad (r 0) hr0).choose_spec ⟨fun i => r ⟨i.val, by omega⟩, rfl,
      fun i => by have h := hrstep ⟨i.val, by omega⟩; simpa using h,
      fun i => by have h := hrmem ⟨i.val, by omega⟩; simpa using h⟩
  have hstepExt : ∀ m q, HasExt m q → ∃ q', q' ∈ A.step q (w (N + m)) ∧ HasExt (m + 1) q' := by
    intro m q ⟨_, hExt⟩; by_contra hnone; push Not at hnone
    have hbad : ∀ q' ∈ A.step q (w (N + m)), ∃ l : ℕ, q' ∉ S (m + 1) ∨
        ¬ ∃ r : Fin (l + 1) → Q, r 0 = q' ∧
          (∀ i : Fin l, r i.succ ∈ A.step (r i.castSucc) (w (N + (m + 1) + i.val))) ∧
          (∀ i : Fin (l + 1), r i ∈ S (m + 1 + i.val)) := fun q' hq' => by
      have hnot := hnone q' hq'
      by_cases hmem : q' ∈ S (m + 1)
      · simp only [HasExt, hmem, true_and, not_forall] at hnot
        exact ⟨hnot.choose, Or.inr hnot.choose_spec⟩
      · exact ⟨0, Or.inl hmem⟩
    let fM : Q → ℕ := fun q' => if h : q' ∈ A.step q (w (N + m)) then (hbad q' h).choose else 0
    let M : ℕ := (Finset.univ.filter fun q' => q' ∈ A.step q (w (N + m))).sup fM
    obtain ⟨r, hr0, hrstep, hrmem⟩ := hExt (M + 1)
    have h1step : r 1 ∈ A.step q (w (N + m)) := by simpa [hr0] using hrstep ⟨0, Nat.zero_lt_succ M⟩
    have h1mem : r 1 ∈ S (m + 1) := by simpa using hrmem ⟨1, by omega⟩
    have hle : (hbad (r 1) h1step).choose ≤ M := by
      have h1 : fM (r 1) ≤ M := Finset.le_sup (f :=
        fM) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1step⟩)
      simpa only [fM, h1step, ↓reduceDIte] using h1
    rcases (hbad (r 1) h1step).choose_spec with hnotmem | hnotex
    · exact hnotmem h1mem
    · exact hnotex ⟨fun i => r ⟨i.val + 1, by omega⟩, rfl,
        fun i => by
          have h := hrstep ⟨i.val + 1, by omega⟩
          simpa [Nat.add_assoc, Nat.add_comm 1] using h,
        fun i => by
          have h := hrmem ⟨i.val + 1, by omega⟩
          simpa [Nat.add_assoc, Nat.add_comm 1] using h⟩
  let recSeq : ∀ m : ℕ, {q : Q // HasExt m q} :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun m p =>
      ⟨(hstepExt m p.1 p.2).choose, (hstepExt m p.1 p.2).choose_spec.2⟩
  exact ⟨fun m => (recSeq m).1, fun m => (recSeq m).2.1,
    fun m => (hstepExt m (recSeq m).1 (recSeq m).2).choose_spec.1⟩

/-- Backward prefix extraction: given predecessor-closed sets `R 0 = {A.start}, ..., R K` and
`q ∈ R K`, build a finite run `p : Fin (K + 1) → Q` from `A.start` to `q` staying in `R`. -/
private theorem exists_prefix_run_in_finsets {Q : Type u} {α : Type v}
    (A : PointedNA Q α) (w : ωSequence α) (R : ℕ → Finset Q)
    (h0 : R 0 = {A.start})
    (hpred : ∀ i q, q ∈ R (i + 1) → ∃ p ∈ R i, q ∈ A.step p (w i))
    (K : ℕ) {qK : Q} (hqK : qK ∈ R K) :
    ∃ r : Fin (K + 1) → Q,
      r 0 = A.start ∧ r (Fin.last K) = qK ∧
      (∀ i : Fin K, r i.succ ∈ A.step (r i.castSucc) (w i.val)) ∧
      (∀ i : Fin (K + 1), r i ∈ R i.val) := by
  induction K generalizing qK with
  | zero =>
    rw [h0, Finset.mem_singleton] at hqK
    subst hqK
    exact ⟨fun _ => A.start, rfl, rfl, fun i => i.elim0,
      fun i => by rw [Fin.eq_zero i, Fin.val_zero, h0]; exact Finset.mem_singleton_self _⟩
  | succ K ih =>
    obtain ⟨p, hp, hpq⟩ := hpred K qK hqK
    obtain ⟨r, hr0, hrlast, hrstep, hrmem⟩ := ih hp
    refine ⟨Fin.snoc r qK, ?_, Fin.snoc_last (α := fun _ => Q) qK r, ?_, ?_⟩
    · change (Fin.snoc (α := fun _ => Q) r qK) (Fin.castSucc 0) = A.start
      rw [Fin.snoc_castSucc, hr0]
    · intro i
      by_cases hi : i.val < K
      · have hc : i.castSucc = (⟨i.val, hi⟩ : Fin K).castSucc.castSucc := Fin.ext rfl
        have hs : i.succ = (⟨i.val + 1, by omega⟩ : Fin (K + 1)).castSucc := Fin.ext rfl
        rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hrstep ⟨i.val, hi⟩
      · have hi' : i.val = K := by omega
        have hc : i.castSucc = (Fin.last K).castSucc := Fin.ext (by simp [hi'])
        have hs : i.succ = Fin.last (K + 1) := Fin.ext (by simp [hi'])
        rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last, hrlast, hi']
        exact hpq
    · intro i
      by_cases hi : i.val ≤ K
      · have hc : i = (⟨i.val, by omega⟩ : Fin (K + 1)).castSucc := Fin.ext rfl
        rw [hc, Fin.snoc_castSucc]
        exact hrmem ⟨i.val, by omega⟩
      · have hl : i = Fin.last (K + 1) := Fin.ext (by simp; omega)
        rw [hl, Fin.snoc_last, Fin.val_last]
        exact hqK

/-- Splice a finite prefix run `0..K` with an infinite tail run starting at `K` into an infinite
run `ωSequence Q` staying in `R` and eventually in `A.accept`. -/
private theorem exists_coBuchi_run_of_breakpoint_chain {Q : Type u} {α : Type v} [Finite Q]
    (A : FinAutomaton Q α) (w : ωSequence α) (R G : ℕ → Finset Q)
    (hR0 : R 0 = {A.start})
    (hGR : ∀ i, G i ⊆ R i)
    (hRpred : ∀ i q, q ∈ R (i + 1) → ∃ p ∈ R i, q ∈ A.step p (w i))
    (hGstep : ∀ i q, (G i).Nonempty → q ∈ G (i + 1) →
      (∃ p ∈ G i, q ∈ A.step p (w i)) ∧ q ∈ A.accept)
    {N : ℕ} (hGne : ∀ i ≥ N, (G i).Nonempty) :
    ∃ ρ : ωSequence Q, A.toPointedNA.IsRunInf w ρ ∧ (∀ i, ρ i ∈ R i) ∧
      coBuchiCond A.accept ρ := by
  have hSpred : ∀ m q, q ∈ G (N + 1 + (m + 1)) →
      ∃ p ∈ G (N + 1 + m), q ∈ A.step p (w (N + 1 + m)) := by
    intro m q hq
    exact (hGstep (N + 1 + m) q (hGne (N + 1 + m) (by omega)) (by simpa [Nat.add_assoc] using hq)).1
  obtain ⟨tail, htailMem, htailStep⟩ :=
    exists_tail_run_in_finsets A.toPointedNA w (N + 1) (fun m => G (N + 1 + m))
      (fun m => hGne (N + 1 + m) (by omega)) hSpred
  have h0R : tail 0 ∈ R (N + 1) := hGR (N + 1) (htailMem 0)
  obtain ⟨pref, hpref0, hprefLast, hprefStep, hprefMem⟩ :=
    exists_prefix_run_in_finsets A.toPointedNA w R hR0 hRpred (N + 1) h0R
  let f : ℕ → Q := fun i =>
    if h : i ≤ N + 1 then pref ⟨i, Nat.lt_succ_of_le h⟩ else tail (i - (N + 1))
  refine ⟨⟨f⟩, PointedNA.isRunInf_iff.2 ⟨?_, ?_⟩, ?_, coBuchiCond_iff.2 ?_⟩
  · change f 0 = A.start
    simp [f, hpref0]
  · intro i
    change f (i + 1) ∈ A.step (f i) (w i)
    by_cases h1 : i + 1 ≤ N + 1
    · have h0 : i ≤ N + 1 := by omega
      have hlt : i < N + 1 := by omega
      simp only [f, h1, h0, ↓reduceDIte]
      exact hprefStep ⟨i, hlt⟩
    · by_cases h0 : i ≤ N + 1
      · have hiEq : i = N + 1 := by omega
        subst hiEq
        simp only [f, h1, h0, ↓reduceDIte]
        have hsub : N + 1 + 1 - (N + 1) = 1 := by omega
        have hplast : pref ⟨N + 1, Nat.lt_succ_self _⟩ = tail 0 := hprefLast
        rw [hsub, hplast]
        simpa using htailStep 0
      · simp only [f, h1, h0, ↓reduceDIte]
        have hsub : i + 1 - (N + 1) = (i - (N + 1)) + 1 := by omega
        have hadd : N + 1 + (i - (N + 1)) = i := by omega
        rw [hsub]
        simpa [hadd] using htailStep (i - (N + 1))
  · intro i
    change f i ∈ R i
    by_cases h : i ≤ N + 1
    · simp only [f, h, ↓reduceDIte]
      exact hprefMem ⟨i, Nat.lt_succ_of_le h⟩
    · simp only [f, h, ↓reduceDIte]
      have hadd : N + 1 + (i - (N + 1)) = i := by omega
      have hmemR : tail (i - (N + 1)) ∈ R (N + 1 + (i - (N + 1))) :=
        hGR (N + 1 + (i - (N + 1))) (htailMem (i - (N + 1)))
      rwa [hadd] at hmemR
  · rw [Filter.eventually_atTop]
    refine ⟨N + 2, fun i hi => ?_⟩
    change f i ∈ A.accept
    have hnot : ¬(i ≤ N + 1) := by omega
    simp only [f, hnot, ↓reduceDIte]
    have hadd : N + 1 + (i - (N + 1)) = (i - 1) + 1 := by omega
    have hmem : tail (i - (N + 1)) ∈ G ((i - 1) + 1) := hadd ▸ htailMem (i - (N + 1))
    exact (hGstep (i - 1) _ (hGne (i - 1) (by omega)) hmem).2

/-! ### Full Miyano–Hayashi Breakpoint Construction (`MH84`) -/

/-- One-step image of a finite state set `X` under `A.step · a`. -/
noncomputable def stepFinset {Q : Type u} {α : Type v} [Fintype Q]
    (A : PointedNA Q α) (X : Finset Q) (a : α) : Finset Q := by
  classical
  exact Finset.univ.filter fun q => ∃ p ∈ X, q ∈ A.step p a

theorem mem_stepFinset_iff {Q : Type u} {α : Type v} [Fintype Q]
    {A : PointedNA Q α} {X : Finset Q} {a : α} {q : Q} :
    q ∈ stepFinset A X a ↔ ∃ p ∈ X, q ∈ A.step p a := by
  classical
  simp [stepFinset]

theorem stepFinset_mono {Q : Type u} {α : Type v} [Fintype Q]
    {A : PointedNA Q α} {X₁ X₂ : Finset Q} (h : X₁ ⊆ X₂) (a : α) :
    stepFinset A X₁ a ⊆ stepFinset A X₂ a := by
  intro q hq
  obtain ⟨p, hp, hstep⟩ := mem_stepFinset_iff.1 hq
  exact mem_stepFinset_iff.2 ⟨p, h hp, hstep⟩

/-- Deterministic transition function of the full breakpoint construction (`MH84`). -/
noncomputable def fullBreakpointStep {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (s : BreakpointState Q) (a : α) : BreakpointState Q := by
  classical
  let X' := stepFinset A.toPointedNA s.reach a
  exact if s.good = ∅ then
    ⟨X', X', subset_rfl⟩
  else
    ⟨X', (stepFinset A.toPointedNA s.good a).filter (· ∈ A.accept),
      (Finset.filter_subset _ _).trans (stepFinset_mono s.good_subset a)⟩

theorem fullBreakpointStep_reach {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (s : BreakpointState Q) (a : α) :
    (fullBreakpointStep A s a).reach = stepFinset A.toPointedNA s.reach a := by
  classical
  unfold fullBreakpointStep
  dsimp only
  split_ifs <;> rfl

theorem mem_fullBreakpointStep_good_iff {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (s : BreakpointState Q) (a : α) (q : Q) :
    q ∈ (fullBreakpointStep A s a).good ↔
      (s.good = ∅ ∧ q ∈ stepFinset A.toPointedNA s.reach a) ∨
      (s.good.Nonempty ∧ q ∈ stepFinset A.toPointedNA s.good a ∧ q ∈ A.accept) := by
  classical
  unfold fullBreakpointStep
  dsimp only
  by_cases h : s.good = ∅
  · simp [h]
  · have hne : s.good.Nonempty := Finset.nonempty_iff_ne_empty.2 h
    simp [h, hne]

/-- Full Miyano–Hayashi deterministic coBüchi breakpoint automaton (`MH84`, Section 7.3). -/
noncomputable def fullBreakpoint {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) : FinAutomaton (BreakpointState Q) α where
  start := ⟨{A.start}, {A.start}, subset_rfl⟩
  step s a := {fullBreakpointStep A s a}
  accept := {s | s.good.Nonempty}

theorem fullBreakpoint_start_reach {Q : Type u} {α : Type v} [Fintype Q] (A : FinAutomaton Q α) :
    (fullBreakpoint A).start.reach = {A.start} := by rfl

theorem fullBreakpoint_start_good {Q : Type u} {α : Type v} [Fintype Q] (A : FinAutomaton Q α) :
    (fullBreakpoint A).start.good = {A.start} := by rfl

theorem mem_fullBreakpoint_accept_iff {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (s : BreakpointState Q) :
    s ∈ (fullBreakpoint A).accept ↔ s.good.Nonempty := by rfl

theorem fullBreakpoint_isDeterministic {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) : (fullBreakpoint A).toPointedNA.IsDeterministic :=
  PointedNA.isDeterministic_iff.2 fun _ _ => Set.subsingleton_singleton

/-- The unique infinite run of `fullBreakpoint A` on an $\omega$-word `w`. -/
noncomputable def fullBreakpointRun {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (w : ωSequence α) : ωSequence (BreakpointState Q) :=
  ⟨Nat.rec (fullBreakpoint A).start fun i s => fullBreakpointStep A s (w i)⟩

theorem fullBreakpointRun_eq {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (w : ωSequence α) :
    fullBreakpointRun A w =
      ⟨Nat.rec (fullBreakpoint A).start fun i s => fullBreakpointStep A s (w i)⟩ := by rfl

theorem fullBreakpoint_isRunInf_iff {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (w : ωSequence α) (ρ : ωSequence (BreakpointState Q)) :
    (fullBreakpoint A).toPointedNA.IsRunInf w ρ ↔ ρ = fullBreakpointRun A w := by
  rw [PointedNA.isRunInf_iff]
  constructor
  · rintro ⟨h0, hstep⟩
    apply ωSequence.ext; intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hi : ρ (i + 1) = fullBreakpointStep A (ρ i) (w i) := hstep i
      rw [hi, ih]; rfl
  · rintro rfl
    exact ⟨rfl, fun _ => Set.mem_singleton _⟩

/-- **Miyano–Hayashi Breakpoint Theorem (`MH84`, `arXiv:1811.00483`, Section 7.3)**:
the full breakpoint DCA recognizes the same coBüchi $\omega$-language as `A`. -/
theorem omegaLanguage_fullBreakpoint {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) :
    (fullBreakpoint A).toPointedNA.omegaLanguage (coBuchiCond (fullBreakpoint A).accept) =
      A.toPointedNA.omegaLanguage (coBuchiCond A.accept) := by
  classical
  ext w
  change w ∈ (fullBreakpoint A).toPointedNA.omegaLanguage (coBuchiCond (fullBreakpoint A).accept) ↔
    w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept)
  rw [PointedNA.mem_omegaLanguage_iff, PointedNA.mem_omegaLanguage_iff]
  let run := fullBreakpointRun A w
  constructor
  · rintro ⟨ρ, hρ, hAcc⟩
    rw [fullBreakpoint_isRunInf_iff] at hρ; subst hρ
    rw [coBuchiCond_iff, Filter.eventually_atTop] at hAcc
    obtain ⟨N, hN⟩ := hAcc
    have hRpred : ∀ i q, q ∈ (run (i + 1)).reach → ∃ p ∈ (run i).reach, q ∈ A.step p (w i) := by
      intro i q hq
      have hstep : run (i + 1) = fullBreakpointStep A (run i) (w i) := rfl
      rw [hstep, fullBreakpointStep_reach] at hq
      exact mem_stepFinset_iff.1 hq
    have hGstep : ∀ i q, (run i).good.Nonempty → q ∈ (run (i + 1)).good →
        (∃ p ∈ (run i).good, q ∈ A.step p (w i)) ∧ q ∈ A.accept := by
      intro i q hne hq
      have hstep : run (i + 1) = fullBreakpointStep A (run i) (w i) := rfl
      rw [hstep, mem_fullBreakpointStep_good_iff] at hq
      rcases hq with ⟨he, _⟩ | ⟨_, hst, hacc⟩
      · exact absurd he hne.ne_empty
      · exact ⟨mem_stepFinset_iff.1 hst, hacc⟩
    obtain ⟨ρA, hρA, _, hAccA⟩ := exists_coBuchi_run_of_breakpoint_chain A w
      (fun i => (run i).reach) (fun i => (run i).good) rfl
      (fun i => (run i).good_subset) hRpred hGstep hN
    exact ⟨ρA, hρA, hAccA⟩
  · rintro ⟨ρA, hρA, hAccA⟩
    rw [PointedNA.isRunInf_iff] at hρA
    rw [coBuchiCond_iff, Filter.eventually_atTop] at hAccA
    obtain ⟨N, hN⟩ := hAccA
    have hmemR : ∀ i, ρA i ∈ (run i).reach := by
      intro i
      induction i with
      | zero => exact Finset.mem_singleton.2 hρA.1
      | succ i ih =>
        have hstep : run (i + 1) = fullBreakpointStep A (run i) (w i) := rfl
        rw [hstep, fullBreakpointStep_reach]
        exact mem_stepFinset_iff.2 ⟨ρA i, ih, hρA.2 i⟩
    refine ⟨run, (fullBreakpoint_isRunInf_iff A w run).2 rfl, coBuchiCond_iff.2 ?_⟩
    rw [Filter.eventually_atTop]
    by_cases hall : ∀ i ≥ N, (run i).good.Nonempty
    · exact ⟨N, hall⟩
    · push Not at hall
      obtain ⟨M, hMN, hMe⟩ := hall
      have hgood : ∀ m, ρA (M + 1 + m) ∈ (run (M + 1 + m)).good := by
        intro m
        induction m with
        | zero =>
          have hstep : run (M + 1) = fullBreakpointStep A (run M) (w M) := rfl
          rw [Nat.add_zero, hstep, mem_fullBreakpointStep_good_iff]
          exact Or.inl ⟨hMe, mem_stepFinset_iff.2 ⟨ρA M, hmemR M, hρA.2 M⟩⟩
        | succ m ih =>
          have hstep : run (M + 1 + (m + 1)) =
              fullBreakpointStep A (run (M + 1 + m)) (w (M + 1 + m)) := rfl
          rw [hstep, mem_fullBreakpointStep_good_iff]
          exact Or.inr ⟨⟨_, ih⟩,
            mem_stepFinset_iff.2 ⟨ρA (M + 1 + m), ih, hρA.2 (M + 1 + m)⟩, hN _ (by omega)⟩
      exact ⟨M + 1, fun i hi => by
        have : i = M + 1 + (i - (M + 1)) := by omega
        rw [this]
        exact ⟨ρA _, hgood (i - (M + 1))⟩⟩

/-! ### Partial $k$-Breakpoint Construction $\mathcal{A}_k$ (Section 7.3) -/

/-- The $k$-breakpoint NCA $\mathcal{A}_k$ (`arXiv:1811.00483`, Section 7.3, `main.tex:1404–1418`)
for any `k ≥ 1`. -/
noncomputable def partialBreakpoint {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    FinAutomaton (BoundedBreakpointState Q k) α where
  start := ⟨{A.start}, {A.start}, by simpa using hk, subset_rfl⟩
  step s a := by
    classical
    let X' := stepFinset A.toPointedNA s.reach a
    let Y' := (stepFinset A.toPointedNA s.good a).filter (· ∈ A.accept)
    exact {t |
      (if X'.card ≤ k then t.reach = X' else t.reach ⊆ X' ∧ t.reach.card = k) ∧
      (if s.good = ∅ then t.good = t.reach else t.good = t.reach ∩ Y')}
  accept := {s | s.good.Nonempty}

theorem partialBreakpoint_start_reach {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (partialBreakpoint A hk).start.reach = {A.start} := by rfl

theorem partialBreakpoint_start_good {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (partialBreakpoint A hk).start.good = {A.start} := by rfl

theorem mem_partialBreakpoint_accept_iff {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) (s : BoundedBreakpointState Q k) :
    s ∈ (partialBreakpoint A hk).accept ↔ s.good.Nonempty := by rfl

theorem partialBreakpoint_mem_step_iff {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    (s t : BoundedBreakpointState Q k) (a : α) :
    t ∈ (partialBreakpoint A hk).step s a ↔
      (if (stepFinset A.toPointedNA s.reach a).card ≤ k then
        t.reach = stepFinset A.toPointedNA s.reach a
      else t.reach ⊆ stepFinset A.toPointedNA s.reach a ∧ t.reach.card = k) ∧
      (∀ q, q ∈ t.good ↔
        (s.good = ∅ ∧ q ∈ t.reach) ∨
        (s.good.Nonempty ∧ q ∈ t.reach ∧ (∃ r ∈ s.good, q ∈ A.step r a) ∧ q ∈ A.accept)) := by
  classical
  unfold partialBreakpoint
  dsimp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  by_cases h : s.good = ∅
  · simp [h, Finset.ext_iff]
  · have hne : s.good.Nonempty := Finset.nonempty_iff_ne_empty.2 h
    simp [h, hne, Finset.ext_iff, mem_stepFinset_iff]

/-- `partialBreakpoint A hk` is complete: every state has at least one `a`-successor. -/
theorem partialBreakpoint_complete {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    (s : BoundedBreakpointState Q k) (a : α) :
    ((partialBreakpoint A hk).step s a).Nonempty := by
  classical
  let X' := stepFinset A.toPointedNA s.reach a
  let Y' := (stepFinset A.toPointedNA s.good a).filter (· ∈ A.accept)
  by_cases hle : X'.card ≤ k
  · refine ⟨⟨X', if s.good = ∅ then X' else X' ∩ Y', hle, by
      split_ifs
      · exact subset_rfl
      · exact Finset.inter_subset_left⟩, ?_⟩
    rw [partialBreakpoint_mem_step_iff]
    refine ⟨by simp [X', hle], fun q => ?_⟩
    by_cases h : s.good = ∅
    · simp [h]
    · have hne : s.good.Nonempty := Finset.nonempty_iff_ne_empty.2 h
      simp [h, hne, Y', mem_stepFinset_iff]
  · obtain ⟨T, hTX, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_ge hle)
    refine ⟨⟨T, if s.good = ∅ then T else T ∩ Y', hTcard.le, by
      split_ifs
      · exact subset_rfl
      · exact Finset.inter_subset_left⟩, ?_⟩
    rw [partialBreakpoint_mem_step_iff]
    refine ⟨by simp [X', hle, hTX, hTcard], fun q => ?_⟩
    by_cases h : s.good = ∅
    · simp [h]
    · have hne : s.good.Nonempty := Finset.nonempty_iff_ne_empty.2 h
      simp [h, hne, Y', mem_stepFinset_iff]

/-- Helper: given any subset `T ⊆ stepFinset A s.reach a` with `T.card ≤ k`, pad `T` to a valid
`partialBreakpoint A hk` successor whose `reach` contains `T`. -/
private theorem partialBreakpoint_exists_step_superset {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    (s : BoundedBreakpointState Q k) (a : α) {T : Finset Q}
    (hsub : T ⊆ stepFinset A.toPointedNA s.reach a) (hcard : T.card ≤ k) :
    ∃ t ∈ (partialBreakpoint A hk).step s a, T ⊆ t.reach := by
  classical
  let X' := stepFinset A.toPointedNA s.reach a
  let Y' := (stepFinset A.toPointedNA s.good a).filter (· ∈ A.accept)
  by_cases hle : X'.card ≤ k
  · refine ⟨⟨X', if s.good = ∅ then X' else X' ∩ Y', hle, by
      split_ifs
      · exact subset_rfl
      · exact Finset.inter_subset_left⟩, ?_, hsub⟩
    rw [partialBreakpoint_mem_step_iff]
    refine ⟨by simp [X', hle], fun q => ?_⟩
    by_cases h : s.good = ∅
    · simp [h]
    · have hne : s.good.Nonempty := Finset.nonempty_iff_ne_empty.2 h
      simp [h, hne, Y', mem_stepFinset_iff]
  · have hsdiff : k - T.card ≤ (X' \ T).card := by
      have hle' : k < X'.card := Nat.lt_of_not_ge hle
      rw [Finset.card_sdiff_of_subset hsub]
      dsimp only [X'] at hle' ⊢
      omega
    obtain ⟨D, hDXT, hDcard⟩ := Finset.exists_subset_card_eq hsdiff
    have hdisj : Disjoint T D := Finset.disjoint_of_subset_right hDXT disjoint_sdiff_self_right
    let R := T ∪ D
    have hTR : T ⊆ R := Finset.subset_union_left
    have hRX : R ⊆ X' := Finset.union_subset hsub (hDXT.trans Finset.sdiff_subset)
    have hRcard : R.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hDcard]
      omega
    refine ⟨⟨R, if s.good = ∅ then R else R ∩ Y', hRcard.le, by
      split_ifs
      · exact subset_rfl
      · exact Finset.inter_subset_left⟩, ?_, hTR⟩
    rw [partialBreakpoint_mem_step_iff]
    refine ⟨by simp [X', hle, hRX, hRcard], fun q => ?_⟩
    by_cases h : s.good = ∅
    · simp [h]
    · have hne : s.good.Nonempty := Finset.nonempty_iff_ne_empty.2 h
      simp [h, hne, Y', mem_stepFinset_iff]

/-- Any run of `partialBreakpoint A hk` on `w` has an accepting coBüchi run of `A` inside its
first (`reach`) components. -/
private theorem exists_coBuchi_run_in_partialBreakpoint_run {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) (w : ωSequence α)
    {ρ : ωSequence (BoundedBreakpointState Q k)}
    (hρ : (partialBreakpoint A hk).toPointedNA.IsRunInf w ρ)
    (hAcc : coBuchiCond (partialBreakpoint A hk).accept ρ) :
    ∃ ρA : ωSequence Q, A.toPointedNA.IsRunInf w ρA ∧ (∀ i, ρA i ∈ (ρ i).reach) ∧
      coBuchiCond A.accept ρA := by
  classical
  rw [PointedNA.isRunInf_iff] at hρ
  rw [coBuchiCond_iff, Filter.eventually_atTop] at hAcc
  obtain ⟨N, hN⟩ := hAcc
  have hR0 : (ρ 0).reach = {A.start} := congrArg BoundedBreakpointState.reach hρ.1
  have hRpred : ∀ i q, q ∈ (ρ (i + 1)).reach → ∃ p ∈ (ρ i).reach, q ∈ A.step p (w i) := by
    intro i q hq
    have ⟨hR, _⟩ := (partialBreakpoint_mem_step_iff A hk (ρ i) (ρ (i + 1)) (w i)).1 (hρ.2 i)
    split_ifs at hR
    · rw [hR] at hq; exact mem_stepFinset_iff.1 hq
    · exact mem_stepFinset_iff.1 (hR.1 hq)
  have hGstep : ∀ i q, (ρ i).good.Nonempty → q ∈ (ρ (i + 1)).good →
      (∃ p ∈ (ρ i).good, q ∈ A.step p (w i)) ∧ q ∈ A.accept := by
    intro i q hne hq
    have ⟨_, hG⟩ := (partialBreakpoint_mem_step_iff A hk (ρ i) (ρ (i + 1)) (w i)).1 (hρ.2 i)
    rcases (hG q).1 hq with ⟨he, _⟩ | ⟨_, _, hst, hacc⟩
    · exact absurd he hne.ne_empty
    · exact ⟨hst, hacc⟩
  exact exists_coBuchi_run_of_breakpoint_chain A w
    (fun i => (ρ i).reach) (fun i => (ρ i).good) hR0
    (fun i => (ρ i).good_subset) hRpred hGstep hN

/-- Helper: if a `partialBreakpoint` run tracks an accepting coBüchi run `ρA` of `A` in its
`reach` sets, then the `partialBreakpoint` run is eventually `good`-nonempty. -/
private theorem coBuchiCond_of_partialBreakpoint_tracking {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) (w : ωSequence α)
    {ρ : ωSequence (BoundedBreakpointState Q k)} {ρA : ωSequence Q}
    (hρstep : ∀ i, ρ (i + 1) ∈ (partialBreakpoint A hk).step (ρ i) (w i))
    (hρA : A.toPointedNA.IsRunInf w ρA) (hmemR : ∀ i, ρA i ∈ (ρ i).reach)
    (hAccA : coBuchiCond A.accept ρA) :
    coBuchiCond (partialBreakpoint A hk).accept ρ := by
  rw [PointedNA.isRunInf_iff] at hρA
  rw [coBuchiCond_iff, Filter.eventually_atTop] at hAccA ⊢
  obtain ⟨N, hN⟩ := hAccA
  by_cases hall : ∀ i ≥ N, (ρ i).good.Nonempty
  · exact ⟨N, hall⟩
  · push Not at hall
    obtain ⟨M, hMN, hMe⟩ := hall
    have hgood : ∀ m, ρA (M + 1 + m) ∈ (ρ (M + 1 + m)).good := by
      intro m
      induction m with
      | zero =>
        have ⟨_, hG⟩ := (partialBreakpoint_mem_step_iff A hk (ρ M) (ρ (M + 1)) (w M)).1 (hρstep M)
        rw [Nat.add_zero, hG]
        exact Or.inl ⟨hMe, hmemR (M + 1)⟩
      | succ m ih =>
        have ⟨_, hG⟩ := (partialBreakpoint_mem_step_iff A hk (ρ (M + 1 + m))
          (ρ (M + 1 + (m + 1))) (w (M + 1 + m))).1 (hρstep (M + 1 + m))
        rw [hG]
        exact Or.inr ⟨⟨_, ih⟩, hmemR (M + 1 + (m + 1)),
          ⟨ρA (M + 1 + m), ih, hρA.2 (M + 1 + m)⟩, hN _ (by omega)⟩
    exact ⟨M + 1, fun i hi => by
      have : i = M + 1 + (i - (M + 1)) := by omega
      rw [this]; exact ⟨ρA _, hgood (i - (M + 1))⟩⟩

/-- **Lemma `lem:breakpoint_k` (Part 1, `arXiv:1811.00483`, Section 7.3, `main.tex:1429–1460`)**:
for any `k ≥ 1`, $L(\mathcal{A}_k) = L(\mathcal{A})$. -/
theorem omegaLanguage_partialBreakpoint {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (partialBreakpoint A hk).toPointedNA.omegaLanguage
        (coBuchiCond (partialBreakpoint A hk).accept) =
      A.toPointedNA.omegaLanguage (coBuchiCond A.accept) := by
  classical
  ext w
  change w ∈ (partialBreakpoint A hk).toPointedNA.omegaLanguage
      (coBuchiCond (partialBreakpoint A hk).accept) ↔
    w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept)
  rw [PointedNA.mem_omegaLanguage_iff, PointedNA.mem_omegaLanguage_iff]
  constructor
  · rintro ⟨ρ, hρ, hAcc⟩
    obtain ⟨ρA, hρA, _, hAccA⟩ := exists_coBuchi_run_in_partialBreakpoint_run A hk w hρ hAcc
    exact ⟨ρA, hρA, hAccA⟩
  · rintro ⟨ρA, hρA, hAccA⟩
    have hρA' := PointedNA.isRunInf_iff.1 hρA
    let nextOf (i : ℕ) (p : {s : BoundedBreakpointState Q k // ρA i ∈ s.reach}) :=
      partialBreakpoint_exists_step_superset A hk p.1 (w i)
        (Finset.singleton_subset_iff.2 (mem_stepFinset_iff.2 ⟨ρA i, p.2, hρA'.2 i⟩))
        (by simpa using hk)
    let recSeq : ∀ i : ℕ, {s : BoundedBreakpointState Q k // ρA i ∈ s.reach} :=
      Nat.rec ⟨(partialBreakpoint A hk).start, Finset.mem_singleton.2 hρA'.1⟩
        fun i p => ⟨(nextOf i p).choose, Finset.singleton_subset_iff.1 (nextOf i p).choose_spec.2⟩
    let ρ : ωSequence (BoundedBreakpointState Q k) := ⟨fun i => (recSeq i).1⟩
    have hρstep : ∀ i, ρ (i + 1) ∈ (partialBreakpoint A hk).step (ρ i) (w i) := fun i =>
      (nextOf i (recSeq i)).choose_spec.1
    exact ⟨ρ, PointedNA.isRunInf_iff.2 ⟨rfl, hρstep⟩,
      coBuchiCond_of_partialBreakpoint_tracking A hk w hρstep hρA (fun i => (recSeq i).2) hAccA⟩

/-- **Lemma `lem:breakpoint_k` (Part 2, `arXiv:1811.00483`, Section 7.3, `main.tex:1429–1488`)**:
for any `k ≥ 1`, `A` has coBüchi width `≤ k` if and only if $\mathcal{A}_k$ is GFG. -/
theorem widthInfLe_coBuchi_iff_partialBreakpoint_isGFG {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    A.toPointedNA.WidthInfLe (coBuchiCond A.accept) k ↔
      (partialBreakpoint A hk).toPointedNA.IsGFGOmega
        (coBuchiCond (partialBreakpoint A hk).accept) := by
  classical
  rw [PointedNA.widthInfLe_iff, PointedNA.isGFGOmega_iff]
  simp_rw [PointedNA.isWidthInfWinning_iff, PointedNA.widthStrategy_iff,
    PointedNA.isGFGOmegaStrategy_iff, PointedNA.isRunStrategy_iff]
  constructor
  · rintro ⟨σ, ⟨hσ0, hσcard, hσstep⟩, hσwin⟩
    let nextOf (u : List α) (a : α) (p : {s : BoundedBreakpointState Q k // σ u ⊆ s.reach}) :=
      partialBreakpoint_exists_step_superset A hk p.1 a
        (fun q hq => by
          obtain ⟨r, hr, hstep⟩ := hσstep u a q hq
          exact mem_stepFinset_iff.2 ⟨r, p.2 hr, hstep⟩)
        (hσcard (u ++ [a]))
    let recState : ∀ u : List α, {s : BoundedBreakpointState Q k // σ u ⊆ s.reach} := fun u =>
      List.reverseRecOn u
        ⟨(partialBreakpoint A hk).start, by rw [hσ0]; exact subset_rfl⟩
        fun u a p => ⟨(nextOf u a p).choose, (nextOf u a p).choose_spec.2⟩
    let τ : List α → Option (BoundedBreakpointState Q k) := fun u => some (recState u).1
    have hτstep : ∀ u a t, τ (u ++ [a]) = some t →
        ∃ s, τ u = some s ∧ t ∈ (partialBreakpoint A hk).step s a := by
      intro u a t ht
      simp only [τ, Option.some.injEq] at ht; subst ht
      refine ⟨(recState u).1, rfl, ?_⟩
      dsimp only [recState]; rw [List.reverseRecOn_concat]
      exact (nextOf u a (recState u)).choose_spec.1
    refine ⟨τ, ⟨by simp [τ, recState], hτstep⟩, fun w hw => ?_⟩
    rw [omegaLanguage_partialBreakpoint A hk] at hw
    obtain ⟨ρA, hρA, hρAmem, hAccA⟩ := hσwin w hw
    let ρ : ωSequence (BoundedBreakpointState Q k) := ⟨fun n => (recState (w.take n)).1⟩
    have hρstep : ∀ i, ρ (i + 1) ∈ (partialBreakpoint A hk).step (ρ i) (w i) := by
      intro i
      have htk : τ (w.take i ++ [w i]) = some (ρ (i + 1)) := by
        rw [← omegaSeq_take_succ]; rfl
      obtain ⟨s, hs, hstep⟩ := hτstep (w.take i) (w i) (ρ (i + 1)) htk
      simp only [τ, Option.some.injEq] at hs
      simpa [ρ, ← hs] using hstep
    exact ⟨ρ, fun _ => rfl, coBuchiCond_of_partialBreakpoint_tracking A hk w hρstep hρA
      (fun i => (recState (w.take i)).2 (hρAmem i)) hAccA⟩
  · rintro ⟨τ, ⟨hτ0, hτstep⟩, hτacc⟩
    let σ : List α → Finset Q := fun u =>
      match τ u with
      | none => ∅
      | some s => s.reach
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun w hw => ?_⟩
    · simp [σ, hτ0, partialBreakpoint]
    · intro u
      cases h : τ u with
      | none => simp [σ, h]
      | some s => simpa [σ, h] using s.card_le
    · intro u a q hq
      cases h : τ (u ++ [a]) with
      | none => simp [σ, h] at hq
      | some t =>
        simp only [σ, h] at hq
        obtain ⟨s, hs, hstep⟩ := hτstep u a t h
        have ⟨hR, _⟩ := (partialBreakpoint_mem_step_iff A hk s t a).1 hstep
        simp only [σ, hs]
        split_ifs at hR
        · rw [hR] at hq; exact mem_stepFinset_iff.1 hq
        · exact mem_stepFinset_iff.1 (hR.1 hq)
    · have hw' : w ∈ (partialBreakpoint A hk).toPointedNA.omegaLanguage
          (coBuchiCond (partialBreakpoint A hk).accept) := by
        rwa [omegaLanguage_partialBreakpoint A hk]
      obtain ⟨ρ, hρeq, hAcc⟩ := hτacc w hw'
      have hρrun := (PointedNA.isRunStrategy_iff.2 ⟨hτ0, hτstep⟩).isRunInf_of_eq hρeq
      obtain ⟨ρA, hρA, hmem, hAccA⟩ :=
        exists_coBuchi_run_in_partialBreakpoint_run A hk w hρrun hAcc
      exact ⟨ρA, hρA, fun n => by simpa [σ, hρeq n] using hmem n, hAccA⟩

/-! ### Three-Priority `{0, 1, 2}`-Parity Game for CoBüchi GFG Checking (Section 7.4) -/

/-- Controllable predecessor for Player 0 on `Q₁ × Q₂`: for every letter `a`, Player 0 can choose
a `B`-successor keeping `(stepD q₁ a, q₂')` in `S`. -/
def p2CPre {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (S : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) :=
  {v | ∀ a, ∃ q₂' ∈ stepB v.2 a, (stepD v.1 a, q₂') ∈ S}

theorem mem_p2CPre_iff {Q₁ Q₂ α : Type*} {stepD : Q₁ → α → Q₁} {stepB : Q₂ → α → Set Q₂}
    {S : Set (Q₁ × Q₂)} {v : Q₁ × Q₂} :
    v ∈ p2CPre stepD stepB S ↔ ∀ a, ∃ q₂' ∈ stepB v.2 a, (stepD v.1 a, q₂') ∈ S := by rfl

theorem p2CPre_mono {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂) :
    Monotone (p2CPre stepD stepB) := by
  intro S₁ S₂ h v hv a
  obtain ⟨q₂', hq₂', hmem⟩ := hv a
  exact ⟨q₂', hq₂', h hmem⟩

/-- Three-priority `{0, 1, 2}`-parity monotone operator (`2`: `q₁ ∉ F₁`; `1`: `q₁ ∈ F₁ ∧ q₂ ∉ F₂`;
`0`: `q₁ ∈ F₁ ∧ q₂ ∈ F₂`). -/
def p2Op {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X Y Z : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) :=
  {v | (v.1 ∉ F₁ ∧ v ∈ p2CPre stepD stepB X) ∨
       (v.1 ∈ F₁ ∧ v.2 ∉ F₂ ∧ v ∈ p2CPre stepD stepB Y) ∨
       (v.1 ∈ F₁ ∧ v.2 ∈ F₂ ∧ v ∈ p2CPre stepD stepB Z)}

theorem mem_p2Op_iff {Q₁ Q₂ α : Type*} {stepD : Q₁ → α → Q₁} {stepB : Q₂ → α → Set Q₂}
    {F₁ : Set Q₁} {F₂ : Set Q₂} {X Y Z : Set (Q₁ × Q₂)} {v : Q₁ × Q₂} :
    v ∈ p2Op stepD stepB F₁ F₂ X Y Z ↔
      (v.1 ∉ F₁ ∧ v ∈ p2CPre stepD stepB X) ∨ (v.1 ∈ F₁ ∧ v.2 ∉ F₂ ∧ v ∈ p2CPre stepD stepB Y) ∨
      (v.1 ∈ F₁ ∧ v.2 ∈ F₂ ∧ v ∈ p2CPre stepD stepB Z) := by rfl

theorem p2Op_mono {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Set (Q₁ × Q₂)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (hZ : Z₁ ⊆ Z₂) :
    p2Op stepD stepB F₁ F₂ X₁ Y₁ Z₁ ⊆ p2Op stepD stepB F₁ F₂ X₂ Y₂ Z₂ := by
  intro v hv
  rcases hv with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
  · exact Or.inl ⟨h1, p2CPre_mono stepD stepB hX h⟩
  · exact Or.inr (Or.inl ⟨h1, h2, p2CPre_mono stepD stepB hY h⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, p2CPre_mono stepD stepB hZ h⟩)

/-- Inner greatest fixed point `ν Z. p2Op X Y Z`. -/
def p2Inner {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X Y : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) :=
  OrderHom.gfp ⟨p2Op stepD stepB F₁ F₂ X Y,
    fun _ _ hZ => p2Op_mono stepD stepB F₁ F₂ subset_rfl subset_rfl hZ⟩

theorem p2Inner_eq_p2Op {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X Y : Set (Q₁ × Q₂)) :
    p2Inner stepD stepB F₁ F₂ X Y =
      p2Op stepD stepB F₁ F₂ X Y (p2Inner stepD stepB F₁ F₂ X Y) :=
  (OrderHom.map_gfp ⟨p2Op stepD stepB F₁ F₂ X Y,
    fun _ _ hZ => p2Op_mono stepD stepB F₁ F₂ subset_rfl subset_rfl hZ⟩).symm

theorem le_p2Inner {Q₁ Q₂ α : Type*} {stepD : Q₁ → α → Q₁} {stepB : Q₂ → α → Set Q₂}
    {F₁ : Set Q₁} {F₂ : Set Q₂} {X Y S : Set (Q₁ × Q₂)}
    (h : S ⊆ p2Op stepD stepB F₁ F₂ X Y S) : S ⊆ p2Inner stepD stepB F₁ F₂ X Y :=
  OrderHom.le_gfp _ h

theorem p2Inner_mono {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) {X₁ X₂ Y₁ Y₂ : Set (Q₁ × Q₂)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    p2Inner stepD stepB F₁ F₂ X₁ Y₁ ⊆ p2Inner stepD stepB F₁ F₂ X₂ Y₂ :=
  le_p2Inner ((p2Inner_eq_p2Op stepD stepB F₁ F₂ X₁ Y₁).subset.trans
    (p2Op_mono stepD stepB F₁ F₂ hX hY subset_rfl))

/-- Middle least fixed point `μ Y. ν Z. p2Op X Y Z`. -/
def p2Mid {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) :=
  OrderHom.lfp ⟨p2Inner stepD stepB F₁ F₂ X,
    fun _ _ hY => p2Inner_mono stepD stepB F₁ F₂ subset_rfl hY⟩

theorem p2Mid_eq_p2Inner {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X : Set (Q₁ × Q₂)) :
    p2Inner stepD stepB F₁ F₂ X (p2Mid stepD stepB F₁ F₂ X) = p2Mid stepD stepB F₁ F₂ X :=
  OrderHom.map_lfp ⟨p2Inner stepD stepB F₁ F₂ X,
    fun _ _ hY => p2Inner_mono stepD stepB F₁ F₂ subset_rfl hY⟩

theorem p2Mid_le {Q₁ Q₂ α : Type*} {stepD : Q₁ → α → Q₁} {stepB : Q₂ → α → Set Q₂}
    {F₁ : Set Q₁} {F₂ : Set Q₂} {X S : Set (Q₁ × Q₂)}
    (h : p2Inner stepD stepB F₁ F₂ X S ⊆ S) : p2Mid stepD stepB F₁ F₂ X ⊆ S :=
  OrderHom.lfp_le _ h

theorem p2Mid_mono {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) : Monotone (p2Mid stepD stepB F₁ F₂) := fun _ _ hX =>
  p2Mid_le ((p2Inner_mono stepD stepB F₁ F₂ hX subset_rfl).trans (p2Mid_eq_p2Inner ..).subset)

/-- Outer greatest fixed point `ν X. μ Y. ν Z. p2Op X Y Z`: winning region of Player 0. -/
def p2Win {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) : Set (Q₁ × Q₂) :=
  OrderHom.gfp ⟨p2Mid stepD stepB F₁ F₂, p2Mid_mono stepD stepB F₁ F₂⟩

theorem p2Win_eq_p2Mid {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) :
    p2Win stepD stepB F₁ F₂ = p2Mid stepD stepB F₁ F₂ (p2Win stepD stepB F₁ F₂) :=
  (OrderHom.map_gfp ⟨p2Mid stepD stepB F₁ F₂, p2Mid_mono stepD stepB F₁ F₂⟩).symm

theorem le_p2Win {Q₁ Q₂ α : Type*} {stepD : Q₁ → α → Q₁} {stepB : Q₂ → α → Set Q₂}
    {F₁ : Set Q₁} {F₂ : Set Q₂} {S : Set (Q₁ × Q₂)}
    (h : S ⊆ p2Mid stepD stepB F₁ F₂ S) : S ⊆ p2Win stepD stepB F₁ F₂ :=
  OrderHom.le_gfp _ h

/-- Helper: on a finite type `ι`, `OrderHom.lfp f` equals `f^[card ι + 1] ∅`. -/
private theorem lfp_eq_iterate_card {ι : Type*} [Fintype ι] (f : Set ι →o Set ι) :
    OrderHom.lfp f = f^[Fintype.card ι + 1] ∅ := by
  classical
  let seq (n : ℕ) : Set ι := f^[n] ∅
  have hincr : ∀ n, seq n ⊆ seq (n + 1) := by
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      dsimp only [seq]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact f.mono ih
  have hle_lfp : ∀ n, seq n ⊆ OrderHom.lfp f := by
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      calc f (seq n) ⊆ f (OrderHom.lfp f) := f.mono ih
        _ = OrderHom.lfp f := OrderHom.map_lfp f
  have hstab : ∃ n ≤ Fintype.card ι, seq (n + 1) = seq n := by
    by_contra hall
    push Not at hall
    have hcard : ∀ n ≤ Fintype.card ι + 1, n ≤ (Finset.univ.filter (· ∈ seq n)).card := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt : (Finset.univ.filter (· ∈ seq n)).card <
            (Finset.univ.filter (· ∈ seq (n + 1))).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hincr n hx
          · intro heq
            apply hall n (by omega)
            ext x
            have hx := Finset.ext_iff.1 heq x
            simpa using hx.symm
        have := ih (by omega)
        omega
    have hgt := hcard (Fintype.card ι + 1) le_rfl
    have hle := Finset.card_le_univ (Finset.univ.filter (· ∈ seq (Fintype.card ι + 1)))
    omega
  obtain ⟨n₀, hn₀, hfix⟩ := hstab
  have hfix' : f (seq n₀) = seq n₀ := by
    dsimp only [seq] at hfix ⊢
    rwa [Function.iterate_succ_apply'] at hfix
  have hfix_ge : ∀ m, seq (n₀ + m) = seq n₀ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show n₀ + (m + 1) = (n₀ + m) + 1 from rfl]
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      change f (seq (n₀ + m)) = seq n₀
      rw [ih]; exact hfix'
  have hEq : seq (Fintype.card ι + 1) = seq n₀ := by
    have := hfix_ge (Fintype.card ι + 1 - n₀)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  apply Set.Subset.antisymm
  · change OrderHom.lfp f ⊆ seq (Fintype.card ι + 1)
    rw [hEq]
    exact OrderHom.lfp_le f hfix'.subset
  · exact hle_lfp (Fintype.card ι + 1)

/-- Dual operator for Player 1 on `Q₁ × Q₂`. -/
private def p2DualCPre {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (S : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) :=
  {v | ∃ a, ∀ q₂' ∈ stepB v.2 a, (stepD v.1 a, q₂') ∈ S}

private theorem compl_p2CPre {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (S : Set (Q₁ × Q₂)) : (p2CPre stepD stepB S)ᶜ = p2DualCPre stepD stepB Sᶜ := by
  ext v; simp [p2CPre, p2DualCPre]

private def p2DualOp {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X Y Z : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) :=
  {v | (v.1 ∉ F₁ ∧ v ∈ p2DualCPre stepD stepB X) ∨
       (v.1 ∈ F₁ ∧ v.2 ∉ F₂ ∧ v ∈ p2DualCPre stepD stepB Y) ∨
       (v.1 ∈ F₁ ∧ v.2 ∈ F₂ ∧ v ∈ p2DualCPre stepD stepB Z)}

private theorem compl_p2Op {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) (X Y Z : Set (Q₁ × Q₂)) :
    (p2Op stepD stepB F₁ F₂ X Y Z)ᶜ = p2DualOp stepD stepB F₁ F₂ Xᶜ Yᶜ Zᶜ := by
  ext v
  simp only [Set.mem_compl_iff, p2Op, p2DualOp, Set.mem_ofPred_eq, ← compl_p2CPre]
  by_cases h1 : v.1 ∈ F₁ <;> by_cases h2 : v.2 ∈ F₂ <;> simp [h1, h2]

private theorem p2DualOp_mono {Q₁ Q₂ α : Type*} (stepD : Q₁ → α → Q₁) (stepB : Q₂ → α → Set Q₂)
    (F₁ : Set Q₁) (F₂ : Set Q₂) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Set (Q₁ × Q₂)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (hZ : Z₁ ⊆ Z₂) :
    p2DualOp stepD stepB F₁ F₂ X₁ Y₁ Z₁ ⊆ p2DualOp stepD stepB F₁ F₂ X₂ Y₂ Z₂ := by
  intro v hv
  rcases hv with ⟨h1, a, ha⟩ | ⟨h1, h2, a, ha⟩ | ⟨h1, h2, a, ha⟩
  · exact Or.inl ⟨h1, a, fun q hq => hX (ha q hq)⟩
  · exact Or.inr (Or.inl ⟨h1, h2, a, fun q hq => hY (ha q hq)⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, a, fun q hq => hZ (ha q hq)⟩)

private theorem compl_gfp_eq_lfp {ι : Type*} (f g : Set ι →o Set ι)
    (hdual : ∀ S, (f S)ᶜ = g Sᶜ) :
    (OrderHom.gfp f)ᶜ = OrderHom.lfp g := by
  apply Set.Subset.antisymm
  · rw [Set.compl_subset_comm]
    refine OrderHom.le_gfp f ?_
    rw [← Set.compl_subset_compl, hdual, compl_compl]
    exact (OrderHom.map_lfp g).subset
  · refine OrderHom.lfp_le g ?_
    rw [← hdual, Set.compl_subset_compl]
    exact (OrderHom.map_gfp f).symm.subset

private theorem compl_lfp_eq_gfp {ι : Type*} (f g : Set ι →o Set ι)
    (hdual : ∀ S, (f S)ᶜ = g Sᶜ) :
    (OrderHom.lfp f)ᶜ = OrderHom.gfp g := by
  have h1 := compl_gfp_eq_lfp g f fun S => by
    have hS := hdual Sᶜ
    rw [compl_compl] at hS
    rw [← hS, compl_compl]
  rw [← h1, compl_compl]

private theorem exists_const_tail_of_antitone (f : ℕ → ℕ) (N₀ : ℕ)
    (hstep : ∀ n ≥ N₀, f (n + 1) ≤ f n) :
    ∃ N ≥ N₀, ∀ n ≥ N, f n = f N := by
  have hle : ∀ a b, N₀ ≤ a → a ≤ b → f b ≤ f a := fun a b ha hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hstep (a + d) (by omega)).trans (ih (by omega))
  by_contra hno; push Not at hno
  have hdrop : ∀ m, ∃ n ≥ N₀, f n + m ≤ f N₀ := fun m => by
    induction m with
    | zero => exact ⟨N₀, le_rfl, by omega⟩
    | succ m ih =>
      obtain ⟨n, hn, h1⟩ := ih; obtain ⟨n', hn', hne⟩ := hno n hn
      have := hle n n' hn hn'; exact ⟨n', by omega, by omega⟩
  obtain ⟨n, _, h⟩ := hdrop (f N₀ + 1); omega

/-- **Soundness and completeness of the `{0, 1, 2}`-parity fixed point for coBüchi GFG checking**:
for a complete deterministic coBüchi automaton `D` (`startD, stepD, F₁`) and a complete finite
nondeterministic coBüchi automaton `B` recognizing the same coBüchi language, `(startD, B.start)`
lies in `p2Win` if and only if `B` is GFG. -/
theorem p2Win_iff_isGFGOmega {Q₁ Q₂ α : Type*} [Finite Q₁] [Finite Q₂]
    (startD : Q₁) (stepD : Q₁ → α → Q₁) (F₁ : Set Q₁)
    (B : FinAutomaton Q₂ α) (hcomp : ∀ q a, (B.step q a).Nonempty)
    (hlang : ∀ w : ωSequence α,
      coBuchiCond F₁ ⟨Nat.rec startD fun i q => stepD q (w i)⟩ ↔
        w ∈ B.toPointedNA.omegaLanguage (coBuchiCond B.accept)) :
    (startD, B.start) ∈ p2Win stepD B.step F₁ B.accept ↔
      B.toPointedNA.IsGFGOmega (coBuchiCond B.accept) := by
  classical
  have : Fintype Q₁ := Fintype.ofFinite Q₁
  have : Fintype Q₂ := Fintype.ofFinite Q₂
  rw [PointedNA.isGFGOmega_iff]
  simp_rw [PointedNA.isGFGOmegaStrategy_iff, PointedNA.isRunStrategy_iff]
  let W := p2Win stepD B.step F₁ B.accept
  let fY : Set (Q₁ × Q₂) →o Set (Q₁ × Q₂) :=
    ⟨p2Inner stepD B.step F₁ B.accept W,
      fun _ _ hY => p2Inner_mono stepD B.step F₁ B.accept subset_rfl hY⟩
  constructor
  · intro hW0
    have hWfix : W = OrderHom.lfp fY :=
      (OrderHom.map_gfp ⟨p2Mid stepD B.step F₁ B.accept, p2Mid_mono stepD B.step F₁ B.accept⟩).symm
    let Yseq (r : ℕ) : Set (Q₁ × Q₂) := fY^[r] ∅
    have hW_eq : W = Yseq (Fintype.card (Q₁ × Q₂) + 1) := by
      rw [hWfix, lfp_eq_iterate_card fY]
    have hY_ex : ∀ v ∈ W, ∃ r, v ∈ Yseq (r + 1) := by
      intro v hv; exact ⟨Fintype.card (Q₁ × Q₂), hW_eq ▸ hv⟩
    let rk (v : Q₁ × Q₂) : ℕ := if h : v ∈ W then Nat.find (hY_ex v h) else 0
    have hrk_mem : ∀ v (hv : v ∈ W), v ∈ Yseq (rk v + 1) := fun v hv => by
      simp only [rk, hv, ↓reduceDIte]; exact Nat.find_spec (hY_ex v hv)
    have hrk_le : ∀ v (hv : v ∈ W) r, v ∈ Yseq (r + 1) → rk v ≤ r := fun v hv r hr => by
      simp only [rk, hv, ↓reduceDIte]; exact Nat.find_min' (hY_ex v hv) hr
    have hY_sub_W : ∀ r, Yseq r ⊆ W := by
      intro r
      rw [hWfix]
      induction r with
      | zero => exact Set.empty_subset _
      | succ r ih =>
        dsimp only [Yseq]
        rw [Function.iterate_succ_apply']
        calc fY (Yseq r) ⊆ fY (OrderHom.lfp fY) := fY.mono ih
          _ = OrderHom.lfp fY := OrderHom.map_lfp fY
    have hY_step : ∀ r, Yseq (r + 1) = p2Op stepD B.step F₁ B.accept W (Yseq r) (Yseq (r + 1)) := by
      intro r
      dsimp only [Yseq]
      rw [Function.iterate_succ_apply']
      exact (OrderHom.map_gfp ⟨p2Op stepD B.step F₁ B.accept W (Yseq r),
        fun _ _ hZ => p2Op_mono stepD B.step F₁ B.accept subset_rfl subset_rfl hZ⟩).symm
    have hmove : ∀ v ∈ W, ∀ a, ∃ q₂' ∈ B.step v.2 a,
        let v' := (stepD v.1 a, q₂')
        v' ∈ W ∧
        (v.1 ∈ F₁ → v.2 ∉ B.accept → rk v' < rk v) ∧
        (v.1 ∈ F₁ → v.2 ∈ B.accept → rk v' ≤ rk v) := by
      intro v hv a
      have hmem := hrk_mem v hv
      rw [hY_step (rk v)] at hmem
      rcases hmem with ⟨h1, hpre⟩ | ⟨h1, h2, hpre⟩ | ⟨h1, h2, hpre⟩
      · obtain ⟨q₂', hq₂', hv'⟩ := hpre a
        exact ⟨q₂', hq₂', hv', fun h => absurd h h1, fun h => absurd h h1⟩
      · obtain ⟨q₂', hq₂', hv'⟩ := hpre a
        have hv'W : (stepD v.1 a, q₂') ∈ W := hY_sub_W (rk v) hv'
        have hrk_pos : 0 < rk v := by
          by_contra h0
          have heq0 : rk v = 0 := by omega
          rw [heq0] at hv'
          exact hv'
        obtain ⟨r', hr'⟩ : ∃ r', rk v = r' + 1 := ⟨rk v - 1, by omega⟩
        rw [hr'] at hv'
        have hlt : rk (stepD v.1 a, q₂') < rk v := by
          have := hrk_le _ hv'W r' hv'
          omega
        exact ⟨q₂', hq₂', hv'W, fun _ _ => hlt, fun _ h => absurd h h2⟩
      · obtain ⟨q₂', hq₂', hv'⟩ := hpre a
        have hv'W : (stepD v.1 a, q₂') ∈ W := hY_sub_W (rk v + 1) hv'
        exact ⟨q₂', hq₂', hv'W, fun _ h => absurd h2 h, fun _ _ => hrk_le _ hv'W (rk v) hv'⟩
    let stepPos (v : Q₁ × Q₂) (a : α) : Q₂ :=
      if h : v ∈ W then (hmove v h a).choose else (hcomp v.2 a).choose
    let runPair (u : List α) : Q₁ × Q₂ :=
      u.foldl (fun v a => (stepD v.1 a, stepPos v a)) (startD, B.start)
    have hrunW : ∀ u, runPair u ∈ W := by
      intro u
      induction u using List.reverseRecOn with
      | nil => exact hW0
      | append_singleton u a ih =>
        simp only [runPair, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (stepD (runPair u).1 a, stepPos (runPair u) a) ∈ W
        simp only [stepPos, ih, ↓reduceDIte]
        exact (hmove (runPair u) ih a).choose_spec.2.1
    let σ : List α → Option Q₂ := fun u => some (runPair u).2
    refine ⟨σ, ⟨rfl, fun u a q' hq' => ?_⟩, fun w hw => ?_⟩
    · simp only [σ, Option.some.injEq] at hq'
      subst hq'
      refine ⟨(runPair u).2, rfl, ?_⟩
      simp only [runPair, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change stepPos (runPair u) a ∈ B.step (runPair u).2 a
      simp only [stepPos, hrunW u, ↓reduceDIte]
      exact (hmove (runPair u) (hrunW u) a).choose_spec.1
    · let ρ : ωSequence Q₂ := ⟨fun n => (runPair (w.take n)).2⟩
      have hrunD : ∀ n, (runPair (w.take n)).1 =
          (⟨Nat.rec startD fun i q => stepD q (w i)⟩ : ωSequence Q₁) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [omegaSeq_take_succ]
          simp only [runPair, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change stepD (runPair (w.take n)).1 (w n) = _
          rw [ih]; rfl
      have hDacc : coBuchiCond F₁ ⟨Nat.rec startD fun i q => stepD q (w i)⟩ := (hlang w).2 hw
      rw [coBuchiCond_iff, Filter.eventually_atTop] at hDacc
      obtain ⟨N, hN⟩ := hDacc
      refine ⟨ρ, fun n => rfl, coBuchiCond_iff.2 ?_⟩
      by_contra hnot
      rw [Filter.eventually_atTop] at hnot
      push Not at hnot
      have hdec : ∀ n ≥ N,
          rk (runPair (w.take (n + 1))) ≤ rk (runPair (w.take n)) ∧
          (ρ n ∉ B.accept → rk (runPair (w.take (n + 1))) < rk (runPair (w.take n))) := by
        intro n hn
        have hF1 : (runPair (w.take n)).1 ∈ F₁ := hrunD n ▸ hN n hn
        have hstep : runPair (w.take (n + 1)) =
            (stepD (runPair (w.take n)).1 (w n), stepPos (runPair (w.take n)) (w n)) := by
          dsimp only [runPair]
          rw [omegaSeq_take_succ, List.foldl_append]; rfl
        rw [hstep]
        simp only [stepPos, hrunW (w.take n), ↓reduceDIte]
        have hspec := (hmove (runPair (w.take n)) (hrunW (w.take n)) (w n)).choose_spec.2
        by_cases hF2 : (runPair (w.take n)).2 ∈ B.accept
        · exact ⟨hspec.2.2 hF1 hF2, fun h => absurd hF2 h⟩
        · exact ⟨(hspec.2.1 hF1 hF2).le, fun _ => hspec.2.1 hF1 hF2⟩
      obtain ⟨M, hMN, hconst⟩ := exists_const_tail_of_antitone
        (fun n => rk (runPair (w.take n))) N fun n hn => (hdec n hn).1
      obtain ⟨n', hn', hbad⟩ := hnot M
      have h1 := (hdec n' (by omega)).2 hbad
      rw [hconst (n' + 1) (by omega), hconst n' (by omega)] at h1
      omega
  · intro hGFG
    by_contra hnotW
    let gZ (X Y : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) →o Set (Q₁ × Q₂) :=
      ⟨p2DualOp stepD B.step F₁ B.accept X Y,
        fun _ _ hZ => p2DualOp_mono stepD B.step F₁ B.accept subset_rfl subset_rfl hZ⟩
    let dInner (X Y : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) := OrderHom.lfp (gZ X Y)
    have hdInner_dual : ∀ X Y, (p2Inner stepD B.step F₁ B.accept X Y)ᶜ = dInner Xᶜ Yᶜ := by
      intro X Y
      exact compl_gfp_eq_lfp _ (gZ Xᶜ Yᶜ) (fun S => compl_p2Op stepD B.step F₁ B.accept X Y S)
    have hdInner_mono : ∀ {X₁ X₂ Y₁ Y₂}, X₁ ⊆ X₂ → Y₁ ⊆ Y₂ → dInner X₁ Y₁ ⊆ dInner X₂ Y₂ := by
      intro X₁ X₂ Y₁ Y₂ hX hY
      refine OrderHom.lfp_le (gZ X₁ Y₁) ?_
      calc p2DualOp stepD B.step F₁ B.accept X₁ Y₁ (dInner X₂ Y₂)
          ⊆ p2DualOp stepD B.step F₁ B.accept X₂ Y₂ (dInner X₂ Y₂) :=
            p2DualOp_mono stepD B.step F₁ B.accept hX hY subset_rfl
        _ = dInner X₂ Y₂ := OrderHom.map_lfp (gZ X₂ Y₂)
    let gY (X : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) →o Set (Q₁ × Q₂) :=
      ⟨dInner X, fun _ _ hY => hdInner_mono subset_rfl hY⟩
    let dMid (X : Set (Q₁ × Q₂)) : Set (Q₁ × Q₂) := OrderHom.gfp (gY X)
    have hdMid_dual : ∀ X, (p2Mid stepD B.step F₁ B.accept X)ᶜ = dMid Xᶜ := by
      intro X
      exact compl_lfp_eq_gfp _ (gY Xᶜ) (fun Y => hdInner_dual X Y)
    have hdMid_mono : Monotone dMid := by
      intro X₁ X₂ hX
      refine OrderHom.le_gfp (gY X₂) ?_
      calc dMid X₁ = dInner X₁ (dMid X₁) := (OrderHom.map_gfp (gY X₁)).symm
        _ ⊆ dInner X₂ (dMid X₁) := hdInner_mono hX subset_rfl
    let gX : Set (Q₁ × Q₂) →o Set (Q₁ × Q₂) := ⟨dMid, hdMid_mono⟩
    let U := OrderHom.lfp gX
    have hUeq : Wᶜ = U := compl_gfp_eq_lfp _ gX hdMid_dual
    have hU0 : (startD, B.start) ∈ U := hUeq ▸ hnotW
    let Xseq (r : ℕ) : Set (Q₁ × Q₂) := gX^[r] ∅
    have hU_eq : U = Xseq (Fintype.card (Q₁ × Q₂) + 1) := lfp_eq_iterate_card gX
    have hX_sub_U : ∀ r, Xseq r ⊆ U := by
      intro r
      induction r with
      | zero => exact Set.empty_subset _
      | succ r ih =>
        dsimp only [Xseq]
        rw [Function.iterate_succ_apply']
        calc gX (Xseq r) ⊆ gX U := gX.mono ih
          _ = U := OrderHom.map_lfp gX
    have hX_ex : ∀ v ∈ U, ∃ r, v ∈ Xseq (r + 1) := fun v hv =>
      ⟨Fintype.card (Q₁ × Q₂), hU_eq ▸ hv⟩
    let rkX (v : Q₁ × Q₂) : ℕ := if h : v ∈ U then Nat.find (hX_ex v h) else 0
    have hrkX_mem : ∀ v (hv : v ∈ U), v ∈ Xseq (rkX v + 1) := fun v hv => by
      simp only [rkX, hv, ↓reduceDIte]; exact Nat.find_spec (hX_ex v hv)
    have hrkX_le : ∀ v (hv : v ∈ U) r, v ∈ Xseq (r + 1) → rkX v ≤ r := fun v hv r hr => by
      simp only [rkX, hv, ↓reduceDIte]; exact Nat.find_min' (hX_ex v hv) hr
    have hX_fix : ∀ r, Xseq (r + 1) = dInner (Xseq r) (Xseq (r + 1)) := fun r => by
      dsimp only [Xseq]
      rw [Function.iterate_succ_apply']
      exact (OrderHom.map_gfp (gY (Xseq r))).symm
    let Zseq (r s : ℕ) : Set (Q₁ × Q₂) := (gZ (Xseq r) (Xseq (r + 1)))^[s] ∅
    have hZ_eq : ∀ r, Xseq (r + 1) = Zseq r (Fintype.card (Q₁ × Q₂) + 1) := fun r => by
      rw [hX_fix r]; exact lfp_eq_iterate_card (gZ (Xseq r) (Xseq (r + 1)))
    have hZ_sub_X : ∀ r s, Zseq r s ⊆ Xseq (r + 1) := fun r s => by
      rw [hX_fix r]
      induction s with
      | zero => exact Set.empty_subset _
      | succ s ih =>
        dsimp only [Zseq]
        rw [Function.iterate_succ_apply']
        calc (gZ (Xseq r) (Xseq (r + 1))) (Zseq r s) ⊆ _ := (gZ _ _).mono ih
          _ = dInner (Xseq r) (Xseq (r + 1)) := OrderHom.map_lfp _
    have hZ_ex : ∀ v (hv : v ∈ U), ∃ s, v ∈ Zseq (rkX v) (s + 1) := fun v hv =>
      ⟨Fintype.card (Q₁ × Q₂), hZ_eq (rkX v) ▸ hrkX_mem v hv⟩
    let rkZ (v : Q₁ × Q₂) : ℕ := if h : v ∈ U then Nat.find (hZ_ex v h) else 0
    have hrkZ_mem : ∀ v (hv : v ∈ U), v ∈ Zseq (rkX v) (rkZ v + 1) := fun v hv => by
      simp only [rkZ, hv, ↓reduceDIte]; exact Nat.find_spec (hZ_ex v hv)
    have hrkZ_le : ∀ v (hv : v ∈ U) s, v ∈ Zseq (rkX v) (s + 1) → rkZ v ≤ s :=
      fun v hv s hs => by simp only [rkZ, hv, ↓reduceDIte]; exact Nat.find_min' (hZ_ex v hv) hs
    have hp1Move : ∀ v ∈ U, ∃ a, ∀ q₂' ∈ B.step v.2 a,
        let v' := (stepD v.1 a, q₂')
        v' ∈ U ∧
        (v.1 ∉ F₁ → rkX v' < rkX v) ∧
        (v.1 ∈ F₁ → rkX v' ≤ rkX v) ∧
        (v.1 ∈ F₁ → v.2 ∈ B.accept → rkX v' = rkX v → rkZ v' < rkZ v) := by
      intro v hv
      have hmem : v ∈ p2DualOp stepD B.step F₁ B.accept (Xseq (rkX v)) (Xseq (rkX v + 1))
          (Zseq (rkX v) (rkZ v)) := by
        have h := hrkZ_mem v hv
        dsimp only [Zseq] at h
        rwa [Function.iterate_succ_apply'] at h
      rcases hmem with ⟨h1, a, ha⟩ | ⟨h1, h2, a, ha⟩ | ⟨h1, h2, a, ha⟩
      · refine ⟨a, fun q₂' hq₂' => ?_⟩
        have hv'X := ha q₂' hq₂'
        have hv'U : (stepD v.1 a, q₂') ∈ U := hX_sub_U (rkX v) hv'X
        have hpos : 0 < rkX v := by
          by_contra h0; have : rkX v = 0 := by omega
          rw [this] at hv'X; exact hv'X
        obtain ⟨r', hr'⟩ : ∃ r', rkX v = r' + 1 := ⟨rkX v - 1, by omega⟩
        rw [hr'] at hv'X
        have hlt : rkX (stepD v.1 a, q₂') < rkX v := by
          have := hrkX_le _ hv'U r' hv'X; omega
        exact ⟨hv'U, fun _ => hlt, fun h => absurd h h1, fun h => absurd h h1⟩
      · refine ⟨a, fun q₂' hq₂' => ?_⟩
        have hv'X := ha q₂' hq₂'
        have hv'U : (stepD v.1 a, q₂') ∈ U := hX_sub_U (rkX v + 1) hv'X
        exact ⟨hv'U, fun h => absurd h1 h, fun _ => hrkX_le _ hv'U (rkX v) hv'X,
          fun _ h => absurd h h2⟩
      · refine ⟨a, fun q₂' hq₂' => ?_⟩
        have hv'Z := ha q₂' hq₂'
        have hv'X := hZ_sub_X (rkX v) (rkZ v) hv'Z
        have hv'U : (stepD v.1 a, q₂') ∈ U := hX_sub_U (rkX v + 1) hv'X
        have hleX : rkX (stepD v.1 a, q₂') ≤ rkX v := hrkX_le _ hv'U (rkX v) hv'X
        refine ⟨hv'U, fun h => absurd h1 h, fun _ => hleX, fun _ _ heqX => ?_⟩
        have hposZ : 0 < rkZ v := by
          by_contra h0; have : rkZ v = 0 := by omega
          rw [this] at hv'Z; exact hv'Z
        obtain ⟨s', hs'⟩ : ∃ s', rkZ v = s' + 1 := ⟨rkZ v - 1, by omega⟩
        rw [hs', ← heqX] at hv'Z
        have := hrkZ_le _ hv'U s' hv'Z
        omega
    obtain ⟨σ, ⟨hσ0, hσstep⟩, hσacc⟩ := hGFG
    -- Build adversarial play `(u_n, v_n)` against `σ`, using `hcomp` if `σ` ever stops.
    let stepAdv : {p : List α × (Q₁ × Q₂) // p.2 ∈ U ∧ (∀ q, σ p.1 = some q → p.2.2 = q)} →
        {p : List α × (Q₁ × Q₂) // p.2 ∈ U ∧ (∀ q, σ p.1 = some q → p.2.2 = q)} := fun cur =>
      let u := cur.1.1
      let v := cur.1.2
      let a := (hp1Move v cur.2.1).choose
      match hnext : σ (u ++ [a]) with
      | some q₂' =>
        have hstep : q₂' ∈ B.step v.2 a := by
          obtain ⟨q₂, hq₂, hst⟩ := hσstep u a q₂' hnext
          rwa [cur.2.2 q₂ hq₂]
        ⟨(u ++ [a], (stepD v.1 a, q₂')),
          ((hp1Move v cur.2.1).choose_spec q₂' hstep).1,
          fun q hq => by rw [hnext] at hq; exact Option.some.inj hq⟩
      | none =>
        let q₂' := (hcomp v.2 a).choose
        ⟨(u ++ [a], (stepD v.1 a, q₂')),
          ((hp1Move v cur.2.1).choose_spec q₂' (hcomp v.2 a).choose_spec).1,
          fun q hq => by rw [hnext] at hq; cases hq⟩
    let seq : ℕ → {p : List α × (Q₁ × Q₂) // p.2 ∈ U ∧ (∀ q, σ p.1 = some q → p.2.2 = q)} :=
      Nat.rec ⟨([], (startD, B.start)), hU0, fun q hq => by
        rw [hσ0] at hq; exact Option.some.inj hq⟩ (fun _ => stepAdv)
    let w : ωSequence α := ⟨fun n => (hp1Move (seq n).1.2 (seq n).2.1).choose⟩
    have htake : ∀ n, (seq n).1.1 = w.take n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [omegaSeq_take_succ, ← ih]
        change (stepAdv (seq n)).1.1 = _
        dsimp only [stepAdv]
        split <;> rfl
    have hseqStep : ∀ n, (seq (n + 1)).1.2.1 = stepD (seq n).1.2.1 (w n) ∧
        (seq (n + 1)).1.2.2 ∈ B.step (seq n).1.2.2 (w n) := by
      intro n
      change (stepAdv (seq n)).1.2.1 = _ ∧ (stepAdv (seq n)).1.2.2 ∈ _
      dsimp only [stepAdv]
      split
      · rename_i q₂' hnext
        refine ⟨rfl, ?_⟩
        obtain ⟨q₂, hq₂, hst⟩ := hσstep (seq n).1.1 (w n) q₂' hnext
        have hEq := (seq n).2.2 q₂ hq₂
        exact hEq ▸ hst
      · exact ⟨rfl, (hcomp (seq n).1.2.2 (w n)).choose_spec⟩
    have hrunD : ∀ n, (seq n).1.2.1 =
        (⟨Nat.rec startD fun i q => stepD q (w i)⟩ : ωSequence Q₁) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [(hseqStep n).1, ih]; rfl
    have hspec : ∀ n,
        ((seq n).1.2.1 ∉ F₁ → rkX (seq (n + 1)).1.2 < rkX (seq n).1.2) ∧
        ((seq n).1.2.1 ∈ F₁ → rkX (seq (n + 1)).1.2 ≤ rkX (seq n).1.2) ∧
        ((seq n).1.2.1 ∈ F₁ → (seq n).1.2.2 ∈ B.accept →
          rkX (seq (n + 1)).1.2 = rkX (seq n).1.2 →
          rkZ (seq (n + 1)).1.2 < rkZ (seq n).1.2) := by
      intro n
      have h1 := (hp1Move (seq n).1.2 (seq n).2.1).choose_spec (seq (n + 1)).1.2.2 (hseqStep n).2
      dsimp only at h1
      have heq : (stepD (seq n).1.2.1 (hp1Move (seq n).1.2 (seq n).2.1).choose,
          (seq (n + 1)).1.2.2) = (seq (n + 1)).1.2 :=
        Prod.ext (hseqStep n).1.symm rfl
      rw [heq] at h1
      exact h1.2
    have hXmono : ∀ n, rkX (seq (n + 1)).1.2 ≤ rkX (seq n).1.2 := fun n => by
      by_cases h1 : (seq n).1.2.1 ∈ F₁
      · exact (hspec n).2.1 h1
      · exact ((hspec n).1 h1).le
    -- `w ∈ L(D) = L(B)` because `rkX` cannot strictly drop infinitely often.
    have hDacc : coBuchiCond F₁ ⟨Nat.rec startD fun i q => stepD q (w i)⟩ := by
      rw [coBuchiCond_iff]
      obtain ⟨M, _, hconst⟩ := exists_const_tail_of_antitone
        (fun n => rkX (seq n).1.2) 0 fun n _ => hXmono n
      rw [Filter.eventually_atTop]
      refine ⟨M, fun n hn => ?_⟩
      by_contra hbad
      have hlt := (hspec n).1 (by rwa [hrunD n])
      rw [hconst (n + 1) (by omega), hconst n (by omega)] at hlt
      omega
    obtain ⟨ρB, hρBeq, hBacc⟩ := hσacc w ((hlang w).1 hDacc)
    have hρB_eq_seq : ∀ n, (seq n).1.2.2 = ρB n := fun n =>
      (seq n).2.2 (ρB n) (by rw [htake n]; exact hρBeq n)
    rw [coBuchiCond_iff, Filter.eventually_atTop] at hDacc hBacc
    obtain ⟨N₁, hN₁⟩ := hDacc
    obtain ⟨N₂, hN₂⟩ := hBacc
    obtain ⟨N, hNmax, hXconst⟩ := exists_const_tail_of_antitone
      (fun n => rkX (seq n).1.2) (max N₁ N₂) fun n _ => hXmono n
    have hZdrop : ∀ m, rkZ (seq (N + m)).1.2 + m ≤ rkZ (seq N).1.2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hF1 : (seq (N + m)).1.2.1 ∈ F₁ := hrunD (N + m) ▸ hN₁ (N + m) (by omega)
        have hF2 : (seq (N + m)).1.2.2 ∈ B.accept := hρB_eq_seq (N + m) ▸ hN₂ (N + m) (by omega)
        have hEqX : rkX (seq (N + m + 1)).1.2 = rkX (seq (N + m)).1.2 := by
          rw [hXconst (N + m + 1) (by omega), hXconst (N + m) (by omega)]
        have hltZ := (hspec (N + m)).2.2 hF1 hF2 hEqX
        rw [show N + (m + 1) = N + m + 1 from rfl]
        omega
    have := hZdrop (rkZ (seq N).1.2 + 1)
    omega

end Papers.arxiv_1811_00483

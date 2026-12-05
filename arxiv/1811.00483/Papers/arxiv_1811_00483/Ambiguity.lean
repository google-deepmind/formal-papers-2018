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

public import Papers.arxiv_1811_00483.PartialPowerset

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width versus Ambiguity (Section 4)

This module formalizes Section 4 (`sec:ambig`) of Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`), including ambiguity
classes and all three separating families (Sections 4.1, 4.2, and 4.3).

## Main definitions

* `FinAutomaton.AcceptingRuns`, `FinAutomaton.ambiguity`: accepting runs and ambiguity of a word.
* `FinAutomaton.IsUnambiguous`, `FinAutomaton.IsFinitelyAmbiguous`,
  `FinAutomaton.IsPolynomiallyAmbiguous`, `FinAutomaton.IsExponentiallyAmbiguous`.
* `sec41NFA`: 2-state universal NFA with width `1` and ambiguity $2^{|w|}$ (Section 4.1).
* `sec42NFA`: `(n + 1)`-state unambiguous NFA for $\Sigma^* 0 \Sigma^{n-1}$ (Section 4.2).
* `sec43NFA`: `n`-state Leung (1998) NFA for $(0 + (01^*)^{n-1} 0)^*$ (Section 4.3).

## Main results

* `FinAutomaton.mem_language_iff_ambiguity_pos`, `FinAutomaton.isUnambiguous_of_isDeterministic`.
* `sec41NFA_width_eq_one`, `sec41NFA_ambiguity`, `sec41NFA_exp_not_poly`: Section 4.1.
* `sec42NFA_language`, `sec42NFA_isUnambiguous`, `sec42NFA_dfa_lower_bound`,
  `sec42NFA_width_eq_succ`, `sec42NFA_width_ne_n`: Section 4.2 (including Formalization Note 2
  showing exact width `n + 1`, not `n`).
* `sec43NFA_all_nonempty_reachable`, `sec43NFA_distinguish`, `sec43NFA_dfa_lower_bound`,
  `sec43NFA_width_eq`, `sec43NFA_exp_not_poly`: Section 4.3.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset

universe u v

/-! ### Helper: Exponential Beats Polynomial on `ℕ` -/

private theorem sq_lt_two_pow_add_two (z : ℕ) : z ^ 2 < 2 ^ (z + 2) := by
  induction z with
  | zero => decide
  | succ z ih =>
    rcases z with _ | _ | _ | z
    · decide
    · decide
    · decide
    · have ih' : (z + 3) ^ 2 < 2 ^ (z + 5) := ih
      change (z + 4) ^ 2 < 2 ^ (z + 6)
      have hpow : 2 ^ (z + 6) = 2 ^ (z + 5) * 2 := pow_succ 2 (z + 5)
      have h1 : (z + 4) ^ 2 + (z ^ 2 + 4 * z + 2) = 2 * (z + 3) ^ 2 := by ring
      omega

private theorem exists_pow_two_gt_mul_pow (C B d : ℕ) :
    ∃ m : ℕ, C * (B * m + 1) ^ d < 2 ^ m := by
  set y := C + d * B + d + 1
  set r := y + 5
  refine ⟨2 ^ r, ?_⟩
  have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hB : B + 1 ≤ 2 ^ B := by
    induction B with
    | zero => decide
    | succ b ih => rw [pow_succ]; omega
  have hbase : B * 2 ^ r + 1 ≤ 2 ^ (B + r) := by
    calc
      B * 2 ^ r + 1 ≤ B * 2 ^ r + 2 ^ r := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = (B + 1) * 2 ^ r := by ring
      _ ≤ 2 ^ B * 2 ^ r := Nat.mul_le_mul_right _ hB
      _ = 2 ^ (B + r) := (pow_add 2 B r).symm
  have hpow : (B * 2 ^ r + 1) ^ d ≤ 2 ^ (d * (B + r)) := by
    calc
      (B * 2 ^ r + 1) ^ d ≤ (2 ^ (B + r)) ^ d := Nat.pow_le_pow_left hbase d
      _ = 2 ^ ((B + r) * d) := (pow_mul 2 (B + r) d).symm
      _ = 2 ^ (d * (B + r)) := by rw [Nat.mul_comm]
  have hprod : C * (B * 2 ^ r + 1) ^ d ≤ 2 ^ (C + d * (B + r)) := by
    calc
      C * (B * 2 ^ r + 1) ^ d ≤ 2 ^ C * 2 ^ (d * (B + r)) := Nat.mul_le_mul hC hpow
      _ = 2 ^ (C + d * (B + r)) := (pow_add 2 C _).symm
  have hexp : C + d * (B + r) < 2 ^ r := by
    have h1 : C + d * (B + r) ≤ y + y * r := by
      have hd : d ≤ y := by omega
      have hcb : C + d * B ≤ y := by omega
      have hmul : d * r ≤ y * r := Nat.mul_le_mul_right r hd
      have hdist : d * (B + r) = d * B + d * r := Nat.mul_add d B r
      omega
    have h2 : y + y * r < (y + 3) ^ 2 := by
      have hr : r = y + 5 := rfl
      rw [hr]
      nlinarith
    have h3 : (y + 3) ^ 2 < 2 ^ r := by
      have hr : (y + 3) + 2 = r := by omega
      rw [← hr]
      exact sq_lt_two_pow_add_two (y + 3)
    omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp)

/-! ### Ambiguity of NFAs (Section 4 Definition) -/

namespace FinAutomaton

variable {Q : Type u} {α : Type v}

/-- The type of accepting finite runs of `A` on word `w` (`arXiv:1811.00483`, Section 4). -/
abbrev AcceptingRuns (A : FinAutomaton Q α) (w : List α) : Type u :=
  {r : Fin (w.length + 1) → Q // A.IsRunFin w r ∧ r (Fin.last w.length) ∈ A.accept}

/-- The ambiguity of a word `w` in a finite NFA `A`: the number of distinct accepting runs of `A`
on `w` (`arXiv:1811.00483`, Section 4 Definition). -/
noncomputable def ambiguity [Fintype Q] (A : FinAutomaton Q α) (w : List α) : ℕ := by
  classical
  exact Fintype.card (A.AcceptingRuns w)

/-- A word is accepted by `A` if and only if its ambiguity is non-zero (`arXiv:1811.00483`, L554).
-/
theorem mem_language_iff_ambiguity_pos [Fintype Q] (A : FinAutomaton Q α) (w : List α) :
    w ∈ A.language ↔ 0 < A.ambiguity w := by
  classical
  rw [FinAutomaton.mem_language_iff]
  unfold ambiguity
  rw [Fintype.card_pos_iff]
  constructor
  · rintro ⟨f, hfF, hfmem⟩
    obtain ⟨r, hr, hlast⟩ := PointedNA.mem_evalFrom_singleton_iff_exists_runFinFrom.mp hfmem
    exact ⟨⟨r, PointedNA.isRunFin_iff.mpr hr, hlast ▸ hfF⟩⟩
  · rintro ⟨⟨r, hr, hacc⟩⟩
    exact ⟨r (Fin.last w.length), hacc,
      PointedNA.mem_evalFrom_singleton_iff_exists_runFinFrom.mpr
        ⟨r, PointedNA.isRunFin_iff.mp hr, rfl⟩⟩

/-- An NFA is unambiguous if every word has at most one accepting run (`arXiv:1811.00483`, L554).
-/
def IsUnambiguous [Fintype Q] (A : FinAutomaton Q α) : Prop :=
  ∀ w : List α, A.ambiguity w ≤ 1

/-- Characterization of `FinAutomaton.IsUnambiguous`. -/
theorem isUnambiguous_iff [Fintype Q] {A : FinAutomaton Q α} :
    A.IsUnambiguous ↔ ∀ w : List α, A.ambiguity w ≤ 1 :=
  Iff.rfl

/-- An NFA is finitely ambiguous if ambiguity is uniformly bounded by a constant. -/
def IsFinitelyAmbiguous [Fintype Q] (A : FinAutomaton Q α) : Prop :=
  ∃ C : ℕ, ∀ w : List α, A.ambiguity w ≤ C

/-- An NFA is polynomially ambiguous if ambiguity is bounded by a polynomial in `|w|`. -/
def IsPolynomiallyAmbiguous [Fintype Q] (A : FinAutomaton Q α) : Prop :=
  ∃ C d : ℕ, ∀ w : List α, A.ambiguity w ≤ C * (w.length + 1) ^ d

/-- Characterization of `FinAutomaton.IsPolynomiallyAmbiguous`. -/
theorem isPolynomiallyAmbiguous_iff [Fintype Q] {A : FinAutomaton Q α} :
    A.IsPolynomiallyAmbiguous ↔
      ∃ C d : ℕ, ∀ w : List α, A.ambiguity w ≤ C * (w.length + 1) ^ d :=
  Iff.rfl

/-- An NFA is exponentially ambiguous if ambiguity is bounded by an exponential in `|w|`. -/
def IsExponentiallyAmbiguous [Fintype Q] (A : FinAutomaton Q α) : Prop :=
  ∃ C b : ℕ, ∀ w : List α, A.ambiguity w ≤ C * b ^ w.length

/-- Every finite NFA is at most exponentially ambiguous (`ambiguity w ≤ |Q|^|w|`). -/
theorem isExponentiallyAmbiguous_of_fintype [Fintype Q] (A : FinAutomaton Q α) :
    A.IsExponentiallyAmbiguous := by
  classical
  refine ⟨1, Fintype.card Q, fun w => ?_⟩
  rw [one_mul]
  unfold ambiguity
  have hinj : Function.Injective
      (fun r : A.AcceptingRuns w => fun i : Fin w.length => r.1 i.succ) := by
    intro r₁ r₂ hEq
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ ?_ j
    · exact (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r₁.2.1)).1.trans
        (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r₂.2.1)).1.symm
    · intro i
      exact congrFun hEq i
  have hle := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_fun, Fintype.card_fin] using hle

/-- Every deterministic finite NFA is unambiguous (`arXiv:1811.00483`, L559). -/
theorem isUnambiguous_of_isDeterministic [Fintype Q] {A : FinAutomaton Q α}
    (hdet : A.toPointedNA.IsDeterministic) : A.IsUnambiguous := by
  classical
  have hdet' := PointedNA.isDeterministic_iff.mp hdet
  intro w
  unfold ambiguity
  rw [Fintype.card_le_one_iff]
  intro r₁ r₂
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero =>
    exact (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r₁.2.1)).1.trans
      (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r₂.2.1)).1.symm
  | succ i ih =>
    have h1 := (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r₁.2.1)).2 i
    have h2 := (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r₂.2.1)).2 i
    rw [ih] at h1
    exact hdet' _ _ h1 h2

end FinAutomaton

/-! ### Section 4.1: Width 1, Exponentially Ambiguous -/

/-- The 2-state universal NFA of Section 4.1 (`arXiv:1811.00483`, L561–577). -/
def sec41NFA (α : Type v) : FinAutomaton Bool α where
  start := false
  step _ _ := Set.univ
  accept := Set.univ

/-- `sec41NFA` is universal. -/
theorem sec41NFA_universal (α : Type v) : (sec41NFA α).IsUniversal := by
  have hreach : ∀ w : List α, false ∈ (sec41NFA α).evalFrom {(sec41NFA α).start} w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [sec41NFA, PointedNA.evalFrom_nil]
    | append_singleton w a ih =>
      rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
      exact PointedNA.mem_stepSet.mpr ⟨false, ih, trivial⟩
  rw [FinAutomaton.isUniversal_iff]
  ext w
  rw [FinAutomaton.mem_language_iff]
  exact ⟨fun _ => trivial, fun _ => ⟨false, trivial, hreach w⟩⟩

/-- **Section 4.1 (`arXiv:1811.00483`)**: `sec41NFA` has width `1`. -/
theorem sec41NFA_width_eq_one (α : Type v) : (sec41NFA α).width = 1 := by
  rw [← FinAutomaton.isGFG_iff_width_eq_one, FinAutomaton.isGFG_iff]
  refine ⟨fun _ => some false, FinAutomaton.isGFGStrategy_iff.mpr
    ⟨PointedNA.isRunStrategy_iff.mpr ⟨rfl, fun _ _ q hq => by
      cases hq; exact ⟨false, rfl, trivial⟩⟩,
    fun _ _ => ⟨false, trivial, rfl⟩⟩⟩

/-- **Section 4.1 (`arXiv:1811.00483`)**: every word `w` has exactly `2 ^ w.length` accepting runs
in `sec41NFA`. -/
theorem sec41NFA_ambiguity (α : Type v) (w : List α) :
    (sec41NFA α).ambiguity w = 2 ^ w.length := by
  classical
  unfold FinAutomaton.ambiguity
  let e : (sec41NFA α).AcceptingRuns w ≃ (Fin w.length → Bool) :=
    { toFun := fun r i => r.1 i.succ
      invFun := fun f =>
        ⟨Fin.cons false f,
          PointedNA.isRunFin_iff.mpr (PointedNA.isRunFinFrom_iff.mpr ⟨rfl, fun _ => trivial⟩),
          trivial⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext j
        refine Fin.cases ?_ (fun _ => rfl) j
        exact (PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp r.2.1)).1.symm
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp

/-- **Section 4.1 (`arXiv:1811.00483`)**: `sec41NFA` is exponentially ambiguous and NOT
polynomially ambiguous (for any nonempty alphabet). -/
theorem sec41NFA_exp_not_poly (α : Type v) [Nonempty α] :
    (sec41NFA α).IsExponentiallyAmbiguous ∧ ¬ (sec41NFA α).IsPolynomiallyAmbiguous := by
  refine ⟨(sec41NFA α).isExponentiallyAmbiguous_of_fintype, ?_⟩
  rw [FinAutomaton.isPolynomiallyAmbiguous_iff]
  rintro ⟨C, d, hbound⟩
  obtain ⟨m, hm⟩ := exists_pow_two_gt_mul_pow C 1 d
  let w : List α := List.replicate m (Classical.arbitrary α)
  have h1 := hbound w
  rw [sec41NFA_ambiguity] at h1
  simp only [w, List.length_replicate, one_mul] at h1 hm
  omega

/-! ### Section 4.2: Unambiguous NFA for $\Sigma^* 0 \Sigma^{n-1}$ (and Formalization Note 2) -/

/-- The `(n + 1)`-state unambiguous NFA of Section 4.2 (`arXiv:1811.00483`, L580–605) recognizing
$\Sigma^* 0 \Sigma^{n-1}$ over `Bool` (`false` = `0`, `true` = `1`), for `n ≥ 1`. -/
def sec42NFA (n : ℕ) (hn : 1 ≤ n) : FinAutomaton (Fin (n + 1)) Bool where
  start := 0
  step q c :=
    if q.val = 0 then
      if c then {0} else {0, ⟨1, by omega⟩}
    else if h : q.val + 1 < n + 1 then
      {⟨q.val + 1, h⟩}
    else ∅
  accept := {Fin.last n}

/-- From any nonzero state `q` (`1 ≤ q.val ≤ n`), `evalFrom {q} v` is deterministic: `{q + |v|}`
if `q + |v| ≤ n`, else `∅`. -/
private theorem sec42_evalFrom_pos {n : ℕ} (hn : 1 ≤ n) (q : Fin (n + 1)) (hq : 1 ≤ q.val)
    (v : List Bool) :
    (sec42NFA n hn).evalFrom {q} v =
      if h : q.val + v.length ≤ n then {⟨q.val + v.length, by omega⟩} else ∅ := by
  induction v generalizing q with
  | nil =>
    have hle : q.val + 0 ≤ n := by omega
    simp only [PointedNA.evalFrom_nil, List.length_nil, hle, ↓reduceDIte]
    ext r
    simp [Fin.ext_iff]
  | cons c v ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    have hqne : q ≠ 0 := fun h => by
      have hval := congrArg Fin.val h
      have h0 : (0 : Fin (n + 1)).val = 0 := rfl
      omega
    by_cases hlt : q.val + 1 < n + 1
    · have hst : (sec42NFA n hn).step q c = {⟨q.val + 1, hlt⟩} := by
        have hlt' : q.val < n := by omega
        simp [sec42NFA, hqne, hlt']
      rw [hst, ih ⟨q.val + 1, hlt⟩ (by dsimp only; omega)]
      simp only [List.length_cons]
      by_cases hsum : q.val + 1 + v.length ≤ n
      · have hsum' : q.val + (v.length + 1) ≤ n := by omega
        simp only [hsum, hsum', ↓reduceDIte]
        ext r; simp [Fin.ext_iff]; omega
      · have hsum' : ¬ q.val + (v.length + 1) ≤ n := by omega
        simp only [hsum, hsum', ↓reduceDIte]
    · have hst : (sec42NFA n hn).step q c = ∅ := by
        have hnotlt' : ¬ q.val < n := by omega
        simp [sec42NFA, hqne, hnotlt']
      have hsum' : ¬ q.val + (c :: v).length ≤ n := by simp; omega
      rw [hst, PointedNA.evalFrom_empty]
      simp only [hsum', ↓reduceDIte]

/-- From `0`, reading a word consisting solely of `true` (`1`) stays strictly in `{0}`. -/
private theorem sec42_evalFrom_zero_trues {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (sec42NFA n hn).evalFrom {0} (List.replicate m true) = {0} := by
  induction m with
  | zero => simp [PointedNA.evalFrom_nil]
  | succ m ih =>
    rw [List.replicate_succ, PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    have hstep : (sec42NFA n hn).step 0 true = {0} := by simp [sec42NFA]
    rw [hstep]
    exact ih

/-- **Section 4.2 Language (`arXiv:1811.00483`, L581)**: `sec42NFA n hn` recognizes
$\Sigma^* 0 \Sigma^{n-1}$. -/
theorem sec42NFA_language {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    w ∈ (sec42NFA n hn).language ↔
      ∃ h : n ≤ w.length, w[w.length - n]'(by omega) = false := by
  rw [FinAutomaton.mem_language_iff]
  have hacc : (∃ f ∈ (sec42NFA n hn).accept,
      f ∈ (sec42NFA n hn).evalFrom {(sec42NFA n hn).start} w) ↔
      Fin.last n ∈ (sec42NFA n hn).evalFrom {0} w := by
    simp [sec42NFA]
  rw [hacc]
  clear hacc
  induction w with
  | nil =>
    simp only [PointedNA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil]
    constructor
    · intro h
      have h0 : (Fin.last n).val = (0 : Fin (n + 1)).val := congrArg Fin.val h
      simp at h0
      omega
    · rintro ⟨h, _⟩; omega
  | cons c w ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    cases c with
    | true =>
      have hst : (sec42NFA n hn).step 0 true = {0} := by simp [sec42NFA]
      rw [hst]
      refine ih.trans ⟨?_, ?_⟩
      · rintro ⟨h, hget⟩
        refine ⟨by simp; omega, ?_⟩
        have hpos : (true :: w).length - n = (w.length - n) + 1 := by simp; omega
        have hge : (true :: w)[(true :: w).length - n]'(by simp; omega) =
            (true :: w)[(w.length - n) + 1]'(by simp; omega) := by congr 1
        rw [hge, List.getElem_cons_succ]
        exact hget
      · rintro ⟨h, hget⟩
        by_cases hlen : n ≤ w.length
        · refine ⟨hlen, ?_⟩
          have hpos : (true :: w).length - n = (w.length - n) + 1 := by simp; omega
          have hge : (true :: w)[(true :: w).length - n]'(by simp; omega) =
              (true :: w)[(w.length - n) + 1]'(by simp; omega) := by congr 1
          rw [hge, List.getElem_cons_succ] at hget
          exact hget
        · have heq : (true :: w).length - n = 0 := by simp at h ⊢; omega
          have hge : (true :: w)[(true :: w).length - n]'(by simp; omega) =
              (true :: w)[0]'(by simp) := by congr 1
          rw [hge, List.getElem_cons_zero] at hget
          simp at hget
    | false =>
      have hst : (sec42NFA n hn).step 0 false = {0, ⟨1, by omega⟩} := by simp [sec42NFA]
      rw [hst, PointedNA.mem_evalFrom_iff_exists_mem]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
        ih, sec42_evalFrom_pos hn ⟨1, by omega⟩ le_rfl w]
      constructor
      · rintro (⟨h, hget⟩ | h1)
        · refine ⟨by simp; omega, ?_⟩
          have hpos : (false :: w).length - n = (w.length - n) + 1 := by simp; omega
          have hge : (false :: w)[(false :: w).length - n]'(by simp; omega) =
              (false :: w)[(w.length - n) + 1]'(by simp; omega) := by congr 1
          rw [hge, List.getElem_cons_succ]
          exact hget
        · split_ifs at h1 with hle
          · have hveq : n = 1 + w.length := congrArg Fin.val (Set.mem_singleton_iff.mp h1)
            refine ⟨by simp; omega, ?_⟩
            have hpos : (false :: w).length - n = 0 := by simp; omega
            have hge : (false :: w)[(false :: w).length - n]'(by simp; omega) =
                (false :: w)[0]'(by simp) := by congr 1
            rw [hge, List.getElem_cons_zero]
          · exact h1.elim
      · rintro ⟨h, hget⟩
        by_cases hlen : n ≤ w.length
        · left
          refine ⟨hlen, ?_⟩
          have hpos : (false :: w).length - n = (w.length - n) + 1 := by simp; omega
          have hge : (false :: w)[(false :: w).length - n]'(by simp; omega) =
              (false :: w)[(w.length - n) + 1]'(by simp; omega) := by congr 1
          rw [hge, List.getElem_cons_succ] at hget
          exact hget
        · right
          have hweq : w.length = n - 1 := by simp at h; omega
          have hle : (⟨1, by omega⟩ : Fin (n + 1)).val + w.length ≤ n := by simp; omega
          simp only [hle, ↓reduceDIte, Set.mem_singleton_iff]
          ext; simp; omega

/-- **Section 4.2 Unambiguity (`arXiv:1811.00483`, L603)**: `sec42NFA n hn` is unambiguous. -/
theorem sec42NFA_isUnambiguous {n : ℕ} (hn : 1 ≤ n) : (sec42NFA n hn).IsUnambiguous := by
  classical
  intro w
  unfold FinAutomaton.ambiguity
  rw [Fintype.card_le_one_iff]
  have huniq : ∀ (r : (sec42NFA n hn).AcceptingRuns w) (j : Fin (w.length + 1)),
      (r.1 j).val = if j.val ≤ w.length - n then 0 else j.val - (w.length - n) := by
    intro ⟨r, hr, hacc⟩
    obtain ⟨hr0, hrstep⟩ := PointedNA.isRunFinFrom_iff.mp (PointedNA.isRunFin_iff.mp hr)
    have hstart0 : (sec42NFA n hn).start = 0 := rfl
    rw [hstart0] at hr0
    have hlast : (r (Fin.last w.length)).val = n := congrArg Fin.val (Set.mem_singleton_iff.mp hacc)
    have hstep_pos : ∀ (k : ℕ) (hk : k < w.length), 0 < (r ⟨k, by omega⟩).val →
        (r ⟨k + 1, by omega⟩).val = (r ⟨k, by omega⟩).val + 1 := by
      intro k hk hi
      have hst := hrstep ⟨k, hk⟩
      dsimp only [sec42NFA] at hst
      change r ⟨k + 1, by omega⟩ ∈ _ at hst
      have hne0 : (r ⟨k, by omega⟩).val ≠ 0 := by omega
      simp only [Fin.castSucc_mk, hne0, ↓reduceIte] at hst
      split_ifs at hst with hlt
      · exact congrArg Fin.val (Set.mem_singleton_iff.mp hst)
      · exact hst.elim
    have hstep_zero : ∀ (k : ℕ) (hk : k < w.length), (r ⟨k, by omega⟩).val = 0 →
        (r ⟨k + 1, by omega⟩).val = 0 ∨ (r ⟨k + 1, by omega⟩).val = 1 := by
      intro k hk hi
      have hst := hrstep ⟨k, hk⟩
      dsimp only [sec42NFA] at hst
      change r ⟨k + 1, by omega⟩ ∈ _ at hst
      simp only [Fin.castSucc_mk, hi, ↓reduceIte] at hst
      split_ifs at hst
      · left; exact congrArg Fin.val (Set.mem_singleton_iff.mp hst)
      · rcases hst with h0 | h1
        · left; exact congrArg Fin.val h0
        · right; exact congrArg Fin.val h1
    have hlin : ∀ (a b : ℕ) (hb : b ≤ w.length) (hab : a ≤ b),
        0 < (r ⟨a, by omega⟩).val →
        (r ⟨b, by omega⟩).val = (r ⟨a, by omega⟩).val + (b - a) := by
      intro a b
      induction b with
      | zero =>
        intro hb hab _
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ihb =>
        intro hb hab ha
        by_cases hEq : a = b + 1
        · subst hEq; simp
        · have hprev := ihb (by omega) (by omega) ha
          have hst := hstep_pos b (by omega) (by omega)
          omega
    have hle_idx : ∀ (k : ℕ) (hk : k ≤ w.length), (r ⟨k, by omega⟩).val ≤ k := by
      intro k
      induction k with
      | zero =>
        intro _
        have : r ⟨0, by omega⟩ = 0 := hr0
        rw [this]; simp
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        by_cases h0 : (r ⟨k, by omega⟩).val = 0
        · rcases hstep_zero k (by omega) h0 with h | h <;> omega
        · have hst := hstep_pos k (by omega) (by omega)
          omega
    have hlen : n ≤ w.length := by
      have := hle_idx w.length le_rfl
      have hlast' : (r ⟨w.length, Nat.lt_succ_self _⟩).val = n := hlast
      omega
    have hzero_le : ∀ (j : ℕ) (hj : j ≤ w.length - n), (r ⟨j, by omega⟩).val = 0 := by
      intro j hj
      by_contra hne
      have hlin' := hlin j w.length le_rfl (by omega) (by omega)
      have hlast' : (r ⟨w.length, Nat.lt_succ_self _⟩).val = n := hlast
      omega
    have hdiff_le : ∀ (k : ℕ) (hk : k ≤ w.length),
        (r ⟨k, by omega⟩).val ≤ k - (w.length - n) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hzero_le 0 (Nat.zero_le _)]; omega
      | succ k ihk =>
        intro hk
        by_cases hle : k + 1 ≤ w.length - n
        · rw [hzero_le (k + 1) hle]; omega
        · by_cases hk0 : (r ⟨k, by omega⟩).val = 0
          · rcases hstep_zero k (by omega) hk0 with h | h <;> omega
          · have hst := hstep_pos k (by omega) (by omega)
            have hprev := ihk (by omega)
            have hkgt : w.length - n < k := by
              by_contra hkle
              exact hk0 (hzero_le k (by omega))
            omega
    have hpos_gt : ∀ (j : ℕ) (hj : j ≤ w.length), w.length - n < j →
        (r ⟨j, by omega⟩).val = j - (w.length - n) := by
      intro j hj hgt
      by_contra hne
      have hlt : (r ⟨j, by omega⟩).val < j - (w.length - n) :=
        lt_of_le_of_ne (hdiff_le j hj) hne
      have hstrict : ∀ (k : ℕ) (hk : k ≤ w.length), j ≤ k →
          (r ⟨k, by omega⟩).val < k - (w.length - n) := by
        intro k
        induction k with
        | zero => intro _ hjk; omega
        | succ k ihk =>
          intro hk hjk
          by_cases heq : j = k + 1
          · subst heq; exact hlt
          · have hprev := ihk (by omega) (by omega)
            by_cases hk0 : (r ⟨k, by omega⟩).val = 0
            · rcases hstep_zero k (by omega) hk0 with h | h <;> omega
            · have hst := hstep_pos k (by omega) (by omega)
              omega
      have hbad := hstrict w.length le_rfl hj
      have hlast' : (r ⟨w.length, Nat.lt_succ_self _⟩).val = n := hlast
      omega
    intro j
    split_ifs with hle
    · exact hzero_le j.val hle
    · exact hpos_gt j.val (by omega) (by omega)
  intro r₁ r₂
  apply Subtype.ext
  funext j
  apply Fin.ext
  rw [huniq r₁ j, huniq r₂ j]

/-- Helper: every reachable set from a deterministic automaton's start state is a subsingleton. -/
private theorem det_evalFrom_subsingleton {R : Type u} {α : Type v} (D : FinAutomaton R α)
    (hdet : D.toPointedNA.IsDeterministic) (u : List α) :
    (D.evalFrom {D.start} u).Subsingleton := by
  have hdet' := PointedNA.isDeterministic_iff.mp hdet
  induction u using List.reverseRecOn with
  | nil =>
    rw [PointedNA.evalFrom_nil]
    exact Set.subsingleton_singleton
  | append_singleton u a ih =>
    rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
    intro x hx y hy
    obtain ⟨px, hpx, hxa⟩ := PointedNA.mem_stepSet.mp hx
    obtain ⟨py, hpy, hya⟩ := PointedNA.mem_stepSet.mp hy
    rw [ih hpx hpy] at hxa
    exact hdet' py a hxa hya

/-- **Section 4.2 Minimal DFA Lower Bound (`arXiv:1811.00483`, L603)**: any deterministic
automaton recognizing `L(sec42NFA n hn)` has at least `2 ^ n` states. -/
theorem sec42NFA_dfa_lower_bound {n : ℕ} (hn : 1 ≤ n) {R : Type u} [Fintype R]
    (D : FinAutomaton R Bool) (hdet : D.toPointedNA.IsDeterministic)
    (hlang : D.language = (sec42NFA n hn).language) :
    2 ^ n ≤ Fintype.card R := by
  classical
  have hreach : ∀ f : Fin n → Bool, ∃ r : R, D.evalFrom {D.start} (List.ofFn f) = {r} := by
    intro f
    let tail : List Bool := false :: List.replicate (n - 1) true
    have hmem : List.ofFn f ++ tail ∈ D.language := by
      rw [hlang, sec42NFA_language hn]
      have hlen : (List.ofFn f ++ tail).length = 2 * n := by simp [tail]; omega
      refine ⟨by omega, ?_⟩
      have hidx : (List.ofFn f ++ tail).length - n = n := by omega
      have hget : (List.ofFn f ++ tail)[(List.ofFn f ++ tail).length - n]'(by omega) =
          (List.ofFn f ++ tail)[n]'(by omega) := by congr 1
      rw [hget, List.getElem_append_right (by simp)]
      simp [tail]
    obtain ⟨qF, _, hqF⟩ := FinAutomaton.mem_language_iff.mp hmem
    rw [PointedNA.evalFrom_append] at hqF
    obtain ⟨r, hr, _⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hqF
    have hsub := det_evalFrom_subsingleton D hdet (List.ofFn f)
    exact ⟨r, Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr (hsub hx hr))
      (Set.singleton_subset_iff.mpr hr)⟩
  let φ : (Fin n → Bool) → R := fun f => (hreach f).choose
  have hinj : Function.Injective φ := by
    intro f₁ f₂ hEq
    funext i
    let suf := List.replicate i.val true
    have hiff : ∀ f : Fin n → Bool,
        (List.ofFn f ++ suf) ∈ D.language ↔ f i = false := by
      intro f
      rw [hlang, sec42NFA_language hn]
      have hlen : n ≤ (List.ofFn f ++ suf).length := by simp [suf]
      have hidx : (List.ofFn f ++ suf).length - n = i.val := by simp [suf]
      constructor
      · rintro ⟨_, hget⟩
        have hget' : (List.ofFn f ++ suf)[i.val]'(by simp [suf]; omega) = false := by
          have : (List.ofFn f ++ suf)[(List.ofFn f ++ suf).length - n]'(by omega) =
              (List.ofFn f ++ suf)[i.val]'(by simp [suf]; omega) := by congr 1
          rwa [← this]
        rw [List.getElem_append_left (by simp)] at hget'
        simpa using hget'
      · intro hfi
        refine ⟨hlen, ?_⟩
        have hget : (List.ofFn f ++ suf)[(List.ofFn f ++ suf).length - n]'(by omega) =
            (List.ofFn f ++ suf)[i.val]'(by simp [suf]; omega) := by congr 1
        rw [hget, List.getElem_append_left (by simp)]
        simpa using hfi
    have hsame : (List.ofFn f₁ ++ suf) ∈ D.language ↔ (List.ofFn f₂ ++ suf) ∈ D.language := by
      rw [FinAutomaton.mem_language_iff, FinAutomaton.mem_language_iff,
        PointedNA.evalFrom_append, PointedNA.evalFrom_append,
        (hreach f₁).choose_spec, (hreach f₂).choose_spec]
      change (∃ f ∈ D.accept, f ∈ D.evalFrom {φ f₁} suf) ↔
        ∃ f ∈ D.accept, f ∈ D.evalFrom {φ f₂} suf
      rw [hEq]
    rw [hiff f₁, hiff f₂] at hsame
    cases hf₁ : f₁ i <;> cases hf₂ : f₂ i <;> simp_all
  have hle := Fintype.card_le_of_injective φ hinj
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- **Section 4.2 Exact Width (`arXiv:1811.00483`, Formalization Note 2)**: for every `n ≥ 1`,
`sec42NFA n hn` has width `n + 1` (= `|Q|`), NOT `n` (= `|Q| - 1`). -/
theorem sec42NFA_width_eq_succ {n : ℕ} (hn : 1 ≤ n) :
    (sec42NFA n hn).width = n + 1 := by
  have hle : (sec42NFA n hn).width ≤ n + 1 := by
    simpa only [Fintype.card_fin] using (sec42NFA n hn).width_le_card
  have hnot : ¬ (sec42NFA n hn).width ≤ n := by
    rw [FinAutomaton.width_le_iff, FinAutomaton.widthLe_iff]
    rintro ⟨σ, hwinσ⟩
    obtain ⟨hstrat, hwin⟩ := FinAutomaton.isWidthWinning_iff.mp hwinσ
    obtain ⟨_, hcard, _⟩ := PointedNA.widthStrategy_iff.mp hstrat
    let u : List Bool := List.replicate n false
    have hcard_u : (σ u).card ≤ n := hcard u
    have hnot_univ : σ u ≠ Finset.univ := by
      intro hEq
      rw [hEq, Finset.card_univ, Fintype.card_fin] at hcard_u
      omega
    obtain ⟨i, hi_not⟩ : ∃ i : Fin (n + 1), i ∉ σ u := by
      by_contra hall
      push Not at hall
      exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hreach_suf : ∀ (suf : List Bool) (q : Fin (n + 1)),
        q ∈ σ (u ++ suf) → ∃ p ∈ σ u, q ∈ (sec42NFA n hn).evalFrom {p} suf := by
      intro suf
      induction suf using List.reverseRecOn with
      | nil =>
        intro q hq
        simp only [List.append_nil] at hq
        exact ⟨q, hq, by simp [PointedNA.evalFrom_nil]⟩
      | append_singleton suf a ih =>
        intro q hq
        rw [← List.append_assoc] at hq
        obtain ⟨r, hr, hrq⟩ := (PointedNA.widthStrategy_iff.mp hstrat).2.2 (u ++ suf) a q hq
        obtain ⟨p, hp, hpr⟩ := ih r hr
        refine ⟨p, hp, ?_⟩
        rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
        exact PointedNA.mem_stepSet.mpr ⟨r, hpr, hrq⟩
    by_cases hi0 : i.val = 0
    · let suf : List Bool := false :: List.replicate (n - 1) true
      have hmem : u ++ suf ∈ (sec42NFA n hn).language := by
        rw [sec42NFA_language hn]
        have hlen : (u ++ suf).length = 2 * n := by simp [u, suf]; omega
        refine ⟨by omega, ?_⟩
        have hget : (u ++ suf)[(u ++ suf).length - n]'(by omega) = (u ++ suf)[n]'(by omega) := by
          congr 1; omega
        rw [hget, List.getElem_append_right (by simp [u])]
        simp [u, suf]
      obtain ⟨q, hqσ, hqF⟩ := hwin (u ++ suf) hmem
      have hq_last : q = Fin.last n := hqF
      subst hq_last
      obtain ⟨p, hpσ, hpreach⟩ := hreach_suf suf (Fin.last n) hqσ
      by_cases hp0 : p.val = 0
      · have hpEq : p = i := Fin.ext (hp0.trans hi0.symm)
        exact hi_not (hpEq ▸ hpσ)
      · rw [sec42_evalFrom_pos hn p (by omega) suf] at hpreach
        have hgt : ¬ p.val + suf.length ≤ n := by simp [suf]; omega
        simp only [hgt, ↓reduceDIte] at hpreach
        exact hpreach
    · let suf : List Bool := List.replicate (n - i.val) true
      have hmem : u ++ suf ∈ (sec42NFA n hn).language := by
        rw [sec42NFA_language hn]
        have hlen : (u ++ suf).length = n + (n - i.val) := by simp [u, suf]
        refine ⟨by omega, ?_⟩
        have hget : (u ++ suf)[(u ++ suf).length - n]'(by omega) =
            (u ++ suf)[n - i.val]'(by omega) := by congr 1; omega
        have hlt_u : n - i.val < u.length := by rw [List.length_replicate]; omega
        rw [hget, List.getElem_append_left hlt_u]
        simp [u]
      obtain ⟨q, hqσ, hqF⟩ := hwin (u ++ suf) hmem
      have hq_last : q = Fin.last n := hqF
      subst hq_last
      obtain ⟨p, hpσ, hpreach⟩ := hreach_suf suf (Fin.last n) hqσ
      by_cases hp0 : p.val = 0
      · have hpz : p = 0 := Fin.ext hp0
        rw [hpz, sec42_evalFrom_zero_trues hn] at hpreach
        have h0n : (Fin.last n).val = (0 : Fin (n + 1)).val :=
          congrArg Fin.val (Set.mem_singleton_iff.mp hpreach)
        have h0val : (0 : Fin (n + 1)).val = 0 := rfl
        have hlastval : (Fin.last n).val = n := rfl
        omega
      · rw [sec42_evalFrom_pos hn p (by omega) suf] at hpreach
        split_ifs at hpreach with hle
        · have heq : n = p.val + (n - i.val) := by
            have := congrArg Fin.val (Set.mem_singleton_iff.mp hpreach)
            simpa [suf] using this
          have hpEq : p = i := Fin.ext (by omega)
          exact hi_not (hpEq ▸ hpσ)
        · exact hpreach
  omega

/-- **Formalization Note 2 counterexample (`arXiv:1811.00483`, Section 4.2, L603–605)**:
the `(n + 1)`-state unambiguous NFA for $\Sigma^* 0 \Sigma^{n-1}$ does NOT have width `n`
(its exact width is `n + 1`). -/
theorem sec42NFA_width_ne_n {n : ℕ} (hn : 1 ≤ n) :
    (sec42NFA n hn).width ≠ n := by
  rw [sec42NFA_width_eq_succ hn]
  omega

/-! ### Section 4.3: Leung (1998) NFA — Width `n`, Exponentially Ambiguous -/

/-- The `n`-state NFA of Section 4.3 (`arXiv:1811.00483`, L606–636; Leung 1998) over `Bool`
(`false` = `0`, `true` = `1`), recognizing $(0 + (01^*)^{n-1} 0)^*$ for `n ≥ 2`. -/
def sec43NFA (n : ℕ) (hn : 2 ≤ n) : FinAutomaton (Fin n) Bool where
  start := ⟨0, by omega⟩
  step q c :=
    if q.val = 0 then
      if c then ∅ else {⟨0, by omega⟩, ⟨1, by omega⟩}
    else if c then
      {q}
    else if h : q.val + 1 < n then
      {⟨q.val + 1, h⟩}
    else
      {⟨0, by omega⟩}
  accept := {⟨0, by omega⟩}

/-- Action of `false` (`0`) on any set of states `S` in `sec43NFA n hn`. -/
private theorem sec43_stepSet_false {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) (q : Fin n) :
    q ∈ (sec43NFA n hn).stepSet S false ↔
      (q.val = 0 ∧ (⟨0, by omega⟩ ∈ S ∨ ⟨n - 1, by omega⟩ ∈ S)) ∨
      (0 < q.val ∧ ⟨q.val - 1, by omega⟩ ∈ S) := by
  rw [PointedNA.mem_stepSet]
  constructor
  · rintro ⟨p, hpS, hpq⟩
    dsimp only [sec43NFA] at hpq
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte, Bool.false_eq_true, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpq
      have hpEq : p = ⟨0, by omega⟩ := Fin.ext hp0
      rcases hpq with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl (hpEq ▸ hpS)⟩
      · exact Or.inr ⟨by dsimp only; omega, by simpa [hpEq] using hpS⟩
    · simp only [hp0, ↓reduceIte, Bool.false_eq_true] at hpq
      split_ifs at hpq with hlt
      · have hqEq : q = ⟨p.val + 1, hlt⟩ := Set.mem_singleton_iff.mp hpq
        have hqval : q.val = p.val + 1 := congrArg Fin.val hqEq
        right
        refine ⟨by omega, ?_⟩
        have hpred : (⟨q.val - 1, by omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
        exact hpred ▸ hpS
      · have hqEq : q = ⟨0, by omega⟩ := Set.mem_singleton_iff.mp hpq
        have hpLast : p = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact Or.inl ⟨congrArg Fin.val hqEq, Or.inr (hpLast ▸ hpS)⟩
  · rintro (⟨hq0, h0 | hlast⟩ | ⟨hqpos, hprev⟩)
    · refine ⟨⟨0, by omega⟩, h0, ?_⟩
      have hqEq : q = ⟨0, by omega⟩ := Fin.ext hq0
      simp [sec43NFA, hqEq]
    · refine ⟨⟨n - 1, by omega⟩, hlast, ?_⟩
      have hqEq : q = ⟨0, by omega⟩ := Fin.ext hq0
      have hne0 : n - 1 ≠ 0 := by omega
      have hnotlt : ¬ (n - 1) + 1 < n := by omega
      simp [sec43NFA, hne0, hnotlt, hqEq]
    · refine ⟨⟨q.val - 1, by omega⟩, hprev, ?_⟩
      by_cases h1 : q.val = 1
      · have hqEq : q = ⟨1, by omega⟩ := Fin.ext h1
        have hsub : (⟨q.val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hsub]
        simp [sec43NFA, hqEq]
      · have hne0 : q.val - 1 ≠ 0 := by omega
        have hlt : (q.val - 1) + 1 < n := by omega
        have hqEq : q = ⟨(q.val - 1) + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
        dsimp only [sec43NFA]
        simp only [hne0, ↓reduceIte, Bool.false_eq_true, hlt, ↓reduceDIte, Set.mem_singleton_iff]
        exact hqEq

/-- Action of `true` (`1`) on any set of states `S` in `sec43NFA n hn`: deletes state `0`. -/
private theorem sec43_stepSet_true {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) (q : Fin n) :
    q ∈ (sec43NFA n hn).stepSet S true ↔ 0 < q.val ∧ q ∈ S := by
  rw [PointedNA.mem_stepSet]
  constructor
  · rintro ⟨p, hpS, hpq⟩
    dsimp only [sec43NFA] at hpq
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte] at hpq
      exact hpq.elim
    · simp only [hp0, ↓reduceIte, Set.mem_singleton_iff] at hpq
      subst hpq
      exact ⟨by omega, hpS⟩
  · rintro ⟨hqpos, hqS⟩
    refine ⟨q, hqS, ?_⟩
    have hne0 : q.val ≠ 0 := by omega
    simp [sec43NFA, hne0]

/-- In `sec43NFA n hn`, reading `0^(n-1)` reaches `Set.univ`. -/
private theorem sec43_evalFrom_all_zeros {n : ℕ} (hn : 2 ≤ n) :
    (sec43NFA n hn).evalFrom {⟨0, by omega⟩} (List.replicate (n - 1) false) = Set.univ := by
  have hpref : ∀ m : ℕ, m ≤ n - 1 → ∀ q : Fin n, q.val ≤ m →
      q ∈ (sec43NFA n hn).evalFrom {⟨0, by omega⟩} (List.replicate m false) := by
    intro m
    induction m with
    | zero =>
      intro _ q hq
      have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp [hq0, PointedNA.evalFrom_nil]
    | succ m ih =>
      intro hm q hq
      rw [List.replicate_succ', PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
        sec43_stepSet_false hn]
      by_cases hq0 : q.val = 0
      · exact Or.inl ⟨hq0, Or.inl (ih (by omega) ⟨0, by omega⟩ (Nat.zero_le _))⟩
      · exact Or.inr ⟨by omega, ih (by omega) ⟨q.val - 1, by omega⟩ (by dsimp only; omega)⟩
  ext q
  simp only [Set.mem_univ, iff_true]
  exact hpref (n - 1) le_rfl q (by omega)

/-- **Section 4.3 Reachability**: every nonempty subset `S ⊆ Fin n` is reachable in the subset
construction of `sec43NFA n hn`. -/
theorem sec43NFA_all_nonempty_reachable {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n))
    (_hS : S.Nonempty) :
    ∃ w : List Bool, (sec43NFA n hn).evalFrom {⟨0, by omega⟩} w = (S : Set (Fin n)) := by
  have hwith0 : ∀ (P : Fin n → Prop) [DecidablePred P],
      ∃ w : List Bool, ∀ q : Fin n,
        q ∈ (sec43NFA n hn).evalFrom {⟨0, by omega⟩} w ↔ (q.val = 0 ∨ P q) := by
    intro P _
    have hbuild : ∀ t : ℕ, t ≤ n - 1 →
        ∃ w : List Bool, ∀ q : Fin n,
          q ∈ (sec43NFA n hn).evalFrom {⟨0, by omega⟩} w ↔
            (q.val = 0 ∨ t + 1 ≤ q.val ∨
              ∃ hlt : n - 1 - t + q.val < n, P ⟨n - 1 - t + q.val, hlt⟩) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨List.replicate (n - 1) false, fun q => ?_⟩
        rw [sec43_evalFrom_all_zeros hn]
        simp only [Set.mem_univ, true_iff]
        by_cases hq0 : q.val = 0
        · exact Or.inl hq0
        · exact Or.inr (Or.inl (by omega))
      | succ t ih =>
        intro ht
        obtain ⟨w, hw⟩ := ih (by omega)
        by_cases hbit : P ⟨n - 1 - t, by omega⟩
        · refine ⟨w ++ [false], fun q => ?_⟩
          rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton, sec43_stepSet_false hn]
          by_cases hq0 : q.val = 0
          · simp only [hq0, true_and, lt_self_iff_false, false_and, or_false, true_or, iff_true]
            left
            rw [hw]; exact Or.inl rfl
          · by_cases hq1 : q.val = 1
            · constructor
              · intro _
                right; right
                refine ⟨by omega, ?_⟩
                have hidx : (⟨n - 1 - (t + 1) + q.val, by omega⟩ : Fin n) =
                    ⟨n - 1 - t, by omega⟩ := Fin.ext (by dsimp only; omega)
                rwa [hidx]
              · intro _
                right
                refine ⟨by omega, ?_⟩
                rw [hw]; left; dsimp only; omega
            · simp only [hq0, false_and, false_or, show 0 < q.val by omega, true_and, hw]
              have hne_pred0 : q.val - 1 ≠ 0 := by omega
              simp only [hne_pred0, false_or]
              constructor
              · rintro (hge | ⟨hlt, hP⟩)
                · exact Or.inl (by omega)
                · right
                  refine ⟨by omega, ?_⟩
                  have hidx : (⟨n - 1 - (t + 1) + q.val, by omega⟩ : Fin n) =
                      ⟨n - 1 - t + (q.val - 1), hlt⟩ := Fin.ext (by dsimp only; omega)
                  rwa [hidx]
              · rintro (hge | ⟨hlt, hP⟩)
                · exact Or.inl (by omega)
                · right
                  refine ⟨by omega, ?_⟩
                  have hidx : (⟨n - 1 - t + (q.val - 1), by omega⟩ : Fin n) =
                      ⟨n - 1 - (t + 1) + q.val, hlt⟩ := Fin.ext (by dsimp only; omega)
                  rwa [hidx]
        · refine ⟨w ++ [true, false], fun q => ?_⟩
          rw [PointedNA.evalFrom_append, PointedNA.evalFrom_cons, PointedNA.evalFrom_singleton,
            sec43_stepSet_false hn]
          by_cases hq0 : q.val = 0
          · simp only [hq0, true_and, lt_self_iff_false, false_and, or_false, true_or, iff_true]
            right
            rw [sec43_stepSet_true hn, hw]
            exact ⟨by dsimp only; omega, Or.inr (Or.inl (by dsimp only; omega))⟩
          · by_cases hq1 : q.val = 1
            · constructor
              · rintro (⟨h0, _⟩ | ⟨_, hmem⟩)
                · exact (hq0 h0).elim
                · rw [sec43_stepSet_true hn] at hmem
                  dsimp only at hmem
                  omega
              · rintro (h0 | hge | ⟨hlt, hP⟩)
                · exact (hq0 h0).elim
                · omega
                · exfalso
                  have hidx : (⟨n - 1 - (t + 1) + q.val, hlt⟩ : Fin n) =
                      ⟨n - 1 - t, by omega⟩ := Fin.ext (by dsimp only; omega)
                  exact hbit (hidx ▸ hP)
            · simp only [hq0, false_and, false_or, show 0 < q.val by omega, true_and,
                sec43_stepSet_true hn, show 0 < q.val - 1 by omega, hw]
              have hne_pred0 : q.val - 1 ≠ 0 := by omega
              simp only [hne_pred0, false_or]
              constructor
              · rintro (hge | ⟨hlt, hP⟩)
                · exact Or.inl (by omega)
                · right
                  refine ⟨by omega, ?_⟩
                  have hidx : (⟨n - 1 - (t + 1) + q.val, by omega⟩ : Fin n) =
                      ⟨n - 1 - t + (q.val - 1), hlt⟩ := Fin.ext (by dsimp only; omega)
                  rwa [hidx]
              · rintro (hge | ⟨hlt, hP⟩)
                · exact Or.inl (by omega)
                · right
                  refine ⟨by omega, ?_⟩
                  have hidx : (⟨n - 1 - t + (q.val - 1), by omega⟩ : Fin n) =
                      ⟨n - 1 - (t + 1) + q.val, hlt⟩ := Fin.ext (by dsimp only; omega)
                  rwa [hidx]
    obtain ⟨w, hw⟩ := hbuild (n - 1) le_rfl
    refine ⟨w, fun q => ?_⟩
    rw [hw q]
    have hnotge : ¬ (n - 1) + 1 ≤ q.val := by omega
    simp only [hnotge, false_or, Nat.sub_self, zero_add, q.isLt, exists_true_left, Fin.eta]
  obtain ⟨w, hw⟩ := hwith0 (fun q => q ∈ S)
  by_cases h0S : (⟨0, by omega⟩ : Fin n) ∈ S
  · refine ⟨w, ?_⟩
    ext q
    rw [hw q, Finset.mem_coe]
    constructor
    · rintro (hq0 | hqS)
      · exact (Fin.ext hq0 : q = ⟨0, by omega⟩) ▸ h0S
      · exact hqS
    · exact Or.inr
  · refine ⟨w ++ [true], ?_⟩
    ext q
    rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton, sec43_stepSet_true hn, hw q,
      Finset.mem_coe]
    constructor
    · rintro ⟨hqpos, hq0 | hqS⟩
      · omega
      · exact hqS
    · intro hqS
      have hne0 : q.val ≠ 0 := fun h0 => h0S ((Fin.ext h0 : q = ⟨0, by omega⟩) ▸ hqS)
      exact ⟨by omega, Or.inr hqS⟩

/-- Distinguishing word `u_i` for state `i : Fin n` in `sec43NFA n hn`:
`u_0 = []`, and for `i ≥ 1`, `u_i = 1 (0 1)^{n - 1 - i} 0`. -/
def sec43DistWord {n : ℕ} (i : Fin n) : List Bool :=
  if i.val = 0 then []
  else true :: ((List.replicate (n - 1 - i.val) [false, true]).flatten ++ [false])

/-- **Section 4.3 Distinguishability**: `sec43DistWord i` is accepted from state `q` in
`sec43NFA n hn` if and only if `q = i`. -/
theorem sec43NFA_distinguish {n : ℕ} (hn : 2 ≤ n) (i q : Fin n) :
    sec43DistWord i ∈ (sec43NFA n hn).languageFrom q ↔ q = i := by
  rw [FinAutomaton.mem_languageFrom_iff]
  have hacc : ∀ u : List Bool,
      (∃ f ∈ (sec43NFA n hn).accept, f ∈ (sec43NFA n hn).evalFrom {q} u) ↔
        (⟨0, by omega⟩ : Fin n) ∈ (sec43NFA n hn).evalFrom {q} u := by
    intro u; simp [sec43NFA]
  rw [hacc]
  dsimp only [sec43DistWord]
  split_ifs with hi0
  · rw [PointedNA.evalFrom_nil, Set.mem_singleton_iff]
    have hiEq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hiEq, eq_comm]
  · have hrep : ∀ (k : ℕ) (p : Fin n), 0 < p.val →
        (sec43NFA n hn).evalFrom {p} (List.replicate k [false, true]).flatten =
          if h : p.val + k < n then {⟨p.val + k, h⟩} else ∅ := by
      intro k
      induction k with
      | zero =>
        intro p _
        simp [PointedNA.evalFrom_nil]
      | succ k ih =>
        intro p hp
        rw [List.replicate_succ, List.flatten_cons, PointedNA.evalFrom_append]
        have hstep2 : (sec43NFA n hn).evalFrom {p} [false, true] =
            if h : p.val + 1 < n then {⟨p.val + 1, h⟩} else ∅ := by
          ext r
          rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_singleton, sec43_stepSet_true hn,
            PointedNA.stepSet_singleton]
          dsimp only [sec43NFA]
          have hpne : p.val ≠ 0 := by omega
          simp only [hpne, ↓reduceIte, Bool.false_eq_true]
          by_cases hlt : p.val + 1 < n
          · simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff, and_iff_right_iff_imp]
            rintro rfl; dsimp only; omega
          · simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hrpos hreq
            rw [hreq] at hrpos
            dsimp only at hrpos
            omega
        rw [hstep2]
        by_cases hlt : p.val + 1 < n
        · simp only [hlt, ↓reduceDIte]
          rw [ih ⟨p.val + 1, hlt⟩ (by dsimp only; omega)]
          by_cases hsum : p.val + 1 + k < n
          · have hsum' : p.val + (k + 1) < n := by omega
            simp only [hsum, hsum', ↓reduceDIte]
            ext r; simp [Fin.ext_iff]; omega
          · have hsum' : ¬ p.val + (k + 1) < n := by omega
            simp only [hsum, hsum', ↓reduceDIte]
        · have hsum' : ¬ p.val + (k + 1) < n := by omega
          simp only [hlt, ↓reduceDIte, PointedNA.evalFrom_empty, hsum']
    rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
    have hstep1 : (sec43NFA n hn).stepSet {q} true = if 0 < q.val then {q} else ∅ := by
      ext r
      rw [sec43_stepSet_true hn, Set.mem_singleton_iff]
      split_ifs with hqpos
      · simp only [Set.mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl; exact hqpos
      · simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro hrpos hreq
        exact hqpos (hreq ▸ hrpos)
    rw [hstep1]
    split_ifs with hqpos
    · rw [hrep (n - 1 - i.val) q hqpos]
      split_ifs with hlt
      · rw [sec43_stepSet_false hn]
        simp only [true_and, lt_self_iff_false, false_and, or_false, Set.mem_singleton_iff]
        have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨q.val + (n - 1 - i.val), hlt⟩ := by
          intro hEq
          have := congrArg Fin.val hEq
          dsimp only at this
          omega
        simp only [hne0, false_or, Fin.ext_iff]
        omega
      · simp only [PointedNA.stepSet_empty, Set.mem_empty_iff_false, false_iff]
        intro hqEq
        subst hqEq
        omega
    · simp only [PointedNA.evalFrom_empty, PointedNA.stepSet_empty, Set.mem_empty_iff_false,
        false_iff]
      intro hqEq
      subst hqEq
      omega

/-- **Section 4.3 Minimal DFA Lower Bound (`arXiv:1811.00483`, L635)**: any deterministic
automaton recognizing `L(sec43NFA n hn)` has at least `2 ^ n - 1` states. -/
theorem sec43NFA_dfa_lower_bound {n : ℕ} (hn : 2 ≤ n) {R : Type u} [Fintype R]
    (D : FinAutomaton R Bool) (hdet : D.toPointedNA.IsDeterministic)
    (hlang : D.language = (sec43NFA n hn).language) :
    2 ^ n - 1 ≤ Fintype.card R := by
  classical
  have hreach : ∀ S : {X : Finset (Fin n) // X.Nonempty},
      ∃ w : List Bool, ∃ r : R,
        (sec43NFA n hn).evalFrom {(sec43NFA n hn).start} w = (S.1 : Set (Fin n)) ∧
        D.evalFrom {D.start} w = {r} := by
    intro S
    obtain ⟨w, hw⟩ := sec43NFA_all_nonempty_reachable hn S.1 S.2
    have hw' : (sec43NFA n hn).evalFrom {(sec43NFA n hn).start} w = (S.1 : Set (Fin n)) := hw
    obtain ⟨i, hiS⟩ := S.2
    have hmem : w ++ sec43DistWord i ∈ D.language := by
      rw [hlang, FinAutomaton.mem_language_iff]
      have hdist : sec43DistWord i ∈ (sec43NFA n hn).languageFrom i :=
        (sec43NFA_distinguish hn i i).mpr rfl
      obtain ⟨f, hfF, hfm⟩ := FinAutomaton.mem_languageFrom_iff.mp hdist
      refine ⟨f, hfF, ?_⟩
      rw [PointedNA.evalFrom_append, hw']
      exact PointedNA.evalFrom_mono (Set.singleton_subset_iff.mpr hiS) _ hfm
    obtain ⟨f, _, hfm⟩ := FinAutomaton.mem_language_iff.mp hmem
    rw [PointedNA.evalFrom_append] at hfm
    obtain ⟨r, hr, _⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hfm
    have hsub := det_evalFrom_subsingleton D hdet w
    exact ⟨w, r, hw', Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr (hsub hx hr))
      (Set.singleton_subset_iff.mpr hr)⟩
  let φ : {X : Finset (Fin n) // X.Nonempty} → R := fun S => (hreach S).choose_spec.choose
  have hinj : Function.Injective φ := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    ext i
    have hiff : ∀ S : {X : Finset (Fin n) // X.Nonempty},
        i ∈ S.1 ↔ sec43DistWord i ∈ D.languageFrom (φ S) := by
      intro S
      have hw := (hreach S).choose_spec.choose_spec.1
      have hD := (hreach S).choose_spec.choose_spec.2
      have hmemD : sec43DistWord i ∈ D.languageFrom (φ S) ↔
          (hreach S).choose ++ sec43DistWord i ∈ D.language := by
        rw [FinAutomaton.mem_languageFrom_iff, FinAutomaton.mem_language_iff,
          PointedNA.evalFrom_append, hD]
      rw [hmemD, hlang, FinAutomaton.mem_language_iff, PointedNA.evalFrom_append, hw]
      constructor
      · intro hiS
        obtain ⟨f, hfF, hfm⟩ :=
          FinAutomaton.mem_languageFrom_iff.mp ((sec43NFA_distinguish hn i i).mpr rfl)
        exact ⟨f, hfF, PointedNA.evalFrom_mono (Set.singleton_subset_iff.mpr hiS) _ hfm⟩
      · rintro ⟨f, hfF, hfm⟩
        obtain ⟨q, hqS, hfq⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hfm
        have hqEq : q = i := (sec43NFA_distinguish hn i q).mp
          (FinAutomaton.mem_languageFrom_iff.mpr ⟨f, hfF, hfq⟩)
        exact hqEq ▸ hqS
    rw [hiff S₁, hiff S₂, hEq]
  have hle := Fintype.card_le_of_injective φ hinj
  have hcard_ne : Fintype.card {X : Finset (Fin n) // X.Nonempty} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun X : Finset (Fin n) => X.Nonempty) =
        Finset.univ.erase ∅ := by
      ext X; simp [Finset.nonempty_iff_ne_empty]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  omega

/-- **Section 4.3 Width (`arXiv:1811.00483`, L635)**: for every `n ≥ 2`, `sec43NFA n hn` has
width `n`. -/
theorem sec43NFA_width_eq {n : ℕ} (hn : 2 ≤ n) :
    (sec43NFA n hn).width = n := by
  classical
  have hle : (sec43NFA n hn).width ≤ n := by
    simpa only [Fintype.card_fin] using (sec43NFA n hn).width_le_card
  have hnot : ¬ (sec43NFA n hn).width ≤ n - 1 := by
    intro hsmall
    have hk1 : 1 ≤ n - 1 := by omega
    have hGFG : ((sec43NFA n hn).partialPowerset (n - 1) hk1).IsGFG :=
      (FinAutomaton.width_le_iff_partialPowerset_isGFG (sec43NFA n hn) hk1).mp hsmall
    have hDBP := (FinAutomaton.isGFG_iff_isDBP _).mp hGFG
    obtain ⟨D, hF, hprun, hdet, hDlang⟩ := FinAutomaton.isDBP_iff.mp hDBP
    have hDlang' : D.language = (sec43NFA n hn).language :=
      hDlang.trans (FinAutomaton.language_partialPowerset (sec43NFA n hn) hk1)
    let R := {X : BoundedSubsets (Fin n) (n - 1) // X.1.Nonempty}
    let D' : FinAutomaton R Bool :=
      { start := ⟨D.start, by
          rw [(PointedNA.isPruning_iff.mp hprun).1, FinAutomaton.partialPowerset_start]
          exact Finset.singleton_nonempty _⟩
        step X a := {Y : R | Y.1 ∈ D.step X.1 a}
        accept := {X : R | X.1 ∈ D.accept} }
    have hdet' : D'.toPointedNA.IsDeterministic := by
      rw [PointedNA.isDeterministic_iff]
      intro X a Y₁ h₁ Y₂ h₂
      exact Subtype.ext ((PointedNA.isDeterministic_iff.mp hdet) X.1 a h₁ h₂)
    have hlang' : D'.language = (sec43NFA n hn).language := by
      rw [← hDlang']
      have heval : ∀ (u : List Bool) (X : R),
          X ∈ D'.evalFrom {D'.start} u ↔ X.1 ∈ D.evalFrom {D.start} u := by
        intro u
        induction u using List.reverseRecOn with
        | nil =>
          intro X
          rw [PointedNA.evalFrom_nil, PointedNA.evalFrom_nil, Set.mem_singleton_iff,
            Set.mem_singleton_iff]
          exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        | append_singleton u a ih =>
          intro X
          rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
            PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
            PointedNA.mem_stepSet, PointedNA.mem_stepSet]
          constructor
          · rintro ⟨Y, hY, hYX⟩
            exact ⟨Y.1, (ih Y).mp hY, hYX⟩
          · rintro ⟨Y, hY, hYX⟩
            have hYne : Y.1.Nonempty := by
              obtain ⟨q, hqX⟩ := X.2
              have hstepA := (PointedNA.isPruning_iff.mp hprun).2 Y a hYX
              have hsub := FinAutomaton.partialPowerset_step_subset (sec43NFA n hn) hk1 hstepA hqX
              obtain ⟨p, hpY, _⟩ := PointedNA.mem_finStepSet.mp hsub
              exact ⟨p, hpY⟩
            exact ⟨⟨Y, hYne⟩, (ih ⟨Y, hYne⟩).mpr hY, hYX⟩
      ext u
      rw [FinAutomaton.mem_language_iff, FinAutomaton.mem_language_iff]
      constructor
      · rintro ⟨X, hXF, hXmem⟩
        exact ⟨X.1, hXF, (heval u X).mp hXmem⟩
      · rintro ⟨X, hXF, hXmem⟩
        have hXne : X.1.Nonempty := by
          rw [hF, FinAutomaton.mem_partialPowerset_accept_iff] at hXF
          obtain ⟨q, hqX, _⟩ := hXF
          exact ⟨q, hqX⟩
        exact ⟨⟨X, hXne⟩, hXF, (heval u ⟨X, hXne⟩).mpr hXmem⟩
    have hlow := sec43NFA_dfa_lower_bound hn D' hdet' hlang'
    have hcardR : Fintype.card R = 2 ^ n - 2 := by
      have hbij : Fintype.card R =
          (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ n - 1).card := by
        rw [Fintype.card_subtype]
        refine Finset.card_nbij (fun X => X.1) ?_ ?_ ?_
        · intro X hX
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          exact ⟨hX, X.2⟩
        · intro X _ Y _ hXY; exact Subtype.ext hXY
        · intro S hS
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          exact ⟨⟨S, hS.2⟩, by simp [hS.1], rfl⟩
      rw [hbij]
      have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ n - 1) =
          (Finset.univ.erase (∅ : Finset (Fin n))).erase Finset.univ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.nonempty_iff_ne_empty, and_true]
        constructor
        · rintro ⟨hne, hle⟩
          refine ⟨fun hEq => ?_, hne⟩
          rw [hEq, Finset.card_univ, Fintype.card_fin] at hle
          omega
        · rintro ⟨hneU, hneE⟩
          refine ⟨hneE, ?_⟩
          have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hneU⟩)
          rw [Finset.card_univ, Fintype.card_fin] at hlt
          omega
      rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      · omega
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hcard0 := congrArg Finset.card hEq
        simp at hcard0
        omega
    have hpow2 : 4 ≤ 2 ^ n := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  omega

/-- **Section 4.3 Ambiguity (`arXiv:1811.00483`, L635)**: `sec43NFA n hn` is exponentially
ambiguous and NOT polynomially ambiguous (on `0^{n*m}`, each block of `n` zeros can either stay
at `0` or loop around `0 → 1 → ... → n - 1 → 0`, yielding at least `2^m` accepting runs). -/
theorem sec43NFA_exp_not_poly {n : ℕ} (hn : 2 ≤ n) :
    (sec43NFA n hn).IsExponentiallyAmbiguous ∧ ¬ (sec43NFA n hn).IsPolynomiallyAmbiguous := by
  classical
  refine ⟨(sec43NFA n hn).isExponentiallyAmbiguous_of_fintype, ?_⟩
  rw [FinAutomaton.isPolynomiallyAmbiguous_iff]
  rintro ⟨C, d, hbound⟩
  obtain ⟨m, hm⟩ := exists_pow_two_gt_mul_pow C n d
  let w : List Bool := List.replicate (n * m) false
  have hlen : w.length = n * m := List.length_replicate
  let mkRun (f : Fin m → Bool) : Fin (w.length + 1) → Fin n := fun j =>
    if hlt : j.val < n * m then
      if f ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ hlt)⟩ then
        ⟨j.val % n, Nat.mod_lt _ (by omega)⟩
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  have hrun_valid : ∀ f : Fin m → Bool,
      (sec43NFA n hn).IsRunFin w (mkRun f) ∧
        mkRun f (Fin.last w.length) ∈ (sec43NFA n hn).accept := by
    intro f
    refine ⟨PointedNA.isRunFin_iff.mpr (PointedNA.isRunFinFrom_iff.mpr ⟨?_, ?_⟩), ?_⟩
    · dsimp only [mkRun]
      split_ifs <;> simp [sec43NFA]
    · intro i
      have hi : i.val < n * m := by rw [← hlen]; exact i.isLt
      have hwi : w[i] = false := List.getElem_replicate ..
      rw [hwi]
      have hdiv : i.val / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ hi)
      by_cases hfb : f ⟨i.val / n, hdiv⟩ = true
      · have hcur : mkRun f i.castSucc = ⟨i.val % n, Nat.mod_lt _ (by omega)⟩ := by
          simp [mkRun, hi, hfb]
        rw [hcur]
        by_cases hmod : i.val % n + 1 < n
        · have hdiv_next : (i.val + 1) / n = i.val / n := by
            have h1 : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
            have h2 : i.val + 1 = n * (i.val / n) + (i.val % n + 1) := by omega
            rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
          have hmod_next : (i.val + 1) % n = i.val % n + 1 := by
            have h1 : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
            have h2 : i.val + 1 = n * (i.val / n) + (i.val % n + 1) := by omega
            rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
          have hlt_next : i.val + 1 < n * m := by
            have h1 : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
            have hle : i.val / n + 1 ≤ m := hdiv
            nlinarith
          have hnext : mkRun f i.succ = ⟨i.val % n + 1, hmod⟩ := by
            dsimp only [mkRun]
            simp only [Fin.val_succ, hlt_next, ↓reduceDIte]
            have hfb' : f ⟨(i.val + 1) / n, by omega⟩ = true := by
              convert hfb using 2
              exact Fin.ext hdiv_next
            simp only [hfb', ↓reduceIte, hmod_next]
          rw [hnext]
          dsimp only [sec43NFA]
          by_cases hm0 : i.val % n = 0
          · simp [hm0]
          · simp [hm0, hmod]
        · have hmod_last : i.val % n = n - 1 := by
            have := Nat.mod_lt i.val (by omega : 0 < n); omega
          have hmod_next : (i.val + 1) % n = 0 := by
            have h1 : i.val = n * (i.val / n) + (n - 1) := by
              have := (Nat.div_add_mod i.val n).symm; omega
            have h2 : i.val + 1 = n * (i.val / n + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h2, Nat.mul_mod_right]
          have hnext : mkRun f i.succ = ⟨0, by omega⟩ := by
            dsimp only [mkRun]
            simp only [Fin.val_succ]
            split_ifs
            · exact Fin.ext hmod_next
            · rfl
            · rfl
          rw [hnext]
          dsimp only [sec43NFA]
          have hne0 : i.val % n ≠ 0 := by omega
          simp [hne0, hmod]
      · have hcur : mkRun f i.castSucc = ⟨0, by omega⟩ := by
          simp [mkRun, hi, hfb]
        have hnext : mkRun f i.succ = ⟨0, by omega⟩ := by
          dsimp only [mkRun]
          simp only [Fin.val_succ]
          split_ifs with hlt_n hfb_n
          · by_cases hmod : i.val % n + 1 < n
            · exfalso
              have hdiv_next : (i.val + 1) / n = i.val / n := by
                have h1 : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
                have h2 : i.val + 1 = n * (i.val / n) + (i.val % n + 1) := by omega
                rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
              have : f ⟨(i.val + 1) / n, by omega⟩ = f ⟨i.val / n, hdiv⟩ := by
                congr 1; exact Fin.ext hdiv_next
              rw [this] at hfb_n
              exact hfb hfb_n
            · have hmod_last : i.val % n = n - 1 := by
                have := Nat.mod_lt i.val (by omega : 0 < n); omega
              have h1 : i.val = n * (i.val / n) + (n - 1) := by
                have := (Nat.div_add_mod i.val n).symm; omega
              have h2 : i.val + 1 = n * (i.val / n + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              have hmod0 : (i.val + 1) % n = 0 := by rw [h2, Nat.mul_mod_right]
              exact Fin.ext hmod0
          · rfl
          · rfl
        rw [hcur, hnext]
        simp [sec43NFA]
    · dsimp only [mkRun, sec43NFA]
      have hnotlt : ¬ (Fin.last w.length).val < n * m := by simp [hlen]
      simp only [hnotlt, ↓reduceDIte, Set.mem_singleton_iff]
  let emb : (Fin m → Bool) → (sec43NFA n hn).AcceptingRuns w :=
    fun f => ⟨mkRun f, hrun_valid f⟩
  have hinj : Function.Injective emb := by
    intro f₁ f₂ hEq
    funext b
    have hidx : n * b.val + 1 < n * m := by
      have : b.val + 1 ≤ m := b.isLt
      nlinarith
    have hget := congrFun (congrArg Subtype.val hEq) ⟨n * b.val + 1, by rw [hlen]; omega⟩
    dsimp only [emb, mkRun] at hget
    simp only [hidx, ↓reduceDIte] at hget
    have hdiv : (n * b.val + 1) / n = b.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 1 < n), Nat.add_zero]
    have hmod : (n * b.val + 1) % n = 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hfb1 : (⟨(n * b.val + 1) / n, by omega⟩ : Fin m) = b := Fin.ext hdiv
    simp only [hfb1] at hget
    cases h1 : f₁ b <;> cases h2 : f₂ b
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, hmod] at hget
      omega
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, hmod] at hget
      omega
    · rfl
  have hcard_le : 2 ^ m ≤ (sec43NFA n hn).ambiguity w := by
    unfold FinAutomaton.ambiguity
    have := Fintype.card_le_of_injective emb hinj
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  have h1 := hbound w
  rw [hlen] at h1
  omega

end Papers.arxiv_1811_00483

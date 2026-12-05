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
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Powerset Construction, GFG = DBP, and Incremental Determinisation

This module formalizes Sections 3.2 (`sec:partial`), 3.3, and 3.4 (`sec:progNFA`) of
Denis Kuperberg and Anirban Majumdar, *Computing the Width of Non-deterministic Automata*
(`arXiv:1811.00483`).

## Main definitions

* `BoundedSubsets Q k`: subsets `Q^{\le k}` of `Q` of cardinality at most `k`.
* `FinAutomaton.partialPowerset`: the `k`-subset construction $\mathcal{A}_k$.
* `FinAutomaton.simGameLosing`: the losing set of the $Q \times Q$ simulation safety game.
* `FinAutomaton.prunedOfSimGame`: deterministic automaton extracted from the simulation game.
* `FinAutomaton.incrementalDeterminise`: Algorithm 1 (`alg:incrNFA`).

## Main results

* `FinAutomaton.partialPowersetOne_nonempty_iso` (`rem:A1`): the nonempty states of
  $\mathcal{A}_1$ are isomorphic to $\mathcal{A}$.
* `card_boundedSubsets_le`, `card_boundedSubsets_lt`, `card_boundedSubsets_one_eq` (`lem:sizek`):
  cardinality bounds for $Q^{\le k}$ (with exact equality at $k = 1$ when $\emptyset \in Q^{\le 1}$,
  strict inequality for $2 \le k \le n$ and on nonempty subsets for $1 \le k \le n$).
* `FinAutomaton.language_partialPowerset`, `FinAutomaton.width_le_iff_partialPowerset_isGFG`
  (`lem:AkGFG`): $L(\mathcal{A}_k) = L(\mathcal{A})$ and
  $\mathrm{width}(\mathcal{A}) \le k \iff \mathcal{A}_k$ is GFG.
* `FinAutomaton.isGFGStrategy_iff_leftQuotient` (`lem:quotient`): characterization of GFG
  strategies via left quotients.
* `FinAutomaton.isGFG_iff_isDBP`, `FinAutomaton.simGame_iff_isGFG`,
  `FinAutomaton.prunedOfSimGame_spec` (`thm:loding`): an NFA is GFG iff it is DBP, decided by
  solving the quadratic $Q \times Q$ simulation game and pruning.
* `FinAutomaton.incrementalDeterminise_spec` (`alg:incrNFA`): correctness of incremental
  determinisation.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset

universe u v

/-! ### Bounded Subsets and Size Bounds (Lemma `lem:sizek`) -/

/-- The type `Q^{\le k}` of finite subsets of `Q` of cardinality at most `k`
(`arXiv:1811.00483`, Section 2). -/
abbrev BoundedSubsets (Q : Type u) (k : ℕ) := {X : Finset Q // X.card ≤ k}

/-- Exact cardinality of `Q^{\le k}` as the sum of binomial coefficients
$\sum_{i=0}^k \binom{|Q|}{i}$. -/
theorem card_boundedSubsets_eq_sum (Q : Type u) [Fintype Q] (k : ℕ) :
    Fintype.card (BoundedSubsets Q k) = ∑ i ∈ range (k + 1), (Fintype.card Q).choose i := by
  classical
  have hcard : Fintype.card (BoundedSubsets Q k) =
      (Finset.univ.powerset.filter fun X : Finset Q => X.card ≤ k).card := by
    rw [Fintype.card_subtype]
    rfl
  rw [hcard]
  have hdecomp :
      (Finset.univ.powerset.filter fun X : Finset Q => X.card ≤ k) =
        (range (k + 1)).biUnion (fun i => (Finset.univ : Finset Q).powersetCard i) := by
    ext X
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
      mem_powersetCard]
    constructor
    · intro hle
      exact ⟨X.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, hEq⟩
      omega
  rw [hdecomp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X hXi hXj
    rw [Finset.mem_powersetCard] at hXi hXj
    exact hij (hXi.2.symm.trans hXj.2)

/-- Elementary binomial-factorial bound: $\binom{n}{i} \cdot i! \le n^i$. -/
private theorem choose_mul_factorial_le_pow (n i : ℕ) :
    n.choose i * i.factorial ≤ n ^ i := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.descFactorial_eq_prod_range]
  calc
    ∏ j ∈ range i, (n - j) ≤ ∏ _j ∈ range i, n :=
      Finset.prod_le_prod fun j _ => Nat.sub_le n j
    _ = n ^ i := by simp

/-- Strict binomial-factorial bound for `i = 2` and `1 ≤ n`: $\binom{n}{2} \cdot 2! < n^2$. -/
private theorem choose_two_mul_two_lt_sq {n : ℕ} (hn : 1 ≤ n) :
    n.choose 2 * (2 : ℕ).factorial < n ^ 2 := by
  rw [Nat.choose_two_right, Nat.factorial_two]
  have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  rw [Nat.div_mul_cancel heven, sq]
  have hsub : n - 1 < n := by omega
  exact Nat.mul_lt_mul_of_pos_left hsub (by omega)

/-- Monotonicity of $n^i / i!$ for $i \le k \le n$: $n^i \cdot k! \le n^k \cdot i!$. -/
private theorem pow_mul_factorial_le_of_le {n i k : ℕ} (hik : i ≤ k) (hkn : k ≤ n) :
    n ^ i * k.factorial ≤ n ^ k * i.factorial := by
  induction hik with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : m + 1 ≤ n := by omega
    have hprev := ih (by omega)
    rw [Nat.factorial_succ, pow_succ]
    calc
      n ^ i * ((m + 1) * m.factorial) = (m + 1) * (n ^ i * m.factorial) := by ring
      _ ≤ n * (n ^ m * i.factorial) := Nat.mul_le_mul hm1 hprev
      _ = n ^ m * n * i.factorial := by ring

/-- Exact rational bound for `lem:sizek`: for all `1 ≤ k ≤ |Q|`,
$|Q^{\le k}| \le \frac{|Q|^k}{(k-1)!} + 1$. -/
theorem card_boundedSubsets_le (Q : Type u) [Fintype Q] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card Q) :
    (Fintype.card (BoundedSubsets Q k) : ℚ) ≤
      (Fintype.card Q : ℚ) ^ k / (Nat.factorial (k - 1) : ℚ) + 1 := by
  set n := Fintype.card Q
  rw [card_boundedSubsets_eq_sum]
  have hsum_split :
      (∑ i ∈ range (k + 1), (n.choose i : ℚ)) =
        1 + ∑ i ∈ Ico 1 (k + 1), (n.choose i : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one]
    have hshift :
        (∑ i ∈ range k, (n.choose (i + 1) : ℚ)) =
          ∑ i ∈ Ico 1 (k + 1), (n.choose i : ℚ) := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_range] at hi
        simp only [mem_Ico]; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro j hj
        simp only [Finset.mem_coe, mem_Ico] at hj
        exact ⟨j - 1, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro i _; rfl
    rw [hshift, add_comm]
  rw [Nat.cast_sum, hsum_split]
  have hterm : ∀ i ∈ Ico 1 (k + 1),
      (n.choose i : ℚ) ≤ (n : ℚ) ^ k / (k.factorial : ℚ) := by
    intro i hi
    simp only [mem_Ico] at hi
    have hifac : (0 : ℚ) < (i.factorial : ℚ) := by positivity
    have hkfac : (0 : ℚ) < (k.factorial : ℚ) := by positivity
    rw [le_div_iff₀ hkfac]
    have h1 : (n.choose i : ℚ) * (i.factorial : ℚ) ≤ (n : ℚ) ^ i := by
      exact_mod_cast choose_mul_factorial_le_pow n i
    have h2 : (n : ℚ) ^ i * (k.factorial : ℚ) ≤ (n : ℚ) ^ k * (i.factorial : ℚ) := by
      exact_mod_cast pow_mul_factorial_le_of_le (by omega) hkn
    have h3 : (n.choose i : ℚ) * (k.factorial : ℚ) * (i.factorial : ℚ) ≤
        (n : ℚ) ^ k * (i.factorial : ℚ) := by
      calc
        (n.choose i : ℚ) * (k.factorial : ℚ) * (i.factorial : ℚ) =
            ((n.choose i : ℚ) * (i.factorial : ℚ)) * (k.factorial : ℚ) := by ring
        _ ≤ (n : ℚ) ^ i * (k.factorial : ℚ) := mul_le_mul_of_nonneg_right h1 hkfac.le
        _ ≤ (n : ℚ) ^ k * (i.factorial : ℚ) := h2
    exact le_of_mul_le_mul_right h3 hifac
  have hsum_le :
      ∑ i ∈ Ico 1 (k + 1), (n.choose i : ℚ) ≤
        ∑ _i ∈ Ico 1 (k + 1), ((n : ℚ) ^ k / (k.factorial : ℚ)) :=
    Finset.sum_le_sum hterm
  have hcard_ico : (Ico 1 (k + 1)).card = k := by simp
  rw [Finset.sum_const, hcard_ico, nsmul_eq_mul] at hsum_le
  have hkfac_eq : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hNat : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast hNat
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  have hrhs : (k : ℚ) * ((n : ℚ) ^ k / (k.factorial : ℚ)) =
      (n : ℚ) ^ k / ((k - 1).factorial : ℚ) := by
    rw [hkfac_eq]
    field_simp
  linarith

/-- Strict inequality for `lem:sizek` when `2 ≤ k ≤ |Q|`:
$|Q^{\le k}| < \frac{|Q|^k}{(k-1)!} + 1$. -/
theorem card_boundedSubsets_lt (Q : Type u) [Fintype Q] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card Q) :
    (Fintype.card (BoundedSubsets Q k) : ℚ) <
      (Fintype.card Q : ℚ) ^ k / (Nat.factorial (k - 1) : ℚ) + 1 := by
  set n := Fintype.card Q
  rw [card_boundedSubsets_eq_sum]
  have hsum_split :
      (∑ i ∈ range (k + 1), (n.choose i : ℚ)) =
        1 + ∑ i ∈ Ico 1 (k + 1), (n.choose i : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one]
    have hshift :
        (∑ i ∈ range k, (n.choose (i + 1) : ℚ)) =
          ∑ i ∈ Ico 1 (k + 1), (n.choose i : ℚ) := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_range] at hi
        simp only [mem_Ico]; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro j hj
        simp only [Finset.mem_coe, mem_Ico] at hj
        exact ⟨j - 1, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro i _; rfl
    rw [hshift, add_comm]
  rw [Nat.cast_sum, hsum_split]
  have hterm : ∀ i ∈ Ico 1 (k + 1),
      (n.choose i : ℚ) ≤ (n : ℚ) ^ k / (k.factorial : ℚ) := by
    intro i hi
    simp only [mem_Ico] at hi
    have hifac : (0 : ℚ) < (i.factorial : ℚ) := by positivity
    have hkfac : (0 : ℚ) < (k.factorial : ℚ) := by positivity
    rw [le_div_iff₀ hkfac]
    have h1 : (n.choose i : ℚ) * (i.factorial : ℚ) ≤ (n : ℚ) ^ i := by
      exact_mod_cast choose_mul_factorial_le_pow n i
    have h2 : (n : ℚ) ^ i * (k.factorial : ℚ) ≤ (n : ℚ) ^ k * (i.factorial : ℚ) := by
      exact_mod_cast pow_mul_factorial_le_of_le (by omega) hkn
    have h3 : (n.choose i : ℚ) * (k.factorial : ℚ) * (i.factorial : ℚ) ≤
        (n : ℚ) ^ k * (i.factorial : ℚ) := by
      calc
        (n.choose i : ℚ) * (k.factorial : ℚ) * (i.factorial : ℚ) =
            ((n.choose i : ℚ) * (i.factorial : ℚ)) * (k.factorial : ℚ) := by ring
        _ ≤ (n : ℚ) ^ i * (k.factorial : ℚ) := mul_le_mul_of_nonneg_right h1 hkfac.le
        _ ≤ (n : ℚ) ^ k * (i.factorial : ℚ) := h2
    exact le_of_mul_le_mul_right h3 hifac
  have h2_mem : 2 ∈ Ico 1 (k + 1) := by simp only [mem_Ico]; omega
  have h2_lt : (n.choose 2 : ℚ) < (n : ℚ) ^ k / (k.factorial : ℚ) := by
    have h2fac : (0 : ℚ) < ((2 : ℕ).factorial : ℚ) := by positivity
    have hkfac : (0 : ℚ) < (k.factorial : ℚ) := by positivity
    rw [lt_div_iff₀ hkfac]
    have h1 : (n.choose 2 : ℚ) * ((2 : ℕ).factorial : ℚ) < (n : ℚ) ^ 2 := by
      exact_mod_cast choose_two_mul_two_lt_sq (by omega)
    have h2 : (n : ℚ) ^ 2 * (k.factorial : ℚ) ≤ (n : ℚ) ^ k * ((2 : ℕ).factorial : ℚ) := by
      exact_mod_cast pow_mul_factorial_le_of_le hk2 hkn
    have h3 : (n.choose 2 : ℚ) * (k.factorial : ℚ) * ((2 : ℕ).factorial : ℚ) <
        (n : ℚ) ^ k * ((2 : ℕ).factorial : ℚ) := by
      calc
        (n.choose 2 : ℚ) * (k.factorial : ℚ) * ((2 : ℕ).factorial : ℚ) =
            ((n.choose 2 : ℚ) * ((2 : ℕ).factorial : ℚ)) * (k.factorial : ℚ) := by ring
        _ < (n : ℚ) ^ 2 * (k.factorial : ℚ) := mul_lt_mul_of_pos_right h1 hkfac
        _ ≤ (n : ℚ) ^ k * ((2 : ℕ).factorial : ℚ) := h2
    exact lt_of_mul_lt_mul_right h3 h2fac.le
  have hsum_lt :
      ∑ i ∈ Ico 1 (k + 1), (n.choose i : ℚ) <
        ∑ _i ∈ Ico 1 (k + 1), ((n : ℚ) ^ k / (k.factorial : ℚ)) :=
    Finset.sum_lt_sum hterm ⟨2, h2_mem, h2_lt⟩
  have hcard_ico : (Ico 1 (k + 1)).card = k := by simp
  rw [Finset.sum_const, hcard_ico, nsmul_eq_mul] at hsum_lt
  have hkfac_eq : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hNat : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast hNat
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  have hrhs : (k : ℚ) * ((n : ℚ) ^ k / (k.factorial : ℚ)) =
      (n : ℚ) ^ k / ((k - 1).factorial : ℚ) := by
    rw [hkfac_eq]
    field_simp
  linarith

/-- **Formalization note witness (`lem:sizek`)**: at `k = 1`, when `∅ ∈ Q^{\le 1}`,
$|Q^{\le 1}| = |Q| + 1 = \frac{|Q|^1}{0!} + 1$, so the strict inequality `<` of Lemma `lem:sizek`
fails at `k = 1` (equality holds instead, while strict `<` holds for all `2 ≤ k ≤ |Q|` and on
nonempty subsets for all `1 ≤ k ≤ |Q|`). -/
theorem card_boundedSubsets_one_eq (Q : Type u) [Fintype Q] :
    (Fintype.card (BoundedSubsets Q 1) : ℚ) =
      (Fintype.card Q : ℚ) ^ 1 / (Nat.factorial (1 - 1) : ℚ) + 1 := by
  rw [card_boundedSubsets_eq_sum]
  simp [Finset.sum_range_succ, add_comm]

/-- On nonempty subsets `Q^{\le k} \setminus \{\emptyset\}`, strict inequality `<` holds for all
`1 ≤ k ≤ |Q|`. -/
theorem card_nonempty_boundedSubsets_lt (Q : Type u) [Fintype Q] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card Q) :
    (Fintype.card {X : BoundedSubsets Q k // X.1.Nonempty} : ℚ) <
      (Fintype.card Q : ℚ) ^ k / (Nat.factorial (k - 1) : ℚ) + 1 := by
  classical
  have hlt_all : Fintype.card {X : BoundedSubsets Q k // X.1.Nonempty} <
      Fintype.card (BoundedSubsets Q k) := by
    rw [Fintype.card_subtype]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro hEq
    have hmem : (⟨∅, by simp⟩ : BoundedSubsets Q k) ∈ Finset.univ := Finset.mem_univ _
    rw [← hEq, Finset.mem_filter] at hmem
    exact Finset.not_nonempty_empty hmem.2
  have hle := card_boundedSubsets_le Q hk1 hkn
  have hltQ : (Fintype.card {X : BoundedSubsets Q k // X.1.Nonempty} : ℚ) <
      (Fintype.card (BoundedSubsets Q k) : ℚ) := by exact_mod_cast hlt_all
  linarith

/-! ### Partial Powerset Construction $\mathcal{A}_k$ (Section 3.2) -/

namespace FinAutomaton

variable {Q : Type u} {α : Type v}

/-- The `k`-subset (partial powerset) construction $\mathcal{A}_k$ (`arXiv:1811.00483`,
Section 3.2). -/
noncomputable def partialPowerset [Fintype Q] (A : FinAutomaton Q α) (k : ℕ) (hk : 1 ≤ k) :
    FinAutomaton (BoundedSubsets Q k) α where
  start := ⟨{A.start}, by simpa using hk⟩
  step X a :=
    let S := A.toPointedNA.finStepSet X.1 a
    if h : S.card ≤ k then
      {⟨S, h⟩}
    else
      {Y : BoundedSubsets Q k | Y.1 ⊆ S ∧ Y.1.card = k}
  accept := {X : BoundedSubsets Q k | ∃ q ∈ X.1, q ∈ A.accept}

@[simp]
theorem partialPowerset_start [Fintype Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (A.partialPowerset k hk).start = ⟨{A.start}, by simpa using hk⟩ := by
  rfl

/-- Acceptance characterization for `FinAutomaton.partialPowerset`. -/
theorem mem_partialPowerset_accept_iff [Fintype Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    {X : BoundedSubsets Q k} :
    X ∈ (A.partialPowerset k hk).accept ↔ ∃ q ∈ X.1, q ∈ A.accept :=
  Iff.rfl

/-- Step characterization for `FinAutomaton.partialPowerset`. -/
theorem partialPowerset_step_eq [Fintype Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    (X : BoundedSubsets Q k) (a : α) :
    (A.partialPowerset k hk).step X a =
      let S := A.toPointedNA.finStepSet X.1 a
      if h : S.card ≤ k then {⟨S, h⟩} else {Y : BoundedSubsets Q k | Y.1 ⊆ S ∧ Y.1.card = k} := by
  rfl

/-- The partial powerset automaton $\mathcal{A}_k$ is always complete (`IsComplete`). -/
theorem partialPowerset_isComplete [Fintype Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (A.partialPowerset k hk).toPointedNA.IsComplete := by
  rw [PointedNA.isComplete_iff]
  intro X a
  dsimp only [partialPowerset]
  split_ifs with h
  · exact ⟨⟨A.toPointedNA.finStepSet X.1 a, h⟩, Set.mem_singleton _⟩
  · have hlt : k ≤ (A.toPointedNA.finStepSet X.1 a).card := by omega
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hlt
    exact ⟨⟨Y, hYcard.le⟩, hYsub, hYcard⟩

/-- Every transition `X →ᵃ Y` in $\mathcal{A}_k$ satisfies `Y ⊆ Δ(X, a)`. -/
theorem partialPowerset_step_subset [Fintype Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    {X Y : BoundedSubsets Q k} {a : α}
    (hY : Y ∈ (A.partialPowerset k hk).step X a) :
    Y.1 ⊆ A.toPointedNA.finStepSet X.1 a := by
  dsimp only [partialPowerset] at hY
  split_ifs at hY with h
  · rw [Set.mem_singleton_iff.mp hY]
  · exact hY.1

/-- Given any `Y₀ ⊆ Δ(X, a)` with `|Y₀| ≤ k`, there exists `Y ∈ Δ'(X, a)` in $\mathcal{A}_k$
with `Y₀ ⊆ Y`. -/
theorem exists_partialPowerset_step_superset [Fintype Q] (A : FinAutomaton Q α) {k : ℕ}
    (hk : 1 ≤ k) (X : BoundedSubsets Q k) (a : α) {Y₀ : Finset Q}
    (hsub : Y₀ ⊆ A.toPointedNA.finStepSet X.1 a) (hcard : Y₀.card ≤ k) :
    ∃ Y ∈ (A.partialPowerset k hk).step X a, Y₀ ⊆ Y.1 := by
  classical
  dsimp only [partialPowerset]
  split_ifs with h
  · exact ⟨⟨A.toPointedNA.finStepSet X.1 a, h⟩, Set.mem_singleton _, hsub⟩
  · set S := A.toPointedNA.finStepSet X.1 a
    have hdiff : k - Y₀.card ≤ (S \ Y₀).card := by
      have hdisj : (S \ Y₀).card + Y₀.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hdiff
    have hdisjYZ : Disjoint Y₀ Z :=
      Finset.disjoint_of_subset_right hZsub disjoint_sdiff_self_right
    have hcardU : (Y₀ ∪ Z).card = k := by
      rw [Finset.card_union_of_disjoint hdisjYZ, hZcard]
      omega
    have hsubU : Y₀ ∪ Z ⊆ S :=
      Finset.union_subset hsub (hZsub.trans Finset.sdiff_subset)
    exact ⟨⟨Y₀ ∪ Z, hcardU.le⟩, ⟨hsubU, hcardU⟩, Finset.subset_union_left⟩

/-- **Remark `rem:A1` (`arXiv:1811.00483`)**: the nonempty states of $\mathcal{A}_1$ are in
bijection with `Q` via `q ↦ {q}`, preserving initial state, acceptance, and transitions. -/
noncomputable def partialPowersetOneNonemptyEquiv :
    Q ≃ {X : BoundedSubsets Q 1 // X.1.Nonempty} where
  toFun q := ⟨⟨{q}, by simp⟩, Finset.singleton_nonempty q⟩
  invFun X := by
    classical
    exact X.2.choose
  left_inv q := by
    classical
    have hmem := (Finset.singleton_nonempty q).choose_spec
    exact Finset.mem_singleton.mp hmem
  right_inv X := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      rw [hr]
      exact X.2.choose_spec
    · intro hr
      exact Finset.card_le_one.mp X.1.2 _ hr _ X.2.choose_spec

/-- The bijection `partialPowersetOneNonemptyEquiv` preserves initial state, acceptance, and all
transitions between nonempty states (`rem:A1`). -/
theorem partialPowersetOne_iso [Fintype Q] (A : FinAutomaton Q α) :
    (partialPowersetOneNonemptyEquiv A.start).1 = (A.partialPowerset 1 le_rfl).start ∧
    (∀ q : Q, (partialPowersetOneNonemptyEquiv q).1 ∈ (A.partialPowerset 1 le_rfl).accept ↔
      q ∈ A.accept) ∧
    (∀ p q : Q, ∀ a : α,
      (partialPowersetOneNonemptyEquiv q).1 ∈
        (A.partialPowerset 1 le_rfl).step (partialPowersetOneNonemptyEquiv p).1 a ↔
      q ∈ A.step p a) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro q
    simp [partialPowersetOneNonemptyEquiv, partialPowerset]
  · intro p q a
    change (⟨{q}, by simp⟩ : BoundedSubsets Q 1) ∈
        (A.partialPowerset 1 le_rfl).step ⟨{p}, by simp⟩ a ↔
      q ∈ A.step p a
    dsimp only [partialPowerset]
    have hmemS : ∀ r, r ∈ A.toPointedNA.finStepSet {p} a ↔ r ∈ A.step p a := by
      intro r
      simp [PointedNA.mem_finStepSet]
    split_ifs with h
    · simp only [Set.mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hEq
        have hq : q ∈ A.toPointedNA.finStepSet {p} a := by
          rw [← hEq]; exact Finset.mem_singleton_self q
        exact (hmemS q).mp hq
      · intro hq
        have hqS : q ∈ A.toPointedNA.finStepSet {p} a := (hmemS q).mpr hq
        ext r
        simp only [Finset.mem_singleton]
        exact ⟨fun hr => hr ▸ hqS, fun hr => Finset.card_le_one.mp h _ hr _ hqS⟩
    · simp only [Set.mem_ofPred_eq, Finset.singleton_subset_iff, Finset.card_singleton, and_true]
      exact hmemS q

/-- **Language invariance of $\mathcal{A}_k$** (Section 3.2): $L(\mathcal{A}_k) = L(\mathcal{A})$
for all `k ≥ 1`. -/
theorem language_partialPowerset [Fintype Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (A.partialPowerset k hk).language = A.language := by
  ext w
  rw [FinAutomaton.mem_language_iff, FinAutomaton.mem_language_iff]
  constructor
  · rintro ⟨X, ⟨q, hqX, hqF⟩, hXmem⟩
    have hsub : ∀ u : List α, ∀ Y : BoundedSubsets Q k,
        Y ∈ (A.partialPowerset k hk).evalFrom {(A.partialPowerset k hk).start} u →
        (Y.1 : Set Q) ⊆ A.evalFrom {A.start} u := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro Y hY
        have hEq : Y = (A.partialPowerset k hk).start := by simpa [PointedNA.evalFrom_nil] using hY
        rw [hEq]
        simp [partialPowerset, PointedNA.evalFrom_nil]
      | append_singleton u a ih =>
        intro Y hY
        rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton] at hY
        obtain ⟨Z, hZ, hZY⟩ := PointedNA.mem_stepSet.mp hY
        intro r hr
        have hrS := partialPowerset_step_subset A hk hZY hr
        obtain ⟨p, hpZ, hpr⟩ := PointedNA.mem_finStepSet.mp hrS
        rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
        exact PointedNA.mem_stepSet.mpr ⟨p, ih Z hZ hpZ, hpr⟩
    exact ⟨q, hqF, hsub w X hXmem hqX⟩
  · rintro ⟨q, hqF, hqmem⟩
    have hex : ∀ u : List α, ∀ r : Q, r ∈ A.evalFrom {A.start} u →
        ∃ X : BoundedSubsets Q k, r ∈ X.1 ∧
          X ∈ (A.partialPowerset k hk).evalFrom {(A.partialPowerset k hk).start} u := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro r hr
        have hrEq : r = A.start := by simpa [PointedNA.evalFrom_nil] using hr
        rw [hrEq]
        exact ⟨(A.partialPowerset k hk).start, by simp [partialPowerset], by simp⟩
      | append_singleton u a ih =>
        intro r hr
        rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton] at hr
        obtain ⟨p, hp, hpr⟩ := PointedNA.mem_stepSet.mp hr
        obtain ⟨Z, hpZ, hZmem⟩ := ih p hp
        have hrS : {r} ⊆ A.toPointedNA.finStepSet Z.1 a := by
          rw [Finset.singleton_subset_iff]
          exact PointedNA.mem_finStepSet.mpr ⟨p, hpZ, hpr⟩
        obtain ⟨Y, hYstep, hrY⟩ :=
          exists_partialPowerset_step_superset A hk Z a hrS (by simpa using hk)
        refine ⟨Y, Finset.singleton_subset_iff.mp hrY, ?_⟩
        rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
        exact PointedNA.mem_stepSet.mpr ⟨Z, hZmem, hYstep⟩
    obtain ⟨X, hqX, hXmem⟩ := hex w q hqmem
    exact ⟨X, ⟨q, hqX, hqF⟩, hXmem⟩

/-- **Lemma `lem:AkGFG` (`arXiv:1811.00483`)**: for `1 ≤ k`,
$\mathrm{width}(\mathcal{A}) \le k \iff \mathcal{A}_k$ is GFG. -/
theorem width_le_iff_partialPowerset_isGFG [Fintype Q] (A : FinAutomaton Q α) {k : ℕ}
    (hk : 1 ≤ k) :
    A.width ≤ k ↔ (A.partialPowerset k hk).IsGFG := by
  classical
  rw [width_le_iff, FinAutomaton.widthLe_iff,
    isGFG_iff_exists_totalGFGStrategy (partialPowerset_isComplete A hk)]
  constructor
  · intro ⟨σ, hwinσ⟩
    obtain ⟨hstrat, hwin⟩ := FinAutomaton.isWidthWinning_iff.mp hwinσ
    obtain ⟨h0, hcard, hstep⟩ := PointedNA.widthStrategy_iff.mp hstrat
    let stepLift : (List α × BoundedSubsets Q k) → α → (List α × BoundedSubsets Q k) :=
      fun ⟨u, X⟩ a =>
        if hsub : σ (u ++ [a]) ⊆ A.toPointedNA.finStepSet X.1 a then
          (u ++ [a], (exists_partialPowerset_step_superset A hk X a hsub (hcard _)).choose)
        else
          (u ++ [a], (PointedNA.isComplete_iff.mp (partialPowerset_isComplete A hk) X a).choose)
    let liftOf (u : List α) : List α × BoundedSubsets Q k :=
      u.foldl stepLift ([], (A.partialPowerset k hk).start)
    have hlift_spec : ∀ u : List α,
        (liftOf u).1 = u ∧ σ u ⊆ (liftOf u).2.1 := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        refine ⟨rfl, ?_⟩
        simp [liftOf, partialPowerset, h0]
      | append_singleton u a ih =>
        have hsub : σ (u ++ [a]) ⊆ A.toPointedNA.finStepSet (liftOf u).2.1 a := by
          intro q hq
          obtain ⟨p, hp, hstep'⟩ := hstep u a q hq
          exact PointedNA.mem_finStepSet.mpr ⟨p, ih.2 hp, hstep'⟩
        have hfold : liftOf (u ++ [a]) = stepLift (liftOf u) a := by
          simp only [liftOf, List.foldl_concat]
        rw [hfold]
        dsimp only [stepLift]
        rw [ih.1]
        simp only [hsub, ↓reduceDIte]
        exact ⟨trivial, (exists_partialPowerset_step_superset A hk (liftOf u).2 a hsub
          (hcard _)).choose_spec.2⟩
    let τ (u : List α) : BoundedSubsets Q k := (liftOf u).2
    refine ⟨τ, FinAutomaton.isTotalGFGStrategy_iff.mpr ⟨rfl, ?_, ?_⟩⟩
    · intro u a
      have hsub : σ (u ++ [a]) ⊆ A.toPointedNA.finStepSet (liftOf u).2.1 a := by
        intro q hq
        obtain ⟨p, hp, hstep'⟩ := hstep u a q hq
        exact PointedNA.mem_finStepSet.mpr ⟨p, (hlift_spec u).2 hp, hstep'⟩
      have hfold : liftOf (u ++ [a]) = stepLift (liftOf u) a := by
        simp only [liftOf, List.foldl_concat]
      change (liftOf (u ++ [a])).2 ∈ (A.partialPowerset k hk).step (liftOf u).2 a
      rw [hfold]
      dsimp only [stepLift]
      rw [(hlift_spec u).1]
      simp only [hsub, ↓reduceDIte]
      exact (exists_partialPowerset_step_superset A hk (liftOf u).2 a hsub
        (hcard _)).choose_spec.1
    · intro u hu
      rw [language_partialPowerset A hk] at hu
      obtain ⟨q, hqσ, hqF⟩ := hwin u hu
      exact ⟨q, (hlift_spec u).2 hqσ, hqF⟩
  · intro ⟨τ, hτ⟩
    obtain ⟨h0, hstep, hacc⟩ := FinAutomaton.isTotalGFGStrategy_iff.mp hτ
    refine ⟨fun u => (τ u).1, FinAutomaton.isWidthWinning_iff.mpr
      ⟨PointedNA.widthStrategy_iff.mpr ⟨?_, fun u => (τ u).2, ?_⟩, ?_⟩⟩
    · rw [h0]; rfl
    · intro u a q hq
      have hsub := partialPowerset_step_subset A hk (hstep u a) hq
      exact PointedNA.mem_finStepSet.mp hsub
    · intro u hu
      rw [← language_partialPowerset A hk] at hu
      exact hacc u hu

/-! ### Left-Quotient Characterization (Lemma `lem:quotient`) -/

/-- **Lemma `lem:quotient` (`arXiv:1811.00483`)**: a run-building strategy `σ` for `A` is a GFG
strategy if and only if for all `u ∈ Σ*`, `L(σ(u)) = u⁻¹ L(A)`. -/
theorem isGFGStrategy_iff_leftQuotient (A : FinAutomaton Q α) {σ : List α → Option Q}
    (hrun : A.toPointedNA.IsRunStrategy σ) :
    A.IsGFGStrategy σ ↔ ∀ u : List α, A.languageOpt (σ u) = leftQuotient u A.language := by
  rw [FinAutomaton.isGFGStrategy_iff]
  have hrun' := PointedNA.isRunStrategy_iff.mp hrun
  constructor
  · rintro ⟨_, hacc⟩ u
    ext v
    rw [mem_leftQuotient_iff]
    constructor
    · intro hv
      cases hq : σ u with
      | none =>
        rw [hq, languageOpt_none] at hv
        exact hv.elim
      | some q =>
        rw [hq, languageOpt_some, FinAutomaton.mem_languageFrom_iff] at hv
        obtain ⟨f, hfF, hfmem⟩ := hv
        have hqreach : q ∈ A.evalFrom {A.start} u := hrun.mem_evalFrom u hq
        rw [FinAutomaton.mem_language_iff]
        refine ⟨f, hfF, ?_⟩
        rw [PointedNA.evalFrom_append]
        exact PointedNA.evalFrom_mono (Set.singleton_subset_iff.mpr hqreach) v hfmem
    · intro huv
      obtain ⟨f, hfF, hfuv⟩ := hacc (u ++ v) huv
      have htrace : ∀ w : List α, ∀ r : Q, σ (u ++ w) = some r →
          ∃ q : Q, σ u = some q ∧ r ∈ A.evalFrom {q} w := by
        intro w
        induction w using List.reverseRecOn with
        | nil =>
          intro r hr
          simp only [List.append_nil] at hr
          exact ⟨r, hr, by simp⟩
        | append_singleton w a ih =>
          intro r hr
          rw [← List.append_assoc] at hr
          obtain ⟨p, hp, hpr⟩ := hrun'.2 (u ++ w) a r hr
          obtain ⟨q, hqu, hpq⟩ := ih p hp
          refine ⟨q, hqu, ?_⟩
          rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
          exact PointedNA.mem_stepSet.mpr ⟨p, hpq, hpr⟩
      obtain ⟨q, hqu, hfq⟩ := htrace v f hfuv
      rw [hqu, languageOpt_some, FinAutomaton.mem_languageFrom_iff]
      exact ⟨f, hfF, hfq⟩
  · intro hquot
    refine ⟨hrun, fun u hu => ?_⟩
    have hnil : ([] : List α) ∈ leftQuotient u A.language := by
      simpa [mem_leftQuotient_iff] using hu
    rw [← hquot u] at hnil
    cases hq : σ u with
    | none =>
      rw [hq, languageOpt_none] at hnil
      exact hnil.elim
    | some q =>
      rw [hq, languageOpt_some, FinAutomaton.mem_languageFrom_iff] at hnil
      obtain ⟨f, hfF, hfeq⟩ := hnil
      have hEq : f = q := by simpa [PointedNA.evalFrom_nil] using hfeq
      exact ⟨q, hEq ▸ hfF, rfl⟩

/-- Total-strategy form of Lemma `lem:quotient` for complete NFAs. -/
theorem isTotalGFGStrategy_iff_leftQuotient (A : FinAutomaton Q α) {σ : List α → Q}
    (h0 : σ [] = A.start) (hstep : ∀ u a, σ (u ++ [a]) ∈ A.step (σ u) a) :
    A.IsTotalGFGStrategy σ ↔ ∀ u : List α, A.languageFrom (σ u) = leftQuotient u A.language := by
  have hrun : A.toPointedNA.IsRunStrategy (fun u => some (σ u)) := by
    rw [PointedNA.isRunStrategy_iff]
    refine ⟨by simp [h0], fun u a q' hq' => ?_⟩
    cases hq'
    exact ⟨σ u, rfl, hstep u a⟩
  have hiff := isGFGStrategy_iff_leftQuotient A hrun
  rw [FinAutomaton.isTotalGFGStrategy_iff]
  constructor
  · intro h u
    have hGFG : A.IsGFGStrategy (fun u => some (σ u)) :=
      FinAutomaton.isGFGStrategy_iff.mpr ⟨hrun, fun w hw => ⟨σ w, h.2.2 w hw, rfl⟩⟩
    simpa [languageOpt_some] using hiff.mp hGFG u
  · intro hquot
    have hGFG : A.IsGFGStrategy (fun u => some (σ u)) :=
      hiff.mpr fun u => by simpa [languageOpt_some] using hquot u
    refine ⟨h0, hstep, fun u hu => ?_⟩
    obtain ⟨q, hqF, hqEq⟩ := (FinAutomaton.isGFGStrategy_iff.mp hGFG).2 u hu
    cases hqEq
    exact hqF

/-! ### GFG = DBP and the Quadratic Simulation Game Algorithm (Theorem `thm:loding`) -/

/-- **Theorem `thm:loding`, Part 1 (`arXiv:1811.00483`)**: An NFA `A` is GFG if and only if it is
determinisable by pruning (DBP). -/
theorem isGFG_iff_isDBP (A : FinAutomaton Q α) : A.IsGFG ↔ A.IsDBP := by
  classical
  refine ⟨?_, IsDBP.isGFG⟩
  intro hGFG_ex
  obtain ⟨σ, hGFG⟩ := FinAutomaton.isGFG_iff.mp hGFG_ex
  obtain ⟨hrun, _⟩ := FinAutomaton.isGFGStrategy_iff.mp hGFG
  have hrun' := PointedNA.isRunStrategy_iff.mp hrun
  have hquot : ∀ u, A.languageOpt (σ u) = leftQuotient u A.language :=
    (isGFGStrategy_iff_leftQuotient A hrun).mp hGFG
  let reached (q : Q) : Prop := ∃ u : List α, σ u = some q
  let stepD (q : Q) (a : α) : Set Q :=
    if h : reached q then
      match σ (h.choose ++ [a]) with
      | some q' => {q'}
      | none => ∅
    else ∅
  let D : FinAutomaton Q α :=
    { start := A.start
      step := stepD
      accept := A.accept }
  have hprun : D.toPointedNA.IsPruning A.toPointedNA := by
    rw [PointedNA.isPruning_iff]
    refine ⟨rfl, fun p a q' hq' => ?_⟩
    simp only [D, stepD] at hq'
    split_ifs at hq' with hp
    · cases hσ : σ (hp.choose ++ [a]) with
      | none => simp [hσ] at hq'
      | some r =>
        simp only [hσ, Set.mem_singleton_iff] at hq'
        subst hq'
        obtain ⟨p', hp', hstep⟩ := hrun'.2 hp.choose a q' hσ
        have hpEq : p' = p := Option.some.inj (hp'.symm.trans hp.choose_spec)
        exact hpEq ▸ hstep
    · exact hq'.elim
  have hdet : D.toPointedNA.IsDeterministic := by
    rw [PointedNA.isDeterministic_iff]
    intro p a
    simp only [D, stepD]
    split_ifs
    · cases σ _ <;> simp
    · exact Set.subsingleton_empty
  have hinv : ∀ u : List α,
      (∃ q, reached q ∧ D.evalFrom {D.start} u = {q} ∧
          A.languageFrom q = leftQuotient u A.language) ∨
      (D.evalFrom {D.start} u = ∅ ∧ leftQuotient u A.language = (∅ : Set (List α))) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine Or.inl ⟨A.start, ⟨[], hrun'.1⟩, PointedNA.evalFrom_nil _ _, ?_⟩
      have h0 := hquot []
      rw [hrun'.1, languageOpt_some] at h0
      exact h0
    | append_singleton u a ih =>
      rcases ih with ⟨q, hq, hDeval, hqLang⟩ | ⟨hDeval, hEmpty⟩
      · have hstep_eq : D.evalFrom {D.start} (u ++ [a]) = stepD q a := by
          rw [PointedNA.evalFrom_append, hDeval, PointedNA.evalFrom_singleton,
            PointedNA.stepSet_singleton]
        rw [hstep_eq]
        simp only [stepD, hq, ↓reduceDIte]
        have hqCh : A.languageFrom q = leftQuotient hq.choose A.language := by
          have h := hquot hq.choose
          rw [hq.choose_spec, languageOpt_some] at h
          exact h
        have hquot_shift :
            leftQuotient (hq.choose ++ [a]) A.language = leftQuotient (u ++ [a]) A.language := by
          ext v
          simp only [mem_leftQuotient_iff, List.append_assoc]
          have hv : (a :: v) ∈ leftQuotient hq.choose A.language ↔
              (a :: v) ∈ leftQuotient u A.language := by
            rw [← hqCh, hqLang]
          simpa [mem_leftQuotient_iff] using hv
        cases hσ : σ (hq.choose ++ [a]) with
        | some q' =>
          refine Or.inl ⟨q', ⟨hq.choose ++ [a], hσ⟩, rfl, ?_⟩
          have h := hquot (hq.choose ++ [a])
          rw [hσ, languageOpt_some] at h
          exact h.trans hquot_shift
        | none =>
          refine Or.inr ⟨rfl, ?_⟩
          have h := hquot (hq.choose ++ [a])
          rw [hσ, languageOpt_none] at h
          exact (h.trans hquot_shift).symm
      · refine Or.inr ⟨?_, ?_⟩
        · rw [PointedNA.evalFrom_append, hDeval, PointedNA.evalFrom_empty]
        · ext v
          rw [mem_leftQuotient_iff]
          refine ⟨fun hmem => ?_, False.elim⟩
          have hv : (a :: v) ∈ leftQuotient u A.language := by
            simpa [mem_leftQuotient_iff, List.append_assoc] using hmem
          rw [hEmpty] at hv
          exact hv
  rw [FinAutomaton.isDBP_iff]
  refine ⟨D, rfl, hprun, hdet, ?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨f, hfF, hfmem⟩ := FinAutomaton.mem_language_iff.mp hu
    exact FinAutomaton.mem_language_iff.mpr ⟨f, hfF, hprun.evalFrom_subset {A.start} u hfmem⟩
  · intro hu
    have hnil : ([] : List α) ∈ leftQuotient u A.language := by
      simpa [mem_leftQuotient_iff] using hu
    rcases hinv u with ⟨q, _, hDeval, hqLang⟩ | ⟨_, hEmpty⟩
    · rw [← hqLang, FinAutomaton.mem_languageFrom_iff] at hnil
      obtain ⟨f, hfF, hfeq⟩ := hnil
      have hEq : f = q := by simpa [PointedNA.evalFrom_nil] using hfeq
      exact FinAutomaton.mem_language_iff.mpr
        ⟨q, hEq ▸ hfF, by rw [hDeval]; exact Set.mem_singleton q⟩
    · rw [hEmpty] at hnil
      exact hnil.elim

/-! #### Quadratic Simulation Game Solver (`thm:loding`, Part 2) -/

/-- Initial losing set of $\mathcal{G}_s(\mathcal{A})$: pairs `(p, q)` with `p ∉ F` and `q ∈ F`.
-/
noncomputable def simGameInit [Fintype Q] (A : FinAutomaton Q α) : Finset (Q × Q) := by
  classical
  exact Finset.univ.filter fun pq : Q × Q => pq.1 ∉ A.accept ∧ pq.2 ∈ A.accept

/-- Any inflationary operator on `Finset β` stabilizes within `Fintype.card β` steps. -/
theorem iterate_fixed_point_of_inflationary {β : Type u} [Fintype β]
    (f : Finset β → Finset β) (hinf : ∀ s, s ⊆ f s) (s₀ : Finset β) :
    f (f^[Fintype.card β] s₀) = f^[Fintype.card β] s₀ := by
  classical
  have hmono : ∀ n, f^[n] s₀ ⊆ f^[n + 1] s₀ := fun n => by
    rw [Function.iterate_succ_apply']
    exact hinf _
  by_contra hne
  have hstrict : ∀ n ≤ Fintype.card β, f^[n] s₀ ⊂ f^[n + 1] s₀ := by
    intro n hn
    by_contra hnot
    have heq : f^[n + 1] s₀ = f^[n] s₀ :=
      Finset.Subset.antisymm (by
        by_contra hnsub
        exact hnot (Finset.ssubset_iff_subset_ne.mpr ⟨hmono n, fun h => hnsub h.symm.subset⟩))
        (hmono n)
    have hconst : ∀ m, f^[n + m] s₀ = f^[n] s₀ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
        simpa [Function.iterate_succ_apply'] using heq
    have h1 : f^[Fintype.card β] s₀ = f^[n] s₀ := by
      have := hconst (Fintype.card β - n)
      rwa [Nat.add_sub_of_le hn] at this
    have h2 : f (f^[Fintype.card β] s₀) = f^[n] s₀ := by
      rw [h1]
      simpa [Function.iterate_succ_apply'] using heq
    exact hne (h2.trans h1.symm)
  have hcard : ∀ n ≤ Fintype.card β + 1, n ≤ (f^[n] s₀).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt := Finset.card_lt_card (hstrict n (by omega))
      have hprev := ih (by omega)
      omega
  have hbig := hcard (Fintype.card β + 1) le_rfl
  have hbound : (f^[Fintype.card β + 1] s₀).card ≤ Fintype.card β := Finset.card_le_univ _
  omega

/-- One backward-attractor step for Player 1 in the GFG simulation game
$\mathcal{G}_s(\mathcal{A})$ (`arXiv:1811.00483`, Section 3.3 / `thm:loding`): Player 1 chooses
letter `a`, then Player 0 chooses `p' ∈ Δ(p, a)`, then Player 1 chooses `q' ∈ Δ(q, a)`. -/
noncomputable def gfgSimStep [Fintype Q] [Fintype α] (A : FinAutomaton Q α)
    (L : Finset (Q × Q)) : Finset (Q × Q) := by
  classical
  exact L ∪ Finset.univ.filter fun pq : Q × Q =>
    ∃ a : α, ∀ p' ∈ A.toPointedNA.finStepSet {pq.1} a,
      ∃ q' ∈ A.toPointedNA.finStepSet {pq.2} a, (p', q') ∈ L

/-- Losing set of the GFG simulation game $\mathcal{G}_s(\mathcal{A})$ (`arXiv:1811.00483`,
L364-406), computed in `|Q|²` iterations. -/
noncomputable def gfgSimLosing [Fintype Q] [Fintype α] (A : FinAutomaton Q α) : Finset (Q × Q) :=
  (A.gfgSimStep)^[(Fintype.card Q) ^ 2] A.simGameInit

/-- `gfgSimStep` is inflationary. -/
theorem subset_gfgSimStep [Fintype Q] [Fintype α] (A : FinAutomaton Q α)
    (L : Finset (Q × Q)) : L ⊆ A.gfgSimStep L := by
  classical
  intro x hx
  simp [gfgSimStep, hx]

/-- `gfgSimLosing` is a fixed point of `gfgSimStep`. -/
theorem gfgSimStep_gfgSimLosing [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    A.gfgSimStep A.gfgSimLosing = A.gfgSimLosing := by
  classical
  have hcard : Fintype.card (Q × Q) = (Fintype.card Q) ^ 2 := by
    rw [Fintype.card_prod, sq]
  simpa only [gfgSimLosing, hcard] using
    iterate_fixed_point_of_inflationary A.gfgSimStep (subset_gfgSimStep A) A.simGameInit

/-- Safe-step property of `gfgSimLosing`: if `(p, q) ∉ gfgSimLosing`, then for every letter `a`
there is a single `p' ∈ Δ(p, a)` such that `(p', q') ∉ gfgSimLosing` for ALL `q' ∈ Δ(q, a)`. -/
theorem gfgSim_safe_step [Fintype Q] [Fintype α] (A : FinAutomaton Q α)
    {p q : Q} (h : (p, q) ∉ A.gfgSimLosing) (a : α) :
    ∃ p' ∈ A.step p a, ∀ q' ∈ A.step q a, (p', q') ∉ A.gfgSimLosing := by
  classical
  by_contra hno
  push Not at hno
  have hmem : (p, q) ∈ A.gfgSimStep A.gfgSimLosing := by
    simp only [gfgSimStep, mem_union, mem_filter, mem_univ, true_and]
    refine Or.inr ⟨a, fun p' hp' => ?_⟩
    have hp : p' ∈ A.step p a := by simpa [PointedNA.mem_finStepSet] using hp'
    obtain ⟨q', hq', hqL⟩ := hno p' hp
    exact ⟨q', PointedNA.mem_finStepSet.mpr ⟨q, Finset.mem_singleton_self q, hq'⟩, hqL⟩
  rw [gfgSimStep_gfgSimLosing] at hmem
  exact h hmem

/-- If `(p, q) ∉ gfgSimLosing` and `q ∈ F`, then `p ∈ F`. -/
theorem gfgSim_safe_accept [Fintype Q] [Fintype α] (A : FinAutomaton Q α)
    {p q : Q} (h : (p, q) ∉ A.gfgSimLosing) (hq : q ∈ A.accept) : p ∈ A.accept := by
  classical
  by_contra hp
  have hinit : (p, q) ∈ A.simGameInit := by simp [simGameInit, hp, hq]
  have hsub : A.simGameInit ⊆ A.gfgSimLosing := by
    have : ∀ n, A.simGameInit ⊆ (A.gfgSimStep)^[n] A.simGameInit := by
      intro n
      induction n with
      | zero => exact Subset.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (subset_gfgSimStep A _)
    exact this _
  exact h (hsub hinit)

/-- If `(p, q) ∉ gfgSimLosing`, then `L(q) ⊆ L(p)`. -/
theorem languageFrom_le_of_not_mem_gfgSimLosing [Fintype Q] [Fintype α]
    (A : FinAutomaton Q α) {p q : Q} (h : (p, q) ∉ A.gfgSimLosing) :
    A.languageFrom q ≤ A.languageFrom p := by
  intro w hw
  obtain ⟨f, hfF, hfmem⟩ := FinAutomaton.mem_languageFrom_iff.mp hw
  obtain ⟨r, hr, hrlast⟩ :=
    PointedNA.mem_evalFrom_singleton_iff_exists_runFinFrom.mp hfmem
  obtain ⟨hr0, hrstep⟩ := PointedNA.isRunFinFrom_iff.mp hr
  have hbuild : ∀ (n : ℕ) (hn : n ≤ w.length),
      ∃ p' ∈ A.evalFrom {p} (w.take n), (p', r ⟨n, by omega⟩) ∉ A.gfgSimLosing := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨p, by simp [PointedNA.evalFrom_nil], ?_⟩
      simpa [hr0] using h
    | succ n ih =>
      intro hn
      obtain ⟨p₀, hp₀, hsafe₀⟩ := ih (by omega)
      have hstep_r : r ⟨n + 1, by omega⟩ ∈ A.step (r ⟨n, by omega⟩) w[n] :=
        hrstep ⟨n, by omega⟩
      obtain ⟨p₁, hp₁, hsafe₁⟩ := gfgSim_safe_step A hsafe₀ w[n]
      refine ⟨p₁, ?_, hsafe₁ _ hstep_r⟩
      rw [List.take_succ_eq_append_getElem (by omega), PointedNA.evalFrom_append,
        PointedNA.evalFrom_singleton]
      exact PointedNA.mem_stepSet.mpr ⟨p₀, hp₀, hp₁⟩
  obtain ⟨pEnd, hpEnd, hsafeEnd⟩ := hbuild w.length le_rfl
  rw [List.take_length] at hpEnd
  have hrlast' : r ⟨w.length, by omega⟩ = f := hrlast
  rw [hrlast'] at hsafeEnd
  exact FinAutomaton.mem_languageFrom_iff.mpr ⟨pEnd, gfgSim_safe_accept A hsafeEnd hfF, hpEnd⟩

/-- The pruned deterministic automaton constructed directly from `gfgSimLosing`
(`arXiv:1811.00483`, Theorem `thm:loding`, L404). -/
noncomputable def prunedOfSimGame [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    FinAutomaton Q α where
  start := A.start
  step p a := by
    classical
    exact if h : ∃ p' ∈ A.step p a, ∀ q' ∈ A.step p a, (p', q') ∉ A.gfgSimLosing then
      {h.choose}
    else ∅
  accept := A.accept

/-- `prunedOfSimGame A` is a deterministic pruning of `A`. -/
theorem prunedOfSimGame_isPruning_and_det [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    (A.prunedOfSimGame).toPointedNA.IsPruning A.toPointedNA ∧
      (A.prunedOfSimGame).toPointedNA.IsDeterministic := by
  classical
  rw [PointedNA.isPruning_iff, PointedNA.isDeterministic_iff]
  refine ⟨⟨rfl, fun p a q' hq' => ?_⟩, fun p a => ?_⟩
  · simp only [prunedOfSimGame] at hq'
    split_ifs at hq' with h
    · rw [Set.mem_singleton_iff.mp hq']
      exact h.choose_spec.1
    · exact hq'.elim
  · simp only [prunedOfSimGame]
    split_ifs
    · exact Set.subsingleton_singleton
    · exact Set.subsingleton_empty

/-- **Theorem `thm:loding`, Part 2 (complete NFAs)** (`arXiv:1811.00483`): for any complete finite
NFA `A`, `(A.start, A.start) ∉ gfgSimLosing A` iff `A` is GFG, and in the positive case
`prunedOfSimGame A` is an equivalent deterministic pruning of `A`. -/
theorem gfgSim_iff_isGFG_of_isComplete [Fintype Q] [Fintype α] (A : FinAutomaton Q α)
    (hcomp : A.toPointedNA.IsComplete) :
    ((A.start, A.start) ∉ A.gfgSimLosing ↔ A.IsGFG) ∧
      ((A.start, A.start) ∉ A.gfgSimLosing → A.prunedOfSimGame.language = A.language) := by
  classical
  have hD_lang_of : (A.start, A.start) ∉ A.gfgSimLosing →
      A.prunedOfSimGame.language = A.language := by
    intro hsafe
    have hprun := (prunedOfSimGame_isPruning_and_det A).1
    have hinv : ∀ u : List α,
        ∃ p, A.prunedOfSimGame.evalFrom {A.start} u = {p} ∧
          (p, p) ∉ A.gfgSimLosing ∧
          A.languageFrom p = leftQuotient u A.language := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        refine ⟨A.start, PointedNA.evalFrom_nil _ _, hsafe, ?_⟩
        ext v; simp [mem_leftQuotient_iff, languageFrom_start]
      | append_singleton u a ih =>
        obtain ⟨p, hDeval, hpSafe, hpLang⟩ := ih
        have hstep_eq : A.prunedOfSimGame.evalFrom {A.start} (u ++ [a]) =
            A.prunedOfSimGame.step p a := by
          rw [PointedNA.evalFrom_append, hDeval, PointedNA.evalFrom_singleton,
            PointedNA.stepSet_singleton]
        rw [hstep_eq]
        have hex : ∃ p' ∈ A.step p a, ∀ q' ∈ A.step p a, (p', q') ∉ A.gfgSimLosing :=
          gfgSim_safe_step A hpSafe a
        have hstep_val : A.prunedOfSimGame.step p a = {hex.choose} := by
          simp only [prunedOfSimGame, hex, ↓reduceDIte]
        rw [hstep_val]
        have hp'mem : hex.choose ∈ A.step p a := hex.choose_spec.1
        have hp'safe : (hex.choose, hex.choose) ∉ A.gfgSimLosing :=
          hex.choose_spec.2 hex.choose hp'mem
        refine ⟨hex.choose, rfl, hp'safe, ?_⟩
        ext v
        rw [mem_leftQuotient_iff]
        constructor
        · intro hv
          have hav : (a :: v) ∈ A.languageFrom p := by
            obtain ⟨f, hfF, hfmem⟩ := FinAutomaton.mem_languageFrom_iff.mp hv
            refine FinAutomaton.mem_languageFrom_iff.mpr ⟨f, hfF, ?_⟩
            rw [PointedNA.evalFrom_cons]
            exact PointedNA.evalFrom_mono (fun x hx => by
              rw [Set.mem_singleton_iff.mp hx]
              exact PointedNA.mem_stepSet.mpr ⟨p, Set.mem_singleton p, hp'mem⟩) v hfmem
          rw [hpLang] at hav
          simpa [mem_leftQuotient_iff, List.append_assoc] using hav
        · intro huv
          have hav : (a :: v) ∈ leftQuotient u A.language := by
            simpa [mem_leftQuotient_iff, List.append_assoc] using huv
          rw [← hpLang, FinAutomaton.mem_languageFrom_iff] at hav
          obtain ⟨f, hfF, hfmem⟩ := hav
          rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton] at hfmem
          obtain ⟨q', hq'step, hfq'⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hfmem
          exact languageFrom_le_of_not_mem_gfgSimLosing A
            (hex.choose_spec.2 q' hq'step)
            (FinAutomaton.mem_languageFrom_iff.mpr ⟨f, hfF, hfq'⟩)
    ext u
    constructor
    · intro hu
      obtain ⟨f, hfF, hfmem⟩ := FinAutomaton.mem_language_iff.mp hu
      exact FinAutomaton.mem_language_iff.mpr ⟨f, hfF, hprun.evalFrom_subset {A.start} u hfmem⟩
    · intro hu
      have hnil : ([] : List α) ∈ leftQuotient u A.language := by
        simpa [mem_leftQuotient_iff] using hu
      obtain ⟨p, hDeval, _, hpLang⟩ := hinv u
      rw [← hpLang, FinAutomaton.mem_languageFrom_iff] at hnil
      obtain ⟨f, hfF, hfeq⟩ := hnil
      have hEq : f = p := by simpa [PointedNA.evalFrom_nil] using hfeq
      exact FinAutomaton.mem_language_iff.mpr
        ⟨p, hEq ▸ hfF, by
          change p ∈ A.prunedOfSimGame.evalFrom {A.start} u
          rw [hDeval]
          exact Set.mem_singleton p⟩
  refine ⟨⟨?_, ?_⟩, hD_lang_of⟩
  · intro hsafe
    have hDBP : A.IsDBP := FinAutomaton.isDBP_iff.mpr
      ⟨A.prunedOfSimGame, rfl, (prunedOfSimGame_isPruning_and_det A).1,
        (prunedOfSimGame_isPruning_and_det A).2, hD_lang_of hsafe⟩
    exact hDBP.isGFG
  · intro hGFG
    obtain ⟨τ, hτ⟩ := (isGFG_iff_exists_totalGFGStrategy hcomp).mp hGFG
    obtain ⟨h0, hstep, hacc⟩ := FinAutomaton.isTotalGFGStrategy_iff.mp hτ
    have hquot : ∀ u : List α, A.languageFrom (τ u) = leftQuotient u A.language :=
      (isTotalGFGStrategy_iff_leftQuotient A h0 hstep).mp hτ
    have hnot : ∀ n : ℕ, ∀ p q : Q,
        A.languageFrom q ≤ A.languageFrom p →
        (∃ u : List α, τ u = p) →
        (p, q) ∉ (A.gfgSimStep)^[n] A.simGameInit := by
      intro n
      induction n with
      | zero =>
        intro p q hsub _ hmem
        simp only [Function.iterate_zero, id_eq, simGameInit, mem_filter, mem_univ,
          true_and] at hmem
        have hnil : ([] : List α) ∈ A.languageFrom q :=
          FinAutomaton.mem_languageFrom_iff.mpr ⟨q, hmem.2, by simp⟩
        obtain ⟨f, hfF, hfeq⟩ := FinAutomaton.mem_languageFrom_iff.mp (hsub hnil)
        have hEq : f = p := by simpa [PointedNA.evalFrom_nil] using hfeq
        exact hmem.1 (hEq ▸ hfF)
      | succ n ih =>
        intro p q hsub ⟨u, hu⟩ hmem
        rw [Function.iterate_succ_apply'] at hmem
        simp only [gfgSimStep, mem_union, mem_filter, mem_univ, true_and] at hmem
        rcases hmem with hprev | ⟨a, hfor⟩
        · exact ih p q hsub ⟨u, hu⟩ hprev
        · have hp'step : τ (u ++ [a]) ∈ A.step p a := hu ▸ hstep u a
          have hp'fin : τ (u ++ [a]) ∈ A.toPointedNA.finStepSet {p} a :=
            PointedNA.mem_finStepSet.mpr ⟨p, Finset.mem_singleton_self p, hp'step⟩
          obtain ⟨q', hq'fin, hq'mem⟩ := hfor (τ (u ++ [a])) hp'fin
          have hq'step : q' ∈ A.step q a := by simpa [PointedNA.mem_finStepSet] using hq'fin
          have hsub' : A.languageFrom q' ≤ A.languageFrom (τ (u ++ [a])) := by
            intro v hv
            have hav : (a :: v) ∈ A.languageFrom q := by
              obtain ⟨f, hfF, hfmem⟩ := FinAutomaton.mem_languageFrom_iff.mp hv
              refine FinAutomaton.mem_languageFrom_iff.mpr ⟨f, hfF, ?_⟩
              rw [PointedNA.evalFrom_cons]
              exact PointedNA.evalFrom_mono (fun x hx => by
                rw [Set.mem_singleton_iff.mp hx]
                exact PointedNA.mem_stepSet.mpr ⟨q, Set.mem_singleton q, hq'step⟩) v hfmem
            have havp : (a :: v) ∈ A.languageFrom p := hsub hav
            rw [← hu, hquot u] at havp
            have huv : v ∈ leftQuotient (u ++ [a]) A.language := by
              simpa [mem_leftQuotient_iff, List.append_assoc] using havp
            rwa [hquot (u ++ [a])]
          exact ih (τ (u ++ [a])) q' hsub' ⟨u ++ [a], rfl⟩ hq'mem
    exact hnot _ A.start A.start le_rfl ⟨[], h0⟩

/-- Completion of an arbitrary (possibly incomplete) finite NFA `A` by adjoining a single
rejecting sink state `none`. -/
noncomputable def completeNFA (A : FinAutomaton Q α) : FinAutomaton (Option Q) α where
  start := some A.start
  step
    | some p, a => by
        classical
        exact if (A.step p a).Nonempty then some '' A.step p a else {none}
    | none, _ => {none}
  accept := some '' A.accept

/-- `completeNFA A` is always complete. -/
theorem completeNFA_isComplete (A : FinAutomaton Q α) :
    A.completeNFA.toPointedNA.IsComplete := by
  classical
  rw [PointedNA.isComplete_iff]
  intro s a
  cases s with
  | none => exact ⟨none, Set.mem_singleton none⟩
  | some p =>
    dsimp only [completeNFA]
    split_ifs with hne
    · obtain ⟨q, hq⟩ := hne
      exact ⟨some q, ⟨q, hq, rfl⟩⟩
    · exact ⟨none, Set.mem_singleton none⟩

/-- Evaluation from `{some q}` in `completeNFA A` contains `some r` iff `r ∈ A.evalFrom {q} u`. -/
theorem mem_evalFrom_completeNFA_some (A : FinAutomaton Q α) (q r : Q) (u : List α) :
    some r ∈ A.completeNFA.evalFrom {some q} u ↔ r ∈ A.evalFrom {q} u := by
  classical
  induction u using List.reverseRecOn generalizing r with
  | nil =>
    simp [PointedNA.evalFrom_nil]
  | append_singleton u a ih =>
    rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
      PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
      PointedNA.mem_stepSet, PointedNA.mem_stepSet]
    constructor
    · rintro ⟨s, hs, hstep⟩
      cases s with
      | none =>
        simp [completeNFA] at hstep
      | some p =>
        dsimp only [completeNFA] at hstep
        split_ifs at hstep with hne
        · obtain ⟨r', hr', hEq⟩ := hstep
          cases hEq
          exact ⟨p, (ih p).mp hs, hr'⟩
        · simp at hstep
    · rintro ⟨p, hp, hpr⟩
      refine ⟨some p, (ih p).mpr hp, ?_⟩
      dsimp only [completeNFA]
      have hne : (A.step p a).Nonempty := ⟨r, hpr⟩
      simp only [hne, ↓reduceIte]
      exact ⟨r, hpr, rfl⟩

/-- `completeNFA A` preserves the language of `A`. -/
theorem language_completeNFA (A : FinAutomaton Q α) : A.completeNFA.language = A.language := by
  ext u
  rw [FinAutomaton.mem_language_iff, FinAutomaton.mem_language_iff]
  constructor
  · rintro ⟨s, ⟨f, hfF, rfl⟩, hmem⟩
    exact ⟨f, hfF, (mem_evalFrom_completeNFA_some A A.start f u).mp hmem⟩
  · rintro ⟨f, hfF, hmem⟩
    exact ⟨some f, ⟨f, hfF, rfl⟩, (mem_evalFrom_completeNFA_some A A.start f u).mpr hmem⟩

/-- `completeNFA A` is GFG iff `A` is GFG. -/
theorem completeNFA_isGFG_iff (A : FinAutomaton Q α) : A.completeNFA.IsGFG ↔ A.IsGFG := by
  classical
  constructor
  · intro hGFG
    obtain ⟨τ, hτ⟩ := (isGFG_iff_exists_totalGFGStrategy A.completeNFA_isComplete).mp hGFG
    obtain ⟨h0, hstep, hacc⟩ := FinAutomaton.isTotalGFGStrategy_iff.mp hτ
    refine FinAutomaton.isGFG_iff.mpr ⟨τ, FinAutomaton.isGFGStrategy_iff.mpr
      ⟨PointedNA.isRunStrategy_iff.mpr ⟨h0, fun u a q' hq' => ?_⟩, fun u hu => ?_⟩⟩
    · have hst := hstep u a
      rw [hq'] at hst
      cases hprev : τ u with
      | none =>
        rw [hprev] at hst
        simp [completeNFA] at hst
      | some p =>
        rw [hprev] at hst
        dsimp only [completeNFA] at hst
        split_ifs at hst with hne
        · obtain ⟨r, hr, hEq⟩ := hst
          cases hEq
          exact ⟨p, rfl, hr⟩
        · simp at hst
    · rw [← language_completeNFA A] at hu
      obtain ⟨f, hfF, hEq⟩ := hacc u hu
      exact ⟨f, hfF, hEq.symm⟩
  · intro hGFG
    obtain ⟨σ, hσ⟩ := FinAutomaton.isGFG_iff.mp hGFG
    obtain ⟨hrun, hacc⟩ := FinAutomaton.isGFGStrategy_iff.mp hσ
    have hrun' := PointedNA.isRunStrategy_iff.mp hrun
    let stepExt : (List α × Option Q) → α → (List α × Option Q) := fun ⟨u, s⟩ a =>
      match σ (u ++ [a]) with
      | some q => (u ++ [a], some q)
      | none =>
        (u ++ [a], (PointedNA.isComplete_iff.mp A.completeNFA_isComplete s a).choose)
    let liftOf (u : List α) : List α × Option Q := u.foldl stepExt ([], some A.start)
    have hspec : ∀ u : List α,
        (liftOf u).1 = u ∧ (∀ q, σ u = some q → (liftOf u).2 = some q) := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        refine ⟨rfl, fun q hq => ?_⟩
        change some A.start = some q
        rw [← hrun'.1, hq]
      | append_singleton u a ih =>
        have hfold : liftOf (u ++ [a]) = stepExt (liftOf u) a := by
          simp only [liftOf, List.foldl_concat]
        rw [hfold]
        dsimp only [stepExt]
        rw [ih.1]
        cases hσ' : σ (u ++ [a]) with
        | some q =>
          refine ⟨rfl, fun r hr => ?_⟩
          cases hr
          rfl
        | none =>
          exact ⟨rfl, fun r hr => by simp at hr⟩
    rw [isGFG_iff_exists_totalGFGStrategy A.completeNFA_isComplete]
    refine ⟨fun u => (liftOf u).2, FinAutomaton.isTotalGFGStrategy_iff.mpr ⟨rfl, ?_, ?_⟩⟩
    · intro u a
      have hfold : liftOf (u ++ [a]) = stepExt (liftOf u) a := by
        simp only [liftOf, List.foldl_concat]
      rw [hfold]
      dsimp only [stepExt]
      rw [(hspec u).1]
      cases hσ' : σ (u ++ [a]) with
      | some q =>
        obtain ⟨p, hp, hstep⟩ := hrun'.2 u a q hσ'
        rw [(hspec u).2 p hp]
        dsimp only [completeNFA]
        have hne : (A.step p a).Nonempty := ⟨q, hstep⟩
        simp only [hne, ↓reduceIte]
        exact ⟨q, hstep, rfl⟩
      | none =>
        exact (PointedNA.isComplete_iff.mp A.completeNFA_isComplete (liftOf u).2 a).choose_spec
    · intro u hu
      rw [language_completeNFA A] at hu
      obtain ⟨q, hqF, hqu⟩ := hacc u hu
      rw [(hspec u).2 q hqu]
      exact ⟨q, hqF, rfl⟩

/-- Deterministic pruning of an arbitrary (possibly incomplete) finite NFA `A` obtained by
solving `gfgSimLosing` on `A.completeNFA` and dropping transitions to the sink `none`. -/
noncomputable def prunedOfCompleteSimGame [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    FinAutomaton Q α where
  start := A.start
  step p a := {q : Q | some q ∈ A.completeNFA.prunedOfSimGame.step (some p) a}
  accept := A.accept

/-- **Theorem `thm:loding`, Part 2 (general finite NFAs)** (`arXiv:1811.00483`): for ANY finite
NFA `A` (complete or incomplete), solving the `(|Q|+1)²` simulation game on `A.completeNFA`
decides `A.IsGFG` and directly yields a deterministic pruning `A.prunedOfCompleteSimGame` with
the same language. -/
theorem completeSimGame_iff_isGFG [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    ((some A.start, some A.start) ∉ A.completeNFA.gfgSimLosing ↔ A.IsGFG) ∧
      ((some A.start, some A.start) ∉ A.completeNFA.gfgSimLosing →
        A.prunedOfCompleteSimGame.toPointedNA.IsPruning A.toPointedNA ∧
        A.prunedOfCompleteSimGame.toPointedNA.IsDeterministic ∧
        A.prunedOfCompleteSimGame.language = A.language) := by
  classical
  obtain ⟨hiff, hlang⟩ := gfgSim_iff_isGFG_of_isComplete A.completeNFA A.completeNFA_isComplete
  have hiff' : (some A.start, some A.start) ∉ A.completeNFA.gfgSimLosing ↔ A.IsGFG :=
    hiff.trans A.completeNFA_isGFG_iff
  refine ⟨hiff', fun hsafe => ?_⟩
  have hprunC := PointedNA.isPruning_iff.mp (prunedOfSimGame_isPruning_and_det A.completeNFA).1
  have hdetC := PointedNA.isDeterministic_iff.mp (prunedOfSimGame_isPruning_and_det A.completeNFA).2
  have hprun : A.prunedOfCompleteSimGame.toPointedNA.IsPruning A.toPointedNA := by
    rw [PointedNA.isPruning_iff]
    refine ⟨rfl, fun p a q hq => ?_⟩
    have hstep := hprunC.2 (some p) a hq
    dsimp only [completeNFA] at hstep
    split_ifs at hstep with hne
    · obtain ⟨r, hr, hEq⟩ := hstep
      cases hEq
      exact hr
    · simp at hstep
  have hdet : A.prunedOfCompleteSimGame.toPointedNA.IsDeterministic := by
    rw [PointedNA.isDeterministic_iff]
    intro p a q₁ hq₁ q₂ hq₂
    exact Option.some.inj (hdetC (some p) a hq₁ hq₂)
  have heval : ∀ (u : List α) (r : Q),
      r ∈ A.prunedOfCompleteSimGame.evalFrom {A.start} u ↔
        some r ∈ A.completeNFA.prunedOfSimGame.evalFrom {some A.start} u := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro r
      simp [PointedNA.evalFrom_nil]
    | append_singleton u a ih =>
      intro r
      rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
        PointedNA.evalFrom_append, PointedNA.evalFrom_singleton,
        PointedNA.mem_stepSet, PointedNA.mem_stepSet]
      constructor
      · rintro ⟨p, hp, hpr⟩
        exact ⟨some p, (ih p).mp hp, hpr⟩
      · rintro ⟨s, hs, hsr⟩
        cases s with
        | none =>
          have hst := hprunC.2 none a hsr
          simp [completeNFA] at hst
        | some p =>
          exact ⟨p, (ih p).mpr hs, hsr⟩
  have hDlang : A.prunedOfCompleteSimGame.language = A.language := by
    rw [← language_completeNFA A, ← hlang hsafe]
    ext u
    rw [FinAutomaton.mem_language_iff, FinAutomaton.mem_language_iff]
    constructor
    · rintro ⟨f, hfF, hfmem⟩
      exact ⟨some f, ⟨f, hfF, rfl⟩, (heval u f).mp hfmem⟩
    · rintro ⟨s, ⟨f, hfF, rfl⟩, hsmem⟩
      exact ⟨f, hfF, (heval u f).mpr hsmem⟩
  exact ⟨hprun, hdet, hDlang⟩

/-! ### Incremental Determinisation (Algorithm 1, `alg:incrNFA`, Section 3.4) -/

/-- Index `k` found by Algorithm 1 (`alg:incrNFA`, `arXiv:1811.00483`, Section 3.4): the least
`k ≥ 1` such that `(start, start) ∉ (A.partialPowerset k _).gfgSimLosing`. -/
noncomputable def incrementalDeterminiseWidth [Fintype Q] [Fintype α] (A : FinAutomaton Q α) : ℕ :=
  by
    classical
    refine Nat.find (p := fun k => ∃ hk : 1 ≤ k,
      ((A.partialPowerset k hk).start, (A.partialPowerset k hk).start) ∉
        (A.partialPowerset k hk).gfgSimLosing) ?_
    refine ⟨A.width, A.one_le_width, ?_⟩
    have hGFG : (A.partialPowerset A.width A.one_le_width).IsGFG :=
      (width_le_iff_partialPowerset_isGFG A A.one_le_width).mp le_rfl
    exact (gfgSim_iff_isGFG_of_isComplete _
      (partialPowerset_isComplete A A.one_le_width)).1.mpr hGFG

/-- **Algorithm 1 (`alg:incrNFA`) terminates at `k = width(A)`.** -/
theorem incrementalDeterminiseWidth_eq_width [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    A.incrementalDeterminiseWidth = A.width := by
  classical
  unfold incrementalDeterminiseWidth
  apply le_antisymm
  · refine Nat.find_min' _ ⟨A.one_le_width, ?_⟩
    have hGFG := (width_le_iff_partialPowerset_isGFG A A.one_le_width).mp le_rfl
    exact (gfgSim_iff_isGFG_of_isComplete _
      (partialPowerset_isComplete A A.one_le_width)).1.mpr hGFG
  · obtain ⟨hk, hsafe⟩ := Nat.find_spec (p := fun k => ∃ hk : 1 ≤ k,
      ((A.partialPowerset k hk).start, (A.partialPowerset k hk).start) ∉
        (A.partialPowerset k hk).gfgSimLosing) ⟨A.width, A.one_le_width,
          (gfgSim_iff_isGFG_of_isComplete _
            (partialPowerset_isComplete A A.one_le_width)).1.mpr
            ((width_le_iff_partialPowerset_isGFG A A.one_le_width).mp le_rfl)⟩
    have hGFG := (gfgSim_iff_isGFG_of_isComplete _ (partialPowerset_isComplete A hk)).1.mp hsafe
    exact (width_le_iff_partialPowerset_isGFG A hk).mpr hGFG

/-- The deterministic automaton produced by Algorithm 1 (`alg:incrNFA`): prune
$\mathcal{A}_{\mathrm{width}(\mathcal{A})}$ using the winning strategy of the quadratic simulation
game. -/
noncomputable def incrementalDeterminise [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    FinAutomaton (BoundedSubsets Q A.width) α :=
  (A.partialPowerset A.width A.one_le_width).prunedOfSimGame

/-- **Correctness of Algorithm 1 (`alg:incrNFA`, Section 3.4)**: `incrementalDeterminise A` is a
deterministic pruning of $\mathcal{A}_{\mathrm{width}(\mathcal{A})}$ recognizing `A.language`. -/
theorem incrementalDeterminise_spec [Fintype Q] [Fintype α] (A : FinAutomaton Q α) :
    A.incrementalDeterminise.toPointedNA.IsPruning
        (A.partialPowerset A.width A.one_le_width).toPointedNA ∧
      A.incrementalDeterminise.toPointedNA.IsDeterministic ∧
      A.incrementalDeterminise.language = A.language := by
  have hGFG := (width_le_iff_partialPowerset_isGFG A A.one_le_width).mp le_rfl
  obtain ⟨hiff, hlang⟩ := gfgSim_iff_isGFG_of_isComplete
    (A.partialPowerset A.width A.one_le_width) (partialPowerset_isComplete A A.one_le_width)
  have hsafe := hiff.mpr hGFG
  exact ⟨(prunedOfSimGame_isPruning_and_det _).1,
    (prunedOfSimGame_isPruning_and_det _).2,
    (hlang hsafe).trans (language_partialPowerset A A.one_le_width)⟩

end FinAutomaton

end Papers.arxiv_1811_00483

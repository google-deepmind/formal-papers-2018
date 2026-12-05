module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03350.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Bounds for a Single Round of Insertion Sort

This module proves Lemma 3 (`lem:ins-basics` in `main.tex`,
`arXiv:1805.03350`), round-termination and round-decomposition lemmas for repeated insertion sort,
and a concrete counterexample documenting the minor short-circuit step-counting discrepancy
between items (1) and (2) of Lemma 3 (see `Papers/arxiv-1805.03350/README.md`,
`## Formalization Notes`).

## Main results

* `round_steps_le_fixed_add` & `round_steps_ge_pred`: Lemma 3(1) in the comparison-step model
  (`n - 1 ≤ t_e - t_s ≤ F + n - 1`).
* `round_steps_lt_sq_div_two`: Lemma 3(2) (`2 * (t_e - t_s) ≤ n * (n - 1) < n * n`).
* `inversions_sub_lt_within_round`: Lemma 3(3) (`I_t - I_{t_s} < n` for `t_s ≤ t ≤ t_e`).
* `exists_first_round_finish`, `exists_epoch_round_decomposition`: every state finishes its
  current round in `< n^2 / 2` steps, and every epoch of length `≥ n * (n - 1)` decomposes into
  complete rounds.
* `short_circuit_step_counterexample`: concrete witness on `n = 2` and `n ≥ 2` demonstrating why
  literal equality `t_e - t_s = F + n - 1` and `t_e - t_s < n^2 / 2` cannot hold simultaneously in
  one step-counting semantics.
-/

public section

namespace Papers.arxiv_1805_03350

open Finset

namespace InsState

/-- Lexical progress potential `i * (i - 1) / 2 + (i - j)` within a single insertion-sort round.
Starts at `0` at `(i = 1, j = 1)`, strictly increases on every non-finishing step, and is bounded
above by `n * (n - 1) / 2 - 1`. -/
def roundPotential {n : ℕ} (s : InsState n) : ℕ :=
  s.i * (s.i - 1) / 2 + (s.i - s.j)

private lemma tri_succ (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  have h1 : (k + 1) * k = k * (k - 1) + 2 * k := by
    cases k with
    | zero => omega
    | succ m =>
      have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [this]; ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem roundPotential_atRoundStart {n : ℕ} {s : InsState n} (h : s.atRoundStart) :
    s.roundPotential = 0 := by
  rcases (atRoundStart_iff s).mp h with ⟨hi, hj⟩
  simp [roundPotential, hi, hj]

theorem roundPotential_lt_half_tri {n : ℕ} (s : InsState n) :
    s.roundPotential < n * (n - 1) / 2 := by
  have hi_pos := s.hi_pos
  have hi_lt := s.hi_lt
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  have htri_mono : ∀ a b, a ≤ b → a * (a - 1) / 2 ≤ b * (b - 1) / 2 := fun a b hab ↦
    Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))
  have hstep1 : s.roundPotential < (s.i + 1) * s.i / 2 := by
    unfold roundPotential
    rw [tri_succ s.i hi_pos]
    omega
  have hstep2 : (s.i + 1) * s.i / 2 ≤ n * (n - 1) / 2 := by
    have := htri_mono (s.i + 1) n hi_lt
    simpa [Nat.add_sub_cancel] using this
  omega

/-- On every non-finishing comparison step, `roundPotential` strictly increases. -/
theorem roundPotential_lt_compStep {n : ℕ} (s : InsState n)
    (hnf : s.compFinishesRound = false) :
    s.roundPotential < s.compStep.roundPotential := by
  have hnf' := (compFinishesRound_eq_false_iff s).mp hnf
  have hi_pos := s.hi_pos
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  unfold roundPotential
  rcases hnf' with ⟨hf, h2 | hnext⟩ | ⟨hf, hnext⟩
  · rcases compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', hj'⟩
    rw [hi', hj']; omega
  · by_cases h2 : 2 ≤ s.j
    · rcases compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', hj'⟩
      rw [hi', hj']; omega
    · rcases compStep_ij_of_fixes_one_lt s hf (by omega) hnext with ⟨hi', hj'⟩
      rw [hi', hj', Nat.sub_self, add_zero, Nat.add_sub_cancel, tri_succ s.i hi_pos]; omega
  · rcases compStep_ij_of_not_fixes_lt s hf hnext with ⟨hi', hj'⟩
    rw [hi', hj', Nat.sub_self, add_zero, Nat.add_sub_cancel, tri_succ s.i hi_pos]; omega

theorem roundPotential_lt_step {n : ℕ} (s : InsState n) (r : Fin (n - 1))
    (hnf : s.compFinishesRound = false) :
    s.roundPotential < (s.step r).roundPotential := by
  have h := roundPotential_lt_compStep s hnf
  simpa [roundPotential, step_i, step_j] using h

/-- Outer index `i` evolves by `+0` or `+1` on any non-finishing step, and strictly increases by
`1` whenever `compFixesInv = false`. -/
theorem step_i_bounds_of_not_finishes {n : ℕ} (s : InsState n) (r : Fin (n - 1))
    (hnf : s.compFinishesRound = false) :
    s.i ≤ (s.step r).i ∧ (s.step r).i ≤ s.i + 1 ∧
      (s.compFixesInv = false → (s.step r).i = s.i + 1) := by
  rw [step_i]
  have hnf' := (compFinishesRound_eq_false_iff s).mp hnf
  have hj_pos := s.hj_pos
  rcases hnf' with ⟨hf, h2 | hnext⟩ | ⟨hf, hnext⟩
  · rcases compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', _⟩
    rw [hi']; exact ⟨le_rfl, by omega, by simp [hf]⟩
  · by_cases h2 : 2 ≤ s.j
    · rcases compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', _⟩
      rw [hi']; exact ⟨le_rfl, by omega, by simp [hf]⟩
    · rcases compStep_ij_of_fixes_one_lt s hf (by omega) hnext with ⟨hi', _⟩
      rw [hi']; exact ⟨by omega, le_rfl, by simp [hf]⟩
  · rcases compStep_ij_of_not_fixes_lt s hf hnext with ⟨hi', _⟩
    rw [hi']; exact ⟨by omega, le_rfl, fun _ ↦ rfl⟩

/-- A step that finishes a round must be in the last outer iteration `s.i = n - 1`. -/
theorem i_eq_pred_of_compFinishesRound {n : ℕ} (s : InsState n)
    (hf : s.compFinishesRound = true) : s.i + 1 = n := by
  have h := (compFinishesRound_eq_true_iff s).mp hf
  cases hfix : s.compFixesInv
  · exact h.2 hfix
  · exact (h.1 hfix).2

/-- Within a round prefix where no step in `[a, b)` finishes the round, the number of steps is
bounded by the change in `roundPotential`. -/
theorem steps_le_roundPotential_sub {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {a b : ℕ} (hab : a ≤ b)
    (hnf : ∀ t, a ≤ t → t < b → (s₀.run ω t).compFinishesRound = false) :
    b - a + (s₀.run ω a).roundPotential ≤ (s₀.run ω b).roundPotential := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have ih' := ih hab' (fun t h1 h2 ↦ hnf t h1 (by omega))
      have hstep := roundPotential_lt_step (s₀.run ω b) (ω b) (hnf b hab' (Nat.lt_succ_self b))
      rw [run_succ]; omega

/-- Within a round prefix `[a, b)` with no finishing step, the outer index `i` increases by at least
the number of non-fixing comparisons and by at most `b - a`. -/
theorem nonFixing_and_i_bounds {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {a b : ℕ} (hab : a ≤ b)
    (hnf : ∀ t, a ≤ t → t < b → (s₀.run ω t).compFinishesRound = false) :
    (b - a) - fixedInvCount s₀ ω a b + (s₀.run ω a).i ≤ (s₀.run ω b).i ∧
      (s₀.run ω b).i ≤ (s₀.run ω a).i + (b - a) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have ih' := ih hab' (fun t h1 h2 ↦ hnf t h1 (by omega))
      have hstep := step_i_bounds_of_not_finishes (s₀.run ω b) (ω b)
        (hnf b hab' (Nat.lt_succ_self b))
      have hF := fixedInvCount_succ s₀ ω hab'
      have hFle := fixedInvCount_le s₀ ω a b
      rw [run_succ, hF]
      cases hf : (s₀.run ω b).compFixesInv
      · have hi_eq := hstep.2.2 hf
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
      · simp only [↓reduceIte]
        omega

/-! ### Lemma 3 (`lem:ins-basics`) -/

/-- **Lemma 3(1) (upper bound)**: For any round `[t_s, t_e]` of insertion sort,
`t_e - t_s ≤ F + (n - 1)`, where `F` is the number of inversions fixed during the round. -/
theorem round_steps_le_fixed_add {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e : ℕ} (hround : s₀.IsRound ω t_s t_e) :
    t_e - t_s ≤ s₀.fixedInvCount ω t_s t_e + (n - 1) := by
  rcases (isRound_iff s₀ ω t_s t_e).mp hround with ⟨hlt, hstart, hnf, _⟩
  have hb := nonFixing_and_i_bounds s₀ ω (a := t_s) (b := t_e - 1) (by omega)
    (fun t h1 h2 ↦ hnf t h1 (by omega))
  have hF_mono := fixedInvCount_mono_right s₀ ω (a := t_s) (show t_e - 1 ≤ t_e by omega)
  have hFle := fixedInvCount_le s₀ ω t_s (t_e - 1)
  have hi_start : (s₀.run ω t_s).i = 1 := ((atRoundStart_iff _).mp hstart).1
  have hi_end : (s₀.run ω (t_e - 1)).i < n := (s₀.run ω (t_e - 1)).hi_lt
  omega

/-- **Lemma 3(1) (lower bound)**: Every complete round of insertion sort takes at least `n - 1`
comparison steps (at least one comparison per outer-loop iteration `i = 1, ..., n - 1`). -/
theorem round_steps_ge_pred {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e : ℕ} (hround : s₀.IsRound ω t_s t_e) :
    n - 1 ≤ t_e - t_s := by
  rcases (isRound_iff s₀ ω t_s t_e).mp hround with ⟨hlt, hstart, hnf, hfin⟩
  have hb := nonFixing_and_i_bounds s₀ ω (a := t_s) (b := t_e - 1) (by omega)
    (fun t h1 h2 ↦ hnf t h1 (by omega))
  have hi_start : (s₀.run ω t_s).i = 1 := ((atRoundStart_iff _).mp hstart).1
  have hi_end : (s₀.run ω (t_e - 1)).i + 1 = n := i_eq_pred_of_compFinishesRound _ hfin
  omega

/-- **Lemma 3(2)**: Every complete round of insertion sort takes at most `n * (n - 1) / 2` steps,
hence strictly fewer than `n^2 / 2` steps (`2 * (t_e - t_s) < n * n`). -/
theorem round_steps_le_half_tri {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e : ℕ} (hround : s₀.IsRound ω t_s t_e) :
    t_e - t_s ≤ n * (n - 1) / 2 := by
  rcases (isRound_iff s₀ ω t_s t_e).mp hround with ⟨hlt, hstart, hnf, _⟩
  have hp := steps_le_roundPotential_sub s₀ ω (a := t_s) (b := t_e - 1) (by omega)
    (fun t h1 h2 ↦ hnf t h1 (by omega))
  have hp0 : (s₀.run ω t_s).roundPotential = 0 := roundPotential_atRoundStart hstart
  have hplt := roundPotential_lt_half_tri (s₀.run ω (t_e - 1))
  omega

theorem round_steps_lt_sq_div_two {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e : ℕ} (hround : s₀.IsRound ω t_s t_e) :
    ((t_e - t_s : ℕ) : ℝ) < (n : ℝ) ^ 2 / 2 := by
  have hle := round_steps_le_half_tri hround
  have h2 : 2 * (t_e - t_s) ≤ n * (n - 1) := by omega
  have hpos : 0 < n := by have := s₀.two_le; omega
  have hlt : n * (n - 1) < n * n := by
    cases n with
    | zero => omega
    | succ m =>
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) hpos
  have h2lt : 2 * (t_e - t_s) < n * n := lt_of_le_of_lt h2 hlt
  have hreal : (2 : ℝ) * ((t_e - t_s : ℕ) : ℝ) < (n : ℝ) ^ 2 := by
    have : ((2 * (t_e - t_s) : ℕ) : ℝ) < ((n * n : ℕ) : ℝ) := by exact_mod_cast h2lt
    push_cast at this
    linarith
  linarith

/-- **Lemma 3(3)**: For any time `t` within a round `[t_s, t_e]`, `I_t - I_{t_s} ≤ n - 1 < n`. -/
theorem inversions_le_add_pred_within_round {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e t : ℕ} (hround : s₀.IsRound ω t_s t_e) (ht1 : t_s ≤ t) (ht2 : t ≤ t_e) :
    (s₀.run ω t).invCount ≤ (s₀.run ω t_s).invCount + (n - 1) := by
  have htel := invCount_telescope_int s₀ ω ht1
  have hnonfix : t - t_s ≤ s₀.fixedInvCount ω t_s t + (n - 1) := by
    rcases eq_or_lt_of_le ht2 with rfl | hlt
    · exact round_steps_le_fixed_add hround
    · rcases (isRound_iff s₀ ω t_s t_e).mp hround with ⟨_, hstart, hnf, _⟩
      have hb := nonFixing_and_i_bounds s₀ ω ht1 (fun u h1 h2 ↦ hnf u h1 (by omega))
      have hFle := fixedInvCount_le s₀ ω t_s t
      have hi_start : (s₀.run ω t_s).i = 1 := ((atRoundStart_iff _).mp hstart).1
      have hi_t : (s₀.run ω t).i < n := (s₀.run ω t).hi_lt
      omega
  omega

theorem inversions_sub_lt_within_round {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e t : ℕ} (hround : s₀.IsRound ω t_s t_e) (ht1 : t_s ≤ t) (ht2 : t ≤ t_e) :
    ((s₀.run ω t).invCount : ℤ) - ((s₀.run ω t_s).invCount : ℤ) < (n : ℤ) := by
  have h := inversions_le_add_pred_within_round hround ht1 ht2
  have hn := s₀.two_le
  omega

/-! ### Round Termination and Epoch Decomposition -/

/-- From any state `s₀` (even mid-round) and swap stream `ω`, the current round finishes within
at most `n * (n - 1) / 2` steps. -/
theorem exists_first_round_finish {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) :
    ∃ d, 1 ≤ d ∧ d ≤ n * (n - 1) / 2 ∧
      (∀ k < d - 1, (s₀.run ω k).compFinishesRound = false) ∧
      (s₀.run ω (d - 1)).compFinishesRound = true := by
  classical
  have hex : ∃ k ≤ n * (n - 1) / 2, (s₀.run ω k).compFinishesRound = true := by
    by_contra hall
    push Not at hall
    have hnf : ∀ k, 0 ≤ k → k < n * (n - 1) / 2 → (s₀.run ω k).compFinishesRound = false := by
      intro k _ hk
      cases h : (s₀.run ω k).compFinishesRound
      · rfl
      · exact absurd h (hall k (le_of_lt hk))
    have hp := steps_le_roundPotential_sub s₀ ω (a := 0) (b := n * (n - 1) / 2) (Nat.zero_le _) hnf
    have hplt := roundPotential_lt_half_tri (s₀.run ω (n * (n - 1) / 2))
    omega
  let k₀ := Nat.find hex
  have hk₀ : k₀ ≤ n * (n - 1) / 2 ∧ (s₀.run ω k₀).compFinishesRound = true := Nat.find_spec hex
  have hmin : ∀ k < k₀, (s₀.run ω k).compFinishesRound = false := by
    intro k hk
    cases h : (s₀.run ω k).compFinishesRound
    · rfl
    · exact absurd ⟨by omega, h⟩ (Nat.find_min hex hk)
  have hk₀_lt : k₀ < n * (n - 1) / 2 := by
    have hp := steps_le_roundPotential_sub s₀ ω (a := 0) (b := k₀) (Nat.zero_le _)
      (fun t _ ht ↦ hmin t ht)
    have hplt := roundPotential_lt_half_tri (s₀.run ω k₀)
    omega
  refine ⟨k₀ + 1, by omega, by omega, ?_, ?_⟩
  · intro k hk; exact hmin k (by omega)
  · simpa using hk₀.2

/-- The unique next round-end time strictly after `t_s` (starting from `s₀.run ω t_s`). -/
noncomputable def nextRoundEnd {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t_s : ℕ) : ℕ :=
  t_s + (exists_first_round_finish (s₀.run ω t_s) (fun k ↦ ω (t_s + k))).choose

theorem nextRoundEnd_spec {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t_s : ℕ) :
    let t_e := s₀.nextRoundEnd ω t_s
    t_s < t_e ∧ t_e - t_s ≤ n * (n - 1) / 2 ∧
      (∀ t, t_s ≤ t → t + 1 < t_e → (s₀.run ω t).compFinishesRound = false) ∧
      (s₀.run ω (t_e - 1)).compFinishesRound = true ∧
      (s₀.run ω t_e).atRoundStart := by
  dsimp only [nextRoundEnd]
  set d := (exists_first_round_finish (s₀.run ω t_s) (fun k ↦ ω (t_s + k))).choose
  have hd := (exists_first_round_finish (s₀.run ω t_s) (fun k ↦ ω (t_s + k))).choose_spec
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro t h1 h2
    have hrun := run_add s₀ ω t_s (t - t_s)
    have hadd : t_s + (t - t_s) = t := by omega
    rw [hadd] at hrun
    rw [hrun]
    exact hd.2.2.1 (t - t_s) (by omega)
  · have hrun := run_add s₀ ω t_s (d - 1)
    have hadd : t_s + (d - 1) = t_s + d - 1 := by omega
    rw [hadd] at hrun
    rw [hrun]
    exact hd.2.2.2
  · have hstep : s₀.run ω (t_s + d) = (s₀.run ω (t_s + d - 1)).step (ω (t_s + d - 1)) := by
      have hsub : t_s + d = (t_s + d - 1) + 1 := by omega
      conv_lhs => rw [hsub, run_succ]
    rw [hstep]
    have hrun := run_add s₀ ω t_s (d - 1)
    have hadd : t_s + (d - 1) = t_s + d - 1 := by omega
    rw [hadd] at hrun
    exact step_atRoundStart_of_finishes _ _ (hrun ▸ hd.2.2.2)

theorem isRound_nextRoundEnd {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) {t_s : ℕ}
    (hstart : (s₀.run ω t_s).atRoundStart) :
    s₀.IsRound ω t_s (s₀.nextRoundEnd ω t_s) := by
  have hs := nextRoundEnd_spec s₀ ω t_s
  exact (isRound_iff _ _ _ _).mpr ⟨hs.1, hstart, hs.2.2.1, hs.2.2.2.1⟩

/-- Uniqueness of the round end time `t_e` for a round starting at `t_s`. -/
theorem isRound_end_eq_nextRoundEnd {n : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    {t_s t_e : ℕ} (h : s₀.IsRound ω t_s t_e) : t_e = s₀.nextRoundEnd ω t_s := by
  have hs := nextRoundEnd_spec s₀ ω t_s
  rcases (isRound_iff s₀ ω t_s t_e).mp h with ⟨hlt, _, hnf, hfin⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have := hs.2.2.1 (t_e - 1) (by omega) (by omega)
    rw [hfin] at this
    exact Bool.noConfusion this
  · have := hnf (s₀.nextRoundEnd ω t_s - 1) (by omega) (by omega)
    rw [hs.2.2.2.1] at this
    exact Bool.noConfusion this

/-- Iterated round boundaries starting from a round-start time `t₀`. -/
noncomputable def roundBoundary {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    (t₀ : ℕ) : ℕ → ℕ
  | 0 => t₀
  | k + 1 => s₀.nextRoundEnd ω (roundBoundary s₀ ω t₀ k)

@[simp]
theorem roundBoundary_zero {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t₀ : ℕ) :
    s₀.roundBoundary ω t₀ 0 = t₀ := by rfl

@[simp]
theorem roundBoundary_succ {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t₀ k : ℕ) :
    s₀.roundBoundary ω t₀ (k + 1) = s₀.nextRoundEnd ω (s₀.roundBoundary ω t₀ k) := by rfl

theorem roundBoundary_strictMono {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t₀ : ℕ) :
    StrictMono (s₀.roundBoundary ω t₀) :=
  strictMono_nat_of_lt_succ fun _ ↦ (nextRoundEnd_spec s₀ ω _).1

theorem roundBoundary_atRoundStart {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) {t₀ : ℕ}
    (h0 : (s₀.run ω t₀).atRoundStart) (k : ℕ) :
    (s₀.run ω (s₀.roundBoundary ω t₀ k)).atRoundStart := by
  induction k with
  | zero => exact h0
  | succ _ _ => exact (nextRoundEnd_spec s₀ ω _).2.2.2.2

theorem roundBoundary_isRound {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) {t₀ : ℕ}
    (h0 : (s₀.run ω t₀).atRoundStart) (k : ℕ) :
    s₀.IsRound ω (s₀.roundBoundary ω t₀ k) (s₀.roundBoundary ω t₀ (k + 1)) :=
  isRound_nextRoundEnd s₀ ω (roundBoundary_atRoundStart s₀ ω h0 k)

/-- Epoch decomposition: for any interval `[t', t]` with `t' + n * (n - 1) ≤ t`, there exist
round boundary times `t₀ = roundBoundary t₀ 0` and `m ≥ 0` such that `t' ≤ t₀`,
`t₀ - t' ≤ n * (n - 1) / 2`, `t_m ≤ t < t_{m+1}`, `t - t_m ≤ n * (n - 1) / 2`, and
`t_m - t₀ ≥ (t - t') - n * (n - 1)`. -/
theorem exists_epoch_round_decomposition {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {t' t : ℕ} (hlen : t' + n * (n - 1) ≤ t) :
    ∃ (t₀ m : ℕ),
      t' ≤ t₀ ∧ t₀ - t' ≤ n * (n - 1) / 2 ∧
      (s₀.run ω t₀).atRoundStart ∧
      s₀.roundBoundary ω t₀ m ≤ t ∧ t < s₀.roundBoundary ω t₀ (m + 1) ∧
      t - s₀.roundBoundary ω t₀ m ≤ n * (n - 1) / 2 ∧
      (t - t') - n * (n - 1) ≤ s₀.roundBoundary ω t₀ m - t₀ := by
  classical
  let t₀ := s₀.nextRoundEnd ω t'
  have ht₀ := nextRoundEnd_spec s₀ ω t'
  have ht₀_le : t₀ ≤ t := by
    have h1 := ht₀.2.1
    have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
    omega
  have hex : ∃ k, t < s₀.roundBoundary ω t₀ k := by
    refine ⟨t + 1, ?_⟩
    have hge : ∀ k, t₀ + k ≤ s₀.roundBoundary ω t₀ k := by
      intro k
      induction k with
      | zero => simp [roundBoundary]
      | succ k ih =>
        have hlt := (nextRoundEnd_spec s₀ ω (s₀.roundBoundary ω t₀ k)).1
        change t₀ + (k + 1) ≤ s₀.nextRoundEnd ω (s₀.roundBoundary ω t₀ k)
        omega
    have := hge (t + 1)
    omega
  let k₁ := Nat.find hex
  have hk₁_gt : t < s₀.roundBoundary ω t₀ k₁ := Nat.find_spec hex
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hz : k₁ = 0 := by omega
    rw [hz, roundBoundary] at hk₁_gt
    omega
  let m := k₁ - 1
  have hm_succ : m + 1 = k₁ := by omega
  have hm_le : s₀.roundBoundary ω t₀ m ≤ t := by
    have hmin := Nat.find_min hex (show m < k₁ by omega)
    omega
  have hlast_step : s₀.roundBoundary ω t₀ (m + 1) - s₀.roundBoundary ω t₀ m ≤ n * (n - 1) / 2 :=
    (nextRoundEnd_spec s₀ ω (s₀.roundBoundary ω t₀ m)).2.1
  have htail : t - s₀.roundBoundary ω t₀ m ≤ n * (n - 1) / 2 := by
    rw [hm_succ] at hlast_step
    omega
  refine ⟨t₀, m, by omega, ht₀.2.1, ht₀.2.2.2.2, hm_le, hm_succ ▸ hk₁_gt, htail, ?_⟩
  have hhalf : n * (n - 1) / 2 + n * (n - 1) / 2 ≤ n * (n - 1) := by omega
  omega

end InsState

/-! ### Formalization Note Counterexample for Lemma 3(1) vs. Lemma 3(2) -/

/-- Counterexample illustrating the tension between Lemma 3(1) (`t_e - t_s = F + n - 1`) and
Lemma 3(2) (`t_e - t_s < n^2 / 2`) in `main.tex:370-376`:
* Under the element-comparison semantics (`InsState.step`), on `n = 2` with `l = [1, 0]` and
  `l' = [0, 1]`, the round takes `t_e - t_s = 1` step and fixes `F = 1` inversion, so
  `t_e - t_s < n^2 / 2` holds (`1 < 2`) while literal equality `t_e - t_s = F + n - 1` fails
  (`1 ≠ 2`, since the inner loop short-circuits at `j = 0`).
* Conversely, counting every short-circuit `j = 0` check as an extra step gives
  `F + n - 1 = n * (n - 1) / 2 + (n - 1) ≥ n^2 / 2` on a reverse-sorted list for every `n ≥ 2`. -/
theorem short_circuit_step_counterexample :
    (∃ (s₀ : InsState 2) (ω : ℕ → Fin 1),
      s₀.IsRound ω 0 1 ∧ s₀.fixedInvCount ω 0 1 = 1 ∧ 1 ≠ s₀.fixedInvCount ω 0 1 + (2 - 1)) ∧
    (∀ n : ℕ, 2 ≤ n → n * (n - 1) / 2 + (n - 1) ≥ n * n / 2) := by
  constructor
  · let l : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let s₀ : InsState 2 := InsState.init (by omega) l 1
    let ω : ℕ → Fin 1 := fun _ ↦ 0
    have hfix : s₀.compFixesInv = true := by
      rw [InsState.compFixesInv_eq_true_iff, InsState.perm_apply, InsState.perm_apply]
      simp only [s₀, InsState.init_l, InsState.init_l', InsState.init_j]
      change ((1 : Equiv.Perm (Fin 2)).symm (l ⟨1, by omega⟩)).val <
        ((1 : Equiv.Perm (Fin 2)).symm (l ⟨0, by omega⟩)).val
      decide
    have hfin : s₀.compFinishesRound = true := by
      rw [InsState.compFinishesRound_eq_true_iff]
      exact ⟨fun _ ↦ ⟨InsState.init_j _ _ _, by rw [InsState.init_i]⟩,
        fun h ↦ absurd hfix (by simp [h])⟩
    have hround : s₀.IsRound ω 0 1 := by
      rw [InsState.isRound_iff]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [InsState.run_zero]; exact InsState.init_atRoundStart _ _ _
      · intro t h1 h2; omega
      · simpa [InsState.run_zero] using hfin
    have hF : s₀.fixedInvCount ω 0 1 = 1 := by
      rw [InsState.fixedInvCount_succ s₀ ω le_rfl, InsState.fixedInvCount_self, InsState.run_zero,
        hfix]
      simp
    exact ⟨s₀, ω, hround, hF, by omega⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      have hmul : (m + 1) * m + 2 * m = (m + 1) * (m + 1) + (m - 1) := by
        cases m with
        | zero => omega
        | succ k =>
          have : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          rw [this]; ring
      have hdiv : (m + 1) * m / 2 + m = ((m + 1) * m + 2 * m) / 2 := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      rw [hdiv, hmul]
      exact Nat.div_le_div_right (Nat.le_add_right _ _)

end Papers.arxiv_1805_03350

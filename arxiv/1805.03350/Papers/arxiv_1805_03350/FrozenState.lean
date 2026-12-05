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
public import Papers.arxiv_1805_03350.InsertionBasics

/-!
# Frozen Simulation, Bad Inversions, and Lemma 6 (`lem:est-bound`)

This module formalizes the frozen-state simulation (`S_t`, `σ̂_t`), stuck and blocked ("bad")
inversions (`B_t`), and **Lemma 6** (`lem:est-bound`) from Section 4 of
`main.tex` (`arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.frozenRemainingSteps`: remaining comparison steps `S_t` if `l'` were
  frozen.
* `Papers.arxiv_1805_03350.frozenFinalState`, `frozenFinalList`, `frozenFinalPerm`: state,
  list, and relative permutation `σ̂_t` at the end of the frozen round.
* `Papers.arxiv_1805_03350.isSemiSorted`, `isStuckInv`, `isBlockedInv`, `badInvCount`: stuck
  and blocked inversions (`B_t`).

## Main results

* `badInvCount_eq_inversions_frozenFinalPerm`: `B_t = inversions σ̂_t`.
* `remaining_steps_ge_sub_bad`: **Lemma 6** (`lem:est-bound`):
  `S_t ≥ I_{t_s} - 2 (t - t_s) - B_t`.
* `inversions_start_le_two_mul_steps_add_bad`: round-end consequence
  `I_{t_s} ≤ 2 (t_e - t_s - 1) + B_{t_e - 1} + 1`.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### Helpers for `adjSwap` -/

theorem adjSwap_invol {n : ℕ} (r : Fin (n - 1)) (p : Fin n) :
    adjSwap r (adjSwap r p) = p := by
  have h : (adjSwap r * adjSwap r) p = (1 : Equiv.Perm (Fin n)) p :=
    congrArg (fun f : Equiv.Perm (Fin n) ↦ f p) (adjSwap_mul_self r)
  exact h

theorem mul_adjSwap_symm_apply {n : ℕ} (l : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (z : Fin n) : (l * adjSwap r).symm z = adjSwap r (l.symm z) := by
  have h : (l * adjSwap r)⁻¹ = adjSwap r * l⁻¹ := by
    rw [mul_inv_rev]
    exact congrArg (· * l⁻¹) (adjSwap_symm r)
  exact congrArg (fun f : Equiv.Perm (Fin n) ↦ f z) h

private lemma adjSwap_ord_iff {n : ℕ} (r : Fin (n - 1)) {x y : Fin n}
    (h1 : ¬ (x = ⟨r.val, by omega⟩ ∧ y = ⟨r.val + 1, by omega⟩))
    (h2 : ¬ (x = ⟨r.val + 1, by omega⟩ ∧ y = ⟨r.val, by omega⟩)) :
    adjSwap r x < adjSwap r y ↔ x < y := by
  let p0 : Fin n := ⟨r.val, by omega⟩
  let p1 : Fin n := ⟨r.val + 1, by omega⟩
  have hp0 : adjSwap r p0 = p1 := InsState.adjSwap_apply_left r
  have hp1 : adjSwap r p1 = p0 := InsState.adjSwap_apply_right r
  by_cases hx0 : x = p0
  · rw [hx0, hp0]
    by_cases hy0 : y = p0
    · rw [hy0, hp0]; simp
    · have hy1 : y ≠ p1 := fun h ↦ h1 ⟨hx0, h⟩
      rw [InsState.adjSwap_apply_of_ne r (fun hv ↦ hy0 (Fin.ext hv)) (fun hv ↦ hy1 (Fin.ext hv))]
      have hy0' : y.val ≠ r.val := fun hv ↦ hy0 (Fin.ext hv)
      have hy1' : y.val ≠ r.val + 1 := fun hv ↦ hy1 (Fin.ext hv)
      simp only [Fin.lt_def, p0, p1]; omega
  · by_cases hx1 : x = p1
    · rw [hx1, hp1]
      have hy0 : y ≠ p0 := fun h ↦ h2 ⟨hx1, h⟩
      by_cases hy1 : y = p1
      · rw [hy1, hp1]; simp
      · rw [InsState.adjSwap_apply_of_ne r (fun hv ↦ hy0 (Fin.ext hv)) (fun hv ↦ hy1 (Fin.ext hv))]
        have hy0' : y.val ≠ r.val := fun hv ↦ hy0 (Fin.ext hv)
        have hy1' : y.val ≠ r.val + 1 := fun hv ↦ hy1 (Fin.ext hv)
        simp only [Fin.lt_def, p0, p1]; omega
    · rw [InsState.adjSwap_apply_of_ne r (fun hv ↦ hx0 (Fin.ext hv)) (fun hv ↦ hx1 (Fin.ext hv))]
      have hx0' : x.val ≠ r.val := fun hv ↦ hx0 (Fin.ext hv)
      have hx1' : x.val ≠ r.val + 1 := fun hv ↦ hx1 (Fin.ext hv)
      by_cases hy0 : y = p0
      · rw [hy0, hp0]; simp only [Fin.lt_def, p0, p1]; omega
      · by_cases hy1 : y = p1
        · rw [hy1, hp1]; simp only [Fin.lt_def, p0, p1]; omega
        · rw [InsState.adjSwap_apply_of_ne r
            (fun hv ↦ hy0 (Fin.ext hv)) (fun hv ↦ hy1 (Fin.ext hv))]

/-! ### Frozen-State Simulation (`S_t` and `σ̂_t`) -/

/-- Remaining comparison steps `S_t` needed to finish the current insertion-sort round from state
`s` if no further random adjacent swaps occur in `l'`. -/
def frozenRemainingSteps {n : ℕ} (s : InsState n) : ℕ :=
  if s.compFinishesRound = true then 1
  else 1 + frozenRemainingSteps s.compStep
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

/-- State reached at the end of the current insertion-sort round if `l'` is frozen from `s`. -/
def frozenFinalState {n : ℕ} (s : InsState n) : InsState n :=
  if s.compFinishesRound = true then s.compStep
  else frozenFinalState s.compStep
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

/-- Number of inversions fixed by insertion sort during the frozen completion of the round. -/
def frozenFixedCount {n : ℕ} (s : InsState n) : ℕ :=
  let add := if s.compFixesInv then 1 else 0
  if s.compFinishesRound = true then add
  else add + frozenFixedCount s.compStep
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

/-- Maintained list `l̂_t` at the end of the frozen round from `s`. -/
def frozenFinalList {n : ℕ} (s : InsState n) : Equiv.Perm (Fin n) :=
  (frozenFinalState s).l

/-- Relative permutation `σ̂_t = l'⁻¹ * l̂_t` at the end of the frozen round from `s`. -/
def frozenFinalPerm {n : ℕ} (s : InsState n) : Equiv.Perm (Fin n) :=
  (frozenFinalState s).perm

theorem frozenRemainingSteps_of_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = true) : frozenRemainingSteps s = 1 := by
  rw [frozenRemainingSteps]; simp [h]

theorem frozenRemainingSteps_of_not_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = false) :
    frozenRemainingSteps s = 1 + frozenRemainingSteps s.compStep := by
  rw [frozenRemainingSteps]; simp [h]

theorem frozenFinalState_of_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = true) : frozenFinalState s = s.compStep := by
  rw [frozenFinalState]; simp [h]

theorem frozenFinalState_of_not_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = false) : frozenFinalState s = frozenFinalState s.compStep := by
  rw [frozenFinalState]; simp [h]

theorem frozenFinalState_l' {n : ℕ} (s : InsState n) :
    (frozenFinalState s).l' = s.l' := by
  by_cases h : s.compFinishesRound = true
  · rw [frozenFinalState_of_finishes h, InsState.compStep_l']
  · have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
    rw [frozenFinalState_of_not_finishes hnf, frozenFinalState_l' s.compStep, InsState.compStep_l']
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

theorem frozenFinalPerm_eq {n : ℕ} (s : InsState n) :
    frozenFinalPerm s = relativePerm (frozenFinalList s) s.l' := by
  refine Equiv.ext fun x ↦ ?_
  rw [frozenFinalPerm, InsState.perm_apply, frozenFinalState_l', relativePerm_apply]
  rfl

theorem frozenFinalPerm_apply {n : ℕ} (s : InsState n) (x : Fin n) :
    frozenFinalPerm s x = s.l'.symm (frozenFinalList s x) := by
  rw [frozenFinalPerm_eq, relativePerm_apply]

theorem frozenFinalPerm_compStep_of_not_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = false) :
    frozenFinalPerm s.compStep = frozenFinalPerm s := by
  unfold frozenFinalPerm
  rw [frozenFinalState_of_not_finishes h]

theorem frozenFinalList_of_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = true) :
    frozenFinalList s = s.compStep.l := by
  unfold frozenFinalList
  rw [frozenFinalState_of_finishes h]

theorem frozenFinalList_compStep_of_not_finishes {n : ℕ} {s : InsState n}
    (h : s.compFinishesRound = false) :
    frozenFinalList s.compStep = frozenFinalList s := by
  unfold frozenFinalList
  rw [frozenFinalState_of_not_finishes h]

theorem invCount_eq_frozenFixedCount_add {n : ℕ} (s : InsState n) :
    s.invCount = frozenFixedCount s + inversions (frozenFinalPerm s) := by
  by_cases h : s.compFinishesRound = true
  · rw [frozenFixedCount, frozenFinalPerm, frozenFinalState_of_finishes h]
    simp only [h, ↓reduceIte]
    cases hf : s.compFixesInv
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← InsState.invCount_eq, InsState.compStep_invCount_of_not_fixes s hf]
    · simp only [↓reduceIte]
      rw [← InsState.invCount_eq, add_comm, InsState.compStep_invCount_of_fixes s hf]
  · have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
    have ih := invCount_eq_frozenFixedCount_add s.compStep
    rw [frozenFixedCount, frozenFinalPerm, frozenFinalState_of_not_finishes hnf]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    cases hf : s.compFixesInv
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← InsState.compStep_invCount_of_not_fixes s hf]
      exact ih
    · simp only [↓reduceIte]
      have h1 := InsState.compStep_invCount_of_fixes s hf
      unfold frozenFinalPerm at ih
      omega
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

theorem frozenFixedCount_le_frozenRemainingSteps {n : ℕ} (s : InsState n) :
    frozenFixedCount s ≤ frozenRemainingSteps s := by
  by_cases h : s.compFinishesRound = true
  · rw [frozenFixedCount, frozenRemainingSteps_of_finishes h]
    simp only [h, ↓reduceIte]
    cases s.compFixesInv <;> simp
  · have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
    have ih := frozenFixedCount_le_frozenRemainingSteps s.compStep
    rw [frozenFixedCount, frozenRemainingSteps_of_not_finishes hnf]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    cases s.compFixesInv <;> simp <;> omega
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

theorem invCount_le_frozenRemainingSteps_add_inversions {n : ℕ} (s : InsState n) :
    s.invCount ≤ frozenRemainingSteps s + inversions (frozenFinalPerm s) := by
  have h1 := invCount_eq_frozenFixedCount_add s
  have h2 := frozenFixedCount_le_frozenRemainingSteps s
  omega

/-! ### Stuck and Blocked ("Bad") Inversions (`B_t`) -/

/-- Position `p` lies in the semi-sorted region of `s` (`p ≤ i` and `p ≠ j`). -/
def isSemiSorted {n : ℕ} (s : InsState n) (p : Fin n) : Prop :=
  p.val ≤ s.i ∧ p.val ≠ s.j

instance {n : ℕ} (s : InsState n) (p : Fin n) : Decidable (isSemiSorted s p) :=
  inferInstanceAs (Decidable (p.val ≤ s.i ∧ p.val ≠ s.j))

/-- A *stuck* inversion `(a, b)`: `a < b`, `σ(b) < σ(a)`, and `b` is already in the semi-sorted
region (`main.tex:600-601`). -/
def isStuckInv {n : ℕ} (s : InsState n) (a b : Fin n) : Prop :=
  a < b ∧ s.perm b < s.perm a ∧ isSemiSorted s b

/-- A *blocked* inversion `(a, b)`: `a < b`, `σ(b) < σ(a)`, `b` is active or unsorted, and some
semi-sorted element `c` with `a < c < b` satisfies `σ(c) < σ(b)` (`main.tex:600-602`). -/
def isBlockedInv {n : ℕ} (s : InsState n) (a b : Fin n) : Prop :=
  a < b ∧ s.perm b < s.perm a ∧ ¬ isSemiSorted s b ∧
    ∃ c : Fin n, a < c ∧ c < b ∧ isSemiSorted s c ∧ s.perm c < s.perm b

/-- A *bad* inversion is either stuck or blocked (`main.tex:611-612`). -/
def isBadInv {n : ℕ} (s : InsState n) (a b : Fin n) : Prop :=
  isStuckInv s a b ∨ isBlockedInv s a b

/-- Number `B_t` of bad (stuck or blocked) inversions in state `s`. -/
noncomputable def badInvCount {n : ℕ} (s : InsState n) : ℕ :=
  by classical exact (Finset.univ.filter fun p : Fin n × Fin n ↦ isBadInv s p.1 p.2).card

/-- Item-indexed formulation of a bad inversion `(u, v)`. -/
private def isBadItemPair {n : ℕ} (s : InsState n) (u v : Fin n) : Prop :=
  isBadInv s (s.l.symm u) (s.l.symm v)

private lemma isBadInv_iff {n : ℕ} (s : InsState n) (a b : Fin n) :
    isBadInv s a b ↔
      a < b ∧ s.perm b < s.perm a ∧
        (isSemiSorted s b ∨
          ∃ c : Fin n, a < c ∧ c < b ∧ isSemiSorted s c ∧ s.perm c < s.perm b) := by
  unfold isBadInv isStuckInv isBlockedInv
  by_cases hb : isSemiSorted s b <;> simp [hb]

private lemma isBadItemPair_compStep_fixes_two_le {n : ℕ} (s : InsState n)
    (hf : s.compFixesInv = true) (h2 : 2 ≤ s.j) (u v : Fin n) :
    isBadItemPair s.compStep u v ↔ isBadItemPair s u v := by
  have hi_lt := s.hi_lt
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  have hrank : ∀ z : Fin n, s.compStep.perm (s.compStep.l.symm z) = s.l'.symm z := fun z ↦ by
    rw [InsState.perm_apply, InsState.compStep_l', Equiv.apply_symm_apply]
  have hrank0 : ∀ z : Fin n, s.perm (s.l.symm z) = s.l'.symm z := fun z ↦ by
    rw [InsState.perm_apply, Equiv.apply_symm_apply]
  let r : Fin (n - 1) := ⟨s.j - 1, by omega⟩
  let p0 : Fin n := ⟨r.val, by omega⟩
  let p1 : Fin n := ⟨r.val + 1, by omega⟩
  have hp1_val : p1 = ⟨s.j, by omega⟩ := Fin.ext (by dsimp [r, p1]; omega)
  have hcomp_lt : s.perm p1 < s.perm p0 := by
    rw [hp1_val]; exact (InsState.compFixesInv_eq_true_iff s).mp hf
  have hsw : s.compStep.l = s.l * adjSwap r := InsState.compStep_l_of_fixes s hf
  have hsymm : ∀ z : Fin n, s.compStep.l.symm z = adjSwap r (s.l.symm z) := fun z ↦ by
    rw [hsw]; exact mul_adjSwap_symm_apply s.l r z
  have hsw_val : ∀ p : Fin n, s.compStep.perm p = s.perm (adjSwap r p) := fun p ↦ by
    rw [InsState.perm_apply, InsState.perm_apply, InsState.compStep_l', hsw, Equiv.Perm.mul_apply]
  rcases InsState.compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', hj'⟩
  have hp0 : adjSwap r p0 = p1 := InsState.adjSwap_apply_left r
  have hp1 : adjSwap r p1 = p0 := InsState.adjSwap_apply_right r
  have hsemi' : ∀ p : Fin n, isSemiSorted s.compStep p ↔ isSemiSorted s (adjSwap r p) := by
    intro p; unfold isSemiSorted; rw [hi', hj']
    by_cases h1 : p = p0
    · rw [h1, hp0]; dsimp [p0, p1, r]; omega
    · by_cases h2' : p = p1
      · rw [h2', hp1]; dsimp [p0, p1, r]; omega
      · rw [InsState.adjSwap_apply_of_ne r
          (fun hv ↦ h1 (Fin.ext hv)) (fun hv ↦ h2' (Fin.ext hv))]
        have h1' : p.val ≠ s.j - 1 := fun hv ↦ h1 (Fin.ext hv)
        have h2'' : p.val ≠ s.j := fun hv ↦ h2' (Fin.ext (by dsimp [p1, r]; omega))
        omega
  unfold isBadItemPair
  rw [isBadInv_iff, isBadInv_iff, hrank, hrank, hrank0, hrank0, hsymm, hsymm, hsemi',
    adjSwap_invol]
  set a := s.l.symm u
  set b := s.l.symm v
  by_cases hab01 : a = p0 ∧ b = p1
  · rcases hab01 with ⟨ha0, hb1⟩
    rw [ha0, hb1, hp0, hp1]
    constructor
    · intro hlt; exfalso; exact not_lt_of_ge (by simp [Fin.le_def, p0, p1]) hlt.1
    · rintro ⟨_, _, hs | ⟨c, h1, h2', _, _⟩⟩
      · exfalso; exact hs.2 (by dsimp [p1, r]; omega)
      · exfalso; simp only [Fin.lt_def, p0, p1] at h1 h2'; omega
  · by_cases hab10 : a = p1 ∧ b = p0
    · rcases hab10 with ⟨ha1, hb0⟩
      have hlt_v : s.l'.symm u < s.l'.symm v := by
        rw [← hrank0 u, ← hrank0 v]; change s.perm a < s.perm b; rw [ha1, hb0]; exact hcomp_lt
      constructor
      · intro hlt; exact absurd hlt.2.1 (lt_asymm hlt_v)
      · intro hlt; exact absurd hlt.2.1 (lt_asymm hlt_v)
    · rw [adjSwap_ord_iff r hab01 hab10]
      constructor <;> rintro ⟨hlt, hval, hsemi | ⟨c, hc1, hc2, hcs, hcv⟩⟩
      · exact ⟨hlt, hval, Or.inl hsemi⟩
      · refine ⟨hlt, hval, Or.inr ⟨adjSwap r c, ?_, ?_, (hsemi' c).mp hcs, ?_⟩⟩
        · by_cases hac : a = p0 ∧ adjSwap r c = p1
          · exfalso
            have hc' : c = p0 := by
              have := congrArg (adjSwap r) hac.2; rw [adjSwap_invol, hp1] at this; exact this
            have ha' : adjSwap r a = p1 := hac.1 ▸ hp0
            rw [ha', hc'] at hc1; simp only [Fin.lt_def, p0, p1] at hc1; omega
          · by_cases hac' : a = p1 ∧ adjSwap r c = p0
            · exfalso
              have hc' : c = p1 := by
                have := congrArg (adjSwap r) hac'.2; rw [adjSwap_invol, hp0] at this; exact this
              have hperm_c : s.compStep.perm c = s.perm p0 := by rw [hsw_val, hc', hp1]
              have hperm_a : s.l'.symm u = s.perm p1 := by rw [← hrank0, ← hac'.1]
              rw [hperm_c] at hcv
              exact lt_asymm hcomp_lt (lt_trans hcv (hperm_a ▸ hval))
            · exact (adjSwap_ord_iff r hac hac').mp (by rwa [adjSwap_invol])
        · by_cases hcb : adjSwap r c = p0 ∧ b = p1
          · exfalso
            have hc' : c = p1 := by
              have := congrArg (adjSwap r) hcb.1; rw [adjSwap_invol, hp0] at this; exact this
            have hperm_c : s.compStep.perm c = s.perm p0 := by rw [hsw_val, hc', hp1]
            have hperm_b : s.l'.symm v = s.perm p1 := by rw [← hrank0, ← hcb.2]
            rw [hperm_c, hperm_b] at hcv
            exact lt_asymm hcomp_lt hcv
          · by_cases hcb' : adjSwap r c = p1 ∧ b = p0
            · exfalso
              have hc' : c = p0 := by
                have := congrArg (adjSwap r) hcb'.1; rw [adjSwap_invol, hp1] at this; exact this
              have hs0 := (hsemi' p0).mp (hc' ▸ hcs)
              rw [hp0] at hs0
              exact hs0.2 (by dsimp [p1, r]; omega)
            · exact (adjSwap_ord_iff r hcb hcb').mp (by rwa [adjSwap_invol])
        · rw [hsw_val] at hcv; exact hcv
      · exact ⟨hlt, hval, Or.inl hsemi⟩
      · refine ⟨hlt, hval, Or.inr ⟨adjSwap r c, ?_, ?_, ?_, ?_⟩⟩
        · by_cases hac : a = p0 ∧ c = p1
          · exfalso; rw [hac.2] at hcs; exact hcs.2 (by dsimp [p1, r]; omega)
          · by_cases hac' : a = p1 ∧ c = p0
            · exfalso; rw [hac'.1, hac'.2] at hc1; simp only [Fin.lt_def, p0, p1] at hc1; omega
            · exact (adjSwap_ord_iff r hac hac').mpr hc1
        · by_cases hcb : c = p0 ∧ b = p1
          · exfalso
            have hperm_b : s.l'.symm v = s.perm p1 := by rw [← hrank0, ← hcb.2]
            rw [hcb.1, hperm_b] at hcv; exact lt_asymm hcomp_lt hcv
          · by_cases hcb' : c = p1 ∧ b = p0
            · exfalso; rw [hcb'.1] at hcs; exact hcs.2 (by dsimp [p1, r]; omega)
            · exact (adjSwap_ord_iff r hcb hcb').mpr hc2
        · rw [hsemi', adjSwap_invol]; exact hcs
        · rw [hsw_val, adjSwap_invol]; exact hcv

private lemma isBadItemPair_compStep_iff {n : ℕ} (s : InsState n)
    (hnf : s.compFinishesRound = false) (u v : Fin n) :
    isBadItemPair s.compStep u v ↔ isBadItemPair s u v := by
  have hnf' := (InsState.compFinishesRound_eq_false_iff s).mp hnf
  have hi_lt := s.hi_lt
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  have hrank : ∀ z : Fin n, s.compStep.perm (s.compStep.l.symm z) = s.l'.symm z := fun z ↦ by
    rw [InsState.perm_apply, InsState.compStep_l', Equiv.apply_symm_apply]
  have hrank0 : ∀ z : Fin n, s.perm (s.l.symm z) = s.l'.symm z := fun z ↦ by
    rw [InsState.perm_apply, Equiv.apply_symm_apply]
  rcases hnf' with ⟨hf, h2 | hnext⟩ | ⟨hf, hnext⟩
  · exact isBadItemPair_compStep_fixes_two_le s hf h2 u v
  · by_cases h2 : 2 ≤ s.j
    · exact isBadItemPair_compStep_fixes_two_le s hf h2 u v
    · have hj1 : s.j = 1 := by omega
      let r : Fin (n - 1) := ⟨0, by omega⟩
      let p0 : Fin n := ⟨0, by omega⟩
      let p1 : Fin n := ⟨1, by omega⟩
      have hcomp_lt : s.perm p1 < s.perm p0 := by
        have h := (InsState.compFixesInv_eq_true_iff s).mp hf
        convert h using 2 <;> (apply Fin.ext; dsimp [p0, p1]; omega)
      have hsw : s.compStep.l = s.l * adjSwap r := by
        rw [InsState.compStep_l_of_fixes s hf]
        exact congrArg (s.l * adjSwap ·) (Fin.ext (by dsimp [r]; omega))
      have hsymm : ∀ z : Fin n, s.compStep.l.symm z = adjSwap r (s.l.symm z) := fun z ↦ by
        rw [hsw]; exact mul_adjSwap_symm_apply s.l r z
      have hsw_val : ∀ p : Fin n, s.compStep.perm p = s.perm (adjSwap r p) := fun p ↦ by
        rw [InsState.perm_apply, InsState.perm_apply, InsState.compStep_l', hsw,
          Equiv.Perm.mul_apply]
      rcases InsState.compStep_ij_of_fixes_one_lt s hf hj1 hnext with ⟨hi', hj'⟩
      have hp0 : adjSwap r p0 = p1 := InsState.adjSwap_apply_left r
      have hp1 : adjSwap r p1 = p0 := InsState.adjSwap_apply_right r
      have hsemi' : ∀ p : Fin n, p.val ≠ 0 →
          (isSemiSorted s.compStep p ↔ isSemiSorted s (adjSwap r p)) := by
        intro p hp0'; unfold isSemiSorted; rw [hi', hj']
        by_cases hp1' : p = p1
        · rw [hp1', hp1]; dsimp [p0, p1]; omega
        · have hp1'' : p.val ≠ 1 := fun hv ↦ hp1' (Fin.ext hv)
          rw [InsState.adjSwap_apply_of_ne r hp0' hp1'']; omega
      unfold isBadItemPair
      rw [isBadInv_iff, isBadInv_iff, hrank, hrank, hrank0, hrank0, hsymm, hsymm]
      set a := s.l.symm u
      set b := s.l.symm v
      by_cases hab01 : a = p0 ∧ b = p1
      · rcases hab01 with ⟨ha0, hb1⟩
        rw [ha0, hb1, hp0, hp1]
        constructor
        · intro hlt; exfalso; exact not_lt_of_ge (by simp [Fin.le_def, p0, p1]) hlt.1
        · rintro ⟨_, _, hs | ⟨c, h1, h2', _, _⟩⟩
          · exfalso; exact hs.2 (by dsimp [p1]; omega)
          · exfalso; simp only [Fin.lt_def, p0, p1] at h1 h2'; omega
      · by_cases hab10 : a = p1 ∧ b = p0
        · rcases hab10 with ⟨ha1, hb0⟩
          have hlt_v : s.l'.symm u < s.l'.symm v := by
            rw [← hrank0 u, ← hrank0 v]; change s.perm a < s.perm b; rw [ha1, hb0]; exact hcomp_lt
          constructor
          · intro hlt; exact absurd hlt.2.1 (lt_asymm hlt_v)
          · intro hlt; exact absurd hlt.2.1 (lt_asymm hlt_v)
        · rw [adjSwap_ord_iff r hab01 hab10]
          constructor <;> rintro ⟨hlt, hval, hsemi | ⟨c, hc1, hc2, hcs, hcv⟩⟩
          · have hbn0 : (adjSwap r b).val ≠ 0 := by
              have hord := (adjSwap_ord_iff r hab01 hab10).mpr hlt
              simp only [Fin.lt_def] at hord; omega
            have hs0 := (hsemi' (adjSwap r b) hbn0).mp hsemi
            rw [adjSwap_invol] at hs0
            exact ⟨hlt, hval, Or.inl hs0⟩
          · have hcn0 : c.val ≠ 0 := by simp only [Fin.lt_def] at hc1; omega
            refine ⟨hlt, hval, Or.inr ⟨adjSwap r c, ?_, ?_, (hsemi' c hcn0).mp hcs, ?_⟩⟩
            · by_cases hac : a = p0 ∧ adjSwap r c = p1
              · exfalso
                have hc' : c = p0 := by
                  have := congrArg (adjSwap r) hac.2; rw [adjSwap_invol, hp1] at this; exact this
                exact hcn0 (congrArg Fin.val hc')
              · by_cases hac' : a = p1 ∧ adjSwap r c = p0
                · exfalso
                  have hc' : c = p1 := by
                    have := congrArg (adjSwap r) hac'.2; rw [adjSwap_invol, hp0] at this; exact this
                  have hperm_c : s.compStep.perm c = s.perm p0 := by rw [hsw_val, hc', hp1]
                  have hperm_a : s.l'.symm u = s.perm p1 := by rw [← hrank0, ← hac'.1]
                  rw [hperm_c] at hcv
                  exact lt_asymm hcomp_lt (lt_trans hcv (hperm_a ▸ hval))
                · exact (adjSwap_ord_iff r hac hac').mp (by rwa [adjSwap_invol])
            · by_cases hcb : adjSwap r c = p0 ∧ b = p1
              · exfalso
                have hc' : c = p1 := by
                  have := congrArg (adjSwap r) hcb.1; rw [adjSwap_invol, hp0] at this; exact this
                have hperm_c : s.compStep.perm c = s.perm p0 := by rw [hsw_val, hc', hp1]
                have hperm_b : s.l'.symm v = s.perm p1 := by rw [← hrank0, ← hcb.2]
                rw [hperm_c, hperm_b] at hcv
                exact lt_asymm hcomp_lt hcv
              · by_cases hcb' : adjSwap r c = p1 ∧ b = p0
                · exfalso
                  rw [hcb'.2] at hlt; simp only [Fin.lt_def, p0] at hlt; omega
                · exact (adjSwap_ord_iff r hcb hcb').mp (by rwa [adjSwap_invol])
            · rw [hsw_val] at hcv; exact hcv
          · have hbn0 : (adjSwap r b).val ≠ 0 := by
              have hord := (adjSwap_ord_iff r hab01 hab10).mpr hlt
              simp only [Fin.lt_def] at hord; omega
            refine ⟨hlt, hval, Or.inl ((hsemi' (adjSwap r b) hbn0).mpr ?_)⟩
            rwa [adjSwap_invol]
          · have hcn0 : (adjSwap r c).val ≠ 0 := by
              have hcne1 : c ≠ p1 := fun hc1' ↦ by
                rw [hc1'] at hcs; exact hcs.2 (by dsimp [p1]; omega)
              intro hv
              have := congrArg (adjSwap r) (Fin.ext hv : adjSwap r c = p0)
              rw [adjSwap_invol, hp0] at this; exact hcne1 this
            refine ⟨hlt, hval, Or.inr ⟨adjSwap r c, ?_, ?_, ?_, ?_⟩⟩
            · by_cases hac : a = p0 ∧ c = p1
              · exfalso; rw [hac.2] at hcs; exact hcs.2 (by dsimp [p1]; omega)
              · by_cases hac' : a = p1 ∧ c = p0
                · exfalso; rw [hac'.1, hac'.2] at hc1; simp only [Fin.lt_def, p0, p1] at hc1; omega
                · exact (adjSwap_ord_iff r hac hac').mpr hc1
            · by_cases hcb : c = p0 ∧ b = p1
              · exfalso
                have hperm_b : s.l'.symm v = s.perm p1 := by rw [← hrank0, ← hcb.2]
                rw [hcb.1, hperm_b] at hcv; exact lt_asymm hcomp_lt hcv
              · by_cases hcb' : c = p1 ∧ b = p0
                · exfalso; rw [hcb'.2] at hlt; simp only [Fin.lt_def, p0] at hlt; omega
                · exact (adjSwap_ord_iff r hcb hcb').mpr hc2
            · rw [hsemi' _ hcn0, adjSwap_invol]; exact hcs
            · rw [hsw_val, adjSwap_invol]; exact hcv
  · -- `compFixesInv = false`, `s.i + 1 < n`
    have hl : s.compStep.l = s.l := InsState.compStep_l_of_not_fixes s hf
    have hperm_eq : s.compStep.perm = s.perm := by
      refine Equiv.ext fun p ↦ ?_
      rw [InsState.perm_apply, InsState.perm_apply, hl, InsState.compStep_l']
    rcases InsState.compStep_ij_of_not_fixes_lt s hf hnext with ⟨hi', hj'⟩
    have hnotlt : ¬ (s.perm ⟨s.j, by omega⟩ < s.perm ⟨s.j - 1, by omega⟩) := by
      intro hlt; have ht := (InsState.compFixesInv_eq_true_iff s).mpr hlt
      rw [hf] at ht; exact Bool.noConfusion ht
    have hne_jj : (⟨s.j - 1, by omega⟩ : Fin n) ≠ ⟨s.j, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hlt_jj : s.perm ⟨s.j - 1, by omega⟩ < s.perm ⟨s.j, by omega⟩ :=
      lt_of_le_of_ne (le_of_not_gt hnotlt) (s.perm.injective.ne hne_jj)
    have hsemi' : ∀ p : Fin n, isSemiSorted s.compStep p ↔ isSemiSorted s p ∨ p.val = s.j := by
      intro p; unfold isSemiSorted; rw [hi', hj']; omega
    have hsemi_prev : isSemiSorted s ⟨s.j - 1, by omega⟩ := by
      unfold isSemiSorted; dsimp; omega
    unfold isBadItemPair
    rw [isBadInv_iff, isBadInv_iff, hl, hperm_eq]
    set a := s.l.symm u
    set b := s.l.symm v
    constructor
    · rintro ⟨hlt, hval, hsemi | ⟨c, hc1, hc2, hcs, hcv⟩⟩
      · rcases (hsemi' b).mp hsemi with hs | hbj
        · exact ⟨hlt, hval, Or.inl hs⟩
        · have hb_eq : b = ⟨s.j, by omega⟩ := Fin.ext hbj
          have han : a ≠ ⟨s.j - 1, by omega⟩ := by
            intro ha_eq; have h1 : s.perm b < s.perm a := hval
            rw [ha_eq, hb_eq] at h1; exact lt_asymm hlt_jj h1
          refine ⟨hlt, hval, Or.inr ⟨⟨s.j - 1, by omega⟩, ?_, ?_, hsemi_prev, ?_⟩⟩
          · have ha_ne : a.val ≠ s.j - 1 := fun hv ↦ han (Fin.ext hv)
            simp only [Fin.lt_def] at hlt ⊢; omega
          · simp only [Fin.lt_def]; omega
          · rw [hb_eq]; exact hlt_jj
      · rcases (hsemi' c).mp hcs with hs | hcj
        · exact ⟨hlt, hval, Or.inr ⟨c, hc1, hc2, hs, hcv⟩⟩
        · have hc_eq : c = ⟨s.j, by omega⟩ := Fin.ext hcj
          have hprev_lt_b : s.perm ⟨s.j - 1, by omega⟩ < s.perm b :=
            lt_trans hlt_jj (hc_eq ▸ hcv)
          have han : a ≠ ⟨s.j - 1, by omega⟩ := by
            intro ha_eq; have := lt_trans hprev_lt_b hval
            rw [ha_eq] at this; exact lt_irrefl _ this
          refine ⟨hlt, hval, Or.inr ⟨⟨s.j - 1, by omega⟩, ?_, ?_, hsemi_prev, hprev_lt_b⟩⟩
          · have ha_ne : a.val ≠ s.j - 1 := fun hv ↦ han (Fin.ext hv)
            simp only [Fin.lt_def] at hc1 ⊢; omega
          · simp only [Fin.lt_def] at hc2 ⊢; omega
    · rintro ⟨hlt, hval, hsemi | ⟨c, hc1, hc2, hcs, hcv⟩⟩
      · exact ⟨hlt, hval, Or.inl ((hsemi' b).mpr (Or.inl hsemi))⟩
      · exact ⟨hlt, hval, Or.inr ⟨c, hc1, hc2, (hsemi' c).mpr (Or.inl hcs), hcv⟩⟩

private lemma isBadItemPair_of_finishes_iff {n : ℕ} (s : InsState n)
    (hfin : s.compFinishesRound = true) (u v : Fin n) :
    (s.compStep.l.symm u < s.compStep.l.symm v ∧ s.l'.symm v < s.l'.symm u) ↔
      isBadItemPair s u v := by
  have hfin' := (InsState.compFinishesRound_eq_true_iff s).mp hfin
  have hi_lt := s.hi_lt
  have hj_pos := s.hj_pos
  have hj_le := s.hj_le
  have hrank0 : ∀ z : Fin n, s.perm (s.l.symm z) = s.l'.symm z := fun z ↦ by
    rw [InsState.perm_apply, Equiv.apply_symm_apply]
  cases hf : s.compFixesInv
  · have hin : s.i + 1 = n := hfin'.2 hf
    have hl : s.compStep.l = s.l := InsState.compStep_l_of_not_fixes s hf
    have hnotlt : ¬ (s.perm ⟨s.j, by omega⟩ < s.perm ⟨s.j - 1, by omega⟩) := by
      intro hlt; have ht := (InsState.compFixesInv_eq_true_iff s).mpr hlt
      rw [hf] at ht; exact Bool.noConfusion ht
    have hne_jj : (⟨s.j - 1, by omega⟩ : Fin n) ≠ ⟨s.j, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hlt_jj : s.perm ⟨s.j - 1, by omega⟩ < s.perm ⟨s.j, by omega⟩ :=
      lt_of_le_of_ne (le_of_not_gt hnotlt) (s.perm.injective.ne hne_jj)
    unfold isBadItemPair
    rw [hl, isBadInv_iff, hrank0, hrank0]
    set a := s.l.symm u
    set b := s.l.symm v
    constructor
    · rintro ⟨hlt, hval⟩
      refine ⟨hlt, hval, ?_⟩
      by_cases hbj : b.val = s.j
      · right
        have hb_eq : b = ⟨s.j, by omega⟩ := Fin.ext hbj
        have han : a ≠ ⟨s.j - 1, by omega⟩ := by
          intro ha_eq
          have h1 : s.perm b < s.perm a := by rwa [hrank0, hrank0]
          rw [ha_eq, hb_eq] at h1; exact lt_asymm hlt_jj h1
        refine ⟨⟨s.j - 1, by omega⟩, ?_, ?_, ?_, ?_⟩
        · have ha_ne : a.val ≠ s.j - 1 := fun hv ↦ han (Fin.ext hv)
          simp only [Fin.lt_def] at hlt ⊢; omega
        · simp only [Fin.lt_def]; omega
        · unfold isSemiSorted; dsimp; omega
        · rw [← hrank0 v]; change s.perm ⟨s.j - 1, by omega⟩ < s.perm b
          rw [hb_eq]; exact hlt_jj
      · left; unfold isSemiSorted; omega
    · rintro ⟨hlt, hval, _⟩; exact ⟨hlt, hval⟩
  · rcases hfin'.1 hf with ⟨hj1, hin⟩
    let r : Fin (n - 1) := ⟨0, by omega⟩
    let p0 : Fin n := ⟨0, by omega⟩
    let p1 : Fin n := ⟨1, by omega⟩
    have hcomp_lt : s.perm p1 < s.perm p0 := by
      have h := (InsState.compFixesInv_eq_true_iff s).mp hf
      convert h using 2 <;> (apply Fin.ext; dsimp [p0, p1]; omega)
    have hsw : s.compStep.l = s.l * adjSwap r := by
      rw [InsState.compStep_l_of_fixes s hf]
      exact congrArg (s.l * adjSwap ·) (Fin.ext (by dsimp [r]; omega))
    have hsymm : ∀ z : Fin n, s.compStep.l.symm z = adjSwap r (s.l.symm z) := fun z ↦ by
      rw [hsw]; exact mul_adjSwap_symm_apply s.l r z
    unfold isBadItemPair
    rw [isBadInv_iff, hrank0, hrank0, hsymm, hsymm]
    set a := s.l.symm u
    set b := s.l.symm v
    have hp0 : adjSwap r p0 = p1 := InsState.adjSwap_apply_left r
    have hp1 : adjSwap r p1 = p0 := InsState.adjSwap_apply_right r
    by_cases hab01 : a = p0 ∧ b = p1
    · rcases hab01 with ⟨ha0, hb1⟩
      rw [ha0, hb1, hp0, hp1]
      constructor
      · intro hlt; exfalso; exact not_lt_of_ge (by simp [Fin.le_def, p0, p1]) hlt.1
      · rintro ⟨_, _, hs | ⟨c, h1, h2', _, _⟩⟩
        · exfalso; exact hs.2 (by dsimp [p1]; omega)
        · exfalso; simp only [Fin.lt_def, p0, p1] at h1 h2'; omega
    · by_cases hab10 : a = p1 ∧ b = p0
      · rcases hab10 with ⟨ha1, hb0⟩
        have hlt_v : s.l'.symm u < s.l'.symm v := by
          rw [← hrank0 u, ← hrank0 v]; change s.perm a < s.perm b; rw [ha1, hb0]; exact hcomp_lt
        constructor
        · intro hlt; exact absurd hlt.2 (lt_asymm hlt_v)
        · intro hlt; exact absurd hlt.2.1 (lt_asymm hlt_v)
      · rw [adjSwap_ord_iff r hab01 hab10]
        constructor
        · rintro ⟨hlt, hval⟩
          refine ⟨hlt, hval, Or.inl ?_⟩
          unfold isSemiSorted
          have hb1 : b.val ≠ 1 := by
            intro hb1'
            have ha0' : a.val = 0 := by simp only [Fin.lt_def] at hlt; omega
            exact hab01 ⟨Fin.ext ha0', Fin.ext hb1'⟩
          omega
        · rintro ⟨hlt, hval, _⟩; exact ⟨hlt, hval⟩

private lemma isBadItemPair_iff_frozenFinal {n : ℕ} (s : InsState n) (u v : Fin n) :
    ((frozenFinalList s).symm u < (frozenFinalList s).symm v ∧ s.l'.symm v < s.l'.symm u) ↔
      isBadItemPair s u v := by
  by_cases h : s.compFinishesRound = true
  · have hfl : frozenFinalList s = s.compStep.l := by
      unfold frozenFinalList; rw [frozenFinalState_of_finishes h]
    rw [hfl]
    exact isBadItemPair_of_finishes_iff s h u v
  · have hnf : s.compFinishesRound = false := by cases hc : s.compFinishesRound <;> simp_all
    rw [← frozenFinalList_compStep_of_not_finishes hnf, ← InsState.compStep_l' s,
      isBadItemPair_iff_frozenFinal s.compStep u v, isBadItemPair_compStep_iff s hnf u v]
termination_by n * (n - 1) / 2 - s.roundPotential
decreasing_by
  have hlt := InsState.roundPotential_lt_compStep s hnf
  have hub := InsState.roundPotential_lt_half_tri s.compStep
  omega

/-- The number of bad (stuck or blocked) inversions `B_t` equals the exact number of inversions
in the frozen final permutation `σ̂_t` (`main.tex:611-617`). -/
theorem badInvCount_eq_inversions_frozenFinalPerm {n : ℕ} (s : InsState n) :
    badInvCount s = inversions (frozenFinalPerm s) := by
  classical
  unfold badInvCount
  rw [inversions_eq_card_inversionSet]
  refine Finset.card_bij (fun p _ ↦
    ((frozenFinalList s).symm (s.l p.1), (frozenFinalList s).symm (s.l p.2))) ?_ ?_ ?_
  · intro p hp
    have hbad : isBadItemPair s (s.l p.1) (s.l p.2) := by
      simpa [isBadItemPair] using (Finset.mem_filter.mp hp).2
    have hfr := (isBadItemPair_iff_frozenFinal s (s.l p.1) (s.l p.2)).mpr hbad
    rw [mem_inversionSet, frozenFinalPerm_apply, frozenFinalPerm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hfr
  · intro p₁ _ p₂ _ heq
    have h1 := s.l.injective ((frozenFinalList s).symm.injective (Prod.mk.inj heq).1)
    have h2 := s.l.injective ((frozenFinalList s).symm.injective (Prod.mk.inj heq).2)
    exact Prod.ext h1 h2
  · intro q hq
    rw [mem_inversionSet, frozenFinalPerm_apply, frozenFinalPerm_apply] at hq
    refine ⟨(s.l.symm (frozenFinalList s q.1), s.l.symm (frozenFinalList s q.2)), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfr : (frozenFinalList s).symm (frozenFinalList s q.1) <
        (frozenFinalList s).symm (frozenFinalList s q.2) ∧
        s.l'.symm (frozenFinalList s q.2) < s.l'.symm (frozenFinalList s q.1) := by
      simpa using hq
    exact (isBadItemPair_iff_frozenFinal s _ _).mp hfr

/-- At the start of a round (`i = 1, j = 1`), there are zero bad inversions (`B_{t_s} = 0`). -/
theorem badInvCount_atRoundStart {n : ℕ} {s : InsState n} (h : s.atRoundStart) :
    badInvCount s = 0 := by
  classical
  rcases (InsState.atRoundStart_iff s).mp h with ⟨hi, hj⟩
  unfold badInvCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hbad := (isBadInv_iff s p.1 p.2).mp (Finset.mem_filter.mp hp).2
  rcases hbad with ⟨hlt, _, hb | ⟨c, hc1, _, hcs, _⟩⟩
  · unfold isSemiSorted at hb
    simp only [Fin.lt_def] at hlt; omega
  · unfold isSemiSorted at hcs
    simp only [Fin.lt_def] at hc1; omega

/-- At the start of a round, the frozen final permutation is the identity (`σ̂_{t_s} = 1`). -/
theorem frozenFinalPerm_atRoundStart {n : ℕ} {s : InsState n} (h : s.atRoundStart) :
    frozenFinalPerm s = 1 := by
  have h0 : inversions (frozenFinalPerm s) = 0 := by
    rw [← badInvCount_eq_inversions_frozenFinalPerm, badInvCount_atRoundStart h]
  have hstrict : StrictMono (frozenFinalPerm s) := by
    intro a b hab
    have hnot : ¬ (frozenFinalPerm s b < frozenFinalPerm s a) := by
      intro hlt
      have hmem : (a, b) ∈ inversionSet (frozenFinalPerm s) := mem_inversionSet.mpr ⟨hab, hlt⟩
      have hpos : 0 < inversions (frozenFinalPerm s) := by
        rw [inversions_eq_card_inversionSet]; exact Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
    exact lt_of_le_of_ne (le_of_not_gt hnot) ((frozenFinalPerm s).injective.ne (ne_of_lt hab))
  have hstrict_le : ∀ (f : Fin n → Fin n), StrictMono f →
      ∀ m (hm : m < n), m ≤ (f ⟨m, hm⟩).val := by
    intro f hf m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hlt := hf (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩ by simp [Fin.lt_def])
      simp only [Fin.lt_def] at hlt; omega
  have hinv_strict : StrictMono (frozenFinalPerm s).symm := fun a b hab ↦ by
    by_contra hnot
    have hba : (frozenFinalPerm s).symm b ≤ (frozenFinalPerm s).symm a := le_of_not_gt hnot
    have hle := hstrict.monotone hba
    simp only [Equiv.apply_symm_apply] at hle
    exact not_le_of_gt hab hle
  refine Equiv.ext fun x ↦ Fin.ext ?_
  have hge := hstrict_le (frozenFinalPerm s) hstrict x.val x.isLt
  have hle := hstrict_le (frozenFinalPerm s).symm hinv_strict
    (frozenFinalPerm s x).val (frozenFinalPerm s x).isLt
  simp only [Fin.eta, Equiv.symm_apply_apply] at hle
  exact le_antisymm hle hge

/-! ### Lemma 6 (`lem:est-bound`) -/

/-- **Lemma 6 (`lem:est-bound`)**: For any trajectory starting at time `t_s` and any time `t ≥ t_s`,
the frozen remaining step estimate satisfies `S_t ≥ I_{t_s} - 2 * (t - t_s) - B_t`. -/
theorem remaining_steps_ge_sub_bad {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {t_s t : ℕ} (ht : t_s ≤ t) :
    ((s₀.run ω t_s).invCount : ℤ) - 2 * ((t - t_s : ℕ) : ℤ) -
        (badInvCount (s₀.run ω t) : ℤ) ≤
      (frozenRemainingSteps (s₀.run ω t) : ℤ) := by
  have htel := InsState.invCount_telescope_int s₀ ω ht
  have hFle := InsState.fixedInvCount_le s₀ ω t_s t
  have hGle : s₀.goodSwapCount ω t_s t ≤ t - t_s := by
    rw [InsState.goodSwapCount_eq_card]
    calc ((Finset.Ico t_s t).filter _).card ≤ (Finset.Ico t_s t).card := Finset.card_filter_le _ _
      _ = t - t_s := Nat.card_Ico t_s t
  have hfr := invCount_le_frozenRemainingSteps_add_inversions (s₀.run ω t)
  rw [← badInvCount_eq_inversions_frozenFinalPerm] at hfr
  omega

/-- Round-end consequence of Lemma 6 (`main.tex:630`): if a round `[t_s, t_e]` finishes at `t_e`,
then `I_{t_s} ≤ 2 * (t_e - t_s - 1) + B_{t_e - 1} + 1`. -/
theorem inversions_start_le_two_mul_steps_add_bad {n : ℕ} {s₀ : InsState n}
    {ω : ℕ → Fin (n - 1)} {t_s t_e : ℕ} (hround : s₀.IsRound ω t_s t_e) :
    (s₀.run ω t_s).invCount ≤
      2 * (t_e - t_s - 1) + badInvCount (s₀.run ω (t_e - 1)) + 1 := by
  rcases (InsState.isRound_iff s₀ ω t_s t_e).mp hround with ⟨hlt, _, _, hfin⟩
  have h6 := remaining_steps_ge_sub_bad s₀ ω (show t_s ≤ t_e - 1 by omega)
  rw [frozenRemainingSteps_of_finishes hfin] at h6
  have hsub : t_e - 1 - t_s = t_e - t_s - 1 := by omega
  rw [hsub] at h6
  omega


end Papers.arxiv_1805_03350

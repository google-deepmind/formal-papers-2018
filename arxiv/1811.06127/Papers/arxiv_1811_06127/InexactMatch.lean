module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Snytsar, "Vectorized Character
   Counting for Faster Pattern Matching", arXiv:1811.06127, https://arxiv.org/abs/1811.06127,
   DOI: https://doi.org/10.5220/0007258201490154. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06127.FMIndex
public import Papers.arxiv_1811_06127.FMIndexDNA

import Mathlib.Data.List.Infix

/-!
# Inexact Pattern Matching over the FM-Index (`InexRecur`)

This module formalizes Listing 2 (`InexRecur`, `main.tex:104-128`) of Roman Snytsar, *Vectorized
Character Counting for Faster Pattern Matching* (`arXiv:1811.06127`), following BWA's backward
edit-distance search over the FM-index.

## Main definitions

- `LevenshteinLE`: standard inductive edit-distance relation `d_L(W, u) ≤ z` allowing matches,
  substitutions, deletions from `W`, and insertions into `u`.
- `InexAligned`: right-to-left edit alignment without leading unmatched reference insertions,
  matching `InexRecur`'s termination rule at `i < 0`.
- `inexRecurRev`, `inexRecur`: backward inexact search (Listing 2, `main.tex:107-124`) using fresh
  per-character intervals `(k', l') = backwardStep R b k l` guarded by `k' ≤ l'`.
- `inexRecurUnguarded`: literal indentation variant of Listing 2 (`main.tex:117-122`) omitting the
  `k' ≤ l'` guard on the match/mismatch branches.
- `InexMatched`: predicate asserting that a `BWM(R)` row falls inside a returned interval.

## Main results

- `levenshteinLE_zero_iff`, `levenshteinLE_reverse_iff`: basic properties of `LevenshteinLE`.
- `inexRecur_matched_iff`: exact characterization of all rows matched by `InexRecur`.
- `inexRecur_sound`: every matched row is the start of a reference substring within edit distance
  `≤ z` of `W`.
- `inexRecur_complete_suffix`, `inexRecur_nonempty_iff`: completeness up to trimming leading
  unmatched reference insertions, and exact equivalence for existence of a `≤ z`-edit match.
- `inexRecur_zero_iff_exactRecur`: for `z = 0`, `InexRecur` matches the exact same rows as
  `ExactRecur` (Listing 1).
- `inexRecur_unguarded_matched_iff`: omitting the `k' ≤ l'` guard on lines 119–122 leaves the set
  of matched rows unchanged because empty intervals are preserved by `backwardStep`.
-/

public section

namespace Papers.arxiv_1811_06127

section EditDistance

variable {α : Type*}

/-- Standard Levenshtein edit distance bound `d_L(W, u) ≤ z`: `W` can be transformed into `u`
using at most `z` single-character deletions, insertions, or substitutions. -/
inductive LevenshteinLE : ℕ → List α → List α → Prop
  | nil_nil {z : ℕ} : LevenshteinLE z [] []
  | del {z : ℕ} {a : α} {W u : List α} :
      LevenshteinLE z W u → LevenshteinLE (z + 1) (a :: W) u
  | ins {z : ℕ} {b : α} {W u : List α} :
      LevenshteinLE z W u → LevenshteinLE (z + 1) W (b :: u)
  | match_head {z : ℕ} {a : α} {W u : List α} :
      LevenshteinLE z W u → LevenshteinLE z (a :: W) (a :: u)
  | subst {z : ℕ} {a b : α} {W u : List α} :
      LevenshteinLE z W u → LevenshteinLE (z + 1) (a :: W) (b :: u)

theorem levenshteinLE_mono {z₁ z₂ : ℕ} {W u : List α}
    (h : LevenshteinLE z₁ W u) (hle : z₁ ≤ z₂) : LevenshteinLE z₂ W u := by
  induction h generalizing z₂ with
  | nil_nil => exact LevenshteinLE.nil_nil
  | del _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, z₂ = k + 1 := ⟨z₂ - 1, by omega⟩
    exact LevenshteinLE.del (ih (by omega))
  | ins _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, z₂ = k + 1 := ⟨z₂ - 1, by omega⟩
    exact LevenshteinLE.ins (ih (by omega))
  | match_head _ ih => exact LevenshteinLE.match_head (ih hle)
  | subst _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, z₂ = k + 1 := ⟨z₂ - 1, by omega⟩
    exact LevenshteinLE.subst (ih (by omega))

theorem levenshteinLE_refl (z : ℕ) (W : List α) : LevenshteinLE z W W := by
  induction W with
  | nil => exact LevenshteinLE.nil_nil
  | cons a W ih => exact LevenshteinLE.match_head ih

theorem levenshteinLE_zero_iff (W u : List α) : LevenshteinLE 0 W u ↔ W = u := by
  constructor
  · intro h
    generalize hz : (0 : ℕ) = z at h
    induction h with
    | nil_nil => rfl
    | del _ _ => omega
    | ins _ _ => omega
    | match_head _ ih => rw [ih hz]
    | subst _ _ => omega
  · rintro rfl
    exact levenshteinLE_refl 0 W

private theorem levenshteinLE_append {z₁ z₂ : ℕ} {W₁ W₂ u₁ u₂ : List α}
    (h₁ : LevenshteinLE z₁ W₁ u₁) (h₂ : LevenshteinLE z₂ W₂ u₂) :
    LevenshteinLE (z₁ + z₂) (W₁ ++ W₂) (u₁ ++ u₂) := by
  induction h₁ with
  | nil_nil =>
    simpa using levenshteinLE_mono h₂ (Nat.le_add_left _ _)
  | del _ ih =>
    simpa [Nat.succ_add] using LevenshteinLE.del ih
  | ins _ ih =>
    simpa [Nat.succ_add] using LevenshteinLE.ins ih
  | match_head _ ih =>
    simpa using LevenshteinLE.match_head ih
  | subst _ ih =>
    simpa [Nat.succ_add] using LevenshteinLE.subst ih

theorem levenshteinLE_reverse {z : ℕ} {W u : List α} (h : LevenshteinLE z W u) :
    LevenshteinLE z W.reverse u.reverse := by
  induction h with
  | nil_nil => exact LevenshteinLE.nil_nil
  | del _ ih =>
    simpa using levenshteinLE_append ih (LevenshteinLE.del (z := 0) LevenshteinLE.nil_nil)
  | ins _ ih =>
    simpa using levenshteinLE_append ih (LevenshteinLE.ins (z := 0) LevenshteinLE.nil_nil)
  | match_head _ ih =>
    simpa using levenshteinLE_append ih (LevenshteinLE.match_head (z := 0) LevenshteinLE.nil_nil)
  | subst _ ih =>
    simpa using levenshteinLE_append ih (LevenshteinLE.subst (z := 0) LevenshteinLE.nil_nil)

theorem levenshteinLE_reverse_iff (z : ℕ) (W u : List α) :
    LevenshteinLE z W.reverse u.reverse ↔ LevenshteinLE z W u :=
  ⟨fun h ↦ by simpa using levenshteinLE_reverse h, levenshteinLE_reverse⟩

/-- Right-to-left edit alignment relation directly matching `InexRecur` (Listing 2,
`main.tex:107-124`): operates on reversed lists `W_rev`, `u_rev`, stopping immediately when
`W_rev = []` (no leading unmatched reference insertions before `W[0]`). -/
inductive InexAligned : ℕ → List α → List α → Prop
  | done {z : ℕ} : InexAligned z [] []
  | del {z : ℕ} {a : α} {W u : List α} :
      InexAligned z W u → InexAligned (z + 1) (a :: W) u
  | ins {z : ℕ} {b a : α} {W u : List α} :
      InexAligned z (a :: W) u → InexAligned (z + 1) (a :: W) (b :: u)
  | match_head {z : ℕ} {a : α} {W u : List α} :
      InexAligned z W u → InexAligned z (a :: W) (a :: u)
  | subst {z : ℕ} {a b : α} {W u : List α} :
      InexAligned z W u → InexAligned (z + 1) (a :: W) (b :: u)

theorem inexAligned_to_levenshteinLE {z : ℕ} {W_rev u_rev : List α}
    (h : InexAligned z W_rev u_rev) :
    LevenshteinLE z W_rev.reverse u_rev.reverse := by
  rw [← levenshteinLE_reverse_iff]
  simp only [List.reverse_reverse]
  induction h with
  | done => exact LevenshteinLE.nil_nil
  | del _ ih => exact LevenshteinLE.del ih
  | ins _ ih => exact LevenshteinLE.ins ih
  | match_head _ ih => exact LevenshteinLE.match_head ih
  | subst _ ih => exact LevenshteinLE.subst ih

theorem inexAligned_nil_iff {z : ℕ} {u_rev : List α} :
    InexAligned z [] u_rev ↔ u_rev = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact InexAligned.done

theorem inexAligned_zero_iff {W_rev u_rev : List α} :
    InexAligned 0 W_rev u_rev ↔ W_rev = u_rev := by
  constructor
  · intro h
    generalize hz : (0 : ℕ) = z at h
    induction h with
    | done => rfl
    | del _ _ => omega
    | ins _ _ => omega
    | match_head _ ih => rw [ih hz]
    | subst _ _ => omega
  · rintro rfl
    induction W_rev with
    | nil => exact InexAligned.done
    | cons a W ih => exact InexAligned.match_head ih

private theorem levenshteinLE_to_inexAligned_prefix {z : ℕ} {W_rev u_rev : List α}
    (h : LevenshteinLE z W_rev u_rev) :
    ∃ u_rev', u_rev' <+: u_rev ∧ InexAligned z W_rev u_rev' := by
  induction h with
  | nil_nil => exact ⟨[], List.nil_prefix, InexAligned.done⟩
  | del _ ih =>
    obtain ⟨u', hpref, hal⟩ := ih
    exact ⟨u', hpref, InexAligned.del hal⟩
  | @ins z b W u _ ih =>
    cases W with
    | nil => exact ⟨[], List.nil_prefix, InexAligned.done⟩
    | cons a W' =>
      obtain ⟨u', hpref, hal⟩ := ih
      exact ⟨b :: u', List.cons_prefix_cons.2 ⟨rfl, hpref⟩, InexAligned.ins hal⟩
  | match_head _ ih =>
    obtain ⟨u', hpref, hal⟩ := ih
    exact ⟨_ :: u', List.cons_prefix_cons.2 ⟨rfl, hpref⟩, InexAligned.match_head hal⟩
  | subst _ ih =>
    obtain ⟨u', hpref, hal⟩ := ih
    exact ⟨_ :: u', List.cons_prefix_cons.2 ⟨rfl, hpref⟩, InexAligned.subst hal⟩

end EditDistance

section InexactMatch

variable {α : Type*} [LinearOrder α]

/-- Recursive backward inexact search (`InexRecur`, Listing 2, `main.tex:107-124`) processing the
reversed pattern `W_rev` right-to-left with remaining edit budget `z` over alphabet list
`alphabet`. Each loop iteration computes fresh `(k', l') = backwardStep R b k l` and recurses when
`k' ≤ l'`. -/
def inexRecurRev (R : List α) (alphabet : List α) :
    List α → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, k, l => [(k, l)]
  | a :: rest, 0, k, l =>
    alphabet.flatMap fun b ↦
      let p := backwardStep R b k l
      if p.1 ≤ p.2 then
        if b = a then inexRecurRev R alphabet rest 0 p.1 p.2 else []
      else []
  | a :: rest, z + 1, k, l =>
    inexRecurRev R alphabet rest z k l ++
    alphabet.flatMap fun b ↦
      let p := backwardStep R b k l
      if p.1 ≤ p.2 then
        inexRecurRev R alphabet (a :: rest) z p.1 p.2 ++
        if b = a then
          inexRecurRev R alphabet rest (z + 1) p.1 p.2
        else
          inexRecurRev R alphabet rest z p.1 p.2
      else []
termination_by W_rev z _ _ => z + W_rev.length

/-- Top-level `InexRecur` entry point starting from the full `BWM(R)` interval `(0, R.length)`
(`main.tex:107-124`). -/
def inexRecur (R : List α) (alphabet : List α) (W : List α) (z : ℕ) : List (ℕ × ℕ) :=
  inexRecurRev R alphabet W.reverse z 0 R.length

/-- Literal-indentation variant of Listing 2 (`main.tex:117-122`), where the `b = W[i]` / `b ≠ W[i]`
recursive calls are not guarded by `k' ≤ l'`. -/
def inexRecurRevUnguarded (R : List α) (alphabet : List α) :
    List α → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, k, l => [(k, l)]
  | a :: rest, 0, k, l =>
    alphabet.flatMap fun b ↦
      let p := backwardStep R b k l
      if b = a then inexRecurRevUnguarded R alphabet rest 0 p.1 p.2 else []
  | a :: rest, z + 1, k, l =>
    inexRecurRevUnguarded R alphabet rest z k l ++
    alphabet.flatMap fun b ↦
      let p := backwardStep R b k l
      (if p.1 ≤ p.2 then inexRecurRevUnguarded R alphabet (a :: rest) z p.1 p.2 else []) ++
      if b = a then
        inexRecurRevUnguarded R alphabet rest (z + 1) p.1 p.2
      else
        inexRecurRevUnguarded R alphabet rest z p.1 p.2
termination_by W_rev z _ _ => z + W_rev.length

/-- Top-level unguarded `InexRecur` variant (`main.tex:117-122`). -/
def inexRecurUnguarded (R : List α) (alphabet : List α) (W : List α) (z : ℕ) : List (ℕ × ℕ) :=
  inexRecurRevUnguarded R alphabet W.reverse z 0 R.length

/-- Predicate asserting that `BWM(R)` row `r` lies in some interval returned by `InexRecur`. -/
def InexMatched {n : ℕ} (intervals : List (ℕ × ℕ)) (r : Fin n) : Prop :=
  ∃ iv ∈ intervals, iv.1 ≤ r.val ∧ r.val ≤ iv.2

private theorem inexMatched_append {n : ℕ} {xs ys : List (ℕ × ℕ)} {r : Fin n} :
    InexMatched (xs ++ ys) r ↔ InexMatched xs r ∨ InexMatched ys r := by
  unfold InexMatched
  simp [List.mem_append, or_and_right, exists_or]

private theorem inexMatched_flatMap {β : Type*} {n : ℕ} {xs : List β} {f : β → List (ℕ × ℕ)}
    {r : Fin n} :
    InexMatched (xs.flatMap f) r ↔ ∃ x ∈ xs, InexMatched (f x) r := by
  unfold InexMatched
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨iv, ⟨x, hx, hiv⟩, h1, h2⟩
    exact ⟨x, hx, iv, hiv, h1, h2⟩
  · rintro ⟨x, hx, iv, hiv, h1, h2⟩
    exact ⟨iv, ⟨x, hx, hiv⟩, h1, h2⟩

private theorem not_inexMatched_of_empty_interval (R : List α) (alphabet : List α)
    (W_rev : List α) (z : ℕ) :
    ∀ k l, l < k → ∀ r : Fin (R.length + 1),
      ¬ InexMatched (inexRecurRevUnguarded R alphabet W_rev z k l) r := by
  induction hn : z + W_rev.length using Nat.strong_induction_on generalizing W_rev z with
  | ind m ih =>
    intro k l hgt r
    cases W_rev with
    | nil =>
      unfold inexRecurRevUnguarded InexMatched
      simp only [List.mem_singleton, exists_eq_left, not_and]
      intro h1 h2; omega
    | cons a rest =>
      cases z with
      | zero =>
        unfold inexRecurRevUnguarded
        rw [inexMatched_flatMap]
        rintro ⟨b, _, hmatch⟩
        split_ifs at hmatch with hba
        · exact ih (0 + rest.length) (by simp at hn; omega) rest 0 rfl
            (backwardStep R b k l).1 (backwardStep R b k l).2
            (backwardStep_empty_of_gt R b hgt) r hmatch
        · simp [InexMatched] at hmatch
      | succ z' =>
        unfold inexRecurRevUnguarded
        rw [inexMatched_append, inexMatched_flatMap]
        rintro (hdel | ⟨b, _, hbranch⟩)
        · exact ih (z' + rest.length) (by simp at hn; omega) rest z' rfl k l hgt r hdel
        · rw [inexMatched_append] at hbranch
          have hgt' := backwardStep_empty_of_gt R b hgt
          rcases hbranch with hins | hsub
          · split_ifs at hins with hle
            · omega
            · simp [InexMatched] at hins
          · split_ifs at hsub with hba
            · exact ih ((z' + 1) + rest.length) (by simp at hn; omega) rest (z' + 1) rfl
                (backwardStep R b k l).1 (backwardStep R b k l).2 hgt' r hsub
            · exact ih (z' + rest.length) (by simp at hn; omega) rest z' rfl
                (backwardStep R b k l).1 (backwardStep R b k l).2 hgt' r hsub

/-- Guarding lines 119–122 of Listing 2 with `k' ≤ l'` preserves the exact set of matched rows
(`main.tex:117-122`). -/
theorem inexRecurRev_unguarded_matched_iff (R : List α) (alphabet : List α)
    (W_rev : List α) (z k l : ℕ) (r : Fin (R.length + 1)) :
    InexMatched (inexRecurRevUnguarded R alphabet W_rev z k l) r ↔
      InexMatched (inexRecurRev R alphabet W_rev z k l) r := by
  induction hn : z + W_rev.length using Nat.strong_induction_on generalizing W_rev z k l with
  | ind m ih =>
    cases W_rev with
    | nil => simp [inexRecurRevUnguarded, inexRecurRev]
    | cons a rest =>
      cases z with
      | zero =>
        unfold inexRecurRevUnguarded inexRecurRev
        rw [inexMatched_flatMap, inexMatched_flatMap]
        refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
        by_cases hle : (backwardStep R b k l).1 ≤ (backwardStep R b k l).2
        · simp only [hle, ↓reduceIte]
          split_ifs with hba
          · exact ih (0 + rest.length) (by simp at hn; omega) rest 0
              (backwardStep R b k l).1 (backwardStep R b k l).2 rfl
          · rfl
        · simp only [hle, ↓reduceIte]
          have hgt : (backwardStep R b k l).2 < (backwardStep R b k l).1 := not_le.1 hle
          split_ifs with hba
          · exact iff_of_false
              (not_inexMatched_of_empty_interval R alphabet rest 0 _ _ hgt r)
              (by simp [InexMatched])
          · rfl
      | succ z' =>
        unfold inexRecurRevUnguarded inexRecurRev
        rw [inexMatched_append, inexMatched_append, inexMatched_flatMap, inexMatched_flatMap]
        refine or_congr
          (ih (z' + rest.length) (by simp at hn; omega) rest z' k l rfl)
          (exists_congr fun b ↦ and_congr_right fun _ ↦ ?_)
        by_cases hle : (backwardStep R b k l).1 ≤ (backwardStep R b k l).2
        · simp only [hle, ↓reduceIte, inexMatched_append]
          refine or_congr
            (ih (z' + (a :: rest).length) (by omega) (a :: rest) z' _ _ rfl) ?_
          split_ifs with hba
          · exact ih ((z' + 1) + rest.length) (by simp at hn; omega) rest (z' + 1) _ _ rfl
          · exact ih (z' + rest.length) (by simp at hn; omega) rest z' _ _ rfl
        · simp only [hle, ↓reduceIte, inexMatched_append]
          have hgt : (backwardStep R b k l).2 < (backwardStep R b k l).1 := not_le.1 hle
          constructor
          · rintro (h1 | h2)
            · simp [InexMatched] at h1
            · split_ifs at h2 with hba
              · exact absurd h2
                  (not_inexMatched_of_empty_interval R alphabet rest (z' + 1) _ _ hgt r)
              · exact absurd h2
                  (not_inexMatched_of_empty_interval R alphabet rest z' _ _ hgt r)
          · intro h; simp [InexMatched] at h

/-- Top-level equivalence between the guarded and unguarded variants of Listing 2. -/
theorem inexRecur_unguarded_matched_iff (R : List α) (alphabet : List α) (W : List α) (z : ℕ)
    (r : Fin (R.length + 1)) :
    InexMatched (inexRecurUnguarded R alphabet W z) r ↔
      InexMatched (inexRecur R alphabet W z) r :=
  inexRecurRev_unguarded_matched_iff R alphabet W.reverse z 0 R.length r

private theorem exactInterval_prefix_iff (R : List α) (P : List α) {k l : ℕ}
    (hkl : IsExactInterval R P k l) (r : Fin (R.length + 1)) :
    (k ≤ r.val ∧ r.val ≤ l) ↔ P <+: R.drop (suffixArray R r).val := by
  have h1 := (isExactInterval_iff R P k l).1 hkl r
  have h2 := exactRecur_matches_positions R P r
  have h3 := (isExactInterval_iff R P _ _).1 (exactRecur_spec R P) r
  rw [h1, ← h3, h2]

private theorem inexRecurRev_matched_iff (R : List α) (alphabet : List α)
    (halph : ∀ b : α, b ∈ alphabet) (W_rev : List α) (z : ℕ) :
    ∀ (P : List α) (k l : ℕ), IsExactInterval R P k l →
      ∀ r : Fin (R.length + 1),
        InexMatched (inexRecurRev R alphabet W_rev z k l) r ↔
          ∃ u_rev, InexAligned z W_rev u_rev ∧
            (u_rev.reverse ++ P) <+: R.drop (suffixArray R r).val := by
  induction hn : z + W_rev.length using Nat.strong_induction_on generalizing W_rev z with
  | ind m ih =>
    intro P k l hkl r
    cases W_rev with
    | nil =>
      unfold inexRecurRev InexMatched
      simp only [List.mem_singleton, exists_eq_left]
      rw [exactInterval_prefix_iff R P hkl r]
      constructor
      · intro hp
        exact ⟨[], InexAligned.done, by simpa using hp⟩
      · rintro ⟨u_rev, hal, hp⟩
        rw [inexAligned_nil_iff] at hal
        subst hal
        simpa using hp
    | cons a rest =>
      cases z with
      | zero =>
        unfold inexRecurRev
        rw [inexMatched_flatMap]
        constructor
        · rintro ⟨b, _, hbranch⟩
          dsimp only at hbranch
          split_ifs at hbranch with hle hba
          · subst hba
            have hstep := backwardStep_spec R b P hkl
            rw [ih (0 + rest.length) (by simp only [List.length_cons] at hn; omega)
              rest 0 rfl (b :: P) _ _ hstep r] at hbranch
            obtain ⟨u_rev, hal, hp⟩ := hbranch
            exact ⟨b :: u_rev, InexAligned.match_head hal, by simpa [List.append_assoc] using hp⟩
          · simp [InexMatched] at hbranch
          · simp [InexMatched] at hbranch
        · rintro ⟨u_rev, hal, hp⟩
          rw [inexAligned_zero_iff] at hal
          subst hal
          have hstep := backwardStep_spec R a P hkl
          have hle : (backwardStep R a k l).1 ≤ (backwardStep R a k l).2 := by
            have hpref_a : (a :: P) <+: R.drop ((suffixArray R r).val + rest.length) := by
              rcases hp with ⟨t, ht⟩
              have hdrop : (R.drop (suffixArray R r).val).drop rest.length = (a :: P) ++ t := by
                have hrev : (a :: rest).reverse ++ P = rest.reverse ++ (a :: P) := by simp
                rw [hrev, List.append_assoc] at ht
                rw [← ht, List.drop_left' (by simp)]
              rw [List.drop_drop] at hdrop
              exact ⟨t, hdrop.symm⟩
            have hbound : (suffixArray R r).val + rest.length ≤ R.length := by
              rcases hp with ⟨t, ht⟩
              have hlen := congrArg List.length ht
              simp at hlen
              omega
            let pos : Fin (R.length + 1) := ⟨(suffixArray R r).val + rest.length, by omega⟩
            let r' := (suffixArray R).symm pos
            have hr' : (backwardStep R a k l).1 ≤ r'.val ∧ r'.val ≤ (backwardStep R a k l).2 := by
              rw [exactInterval_prefix_iff R (a :: P) hstep r']
              simpa [r', pos] using hpref_a
            omega
          refine ⟨a, halph a, ?_⟩
          simp only [hle, ↓reduceIte]
          rw [ih (0 + rest.length) (by simp at hn; omega) rest 0 rfl (a :: P) _ _ hstep r]
          exact ⟨rest, inexAligned_zero_iff.2 rfl, by simpa [List.append_assoc] using hp⟩
      | succ z' =>
        unfold inexRecurRev
        rw [inexMatched_append, inexMatched_flatMap]
        constructor
        · rintro (hdel | ⟨b, _, hbranch⟩)
          · rw [ih (z' + rest.length) (by simp at hn; omega) rest z' rfl P k l hkl r] at hdel
            obtain ⟨u_rev, hal, hp⟩ := hdel
            exact ⟨u_rev, InexAligned.del hal, hp⟩
          · dsimp only at hbranch
            by_cases hle : (backwardStep R b k l).1 ≤ (backwardStep R b k l).2
            · simp only [hle, ↓reduceIte] at hbranch
              have hstep := backwardStep_spec R b P hkl
              rw [inexMatched_append] at hbranch
              rcases hbranch with hins | hsub
              · rw [ih (z' + (a :: rest).length) (by omega) (a :: rest) z' rfl
                    (b :: P) _ _ hstep r] at hins
                obtain ⟨u_rev, hal, hp⟩ := hins
                exact ⟨b :: u_rev, InexAligned.ins hal, by simpa [List.append_assoc] using hp⟩
              · by_cases hba : b = a
                · subst hba
                  simp only [↓reduceIte] at hsub
                  rw [ih ((z' + 1) + rest.length) (by simp only [List.length_cons] at hn; omega)
                      rest (z' + 1) rfl (b :: P) _ _ hstep r] at hsub
                  obtain ⟨u_rev, hal, hp⟩ := hsub
                  exact ⟨b :: u_rev, InexAligned.match_head hal, by
                    simpa [List.append_assoc] using hp⟩
                · simp only [hba, ↓reduceIte] at hsub
                  rw [ih (z' + rest.length) (by simp only [List.length_cons] at hn; omega)
                      rest z' rfl (b :: P) _ _ hstep r] at hsub
                  obtain ⟨u_rev, hal, hp⟩ := hsub
                  exact ⟨b :: u_rev, InexAligned.subst hal, by
                    simpa [List.append_assoc] using hp⟩
            · simp only [hle, ↓reduceIte] at hbranch
              simp [InexMatched] at hbranch
        · rintro ⟨u_rev, hal, hp⟩
          have mk_hle : ∀ (b : α) (u' : List α),
              (u'.reverse ++ (b :: P)) <+: R.drop (suffixArray R r).val →
              (backwardStep R b k l).1 ≤ (backwardStep R b k l).2 := by
            intro b u' hp'
            have hstep := backwardStep_spec R b P hkl
            have hbound : (suffixArray R r).val + u'.length ≤ R.length := by
              rcases hp' with ⟨t, ht⟩
              have hlen := congrArg List.length ht
              simp at hlen
              omega
            let pos : Fin (R.length + 1) := ⟨(suffixArray R r).val + u'.length, by omega⟩
            let r' := (suffixArray R).symm pos
            have hpref_b : (b :: P) <+: R.drop ((suffixArray R r).val + u'.length) := by
              rcases hp' with ⟨t, ht⟩
              have hdrop : (R.drop (suffixArray R r).val).drop u'.length = (b :: P) ++ t := by
                rw [List.append_assoc] at ht
                rw [← ht, List.drop_left' (by simp)]
              rw [List.drop_drop] at hdrop
              exact ⟨t, hdrop.symm⟩
            have hr' : (backwardStep R b k l).1 ≤ r'.val ∧ r'.val ≤ (backwardStep R b k l).2 := by
              rw [exactInterval_prefix_iff R (b :: P) hstep r']
              simpa [r', pos] using hpref_b
            omega
          cases hal with
          | del hal' =>
            left
            rw [ih (z' + rest.length) (by simp at hn; omega) rest z' rfl P k l hkl r]
            exact ⟨u_rev, hal', hp⟩
          | @ins _ b _ _ u' hal' =>
            right
            have hp' : (u'.reverse ++ (b :: P)) <+: R.drop (suffixArray R r).val := by
              simpa [List.append_assoc] using hp
            have hle := mk_hle b u' hp'
            refine ⟨b, halph b, ?_⟩
            simp only [hle, ↓reduceIte, inexMatched_append]
            left
            rw [ih (z' + (a :: rest).length) (by omega) (a :: rest) z' rfl
                (b :: P) _ _ (backwardStep_spec R b P hkl) r]
            exact ⟨u', hal', hp'⟩
          | @match_head _ _ _ u' hal' =>
            right
            have hp' : (u'.reverse ++ (a :: P)) <+: R.drop (suffixArray R r).val := by
              simpa [List.append_assoc] using hp
            have hle := mk_hle a u' hp'
            refine ⟨a, halph a, ?_⟩
            simp only [hle, ↓reduceIte, inexMatched_append]
            right
            rw [ih ((z' + 1) + rest.length) (by simp at hn; omega) rest (z' + 1) rfl
                (a :: P) _ _ (backwardStep_spec R a P hkl) r]
            exact ⟨u', hal', hp'⟩
          | @subst _ _ b _ u' hal' =>
            right
            have hp' : (u'.reverse ++ (b :: P)) <+: R.drop (suffixArray R r).val := by
              simpa [List.append_assoc] using hp
            have hle := mk_hle b u' hp'
            refine ⟨b, halph b, ?_⟩
            simp only [hle, ↓reduceIte, inexMatched_append]
            right
            by_cases hba : b = a
            · subst hba
              simp only [↓reduceIte]
              rw [ih ((z' + 1) + rest.length) (by simp at hn; omega) rest (z' + 1) rfl
                  (b :: P) _ _ (backwardStep_spec R b P hkl) r]
              -- Lift InexAligned z' to InexAligned (z' + 1) via monotonicity? No: we can derive
              -- InexAligned (z' + 1) rest u' directly by proving inexAligned_mono!
              have hmono : ∀ {m₁ m₂ : ℕ} {X Y : List α},
                  InexAligned m₁ X Y → m₁ ≤ m₂ → InexAligned m₂ X Y := by
                intro m₁ m₂ X Y h hm
                induction h generalizing m₂ with
                | done => exact InexAligned.done
                | del _ ih' =>
                  obtain ⟨q, rfl⟩ : ∃ q, m₂ = q + 1 := ⟨m₂ - 1, by omega⟩
                  exact InexAligned.del (ih' (by omega))
                | ins _ ih' =>
                  obtain ⟨q, rfl⟩ : ∃ q, m₂ = q + 1 := ⟨m₂ - 1, by omega⟩
                  exact InexAligned.ins (ih' (by omega))
                | match_head _ ih' => exact InexAligned.match_head (ih' hm)
                | subst _ ih' =>
                  obtain ⟨q, rfl⟩ : ∃ q, m₂ = q + 1 := ⟨m₂ - 1, by omega⟩
                  exact InexAligned.subst (ih' (by omega))
              exact ⟨u', hmono hal' (Nat.le_succ z'), hp'⟩
            · simp only [hba, ↓reduceIte]
              rw [ih (z' + rest.length) (by simp at hn; omega) rest z' rfl
                  (b :: P) _ _ (backwardStep_spec R b P hkl) r]
              exact ⟨u', hal', hp'⟩

/-- Exact characterization of all rows matched by `InexRecur` (Listing 2, `main.tex:107-124`). -/
theorem inexRecur_matched_iff (R : List α) (alphabet : List α) (halph : ∀ b : α, b ∈ alphabet)
    (W : List α) (z : ℕ) (r : Fin (R.length + 1)) :
    InexMatched (inexRecur R alphabet W z) r ↔
      ∃ u, InexAligned z W.reverse u.reverse ∧ u <+: R.drop (suffixArray R r).val := by
  unfold inexRecur
  rw [inexRecurRev_matched_iff R alphabet halph W.reverse z [] 0 R.length (isExactInterval_nil R) r]
  constructor
  · rintro ⟨u_rev, hal, hp⟩
    exact ⟨u_rev.reverse, by simpa using hal, by simpa using hp⟩
  · rintro ⟨u, hal, hp⟩
    exact ⟨u.reverse, hal, by simpa using hp⟩

/-- Soundness of `InexRecur` (Listing 2, `main.tex:104-125`): every `BWM(R)` row returned by
`inexRecur R alphabet W z` starts a substring `u` of `R` with Levenshtein edit distance `≤ z` from
`W`. -/
theorem inexRecur_sound (R : List α) (alphabet : List α) (halph : ∀ b : α, b ∈ alphabet)
    (W : List α) (z : ℕ) {r : Fin (R.length + 1)}
    (hm : InexMatched (inexRecur R alphabet W z) r) :
    ∃ u, u <+: R.drop (suffixArray R r).val ∧ LevenshteinLE z W u := by
  rw [inexRecur_matched_iff R alphabet halph W z r] at hm
  obtain ⟨u, hal, hp⟩ := hm
  exact ⟨u, hp, by simpa using inexAligned_to_levenshteinLE hal⟩

/-- Completeness of `InexRecur` (Listing 2, `main.tex:104-125`): if `u` occurs at position `p` in
`R` with `LevenshteinLE z W u`, then some suffix `u'` of `u` (obtained by dropping any leading
unmatched reference insertions) occurs in `R` with `LevenshteinLE z W u'` and its `BWM(R)` row is
returned by `inexRecur R alphabet W z`. -/
theorem inexRecur_complete_suffix (R : List α) (alphabet : List α) (halph : ∀ b : α, b ∈ alphabet)
    (W : List α) (z : ℕ) {p : ℕ} (hp_le : p ≤ R.length) {u : List α}
    (hu : u <+: R.drop p) (hlev : LevenshteinLE z W u) :
    ∃ u', u' <:+ u ∧ LevenshteinLE z W u' ∧
      ∃ r : Fin (R.length + 1),
        u' <+: R.drop (suffixArray R r).val ∧ InexMatched (inexRecur R alphabet W z) r := by
  have hrev := levenshteinLE_reverse hlev
  obtain ⟨u_rev', hpref, hal⟩ := levenshteinLE_to_inexAligned_prefix hrev
  let u' := u_rev'.reverse
  have hsuf : u' <:+ u := by
    rcases hpref with ⟨t, ht⟩
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa [u'] using this
  have hlev' : LevenshteinLE z W u' := by
    simpa [u'] using inexAligned_to_levenshteinLE hal
  obtain ⟨pre, hpre⟩ := hsuf
  have hbound : p + pre.length ≤ R.length := by
    rcases hu with ⟨t, ht⟩
    have hlen := congrArg List.length ht
    have hlen2 := congrArg List.length hpre
    simp at hlen hlen2
    omega
  let pos : Fin (R.length + 1) := ⟨p + pre.length, by omega⟩
  let r := (suffixArray R).symm pos
  have hu'_pref : u' <+: R.drop (suffixArray R r).val := by
    rcases hu with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hdrop : (R.drop p).drop pre.length = u' ++ t := by
      rw [← ht, ← hpre, List.append_assoc, List.drop_left]
    rw [List.drop_drop] at hdrop
    simpa [r, pos] using hdrop.symm
  refine ⟨u', ⟨pre, hpre⟩, hlev', r, hu'_pref, ?_⟩
  rw [inexRecur_matched_iff R alphabet halph W z r]
  exact ⟨u', by simpa [u'] using hal, hu'_pref⟩

/-- Existence equivalence: `inexRecur R alphabet W z` matches at least one row if and only if `R`
contains a substring within Levenshtein edit distance `≤ z` of `W`. -/
theorem inexRecur_nonempty_iff (R : List α) (alphabet : List α) (halph : ∀ b : α, b ∈ alphabet)
    (W : List α) (z : ℕ) :
    (∃ r : Fin (R.length + 1), InexMatched (inexRecur R alphabet W z) r) ↔
      ∃ p ≤ R.length, ∃ u, u <+: R.drop p ∧ LevenshteinLE z W u := by
  constructor
  · rintro ⟨r, hm⟩
    obtain ⟨u, hp, hlev⟩ := inexRecur_sound R alphabet halph W z hm
    exact ⟨(suffixArray R r).val, Nat.lt_succ_iff.1 (suffixArray R r).isLt, u, hp, hlev⟩
  · rintro ⟨p, hple, u, hu, hlev⟩
    obtain ⟨_, _, _, r, _, hm⟩ := inexRecur_complete_suffix R alphabet halph W z hple hu hlev
    exact ⟨r, hm⟩

/-- At `z = 0` (zero allowed edits), `InexRecur` matches the exact same `BWM(R)` rows as
`ExactRecur` (Listing 1, `main.tex:91-125`). -/
theorem inexRecur_zero_iff_exactRecur (R : List α) (alphabet : List α)
    (halph : ∀ b : α, b ∈ alphabet) (W : List α) (r : Fin (R.length + 1)) :
    InexMatched (inexRecur R alphabet W 0) r ↔
      (exactRecur R W 0 R.length).1 ≤ r.val ∧ r.val ≤ (exactRecur R W 0 R.length).2 := by
  rw [inexRecur_matched_iff R alphabet halph W 0 r, exactRecur_matches_positions R W r]
  constructor
  · rintro ⟨u, hal, hp⟩
    rw [inexAligned_zero_iff] at hal
    have hu : W = u := by
      have := congrArg List.reverse hal
      simpa using this
    rwa [hu]
  · intro hp
    exact ⟨W, inexAligned_zero_iff.2 rfl, hp⟩

/-- Over the 4-letter DNA alphabet (`|Σ| = 4`), one recursive step of `InexRecur` invokes
`backwardStep` for all 4 symbols, requiring `2 * 4 = 8` `Occ` evaluations (compared to `2` for
`ExactRecur`) (`main.tex:40, 128`). -/
theorem dna_inexRecur_occ_queries_per_step :
    2 * Fintype.card DNA = 8 := by
  simp

end InexactMatch

end Papers.arxiv_1811_06127

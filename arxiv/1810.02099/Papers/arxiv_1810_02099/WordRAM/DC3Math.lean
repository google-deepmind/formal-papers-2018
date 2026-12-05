module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Mathematical Correctness of Kärkkäinen–Sanders DC3

Provides the pure combinatorial lemmas underlying linear-time DC3 (difference-cover-3 / skew)
suffix array construction on positive-integer strings (`∀ i < n, 1 ≤ S[i]` with `0` as sentinel):

1. Zero-padded character accessor `dc3At` and 1-, 2-, 3-step suffix comparison characterizations.
2. Sample index bijection (`dc3N0`, `dc3N2`, `dc3M`, `dc3Pos`, `dc3Idx`) with dummy position `n`
   when `n % 3 = 1` so that the mod-1 / mod-2 boundary triple is always unique.
3. Exact reduction equivalence: `IsSuffixArray R sa12` implies `sa12` orders all sample suffixes
   in `S` by `S.drop`.
4. Exact single-pass `S0` sorting (`sa0`) and merge comparator (`dc3Lt012`) characterizations.
5. Geometric size decay `4 * dc3M n ≤ 3 * n` for `n ≥ 4`, bounding total recursive work and
   memory across all DC3 levels by `≤ 4 * (n + 1)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Zero-padded accessor and suffix-comparison unfoldings -/

/-- Zero-padded character accessor for a `List ℕ` string (`0` beyond the end). -/
@[expose] def dc3At (S : List ℕ) (i : ℕ) : ℕ :=
  if h : i < S.length then S[i] else 0

/-- In-bounds evaluation of `dc3At`. -/
theorem dc3At_of_lt {S : List ℕ} {i : ℕ} (hi : i < S.length) : dc3At S i = S[i] :=
  dite_eq_left hi

/-- All entries of `S` are strictly positive (`≥ 1`), keeping `0` as a unique sentinel. -/
@[expose] def AllPos (S : List ℕ) : Prop :=
  ∀ i (hi : i < S.length), 1 ≤ S[i]

theorem dc3At_pos {S : List ℕ} (hpos : AllPos S) {i : ℕ} (hi : i < S.length) :
    1 ≤ dc3At S i := by
  simp only [dc3At, hi, ↓reduceDIte]; exact hpos i hi

theorem dc3At_eq_zero_of_ge (S : List ℕ) {i : ℕ} (hi : S.length ≤ i) :
    dc3At S i = 0 := by
  simp only [dc3At, not_lt.mpr hi, ↓reduceDIte]

theorem dc3At_eq_zero_iff {S : List ℕ} (hpos : AllPos S) {i : ℕ} :
    dc3At S i = 0 ↔ S.length ≤ i := by
  constructor
  · intro h0; by_contra hlt
    have := dc3At_pos hpos (not_le.mp hlt); omega
  · exact dc3At_eq_zero_of_ge S

/-- One-step characterization of lexicographic suffix order using zero padding. -/
theorem drop_lt_iff_dc3At {S : List ℕ} (hpos : AllPos S) {i j : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ S.length) :
    S.drop i < S.drop j ↔
      dc3At S i < dc3At S j ∨ (dc3At S i = dc3At S j ∧ S.drop (i + 1) < S.drop (j + 1)) := by
  by_cases hil : i < S.length <;> by_cases hjl : j < S.length
  · rw [List.drop_eq_getElem_cons hil, List.drop_eq_getElem_cons hjl]
    simp only [dc3At, hil, hjl, ↓reduceDIte]
    generalize S[i] = x
    generalize S[j] = y
    constructor
    · intro h
      cases h with
      | rel hlt => exact Or.inl hlt
      | cons hrest => exact Or.inr ⟨rfl, hrest⟩
    · rintro (hlt | ⟨rfl, hrest⟩)
      · exact List.Lex.rel hlt
      · exact List.Lex.cons hrest
  · have hje : j = S.length := by omega
    subst hje
    have h1 := dc3At_pos hpos hil
    have h0 := dc3At_eq_zero_of_ge S le_rfl
    rw [List.drop_eq_getElem_cons hil, List.drop_length]
    constructor
    · intro h; cases h
    · rintro (hlt | ⟨heq, _⟩) <;> omega
  · have hie : i = S.length := by omega
    subst hie
    have h0 := dc3At_eq_zero_of_ge S le_rfl
    have h1 := dc3At_pos hpos hjl
    rw [List.drop_length, List.drop_eq_getElem_cons hjl]
    constructor
    · intro _; exact Or.inl (by omega)
    · intro _; exact List.Lex.nil
  · have hie : i = S.length := by omega
    have hje : j = S.length := by omega
    subst hie; subst hje
    have hdrop : S.drop (S.length + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [hdrop, dc3At_eq_zero_of_ge S le_rfl]

/-- Two-step characterization of lexicographic suffix order using zero padding. -/
theorem drop_lt_iff_dc3Pair {S : List ℕ} (hpos : AllPos S) {i j : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ S.length) :
    S.drop i < S.drop j ↔
      dc3At S i < dc3At S j ∨
      (dc3At S i = dc3At S j ∧
        (dc3At S (i + 1) < dc3At S (j + 1) ∨
          (dc3At S (i + 1) = dc3At S (j + 1) ∧ S.drop (i + 2) < S.drop (j + 2)))) := by
  rw [drop_lt_iff_dc3At hpos hi hj]
  by_cases heq0 : dc3At S i = dc3At S j
  · simp only [heq0, lt_self_iff_false, false_or, true_and]
    by_cases hil : i < S.length
    · have hjl : j < S.length := by
        by_contra hge
        have := dc3At_pos hpos hil
        have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
      exact drop_lt_iff_dc3At hpos (by omega) (by omega)
    · have hie : i = S.length := by omega
      have hje : j = S.length := by
        have := (dc3At_eq_zero_iff hpos).mp (heq0.symm.trans (dc3At_eq_zero_of_ge S (by omega)))
        omega
      subst hie; subst hje
      simp [List.drop_eq_nil_iff.mpr (by omega : S.length ≤ S.length + 1),
        List.drop_eq_nil_iff.mpr (by omega : S.length ≤ S.length + 2),
        dc3At_eq_zero_of_ge S (by omega : S.length ≤ S.length + 1)]
  · simp [heq0]

/-- Strict lexicographic comparison on triples `(a0, a1, a2) < (b0, b1, b2)`. -/
@[expose] def dc3TripleLt (S : List ℕ) (i j : ℕ) : Prop :=
  dc3At S i < dc3At S j ∨
  (dc3At S i = dc3At S j ∧
    (dc3At S (i + 1) < dc3At S (j + 1) ∨
      (dc3At S (i + 1) = dc3At S (j + 1) ∧ dc3At S (i + 2) < dc3At S (j + 2))))

/-- Equality of length-3 windows starting at `i` and `j`. -/
@[expose] def dc3TripleEq (S : List ℕ) (i j : ℕ) : Prop :=
  dc3At S i = dc3At S j ∧ dc3At S (i + 1) = dc3At S (j + 1) ∧ dc3At S (i + 2) = dc3At S (j + 2)

/-- First-character strict inequality implies `dc3TripleLt`. -/
theorem dc3TripleLt_of_fst_lt {S : List ℕ} {i j : ℕ} (h : dc3At S i < dc3At S j) :
    dc3TripleLt S i j :=
  Or.inl h

/-- Tie on the first character with strict tail inequality implies `dc3TripleLt`. -/
theorem dc3TripleLt_of_fst_eq {S : List ℕ} {i j : ℕ} (heq : dc3At S i = dc3At S j)
    (hrest : dc3At S (i + 1) < dc3At S (j + 1) ∨
      (dc3At S (i + 1) = dc3At S (j + 1) ∧ dc3At S (i + 2) < dc3At S (j + 2))) :
    dc3TripleLt S i j :=
  Or.inr ⟨heq, hrest⟩

/-- Componentwise equality of the three characters yields `dc3TripleEq`. -/
theorem dc3TripleEq_of_eqs {S : List ℕ} {i j : ℕ}
    (h0 : dc3At S i = dc3At S j) (h1 : dc3At S (i + 1) = dc3At S (j + 1))
    (h2 : dc3At S (i + 2) = dc3At S (j + 2)) : dc3TripleEq S i j :=
  ⟨h0, h1, h2⟩

instance (S : List ℕ) (i j : ℕ) : Decidable (dc3TripleEq S i j) := by
  unfold dc3TripleEq; infer_instance

/-- Three-step characterization of lexicographic suffix order using zero padding. -/
theorem drop_lt_iff_dc3Triple {S : List ℕ} (hpos : AllPos S) {i j : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ S.length) :
    S.drop i < S.drop j ↔
      dc3TripleLt S i j ∨ (dc3TripleEq S i j ∧ S.drop (i + 3) < S.drop (j + 3)) := by
  rw [drop_lt_iff_dc3Pair hpos hi hj]
  unfold dc3TripleLt dc3TripleEq
  by_cases h0 : dc3At S i = dc3At S j
  · simp only [h0, lt_self_iff_false, false_or, true_and]
    by_cases h1 : dc3At S (i + 1) = dc3At S (j + 1)
    · simp only [h1, lt_self_iff_false, false_or, true_and]
      by_cases hi1 : i + 1 < S.length
      · have hj1 : j + 1 < S.length := by
          by_contra hge
          have := dc3At_pos hpos hi1
          have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
        exact drop_lt_iff_dc3At hpos (by omega) (by omega)
      · have hi2 : S.length ≤ i + 2 := by omega
        have hj2 : S.length ≤ j + 2 := by
          have := (dc3At_eq_zero_iff hpos).mp (h1.symm.trans (dc3At_eq_zero_of_ge S (by omega)))
          omega
        simp [List.drop_eq_nil_iff.mpr hi2, List.drop_eq_nil_iff.mpr hj2,
          List.drop_eq_nil_iff.mpr (by omega : S.length ≤ i + 3),
          List.drop_eq_nil_iff.mpr (by omega : S.length ≤ j + 3),
          dc3At_eq_zero_of_ge S hi2, dc3At_eq_zero_of_ge S hj2]
    · simp [h1]
  · simp [h0]

/-- Distinct suffixes in `[0, S.length]` have distinct `S.drop` (trichotomy on suffixes). -/
theorem drop_ne_of_ne {S : List ℕ} {i j : ℕ} (hi : i ≤ S.length) (hj : j ≤ S.length)
    (hne : i ≠ j) : S.drop i ≠ S.drop j := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_drop] at hlen; omega

/-! ## DC3 sample dimensions, bijection, and geometric decay -/

/-- Number of `0 (mod 3)` positions in `[0, n)` (also the size of the padded `1 (mod 3)` half). -/
abbrev dc3N0 (n : ℕ) : ℕ := (n + 2) / 3

/-- Number of `2 (mod 3)` positions in `[0, n)`. -/
abbrev dc3N2 (n : ℕ) : ℕ := n / 3

/-- Total size of the DC3 sample set `S12` (`n0 + n2`, including dummy `n` iff `n % 3 = 1`). -/
abbrev dc3M (n : ℕ) : ℕ := dc3N0 n + dc3N2 n

/-- Maps a compact sample index `t < dc3M n` to its text position (`3 * t + 1` or
`3 * (t - n0) + 2`). -/
@[expose] def dc3Pos (n t : ℕ) : ℕ :=
  if t < dc3N0 n then 3 * t + 1 else 3 * (t - dc3N0 n) + 2

/-- First half (`1 (mod 3)`) formula for `dc3Pos`. -/
theorem dc3Pos_of_lt {n t : ℕ} (ht : t < dc3N0 n) : dc3Pos n t = 3 * t + 1 :=
  ite_eq_left ht

/-- Second half (`2 (mod 3)`) formula for `dc3Pos`. -/
theorem dc3Pos_of_ge {n t : ℕ} (ht : dc3N0 n ≤ t) : dc3Pos n t = 3 * (t - dc3N0 n) + 2 :=
  ite_eq_right (not_lt.mpr ht)

/-- Inverse map from a sample text position `p` (`p % 3 ≠ 0`) to its compact sample index. -/
@[expose] def dc3Idx (n p : ℕ) : ℕ :=
  if p % 3 = 1 then p / 3 else dc3N0 n + p / 3

/-- `1 (mod 3)` formula for `dc3Idx`. -/
theorem dc3Idx_of_mod_one {n p : ℕ} (hp : p % 3 = 1) : dc3Idx n p = p / 3 :=
  ite_eq_left hp

/-- `2 (mod 3)` formula for `dc3Idx`. -/
theorem dc3Idx_of_mod_ne_one {n p : ℕ} (hp : p % 3 ≠ 1) : dc3Idx n p = dc3N0 n + p / 3 :=
  ite_eq_right hp

/-- Geometric decay: for `n ≥ 4`, `4 * dc3M n ≤ 3 * n` and `dc3M n < n`. -/
theorem dc3M_decay {n : ℕ} (hn : 4 ≤ n) : 4 * dc3M n ≤ 3 * n ∧ dc3M n < n := by
  unfold dc3M dc3N0 dc3N2; omega

/-- Elementary dimension bounds for `dc3N0`, `dc3N2`, and `dc3M` when `4 ≤ n`. -/
theorem dc3M_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ dc3N0 n ∧ dc3N0 n < n ∧ 3 ≤ dc3M n ∧ dc3M n ≤ n ∧
      dc3N0 n + n / 3 = dc3M n ∧ dc3N0 n = (n + 2) / 3 := by
  unfold dc3M dc3N0 dc3N2; omega

/-- Every second-half (`2 (mod 3)`) sample index maps strictly below `n`. -/
theorem dc3Pos_mod2_lt {n t : ℕ} (ht : t < dc3M n) (hge : dc3N0 n ≤ t) :
    3 * (t - dc3N0 n) + 2 < n := by
  dsimp only [dc3M, dc3N0, dc3N2] at ht hge ⊢; omega

/-- Branching index bound matching `dc3Idx` in the Word-RAM naming pass. -/
theorem dc3Idx_ite_lt {n p : ℕ} (hp : p ≤ n) (hmod : p % 3 ≠ 0) (hreal : p = n → n % 3 = 1) :
    (if p % 3 = 1 then p / 3 else dc3N0 n + p / 3) < dc3M n := by
  dsimp only [dc3M, dc3N0, dc3N2]; split_ifs <;> omega

theorem dc3Pos_le_n {n t : ℕ} (ht : t < dc3M n) : dc3Pos n t ≤ n := by
  unfold dc3Pos; split_ifs <;> (simp only [dc3M, dc3N0, dc3N2] at *; omega)

theorem dc3Pos_mod_ne_zero {n t : ℕ} : dc3Pos n t % 3 ≠ 0 := by
  unfold dc3Pos; split_ifs <;> omega

theorem dc3Pos_eq_n_iff {n t : ℕ} (ht : t < dc3M n) :
    dc3Pos n t = n ↔ n % 3 = 1 ∧ t + 1 = dc3N0 n := by
  unfold dc3Pos; split_ifs <;> (simp only [dc3M, dc3N0, dc3N2] at *; omega)

theorem dc3Idx_dc3Pos {n t : ℕ} (_ht : t < dc3M n) : dc3Idx n (dc3Pos n t) = t := by
  unfold dc3Idx dc3Pos; split_ifs <;> (simp only [dc3M, dc3N0, dc3N2] at *; omega)

theorem dc3Pos_dc3Idx {n p : ℕ} (hp : p ≤ n) (hmod : p % 3 ≠ 0)
    (hreal : p = n → n % 3 = 1) :
    dc3Idx n p < dc3M n ∧ dc3Pos n (dc3Idx n p) = p := by
  unfold dc3Pos dc3Idx dc3M dc3N0 dc3N2; split_ifs <;> omega

theorem dc3Pos_injective {n t₁ t₂ : ℕ} (h1 : t₁ < dc3M n) (h2 : t₂ < dc3M n)
    (heq : dc3Pos n t₁ = dc3Pos n t₂) : t₁ = t₂ := by
  have := congrArg (dc3Idx n) heq
  rwa [dc3Idx_dc3Pos h1, dc3Idx_dc3Pos h2] at this

/-- Key boundary uniqueness lemma: the last mod-1 sample index `t = dc3N0 n - 1` has a triple
distinct from every other sample index `t' < dc3M n`. -/
theorem dc3_boundary_triple_unique {S : List ℕ} (hpos : AllPos S) (hn : 1 ≤ S.length)
    {t : ℕ} (ht : t < dc3M S.length) (hne : t ≠ dc3N0 S.length - 1) :
    ¬ dc3TripleEq S (dc3Pos S.length (dc3N0 S.length - 1)) (dc3Pos S.length t) := by
  intro ⟨h0, h1, h2⟩
  set n := S.length
  have hn0 : 1 ≤ dc3N0 n := by unfold dc3N0; omega
  have hp_last : dc3Pos n (dc3N0 n - 1) = 3 * (dc3N0 n - 1) + 1 := by
    unfold dc3Pos; rw [ite_eq_left (by omega)]
  have hp_t_le : dc3Pos n t ≤ n := dc3Pos_le_n ht
  have hp_t_ne : dc3Pos n t ≠ dc3Pos n (dc3N0 n - 1) := fun heq =>
    hne (dc3Pos_injective ht (by unfold dc3M; omega) heq)
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · -- `n % 3 = 0`: last mod-1 is `n - 2`, triple is `(S[n-2], S[n-1], 0)`
    have hl : dc3Pos n (dc3N0 n - 1) = n - 2 := by rw [hp_last]; unfold dc3N0; omega
    have hz2 : dc3At S (dc3Pos n t + 2) = 0 := by
      rw [← h2, hl]; exact dc3At_eq_zero_of_ge S (by omega)
    have hge2 : n ≤ dc3Pos n t + 2 := (dc3At_eq_zero_iff hpos).mp hz2
    have hpos1 : 1 ≤ dc3At S (dc3Pos n t + 1) := by
      rw [← h1, hl]; exact dc3At_pos hpos (by omega)
    have hlt1 : dc3Pos n t + 1 < n := by
      by_contra hge; have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
    omega
  · -- `n % 3 = 1`: last mod-1 is `n`, triple is `(0, 0, 0)`
    have hl : dc3Pos n (dc3N0 n - 1) = n := by rw [hp_last]; unfold dc3N0; omega
    have hz0 : dc3At S (dc3Pos n t) = 0 := by
      rw [← h0, hl]; exact dc3At_eq_zero_of_ge S (by omega)
    have hge0 : n ≤ dc3Pos n t := (dc3At_eq_zero_iff hpos).mp hz0
    omega
  · -- `n % 3 = 2`: last mod-1 is `n - 1`, triple is `(S[n-1], 0, 0)`
    have hl : dc3Pos n (dc3N0 n - 1) = n - 1 := by rw [hp_last]; unfold dc3N0; omega
    have hz1 : dc3At S (dc3Pos n t + 1) = 0 := by
      rw [← h1, hl]; exact dc3At_eq_zero_of_ge S (by omega)
    have hge1 : n ≤ dc3Pos n t + 1 := (dc3At_eq_zero_iff hpos).mp hz1
    have hpos0 : 1 ≤ dc3At S (dc3Pos n t) := by
      rw [← h0, hl]; exact dc3At_pos hpos (by omega)
    have hlt0 : dc3Pos n t < n := by
      by_contra hge; have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
    omega

/-! ## Core DC3 reduction equivalence -/

/-- A list `R` of length `dc3M S.length` is a valid DC3 triple-name string for `S` if its
entries faithfully reflect the lexicographic order of length-3 windows at sample positions. -/
@[expose] def IsDC3Reduced (S R : List ℕ) : Prop :=
  R.length = dc3M S.length ∧
  (∀ t (ht : t < R.length), 1 ≤ R[t]) ∧
  (∀ t₁ t₂ (h1 : t₁ < R.length) (h2 : t₂ < R.length),
    (R[t₁] < R[t₂] ↔ dc3TripleLt S (dc3Pos S.length t₁) (dc3Pos S.length t₂)) ∧
    (R[t₁] = R[t₂] ↔ dc3TripleEq S (dc3Pos S.length t₁) (dc3Pos S.length t₂)))

/-- Stepping by `+1` in the reduced string `R` corresponds to stepping by `+3` in `S`, provided
we are not at the mod-1 boundary `t = dc3N0 n - 1` or at the end `t = dc3M n - 1`. -/
theorem dc3Pos_succ_of_ne {n t : ℕ} (ht : t + 1 < dc3M n) (hne : t ≠ dc3N0 n - 1) :
    dc3Pos n (t + 1) = dc3Pos n t + 3 := by
  unfold dc3Pos; split_ifs <;> (simp only [dc3M, dc3N0, dc3N2] at *; omega)

/-- Core DC3 suffix-order equivalence: for any valid triple-name string `R` of `S` (`1 ≤ |S|`),
suffix order in `R` agrees identically with suffix order of the corresponding sample positions
in `S`. -/
theorem dc3_reduced_drop_lt_iff {S R : List ℕ} (hpos : AllPos S) (hn : 1 ≤ S.length)
    (hR : IsDC3Reduced S R) {t₁ t₂ : ℕ} (h1 : t₁ < R.length) (h2 : t₂ < R.length) :
    R.drop t₁ < R.drop t₂ ↔ S.drop (dc3Pos S.length t₁) < S.drop (dc3Pos S.length t₂) := by
  obtain ⟨hRlen, hRpos, hRord⟩ := hR
  -- Induct on `k = R.length - min t₁ t₂` (strong induction on fuel `k`)
  suffices hgen : ∀ k t₁ t₂ (h1 : t₁ < R.length) (h2 : t₂ < R.length),
      R.length - t₁ ≤ k →
      (R.drop t₁ < R.drop t₂ ↔ S.drop (dc3Pos S.length t₁) < S.drop (dc3Pos S.length t₂)) by
    exact hgen (R.length - t₁) t₁ t₂ h1 h2 le_rfl
  intro k; induction k with
  | zero => intro t₁ _ h1 _ hle; omega
  | succ k ih =>
    intro t₁ t₂ h1 h2 hle
    rcases eq_or_ne t₁ t₂ with rfl | hne
    · simp
    have hp1 : dc3Pos S.length t₁ ≤ S.length := dc3Pos_le_n (hRlen ▸ h1)
    have hp2 : dc3Pos S.length t₂ ≤ S.length := dc3Pos_le_n (hRlen ▸ h2)
    rw [drop_lt_iff_dc3At hRpos (le_of_lt h1) (le_of_lt h2),
      drop_lt_iff_dc3Triple hpos hp1 hp2]
    have hlt_iff := (hRord t₁ t₂ h1 h2).1
    have heq_iff := (hRord t₁ t₂ h1 h2).2
    have ha1 : dc3At R t₁ = R[t₁] := by simp [dc3At, h1]
    have ha2 : dc3At R t₂ = R[t₂] := by simp [dc3At, h2]
    rw [ha1, ha2, hlt_iff, heq_iff]
    by_cases hteq : dc3TripleEq S (dc3Pos S.length t₁) (dc3Pos S.length t₂)
    · simp only [hteq, true_and]
      have hnot_lt : ¬ dc3TripleLt S (dc3Pos S.length t₁) (dc3Pos S.length t₂) := by
        unfold dc3TripleLt; rcases hteq with ⟨e0, e1, e2⟩; omega
      simp only [hnot_lt, false_or]
      -- Neither `t₁` nor `t₂` can be the mod-1 boundary `dc3N0 n - 1`
      have ht1_nb : t₁ ≠ dc3N0 S.length - 1 := fun he => by
        subst he; exact dc3_boundary_triple_unique hpos hn (hRlen ▸ h2) (Ne.symm hne) hteq
      have ht2_nb : t₂ ≠ dc3N0 S.length - 1 := fun he => by
        subst he
        exact dc3_boundary_triple_unique hpos hn (hRlen ▸ h1) hne
          ⟨hteq.1.symm, hteq.2.1.symm, hteq.2.2.symm⟩
      -- Also neither can have `p + 2 ≥ S.length` (else the triple ends in `0`, making `p` unique!)
      have hp_lt_end : ∀ t, t < R.length → ∀ t', t' < R.length → t ≠ t' →
          dc3TripleEq S (dc3Pos S.length t) (dc3Pos S.length t') →
          dc3Pos S.length t + 3 ≤ S.length := by
        intro a ha b hb hab ⟨e0, e1, e2⟩
        by_contra hgt
        have hpa : dc3Pos S.length a ≤ S.length := dc3Pos_le_n (hRlen ▸ ha)
        have hpb : dc3Pos S.length b ≤ S.length := dc3Pos_le_n (hRlen ▸ hb)
        have hne_p : dc3Pos S.length a ≠ dc3Pos S.length b := fun h =>
          hab (dc3Pos_injective (hRlen ▸ ha) (hRlen ▸ hb) h)
        by_cases hcase0 : S.length ≤ dc3Pos S.length a
        · have hb0 : S.length ≤ dc3Pos S.length b :=
            (dc3At_eq_zero_iff hpos).mp (e0.symm.trans (dc3At_eq_zero_of_ge S hcase0))
          omega
        · by_cases hcase1 : S.length ≤ dc3Pos S.length a + 1
          · have hb1 : S.length ≤ dc3Pos S.length b + 1 :=
              (dc3At_eq_zero_iff hpos).mp (e1.symm.trans (dc3At_eq_zero_of_ge S hcase1))
            have hbp0 : 1 ≤ dc3At S (dc3Pos S.length b) :=
              e0 ▸ dc3At_pos hpos (not_le.mp hcase0)
            have hbl0 : dc3Pos S.length b < S.length := by
              by_contra hge; have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
            omega
          · have hcase2 : S.length ≤ dc3Pos S.length a + 2 := by omega
            have hb2 : S.length ≤ dc3Pos S.length b + 2 :=
              (dc3At_eq_zero_iff hpos).mp (e2.symm.trans (dc3At_eq_zero_of_ge S hcase2))
            have hbp1 : 1 ≤ dc3At S (dc3Pos S.length b + 1) :=
              e1 ▸ dc3At_pos hpos (not_le.mp hcase1)
            have hbl1 : dc3Pos S.length b + 1 < S.length := by
              by_contra hge; have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
            omega
      have hp1_3 : dc3Pos S.length t₁ + 3 ≤ S.length := hp_lt_end t₁ h1 t₂ h2 hne hteq
      have hp2_3 : dc3Pos S.length t₂ + 3 ≤ S.length :=
        hp_lt_end t₂ h2 t₁ h1 (Ne.symm hne) ⟨hteq.1.symm, hteq.2.1.symm, hteq.2.2.symm⟩
      -- Note `dc3Pos n t + 3 ≤ n` implies `t + 1 < dc3M n` unless `dc3Pos n t + 3 = n`
      by_cases ht1_s : t₁ + 1 < R.length <;> by_cases ht2_s : t₂ + 1 < R.length
      · have hpos1 : dc3Pos S.length (t₁ + 1) = dc3Pos S.length t₁ + 3 :=
          dc3Pos_succ_of_ne (hRlen ▸ ht1_s) ht1_nb
        have hpos2 : dc3Pos S.length (t₂ + 1) = dc3Pos S.length t₂ + 3 :=
          dc3Pos_succ_of_ne (hRlen ▸ ht2_s) ht2_nb
        rw [← hpos1, ← hpos2]
        exact ih (t₁ + 1) (t₂ + 1) ht1_s ht2_s (by omega)
      · -- `t₂ + 1 = R.length`, so `dc3Pos n t₂ + 3 ≥ n`, hence `dc3Pos n t₂ + 3 = n`!
        have hp2_end : dc3Pos S.length t₂ + 3 = S.length := by
          unfold dc3Pos at hp2_3 ⊢
          split_ifs at hp2_3 ⊢ <;>
            (simp only [dc3M, dc3N0, dc3N2] at hRlen h2 ht2_s ht2_nb hp2_3 ⊢; omega)
        have hdrop2 : S.drop (dc3Pos S.length t₂ + 3) = [] := by
          rw [hp2_end, List.drop_length]
        have hRdrop2 : R.drop (t₂ + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hdrop2, hRdrop2]
        exact ⟨fun h => False.elim (List.not_lt_nil _ h), fun h => False.elim (List.not_lt_nil _ h)⟩
      · -- `t₁ + 1 = R.length`, so `dc3Pos n t₁ + 3 = n` and `t₂ + 1 < R.length`
        have hp1_end : dc3Pos S.length t₁ + 3 = S.length := by
          unfold dc3Pos at hp1_3 ⊢
          split_ifs at hp1_3 ⊢ <;>
            (simp only [dc3M, dc3N0, dc3N2] at hRlen h1 ht1_s ht1_nb hp1_3 ⊢; omega)
        have hp2_lt : dc3Pos S.length t₂ + 3 < S.length := by
          have hpos2 := dc3Pos_succ_of_ne (hRlen ▸ ht2_s) ht2_nb
          have hle2 := dc3Pos_le_n (hRlen ▸ ht2_s)
          by_contra hge
          have heq_n : dc3Pos S.length (t₂ + 1) = S.length := by omega
          have hmod_eq := (dc3Pos_eq_n_iff (hRlen ▸ ht2_s)).mp heq_n
          -- Contradicts `hne` since both `dc3Pos n t₁ + 3` and `dc3Pos n t₂ + 3` equal `n`!
          have : dc3Pos S.length t₁ = dc3Pos S.length t₂ := by omega
          exact hne (dc3Pos_injective (hRlen ▸ h1) (hRlen ▸ h2) this)
        have hdrop1 : S.drop (dc3Pos S.length t₁ + 3) = [] := by rw [hp1_end, List.drop_length]
        have hRdrop1 : R.drop (t₁ + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hdrop1, hRdrop1, List.drop_eq_getElem_cons ht2_s, List.drop_eq_getElem_cons hp2_lt]
        exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
      · omega
    · simp [hteq]

/-! ## Rank array, `S0` ordering, and merge comparator -/

/-- Specification of the `1`-based sample rank array `rank12` (`rank12 p = 0` for `p ≥ n`,
and `1 ≤ rank12 p` ordering all sample positions `p < n` with `p % 3 ≠ 0` by `S.drop`). -/
@[expose] def IsDC3Rank12 (S : List ℕ) (rank12 : ℕ → ℕ) : Prop :=
  (∀ p, S.length ≤ p → rank12 p = 0) ∧
  (∀ p < S.length, p % 3 ≠ 0 → 1 ≤ rank12 p) ∧
  (∀ p₁ < S.length, p₁ % 3 ≠ 0 → ∀ p₂ < S.length, p₂ % 3 ≠ 0 →
    (rank12 p₁ < rank12 p₂ ↔ S.drop p₁ < S.drop p₂))

/-- Extended rank comparison covering positions `p ≤ S.length` (`p % 3 ≠ 0` when `< S.length`). -/
theorem dc3Rank12_lt_iff {S : List ℕ} {rank12 : ℕ → ℕ} (hrk : IsDC3Rank12 S rank12)
    {p₁ p₂ : ℕ} (h1 : p₁ ≤ S.length) (h2 : p₂ ≤ S.length)
    (hm1 : p₁ < S.length → p₁ % 3 ≠ 0) (hm2 : p₂ < S.length → p₂ % 3 ≠ 0) :
    rank12 p₁ < rank12 p₂ ↔ S.drop p₁ < S.drop p₂ := by
  by_cases hl1 : p₁ < S.length <;> by_cases hl2 : p₂ < S.length
  · exact hrk.2.2 p₁ hl1 (hm1 hl1) p₂ hl2 (hm2 hl2)
  · have hge2 : S.length ≤ p₂ := by omega
    rw [hrk.1 p₂ hge2, List.drop_eq_nil_iff.mpr hge2]
    exact ⟨fun h => by omega, fun h => False.elim (List.not_lt_nil _ h)⟩
  · have hge1 : S.length ≤ p₁ := by omega
    have hp2 := hrk.2.1 p₂ hl2 (hm2 hl2)
    rw [hrk.1 p₁ hge1, List.drop_eq_nil_iff.mpr hge1, List.drop_eq_getElem_cons hl2]
    exact ⟨fun _ => List.Lex.nil, fun _ => by omega⟩
  · have hge1 : S.length ≤ p₁ := by omega
    have hge2 : S.length ≤ p₂ := by omega
    rw [hrk.1 p₁ hge1, hrk.1 p₂ hge2, List.drop_eq_nil_iff.mpr hge1, List.drop_eq_nil_iff.mpr hge2]
    simp

/-- Constructing `IsDC3Rank12` directly from a suffix array `sa12` of the reduced string `R`. -/
theorem isDC3Rank12_of_sa12 {S R sa12 : List ℕ} (hpos : AllPos S) (hn : 1 ≤ S.length)
    (hR : IsDC3Reduced S R) (hsa : IsSuffixArray R sa12)
    (rank12 : ℕ → ℕ)
    (hge : ∀ p, S.length ≤ p → rank12 p = 0)
    (hreal : ∀ r (hr : r < sa12.length), dc3Pos S.length sa12[r] < S.length →
      rank12 (dc3Pos S.length sa12[r]) = r + 1) :
    IsDC3Rank12 S rank12 := by
  have hlen : sa12.length = dc3M S.length := hsa.length_eq.trans hR.1
  have hpos_of : ∀ p < S.length, p % 3 ≠ 0 →
      ∃ (r : ℕ) (hr : r < sa12.length), dc3Pos S.length sa12[r] = p := fun p hp hmod => by
    have ⟨hidx_lt, hpos_eq⟩ := dc3Pos_dc3Idx (le_of_lt hp) hmod (fun h => by omega)
    obtain ⟨r, hr, hget⟩ := hsa.exists_getElem_eq (hR.1.symm ▸ hidx_lt)
    exact ⟨r, hr, hget ▸ hpos_eq⟩
  refine ⟨hge, fun p hp hmod => ?_, fun p₁ hp₁ hm₁ p₂ hp₂ hm₂ => ?_⟩
  · obtain ⟨r, hr, hget⟩ := hpos_of p hp hmod
    have := hreal r hr (hget.symm ▸ hp)
    rw [hget] at this; omega
  · obtain ⟨r₁, hr₁, hget₁⟩ := hpos_of p₁ hp₁ hm₁
    obtain ⟨r₂, hr₂, hget₂⟩ := hpos_of p₂ hp₂ hm₂
    have he1 := hreal r₁ hr₁ (hget₁.symm ▸ hp₁)
    have he2 := hreal r₂ hr₂ (hget₂.symm ▸ hp₂)
    rw [hget₁] at he1; rw [hget₂] at he2
    rw [he1, he2]
    have hlt1 : sa12[r₁] < R.length := hsa.getElem_lt hr₁
    have hlt2 : sa12[r₂] < R.length := hsa.getElem_lt hr₂
    calc r₁ + 1 < r₂ + 1 ↔ r₁ < r₂ := by omega
      _ ↔ R.drop sa12[r₁] < R.drop sa12[r₂] := hsa.lt_iff_drop_lt hr₁ hr₂
      _ ↔ S.drop (dc3Pos S.length sa12[r₁]) < S.drop (dc3Pos S.length sa12[r₂]) :=
        dc3_reduced_drop_lt_iff hpos hn hR hlt1 hlt2
      _ ↔ S.drop p₁ < S.drop p₂ := by rw [hget₁, hget₂]

/-- DC3 merge comparator between `i ∈ S0` (`i % 3 = 0`) and `j ∈ S12` (`j % 3 ≠ 0`). -/
@[expose] def dc3MergeLt (S : List ℕ) (rank12 : ℕ → ℕ) (i j : ℕ) : Prop :=
  if j % 3 = 1 then
    dc3At S i < dc3At S j ∨ (dc3At S i = dc3At S j ∧ rank12 (i + 1) < rank12 (j + 1))
  else
    dc3At S i < dc3At S j ∨
      (dc3At S i = dc3At S j ∧
        (dc3At S (i + 1) < dc3At S (j + 1) ∨
          (dc3At S (i + 1) = dc3At S (j + 1) ∧ rank12 (i + 2) < rank12 (j + 2))))

/-- Strict first-character inequality implies `dc3MergeLt`. -/
theorem dc3MergeLt_of_lt {S : List ℕ} {rank12 : ℕ → ℕ} {i j : ℕ} (h : dc3At S i < dc3At S j) :
    dc3MergeLt S rank12 i j := by
  unfold dc3MergeLt; split_ifs <;> exact Or.inl h

/-- Reverse first-character inequality refutes `dc3MergeLt`. -/
theorem not_dc3MergeLt_of_gt {S : List ℕ} {rank12 : ℕ → ℕ} {i j : ℕ} (h : dc3At S j < dc3At S i) :
    ¬ dc3MergeLt S rank12 i j := by
  unfold dc3MergeLt; split_ifs <;> intro h' <;> rcases h' with hlt | ⟨heq, _⟩ <;> omega

/-- `1 (mod 3)` branch characterization of `dc3MergeLt`. -/
theorem dc3MergeLt_iff_of_mod_one {S : List ℕ} {rank12 : ℕ → ℕ} {i j : ℕ} (hj : j % 3 = 1) :
    dc3MergeLt S rank12 i j ↔
      dc3At S i < dc3At S j ∨ (dc3At S i = dc3At S j ∧ rank12 (i + 1) < rank12 (j + 1)) := by
  unfold dc3MergeLt; rw [ite_eq_left hj]

/-- `2 (mod 3)` branch characterization of `dc3MergeLt`. -/
theorem dc3MergeLt_iff_of_mod_ne_one {S : List ℕ} {rank12 : ℕ → ℕ} {i j : ℕ} (hj : j % 3 ≠ 1) :
    dc3MergeLt S rank12 i j ↔
      dc3At S i < dc3At S j ∨
        (dc3At S i = dc3At S j ∧
          (dc3At S (i + 1) < dc3At S (j + 1) ∨
            (dc3At S (i + 1) = dc3At S (j + 1) ∧ rank12 (i + 2) < rank12 (j + 2)))) := by
  unfold dc3MergeLt; rw [ite_eq_right hj]

/-- Exact equivalence of the `O(1)` DC3 merge comparator with `S.drop i < S.drop j`. -/
theorem dc3MergeLt_iff {S : List ℕ} {rank12 : ℕ → ℕ} (hpos : AllPos S)
    (hrk : IsDC3Rank12 S rank12) {i j : ℕ}
    (hi : i < S.length) (hj : j < S.length) (hmi : i % 3 = 0) (hmj : j % 3 ≠ 0) :
    dc3MergeLt S rank12 i j ↔ S.drop i < S.drop j := by
  unfold dc3MergeLt
  by_cases hj1 : j % 3 = 1
  · rw [ite_eq_left hj1, drop_lt_iff_dc3At hpos (le_of_lt hi) (le_of_lt hj)]
    have hiff := dc3Rank12_lt_iff hrk (p₁ := i + 1) (p₂ := j + 1) (by omega) (by omega)
      (fun _ => by omega) (fun _ => by omega)
    rw [hiff]
  · rw [ite_eq_right hj1, drop_lt_iff_dc3Pair hpos (le_of_lt hi) (le_of_lt hj)]
    have hj2 : j % 3 = 2 := by omega
    by_cases h0 : dc3At S i = dc3At S j
    · simp only [h0, lt_self_iff_false, false_or, true_and]
      by_cases h1 : dc3At S (i + 1) = dc3At S (j + 1)
      · simp only [h1, lt_self_iff_false, false_or, true_and]
        by_cases hi1 : i + 1 < S.length
        · have hj1' : j + 1 < S.length := by
            by_contra hge
            have := dc3At_pos hpos hi1
            have := dc3At_eq_zero_of_ge S (not_lt.mp hge); omega
          exact dc3Rank12_lt_iff hrk (p₁ := i + 2) (p₂ := j + 2) (by omega) (by omega)
            (fun _ => by omega) (fun _ => by omega)
        · have hi2 : S.length ≤ i + 2 := by omega
          have hj2' : S.length ≤ j + 2 := by
            have := (dc3At_eq_zero_iff hpos).mp (h1.symm.trans (dc3At_eq_zero_of_ge S (by omega)))
            omega
          rw [hrk.1 _ hi2, hrk.1 _ hj2', List.drop_eq_nil_iff.mpr hi2,
            List.drop_eq_nil_iff.mpr hj2']
          simp
      · simp [h1]
    · simp [h0]

/-- `S0` suffix comparison via `(S[i], rank12(i + 1))`. -/
theorem dc3S0_lt_iff {S : List ℕ} {rank12 : ℕ → ℕ} (hpos : AllPos S)
    (hrk : IsDC3Rank12 S rank12) {i j : ℕ}
    (hi : i < S.length) (hj : j < S.length) (hmi : i % 3 = 0) (hmj : j % 3 = 0) :
    (dc3At S i < dc3At S j ∨ (dc3At S i = dc3At S j ∧ rank12 (i + 1) < rank12 (j + 1))) ↔
      S.drop i < S.drop j := by
  rw [drop_lt_iff_dc3At hpos (le_of_lt hi) (le_of_lt hj)]
  rw [dc3Rank12_lt_iff hrk (p₁ := i + 1) (p₂ := j + 1) (by omega) (by omega)
    (fun _ => by omega) (fun _ => by omega)]

/-- Geometric decay for `(dc3M n + 1)`: `5 * (dc3M n + 1) ≤ 4 * (n + 1)` for all `n ≥ 4`. -/
theorem dc3M_succ_decay {n : ℕ} (hn : 4 ≤ n) : 5 * (dc3M n + 1) ≤ 4 * (n + 1) := by
  unfold dc3M dc3N0 dc3N2; omega

/-- Total-size bound for DC3 recursion: if `f n ≤ 5 * C * (n + 1)` for `n ≤ 3` and
`f n ≤ C * (n + 1) + f (dc3M n)` for `n ≥ 4`, then `f n ≤ 5 * C * (n + 1)` for all `n`. -/
theorem dc3_geometric_sum {f : ℕ → ℕ} {C : ℕ}
    (hbase : ∀ n ≤ 3, f n ≤ 5 * C * (n + 1))
    (hstep : ∀ n, 4 ≤ n → f n ≤ C * (n + 1) + f (dc3M n)) :
    ∀ n, f n ≤ 5 * C * (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h3 : n ≤ 3
    · exact hbase n h3
    · have h4 : 4 ≤ n := by omega
      have hlt := (dc3M_decay h4).2
      have hdec := dc3M_succ_decay h4
      have hsub := ih (dc3M n) hlt
      have hrec := hstep n h4
      have hmul : 5 * C * (dc3M n + 1) ≤ 4 * C * (n + 1) := by
        calc 5 * C * (dc3M n + 1) = C * (5 * (dc3M n + 1)) := by ring
          _ ≤ C * (4 * (n + 1)) := Nat.mul_le_mul_left C hdec
          _ = 4 * C * (n + 1) := by ring
      have hadd : C * (n + 1) + 4 * C * (n + 1) = 5 * C * (n + 1) := by ring
      omega

/-! ## Pure Bridge Lemmas for Imperative DC3 Steps -/

/-- Any length-`n` list of indices `< n` whose suffixes strictly increase is `IsSuffixArray`. -/
theorem isSuffixArray_of_strictMono {S sa : List ℕ}
    (hlen : sa.length = S.length)
    (hlt : ∀ r (hr : r < sa.length), sa[r] < S.length)
    (hmono : ∀ r₁ r₂ (h1 : r₁ < r₂) (h2 : r₂ < sa.length), S.drop sa[r₁] < S.drop sa[r₂]) :
    IsSuffixArray S sa := by
  have hsorted : sa.Pairwise (fun i j => S.drop i < S.drop j) :=
    List.pairwise_iff_getElem.mpr fun r₁ r₂ hr₁ hr₂ h12 => hmono r₁ r₂ h12 hr₂
  have hnodup : sa.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    dsimp only at heq
    apply Fin.ext
    rcases lt_trichotomy r₁ r₂ with hlt' | rfl | hgt
    · exact False.elim (lt_irrefl _ (heq ▸ hmono r₁ r₂ hlt' hr₂))
    · rfl
    · exact False.elim (lt_irrefl _ (heq ▸ hmono r₂ r₁ hgt hr₁))
  have hsub : sa.toFinset ⊆ (List.range S.length).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    exact List.mem_range.mpr (hlt r hr)
  have hcard : (List.range S.length).toFinset.card ≤ sa.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range, hlen]
  have hfeq : sa.toFinset = (List.range S.length).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hperm : sa.Perm (List.range S.length) := by
    rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range]
    intro x
    simpa [List.mem_toFinset] using congrArg (x ∈ ·) hfeq
  exact ⟨hperm, hsorted⟩

theorem dc3TripleLt_irrefl (S : List ℕ) (p : ℕ) : ¬dc3TripleLt S p p := by
  unfold dc3TripleLt; omega

theorem dc3TripleLt_trans {S : List ℕ} {p₁ p₂ p₃ : ℕ}
    (h12 : dc3TripleLt S p₁ p₂) (h23 : dc3TripleLt S p₂ p₃) : dc3TripleLt S p₁ p₃ := by
  unfold dc3TripleLt at h12 h23 ⊢; omega

theorem dc3Triple_trichotomy (S : List ℕ) (p₁ p₂ : ℕ) :
    dc3TripleLt S p₁ p₂ ∨ dc3TripleEq S p₁ p₂ ∨ dc3TripleLt S p₂ p₁ := by
  unfold dc3TripleLt dc3TripleEq; omega

/-- Lexicographic naming of a triple-sorted bijection of `{0, …, dc3M n - 1}` yields a valid
reduced DC3 string `R` with `AllPos R` and entries bounded by `dc3M n`. -/
theorem isDC3Reduced_of_sorted_triples {S R : List ℕ} (_hn : 1 ≤ S.length)
    {sorted name : ℕ → ℕ}
    (hRlen : R.length = dc3M S.length)
    (hsorted_lt : ∀ r < dc3M S.length, sorted r < dc3M S.length)
    (hsorted_inj : ∀ r₁ < dc3M S.length, ∀ r₂ < dc3M S.length, sorted r₁ = sorted r₂ → r₁ = r₂)
    (hsorted_mono : ∀ r₁ r₂, r₁ < r₂ → r₂ < dc3M S.length →
      dc3TripleLt S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)) ∨
        dc3TripleEq S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)))
    (hname0 : name 0 = 1)
    (hname_step : ∀ r, r + 1 < dc3M S.length →
      name (r + 1) =
        if dc3TripleEq S (dc3Pos S.length (sorted (r + 1))) (dc3Pos S.length (sorted r))
        then name r else name r + 1)
    (hR_at : ∀ r (hr : r < dc3M S.length),
      R[sorted r]'(hRlen.symm ▸ hsorted_lt r hr) = name r) :
    IsDC3Reduced S R ∧ AllPos R ∧ (∀ t (ht : t < R.length), R[t] ≤ dc3M S.length) := by
  set m := dc3M S.length
  have hname_bounds : ∀ r < m, 1 ≤ name r ∧ name r ≤ r + 1 := by
    intro r
    induction r with
    | zero => intro _; rw [hname0]; exact ⟨le_rfl, le_rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [hname_step r hr]
      split_ifs <;> omega
  have hname_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < m → name r₁ ≤ name r₂ := by
    intro r₁ r₂ hle hr₂
    induction hle with
    | refl => exact le_rfl
    | @step k hle ih =>
      have hk := ih (by omega)
      rw [hname_step k hr₂]
      split_ifs <;> omega
  have hname_lt_of_triple : ∀ r₁ r₂, r₁ < r₂ → r₂ < m →
      dc3TripleLt S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)) →
      name r₁ < name r₂ := by
    intro r₁ r₂ hlt hr₂ htr
    -- Find adjacent jump `k ∈ [r₁, r₂ - 1]` where triple changes
    have hex : ∃ k, r₁ ≤ k ∧ k + 1 ≤ r₂ ∧
        ¬dc3TripleEq S (dc3Pos S.length (sorted (k + 1))) (dc3Pos S.length (sorted k)) := by
      by_contra hall
      push Not at hall
      have heq_all : ∀ k, r₁ ≤ k → k ≤ r₂ →
          dc3TripleEq S (dc3Pos S.length (sorted k)) (dc3Pos S.length (sorted r₁)) := by
        intro k hk1 hk2
        induction hk1 with
        | refl => exact ⟨rfl, rfl, rfl⟩
        | @step j hj ih =>
          have h1 := hall j hj hk2
          have h2 := ih (by omega)
          exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
      have hsame := heq_all r₂ (le_of_lt hlt) le_rfl
      simp only [dc3TripleLt, dc3TripleEq] at htr hsame; omega
    obtain ⟨k, hk1, hk2, hne⟩ := hex
    have hle1 : name r₁ ≤ name k := hname_mono r₁ k hk1 (by omega)
    have hstep : name (k + 1) = name k + 1 := by
      rw [hname_step k (by omega), ite_eq_right hne]
    have hle2 : name (k + 1) ≤ name r₂ := hname_mono (k + 1) r₂ hk2 hr₂
    omega
  have hname_eq_of_triple : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < m →
      dc3TripleEq S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)) →
      name r₁ = name r₂ := by
    intro r₁ r₂ hle hr₂ heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => rfl
    | succ d ih =>
      have heq' : dc3TripleEq S (dc3Pos S.length (sorted r₁))
          (dc3Pos S.length (sorted (r₁ + d + 1))) := by
        rwa [← Nat.add_assoc] at heq
      have hmon1 : dc3TripleLt S (dc3Pos S.length (sorted r₁))
            (dc3Pos S.length (sorted (r₁ + d))) ∨
          dc3TripleEq S (dc3Pos S.length (sorted r₁))
            (dc3Pos S.length (sorted (r₁ + d))) := by
        by_cases hd : d = 0
        · subst hd; exact Or.inr ⟨rfl, rfl, rfl⟩
        · exact hsorted_mono r₁ (r₁ + d) (by omega) (by omega)
      have hmon2 := hsorted_mono (r₁ + d) (r₁ + d + 1) (by omega) (by omega)
      have hmid : dc3TripleEq S (dc3Pos S.length (sorted r₁))
            (dc3Pos S.length (sorted (r₁ + d))) ∧
          dc3TripleEq S (dc3Pos S.length (sorted (r₁ + d + 1)))
            (dc3Pos S.length (sorted (r₁ + d))) := by
        simp only [dc3TripleLt, dc3TripleEq] at hmon1 hmon2 heq' ⊢; omega
      have hstep : name (r₁ + (d + 1)) = name (r₁ + d) := by
        have h' := hname_step (r₁ + d) (by omega)
        rw [← Nat.add_assoc, h', ite_eq_left hmid.2]
      rw [hstep]
      exact ih (by omega) hmid.1
  -- Surjectivity of `sorted : Fin m → Fin m` from injectivity
  have hsorted_surj : ∀ t < m, ∃ r < m, sorted r = t := by
    let f : Fin m → Fin m := fun r => ⟨sorted r.1, hsorted_lt r.1 r.2⟩
    have hinj : Function.Injective f := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h =>
      Fin.ext (hsorted_inj r₁ hr₁ r₂ hr₂ (congrArg Fin.val h))
    have himg : Finset.univ.image f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injective _ hinj])
    intro t ht
    have hmem : (⟨t, ht⟩ : Fin m) ∈ Finset.univ.image f := himg.symm ▸ Finset.mem_univ _
    obtain ⟨⟨r, hr⟩, _, hrt⟩ := Finset.mem_image.mp hmem
    exact ⟨r, hr, congrArg Fin.val hrt⟩
  have hRpos : AllPos R := fun t ht => by
    obtain ⟨r, hr, hsr⟩ := hsorted_surj t (hRlen ▸ ht)
    have hRt : R[t]'ht = name r := by
      have := hR_at r hr; simp only [hsr] at this; exact this
    rw [hRt]; exact (hname_bounds r hr).1
  refine ⟨⟨hRlen, hRpos, fun t₁ t₂ h1 h2 => ⟨?_, ?_⟩⟩, hRpos, fun t ht => ?_⟩
  · obtain ⟨r₁, hr₁, hs1⟩ := hsorted_surj t₁ (hRlen ▸ h1)
    obtain ⟨r₂, hr₂, hs2⟩ := hsorted_surj t₂ (hRlen ▸ h2)
    have hR1 : R[t₁]'h1 = name r₁ := by
      have := hR_at r₁ hr₁; simp only [hs1] at this; exact this
    have hR2 : R[t₂]'h2 = name r₂ := by
      have := hR_at r₂ hr₂; simp only [hs2] at this; exact this
    rw [hR1, hR2]
    constructor
    · intro hlt_name
      have hr12 : r₁ < r₂ := by
        by_contra hge
        have := hname_mono r₂ r₁ (not_lt.mp hge) hr₁; omega
      rcases hsorted_mono r₁ r₂ hr12 hr₂ with htr | heq
      · rw [hs1, hs2] at htr; exact htr
      · exfalso; have := hname_eq_of_triple r₁ r₂ (le_of_lt hr12) hr₂ heq; omega
    · intro htr
      have htr' : dc3TripleLt S (dc3Pos S.length (sorted r₁)) (dc3Pos S.length (sorted r₂)) := by
        rwa [hs1, hs2]
      have hr12 : r₁ < r₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact dc3TripleLt_irrefl S _ htr'
        · rcases hsorted_mono r₂ r₁ hgt hr₁ with h21 | h21
          · exact dc3TripleLt_irrefl S _ (dc3TripleLt_trans htr' h21)
          · simp only [dc3TripleLt, dc3TripleEq] at htr' h21; omega
      exact hname_lt_of_triple r₁ r₂ hr12 hr₂ htr'
  · obtain ⟨r₁, hr₁, hs1⟩ := hsorted_surj t₁ (hRlen ▸ h1)
    obtain ⟨r₂, hr₂, hs2⟩ := hsorted_surj t₂ (hRlen ▸ h2)
    have hR1 : R[t₁]'h1 = name r₁ := by
      have := hR_at r₁ hr₁; simp only [hs1] at this; exact this
    have hR2 : R[t₂]'h2 = name r₂ := by
      have := hR_at r₂ hr₂; simp only [hs2] at this; exact this
    rw [hR1, hR2]
    constructor
    · intro hne
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · rcases hsorted_mono r₁ r₂ hlt hr₂ with htr | heq
        · exfalso; have := hname_lt_of_triple r₁ r₂ hlt hr₂ htr; omega
        · rw [hs1, hs2] at heq; exact heq
      · rw [← hs1, ← hs2]; exact ⟨rfl, rfl, rfl⟩
      · rcases hsorted_mono r₂ r₁ hgt hr₁ with htr | heq
        · exfalso; have := hname_lt_of_triple r₂ r₁ hgt hr₁ htr; omega
        · rw [hs1, hs2] at heq; exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
    · intro heq
      rcases le_total r₁ r₂ with hle | hle
      · exact hname_eq_of_triple r₁ r₂ hle hr₂ (by rwa [hs1, hs2])
      · exact (hname_eq_of_triple r₂ r₁ hle hr₁
          (by rw [hs1, hs2]; exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩)).symm
  · obtain ⟨r, hr, hsr⟩ := hsorted_surj t (hRlen ▸ ht)
    have hRt : R[t]'ht = name r := by
      have := hR_at r hr; simp only [hsr] at this; exact this
    rw [hRt]; have := (hname_bounds r hr).2; omega

/-- A stable single-pass sort of `S0` positions (already ordered by `S.drop (i + 1)`) by first
character `S[i]` produces `S0` strictly ordered by `S.drop i`. -/
theorem dc3_s0_sorted_of_stable_first_char {S : List ℕ} (hpos : AllPos S)
    {n0 : ℕ} {s0In sa0 : ℕ → ℕ}
    (hin_lt : ∀ a < n0, s0In a < S.length)
    (hin_next_lt : ∀ a b, a < b → b < n0 → S.drop (s0In a + 1) < S.drop (s0In b + 1))
    (hperm : ∃ π : Fin n0 ≃ Fin n0,
      (∀ a : Fin n0, sa0 (π a).1 = s0In a.1) ∧
      (∀ a b : Fin n0, dc3At S (s0In a.1) < dc3At S (s0In b.1) → (π a).1 < (π b).1) ∧
      (∀ a b : Fin n0, a.1 < b.1 → dc3At S (s0In a.1) = dc3At S (s0In b.1) →
        (π a).1 < (π b).1)) :
    (∀ a < n0, sa0 a < S.length) ∧
    (∀ a b, a < b → b < n0 → S.drop (sa0 a) < S.drop (sa0 b)) := by
  obtain ⟨π, hmap, hkey_lt, hstable⟩ := hperm
  refine ⟨fun a ha => ?_, fun a b hab hb => ?_⟩
  · have := hmap (π.symm ⟨a, ha⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact hin_lt _ (π.symm ⟨a, ha⟩).2
  · set x := π.symm ⟨a, by omega⟩
    set y := π.symm ⟨b, hb⟩
    have hx : sa0 a = s0In x.1 := by simpa [x] using hmap x
    have hy : sa0 b = s0In y.1 := by simpa [y] using hmap y
    have hpx : (π x).1 = a := by simp [x]
    have hpy : (π y).1 = b := by simp [y]
    rw [hx, hy, drop_lt_iff_dc3At hpos (le_of_lt (hin_lt x.1 x.2)) (le_of_lt (hin_lt y.1 y.2))]
    rcases lt_trichotomy (dc3At S (s0In x.1)) (dc3At S (s0In y.1)) with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, hin_next_lt x.1 y.1 ?_ y.2⟩
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with hxy | hgt'
      · have : x = y := Fin.ext hxy.symm
        rw [this] at hpx; omega
      · have := hstable y x hgt' heq.symm; omega
    · exfalso; have := hkey_lt y x hgt; omega

/-- Total number of non-zero mod-3 positions strictly below `n` equals `n - dc3N0 n`. -/
theorem dc3_s0_add_s12 (n : ℕ) : dc3N0 n + (n - dc3N0 n) = n := by
  unfold dc3N0; omega

/-- Cardinality of `{t < dc3M n | dc3Pos n t < n}` equals `n - dc3N0 n`. -/
theorem dc3_real_s12_count (n : ℕ) :
    (if n % 3 = 1 then dc3M n - 1 else dc3M n) = n - dc3N0 n := by
  unfold dc3M dc3N0 dc3N2; split_ifs <;> omega

end Papers.arxiv_1810_02099

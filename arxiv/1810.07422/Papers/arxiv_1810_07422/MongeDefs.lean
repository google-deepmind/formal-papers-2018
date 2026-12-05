module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Order.Fin.Basic

/-!
# Monge, Anti-Monge, Totally Monotone, and Staircase Matrices

This module formalizes Section 4's foundational matrix classes and observations
(`main.tex:458-548`) of Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters"
(`arXiv:1810.07422`):
1. `IsMonge`, `IsAntiMonge`, `IsTotallyMonotone`, `IsFallingStaircase`, `IsRevFallingStaircase`,
   `IsFallingStaircaseAntiMonge`, `IsRevFallingStaircaseAntiMonge`, and `IsRevFallingStaircaseTM`.
2. **Observation 1** (`\label{obs:mon1}`, `main.tex:527-530`): row/column shifts preserve
   anti-Monge matrices.
3. **Observation 2** (`\label{obs:mon2}`, `main.tex:532-535`): anti-Monge is equivalent to the
   contiguous $2 \times 2$ anti-Monge condition.
4. Anti-Monge implies totally monotone, and transposing a falling staircase anti-Monge matrix
   yields a reverse falling staircase totally monotone matrix.

## Main definitions

* `Papers.arxiv_1810_07422.IsMonge`, `IsAntiMonge`, `IsTotallyMonotone`: full matrix properties.
* `Papers.arxiv_1810_07422.IsFallingStaircase`, `IsRevFallingStaircase`,
  `IsFallingStaircaseAntiMonge`, `IsRevFallingStaircaseAntiMonge`, `IsRevFallingStaircaseTM`:
  partial staircase matrix properties.

## Main results

* `Papers.arxiv_1810_07422.obs_monge_row_col_shift` (**Observation 1**).
* `Papers.arxiv_1810_07422.obs_antiMonge_iff_two_by_two` (**Observation 2**).
* `Papers.arxiv_1810_07422.transpose_isRevFallingStaircaseTM_of_fallingStaircaseAntiMonge`.
-/

public section

namespace Papers.arxiv_1810_07422

section MatrixDefs

variable {β γ : Type*}

/-- An `m × n` matrix `A` is *Monge* (`main.tex:461-462`) if `A[i, k] + A[j, l] ≤ A[i, l] + A[j, k]`
for all `i < j` and `k < l`. -/
def IsMonge [Add β] [LE β] {m n : ℕ} (A : Fin m → Fin n → β) : Prop :=
  ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l → A i k + A j l ≤ A i l + A j k

/-- An `m × n` matrix `A` is *anti-Monge* (`main.tex:461-462`) if
`A[i, l] + A[j, k] ≤ A[i, k] + A[j, l]` for all `i < j` and `k < l`. -/
def IsAntiMonge [Add β] [LE β] {m n : ℕ} (A : Fin m → Fin n → β) : Prop :=
  ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l → A i l + A j k ≤ A i k + A j l

/-- An `m × n` matrix `A` is *totally monotone* (`main.tex:466-467`) if
`A[i, k] ≤ A[i, l] → A[j, k] ≤ A[j, l]` for all `i < j` and `k < l`. -/
def IsTotallyMonotone [LE γ] {m n : ℕ} (A : Fin m → Fin n → γ) : Prop :=
  ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l → A i k ≤ A i l → A j k ≤ A j l

/-- A partial matrix `A` is *falling staircase* (`main.tex:463-464`) if whenever `A[i, k]` is
blank (`none`), every entry below and to the left (`i ≤ i'`, `k' ≤ k`) is also blank. -/
def IsFallingStaircase {m n : ℕ} (A : Fin m → Fin n → Option γ) : Prop :=
  ∀ (i i' : Fin m), i ≤ i' → ∀ (k k' : Fin n), k' ≤ k → A i k = none → A i' k' = none

/-- A partial matrix `A` is *reverse falling staircase* (`main.tex:465`) if whenever `A[i, k]` is
blank (`none`), every entry above and to the right (`i' ≤ i`, `k ≤ k'`) is also blank. -/
def IsRevFallingStaircase {m n : ℕ} (A : Fin m → Fin n → Option γ) : Prop :=
  ∀ (i i' : Fin m), i' ≤ i → ∀ (k k' : Fin n), k ≤ k' → A i k = none → A i' k' = none

/-- A *falling staircase anti-Monge* matrix (`main.tex:463-464`). -/
def IsFallingStaircaseAntiMonge [Add β] [LE β] {m n : ℕ} (A : Fin m → Fin n → Option β) : Prop :=
  IsFallingStaircase A ∧
    ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l →
      ∀ a b c d, A i k = some a → A i l = some b → A j k = some c → A j l = some d →
        b + c ≤ a + d

/-- A *reverse falling staircase anti-Monge* matrix (`main.tex:465`). -/
def IsRevFallingStaircaseAntiMonge [Add β] [LE β] {m n : ℕ} (A : Fin m → Fin n → Option β) : Prop :=
  IsRevFallingStaircase A ∧
    ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l →
      ∀ a b c d, A i k = some a → A i l = some b → A j k = some c → A j l = some d →
        b + c ≤ a + d

/-- A *reverse falling staircase totally monotone* matrix (`main.tex:538-541`). -/
def IsRevFallingStaircaseTM [LE γ] {m n : ℕ} (A : Fin m → Fin n → Option γ) : Prop :=
  IsRevFallingStaircase A ∧
    ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l →
      ∀ a b c d, A i k = some a → A i l = some b → A j k = some c → A j l = some d →
        a ≤ b → c ≤ d

/-- Unfolding lemma for `IsMonge`. -/
theorem isMonge_iff [Add β] [LE β] {m n : ℕ} {A : Fin m → Fin n → β} :
    IsMonge A ↔
      ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l → A i k + A j l ≤ A i l + A j k :=
  Iff.rfl

/-- Unfolding lemma for `IsAntiMonge`. -/
theorem isAntiMonge_iff [Add β] [LE β] {m n : ℕ} {A : Fin m → Fin n → β} :
    IsAntiMonge A ↔
      ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l → A i l + A j k ≤ A i k + A j l :=
  Iff.rfl

/-- Unfolding lemma for `IsTotallyMonotone`. -/
theorem isTotallyMonotone_iff [LE γ] {m n : ℕ} {A : Fin m → Fin n → γ} :
    IsTotallyMonotone A ↔
      ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l → A i k ≤ A i l → A j k ≤ A j l :=
  Iff.rfl

/-- Unfolding lemma for `IsFallingStaircase`. -/
theorem isFallingStaircase_iff {m n : ℕ} {A : Fin m → Fin n → Option γ} :
    IsFallingStaircase A ↔
      ∀ (i i' : Fin m), i ≤ i' → ∀ (k k' : Fin n), k' ≤ k → A i k = none → A i' k' = none :=
  Iff.rfl

/-- Unfolding lemma for `IsRevFallingStaircase`. -/
theorem isRevFallingStaircase_iff {m n : ℕ} {A : Fin m → Fin n → Option γ} :
    IsRevFallingStaircase A ↔
      ∀ (i i' : Fin m), i' ≤ i → ∀ (k k' : Fin n), k ≤ k' → A i k = none → A i' k' = none :=
  Iff.rfl

/-- Unfolding lemma for `IsFallingStaircaseAntiMonge`. -/
theorem isFallingStaircaseAntiMonge_iff [Add β] [LE β] {m n : ℕ} {A : Fin m → Fin n → Option β} :
    IsFallingStaircaseAntiMonge A ↔
      IsFallingStaircase A ∧
        ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l →
          ∀ a b c d, A i k = some a → A i l = some b → A j k = some c → A j l = some d →
            b + c ≤ a + d :=
  Iff.rfl

/-- Unfolding lemma for `IsRevFallingStaircaseTM`. -/
theorem isRevFallingStaircaseTM_iff [LE γ] {m n : ℕ} {A : Fin m → Fin n → Option γ} :
    IsRevFallingStaircaseTM A ↔
      IsRevFallingStaircase A ∧
        ∀ (i j : Fin m), i < j → ∀ (k l : Fin n), k < l →
          ∀ a b c d, A i k = some a → A i l = some b → A j k = some c → A j l = some d →
            a ≤ b → c ≤ d :=
  Iff.rfl

/-- **Observation 1** (`\label{obs:mon1}`, `main.tex:527-530`): adding a row-dependent value `r i`
and/or a column-dependent value `c j` to every entry of an anti-Monge matrix preserves the
anti-Monge property. -/
theorem obs_monge_row_col_shift [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {m n : ℕ} {A : Fin m → Fin n → β} (hA : IsAntiMonge A) (r : Fin m → β) (c : Fin n → β) :
    IsAntiMonge (fun i j => A i j + r i + c j) := by
  intro i j hij k l hkl
  have h1 : (A i l + A j k) + (r i + r j + c k + c l) ≤
      (A i k + A j l) + (r i + r j + c k + c l) :=
    add_le_add (hA i j hij k l hkl) le_rfl
  have hlhs : (A i l + r i + c l) + (A j k + r j + c k) =
      (A i l + A j k) + (r i + r j + c k + c l) := by ac_rfl
  have hrhs : (A i k + r i + c k) + (A j l + r j + c l) =
      (A i k + A j l) + (r i + r j + c k + c l) := by ac_rfl
  rw [hlhs, hrhs]
  exact h1

/-- **Observation 2** (`\label{obs:mon2}`, `main.tex:532-535`): a matrix `A` is anti-Monge if and
only if every contiguous $2 \times 2$ submatrix of `A` satisfies the anti-Monge inequality. -/
theorem obs_antiMonge_iff_two_by_two [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {m n : ℕ} {A : Fin m → Fin n → β} :
    IsAntiMonge A ↔
      ∀ (i : ℕ) (hi : i + 1 < m) (k : ℕ) (hk : k + 1 < n),
        A ⟨i, by omega⟩ ⟨k + 1, hk⟩ + A ⟨i + 1, hi⟩ ⟨k, by omega⟩ ≤
          A ⟨i, by omega⟩ ⟨k, by omega⟩ + A ⟨i + 1, hi⟩ ⟨k + 1, hk⟩ := by
  constructor
  · intro hA i hi k hk
    exact hA ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega))
      ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.lt_def.mpr (by dsimp; omega))
  · intro h22
    have hrow : ∀ (i : ℕ) (hi : i + 1 < m) (k l : Fin n), k < l →
        A ⟨i, by omega⟩ l + A ⟨i + 1, hi⟩ k ≤ A ⟨i, by omega⟩ k + A ⟨i + 1, hi⟩ l := by
      intro i hi k l hkl
      have hklv : k.val < l.val := Fin.lt_def.mp hkl
      suffices ∀ d (hlt : k.val + d + 1 < n),
          A ⟨i, by omega⟩ ⟨k.val + d + 1, hlt⟩ + A ⟨i + 1, hi⟩ k ≤
            A ⟨i, by omega⟩ k + A ⟨i + 1, hi⟩ ⟨k.val + d + 1, hlt⟩ by
        have hd := this (l.val - k.val - 1) (by omega)
        have hl_eq : (⟨k.val + (l.val - k.val - 1) + 1, by omega⟩ : Fin n) = l :=
          Fin.ext (by dsimp; omega)
        simpa [hl_eq] using hd
      intro d
      induction d with
      | zero =>
        intro hlt
        have hk_eq : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
        simpa [hk_eq] using h22 i hi k.val hlt
      | succ d ih =>
        intro hlt
        have hsum := add_le_add (ih (by omega)) (h22 i hi (k.val + d + 1) (by omega))
        have heq1 :
            (A ⟨i, by omega⟩ ⟨k.val + d + 1, by omega⟩ + A ⟨i + 1, hi⟩ k) +
              (A ⟨i, by omega⟩ ⟨k.val + d + 1 + 1, hlt⟩ +
                A ⟨i + 1, hi⟩ ⟨k.val + d + 1, by omega⟩) =
            (A ⟨i, by omega⟩ ⟨k.val + d + 1 + 1, hlt⟩ + A ⟨i + 1, hi⟩ k) +
              (A ⟨i, by omega⟩ ⟨k.val + d + 1, by omega⟩ +
                A ⟨i + 1, hi⟩ ⟨k.val + d + 1, by omega⟩) := by ac_rfl
        have heq2 :
            (A ⟨i, by omega⟩ k + A ⟨i + 1, hi⟩ ⟨k.val + d + 1, by omega⟩) +
              (A ⟨i, by omega⟩ ⟨k.val + d + 1, by omega⟩ +
                A ⟨i + 1, hi⟩ ⟨k.val + d + 1 + 1, hlt⟩) =
            (A ⟨i, by omega⟩ k + A ⟨i + 1, hi⟩ ⟨k.val + d + 1 + 1, hlt⟩) +
              (A ⟨i, by omega⟩ ⟨k.val + d + 1, by omega⟩ +
                A ⟨i + 1, hi⟩ ⟨k.val + d + 1, by omega⟩) := by ac_rfl
        rw [heq1, heq2] at hsum
        exact le_of_add_le_add_right hsum
    intro i j hij k l hkl
    have hijv : i.val < j.val := Fin.lt_def.mp hij
    suffices ∀ d (hlt : i.val + d + 1 < m),
        A i l + A ⟨i.val + d + 1, hlt⟩ k ≤ A i k + A ⟨i.val + d + 1, hlt⟩ l by
      have hd := this (j.val - i.val - 1) (by omega)
      have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp; omega)
      simpa [hj_eq] using hd
    intro d
    induction d with
    | zero =>
      intro hlt
      have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
      simpa [hi_eq] using hrow i.val hlt k l hkl
    | succ d ih =>
      intro hlt
      have hsum := add_le_add (ih (by omega)) (hrow (i.val + d + 1) (by omega) k l hkl)
      have heq1 :
          (A i l + A ⟨i.val + d + 1, by omega⟩ k) +
            (A ⟨i.val + d + 1, by omega⟩ l + A ⟨i.val + d + 1 + 1, hlt⟩ k) =
          (A i l + A ⟨i.val + d + 1 + 1, hlt⟩ k) +
            (A ⟨i.val + d + 1, by omega⟩ k + A ⟨i.val + d + 1, by omega⟩ l) := by ac_rfl
      have heq2 :
          (A i k + A ⟨i.val + d + 1, by omega⟩ l) +
            (A ⟨i.val + d + 1, by omega⟩ k + A ⟨i.val + d + 1 + 1, hlt⟩ l) =
          (A i k + A ⟨i.val + d + 1 + 1, hlt⟩ l) +
            (A ⟨i.val + d + 1, by omega⟩ k + A ⟨i.val + d + 1, by omega⟩ l) := by ac_rfl
      rw [heq1, heq2] at hsum
      exact le_of_add_le_add_right hsum

/-- Every anti-Monge matrix is totally monotone. -/
theorem antiMonge_isTotallyMonotone [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {m n : ℕ} {A : Fin m → Fin n → β} (hA : IsAntiMonge A) : IsTotallyMonotone A := by
  intro i j hij k l hkl hik
  have h1 := hA i j hij k l hkl
  have h2 : A i k + A j k ≤ A i l + A j k := add_le_add hik le_rfl
  exact le_of_add_le_add_left (le_trans h2 h1)

/-- Transposing a falling staircase anti-Monge matrix produces a reverse falling staircase totally
monotone matrix (`main.tex:543-548`). -/
theorem transpose_isRevFallingStaircaseTM_of_fallingStaircaseAntiMonge
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {m n : ℕ} {A : Fin m → Fin n → Option β} (hA : IsFallingStaircaseAntiMonge A) :
    IsRevFallingStaircaseTM (fun (k : Fin n) (i : Fin m) => A i k) := by
  refine ⟨fun k k' hk' i i' hi' hnone => hA.1 i i' hi' k k' hk' hnone,
    fun k l hkl i j hij a b c d hik hil hjk hjl hab => ?_⟩
  have h1 := hA.2 i j hij k l hkl a c b d hik hjk hil hjl
  rw [add_comm c b] at h1
  have h2 : a + c ≤ b + c := add_le_add hab le_rfl
  exact le_of_add_le_add_left (le_trans h2 h1)

end MatrixDefs

end Papers.arxiv_1810_07422

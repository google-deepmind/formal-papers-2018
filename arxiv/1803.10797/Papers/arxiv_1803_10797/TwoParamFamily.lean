/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janoš Vidali, "Using symbolic computation
   to prove nonexistence of distance-regular graphs", arXiv:1803.10797 (v2),
   https://arxiv.org/abs/1803.10797. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10797.Preliminaries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Parameter Family of Diameter-3 Intersection Arrays (`arXiv:1803.10797v2`)

This module defines the two-parameter family of diameter-$3$ intersection arrays from Section 3
(`eqn:fameven`) of Janoš Vidali, "Using symbolic computation to prove nonexistence of
distance-regular graphs" (`arXiv:1803.10797v2`), and establishes its parameter identities,
eigenvalues, eigenmatrix $P$, vanishing Krein parameters $q^3_{11} = q^1_{13} = q^1_{31} = 0$,
and intersection numbers:

- `twoParamArray r t`: the diameter-$3$ intersection array
  $$\{(2r+1)(4r+1)(4t-1),\, 8r(4rt-r+2t),\, (r+t)(4r+1);\, 1,\, (r+t)(4r+1),\, 4r(2r+1)(4t-1)\}$$
  for integers $r, t \ge 1$.
- `twoParam_krein_triple_eqns`: the three rational linear equations on triple intersection numbers
  arising from $q^3_{11} = q^1_{13} = q^1_{31} = 0$.
-/

@[expose] public section

namespace Papers.arxiv_1803_10797

open SimpleGraph

section IntersectionArrayParams

/-- The two-parameter family of diameter-$3$ intersection arrays
$$\{(2r+1)(4r+1)(4t-1),\, 8r(4rt-r+2t),\, (r+t)(4r+1);\, 1,\, (r+t)(4r+1),\, 4r(2r+1)(4t-1)\}$$
parametrized by $r, t \in \mathbb{N}$. -/
def twoParamArray (r t : ℕ) : IntersectionArray 3 where
  b := ![ (2 * r + 1) * (4 * r + 1) * (4 * t - 1),
          8 * r * (4 * r * t + 2 * t - r),
          (r + t) * (4 * r + 1) ]
  c := ![ 1,
          (r + t) * (4 * r + 1),
          4 * r * (2 * r + 1) * (4 * t - 1) ]

@[simp]
theorem twoParamArray_bVal_zero (r t : ℕ) :
    (twoParamArray r t).bVal 0 = (2 * r + 1) * (4 * r + 1) * (4 * t - 1) := rfl

@[simp]
theorem twoParamArray_bVal_one (r t : ℕ) :
    (twoParamArray r t).bVal 1 = 8 * r * (4 * r * t + 2 * t - r) := rfl

@[simp]
theorem twoParamArray_bVal_two (r t : ℕ) :
    (twoParamArray r t).bVal 2 = (r + t) * (4 * r + 1) := rfl

@[simp]
theorem twoParamArray_bVal_three (r t : ℕ) :
    (twoParamArray r t).bVal 3 = 0 := rfl

@[simp]
theorem twoParamArray_cVal_zero (r t : ℕ) :
    (twoParamArray r t).cVal 0 = 0 := rfl

@[simp]
theorem twoParamArray_cVal_one (r t : ℕ) :
    (twoParamArray r t).cVal 1 = 1 := rfl

@[simp]
theorem twoParamArray_cVal_two (r t : ℕ) :
    (twoParamArray r t).cVal 2 = (r + t) * (4 * r + 1) := rfl

@[simp]
theorem twoParamArray_cVal_three (r t : ℕ) :
    (twoParamArray r t).cVal 3 = 4 * r * (2 * r + 1) * (4 * t - 1) := rfl

private lemma nat_four_rt_sub_cast {r t : ℕ} (ht : 1 ≤ t) :
    ((4 * r * t + 2 * t - r : ℕ) : ℚ) = 4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ) := by
  have hle : r ≤ 4 * r * t + 2 * t := by nlinarith
  rw [Nat.cast_sub hle]
  push_cast
  ring

lemma nat_four_t_sub_one_cast {t : ℕ} (ht : 1 ≤ t) :
    ((4 * t - 1 : ℕ) : ℚ) = 4 * (t : ℚ) - 1 := by
  have hle : 1 ≤ 4 * t := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

lemma twoParamArray_bVal_zero_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).bVal 0 : ℚ) =
      (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
  simp only [twoParamArray_bVal_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    nat_four_t_sub_one_cast ht]

lemma twoParamArray_bVal_one_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).bVal 1 : ℚ) =
      8 * (r : ℚ) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) := by
  simp only [twoParamArray_bVal_one, Nat.cast_mul, Nat.cast_ofNat, nat_four_rt_sub_cast ht]

lemma twoParamArray_bVal_two_rat (r t : ℕ) :
    ((twoParamArray r t).bVal 2 : ℚ) = ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) := by
  simp only [twoParamArray_bVal_two, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

lemma twoParamArray_cVal_two_rat (r t : ℕ) :
    ((twoParamArray r t).cVal 2 : ℚ) = ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) := by
  simp only [twoParamArray_cVal_two, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

lemma twoParamArray_cVal_three_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).cVal 3 : ℚ) =
      4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
  simp only [twoParamArray_cVal_three, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    nat_four_t_sub_one_cast ht]

lemma twoParamArray_aVal_zero (r t : ℕ) :
    (twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 0 = 0 := by
  simp [IntersectionArray.aVal_def, twoParamArray]

lemma twoParamArray_aVal_one_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 : ℚ) =
      8 * (r : ℚ) * (t : ℚ) - 6 * (r : ℚ) + 4 * (t : ℚ) - 2 := by
  have hk : (((2 * r + 1) * (4 * r + 1) * (4 * t - 1) : ℕ) : ℚ) =
      (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hb := twoParamArray_bVal_zero_rat (r := r) ht
    simpa only [twoParamArray_bVal_zero] using hb
  have h1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have h2 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hle1 : (twoParamArray r t).bVal 1 ≤ (2 * r + 1) * (4 * r + 1) * (4 * t - 1) := by
    refine (Nat.cast_le (α := ℚ)).mp ?_
    rw [hk, twoParamArray_bVal_one_rat ht]
    nlinarith
  have hle2 : (twoParamArray r t).cVal 1 ≤
      (2 * r + 1) * (4 * r + 1) * (4 * t - 1) - (twoParamArray r t).bVal 1 := by
    have hq : (1 : ℚ) ≤
        (((2 * r + 1) * (4 * r + 1) * (4 * t - 1) : ℕ) : ℚ) -
          ((twoParamArray r t).bVal 1 : ℚ) := by
      rw [hk, twoParamArray_bVal_one_rat ht]
      nlinarith
    exact (Nat.cast_le (α := ℚ)).mp (by rwa [Nat.cast_sub hle1])
  rw [IntersectionArray.aVal_def, Nat.cast_sub hle2, Nat.cast_sub hle1, hk,
    twoParamArray_bVal_one_rat ht]
  simp only [twoParamArray_cVal_one, Nat.cast_one]
  ring

lemma twoParamArray_aVal_two_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 : ℚ) =
      32 * (r : ℚ) ^ 2 * (t : ℚ) - 16 * (r : ℚ) ^ 2 + 16 * (r : ℚ) * (t : ℚ) -
        8 * (r : ℚ) + 2 * (t : ℚ) - 1 := by
  have hk : (((2 * r + 1) * (4 * r + 1) * (4 * t - 1) : ℕ) : ℚ) =
      (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hb := twoParamArray_bVal_zero_rat (r := r) ht
    simpa only [twoParamArray_bVal_zero] using hb
  have h1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have h2 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hle1 : (twoParamArray r t).bVal 2 ≤ (2 * r + 1) * (4 * r + 1) * (4 * t - 1) := by
    refine (Nat.cast_le (α := ℚ)).mp ?_
    rw [hk, twoParamArray_bVal_two_rat]
    have hr0 : (0 : ℚ) ≤ (r : ℚ) - 1 := sub_nonneg.mpr h1
    have ht0 : (0 : ℚ) ≤ (t : ℚ) - 1 := sub_nonneg.mpr h2
    have hpos1 : (0 : ℚ) < (4 * (r : ℚ) + 1) *
        (8 * ((r : ℚ) - 1) * ((t : ℚ) - 1) + 5 * ((r : ℚ) - 1) + 11 * ((t : ℚ) - 1) + 7) := by
      positivity
    linarith
  have hle2 : (twoParamArray r t).cVal 2 ≤
      (2 * r + 1) * (4 * r + 1) * (4 * t - 1) - (twoParamArray r t).bVal 2 := by
    have hq : ((twoParamArray r t).cVal 2 : ℚ) ≤
        (((2 * r + 1) * (4 * r + 1) * (4 * t - 1) : ℕ) : ℚ) -
          ((twoParamArray r t).bVal 2 : ℚ) := by
      rw [hk, twoParamArray_bVal_two_rat, twoParamArray_cVal_two_rat]
      have hpos2 : (0 : ℚ) < (4 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (2 * (t : ℚ) - 1) := by
        nlinarith
      linarith
    exact (Nat.cast_le (α := ℚ)).mp (by rwa [Nat.cast_sub hle1])
  rw [IntersectionArray.aVal_def, Nat.cast_sub hle2, Nat.cast_sub hle1, hk,
    twoParamArray_bVal_two_rat, twoParamArray_cVal_two_rat]
  ring

lemma twoParamArray_aVal_three (r t : ℕ) :
    (twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 =
      (2 * r + 1) * (4 * t - 1) := by
  rw [IntersectionArray.aVal_def, twoParamArray_bVal_three, Nat.sub_zero,
    twoParamArray_cVal_three]
  have hfac : (2 * r + 1) * (4 * r + 1) * (4 * t - 1) =
      (2 * r + 1) * (4 * t - 1) + 4 * r * (2 * r + 1) * (4 * t - 1) := by ring
  omega

lemma twoParamArray_aVal_three_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 : ℚ) =
      (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
  rw [twoParamArray_aVal_three]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, nat_four_t_sub_one_cast ht]

end IntersectionArrayParams

section SpectrumAndKrein

private def twoParamEigRat (r t : ℕ) : Fin 4 → ℚ
  | 0 => (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)
  | 1 => (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)
  | 2 => 2 * (t : ℚ) - 2 * (r : ℚ) - 1
  | 3 => -((2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1))

private def twoParamEig (r t : ℕ) (i : Fin 4) : ℝ :=
  (twoParamEigRat r t i : ℝ)

private lemma twoParamEig_strictAnti {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∀ i j : Fin 4, i < j → twoParamEig r t j < twoParamEig r t i := by
  have hrq : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have h01 : twoParamEig r t 1 < twoParamEig r t 0 := by
    simp only [twoParamEig, twoParamEigRat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    have hpos : (0 : ℝ) < (2 * (r : ℝ) + 1) * (4 * (t : ℝ) - 1) := by
      have : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
      have : (0 : ℝ) < 4 * (t : ℝ) - 1 := by linarith
      positivity
    nlinarith
  have h12 : twoParamEig r t 2 < twoParamEig r t 1 := by
    simp only [twoParamEig, twoParamEigRat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    nlinarith
  have h23 : twoParamEig r t 3 < twoParamEig r t 2 := by
    simp only [twoParamEig, twoParamEigRat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg]
    nlinarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h01
  · exact lt_trans h12 h01
  · exact lt_trans h23 (lt_trans h12 h01)
  · exact h12
  · exact lt_trans h23 h12
  · exact h23

private lemma twoParam_distMatrix_prod_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t)) :
    ((List.ofFn fun i : Fin 4 ↦
      G.distMatrix 1 - twoParamEig r t i • G.distMatrix 0).prod) = 0 := by
  set A0 : Matrix V V ℝ := G.distMatrix 0
  set A1 : Matrix V V ℝ := G.distMatrix 1
  set A2 : Matrix V V ℝ := G.distMatrix 2
  set A3 : Matrix V V ℝ := G.distMatrix 3
  have hA10 : A1 * A0 = A1 := by
    dsimp only [A1, A0]; rw [distMatrix_zero, mul_one]
  have hA11 : A1 * A1 =
      ((twoParamArray r t).bVal 0 : ℝ) • A0 +
      ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 : ℝ) • A1 +
      ((twoParamArray r t).cVal 2 : ℝ) • A2 := by
    simpa [A0, A1, A2] using hG.distMatrix_one_mul 1
  have hA12 : A1 * A2 =
      ((twoParamArray r t).bVal 1 : ℝ) • A1 +
      ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 : ℝ) • A2 +
      ((twoParamArray r t).cVal 3 : ℝ) • A3 := by
    simpa [A1, A2, A3] using hG.distMatrix_one_mul 2
  have hA13 : A1 * A3 =
      ((twoParamArray r t).bVal 2 : ℝ) • A2 +
      ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 : ℝ) • A3 := by
    have h3 := hG.distMatrix_one_mul 3
    simp only [Nat.succ_pos, ite_true] at h3
    have hc4 : (twoParamArray r t).cVal 4 = 0 := (twoParamArray r t).cVal_eq_zero_of_lt (by omega)
    rw [hc4, Nat.cast_zero, zero_smul, add_zero] at h3
    simpa [A1, A2, A3] using h3
  have hb0 : ((twoParamArray r t).bVal 0 : ℝ) =
      (2 * (r : ℝ) + 1) * (4 * (r : ℝ) + 1) * (4 * (t : ℝ) - 1) := by
    exact_mod_cast twoParamArray_bVal_zero_rat ht
  have hb1 : ((twoParamArray r t).bVal 1 : ℝ) =
      8 * (r : ℝ) * (4 * (r : ℝ) * (t : ℝ) - (r : ℝ) + 2 * (t : ℝ)) := by
    exact_mod_cast twoParamArray_bVal_one_rat ht
  have hb2 : ((twoParamArray r t).bVal 2 : ℝ) = ((r : ℝ) + (t : ℝ)) * (4 * (r : ℝ) + 1) := by
    exact_mod_cast twoParamArray_bVal_two_rat r t
  have hc2 : ((twoParamArray r t).cVal 2 : ℝ) = ((r : ℝ) + (t : ℝ)) * (4 * (r : ℝ) + 1) := by
    exact_mod_cast twoParamArray_cVal_two_rat r t
  have hc3 : ((twoParamArray r t).cVal 3 : ℝ) =
      4 * (r : ℝ) * (2 * (r : ℝ) + 1) * (4 * (t : ℝ) - 1) := by
    exact_mod_cast twoParamArray_cVal_three_rat ht
  have ha1 : ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 : ℝ) =
      8 * (r : ℝ) * (t : ℝ) - 6 * (r : ℝ) + 4 * (t : ℝ) - 2 := by
    exact_mod_cast twoParamArray_aVal_one_rat hr ht
  have ha2 : ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 : ℝ) =
      32 * (r : ℝ) ^ 2 * (t : ℝ) - 16 * (r : ℝ) ^ 2 + 16 * (r : ℝ) * (t : ℝ) -
        8 * (r : ℝ) + 2 * (t : ℝ) - 1 := by
    exact_mod_cast twoParamArray_aVal_two_rat hr ht
  have ha3 : ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 : ℝ) =
      (2 * (r : ℝ) + 1) * (4 * (t : ℝ) - 1) := by
    exact_mod_cast twoParamArray_aVal_three_rat ht
  have hA0_mul : ∀ M : Matrix V V ℝ, A0 * M = M := fun M ↦ by
    dsimp only [A0]; rw [distMatrix_zero, one_mul]
  have hlin : ∀ (α c0 c1 c2 c3 : ℝ),
      (A1 - α • A0) * (c0 • A0 + c1 • A1 + c2 • A2 + c3 • A3) =
        (c1 * ((twoParamArray r t).bVal 0 : ℝ) - α * c0) • A0 +
        (c0 + c1 * ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 : ℝ) +
          c2 * ((twoParamArray r t).bVal 1 : ℝ) - α * c1) • A1 +
        (c1 * ((twoParamArray r t).cVal 2 : ℝ) +
          c2 * ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 : ℝ) +
          c3 * ((twoParamArray r t).bVal 2 : ℝ) - α * c2) • A2 +
        (c2 * ((twoParamArray r t).cVal 3 : ℝ) +
          c3 * ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 : ℝ) -
          α * c3) • A3 := by
    intro α c0 c1 c2 c3
    rw [sub_mul, mul_add, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, hA10, hA11, hA12, hA13, Matrix.smul_mul, hA0_mul]
    module
  have hprod_list : ((List.ofFn fun i : Fin 4 ↦
      G.distMatrix 1 - twoParamEig r t i • G.distMatrix 0).prod) =
      (A1 - twoParamEig r t 0 • A0) *
        ((A1 - twoParamEig r t 1 • A0) *
          ((A1 - twoParamEig r t 2 • A0) *
            ((A1 - twoParamEig r t 3 • A0) *
              ((1 : ℝ) • A0 + (0 : ℝ) • A1 + (0 : ℝ) • A2 + (0 : ℝ) • A3)))) := by
    simp only [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, List.ofFn_zero, List.prod_cons, List.prod_nil, one_smul, zero_smul,
      add_zero]
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    rw [h3]
    dsimp only [A0, A1]
    rw [distMatrix_zero, mul_one]
  rw [hprod_list]
  simp only [hlin, hb0, hb1, hb2, hc2, hc3, ha1, ha2, ha3, twoParamEig, twoParamEigRat,
    Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
    Rat.cast_neg]
  have hz0 : ∀ (x : ℝ), x = 0 → x • A0 = 0 := fun x hx ↦ by rw [hx, zero_smul]
  have hz1 : ∀ (x : ℝ), x = 0 → x • A1 = 0 := fun x hx ↦ by rw [hx, zero_smul]
  have hz2 : ∀ (x : ℝ), x = 0 → x • A2 = 0 := fun x hx ↦ by rw [hx, zero_smul]
  have hz3 : ∀ (x : ℝ), x = 0 → x • A3 = 0 := fun x hx ↦ by rw [hx, zero_smul]
  rw [hz0 _ (by ring), hz1 _ (by ring), hz2 _ (by ring), hz3 _ (by ring)]
  simp

/-- Rational sphere sizes $k_0, k_1, k_2, k_3$ for `twoParamArray r t`. -/
def twoParamSphereRat (r t : ℕ) : Fin 4 → ℚ
  | 0 => 1
  | 1 => (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)
  | 2 => 8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
          (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) / ((r : ℚ) + (t : ℚ))
  | 3 => 2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ))

@[simp] lemma twoParamSphereRat_zero (r t : ℕ) : twoParamSphereRat r t 0 = 1 := rfl

@[simp] lemma twoParamSphereRat_one (r t : ℕ) :
    twoParamSphereRat r t 1 = (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := rfl

@[simp] lemma twoParamSphereRat_two (r t : ℕ) :
    twoParamSphereRat r t 2 = 8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
      (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) / ((r : ℚ) + (t : ℚ)) := rfl

@[simp] lemma twoParamSphereRat_three (r t : ℕ) :
    twoParamSphereRat r t 3 =
      2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) := rfl

private def twoParamPRat (r t : ℕ) : Fin 4 → Fin 4 → ℚ
  | 0, j => twoParamSphereRat r t j
  | 1, 0 => 1
  | 1, 1 => (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)
  | 1, 2 => 0
  | 1, 3 => -((2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) - 1
  | 2, 0 => 1
  | 2, 1 => 2 * (t : ℚ) - 2 * (r : ℚ) - 1
  | 2, 2 => -4 * (t : ℚ)
  | 2, 3 => 2 * (t : ℚ) + 2 * (r : ℚ)
  | 3, 0 => 1
  | 3, 1 => -((2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1))
  | 3, 2 => 8 * (r : ℚ) * (2 * (r : ℚ) + 1)
  | 3, 3 => -2 * (r : ℚ) * (4 * (r : ℚ) + 1)

lemma twoParam_sphereCard_rat {V : Type*} [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t))
    (u₀ : V) (j : Fin 4) :
    ((G.distSphereFinset u₀ j.val).card : ℚ) = twoParamSphereRat r t j := by
  have hcast : ((G.distSphereFinset u₀ j.val).card : ℚ) =
      (twoParamArray r t).intersectionNumberQ
        ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 0 j.val j.val := by
    have h0 := hG.commonSphereCount_cast_eq (u := u₀) (v := u₀) dist_self
      (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp j.isLt)
    rwa [commonSphereCount_def, Set.inter_self, ← coe_distSphereFinset, Set.ncard_coe_finset] at h0
  rw [hcast]
  have hrq : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hrt_ne : (r : ℚ) + (t : ℚ) ≠ 0 := by linarith
  have h4r1_ne : 4 * (r : ℚ) + 1 ≠ 0 := by linarith
  have h2r1_ne : 2 * (r : ℚ) + 1 ≠ 0 := by linarith
  have h4t1_ne : 4 * (t : ℚ) - 1 ≠ 0 := by linarith
  have hr_ne : (r : ℚ) ≠ 0 := by linarith
  fin_cases j <;> dsimp only
  · simp [twoParamSphereRat]
  · simp only [IntersectionArray.intersectionNumberQ_one, ↓reduceIte, twoParamSphereRat]
    norm_num
    exact twoParamArray_bVal_zero_rat ht
  · simp only [IntersectionArray.intersectionNumberQ_succ_succ,
      IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
      twoParamSphereRat, twoParamArray_aVal_zero]
    rw [twoParamArray_bVal_zero_rat ht, twoParamArray_cVal_two_rat r t,
      twoParamArray_aVal_one_rat hr ht]
    norm_num
    field_simp
    rw [show ((twoParamArray r t).b 1 : ℚ) = ((twoParamArray r t).bVal 1 : ℚ) from rfl,
      twoParamArray_bVal_one_rat ht]
    ring
  · simp only [IntersectionArray.intersectionNumberQ_succ_succ,
      IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.lt_add_one, ↓reduceIte,
      twoParamSphereRat, twoParamArray_aVal_zero]
    rw [twoParamArray_bVal_zero_rat ht, twoParamArray_bVal_one_rat ht,
      twoParamArray_cVal_two_rat r t, twoParamArray_cVal_three_rat ht,
      twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht]
    norm_num
    field_simp
    rw [show ((twoParamArray r t).b 2 : ℚ) = ((twoParamArray r t).bVal 2 : ℚ) from rfl,
      twoParamArray_bVal_two_rat]
    ring

private lemma twoParam_P_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t))
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ (hρ : 0 < 3) (i j : Fin 4), i < j →
      P j ⟨1, Nat.succ_lt_succ hρ⟩ < P i ⟨1, Nat.succ_lt_succ hρ⟩) :
    ∀ i j : Fin 4, P i j = (twoParamPRat r t i j : ℝ) := by
  classical
  have hP1 : ∀ i : Fin 4, P i 1 = twoParamEig r t i := by
    have heq := eigenvalues_eq_of_prod_eq_zero (by omega : 0 < 3) hBM
      (hdesc (by omega)) (twoParamEig r t) (twoParamEig_strictAnti hr ht)
      (twoParam_distMatrix_prod_eq_zero hr ht hG)
    intro i; exact heq i
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : ((twoParamArray r t).bVal 0 : ℝ) =
      (2 * (r : ℝ) + 1) * (4 * (r : ℝ) + 1) * (4 * (t : ℝ) - 1) := by
    exact_mod_cast twoParamArray_bVal_zero_rat ht
  have hb1 : ((twoParamArray r t).bVal 1 : ℝ) =
      8 * (r : ℝ) * (4 * (r : ℝ) * (t : ℝ) - (r : ℝ) + 2 * (t : ℝ)) := by
    exact_mod_cast twoParamArray_bVal_one_rat ht
  have hc2 : ((twoParamArray r t).cVal 2 : ℝ) = ((r : ℝ) + (t : ℝ)) * (4 * (r : ℝ) + 1) := by
    exact_mod_cast twoParamArray_cVal_two_rat r t
  have hc3 : ((twoParamArray r t).cVal 3 : ℝ) =
      4 * (r : ℝ) * (2 * (r : ℝ) + 1) * (4 * (t : ℝ) - 1) := by
    exact_mod_cast twoParamArray_cVal_three_rat ht
  have ha1 : ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 : ℝ) =
      8 * (r : ℝ) * (t : ℝ) - 6 * (r : ℝ) + 4 * (t : ℝ) - 2 := by
    exact_mod_cast twoParamArray_aVal_one_rat hr ht
  have ha2 : ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 : ℝ) =
      32 * (r : ℝ) ^ 2 * (t : ℝ) - 16 * (r : ℝ) ^ 2 + 16 * (r : ℝ) * (t : ℝ) -
        8 * (r : ℝ) + 2 * (t : ℝ) - 1 := by
    exact_mod_cast twoParamArray_aVal_two_rat hr ht
  have hc2_ne : ((twoParamArray r t).cVal 2 : ℝ) ≠ 0 := by rw [hc2]; positivity
  have hc3_ne : ((twoParamArray r t).cVal 3 : ℝ) ≠ 0 := by
    rw [hc3]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have h4t1 : 0 < 4 * (t : ℝ) - 1 := by linarith
    positivity
  have hP0 : ∀ i : Fin 4, P i 0 = 1 := hBM.P_zero_col
  have hP2 : ∀ i : Fin 4,
      P i 2 = (P i 1 * P i 1 - ((twoParamArray r t).bVal 0 : ℝ) * P i 0 -
        ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 : ℝ) * P i 1) /
        ((twoParamArray r t).cVal 2 : ℝ) := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega : 0 < 3) i 1
    simp only [Fin.val_one, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_self, Nat.reduceLeDiff,
      Nat.reduceAdd] at hrec
    have h0' : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    have h1' : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
    have h2' : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
    rw [h0', h1', h2'] at hrec
    exact eq_div_of_mul_eq hc2_ne (by linarith)
  have hP3 : ∀ i : Fin 4,
      P i 3 = (P i 1 * P i 2 - ((twoParamArray r t).bVal 1 : ℝ) * P i 1 -
        ((twoParamArray r t).aVal ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 : ℝ) * P i 2) /
        ((twoParamArray r t).cVal 3 : ℝ) := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega : 0 < 3) i 2
    have hv : (2 : Fin 4).val = 2 := rfl
    simp only [hv, Nat.zero_lt_succ, ↓reduceDIte, Nat.reduceSubDiff, Nat.reduceLeDiff,
      Nat.reduceAdd] at hrec
    have h1' : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
    have h3' : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
    rw [h1', h3'] at hrec
    exact eq_div_of_mul_eq hc3_ne (by linarith)
  have hrt_ne : (r : ℝ) + (t : ℝ) ≠ 0 := by positivity
  have h4t1_ne : 4 * (t : ℝ) - 1 ≠ 0 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  intro i j
  fin_cases j
  · change P i 0 = (twoParamPRat r t i 0 : ℝ)
    rw [hP0 i]; fin_cases i <;> simp [twoParamPRat, twoParamSphereRat]
  · change P i 1 = (twoParamPRat r t i 1 : ℝ)
    rw [hP1 i]
    fin_cases i <;>
      simp [twoParamEig, twoParamEigRat, twoParamPRat, twoParamSphereRat]
  · change P i 2 = (twoParamPRat r t i 2 : ℝ)
    rw [hP2 i, hP0 i, hP1 i, hb0, ha1, hc2]
    fin_cases i <;>
      · simp only [twoParamEig, twoParamEigRat, twoParamPRat, twoParamSphereRat, Rat.cast_mul,
          Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
          Rat.cast_neg]
        field_simp
        ring
  · change P i 3 = (twoParamPRat r t i 3 : ℝ)
    rw [hP3 i, hP1 i, hb1, ha2, hc3]
    have hP2_i : P i 2 = (twoParamPRat r t i 2 : ℝ) := by
      rw [hP2 i, hP0 i, hP1 i, hb0, ha1, hc2]
      fin_cases i <;>
        · simp only [twoParamEig, twoParamEigRat, twoParamPRat, twoParamSphereRat, Rat.cast_mul,
            Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
            Rat.cast_one, Rat.cast_neg]
          field_simp
          ring
    rw [hP2_i]
    fin_cases i <;>
      · simp only [twoParamEig, twoParamEigRat, twoParamPRat, twoParamSphereRat, Rat.cast_mul,
          Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
          Rat.cast_neg]
        apply mul_left_cancel₀ h4t1_ne
        field_simp
        ring

/-- Cleared rational weights $(4r+1) P_{1,s} / k_s$ for the Krein relations. -/
def twoParamWeight1 (r : ℕ) : Fin 4 → ℚ
  | 0 => 4 * (r : ℚ) + 1
  | 1 => 1
  | 2 => 0
  | 3 => -1

@[simp] lemma twoParamWeight1_zero (r : ℕ) : twoParamWeight1 r 0 = 4 * (r : ℚ) + 1 := rfl
@[simp] lemma twoParamWeight1_one (r : ℕ) : twoParamWeight1 r 1 = 1 := rfl
@[simp] lemma twoParamWeight1_two (r : ℕ) : twoParamWeight1 r 2 = 0 := rfl
@[simp] lemma twoParamWeight1_three (r : ℕ) : twoParamWeight1 r 3 = -1 := rfl

/-- Cleared rational weights $(4t-1)(4rt-r+2t) P_{3,s} / k_s$ for the Krein relations. -/
def twoParamWeight3 (r t : ℕ) : Fin 4 → ℚ
  | 0 => (4 * (t : ℚ) - 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ))
  | 1 => -(4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ))
  | 2 => (r : ℚ) + (t : ℚ)
  | 3 => -(r : ℚ) * (4 * (t : ℚ) - 1)

@[simp] lemma twoParamWeight3_zero (r t : ℕ) :
    twoParamWeight3 r t 0 =
      (4 * (t : ℚ) - 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) := rfl

@[simp] lemma twoParamWeight3_one (r t : ℕ) :
    twoParamWeight3 r t 1 = -(4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) := rfl

@[simp] lemma twoParamWeight3_two (r t : ℕ) : twoParamWeight3 r t 2 = (r : ℚ) + (t : ℚ) := rfl

@[simp] lemma twoParamWeight3_three (r t : ℕ) :
    twoParamWeight3 r t 3 = -(r : ℚ) * (4 * (t : ℚ) - 1) := rfl

private lemma twoParamPRat_div_sphereRat_one {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (s : Fin 4) :
    twoParamPRat r t 1 s / twoParamSphereRat r t s =
      twoParamWeight1 r s / (4 * (r : ℚ) + 1) := by
  have hrq : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have h4r1 : 4 * (r : ℚ) + 1 ≠ 0 := by linarith
  have hden : twoParamSphereRat r t s ≠ 0 := by
    have h4t1 : 0 < 4 * (t : ℚ) - 1 := by linarith
    have hrt2 : 0 < 4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ) := by nlinarith
    fin_cases s <;> dsimp only [twoParamSphereRat] <;> positivity
  rw [div_eq_div_iff hden h4r1]
  fin_cases s <;> dsimp only [twoParamPRat, twoParamSphereRat, twoParamWeight1] <;> ring

private lemma twoParamPRat_div_sphereRat_three {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (s : Fin 4) :
    twoParamPRat r t 3 s / twoParamSphereRat r t s =
      twoParamWeight3 r t s /
        ((4 * (t : ℚ) - 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ))) := by
  have hrq : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have h4t1 : 0 < 4 * (t : ℚ) - 1 := by linarith
  have hrt2 : 0 < 4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ) := by nlinarith
  have hd : (4 * (t : ℚ) - 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) ≠ 0 := by
    positivity
  have hden : twoParamSphereRat r t s ≠ 0 := by
    fin_cases s <;> dsimp only [twoParamSphereRat] <;> positivity
  rw [div_eq_div_iff hden hd]
  fin_cases s <;> dsimp only [twoParamPRat, twoParamSphereRat, twoParamWeight3]
  · ring
  · ring
  · have hrt : (r : ℚ) + (t : ℚ) ≠ 0 := by positivity
    field_simp
  · ring

private lemma twoParam_krein_vanish {V : Type*} [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t))
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hP : ∀ i j : Fin 4, P i j = (twoParamPRat r t i j : ℝ)) :
    G.kreinParam 3 E Q 1 1 3 = 0 ∧
    G.kreinParam 3 E Q 1 3 1 = 0 ∧
    G.kreinParam 3 E Q 3 1 1 = 0 := by
  have _ : Nonempty V := hG.connected.nonempty
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  have hQ_eq : ∀ (a s : Fin 4),
      Q s a = Q 0 a * ((twoParamPRat r t a s / twoParamSphereRat r t s : ℚ) : ℝ) := by
    intro a s
    have hks_pos : (0 : ℝ) < ((G.distSphereFinset u₀ s.val).card : ℝ) := by
      exact_mod_cast hG.card_distSphereFinset_pos_of_le_diam u₀ (Nat.lt_succ_iff.mp s.isLt)
    have hks_ne : ((G.distSphereFinset u₀ s.val).card : ℝ) ≠ 0 := hks_pos.ne'
    have hks_cast : ((G.distSphereFinset u₀ s.val).card : ℝ) =
        ((twoParamSphereRat r t s : ℚ) : ℝ) := by
      exact_mod_cast twoParam_sphereCard_rat hr ht hG u₀ s
    have hQ := hBM.Q_mul_sphere_card hG u₀ a s
    rw [hP a s, hks_cast] at hQ
    rw [hks_cast] at hks_ne
    rw [Rat.cast_div, ← mul_div_assoc]
    exact eq_div_of_mul_eq hks_ne hQ
  have hsum_rat : (∑ s : Fin 4,
      (twoParamPRat r t 1 s / twoParamSphereRat r t s) *
      (twoParamPRat r t 1 s / twoParamSphereRat r t s) *
      twoParamPRat r t 3 s) = 0 := by
    simp_rw [twoParamPRat_div_sphereRat_one hr ht]
    have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
    have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
    have h4r1 : 4 * (r : ℚ) + 1 ≠ 0 := by linarith
    simp only [Fin.sum_univ_four, twoParamWeight1, twoParamPRat, twoParamSphereRat]
    field_simp
    ring
  have hsum_real : (∑ s : Fin 4,
      ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
      ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
      (twoParamPRat r t 3 s : ℝ)) = 0 := by
    exact_mod_cast hsum_rat
  refine ⟨?_, ?_, ?_⟩
  · rw [hBM.kreinParam_eq_sum_Q_mul_P hG]
    have hrew : (∑ s : Fin 4, Q s 1 * Q s 1 * P 3 s) =
        (Q 0 1 * Q 0 1) * ∑ s : Fin 4,
          ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
          ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
          (twoParamPRat r t 3 s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hQ_eq 1 s, hP 3 s]; simp only [Rat.cast_div]; ring
    rw [hrew, hsum_real, mul_zero, mul_zero]
  · rw [hBM.kreinParam_eq_sum_Q_mul_P hG]
    have hrew : (∑ s : Fin 4, Q s 1 * Q s 3 * P 1 s) =
        (Q 0 1 * Q 0 3) * ∑ s : Fin 4,
          ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
          ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
          (twoParamPRat r t 3 s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hQ_eq 1 s, hQ_eq 3 s, hP 1 s]; simp only [Rat.cast_div]; ring
    rw [hrew, hsum_real, mul_zero, mul_zero]
  · rw [hBM.kreinParam_eq_sum_Q_mul_P hG]
    have hrew : (∑ s : Fin 4, Q s 3 * Q s 1 * P 1 s) =
        (Q 0 3 * Q 0 1) * ∑ s : Fin 4,
          ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
          ((twoParamPRat r t 1 s / twoParamSphereRat r t s : ℚ) : ℝ) *
          (twoParamPRat r t 3 s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hQ_eq 3 s, hQ_eq 1 s, hP 1 s]; simp only [Rat.cast_div]; ring
    rw [hrew, hsum_real, mul_zero, mul_zero]

lemma tripleCount_eq_cast {V : Type*} (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    tripleCount G u v w i j h = (G.tripleIntersectionCount u v w i j h : ℚ) := rfl

private lemma twoParam_krein_triple_aux {V : Type*} [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hQ_eq : ∀ (idx s : Fin 4),
      Q s idx = Q 0 idx * ((twoParamPRat r t idx s / twoParamSphereRat r t s : ℚ) : ℝ))
    {i j l : Fin 4} (hq : G.kreinParam 3 E Q i j l = 0)
    (wi wj wl : Fin 4 → ℚ) {di dj dl : ℚ}
    (hdi : di ≠ 0) (hdj : dj ≠ 0) (hdl : dl ≠ 0)
    (hwi : ∀ s : Fin 4, twoParamPRat r t i s / twoParamSphereRat r t s = wi s / di)
    (hwj : ∀ s : Fin 4, twoParamPRat r t j s / twoParamSphereRat r t s = wj s / dj)
    (hwl : ∀ s : Fin 4, twoParamPRat r t l s / twoParamSphereRat r t s = wl s / dl)
    (u v w : V) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      wi a * wj b * wl c * tripleCount G u v w a.val b.val c.val = 0 := by
  have hQ0_ne : ∀ idx : Fin 4, Q 0 idx ≠ 0 := fun idx ↦ (hBM.Q_zero_row_pos idx).ne'
  have hreal := (hBM.kreinParam_eq_zero_iff i j l).mp hq u v w
  rw [kreinTripleSum_def] at hreal
  have hfac : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      Q a i * Q b j * Q c l * (G.tripleIntersectionCount u v w a.val b.val c.val : ℝ)) =
      (Q 0 i * Q 0 j * Q 0 l) *
      ((∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (twoParamPRat r t i a / twoParamSphereRat r t a) *
        (twoParamPRat r t j b / twoParamSphereRat r t b) *
        (twoParamPRat r t l c / twoParamSphereRat r t c) *
        tripleCount G u v w a.val b.val c.val : ℚ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hQ_eq i a, hQ_eq j b, hQ_eq l c, tripleCount_eq_cast]
    simp only [Rat.cast_div, Rat.cast_natCast]; ring
  rw [hfac, mul_eq_zero] at hreal
  have hq_zero : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (twoParamPRat r t i a / twoParamSphereRat r t a) *
      (twoParamPRat r t j b / twoParamSphereRat r t b) *
      (twoParamPRat r t l c / twoParamSphereRat r t c) *
      tripleCount G u v w a.val b.val c.val) = 0 :=
    Rat.cast_eq_zero.mp
      (hreal.resolve_left (mul_ne_zero (mul_ne_zero (hQ0_ne i) (hQ0_ne j)) (hQ0_ne l)))
  have hmul := congrArg (fun x ↦ (di * dj * dl) * x) hq_zero
  rw [mul_zero] at hmul
  rw [← hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hwi a, hwj b, hwl c]
  field_simp

lemma twoParam_krein_triple_eqns {V : Type*} [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t))
    (u v w : V) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      twoParamWeight1 r a * twoParamWeight1 r b * twoParamWeight3 r t c *
        tripleCount G u v w a.val b.val c.val = 0) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      twoParamWeight1 r a * twoParamWeight3 r t b * twoParamWeight1 r c *
        tripleCount G u v w a.val b.val c.val = 0) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      twoParamWeight3 r t a * twoParamWeight1 r b * twoParamWeight1 r c *
        tripleCount G u v w a.val b.val c.val = 0) := by
  obtain ⟨E, P, Q, hBM, hdesc⟩ := hG.exists_isBoseMesnerBasis
  have hP := twoParam_P_eq hr ht hG hBM hdesc
  obtain ⟨hq113, hq131, hq311⟩ := twoParam_krein_vanish hr ht hG hBM hP
  have _ : Nonempty V := hG.connected.nonempty
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  have hQ_eq : ∀ (idx s : Fin 4),
      Q s idx = Q 0 idx * ((twoParamPRat r t idx s / twoParamSphereRat r t s : ℚ) : ℝ) := by
    intro idx s
    have hks_pos : (0 : ℝ) < ((G.distSphereFinset u₀ s.val).card : ℝ) := by
      exact_mod_cast hG.card_distSphereFinset_pos_of_le_diam u₀ (Nat.lt_succ_iff.mp s.isLt)
    have hks_ne : ((G.distSphereFinset u₀ s.val).card : ℝ) ≠ 0 := hks_pos.ne'
    have hks_cast : ((G.distSphereFinset u₀ s.val).card : ℝ) =
        ((twoParamSphereRat r t s : ℚ) : ℝ) := by
      exact_mod_cast twoParam_sphereCard_rat hr ht hG u₀ s
    have hQ := hBM.Q_mul_sphere_card hG u₀ idx s
    rw [hP idx s, hks_cast] at hQ
    rw [hks_cast] at hks_ne
    rw [Rat.cast_div, ← mul_div_assoc]
    exact eq_div_of_mul_eq hks_ne hQ
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  have hd1 : 4 * (r : ℚ) + 1 ≠ 0 := by linarith
  have hd3 : (4 * (t : ℚ) - 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) ≠ 0 := by
    have h2 : 4 * (t : ℚ) - 1 ≠ 0 := by linarith
    have h3 : 4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ) ≠ 0 := by nlinarith
    positivity
  have hw1 := twoParamPRat_div_sphereRat_one hr ht
  have hw3 := twoParamPRat_div_sphereRat_three hr ht
  exact ⟨twoParam_krein_triple_aux hBM hQ_eq hq113 _ _ _ hd1 hd1 hd3 hw1 hw1 hw3 u v w,
    twoParam_krein_triple_aux hBM hQ_eq hq131 _ _ _ hd1 hd3 hd1 hw1 hw3 hw1 u v w,
    twoParam_krein_triple_aux hBM hQ_eq hq311 _ _ _ hd3 hd1 hd1 hw3 hw1 hw1 u v w⟩

end SpectrumAndKrein

section IntersectionNumberValues

lemma twoParamArray_bVal_four (r t : ℕ) : (twoParamArray r t).bVal 4 = 0 :=
  (twoParamArray r t).bVal_eq_zero_of_le (by omega)

lemma twoParamArray_cVal_four (r t : ℕ) : (twoParamArray r t).cVal 4 = 0 :=
  (twoParamArray r t).cVal_eq_zero_of_lt (by omega)

lemma twoParamArray_p3_33_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 3 3 = 4 * (r : ℚ) := by
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  have hr_ne : (r : ℚ) ≠ 0 := by linarith
  have h2r1 : 2 * (r : ℚ) + 1 ≠ 0 := by linarith
  have h4t1 : 4 * (t : ℚ) - 1 ≠ 0 := by linarith
  have hrt : (r : ℚ) + (t : ℚ) ≠ 0 := by linarith
  have h4r1 : 4 * (r : ℚ) + 1 ≠ 0 := by linarith
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_bVal_three, twoParamArray_bVal_four, twoParamArray_cVal_one,
    twoParamArray_cVal_four]
  rw [twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht,
    twoParamArray_aVal_three_rat ht, twoParamArray_bVal_zero_rat ht,
    twoParamArray_bVal_one_rat ht, twoParamArray_bVal_two_rat r t,
    twoParamArray_cVal_two_rat r t, twoParamArray_cVal_three_rat ht]
  norm_num
  field_simp
  ring

lemma twoParamArray_p3_31_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 3 1 =
      (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  have hr_ne : (r : ℚ) ≠ 0 := by linarith
  have h4t1 : 4 * (t : ℚ) - 1 ≠ 0 := by linarith
  have h2r1 : 2 * (r : ℚ) + 1 ≠ 0 := by linarith
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_bVal_three, twoParamArray_bVal_four, twoParamArray_cVal_one,
    twoParamArray_cVal_four]
  rw [twoParamArray_aVal_three_rat ht, twoParamArray_bVal_zero_rat ht,
    twoParamArray_bVal_two_rat r t, twoParamArray_cVal_two_rat r t,
    twoParamArray_cVal_three_rat ht]
  norm_num
  field_simp
  ring

lemma twoParamArray_p3_13_rat {r t : ℕ} (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 1 3 =
      (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
  dsimp only [IntersectionArray.intersectionNumberQ_one]
  rw [twoParamArray_aVal_three_rat ht]
  norm_num

lemma twoParamArray_p1_11_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 1 1 =
      8 * (r : ℚ) * (t : ℚ) - 6 * (r : ℚ) + 4 * (t : ℚ) - 2 := by
  dsimp only [IntersectionArray.intersectionNumberQ_one]
  rw [twoParamArray_aVal_one_rat hr ht]
  norm_num

lemma twoParamArray_p1_23_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 2 3 =
      8 * (r : ℚ) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) := by
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  have hrt : (r : ℚ) + (t : ℚ) ≠ 0 := by linarith
  have h4r1 : 4 * (r : ℚ) + 1 ≠ 0 := by linarith
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, Nat.lt_add_one, ↓reduceIte,
    twoParamArray_cVal_one, twoParamArray_aVal_zero]
  rw [twoParamArray_aVal_one_rat hr ht, twoParamArray_bVal_zero_rat ht,
    twoParamArray_bVal_one_rat ht, twoParamArray_bVal_two_rat r t,
    twoParamArray_cVal_two_rat r t]
  norm_num
  field_simp

end IntersectionNumberValues

end Papers.arxiv_1803_10797

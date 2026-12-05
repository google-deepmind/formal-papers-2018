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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# DNA Alphabet, Figure 1 Verification, and Section 2 Formalization Notes

This module specializes the general FM-index foundations from
`Papers.arxiv_1811_06127.FMIndex` to the four-letter DNA alphabet `A < C < G < T`
(`main.tex:62, 128`), verifies Figure 1 (`fig:fmindex`, `main.tex:56-73`) on `R = "ACAG"`, and
provides compiling counterexamples for the `eqInit` and unbounded `eqSAM` wrap-around
formalization notes (`main.tex:86-88, 133-135`).

## Main definitions

- `DNA`: the four-letter DNA alphabet (`A, C, G, T`) with canonical 2-bit encoding `DNA.toNat`,
  decoder `DNA.ofNatMod4`, `LinearOrder`, and `Fintype`.
- `figFMIndexR`, `figFMIndexExpectedSA`: reference string `"ACAG"` and expected suffix array
  `[4, 0, 2, 1, 3]` from Figure 1 (`main.tex:60-70`).

## Main results

- `fig_fmindex_sa`, `fig_fmindex_verified`: exact verification of `SA`, `BWT`, `C`, and `Occ`
  for `R = "ACAG"` in Figure 1 (`main.tex:63-70`).
- `eqInit_literal_false_positive_counterexample`: counterexample showing literal `(C[C], C[G])`
  in `eqInit` yields a false positive for `"CC"` under Listing 1 (`main.tex:86-88`).
- `eqSAM_unbounded_wrap_counterexample`: counterexample showing iterating `Ψ⁻¹` past `primary`
  wraps modulo `R.length + 1` in `eqSAM` (`main.tex:133-135`).
-/

public section

namespace Papers.arxiv_1811_06127

/-- The four-letter DNA alphabet ordered lexicographically `A < C < G < T` (`main.tex:62, 128`). -/
inductive DNA : Type
  | A | C | G | T
  deriving DecidableEq, Repr, Inhabited

namespace DNA

/-- Canonical 2-bit encoding `A ↦ 0, C ↦ 1, G ↦ 2, T ↦ 3` (`main.tex:128, 149-150`). -/
@[expose]
def toNat : DNA → ℕ
  | A => 0
  | C => 1
  | G => 2
  | T => 3

/-- Decode a natural number mod 4 into `DNA`. -/
@[expose]
def ofNatMod4 (n : ℕ) : DNA :=
  match n % 4 with
  | 0 => A
  | 1 => C
  | 2 => G
  | _ => T

@[simp]
theorem toNat_A : toNat A = 0 := by rfl

@[simp]
theorem toNat_C : toNat C = 1 := by rfl

@[simp]
theorem toNat_G : toNat G = 2 := by rfl

@[simp]
theorem toNat_T : toNat T = 3 := by rfl

@[simp]
theorem ofNatMod4_toNat (d : DNA) : ofNatMod4 d.toNat = d := by
  cases d <;> rfl

@[simp]
theorem toNat_ofNatMod4 (n : ℕ) : (ofNatMod4 n).toNat = n % 4 := by
  unfold ofNatMod4
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;>
    simp [h]

theorem toNat_lt_four (d : DNA) : d.toNat < 4 := by
  cases d <;> decide

theorem toNat_injective : Function.Injective toNat := by
  intro x y h
  cases x <;> cases y <;> simp [toNat] at h ⊢

instance : LinearOrder DNA :=
  LinearOrder.lift' toNat toNat_injective

instance : Fintype DNA where
  elems := {A, C, G, T}
  complete x := by cases x <;> decide

@[simp]
theorem card_dna : Fintype.card DNA = 4 := rfl

theorem lt_iff_toNat_lt (x y : DNA) : x < y ↔ x.toNat < y.toNat := Iff.rfl

theorem le_iff_toNat_le (x y : DNA) : x ≤ y ↔ x.toNat ≤ y.toNat := Iff.rfl

end DNA

/-- Reference string `R = "ACAG"` from Figure 1 (`fig:fmindex`, `main.tex:60-70`). -/
@[expose]
def figFMIndexR : List DNA := [DNA.A, DNA.C, DNA.A, DNA.G]

/-- Expected suffix array `SA = [4, 0, 2, 1, 3]` of Figure 1 (`main.tex:63-67`). -/
@[expose]
def figFMIndexExpectedSA : Equiv.Perm (Fin (figFMIndexR.length + 1)) where
  toFun
    | ⟨0, _⟩ => ⟨4, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨2, by decide⟩
    | ⟨3, _⟩ => ⟨1, by decide⟩
    | ⟨4, _⟩ => ⟨3, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
    | ⟨2, _⟩ => ⟨2, by decide⟩
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => ⟨0, by decide⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Figure 1 (`main.tex:63-67`): `SA("ACAG") = [4, 0, 2, 1, 3]`. -/
theorem fig_fmindex_sa : suffixArray figFMIndexR = figFMIndexExpectedSA := by
  symm
  apply suffixArray_unique figFMIndexR figFMIndexExpectedSA
  intro i j hij
  change suffix figFMIndexR (figFMIndexExpectedSA i) <
    suffix figFMIndexR (figFMIndexExpectedSA j)
  rw [suffix_eq_map_drop_append_bot, suffix_eq_map_drop_append_bot]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (change List.Lex (· < ·) _ _; decide)

private theorem sum_fin5_fig (f : Fin (figFMIndexR.length + 1) → ℕ) :
    (∑ a : Fin (figFMIndexR.length + 1), f a) = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five (f := f)

private theorem sum_dna_univ (f : DNA → ℕ) :
    (∑ a : DNA, f a) = f DNA.A + f DNA.C + f DNA.G + f DNA.T := by
  change (Finset.sum {DNA.A, DNA.C, DNA.G, DNA.T} f) = _
  simp [add_assoc]

/-- Figure 1 (`main.tex:63-70`): exact verification of `BWT = [G, $, C, A, A]`, `C = [0, 2, 3, 4]`,
and `Occ` last row `[2, 1, 1, 0]` for `R = "ACAG"`. -/
theorem fig_fmindex_verified :
    (bwt figFMIndexR 0 = WithBot.some DNA.G ∧
     bwt figFMIndexR 1 = ⊥ ∧
     bwt figFMIndexR 2 = WithBot.some DNA.C ∧
     bwt figFMIndexR 3 = WithBot.some DNA.A ∧
     bwt figFMIndexR 4 = WithBot.some DNA.A) ∧
    (countLess figFMIndexR DNA.A = 0 ∧
     countLess figFMIndexR DNA.C = 2 ∧
     countLess figFMIndexR DNA.G = 3 ∧
     countLess figFMIndexR DNA.T = 4) ∧
    (occ figFMIndexR DNA.A 4 = 2 ∧
     occ figFMIndexR DNA.C 4 = 1 ∧
     occ figFMIndexR DNA.G 4 = 1 ∧
     occ figFMIndexR DNA.T 4 = 0) := by
  have hbwt : ∀ i : Fin (figFMIndexR.length + 1), bwt figFMIndexR i =
      if h : 0 < (figFMIndexExpectedSA i).val then
        WithBot.some (figFMIndexR[(figFMIndexExpectedSA i).val - 1]'(by
          have hlen : figFMIndexR.length = 4 := rfl
          have := (figFMIndexExpectedSA i).isLt
          omega))
      else ⊥ := by
    intro i
    simp only [bwt_eq_piecewise, fig_fmindex_sa]
  have h0 : bwt figFMIndexR 0 = WithBot.some DNA.G := by rw [hbwt]; rfl
  have h1 : bwt figFMIndexR 1 = ⊥ := by rw [hbwt]; rfl
  have h2 : bwt figFMIndexR 2 = WithBot.some DNA.C := by rw [hbwt]; rfl
  have h3 : bwt figFMIndexR 3 = WithBot.some DNA.A := by rw [hbwt]; rfl
  have h4 : bwt figFMIndexR 4 = WithBot.some DNA.A := by rw [hbwt]; rfl
  have hoccA : occ figFMIndexR DNA.A 4 = 2 := by
    rw [occ_eq_occPrefix, occPrefix_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, sum_fin5_fig, h0, h1, h2, h3, h4]
    decide
  have hoccC : occ figFMIndexR DNA.C 4 = 1 := by
    rw [occ_eq_occPrefix, occPrefix_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, sum_fin5_fig, h0, h1, h2, h3, h4]
    decide
  have hoccG : occ figFMIndexR DNA.G 4 = 1 := by
    rw [occ_eq_occPrefix, occPrefix_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, sum_fin5_fig, h0, h1, h2, h3, h4]
    decide
  have hoccT : occ figFMIndexR DNA.T 4 = 0 := by
    rw [occ_eq_occPrefix, occPrefix_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, sum_fin5_fig, h0, h1, h2, h3, h4]
    decide
  have hcnt : ∀ b : DNA, countLess figFMIndexR b =
      (if DNA.A < b then 2 else 0) + (if DNA.C < b then 1 else 0) +
      (if DNA.G < b then 1 else 0) + (if DNA.T < b then 0 else 0) := by
    intro b
    rw [countLess_eq_sum_occ_last, Finset.sum_filter, sum_dna_univ]
    change (if DNA.A < b then occ figFMIndexR DNA.A 4 else 0) +
      (if DNA.C < b then occ figFMIndexR DNA.C 4 else 0) +
      (if DNA.G < b then occ figFMIndexR DNA.G 4 else 0) +
      (if DNA.T < b then occ figFMIndexR DNA.T 4 else 0) = _
    rw [hoccA, hoccC, hoccG, hoccT]
  refine ⟨⟨h0, h1, h2, h3, h4⟩, ?_, ⟨hoccA, hoccC, hoccG, hoccT⟩⟩
  simp only [hcnt]
  decide

/-- Formalization Note counterexample for `eqInit` (`main.tex:86-88`): initializing the closed
backward-search interval for `"C"` in `R = "ACAG"` with the literal pair `(C[C], C[G]) = (2, 3)`
instead of `(C[C] + 1, C[G]) = (3, 3)` causes `ExactRecur` (Listing 1) on `"CC"` to return the
nonempty interval `(3, 3)`, even though `"CC"` does not occur in `"ACAG"`. -/
theorem eqInit_literal_false_positive_counterexample :
    let k0 := countLess figFMIndexR DNA.C
    let l0 := countLess figFMIndexR DNA.G
    let res := backwardStep figFMIndexR DNA.C k0 l0
    res = (3, 3) ∧
      ¬ ([DNA.C, DNA.C] <+: figFMIndexR.drop (suffixArray figFMIndexR 3).val) := by
  have hv := fig_fmindex_verified
  have hb0 : bwt figFMIndexR 0 = WithBot.some DNA.G := hv.1.1
  have hb1 : bwt figFMIndexR 1 = ⊥ := hv.1.2.1
  have hb2 : bwt figFMIndexR 2 = WithBot.some DNA.C := hv.1.2.2.1
  have hb3 : bwt figFMIndexR 3 = WithBot.some DNA.A := hv.1.2.2.2.1
  have hb4 : bwt figFMIndexR 4 = WithBot.some DNA.A := hv.1.2.2.2.2
  have hcC : countLess figFMIndexR DNA.C = 2 := hv.2.1.2.1
  have hcG : countLess figFMIndexR DNA.G = 3 := hv.2.1.2.2.1
  have hocc2 : occPrefix figFMIndexR DNA.C 2 = 0 := by
    rw [occPrefix_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, sum_fin5_fig,
      hb0, hb1, hb2, hb3, hb4]
    decide
  have hocc4 : occPrefix figFMIndexR DNA.C 4 = 1 := by
    rw [occPrefix_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, sum_fin5_fig,
      hb0, hb1, hb2, hb3, hb4]
    decide
  refine ⟨?_, ?_⟩
  · rw [backwardStep_eq, hcC, hcG, hocc2, hocc4]
  · rw [fig_fmindex_sa]
    decide

/-- Formalization Note counterexample for `eqSAM` (`main.tex:133-135`): when iterating `Ψ⁻¹` past
the sentinel row `primary` (where `SA = 0`) to reach a multiple of `32` (row `0`) on `R = "ACAG"`
from `k = 2` (`SA[2] = 2`), `j = 3` yields `((Ψ⁻¹)^3(2)) = 0` with `SA[0] + 3 = 7 ≠ 2 = SA[2]`
over `ℕ`, while `(SA[0] + 3) % 5 = 2 = SA[2]`. -/
theorem eqSAM_unbounded_wrap_counterexample :
    let k : Fin (figFMIndexR.length + 1) := 2
    ((psiInv figFMIndexR)^[3] k).val = 0 ∧
      (suffixArray figFMIndexR ((psiInv figFMIndexR)^[3] k)).val + 3 ≠
        (suffixArray figFMIndexR k).val ∧
      ((suffixArray figFMIndexR ((psiInv figFMIndexR)^[3] k)).val + 3) %
          (figFMIndexR.length + 1) =
        (suffixArray figFMIndexR k).val := by
  have hsa := fig_fmindex_sa
  have hstep1 : psiInv figFMIndexR 2 = 3 := by
    apply (suffixArray figFMIndexR).injective
    apply Fin.ext
    have h1 := sa_psiInv_add_one figFMIndexR (i := 2) (by rw [hsa]; decide)
    have h2 : (suffixArray figFMIndexR 2).val = 2 := by rw [hsa]; decide
    have h3 : (suffixArray figFMIndexR 3).val = 1 := by rw [hsa]; decide
    omega
  have hstep2 : psiInv figFMIndexR 3 = 1 := by
    apply (suffixArray figFMIndexR).injective
    apply Fin.ext
    have h1 := sa_psiInv_add_one figFMIndexR (i := 3) (by rw [hsa]; decide)
    have h2 : (suffixArray figFMIndexR 3).val = 1 := by rw [hsa]; decide
    have h3 : (suffixArray figFMIndexR 1).val = 0 := by rw [hsa]; decide
    omega
  have hprim : primary figFMIndexR = 1 := by
    apply (suffixArray figFMIndexR).injective
    apply Fin.ext
    rw [suffixArray_primary, hsa]
    decide
  have hstep3 : psiInv figFMIndexR 1 = 0 := by
    rw [← hprim]
    exact psiInv_primary figFMIndexR
  have hiter : (psiInv figFMIndexR)^[3] 2 = 0 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hstep1, hstep2, hstep3]
  dsimp only
  rw [hiter, hsa]
  decide

end Papers.arxiv_1811_06127

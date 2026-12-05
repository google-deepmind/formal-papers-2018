module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanzhong Li, Zhisheng Liu, Bao Shou,
   "Inner Product in Highest-Weight Representation", arXiv:1803.02679 (v2, 2024-07-09),
   https://arxiv.org/abs/1803.02679. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_1803_02679.Recursion
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.HighestWeight.Reflection
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.RankTwo

/-!
# Root Strings, Step-Coefficient Positivity, and Special-State Norms

This module formalizes Section 2's `𝔰𝔩_2` weight-string identity and Section 4.1's unitarity
conjecture and special-state norm formulas in Chuanzhong Li, Zhisheng Liu, and Bao Shou, *Inner
Product in Highest-Weight Representation* (`arXiv:1803.02679v2`), on `LieAlgebra.Basis ι H`,
`TauCeti.irreducibleQuotient b.base lam`, and `PaperLib.Algebra.Lie.ShapovalovForm`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_02679.weightString_apply_h'_eq_sub`: `μ(h_i) = -(p - q)` on any
  finite-dimensional `L`-module `M`.
* `Papers.arxiv_1803_02679.blockStepCoeff`, `Papers.arxiv_1803_02679.ConjectureOneHolds`,
  `Papers.arxiv_1803_02679.pathInner_self_nonneg_of_conjectureOneHolds`,
  `Papers.arxiv_1803_02679.shapovalovForm_sum_self_nonneg_of_conjectureOneHolds`,
  `Papers.arxiv_1803_02679.blockStepCoeff_nonneg_of_string_length_le_two`,
  `Papers.arxiv_1803_02679.conjectureOneHolds_sl2`, and
  `Papers.arxiv_1803_02679.conjectureOne_counterexample_A2`.
* `Papers.arxiv_1803_02679.specialStateWord`, `Papers.arxiv_1803_02679.SingleStepAnnihilated`,
  `Papers.arxiv_1803_02679.SingleStepUnitLabel`, `Papers.arxiv_1803_02679.singleStepFactor`,
  `Papers.arxiv_1803_02679.specialState_norm_general`,
  `Papers.arxiv_1803_02679.specialState_norm_repaired`,
  `Papers.arxiv_1803_02679.specialState_suffix_norm_repaired`,
  `Papers.arxiv_1803_02679.specialState_norm_prepend_pow`,
  `Papers.arxiv_1803_02679.prop3_unguarded_counterexample_A2`, and
  `Papers.arxiv_1803_02679.prop3_unguarded_counterexample_B2_fundamental` (with `a2Basis`,
  `b2Basis`, `valid_A2`, `valid_B2`).

## Source correspondence

* Section 2, Eqs. (2.5)--(2.7) (`L241--252`): `weightString_apply_h'_eq_sub`.
* Section 4.1, Conjecture 1 (`L616--620`): `blockStepCoeff`, `ConjectureOneHolds`,
  `isWeightPath_of_pathState_ne_zero`, `pathInner_nonneg_of_conjectureOneHolds`,
  `pathInner_self_nonneg_of_conjectureOneHolds`, `pathInner_self_pos_of_conjectureOneHolds`,
  `shapovalovForm_sum_self_nonneg_of_conjectureOneHolds`,
  `blockStepCoeff_nonneg_of_string_length_le_two`, `conjectureOneHolds_sl2`,
  `conjectureOneHolds_sl2_three`, `conjectureOne_counterexample_A2`.
* Section 4.1, Proposition 3 (`L657--683`, Eqs. (4.5)--(4.6)) and `n_0 ≠ Λ^0_{i_0}` (`L690--703`):
  `shapovalovForm_lowerPow_self`, `shapovalovForm_lowerPow_self_of_eq`, `singleStepFactor`,
  `SingleStepAnnihilated`, `SingleStepUnitLabel`, `singleStepFactor_eq_one_of_unitLabel`,
  `pathInner_append_self_of_singleStepAnnihilated`, `specialStateWord`,
  `specialState_norm_general`, `specialState_norm_repaired`, `specialState_suffix_norm_repaired`,
  `pathInner_replicate_append_self`, `specialState_norm_prepend_pow`,
  `prop3_unguarded_counterexample_A2`, `prop3_unguarded_counterexample_B2_fundamental`.
-/

public section
open LieAlgebra LieModule Module TauCeti
namespace Papers.arxiv_1803_02679
universe u v w z

/-! ### 1. Simple-root `𝔰𝔩_2` weight-string identity -/
section WeightString
variable {ι : Type w} [Fintype ι] {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

omit [CharZero K] [IsKilling K L] [H.IsCartanSubalgebra] [IsTriangularizable K H L] in
private lemma pow_toEnd_e_f_weight {M : Type z} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] (b : LieAlgebra.Basis ι H) {mu : Dual K H} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) (i : ι) (k : ℕ) (x : H) :
    ⁅(x : L), (toEnd K L M (b.f i) ^ k) v⁆ =
        (mu - k • b.baseSupp i) x • (toEnd K L M (b.f i) ^ k) v ∧
      ⁅(x : L), (toEnd K L M (b.e i) ^ k) v⁆ =
        (mu + k • b.baseSupp i) x • (toEnd K L M (b.e i) ^ k) v := by
  induction k generalizing x with
  | zero => exact ⟨by simpa using hv x, by simpa using hv x⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩ <;> rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    · simpa [succ_nsmul, sub_add_eq_sub_sub] using lie_cartan_f_of_weight b (fun y ↦ (ih y).1) i x
    · simpa [succ_nsmul, add_assoc] using lie_cartan_e_of_weight b (fun y ↦ (ih y).2) i x

/-- On any finite-dimensional `L`-module `M`, if `mu + p • α_i` and `mu - q • α_i` are nontrivial
weights while `mu + (p + 1) • α_i` and `mu - (q + 1) • α_i` have trivial generalized weight
spaces, then `mu (b.h' i) = -((p : K) - (q : K))`. -/
theorem weightString_apply_h'_eq_sub (M : Type z) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    (b : LieAlgebra.Basis ι H) (mu : Dual K H) (i : ι) (p q : ℕ)
    (htop : genWeightSpace M ((mu + p • b.baseSupp i : Dual K H) : H → K) ≠ ⊥)
    (htop_succ : genWeightSpace M ((mu + (p + 1) • b.baseSupp i : Dual K H) : H → K) = ⊥)
    (hbot : genWeightSpace M ((mu - q • b.baseSupp i : Dual K H) : H → K) ≠ ⊥)
    (hbot_succ : genWeightSpace M ((mu - (q + 1) • b.baseSupp i : Dual K H) : H → K) = ⊥) :
    mu (b.h' i) = -((p : K) - (q : K)) := by
  have _ : HasUniqueDiv L := .of_isTorsionFree K L
  have hcoeh : ((b.h' i : H) : L) = b.h i := by rw [← b.cartanBasis_apply i, b.coe_cartanBasis i]
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by simpa using htop :
    (genWeightSpace M ((mu + p • b.baseSupp i : Dual K H) : H → K)).toSubmodule ≠ ⊥)
  have hu_wt := mem_genWeightSpace_iff_forall_lie_eq_smul.mp hu_mem
  have hu_e : ⁅b.e i, u⁆ = 0 := by
    have hm : ⁅b.e i, u⁆ ∈ genWeightSpace M ((mu + (p + 1) • b.baseSupp i : Dual K H) : H → K) :=
      mem_genWeightSpace_iff_forall_lie_eq_smul.mpr fun x ↦ by
        simpa [succ_nsmul, add_assoc] using lie_cartan_e_of_weight b hu_wt i x
    rwa [htop_succ] at hm
  have hu_h : ⁅b.h i, u⁆ = (mu (b.h' i) + 2 * (p : K)) • u := by
    have h1 := hu_wt (b.h' i)
    rw [hcoeh, LinearMap.add_apply, LinearMap.smul_apply, b.baseSupp_apply_h', b.A_diag_eq_two,
      nsmul_eq_mul] at h1; simpa [mul_comm] using h1
  have hPu : (b.sl2 i).HasPrimitiveVectorWith u (mu (b.h' i) + 2 * (p : K)) := ⟨hu_ne, hu_h, hu_e⟩
  obtain ⟨n, hn⟩ := hPu.exists_nat
  have hn_le : n ≤ p + q := by
    by_contra! hlt
    have hv : (toEnd K L M (b.f i) ^ (p + q + 1)) u ∈
        genWeightSpace M ((mu - (q + 1) • b.baseSupp i : Dual K H) : H → K) :=
      mem_genWeightSpace_iff_forall_lie_eq_smul.mpr fun x ↦ by
        have heq : mu + p • b.baseSupp i - (p + q + 1) • b.baseSupp i =
            mu - (q + 1) • b.baseSupp i := by rw [add_assoc p q 1, add_nsmul]; abel
        simpa [heq] using (pow_toEnd_e_f_weight b hu_wt i (p + q + 1) x).1
    rw [hbot_succ] at hv; exact hPu.pow_toEnd_f_ne_zero_of_eq_nat hn hlt hv
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by simpa using hbot :
    (genWeightSpace M ((mu - q • b.baseSupp i : Dual K H) : H → K)).toSubmodule ≠ ⊥)
  have hw_wt := mem_genWeightSpace_iff_forall_lie_eq_smul.mp hw_mem
  have hw_f : ⁅b.f i, w⁆ = 0 := by
    have hm : ⁅b.f i, w⁆ ∈ genWeightSpace M ((mu - (q + 1) • b.baseSupp i : Dual K H) : H → K) :=
      mem_genWeightSpace_iff_forall_lie_eq_smul.mpr fun x ↦ by
        simpa [succ_nsmul, sub_add_eq_sub_sub] using lie_cartan_f_of_weight b hw_wt i x
    rwa [hbot_succ] at hm
  have hw_h : ⁅b.h i, w⁆ = (mu (b.h' i) - 2 * (q : K)) • w := by
    have h1 := hw_wt (b.h' i)
    rw [hcoeh, LinearMap.sub_apply, LinearMap.smul_apply, b.baseSupp_apply_h', b.A_diag_eq_two,
      nsmul_eq_mul] at h1; simpa [mul_comm] using h1
  have hPw := hasPrimitiveVectorWith_symm_of_ne_zero_of_lie_h_eq_smul_of_lie_f_eq_zero
    (b.sl2 i) hw_ne hw_h hw_f
  obtain ⟨m, hm⟩ := hPw.exists_nat
  have hm_le : m ≤ p + q := by
    by_contra! hlt
    have hv : (toEnd K L M (b.e i) ^ (p + q + 1)) w ∈
        genWeightSpace M ((mu + (p + 1) • b.baseSupp i : Dual K H) : H → K) :=
      mem_genWeightSpace_iff_forall_lie_eq_smul.mpr fun x ↦ by
        have heq : mu - q • b.baseSupp i + (p + q + 1) • b.baseSupp i =
            mu + (p + 1) • b.baseSupp i := by
          rw [show p + q + 1 = q + (p + 1) by omega, add_nsmul]; abel
        simpa [heq] using (pow_toEnd_e_f_weight b hw_wt i (p + q + 1) x).2
    rw [htop_succ] at hv; exact hPw.pow_toEnd_f_ne_zero_of_eq_nat hm hlt hv
  have hsum_nat : n + m = 2 * (p + q) :=
    Nat.cast_injective (R := K) (by push_cast; rw [← hn, ← hm]; ring)
  have hn' : mu (b.h' i) + 2 * (p : K) = (p : K) + (q : K) := by
    rw [hn, show n = p + q by omega, Nat.cast_add]
  exact add_right_cancel (b := 2 * (p : K)) (by rw [hn']; ring)
end WeightString

/-! ### 2. Step-coefficient positivity conjecture and unitarity -/
section ConjectureOne
variable {ι : Type w} [Fintype ι] {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L}

/-- Segmented step coefficient `n * (μ(h_i) - (n - 1))` on the suffix path `suffix`. -/
noncomputable def blockStepCoeff (b : LieAlgebra.Basis ι H) (lam : Dual K H) (i : ι) (n : ℕ)
    (suffix : List ι) : K := (n : K) * (pathWeight b lam suffix (b.h' i) - ((n : K) - 1))
/-- Definitional unfolding of `blockStepCoeff`. -/
theorem blockStepCoeff_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) (i : ι) (n : ℕ)
    (suffix : List ι) : blockStepCoeff b lam i n suffix =
      (n : K) * (pathWeight b lam suffix (b.h' i) - ((n : K) - 1)) := (rfl)
@[simp] theorem blockStepCoeff_apply (b : LieAlgebra.Basis ι H) (lam : Dual K H) (i : ι) (n : ℕ)
    (suffix : List ι) : blockStepCoeff b lam i n suffix =
      (n : K) * (pathWeight b lam suffix (b.h' i) - ((n : K) - 1)) := (rfl)

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Predicate that in every maximal contiguous `i`-block cutoff decomposition
`blockWord i (prefixBlocks ++ suffixBlocks) tail` of a valid weight-diagram path in `L(lam)`
(where every block `(js, n)` avoids `i` and has `0 < n`, `i ∉ tail`, every block after the
first has nonempty non-`i` separator `blk.1 ≠ []`, `b.e i` annihilates the suffix state at the
cutoff `blockWord i suffixBlocks tail`, and intermediate suffix states before the cutoff are not
annihilated by `b.e i`), each step coefficient `blockStepCoeff` in `prefixBlocks` is
nonnegative. -/
def ConjectureOneHolds (b : LieAlgebra.Basis ι H) (lam : Dual K H) : Prop :=
  ∀ (i : ι) (prefixBlocks suffixBlocks : List (List ι × ℕ)) (tail : List ι),
    (∀ blk ∈ prefixBlocks ++ suffixBlocks, i ∉ blk.1 ∧ 0 < blk.2) →
    i ∉ tail →
    (∀ k : Fin (prefixBlocks ++ suffixBlocks).length,
      0 < k.1 → (prefixBlocks ++ suffixBlocks)[k.1].1 ≠ []) →
    IsWeightPath b lam (blockWord i (prefixBlocks ++ suffixBlocks) tail) →
    ⁅b.e i, pathState b lam (blockWord i suffixBlocks tail)⁆ = 0 →
    (∀ k : Fin prefixBlocks.length, k.1 + 1 < prefixBlocks.length →
      ⁅b.e i, pathState b lam
        (blockWord i (prefixBlocks.drop (k.1 + 1) ++ suffixBlocks) tail)⁆ ≠ 0) →
    ∀ k : Fin prefixBlocks.length, 0 ≤ blockStepCoeff b lam i prefixBlocks[k.1].2
      (blockWord i (prefixBlocks.drop (k.1 + 1) ++ suffixBlocks) tail)
/-- Equivalence characterization of `ConjectureOneHolds`. -/
@[simp] theorem conjectureOneHolds_iff (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    ConjectureOneHolds b lam ↔
      ∀ (i : ι) (prefixBlocks suffixBlocks : List (List ι × ℕ)) (tail : List ι),
        (∀ blk ∈ prefixBlocks ++ suffixBlocks, i ∉ blk.1 ∧ 0 < blk.2) →
        i ∉ tail →
        (∀ k : Fin (prefixBlocks ++ suffixBlocks).length,
          0 < k.1 → (prefixBlocks ++ suffixBlocks)[k.1].1 ≠ []) →
        IsWeightPath b lam (blockWord i (prefixBlocks ++ suffixBlocks) tail) →
        ⁅b.e i, pathState b lam (blockWord i suffixBlocks tail)⁆ = 0 →
        (∀ k : Fin prefixBlocks.length, k.1 + 1 < prefixBlocks.length →
          ⁅b.e i, pathState b lam
            (blockWord i (prefixBlocks.drop (k.1 + 1) ++ suffixBlocks) tail)⁆ ≠ 0) →
        ∀ k : Fin prefixBlocks.length, 0 ≤ blockStepCoeff b lam i prefixBlocks[k.1].2
          (blockWord i (prefixBlocks.drop (k.1 + 1) ++ suffixBlocks) tail) := Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every lowering word `r` with `pathState b lam r ≠ 0` is a valid weight-diagram path. -/
theorem isWeightPath_of_pathState_ne_zero [CharZero K] (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {r : List ι} (hr : pathState b lam r ≠ 0) : IsWeightPath b lam r := by
  induction r with
  | nil => exact isWeightPath_nil b lam
  | cons j js ih =>
    refine (isWeightPath_cons_iff b lam j js).mpr ⟨fun hbot ↦ hr ?_,
      ih fun hjs ↦ hr (by rw [pathState_cons, hjs, lie_zero])⟩
    have hm := pathState_mem_genWeightSpace b lam (j :: js); rwa [hbot] at hm

private def splitMaxBlocks [DecidableEq ι] (i : ι) :
    List ι → List (List ι × ℕ) × List ι
  | [] => ([], [])
  | j :: js =>
      let res := splitMaxBlocks i js
      if j = i then
        match res.1 with
        | [] => (([], 1) :: [], res.2)
        | (seg, n) :: rest =>
            if seg = [] then (([], n + 1) :: rest, res.2)
            else (([], 1) :: (seg, n) :: rest, res.2)
      else
        match res.1 with
        | [] => ([], j :: res.2)
        | (seg, n) :: rest => ((j :: seg, n) :: rest, res.2)

omit [Fintype ι] in
private lemma splitMaxBlocks_spec [DecidableEq ι] (i : ι) (q : List ι) :
    let res := splitMaxBlocks i q
    blockWord i res.1 res.2 = q ∧
      (∀ blk ∈ res.1, i ∉ blk.1 ∧ 0 < blk.2) ∧
      i ∉ res.2 ∧
      (∀ k : Fin res.1.length, 0 < k.1 → res.1[k.1].1 ≠ []) := by
  let P : List ι → List (List ι × ℕ) × List ι → Prop := fun w res ↦
    blockWord i res.1 res.2 = w ∧ (∀ blk ∈ res.1, i ∉ blk.1 ∧ 0 < blk.2) ∧
      i ∉ res.2 ∧ (∀ k : Fin res.1.length, 0 < k.1 → res.1[k.1].1 ≠ [])
  change P q (splitMaxBlocks i q)
  induction q with
  | nil => simp [P, splitMaxBlocks]
  | cons j js ih =>
    rcases hres : splitMaxBlocks i js with ⟨blocks, tail⟩
    rcases Eq.mp (congrArg (P js) hres) ih with ⟨ih_bw, ih_mem, ih_tail, ih_sep⟩
    by_cases hji : j = i
    · cases hblocks : blocks with
      | nil =>
        have hstep : splitMaxBlocks i (j :: js) = ([([], 1)], tail) := by
          rw [splitMaxBlocks.eq_2]; simp [hres, hji, hblocks]
        refine Eq.mpr (congrArg (P (j :: js)) hstep) ⟨by simpa [hji, hblocks] using ih_bw, ?_,
          ih_tail, ?_⟩
        · intro blk hblk; simp only [List.mem_singleton] at hblk; subst hblk; simp
        · intro k hk; simp only [List.length_singleton] at hk; omega
      | cons head rest =>
        rcases head with ⟨seg, n⟩
        by_cases hseg : seg = []
        · subst hseg
          have hstep : splitMaxBlocks i (j :: js) = (([], n + 1) :: rest, tail) := by
            rw [splitMaxBlocks.eq_2]; simp [hres, hji, hblocks]
          refine Eq.mpr (congrArg (P (j :: js)) hstep) ⟨?_, ?_, ih_tail, ?_⟩
          · simp only [blockWord_cons, List.nil_append, List.replicate_succ, List.cons_append, hji]
            simpa [hblocks, blockWord_cons] using ih_bw
          · intro blk hblk
            rcases List.mem_cons.mp hblk with rfl | hrest
            · exact ⟨by simp, Nat.succ_pos n⟩
            · exact ih_mem blk (hblocks ▸ List.mem_cons_of_mem _ hrest)
          · rintro ⟨_ | m', hm⟩ hm0
            · exact False.elim (Nat.not_lt_zero _ hm0)
            · simpa [hblocks] using ih_sep ⟨m' + 1, by simpa [hblocks] using hm⟩ (Nat.succ_pos m')
        · have hstep : splitMaxBlocks i (j :: js) = (([], 1) :: (seg, n) :: rest, tail) := by
            rw [splitMaxBlocks.eq_2]; simp [hres, hji, hblocks, hseg]
          refine Eq.mpr (congrArg (P (j :: js)) hstep) ⟨?_, ?_, ih_tail, ?_⟩
          · simp only [blockWord_cons, List.nil_append, List.replicate_one, List.singleton_append,
              hji]
            simpa [hblocks, blockWord_cons] using ih_bw
          · intro blk hblk
            rcases List.mem_cons.mp hblk with rfl | hblk'
            · exact ⟨by simp, Nat.one_pos⟩
            · exact ih_mem blk (hblocks ▸ hblk')
          · rintro ⟨_ | _ | m'', hm⟩ hm0
            · exact False.elim (Nat.not_lt_zero _ hm0)
            · exact hseg
            · simpa [hblocks] using
                ih_sep ⟨m'' + 1, by simpa [hblocks] using hm⟩ (Nat.succ_pos m'')
    · cases hblocks : blocks with
      | nil =>
        have hstep : splitMaxBlocks i (j :: js) = ([], j :: tail) := by
          rw [splitMaxBlocks.eq_2]; simp [hres, hji, hblocks]
        refine Eq.mpr (congrArg (P (j :: js)) hstep)
          ⟨by simpa [hblocks] using ih_bw, by simp, ?_, fun k ↦ Fin.elim0 k⟩
        simpa [List.mem_cons] using ⟨Ne.symm hji, ih_tail⟩
      | cons head rest =>
        rcases head with ⟨seg, n⟩
        have hstep : splitMaxBlocks i (j :: js) = ((j :: seg, n) :: rest, tail) := by
          rw [splitMaxBlocks.eq_2]; simp [hres, hji, hblocks]
        refine Eq.mpr (congrArg (P (j :: js)) hstep) ⟨?_, ?_, ih_tail, ?_⟩
        · simpa [hblocks, blockWord_cons] using ih_bw
        · intro blk hblk
          rcases List.mem_cons.mp hblk with rfl | hrest
          · have hmem := ih_mem (seg, n) (hblocks ▸ List.mem_cons_self)
            exact ⟨by simp [Ne.symm hji, hmem.1], hmem.2⟩
          · exact ih_mem blk (hblocks ▸ List.mem_cons_of_mem _ hrest)
        · rintro ⟨_ | m', hm⟩ hm0
          · exact False.elim (Nat.not_lt_zero _ hm0)
          · simpa [hblocks] using ih_sep ⟨m' + 1, by simpa [hblocks] using hm⟩ (Nat.succ_pos m')


omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma exists_splitFirstCutoff [CharZero K] (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (bs : List (List ι × ℕ)) (tail : List ι) (htail : i ∉ tail) :
    ∃ pref suff : List (List ι × ℕ), pref ++ suff = bs ∧
      ⁅b.e i, pathState b lam (blockWord i suff tail)⁆ = 0 ∧
      ∀ k : Fin pref.length, k.1 + 1 < pref.length →
        ⁅b.e i, pathState b lam (blockWord i (pref.drop (k.1 + 1) ++ suff) tail)⁆ ≠ 0 := by
  induction bs with
  | nil =>
    refine ⟨[], [], rfl, ?_, fun k ↦ Fin.elim0 k⟩
    rw [blockWord_nil, pathState_def, lie_e_lowerWord_of_notMem b htail, lie_e_hwVec,
      lowerWord_zero]
  | cons blk rest ih =>
    by_cases h : ⁅b.e i, pathState b lam (blockWord i rest tail)⁆ = 0
    · exact ⟨[blk], rest, rfl, h, fun _ hk ↦ by simp at hk⟩
    · obtain ⟨pref, suff, happ, hcut, hne⟩ := ih
      refine ⟨blk :: pref, suff, by simp [happ], hcut, fun ⟨n, hn⟩ hk ↦ ?_⟩
      cases n with
      | zero => simpa [List.drop_succ_cons, List.drop_zero, happ] using h
      | succ m =>
        simpa [List.drop_succ_cons] using
          hne ⟨m, Nat.lt_of_succ_lt_succ hn⟩ (Nat.lt_of_succ_lt_succ hk)

/-- Under `ConjectureOneHolds b lam`, `pathInner b lam p q` is nonnegative for all `p, q`. -/
theorem pathInner_nonneg_of_conjectureOneHolds {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hconj : ConjectureOneHolds b lam) (p q : List ι) : 0 ≤ pathInner b lam p q := by
  classical
  induction p generalizing q with
  | nil => cases q with | nil => simp | cons _ _ =>
      rw [pathInner_eq_zero_of_length_ne b lam (by simp)]
  | cons i ps ih =>
    by_cases hq0 : pathState b lam q = 0
    · rw [pathInner_eq_zero_of_pathState_eq_zero_right b lam (i :: ps) hq0]
    · obtain ⟨hbw0, hmem, htail, hsep⟩ := splitMaxBlocks_spec i q
      obtain ⟨pref, suff, happ, hcut, hne⟩ :=
        exists_splitFirstCutoff b lam i (splitMaxBlocks i q).1 (splitMaxBlocks i q).2 htail
      have hbw : blockWord i (pref ++ suff) (splitMaxBlocks i q).2 = q := by rw [happ, hbw0]
      have hmem' : ∀ blk ∈ pref ++ suff, i ∉ blk.1 ∧ 0 < blk.2 := fun blk hblk ↦
        hmem blk (happ ▸ hblk)
      have hpref : ∀ blk ∈ pref, i ∉ blk.1 := fun blk hblk ↦
        (hmem' blk (List.mem_append_left _ hblk)).1
      have hsep' : ∀ k : Fin (pref ++ suff).length, 0 < k.1 → (pref ++ suff)[k.1].1 ≠ [] := by
        intro k hk
        simpa [happ] using hsep ⟨k.1, by rw [← happ]; exact k.2⟩ hk
      have hqp : IsWeightPath b lam (blockWord i (pref ++ suff) (splitMaxBlocks i q).2) := by
        rw [hbw]; exact isWeightPath_of_pathState_ne_zero b lam hq0
      rw [← hbw, pathInner_cons_blockWord_cutoff b lam i ps pref suff hpref
        (splitMaxBlocks i q).2 hcut]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hconj i pref suff (splitMaxBlocks i q).2 hmem' htail hsep' hqp hcut hne k)
          (ih _)

/-- Under `ConjectureOneHolds b lam`, every path state has nonnegative Shapovalov self-pairing. -/
theorem pathInner_self_nonneg_of_conjectureOneHolds {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hconj : ConjectureOneHolds b lam) (p : List ι) : 0 ≤ pathInner b lam p p :=
  pathInner_nonneg_of_conjectureOneHolds hconj p p

/-- Under `ConjectureOneHolds b lam`, every path state with nonzero self-pairing has strictly
positive Shapovalov norm `0 < pathInner b lam p p`. -/
theorem pathInner_self_pos_of_conjectureOneHolds {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    (hconj : ConjectureOneHolds b lam) {p : List ι} (hne : pathInner b lam p p ≠ 0) :
    0 < pathInner b lam p p :=
  lt_of_le_of_ne (pathInner_self_nonneg_of_conjectureOneHolds hconj p) hne.symm

/-- Under `ConjectureOneHolds b lam`, any nonnegative linear combination of path states in
`L(lam)` has nonnegative Shapovalov self-pairing. Note that `hc : ∀ a ∈ s, 0 ≤ c a` is required
because `ConjectureOneHolds` only yields entrywise nonnegativity `0 ≤ pathInner b lam p q`;
arbitrary signed linear combinations require positive semidefiniteness of the full Gram matrix. -/
theorem shapovalovForm_sum_self_nonneg_of_conjectureOneHolds {α : Type*}
    {b : LieAlgebra.Basis ι H} {lam : Dual K H} (hconj : ConjectureOneHolds b lam)
    (s : Finset α) (c : α → K) (hc : ∀ a ∈ s, 0 ≤ c a) (P : α → List ι) :
    0 ≤ LieAlgebra.Basis.irreducibleShapovalovForm b lam
      (∑ a ∈ s, c a • pathState b lam (P a)) (∑ a ∈ s, c a • pathState b lam (P a)) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← pathInner_def]
  exact Finset.sum_nonneg fun a₁ ha₁ ↦ Finset.sum_nonneg fun a₂ ha₂ ↦ mul_nonneg (hc a₁ ha₁)
    (mul_nonneg (hc a₂ ha₂) (pathInner_nonneg_of_conjectureOneHolds hconj (P a₂) (P a₁)))

/-- Whenever `lam` is dominant integral and the maximal `α_i`-string
`μ + p • α_i, ..., μ - q • α_i` through `μ = pathWeight b lam suffix` in `L(lam)` satisfies
`p + q ≤ 2` and `1 ≤ n ≤ q`, `blockStepCoeff b lam i n suffix` is nonnegative. -/
theorem blockStepCoeff_nonneg_of_string_length_le_two {b : LieAlgebra.Basis ι H}
    {lam : Dual K H} (hlam : IsDominantIntegral b.base lam) (i : ι) (n : ℕ) (suffix : List ι)
    (p q : ℕ) (htop : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam suffix + p • b.baseSupp i : Dual K H) : H → K) ≠ ⊥)
    (htop_succ : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam suffix + (p + 1) • b.baseSupp i : Dual K H) : H → K) = ⊥)
    (hbot : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam suffix - q • b.baseSupp i : Dual K H) : H → K) ≠ ⊥)
    (hbot_succ : genWeightSpace (irreducibleQuotient b.base lam)
      ((pathWeight b lam suffix - (q + 1) • b.baseSupp i : Dual K H) : H → K) = ⊥)
    (hlen : p + q ≤ 2) (hn_pos : 1 ≤ n) (hn_le : n ≤ q) :
    0 ≤ blockStepCoeff b lam i n suffix := by
  have _ : FiniteDimensional K (irreducibleQuotient b.base lam) :=
    finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  rw [blockStepCoeff_apply, weightString_apply_h'_eq_sub (irreducibleQuotient b.base lam) b
    (pathWeight b lam suffix) i p q htop htop_succ hbot hbot_succ]
  have hfactor : -((p : K) - (q : K)) - ((n : K) - 1) = (((q + 1) - (p + n) : ℕ) : K) := by
    rw [Nat.cast_sub (by omega : p + n ≤ q + 1), Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
  rw [hfactor]; exact mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)
end Ordered
end ConjectureOne

/-! ### 3. Special states and factorized Shapovalov norms -/
section SpecialStates
variable {ι : Type w}
section PureDefs
/-- Lowering word of a special state consisting of blocks `(js_k, i_k, n_k)` before `tail`. -/
def specialStateWord (blocks : List (List ι × ι × ℕ)) (tail : List ι) : List ι :=
  match blocks with
  | [] => tail
  | (js, i, n) :: rest => js ++ List.replicate n i ++ specialStateWord rest tail
@[simp] theorem specialStateWord_nil (tail : List ι) :
    specialStateWord ([] : List (List ι × ι × ℕ)) tail = tail := (rfl)
@[simp] theorem specialStateWord_cons (js : List ι) (i : ι) (n : ℕ)
    (rest : List (List ι × ι × ℕ)) (tail : List ι) :
    specialStateWord ((js, i, n) :: rest) tail =
      js ++ List.replicate n i ++ specialStateWord rest tail := (rfl)
end PureDefs

variable [Fintype ι] {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L}

/-- Product of shifted Cartan eigenvalues picked up when peeling a single-step lowering word `js`
against a suffix path `rest` whose intermediate suffix states are annihilated by each `b.e j`. -/
noncomputable def singleStepFactor (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    List ι → List ι → K
  | [], _ => 1
  | j :: js, rest => pathWeight b lam (js ++ rest) (b.h' j) * singleStepFactor b lam js rest
@[simp] theorem singleStepFactor_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H) (rest : List ι) :
    singleStepFactor b lam [] rest = 1 := (rfl)
@[simp] theorem singleStepFactor_cons (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (j : ι) (js rest : List ι) : singleStepFactor b lam (j :: js) rest =
      pathWeight b lam (js ++ rest) (b.h' j) * singleStepFactor b lam js rest := (rfl)

/-- Condition that at each step `j` along `js` before `rest`, `pathWeight` has unit label `1`. -/
def SingleStepUnitLabel (b : LieAlgebra.Basis ι H) (lam : Dual K H) : List ι → List ι → Prop
  | [], _ => True
  | j :: js, rest =>
      pathWeight b lam (js ++ rest) (b.h' j) = 1 ∧ SingleStepUnitLabel b lam js rest
@[simp] theorem singleStepUnitLabel_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (rest : List ι) : SingleStepUnitLabel b lam [] rest := trivial
@[simp] theorem singleStepUnitLabel_cons_iff (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (j : ι) (js rest : List ι) : SingleStepUnitLabel b lam (j :: js) rest ↔
      pathWeight b lam (js ++ rest) (b.h' j) = 1 ∧ SingleStepUnitLabel b lam js rest := Iff.rfl
/-- Dropping a prefix preserves `SingleStepUnitLabel`. -/
theorem SingleStepUnitLabel.drop {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    {js rest : List ι} (h : SingleStepUnitLabel b lam js rest) (m : ℕ) :
    SingleStepUnitLabel b lam (js.drop m) rest := by
  induction js generalizing m with
  | nil => simp
  | cons _ _ ih => cases m with | zero => exact h | succ m' => exact ih h.2 m'
/-- Under `SingleStepUnitLabel`, `singleStepFactor` evaluates to `1`. -/
theorem singleStepFactor_eq_one_of_unitLabel {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    {js rest : List ι} (h : SingleStepUnitLabel b lam js rest) :
    singleStepFactor b lam js rest = 1 := by
  induction js with
  | nil => simp
  | cons _ _ ih => rw [singleStepFactor_cons, h.1, ih h.2, mul_one]

omit [Fintype ι] in
private lemma prod_Icc_mul_sub_eq_factorial_sq (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (k : K) * ((m : K) - ((k : K) - 1))) = (Nat.factorial m : K) ^ 2 := by
  have hfac1 : (∏ k ∈ Finset.Icc 1 m, (k : K)) = (Nat.factorial m : K) := by
    induction m with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1), ih, Nat.factorial_succ]
      push_cast; ring
  have hfac2 : (∏ k ∈ Finset.Icc 1 m, ((m : K) - ((k : K) - 1))) =
      (∏ k ∈ Finset.Icc 1 m, (k : K)) := by
    refine Finset.prod_bij (fun k _ ↦ m + 1 - k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨m + 1 - k, by rw [Finset.mem_Icc] at hk ⊢; omega, by
        rw [Finset.mem_Icc] at hk; omega⟩) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcast : ((m + 1 - k : ℕ) : K) + (k : K) = (m : K) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using
        congrArg (Nat.cast (R := K)) (Nat.sub_add_cancel (by omega : k ≤ m + 1))
    exact add_right_cancel (b := (k : K) - 1) (by rw [sub_add_cancel]; linear_combination -hcast)
  rw [Finset.prod_mul_distrib, hfac2, hfac1, sq]

variable [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]
omit [H.IsCartanSubalgebra] in
/-- Condition that at each step `j` along `js` before `rest`, `b.e j` annihilates `js ++ rest`. -/
def SingleStepAnnihilated (b : LieAlgebra.Basis ι H) (lam : Dual K H) : List ι → List ι → Prop
  | [], _ => True
  | j :: js, rest =>
      ⁅b.e j, pathState b lam (js ++ rest)⁆ = 0 ∧ SingleStepAnnihilated b lam js rest
omit [H.IsCartanSubalgebra] in
@[simp] theorem singleStepAnnihilated_nil (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (rest : List ι) : SingleStepAnnihilated b lam [] rest := trivial
omit [H.IsCartanSubalgebra] in
@[simp] theorem singleStepAnnihilated_cons_iff (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (j : ι) (js rest : List ι) : SingleStepAnnihilated b lam (j :: js) rest ↔
      ⁅b.e j, pathState b lam (js ++ rest)⁆ = 0 ∧ SingleStepAnnihilated b lam js rest := Iff.rfl
omit [H.IsCartanSubalgebra] in
/-- Dropping a prefix preserves `SingleStepAnnihilated`. -/
theorem SingleStepAnnihilated.drop {b : LieAlgebra.Basis ι H} {lam : Dual K H}
    {js rest : List ι} (h : SingleStepAnnihilated b lam js rest) (m : ℕ) :
    SingleStepAnnihilated b lam (js.drop m) rest := by
  induction js generalizing m with
  | nil => simp
  | cons _ _ ih => cases m with | zero => exact h | succ m' => exact ih h.2 m'

/-- Self-pairing of `lowerPow b i n v` for a weight vector `v ∈ L(lam)` killed by `b.e i`. -/
theorem shapovalovForm_lowerPow_self (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {mu : Dual K H} {v : irreducibleQuotient b.base lam}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) {i : ι} (he : ⁅b.e i, v⁆ = 0) (n : ℕ) :
    LieAlgebra.Basis.irreducibleShapovalovForm b lam
        (lowerPow b i n v) (lowerPow b i n v) =
      (∏ k ∈ Finset.Icc 1 n, (k : K) * (mu (b.h' i) - ((k : K) - 1))) *
        LieAlgebra.Basis.irreducibleShapovalovForm b lam v v := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [lowerPow_succ, LieAlgebra.Basis.irreducibleShapovalovForm_lie_f_left,
      ← lowerPow_succ, lie_e_lowerPow_of_lie_e_eq_zero b hv he (m + 1), Nat.add_sub_cancel,
      map_smul, smul_eq_mul, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]; push_cast; ring

/-- When `mu (b.h' i) = n`, the `i`-power self-pairing equals `(n!)^2` times that of `v`. -/
theorem shapovalovForm_lowerPow_self_of_eq (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    {mu : Dual K H} {v : irreducibleQuotient b.base lam}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = mu x • v) {i : ι} (he : ⁅b.e i, v⁆ = 0) (n : ℕ)
    (hmu : mu (b.h' i) = (n : K)) :
    LieAlgebra.Basis.irreducibleShapovalovForm b lam
        (lowerPow b i n v) (lowerPow b i n v) =
      ((Nat.factorial n : K) ^ 2) *
        LieAlgebra.Basis.irreducibleShapovalovForm b lam v v := by
  rw [shapovalovForm_lowerPow_self b lam hv he n, hmu, prod_Icc_mul_sub_eq_factorial_sq]

/-- Peeling `js` under `SingleStepAnnihilated` scales `pathInner` by `singleStepFactor`. -/
theorem pathInner_append_self_of_singleStepAnnihilated (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {js rest : List ι} (h : SingleStepAnnihilated b lam js rest) :
    pathInner b lam (js ++ rest) (js ++ rest) =
      singleStepFactor b lam js rest * pathInner b lam rest rest := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rcases (singleStepAnnihilated_cons_iff b lam j js rest).mp h with ⟨he, hjs⟩
    have hh := lie_cartan_pathState b lam (js ++ rest) (b.h' j)
    rw [List.cons_append, pathInner_cons_left, pathState_cons, lie_e_f_eq_lie_h_add, he,
      lie_zero, add_zero, show ⁅b.h j, pathState b lam (js ++ rest)⁆ = _ from hh, map_smul,
      smul_eq_mul, ← pathInner_def, ih hjs, singleStepFactor_cons, mul_assoc]

/-- Self-pairing of `List.replicate n₀ i₀ ++ rest` when `b.e i₀` annihilates `rest`. -/
theorem pathInner_replicate_append_self (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i₀ : ι) (n₀ : ℕ) (rest : List ι) (he : ⁅b.e i₀, pathState b lam rest⁆ = 0) :
    pathInner b lam (List.replicate n₀ i₀ ++ rest) (List.replicate n₀ i₀ ++ rest) =
      (∏ k ∈ Finset.Icc 1 n₀, (k : K) * (pathWeight b lam rest (b.h' i₀) - ((k : K) - 1))) *
      pathInner b lam rest rest := by
  rw [pathInner_def, pathState_append, ← lowerPow_eq_lowerWord_replicate,
    shapovalovForm_lowerPow_self b lam (lie_cartan_pathState b lam rest) he n₀, ← pathInner_def]

/-- Exact general factorized Shapovalov norm of `specialStateWord blocks tail`. -/
theorem specialState_norm_general (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (blocks : List (List ι × ι × ℕ)) (tail : List ι)
    (he_pow : ∀ k : Fin blocks.length,
      ⁅b.e blocks[k.1].2.1, pathState b lam (specialStateWord (blocks.drop (k.1 + 1)) tail)⁆ = 0)
    (he_step : ∀ k : Fin blocks.length,
      SingleStepAnnihilated b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (he_tail : SingleStepAnnihilated b lam tail []) :
    pathInner b lam (specialStateWord blocks tail) (specialStateWord blocks tail) =
      (∏ k : Fin blocks.length, singleStepFactor b lam blocks[k.1].1
          (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
            specialStateWord (blocks.drop (k.1 + 1)) tail) *
        (∏ c ∈ Finset.Icc 1 blocks[k.1].2.2, (c : K) *
          (pathWeight b lam (specialStateWord (blocks.drop (k.1 + 1)) tail)
            (b.h' blocks[k.1].2.1) - ((c : K) - 1)))) * singleStepFactor b lam tail [] := by
  induction blocks with
  | nil =>
    simpa using pathInner_append_self_of_singleStepAnnihilated b lam (rest := [])
      (by simpa using he_tail)
  | cons blk rest ih =>
    rcases blk with ⟨js, i, n⟩
    rw [specialStateWord_cons, List.append_assoc,
      pathInner_append_self_of_singleStepAnnihilated b lam (by simpa using he_step 0),
      pathInner_replicate_append_self b lam i n _ (by simpa using he_pow 0),
      ih (fun k ↦ by simpa using he_pow k.succ) (fun k ↦ by simpa using he_step k.succ)]
    change _ = (∏ k : Fin (rest.length + 1), singleStepFactor b lam ((js, i, n) :: rest)[k.1].1
          (List.replicate ((js, i, n) :: rest)[k.1].2.2 ((js, i, n) :: rest)[k.1].2.1 ++
            specialStateWord (((js, i, n) :: rest).drop (k.1 + 1)) tail) *
        (∏ c ∈ Finset.Icc 1 ((js, i, n) :: rest)[k.1].2.2, (c : K) *
          (pathWeight b lam (specialStateWord (((js, i, n) :: rest).drop (k.1 + 1)) tail)
            (b.h' ((js, i, n) :: rest)[k.1].2.1) - ((c : K) - 1)))) *
      singleStepFactor b lam tail []
    rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.drop_succ_cons, List.drop_zero]; ring

/-- Repaired factorial norm formula `∏_k (n_k !)^2` for `specialStateWord blocks tail`. -/
theorem specialState_norm_repaired (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (blocks : List (List ι × ι × ℕ)) (tail : List ι)
    (he_pow : ∀ k : Fin blocks.length,
      ⁅b.e blocks[k.1].2.1, pathState b lam (specialStateWord (blocks.drop (k.1 + 1)) tail)⁆ = 0)
    (hn_eq : ∀ k : Fin blocks.length,
      pathWeight b lam (specialStateWord (blocks.drop (k.1 + 1)) tail) (b.h' blocks[k.1].2.1) =
        (blocks[k.1].2.2 : K))
    (he_step : ∀ k : Fin blocks.length,
      SingleStepAnnihilated b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (hu_step : ∀ k : Fin blocks.length,
      SingleStepUnitLabel b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (he_tail : SingleStepAnnihilated b lam tail [])
    (hu_tail : SingleStepUnitLabel b lam tail []) :
    pathInner b lam (specialStateWord blocks tail) (specialStateWord blocks tail) =
      ∏ k : Fin blocks.length, (Nat.factorial blocks[k.1].2.2 : K) ^ 2 := by
  rw [specialState_norm_general b lam blocks tail he_pow he_step he_tail,
    singleStepFactor_eq_one_of_unitLabel hu_tail, mul_one]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [singleStepFactor_eq_one_of_unitLabel (hu_step k),
    one_mul, hn_eq k, prod_Icc_mul_sub_eq_factorial_sq]

/-- Repaired factorial norm formula `∏_{k ≥ k₀} (n_k !)^2` for a suffix starting inside `k₀`. -/
theorem specialState_suffix_norm_repaired (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (blocks : List (List ι × ι × ℕ)) (tail : List ι) (k₀ : Fin blocks.length) (m₀ : ℕ)
    (he_pow : ∀ k : Fin blocks.length,
      ⁅b.e blocks[k.1].2.1, pathState b lam (specialStateWord (blocks.drop (k.1 + 1)) tail)⁆ = 0)
    (hn_eq : ∀ k : Fin blocks.length,
      pathWeight b lam (specialStateWord (blocks.drop (k.1 + 1)) tail) (b.h' blocks[k.1].2.1) =
        (blocks[k.1].2.2 : K))
    (he_step : ∀ k : Fin blocks.length,
      SingleStepAnnihilated b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (hu_step : ∀ k : Fin blocks.length,
      SingleStepUnitLabel b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (he_tail : SingleStepAnnihilated b lam tail [])
    (hu_tail : SingleStepUnitLabel b lam tail []) :
    let w' := blocks[k₀.1].1.drop m₀ ++ List.replicate blocks[k₀.1].2.2 blocks[k₀.1].2.1 ++
      specialStateWord (blocks.drop (k₀.1 + 1)) tail
    pathInner b lam w' w' = ∏ k ∈ Finset.Ici k₀, (Nat.factorial blocks[k.1].2.2 : K) ^ 2 := by
  induction blocks with
  | nil => exact Fin.elim0 k₀
  | cons blk rest ih =>
    rcases blk with ⟨js, i, n⟩; refine Fin.cases ?_ (fun k' ↦ ?_) k₀
    · simp only [Fin.val_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
      have hrep := specialState_norm_repaired b lam ((js.drop m₀, i, n) :: rest) tail
        (Fin.cases (by simpa using he_pow 0) fun t ↦ by simpa using he_pow t.succ)
        (Fin.cases (by simpa using hn_eq 0) fun t ↦ by simpa using hn_eq t.succ)
        (Fin.cases (by simpa using (he_step 0).drop m₀) fun t ↦ by simpa using he_step t.succ)
        (Fin.cases (by simpa using (hu_step 0).drop m₀) fun t ↦ by simpa using hu_step t.succ)
        he_tail hu_tail
      rw [show (Finset.Ici (0 : Fin ((js, i, n) :: rest).length)) = Finset.univ by ext; simp]
      simpa [specialStateWord_cons, Fin.prod_univ_succ] using hrep
    · have hih := ih k' (fun t ↦ by simpa using he_pow t.succ)
        (fun t ↦ by simpa using hn_eq t.succ) (fun t ↦ by simpa using he_step t.succ)
        (fun t ↦ by simpa using hu_step t.succ)
      simp only [Fin.val_succ, List.getElem_cons_succ, List.drop_succ_cons] at hih ⊢; rw [hih]
      exact Finset.prod_bij (fun (r : Fin rest.length) _ ↦ r.succ)
        (fun r hr ↦ Finset.mem_Ici.mpr (Fin.succ_le_succ_iff.mpr (Finset.mem_Ici.mp hr)))
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun r hr ↦ Fin.cases (fun h0 ↦ absurd (Finset.mem_Ici.mp h0) (by simp))
          (fun r' hr' ↦ ⟨r', Finset.mem_Ici.mpr (Fin.succ_le_succ_iff.mp (Finset.mem_Ici.mp hr')),
            rfl⟩) r hr) fun _ _ ↦ rfl

/-- Norm formula for prepending `(b.f i₀)^{n₀}` to `specialStateWord blocks tail`. -/
theorem specialState_norm_prepend_pow (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i₀ : ι) (n₀ : ℕ) (blocks : List (List ι × ι × ℕ)) (tail : List ι)
    (he₀ : ⁅b.e i₀, pathState b lam (specialStateWord blocks tail)⁆ = 0)
    (he_pow : ∀ k : Fin blocks.length,
      ⁅b.e blocks[k.1].2.1, pathState b lam (specialStateWord (blocks.drop (k.1 + 1)) tail)⁆ = 0)
    (hn_eq : ∀ k : Fin blocks.length,
      pathWeight b lam (specialStateWord (blocks.drop (k.1 + 1)) tail) (b.h' blocks[k.1].2.1) =
        (blocks[k.1].2.2 : K))
    (he_step : ∀ k : Fin blocks.length,
      SingleStepAnnihilated b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (hu_step : ∀ k : Fin blocks.length,
      SingleStepUnitLabel b lam blocks[k.1].1 (List.replicate blocks[k.1].2.2 blocks[k.1].2.1 ++
        specialStateWord (blocks.drop (k.1 + 1)) tail))
    (he_tail : SingleStepAnnihilated b lam tail [])
    (hu_tail : SingleStepUnitLabel b lam tail []) :
    let w'' := List.replicate n₀ i₀ ++ specialStateWord blocks tail
    pathInner b lam w'' w'' =
      (∏ k ∈ Finset.Icc 1 n₀,
        (k : K) * (pathWeight b lam (specialStateWord blocks tail) (b.h' i₀) - ((k : K) - 1))) *
      ∏ k : Fin blocks.length, (Nat.factorial blocks[k.1].2.2 : K) ^ 2 := by
  simp only; rw [pathInner_replicate_append_self b lam i₀ n₀ _ he₀,
    specialState_norm_repaired b lam blocks tail he_pow hn_eq he_step hu_step he_tail hu_tail]
end SpecialStates

/-! ### 4. Counterexamples on `A_2` and `B_2` -/
section Counterexamples
/-- Validity witness `1 ≤ 2` for `DynkinType.A 2`. -/
theorem valid_A2 : (DynkinType.A 2).Valid := DynkinType.valid_A.mpr (by decide)
/-- Validity witness `2 ≤ 2` for `DynkinType.B 2`. -/
theorem valid_B2 : (DynkinType.B 2).Valid := DynkinType.valid_B.mpr (by decide)
/-- Chevalley--Serre basis of `A_2` (`𝔰𝔩_3`) over `ℚ`. -/
noncomputable def a2Basis : LieAlgebra.Basis (Fin 2)
    ((DynkinType.A 2).cartanSubalgebra valid_A2) := (DynkinType.A 2).lieBasis valid_A2
/-- Definitional unfolding of `a2Basis`. -/
theorem a2Basis_def : a2Basis = (DynkinType.A 2).lieBasis valid_A2 := (rfl)
/-- Chevalley--Serre basis of `B_2` (`𝔰𝔬_5`) over `ℚ`. -/
noncomputable def b2Basis : LieAlgebra.Basis (Fin 2)
    ((DynkinType.B 2).cartanSubalgebra valid_B2) := (DynkinType.B 2).lieBasis valid_B2
/-- Definitional unfolding of `b2Basis`. -/
theorem b2Basis_def : b2Basis = (DynkinType.B 2).lieBasis valid_B2 := (rfl)

private def a2Cartan : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 2 else -1
private def b2Cartan : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => -2 | 1, 0 => -1 | 1, 1 => 2
private lemma a2Basis_A_eq : a2Basis.A = a2Cartan := by
  rw [a2Basis_def, DynkinType.lieBasis_A_eq, DynkinType.cartanMatrix_A_two_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [a2Cartan]
private lemma b2Basis_A_eq : b2Basis.A = b2Cartan := by
  rw [b2Basis_def, DynkinType.lieBasis_A_eq, DynkinType.cartanMatrix_B_two_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [b2Cartan]

/-- Dominant integral highest weight `2 ω_1 + ω_2` of `A_2`. -/
noncomputable def a2Weight21 : Dual ℚ ((DynkinType.A 2).cartanSubalgebra valid_A2) :=
  (2 : ℚ) • (DynkinType.A 2).fundamentalWeight valid_A2 (0 : Fin 2) +
    (DynkinType.A 2).fundamentalWeight valid_A2 (1 : Fin 2)
/-- Definitional unfolding of `a2Weight21`. -/
theorem a2Weight21_def : a2Weight21 =
    (2 : ℚ) • (DynkinType.A 2).fundamentalWeight valid_A2 (0 : Fin 2) +
      (DynkinType.A 2).fundamentalWeight valid_A2 (1 : Fin 2) := (rfl)
/-- Dominant integral highest weight `2 ω_1 + 2 ω_2` of `A_2`. -/
noncomputable def a2Weight22 : Dual ℚ ((DynkinType.A 2).cartanSubalgebra valid_A2) :=
  (2 : ℚ) • (DynkinType.A 2).fundamentalWeight valid_A2 (0 : Fin 2) +
    (2 : ℚ) • (DynkinType.A 2).fundamentalWeight valid_A2 (1 : Fin 2)
/-- Definitional unfolding of `a2Weight22`. -/
theorem a2Weight22_def : a2Weight22 =
    (2 : ℚ) • (DynkinType.A 2).fundamentalWeight valid_A2 (0 : Fin 2) +
      (2 : ℚ) • (DynkinType.A 2).fundamentalWeight valid_A2 (1 : Fin 2) := (rfl)
/-- First fundamental weight `ω_1 = (1, 0)` of `B_2` (`𝔰𝔬_5`). -/
noncomputable def b2Weight10 : Dual ℚ ((DynkinType.B 2).cartanSubalgebra valid_B2) :=
  (DynkinType.B 2).fundamentalWeight valid_B2 (0 : Fin 2)
/-- Definitional unfolding of `b2Weight10`. -/
theorem b2Weight10_def : b2Weight10 = (DynkinType.B 2).fundamentalWeight valid_B2 (0 : Fin 2) :=
  (rfl)

private def labels21 : Fin 2 → ℚ := fun k ↦ if k = 0 then 2 else 1
private def labels22 : Fin 2 → ℚ := fun _ ↦ 2
private def labels10 : Fin 2 → ℚ := fun k ↦ if k = 0 then 1 else 0
private lemma a2_fw_h' (i j : Fin 2) :
    (DynkinType.A 2).fundamentalWeight valid_A2 i (a2Basis.h' j) = if j = i then 1 else 0 := by
  rw [a2Basis_def]; exact (DynkinType.A 2).fundamentalWeight_apply_h' valid_A2 i j
private lemma b2_fw_h' (i j : Fin 2) :
    (DynkinType.B 2).fundamentalWeight valid_B2 i (b2Basis.h' j) = if j = i then 1 else 0 := by
  rw [b2Basis_def]; exact (DynkinType.B 2).fundamentalWeight_apply_h' valid_B2 i j
private lemma a2Weight21_labels : (fun k : Fin 2 ↦ a2Weight21 (a2Basis.h' k)) = labels21 := by
  funext k; rw [a2Weight21_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    a2_fw_h' 0 k, a2_fw_h' 1 k]; fin_cases k <;> norm_num [labels21]
private lemma a2Weight22_labels : (fun k : Fin 2 ↦ a2Weight22 (a2Basis.h' k)) = labels22 := by
  funext k; rw [a2Weight22_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, a2_fw_h' 0 k, a2_fw_h' 1 k]; fin_cases k <;> norm_num [labels22]
private lemma b2Weight10_labels : (fun k : Fin 2 ↦ b2Weight10 (b2Basis.h' k)) = labels10 := by
  funext k; rw [b2Weight10_def, b2_fw_h' 0 k]; fin_cases k <;> norm_num [labels10]

private lemma eval_counterexample {L : Type*} [LieRing L] [LieAlgebra ℚ L] [IsKilling ℚ L]
    [FiniteDimensional ℚ L] {H : LieSubalgebra ℚ L} [H.IsCartanSubalgebra]
    [IsTriangularizable ℚ H L] {b : LieAlgebra.Basis (Fin 2) H} {lam : Dual ℚ H}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {lbl : Fin 2 → ℚ} (hA : b.A = A)
    (hl : (fun k : Fin 2 ↦ lam (b.h' k)) = lbl) :
    (∀ p q c, algInner A lbl p q = c → pathInner b lam p q = c) ∧
      (∀ p i c, algWeight A lbl p i = c → pathWeight b lam p (b.h' i) = c) :=
  ⟨fun p q _ h ↦ by rw [algInner_sound, hA, hl, h],
   fun p i _ h ↦ by rw [← algWeight_eq_pathWeight, hA, hl, h]⟩

private lemma isWeightPath_and_annihilated {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [IsKilling ℚ L] [FiniteDimensional ℚ L] {H : LieSubalgebra ℚ L} [H.IsCartanSubalgebra]
    [IsTriangularizable ℚ H L] (b : LieAlgebra.Basis (Fin 2) H) (lam : Dual ℚ H) :
    (∀ {p : List (Fin 2)}, pathInner b lam p p ≠ 0 → IsWeightPath b lam p) ∧
      ∀ {j : Fin 2} {p : List (Fin 2)}, j ∉ p → SingleStepAnnihilated b lam [j] p :=
  ⟨fun h ↦ isWeightPath_of_pathState_ne_zero b lam fun hp0 ↦
      h (pathInner_eq_zero_of_pathState_eq_zero_left b lam hp0 _),
   fun hj ↦ by
     simp only [singleStepAnnihilated_cons_iff, singleStepAnnihilated_nil, and_true,
       List.nil_append]
     rw [pathState_def, lie_e_lowerWord_of_notMem b hj, lie_e_hwVec, lowerWord_zero]⟩

/-- Counterexample to `ConjectureOneHolds` on `DynkinType.A 2` for `a2Weight21 = 2 ω_1 + ω_2`
along `w = [0, 1, 0, 0]`: `[1, 0, 0]` is not annihilated by `b.e 0`, the first step coefficient
equals `-1 < 0`, yet `pathInner a2Basis a2Weight21 w w = 4 > 0`. -/
theorem conjectureOne_counterexample_A2 :
    let w : List (Fin 2) := [0, 1, 0, 0]
    IsDominantIntegral a2Basis.base a2Weight21 ∧
      w = blockWord 0 [([], 1), ([1], 2)] [] ∧ IsWeightPath a2Basis a2Weight21 w ∧
      ⁅a2Basis.e 0, pathState a2Basis a2Weight21 [1, 0, 0]⁆ ≠ 0 ∧
      blockStepCoeff a2Basis a2Weight21 0 1 [1, 0, 0] = -1 ∧
      blockStepCoeff a2Basis a2Weight21 0 1 [1, 0, 0] < 0 ∧
      ¬ ConjectureOneHolds a2Basis a2Weight21 ∧
      pathInner a2Basis a2Weight21 w w = 4 ∧ 0 < pathInner a2Basis a2Weight21 w w := by
  let w : List (Fin 2) := [0, 1, 0, 0]
  obtain ⟨hI, hW⟩ := eval_counterexample a2Basis_A_eq a2Weight21_labels
  obtain ⟨hWP, _⟩ := isWeightPath_and_annihilated a2Basis a2Weight21
  have hdom : IsDominantIntegral a2Basis.base a2Weight21 := by
    rw [a2Basis.isDominantIntegral_base_iff]; intro k; fin_cases k
    · exact ⟨2, by simpa [labels21] using congrFun a2Weight21_labels 0⟩
    · exact ⟨1, by simpa [labels21] using congrFun a2Weight21_labels 1⟩
  have hbw : w = blockWord 0 [([], 1), ([1], 2)] [] := by simp [w]
  have hnorm : pathInner a2Basis a2Weight21 w w = 4 :=
    hI w w 4 (by simp [w, a2Cartan, labels21]; norm_num)
  have hwp := hWP (p := w) (by rw [hnorm]; norm_num)
  have he_100 : ⁅a2Basis.e 0, pathState a2Basis a2Weight21 [1, 0, 0]⁆ ≠ 0 := fun h0 ↦ by
    have hp := pathInner_cons_left a2Basis a2Weight21 0 [1, 0] [1, 0, 0]; rw [h0, map_zero] at hp
    linarith [hI [0, 1, 0] [1, 0, 0] 8 (by simp [a2Cartan, labels21]; norm_num), hp]
  have hstep : blockStepCoeff a2Basis a2Weight21 0 1 [1, 0, 0] = -1 := by
    rw [blockStepCoeff_apply, hW [1, 0, 0] 0 (-1) (by simp [a2Cartan, labels21]; norm_num)]
    norm_num
  have hnot : ¬ ConjectureOneHolds a2Basis a2Weight21 := fun hconj ↦ by
    let pref : List (List (Fin 2) × ℕ) := [([], 1), ([1], 2)]
    have hne : ∀ k : Fin pref.length, k.1 + 1 < pref.length →
        ⁅a2Basis.e 0, pathState a2Basis a2Weight21 (blockWord 0 (pref.drop (k.1 + 1) ++ []) [])⁆ ≠
          0 := by
      rintro ⟨_ | _ | _, hn⟩ hk; · simpa [pref] using he_100
      · simp [pref] at hk
      · simp [pref] at hn
    have hcut : ⁅a2Basis.e 0, pathState a2Basis a2Weight21 (blockWord 0 [] [])⁆ = 0 := by simp
    have hc0 := hconj 0 pref [] [] (by decide) (by decide) (by decide)
      (by simpa [pref, ← hbw] using hwp) hcut hne ⟨0, by decide⟩
    linarith [hstep, show 0 ≤ blockStepCoeff a2Basis a2Weight21 0 1 [1, 0, 0] by simpa [pref]
      using hc0]
  exact ⟨hdom, hbw, hwp, he_100, hstep, by linarith [hstep], hnot, hnorm, by linarith [hnorm]⟩

private lemma exists_nat_le_and_apply_h'_eq_of_isDominantIntegral
    {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (b : LieAlgebra.Basis ι H) {lam : Dual K H}
    (hdom : IsDominantIntegral b.base lam) (i : ι) (r : ℕ)
    (hr : genWeightSpace (irreducibleQuotient b.base lam)
      ((lam - r • b.baseSupp i : Dual K H) : H → K) ≠ ⊥) :
    ∃ q : ℕ, r ≤ q ∧ lam (b.h' i) = (q : K) := by
  let M := irreducibleQuotient b.base lam
  have _ : HasUniqueDiv L := .of_isTorsionFree K L
  have _ : FiniteDimensional K M := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hdom
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b.base lam
  have hgen := TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top b.base lam
  have hfin := TauCeti.finite_setOf_genWeightSpace_ne_bot_of_isHighestWeightVector hv hdom
  let f : ℕ → H → K := fun k ↦ ((lam - k • b.baseSupp i : Dual K H) : H → K)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval := congrFun heq (b.h' i)
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul,
      b.baseSupp_apply_h', b.A_diag_eq_two, Int.cast_ofNat] at hval
    have h2 : (2 : K) * (k₁ : K) = 2 * (k₂ : K) := by linear_combination -hval
    exact Nat.cast_injective (mul_left_cancel₀ (two_ne_zero (α := K)) h2)
  have hS_fin : (f ⁻¹' {chi : H → K | genWeightSpace M chi ≠ ⊥}).Finite :=
    hfin.preimage hf_inj.injOn
  let F : Finset ℕ := hS_fin.toFinset
  have hrF : r ∈ F := hS_fin.mem_toFinset.mpr hr
  let q : ℕ := F.max' ⟨r, hrF⟩
  have hr_le : r ≤ q := Finset.le_max' F r hrF
  have hbot : genWeightSpace M ((lam - q • b.baseSupp i : Dual K H) : H → K) ≠ ⊥ :=
    hS_fin.mem_toFinset.mp (Finset.max'_mem F ⟨r, hrF⟩)
  have hbot_succ :
      genWeightSpace M ((lam - (q + 1) • b.baseSupp i : Dual K H) : H → K) = ⊥ := by
    by_contra hne
    have hmem : q + 1 ∈ F := hS_fin.mem_toFinset.mpr hne
    have := Finset.le_max' F (q + 1) hmem
    omega
  have htop : genWeightSpace M ((lam + 0 • b.baseSupp i : Dual K H) : H → K) ≠ ⊥ := by
    simpa using hv.genWeightSpace_ne_bot
  have htop_succ :
      genWeightSpace M ((lam + (0 + 1) • b.baseSupp i : Dual K H) : H → K) = ⊥ := by
    by_contra hne
    have hcone :=
      sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
        hv hgen hne
    have hneg : -(b.baseSupp i) ∈ TauCeti.posRootCone (IsKilling.rootSystem H) b.base := by
      simpa using hcone
    have hroot :
        (IsKilling.rootSystem H).root (b.baseSupportEquiv i : H.root) = b.baseSupp i :=
      LinearMap.ext fun x ↦ by
        have h1 : (IsKilling.rootSystem H).root (b.baseSupportEquiv i : H.root) x =
            Weight.toLinear K (↥H) L ↑↑(b.baseSupportEquiv i) x := by
          rw [IsKilling.rootSystem_root_apply]
        rw [h1]
        exact congrArg (fun φ : Dual K H ↦ φ x) (b.coe_baseSupportEquiv_apply i)
    have hpos : (b.baseSupportEquiv i : H.root) ∈
        TauCeti.posRoots (IsKilling.rootSystem H) b.base :=
      TauCeti.support_subset_posRoots _ b.base (b.baseSupportEquiv i).2
    exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone _ b.base hpos hneg
      (by rw [hroot, add_neg_cancel])
  have hwt := weightString_apply_h'_eq_sub M b lam i 0 q htop htop_succ hbot hbot_succ
  exact ⟨q, hr_le, by simpa using hwt⟩

/-- Every dominant integral highest-weight module `L(m ω_0)` of `𝔰𝔩_2` (`DynkinType.A 1`)
genuinely satisfies `ConjectureOneHolds`, witnessing non-vacuity of the tightened conjecture
predicate. -/
theorem conjectureOneHolds_sl2 (m : ℕ) :
    let h1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl
    let b := (DynkinType.A 1).lieBasis h1
    let lam : Dual ℚ ((DynkinType.A 1).cartanSubalgebra h1) :=
      (m : ℚ) • (DynkinType.A 1).fundamentalWeight h1 ⟨0, by decide⟩
    ConjectureOneHolds b lam := by
  intro h1 b lam i prefixBlocks suffixBlocks tail hmem htail hsep hwp _hcut _hne k
  have hfin : ∀ x y : Fin (DynkinType.A 1).rank, x = y := fun x y ↦ Fin.ext (by
    have hx : x.1 < 1 := x.isLt
    have hy : y.1 < 1 := y.isLt
    omega)
  have hi0 : i = (⟨0, by decide⟩ : Fin (DynkinType.A 1).rank) := hfin i _
  have htail_nil : tail = [] := by
    cases tail with
    | nil => rfl
    | cons x _ =>
      exfalso
      exact htail (by rw [hfin x i]; exact List.mem_cons_self)
  subst htail_nil
  rcases prefixBlocks with _ | ⟨blk₀, rest⟩
  · exact Fin.elim0 k
  have hblk₀_sep : blk₀.1 = [] := by
    cases h : blk₀.1 with
    | nil => rfl
    | cons x _ =>
      exfalso
      have hx := (hmem blk₀ (List.mem_append_left _ List.mem_cons_self)).1
      rw [h] at hx
      exact hx (by rw [hfin x i]; exact List.mem_cons_self)
  have hlen_lt : (blk₀ :: rest ++ suffixBlocks).length < 2 := by
    by_contra! hge
    have hsep1 := hsep ⟨1, hge⟩ (by norm_num)
    have hmem1 := (hmem (blk₀ :: rest ++ suffixBlocks)[1] (List.getElem_mem hge)).1
    cases h : (blk₀ :: rest ++ suffixBlocks)[1].1 with
    | nil => exact hsep1 h
    | cons x _ =>
      rw [h] at hmem1
      exact hmem1 (by rw [hfin x i]; exact List.mem_cons_self)
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ =>
      simp only [List.cons_append, List.length_cons, List.length_append] at hlen_lt
      omega
  have hsuff : suffixBlocks = [] := by
    cases suffixBlocks with
    | nil => rfl
    | cons _ _ =>
      simp only [hrest, List.nil_append, List.cons_append, List.length_cons] at hlen_lt
      omega
  subst hrest; subst hsuff
  have hk0 : k.1 = 0 := by
    have hklt := k.isLt
    simp only [List.length_cons, List.length_nil] at hklt
    omega
  rcases k with ⟨kval, hklt⟩
  subst hk0
  simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, List.nil_append,
    blockWord_nil]
  have hbw : blockWord i ([blk₀] ++ []) [] = List.replicate blk₀.2 i := by
    rw [List.append_nil, show blk₀ = ([], blk₀.2) from Prod.ext hblk₀_sep rfl, blockWord_cons,
      blockWord_nil, List.nil_append, List.append_nil]
  rw [hbw] at hwp
  have hlam_i : lam (b.h' i) = (m : ℚ) := by
    rw [hi0]
    dsimp only [lam, b]
    rw [LinearMap.smul_apply, smul_eq_mul, (DynkinType.A 1).fundamentalWeight_apply_h' h1,
      ite_eq_left rfl, mul_one]
  have hdom : IsDominantIntegral b.base lam :=
    b.isDominantIntegral_base_iff.mpr fun j ↦ ⟨m, by rw [hfin j i, hlam_i]⟩
  have hmu_ne : genWeightSpace (irreducibleQuotient b.base lam)
      ((lam - blk₀.2 • b.baseSupp i : Dual ℚ _) : _ → ℚ) ≠ ⊥ := by
    have hwt : pathWeight b lam (List.replicate blk₀.2 i) = lam - blk₀.2 • b.baseSupp i := by
      rw [pathWeight_def, List.map_replicate, List.sum_replicate]
    rw [← hwt]
    exact hwp.genWeightSpace_ne_bot
  obtain ⟨q, hle, hq⟩ :=
    exists_nat_le_and_apply_h'_eq_of_isDominantIntegral b hdom i blk₀.2 hmu_ne
  rw [hlam_i] at hq
  have hqm : q = m := Nat.cast_injective hq.symm
  have hn_le : blk₀.2 ≤ m := hqm ▸ hle
  rw [blockStepCoeff_apply, pathWeight_nil, hlam_i]
  have hsub : (m : ℚ) - ((blk₀.2 : ℚ) - 1) = ((m + 1 - blk₀.2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  rw [hsub]
  exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Concrete non-vacuity witness: `ConjectureOneHolds` holds for the `4`-dimensional `𝔰𝔩_2`
module `L(3 ω_0)`. -/
theorem conjectureOneHolds_sl2_three :
    let h1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl
    ConjectureOneHolds ((DynkinType.A 1).lieBasis h1)
      ((3 : ℚ) • (DynkinType.A 1).fundamentalWeight h1 ⟨0, by decide⟩) :=
  conjectureOneHolds_sl2 3

/-- Counterexample on `DynkinType.A 2` with `a2Weight22 = 2 ω_1 + 2 ω_2` and `w = [1, 0, 0]`: all
annihilation constraints and `n_1 = Λ^1_0 = 2` hold, yet `pathInner = 16 ≠ (2!)^2`. -/
theorem prop3_unguarded_counterexample_A2 :
    let w := specialStateWord ([([1], 0, 2)] : List (List (Fin 2) × Fin 2 × ℕ)) []
    IsDominantIntegral a2Basis.base a2Weight22 ∧ IsWeightPath a2Basis a2Weight22 w ∧
      ⁅a2Basis.e 0, pathState a2Basis a2Weight22 []⁆ = 0 ∧ a2Weight22 (a2Basis.h' 0) = 2 ∧
      SingleStepAnnihilated a2Basis a2Weight22 [1] [0, 0] ∧
      pathWeight a2Basis a2Weight22 [0, 0] (a2Basis.h' 1) = 4 ∧
      pathInner a2Basis a2Weight22 w w = 16 ∧
      pathInner a2Basis a2Weight22 w w ≠ ((Nat.factorial 2 : ℚ) ^ 2) := by
  obtain ⟨hI, hW⟩ := eval_counterexample a2Basis_A_eq a2Weight22_labels
  obtain ⟨hWP, hAnn⟩ := isWeightPath_and_annihilated a2Basis a2Weight22
  have hdom : IsDominantIntegral a2Basis.base a2Weight22 :=
    a2Basis.isDominantIntegral_base_iff.mpr fun k ↦
      ⟨2, by simpa [labels22] using congrFun a2Weight22_labels k⟩
  have hnorm : pathInner a2Basis a2Weight22 [1, 0, 0] [1, 0, 0] = 16 :=
    hI [1, 0, 0] [1, 0, 0] 16 (by simp [a2Cartan, labels22]; norm_num)
  refine ⟨hdom, by simpa using hWP (p := [1, 0, 0]) (by rw [hnorm]; norm_num),
    by rw [pathState_nil, lie_e_hwVec],
    by simpa [labels22] using congrFun a2Weight22_labels 0, hAnn (by decide),
    hW [0, 0] 1 4 (by simp [a2Cartan, labels22]; norm_num), by simpa using hnorm, ?_⟩
  simp only [specialStateWord_cons, specialStateWord_nil, List.replicate, List.cons_append,
    List.nil_append, hnorm]; norm_num [Nat.factorial]

/-- Counterexample on `DynkinType.B 2` (`𝔰𝔬_5`) for its first fundamental weight `b2Weight10 =
ω_1` and `w = [1, 0]`: all annihilation constraints and `n_1 = Λ^1_0 = 1` hold, yet
`pathInner = 2 ≠ (1!)^2` because `(ω_1 - α_1)(h_2) = 2 ≠ 1`. -/
theorem prop3_unguarded_counterexample_B2_fundamental :
    let w := specialStateWord ([([1], 0, 1)] : List (List (Fin 2) × Fin 2 × ℕ)) []
    b2Weight10 = (DynkinType.B 2).fundamentalWeight valid_B2 (0 : Fin 2) ∧
      IsDominantIntegral b2Basis.base b2Weight10 ∧ IsWeightPath b2Basis b2Weight10 w ∧
      ⁅b2Basis.e 0, pathState b2Basis b2Weight10 []⁆ = 0 ∧ b2Weight10 (b2Basis.h' 0) = 1 ∧
      SingleStepAnnihilated b2Basis b2Weight10 [1] [0] ∧
      pathWeight b2Basis b2Weight10 [0] (b2Basis.h' 1) = 2 ∧
      pathInner b2Basis b2Weight10 w w = 2 ∧
      pathInner b2Basis b2Weight10 w w ≠ ((Nat.factorial 1 : ℚ) ^ 2) := by
  obtain ⟨hI, hW⟩ := eval_counterexample b2Basis_A_eq b2Weight10_labels
  obtain ⟨hWP, hAnn⟩ := isWeightPath_and_annihilated b2Basis b2Weight10
  have hdom : IsDominantIntegral b2Basis.base b2Weight10 := by
    rw [b2Basis_def, b2Weight10_def]
    exact (DynkinType.B 2).isDominantIntegral_fundamentalWeight valid_B2 (0 : Fin 2)
  have hnorm : pathInner b2Basis b2Weight10 [1, 0] [1, 0] = 2 :=
    hI [1, 0] [1, 0] 2 (by simp [b2Cartan, labels10])
  refine ⟨b2Weight10_def, hdom, by simpa using hWP (p := [1, 0]) (by rw [hnorm]; norm_num),
    by rw [pathState_nil, lie_e_hwVec],
    by simpa [labels10] using congrFun b2Weight10_labels 0, hAnn (by decide),
    hW [0] 1 2 (by simp [b2Cartan, labels10]), by simpa using hnorm, ?_⟩
  simp only [specialStateWord_cons, specialStateWord_nil, List.replicate, List.cons_append,
    List.nil_append, hnorm]; norm_num [Nat.factorial]
end Counterexamples
end Papers.arxiv_1803_02679

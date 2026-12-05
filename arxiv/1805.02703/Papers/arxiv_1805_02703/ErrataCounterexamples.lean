module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_02703.PartitionRefinement

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counterexamples and Sharp Repairs for Proof-Step Discrepancies

Machine-checked counterexamples on genuine finite-block and partition carriers together with sharp
repaired lemmas for the four compiled proof-step discrepancies in Bartoszyński and Shelah,
*"A note on small sets of reals"* (`arXiv:1805.02703v1`).

## Main declarations

- `Papers.arxiv_1805_02703.overlapSubBlock`, `Papers.arxiv_1805_02703.overlapSuperBlock`,
  `Papers.arxiv_1805_02703.overlapSubFamily`, `Papers.arxiv_1805_02703.overlapSuperFamily`:
  explicit nested partitions and small block sequences whose universal-extension cores overlap.
- `Papers.arxiv_1805_02703.coreFinset_overlap_zero_sum_gt`,
  `Papers.arxiv_1805_02703.coreFinset_overlap_slice_gt`,
  `Papers.arxiv_1805_02703.tsum_coreFinset_overlap_gt`,
  `Papers.arxiv_1805_02703.exists_partition_coreFinset_overlap_counterexample`: finite two-bit,
  every-block, and global `tsum` counterexamples to the raw additive core-density bound.
- `Papers.arxiv_1805_02703.eventually_tsum_coreFinset_le_two_mul_and_summable`: sharp repaired
  asymptotic factor-two slice bound and global summability of universal-extension core densities.
- `Papers.arxiv_1805_02703.card_Ico_pronic_inter_sq`,
  `Papers.arxiv_1805_02703.card_Ico_pronic_inter_sq_ne`,
  `Papers.arxiv_1805_02703.card_Ico_sq_inter_pred_pronic`,
  `Papers.arxiv_1805_02703.card_Ico_pronic_inter_succ_sq`: exact intersection cardinalities for
  the pronic and square interval partitions.
- `Papers.arxiv_1805_02703.disjoint_Ico_sq_succ_pronic`,
  `Papers.arxiv_1805_02703.sq_block_inter_succ_pronic_counterexample`,
  `Papers.arxiv_1805_02703.exists_balanced_inter_of_gt_three_fourths`: disjointness
  counterexample to the direct index jump $I^1_m \to I^0_{m+1}$ and repaired upward-chain
  exhaustiveness into $[1/4, 3/4]$.
- `Papers.arxiv_1805_02703.badCutSeq`, `Papers.arxiv_1805_02703.strictMono_badCutSeq`,
  `Papers.arxiv_1805_02703.not_exists_coarsening_one_fourth_three_fourths`,
  `Papers.arxiv_1805_02703.exists_coarsening_one_fifth_four_fifths`: explicit interval sequence
  defeating every coarsening at split ratio $[1/4, 3/4]$, paired with universal coarsening into
  split ratio $[1/5, 4/5]$.

## Source correspondence

Corresponds to proof-step notes for `main.tex` (`arXiv:1805.02703v1`, Sections 2–3):
- Theorem 9 core-density estimate (`main.tex:509-517`).
- Theorem 11 pronic/square interval intersection item (`main.tex:601`).
- Theorem 11 case-exhaustiveness transition step (`main.tex:741-742`).
- Theorem 13 parity-interval coarsening split bounds (`main.tex:776-797`).

## Implementation notes

Each of the four proof-step notes documented in `README.md` (`## Formalization Notes`) is paired
here with an explicit finite/partition counterexample and a sharp repaired lemma, leaving every
numbered theorem and lemma of `arXiv:1805.02703v1` valid as stated.
-/

public section

open Filter Set
open scoped Function

namespace Papers.arxiv_1805_02703

/-! ### Discrepancy 1: overlapping universal-extension cores in common refinement -/

/-- Fine coordinate partition splitting each pronic interval `[m(m+1), (m+1)(m+2))` into two
equal-sized subintervals `[m(m+1), (m+1)^2)` and `[(m+1)^2, (m+1)(m+2))` of length `m + 1`. -/
@[expose] def overlapSubBlock (n : ℕ) : Finset ℕ :=
  Finset.Ico (((n + 1) / 2) * (n / 2 + 1)) (((n + 2) / 2) * ((n + 1) / 2 + 1))

lemma overlapSubBlock_def (n : ℕ) :
    overlapSubBlock n =
      Finset.Ico (((n + 1) / 2) * (n / 2 + 1)) (((n + 2) / 2) * ((n + 1) / 2 + 1)) := rfl

/-- Coarse coordinate partition given by the pronic intervals `[m(m+1), (m+1)(m+2))` of length
`2m + 2`. -/
@[expose] def overlapSuperBlock (m : ℕ) : Finset ℕ :=
  Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))

lemma overlapSuperBlock_def (m : ℕ) :
    overlapSuperBlock m = Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2)) := rfl

private lemma overlapCut_two_mul (m : ℕ) :
    ((2 * m + 1) / 2) * ((2 * m) / 2 + 1) = m * (m + 1) := by
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]

private lemma overlapCut_two_mul_add_one (m : ℕ) :
    ((2 * m + 1 + 1) / 2) * ((2 * m + 1) / 2 + 1) = (m + 1) ^ 2 := by
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, sq]

private lemma overlapCut_step (n : ℕ) :
    ((n + 2) / 2) * ((n + 1) / 2 + 1) = ((n + 1) / 2) * (n / 2 + 1) + (n / 2 + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show (2 * m) / 2 = m by omega]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * m + 1 + 2) / 2 = m + 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega]; ring

private lemma overlapSubBlock_two_mul (m : ℕ) :
    overlapSubBlock (2 * m) = Finset.Ico (m * (m + 1)) ((m + 1) ^ 2) := by
  rw [overlapSubBlock, overlapCut_two_mul, overlapCut_two_mul_add_one]

private lemma overlapSubBlock_two_mul_add_one (m : ℕ) :
    overlapSubBlock (2 * m + 1) = Finset.Ico ((m + 1) ^ 2) ((m + 1) * (m + 2)) := by
  rw [overlapSubBlock, overlapCut_two_mul_add_one,
    show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, overlapCut_two_mul (m + 1)]

@[simp]
theorem overlapSubBlock_zero : overlapSubBlock 0 = {0} := by decide

@[simp]
theorem overlapSubBlock_one : overlapSubBlock 1 = {1} := by decide

@[simp]
theorem overlapSuperBlock_zero : overlapSuperBlock 0 = {0, 1} := by decide

@[simp]
theorem card_overlapSubBlock (n : ℕ) : (overlapSubBlock n).card = n / 2 + 1 := by
  rw [overlapSubBlock, Nat.card_Ico, overlapCut_step]; omega

@[simp]
theorem card_overlapSuperBlock (m : ℕ) : (overlapSuperBlock m).card = 2 * m + 2 := by
  rw [overlapSuperBlock, Nat.card_Ico]
  have : (m + 1) * (m + 2) = m * (m + 1) + (2 * m + 2) := by ring
  omega

/-- The even fine subblock `overlapSubBlock (2 * m)` is contained in `overlapSuperBlock m`. -/
theorem overlapSubBlock_two_mul_subset (m : ℕ) :
    overlapSubBlock (2 * m) ⊆ overlapSuperBlock m := by
  rw [overlapSubBlock_two_mul, overlapSuperBlock]
  exact Finset.Ico_subset_Ico le_rfl (by nlinarith)

/-- The odd fine subblock `overlapSubBlock (2 * m + 1)` is contained in `overlapSuperBlock m`. -/
theorem overlapSubBlock_two_mul_add_one_subset (m : ℕ) :
    overlapSubBlock (2 * m + 1) ⊆ overlapSuperBlock m := by
  rw [overlapSubBlock_two_mul_add_one, overlapSuperBlock]
  exact Finset.Ico_subset_Ico (by nlinarith) le_rfl

private lemma overlapSubBlock_union_eq_overlapSuperBlock (m : ℕ) :
    overlapSubBlock (2 * m) ∪ overlapSubBlock (2 * m + 1) = overlapSuperBlock m := by
  rw [overlapSubBlock_two_mul, overlapSubBlock_two_mul_add_one, overlapSuperBlock]
  exact Finset.Ico_union_Ico_eq_Ico (by nlinarith) (by nlinarith)

/-- Singleton all-`false` pattern on each fine subblock `overlapSubBlock n`. -/
@[expose] def overlapSubFamily (n : ℕ) : Finset (∀ _ : overlapSubBlock n, Bool) :=
  {fun _ ↦ false}

lemma overlapSubFamily_def (n : ℕ) :
    overlapSubFamily n = ({fun _ ↦ false} : Finset (∀ _ : overlapSubBlock n, Bool)) := rfl

/-- Coarse pattern family on `overlapSuperBlock m` consisting of all assignments that are
identically `false` on at least one of the two halves `overlapSubBlock (2 * m)` or
`overlapSubBlock (2 * m + 1)`. -/
@[expose] def overlapSuperFamily (m : ℕ) : Finset (∀ _ : overlapSuperBlock m, Bool) :=
  Finset.univ.filter fun t ↦
    restrictBlock (overlapSubBlock_two_mul_subset m) t = (fun _ ↦ false) ∨
      restrictBlock (overlapSubBlock_two_mul_add_one_subset m) t = (fun _ ↦ false)

lemma overlapSuperFamily_def (m : ℕ) :
    overlapSuperFamily m =
      Finset.univ.filter fun t ↦
        restrictBlock (overlapSubBlock_two_mul_subset m) t = (fun _ ↦ false) ∨
          restrictBlock (overlapSubBlock_two_mul_add_one_subset m) t = (fun _ ↦ false) := rfl

@[simp, grind =]
theorem mem_overlapSuperFamily_iff {m : ℕ} {t : ∀ _ : overlapSuperBlock m, Bool} :
    t ∈ overlapSuperFamily m ↔
      restrictBlock (overlapSubBlock_two_mul_subset m) t = (fun _ ↦ false) ∨
        restrictBlock (overlapSubBlock_two_mul_add_one_subset m) t = (fun _ ↦ false) := by
  simp [overlapSuperFamily]

private lemma isPartition_Ico_of_strictMono {c : ℕ → ℕ} (hc0 : c 0 = 0) (hc : StrictMono c) :
    IsPartition (fun n ↦ Finset.Ico (c n) (c (n + 1))) := by
  rw [isPartition_iff]
  refine ⟨fun a b hab ↦ ?_, fun n ↦ ⟨c n, Finset.mem_Ico.mpr ⟨le_rfl, hc (Nat.lt_succ_self n)⟩⟩,
    fun k ↦ ?_⟩
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hle : c (a + 1) ≤ c b := hc.monotone (Nat.succ_le_of_lt hlt)
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by rw [Finset.mem_Ico] at hx₁ hx₂; omega
    · exact absurd rfl hab
    · have hle : c (b + 1) ≤ c a := hc.monotone (Nat.succ_le_of_lt hgt)
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by rw [Finset.mem_Ico] at hx₁ hx₂; omega
  · have hbound : k + 1 ≤ c (k + 1) := hc.id_le (k + 1)
    have hex : ∃ n, k < c (n + 1) := ⟨k, by omega⟩
    have hn_lt : k < c (Nat.find hex + 1) := Nat.find_spec hex
    have hn_le : c (Nat.find hex) ≤ k := by
      rcases hn : Nat.find hex with _ | m
      · omega
      · exact le_of_not_gt (Nat.find_min hex (hn ▸ Nat.lt_succ_self m))
    exact ⟨Nat.find hex, Finset.mem_Ico.mpr ⟨hn_le, hn_lt⟩⟩

private lemma strictMono_overlapCut :
    StrictMono (fun n ↦ ((n + 1) / 2) * (n / 2 + 1)) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [overlapCut_step]; omega

/-- The fine sequence `overlapSubBlock` partitions `ℕ` into nonempty finite intervals. -/
theorem isPartition_overlapSubBlock : IsPartition overlapSubBlock :=
  isPartition_Ico_of_strictMono rfl strictMono_overlapCut

/-- The coarse sequence `overlapSuperBlock` partitions `ℕ` into nonempty finite intervals. -/
theorem isPartition_overlapSuperBlock : IsPartition overlapSuperBlock :=
  isPartition_Ico_of_strictMono rfl (strictMono_nat_of_lt_succ fun m ↦ by nlinarith)

/-- Every coarse family `overlapSuperFamily m` has cardinality `2 ^ (m + 2) - 1`. -/
@[simp]
theorem card_overlapSuperFamily (m : ℕ) : (overlapSuperFamily m).card = 2 ^ (m + 2) - 1 := by
  let A := overlapSubBlock (2 * m)
  let C := overlapSubBlock (2 * m + 1)
  let B := overlapSuperBlock m
  have hAB : A ⊆ B := overlapSubBlock_two_mul_subset m
  have hCB : C ⊆ B := overlapSubBlock_two_mul_add_one_subset m
  have hdisj : Disjoint A C := isPartition_overlapSubBlock.pairwise_disjoint (by omega)
  have hunion : A ∪ C = B := overlapSubBlock_union_eq_overlapSuperBlock m
  let e : (∀ _ : B, Bool) ≃ (∀ _ : A, Bool) × (∀ _ : C, Bool) :=
    { toFun := fun t ↦ (restrictBlock hAB t, restrictBlock hCB t)
      invFun := fun p i ↦
        if hi : i.1 ∈ A then p.1 ⟨i.1, hi⟩
        else p.2 ⟨i.1, (Finset.mem_union.mp (by rw [hunion]; exact i.2)).resolve_left hi⟩
      left_inv := fun t ↦ by funext i; by_cases hi : i.1 ∈ A <;> simp [hi, restrictBlock_apply]
      right_inv := fun p ↦ by
        ext i
        · simp [restrictBlock_apply, i.2]
        · simp [restrictBlock_apply, Finset.disjoint_right.mp hdisj i.2] }
  have hcompl :
      (Finset.univ \ overlapSuperFamily m).card =
        ((Finset.univ \ ({fun _ ↦ false} : Finset (∀ _ : A, Bool))) ×ˢ
          (Finset.univ \ ({fun _ ↦ false} : Finset (∀ _ : C, Bool)))).card := by
    refine Finset.card_bij (fun t _ ↦ e t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_overlapSuperFamily_iff,
        not_or] at ht
      exact Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr ht.1⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr ht.2⟩⟩
    · simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hp
      have hp_eq := e.apply_symm_apply p
      have h1 : restrictBlock hAB (e.symm p) = p.1 := congr_arg Prod.fst hp_eq
      have h2 : restrictBlock hCB (e.symm p) = p.2 := congr_arg Prod.snd hp_eq
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
        (mem_overlapSuperFamily_iff.mp hmem).elim (fun ha ↦ hp.1 (h1 ▸ ha))
          (fun hc ↦ hp.2 (h2 ▸ hc))⟩
  have hcardA : A.card = m + 1 := by simp [A, show (2 * m) / 2 = m by omega]
  have hcardC : C.card = m + 1 := by simp [C, show (2 * m + 1) / 2 = m by omega]
  have hcardB : B.card = 2 * m + 2 := card_overlapSuperBlock m
  have huB : (Finset.univ : Finset (∀ _ : B, Bool)).card = 2 ^ (2 * m + 2) := by
    simp [Finset.card_univ, Fintype.card_pi, hcardB]
  have huA : (Finset.univ \ ({fun _ ↦ false} : Finset (∀ _ : A, Bool))).card =
      2 ^ (m + 1) - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.card_univ, Fintype.card_pi, hcardA]
  have huC : (Finset.univ \ ({fun _ ↦ false} : Finset (∀ _ : C, Bool))).card =
      2 ^ (m + 1) - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.card_univ, Fintype.card_pi, hcardC]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huB, Finset.card_product, huA,
    huC] at hcompl
  have hle : (overlapSuperFamily m).card ≤ 2 ^ (2 * m + 2) := by
    simpa [huB] using Finset.card_le_univ (overlapSuperFamily m)
  have hpow1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow3 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_pow _ _ (by omega)
  have hpow2 : (2 ^ (m + 1) - 1) * (2 ^ (m + 1) - 1) ≤ 2 ^ (2 * m + 2) := by
    have hsub : 2 ^ (m + 1) - 1 ≤ 2 ^ (m + 1) := Nat.sub_le _ _
    calc (2 ^ (m + 1) - 1) * (2 ^ (m + 1) - 1)
        ≤ 2 ^ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul hsub hsub
      _ = 2 ^ (2 * m + 2) := by rw [← pow_add]; ring_nf
  zify [hle, hpow1, hpow2, hpow3] at hcompl ⊢
  linarith [show (2 : ℤ) ^ (2 * m + 2) - ((2 : ℤ) ^ (m + 1) - 1) * ((2 : ℤ) ^ (m + 1) - 1) =
    (2 : ℤ) ^ (m + 2) - 1 by ring]

/-- The coarse density at index `m` equals `(1 / 2) ^ m - (1 / 4) ^ (m + 1)`. -/
theorem overlapSuperFamily_density (m : ℕ) :
    ((overlapSuperFamily m).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock m).card =
      (1 / 2 : ℝ) ^ m - (1 / 4 : ℝ) ^ (m + 1) := by
  rw [card_overlapSuperFamily, card_overlapSuperBlock,
    Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  push_cast
  have h2m : (2 : ℝ) ^ (2 * m + 2) = (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m := by
    rw [← pow_add]; ring_nf
  have h4m : (2 : ℝ) ^ (2 * m + 2) = (4 : ℝ) ^ (m + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [sub_div, div_pow, div_pow, one_pow, one_pow]
  congr 1
  · rw [h2m]; field_simp
  · rw [h4m]

/-- The fine sequence `(overlapSubBlock, overlapSubFamily)` is a small block sequence. -/
theorem isSmallBlockSeq_overlapSub : IsSmallBlockSeq overlapSubBlock overlapSubFamily := by
  refine ⟨isPartition_overlapSubBlock.pairwise_disjoint, ?_⟩
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  refine summable_of_sum_range_le (fun _ ↦ by positivity)
    (c := 2 * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) fun N ↦ ?_
  have hterm : ∀ n, ((overlapSubFamily n).card : ℝ) / (2 : ℝ) ^ (overlapSubBlock n).card =
      (1 / 2 : ℝ) ^ (n / 2 + 1) := fun n ↦ by
    simp [overlapSubFamily, card_overlapSubBlock, one_div, inv_pow]
  simp_rw [hterm]
  have hsub : Finset.range N ⊆
      (Finset.range N).image (2 * ·) ∪ (Finset.range N).image (fun m ↦ 2 * m + 1) := fun n hn ↦ by
    rw [Finset.mem_range] at hn
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨n / 2, Finset.mem_range.mpr (by omega), by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨n / 2, Finset.mem_range.mpr (by omega), by omega⟩)
  have hle : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n / 2 + 1) ≤
      2 * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) :=
    calc ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n / 2 + 1)
        ≤ ∑ n ∈ (Finset.range N).image (2 * ·) ∪ (Finset.range N).image (fun m ↦ 2 * m + 1),
            (1 / 2 : ℝ) ^ (n / 2 + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ n ∈ (Finset.range N).image (2 * ·), (1 / 2 : ℝ) ^ (n / 2 + 1) +
            ∑ n ∈ (Finset.range N).image (fun m ↦ 2 * m + 1), (1 / 2 : ℝ) ^ (n / 2 + 1) :=
          Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2; omega)
      _ = 2 * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega),
            Finset.sum_image (fun _ _ _ _ h ↦ by omega), two_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_
          · simp [show (2 * m) / 2 = m by omega]
          · simp [show (2 * m + 1) / 2 = m by omega]
  exact hle.trans (mul_le_mul_of_nonneg_left
    (hgeom.sum_le_tsum _ fun _ _ ↦ by positivity) (by norm_num))

/-- The coarse sequence `(overlapSuperBlock, overlapSuperFamily)` is a small block sequence. -/
theorem isSmallBlockSeq_overlapSuper : IsSmallBlockSeq overlapSuperBlock overlapSuperFamily := by
  refine ⟨isPartition_overlapSuperBlock.pairwise_disjoint, ?_⟩
  simp_rw [overlapSuperFamily_density]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sub
    ((summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).comp_injective
      fun _ _ h ↦ by omega)

/-- The fine and coarse overlap block sequences define the exact same Cantor limsup set. -/
theorem limsupBlockSet_overlapSub_eq_overlapSuper :
    limsupBlockSet overlapSubBlock overlapSubFamily =
      limsupBlockSet overlapSuperBlock overlapSuperFamily := by
  ext x
  rw [mem_limsupBlockSet_iff_forall_exists, mem_limsupBlockSet_iff_forall_exists]
  refine ⟨fun hx N ↦ ?_, fun hx N ↦ ?_⟩
  · obtain ⟨n, hn, hxn⟩ := hx (2 * N)
    simp only [overlapSubFamily, Finset.mem_singleton] at hxn
    refine ⟨n / 2, by omega, mem_overlapSuperFamily_iff.mpr ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · left
      rw [restrictBlock_comp_restrict, show 2 * (n / 2) = n by omega]; exact hxn
    · right
      rw [restrictBlock_comp_restrict, show 2 * (n / 2) + 1 = n by omega]; exact hxn
  · obtain ⟨m, hm, hxm⟩ := hx N
    rcases mem_overlapSuperFamily_iff.mp hxm with h0 | h1
    · rw [restrictBlock_comp_restrict] at h0
      exact ⟨2 * m, by omega, by simp [overlapSubFamily, h0]⟩
    · rw [restrictBlock_comp_restrict] at h1
      exact ⟨2 * m + 1, by omega, by simp [overlapSubFamily, h1]⟩

/-- The shared limsup set of the overlap witness sequences is nonempty. -/
theorem limsupBlockSet_overlapSub_nonempty :
    (limsupBlockSet overlapSubBlock overlapSubFamily).Nonempty :=
  ⟨fun _ ↦ false, mem_limsupBlockSet_iff_forall_exists.mpr fun N ↦
    ⟨N, le_rfl, by simp [overlapSubFamily]; rfl⟩⟩

private lemma card_coreFinset_allFalse_half {A C B : Finset ℕ} (hAB : A ⊆ B) (hCB : C ⊆ B)
    (hdisj : Disjoint A C) (hC : C.Nonempty) {J' : Finset (∀ _ : B, Bool)}
    (hJ' : ∀ t, t ∈ J' ↔
      restrictBlock hAB t = (fun _ ↦ false) ∨ restrictBlock hCB t = (fun _ ↦ false)) :
    (coreFinset A B J').card = 1 := by
  suffices coreFinset A B J' = {fun _ ↦ false} by rw [this, Finset.card_singleton]
  ext v
  simp only [mem_coreFinset_iff, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, fun hv u ↦ ?_⟩
  · let t := pasteInterSdiff v (fun _ ↦ true)
    have htC : restrictBlock hCB t ≠ (fun _ ↦ false) := by
      obtain ⟨c, hc⟩ := hC
      have hcA : c ∉ A := Finset.disjoint_right.mp hdisj hc
      intro hfalse
      have hval := congr_fun hfalse ⟨c, hc⟩
      rw [restrictBlock_apply] at hval
      dsimp only [t] at hval
      rw [pasteInterSdiff_apply_of_notMem v (fun _ ↦ true) ⟨c, hCB hc⟩ hcA] at hval
      exact Bool.noConfusion hval
    have htA : restrictBlock hAB t = (fun _ ↦ false) := ((hJ' t).mp (hv _)).resolve_right htC
    funext i
    have hiA : i.1 ∈ A := (Finset.mem_inter.mp i.2).1
    have hiB : i.1 ∈ B := (Finset.mem_inter.mp i.2).2
    have hval := congr_fun htA ⟨i.1, hiA⟩
    simpa [t, restrictBlock_apply, pasteInterSdiff_apply_of_mem _ _ ⟨i.1, hiB⟩ hiA] using hval
  · subst hv
    refine (hJ' _).mpr (Or.inl ?_)
    funext i
    simp [restrictBlock_apply, pasteInterSdiff_apply_of_mem _ _ ⟨i.1, hAB i.2⟩ i.2]

private lemma card_coreFinset_overlap_even (m : ℕ) :
    (coreFinset (overlapSubBlock (2 * m)) (overlapSuperBlock m) (overlapSuperFamily m)).card = 1 :=
  card_coreFinset_allFalse_half (overlapSubBlock_two_mul_subset m)
    (overlapSubBlock_two_mul_add_one_subset m)
    (isPartition_overlapSubBlock.pairwise_disjoint (by omega))
    (isPartition_overlapSubBlock.nonempty (2 * m + 1)) fun _ ↦ mem_overlapSuperFamily_iff

private lemma card_coreFinset_overlap_odd (m : ℕ) :
    (coreFinset (overlapSubBlock (2 * m + 1)) (overlapSuperBlock m)
      (overlapSuperFamily m)).card = 1 :=
  card_coreFinset_allFalse_half (overlapSubBlock_two_mul_add_one_subset m)
    (overlapSubBlock_two_mul_subset m)
    (isPartition_overlapSubBlock.pairwise_disjoint (by omega))
    (isPartition_overlapSubBlock.nonempty (2 * m))
    fun _ ↦ mem_overlapSuperFamily_iff.trans Or.comm

private lemma overlapSubBlock_inter_nonempty_iff (n m : ℕ) :
    (overlapSubBlock n ∩ overlapSuperBlock m).Nonempty ↔ m = n / 2 := by
  have hsub : overlapSubBlock n ⊆ overlapSuperBlock (n / 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      simpa [show (2 * k) / 2 = k by omega] using overlapSubBlock_two_mul_subset k
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      simpa [show (2 * k + 1) / 2 = k by omega] using overlapSubBlock_two_mul_add_one_subset k
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hm ↦ ?_⟩
  · rw [Finset.mem_inter] at hx
    exact (isPartition_overlapSuperBlock.eq_of_mem hx.2 (hsub hx.1))
  · subst hm
    rw [Finset.inter_eq_left.mpr hsub]
    exact isPartition_overlapSubBlock.nonempty n

/-- Finite two-bit counterexample at `m = 0`: on `overlapSuperBlock 0 = {0, 1}` partitioned into
`overlapSubBlock 0 = {0}` and `overlapSubBlock 1 = {1}`, the three-element family
`overlapSuperFamily 0` has relative density `3 / 4`, whereas its universal-extension cores on the
two singleton subblocks have relative densities summing to `1 / 2 + 1 / 2 = 1 > 3 / 4`. -/
theorem coreFinset_overlap_zero_sum_gt :
    ((overlapSuperFamily 0).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock 0).card <
      ((coreFinset (overlapSubBlock 0) (overlapSuperBlock 0) (overlapSuperFamily 0)).card : ℝ) /
          (2 : ℝ) ^ (overlapSubBlock 0 ∩ overlapSuperBlock 0).card +
        ((coreFinset (overlapSubBlock 1) (overlapSuperBlock 0) (overlapSuperFamily 0)).card : ℝ) /
          (2 : ℝ) ^ (overlapSubBlock 1 ∩ overlapSuperBlock 0).card := by
  have hc0 := card_coreFinset_overlap_even 0
  have hc1 := card_coreFinset_overlap_odd 0
  have hi0 : (overlapSubBlock 0 ∩ overlapSuperBlock 0).card = 1 := by decide
  have hi1 : (overlapSubBlock 1 ∩ overlapSuperBlock 0).card = 1 := by decide
  simp only [Nat.mul_zero] at hc0 hc1
  rw [overlapSuperFamily_density 0, hc0, hc1, hi0, hi1]
  norm_num

/-- For every `m : ℕ`, the sum of relative core densities over all fine blocks meeting
`overlapSuperBlock m` equals `(1 / 2) ^ m`, strictly exceeding the coarse density
`(1 / 2) ^ m - (1 / 4) ^ (m + 1)`. -/
theorem tsum_coreFinset_overlap_slice_eq (m : ℕ) :
    (∑' n : {n : ℕ // (overlapSubBlock n ∩ overlapSuperBlock m).Nonempty},
      ((coreFinset (overlapSubBlock n.1) (overlapSuperBlock m)
        (overlapSuperFamily m)).card : ℝ) /
        (2 : ℝ) ^ (overlapSubBlock n.1 ∩ overlapSuperBlock m).card) = (1 / 2 : ℝ) ^ m := by
  let s : Finset ℕ := {2 * m, 2 * m + 1}
  let g : ℕ → ℝ := fun n ↦
    ((coreFinset (overlapSubBlock n) (overlapSuperBlock m) (overlapSuperFamily m)).card : ℝ) /
      (2 : ℝ) ^ (overlapSubBlock n ∩ overlapSuperBlock m).card
  have hs : ∀ n, (overlapSubBlock n ∩ overlapSuperBlock m).Nonempty ↔ n ∈ s := fun n ↦ by
    rw [overlapSubBlock_inter_nonempty_iff, Finset.mem_insert, Finset.mem_singleton]; omega
  let e : {n : ℕ // (overlapSubBlock n ∩ overlapSuperBlock m).Nonempty} ≃ ↥s :=
    Equiv.subtypeEquivRight hs
  change (∑' n : {n : ℕ // (overlapSubBlock n ∩ overlapSuperBlock m).Nonempty}, g n.1) = _
  rw [← e.symm.tsum_eq]
  change (∑' c : ↥s, g c.1) = _
  rw [Finset.tsum_subtype s g]
  simp only [s, g, Finset.sum_pair (show 2 * m ≠ 2 * m + 1 by omega),
    card_coreFinset_overlap_even m, card_coreFinset_overlap_odd m,
    Finset.inter_eq_left.mpr (overlapSubBlock_two_mul_subset m),
    Finset.inter_eq_left.mpr (overlapSubBlock_two_mul_add_one_subset m),
    card_overlapSubBlock, show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
  push_cast
  rw [one_div_pow, pow_succ']
  ring

/-- Strict per-block failure of the raw additive core-density inequality at every index `m : ℕ`. -/
theorem coreFinset_overlap_slice_gt (m : ℕ) :
    ((overlapSuperFamily m).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock m).card <
      ∑' n : {n : ℕ // (overlapSubBlock n ∩ overlapSuperBlock m).Nonempty},
        ((coreFinset (overlapSubBlock n.1) (overlapSuperBlock m)
          (overlapSuperFamily m)).card : ℝ) /
          (2 : ℝ) ^ (overlapSubBlock n.1 ∩ overlapSuperBlock m).card := by
  rw [overlapSuperFamily_density m, tsum_coreFinset_overlap_slice_eq m]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
  linarith

/-- Global `tsum` failure: summing the universal-extension core densities over all intersecting
pairs `(n, m)` gives `2`, strictly exceeding the coarse density sum `5 / 3`. -/
theorem tsum_coreFinset_overlap_gt :
    (∑' m : ℕ, ((overlapSuperFamily m).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock m).card) = 5 / 3 ∧
      (∑' p : {p : ℕ × ℕ // (overlapSubBlock p.1 ∩ overlapSuperBlock p.2).Nonempty},
        ((coreFinset (overlapSubBlock p.1.1) (overlapSuperBlock p.1.2)
          (overlapSuperFamily p.1.2)).card : ℝ) /
          (2 : ℝ) ^ (overlapSubBlock p.1.1 ∩ overlapSuperBlock p.1.2).card) = 2 ∧
      (∑' m : ℕ, ((overlapSuperFamily m).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock m).card) <
        ∑' p : {p : ℕ × ℕ // (overlapSubBlock p.1 ∩ overlapSuperBlock p.2).Nonempty},
          ((coreFinset (overlapSubBlock p.1.1) (overlapSuperBlock p.1.2)
            (overlapSuperFamily p.1.2)).card : ℝ) /
            (2 : ℝ) ^ (overlapSubBlock p.1.1 ∩ overlapSuperBlock p.1.2).card := by
  have h1 : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2' : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m) := h2.mul_left _
  have hcoarse :
      (∑' m : ℕ, ((overlapSuperFamily m).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock m).card) =
        5 / 3 := by
    have hcongr : (fun m : ℕ ↦
        ((overlapSuperFamily m).card : ℝ) / (2 : ℝ) ^ (overlapSuperBlock m).card) =
        fun m : ℕ ↦ (1 / 2 : ℝ) ^ m - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
      ext m; rw [overlapSuperFamily_density, pow_succ']
    rw [hcongr, h1.tsum_sub h2', h2.tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let ePair : (ℕ × Fin 2) ≃
      {p : ℕ × ℕ // (overlapSubBlock p.1 ∩ overlapSuperBlock p.2).Nonempty} :=
    { toFun := fun q ↦ ⟨(2 * q.1 + q.2.1, q.1),
        (overlapSubBlock_inter_nonempty_iff _ _).mpr (by omega)⟩
      invFun := fun p ↦ (p.1.2, ⟨p.1.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨m, b⟩ ↦ by
        have hb : b.1 < 2 := b.2
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨n, m⟩, hp⟩ ↦ by
        have hm : m = n / 2 := (overlapSubBlock_inter_nonempty_iff n m).mp hp
        exact Subtype.ext (Prod.ext (by dsimp; omega) rfl) }
  have hdouble :
      (∑' p : {p : ℕ × ℕ // (overlapSubBlock p.1 ∩ overlapSuperBlock p.2).Nonempty},
        ((coreFinset (overlapSubBlock p.1.1) (overlapSuperBlock p.1.2)
          (overlapSuperFamily p.1.2)).card : ℝ) /
          (2 : ℝ) ^ (overlapSubBlock p.1.1 ∩ overlapSuperBlock p.1.2).card) = 2 := by
    rw [← ePair.tsum_eq]
    have hval : ∀ q : ℕ × Fin 2,
        ((coreFinset (overlapSubBlock (ePair q).1.1) (overlapSuperBlock (ePair q).1.2)
          (overlapSuperFamily (ePair q).1.2)).card : ℝ) /
          (2 : ℝ) ^ (overlapSubBlock (ePair q).1.1 ∩ overlapSuperBlock (ePair q).1.2).card =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q.1 := by
      rintro ⟨m, ⟨b, hb⟩⟩
      interval_cases b
      · change ((coreFinset (overlapSubBlock (2 * m)) (overlapSuperBlock m)
            (overlapSuperFamily m)).card : ℝ) /
            (2 : ℝ) ^ (overlapSubBlock (2 * m) ∩ overlapSuperBlock m).card = _
        rw [card_coreFinset_overlap_even m,
          Finset.inter_eq_left.mpr (overlapSubBlock_two_mul_subset m), card_overlapSubBlock,
          show (2 * m) / 2 = m by omega]
        push_cast; rw [one_div_pow, pow_succ']; ring
      · change ((coreFinset (overlapSubBlock (2 * m + 1)) (overlapSuperBlock m)
            (overlapSuperFamily m)).card : ℝ) /
            (2 : ℝ) ^ (overlapSubBlock (2 * m + 1) ∩ overlapSuperBlock m).card = _
        rw [card_coreFinset_overlap_odd m,
          Finset.inter_eq_left.mpr (overlapSubBlock_two_mul_add_one_subset m), card_overlapSubBlock,
          show (2 * m + 1) / 2 = m by omega]
        push_cast; rw [one_div_pow, pow_succ']; ring
    simp_rw [hval]
    have hcongr_two : (fun x : ℕ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x)) =
        fun x : ℕ ↦ (1 / 2 : ℝ) ^ x := by ext x; ring
    have hsum_prod : Summable (fun q : ℕ × Fin 2 ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q.1) := by
      refine (summable_prod_of_nonneg fun q ↦ by positivity).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      simp_rw [tsum_fintype, Fin.sum_univ_two, ← two_mul]
      rwa [hcongr_two]
    rw [hsum_prod.tsum_prod]
    simp_rw [tsum_fintype, Fin.sum_univ_two, ← two_mul]
    rw [hcongr_two, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hcoarse, hdouble, by linarith⟩

/-- Packaged partition counterexample simultaneously witnessing the two-bit failure at `m = 0`,
the per-block failure for every `m : ℕ`, and the global `tsum` failure on genuine partitions and
small block sequences with nonempty nested limsup sets. -/
theorem exists_partition_coreFinset_overlap_counterexample :
    ∃ (I I' : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool))
      (J' : ∀ m, Finset (∀ _ : I' m, Bool)),
      IsPartition I ∧ IsPartition I' ∧ IsSmallBlockSeq I J ∧ IsSmallBlockSeq I' J' ∧
        (limsupBlockSet I J).Nonempty ∧ limsupBlockSet I J ⊆ limsupBlockSet I' J' ∧
        I 0 = {0} ∧ I 1 = {1} ∧ I' 0 = {0, 1} ∧ (J' 0).card = 3 ∧
        ((J' 0).card : ℝ) / (2 : ℝ) ^ (I' 0).card <
          ((coreFinset (I 0) (I' 0) (J' 0)).card : ℝ) / (2 : ℝ) ^ (I 0 ∩ I' 0).card +
            ((coreFinset (I 1) (I' 0) (J' 0)).card : ℝ) / (2 : ℝ) ^ (I 1 ∩ I' 0).card ∧
        (∀ m : ℕ, ((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card <
          ∑' n : {n : ℕ // (I n ∩ I' m).Nonempty},
            ((coreFinset (I n.1) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n.1 ∩ I' m).card) ∧
        (∑' m : ℕ, ((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card) <
          ∑' p : {p : ℕ × ℕ // (I p.1 ∩ I' p.2).Nonempty},
            ((coreFinset (I p.1.1) (I' p.1.2) (J' p.1.2)).card : ℝ) /
              (2 : ℝ) ^ (I p.1.1 ∩ I' p.1.2).card :=
  ⟨overlapSubBlock, overlapSuperBlock, overlapSubFamily, overlapSuperFamily,
    isPartition_overlapSubBlock, isPartition_overlapSuperBlock,
    isSmallBlockSeq_overlapSub, isSmallBlockSeq_overlapSuper,
    limsupBlockSet_overlapSub_nonempty, limsupBlockSet_overlapSub_eq_overlapSuper.subset,
    overlapSubBlock_zero, overlapSubBlock_one, overlapSuperBlock_zero,
    by simp [card_overlapSuperFamily], coreFinset_overlap_zero_sum_gt,
    coreFinset_overlap_slice_gt, tsum_coreFinset_overlap_gt.2.2⟩

/-- Sharp repaired core-density theorem: for any pairwise disjoint coordinate blocks `I` and any
small block sequence `(I', J')`, the slice core-density sum is eventually bounded by
`2 * ((J' m).card : ℝ) / 2 ^ (I' m).card`, and the double family over all nonempty intersections
`I n ∩ I' m` is summable. -/
theorem eventually_tsum_coreFinset_le_two_mul_and_summable
    {I I' : ℕ → Finset ℕ} {J' : ∀ m, Finset (∀ _ : I' m, Bool)}
    (hdisj : Pairwise (Disjoint on I)) (hIJ' : IsSmallBlockSeq I' J') :
    (∀ᶠ m in atTop,
      (∑' n : {n : ℕ // (I n ∩ I' m).Nonempty},
        ((coreFinset (I n.1) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n.1 ∩ I' m).card) ≤
        2 * (((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card)) ∧
    Summable (fun p : {p : ℕ × ℕ // (I p.1 ∩ I' p.2).Nonempty} ↦
      ((coreFinset (I p.1.1) (I' p.1.2) (J' p.1.2)).card : ℝ) /
        (2 : ℝ) ^ (I p.1.1 ∩ I' p.1.2).card) := by
  classical
  have hfin : ∀ m, {n : ℕ | (I n ∩ I' m).Nonempty}.Finite := fun m ↦ by
    let f : {n : ℕ | (I n ∩ I' m).Nonempty} → I' m := fun n ↦
      ⟨n.2.choose, (Finset.mem_inter.mp n.2.choose_spec).2⟩
    have hf : Function.Injective f := fun n₁ n₂ heq ↦ Subtype.ext <| by
      by_contra hne
      have h₁ : n₁.2.choose ∈ I n₁.1 := (Finset.mem_inter.mp n₁.2.choose_spec).1
      have h₂ : n₂.2.choose ∈ I n₂.1 := (Finset.mem_inter.mp n₂.2.choose_spec).1
      have hval : n₁.2.choose = n₂.2.choose := congr_arg Subtype.val heq
      exact Finset.disjoint_left.mp (hdisj hne) h₁ (hval ▸ h₂)
    have : Finite {n : ℕ | (I n ∩ I' m).Nonempty} := Finite.of_injective f hf
    exact Set.toFinite _
  let Nm : ℕ → Finset ℕ := fun m ↦ (hfin m).toFinset
  have htsum_eq : ∀ m,
      (∑' n : {n : ℕ // (I n ∩ I' m).Nonempty},
        ((coreFinset (I n.1) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n.1 ∩ I' m).card) =
        ∑ n ∈ Nm m, ((coreFinset (I n) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n ∩ I' m).card := by
    intro m
    let g : ℕ → ℝ := fun n ↦
      ((coreFinset (I n) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n ∩ I' m).card
    let e : {n : ℕ // (I n ∩ I' m).Nonempty} ≃ ↥(Nm m) :=
      Equiv.subtypeEquivRight fun n ↦ ((hfin m).mem_toFinset).symm
    change (∑' n : {n : ℕ // (I n ∩ I' m).Nonempty}, g n.1) = ∑ n ∈ Nm m, g n
    rw [← e.symm.tsum_eq]
    exact Finset.tsum_subtype (Nm m) g
  obtain ⟨M₀, hM₀⟩ :=
    Metric.tendsto_atTop.mp hIJ'.summable.tendsto_atTop_zero (1 / 2) (by norm_num)
  have hev : ∀ m ≥ M₀,
      ∑ n ∈ Nm m, ((coreFinset (I n) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n ∩ I' m).card ≤
        2 * (((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card) := fun m hm ↦ by
    have hd := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact sum_card_coreFinset_div_le_two_mul (Nm m) (I' m) (J' m)
      (fun _ _ _ _ hab ↦ hdisj hab) (le_of_lt hd)
  refine ⟨Filter.eventually_atTop.mpr ⟨M₀, fun m hm ↦ (htsum_eq m).le.trans (hev m hm)⟩, ?_⟩
  let C₀ : ℝ := ∑ m ∈ Finset.range M₀,
    ∑ n ∈ Nm m, ((coreFinset (I n) (I' m) (J' m)).card : ℝ) / (2 : ℝ) ^ (I n ∩ I' m).card
  refine summable_of_sum_le (fun _ ↦ by positivity)
    (c := C₀ + 2 * ∑' m, ((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card) fun F ↦ ?_
  let Mmax : ℕ := F.sup (fun p ↦ p.1.2) + 1
  let Sig : Finset (Σ _ : ℕ, ℕ) := (Finset.range Mmax).sigma Nm
  have hle_sig : ∑ p ∈ F,
      ((coreFinset (I p.1.1) (I' p.1.2) (J' p.1.2)).card : ℝ) / (2 : ℝ) ^ (I p.1.1 ∩ I' p.1.2).card
      ≤ ∑ s ∈ Sig,
          ((coreFinset (I s.2) (I' s.1) (J' s.1)).card : ℝ) / (2 : ℝ) ^ (I s.2 ∩ I' s.1).card := by
    have himg : ∑ p ∈ F,
        ((coreFinset (I p.1.1) (I' p.1.2) (J' p.1.2)).card : ℝ) /
          (2 : ℝ) ^ (I p.1.1 ∩ I' p.1.2).card =
        ∑ s ∈ F.image (fun p ↦ (⟨p.1.2, p.1.1⟩ : Σ _ : ℕ, ℕ)),
          ((coreFinset (I s.2) (I' s.1) (J' s.1)).card : ℝ) /
            (2 : ℝ) ^ (I s.2 ∩ I' s.1).card := by
      symm
      refine Finset.sum_image fun p₁ _ p₂ _ heq ↦ ?_
      injection heq with h2 h1
      exact Subtype.ext (Prod.ext h1 h2)
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun _ _ _ ↦ by positivity
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun q ↦ q.1.2) hp)),
      (hfin p.1.2).mem_toFinset.mpr p.2⟩
  rw [Finset.sum_sigma (Finset.range Mmax) Nm] at hle_sig
  have hsub_u : Finset.range Mmax ⊆
      Finset.range M₀ ∪ (Finset.range Mmax).filter (M₀ ≤ ·) := fun m hm ↦
    if h : m < M₀ then Finset.mem_union_left _ (Finset.mem_range.mpr h)
    else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, Nat.le_of_not_lt h⟩)
  have hdisj_u : Disjoint (Finset.range M₀) ((Finset.range Mmax).filter (M₀ ≤ ·)) :=
    Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
      have := Finset.mem_range.mp hm₁; have := (Finset.mem_filter.mp hm₂).2; omega
  calc ∑ p ∈ F, ((coreFinset (I p.1.1) (I' p.1.2) (J' p.1.2)).card : ℝ) /
          (2 : ℝ) ^ (I p.1.1 ∩ I' p.1.2).card
      ≤ ∑ m ∈ Finset.range M₀ ∪ (Finset.range Mmax).filter (M₀ ≤ ·),
          ∑ n ∈ Nm m, ((coreFinset (I n) (I' m) (J' m)).card : ℝ) /
            (2 : ℝ) ^ (I n ∩ I' m).card :=
        hle_sig.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = C₀ + ∑ m ∈ (Finset.range Mmax).filter (M₀ ≤ ·),
          ∑ n ∈ Nm m, ((coreFinset (I n) (I' m) (J' m)).card : ℝ) /
            (2 : ℝ) ^ (I n ∩ I' m).card := Finset.sum_union hdisj_u
    _ ≤ C₀ + ∑ m ∈ (Finset.range Mmax).filter (M₀ ≤ ·),
          2 * (((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card) := by
        gcongr with m hm; exact hev m (Finset.mem_filter.mp hm).2
    _ ≤ C₀ + 2 * ∑' m, ((J' m).card : ℝ) / (2 : ℝ) ^ (I' m).card := by
        rw [← Finset.mul_sum]
        have hts := hIJ'.summable.sum_le_tsum
          ((Finset.range Mmax).filter (M₀ ≤ ·)) fun _ _ ↦ by positivity
        linarith

/-! ### Discrepancy 2: pronic and square interval intersection cardinalities -/

/-- For every `n : ℕ`, the intersection of `[n(n+1), (n+1)(n+2))` and `[n^2, (n+1)^2)` equals
`[n(n+1), (n+1)^2)` and has cardinality `n + 1`. -/
theorem card_Ico_pronic_inter_sq (n : ℕ) :
    (Finset.Ico (n * (n + 1)) ((n + 1) * (n + 2)) ∩
      Finset.Ico (n ^ 2) ((n + 1) ^ 2)).card = n + 1 := by
  rw [Finset.Ico_inter_Ico, max_eq_left (by nlinarith), min_eq_right (by nlinarith), Nat.card_Ico]
  have : (n + 1) ^ 2 = n * (n + 1) + (n + 1) := by ring
  omega

/-- Disproof of the equality `|I^0_n ∩ I^1_n| = n`: for every `n : ℕ` (and in particular every
`n > 1`), the intersection cardinality is `n + 1 ≠ n`. -/
theorem card_Ico_pronic_inter_sq_ne (n : ℕ) :
    (Finset.Ico (n * (n + 1)) ((n + 1) * (n + 2)) ∩
      Finset.Ico (n ^ 2) ((n + 1) ^ 2)).card ≠ n := by
  rw [card_Ico_pronic_inter_sq]; omega

/-- For every `n ≥ 1`, the intersection `[n^2, (n+1)^2) ∩ [(n-1)n, n(n+1))` has cardinality `n`. -/
theorem card_Ico_sq_inter_pred_pronic {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Ico (n ^ 2) ((n + 1) ^ 2) ∩ Finset.Ico ((n - 1) * n) (n * (n + 1))).card = n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Finset.Ico_inter_Ico, max_eq_left (by nlinarith), min_eq_right (by nlinarith),
      Nat.card_Ico]
    have : (k + 1) * (k + 1 + 1) = (k + 1) ^ 2 + (k + 1) := by ring
    omega

/-- For every `n : ℕ`, the upper half `[n(n+1), (n+1)(n+2)) ∩ [(n+1)^2, (n+2)^2)` also has
cardinality `n + 1`. -/
theorem card_Ico_pronic_inter_succ_sq (n : ℕ) :
    (Finset.Ico (n * (n + 1)) ((n + 1) * (n + 2)) ∩
      Finset.Ico ((n + 1) ^ 2) ((n + 2) ^ 2)).card = n + 1 := by
  rw [Finset.Ico_inter_Ico, max_eq_right (by nlinarith), min_eq_left (by nlinarith), Nat.card_Ico]
  have : (n + 1) * (n + 2) = (n + 1) ^ 2 + (n + 1) := by ring
  omega

/-! ### Discrepancy 3: disjointness of $I^1_m$ and $I^0_{m+1}$ vs. upward chain exhaustiveness -/

/-- For every `m : ℕ`, the square interval `[m^2, (m+1)^2)` and the shifted pronic interval
`[(m+1)(m+2), (m+2)(m+3))` are completely disjoint. -/
theorem disjoint_Ico_sq_succ_pronic (m : ℕ) :
    Disjoint (Finset.Ico (m ^ 2) ((m + 1) ^ 2))
      (Finset.Ico ((m + 1) * (m + 2)) ((m + 2) * (m + 3))) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [Finset.mem_Ico] at hx₁ hx₂
  nlinarith

/-- Counterexample to the direct index jump from `I^1_m` to `I^0_{m+1}`: setting
`B := Finset.Ico (m ^ 2) ((m + 1) ^ 2)` gives `|B ∩ I^1_m| = |I^1_m| > 3 |I^1_m| / 4`, yet
`|B ∩ I^0_{m+1}| = 0` (violating both `> |I^0_{m+1}| / 4` and `> |I^1_{m+1}| / 4`), while
`|B ∩ I^0_m| = m + 1 > |I^0_m| / 4`. -/
theorem sq_block_inter_succ_pronic_counterexample (m : ℕ) :
    let I0 : ℕ → Finset ℕ := fun k ↦ Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2))
    let I1 : ℕ → Finset ℕ := fun k ↦ Finset.Ico (k ^ 2) ((k + 1) ^ 2)
    let B : Finset ℕ := I1 m
    3 * ((I1 m).card : ℝ) / 4 < ((B ∩ I1 m).card : ℝ) ∧
      (B ∩ I0 (m + 1)).card = 0 ∧
      ¬ (((I0 (m + 1)).card : ℝ) / 4 < ((B ∩ I0 (m + 1)).card : ℝ)) ∧
      ¬ (((I1 (m + 1)).card : ℝ) / 4 < ((B ∩ I0 (m + 1)).card : ℝ)) ∧
      (B ∩ I0 m).card = m + 1 ∧
      ((I0 m).card : ℝ) / 4 < ((B ∩ I0 m).card : ℝ) := by
  intro I0 I1 B
  have hI1 : (I1 m).card = 2 * m + 1 := by
    simp only [I1, Nat.card_Ico]; have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    omega
  have hI0 : (I0 m).card = 2 * m + 2 := card_overlapSuperBlock m
  have hdisj : B ∩ I0 (m + 1) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (disjoint_Ico_sq_succ_pronic m)
  have hinter0 : (B ∩ I0 m).card = m + 1 := by
    simpa [B, I0, I1, Finset.inter_comm] using card_Ico_pronic_inter_sq m
  refine ⟨?_, by simp [hdisj], ?_, ?_, hinter0, ?_⟩
  · rw [Finset.inter_self, hI1]; push_cast; linarith
  · rw [hdisj, Finset.card_empty]; push_cast
    linarith [show (0 : ℝ) ≤ (I0 (m + 1)).card by positivity]
  · rw [hdisj, Finset.card_empty]; push_cast
    linarith [show (0 : ℝ) ≤ (I1 (m + 1)).card by positivity]
  · rw [hI0, hinter0]; push_cast; linarith

private def altChainBlock (r : ℕ) : Finset ℕ :=
  if r % 2 = 0 then Finset.Ico ((r / 2) ^ 2) ((r / 2 + 1) ^ 2)
  else Finset.Ico ((r / 2) * (r / 2 + 1)) ((r / 2 + 1) * (r / 2 + 2))

private lemma altChainBlock_step_gt_one_fourth {S : Finset ℕ} {r : ℕ}
    (hgt : 3 * (altChainBlock r).card < 4 * (S ∩ altChainBlock r).card) :
    (altChainBlock (r + 1)).card < 4 * (S ∩ altChainBlock (r + 1)).card := by
  have hsdiff_bound : ∀ A B : Finset ℕ, (S ∩ A).card ≤ (S ∩ B).card + (A \ B).card := fun A B ↦
    calc (S ∩ A).card ≤ (S ∩ B ∪ (A \ B)).card := Finset.card_le_card fun x hx ↦ by
            rw [Finset.mem_inter] at hx
            by_cases hxB : x ∈ B
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, hxB⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.2, hxB⟩)
      _ ≤ (S ∩ B).card + (A \ B).card := Finset.card_union_le _ _
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
    have hA : altChainBlock (2 * k) = Finset.Ico (k ^ 2) ((k + 1) ^ 2) := by
      simp [altChainBlock, show (2 * k) / 2 = k by omega]
    have hB : altChainBlock (2 * k + 1) = Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2)) := by
      simp [altChainBlock, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    have hcA : (altChainBlock (2 * k)).card = 2 * k + 1 := by
      rw [hA, Nat.card_Ico]; have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      omega
    have hcB : (altChainBlock (2 * k + 1)).card = 2 * k + 2 := by
      rw [hB]; exact card_overlapSuperBlock k
    have hsdiff : altChainBlock (2 * k) \ altChainBlock (2 * k + 1) =
        Finset.Ico (k ^ 2) (k * (k + 1)) := by
      ext x; simp only [hA, hB, Finset.mem_sdiff, Finset.mem_Ico]; constructor <;> intro hx
      · exact ⟨hx.1.1, lt_of_not_ge fun hge ↦ hx.2 ⟨hge, by nlinarith⟩⟩
      · exact ⟨⟨hx.1, by nlinarith⟩, fun h ↦ by omega⟩
    have hcs : (altChainBlock (2 * k) \ altChainBlock (2 * k + 1)).card = k := by
      rw [hsdiff, Nat.card_Ico]; have : k * (k + 1) = k ^ 2 + k := by ring
      omega
    have hle := hsdiff_bound (altChainBlock (2 * k)) (altChainBlock (2 * k + 1))
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    have hA : altChainBlock (2 * k + 1) = Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2)) := by
      simp [altChainBlock, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    have hB : altChainBlock (2 * k + 1 + 1) = Finset.Ico ((k + 1) ^ 2) ((k + 2) ^ 2) := by
      simp [altChainBlock, show (2 * k + 1 + 1) % 2 = 0 by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    have hcA : (altChainBlock (2 * k + 1)).card = 2 * k + 2 := by
      rw [hA]; exact card_overlapSuperBlock k
    have hcB : (altChainBlock (2 * k + 1 + 1)).card = 2 * k + 3 := by
      rw [hB, Nat.card_Ico]; have : (k + 2) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
      omega
    have hsdiff : altChainBlock (2 * k + 1) \ altChainBlock (2 * k + 1 + 1) =
        Finset.Ico (k * (k + 1)) ((k + 1) ^ 2) := by
      ext x; simp only [hA, hB, Finset.mem_sdiff, Finset.mem_Ico]; constructor <;> intro hx
      · exact ⟨hx.1.1, lt_of_not_ge fun hge ↦ hx.2 ⟨hge, by nlinarith⟩⟩
      · exact ⟨⟨hx.1, by nlinarith⟩, fun h ↦ by omega⟩
    have hcs : (altChainBlock (2 * k + 1) \ altChainBlock (2 * k + 1 + 1)).card = k + 1 := by
      rw [hsdiff, Nat.card_Ico]; have : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
      omega
    have hle := hsdiff_bound (altChainBlock (2 * k + 1)) (altChainBlock (2 * k + 1 + 1))
    omega

/-- Sharp repaired upward exhaustiveness theorem: for any finite set `S : Finset ℕ`, if `S` covers
strictly more than `3 / 4` of either `[m(m+1), (m+1)(m+2))` or `[m^2, (m+1)^2)`, then walking up
the interleaved chain `I^1_k → I^0_k → I^1_{k+1} → ⋯` reaches an index `k ≥ m` where `S` meets
either `I^0_k` or `I^1_k` in `[1 / 4, 3 / 4]` of its cardinality. -/
theorem exists_balanced_inter_of_gt_three_fourths {S : Finset ℕ} {m : ℕ}
    (hgt :
      3 * ((Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).card : ℝ) / 4 <
        ((S ∩ Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).card : ℝ) ∨
      3 * ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ) / 4 <
        ((S ∩ Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ)) :
    ∃ k ≥ m,
      (((Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2))).card : ℝ) / 4 ≤
          ((S ∩ Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2))).card : ℝ) ∧
        ((S ∩ Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2))).card : ℝ) ≤
          3 * ((Finset.Ico (k * (k + 1)) ((k + 1) * (k + 2))).card : ℝ) / 4) ∨
      (((Finset.Ico (k ^ 2) ((k + 1) ^ 2)).card : ℝ) / 4 ≤
          ((S ∩ Finset.Ico (k ^ 2) ((k + 1) ^ 2)).card : ℝ) ∧
        ((S ∩ Finset.Ico (k ^ 2) ((k + 1) ^ 2)).card : ℝ) ≤
          3 * ((Finset.Ico (k ^ 2) ((k + 1) ^ 2)).card : ℝ) / 4) := by
  obtain ⟨r₀, hr₀_ge, hr₀_gt⟩ :
      ∃ r₀ ≥ 2 * m, 3 * (altChainBlock r₀).card < 4 * (S ∩ altChainBlock r₀).card := by
    rcases hgt with h0 | h1
    · refine ⟨2 * m + 1, by omega, ?_⟩
      have hA : altChainBlock (2 * m + 1) = Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2)) := by
        simp [altChainBlock, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
      rw [hA]
      have : (3 : ℝ) * (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).card <
          4 * (S ∩ Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).card := by linarith
      exact_mod_cast this
    · refine ⟨2 * m, le_rfl, ?_⟩
      have hA : altChainBlock (2 * m) = Finset.Ico (m ^ 2) ((m + 1) ^ 2) := by
        simp [altChainBlock, show (2 * m) / 2 = m by omega]
      rw [hA]
      have : (3 : ℝ) * (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card <
          4 * (S ∩ Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card := by linarith
      exact_mod_cast this
  let R := max (r₀ + 1) (2 * (S.sup id + 1))
  have hR_zero : (S ∩ altChainBlock R).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    have hx_le : x ≤ S.sup id := Finset.le_sup (f := id) hx.1
    have hR2 : S.sup id + 1 ≤ R / 2 := by omega
    by_cases hmod : R % 2 = 0
    · simp only [altChainBlock, hmod, ↓reduceIte, Finset.mem_Ico] at hx
      nlinarith
    · simp only [altChainBlock, hmod, ↓reduceIte, Finset.mem_Ico] at hx
      nlinarith
  have hwalk : ∀ d r, R - r ≤ d → r ≤ R →
      (altChainBlock r).card ≤ 4 * (S ∩ altChainBlock r).card →
      ∃ t ≥ r, (altChainBlock t).card ≤ 4 * (S ∩ altChainBlock t).card ∧
        4 * (S ∩ altChainBlock t).card ≤ 3 * (altChainBlock t).card := by
    intro d
    induction d with
    | zero =>
      intro r hd hr hlow
      have hreq : r = R := by omega
      subst hreq
      refine ⟨R, le_rfl, hlow, by omega⟩
    | succ d ih =>
      intro r hd hr hlow
      by_cases hup : 4 * (S ∩ altChainBlock r).card ≤ 3 * (altChainBlock r).card
      · exact ⟨r, le_rfl, hlow, hup⟩
      · push Not at hup
        have hlt_R : r < R := by
          by_contra hge
          have hreq : r = R := by omega
          subst hreq; rw [hR_zero] at hup; omega
        have hnext := le_of_lt (altChainBlock_step_gt_one_fourth hup)
        obtain ⟨t, ht_ge, ht_lo, ht_hi⟩ := ih (r + 1) (by omega) (by omega) hnext
        exact ⟨t, by omega, ht_lo, ht_hi⟩
  obtain ⟨t, ht_ge, ht_lo, ht_hi⟩ :=
    hwalk (R - r₀) r₀ le_rfl (by omega) (by omega)
  refine ⟨t / 2, by omega, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · right
    have hA : altChainBlock t = Finset.Ico ((t / 2) ^ 2) ((t / 2 + 1) ^ 2) := by
      simp [altChainBlock, ht]
    rw [hA] at ht_lo ht_hi
    have h1 : ((Finset.Ico ((t / 2) ^ 2) ((t / 2 + 1) ^ 2)).card : ℝ) ≤
        4 * ((S ∩ Finset.Ico ((t / 2) ^ 2) ((t / 2 + 1) ^ 2)).card : ℝ) := by exact_mod_cast ht_lo
    have h2 : 4 * ((S ∩ Finset.Ico ((t / 2) ^ 2) ((t / 2 + 1) ^ 2)).card : ℝ) ≤
        3 * ((Finset.Ico ((t / 2) ^ 2) ((t / 2 + 1) ^ 2)).card : ℝ) := by exact_mod_cast ht_hi
    exact ⟨by linarith, by linarith⟩
  · left
    have hA : altChainBlock t = Finset.Ico ((t / 2) * (t / 2 + 1)) ((t / 2 + 1) * (t / 2 + 2)) := by
      simp [altChainBlock, ht]
    rw [hA] at ht_lo ht_hi
    have h1 : ((Finset.Ico ((t / 2) * (t / 2 + 1)) ((t / 2 + 1) * (t / 2 + 2))).card : ℝ) ≤
        4 * ((S ∩ Finset.Ico ((t / 2) * (t / 2 + 1)) ((t / 2 + 1) * (t / 2 + 2))).card : ℝ) := by
      exact_mod_cast ht_lo
    have h2 : 4 * ((S ∩ Finset.Ico ((t / 2) * (t / 2 + 1)) ((t / 2 + 1) * (t / 2 + 2))).card : ℝ) ≤
        3 * ((Finset.Ico ((t / 2) * (t / 2 + 1)) ((t / 2 + 1) * (t / 2 + 2))).card : ℝ) := by
      exact_mod_cast ht_hi
    exact ⟨by linarith, by linarith⟩

/-! ### Discrepancy 4: `[1/4, 3/4]` coarsening failure vs. `[1/5, 4/5]` universal coarsening -/

/-- Strictly increasing cut sequence whose positive cut points place every parity-scaled pronic or
square interval strictly outside the `[1 / 4, 3 / 4]` split window. -/
@[expose] def badCutSeq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else 2 * (2 * 10 ^ n * (2 * 10 ^ n + 1) + 3 * 10 ^ n + 1) + 1

lemma badCutSeq_def (n : ℕ) :
    badCutSeq n =
      if n = 0 then 0
      else 2 * (2 * 10 ^ n * (2 * 10 ^ n + 1) + 3 * 10 ^ n + 1) + 1 := rfl

@[simp]
theorem badCutSeq_zero : badCutSeq 0 = 0 := rfl

private lemma badCutSeq_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    badCutSeq n = 2 * (2 * 10 ^ n * (2 * 10 ^ n + 1) + 3 * 10 ^ n + 1) + 1 := by
  simp [badCutSeq, hn]

/-- The sequence `badCutSeq` is strictly increasing. -/
theorem strictMono_badCutSeq : StrictMono badCutSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; decide
  · change badCutSeq n < badCutSeq (n + 1)
    rw [badCutSeq_of_ne_zero hn, badCutSeq_of_ne_zero (Nat.succ_ne_zero n)]
    let a := 10 ^ n
    let b := 10 ^ (n + 1)
    have ha : 1 ≤ a := Nat.one_le_pow n 10 (by omega)
    have hab : a < b := by dsimp [a, b]; rw [pow_succ]; omega
    change 2 * (2 * a * (2 * a + 1) + 3 * a + 1) + 1 <
      2 * (2 * b * (2 * b + 1) + 3 * b + 1) + 1
    nlinarith

private lemma card_prefix_even_pronic (q m : ℕ) :
    (Finset.Ico 0 q ∩ (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)).card =
      min ((q + 1) / 2) ((m + 1) * (m + 2)) - m * (m + 1) := by
  have heq :
      Finset.Ico 0 q ∩ (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·) =
        (Finset.Ico (m * (m + 1)) (min ((q + 1) / 2) ((m + 1) * (m + 2)))).image (2 * ·) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Ico, zero_le, true_and, Finset.mem_image, lt_inf_iff]
    constructor
    · rintro ⟨hxq, k, ⟨hk₁, hk₂⟩, rfl⟩
      exact ⟨k, ⟨hk₁, by omega, hk₂⟩, rfl⟩
    · rintro ⟨k, ⟨hk₁, hkq, hk₂⟩, rfl⟩
      exact ⟨by omega, k, ⟨hk₁, hk₂⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]

private lemma card_prefix_odd_sq (q m : ℕ) :
    (Finset.Ico 0 q ∩ (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1)).card =
      min (q / 2) ((m + 1) ^ 2) - m ^ 2 := by
  have heq :
      Finset.Ico 0 q ∩ (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1) =
        (Finset.Ico (m ^ 2) (min (q / 2) ((m + 1) ^ 2))).image (fun k ↦ 2 * k + 1) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Ico, zero_le, true_and, Finset.mem_image, lt_inf_iff]
    constructor
    · rintro ⟨hxq, k, ⟨hk₁, hk₂⟩, rfl⟩
      exact ⟨k, ⟨hk₁, by omega, hk₂⟩, rfl⟩
    · rintro ⟨k, ⟨hk₁, hkq, hk₂⟩, rfl⟩
      exact ⟨by omega, k, ⟨hk₁, hk₂⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]

private lemma card_even_pronic (m : ℕ) :
    ((Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)).card = 2 * m + 2 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  exact card_overlapSuperBlock m

private lemma card_odd_sq (m : ℕ) :
    ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1)).card = 2 * m + 1 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]
  have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
  omega

private lemma badCutSeq_prefix_not_balanced {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (let S0 := (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)
     ¬ ((S0.card : ℝ) / 4 ≤ ((Finset.Ico 0 (badCutSeq n) ∩ S0).card : ℝ) ∧
        ((Finset.Ico 0 (badCutSeq n) ∩ S0).card : ℝ) ≤ 3 * (S0.card : ℝ) / 4)) ∧
    (let S1 := (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1)
     ¬ ((S1.card : ℝ) / 4 ≤ ((Finset.Ico 0 (badCutSeq n) ∩ S1).card : ℝ) ∧
        ((Finset.Ico 0 (badCutSeq n) ∩ S1).card : ℝ) ≤ 3 * (S1.card : ℝ) / 4)) := by
  let P := 10 ^ n
  have hP : 10 ≤ P := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) hn
  let M := 2 * P
  let Q := M * (M + 1) + 3 * P + 1
  have hbad : badCutSeq n = 2 * Q + 1 := badCutSeq_of_ne_zero (by omega)
  constructor
  · dsimp only
    rintro ⟨hlo, hhi⟩
    have hcS : ((Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)).card = 2 * m + 2 :=
      card_even_pronic m
    have hcI : (Finset.Ico 0 (badCutSeq n) ∩
        (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)).card =
        min (Q + 1) ((m + 1) * (m + 2)) - m * (m + 1) := by
      rw [hbad, card_prefix_even_pronic, show (2 * Q + 1 + 1) / 2 = Q + 1 by omega]
    rw [hcS, hcI] at hlo hhi
    rcases lt_trichotomy m M with hlt | rfl | hgt
    · have hle_m : (m + 1) * (m + 2) ≤ Q + 1 := by
        have : m + 1 ≤ M := by omega
        dsimp [Q, M] at *; nlinarith
      have hval : min (Q + 1) ((m + 1) * (m + 2)) - m * (m + 1) = 2 * m + 2 := by
        rw [min_eq_right hle_m]
        have : (m + 1) * (m + 2) = m * (m + 1) + (2 * m + 2) := by ring
        omega
      rw [hval] at hhi; push_cast at hhi; linarith
    · have hlt_Q : Q + 1 ≤ (M + 1) * (M + 2) := by dsimp [Q, M]; nlinarith
      have hval : min (Q + 1) ((M + 1) * (M + 2)) - M * (M + 1) = 3 * P + 2 := by
        rw [min_eq_left hlt_Q]; dsimp [Q]; omega
      rw [hval] at hhi
      have hM : 2 * M + 2 = 4 * P + 2 := by dsimp [M]; ring
      rw [hM] at hhi; push_cast at hhi; linarith
    · have hge_m : Q + 1 ≤ m * (m + 1) := by
        have : M + 1 ≤ m := by omega
        dsimp [Q, M] at *; nlinarith
      have hval : min (Q + 1) ((m + 1) * (m + 2)) - m * (m + 1) = 0 := by
        have : min (Q + 1) ((m + 1) * (m + 2)) ≤ Q + 1 := min_le_left _ _
        omega
      rw [hval] at hlo; push_cast at hlo
      linarith [Nat.cast_nonneg (α := ℝ) m]
  · dsimp only
    rintro ⟨hlo, hhi⟩
    have hcS : ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1)).card = 2 * m + 1 :=
      card_odd_sq m
    have hcI : (Finset.Ico 0 (badCutSeq n) ∩
        (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1)).card =
        min Q ((m + 1) ^ 2) - m ^ 2 := by
      rw [hbad, card_prefix_odd_sq, show (2 * Q + 1) / 2 = Q by omega]
    rw [hcS, hcI] at hlo hhi
    rcases lt_trichotomy m (M + 1) with hlt | rfl | hgt
    · have hle_m : (m + 1) ^ 2 ≤ Q := by
        have : m + 1 ≤ M + 1 := by omega
        dsimp [Q, M] at *; nlinarith
      have hval : min Q ((m + 1) ^ 2) - m ^ 2 = 2 * m + 1 := by
        rw [min_eq_right hle_m]; have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        omega
      rw [hval] at hhi; push_cast at hhi; linarith
    · have hlt_Q : Q ≤ (M + 2) ^ 2 := by dsimp [Q, M]; nlinarith
      have hval : min Q ((M + 1 + 1) ^ 2) - (M + 1) ^ 2 = P := by
        rw [show M + 1 + 1 = M + 2 by omega, min_eq_left hlt_Q]
        have : Q = (M + 1) ^ 2 + P := by dsimp [Q, M]; ring
        omega
      rw [hval] at hlo
      have hM : 2 * (M + 1) + 1 = 4 * P + 3 := by dsimp [M]; ring
      rw [hM] at hlo; push_cast at hlo; linarith
    · have hge_m : Q ≤ m ^ 2 := by
        have : M + 2 ≤ m := by omega
        dsimp [Q, M] at *; nlinarith
      have hval : min Q ((m + 1) ^ 2) - m ^ 2 = 0 := by
        have : min Q ((m + 1) ^ 2) ≤ Q := min_le_left _ _
        omega
      rw [hval] at hlo; push_cast at hlo
      linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Universal coarsening counterexample at ratio `[1 / 4, 3 / 4]`: for every strictly increasing
index sequence `d : ℕ → ℕ` forming coarsened intervals
`I' s = [badCutSeq (d s), badCutSeq (d (s + 1)))`, no index `s : ℕ` and no `m : ℕ` place either
`\bar{I}^0_m` or `\bar{I}^1_m` inside `I' s ∪ I' (s + 1)` with `|I' s ∩ \bar{I}^i_m|` in
`[1 / 4, 3 / 4]` of `|\bar{I}^i_m|`. -/
theorem not_exists_coarsening_one_fourth_three_fourths {d : ℕ → ℕ} (hd : StrictMono d) :
    let I' : ℕ → Finset ℕ := fun r ↦ Finset.Ico (badCutSeq (d r)) (badCutSeq (d (r + 1)))
    ¬ ∃ (s m : ℕ),
      (let S0 := (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)
       S0 ⊆ I' s ∪ I' (s + 1) ∧
         (S0.card : ℝ) / 4 ≤ ((I' s ∩ S0).card : ℝ) ∧
         ((I' s ∩ S0).card : ℝ) ≤ 3 * (S0.card : ℝ) / 4) ∨
      (let S1 := (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun k ↦ 2 * k + 1)
       S1 ⊆ I' s ∪ I' (s + 1) ∧
         (S1.card : ℝ) / 4 ≤ ((I' s ∩ S1).card : ℝ) ∧
         ((I' s ∩ S1).card : ℝ) ≤ 3 * (S1.card : ℝ) / 4) := by
  intro I' ⟨s, m, hcase⟩
  have hds : s + 1 ≤ d (s + 1) := hd.id_le (s + 1)
  have hd1 : 1 ≤ d (s + 1) := by omega
  have hunion : I' s ∪ I' (s + 1) = Finset.Ico (badCutSeq (d s)) (badCutSeq (d (s + 2))) :=
    Finset.Ico_union_Ico_eq_Ico
      (strictMono_badCutSeq.monotone (hd.monotone (Nat.le_succ s)))
      (strictMono_badCutSeq.monotone (hd.monotone (Nat.le_succ (s + 1))))
  have hinter_eq : ∀ S : Finset ℕ, S ⊆ I' s ∪ I' (s + 1) →
      I' s ∩ S = Finset.Ico 0 (badCutSeq (d (s + 1))) ∩ S := fun S hS ↦ by
    rw [hunion] at hS
    ext x
    simp only [I', Finset.mem_inter, Finset.mem_Ico, zero_le, true_and]
    exact ⟨fun ⟨⟨_, hlt⟩, hx⟩ ↦ ⟨hlt, hx⟩,
      fun ⟨hlt, hx⟩ ↦ ⟨⟨(Finset.mem_Ico.mp (hS hx)).1, hlt⟩, hx⟩⟩
  have hnot := badCutSeq_prefix_not_balanced hd1 m
  rcases hcase with ⟨hsub0, hlo0, hhi0⟩ | ⟨hsub1, hlo1, hhi1⟩
  · rw [hinter_eq _ hsub0] at hlo0 hhi0
    exact hnot.1 ⟨hlo0, hhi0⟩
  · rw [hinter_eq _ hsub1] at hlo1 hhi1
    exact hnot.2 ⟨hlo1, hhi1⟩

private lemma exists_prefix_one_fifth_four_fifths {B : ℕ} (hB : 50 ≤ B) :
    ∃ m : ℕ, Nat.sqrt (B / 2) - 1 ≤ m ∧ m ≤ Nat.sqrt (B / 2) ∧
      ((let S0 := (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)
        S0.card ≤ 5 * (Finset.Ico 0 B ∩ S0).card ∧
          5 * (Finset.Ico 0 B ∩ S0).card ≤ 4 * S0.card) ∨
       (let S1 := (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun j ↦ 2 * j + 1)
        S1.card ≤ 5 * (Finset.Ico 0 B ∩ S1).card ∧
          5 * (Finset.Ico 0 B ∩ S1).card ≤ 4 * S1.card)) := by
  set q := B / 2
  set k := Nat.sqrt q
  have hk5 : 5 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hkq_lo : k ^ 2 ≤ q := by rw [sq]; exact Nat.sqrt_le q
  have hkq_hi : q < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt' q
  have hodd_q : ∀ m, (Finset.Ico 0 B ∩
      (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun j ↦ 2 * j + 1)).card =
      min q ((m + 1) ^ 2) - m ^ 2 := card_prefix_odd_sq B
  by_cases hmid : q ≤ k * (k + 1)
  · set r := q - k ^ 2
    have hr : q = k ^ 2 + r := by omega
    have hr_le : r ≤ k := by nlinarith
    by_cases hr5 : 2 * k + 1 ≤ 5 * r
    · refine ⟨k, by omega, le_rfl, Or.inr ?_⟩
      dsimp only
      rw [card_odd_sq k, hodd_q k, min_eq_left (le_of_lt hkq_hi)]
      omega
    · refine ⟨k - 1, le_rfl, by omega, Or.inl ?_⟩
      dsimp only
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hkj : k - 1 = j := by omega
      have hqj : q = j * (j + 1) + (j + 1 + r) := by
        rw [hr, hj]; ring
      rw [hkj, card_even_pronic j, card_prefix_even_pronic B j]
      have hB2 : (B + 1) / 2 = q ∨ (B + 1) / 2 = q + 1 := by omega
      rcases hB2 with hBq | hBq
      · rw [hBq, min_eq_left (by nlinarith)]
        have hsub : q - j * (j + 1) = j + 1 + r := by omega
        rw [hsub]; omega
      · rw [hBq, min_eq_left (by nlinarith)]
        have hsub : q + 1 - j * (j + 1) = j + 2 + r := by omega
        rw [hsub]; omega
  · set s := q - k * (k + 1)
    have hs : q = k * (k + 1) + s := by omega
    have hs_pos : 1 ≤ s := by omega
    have hs_le : s ≤ k := by nlinarith
    by_cases hs5 : 5 * (k + s) ≤ 4 * (2 * k + 1)
    · refine ⟨k, by omega, le_rfl, Or.inr ?_⟩
      dsimp only
      rw [card_odd_sq k, hodd_q k, min_eq_left (le_of_lt hkq_hi)]
      have hqk : q = k ^ 2 + (k + s) := by rw [hs]; ring
      have hsub : q - k ^ 2 = k + s := by omega
      rw [hsub]; omega
    · refine ⟨k, by omega, le_rfl, Or.inl ?_⟩
      dsimp only
      rw [card_even_pronic k, card_prefix_even_pronic B k]
      have hB2 : (B + 1) / 2 = q ∨ (B + 1) / 2 = q + 1 := by omega
      rcases hB2 with hBq | hBq
      · rw [hBq, min_eq_left (by nlinarith)]
        have hsub : q - k * (k + 1) = s := by omega
        rw [hsub]; omega
      · rw [hBq, min_eq_left (by nlinarith)]
        have hsub : q + 1 - k * (k + 1) = s + 1 := by omega
        rw [hsub]; omega

/-- Sharp repaired interval-coarsening theorem at split ratio `[1 / 5, 4 / 5]`: for every strictly
increasing cut sequence `k : ℕ → ℕ`, there exists a coarsening `d : ℕ → ℕ` with `d 0 = 0` and
`StrictMono d` such that for every `s : ℕ`, the adjacent coarsened pair `I' s ∪ I' (s + 1)` covers
some `\bar{I}^0_m` or `\bar{I}^1_m` and splits it within `[1 / 5, 4 / 5]` on both `I' s` and
`I' (s + 1)`. -/
theorem exists_coarsening_one_fifth_four_fifths {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ d : ℕ → ℕ, d 0 = 0 ∧ StrictMono d ∧
      ∀ s : ℕ,
        let I' : ℕ → Finset ℕ := fun r ↦ Finset.Ico (k (d r)) (k (d (r + 1)))
        ∃ m : ℕ,
          (let S0 := (Finset.Ico (m * (m + 1)) ((m + 1) * (m + 2))).image (2 * ·)
           S0 ⊆ I' s ∪ I' (s + 1) ∧
             (S0.card : ℝ) / 5 ≤ ((I' s ∩ S0).card : ℝ) ∧
             ((I' s ∩ S0).card : ℝ) ≤ 4 * (S0.card : ℝ) / 5 ∧
             (S0.card : ℝ) / 5 ≤ ((I' (s + 1) ∩ S0).card : ℝ) ∧
             ((I' (s + 1) ∩ S0).card : ℝ) ≤ 4 * (S0.card : ℝ) / 5) ∨
          (let S1 := (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).image (fun j ↦ 2 * j + 1)
           S1 ⊆ I' s ∪ I' (s + 1) ∧
             (S1.card : ℝ) / 5 ≤ ((I' s ∩ S1).card : ℝ) ∧
             ((I' s ∩ S1).card : ℝ) ≤ 4 * (S1.card : ℝ) / 5 ∧
             (S1.card : ℝ) / 5 ≤ ((I' (s + 1) ∩ S1).card : ℝ) ∧
             ((I' (s + 1) ∩ S1).card : ℝ) ≤ 4 * (S1.card : ℝ) / 5) := by
  let d : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ prev ↦ 2 * (k prev + 6) ^ 2) r
  have hd_succ : ∀ r, d (r + 1) = 2 * (k (d r) + 6) ^ 2 := fun _ ↦ rfl
  have hd_strict : StrictMono d := strictMono_nat_of_lt_succ fun r ↦ by
    change d r < d (r + 1)
    rw [hd_succ]
    have hdr : d r ≤ k (d r) := hk.id_le (d r)
    nlinarith
  refine ⟨d, rfl, hd_strict, fun s ↦ ?_⟩
  intro I'
  set A := k (d s)
  set B := k (d (s + 1))
  set C := k (d (s + 2))
  have hB_ge : 2 * (A + 6) ^ 2 ≤ B := by
    have h1 : d (s + 1) ≤ k (d (s + 1)) := hk.id_le (d (s + 1))
    rw [hd_succ s] at h1; exact h1
  have hC_ge : 2 * (B + 6) ^ 2 ≤ C := by
    have h2 : d ((s + 1) + 1) ≤ k (d ((s + 1) + 1)) := hk.id_le (d ((s + 1) + 1))
    rw [hd_succ (s + 1)] at h2; exact h2
  have hB50 : 50 ≤ B := by
    have hsq : 36 ≤ (A + 6) ^ 2 := by
      have : (A + 6) ^ 2 = A * A + 12 * A + 36 := by ring
      omega
    omega
  obtain ⟨m, hm_lo, hm_hi, hbal⟩ := exists_prefix_one_fifth_four_fifths hB50
  set r := Nat.sqrt (B / 2)
  have hr_lo : A + 6 ≤ r := Nat.le_sqrt.mpr (by
    have : 2 * ((A + 6) * (A + 6)) ≤ B := by simpa [sq] using hB_ge
    omega)
  have hr_hi : r ≤ B := (Nat.sqrt_le_self _).trans (by omega)
  have hunion : I' s ∪ I' (s + 1) = Finset.Ico A C :=
    Finset.Ico_union_Ico_eq_Ico
      (hk.monotone (hd_strict.monotone (Nat.le_succ s)))
      (hk.monotone (hd_strict.monotone (Nat.le_succ (s + 1))))
  have hdisj : Disjoint (I' s) (I' (s + 1)) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [I', Finset.mem_Ico] at hx₁ hx₂; omega
  have hlift : ∀ S : Finset ℕ, (∀ x ∈ S, A ≤ x ∧ x < C) →
      S.card ≤ 5 * (Finset.Ico 0 B ∩ S).card →
      5 * (Finset.Ico 0 B ∩ S).card ≤ 4 * S.card →
      S ⊆ I' s ∪ I' (s + 1) ∧
        (S.card : ℝ) / 5 ≤ ((I' s ∩ S).card : ℝ) ∧
        ((I' s ∩ S).card : ℝ) ≤ 4 * (S.card : ℝ) / 5 ∧
        (S.card : ℝ) / 5 ≤ ((I' (s + 1) ∩ S).card : ℝ) ∧
        ((I' (s + 1) ∩ S).card : ℝ) ≤ 4 * (S.card : ℝ) / 5 := by
    intro S hAC hlo hhi
    have hsub : S ⊆ I' s ∪ I' (s + 1) := by
      rw [hunion]; exact fun x hx ↦ Finset.mem_Ico.mpr (hAC x hx)
    have heq_s : I' s ∩ S = Finset.Ico 0 B ∩ S := by
      ext x; simp only [I', Finset.mem_inter, Finset.mem_Ico, zero_le, true_and]
      exact ⟨fun ⟨⟨_, hlt⟩, hx⟩ ↦ ⟨hlt, hx⟩, fun ⟨hlt, hx⟩ ↦ ⟨⟨(hAC x hx).1, hlt⟩, hx⟩⟩
    have hsum_card : (I' s ∩ S).card + (I' (s + 1) ∩ S).card = S.card := by
      rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left),
        ← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hsub]
    rw [← heq_s] at hlo hhi
    have hloR : (S.card : ℝ) ≤ 5 * ((I' s ∩ S).card : ℝ) := by exact_mod_cast hlo
    have hhiR : 5 * ((I' s ∩ S).card : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hhi
    have hsumR : ((I' s ∩ S).card : ℝ) + ((I' (s + 1) ∩ S).card : ℝ) = S.card := by
      exact_mod_cast hsum_card
    exact ⟨hsub, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨m, ?_⟩
  rcases hbal with ⟨h0_lo, h0_hi⟩ | ⟨h1_lo, h1_hi⟩
  · refine Or.inl (hlift _ (fun x hx ↦ ?_) h0_lo h0_hi)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hj
    have hmA : A + 5 ≤ m := by omega
    have hmB : m ≤ B := by omega
    exact ⟨by nlinarith, by nlinarith⟩
  · refine Or.inr (hlift _ (fun x hx ↦ ?_) h1_lo h1_hi)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hj
    have hmA : A + 5 ≤ m := by omega
    have hmB : m ≤ B := by omega
    exact ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_1805_02703

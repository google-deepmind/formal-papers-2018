module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Galvin, "An elementary proof of an
   isoperimetric inequality for paths with finite $p$-variation", arXiv:1801.00303v1,
   https://arxiv.org/abs/1801.00303. Original paper copyright (c) 2016-2018 George Galvin
   (August 2016 manuscript, submitted 2017-12-31), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_00303.Defs
public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import PaperLib.Analysis.BoundedVariation.Polygonal.Contraction

/-!
# Strict-Partition $p$-Variation, $L^q$ Minkowski Inequalities, and Partition Selection

Strict-partition characterization of `pVariationSeminorm`, constancy of continuous planar paths of
finite $p$-variation for `0 < p < 1`, planar Bochner and extended-real $L^q$ Minkowski
inequalities, Young's partition point selection theorem, and a counterexample refuting the
un-exponentiated partition selection statement, formalized from George Galvin, *An elementary
proof of an isoperimetric inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1801_00303.nonempty_strictPartition`,
  `Papers.arxiv_1801_00303.strictPartition_sums_nonempty`,
  `Papers.arxiv_1801_00303.bddAbove_strictPartition_sums`,
  `Papers.arxiv_1801_00303.pVariationSeminorm_eq_sSup_strictPartition`,
  `Papers.arxiv_1801_00303.eqOn_const_of_hasFinitePVariationOn_lt_one`: equivalence between
  `pVariationSeminorm` and the supremum over strict partitions, and constancy for `0 < p < 1`.
- `Papers.arxiv_1801_00303.integrable_abs_rpow_of_memLp`,
  `Papers.arxiv_1801_00303.rpow_integral_abs_add_le`,
  `Papers.arxiv_1801_00303.rpow_double_integral_abs_add_le`,
  `Papers.arxiv_1801_00303.rpow_integral_abs_finset_sum_le`,
  `Papers.arxiv_1801_00303.rpow_double_integral_abs_finset_sum_le`,
  `Papers.arxiv_1801_00303.rpow_lintegral_abs_add_le`,
  `Papers.arxiv_1801_00303.rpow_double_lintegral_abs_add_le`: planar $L^q$ Minkowski
  inequalities (`1 ≤ q`) for Bochner integrals and extended-real Lebesgue integrals.
- `Papers.arxiv_1801_00303.sum_even_odd_pVariationSeminorm_rpow_le`,
  `Papers.arxiv_1801_00303.exists_mem_fin_pVariationSeminorm_rpow_le`,
  `Papers.arxiv_1801_00303.exists_mem_fin_pVariationSeminorm_le`,
  `Papers.arxiv_1801_00303.exists_counterexample_partition_selection_without_rpow`: Young's
  partition point selection bound (with the correct $p$-th power / $(1/p)$-th power) and a
  counterexample to the un-exponentiated statement.

## Source correspondence

Corresponds to Section 2 (`Definition 2.3`, `Lemma 2.2`, Eq. (4)) and Section 3 (`Theorem 3.1`,
Eq. (9), and lines 284–298) of `arXiv:1801.00303v1`.

## Formalization notes

In `GalvinWindingNumber.tex` Theorem 3.1 (Eq. (9), line 277), the displayed inequality omits the
$p$-th powers (`‖γ‖_{p,[t_{j-1}, t_{j+1}]} ≤ (2 / (k - 1)) ‖γ‖_{p,[0,1]}` instead of
`‖γ‖_{p,[t_{j-1}, t_{j+1}]}^p ≤ (2 / (k - 1)) ‖γ‖_{p,[0,1]}^p`). Lines 284–298 use the corrected
$p$-th power inequality (`exists_mem_fin_pVariationSeminorm_rpow_le`), while
`exists_counterexample_partition_selection_without_rpow` refutes the literal un-exponentiated
statement on `[0, 1]` for `p = 3 / 2`. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1801_00303

/-! ### 1. Strict-partition $p$-variation equivalence and `0 < p < 1` constancy -/

/-- When `0 < T`, `StrictPartition T` is nonempty. -/
theorem nonempty_strictPartition {T : ℝ} (hT : 0 < T) : Nonempty (StrictPartition T) :=
  ⟨StrictPartition.single hT⟩

/-- Nonemptiness of the set of $p$-power increment sums over strict partitions of `[0, T]`. -/
theorem strictPartition_sums_nonempty {T : ℝ} (hT : 0 < T) (p : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    { ∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p |
        P : StrictPartition T }.Nonempty :=
  ⟨_, ⟨StrictPartition.single hT, rfl⟩⟩

private lemma sum_strictPartition_le_pVariationSeminorm_rpow {T p : ℝ} (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasFinitePVariationOn p γ (Icc 0 T))
    (P : StrictPartition T) :
    (∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p) ≤
      pVariationSeminorm p γ (Icc 0 T) ^ p := by
  let u : ℕ → ℝ := fun i ↦ if h : i < P.r + 1 then P.pts ⟨i, h⟩ else T
  have hu : MonotoneOn u (Iic P.r) := fun a ha b hb hab ↦ by
    rw [mem_Iic] at ha hb
    simp only [u, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb, ↓reduceDIte]
    exact P.strictMono.monotone (Fin.le_def.mpr hab)
  have hus : ∀ i ≤ P.r, u i ∈ Icc 0 T := fun i hi ↦ by
    simp only [u, Nat.lt_succ_of_le hi, ↓reduceDIte]
    exact P.pts_mem_Icc ⟨i, Nat.lt_succ_of_le hi⟩
  have hsum_eq : (∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p) =
      ∑ i ∈ Finset.range P.r, dist (γ (u (i + 1))) (γ (u i)) ^ p := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [u, Nat.lt_succ_of_lt j.isLt, Nat.add_lt_add_right j.isLt 1, ↓reduceDIte]
    rw [dist_comm, dist_eq_norm]; rfl
  rw [hsum_eq]
  exact hγ.sum_dist_rpow_le hp hu hus

/-- For `0 < p` and a path `γ` of finite $p$-variation on `[0, T]`, the set of $p$-power increment
sums over strict partitions of `[0, T]` is bounded above. -/
theorem bddAbove_strictPartition_sums {T p : ℝ} (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasFinitePVariationOn p γ (Icc 0 T)) :
    BddAbove { ∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p |
        P : StrictPartition T } :=
  ⟨pVariationSeminorm p γ (Icc 0 T) ^ p, by
    rintro _ ⟨P, rfl⟩; exact sum_strictPartition_le_pVariationSeminorm_rpow hp hγ P⟩

private lemma exists_strictPartition_sum_ge {T p : ℝ}
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 0 < n) {u : ℕ → ℝ}
    (hu : StrictMonoOn u (Iic n)) (hus : ∀ i ∈ Iic n, u i ∈ Icc 0 T) :
    ∃ P : StrictPartition T,
      (∑ i ∈ Finset.range n, ‖γ (u i) - γ (u (i + 1))‖ ^ p) ≤
        ∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p := by
  have hstep1 : ∃ (m : ℕ) (_ : 0 < m) (v : Fin (m + 1) → ℝ),
      StrictMono v ∧ v 0 = 0 ∧ v (Fin.last m) = u n ∧
      (∑ i ∈ Finset.range n, ‖γ (u i) - γ (u (i + 1))‖ ^ p) ≤
        ∑ j : Fin m, ‖γ (v j.castSucc) - γ (v j.succ)‖ ^ p := by
    rcases eq_or_lt_of_le (hus 0 (mem_Iic.mpr (Nat.zero_le n))).1 with h0_eq | h0_pos
    · refine ⟨n, hn, fun i ↦ u i, fun a b hab ↦ hu (Fin.is_le a) (Fin.is_le b) hab,
        h0_eq.symm, rfl, ?_⟩
      rw [← Fin.sum_univ_eq_sum_range]
      exact le_rfl
    · let v : Fin ((n + 1) + 1) → ℝ := fun i ↦ if (i : ℕ) = 0 then 0 else u ((i : ℕ) - 1)
      have hv_sm : StrictMono v := by
        rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hab
        · exact (lt_irrefl _ hab).elim
        · dsimp only [v]
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          exact h0_pos.trans_le (hu.monotoneOn (mem_Iic.mpr (Nat.zero_le n))
            (mem_Iic.mpr (by omega)) (Nat.zero_le b))
        · exact (Nat.not_lt_zero _ hab).elim
        · have hab' : a + 1 < b + 1 := Fin.lt_def.mp hab
          dsimp only [v]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          exact hu (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
      have hvl : v (Fin.last (n + 1)) = u n := by simp [v]
      refine ⟨n + 1, Nat.succ_pos n, v, hv_sm, rfl, hvl, ?_⟩
      rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]
      have htail : (∑ i : Fin n, ‖γ (u i) - γ (u ((i : ℕ) + 1))‖ ^ p) =
          ∑ i : Fin n, ‖γ (v i.succ.castSucc) - γ (v i.succ.succ)‖ ^ p :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [v, Fin.val_castSucc, Fin.val_succ]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
      rw [htail]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p)
  obtain ⟨m, hm, v, hv_sm, hv0, hvl, hsum1⟩ := hstep1
  have hvl_le : v (Fin.last m) ≤ T := hvl ▸ (hus n (mem_Iic.mpr le_rfl)).2
  rcases eq_or_lt_of_le hvl_le with hT_eq | hT_lt
  · exact ⟨⟨m, hm, v, hv_sm, hv0, hT_eq⟩, hsum1⟩
  · let w : Fin ((m + 1) + 1) → ℝ := fun i ↦ if h : (i : ℕ) < m + 1 then v ⟨i, h⟩ else T
    have hw_sm : StrictMono w := fun a b hab ↦ by
      dsimp only [w]
      split_ifs with ha hb hb
      · exact hv_sm (Fin.lt_def.mpr hab)
      · exact (hv_sm.monotone (Fin.le_last ⟨a, ha⟩)).trans_lt hT_lt
      · omega
      · omega
    have hw0 : w 0 = 0 := by simp [w, hv0]
    have hwl : w (Fin.last (m + 1)) = T := by simp [w]
    refine ⟨⟨m + 1, Nat.succ_pos m, w, hw_sm, hw0, hwl⟩, hsum1.trans ?_⟩
    change (∑ j : Fin m, ‖γ (v j.castSucc) - γ (v j.succ)‖ ^ p) ≤
      ∑ j : Fin (m + 1), ‖γ (w j.castSucc) - γ (w j.succ)‖ ^ p
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ i : Fin m, ‖γ (w i.castSucc.castSucc) - γ (w i.castSucc.succ)‖ ^ p) =
        ∑ j : Fin m, ‖γ (v j.castSucc) - γ (v j.succ)‖ ^ p :=
      Finset.sum_congr rfl fun i _ ↦ by
        have h1 : (i : ℕ) < m + 1 := Nat.lt_succ_of_lt i.isLt
        have h2 : (i : ℕ) + 1 < m + 1 := Nat.add_lt_add_right i.isLt 1
        dsimp only [w, Fin.val_castSucc, Fin.val_succ]
        simp only [h1, h2, ↓reduceDIte]; rfl
    rw [hinit]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p)

/-- Equivalence of `pVariationSeminorm p γ (Set.Icc 0 T)` with the `(1 / p)`-th power of the
supremum of $p$-power increment sums over strict partitions `P : StrictPartition T` (`0 < T`,
`0 < p`). -/
theorem pVariationSeminorm_eq_sSup_strictPartition {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasFinitePVariationOn p γ (Icc 0 T)) :
    pVariationSeminorm p γ (Icc 0 T) =
      (sSup { ∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p |
        P : StrictPartition T }) ^ (1 / p) := by
  let S : Set ℝ := { ∑ j : Fin P.r, ‖γ (P.pts j.castSucc) - γ (P.pts j.succ)‖ ^ p |
    P : StrictPartition T }
  have hS_ne : S.Nonempty := strictPartition_sums_nonempty hT p γ
  have hS_bdd : BddAbove S := bddAbove_strictPartition_sums hp hγ
  have hsup_le : sSup S ≤ (ePVariationOn p γ (Icc 0 T)).toReal := by
    rw [← pVariationSeminorm_rpow hp]
    exact csSup_le hS_ne fun _ ⟨P, hP⟩ ↦
      hP ▸ sum_strictPartition_le_pVariationSeminorm_rpow hp hγ P
  have hsup_nonneg : 0 ≤ sSup S :=
    le_csSup_of_le hS_bdd ⟨StrictPartition.single hT, rfl⟩
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have he_le : ePVariationOn p γ (Icc 0 T) ≤ ENNReal.ofReal (sSup S) := by
    rw [ePVariationOn_eq_strictMonoOn hp]
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hsum_edist : (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ^ p) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, ‖γ (u i) - γ (u (i + 1))‖ ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [edist_dist, dist_comm, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    rw [hsum_edist]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hsup_nonneg
    · obtain ⟨P, hP⟩ := exists_strictPartition_sum_ge γ hn hu hus
      exact hP.trans (le_csSup hS_bdd ⟨P, rfl⟩)
  have htoReal_le : (ePVariationOn p γ (Icc 0 T)).toReal ≤ sSup S := by
    simpa only [ENNReal.toReal_ofReal hsup_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le
  rw [pVariationSeminorm_def, le_antisymm htoReal_le hsup_le]

private lemma dist_chain_le_sum {E : Type*} [PseudoMetricSpace E] (f : ℝ → E) (u : ℕ → ℝ) :
    ∀ n : ℕ, dist (f (u n)) (f (u 0)) ≤ ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, _)]
    exact (dist_triangle (f (u (n + 1))) (f (u n)) (f (u 0))).trans
      (add_le_add_right (dist_chain_le_sum f u n) _)

private lemma apply_right_eq_zero_of_hasFinitePVariationOn_lt_one {p T : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (hT : 0 ≤ T) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 T)) (hvar : HasFinitePVariationOn p γ (Icc 0 T)) :
    γ T = γ 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rfl
  let V : ℝ := pVariationSeminorm p γ (Icc 0 T) ^ p
  have hV_nonneg : 0 ≤ V := Real.rpow_nonneg (pVariationSeminorm_nonneg p γ (Icc 0 T)) p
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hbound : ∀ η > 0, dist (γ T) (γ 0) ≤ η ^ (1 - p) * V := by
    intro η hη
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η hη
    obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
    let N := k + 1
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hstep_pos : 0 < T / (N : ℝ) := div_pos hT_pos hN_pos
    have hstep_lt : T / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_pos]
      have hk' : T < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ k
      exact hk'.trans_le ((mul_le_mul_of_nonneg_right hkN hδ.le).trans_eq (mul_comm _ _))
    let u : ℕ → ℝ := fun i ↦ if i ≤ N then (i : ℝ) * (T / (N : ℝ)) else T
    have hu_mono : MonotoneOn u (Iic N) := fun a ha b hb hab ↦ by
      rw [mem_Iic] at ha hb; simp only [u, ha, hb, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hstep_pos.le
    have hu_mem : ∀ i ≤ N, u i ∈ Icc 0 T := fun i hi ↦ by
      simp only [u, hi, ↓reduceIte]
      refine ⟨mul_nonneg (Nat.cast_nonneg i) hstep_pos.le, ?_⟩
      calc (i : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hstep_pos.le
        _ = T := mul_div_cancel₀ T hN_pos.ne'
    have hterm : ∀ i ∈ Finset.range N,
        dist (γ (u (i + 1))) (γ (u i)) ≤
          η ^ (1 - p) * dist (γ (u (i + 1))) (γ (u i)) ^ p := by
      intro i hi
      have hi_lt : i < N := Finset.mem_range.mp hi
      have hdiff : dist (u (i + 1)) (u i) < δ := by
        simp only [u, hi_lt.le, Nat.succ_le_of_lt hi_lt, ↓reduceIte, Real.dist_eq]
        have hsub_u : ((i + 1 : ℕ) : ℝ) * (T / (N : ℝ)) - (i : ℝ) * (T / (N : ℝ)) =
            T / (N : ℝ) := by push_cast; ring
        rw [hsub_u, abs_of_pos hstep_pos]; exact hstep_lt
      have hd_lt : dist (γ (u (i + 1))) (γ (u i)) < η :=
        huc _ (hu_mem (i + 1) (Nat.succ_le_of_lt hi_lt)) _ (hu_mem i hi_lt.le) hdiff
      rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (γ (u (i + 1))) (γ (u i))) with
          hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow hp.ne', mul_zero]
      · set d := dist (γ (u (i + 1))) (γ (u i))
        calc d = d ^ ((1 - p) + p) := by rw [sub_add_cancel, Real.rpow_one]
          _ = d ^ (1 - p) * d ^ p := Real.rpow_add hd_pos (1 - p) p
          _ ≤ η ^ (1 - p) * d ^ p :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_lt.le h1p.le)
              (Real.rpow_nonneg hd_pos.le p)
    have hu0 : u 0 = 0 := by simp [u]
    have huN : u N = T := by simp [u, mul_div_cancel₀ T hN_pos.ne']
    calc dist (γ T) (γ 0) = dist (γ (u N)) (γ (u 0)) := by rw [huN, hu0]
      _ ≤ ∑ i ∈ Finset.range N, dist (γ (u (i + 1))) (γ (u i)) := dist_chain_le_sum γ u N
      _ ≤ ∑ i ∈ Finset.range N, η ^ (1 - p) * dist (γ (u (i + 1))) (γ (u i)) ^ p :=
          Finset.sum_le_sum hterm
      _ = η ^ (1 - p) * ∑ i ∈ Finset.range N, dist (γ (u (i + 1))) (γ (u i)) ^ p :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ η ^ (1 - p) * V :=
          mul_le_mul_of_nonneg_left (hvar.sum_dist_rpow_le hp hu_mono hu_mem)
            (Real.rpow_nonneg hη.le _)
  apply dist_le_zero.mp
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
  · simpa [← hV0] using hbound 1 zero_lt_one
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let η := (ε / V) ^ (1 / (1 - p))
    refine (hbound η (Real.rpow_pos_of_pos (div_pos hε hV_pos) _)).trans_eq ?_
    dsimp only [η]
    rw [← Real.rpow_mul (div_nonneg hε.le hV_pos.le), one_div_mul_cancel h1p.ne',
      Real.rpow_one, div_mul_cancel₀ _ hV_pos.ne']

/-- Every continuous planar curve on `[0, T]` (`0 ≤ T`) with finite $p$-variation for `0 < p < 1`
is constant on `[0, T]`. -/
theorem eqOn_const_of_hasFinitePVariationOn_lt_one {p T : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hT : 0 ≤ T) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 T))
    (hvar : HasFinitePVariationOn p γ (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, γ t = γ 0 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · exact apply_right_eq_zero_of_hasFinitePVariationOn_lt_one hp hp1 hT hcont hvar
  · exact apply_right_eq_zero_of_hasFinitePVariationOn_lt_one hp hp1 ht.1
      (hcont.mono (Icc_subset_Icc_right htT.le)) (hvar.mono (Icc_subset_Icc_right htT.le))

/-! ### 2. Planar $L^q$ Minkowski inequalities -/

/-- If `f : EuclideanSpace ℝ (Fin 2) → ℝ` belongs to `L^q` (`1 ≤ q`), then `z ↦ |f z| ^ q` is
Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_abs_rpow_of_memLp {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    Integrable (fun z ↦ |f z| ^ q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

private lemma lpNorm_eq_rpow_integral_abs {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) volume) :
    lpNorm f (ENNReal.ofReal q) volume = (∫ z, |f z| ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, one_div]

/-- Planar $L^q$ Minkowski inequality (`1 ≤ q`) for Bochner integrals on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem rpow_integral_abs_add_le {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal q) volume) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |f z + g z| ^ q) ^ (1 / q) ≤
      (∫ z : EuclideanSpace ℝ (Fin 2), |f z| ^ q) ^ (1 / q) +
        (∫ z : EuclideanSpace ℝ (Fin 2), |g z| ^ q) ^ (1 / q) := by
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hfg : MemLp (f + g) (ENNReal.ofReal q) volume := hf.add hg
  simpa only [lpNorm_eq_rpow_integral_abs hq hfg, lpNorm_eq_rpow_integral_abs hq hf,
    lpNorm_eq_rpow_integral_abs hq hg, Pi.add_apply] using lpNorm_add_le hf (g := g) hp1

/-- Iterated double-integral $L^q$ Minkowski inequality on `ℝ × ℝ` (`1 ≤ q`). -/
theorem rpow_double_integral_abs_add_le {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    (∫ x : ℝ, ∫ y : ℝ, |f (planeVec x y) + g (planeVec x y)| ^ q) ^ (1 / q) ≤
      (∫ x : ℝ, ∫ y : ℝ, |f (planeVec x y)| ^ q) ^ (1 / q) +
        (∫ x : ℝ, ∫ y : ℝ, |g (planeVec x y)| ^ q) ^ (1 / q) := by
  have hfg : MemLp (fun z ↦ f z + g z) (ENNReal.ofReal q) volume := hf.add hg
  rw [← integral_plane_eq_double_integral (integrable_abs_rpow_of_memLp hq hfg),
    ← integral_plane_eq_double_integral (integrable_abs_rpow_of_memLp hq hf),
    ← integral_plane_eq_double_integral (integrable_abs_rpow_of_memLp hq hg)]
  exact rpow_integral_abs_add_le hq hf hg

/-- Finite-sum planar $L^q$ Minkowski inequality (`1 ≤ q`). -/
theorem rpow_integral_abs_finset_sum_le {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |∑ i ∈ s, f i z| ^ q) ^ (1 / q) ≤
      ∑ i ∈ s, (∫ z : EuclideanSpace ℝ (Fin 2), |f i z| ^ q) ^ (1 / q) := by
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hsum_mem : MemLp (∑ i ∈ s, f i) (ENNReal.ofReal q) volume := memLp_finsetSum' s hf
  have hle := lpNorm_sum_le hf hp1
  rw [lpNorm_eq_rpow_integral_abs hq hsum_mem] at hle
  have hsum_eval : (∫ z : EuclideanSpace ℝ (Fin 2), |(∑ i ∈ s, f i) z| ^ q) =
      ∫ z : EuclideanSpace ℝ (Fin 2), |∑ i ∈ s, f i z| ^ q :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_apply])
  rw [hsum_eval] at hle
  exact hle.trans_eq (Finset.sum_congr rfl fun i hi ↦ lpNorm_eq_rpow_integral_abs hq (hf i hi))

/-- Iterated double-integral finite-sum $L^q$ Minkowski inequality on `ℝ × ℝ` (`1 ≤ q`). -/
theorem rpow_double_integral_abs_finset_sum_le {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) :
    (∫ x : ℝ, ∫ y : ℝ, |∑ i ∈ s, f i (planeVec x y)| ^ q) ^ (1 / q) ≤
      ∑ i ∈ s, (∫ x : ℝ, ∫ y : ℝ, |f i (planeVec x y)| ^ q) ^ (1 / q) := by
  have hsum_mem : MemLp (fun z ↦ ∑ i ∈ s, f i z) (ENNReal.ofReal q) volume :=
    memLp_finsetSum s hf
  rw [← integral_plane_eq_double_integral (integrable_abs_rpow_of_memLp hq hsum_mem)]
  refine (rpow_integral_abs_finset_sum_le s hq hf).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [integral_plane_eq_double_integral (integrable_abs_rpow_of_memLp hq (hf i hi))]

/-- Unconditional extended-real $L^q$ Minkowski inequality (`1 ≤ q`) for measurable functions on
`EuclideanSpace ℝ (Fin 2)` without assuming finiteness. -/
theorem rpow_lintegral_abs_add_le {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|f z + g z| ^ q)) ^ (1 / q) ≤
      (∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|f z| ^ q)) ^ (1 / q) +
        (∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|g z| ^ q)) ^ (1 / q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal |f z|
  let G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal |g z|
  have hF : AEMeasurable F volume := (by fun_prop : Measurable F).aemeasurable
  have hG : AEMeasurable G volume := (by fun_prop : Measurable G).aemeasurable
  have hpt : ∀ z, ENNReal.ofReal (|f z + g z| ^ q) ≤ (F z + G z) ^ q := fun z ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
    refine ENNReal.rpow_le_rpow ?_ hq0
    calc ENNReal.ofReal |f z + g z|
        ≤ ENNReal.ofReal (|f z| + |g z|) := ENNReal.ofReal_le_ofReal (abs_add_le (f z) (g z))
      _ = F z + G z := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
  have hrpow : ∀ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      (ENNReal.ofReal |h z|) ^ q = ENNReal.ofReal (|h z| ^ q) := fun h z ↦
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0
  calc (∫⁻ z, ENNReal.ofReal (|f z + g z| ^ q)) ^ (1 / q)
      ≤ (∫⁻ z, (F z + G z) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_nonneg.mpr hq0)
    _ ≤ (∫⁻ z, F z ^ q) ^ (1 / q) + (∫⁻ z, G z ^ q) ^ (1 / q) :=
        ENNReal.lintegral_Lp_add_le hF hG hq
    _ = (∫⁻ z, ENNReal.ofReal (|f z| ^ q)) ^ (1 / q) +
          (∫⁻ z, ENNReal.ofReal (|g z| ^ q)) ^ (1 / q) := by
        simp_rw [F, G, hrpow]

/-- Iterated double-`lintegral` Minkowski inequality on `ℝ × ℝ` (`1 ≤ q`). -/
theorem rpow_double_lintegral_abs_add_le {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal (|f (planeVec x y) + g (planeVec x y)| ^ q)) ^ (1 / q) ≤
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (|f (planeVec x y)| ^ q)) ^ (1 / q) +
        (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (|g (planeVec x y)| ^ q)) ^ (1 / q) := by
  have hm : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℝ}, Measurable h →
      AEMeasurable (fun z ↦ ENNReal.ofReal (|h z| ^ q)) volume := fun {h} hh ↦
    (ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hh).pow_const q)).aemeasurable
  have hfg : Measurable fun z ↦ f z + g z := hf.add hg
  rw [← lintegral_plane_eq_double_lintegral (hm hfg),
    ← lintegral_plane_eq_double_lintegral (hm hf),
    ← lintegral_plane_eq_double_lintegral (hm hg)]
  exact rpow_lintegral_abs_add_le hq hf hg

/-! ### 3. Young's partition point selection and un-exponentiated counterexample -/

private noncomputable def twoStepVarPow {T : ℝ} (p : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (P : StrictPartition T) (k : ℕ) : ℝ :=
  if h : k + 2 ≤ P.r then
    pVariationSeminorm p γ (Icc (P.pts ⟨k, by omega⟩) (P.pts ⟨k + 2, by omega⟩)) ^ p
  else 0

private lemma twoStepVarPow_nonneg {T : ℝ} (p : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (P : StrictPartition T) (k : ℕ) : 0 ≤ twoStepVarPow p γ P k := by
  dsimp only [twoStepVarPow]
  split_ifs
  · exact Real.rpow_nonneg (pVariationSeminorm_nonneg p γ _) p
  · exact le_rfl

private lemma sum_twoStepVarPow_stride_le {T p : ℝ} (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hvar : HasFinitePVariationOn p γ (Icc 0 T))
    (P : StrictPartition T) (b : ℕ) :
    ∀ (t : ℕ) (hbt : b + 2 * t ≤ P.r),
      (∑ i ∈ Finset.range t, twoStepVarPow p γ P (b + 2 * i)) ≤
        pVariationSeminorm p γ (Icc 0 (P.pts ⟨b + 2 * t, by omega⟩)) ^ p
  | 0, hbt => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Real.rpow_nonneg (pVariationSeminorm_nonneg p γ _) p
  | t + 1, hbt => by
    have hbt_prev : b + 2 * t ≤ P.r := by omega
    have hstep : b + 2 * t + 2 ≤ P.r := by omega
    let x₀ := P.pts ⟨b + 2 * t, by omega⟩
    let x₁ := P.pts ⟨b + 2 * (t + 1), by omega⟩
    have hx₀_nonneg : 0 ≤ x₀ := (P.pts_mem_Icc ⟨b + 2 * t, by omega⟩).1
    have hx₀_le_x₁ : x₀ ≤ x₁ :=
      P.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))
    have hx₁_le_T : x₁ ≤ T := (P.pts_mem_Icc ⟨b + 2 * (t + 1), by omega⟩).2
    have hvar_x₁ : HasFinitePVariationOn p γ (Icc 0 x₁) :=
      hvar.mono (Icc_subset_Icc_right hx₁_le_T)
    have hadd := pVariationSeminorm_rpow_Icc_add_Icc_le hp hx₀_nonneg hx₀_le_x₁ hvar_x₁
    have hterm : twoStepVarPow p γ P (b + 2 * t) = pVariationSeminorm p γ (Icc x₀ x₁) ^ p := by
      simp only [twoStepVarPow, hstep, ↓reduceDIte]
      rfl
    rw [Finset.sum_range_succ, hterm]
    exact (add_le_add (sum_twoStepVarPow_stride_le hp hvar P b t hbt_prev) le_rfl).trans hadd

/-- Total sum of two-cell $p$-variation powers across all interior nodes of `P` is bounded by
`2 * pVariationSeminorm p γ (Icc 0 T) ^ p`. -/
theorem sum_even_odd_pVariationSeminorm_rpow_le {T p : ℝ} (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hvar : HasFinitePVariationOn p γ (Icc 0 T))
    (P : StrictPartition T) :
    (∑ j : Fin (P.r - 1),
      pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ p) ≤
        2 * pVariationSeminorm p γ (Icc 0 T) ^ p := by
  have hcast : ∀ j : Fin (P.r - 1),
      pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ p =
        twoStepVarPow p γ P j := fun j ↦ by
    have hj : (j : ℕ) + 2 ≤ P.r := by omega
    simp only [twoStepVarPow, hj, ↓reduceDIte]
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hcast j,
    Fin.sum_univ_eq_sum_range (twoStepVarPow p γ P) (P.r - 1)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (P.r - 1)) (fun j ↦ j % 2 = 0)]
  let E : Finset ℕ := (Finset.range (P.r / 2)).image (2 * ·)
  let O : Finset ℕ := (Finset.range ((P.r - 1) / 2)).image (fun i ↦ 1 + 2 * i)
  have hE_sub : (Finset.range (P.r - 1)).filter (fun j ↦ j % 2 = 0) ⊆ E := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hO_sub : (Finset.range (P.r - 1)).filter (fun j ↦ ¬ j % 2 = 0) ⊆ O := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hE_le : (∑ j ∈ E, twoStepVarPow p γ P j) ≤ pVariationSeminorm p γ (Icc 0 T) ^ p := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have h0 : 0 + 2 * (P.r / 2) ≤ P.r := by omega
    have hsum := sum_twoStepVarPow_stride_le hp hvar P 0 (P.r / 2) h0
    simp only [zero_add] at hsum ⊢
    refine hsum.trans (Real.rpow_le_rpow (pVariationSeminorm_nonneg p γ _) ?_ hp.le)
    exact pVariationSeminorm_mono hp
      (Icc_subset_Icc_right (P.pts_mem_Icc ⟨2 * (P.r / 2), by omega⟩).2) hvar
  have hO_le : (∑ j ∈ O, twoStepVarPow p γ P j) ≤ pVariationSeminorm p γ (Icc 0 T) ^ p := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have h1 : 1 + 2 * ((P.r - 1) / 2) ≤ P.r := have := P.hr; by omega
    have hsum := sum_twoStepVarPow_stride_le hp hvar P 1 ((P.r - 1) / 2) h1
    refine hsum.trans (Real.rpow_le_rpow (pVariationSeminorm_nonneg p γ _) ?_ hp.le)
    exact pVariationSeminorm_mono hp
      (Icc_subset_Icc_right (P.pts_mem_Icc ⟨1 + 2 * ((P.r - 1) / 2), by omega⟩).2) hvar
  have hEven :
      (∑ j ∈ (Finset.range (P.r - 1)).filter (fun j ↦ j % 2 = 0), twoStepVarPow p γ P j) ≤
        pVariationSeminorm p γ (Icc 0 T) ^ p :=
    (Finset.sum_le_sum_of_subset_of_nonneg hE_sub
      fun _ _ _ ↦ twoStepVarPow_nonneg p γ P _).trans hE_le
  have hOdd :
      (∑ j ∈ (Finset.range (P.r - 1)).filter (fun j ↦ ¬ j % 2 = 0), twoStepVarPow p γ P j) ≤
        pVariationSeminorm p γ (Icc 0 T) ^ p :=
    (Finset.sum_le_sum_of_subset_of_nonneg hO_sub
      fun _ _ _ ↦ twoStepVarPow_nonneg p γ P _).trans hO_le
  linarith

/-- **Young's partition point selection ($p$-power form).** For every `0 < p`, every path `γ` of
finite $p$-variation on `[0, T]`, and every strict partition `P` of `[0, T]` with `2 ≤ P.r`, there
exists an interior index `j : Fin (P.r - 1)` such that
`pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ p ≤
(2 / ((P.r : ℝ) - 1)) * pVariationSeminorm p γ (Icc 0 T) ^ p`. -/
theorem exists_mem_fin_pVariationSeminorm_rpow_le {T p : ℝ} (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hvar : HasFinitePVariationOn p γ (Icc 0 T))
    (P : StrictPartition T) (h2 : 2 ≤ P.r) :
    ∃ j : Fin (P.r - 1),
      pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ p ≤
        (2 / ((P.r : ℝ) - 1)) * pVariationSeminorm p γ (Icc 0 T) ^ p := by
  have hpos : 0 < P.r - 1 := by omega
  have : Nonempty (Fin (P.r - 1)) := ⟨⟨0, hpos⟩⟩
  let F : Fin (P.r - 1) → ℝ := fun j ↦
    pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ p
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (P.r - 1))) F
    Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hsum_ge : ((P.r - 1 : ℕ) : ℝ) * F j ≤ ∑ k : Fin (P.r - 1), F k := by
    calc ((P.r - 1 : ℕ) : ℝ) * F j
        = ∑ _ : Fin (P.r - 1), F j := by simp
      _ ≤ ∑ k : Fin (P.r - 1), F k := Finset.sum_le_sum fun k _ ↦ hj k (Finset.mem_univ k)
  have hsum_le := hsum_ge.trans (sum_even_odd_pVariationSeminorm_rpow_le hp hvar P)
  have hcast_r : ((P.r - 1 : ℕ) : ℝ) = (P.r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P.r), Nat.cast_one]
  have hr1_pos : 0 < (P.r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P.r : ℝ) := by exact_mod_cast h2
    linarith
  rw [hcast_r] at hsum_le
  have hdiv : F j ≤ (2 * pVariationSeminorm p γ (Icc 0 T) ^ p) / ((P.r : ℝ) - 1) :=
    (le_div_iff₀' hr1_pos).mpr hsum_le
  simpa only [div_mul_eq_mul_div] using hdiv

/-- **Young's partition point selection (seminorm form).** For every `0 < p`, every path `γ` of
finite $p$-variation on `[0, T]`, and every strict partition `P` of `[0, T]` with `2 ≤ P.r`, there
exists an interior index `j : Fin (P.r - 1)` such that
`pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ≤
(2 / ((P.r : ℝ) - 1)) ^ (1 / p) * pVariationSeminorm p γ (Icc 0 T)`. -/
theorem exists_mem_fin_pVariationSeminorm_le {T p : ℝ} (hp : 0 < p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hvar : HasFinitePVariationOn p γ (Icc 0 T))
    (P : StrictPartition T) (h2 : 2 ≤ P.r) :
    ∃ j : Fin (P.r - 1),
      pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ≤
        (2 / ((P.r : ℝ) - 1)) ^ (1 / p) * pVariationSeminorm p γ (Icc 0 T) := by
  obtain ⟨j, hj⟩ := exists_mem_fin_pVariationSeminorm_rpow_le hp hvar P h2
  refine ⟨j, ?_⟩
  have hV_nonneg : 0 ≤ pVariationSeminorm p γ (Icc 0 T) := pVariationSeminorm_nonneg p γ (Icc 0 T)
  have hFj_nonneg :
      0 ≤ pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) :=
    pVariationSeminorm_nonneg p γ _
  have hr1_pos : 0 < (P.r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P.r : ℝ) := by exact_mod_cast h2
    linarith
  have hcoeff_nonneg : 0 ≤ 2 / ((P.r : ℝ) - 1) := div_nonneg zero_le_two hr1_pos.le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hFj_nonneg p) hj (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul hFj_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow hcoeff_nonneg (Real.rpow_nonneg hV_nonneg p),
    ← Real.rpow_mul hV_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  exact hpow

/-- Counterexample refuting the un-exponentiated partition selection inequality: for `p = 3 / 2`
and the 8-cell uniform partition of `[0, 1]`, the polygonal interpolant of an alternating impulse
curve fails the literal `2 / (P.r - 1)` seminorm bound at every interior node. -/
theorem exists_counterexample_partition_selection_without_rpow :
    ∃ (p : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (P : StrictPartition 1),
      1 ≤ p ∧ p < 2 ∧ ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
      HasFinitePVariationOn p γ (Icc 0 1) ∧ 2 ≤ P.r ∧
      ∀ j : Fin (P.r - 1),
        (2 / ((P.r : ℝ) - 1)) * pVariationSeminorm p γ (Icc 0 1) <
          pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) := by
  classical
  let P : StrictPartition 1 := uniformStrictPartition 8 (by norm_num)
  let S : Finset ℝ := {(1 / 8 : ℝ), 3 / 8, 5 / 8, 7 / 8}
  let v₁ : EuclideanSpace ℝ (Fin 2) := planeVec 1 0
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ∈ S then v₁ else 0
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := P.interp f
  have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_planeVec]
  have hed_v₁ : edist v₁ 0 = 1 := by
    rw [edist_dist, dist_zero_right, hv₁_norm, ENNReal.ofReal_one]
  have hed_zero_v₁ : edist 0 v₁ = 1 := by rw [edist_comm]; exact hed_v₁
  have hf_edist : ∀ x y : ℝ, edist (f x) (f y) ≤ if x ∈ S ∨ y ∈ S then (1 : ℝ≥0∞) else 0 := by
    intro x y
    dsimp only [f]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, hed_v₁, hed_zero_v₁]
  have hf_edist_rpow : ∀ x y : ℝ,
      edist (f x) (f y) ^ (3 / 2 : ℝ) ≤ if x ∈ S ∨ y ∈ S then (1 : ℝ≥0∞) else 0 := by
    intro x y
    by_cases hxy : x ∈ S ∨ y ∈ S
    · simp only [hxy, ↓reduceIte]
      exact (ENNReal.rpow_le_rpow (hf_edist x y) (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
        (by simp [hxy])
    · have h0 : edist (f x) (f y) = 0 := le_antisymm (by simpa [hxy] using hf_edist x y) bot_le
      simp [h0, hxy, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hS_card : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hf_var : ePVariationOn (3 / 2 : ℝ) f (Icc 0 1) ≤ 8 := by
    rw [ePVariationOn_eq_strictMonoOn (by norm_num : (0 : ℝ) < 3 / 2)]
    refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    let A := (Finset.range n).filter fun i ↦ u i ∈ S
    let B := (Finset.range n).filter fun i ↦ u (i + 1) ∈ S
    let U := (Finset.range n).filter fun i ↦ u i ∈ S ∨ u (i + 1) ∈ S
    have hU_sub : U ⊆ A ∪ B := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      rcases hi.2 with h1 | h2
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hi.1, h1⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hi.1, h2⟩)
    have hA_card : A.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn u (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_
      intro i hi j hj hij
      have hi' : i ∈ Iic n := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
      have hj' : j ∈ Iic n := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le
      exact hu.injOn hi' hj' hij
    have hB_card : B.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ u (i + 1))
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_
      intro i hi j hj hij
      have hi' : i + 1 ∈ Iic n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' : j + 1 ∈ Iic n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Nat.succ_injective (hu.injOn hi' hj' hij)
    have hU_card : U.card ≤ 8 :=
      (Finset.card_le_card hU_sub).trans
        ((Finset.card_union_le A B).trans (by omega))
    calc (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (3 / 2 : ℝ))
        ≤ ∑ i ∈ Finset.range n, if u i ∈ S ∨ u (i + 1) ∈ S then (1 : ℝ≥0∞) else 0 :=
          Finset.sum_le_sum fun i _ ↦
            (edist_comm (f (u (i + 1))) (f (u i))).symm ▸ hf_edist_rpow (u i) (u (i + 1))
      _ = (U.card : ℝ≥0∞) := by
          simp [U]
      _ ≤ 8 := by exact_mod_cast hU_card
  have hγ_evar : ePVariationOn (3 / 2 : ℝ) γ (Icc 0 1) ≤ 8 := by
    have hγ_eq : γ = P.toIntervalSubdivision.piecewiseLinear f := P.interp_def f
    rw [hγ_eq]
    exact (ePVariationOn_piecewiseLinear_Icc_le P.toIntervalSubdivision f
      (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans hf_var
  have hγ_var : HasFinitePVariationOn (3 / 2 : ℝ) γ (Icc 0 1) :=
    hasFinitePVariationOn_iff.mpr (ne_top_of_le_ne_top (by norm_num) hγ_evar)
  have hγ_semi : pVariationSeminorm (3 / 2 : ℝ) γ (Icc 0 1) ≤ 4 := by
    have htoReal : (ePVariationOn (3 / 2 : ℝ) γ (Icc 0 1)).toReal ≤ 8 := by
      simpa using ENNReal.toReal_mono (by norm_num) hγ_evar
    have hpow :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by norm_num : (0 : ℝ) ≤ 1 / (3 / 2))
    have h8 : (8 : ℝ) ^ (1 / (3 / 2 : ℝ)) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simpa only [pVariationSeminorm_def, h8] using hpow
  have hpts_mem_S : ∀ k : Fin 9, P.pts k ∈ S ↔ (k : ℕ) % 2 = 1 := fun k ↦ by
    fin_cases k <;> simp [P, S] <;> norm_num
  have hed_adj : ∀ k₁ k₂ : Fin (P.r + 1), (k₂ : ℕ) = (k₁ : ℕ) + 1 →
      edist (γ (P.pts k₂)) (γ (P.pts k₁)) = 1 := fun k₁ k₂ hk ↦ by
    change edist (P.interp f (P.pts k₂)) (P.interp f (P.pts k₁)) = 1
    rw [P.interp_pts, P.interp_pts]
    dsimp only [f]
    have hk₁_mem := hpts_mem_S k₁
    have hk₂_mem := hpts_mem_S k₂
    rcases Nat.mod_two_eq_zero_or_one (k₁ : ℕ) with h0 | h1
    · have hA : P.pts k₁ ∉ S := by rw [hk₁_mem]; omega
      have hB : P.pts k₂ ∈ S := by rw [hk₂_mem]; omega
      simp [hA, hB, hed_v₁]
    · have hA : P.pts k₁ ∈ S := by rw [hk₁_mem]; omega
      have hB : P.pts k₂ ∉ S := by rw [hk₂_mem]; omega
      simp [hA, hB, hed_zero_v₁]
  have hγ_closed : γ 0 = γ 1 := by
    have h0 : (0 : ℝ) ∉ S := by simp [S]; norm_num
    have h1 : (1 : ℝ) ∉ S := by simp [S]; norm_num
    simp [γ, f, h0, h1]
  refine ⟨3 / 2, γ, P, by norm_num, by norm_num, P.continuousOn_interp f, hγ_closed, hγ_var,
    by simp [P], fun j ↦ ?_⟩
  have hsub : Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j)) ⊆ Icc 0 1 :=
    Icc_subset_Icc (P.pts_mem_Icc (P.leftIdx j)).1 (P.pts_mem_Icc (P.rightIdx j)).2
  have hvar_sub :
      HasFinitePVariationOn (3 / 2 : ℝ) γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) :=
    hγ_var.mono hsub
  let u : ℕ → ℝ := fun i ↦
    if i = 0 then P.pts (P.leftIdx j)
    else if i = 1 then P.pts (P.midIdx j)
    else P.pts (P.rightIdx j)
  have hlm : P.pts (P.leftIdx j) ≤ P.pts (P.midIdx j) := (P.pts_leftIdx_lt_midIdx j).le
  have hmr : P.pts (P.midIdx j) ≤ P.pts (P.rightIdx j) := (P.pts_midIdx_lt_rightIdx j).le
  have hu_mono : MonotoneOn u (Iic 2) := fun a ha b hb hab ↦ by
    rw [mem_Iic] at ha hb
    interval_cases a <;> interval_cases b <;> simp [u, hlm, hmr, hlm.trans hmr]
  have hu_mem : ∀ i ≤ 2, u i ∈ Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j)) := fun i hi ↦ by
    interval_cases i
    · exact ⟨le_rfl, hlm.trans hmr⟩
    · exact ⟨hlm, hmr⟩
    · exact ⟨hlm.trans hmr, le_rfl⟩
  have hed01 : edist (γ (u 1)) (γ (u 0)) = 1 :=
    hed_adj (P.leftIdx j) (P.midIdx j) rfl
  have hed12 : edist (γ (u 2)) (γ (u 1)) = 1 :=
    hed_adj (P.midIdx j) (P.rightIdx j) rfl
  have hevar_low :
      (2 : ℝ≥0∞) ≤ ePVariationOn (3 / 2 : ℝ) γ
        (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) := by
    have hsum := ePVariationOn.sum_le_of_monotoneOn_Iic (p := (3 / 2 : ℝ)) (f := γ)
      (s := Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) (n := 2) hu_mono hu_mem
    rw [Finset.sum_range_succ, Finset.sum_range_one, hed01, hed12, ENNReal.one_rpow] at hsum
    exact (by norm_num : (2 : ℝ≥0∞) ≤ 1 + 1).trans hsum
  have hsemi_low :
      (2 : ℝ) ^ (2 / 3 : ℝ) ≤
        pVariationSeminorm (3 / 2 : ℝ) γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) := by
    have htoReal :
        (2 : ℝ) ≤ (ePVariationOn (3 / 2 : ℝ) γ
          (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j)))).toReal := by
      simpa only [ENNReal.toReal_ofNat] using
        ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp hvar_sub) hevar_low
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) htoReal
      (by norm_num : (0 : ℝ) ≤ 1 / (3 / 2))
    simpa only [pVariationSeminorm_def, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] using hpow
  have hbound_lt :
      (2 / ((P.r : ℝ) - 1)) * pVariationSeminorm (3 / 2 : ℝ) γ (Icc 0 1) ≤ 8 / 7 := by
    have hr8 : (P.r : ℝ) = 8 := by simp [P]
    rw [hr8]
    linarith
  have hstrict : (8 / 7 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow3 : (8 / 7 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hpow3
  exact (hbound_lt.trans_lt hstrict).trans_le hsemi_low

end Papers.arxiv_1801_00303

end

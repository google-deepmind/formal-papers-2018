module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1810_03699.InfiniteAztecPyramid

import Mathlib.Tactic.FinCases

/-!
# Truncation Bijection and Limit Generating Series ($AD_\infty$, $AD_\infty^{(4)}$)

This module proves the finite-to-infinite truncation bijection `truncEquiv` between bounded simple
partitions of $AD_\infty$ and simple partitions of finite $AD_k$ having at least two white stones
removed in every altered row, defines the 2-color and 4-color limit generating series
`conifoldLimitT` ($T$) and `f0LimitSeries` via `partitionGenSeries`, and proves variable folding
(`rename_f0LimitSeries`), finite-to-infinite coefficient stabilization formulas, and the Remarks
4.12–4.13 embedding of `1 + kroneckerLimitS` inside `conifoldLimitT`.

## Main declarations

- `Papers.arxiv_1810_03699.InfAztecPyramidPartition.truncEquiv`, `alteredRows_truncEquiv`,
  `stats_truncEquiv`, `finite_isSimple_and_isTruncatableAt`
- `Papers.arxiv_1810_03699.infAztec2Deg`, `conifoldLimitT`, `hasSum_conifoldLimitT`,
  `tsum_conifoldLimitT`, `infAztec4Deg`, `f0LimitSeries`, `hasSum_f0LimitSeries`,
  `tsum_f0LimitSeries`, `rename_f0LimitSeries`, `coeff_conifoldLimitT_eq_card_finite`,
  `coeff_f0LimitSeries_eq_card_finite`, `heightZeroAztecDeg`,
  `heightZero_partitionGenSeries_eq_one_add_kroneckerLimitS`,
  `coeff_one_add_kroneckerLimitS_le_conifoldLimitT`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 4.3 (`lines 837–861`, Definition 4.10 of $T$, Remarks 4.12–4.13, truncation bridge):
    `truncEquiv`, `conifoldLimitT`, `coeff_conifoldLimitT_eq_card_finite`,
    `heightZero_partitionGenSeries_eq_one_add_kroneckerLimitS`.
  - Section 5.2 (`lines 1104–1111`, 4-color limit series and folding):
    `f0LimitSeries`, `coeff_f0LimitSeries_eq_card_finite`, `rename_f0LimitSeries`.

## Formalization notes

See `InfiniteRowPyramid.lean` and `InfiniteAztecPyramid.lean`.
-/

public section

namespace Papers.arxiv_1810_03699

open Combinatorics Matrix TauCeti

namespace InfAztecPyramidPartition

/-! ### 1. Truncation Bijection Between $AD_\infty$ and Finite $AD_k$ -/

private lemma isInterRowStable_truncRow {k : ℕ} (P : InfAztecPyramidPartition) (hs : P.IsSimple)
    (hb : P.IsTruncatableAt k) : AztecPyramidPartition.IsInterRowStable (truncRow P hb) := by
  rw [AztecPyramidPartition.isInterRowStable_iff]; intro h j i hi
  let r' : AztecRowIndex k := ⟨⟨h.1 + 1, by have := h.2; omega⟩, ⟨j.1, by dsimp only; omega⟩⟩
  have hr'_eq : aztecRowToInf k r' = ⟨h.1 + 1, j⟩ :=
    aztecRowToInf_mk k ⟨h.1 + 1, by have := h.2; omega⟩ ⟨j.1, by dsimp only; omega⟩
  have hr' : aztecRowToInf k r' ∈ P.alteredRows := by
    by_contra hnot; have hmt : i ∈ (truncRow P hb r').whiteRemoved := hi
    rw [truncRow_neg P hb hnot, RowPyramidPartition.empty_whiteRemoved] at hmt
    exact Finset.notMem_empty _ hmt
  have hmem' : i ∈ (truncRow P hb r').whiteRemoved := hi
  rw [truncRow_pos P hb hr', RowPyramidPartition.mem_ofInterval_whiteRemoved] at hmem'
  have step : ∀ (j0 : Fin (h.1 + 1)),
      (∀ p, (⟨h.1 + 1, j⟩, p) ∈ P.evenRemoved → (⟨h.1, j0⟩, p) ∈ P.oddRemoved) →
      (⟨i.1, by have := i.2; omega⟩ : Fin (k - h.1 - 1)) ∈
        (truncRow P hb ⟨⟨h.1, by have := h.2; omega⟩, j0⟩).blackRemoved := by
    intro j0 himp
    rcases ends_le_of_inter_inf hs hr' (fun p hp ↦ himp p (hr'_eq ▸ hp)) with ⟨hr0, hl0, _⟩
    let r0 : AztecRowIndex k := ⟨⟨h.1, by have := h.2; omega⟩, j0⟩
    have hr0_eq : aztecRowToInf k r0 = ⟨h.1, j0⟩ :=
      aztecRowToInf_mk k ⟨h.1, by have := h.2; omega⟩ j0
    have hr0' : aztecRowToInf k r0 ∈ P.alteredRows := hr0_eq.symm ▸ hr0
    have hrow := rowInfPartition_congr P hr0' hr0 hr0_eq
    have hb_eq : k - (h.1 + 1) - (P.rowInfPartition hr').rightRemaining ≤
        k - r0.1.1 - (P.rowInfPartition hr0).rightRemaining - 1 := by
      change k - (h.1 + 1) - _ ≤ k - h.1 - _ - 1; omega
    change (⟨i.1, by have := i.2; omega⟩ : Fin (k - r0.1.1 - 1)) ∈ (truncRow P hb r0).blackRemoved
    rw [truncRow_pos P hb hr0', RowPyramidPartition.mem_ofInterval_blackRemoved, hrow]
    exact ⟨le_trans hl0 hmem'.1, lt_of_lt_of_le hmem'.2 hb_eq⟩
  exact ⟨fun hj1 ↦ step ⟨j.1 - 1, by have := j.2; omega⟩
      (fun p hp ↦ (P.is_inter_stable h.1 j p hp).1 hj1),
    fun hj2 ↦ step ⟨j.1, by omega⟩ (fun p hp ↦ (P.is_inter_stable h.1 j p hp).2 hj2)⟩

private noncomputable def finRowToInf {k : ℕ} (Pk : AztecPyramidPartition k)
    (hm : HasMinTwoWhiteRemoved Pk) (rInf : InfAztecRowIndex)
    (hrInf : rInf ∈ Pk.alteredRows.map (aztecRowToInf k)) : InfRowPyramidPartition :=
  let h := mem_map_aztecRowToInf_iff.mp hrInf
  InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction ⟨⟨rInf.1, h.choose⟩, rInf.2⟩)
    (hasMinTwoWhiteRemoved_mp hm h.choose_spec)

private lemma finRowToInf_mk {k : ℕ} (Pk : AztecPyramidPartition k)
    (hm : HasMinTwoWhiteRemoved Pk) {h : ℕ} (hlt : h < k) (j : Fin (h + 1))
    (hr : (⟨⟨h, hlt⟩, j⟩ : AztecRowIndex k) ∈ Pk.alteredRows)
    (hrInf : (⟨h, j⟩ : InfAztecRowIndex) ∈ Pk.alteredRows.map (aztecRowToInf k)) :
    finRowToInf Pk hm ⟨h, j⟩ hrInf = InfRowPyramidPartition.infRowOfFin
      (Pk.rowRestriction ⟨⟨h, hlt⟩, j⟩) (hasMinTwoWhiteRemoved_mp hm hr) := rfl

private lemma finRowToInf_eq {k : ℕ} (Pk : AztecPyramidPartition k)
    (hm : HasMinTwoWhiteRemoved Pk) {r : AztecRowIndex k} (hr : r ∈ Pk.alteredRows)
    (hrInf : aztecRowToInf k r ∈ Pk.alteredRows.map (aztecRowToInf k)) :
    finRowToInf Pk hm (aztecRowToInf k r) hrInf = InfRowPyramidPartition.infRowOfFin
      (Pk.rowRestriction r) (hasMinTwoWhiteRemoved_mp hm hr) := by
  rcases r with ⟨⟨h, hlt⟩, j⟩; have hmk := aztecRowToInf_mk k ⟨h, hlt⟩ j
  have h1 : finRowToInf Pk hm (aztecRowToInf k ⟨⟨h, hlt⟩, j⟩) hrInf =
      finRowToInf Pk hm ⟨h, j⟩ (hmk ▸ hrInf) := by
    generalize hmk ▸ hrInf = h2; revert hrInf h2; rw [hmk]; intro _ _; rfl
  exact h1.trans (finRowToInf_mk Pk hm hlt j hr (hmk ▸ hrInf))

private lemma mem_white_of_eq_ofInterval {L l r : ℕ} {Q : RowPyramidPartition L}
    {hlr : l < r} {hrL : r ≤ L} (hQ : Q = RowPyramidPartition.ofInterval L l r hlr hrL)
    {x : Fin L} (hx : l ≤ x.1 ∧ x.1 < r) : x ∈ Q.whiteRemoved := by
  subst hQ; exact (RowPyramidPartition.mem_ofInterval_whiteRemoved L l r hlr hrL x).mpr hx

private lemma mem_black_of_eq_ofInterval {L l r : ℕ} {Q : RowPyramidPartition L}
    {hlr : l < r} {hrL : r ≤ L} (hQ : Q = RowPyramidPartition.ofInterval L l r hlr hrL)
    {i : Fin (L - 1)} (hi : i ∈ Q.blackRemoved) : l ≤ i.1 ∧ i.1 < r - 1 := by
  subst hQ; exact (RowPyramidPartition.mem_ofInterval_blackRemoved L l r hlr hrL i).mp hi

private lemma ofFiniteAztec_inter_step {k : ℕ} (Pk : AztecPyramidPartition k) (hs : Pk.IsSimple)
    (hm : HasMinTwoWhiteRemoved Pk) {h : ℕ} (hlt' : h + 1 < k) (j : Fin (h + 2))
    (hr' : (⟨h + 1, j⟩ : InfAztecRowIndex) ∈ Pk.alteredRows.map (aztecRowToInf k))
    (j0 : Fin (h + 1)) (himp : ∀ i : Fin (k - (h + 1)),
      i ∈ (Pk.rowRestriction ⟨⟨h + 1, hlt'⟩, j⟩).whiteRemoved → (⟨i.1, by have := i.2; omega⟩ :
        Fin (k - h - 1)) ∈ (Pk.rowRestriction ⟨⟨h, by omega⟩, j0⟩).blackRemoved) :
    ∃ hr0 : (⟨h, j0⟩ : InfAztecRowIndex) ∈ Pk.alteredRows.map (aztecRowToInf k),
      (finRowToInf Pk hm ⟨h + 1, j⟩ hr').whiteRemoved ⊆
        (finRowToInf Pk hm ⟨h, j0⟩ hr0).blackRemoved := by
  let r' : AztecRowIndex k := ⟨⟨h + 1, hlt'⟩, j⟩
  have hr'k : r' ∈ Pk.alteredRows := (mem_map_aztecRowToInf_iff.mp hr').choose_spec
  rcases InfRowPyramidPartition.infRowOfFin_spec ((AztecPyramidPartition.isSimple_iff Pk).mp hs r')
      (hasMinTwoWhiteRemoved_mp hm hr'k) with ⟨hS', hb', _, hlr', _, hQr'⟩
  have hb'_eq : (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r')
      (hasMinTwoWhiteRemoved_mp hm hr'k)).leftRemaining +
      (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r')
      (hasMinTwoWhiteRemoved_mp hm hr'k)).rightRemaining + 2 ≤ k - (h + 1) := hb'
  have hlr'_eq : (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r')
      (hasMinTwoWhiteRemoved_mp hm hr'k)).leftRemaining < k - (h + 1) -
      (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r')
      (hasMinTwoWhiteRemoved_mp hm hr'k)).rightRemaining := hlr'
  have hwL : (⟨(InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r')
      (hasMinTwoWhiteRemoved_mp hm hr'k)).leftRemaining,
      by change _ < k - (h + 1); omega⟩ : Fin (k - r'.1.1)) ∈
      (Pk.rowRestriction r').whiteRemoved := mem_white_of_eq_ofInterval hQr' ⟨le_rfl, hlr'⟩
  have hwR : (⟨k - (h + 1) - (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r')
      (hasMinTwoWhiteRemoved_mp hm hr'k)).rightRemaining - 1,
      by change _ < k - (h + 1); omega⟩ : Fin (k - r'.1.1)) ∈
      (Pk.rowRestriction r').whiteRemoved := mem_white_of_eq_ofInterval hQr'
      ⟨by change _ ≤ k - (h + 1) - _ - 1; omega,
       by change k - (h + 1) - _ - 1 < k - (h + 1) - _; omega⟩
  have hbL := himp _ hwL; have hbR := himp _ hwR
  let r0 : AztecRowIndex k := ⟨⟨h, Nat.lt_of_succ_lt hlt'⟩, j0⟩
  have hr0k : r0 ∈ Pk.alteredRows := (AztecPyramidPartition.mem_alteredRows_iff Pk r0).mpr
    ((RowPyramidPartition.isAltered_iff _).mpr ⟨_, ((Pk.rowRestriction r0).is_stable _ hbL).1⟩)
  have hr0 : (⟨h, j0⟩ : InfAztecRowIndex) ∈ Pk.alteredRows.map (aztecRowToInf k) :=
    mem_map_aztecRowToInf_iff.mpr ⟨Nat.lt_of_succ_lt hlt', hr0k⟩
  refine ⟨hr0, ?_⟩
  rcases InfRowPyramidPartition.infRowOfFin_spec ((AztecPyramidPartition.isSimple_iff Pk).mp hs r0)
      (hasMinTwoWhiteRemoved_mp hm hr0k) with ⟨hS0, _, _, _, _, hQr0⟩
  have hL0 := mem_black_of_eq_ofInterval hQr0 hbL; have hR0 := mem_black_of_eq_ofInterval hQr0 hbR
  change (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r0)
      (hasMinTwoWhiteRemoved_mp hm hr0k)).leftRemaining ≤ _ ∧ _ at hL0
  change _ ∧ _ < k - h - (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r0)
      (hasMinTwoWhiteRemoved_mp hm hr0k)).rightRemaining - 1 at hR0
  dsimp only at hL0 hR0
  rw [finRowToInf_mk Pk hm hlt' j hr'k hr', finRowToInf_mk Pk hm _ j0 hr0k hr0]; intro ⟨b, n⟩ hp
  rw [InfRowPyramidPartition.eq_ofEnds_of_isSimple hS',
    InfRowPyramidPartition.mem_ofEnds_whiteRemoved] at hp
  rw [InfRowPyramidPartition.eq_ofEnds_of_isSimple hS0,
    InfRowPyramidPartition.mem_ofEnds_blackRemoved]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega

private noncomputable def ofFiniteAztec {k : ℕ} (Pk : AztecPyramidPartition k)
    (hs : Pk.IsSimple) (hm : HasMinTwoWhiteRemoved Pk) : InfAztecPyramidPartition :=
  ofAlteredRows (Pk.alteredRows.map (aztecRowToInf k)) (finRowToInf Pk hm)
    (fun h j hr' ↦ have hlt' : h + 1 < k := (mem_map_aztecRowToInf_iff.mp hr').choose
      have hinter := (AztecPyramidPartition.isInterRowStable_iff _).mp
        Pk.isInterRowStable_rowRestriction ⟨h, by omega⟩ j
      ⟨fun hj1 ↦ ofFiniteAztec_inter_step Pk hs hm hlt' j hr' ⟨j.1 - 1, by omega⟩
          (fun i hi ↦ (hinter i hi).1 hj1),
       fun hj2 ↦ ofFiniteAztec_inter_step Pk hs hm hlt' j hr' ⟨j.1, by omega⟩
          (fun i hi ↦ (hinter i hi).2 hj2)⟩)

private lemma alteredRows_ofFiniteAztec {k : ℕ} (Pk : AztecPyramidPartition k)
    (hs : Pk.IsSimple) (hm : HasMinTwoWhiteRemoved Pk) :
    (ofFiniteAztec Pk hs hm).alteredRows = Pk.alteredRows.map (aztecRowToInf k) :=
  alteredRows_ofAlteredRows _ _ _

private lemma truncRow_isSimple {k : ℕ} (P : InfAztecPyramidPartition) (hs : P.IsSimple)
    (hb : P.IsTruncatableAt k) : (AztecPyramidPartition.ofRowPartitions (truncRow P hb)
      (isInterRowStable_truncRow P hs hb)).IsSimple := by
  classical rw [AztecPyramidPartition.isSimple_ofRowPartitions]; intro r
  by_cases hrInf : aztecRowToInf k r ∈ P.alteredRows
  · rw [truncRow_pos P hb hrInf]; exact RowPyramidPartition.isSimple_ofInterval _ _ _ _ _
  · rw [truncRow_neg P hb hrInf]; exact RowPyramidPartition.isSimple_empty _

private lemma truncRow_hasMinTwo {k : ℕ} (P : InfAztecPyramidPartition) (hs : P.IsSimple)
    (hb : P.IsTruncatableAt k) : HasMinTwoWhiteRemoved (AztecPyramidPartition.ofRowPartitions
      (truncRow P hb) (isInterRowStable_truncRow P hs hb)) := by
  classical rw [hasMinTwoWhiteRemoved_iff]; intro r hr
  rw [AztecPyramidPartition.mem_alteredRows_iff,
    AztecPyramidPartition.rowRestriction_ofRowPartitions] at hr
  rw [AztecPyramidPartition.rowRestriction_ofRowPartitions]
  by_cases hrInf : aztecRowToInf k r ∈ P.alteredRows
  · rw [truncRow_pos P hb hrInf, RowPyramidPartition.ofInterval_whiteRemoved_card]
    have hbk := isTruncatableAt_mp hb hrInf
    have hsum := (P.rowInfPartition hrInf).leftRemaining_add_rightRemaining
    have hfst := aztecRowToInf_fst k r; omega
  · rw [truncRow_neg P hb hrInf] at hr
    exact False.elim ((RowPyramidPartition.isAltered_iff_ne_empty _).mp hr rfl)

private lemma ofFiniteAztec_isSimple {k : ℕ} (Pk : AztecPyramidPartition k)
    (hs : Pk.IsSimple) (hm : HasMinTwoWhiteRemoved Pk) : (ofFiniteAztec Pk hs hm).IsSimple := by
  rw [isSimple_iff]; intro rInf hrInf
  rcases mem_map_aztecRowToInf_iff.mp (alteredRows_ofFiniteAztec Pk hs hm ▸ hrInf) with ⟨hlt, hrk⟩
  have hrow : (ofFiniteAztec Pk hs hm).rowInfPartition hrInf = InfRowPyramidPartition.infRowOfFin
      (Pk.rowRestriction ⟨⟨rInf.1, hlt⟩, rInf.2⟩) (hasMinTwoWhiteRemoved_mp hm hrk) :=
    (rowInfPartition_ofAlteredRows _ _ _ hrInf).trans (by rcases rInf with ⟨h, j⟩; rfl)
  rw [hrow]; exact (InfRowPyramidPartition.infRowOfFin_spec
    ((AztecPyramidPartition.isSimple_iff Pk).mp hs _) (hasMinTwoWhiteRemoved_mp hm hrk)).1

private lemma ofFiniteAztec_isTruncatableAt {k : ℕ} (Pk : AztecPyramidPartition k)
    (hs : Pk.IsSimple) (hm : HasMinTwoWhiteRemoved Pk) :
    (ofFiniteAztec Pk hs hm).IsTruncatableAt k := by
  rw [isTruncatableAt_iff]; intro rInf hrInf
  rcases mem_map_aztecRowToInf_iff.mp (alteredRows_ofFiniteAztec Pk hs hm ▸ hrInf) with ⟨hlt, hrk⟩
  let r : AztecRowIndex k := ⟨⟨rInf.1, hlt⟩, rInf.2⟩
  let R := InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r)
    (hasMinTwoWhiteRemoved_mp hm hrk)
  have hrow : (ofFiniteAztec Pk hs hm).rowInfPartition hrInf = R :=
    (rowInfPartition_ofAlteredRows _ _ _ hrInf).trans (by rcases rInf with ⟨h, j⟩; rfl)
  rcases InfRowPyramidPartition.infRowOfFin_spec ((AztecPyramidPartition.isSimple_iff Pk).mp hs r)
    (hasMinTwoWhiteRemoved_mp hm hrk) with ⟨_, hb, _⟩
  have hsum := R.leftRemaining_add_rightRemaining
  change R.leftRemaining + R.rightRemaining + 2 ≤ k - rInf.1 at hb
  rw [hrow]; change rInf.1 + R.remainingWhite + 2 ≤ k; omega

private lemma truncEquiv_left_inv (k : ℕ)
    (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k }) :
    (⟨ofFiniteAztec (AztecPyramidPartition.ofRowPartitions (truncRow P.1 P.2.2)
        (isInterRowStable_truncRow P.1 P.2.1 P.2.2)) (truncRow_isSimple P.1 P.2.1 P.2.2)
        (truncRow_hasMinTwo P.1 P.2.1 P.2.2),
      ofFiniteAztec_isSimple _ _ _, ofFiniteAztec_isTruncatableAt _ _ _⟩ :
        { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k }) = P := by
  classical
  let Pk := AztecPyramidPartition.ofRowPartitions (truncRow P.1 P.2.2)
    (isInterRowStable_truncRow P.1 P.2.1 P.2.2)
  have hS := truncRow_isSimple P.1 P.2.1 P.2.2; have hm := truncRow_hasMinTwo P.1 P.2.1 P.2.2
  have hA : (ofFiniteAztec Pk hS hm).alteredRows = P.1.alteredRows := by
    rw [alteredRows_ofFiniteAztec]; ext rInf; rw [mem_map_aztecRowToInf_iff]
    refine ⟨fun ⟨hlt, hr⟩ ↦ ?_, fun hrInf ↦ ?_⟩
    · rw [AztecPyramidPartition.mem_alteredRows_iff,
        AztecPyramidPartition.rowRestriction_ofRowPartitions] at hr
      by_cases hmem : aztecRowToInf k ⟨⟨rInf.1, hlt⟩, rInf.2⟩ ∈ P.1.alteredRows
      · rwa [aztecRowToInf_mk] at hmem
      · rw [truncRow_neg P.1 P.2.2 hmem] at hr
        exact False.elim ((RowPyramidPartition.isAltered_iff_ne_empty _).mp hr rfl)
    · have hbk := isTruncatableAt_mp P.2.2 hrInf
      have hr' : aztecRowToInf k ⟨⟨rInf.1, by omega⟩, rInf.2⟩ ∈ P.1.alteredRows := by
        simpa only [aztecRowToInf_mk] using hrInf
      refine ⟨by omega, ?_⟩
      rw [AztecPyramidPartition.mem_alteredRows_iff,
        AztecPyramidPartition.rowRestriction_ofRowPartitions, truncRow_pos P.1 P.2.2 hr']
      exact RowPyramidPartition.isAltered_ofInterval _ _ _ _ _
  ext1; refine ext_rowInfPartition hA fun rInf hrInf ↦ ?_
  have hrP : rInf ∈ P.1.alteredRows := hA ▸ hrInf
  have hbk0 := isTruncatableAt_mp P.2.2 hrP
  let r : AztecRowIndex k := ⟨⟨rInf.1, by omega⟩, rInf.2⟩
  have hr_eq : aztecRowToInf k r = rInf := aztecRowToInf_mk k ⟨rInf.1, by omega⟩ rInf.2
  have hr' : aztecRowToInf k r ∈ P.1.alteredRows := hr_eq ▸ hrP
  have hrk : r ∈ Pk.alteredRows := by
    rw [AztecPyramidPartition.mem_alteredRows_iff,
      AztecPyramidPartition.rowRestriction_ofRowPartitions, truncRow_pos P.1 P.2.2 hr']
    exact RowPyramidPartition.isAltered_ofInterval _ _ _ _ _
  have hrow_eq : (ofFiniteAztec Pk hS hm).rowInfPartition hrInf = InfRowPyramidPartition.infRowOfFin
      (Pk.rowRestriction r) (hasMinTwoWhiteRemoved_mp hm hrk) :=
    (rowInfPartition_congr _ hrInf (hr_eq ▸ hrInf) hr_eq.symm).trans
      ((rowInfPartition_ofAlteredRows _ _ _ (hr_eq ▸ hrInf)).trans
        (finRowToInf_eq Pk hm hrk (alteredRows_ofFiniteAztec Pk hS hm ▸ (hr_eq ▸ hrInf))))
  rw [hrow_eq]; have h2_r := hasMinTwoWhiteRemoved_mp hm hrk
  rcases InfRowPyramidPartition.infRowOfFin_spec ((AztecPyramidPartition.isSimple_iff Pk).mp hS r)
    h2_r with ⟨hS_inf, _, _, hlr, hrL, hInt⟩
  have hbk := isTruncatableAt_mp P.2.2 hr'
  have hsum := (P.1.rowInfPartition hr').leftRemaining_add_rightRemaining
  have hfst := aztecRowToInf_fst k r
  have hInt' := (truncRow_pos P.1 P.2.2 hr').symm.trans
    ((AztecPyramidPartition.rowRestriction_ofRowPartitions _ _ r).symm.trans hInt)
  rcases (RowPyramidPartition.ofInterval_eq_iff (by omega) (by omega) hlr hrL).mp hInt' with
    ⟨hl_eq, hr_eq'⟩
  have hinf_eq : InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r) h2_r =
      P.1.rowInfPartition hr' := by
    rw [InfRowPyramidPartition.eq_ofEnds_of_isSimple hS_inf, ← hl_eq,
      show (InfRowPyramidPartition.infRowOfFin (Pk.rowRestriction r) h2_r).rightRemaining =
        (P.1.rowInfPartition hr').rightRemaining by omega]
    exact (InfRowPyramidPartition.eq_ofEnds_of_isSimple ((isSimple_iff P.1).mp P.2.1 _ hr')).symm
  exact hinf_eq.trans (rowInfPartition_congr P.1 hr' hrP hr_eq)

private lemma truncEquiv_right_inv (k : ℕ)
    (Pk : { Pk : AztecPyramidPartition k // Pk.IsSimple ∧ HasMinTwoWhiteRemoved Pk }) :
    (⟨AztecPyramidPartition.ofRowPartitions (truncRow (ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2)
          (ofFiniteAztec_isTruncatableAt Pk.1 Pk.2.1 Pk.2.2))
        (isInterRowStable_truncRow (ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2) (ofFiniteAztec_isSimple
          Pk.1 Pk.2.1 Pk.2.2) (ofFiniteAztec_isTruncatableAt Pk.1 Pk.2.1 Pk.2.2)),
      truncRow_isSimple _ (ofFiniteAztec_isSimple _ _ _) (ofFiniteAztec_isTruncatableAt _ _ _),
      truncRow_hasMinTwo _ (ofFiniteAztec_isSimple _ _ _) (ofFiniteAztec_isTruncatableAt _ _ _)⟩ :
        { Pk : AztecPyramidPartition k // Pk.IsSimple ∧ HasMinTwoWhiteRemoved Pk }) = Pk := by
  classical ext1; refine AztecPyramidPartition.ext_rowRestriction fun r ↦ ?_
  rw [AztecPyramidPartition.rowRestriction_ofRowPartitions]
  have hmem_iff : aztecRowToInf k r ∈ (ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2).alteredRows ↔
      r ∈ Pk.1.alteredRows := by rw [alteredRows_ofFiniteAztec, Finset.mem_map' (aztecRowToInf k)]
  by_cases hrInf : aztecRowToInf k r ∈ (ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2).alteredRows
  · have hrk := hmem_iff.mp hrInf
    have hrow : (ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2).rowInfPartition hrInf =
        InfRowPyramidPartition.infRowOfFin (Pk.1.rowRestriction r)
          (hasMinTwoWhiteRemoved_mp Pk.2.2 hrk) := (rowInfPartition_ofAlteredRows _ _ _ hrInf).trans
        (finRowToInf_eq Pk.1 Pk.2.2 hrk (alteredRows_ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2 ▸ hrInf))
    rcases InfRowPyramidPartition.infRowOfFin_spec ((AztecPyramidPartition.isSimple_iff Pk.1).mp
      Pk.2.1 r) (hasMinTwoWhiteRemoved_mp Pk.2.2 hrk) with ⟨_, _, _, hlr, hrL, hQr⟩
    rw [truncRow_pos _ _ hrInf, hQr, RowPyramidPartition.ofInterval_eq_iff]
    exact ⟨congrArg InfRowPyramidPartition.leftRemaining hrow,
      congrArg (fun x ↦ k - r.1.1 - x.rightRemaining) hrow⟩
  · have hrk : r ∉ Pk.1.alteredRows := fun h ↦ hrInf (hmem_iff.mpr h)
    rw [truncRow_neg _ _ hrInf]; rw [AztecPyramidPartition.mem_alteredRows_iff,
      RowPyramidPartition.isAltered_iff_ne_empty, not_not] at hrk; exact hrk.symm

/-- Truncation bijection between `k`-truncatable simple partitions of `AD_∞` and simple partitions
of `AD_k` having at least two white stones removed in every altered row. -/
noncomputable def truncEquiv (k : ℕ) :
    { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k } ≃
      { Pk : AztecPyramidPartition k // Pk.IsSimple ∧ HasMinTwoWhiteRemoved Pk } where
  toFun P := ⟨AztecPyramidPartition.ofRowPartitions (truncRow P.1 P.2.2)
    (isInterRowStable_truncRow P.1 P.2.1 P.2.2),
    truncRow_isSimple P.1 P.2.1 P.2.2, truncRow_hasMinTwo P.1 P.2.1 P.2.2⟩
  invFun Pk := ⟨ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2,
    ofFiniteAztec_isSimple Pk.1 Pk.2.1 Pk.2.2, ofFiniteAztec_isTruncatableAt Pk.1 Pk.2.1 Pk.2.2⟩
  left_inv := truncEquiv_left_inv k
  right_inv := truncEquiv_right_inv k

private lemma truncEquiv_apply_coe (k : ℕ)
    (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k }) :
    (truncEquiv k P).1 = AztecPyramidPartition.ofRowPartitions (truncRow P.1 P.2.2)
      (isInterRowStable_truncRow P.1 P.2.1 P.2.2) := rfl

private lemma truncEquiv_symm_apply_coe (k : ℕ)
    (Pk : { Pk : AztecPyramidPartition k // Pk.IsSimple ∧ HasMinTwoWhiteRemoved Pk }) :
    ((truncEquiv k).symm Pk).1 = ofFiniteAztec Pk.1 Pk.2.1 Pk.2.2 := rfl

theorem alteredRows_truncEquiv (k : ℕ)
    (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k }) :
    ((truncEquiv k P).1.alteredRows.map (aztecRowToInf k)) = P.1.alteredRows := by
  have h := congrArg (fun x ↦ x.1.alteredRows) ((truncEquiv k).left_inv P)
  change ((truncEquiv k).symm (truncEquiv k P)).1.alteredRows = P.1.alteredRows at h
  rwa [truncEquiv_symm_apply_coe, alteredRows_ofFiniteAztec] at h

/-- `truncEquiv` preserves `alteredRowsEven`, `alteredRowsOdd`, `alteredRows.card`, `height`,
`heightEven`, `heightOdd`, `remainingWhiteInAltered`, `remainingWhiteEven`, and
`remainingYellowOdd`. -/
theorem stats_truncEquiv (k : ℕ)
    (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k }) :
    let Pk := (truncEquiv k P).1
    Pk.alteredRowsEven.map (aztecRowToInf k) = P.1.alteredRowsEven ∧
      Pk.alteredRowsOdd.map (aztecRowToInf k) = P.1.alteredRowsOdd ∧
      Pk.alteredRows.card = P.1.alteredRows.card ∧
      Pk.alteredRowsEven.card = P.1.alteredRowsEven.card ∧
      Pk.alteredRowsOdd.card = P.1.alteredRowsOdd.card ∧ Pk.height = P.1.height ∧
      Pk.heightEven = P.1.heightEven ∧ Pk.heightOdd = P.1.heightOdd ∧
      Pk.remainingWhiteInAltered = P.1.remainingWhiteInAltered ∧
      Pk.remainingWhiteEven = P.1.remainingWhiteEven ∧
      Pk.remainingYellowOdd = P.1.remainingYellowOdd := by
  classical intro Pk; have hA := alteredRows_truncEquiv k P
  have hfilt : ∀ (q : ℕ → Prop) [DecidablePred q],
      (Pk.alteredRows.filter fun r ↦ q r.1.1).map (aztecRowToInf k) =
        P.1.alteredRows.filter fun r ↦ q r.1 := by
    intro q _; ext rInf; simp only [← hA, Finset.mem_map, Finset.mem_filter]; refine ⟨?_, ?_⟩
    · rintro ⟨r, ⟨hrA, hq⟩, rfl⟩; exact ⟨⟨r, hrA, rfl⟩, by rw [aztecRowToInf_fst]; exact hq⟩
    · rintro ⟨⟨r, hrA, rfl⟩, hq⟩
      exact ⟨r, ⟨hrA, by rw [aztecRowToInf_fst] at hq; exact hq⟩, rfl⟩
  have hAE : Pk.alteredRowsEven.map (aztecRowToInf k) = P.1.alteredRowsEven := by
    rw [AztecPyramidPartition.alteredRowsEven_def, alteredRowsEven_def]; exact hfilt Even
  have hAO : Pk.alteredRowsOdd.map (aztecRowToInf k) = P.1.alteredRowsOdd := by
    rw [AztecPyramidPartition.alteredRowsOdd_def, alteredRowsOdd_def]; exact hfilt Odd
  have hrow : ∀ (r : AztecRowIndex k) (hr : aztecRowToInf k r ∈ P.1.alteredRows),
      (Pk.rowRestriction r).remainingWhite = (P.1.rowInfPartition hr).remainingWhite := by
    intro r hr; change ((truncEquiv k P).1.rowRestriction r).remainingWhite = _
    rw [truncEquiv_apply_coe, AztecPyramidPartition.rowRestriction_ofRowPartitions,
      truncRow_pos P.1 P.2.2 hr, RowPyramidPartition.ofInterval_remainingWhite]
    have hbk := isTruncatableAt_mp P.2.2 hr
    have hsum := (P.1.rowInfPartition hr).leftRemaining_add_rightRemaining
    have hfst := aztecRowToInf_fst k r; omega
  have hsum_rem : ∀ (S : Finset (AztecRowIndex k)) (SInf : Finset InfAztecRowIndex)
      (hmap : S.map (aztecRowToInf k) = SInf) (hsub : SInf ⊆ P.1.alteredRows),
      (∑ r ∈ S, (Pk.rowRestriction r).remainingWhite) =
        ∑ rInf ∈ SInf.attach, (P.1.rowInfPartition (hsub rInf.2)).remainingWhite := by
    intro S SInf hmap hsub
    refine Finset.sum_bij (fun r hr ↦ ⟨aztecRowToInf k r, hmap ▸ Finset.mem_map_of_mem _ hr⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ (aztecRowToInf k).injective (congrArg (fun z ↦ z.1) h))
      (fun rInf _ ↦ by
        have hm2 : rInf.1 ∈ S.map (aztecRowToInf k) := hmap.symm ▸ rInf.2
        rcases Finset.mem_map.mp hm2 with ⟨r, hr, heq⟩; exact ⟨r, hr, Subtype.ext heq⟩)
      (fun r hr ↦ hrow r (hsub (hmap ▸ Finset.mem_map_of_mem _ hr)))
  refine ⟨hAE, hAO, by rw [← hA, Finset.card_map], by rw [← hAE, Finset.card_map],
    by rw [← hAO, Finset.card_map],
    by rw [AztecPyramidPartition.height_def, height_def, ← hA, Finset.sum_map]
       exact Finset.sum_congr rfl fun r _ ↦ (aztecRowToInf_fst k r).symm,
    by rw [AztecPyramidPartition.heightEven_def, heightEven_def, ← hAE, Finset.sum_map]
       exact Finset.sum_congr rfl fun r _ ↦ (aztecRowToInf_fst k r).symm,
    by rw [AztecPyramidPartition.heightOdd_def, heightOdd_def, ← hAO, Finset.sum_map]
       exact Finset.sum_congr rfl fun r _ ↦ (aztecRowToInf_fst k r).symm,
    by rw [AztecPyramidPartition.remainingWhiteInAltered_def, remainingWhiteInAltered_def]
       exact hsum_rem Pk.alteredRows P.1.alteredRows hA Finset.Subset.rfl,
    by rw [AztecPyramidPartition.remainingWhiteEven_def, remainingWhiteEven_def]
       exact hsum_rem Pk.alteredRowsEven _ (hAE.trans (alteredRowsEven_def P.1))
         (Finset.filter_subset _ _),
    by rw [AztecPyramidPartition.remainingYellowOdd_def, remainingYellowOdd_def]
       exact hsum_rem Pk.alteredRowsOdd _ (hAO.trans (alteredRowsOdd_def P.1))
         (Finset.filter_subset _ _)⟩

/-- For every `k : ℕ`, there are only finitely many `k`-truncatable simple partitions of `AD_∞`. -/
theorem finite_isSimple_and_isTruncatableAt (k : ℕ) :
    { P : InfAztecPyramidPartition | P.IsSimple ∧ P.IsTruncatableAt k }.Finite :=
  ((Set.finite_univ (α := { Pk : AztecPyramidPartition k //
      Pk.IsSimple ∧ HasMinTwoWhiteRemoved Pk })).image
      fun Pk ↦ ((truncEquiv k).symm Pk).1).subset fun _ hP ↦
    ⟨truncEquiv k ⟨_, hP⟩, trivial, congrArg (fun x ↦ x.1) ((truncEquiv k).left_inv ⟨_, hP⟩)⟩

end InfAztecPyramidPartition

/-! ### 2. Limit Series $T$, 4-Color Series, Folding, and Remarks 4.12–4.13 -/

/-- 2-color exponent `(x + h + #alteredRows, x + h)` for a simple partition of `AD_∞`. -/
noncomputable def infAztec2Deg (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm
  ![P.1.remainingWhiteInAltered + P.1.height + P.1.alteredRows.card,
    P.1.remainingWhiteInAltered + P.1.height]

@[simp, grind =] theorem infAztec2Deg_zero (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    infAztec2Deg P 0 = P.1.remainingWhiteInAltered + P.1.height + P.1.alteredRows.card := by rfl

@[simp, grind =] theorem infAztec2Deg_one (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    infAztec2Deg P 1 = P.1.remainingWhiteInAltered + P.1.height := by rfl

theorem infAztec2Deg_finite_fibers (d : Fin 2 →₀ ℕ) : (infAztec2Deg ⁻¹' {d}).Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val)
    ((InfAztecPyramidPartition.finite_isSimple_and_isTruncatableAt (d 1 + 2)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨P, hPd, rfl⟩; have hd1 : P.1.remainingWhiteInAltered + P.1.height = d 1 :=
    congrArg (· 1) hPd
  refine ⟨P.2, (InfAztecPyramidPartition.isTruncatableAt_iff _ _).mpr fun r hr ↦ ?_⟩
  have hle := P.1.row_height_add_remainingWhite_le hr; omega

/-- Conifold limit partition generating series `T` over simple partitions of `AD_∞`. -/
noncomputable def conifoldLimitT (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  partitionGenSeries R infAztec2Deg infAztec2Deg_finite_fibers

theorem conifoldLimitT_def (R : Type*) [Semiring R] :
    conifoldLimitT R = partitionGenSeries R infAztec2Deg infAztec2Deg_finite_fibers := by rfl

theorem hasSum_conifoldLimitT (R : Type*) [Semiring R] :
    @HasSum (MvPowerSeries (Fin 2) R) { P : InfAztecPyramidPartition // P.IsSimple } _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 2) R ⊥)
      (fun P ↦ MvPowerSeries.monomial (infAztec2Deg P) (1 : R)) (conifoldLimitT R)
      (SummationFilter.unconditional _) :=
  hasSum_partitionGenSeries R infAztec2Deg infAztec2Deg_finite_fibers

theorem tsum_conifoldLimitT (R : Type*) [Semiring R] :
    @tsum (MvPowerSeries (Fin 2) R) { P : InfAztecPyramidPartition // P.IsSimple } _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 2) R ⊥)
      (fun P ↦ MvPowerSeries.monomial (infAztec2Deg P) (1 : R))
      (SummationFilter.unconditional _) = conifoldLimitT R :=
  tsum_monomial_eq_partitionGenSeries R infAztec2Deg infAztec2Deg_finite_fibers

/-- 4-color exponent `(x₂ + h₂ + #R₂, x₁ + h₁ + #R₁, x₂ + h₂, x₁ + h₁)` on simple partitions of
`AD_∞^(4)`. -/
noncomputable def infAztec4Deg (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
  ![P.1.remainingYellowOdd + P.1.heightOdd + P.1.alteredRowsOdd.card,
    P.1.remainingWhiteEven + P.1.heightEven + P.1.alteredRowsEven.card,
    P.1.remainingYellowOdd + P.1.heightOdd, P.1.remainingWhiteEven + P.1.heightEven]

@[simp, grind =] theorem infAztec4Deg_zero (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    infAztec4Deg P 0 = P.1.remainingYellowOdd + P.1.heightOdd + P.1.alteredRowsOdd.card := by rfl

@[simp, grind =] theorem infAztec4Deg_one (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    infAztec4Deg P 1 = P.1.remainingWhiteEven + P.1.heightEven + P.1.alteredRowsEven.card := by rfl

@[simp, grind =] theorem infAztec4Deg_two (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    infAztec4Deg P 2 = P.1.remainingYellowOdd + P.1.heightOdd := by rfl

@[simp, grind =] theorem infAztec4Deg_three (P : { P : InfAztecPyramidPartition // P.IsSimple }) :
    infAztec4Deg P 3 = P.1.remainingWhiteEven + P.1.heightEven := by rfl

theorem infAztec4Deg_finite_fibers (d : Fin 4 →₀ ℕ) : (infAztec4Deg ⁻¹' {d}).Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val)
    ((InfAztecPyramidPartition.finite_isSimple_and_isTruncatableAt (d 2 + d 3 + 2)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨P, hPd, rfl⟩
  have hd2 : P.1.remainingYellowOdd + P.1.heightOdd = d 2 := congrArg (· 2) hPd
  have hd3 : P.1.remainingWhiteEven + P.1.heightEven = d 3 := congrArg (· 3) hPd
  have hx := P.1.remainingWhiteEven_add_remainingYellowOdd; have hh := P.1.heightEven_add_heightOdd
  refine ⟨P.2, (InfAztecPyramidPartition.isTruncatableAt_iff _ _).mpr fun r hr ↦ ?_⟩
  have hle := P.1.row_height_add_remainingWhite_le hr; omega

/-- 4-color `F_0` limit partition generating series over simple partitions of `AD_∞^(4)`. -/
noncomputable def f0LimitSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 4) R :=
  partitionGenSeries R infAztec4Deg infAztec4Deg_finite_fibers

theorem f0LimitSeries_def (R : Type*) [Semiring R] :
    f0LimitSeries R = partitionGenSeries R infAztec4Deg infAztec4Deg_finite_fibers := by rfl

theorem hasSum_f0LimitSeries (R : Type*) [Semiring R] :
    @HasSum (MvPowerSeries (Fin 4) R) { P : InfAztecPyramidPartition // P.IsSimple } _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 4) R ⊥)
      (fun P ↦ MvPowerSeries.monomial (infAztec4Deg P) (1 : R)) (f0LimitSeries R)
      (SummationFilter.unconditional _) :=
  hasSum_partitionGenSeries R infAztec4Deg infAztec4Deg_finite_fibers

theorem tsum_f0LimitSeries (R : Type*) [Semiring R] :
    @tsum (MvPowerSeries (Fin 4) R) { P : InfAztecPyramidPartition // P.IsSimple } _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 4) R ⊥)
      (fun P ↦ MvPowerSeries.monomial (infAztec4Deg P) (1 : R))
      (SummationFilter.unconditional _) = f0LimitSeries R :=
  tsum_monomial_eq_partitionGenSeries R infAztec4Deg infAztec4Deg_finite_fibers

/-- Folding `(y₀, y₁) ↦ y₀` and `(y₂, y₃) ↦ y₁` sends `f0LimitSeries R` to `conifoldLimitT R`. -/
theorem rename_f0LimitSeries {R : Type*} [CommSemiring R] :
    MvPowerSeries.rename (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (0 : Fin 2) else 1)
      (f0LimitSeries R) = conifoldLimitT R := by
  refine rename_partitionGenSeries_of_equiv _ infAztec4Deg_finite_fibers
    infAztec2Deg_finite_fibers (Equiv.refl _) fun P ↦ ?_
  have hx := P.1.remainingWhiteEven_add_remainingYellowOdd; have hh := P.1.heightEven_add_heightOdd
  have hc := P.1.alteredRowsEven_card_add_alteredRowsOdd_card
  ext j; rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
  fin_cases j <;> simp <;> omega

private lemma coeff_aztec_trunc_card {K : Type*} (R : Type*) [Semiring R]
    (deg : { P : InfAztecPyramidPartition // P.IsSimple } → (K →₀ ℕ))
    (hfin : ∀ d, (deg ⁻¹' {d}).Finite) (d : K →₀ ℕ) (k : ℕ)
    (q : AztecPyramidPartition k → Prop) [DecidablePred q] (htrunc : ∀ P :
      { P : InfAztecPyramidPartition // P.IsSimple }, deg P = d → P.1.IsTruncatableAt k)
    (hmap : ∀ (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k }),
      deg ⟨P.1, P.2.1⟩ = d ↔ q (InfAztecPyramidPartition.truncEquiv k P).1) :
    MvPowerSeries.coeff d (partitionGenSeries R deg hfin) =
      (((Finset.univ.filter fun Pk : AztecPyramidPartition k ↦
        Pk.IsSimple ∧ InfAztecPyramidPartition.HasMinTwoWhiteRemoved Pk ∧ q Pk).card : ℕ) : R) := by
  classical rw [coeff_partitionGenSeries]; congr 1
  refine Finset.card_bij (fun P hP ↦ (InfAztecPyramidPartition.truncEquiv k ⟨P.1, P.2, htrunc P
      (by simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
        using hP)⟩).1) ?_ ?_ ?_
  · intro P hP; rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hP
    let P' : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.IsTruncatableAt k } :=
      ⟨P.1, P.2, htrunc P hP⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(InfAztecPyramidPartition.truncEquiv k P').2.1,
      (InfAztecPyramidPartition.truncEquiv k P').2.2, (hmap P').mp hP⟩
  · exact fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.1)
      ((InfAztecPyramidPartition.truncEquiv k).injective (Subtype.ext heq)))
  · intro Pk hPk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPk
    rcases hPk with ⟨hs, hm, hq⟩
    let PInf := (InfAztecPyramidPartition.truncEquiv k).symm ⟨Pk, hs, hm⟩
    have happ : (InfAztecPyramidPartition.truncEquiv k PInf).1 = Pk := congrArg (fun x ↦ x.1)
      ((InfAztecPyramidPartition.truncEquiv k).apply_symm_apply ⟨Pk, hs, hm⟩)
    refine ⟨⟨PInf.1, PInf.2.1⟩, ?_, happ⟩
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    exact (hmap PInf).mpr (happ.symm ▸ hq)

/-- For `k ≥ d 1 + 2`, the coefficient of `d` in `conifoldLimitT R` equals the finite count of
simple partitions of `AD_k` with `HasMinTwoWhiteRemoved` and matching transformed exponents. -/
theorem coeff_conifoldLimitT_eq_card_finite (R : Type*) [Semiring R] (d : Fin 2 →₀ ℕ) {k : ℕ}
    (hk : d 1 + 2 ≤ k) : MvPowerSeries.coeff d (conifoldLimitT R) =
      (((Finset.univ.filter fun Pk : AztecPyramidPartition k ↦ Pk.IsSimple ∧
        InfAztecPyramidPartition.HasMinTwoWhiteRemoved Pk ∧
        Pk.remainingWhiteInAltered + Pk.height + Pk.alteredRows.card = d 0 ∧
        Pk.remainingWhiteInAltered + Pk.height = d 1).card : ℕ) : R) := by
  classical
  refine coeff_aztec_trunc_card R infAztec2Deg infAztec2Deg_finite_fibers d k _
    (fun P hP ↦ (InfAztecPyramidPartition.isTruncatableAt_iff _ _).mpr fun r hr ↦ by
      have hd1 : P.1.remainingWhiteInAltered + P.1.height = d 1 := congrArg (· 1) hP
      have hle := P.1.row_height_add_remainingWhite_le hr; omega)
    (fun P ↦ by
      have hst := InfAztecPyramidPartition.stats_truncEquiv k P
      have h1 := hst.2.2.1; have h2 := hst.2.2.2.2.2.1; have h3 := hst.2.2.2.2.2.2.2.2.1
      refine ⟨fun h ↦ ⟨by rw [h3, h2, h1]; exact congrArg (· 0) h,
          by rw [h3, h2]; exact congrArg (· 1) h⟩, fun ⟨h0, h1'⟩ ↦ ?_⟩
      ext i; fin_cases i
      · change infAztec2Deg ⟨P.1, P.2.1⟩ 0 = d 0; rw [infAztec2Deg_zero, ← h3, ← h2, ← h1, h0]
      · change infAztec2Deg ⟨P.1, P.2.1⟩ 1 = d 1; rw [infAztec2Deg_one, ← h3, ← h2, h1'])

/-- For `k ≥ d 2 + d 3 + 2`, the coefficient of `d` in `f0LimitSeries R` equals the finite count of
simple partitions of `AD_k` with `HasMinTwoWhiteRemoved` and matching 4-color exponents. -/
theorem coeff_f0LimitSeries_eq_card_finite (R : Type*) [Semiring R] (d : Fin 4 →₀ ℕ) {k : ℕ}
    (hk : d 2 + d 3 + 2 ≤ k) : MvPowerSeries.coeff d (f0LimitSeries R) =
      (((Finset.univ.filter fun Pk : AztecPyramidPartition k ↦ Pk.IsSimple ∧
        InfAztecPyramidPartition.HasMinTwoWhiteRemoved Pk ∧
        Pk.remainingYellowOdd + Pk.heightOdd + Pk.alteredRowsOdd.card = d 0 ∧
        Pk.remainingWhiteEven + Pk.heightEven + Pk.alteredRowsEven.card = d 1 ∧
        Pk.remainingYellowOdd + Pk.heightOdd = d 2 ∧
        Pk.remainingWhiteEven + Pk.heightEven = d 3).card : ℕ) : R) := by
  classical
  refine coeff_aztec_trunc_card R infAztec4Deg infAztec4Deg_finite_fibers d k _
    (fun P hP ↦ (InfAztecPyramidPartition.isTruncatableAt_iff _ _).mpr fun r hr ↦ by
      have hd2 : P.1.remainingYellowOdd + P.1.heightOdd = d 2 := congrArg (· 2) hP
      have hd3 : P.1.remainingWhiteEven + P.1.heightEven = d 3 := congrArg (· 3) hP
      have hx := P.1.remainingWhiteEven_add_remainingYellowOdd
      have hh := P.1.heightEven_add_heightOdd
      have hle := P.1.row_height_add_remainingWhite_le hr; omega)
    (fun P ↦ by
      have hst := InfAztecPyramidPartition.stats_truncEquiv k P
      have hcE := hst.2.2.2.1; have hcO := hst.2.2.2.2.1
      have hhE := hst.2.2.2.2.2.2.1; have hhO := hst.2.2.2.2.2.2.2.1
      have hxE := hst.2.2.2.2.2.2.2.2.2.1; have hxO := hst.2.2.2.2.2.2.2.2.2.2
      refine ⟨fun h ↦ ⟨by rw [hxO, hhO, hcO]; exact congrArg (· 0) h,
          by rw [hxE, hhE, hcE]; exact congrArg (· 1) h,
          by rw [hxO, hhO]; exact congrArg (· 2) h,
          by rw [hxE, hhE]; exact congrArg (· 3) h⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
      ext i; fin_cases i
      · change infAztec4Deg ⟨P.1, P.2.1⟩ 0 = d 0; rw [infAztec4Deg_zero, ← hxO, ← hhO, ← hcO, h0]
      · change infAztec4Deg ⟨P.1, P.2.1⟩ 1 = d 1; rw [infAztec4Deg_one, ← hxE, ← hhE, ← hcE, h1]
      · change infAztec4Deg ⟨P.1, P.2.1⟩ 2 = d 2; rw [infAztec4Deg_two, ← hxO, ← hhO, h2]
      · change infAztec4Deg ⟨P.1, P.2.1⟩ 3 = d 3; rw [infAztec4Deg_three, ← hxE, ← hhE, h3])

/-- Degree restriction of `infAztec2Deg` to `height = 0` and `alteredRows.card ≤ 1`. -/
noncomputable def heightZeroAztecDeg
    (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.height = 0 ∧ P.alteredRows.card ≤ 1 }) :
    Fin 2 →₀ ℕ := infAztec2Deg ⟨P.1, P.2.1⟩

theorem heightZeroAztecDeg_finite_fibers (d : Fin 2 →₀ ℕ) : (heightZeroAztecDeg ⁻¹' {d}).Finite :=
  Set.Finite.of_finite_image (f := fun P ↦ (⟨P.1, P.2.1⟩ : { P // P.IsSimple }))
    ((infAztec2Deg_finite_fibers d).subset fun _ ⟨_, hP, heq⟩ ↦ heq ▸ hP)
    fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)

/-- Restricting the `AD_∞` generating series to simple partitions with `height = 0` and
`alteredRows.card ≤ 1` recovers `1 + kroneckerLimitS R`. -/
theorem heightZero_partitionGenSeries_eq_one_add_kroneckerLimitS (R : Type*) [Semiring R] :
    partitionGenSeries R heightZeroAztecDeg heightZeroAztecDeg_finite_fibers =
      1 + kroneckerLimitS R := by
  ext d; rw [coeff_partitionGenSeries, map_add]
  by_cases hd0 : d = 0
  · subst hd0
    have hset : (heightZeroAztecDeg_finite_fibers 0).toFinset =
        {⟨InfAztecPyramidPartition.empty, InfAztecPyramidPartition.isSimple_empty,
          InfAztecPyramidPartition.empty_height, by simp⟩} := by
      ext P; rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      refine ⟨fun hP ↦ ?_, fun hP ↦ by subst hP; ext i; fin_cases i <;> simp [heightZeroAztecDeg]⟩
      exact Subtype.ext ((InfAztecPyramidPartition.eq_empty_iff_alteredRows_eq_empty P.1).mpr
        (Finset.card_eq_zero.mp (by
          have h0 := congrArg (· 0) hP
          change heightZeroAztecDeg P 0 = 0 at h0
          rw [show heightZeroAztecDeg P 0 =
            P.1.remainingWhiteInAltered + P.1.height + P.1.alteredRows.card from rfl] at h0
          omega)))
    simp [hset, coeff_kroneckerLimitS]
  · have h1 : MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) R) = 0 := by
      rw [MvPowerSeries.coeff_one, ite_eq_right]; exact fun h ↦ absurd h hd0
    have hcard1 : ∀ P : { P : InfAztecPyramidPartition //
        P.IsSimple ∧ P.height = 0 ∧ P.alteredRows.card ≤ 1 },
        heightZeroAztecDeg P = d → P.1.alteredRows.card = 1 := fun P hP ↦ by
      have hne : P.1.alteredRows ≠ ∅ := fun hA ↦ hd0 (by
        rw [← hP]; ext i; fin_cases i <;> simp [heightZeroAztecDeg,
          (InfAztecPyramidPartition.eq_empty_iff_alteredRows_eq_empty P.1).mpr hA])
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle := P.2.2.2; omega
    rw [h1, zero_add, kroneckerLimitS_def, coeff_partitionGenSeries]; congr 1
    refine Finset.card_bij (fun P hP ↦ InfAztecPyramidPartition.topRowSimpleEquiv
      ⟨P.1, P.2.1, P.2.2.1, hcard1 P (by simpa only [Set.Finite.mem_toFinset, Set.mem_preimage,
        Set.mem_singleton_iff] using hP)⟩) ?_ ?_ ?_
    · intro P hP; rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hP
      let P1 : { P : InfAztecPyramidPartition //
          P.IsSimple ∧ P.height = 0 ∧ P.alteredRows.card = 1 } := ⟨P.1, P.2.1, P.2.2.1, hcard1 P hP⟩
      have hw := InfAztecPyramidPartition.remainingWhite_of_topRowSimpleEquiv P1
      have hrem := InfRowPyramidPartition.remainingWhite_eq_remainingBlack_of_isSimple
        (InfAztecPyramidPartition.topRowSimpleEquiv P1).2
      change InfAztecPyramidPartition.topRowSimpleEquiv P1 ∈
        (infRowSimpleDeg_finite_fibers d).toFinset
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, ← hP]
      ext i; fin_cases i
      · change infRowSimpleDeg (InfAztecPyramidPartition.topRowSimpleEquiv P1) 0 =
          heightZeroAztecDeg P 0
        simp [heightZeroAztecDeg, hw, P.2.2.1, hcard1 P hP]; rfl
      · change infRowSimpleDeg (InfAztecPyramidPartition.topRowSimpleEquiv P1) 1 =
          heightZeroAztecDeg P 1
        simp [heightZeroAztecDeg, P.2.2.1, ← hrem, hw]; rfl
    · exact fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.1)
        (InfAztecPyramidPartition.topRowSimpleEquiv.injective heq))
    · intro R0 hR0; rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hR0
      let P1 := InfAztecPyramidPartition.topRowSimpleEquiv.symm R0
      refine ⟨⟨P1.1, P1.2.1, P1.2.2.1, le_of_eq P1.2.2.2⟩, ?_,
        InfAztecPyramidPartition.topRowSimpleEquiv.apply_symm_apply R0⟩
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, ← hR0]
      have hrem := InfRowPyramidPartition.remainingWhite_eq_remainingBlack_of_isSimple R0.2
      have hP1 := InfAztecPyramidPartition.topRowSimpleEquiv_symm_apply_coe R0
      ext i; fin_cases i
      · change infAztec2Deg ⟨P1.1, P1.2.1⟩ 0 = infRowSimpleDeg R0 0
        rw [infAztec2Deg_zero, infRowSimpleDeg_zero, hP1]; simp
      · change infAztec2Deg ⟨P1.1, P1.2.1⟩ 1 = infRowSimpleDeg R0 1
        rw [infAztec2Deg_one, infRowSimpleDeg_one, hP1]; simp [hrem]

/-- Every coefficient of `1 + kroneckerLimitS ℕ` is bounded above by `conifoldLimitT ℕ`. -/
theorem coeff_one_add_kroneckerLimitS_le_conifoldLimitT (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (1 + kroneckerLimitS ℕ) ≤ MvPowerSeries.coeff d (conifoldLimitT ℕ) := by
  rw [← heightZero_partitionGenSeries_eq_one_add_kroneckerLimitS ℕ, conifoldLimitT_def,
    coeff_partitionGenSeries, coeff_partitionGenSeries, Nat.cast_id, Nat.cast_id]
  exact Finset.card_le_card_of_injOn (fun P ↦ ⟨P.1, P.2.1⟩) (fun P hP ↦ by
      change P ∈ (heightZeroAztecDeg_finite_fibers d).toFinset at hP
      change (⟨P.1, P.2.1⟩ : { P : InfAztecPyramidPartition // P.IsSimple }) ∈
        (infAztec2Deg_finite_fibers d).toFinset
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hP ⊢; exact hP)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h))

private lemma constantCoeff_partitionGenSeries_one {K : Type*} (R : Type*) [Semiring R]
    (deg : { P : InfAztecPyramidPartition // P.IsSimple } → (K →₀ ℕ))
    (hfin : ∀ d, (deg ⁻¹' {d}).Finite) (hzero : ∀ P, deg P = 0 ↔
      P = ⟨InfAztecPyramidPartition.empty, InfAztecPyramidPartition.isSimple_empty⟩) :
    MvPowerSeries.constantCoeff (partitionGenSeries R deg hfin) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partitionGenSeries]
  have hset : (hfin 0).toFinset =
      {⟨InfAztecPyramidPartition.empty, InfAztecPyramidPartition.isSimple_empty⟩} := by
    ext P; rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton, hzero P]
  rw [hset, Finset.card_singleton, Nat.cast_one]

@[simp] theorem constantCoeff_conifoldLimitT (R : Type*) [Semiring R] :
    MvPowerSeries.constantCoeff (conifoldLimitT R) = 1 :=
  constantCoeff_partitionGenSeries_one R infAztec2Deg infAztec2Deg_finite_fibers fun P ↦
    ⟨fun hP ↦ Subtype.ext ((InfAztecPyramidPartition.eq_empty_iff_alteredRows_eq_empty P.1).mpr
      (Finset.card_eq_zero.mp (by
        have h0 := congrArg (· 0) hP; change _ + _ + _ = 0 at h0; omega))),
     fun hP ↦ by subst hP; ext i; fin_cases i <;> simp⟩

@[simp] theorem constantCoeff_f0LimitSeries (R : Type*) [Semiring R] :
    MvPowerSeries.constantCoeff (f0LimitSeries R) = 1 :=
  constantCoeff_partitionGenSeries_one R infAztec4Deg infAztec4Deg_finite_fibers fun P ↦
    ⟨fun hP ↦ by
      have h0 := congrArg (· 0) hP; have h1 := congrArg (· 1) hP
      change _ + _ + P.1.alteredRowsOdd.card = 0 at h0
      change _ + _ + P.1.alteredRowsEven.card = 0 at h1
      have hc := P.1.alteredRowsEven_card_add_alteredRowsOdd_card
      exact Subtype.ext ((InfAztecPyramidPartition.eq_empty_iff_alteredRows_eq_empty P.1).mpr
        (Finset.card_eq_zero.mp (by omega))),
     fun hP ↦ by subst hP; ext i; fin_cases i <;> simp⟩

end Papers.arxiv_1810_03699

end

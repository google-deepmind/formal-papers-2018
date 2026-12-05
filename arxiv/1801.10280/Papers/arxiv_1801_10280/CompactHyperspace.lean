module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.RelContSpace

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Compact Hyperspace Maps and Reducibilities

This module formalizes the compact hyperspace reducibilities and computable operations
from Sections 2 and 4 of Robert Kenny, *"Dugundji systems and a retract characterization
of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- `repLe_rangeDistRep_minCoverRep_nonempty`:
  `M.minCoverRep |^{K*(X)} ≤ M.rangeDistRep |^{K*(X)}`.
- `repLe_closedSetRep_minCoverRep`:
  `M.minCoverRep ≤ closedSetRep M.stdBallNum |^{K(X)}`.
- `isComputableMap_singleton_minCoverRep`: computability of `x ↦ {x}` into `M.minCoverRep`.
- `isComputableMap_minCoverRep_union`: computability of `(K, L) ↦ K ∪ L` on `M.minCoverRep`.
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Internal stream, distance, and finite-cover helpers -/

section Helpers

private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b

private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma pow2_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ℓ : ℕ, c * (2 : ℝ)⁻¹ ^ ℓ < ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
    (by norm_num)).const_mul c).eventually (gt_mem_nhds (by simpa using hε))).exists

private lemma mem_cRep_succ {Y : Type*} [MetricSpace Y] {MY : ComputableMetricSpace Y}
    {q : ℕ → ℕ} {y : Y}
    (hb : ∀ i : ℕ, dist y (MY.denseSeq (q i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :
    y ∈ MY.cauchyRep q := by
  rw [MY.mem_cauchyRep_iff, MY.isRapidCauchy_def, Metric.tendsto_atTop]
  refine ⟨fun i j ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle k (hk : min i j ≤ k) := (hb k).trans_le (zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((k + 1 : ℕ) : ℤ) ≤ -((min i j + 1 : ℕ) : ℤ)))
    have hadd : (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) +
        (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(min i j : ℤ)) := by
      rw [← two_mul, show (-(min i j : ℤ)) = 1 + -((min i j + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ (by norm_num), zpow_one]
    rw [← hadd]
    exact (dist_triangle _ y _).trans_lt (add_lt_add
      (by rw [dist_comm]; exact hle i (min_le_left i j)) (hle j (min_le_right i j)))
  · obtain ⟨N, hN⟩ := pow2_lt 1 hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]
    exact (hb n).trans_le ((zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((n + 1 : ℕ) : ℤ) ≤ -(N : ℤ))).trans (by rw [two_zpow_neg]; simpa using hN.le))

private lemma exists_stdBall_near {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, x ∈ M.stdBallNum c ∧ (posRatNum c.unpair.2 : ℝ) < ε := by
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) (q : ℝ) hq_pos
  refine ⟨Nat.pair a (posRatCode q), ?_, ?_⟩
  · simp only [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode hq_rat, Metric.mem_ball]
    exact hxa
  · simp only [Nat.unpair_pair, posRatNum_posRatCode hq_rat]; exact hq_lt

private abbrev IsDistApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) : Prop := ∀ i j ℓ : ℕ,
  |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))

private theorem ex_distApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ IsDistApprox M μ :=
  let ⟨μ, hc, ha⟩ := isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)
  ⟨μ, hc, fun i j ℓ ↦ by simpa using ha (Nat.pair i j) ℓ⟩

private def ballInclChk (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 <
    posRatNum d.unpair.2)

private def ballDisjChk (μ : ℕ → ℕ → ℚ) (c d ℓ : ℕ) : Bool :=
  decide (posRatNum c.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ <
    μ (Nat.pair c.unpair.1 d.unpair.1) ℓ)

private lemma comp_ballInclChk {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ ballInclChk μ p.1 p.2.1 p.2.2 := by
  have hc : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1 := Computable.fst
  have hd : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hℓ : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := Computable.snd.comp Computable.snd
  exact (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    (hμ.comp (computable_natPair.comp (computable_unpair1.comp hc) (computable_unpair1.comp hd))
      hℓ)
    (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) hℓ))
    (computable_posRatNum.comp (computable_unpair2.comp hc))).pair
    (computable_posRatNum.comp (computable_unpair2.comp hd)))).of_eq fun _ ↦ rfl

private lemma comp_ballDisjChk {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun p : ℕ × (ℕ × ℕ) ↦ ballDisjChk μ p.1 p.2.1 p.2.2 := by
  have hc : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1 := Computable.fst
  have hd : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hℓ : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := Computable.snd.comp Computable.snd
  exact (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    (computable_posRatNum.comp (computable_unpair2.comp hc))
    (computable_posRatNum.comp (computable_unpair2.comp hd)))
    (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) hℓ)).pair
    (hμ.comp (computable_natPair.comp (computable_unpair1.comp hc) (computable_unpair1.comp hd))
      hℓ))).of_eq fun _ ↦ rfl

private lemma formalIncl_of_ballInclChk {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ} (h : ballInclChk μ c d ℓ = true) :
    M.stdBallFormalIncl c d := by
  have hq : ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) :
      ℝ) < (posRatNum d.unpair.2 : ℝ) := by exact_mod_cast (decide_eq_true_iff.mp h)
  push_cast at hq; rw [← two_zpow_neg] at hq; rw [M.stdBallFormalIncl_def]
  linarith [sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).1]

private lemma ex_ballInclChk {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d : ℕ} (h : M.stdBallFormalIncl c d) :
    ∃ ℓ : ℕ, ballInclChk μ c d ℓ = true := by
  rw [M.stdBallFormalIncl_def] at h; obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (sub_pos.mpr h)
  have := (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2
  exact ⟨ℓ, decide_eq_true (by exact_mod_cast (by
    push_cast; rw [← two_zpow_neg] at hℓ ⊢; linarith :
      ((μ (Nat.pair c.unpair.1 d.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) : ℝ) <
        (posRatNum d.unpair.2 : ℝ)))⟩

private lemma disj_of_ballDisjChk {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μ : ℕ → ℕ → ℚ} (hμ : IsDistApprox M μ) {c d ℓ : ℕ} (h : ballDisjChk μ c d ℓ = true) :
    Disjoint (M.stdClosedBallNum c) (M.stdClosedBallNum d) := by
  have hq : ((posRatNum c.unpair.2 + posRatNum d.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) <
      (μ (Nat.pair c.unpair.1 d.unpair.1) ℓ : ℝ) := by exact_mod_cast (decide_eq_true_iff.mp h)
  push_cast at hq; rw [← two_zpow_neg] at hq
  have hd := sub_le_comm.mp (abs_sub_le_iff.mp (hμ c.unpair.1 d.unpair.1 ℓ)).2
  refine Set.disjoint_left.mpr fun x hxc hxd ↦ ?_
  rw [M.stdClosedBallNum_def, Metric.mem_closedBall] at hxc hxd
  have htri := dist_triangle (M.denseSeq c.unpair.1) x (M.denseSeq d.unpair.1)
  rw [dist_comm (M.denseSeq c.unpair.1) x] at htri; linarith

private lemma mem_equivBitIndices_lt {a k : ℕ} (ha : a ∈ Finset.equivBitIndices k) : a < k + 1 := by
  have hsum : ∑ i ∈ Finset.equivBitIndices k, 2 ^ i = k :=
    Finset.equivBitIndices.symm_apply_apply k
  have hle : 2 ^ a ≤ k := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_succ_of_le hle)

private lemma equivBitIndices_two_pow (a : ℕ) : Finset.equivBitIndices (2 ^ a) = {a} := by
  have hsum : ∑ i ∈ ({a} : Finset ℕ), 2 ^ i = 2 ^ a := Finset.sum_singleton (f := fun i ↦ 2 ^ i) a
  rw [← Finset.equivBitIndices_symm_apply] at hsum
  exact Finset.equivBitIndices.symm.injective
    (by rw [Finset.equivBitIndices.symm_apply_apply, hsum])

private lemma exists_minCover_code_of_finset {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {K : Set X} (hK : IsCompact K) (S₀ : Finset ℕ)
    (hS₀ : ∀ a ∈ S₀, (K ∩ M.stdBallNum a).Nonempty) :
    ∃ k : ℕ, IsMinIdealCover M.stdBallNum K k ∧ S₀ ⊆ Finset.equivBitIndices k := by
  classical
  have hcov : K ⊆ ⋃ a : ℕ, M.stdBallNum a := fun x _ ↦ by
    obtain ⟨_, ⟨a, rfl⟩, hxa, _⟩ := M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨a, hxa⟩
  obtain ⟨S₁, hS₁⟩ := hK.elim_finite_subcover M.stdBallNum M.stdBallNum.isOpen_apply hcov
  let S := S₀ ∪ S₁.filter fun a ↦ (K ∩ M.stdBallNum a).Nonempty
  refine ⟨Finset.equivBitIndices.symm S, ?_, fun a ha ↦ ?_⟩
  · rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
    · rw [Finset.equivBitIndices.apply_symm_apply]
      obtain ⟨a, haS₁, hxa⟩ := Set.mem_iUnion₂.mp (hS₁ hx)
      exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨haS₁, x, hx, hxa⟩), hxa⟩
    · rw [Finset.equivBitIndices.apply_symm_apply] at ha
      rcases Finset.mem_union.mp ha with ha₀ | ha₁
      · exact hS₀ a ha₀
      · exact (Finset.mem_filter.mp ha₁).2
  · rw [Finset.equivBitIndices.apply_symm_apply]
    exact Finset.mem_union_left _ ha

private lemma exists_minCover_code_of_rad_lt {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, IsMinIdealCover M.stdBallNum K k ∧
      ∀ a ∈ Finset.equivBitIndices k, (posRatNum a.unpair.2 : ℝ) < r := by
  classical
  have hball_cov : K ⊆ ⋃ b : {b : ℕ // (K ∩ M.stdBallNum b).Nonempty ∧
      (posRatNum b.unpair.2 : ℝ) < r}, M.stdBallNum b.1 := by
    intro x hxK
    obtain ⟨b, hxb, hbrad⟩ := exists_stdBall_near M x hr
    exact Set.mem_iUnion.mpr ⟨⟨b, ⟨x, hxK, hxb⟩, hbrad⟩, hxb⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun b : {b : ℕ // (K ∩ M.stdBallNum b).Nonempty ∧ (posRatNum b.unpair.2 : ℝ) < r} ↦
      M.stdBallNum b.1)
    (fun b ↦ M.stdBallNum.isOpen_apply b.1) hball_cov
  let T := S.image Subtype.val
  refine ⟨Finset.equivBitIndices.symm T, ?_, fun a ha ↦ ?_⟩
  · rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
    · rw [Finset.equivBitIndices.apply_symm_apply]
      obtain ⟨b, hbS, hxb⟩ := Set.mem_iUnion₂.mp (hS hx)
      exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_image.mpr ⟨b, hbS, rfl⟩, hxb⟩
    · rw [Finset.equivBitIndices.apply_symm_apply] at ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      exact b.2.1
  · rw [Finset.equivBitIndices.apply_symm_apply] at ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.2.2

private lemma tendsto_of_shrinking_balls {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {K : Set X} (hK : IsCompact K) (c : ℕ → ℕ)
    (hstep : ∀ m, M.stdClosedBallNum (c (m + 1)) ⊆ M.stdBallNum (c m))
    (hrad : ∀ m, (posRatNum (c m).unpair.2 : ℝ) < (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)))
    (hmeet : ∀ m, (K ∩ M.stdBallNum (c m)).Nonempty) :
    ∃ y ∈ K, y ∈ M.cauchyRep (fun m ↦ (c m).unpair.1) ∧ y ∈ M.stdClosedBallNum (c 0) := by
  have hle : ∀ {m n}, m ≤ n → M.stdBallNum (c n) ⊆ M.stdBallNum (c m) := by
    intro m n hmn; induction n with
    | zero => obtain rfl := Nat.le_zero.mp hmn; exact Set.Subset.rfl
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
      · have hsub : M.stdBallNum (c (n + 1)) ⊆ M.stdClosedBallNum (c (n + 1)) := by
          rw [M.stdBallNum_apply, M.stdClosedBallNum_def]; exact Metric.ball_subset_closedBall
        exact (hsub.trans (hstep n)).trans (ih (Nat.lt_succ_iff.mp hlt))
      · exact Set.Subset.rfl
  have hcmem : ∀ m, M.denseSeq (c m).unpair.1 ∈ M.stdBallNum (c m) := fun m ↦ by
    rw [M.stdBallNum_apply, Metric.mem_ball, dist_self]; exact_mod_cast posRatNum_pos _
  choose z hzm using hmeet
  obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq (fun m ↦ (hzm m).1)
  have hcauchy : CauchySeq (fun m ↦ M.denseSeq (c m).unpair.1) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := pow2_lt 2 hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have haN := hle ha (hcmem a); rw [M.stdBallNum_apply, Metric.mem_ball] at haN
    have hbN := hle hb (hcmem b); rw [M.stdBallNum_apply, Metric.mem_ball] at hbN
    have htri := dist_triangle (M.denseSeq (c a).unpair.1)
      (M.denseSeq (c N).unpair.1) (M.denseSeq (c b).unpair.1)
    rw [dist_comm (M.denseSeq (c N).unpair.1)] at htri
    have h2N : (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) ≤
        2 * (2 : ℝ)⁻¹ ^ N := by
      rw [two_zpow_neg]; have : ((2 : ℝ)⁻¹) ^ (N + 2) ≤ ((2 : ℝ)⁻¹) ^ N :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith
    linarith [hrad N]
  have hsub_lim :
      Filter.Tendsto (fun k ↦ M.denseSeq (c (φ k)).unpair.1) Filter.atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop] at hφ_lim ⊢; intro ε hε
    obtain ⟨K₁, hK₁⟩ := hφ_lim (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := pow2_lt 1 (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 := hK₁ k (le_of_max_le_left hk); dsimp only [Function.comp_def] at h1
    have h2 : dist (M.denseSeq (c (φ k)).unpair.1) (z (φ k)) <
        (2 : ℝ) ^ (-((φ k + 2 : ℕ) : ℤ)) := by
      have hz := (hzm (φ k)).2; rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hz
      exact hz.trans (hrad (φ k))
    have h3 : (2 : ℝ) ^ (-((φ k + 2 : ℕ) : ℤ)) < ε / 2 := by
      rw [two_zpow_neg]
      have hkφ : k ≤ φ k := hφ_mono.id_le k
      have hk2 : K₂ ≤ k := le_of_max_le_right hk
      have hle' : ((2 : ℝ)⁻¹) ^ (φ k + 2) ≤ ((2 : ℝ)⁻¹) ^ K₂ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith
    linarith [dist_triangle (M.denseSeq (c (φ k)).unpair.1) (z (φ k)) y]
  have hfull_lim : Filter.Tendsto (fun m ↦ M.denseSeq (c m).unpair.1) Filter.atTop (𝓝 y) :=
    tendsto_nhds_of_cauchySeq_of_subseq hcauchy hφ_mono.tendsto_atTop hsub_lim
  refine ⟨y, hyK, mem_cRep_succ fun m ↦ ?_, ?_⟩
  · have hlim := tendsto_const_nhds (x := M.denseSeq (c m).unpair.1) |>.dist hfull_lim
    rw [dist_comm]
    have hle_m : dist (M.denseSeq (c m).unpair.1) y ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) := by
      refine le_of_tendsto hlim ?_; filter_upwards [Filter.eventually_ge_atTop m] with n hmn
      have hn := hle hmn (hcmem n); rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hn
      exact (hn.trans (hrad m)).le
    exact hle_m.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  · rw [M.stdClosedBallNum_def]
    exact Metric.isClosed_closedBall.mem_of_tendsto hfull_lim
      (Filter.Eventually.of_forall fun m ↦ by
        have hm := hle (Nat.zero_le m) (hcmem m)
        rw [M.stdBallNum_apply] at hm; exact Metric.ball_subset_closedBall hm)

private lemma allRange_congr {n : ℕ} {p q : ℕ → Bool} (h : ∀ k < n, p k = q k) :
    allRange n p = allRange n q := by
  induction n with
  | zero => rw [allRange_def, allRange_def]; rfl
  | succ n ih =>
    rw [allRange_def, allRange_def]
    exact congrArg₂ (· && ·) (h n (Nat.lt_succ_self n))
      (by rw [← allRange_def, ← allRange_def]; exact ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk))

end Helpers

/-! ### Helper reducibilities and computabilities on compact and closed hyperspaces -/

section CompactHyperspaceMaps

private def mcPickBall (k b₀ : ℕ) : ℕ :=
  if decide (b₀ ∈ Finset.equivBitIndices k) then b₀
  else boundedMinBool (fun k a ↦ decide (a ∈ Finset.equivBitIndices k)) k (k + 1)

private lemma comp_mcPickBall : Computable₂ mcPickBall := by
  have hf : Computable fun p : ℕ × ℕ ↦ p.1 := Computable.fst
  have hs : Computable fun p : ℕ × ℕ ↦ p.2 := Computable.snd
  have hmem : Computable fun p : ℕ × ℕ ↦ decide (p.2 ∈ Finset.equivBitIndices p.1) :=
    Primrec.mem_equivBitIndices.decide.to_comp.comp hf hs
  have hmin : Computable fun p : ℕ × ℕ ↦
      boundedMinBool (fun k a ↦ decide (a ∈ Finset.equivBitIndices k)) p.1 (p.1 + 1) :=
    (computable_boundedMinBool Primrec.mem_equivBitIndices.decide.to_comp.to₂).comp
      hf (Primrec.succ.to_comp.comp hf)
  exact computable₂_mk (computable_ite_bool hmem hs hmin) fun _ _ ↦ rfl

private def mcStepPred (μ : ℕ → ℕ → ℚ) (u : List ℕ) (mp w : ℕ) : Bool :=
  let m := mp.unpair.1; let prev := mp.unpair.2
  let s := w.unpair.1; let c := w.unpair.2.unpair.1; let ℓ := w.unpair.2.unpair.2
  decide (s < u.length) && decide (c ∈ Finset.equivBitIndices (u.getD s 0)) &&
    decide (posRatNum c.unpair.2 < (2 : ℚ)⁻¹ ^ (m + 2)) && ballInclChk μ c prev ℓ

private lemma comp_mcStepPred {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ fun (q : List ℕ × ℕ) (w : ℕ) ↦ mcStepPred μ q.1 q.2 w := by
  have hu : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hmp : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hw : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2 := Computable.snd
  have hm := computable_unpair1.comp hmp
  have hprev := computable_unpair2.comp hmp
  have hs := computable_unpair1.comp hw
  have hc := computable_unpair21.comp hw
  have hℓ := computable_unpair22.comp hw
  have h1 := comp_lt hs (Computable.list_length.comp hu)
  have h2 := Primrec.mem_equivBitIndices.decide.to_comp.comp (comp_getD 0 hu hs) hc
  have h3 := computable_rat_lt_decide.comp ((computable_posRatNum.comp
    (computable_unpair2.comp hc)).pair (computable_rat_pow.comp (cK ((2 : ℚ)⁻¹))
      (comp_add hm (cK (2 : ℕ)))))
  have h4 := (comp_ballInclChk hμ).comp (hc.pair (hprev.pair hℓ))
  exact computable₂_mk (comp_and (comp_and (comp_and h1 h2) h3) h4) fun _ _ ↦ rfl

private def mcHitBall (μ : ℕ → ℕ → ℚ) (u : List ℕ) (m prev : ℕ) : ℕ :=
  (firstHit (fun (q : List ℕ × ℕ) w ↦ mcStepPred μ q.1 q.2 w) (u, Nat.pair m prev)
    u.length).casesOn (0 : ℕ) fun w ↦ w.unpair.2.unpair.1 + 1

private def mcHitBallPair (μ : ℕ → ℕ → ℚ) (q : List ℕ × ℕ) : ℕ :=
  (firstHit (fun (r : List ℕ × ℕ) w ↦ mcStepPred μ r.1 r.2 w) q q.1.length).casesOn (0 : ℕ)
    fun w ↦ w.unpair.2.unpair.1 + 1

private lemma comp_mcHitBallPair {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable (mcHitBallPair μ) := by
  have hfh := computable_firstHit (comp_mcStepPred hμ) (Computable.list_length.comp Computable.fst)
  have hsome : Computable₂ fun (_ : List ℕ × ℕ) (w : ℕ) ↦ w.unpair.2.unpair.1 + 1 :=
    (Computable.succ.comp (computable_unpair21.comp Computable.snd)).to₂
  exact (Computable.option_casesOn hfh (cK (0 : ℕ)) hsome).of_eq fun _ ↦ rfl

private def mcChainStep (μ : ℕ → ℕ → ℚ) (u : List ℕ) (k acc : ℕ) : ℕ :=
  if acc = 0 then 0 else mcHitBall μ u (k + 1) (acc - 1)

private lemma comp_mcChainStep {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ fun (q : (List ℕ × ℕ) × ℕ) (kacc : ℕ × ℕ) ↦ mcChainStep μ q.1.1 kacc.1 kacc.2 := by
  have hu : Computable fun p : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ p.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hk : Computable fun p : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ p.2.1 :=
    Computable.fst.comp Computable.snd
  have ha : Computable fun p : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ p.2.2 :=
    Computable.snd.comp Computable.snd
  have hhit := (comp_mcHitBallPair hμ).comp (hu.pair (computable_natPair.comp
    (Primrec.succ.to_comp.comp hk) (Primrec.pred.to_comp.comp ha)))
  exact computable₂_mk (computable_ite_bool (comp_eq ha (cK (0 : ℕ))) (cK (0 : ℕ)) hhit)
    fun q kacc ↦ by
      dsimp only [mcChainStep, mcHitBall, mcHitBallPair]
      by_cases h : kacc.2 = 0 <;> simp [h]

private def mcChainNat (μ : ℕ → ℕ → ℚ) (u : List ℕ) (i m : ℕ) : ℕ :=
  Nat.rec (mcHitBall μ u 0 (mcPickBall (u.getD i.unpair.1 0) i.unpair.2))
    (mcChainStep μ u) m

private lemma comp_mcChainNat {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ mcChainNat μ q.1.1 q.1.2 q.2 := by
  have hu : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hi : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hbase : Computable fun q : (List ℕ × ℕ) × ℕ ↦
      mcHitBall μ q.1.1 0 (mcPickBall (q.1.1.getD q.1.2.unpair.1 0) q.1.2.unpair.2) :=
    ((comp_mcHitBallPair hμ).comp (hu.pair (computable_natPair.comp (cK (0 : ℕ))
      (comp_mcPickBall.comp (comp_getD 0 hu (computable_unpair1.comp hi))
        (computable_unpair2.comp hi))))).of_eq fun _ ↦ rfl
  exact (Computable.nat_rec Computable.snd hbase (comp_mcChainStep hμ)).of_eq fun _ ↦ rfl

private def mcRangeStep (μ : ℕ → ℕ → ℚ) (u : List ℕ) (idx : ℕ) : Option ℕ :=
  if idx.unpair.1.unpair.1 < u.length then
    let c := mcChainNat μ u idx.unpair.1 idx.unpair.2
    if c = 0 then none else some ((c - 1).unpair.1 + 1)
  else none

private lemma comp_mcRangeStep {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (mcRangeStep μ) := by
  have hu : Computable fun p : List ℕ × ℕ ↦ p.1 := Computable.fst
  have hidx : Computable fun p : List ℕ × ℕ ↦ p.2 := Computable.snd
  have hc := (comp_mcChainNat hμ).comp
    ((hu.pair (computable_unpair1.comp hidx)).pair (computable_unpair2.comp hidx))
  have hlt := comp_lt (computable_unpair1.comp (computable_unpair1.comp hidx))
    (Computable.list_length.comp hu)
  exact computable₂_mk (computable_ite_bool hlt
    (computable_ite_bool (comp_eq hc (cK (0 : ℕ))) (cK none)
      (Computable.option_some.comp (Primrec.succ.to_comp.comp
        (computable_unpair1.comp (Primrec.pred.to_comp.comp hc))))) (cK none))
    fun u idx ↦ by
      dsimp only [mcRangeStep]
      by_cases h1 : idx.unpair.1.unpair.1 < u.length <;>
        by_cases h2 : mcChainNat μ u idx.unpair.1 idx.unpair.2 = 0 <;>
        simp [h1, h2]

private lemma mcChainNat_mono (μ : ℕ → ℕ → ℚ) {u v : List ℕ} {i m c : ℕ}
    (huv : u <+: v) (hiu : i.unpair.1 < u.length) (hc : c ≠ 0)
    (h : mcChainNat μ u i m = c) : mcChainNat μ v i m = c := by
  have hpred : ∀ {mp w : ℕ},
      mcStepPred μ u mp w = true → mcStepPred μ v mp w = true := by
    intro mp w hp
    simp only [mcStepPred, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    rcases hp with ⟨⟨⟨hs, hc'⟩, hr⟩, hi⟩
    rw [getD_prefixWord_of_lt_le huv hs]
    exact ⟨⟨⟨lt_of_lt_of_le hs huv.length_le, hc'⟩, hr⟩, hi⟩
  have hpred_eq : ∀ {mp w : ℕ}, w.unpair.1 < u.length →
      mcStepPred μ v mp w = mcStepPred μ u mp w := by
    intro mp w hw
    simp only [mcStepPred]
    rw [decide_eq_true hw, decide_eq_true (lt_of_lt_of_le hw huv.length_le),
      getD_prefixWord_of_lt_le huv hw]
  have hhit : ∀ {m' prev c' : ℕ}, c' ≠ 0 →
      mcHitBall μ u m' prev = c' → mcHitBall μ v m' prev = c' := by
    intro m' prev c' hc' hh
    dsimp only [mcHitBall] at hh ⊢
    rcases hfh : firstHit (fun (q : List ℕ × ℕ) w ↦ mcStepPred μ q.1 q.2 w)
        (u, Nat.pair m' prev) u.length with _ | w₀
    · rw [hfh] at hh; exact absurd hh.symm hc'
    · rw [hfh] at hh
      obtain ⟨hlt, ht, hmin⟩ := ((firstHit_spec _ _ u.length).2 w₀).mp hfh
      have hfh' : firstHit (fun (q : List ℕ × ℕ) w ↦ mcStepPred μ q.1 q.2 w)
          (v, Nat.pair m' prev) v.length = some w₀ :=
        ((firstHit_spec _ _ v.length).2 w₀).mpr
          ⟨lt_of_lt_of_le hlt huv.length_le, hpred ht, fun j hj ↦ by
            have hju : j.unpair.1 < u.length :=
              (Nat.unpair_left_le j).trans_lt (hj.trans hlt)
            rw [hpred_eq hju]; exact hmin j hj⟩
      rw [hfh']; exact hh
  induction m generalizing c with
  | zero =>
    dsimp only [mcChainNat] at h ⊢
    rw [getD_prefixWord_of_lt_le huv hiu]
    exact hhit hc h
  | succ m ih =>
    have hsucc : ∀ u', mcChainNat μ u' i (m + 1) =
        if mcChainNat μ u' i m = 0 then 0 else mcHitBall μ u' (m + 1) (mcChainNat μ u' i m - 1) :=
      fun _ ↦ rfl
    rw [hsucc] at h ⊢
    split_ifs at h with hm0
    · exact absurd h.symm hc
    · rw [ih hm0 rfl, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm0]; exact hhit hc h

private lemma isPrefCons_mcRangeStep (μ : ℕ → ℕ → ℚ) : IsPrefixConsistent (mcRangeStep μ) := by
  refine isPrefixConsistent_iff.mpr fun u v huv idx a ha ↦ ?_
  dsimp only [mcRangeStep] at ha ⊢; split_ifs at ha with hlt hc0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hlt huv.length_le) h,
    mcChainNat_mono μ huv hlt hc0 rfl, ite_eq_right_iff.mpr fun h ↦ absurd h hc0]
  exact ha

private lemma exists_minCover_to_range {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃p : ℕ → ℕ⦄ ⦃K : CompactSets X⦄, K.1.Nonempty → K ∈ M.minCoverRep p →
        ∃ q ∈ F p, (⟨K.1, K.2.isClosed⟩ : ClosedSets X) ∈ M.rangeRep q := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  let F : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep (mcRangeStep μ))
  have hcons := isPrefCons_mcRangeStep μ
  refine ⟨F, IsType2Computable.of_step (comp_mcRangeStep hμ_c) hcons
    fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff, fun p K hKne hp ↦ ?_⟩
  rw [M.mem_minCoverRep_iff] at hp
  have hex_step : ∀ m prev : ℕ, (K.1 ∩ M.stdBallNum prev).Nonempty →
      ∃ w : ℕ, w.unpair.1 < max (w + 1) (w.unpair.1 + 1) ∧
        mcStepPred μ (prefixWord p (max (w + 1) (w.unpair.1 + 1))) (Nat.pair m prev) w = true := by
    intro m prev ⟨z, hzK, hzprev⟩
    rw [M.stdBallNum_apply, Metric.mem_ball] at hzprev
    set δ := (posRatNum prev.unpair.2 : ℝ) - dist z (M.denseSeq prev.unpair.1)
    obtain ⟨c, hzc, hcrad⟩ := exists_stdBall_near M z
      (show (0 : ℝ) < min (δ / 4) (((2 : ℝ)⁻¹) ^ (m + 2)) by positivity)
    have hcrad_d : (posRatNum c.unpair.2 : ℝ) < δ / 4 := (lt_min_iff.mp hcrad).1
    have hcrad_p : (posRatNum c.unpair.2 : ℝ) < ((2 : ℝ)⁻¹) ^ (m + 2) := (lt_min_iff.mp hcrad).2
    have hform : M.stdBallFormalIncl c prev := by
      rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hzc
      rw [M.stdBallFormalIncl_def]
      linarith [dist_triangle (M.denseSeq c.unpair.1) z (M.denseSeq prev.unpair.1)]
    obtain ⟨ℓ, hℓ⟩ := ex_ballInclChk hμ hform
    obtain ⟨k, hk_min, hc_mem⟩ := exists_minCover_code_of_finset M K.2 {c}
      (fun b hb ↦ (Finset.mem_singleton.mp hb) ▸ ⟨z, hzK, hzc⟩)
    obtain ⟨s, hs⟩ := (hp k).mp hk_min
    let w := Nat.pair s (Nat.pair c ℓ)
    have hs_lt : w.unpair.1 < max (w + 1) (w.unpair.1 + 1) := by
      rw [Nat.unpair_pair]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hs_lt' : s < max (Nat.pair s (Nat.pair c ℓ) + 1) (s + 1) := by omega
    have hcrad_q : posRatNum c.unpair.2 < (2 : ℚ)⁻¹ ^ (m + 2) := by
      exact_mod_cast (by simpa using hcrad_p :
        (posRatNum c.unpair.2 : ℝ) < (((2 : ℚ)⁻¹ ^ (m + 2) : ℚ) : ℝ))
    refine ⟨w, hs_lt, ?_⟩
    simp only [mcStepPred, w, Nat.unpair_pair, length_prefixWord, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [getD_prefixWord p hs_lt' 0, hs]
    exact ⟨⟨⟨hs_lt', hc_mem (Finset.mem_singleton_self c)⟩, hcrad_q⟩, hℓ⟩
  have hpick_ok : ∀ s₀ b₀ : ℕ, (K.1 ∩ M.stdBallNum (mcPickBall (p s₀) b₀)).Nonempty := by
    intro s₀ b₀
    have hk_min := (isMinIdealCover_def _ _ _).mp ((hp (p s₀)).mpr ⟨s₀, rfl⟩)
    dsimp only [mcPickBall]; split_ifs with hb₀
    · exact hk_min.2 b₀ (of_decide_eq_true hb₀)
    · obtain ⟨x₀, hx₀⟩ := hKne
      have hk1 : K.1 ⊆ ⋃ a ∈ Finset.equivBitIndices (p s₀), M.stdBallNum a :=
        (isIdealCover_def _ _ _).mp hk_min.1
      obtain ⟨a₀, ha₀_mem, _⟩ := Set.mem_iUnion₂.mp (hk1 hx₀)
      have hspec := (boundedMinBool_spec
        (P := fun k a ↦ decide (a ∈ Finset.equivBitIndices k))
        (boundedMinBool_lt_iff.mpr
          ⟨a₀, mem_equivBitIndices_lt ha₀_mem, decide_eq_true ha₀_mem⟩)).1
      exact hk_min.2 _ (of_decide_eq_true hspec)
  have hex_chain : ∀ i m : ℕ, ∃ N c,
      mcChainNat μ (prefixWord p N) i m = c + 1 ∧ i.unpair.1 < N ∧
      (K.1 ∩ M.stdBallNum c).Nonempty ∧
      posRatNum c.unpair.2 < (2 : ℚ)⁻¹ ^ (m + 2) ∧
      (∀ (N' c' : ℕ), m = 0 → i.unpair.1 < N' →
        mcChainNat μ (prefixWord p N') i 0 = c' + 1 →
        M.stdClosedBallNum c' ⊆ M.stdBallNum (mcPickBall (p i.unpair.1) i.unpair.2)) ∧
      (∀ (m₀ : ℕ), m = m₀ + 1 → ∃ c₀,
        mcChainNat μ (prefixWord p N) i m₀ = c₀ + 1 ∧
        M.stdClosedBallNum c ⊆ M.stdBallNum c₀) := by
    intro i m; induction m with
    | zero =>
      set prev := mcPickBall (p i.unpair.1) i.unpair.2
      obtain ⟨w₀, _, hw₀_t⟩ := hex_step 0 prev (hpick_ok i.unpair.1 i.unpair.2)
      let N := max (max (w₀ + 1) (w₀.unpair.1 + 1)) (i.unpair.1 + 1)
      have hpref : prefixWord p (max (w₀ + 1) (w₀.unpair.1 + 1)) <+: prefixWord p N :=
        prefixWord_isPrefix_iff.mpr (le_max_left _ _)
      have hiN : i.unpair.1 < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hw₀N : mcStepPred μ (prefixWord p N) (Nat.pair 0 prev) w₀ = true := by
        simp only [mcStepPred, Bool.and_eq_true, decide_eq_true_eq, length_prefixWord] at hw₀_t ⊢
        rcases hw₀_t with ⟨⟨⟨hs, hc⟩, hr⟩, hinc⟩
        have hs_len : w₀.unpair.1 < (prefixWord p (max (w₀ + 1) (w₀.unpair.1 + 1))).length := by
          simp [length_prefixWord]
        rw [getD_prefixWord_of_lt_le hpref hs_len]
        exact ⟨⟨⟨lt_of_lt_of_le hs (le_max_left _ _), hc⟩, hr⟩, hinc⟩
      rcases hfh : firstHit (fun (q : List ℕ × ℕ) w ↦ mcStepPred μ q.1 q.2 w)
          (prefixWord p N, Nat.pair 0 prev) (prefixWord p N).length with _ | w₁
      · have hw₀N_lt : w₀ < (prefixWord p N).length := by
          rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self w₀)
            ((le_max_left _ _).trans (le_max_left _ _))
        exact absurd (((firstHit_spec _ _ _).1.mp hfh w₀ hw₀N_lt).symm.trans hw₀N)
          Bool.false_ne_true
      · obtain ⟨_, ht₁, _⟩ := ((firstHit_spec _ _ _).2 w₁).mp hfh
        simp only [mcStepPred, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at ht₁
        rcases ht₁ with ⟨⟨⟨hs₁, hc₁⟩, hr₁⟩, _⟩
        rw [length_prefixWord] at hs₁; rw [getD_prefixWord p hs₁ 0] at hc₁
        refine ⟨N, w₁.unpair.2.unpair.1, ?_, hiN,
          ((isMinIdealCover_def _ _ _).mp ((hp (p w₁.unpair.1)).mpr ⟨_, rfl⟩)).2 _ hc₁, hr₁,
          fun N' c' _ hiN' hc' ↦ ?_,
          fun _ h ↦ absurd h (Nat.succ_ne_zero _).symm⟩
        · dsimp only [mcChainNat, mcHitBall]; rw [getD_prefixWord p hiN 0, hfh]; rfl
        · dsimp only [mcChainNat, mcHitBall] at hc'
          rw [getD_prefixWord p hiN' 0] at hc'
          rcases hfh' : firstHit (fun (q : List ℕ × ℕ) w ↦ mcStepPred μ q.1 q.2 w)
              (prefixWord p N', Nat.pair 0 prev) (prefixWord p N').length with _ | w'
          · rw [hfh'] at hc'; cases hc'
          · rw [hfh'] at hc'; obtain ⟨_, ht', _⟩ := ((firstHit_spec _ _ _).2 w').mp hfh'
            simp only [mcStepPred, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at ht'
            obtain rfl := Nat.succ.inj hc'
            exact M.stdClosedBall_subset_of_formalIncl (formalIncl_of_ballInclChk hμ ht'.2)
    | succ m ih =>
      obtain ⟨N_m, c_m, hcm, hiNm, hKm, hrm, _, _⟩ := ih
      obtain ⟨w₀, _, hw₀_t⟩ := hex_step (m + 1) c_m hKm
      let N := max N_m (max (w₀ + 1) (w₀.unpair.1 + 1))
      have hpref₁ : prefixWord p N_m <+: prefixWord p N :=
        prefixWord_isPrefix_iff.mpr (le_max_left _ _)
      have hpref₂ : prefixWord p (max (w₀ + 1) (w₀.unpair.1 + 1)) <+: prefixWord p N :=
        prefixWord_isPrefix_iff.mpr (le_max_right _ _)
      have hw₀N : mcStepPred μ (prefixWord p N) (Nat.pair (m + 1) c_m) w₀ = true := by
        simp only [mcStepPred, Bool.and_eq_true, decide_eq_true_eq, length_prefixWord] at hw₀_t ⊢
        rcases hw₀_t with ⟨⟨⟨hs, hc⟩, hr⟩, hinc⟩
        have hs_len : w₀.unpair.1 < (prefixWord p (max (w₀ + 1) (w₀.unpair.1 + 1))).length := by
          simp [length_prefixWord]
        rw [getD_prefixWord_of_lt_le hpref₂ hs_len]
        exact ⟨⟨⟨lt_of_lt_of_le hs (le_max_right _ _), hc⟩, hr⟩, hinc⟩
      rcases hfh : firstHit (fun (q : List ℕ × ℕ) w ↦ mcStepPred μ q.1 q.2 w)
          (prefixWord p N, Nat.pair (m + 1) c_m) (prefixWord p N).length with _ | w₁
      · have hw₀N_lt : w₀ < (prefixWord p N).length := by
          rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self w₀)
            ((le_max_left _ _).trans (le_max_right _ _))
        exact absurd (((firstHit_spec _ _ _).1.mp hfh w₀ hw₀N_lt).symm.trans hw₀N)
          Bool.false_ne_true
      · obtain ⟨_, ht₁, _⟩ := ((firstHit_spec _ _ _).2 w₁).mp hfh
        simp only [mcStepPred, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at ht₁
        rcases ht₁ with ⟨⟨⟨hs₁, hc₁⟩, hr₁⟩, hinc₁⟩
        rw [length_prefixWord] at hs₁; rw [getD_prefixWord p hs₁ 0] at hc₁
        have hcm_N := mcChainNat_mono μ hpref₁ (by simpa using hiNm) (Nat.succ_ne_zero _) hcm
        have hsucc : mcChainNat μ (prefixWord p N) i (m + 1) =
            if mcChainNat μ (prefixWord p N) i m = 0 then 0
            else mcHitBall μ (prefixWord p N) (m + 1) (mcChainNat μ (prefixWord p N) i m - 1) := rfl
        rw [hcm_N] at hsucc
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hsucc
        dsimp only [mcHitBall] at hsucc; rw [hfh] at hsucc
        refine ⟨N, w₁.unpair.2.unpair.1, hsucc, lt_of_lt_of_le hiNm (le_max_left _ _),
          ((isMinIdealCover_def _ _ _).mp ((hp (p w₁.unpair.1)).mpr ⟨_, rfl⟩)).2 _ hc₁, hr₁,
          fun _ _ h _ _ ↦ absurd h (Nat.succ_ne_zero _), fun m₀ hm₀ ↦ ?_⟩
        obtain rfl := Nat.succ.inj hm₀
        exact ⟨c_m, hcm_N,
          M.stdClosedBall_subset_of_formalIncl (formalIncl_of_ballInclChk hμ hinc₁)⟩
  choose NFn cFn hchainFn hiNFn hKFn hrFn hbaseSub hsuccSub using hex_chain
  have hchain_unique : ∀ {i m N₁ N₂ c₁ c₂}, i.unpair.1 < N₁ → i.unpair.1 < N₂ →
      mcChainNat μ (prefixWord p N₁) i m = c₁ + 1 →
      mcChainNat μ (prefixWord p N₂) i m = c₂ + 1 → c₁ = c₂ := by
    intro i m N₁ N₂ c₁ c₂ hN₁ hN₂ h₁ h₂
    have h₁' := mcChainNat_mono μ (prefixWord_isPrefix_iff.mpr (le_max_left N₁ N₂))
      (by simpa using hN₁) (Nat.succ_ne_zero _) h₁
    have h₂' := mcChainNat_mono μ (prefixWord_isPrefix_iff.mpr (le_max_right N₁ N₂))
      (by simpa using hN₂) (Nat.succ_ne_zero _) h₂
    exact Nat.succ.inj (h₁'.symm.trans h₂')
  let q : ℕ → ℕ := fun idx ↦ (cFn idx.unpair.1 idx.unpair.2).unpair.1 + 1
  have hpoint : ∀ i : ℕ, ∃ y ∈ K.1,
      y ∈ M.cauchyRep (decStream (unpairSeq q i)) ∧ y ∈ M.stdClosedBallNum (cFn i 0) := by
    intro i
    have hdec : decStream (unpairSeq q i) = fun m ↦ (cFn i m).unpair.1 := funext fun m ↦ by
      simp only [q, unpairSeq_apply, decStream_apply, Nat.unpair_pair, Nat.add_sub_cancel]
    rw [hdec]; refine tendsto_of_shrinking_balls M K.2 (cFn i) (fun m ↦ ?_) (fun m ↦ ?_) (hKFn i)
    · obtain ⟨c₀, hc₀, hsub⟩ := hsuccSub i (m + 1) m rfl
      obtain rfl := hchain_unique (hiNFn i (m + 1)) (hiNFn i m) hc₀ (hchainFn i m); exact hsub
    · have hq : ((posRatNum (cFn i m).unpair.2 : ℚ) : ℝ) < (((2 : ℚ)⁻¹ ^ (m + 2) : ℚ) : ℝ) := by
        exact_mod_cast hrFn i m
      push_cast at hq; rwa [← two_zpow_neg] at hq
  have hq_mem : q ∈ F p := by
    refine hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦
      ⟨NFn idx.unpair.1 idx.unpair.2, ?_⟩
    dsimp only [mcRangeStep]
    rw [length_prefixWord, ite_eq_left_iff.mpr (fun h ↦ absurd (hiNFn _ _) h), hchainFn]
    simp [q]
  refine ⟨q, hq_mem, M.mem_rangeRep_iff.mpr ((M.isRangeName_def _ _).mpr ⟨K.2.isClosed,
    Or.inr ⟨hKne, fun i ↦ ?_, fun x hx U hU hxU ↦ ?_⟩⟩)⟩
  · obtain ⟨y, hyK, hy_rep, _⟩ := hpoint i
    refine ⟨fun m ↦ ?_, y, hyK, hy_rep⟩
    simp only [q, unpairSeq_apply, Nat.unpair_pair]; omega
  · obtain ⟨_, ⟨b₀, rfl⟩, hxb₀, hb₀U⟩ :=
      M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
    obtain ⟨k, hk_min, hb₀_mem⟩ := exists_minCover_code_of_finset M K.2 {b₀}
      (fun a ha ↦ (Finset.mem_singleton.mp ha) ▸ ⟨x, hx, hxb₀⟩)
    obtain ⟨s₀, hs₀⟩ := (hp k).mp hk_min
    let i := Nat.pair s₀ b₀
    have hpick_eq : mcPickBall (p i.unpair.1) i.unpair.2 = b₀ := by
      dsimp only [mcPickBall, i]; rw [Nat.unpair_pair, hs₀]
      exact ite_eq_left_iff.mpr fun h ↦
        absurd (decide_eq_true (hb₀_mem (Finset.mem_singleton_self b₀))) h
    obtain ⟨y, hyK, hy_rep, hy_cl0⟩ := hpoint i
    exact ⟨i, y, hyK, hy_rep, hb₀U ((hpick_eq ▸ hbaseSub i 0 (NFn i 0) (cFn i 0) rfl
      (by simpa [i] using hiNFn i 0) (hchainFn i 0)) hy_cl0)⟩

private def distTerm (μ : ℕ → ℕ → ℚ) (wj j ℓ a : ℕ) : ℚ :=
  μ (Nat.pair wj a.unpair.1) ℓ - (2 : ℚ)⁻¹ ^ ℓ - (2 : ℚ)⁻¹ ^ j - posRatNum a.unpair.2

private def distLBStepNat (μ : ℕ → ℕ → ℚ) (code a acc : ℕ) : ℕ :=
  let k := code.unpair.1; let wj := code.unpair.2.unpair.1
  let j := code.unpair.2.unpair.2.unpair.1; let ℓ := code.unpair.2.unpair.2.unpair.2
  if decide (a ∈ Finset.equivBitIndices k) then
    let v := distTerm μ wj j ℓ a
    if acc = 0 then encodeRat v + 1
    else encodeRat (min (Denumerable.ofNat ℚ (acc - 1)) v) + 1
  else acc

private def distLBNat (μ : ℕ → ℕ → ℚ) (code : ℕ) : ℚ :=
  Denumerable.ofNat ℚ ((Nat.rec 0 (distLBStepNat μ code) (code.unpair.1 + 1)) - 1)

private def distLB (μ : ℕ → ℕ → ℚ) (k wj j ℓ : ℕ) : ℚ :=
  distLBNat μ (Nat.pair k (Nat.pair wj (Nat.pair j ℓ)))

private lemma comp_distTerm_nat {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ fun (code a : ℕ) ↦
      distTerm μ code.unpair.2.unpair.1 code.unpair.2.unpair.2.unpair.1
        code.unpair.2.unpair.2.unpair.2 a := by
  have hc : Computable fun p : ℕ × ℕ ↦ p.1 := Computable.fst
  have ha : Computable fun p : ℕ × ℕ ↦ p.2 := Computable.snd
  have hwj := computable_unpair21.comp hc
  have hj := computable_unpair221.comp hc
  have hℓ := computable_unpair222.comp hc
  have hm := hμ.comp (computable_natPair.comp hwj (computable_unpair1.comp ha)) hℓ
  have hpℓ := computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) hℓ
  have hpj := computable_rat_pow.comp (cK ((2 : ℚ)⁻¹)) hj
  have hr := computable_posRatNum.comp (computable_unpair2.comp ha)
  exact computable₂_mk (computable_rat_sub.comp (computable_rat_sub.comp
    (computable_rat_sub.comp hm hpℓ) hpj) hr) fun _ _ ↦ rfl

private lemma comp_rat_min : Computable fun p : ℚ × ℚ ↦ min p.1 p.2 :=
  (computable_ite_bool (computable_rat_lt_decide.comp (Computable.fst.pair Computable.snd))
    Computable.fst Computable.snd).of_eq fun p ↦ by
    by_cases h : p.1 < p.2
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (not_lt.mp h)]

private lemma comp_distLBStepNat {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ fun (code : ℕ) (aacc : ℕ × ℕ) ↦ distLBStepNat μ code aacc.1 aacc.2 := by
  have hc : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1 := Computable.fst
  have ha : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hacc : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := Computable.snd.comp Computable.snd
  have hmem := Primrec.mem_equivBitIndices.decide.to_comp.comp (computable_unpair1.comp hc) ha
  have hv := (comp_distTerm_nat hμ).comp hc ha
  have hmin := computable_ite_bool (comp_eq hacc (cK (0 : ℕ)))
    (Computable.succ.comp ((Computable.encode (α := ℚ)).comp hv))
    (Computable.succ.comp ((Computable.encode (α := ℚ)).comp
      (comp_rat_min.comp
        (((Computable.ofNat ℚ).comp (Primrec.pred.to_comp.comp hacc)).pair hv))))
  exact computable₂_mk (computable_ite_bool hmem hmin hacc) fun code aacc ↦ by
    dsimp only [distLBStepNat]
    by_cases h1 : aacc.1 ∈ Finset.equivBitIndices code.unpair.1
    · simp only [h1, decide_true, ↓reduceIte]
      by_cases h2 : aacc.2 = 0 <;> simp [h2]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma comp_distLBNat {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable (distLBNat μ) := by
  have hrec := Computable.nat_rec (Primrec.succ.to_comp.comp computable_unpair1)
    (cK (0 : ℕ)) (comp_distLBStepNat hμ)
  exact ((Computable.ofNat ℚ).comp (Primrec.pred.to_comp.comp hrec)).of_eq fun _ ↦ rfl

private lemma distLB_spec (μ : ℕ → ℕ → ℚ) (k wj j ℓ : ℕ) :
    (∀ a ∈ Finset.equivBitIndices k, distLB μ k wj j ℓ ≤ distTerm μ wj j ℓ a) ∧
    ((Finset.equivBitIndices k).Nonempty →
      ∃ a ∈ Finset.equivBitIndices k, distLB μ k wj j ℓ = distTerm μ wj j ℓ a) := by
  set code := Nat.pair k (Nat.pair wj (Nat.pair j ℓ))
  have hc1 : code.unpair.1 = k := congrArg Prod.fst (Nat.unpair_pair _ _)
  have hstep_eq : ∀ a acc, distLBStepNat μ code a acc =
      if decide (a ∈ Finset.equivBitIndices k) then
        let v := distTerm μ wj j ℓ a
        if acc = 0 then encodeRat v + 1
        else encodeRat (min (Denumerable.ofNat ℚ (acc - 1)) v) + 1
      else acc := fun a acc ↦ by simp only [distLBStepNat, code, Nat.unpair_pair]
  let f : ℕ → ℕ := Nat.rec 0 (distLBStepNat μ code)
  have hinv : ∀ n : ℕ,
      (∀ a < n, a ∈ Finset.equivBitIndices k →
        Denumerable.ofNat ℚ (f n - 1) ≤ distTerm μ wj j ℓ a) ∧
      ((∃ a < n, a ∈ Finset.equivBitIndices k) →
        f n ≠ 0 ∧ ∃ a < n, a ∈ Finset.equivBitIndices k ∧
          Denumerable.ofNat ℚ (f n - 1) = distTerm μ wj j ℓ a) ∧
      ((∀ a < n, a ∉ Finset.equivBitIndices k) → f n = 0) := by
    intro n; induction n with
    | zero => exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ rfl⟩
    | succ n ih =>
      rcases ih with ⟨ih_le, ih_ex, ih_no⟩
      have hsucc : f (n + 1) = distLBStepNat μ code n (f n) := rfl
      rw [hsucc, hstep_eq]
      by_cases hn : n ∈ Finset.equivBitIndices k
      · simp only [hn, decide_true, ↓reduceIte]
        refine ⟨fun a ha hak ↦ ?_, fun _ ↦ ?_, fun hall ↦ absurd hn (hall n (Nat.lt_succ_self n))⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
          · obtain ⟨hne, _⟩ := ih_ex ⟨a, hlt, hak⟩
            simp only [hne, ↓reduceIte, Nat.add_sub_cancel, ofNat_encodeRat]
            exact (min_le_left _ _).trans (ih_le a hlt hak)
          · cases hfn : f a with
            | zero => simp only [↓reduceIte, Nat.add_sub_cancel, ofNat_encodeRat, le_refl]
            | succ m =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ofNat_encodeRat]
              exact min_le_right _ _
        · cases hfn : f n with
          | zero =>
            simp only [↓reduceIte]
            exact ⟨Nat.succ_ne_zero _, n, Nat.lt_succ_self n, hn, by
              rw [Nat.add_sub_cancel, ofNat_encodeRat]⟩
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            refine ⟨Nat.succ_ne_zero _, ?_⟩
            rcases le_total (Denumerable.ofNat ℚ (m + 1 - 1)) (distTerm μ wj j ℓ n) with hle | hle
            · obtain ⟨_, a₀, ha₀, ha₀k, heq⟩ := ih_ex (by
                by_contra hnone; push Not at hnone
                have := ih_no hnone; omega)
              rw [hfn] at heq
              exact ⟨a₀, Nat.lt_succ_of_lt ha₀, ha₀k, by
                rw [Nat.add_sub_cancel, ofNat_encodeRat, min_eq_left hle, heq]⟩
            · exact ⟨n, Nat.lt_succ_self n, hn, by
                rw [Nat.add_sub_cancel, ofNat_encodeRat, min_eq_right hle]⟩
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun a ha hak ↦ ih_le a ((Nat.lt_succ_iff_lt_or_eq.mp ha).resolve_right
          fun e ↦ hn (e ▸ hak)) hak, fun ⟨a, ha, hak⟩ ↦ ?_, fun hall ↦
          ih_no fun a ha ↦ hall a (Nat.lt_succ_of_lt ha)⟩
        obtain ⟨hne, a₀, ha₀, ha₀k, heq⟩ := ih_ex
          ⟨a, (Nat.lt_succ_iff_lt_or_eq.mp ha).resolve_right fun e ↦ hn (e ▸ hak), hak⟩
        exact ⟨hne, a₀, Nat.lt_succ_of_lt ha₀, ha₀k, heq⟩
  obtain ⟨hle, hex, _⟩ := hinv (k + 1)
  have heq_lb : distLB μ k wj j ℓ = Denumerable.ofNat ℚ (f (k + 1) - 1) := by
    dsimp only [distLB, distLBNat, f]; rw [hc1]
  rw [heq_lb]
  exact ⟨fun a ha ↦ hle a (mem_equivBitIndices_lt ha) ha, fun ⟨a, ha⟩ ↦
    let ⟨_, a₀, _, ha₀k, heq⟩ := hex ⟨a, mem_equivBitIndices_lt ha, ha⟩; ⟨a₀, ha₀k, heq⟩⟩

private def mcDistCode (u : List ℕ) (m : ℕ) : ℕ :=
  let s := m.unpair.2.unpair.1
  let j := m.unpair.2.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2.unpair.2
  Nat.pair (u.getD (2 * s) 0) (Nat.pair (u.getD (2 * j + 1) 0) (Nat.pair j ℓ))

private lemma comp_mcDistCode : Computable₂ mcDistCode := by
  have hu : Computable fun q : List ℕ × ℕ ↦ q.1 := Computable.fst
  have hm : Computable fun q : List ℕ × ℕ ↦ q.2 := Computable.snd
  have hs := computable_unpair21.comp hm
  have hj := computable_unpair221.comp hm; have hℓ := computable_unpair222.comp hm
  have hk := comp_getD 0 hu (comp_mul (cK (2 : ℕ)) hs)
  have hwj := comp_getD 0 hu (comp_add (comp_mul (cK (2 : ℕ)) hj) (cK (1 : ℕ)))
  exact computable₂_mk (computable_natPair.comp hk
    (computable_natPair.comp hwj (computable_natPair.comp hj hℓ))) fun _ _ ↦ rfl

private def mcDistOutAux (f : ℕ → ℚ) (u : List ℕ) (m : ℕ) : ℕ :=
  let n := m.unpair.1
  let code := mcDistCode u m
  if !decide (code.unpair.1 = 0) && decide (Denumerable.ofNat ℚ n < f code)
  then n + 1 else 0

private lemma comp_mcDistOutAux {f : ℕ → ℚ} (hf : Computable f) :
    Computable₂ (mcDistOutAux f) := by
  have hn : Computable fun q : List ℕ × ℕ ↦ q.2.unpair.1 := computable_unpair1.comp Computable.snd
  have hcode : Computable fun q : List ℕ × ℕ ↦ mcDistCode q.1 q.2 :=
    comp_mcDistCode.comp Computable.fst Computable.snd
  have hlt := computable_rat_lt_decide.comp (((Computable.ofNat ℚ).comp hn).pair (hf.comp hcode))
  have hnz := comp_not (comp_eq (computable_unpair1.comp hcode) (cK (0 : ℕ)))
  exact computable₂_mk (computable_ite_bool (comp_and hnz hlt) (Primrec.succ.to_comp.comp hn)
    (cK (0 : ℕ))) fun _ _ ↦ rfl

private lemma exists_minCover_to_dist {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃p : ℕ → ℕ⦄ ⦃K : CompactSets X⦄, K.1.Nonempty → K ∈ M.minCoverRep p →
        ∃ q ∈ F p, (⟨K.1, K.2.isClosed⟩ : ClosedSets X) ∈ M.distGreaterRep q := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  let g : (ℕ → ℕ) → ℕ → ℕ := fun pw m ↦
    let n := m.unpair.1; let s := m.unpair.2.unpair.1
    let j := m.unpair.2.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2.unpair.2
    let k := evenSubseq pw s; let wj := oddSubseq pw j
    if !decide (k = 0) && decide (Denumerable.ofNat ℚ n < distLB μ k wj j ℓ) then n + 1 else 0
  have hg_comp : IsType2Computable (fun pw ↦ Part.some (g pw)) := by
    let req : ℕ → ℕ := fun m ↦
      max (2 * m.unpair.2.unpair.1 + 1) (2 * m.unpair.2.unpair.2.unpair.1 + 2)
    have hreq : Computable req := Primrec.nat_max.to_comp.comp
      (comp_add (comp_mul (cK (2 : ℕ)) computable_unpair21) (cK (1 : ℕ)))
      (comp_add (comp_mul (cK (2 : ℕ)) computable_unpair221) (cK (2 : ℕ)))
    refine isType2Computable_of_prefixRead hreq
      (comp_mcDistOutAux (comp_distLBNat hμ_c)) fun pw m ↦ ?_
    have hcode_eq : mcDistCode (prefixWord pw (req m)) m =
        Nat.pair (evenSubseq pw m.unpair.2.unpair.1)
          (Nat.pair (oddSubseq pw m.unpair.2.unpair.2.unpair.1)
            (Nat.pair m.unpair.2.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.2)) := by
      dsimp only [mcDistCode, req, evenSubseq_apply, oddSubseq_apply]
      rw [getD_prefixWord pw (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0,
        getD_prefixWord pw (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0]
    dsimp only [g, mcDistOutAux, distLB]
    rw [hcode_eq, Nat.unpair_pair]
    rfl
  obtain ⟨S, hSc, hS⟩ := exists_smn_eta
    ⟨_, isBaireContGDelta_iff_isType2Continuous.mpr hg_comp.isType2Continuous⟩ hg_comp
  refine ⟨fun p ↦ Part.some (S p), hSc, fun p K hKne hp ↦ ?_⟩
  rw [M.mem_minCoverRep_iff] at hp
  refine ⟨S p, Part.mem_some _,
    M.mem_distGreaterRep_iff.mpr (isRealizer_lift_iff.mpr fun w x hx ↦ ?_)⟩
  refine ⟨g (interleaveSeq p w), by rw [hS p w]; exact Part.mem_some _,
    mem_erealLowerRep_iff.mpr fun n ↦ ?_⟩
  rw [setDistEReal_of_nonempty hKne, EReal.coe_lt_coe_iff]
  constructor
  · intro hlt
    set δ := Metric.infDist x K.1 - (Denumerable.ofNat ℚ n : ℝ)
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨j, hj⟩ := pow2_lt 2 (show (0 : ℝ) < δ / 4 by linarith)
    obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (show (0 : ℝ) < δ / 4 by linarith)
    obtain ⟨k, hk_min, hk_rad⟩ := exists_minCover_code_of_rad_lt M K.2
      (show (0 : ℝ) < δ / 8 by linarith)
    obtain ⟨s, hs⟩ := (hp k).mp hk_min
    rw [isMinIdealCover_def, isIdealCover_def] at hk_min
    have hkne : (Finset.equivBitIndices k).Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hKne; obtain ⟨a₀, ha₀, _⟩ := Set.mem_iUnion₂.mp (hk_min.1 hy₀)
      exact ⟨a₀, ha₀⟩
    obtain ⟨a, ha_mem, ha_eq⟩ := (distLB_spec μ k (w j) j ℓ).2 hkne
    obtain ⟨y_a, hy_aK, hy_ab⟩ := hk_min.2 a ha_mem
    have hrad_a : (posRatNum a.unpair.2 : ℝ) < δ / 8 := hk_rad a ha_mem
    have hdist_ay : dist (M.denseSeq a.unpair.1) y_a ≤ (posRatNum a.unpair.2 : ℝ) := by
      rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hy_ab; exact hy_ab.le
    have hinf_le : Metric.infDist x K.1 ≤ dist x y_a := Metric.infDist_le_dist_of_mem hy_aK
    have hwx := M.dist_denseSeq_le_of_mem_cauchyRep hx j
    have hμa := (abs_sub_le_iff.mp (hμ (w j) a.unpair.1 ℓ)).1
    have htri := dist_triangle x (M.denseSeq (w j)) y_a
    have htri2 := dist_triangle (M.denseSeq (w j)) (M.denseSeq a.unpair.1) y_a
    rw [dist_comm x (M.denseSeq (w j))] at htri
    have hq_lt : ((Denumerable.ofNat ℚ n : ℚ) : ℝ) < (distLB μ k (w j) j ℓ : ℝ) := by
      rw [ha_eq]; dsimp only [distTerm]; push_cast; rw [← two_zpow_neg, ← two_zpow_neg]
      rw [← two_zpow_neg] at hj hℓ; linarith
    have hk_ne : k ≠ 0 := by rintro rfl; simp at hkne
    let m := Nat.pair n (Nat.pair s (Nat.pair j ℓ))
    refine ⟨m, ?_, ?_⟩
    · dsimp only [g]; simp only [m, Nat.unpair_pair, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq, hs, hk_ne, decide_false, Bool.not_false,
        Bool.true_and, decide_eq_true (by exact_mod_cast hq_lt : Denumerable.ofNat ℚ n <
          distLB μ k (w j) j ℓ), ↓reduceIte]; omega
    · dsimp only [g]; simp only [m, Nat.unpair_pair, evenSubseq_interleaveSeq,
        oddSubseq_interleaveSeq, hs, hk_ne, decide_false, Bool.not_false,
        Bool.true_and, decide_eq_true (by exact_mod_cast hq_lt : Denumerable.ofNat ℚ n <
          distLB μ k (w j) j ℓ), ↓reduceIte]; omega
  · rintro ⟨m, hge, heq⟩; dsimp only [g] at hge heq; split_ifs at hge heq with hok
    · obtain ⟨hk_ne, hq_lt⟩ := Bool.and_eq_true_iff.mp hok
      have hk_ne' : evenSubseq (interleaveSeq p w) m.unpair.2.unpair.1 ≠ 0 := by
        simpa using hk_ne
      rw [evenSubseq_interleaveSeq] at hk_ne' hq_lt; rw [oddSubseq_interleaveSeq] at hq_lt
      have hq_lt' := of_decide_eq_true hq_lt
      have hn_eq : m.unpair.1 = n := by omega
      rw [hn_eq] at hq_lt'
      set s := m.unpair.2.unpair.1; set j := m.unpair.2.unpair.2.unpair.1
      set ℓ := m.unpair.2.unpair.2.unpair.2
      have hk_min := (isMinIdealCover_def _ _ _).mp ((hp (p s)).mpr ⟨s, rfl⟩)
      rw [isIdealCover_def] at hk_min
      have hq_real : (Denumerable.ofNat ℚ n : ℝ) < (distLB μ (p s) (w j) j ℓ : ℝ) := by
        exact_mod_cast hq_lt'
      obtain ⟨y₀, hy₀K, hy₀_min⟩ := K.2.exists_isMinOn hKne
        (continuous_const.dist continuous_id).continuousOn
      have hinf_eq : Metric.infDist x K.1 = dist x y₀ :=
        le_antisymm (Metric.infDist_le_dist_of_mem hy₀K)
          ((Metric.le_infDist hKne).mpr fun y hy ↦ hy₀_min hy)
      rw [hinf_eq]
      obtain ⟨a, ha_mem, hy₀_a⟩ := Set.mem_iUnion₂.mp (hk_min.1 hy₀K)
      rw [M.stdBallNum_apply, Metric.mem_ball] at hy₀_a
      have hlb_a : (distLB μ (p s) (w j) j ℓ : ℝ) ≤ (distTerm μ (w j) j ℓ a : ℝ) := by
        exact_mod_cast (distLB_spec μ (p s) (w j) j ℓ).1 a ha_mem
      dsimp only [distTerm] at hlb_a; push_cast at hlb_a; rw [← two_zpow_neg,
        ← two_zpow_neg] at hlb_a
      have hwx := M.dist_denseSeq_le_of_mem_cauchyRep hx j
      have hμa := (abs_sub_le_iff.mp (hμ (w j) a.unpair.1 ℓ)).2
      have htri1 := dist_triangle (M.denseSeq (w j)) x y₀
      have htri2 := dist_triangle (M.denseSeq (w j)) y₀ (M.denseSeq a.unpair.1)
      linarith
    · omega

private lemma mem_pairMap {P₁ P₂ : Part (ℕ → ℕ)} {q₁ q₂ : ℕ → ℕ} (h₁ : q₁ ∈ P₁) (h₂ : q₂ ∈ P₂) :
    interleaveSeq q₁ q₂ ∈ P₁.bind fun a ↦ P₂.map fun b ↦ interleaveSeq a b :=
  Part.mem_bind_iff.mpr ⟨q₁, h₁, (Part.mem_map_iff _).mpr ⟨q₂, h₂, rfl⟩⟩

private lemma t2_pairMap {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)} (h₁ : IsType2Computable F₁)
    (h₂ : IsType2Computable F₂) : IsType2Computable (fun p ↦ (F₁ p).bind fun q₁ ↦
      (F₂ p).map fun q₂ ↦ interleaveSeq q₁ q₂) := by
  simpa only [pairStream_eq_interleaveSeq] using h₁.pair h₂

/-- Restriction of `M.minCoverRep` to nonempty compact sets reduces to `M.rangeDistRep`
(`δ_{min-cover}|^{K*(X)} ≤ (δ_range ⊓ δ_{dist}^>)|^{K*(X)}`). -/
theorem repLe_rangeDistRep_minCoverRep_nonempty {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (M.minCoverRep.subtype fun K : CompactSets X ↦ K.1.Nonempty)
      M.rangeDistRep
      (PFun.lift fun K : {K : CompactSets X // K.1.Nonempty} ↦
        (⟨K.1.1, K.1.2.isClosed⟩ : ClosedSets X)) := by
  obtain ⟨Fr, hFr_c, hFr⟩ := exists_minCover_to_range M
  obtain ⟨Fd, hFd_c, hFd⟩ := exists_minCover_to_dist M
  refine isComputableMap_iff.mpr ⟨_, t2_pairMap hFr_c hFd_c,
    isRealizer_lift_iff.mpr fun p K hp ↦ ?_⟩
  rw [Representation.mem_subtype_iff] at hp
  obtain ⟨qr, hqr, hKr⟩ := hFr K.2 hp
  obtain ⟨qd, hqd, hKd⟩ := hFd K.2 hp
  refine ⟨interleaveSeq qr qd, mem_pairMap hqr hqd, M.mem_rangeDistRep_iff.mpr ?_⟩
  simpa only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using ⟨hKr, hKd⟩

/-- `M.minCoverRep` reduces to `closedSetRep M.stdBallNum`
(`δ_{min-cover} ≤ δ_{Π⁰₁(X)}|^{K(X)}`). -/
theorem repLe_closedSetRep_minCoverRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap M.minCoverRep (closedSetRep M.stdBallNum)
      (PFun.lift fun K : CompactSets X ↦ (⟨K.1, K.2.isClosed⟩ : ClosedSets X)) := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  let F : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦
    let s := m.unpair.1; let d := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
    let k := p s
    if allRange (k + 1) (fun a ↦ !decide (a ∈ Finset.equivBitIndices k) || ballDisjChk μ d a ℓ)
    then d + 1 else 0
  have hF_comp : IsType2Computable (fun p ↦ Part.some (F p)) := by
    let req : ℕ → ℕ := fun m ↦ m.unpair.1 + 1
    let out : List ℕ → ℕ → ℕ := fun u m ↦
      let s := m.unpair.1; let d := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
      let k := u.getD s 0
      if allRange (k + 1) (fun a ↦ !decide (a ∈ Finset.equivBitIndices k) || ballDisjChk μ d a ℓ)
      then d + 1 else 0
    have hreq : Computable req := Primrec.succ.to_comp.comp computable_unpair1
    have hout : Computable₂ out := by
      have hu : Computable fun q : List ℕ × ℕ ↦ q.1 := Computable.fst
      have hm : Computable fun q : List ℕ × ℕ ↦ q.2 := Computable.snd
      have hs := computable_unpair1.comp hm; have hd := computable_unpair21.comp hm
      have hk := comp_getD 0 hu hs
      have hpred : Computable₂ fun (q : List ℕ × ℕ) (a : ℕ) ↦
          !decide (a ∈ Finset.equivBitIndices (q.1.getD q.2.unpair.1 0)) ||
            ballDisjChk μ q.2.unpair.2.unpair.1 a q.2.unpair.2.unpair.2 := by
        have hq : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1 := Computable.fst
        have ha : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := Computable.snd
        have hk' := comp_getD 0 (Computable.fst.comp hq)
          (computable_unpair1.comp (Computable.snd.comp hq))
        have hd' := computable_unpair21.comp (Computable.snd.comp hq)
        have hℓ' := computable_unpair22.comp (Computable.snd.comp hq)
        exact computable₂_mk (comp_or (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp
          hk' ha)) ((comp_ballDisjChk hμ_c).comp (hd'.pair (ha.pair hℓ')))) fun _ _ ↦ rfl
      exact computable₂_mk (computable_ite_bool (computable_allRange
        (Primrec.succ.to_comp.comp hk) hpred) (Primrec.succ.to_comp.comp hd)
          (cK (0 : ℕ))) fun _ _ ↦ rfl
    refine isType2Computable_of_prefixRead hreq hout fun p m ↦ ?_
    dsimp only [F, out, req]; rw [getD_prefixWord p (Nat.lt_succ_self _) 0]
  refine isComputableMap_iff.mpr ⟨_, hF_comp, isRealizer_lift_iff.mpr fun p K hp ↦ ?_⟩
  rw [M.mem_minCoverRep_iff] at hp
  refine ⟨F p, Part.mem_some _, mem_closedSetRep_iff.mpr (Set.ext fun x ↦ ?_)⟩
  change x ∈ K.1 ↔ x ∉ openSetOfName M.stdBallNum (F p)
  rw [← not_iff_not, not_not, mem_openSetOfName_iff]
  constructor
  · intro hxK
    by_cases hKne : K.1.Nonempty
    · have hδ : 0 < Metric.infDist x K.1 := (K.2.isClosed.notMem_iff_infDist_pos hKne).mp hxK
      obtain ⟨d, hxd, hdrad⟩ :=
        exists_stdBall_near M x (show (0 : ℝ) < Metric.infDist x K.1 / 8 by linarith)
      obtain ⟨k, hk_min, hk_rad⟩ := exists_minCover_code_of_rad_lt M K.2
        (show (0 : ℝ) < Metric.infDist x K.1 / 8 by linarith)
      obtain ⟨s, hs⟩ := (hp k).mp hk_min
      rw [isMinIdealCover_def, isIdealCover_def] at hk_min
      have hdisj_k : ∀ a ∈ Finset.equivBitIndices k,
          (posRatNum d.unpair.2 : ℝ) + (posRatNum a.unpair.2 : ℝ) +
            Metric.infDist x K.1 / 4 <
            dist (M.denseSeq d.unpair.1) (M.denseSeq a.unpair.1) := by
        intro a ha
        obtain ⟨y_a, hy_aK, hy_ab⟩ := hk_min.2 a ha
        have hrad_a : (posRatNum a.unpair.2 : ℝ) < Metric.infDist x K.1 / 8 := hk_rad a ha
        have hinf_le : Metric.infDist x K.1 ≤ dist x y_a := Metric.infDist_le_dist_of_mem hy_aK
        rw [M.stdBallNum_apply, Metric.mem_ball] at hy_ab hxd
        have htri1 := dist_triangle x (M.denseSeq d.unpair.1) (M.denseSeq a.unpair.1)
        have htri2 := dist_triangle x (M.denseSeq a.unpair.1) y_a
        rw [dist_comm (M.denseSeq a.unpair.1) y_a] at htri2
        linarith
      obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (show (0 : ℝ) < Metric.infDist x K.1 / 4 by linarith)
      have hℓ_all : ∀ a ∈ Finset.equivBitIndices k, ballDisjChk μ d a ℓ = true := by
        intro a ha; rw [ballDisjChk, decide_eq_true_iff]
        have hμa := (abs_sub_le_iff.mp (hμ d.unpair.1 a.unpair.1 ℓ)).1
        have hd_a := hdisj_k a ha
        exact_mod_cast (by
          push_cast; rw [← two_zpow_neg]; rw [← two_zpow_neg] at hℓ; linarith :
          ((posRatNum d.unpair.2 + posRatNum a.unpair.2 + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) <
            (μ (Nat.pair d.unpair.1 a.unpair.1) ℓ : ℝ))
      let m := Nat.pair s (Nat.pair d ℓ)
      have hall_m : allRange (p s + 1)
          (fun a ↦ !decide (a ∈ Finset.equivBitIndices (p s)) || ballDisjChk μ d a ℓ) = true :=
        allRange_eq_true.mpr fun a _ ↦ by
          by_cases ha : a ∈ Finset.equivBitIndices (p s)
          · rw [hs] at ha; simp [hℓ_all a ha]
          · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
      refine ⟨m, ?_, ?_⟩
      · dsimp only [F]; simp only [m, Nat.unpair_pair, hall_m, ↓reduceIte]; omega
      · dsimp only [F]; simp only [m, Nat.unpair_pair, hall_m, ↓reduceIte, Nat.add_sub_cancel]
        exact hxd
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      have hk0 : IsMinIdealCover M.stdBallNum K.1 0 := by
        rw [isMinIdealCover_def, isIdealCover_def]
        exact ⟨fun z hz ↦ absurd (hKne ▸ hz) (Set.notMem_empty z), fun a ha ↦ by simp at ha⟩
      obtain ⟨s, hs⟩ := (hp 0).mp hk0
      obtain ⟨d, hxd, _⟩ := exists_stdBall_near M x (ε := 1) one_pos
      let m := Nat.pair s (Nat.pair d 0)
      have hall_m : allRange (p s + 1)
          (fun a ↦ !decide (a ∈ Finset.equivBitIndices (p s)) || ballDisjChk μ d a 0) = true :=
        allRange_eq_true.mpr fun a _ ↦ by rw [hs]; simp
      refine ⟨m, ?_, ?_⟩
      · dsimp only [F]; simp only [m, Nat.unpair_pair, hall_m, ↓reduceIte]; omega
      · dsimp only [F]; simp only [m, Nat.unpair_pair, hall_m, ↓reduceIte, Nat.add_sub_cancel]
        exact hxd
  · rintro ⟨m, hge, hxm⟩ hxK; dsimp only [F] at hge hxm; split_ifs at hge hxm with hall
    · rw [Nat.add_sub_cancel] at hxm
      have hk_min := (isMinIdealCover_def _ _ _).mp ((hp (p m.unpair.1)).mpr ⟨m.unpair.1, rfl⟩)
      rw [isIdealCover_def] at hk_min
      obtain ⟨a, ha_mem, hxa⟩ := Set.mem_iUnion₂.mp (hk_min.1 hxK)
      have ha_chk := allRange_eq_true.mp hall a (mem_equivBitIndices_lt ha_mem)
      simp only [ha_mem, decide_true, Bool.not_true, Bool.false_or] at ha_chk
      have hxm_cl : x ∈ M.stdClosedBallNum m.unpair.2.unpair.1 := by
        rw [M.stdClosedBallNum_def]; rw [M.stdBallNum_apply] at hxm
        exact Metric.ball_subset_closedBall hxm
      have hxa_cl : x ∈ M.stdClosedBallNum a := by
        rw [M.stdClosedBallNum_def]; rw [M.stdBallNum_apply] at hxa
        exact Metric.ball_subset_closedBall hxa
      exact Set.disjoint_left.mp (disj_of_ballDisjChk hμ ha_chk) hxm_cl hxa_cl
    · omega

private def singAllPred (μ : ℕ → ℕ → ℚ) (u : List ℕ) (m a : ℕ) : Bool :=
  let k := m.unpair.1; let j := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
  let c := Nat.pair (u.getD j 0) (Nat.pair 0 (2 ^ j - 1))
  !decide (a ∈ Finset.equivBitIndices k) || ballInclChk μ c a ℓ

private lemma comp_singAllPred {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ fun (q : List ℕ × ℕ) (a : ℕ) ↦ singAllPred μ q.1 q.2 a := by
  have hq : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1 := Computable.fst
  have ha : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := Computable.snd
  have hk := computable_unpair1.comp (Computable.snd.comp hq)
  have hj := computable_unpair1.comp (computable_unpair2.comp (Computable.snd.comp hq))
  have hℓ := computable_unpair2.comp (computable_unpair2.comp (Computable.snd.comp hq))
  have hc := computable_natPair.comp (comp_getD 0 (Computable.fst.comp hq) hj)
    (computable_natPair.comp (cK (0 : ℕ)) (Primrec.pred.to_comp.comp
      (Primrec.nat_pow.to_comp.comp (cK (2 : ℕ)) hj)))
  exact computable₂_mk (comp_or (comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp hk ha))
    ((comp_ballInclChk hμ).comp (hc.pair (ha.pair hℓ)))) fun _ _ ↦ rfl

private def singOut (μ : ℕ → ℕ → ℚ) (u : List ℕ) (m : ℕ) : ℕ :=
  let k := m.unpair.1
  if decide (k ≠ 0) && allRange (k + 1) (singAllPred μ u m) then k
  else 2 ^ Nat.pair (u.getD 0 0) (posRatCode 2)

private lemma comp_singOut {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (singOut μ) := by
  have hu : Computable fun p : List ℕ × ℕ ↦ p.1 := Computable.fst
  have hm : Computable fun p : List ℕ × ℕ ↦ p.2 := Computable.snd
  have hk := computable_unpair1.comp hm
  have hall := computable_allRange (Primrec.succ.to_comp.comp hk) (comp_singAllPred hμ)
  have hfb := Primrec.nat_pow.to_comp.comp (cK (2 : ℕ))
    (computable_natPair.comp (comp_getD 0 hu (cK (0 : ℕ))) (cK (posRatCode 2)))
  exact computable₂_mk (computable_ite_bool (comp_and (comp_not (comp_eq hk (cK (0 : ℕ)))) hall)
    hk hfb) fun _ _ ↦ rfl

private def singFn (μ : ℕ → ℕ → ℚ) (p : ℕ → ℕ) (m : ℕ) : ℕ :=
  let k := m.unpair.1; let j := m.unpair.2.unpair.1; let ℓ := m.unpair.2.unpair.2
  let c := Nat.pair (p j) (Nat.pair 0 (2 ^ j - 1))
  if decide (k ≠ 0) && allRange (k + 1)
      (fun a ↦ !decide (a ∈ Finset.equivBitIndices k) || ballInclChk μ c a ℓ)
  then k else 2 ^ Nat.pair (p 0) (posRatCode 2)

private lemma t2_singFn {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    IsType2Computable (fun p ↦ Part.some (singFn μ p)) := by
  let req : ℕ → ℕ := fun m ↦ max 1 (m.unpair.2.unpair.1 + 1)
  have hreq : Computable req := Primrec.nat_max.to_comp.comp (cK (1 : ℕ))
    (Primrec.succ.to_comp.comp computable_unpair21)
  refine isType2Computable_of_prefixRead hreq (comp_singOut hμ) fun p m ↦ ?_
  dsimp only [singFn, singOut, req]
  have h0 : (prefixWord p (max 1 (m.unpair.2.unpair.1 + 1))).getD 0 0 = p 0 :=
    getD_prefixWord p (lt_of_lt_of_le (Nat.lt_succ_self 0) (le_max_left _ _)) 0
  have hj : (prefixWord p (max 1 (m.unpair.2.unpair.1 + 1))).getD m.unpair.2.unpair.1 0 =
      p m.unpair.2.unpair.1 :=
    getD_prefixWord p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0
  rw [h0]
  have hall_eq : allRange (m.unpair.1 + 1)
      (fun a ↦ !decide (a ∈ Finset.equivBitIndices m.unpair.1) ||
        ballInclChk μ (Nat.pair (p m.unpair.2.unpair.1) (Nat.pair 0 (2 ^ m.unpair.2.unpair.1 - 1)))
          a m.unpair.2.unpair.2) =
      allRange (m.unpair.1 + 1)
        (singAllPred μ (prefixWord p (max 1 (m.unpair.2.unpair.1 + 1))) m) :=
    allRange_congr fun a _ ↦ by dsimp only [singAllPred]; rw [hj]
  rw [hall_eq]

/-- The singleton map `x ↦ {x}` is computable from `M.cauchyRep` to `M.minCoverRep`. -/
theorem isComputableMap_singleton_minCoverRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap M.cauchyRep M.minCoverRep
      (PFun.lift fun x : X ↦ (⟨{x}, isCompact_singleton⟩ : CompactSets X)) := by
  obtain ⟨μ, hμ_c, hμ⟩ := ex_distApprox M
  refine isComputableMap_iff.mpr ⟨_, t2_singFn hμ_c, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
  refine ⟨singFn μ p, Part.mem_some _, M.mem_minCoverRep_iff.mpr fun k ↦ ?_⟩
  have hfb_min : IsMinIdealCover M.stdBallNum {x} (2 ^ Nat.pair (p 0) (posRatCode 2)) := by
    have hmem : x ∈ M.stdBallNum (Nat.pair (p 0) (posRatCode 2)) := by
      simp only [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode (by norm_num : (0:ℚ)<2),
        Metric.mem_ball]
      rw [dist_comm]
      have h0 : dist (M.denseSeq (p 0)) x ≤ 1 := by
        simpa using M.dist_denseSeq_le_of_mem_cauchyRep hx 0
      norm_num; linarith
    rw [isMinIdealCover_def, isIdealCover_def, equivBitIndices_two_pow]
    refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_singleton_self _, hmem⟩
    · obtain rfl := Finset.mem_singleton.mp ha
      exact ⟨x, Set.mem_singleton x, hmem⟩
  constructor
  · intro hk_min
    rw [isMinIdealCover_def, isIdealCover_def] at hk_min
    have hkne : (Finset.equivBitIndices k).Nonempty := by
      obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.mp (hk_min.1 (Set.mem_singleton x)); exact ⟨a, ha⟩
    have hk_ne : k ≠ 0 := by rintro rfl; simp at hkne
    have hxa_all : ∀ a ∈ Finset.equivBitIndices k, x ∈ M.stdBallNum a := fun a ha ↦ by
      obtain ⟨z, rfl, hza⟩ := hk_min.2 a ha; exact hza
    have hδ_pos : ∀ a : {a // a ∈ Finset.equivBitIndices k},
        (0 : ℝ) < (posRatNum a.1.unpair.2 : ℝ) - dist x (M.denseSeq a.1.unpair.1) := fun a ↦ by
      have h := hxa_all a.1 a.2; rw [M.stdBallNum_apply, Metric.mem_ball] at h; linarith
    set δ₀ := (Finset.equivBitIndices k).attach.inf' (Finset.attach_nonempty_iff.mpr hkne)
      (fun a ↦ (posRatNum a.1.unpair.2 : ℝ) - dist x (M.denseSeq a.1.unpair.1))
    have hδ₀ : 0 < δ₀ := by rw [Finset.lt_inf'_iff]; exact fun a _ ↦ hδ_pos a
    obtain ⟨j, hj⟩ := pow2_lt 2 (show (0 : ℝ) < δ₀ / 2 by linarith)
    obtain ⟨ℓ, hℓ⟩ := pow2_lt 2 (show (0 : ℝ) < δ₀ / 2 by linarith)
    set c := Nat.pair (p j) (Nat.pair 0 (2 ^ j - 1))
    have hc1 : c.unpair.1 = p j := congrArg Prod.fst (Nat.unpair_pair _ _)
    have hc2 : c.unpair.2 = Nat.pair 0 (2 ^ j - 1) := congrArg Prod.snd (Nat.unpair_pair _ _)
    have hc_rad : (posRatNum c.unpair.2 : ℝ) = (2 : ℝ) ^ (-(j : ℤ)) := by
      rw [hc2, posRatNum_def, Nat.unpair_pair, Nat.sub_add_cancel Nat.one_le_two_pow]
      push_cast; rw [one_div, two_zpow_neg, inv_pow]
    have hℓ_all : ∀ a ∈ Finset.equivBitIndices k, ballInclChk μ c a ℓ = true := by
      intro a ha; rw [ballInclChk, decide_eq_true_iff]
      have hle_inf : δ₀ ≤ (posRatNum a.unpair.2 : ℝ) - dist x (M.denseSeq a.unpair.1) :=
        Finset.inf'_le _ (Finset.mem_attach _ ⟨a, ha⟩)
      have hxj := M.dist_denseSeq_le_of_mem_cauchyRep hx j
      have htri := dist_triangle (M.denseSeq (p j)) x (M.denseSeq a.unpair.1)
      have hμa := (abs_sub_le_iff.mp (hμ c.unpair.1 a.unpair.1 ℓ)).2
      rw [hc1] at hμa
      exact_mod_cast (by
        push_cast; rw [hc1, hc_rad, ← two_zpow_neg]
        rw [← two_zpow_neg] at hj hℓ; linarith :
        ((μ (Nat.pair c.unpair.1 a.unpair.1) ℓ + (2 : ℚ)⁻¹ ^ ℓ + posRatNum c.unpair.2 : ℚ) : ℝ) <
          (posRatNum a.unpair.2 : ℝ))
    let m := Nat.pair k (Nat.pair j ℓ)
    have hall_m : allRange (k + 1)
        (fun a ↦ !decide (a ∈ Finset.equivBitIndices k) || ballInclChk μ c a ℓ) = true :=
      allRange_eq_true.mpr fun a _ ↦ by
        by_cases ha : a ∈ Finset.equivBitIndices k
        · simp [hℓ_all a ha]
        · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
    refine ⟨m, ?_⟩
    have hm1 : m.unpair.1 = k := congrArg Prod.fst (Nat.unpair_pair _ _)
    have hm21 : m.unpair.2.unpair.1 = j := by dsimp only [m]; rw [Nat.unpair_pair, Nat.unpair_pair]
    have hm22 : m.unpair.2.unpair.2 = ℓ := by dsimp only [m]; rw [Nat.unpair_pair, Nat.unpair_pair]
    dsimp only [singFn]; rw [hm1, hm21, hm22, decide_eq_true hk_ne, hall_m]; rfl
  · rintro ⟨m, hk⟩; rw [← hk]; dsimp only [singFn]
    split_ifs with hok
    · obtain ⟨hk_ne, hall⟩ := Bool.and_eq_true_iff.mp hok
      have hk_ne' : m.unpair.1 ≠ 0 := of_decide_eq_true hk_ne
      set k' := m.unpair.1; set j := m.unpair.2.unpair.1; set ℓ := m.unpair.2.unpair.2
      set c := Nat.pair (p j) (Nat.pair 0 (2 ^ j - 1))
      have hc1 : c.unpair.1 = p j := congrArg Prod.fst (Nat.unpair_pair _ _)
      have hc2 : c.unpair.2 = Nat.pair 0 (2 ^ j - 1) := congrArg Prod.snd (Nat.unpair_pair _ _)
      have hxc : x ∈ M.stdClosedBallNum c := by
        rw [M.stdClosedBallNum_def, Metric.mem_closedBall, hc1, hc2, posRatNum_def, Nat.unpair_pair,
          Nat.sub_add_cancel Nat.one_le_two_pow, dist_comm]
        push_cast; rw [one_div, ← inv_pow, ← two_zpow_neg]
        exact M.dist_denseSeq_le_of_mem_cauchyRep hx j
      have hxa : ∀ a ∈ Finset.equivBitIndices k', x ∈ M.stdBallNum a := fun a ha ↦ by
        have h1 := allRange_eq_true.mp hall a (mem_equivBitIndices_lt ha)
        simp only [ha, decide_true, Bool.not_true, Bool.false_or] at h1
        exact M.stdClosedBall_subset_of_formalIncl (formalIncl_of_ballInclChk hμ h1) hxc
      have hkne : (Finset.equivBitIndices k').Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hk_ne' (Finset.equivBitIndices.injective (by simp [hempty]))
      obtain ⟨a₀, ha₀⟩ := hkne
      rw [isMinIdealCover_def, isIdealCover_def]
      refine ⟨?_, fun a ha ↦ ⟨x, Set.mem_singleton x, hxa a ha⟩⟩
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact Set.mem_iUnion₂.mpr ⟨a₀, ha₀, hxa a₀ ha₀⟩
    · exact hfb_min

/-- Binary union on `CompactSets X` is computable with respect to `M.minCoverRep`. -/
theorem isComputableMap_minCoverRep_union {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (M.minCoverRep.prod M.minCoverRep) M.minCoverRep
      (PFun.lift fun KL : CompactSets X × CompactSets X ↦
        (⟨KL.1.1 ∪ KL.2.1, KL.1.2.union KL.2.2⟩ : CompactSets X)) := by
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w m ↦
    evenSubseq w m.unpair.1 ||| oddSubseq w m.unpair.2
  have hF_comp : IsType2Computable (fun w ↦ Part.some (F w)) := by
    let req : ℕ → ℕ := fun m ↦ max (2 * m.unpair.1 + 1) (2 * m.unpair.2 + 2)
    let out : List ℕ → ℕ → ℕ := fun u m ↦
      u.getD (2 * m.unpair.1) 0 ||| u.getD (2 * m.unpair.2 + 1) 0
    have hreq : Computable req := Primrec.nat_max.to_comp.comp
      (comp_add (comp_mul (cK (2 : ℕ)) computable_unpair1) (cK (1 : ℕ)))
      (comp_add (comp_mul (cK (2 : ℕ)) computable_unpair2) (cK (2 : ℕ)))
    have hout : Computable₂ out := computable₂_mk
      (Primrec.nat_lor.to_comp.comp
        (comp_getD 0 (Computable.fst : Computable fun p : List ℕ × ℕ ↦ p.1)
          (comp_mul (cK (2 : ℕ)) (computable_unpair1.comp
            (Computable.snd : Computable fun p : List ℕ × ℕ ↦ p.2))))
        (comp_getD 0 (Computable.fst : Computable fun p : List ℕ × ℕ ↦ p.1)
          (comp_add (comp_mul (cK (2 : ℕ)) (computable_unpair2.comp
            (Computable.snd : Computable fun p : List ℕ × ℕ ↦ p.2))) (cK (1 : ℕ)))))
      fun _ _ ↦ rfl
    refine isType2Computable_of_prefixRead hreq hout fun w m ↦ ?_
    dsimp only [F, out, req, evenSubseq_apply, oddSubseq_apply]
    rw [getD_prefixWord w (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0,
      getD_prefixWord w (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0]
  refine isComputableMap_iff.mpr ⟨_, hF_comp, isRealizer_lift_iff.mpr fun w KL hw ↦ ?_⟩
  obtain ⟨hK, hL⟩ := Representation.mem_prod_iff.mp hw
  rw [M.mem_minCoverRep_iff] at hK hL
  refine ⟨F w, Part.mem_some _, M.mem_minCoverRep_iff.mpr fun k ↦ ?_⟩
  constructor
  · intro hk_min
    classical
    rw [isMinIdealCover_def, isIdealCover_def] at hk_min
    let S := Finset.equivBitIndices k
    let S₁ := S.filter fun a ↦ (KL.1.1 ∩ M.stdBallNum a).Nonempty
    let S₂ := S.filter fun a ↦ (KL.2.1 ∩ M.stdBallNum a).Nonempty
    have hS_eq : S = S₁ ∪ S₂ := by
      ext a; simp only [S₁, S₂, Finset.mem_union]
      refine ⟨fun ha ↦ ?_, fun h ↦ h.elim (fun h1 ↦ (Finset.mem_filter.mp h1).1)
        (fun h2 ↦ (Finset.mem_filter.mp h2).1)⟩
      obtain ⟨z, hzKL, hza⟩ := hk_min.2 a ha
      exact hzKL.elim (fun hzK ↦ Or.inl (Finset.mem_filter.mpr ⟨ha, z, hzK, hza⟩))
        (fun hzL ↦ Or.inr (Finset.mem_filter.mpr ⟨ha, z, hzL, hza⟩))
    have h₁ : IsMinIdealCover M.stdBallNum KL.1.1 (Finset.equivBitIndices.symm S₁) := by
      rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun z hzK ↦ ?_, fun a ha ↦ ?_⟩
      · rw [Finset.equivBitIndices.apply_symm_apply]
        obtain ⟨a, haS, hza⟩ := Set.mem_iUnion₂.mp (hk_min.1 (Or.inl hzK))
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, z, hzK, hza⟩, hza⟩
      · rw [Finset.equivBitIndices.apply_symm_apply] at ha; exact (Finset.mem_filter.mp ha).2
    have h₂ : IsMinIdealCover M.stdBallNum KL.2.1 (Finset.equivBitIndices.symm S₂) := by
      rw [isMinIdealCover_def, isIdealCover_def]; refine ⟨fun z hzL ↦ ?_, fun a ha ↦ ?_⟩
      · rw [Finset.equivBitIndices.apply_symm_apply]
        obtain ⟨a, haS, hza⟩ := Set.mem_iUnion₂.mp (hk_min.1 (Or.inr hzL))
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, z, hzL, hza⟩, hza⟩
      · rw [Finset.equivBitIndices.apply_symm_apply] at ha; exact (Finset.mem_filter.mp ha).2
    obtain ⟨i, hi⟩ := (hK _).mp h₁
    obtain ⟨j, hj⟩ := (hL _).mp h₂
    refine ⟨Nat.pair i j, ?_⟩
    dsimp only [F]; rw [Nat.unpair_pair, hi, hj]
    apply Finset.equivBitIndices.injective
    rw [Finset.equivBitIndices_lor, Finset.equivBitIndices.apply_symm_apply,
      Finset.equivBitIndices.apply_symm_apply, ← hS_eq]
  · rintro ⟨m, rfl⟩
    have h₁ := (isMinIdealCover_def _ _ _).mp ((hK (evenSubseq w m.unpair.1)).mpr ⟨m.unpair.1, rfl⟩)
    have h₂ := (isMinIdealCover_def _ _ _).mp ((hL (oddSubseq w m.unpair.2)).mpr ⟨m.unpair.2, rfl⟩)
    rw [isIdealCover_def] at h₁ h₂
    rw [isMinIdealCover_def, isIdealCover_def]
    refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
    · dsimp only [F]; rw [Finset.equivBitIndices_lor]
      rcases hz with hzK | hzL
      · obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (h₁.1 hzK)
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_union_left _ ha, hza⟩
      · obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (h₂.1 hzL)
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_union_right _ ha, hza⟩
    · dsimp only [F] at ha; rw [Finset.equivBitIndices_lor, Finset.mem_union] at ha
      rcases ha with ha₁ | ha₂
      · obtain ⟨z, hzK, hza⟩ := h₁.2 a ha₁; exact ⟨z, Or.inl hzK, hza⟩
      · obtain ⟨z, hzL, hza⟩ := h₂.2 a ha₂; exact ⟨z, Or.inr hzL, hza⟩

end CompactHyperspaceMaps

end Papers.arxiv_1801_10280

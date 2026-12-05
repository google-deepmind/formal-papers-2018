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

public import Papers.arxiv_1801_10280.NonarchimedeanRetract
public import Papers.arxiv_1801_10280.ZeroDimRetracts

import PaperLib.Computability.Primrec.NormalForm
import Mathlib.NumberTheory.Padics.PadicIntegers
import Papers.arxiv_1801_10280.CompTools

/-!
# Computability of Nonarchimedean Retractions (Theorem 2)

This module completes the formalization of Theorem 2 (Section 5, L2675–2700 and proof
L2723–2912) of Robert Kenny, *"Dugundji systems and a retract characterization of effective
zero-dimensionality"* (`arXiv:1801.10280v5`). Unconditional non-degenerate joint-hypothesis
witness theorems on `ℚ_[2]` (`padicComputableMetricSpace 2`) live in `NonVacuity.lean`.
-/

public section

open scoped Topology NNReal ENNReal
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Internal helpers for Theorem 2 -/

section ThmBHelpers

private lemma cK {α β : Type*} [Primcodable α] [Primcodable β] (b : β) :
    Computable fun _ : α ↦ b := Computable.const b
private lemma c1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.1 := Computable.fst
private lemma c2 {α β : Type*} [Primcodable α] [Primcodable β] :
    Computable fun p : α × β ↦ p.2 := Computable.snd
private lemma comp_listGet {α : Type*} [Primcodable α] {l : α → List ℕ} {i : α → ℕ}
    (hl : Computable l) (hi : Computable i) : Computable fun a ↦ listGetNat (l a) (i a) :=
  primrec_listGetNat.to_comp.comp hl hi

private lemma two_zpow_add (k : ℕ) :
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]; ring

private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ)⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma two_div_two_pow (k : ℕ) :
    (2 : ℝ) / (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]

private lemma exists_mul_two_zpow_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, c * (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  simpa only [two_zpow_neg] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
    (by positivity) (by norm_num)).const_mul c).eventually (by simpa using gt_mem_nhds hε)).exists

private lemma exists_dense_lt {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) (x : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : ℕ, dist x (M.denseSeq c) < ε :=
  let ⟨_, ⟨c, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) ε hε; ⟨c, h⟩

private lemma mem_cauchyRep_of_approx_succ {Y : Type*} [MetricSpace Y]
    {MY : ComputableMetricSpace Y} {q : ℕ → ℕ} {y : Y}
    (hb : ∀ i : ℕ, dist y (MY.denseSeq (q i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :
    y ∈ MY.cauchyRep q := by
  rw [MY.mem_cauchyRep_iff, MY.isRapidCauchy_def, Metric.tendsto_atTop]
  refine ⟨fun i j ↦ ?_, fun ε hε ↦ ?_⟩
  · have hle k (hk : min i j ≤ k) := (hb k).trans_le (zpow_le_zpow_right₀ (by norm_num)
      (by omega : -((k + 1 : ℕ) : ℤ) ≤ -((min i j + 1 : ℕ) : ℤ)))
    rw [← Nat.cast_min, ← two_zpow_add (min i j)]; exact (dist_triangle _ y _).trans_lt
      (add_lt_add (by rw [dist_comm]; exact hle i (min_le_left i j)) (hle j (min_le_right i j)))
  · obtain ⟨N, hN⟩ := exists_mul_two_zpow_lt (2 : ℝ)⁻¹ hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]; refine (hb n).trans (lt_of_le_of_lt ?_ hN)
    rw [two_zpow_neg, two_zpow_neg, ← pow_succ']
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn 1)

private lemma listGetNat_eq_of_mem_evalWordMachine {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ)
    {st q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ st) {n l : ℕ}
    (hl : l < (φ (prefixWord st n)).length) : listGetNat (φ (prefixWord st n)) l = q l := by
  obtain ⟨n', hn'⟩ := (hφ.mem_evalWordMachine_iff_exists_getElem?.mp hq) l
  rw [listGetNat_apply, List.getElem?_eq_getElem hl]
  exact Option.some.inj ((hφ.getElem?_eq_some
    (prefixWord_isPrefix_iff.mpr (le_max_left n n')) (List.getElem?_eq_getElem hl)).symm.trans
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'))

private def hitPred (pred : List ℕ → ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (m : ℕ) : Bool :=
  pred (wk.1.take (m + 1)) wk.2 m
private def hitStep (pred : List ℕ → ℕ → ℕ → Bool) (ext : List ℕ → ℕ → ℕ → ℕ)
    (w : List ℕ) (n : ℕ) : Option ℕ :=
  (firstHit (hitPred pred) (w, n) w.length).map fun m ↦ ext (w.take (m + 1)) n m

private lemma evalWordMachine_hitStep_ok {pred : List ℕ → ℕ → ℕ → Bool}
    {ext : List ℕ → ℕ → ℕ → ℕ} (hpred : Computable fun p : (List ℕ × ℕ) × ℕ ↦ pred p.1.1 p.1.2 p.2)
    (hext : Computable fun p : (List ℕ × ℕ) × ℕ ↦ ext p.1.1 p.1.2 p.2) :
    IsType2Computable (evalWordMachine (wordMachineOfStep (hitStep pred ext))) ∧
      ∀ {w : ℕ → ℕ}, (∀ n : ℕ, ∃ m : ℕ, pred (prefixWord w (m + 1)) n m = true) →
        ∃ q ∈ evalWordMachine (wordMachineOfStep (hitStep pred ext)) w,
          ∀ n : ℕ, ∃ m : ℕ, pred (prefixWord w (m + 1)) n m = true ∧
            q n = ext (prefixWord w (m + 1)) n m := by
  have harg : Computable fun p : (List ℕ × ℕ) × ℕ ↦ ((p.1.1.take (p.2 + 1), p.1.2), p.2) :=
    ((Primrec.list_take.to_comp.comp (Computable.succ.comp c2) (c1.comp c1)).pair (c2.comp c1)).pair
      c2
  have hstep : Computable₂ (hitStep pred ext) := computable₂_mk (Computable.option_map
    (computable_firstHit (hpred.comp harg).to₂ (Computable.list_length.comp c1))
    (hext.comp harg).to₂) fun _ _ ↦ rfl
  have hcons : IsPrefixConsistent (hitStep pred ext) := isPrefixConsistent_iff.mpr <| by
    rintro u _ ⟨t, rfl⟩ n b hb; dsimp only [hitStep] at hb ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hmlt, hmt, hmmin⟩ := ((firstHit_spec (hitPred pred) (u, n) u.length).2 m).mp hm
    have hag j (hj : j ≤ m) : hitPred pred (u ++ t, n) j = hitPred pred (u, n) j := by
      dsimp only [hitPred]; rw [List.take_append_of_le_length (by omega)]
    rw [((firstHit_spec (hitPred pred) (u ++ t, n) (u ++ t).length).2 m).mpr ⟨by simp; omega,
      (hag m le_rfl).trans hmt, fun j hj ↦ (hag j hj.le).trans (hmmin j hj)⟩, Option.map_some,
      List.take_append_of_le_length (by omega)]
  refine ⟨IsType2Computable.of_step hstep hcons
    fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff, fun {w} hex ↦ ?_⟩
  classical
  refine ⟨fun n ↦ ext (prefixWord w (Nat.find (hex n) + 1)) n (Nat.find (hex n)),
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ⟨Nat.find (hex n) + 1, ?_⟩,
    fun n ↦ ⟨Nat.find (hex n), Nat.find_spec (hex n), rfl⟩⟩
  let m₀ := Nat.find (hex n)
  have htpw j (hj : j ≤ m₀) : (prefixWord w (m₀ + 1)).take (j + 1) = prefixWord w (j + 1) :=
    List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [getElem_prefixWord]
  have hhit : firstHit (hitPred pred) (prefixWord w (m₀ + 1), n)
      (prefixWord w (m₀ + 1)).length = some m₀ := by
    rw [length_prefixWord]; refine ((firstHit_spec _ _ _).2 m₀).mpr ⟨Nat.lt_succ_self _, ?_,
      fun j hj ↦ ?_⟩
    · dsimp only [hitPred]; rw [htpw m₀ le_rfl]; exact Nat.find_spec (hex n)
    · dsimp only [hitPred]; rw [htpw j hj.le]; exact Bool.eq_false_iff.mpr (Nat.find_min _ hj)
  dsimp only [hitStep]; rw [hhit, Option.map_some, htpw m₀ le_rfl]

private abbrev IsDistApprox {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (μ : ℕ → ℕ → ℚ) : Prop := ∀ a i : ℕ,
  |dist (M.denseSeq a.unpair.1) (M.denseSeq a.unpair.2) - (μ a i : ℝ)| ≤ (2 : ℝ) ^ (-(i : ℤ))

private lemma exists_dist_rat_approx {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ IsDistApprox M μ :=
  isComputableMap_nat_cauchyRepReal_iff.mp
    (M.computable_dist.comp_total isComputableMap_natRep_unpair)

private def ballCheck (μM : ℕ → ℕ → ℚ) (c₁ c₂ i : ℕ) (r₁ r₂ : ℚ) : Bool :=
  decide (μM (Nat.pair c₁ c₂) i + (3 : ℚ) / 2 ^ i + r₁ < r₂)

private lemma computable_ballCheck {α : Type*} [Primcodable α] {μM : ℕ → ℕ → ℚ}
    (hμM : Computable₂ μM) {c₁ c₂ i : α → ℕ} {r₁ r₂ : α → ℚ} (h1 : Computable c₁)
    (h2 : Computable c₂) (hi : Computable i) (hr1 : Computable r₁) (hr2 : Computable r₂) :
    Computable fun a ↦ ballCheck μM (c₁ a) (c₂ a) (i a) (r₁ a) (r₂ a) :=
  (computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    (hμM.comp (comp_npair h1 h2) hi) (computable_rat_div.comp (cK (3 : ℚ))
      (computable_rat_pow.comp (cK (2 : ℚ)) hi))) hr1).pair hr2)).of_eq fun _ ↦ rfl

private lemma three_div_two_pow (k : ℕ) :
    (3 : ℝ) / (2 : ℝ) ^ k = 3 * (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]

private lemma ballCheck_sound_two {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {c₁ c₂ i : ℕ} {r₁ r₂ : ℚ} {z₁ z₂ : X}
    (hz : dist z₁ (M.denseSeq c₁) + dist z₂ (M.denseSeq c₂) ≤ 2 * (2 : ℝ) ^ (-(i : ℤ)))
    (hb : ballCheck μM c₁ c₂ i r₁ r₂ = true) : dist z₁ z₂ + (r₁ : ℝ) < (r₂ : ℝ) := by
  have hm := hμM (Nat.pair c₁ c₂) i; rw [Nat.unpair_pair] at hm; dsimp only at hm
  have hq : ((μM (Nat.pair c₁ c₂) i + (3 : ℚ) / 2 ^ i + r₁ : ℚ) : ℝ) < (r₂ : ℝ) := by
    exact_mod_cast of_decide_eq_true hb
  push_cast at hq; rw [three_div_two_pow] at hq
  have := dist_triangle z₁ (M.denseSeq c₁) z₂
  have := dist_triangle (M.denseSeq c₁) (M.denseSeq c₂) z₂
  rw [dist_comm z₂ (M.denseSeq c₂)] at hz; linarith [(abs_le.mp hm).2]

private lemma ballCheck_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {c₁ c₂ i : ℕ} {r₁ r₂ : ℚ} {z₁ z₂ : X}
    (hz : dist z₁ (M.denseSeq c₁) + dist z₂ (M.denseSeq c₂) ≤ (2 : ℝ) ^ (-(i : ℤ)))
    (hb : ballCheck μM c₁ c₂ i r₁ r₂ = true) : dist z₁ z₂ + (r₁ : ℝ) < (r₂ : ℝ) :=
  ballCheck_sound_two hμM
    (hz.trans (by linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(i : ℤ))])) hb

private lemma eventually_ballCheck_true {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {c₁ c₂ : ℕ → ℕ} {r₁ r₂ : ℚ} {z₁ z₂ : X}
    (hz : ∀ i, dist z₁ (M.denseSeq (c₁ i)) + dist z₂ (M.denseSeq (c₂ i)) ≤ (2 : ℝ) ^ (-(i : ℤ)))
    (hlt : dist z₁ z₂ + (r₁ : ℝ) < (r₂ : ℝ)) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀, ballCheck μM (c₁ i) (c₂ i) i r₁ r₂ = true := by
  obtain ⟨N₀, hN₀⟩ := exists_mul_two_zpow_lt (5 : ℝ) (sub_pos.mpr hlt)
  refine ⟨N₀, fun i hi ↦ ?_⟩
  have h5i : (5 : ℝ) * (2 : ℝ) ^ (-(i : ℤ)) < (r₂ : ℝ) - (dist z₁ z₂ + (r₁ : ℝ)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)) hN₀
  have hm := hμM (Nat.pair (c₁ i) (c₂ i)) i; rw [Nat.unpair_pair] at hm; dsimp only at hm
  have := hz i; have := dist_triangle (M.denseSeq (c₁ i)) z₁ (M.denseSeq (c₂ i))
  have := dist_triangle z₁ z₂ (M.denseSeq (c₂ i))
  rw [dist_comm (M.denseSeq (c₁ i)) z₁, dist_comm z₂ (M.denseSeq (c₂ i))] at *
  have hq : ((μM (Nat.pair (c₁ i) (c₂ i)) i + (3 : ℚ) / 2 ^ i + r₁ : ℚ) : ℝ) < (r₂ : ℝ) := by
    push_cast; rw [three_div_two_pow]; linarith [(abs_le.mp hm).1]
  exact decide_eq_true (by exact_mod_cast hq)

private def inVGList (u : List ℕ) (bU1 k L : ℕ) : List ℕ :=
  (List.range L).map fun t ↦
    bif t.bodd then k else bif t.div2.bodd then bU1 else u.getD (2 * t.div2.div2) 0

private lemma computable_inVGList :
    Computable fun p : (List ℕ × ℕ) × (ℕ × ℕ) ↦ inVGList p.1.1 p.1.2 p.2.1 p.2.2 :=
  (Computable.list_map (Primrec.list_range.to_comp.comp (c2.comp c2))
    (Computable.cond (Primrec.nat_bodd.to_comp.comp c2) (c1.comp (c2.comp c1))
      (Computable.cond (Primrec.nat_bodd.to_comp.comp (Primrec.nat_div2.to_comp.comp c2))
        (c2.comp (c1.comp c1))
        (comp_getD 0 (c1.comp (c1.comp c1)) (comp_mul (cK 2)
          (Primrec.nat_div2.to_comp.comp (Primrec.nat_div2.to_comp.comp c2)))))).to₂).of_eq
    fun _ ↦ rfl

private lemma inVGList_prefixWord (w_z p_x : ℕ → ℕ) {M L : ℕ} (hL : L ≤ M) (bU1 k : ℕ) :
    inVGList (prefixWord (interleaveSeq w_z p_x) M) bU1 k L =
      prefixWord (interleaveSeq (interleaveSeq w_z (fun _ ↦ bU1)) (fun _ ↦ k)) L := by
  refine List.ext_getElem (by simp [inVGList]) fun t ht _ ↦ ?_
  simp only [inVGList, List.length_map, List.length_range] at ht
  simp only [inVGList, List.getElem_map, List.getElem_range, getElem_prefixWord,
    ← pairStream_eq_interleaveSeq, pairStream_apply]
  cases ht1 : t.bodd
  · simp only [Bool.cond_false]; cases ht2 : t.div2.bodd
    · have h2 : 2 * t.div2.div2 < M := by
        have := Nat.bodd_add_div2 t; have := Nat.bodd_add_div2 t.div2; omega
      simp only [Bool.cond_false]
      rw [getD_prefixWord _ h2 0]; simp only [pairStream_two_mul]
    · simp
  · simp

private def inWzConstList (u : List ℕ) (a L : ℕ) : List ℕ :=
  (List.range L).map fun t ↦ bif t.bodd then a else u.getD (2 * t.div2) 0

private lemma computable_inWzConstList :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ inWzConstList p.1.1 p.1.2 p.2 :=
  (Computable.list_map
    (Primrec.list_range.to_comp.comp (c2 : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2))
    (Computable.cond (Primrec.nat_bodd.to_comp.comp c2) (c2.comp (c1.comp c1))
      (comp_getD 0 (c1.comp (c1.comp c1)) (comp_mul (cK 2)
        (Primrec.nat_div2.to_comp.comp c2)))).to₂).of_eq fun _ ↦ rfl

private lemma inWzConstList_prefixWord (w_z p_x : ℕ → ℕ) {M L : ℕ} (hL : L ≤ M) (a : ℕ) :
    inWzConstList (prefixWord (interleaveSeq w_z p_x) M) a L =
      prefixWord (interleaveSeq w_z (fun _ ↦ a)) L := by
  refine List.ext_getElem (by simp [inWzConstList]) fun t ht _ ↦ ?_
  simp only [inWzConstList, List.length_map, List.length_range] at ht
  simp only [inWzConstList, List.getElem_map, List.getElem_range, getElem_prefixWord,
    ← pairStream_eq_interleaveSeq, pairStream_apply]
  cases t.bodd
  · have h2 : 2 * t.div2 < M := by have := Nat.bodd_add_div2 t; omega
    simp only [Bool.cond_false]
    rw [getD_prefixWord _ h2 0]; simp only [pairStream_two_mul]
  · simp

private def thmBCase1Pred (φ_VG : List ℕ → List ℕ) (μM : ℕ → ℕ → ℚ)
    (u : List ℕ) (i m : ℕ) : Bool :=
  let cU := epField 1 m; let k := epField 2 m; let idxVG := epField 3 m
  let jx := epField 4 m; let LVG := epField 5 m
  let idxV := 2 * (32 * k + 9); let idxPx := 2 * jx + 1
  let cV := u.getD idxV 0; let px := u.getD idxPx 0
  let bU := Nat.pair cU (posRatCode ((1 : ℚ) / 2 ^ (i + 1)))
  let valVG := listGetNat (φ_VG (inVGList u (bU + 1) k LVG)) idxVG
  decide (LVG ≤ u.length) && decide (idxV < u.length) && decide (idxPx < u.length) &&
    decide (1 ≤ cV) && decide (1 ≤ valVG) &&
    ballCheck μM px (cV - 1).unpair.1 jx 0 (posRatNum (cV - 1).unpair.2) &&
    ballCheck μM px (valVG - 1).unpair.1 jx 0 (posRatNum (valVG - 1).unpair.2)

private lemma computable_thmBCase1Pred {φ_VG : List ℕ → List ℕ} (hφVG : Computable φ_VG)
    {μM : ℕ → ℕ → ℚ} (hμM : Computable₂ μM) :
    Computable fun p : (List ℕ × ℕ) × ℕ ↦ thmBCase1Pred φ_VG μM p.1.1 p.1.2 p.2 := by
  have hu : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := c1.comp c1
  have hi : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2 := c2.comp c1
  have hm : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := c2
  let ef r := (computable_epField r).comp hm
  have hidxV := comp_mul (cK 2) (comp_add (comp_mul (cK 32) (ef 2)) (cK 9))
  have hidxPx := comp_add (comp_mul (cK 2) (ef 4)) (cK 1)
  have hcV := comp_getD 0 hu hidxV; have hpx := comp_getD 0 hu hidxPx
  have hbU := comp_npair (ef 1) (computable_posRatCode.comp (computable_rat_div.comp
    (cK (1 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) (Computable.succ.comp hi))))
  have hvalVG := comp_listGet (hφVG.comp (computable_inVGList.comp
    ((hu.pair (Computable.succ.comp hbU)).pair ((ef 2).pair (ef 5))))) (ef 3)
  have hlen := Computable.list_length.comp hu
  have h1 := comp_and (comp_and (comp_le (ef 5) hlen) (comp_lt hidxV hlen)) (comp_lt hidxPx hlen)
  have h2 := comp_and (comp_and h1 (comp_le (cK 1) hcV)) (comp_le (cK 1) hvalVG)
  have hb1 := computable_ballCheck hμM hpx
    (computable_unpair1.comp (Primrec.pred.to_comp.comp hcV)) (ef 4) (cK (0 : ℚ))
    (computable_posRatNum.comp (computable_unpair2.comp (Primrec.pred.to_comp.comp hcV)))
  have hb2 := computable_ballCheck hμM hpx
    (computable_unpair1.comp (Primrec.pred.to_comp.comp hvalVG)) (ef 4) (cK (0 : ℚ))
    (computable_posRatNum.comp (computable_unpair2.comp (Primrec.pred.to_comp.comp hvalVG)))
  exact (comp_and (comp_and h2 hb1) hb2).of_eq fun _ ↦ by
    dsimp only [thmBCase1Pred]; simp only [Nat.pred_eq_sub_one, Bool.and_assoc]

private noncomputable def thmBCase2BallOk (p : ℕ) (μM : ℕ → ℕ → ℚ) (outVH : List ℕ)
    (cU n l N cHzn jx kCov b : ℕ) : Bool :=
  !decide (b ∈ Finset.equivBitIndices kCov) ||
    (decide (padicNorm p (Denumerable.ofNat ℚ cHzn - Denumerable.ofNat ℚ cU) +
        (1 : ℚ) / 2 ^ l + (1 : ℚ) / 2 ^ n < (1 : ℚ) / 2 ^ N) &&
      anyLt outVH.length fun r ↦
        let cr := listGetNat outVH r
        decide (1 ≤ cr) && ballCheck μM b.unpair.1 (cr - 1).unpair.1 jx
          (posRatNum b.unpair.2) (posRatNum (cr - 1).unpair.2))

private abbrev Case2BallArg := ((List ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))

private lemma computable_thmBCase2BallOk (p : ℕ) [Fact p.Prime] {μM : ℕ → ℕ → ℚ}
    (hμM : Computable₂ μM) :
    Computable fun q : Case2BallArg ↦ thmBCase2BallOk p μM q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2
      q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hout : Computable fun q : Case2BallArg ↦ q.1.1.1 := c1.comp (c1.comp c1)
  have hcU : Computable fun q : Case2BallArg ↦ q.1.1.2 := c2.comp (c1.comp c1)
  have hn : Computable fun q : Case2BallArg ↦ q.1.2.1 := c1.comp (c2.comp c1)
  have hl : Computable fun q : Case2BallArg ↦ q.1.2.2 := c2.comp (c2.comp c1)
  have hN : Computable fun q : Case2BallArg ↦ q.2.1.1 := c1.comp (c1.comp c2)
  have hHzn : Computable fun q : Case2BallArg ↦ q.2.1.2 := c2.comp (c1.comp c2)
  have hjx : Computable fun q : Case2BallArg ↦ q.2.2.1 := c1.comp (c2.comp c2)
  have hkCov : Computable fun q : Case2BallArg ↦ q.2.2.2.1 := c1.comp (c2.comp (c2.comp c2))
  have hb : Computable fun q : Case2BallArg ↦ q.2.2.2.2 := c2.comp (c2.comp (c2.comp c2))
  have hnotmem := comp_not (Primrec.mem_equivBitIndices.decide.to_comp.comp hkCov hb)
  have hnorm := computable_rat_lt_decide.comp ((computable_rat_add.comp (computable_rat_add.comp
    ((computable_padicNorm p).comp (computable_rat_sub.comp
      ((Computable.ofNat ℚ).comp hHzn) ((Computable.ofNat ℚ).comp hcU)))
    (computable_rat_div.comp (cK (1 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) hl)))
    (computable_rat_div.comp (cK (1 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) hn))).pair
    (computable_rat_div.comp (cK (1 : ℚ)) (computable_rat_pow.comp (cK (2 : ℚ)) hN)))
  have hcr := comp_listGet (hout.comp c1) c2
  have hany := computable_anyLt (Computable.list_length.comp hout) (comp_and (comp_le (cK 1) hcr)
    (computable_ballCheck hμM (computable_unpair1.comp (hb.comp c1))
      (computable_unpair1.comp (Primrec.pred.to_comp.comp hcr)) (hjx.comp c1)
      (computable_posRatNum.comp (computable_unpair2.comp (hb.comp c1)))
      (computable_posRatNum.comp (computable_unpair2.comp (Primrec.pred.to_comp.comp hcr))))).to₂
  exact (comp_or hnotmem (comp_and hnorm hany)).of_eq fun _ ↦ by
    dsimp only [thmBCase2BallOk]; simp only [Nat.pred_eq_sub_one]

private noncomputable def thmBCase2Pred (p : ℕ) (φ_hzn φ_VH φ_I : List ℕ → List ℕ)
    (μM : ℕ → ℕ → ℚ) (u : List ℕ) (i m : ℕ) : Bool :=
  let cU := epField 1 m; let n := epField 2 m; let l := epField 3 m; let N := epField 4 m
  let idxHzn := epField 5 m; let idxI := epField 6 m; let idxBall := epField 7 m
  let jx := epField 8 m; let Lmach := epField 9 m
  let idxPx := 2 * jx + 1; let idxZn := 2 * (4 * Nat.pair n jx)
  let px := u.getD idxPx 0; let szn := u.getD idxZn 0 - 1
  let outHzn := φ_hzn (inWzConstList u (Nat.pair n 0) Lmach)
  let outVH := φ_VH (inWzConstList u (Nat.pair n l) Lmach)
  let outI := φ_I (inWzConstList u (Nat.pair n N) Lmach)
  let cHzn := listGetNat outHzn idxHzn; let kCov := listGetNat outI idxI
  decide (Lmach ≤ u.length) && decide (idxPx < u.length) && decide (idxZn < u.length) &&
    decide (idxHzn < outHzn.length) && decide (idxI < outI.length) &&
    decide (idxBall ∈ Finset.equivBitIndices kCov) &&
    ballCheck μM px szn jx 0 ((1 : ℚ) / 2 ^ (N + 2)) &&
    ballCheck μM px idxBall.unpair.1 jx 0 (posRatNum idxBall.unpair.2) &&
    allLt (kCov + 1) fun b ↦
      thmBCase2BallOk p μM outVH cU idxHzn l (i + 1) cHzn jx kCov b

private lemma computable_thmBCase2Pred (p : ℕ) [Fact p.Prime]
    {φ_hzn φ_VH φ_I : List ℕ → List ℕ}
    (hφHzn : Computable φ_hzn) (hφVH : Computable φ_VH) (hφI : Computable φ_I)
    {μM : ℕ → ℕ → ℚ} (hμM : Computable₂ μM) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ thmBCase2Pred p φ_hzn φ_VH φ_I μM q.1.1 q.1.2 q.2 := by
  have hu : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := c1.comp c1
  have hi : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := c2.comp c1
  have hm : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2 := c2
  let ef r := (computable_epField r).comp hm
  have hidxPx := comp_add (comp_mul (cK 2) (ef 8)) (cK 1)
  have hidxZn := comp_mul (cK 2) (comp_mul (cK 4) (comp_npair (ef 2) (ef 8)))
  have hpx := comp_getD 0 hu hidxPx
  have hszn := Primrec.pred.to_comp.comp (comp_getD 0 hu hidxZn)
  have houtHzn := hφHzn.comp (computable_inWzConstList.comp
    ((hu.pair (comp_npair (ef 2) (cK 0))).pair (ef 9)))
  have houtVH := hφVH.comp (computable_inWzConstList.comp
    ((hu.pair (comp_npair (ef 2) (ef 3))).pair (ef 9)))
  have houtI := hφI.comp (computable_inWzConstList.comp
    ((hu.pair (comp_npair (ef 2) (ef 4))).pair (ef 9)))
  have hcHzn := comp_listGet houtHzn (ef 5); have hkCov := comp_listGet houtI (ef 6)
  have hlen := Computable.list_length.comp hu
  have h1 := comp_and (comp_and (comp_le (ef 9) hlen) (comp_lt hidxPx hlen)) (comp_lt hidxZn hlen)
  have h2 := comp_and (comp_and h1 (comp_lt (ef 5) (Computable.list_length.comp houtHzn)))
    (comp_lt (ef 6) (Computable.list_length.comp houtI))
  have h3 := comp_and h2 (Primrec.mem_equivBitIndices.decide.to_comp.comp hkCov (ef 7))
  have hb1 := computable_ballCheck hμM hpx hszn (ef 8) (cK (0 : ℚ))
    (computable_rat_div.comp (cK (1 : ℚ))
      (computable_rat_pow.comp (cK (2 : ℚ)) (comp_add (ef 4) (cK 2))))
  have hb2 := computable_ballCheck hμM hpx (computable_unpair1.comp (ef 7)) (ef 8) (cK (0 : ℚ))
    (computable_posRatNum.comp (computable_unpair2.comp (ef 7)))
  have hall := computable_allLt (Computable.succ.comp hkCov)
    ((computable_thmBCase2BallOk p hμM).comp
      ((((houtVH.comp c1).pair ((ef 1).comp c1)).pair (((ef 5).comp c1).pair ((ef 3).comp c1))).pair
        (((comp_add (hi.comp c1) (cK 1)).pair (hcHzn.comp c1)).pair
          (((ef 8).comp c1).pair ((hkCov.comp c1).pair c2))))).to₂
  exact (comp_and (comp_and (comp_and h3 hb1) hb2) hall).of_eq fun _ ↦ by
    dsimp only [thmBCase2Pred]; simp only [Nat.pred_eq_sub_one, Bool.and_assoc]

private noncomputable def thmBPred (p : ℕ) (φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ)
    (μM : ℕ → ℕ → ℚ) (u : List ℕ) (i m : ℕ) : Bool :=
  bif decide (epField 0 m = 0) then thmBCase1Pred φ_VG μM u i m
  else thmBCase2Pred p φ_hzn φ_VH φ_I μM u i m

private lemma thmBCase1_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime]
    {hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))}
    {φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ} (hφVG : IsPrefixMonotone φ_VG)
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {z : NonarchRetractInput M p} {x : X}
    {w_z p_x : ℕ → ℕ} (hwz : z ∈ nonarchRetractInputRep M p w_z) (hpx : x ∈ M.cauchyRep p_x)
    (h4 : ∀ ⦃U : OpenSets ℚ_[p]⦄ ⦃q_U : ℕ → ℕ⦄,
      U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum q_U →
      FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U)
    {nSteps i m : ℕ}
    (htrue : thmBCase1Pred φ_VG μM (prefixWord (interleaveSeq w_z p_x) nSteps) i m = true) :
    dist ((nonarchimedeanRetractFun M p z).apply x)
      ((padicComputableMetricSpace p).denseSeq (epField 1 m)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
  dsimp only [thmBCase1Pred] at htrue
  simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefixWord] at htrue
  obtain ⟨⟨⟨⟨⟨⟨hLVG, hidxV⟩, hidxPx⟩, hcV1⟩, hval1⟩, hbV⟩, hbVG⟩ := htrue
  set cU := epField 1 m; set k := epField 2 m; set idxVG := epField 3 m
  set jx := epField 4 m; set LVG := epField 5 m
  set bU := Nat.pair cU (posRatCode ((1 : ℚ) / 2 ^ (i + 1)))
  have hwV : (prefixWord (interleaveSeq w_z p_x) nSteps).getD (2 * (32 * k + 9)) 0 =
      w_z (32 * k + 9) := by
    rw [getD_prefixWord _ hidxV 0, ← pairStream_eq_interleaveSeq, pairStream_two_mul]
  have hwPx : (prefixWord (interleaveSeq w_z p_x) nSteps).getD (2 * jx + 1) 0 = p_x jx := by
    rw [getD_prefixWord _ hidxPx 0, ← pairStream_eq_interleaveSeq, pairStream_two_mul_add_one]
  rw [hwV] at hcV1 hbV; rw [hwPx] at hbV hbVG
  have hxV_ball : x ∈ M.stdBallNum (w_z (32 * k + 9) - 1) := by
    simpa using ballCheck_sound hμM (z₁ := x) (z₂ := M.denseSeq (w_z (32 * k + 9) - 1).unpair.1)
      (by simpa [dist_comm] using M.dist_denseSeq_le_of_mem_cauchyRep hpx jx) hbV
  have hD := (M.mem_dugundjiSysRep_iff.mp
    (mem_nonarchRetractTupleRep_iff.mp (mem_nonarchRetractInputRep_iff.mp hwz)).2.1).1
  rw [mem_lfRep2_iff] at hD
  have hshift_eq : M.stdBallNum.shift (evenSubseq (oddSubseq (evenSubseq (evenSubseq
      (oddSubseq w_z)))) k) = M.stdBallNum (w_z (32 * k + 9) - 1) := by
    have hidx : evenSubseq (oddSubseq (evenSubseq (evenSubseq (oddSubseq w_z)))) k =
        w_z (32 * k + 9) := by
          simp only [evenSubseq_apply, oddSubseq_apply]; exact congrArg w_z (by omega)
    rw [hidx]; cases hval : w_z (32 * k + 9) with
    | zero => omega
    | succ a => rw [BasisNumbering.shift_succ, Nat.add_sub_cancel]
  have hxU : x ∈ ⋃ j, (z.1.2.1.1.1 j).1 := by
    rw [hD.2.1]; exact Set.mem_iUnion.mpr ⟨k, hshift_eq.symm ▸ hxV_ball⟩
  have hxNotA : x ∉ z.1.1.1 := by rw [z.A_eq_compl]; exact Set.notMem_compl_iff.mpr hxU
  have hS : ∀ j : ℕ, x ∈ (z.1.2.1.1.1 j).1 → j ∈ Finset.equivBitIndices (w_z (32 * k + 25)) := by
    intro j hxj
    have hidx : oddSubseq (oddSubseq (evenSubseq (evenSubseq (oddSubseq w_z)))) k =
        w_z (32 * k + 25) := by
          simp only [evenSubseq_apply, oddSubseq_apply]; exact congrArg w_z (by omega)
    rw [← hidx, ← mem_fsNat_iff]
    exact hD.2.2 k j ⟨x, hxj, hshift_eq.symm ▸ hxV_ball⟩
  let U : OpenSets ℚ_[p] := ⟨(padicComputableMetricSpace p).stdBallNum bU,
    (padicComputableMetricSpace p).stdBallNum.isOpen_apply bU⟩
  have hqU : U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum (fun _ ↦ bU + 1) := by
    refine mem_openSetRep_iff.mpr (Set.ext fun y ↦ ?_)
    simp [U, mem_openSetOfName_iff]
  have h4' := h4 hqU; rw [fourMachinesOk_def] at h4'
  obtain ⟨q_VG, hqVG_ev, hqVG_eq⟩ := h4'.1 k
  rw [inVGList_prefixWord w_z p_x hLVG (bU + 1) k] at hval1 hbVG
  have hlen_VG : idxVG < (φ_VG (prefixWord (interleaveSeq (interleaveSeq w_z (fun _ ↦ bU + 1))
      (fun _ ↦ k)) LVG)).length := by
    by_contra hnot; rw [listGetNat_apply, List.getElem?_eq_none_iff.mpr (by omega)] at hval1
    simp at hval1
  have hget_VG := listGetNat_eq_of_mem_evalWordMachine hφVG hqVG_ev hlen_VG
  rw [hget_VG] at hval1 hbVG
  have hxVG_ball : x ∈ M.stdBallNum (q_VG idxVG - 1) := by
    simpa using ballCheck_sound hμM (z₁ := x) (z₂ := M.denseSeq (q_VG idxVG - 1).unpair.1)
      (by simpa [dist_comm] using M.dist_denseSeq_le_of_mem_cauchyRep hpx jx) hbVG
  have hx_lhs : x ∈ openSetOfName M.stdBallNum q_VG ∩ ⋃ j, (z.1.2.1.1.1 j).1 :=
    ⟨mem_openSetOfName_iff.mpr ⟨idxVG, hval1, hxVG_ball⟩, hxU⟩
  obtain ⟨y, hy_sum, hyU⟩ := (Set.ext_iff.mp hqVG_eq x).mp hx_lhs
  obtain ⟨_, rfl⟩ := mem_sumEvalRel_iff.mp hy_sum
  rw [← nonarchimedeanRetractFun_apply_of_notMem hxNotA hS] at hyU
  have hrad : (posRatNum (posRatCode ((1 : ℚ) / 2 ^ (i + 1))) : ℝ) =
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
    rw [posRatNum_posRatCode (by positivity), Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat, one_div, zpow_neg, zpow_natCast]
  dsimp only [U, bU] at hyU
  rw [ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair, hrad, Metric.mem_ball] at hyU
  exact hyU

private lemma thmBCase2_sound {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime]
    {hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))}
    {φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ}
    (hφHzn : IsPrefixMonotone φ_hzn) (hφVH : IsPrefixMonotone φ_VH) (hφI : IsPrefixMonotone φ_I)
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {z : NonarchRetractInput M p} {x : X}
    {w_z p_x : ℕ → ℕ} (_hwz : z ∈ nonarchRetractInputRep M p w_z) (hpx : x ∈ M.cauchyRep p_x)
    (h4 : ∀ ⦃U : OpenSets ℚ_[p]⦄ ⦃q_U : ℕ → ℕ⦄,
      U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum q_U →
      FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U)
    {nSteps i m : ℕ}
    (htrue : thmBCase2Pred p φ_hzn φ_VH φ_I μM (prefixWord (interleaveSeq w_z p_x) nSteps) i m =
      true) :
    dist ((nonarchimedeanRetractFun M p z).apply x)
      ((padicComputableMetricSpace p).denseSeq (epField 1 m)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
  dsimp only [thmBCase2Pred] at htrue
  simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefixWord, allLt_eq_true_iff] at htrue
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hLm, hidxPx⟩, hidxZn⟩, hidxHzn⟩, hidxI⟩, hidxBall⟩, hbZn⟩, hbIdx⟩, hall⟩ := htrue
  set cU := epField 1 m; set n := epField 2 m; set l := epField 3 m; set N := epField 4 m
  set idxHzn := epField 5 m; set idxI := epField 6 m; set idxBall := epField 7 m
  set jx := epField 8 m; set Lmach := epField 9 m
  have hwPx : (prefixWord (interleaveSeq w_z p_x) nSteps).getD (2 * jx + 1) 0 = p_x jx := by
    rw [getD_prefixWord _ hidxPx 0, ← pairStream_eq_interleaveSeq, pairStream_two_mul_add_one]
  have hwZn : (prefixWord (interleaveSeq w_z p_x) nSteps).getD (2 * (4 * Nat.pair n jx)) 0 - 1 =
      decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) jx := by
    rw [getD_prefixWord _ hidxZn 0, ← pairStream_eq_interleaveSeq, pairStream_two_mul]
    simp only [decStream_apply, unpairSeq_apply, evenSubseq_apply]
    exact congrArg (fun t ↦ w_z t - 1) (by omega)
  rw [inWzConstList_prefixWord w_z p_x hLm (Nat.pair n 0)] at hidxHzn hall
  rw [inWzConstList_prefixWord w_z p_x hLm (Nat.pair n l)] at hall
  rw [inWzConstList_prefixWord w_z p_x hLm (Nat.pair n N)] at hidxI hidxBall hall
  rw [hwPx] at hbZn hbIdx; rw [hwZn] at hbZn
  let U0 : OpenSets ℚ_[p] := ⟨Set.univ, isOpen_univ⟩
  have hqU0 : U0 ∈ openSetRep (padicComputableMetricSpace p).stdBallNum (fun k ↦ k + 1) := by
    refine mem_openSetRep_iff.mpr (Set.ext fun y ↦ ?_)
    simp only [U0, Set.mem_univ, true_iff, mem_openSetOfName_iff]
    obtain ⟨a, ha⟩ := exists_dense_lt (padicComputableMetricSpace p) y one_pos
    refine ⟨Nat.pair a (posRatCode 1), by omega, ?_⟩
    rw [Nat.add_sub_cancel, ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair,
      posRatNum_posRatCode one_pos, Metric.mem_ball]; simpa [dist_comm] using ha
  have h4' := h4 hqU0; rw [fourMachinesOk_def] at h4'
  obtain ⟨zn, hznA, hzn_rep, ⟨q_hzn, hqHzn_ev, hqHzn_r⟩, hVH, hI⟩ := h4'.2 n
  obtain ⟨q_VH, hqVH_ev, hqVH_eq⟩ := hVH l
  obtain ⟨q_I, hqI_ev, hqI_r⟩ := hI N
  have hget_Hzn := listGetNat_eq_of_mem_evalWordMachine hφHzn hqHzn_ev hidxHzn
  have hget_I := listGetNat_eq_of_mem_evalWordMachine hφI hqI_ev hidxI
  rw [hget_I] at hidxBall hall
  set cHzn := q_hzn idxHzn; set kCov := q_I idxI
  have hdist_x_zn : dist x zn < (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) := by
    have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hpx jx
    have h2 := M.dist_denseSeq_le_of_mem_cauchyRep hzn_rep jx
    rw [dist_comm] at h1 h2
    have hrad : (((1 : ℚ) / 2 ^ (N + 2) : ℚ) : ℝ) = (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div, zpow_neg, zpow_natCast]
    have h := ballCheck_sound_two hμM ((add_le_add h1 h2).trans_eq (two_mul _).symm) hbZn
    rwa [Rat.cast_zero, add_zero, hrad] at h
  have hx_idxBall : x ∈ M.stdBallNum idxBall := by
    simpa using ballCheck_sound hμM (z₁ := x) (z₂ := M.denseSeq idxBall.unpair.1)
      (by simpa [dist_comm] using M.dist_denseSeq_le_of_mem_cauchyRep hpx jx) hbIdx
  have hball_sub_VH : ∀ b ∈ Finset.equivBitIndices kCov,
      M.stdBallNum b ⊆ openSetOfName M.stdBallNum q_VH := by
    intro b hb
    have hbok := hall b (mem_equivBitIndices_lt_succ hb)
    dsimp only [thmBCase2BallOk] at hbok
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      anyLt_eq_true_iff] at hbok
    obtain ⟨_, r, hrlen, hr_spec⟩ := hbok.elim (fun h ↦ False.elim (h hb)) id
    rw [Bool.and_eq_true, decide_eq_true_eq] at hr_spec
    have hget_VH := listGetNat_eq_of_mem_evalWordMachine hφVH hqVH_ev hrlen
    rw [hget_VH] at hr_spec
    have hform : M.stdBallFormalIncl b (q_VH r - 1) := by
      have h := ballCheck_sound hμM (z₁ := M.denseSeq b.unpair.1)
        (z₂ := M.denseSeq (q_VH r - 1).unpair.1) (by simp) hr_spec.2
      rwa [M.stdBallFormalIncl_def]
    exact (isFormalInclusion_iff.mp M.isFormalInclusion_stdBall hform).trans fun y hy ↦
      mem_openSetOfName_iff.mpr ⟨r, hr_spec.1, hy⟩
  have hsub_U : Metric.ball ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) ((2 : ℝ) ^ (-(l : ℤ))) ⊆
      Metric.ball ((padicComputableMetricSpace p).denseSeq cU) ((2 : ℝ) ^ (-((i +
        1 : ℕ) : ℤ))) := by
    have hbok := hall idxBall (mem_equivBitIndices_lt_succ hidxBall)
    dsimp only [thmBCase2BallOk] at hbok
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq] at hbok
    have hq_lt := (hbok.elim (fun h ↦ False.elim (h hidxBall)) id).1
    rw [hget_Hzn] at hq_lt
    have hr_lt : (padicNorm p (Denumerable.ofNat ℚ cHzn - Denumerable.ofNat ℚ cU) : ℝ) +
        (2 : ℝ) ^ (-(l : ℤ)) + (2 : ℝ) ^ (-(idxHzn : ℤ)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      have h' : ((padicNorm p (Denumerable.ofNat ℚ cHzn - Denumerable.ofNat ℚ cU) +
          (1 : ℚ) / 2 ^ l + (1 : ℚ) / 2 ^ idxHzn : ℚ) : ℝ) <
          (((1 : ℚ) / 2 ^ (i + 1) : ℚ) : ℝ) := by exact_mod_cast hq_lt
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_div, Rat.cast_one,
        Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat] at h'
      simpa only [one_div, zpow_neg, zpow_natCast] using h'
    have hdh := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hqHzn_r idxHzn
    rw [dist_comm] at hdh
    intro y hy; rw [Metric.mem_ball] at hy ⊢
    have hd_cc : dist ((padicComputableMetricSpace p).denseSeq cHzn)
        ((padicComputableMetricSpace p).denseSeq cU) =
        (padicNorm p (Denumerable.ofNat ℚ cHzn - Denumerable.ofNat ℚ cU) : ℝ) := by
      simp only [padicComputableMetricSpace_denseSeq, dist_eq_norm, ← Rat.cast_sub,
        Padic.eq_padicNorm]
    have := dist_triangle y ((z.1.2.2.2.1 zn).get (z.dom_h hznA))
      ((padicComputableMetricSpace p).denseSeq cHzn)
    have := dist_triangle y ((padicComputableMetricSpace p).denseSeq cHzn)
      ((padicComputableMetricSpace p).denseSeq cU)
    linarith
  have hmem_VH : ∀ y (hyA : y ∈ z.1.1.1), y ∈ openSetOfName M.stdBallNum q_VH →
      dist ((z.1.2.2.2.1 y).get (z.dom_h hyA))
        ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) < (2 : ℝ) ^ (-(l : ℤ)) := by
    intro y hyA hyVH
    obtain ⟨w', hw', hw'_ball⟩ := (Set.ext_iff.mp hqVH_eq y).mp ⟨hyVH, hyA⟩
    rwa [Part.mem_unique hw' (Part.get_mem (z.dom_h hyA)), Metric.mem_ball] at hw'_ball
  by_cases hxA : x ∈ z.1.1.1
  · have hval_eq : (nonarchimedeanRetractFun M p z).apply x =
        (z.1.2.2.2.1 x).get (z.dom_h hxA) :=
      Part.mem_unique (nonarchimedeanRetractFun_apply_of_mem hxA) (Part.get_mem (z.dom_h hxA))
    rw [hval_eq]; exact hsub_U (hmem_VH x hxA (hball_sub_VH idxBall hidxBall hx_idxBall))
  · obtain ⟨j, hxj, hdist_le⟩ := exists_index_dist_retractFun_le hxA
      ((z.1.2.2.2.1 zn).get (z.dom_h hznA))
    have hyjA : z.1.2.1.1.2 j ∈ z.1.1.1 := by
      rw [z.A_eq_compl]; exact z.1.2.1.2.mem_A j
    have hyj_zn : dist (z.1.2.1.1.2 j) zn ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
      have hd1 := z.1.2.1.2.dist_le j x hxj
      rw [← z.A_eq_compl] at hd1
      have hinf : Metric.infDist x z.1.1.1 ≤ dist x zn := Metric.infDist_le_dist_of_mem hznA
      have htri := dist_triangle (z.1.2.1.1.2 j) x zn
      rw [dist_comm (z.1.2.1.1.2 j) x] at htri
      have hpow : 3 * (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
        rw [show -((N + 2 : ℕ) : ℤ) = -(N : ℤ) - 2 by omega, zpow_sub₀ (by norm_num)]
        have h4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
        rw [h4]; linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(N : ℤ))]
      linarith [Metric.infDist_nonneg (x := x) (s := z.1.1.1)]
    have hcov_kCov : IsIdealCover M.stdBallNum
        (z.1.1.1 ∩ Metric.closedBall zn ((2 : ℝ) ^ (-(N : ℤ)))) kCov :=
      (M.mem_coverRep_iff.mp hqI_r kCov).mpr ⟨idxI, rfl⟩
    rw [isIdealCover_def] at hcov_kCov
    obtain ⟨b, hb, hyj_b⟩ := Set.mem_iUnion₂.mp (hcov_kCov ⟨hyjA, hyj_zn⟩)
    exact hsub_U (hdist_le.trans_lt (hmem_VH _ hyjA (hball_sub_VH b hb hyj_b)))

private lemma le_encode_append_singleton : ∀ (xs : List ℕ) (pad : ℕ),
    pad ≤ Encodable.encode (xs ++ [pad])
  | [], pad => (Nat.left_le_pair pad 0).trans (Nat.le_succ _)
  | _ :: xs, pad => (le_encode_append_singleton xs pad).trans
      ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

private lemma exists_kCov_ballChecks {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) (q_VH : ℕ → ℕ) (Kset : Set X)
    (hK_comp : IsCompact Kset) (hK_sub : Kset ⊆ openSetOfName M.stdBallNum q_VH) :
    ∃ (kCov : ℕ) (rF NF : ℕ → ℕ), IsIdealCover M.stdBallNum Kset kCov ∧
      ∀ b ∈ Finset.equivBitIndices kCov, 1 ≤ q_VH (rF b) ∧
        ∀ j ≥ NF b, ballCheck μM b.unpair.1 (q_VH (rF b) - 1).unpair.1 j
          (posRatNum b.unpair.2) (posRatNum (q_VH (rF b) - 1).unpair.2) = true := by
  classical
  have hex_br : ∀ w : Kset, ∃ br : ℕ × ℕ, w.1 ∈ M.stdBallNum br.1 ∧
      1 ≤ q_VH br.2 ∧ M.stdBallFormalIncl br.1 (q_VH br.2 - 1) := fun w ↦ by
    obtain ⟨r, hr1, hwr⟩ := mem_openSetOfName_iff.mp (hK_sub w.2)
    obtain ⟨b, hwb, hform⟩ := formalInclAx1_iff.mp M.formalInclAx3_stdBall.ax1
      (q_VH r - 1) w.1 hwr
    exact ⟨(b, r), hwb, hr1, hform⟩
  choose brF hbrF using hex_br
  obtain ⟨sK, hsK⟩ := hK_comp.elim_finite_subcover
    (fun w : Kset ↦ M.stdBallNum (brF w).1) (fun w ↦ M.stdBallNum.isOpen_apply _)
    fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, (hbrF ⟨w, hw⟩).1⟩
  let sB : Finset ℕ := sK.image fun w ↦ (brF w).1
  let kCov := Finset.equivBitIndices.symm sB
  have hcov : IsIdealCover M.stdBallNum Kset kCov := by
    rw [isIdealCover_def]; intro w hw
    rw [Finset.equivBitIndices.apply_symm_apply]
    obtain ⟨w₀, hw₀, hww₀⟩ := Set.mem_iUnion₂.mp (hsK hw)
    exact Set.mem_iUnion₂.mpr ⟨(brF w₀).1, Finset.mem_image.mpr ⟨w₀, hw₀, rfl⟩, hww₀⟩
  have hfor_b : ∀ b : ℕ, ∃ r N_b, b ∈ Finset.equivBitIndices kCov →
      1 ≤ q_VH r ∧ ∀ j ≥ N_b, ballCheck μM b.unpair.1 (q_VH r - 1).unpair.1 j
        (posRatNum b.unpair.2) (posRatNum (q_VH r - 1).unpair.2) = true := by
    intro b
    by_cases hb : b ∈ Finset.equivBitIndices kCov
    · have hb' := hb; rw [Finset.equivBitIndices.apply_symm_apply] at hb'
      obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨_, hr1, hform⟩ := hbrF w₀
      obtain ⟨N_b, hNb⟩ := eventually_ballCheck_true hμM
        (z₁ := M.denseSeq (brF w₀).1.unpair.1)
        (z₂ := M.denseSeq (q_VH (brF w₀).2 - 1).unpair.1)
        (c₁ := fun _ ↦ (brF w₀).1.unpair.1)
        (c₂ := fun _ ↦ (q_VH (brF w₀).2 - 1).unpair.1)
        (fun _ ↦ by simp only [dist_self, add_zero, zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
        (by rwa [← M.stdBallFormalIncl_def])
      exact ⟨(brF w₀).2, N_b, fun _ ↦ ⟨hr1, hNb⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hb⟩
  choose rF NF hrF using hfor_b
  exact ⟨kCov, rF, NF, hcov, fun b hb ↦ hrF b hb⟩

private lemma thmBPred_complete_of_mem {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime]
    {hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))}
    {φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ}
    (hφHzn : IsPrefixMonotone φ_hzn) (hφVH : IsPrefixMonotone φ_VH) (hφI : IsPrefixMonotone φ_I)
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {z : NonarchRetractInput M p} {x : X}
    {w_z p_x : ℕ → ℕ} (hwz : z ∈ nonarchRetractInputRep M p w_z) (hpx : x ∈ M.cauchyRep p_x)
    (h4 : ∀ ⦃U : OpenSets ℚ_[p]⦄ ⦃q_U : ℕ → ℕ⦄,
      U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum q_U →
      FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U) (i : ℕ)
    (hxA : x ∈ z.1.1.1) :
    ∃ m : ℕ, thmBPred p φ_VG φ_hzn φ_VH φ_I μM
      (prefixWord (interleaveSeq w_z p_x) (m + 1)) i m = true := by
  classical
  let y_out := (nonarchimedeanRetractFun M p z).apply x
  obtain ⟨cU, hcU⟩ := exists_dense_lt (padicComputableMetricSpace p) y_out
    (zpow_pos (by norm_num : (0 : ℝ) < 2) (-((i + 1 : ℕ) : ℤ)))
  let U0 : OpenSets ℚ_[p] := ⟨Set.univ, isOpen_univ⟩
  have hqU0 : U0 ∈ openSetRep (padicComputableMetricSpace p).stdBallNum (fun k ↦ k + 1) := by
    refine mem_openSetRep_iff.mpr (Set.ext fun y ↦ ?_)
    simp only [U0, Set.mem_univ, true_iff, mem_openSetOfName_iff]
    obtain ⟨a, ha⟩ := exists_dense_lt (padicComputableMetricSpace p) y one_pos
    refine ⟨Nat.pair a (posRatCode 1), by omega, ?_⟩
    rw [Nat.add_sub_cancel, ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair,
      posRatNum_posRatCode one_pos, Metric.mem_ball]; simpa [dist_comm] using ha
  have h4' := h4 hqU0; rw [fourMachinesOk_def] at h4'
  have hy_out_eq : y_out = (z.1.2.2.2.1 x).get (z.dom_h hxA) :=
    Part.mem_unique (nonarchimedeanRetractFun_apply_of_mem hxA) (Part.get_mem (z.dom_h hxA))
  have hgap_U : 0 < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) -
      dist ((z.1.2.2.2.1 x).get (z.dom_h hxA)) ((padicComputableMetricSpace p).denseSeq cU) := by
    rw [← hy_out_eq]; exact sub_pos.mpr hcU
  obtain ⟨l, hl⟩ := exists_mul_two_zpow_lt (2 : ℝ) hgap_U
  have hcont_h : Continuous fun w : z.1.1.1 ↦ (z.1.2.2.2.1 w.1).get (z.dom_h w.2) := by
    have hc := z.1.2.2.2.continuous_dom
    exact hc.comp (continuous_subtype_val.subtype_mk fun w ↦ z.dom_h w.2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hcont_h.continuousAt (x := ⟨x, hxA⟩)) ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)))
    (zpow_pos (by norm_num) _)
  obtain ⟨N, hN⟩ := exists_mul_two_zpow_lt (2 : ℝ) hδ_pos
  have hrange := M.mem_rangeRep_iff.mp (M.mem_rangeDistRep_iff.mp
    (mem_nonarchRetractTupleRep_iff.mp (mem_nonarchRetractInputRep_iff.mp hwz)).1).1
  rw [M.isRangeName_def] at hrange
  obtain ⟨_, _, hdense_A⟩ := hrange.2.resolve_left fun ⟨he, _⟩ ↦ z.2.nonempty_A.ne_empty he
  obtain ⟨n, zn₀, hzn₀A, hzn₀_rep, hzn₀_ball⟩ := hdense_A x hxA
    (Metric.ball x ((2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)))) Metric.isOpen_ball
    (Metric.mem_ball_self (zpow_pos (by norm_num) _))
  obtain ⟨zn, hznA, hzn_rep, ⟨q_hzn, hqHzn_ev, hqHzn_r⟩, hVH, hI⟩ := h4'.2 n
  obtain rfl : zn = zn₀ := Part.mem_unique hzn_rep hzn₀_rep
  obtain ⟨q_VH, hqVH_ev, hqVH_eq⟩ := hVH l
  obtain ⟨q_I, hqI_ev, hqI_r⟩ := hI N
  have hdist_x_zn : dist x zn < (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) := by
    simpa [Metric.mem_ball, dist_comm] using hzn₀_ball
  have hdist_h : dist ((z.1.2.2.2.1 zn).get (z.dom_h hznA))
      ((z.1.2.2.2.1 x).get (z.dom_h hxA)) < (2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) := by
    refine hδ (x := ⟨zn, hznA⟩) ?_; rw [Subtype.dist_eq, dist_comm]
    have hltN : (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact hdist_x_zn.trans (lt_trans hltN
      (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(N : ℤ))]))
  have hgap_h : 0 < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) -
      dist ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) ((padicComputableMetricSpace p).denseSeq cU) -
      (2 : ℝ) ^ (-(l : ℤ)) := by
    have := dist_triangle ((z.1.2.2.2.1 zn).get (z.dom_h hznA))
      ((z.1.2.2.2.1 x).get (z.dom_h hxA)) ((padicComputableMetricSpace p).denseSeq cU)
    have := two_zpow_add l
    linarith
  obtain ⟨idxHzn, hidxHzn_lt⟩ := exists_mul_two_zpow_lt (2 : ℝ) hgap_h
  let Kset : Set X := z.1.1.1 ∩ Metric.closedBall zn ((2 : ℝ) ^ (-(N : ℤ)))
  have hK_sub_VH : Kset ⊆ openSetOfName M.stdBallNum q_VH := by
    intro w hw
    obtain ⟨hwA, hw_ball⟩ := (Set.mem_inter_iff _ _ _).mp hw
    have hwx : dist (⟨w, hwA⟩ : z.1.1.1) ⟨x, hxA⟩ < δ := by
      rw [Subtype.dist_eq]
      have htri := dist_triangle w zn x
      rw [Metric.mem_closedBall] at hw_ball
      rw [dist_comm x zn] at hdist_x_zn
      have hsum : (2 : ℝ) ^ (-(N : ℤ)) + (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) ≤
          2 * (2 : ℝ) ^ (-(N : ℤ)) := by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by omega : -((N + 2 : ℕ) : ℤ) ≤ -(N : ℤ))
        linarith
      linarith
    have hwh : dist ((z.1.2.2.2.1 w).get (z.dom_h hwA))
        ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) < (2 : ℝ) ^ (-(l : ℤ)) := by
      rw [← two_zpow_add l]
      exact (dist_triangle _ ((z.1.2.2.2.1 x).get (z.dom_h hxA)) _).trans_lt
        (add_lt_add (hδ hwx) (by rwa [dist_comm]))
    exact ((Set.ext_iff.mp hqVH_eq w).mpr
      ⟨_, Part.get_mem (z.dom_h hwA), Metric.mem_ball.mpr hwh⟩).1
  obtain ⟨kCov, rF, NF, hcov_kCov, hrF_spec⟩ :=
    exists_kCov_ballChecks M hμM q_VH Kset ((hK zn N).inter_left z.1.1.2) hK_sub_VH
  obtain ⟨idxI, hidxI⟩ := (M.mem_coverRep_iff.mp hqI_r kCov).mp hcov_kCov
  have hxK : x ∈ Kset := ⟨hxA, Metric.mem_closedBall.mpr (hdist_x_zn.le.trans
    (zpow_le_zpow_right₀ (by norm_num) (by omega)))⟩
  obtain ⟨idxBall, hidxBall, hx_idxBall⟩ := by
    have hcov_def := hcov_kCov; rw [isIdealCover_def] at hcov_def
    exact Set.mem_iUnion₂.mp (hcov_def hxK)
  have hex_jx1 : ∃ N_zn : ℕ, ∀ t ≥ N_zn,
      ballCheck μM (p_x (t + 1)) (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) (t + 1))
        (t + 1) 0 ((1 : ℚ) / 2 ^ (N + 2)) = true := by
    obtain ⟨N0, hN0⟩ :=
      exists_mul_two_zpow_lt (6 : ℝ) (sub_pos.mpr (show dist x zn + ((0 : ℚ) : ℝ) <
      (((1 : ℚ) / 2 ^ (N + 2) : ℚ) : ℝ) by
        push_cast; rw [one_div, ← zpow_natCast (2 : ℝ) (N + 2), ← zpow_neg]
        simpa only [Rat.cast_zero, add_zero] using hdist_x_zn))
    refine ⟨N0, fun t ht ↦ ?_⟩
    have hm := hμM (Nat.pair (p_x (t + 1))
      (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) (t + 1))) (t + 1)
    rw [Nat.unpair_pair] at hm; dsimp only at hm
    have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hpx (t + 1)
    have h2 := M.dist_denseSeq_le_of_mem_cauchyRep hzn_rep (t + 1)
    have htri1 := dist_triangle (M.denseSeq (p_x (t + 1))) x
      (M.denseSeq (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) (t + 1)))
    have htri2 := dist_triangle x zn
      (M.denseSeq (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) (t + 1)))
    have h6t : (6 : ℝ) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) <
        (((1 : ℚ) / 2 ^ (N + 2) : ℚ) : ℝ) - (dist x zn + ((0 : ℚ) : ℝ)) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)) hN0
    rw [Rat.cast_zero] at h6t
    have h3t : (3 : ℝ) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) =
        ((3 : ℚ) / 2 ^ (t + 1) : ℚ) := by
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat, three_div_two_pow]
    have hq : ((μM (Nat.pair (p_x (t + 1))
        (decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) (t + 1))) (t + 1) +
        (3 : ℚ) / 2 ^ (t + 1) + 0 : ℚ) : ℝ) < (((1 : ℚ) / 2 ^ (N + 2) : ℚ) : ℝ) := by
      rw [dist_comm zn _] at htri2
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_zero, ← h3t]
      linarith [(abs_le.mp hm).1]
    exact decide_eq_true (by exact_mod_cast hq)
  obtain ⟨N_zn, hN_zn⟩ := hex_jx1
  obtain ⟨N_ib, hN_ib⟩ := eventually_ballCheck_true hμM
    (z₁ := x) (z₂ := M.denseSeq idxBall.unpair.1)
    (c₁ := p_x) (c₂ := fun _ ↦ idxBall.unpair.1) (r₁ := (0 : ℚ))
    (r₂ := posRatNum idxBall.unpair.2)
    (fun t ↦ by
      have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hpx t
      rw [dist_comm] at h1; simpa only [dist_self, add_zero] using h1)
    (by
      rw [M.stdBallNum_apply, Metric.mem_ball] at hx_idxBall
      simpa only [Rat.cast_zero, add_zero] using hx_idxBall)
  let jx := max (max (N_zn + 1) N_ib) ((Finset.equivBitIndices kCov).sup NF)
  obtain ⟨L_hzn, hL_hzn⟩ := (hφHzn.mem_evalWordMachine_iff_exists_getElem?.mp hqHzn_ev) idxHzn
  obtain ⟨L_I, hL_I⟩ := (hφI.mem_evalWordMachine_iff_exists_getElem?.mp hqI_ev) idxI
  have hL_VH_ex : ∀ b : ℕ, ∃ Lb,
      (φ_VH (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n l)) Lb))[rF b]? =
        some (q_VH (rF b)) := fun b ↦
    (hφVH.mem_evalWordMachine_iff_exists_getElem?.mp hqVH_ev) (rF b)
  choose LVHF hLVHF using hL_VH_ex
  let Lmach := max (max L_hzn L_I) ((Finset.equivBitIndices kCov).sup LVHF)
  let Msteps := max Lmach (max (2 * jx + 2) (2 * (4 * Nat.pair n jx) + 1))
  let m := Encodable.encode ([1, cU, n, l, N, idxHzn, idxI, idxBall, jx, Lmach] ++ [Msteps])
  refine ⟨m, ?_⟩
  have hm_ge : Msteps ≤ m := le_encode_append_singleton _ Msteps
  have hep q : epField q m =
    [1, cU, n, l, N, idxHzn, idxI, idxBall, jx, Lmach, Msteps].getD q 0 := by
    rw [epField_apply, decList_encode]; rfl
  have hLm_le : Lmach ≤ m + 1 := (le_max_left _ _).trans (hm_ge.trans (Nat.le_succ _))
  have hPx_lt : 2 * jx + 1 < m + 1 := by
    have : 2 * jx + 2 ≤ Msteps := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hZn_lt : 2 * (4 * Nat.pair n jx) < m + 1 := by
    have : 2 * (4 * Nat.pair n jx) + 1 ≤ Msteps := (le_max_right _ _).trans (le_max_right _ _)
    omega
  dsimp only [thmBPred]; rw [hep]; simp only [List.getD_cons_zero, one_ne_zero, decide_false,
    Bool.cond_false]
  dsimp only [thmBCase2Pred]
  simp only [hep, List.getD_cons_zero, List.getD_cons_succ, length_prefixWord]
  rw [inWzConstList_prefixWord w_z p_x hLm_le (Nat.pair n 0),
    inWzConstList_prefixWord w_z p_x hLm_le (Nat.pair n l),
    inWzConstList_prefixWord w_z p_x hLm_le (Nat.pair n N),
    getD_prefixWord _ hPx_lt 0, getD_prefixWord _ hZn_lt 0,
    ← pairStream_eq_interleaveSeq w_z p_x, pairStream_two_mul_add_one, pairStream_two_mul]
  have hHzn_get : (φ_hzn (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n 0)) Lmach))[idxHzn]? =
      some (q_hzn idxHzn) :=
    hφHzn.getElem?_eq_some (prefixWord_isPrefix_iff.mpr
      ((le_max_left L_hzn L_I).trans (le_max_left _ _))) hL_hzn
  have hI_get : (φ_I (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n N)) Lmach))[idxI]? =
      some (q_I idxI) :=
    hφI.getElem?_eq_some (prefixWord_isPrefix_iff.mpr
      ((le_max_right L_hzn L_I).trans (le_max_left _ _))) hL_I
  have hHzn_len : idxHzn < (φ_hzn (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n 0))
      Lmach)).length := (List.getElem?_eq_some_iff.mp hHzn_get).1
  have hI_len : idxI < (φ_I (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n N))
      Lmach)).length := (List.getElem?_eq_some_iff.mp hI_get).1
  have hHzn_val : listGetNat (φ_hzn (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n 0))
      Lmach)) idxHzn = q_hzn idxHzn := by
    rw [listGetNat_apply, hHzn_get, Option.getD_some]
  have hI_val : listGetNat (φ_I (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n N))
      Lmach)) idxI = kCov := by
    rw [listGetNat_apply, hI_get, Option.getD_some, hidxI]
  have hZn_eq : w_z (4 * Nat.pair n jx) - 1 =
      decStream (unpairSeq (evenSubseq (evenSubseq w_z)) n) jx := by
    simp only [decStream_apply, unpairSeq_apply, evenSubseq_apply]
    exact congrArg (fun t ↦ w_z t - 1) (by omega)
  rw [hHzn_val, hI_val, hZn_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff]
  have hjx_ge_zn : N_zn ≤ jx - 1 := by omega
  have hjx_succ : (jx - 1) + 1 = jx := by omega
  have hjx_ge_ib : N_ib ≤ jx := (le_max_right (N_zn + 1) N_ib).trans (le_max_left _ _)
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hLm_le, hPx_lt⟩, hZn_lt⟩, hHzn_len⟩, hI_len⟩, hidxBall⟩,
      hjx_succ ▸ hN_zn (jx - 1) hjx_ge_zn⟩, hN_ib jx hjx_ge_ib⟩, fun b _ ↦ ?_⟩
  · dsimp only [thmBCase2BallOk]
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq, anyLt_eq_true_iff]
    by_cases hb : b ∈ Finset.equivBitIndices kCov
    · right; refine ⟨?_, rF b, ?_⟩
      · have hdh :=
          (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hqHzn_r idxHzn
        have hcc : (padicNorm p (Denumerable.ofNat ℚ (q_hzn idxHzn) - Denumerable.ofNat ℚ cU) : ℝ) =
            dist ((padicComputableMetricSpace p).denseSeq (q_hzn idxHzn))
              ((padicComputableMetricSpace p).denseSeq cU) := by
          simp only [padicComputableMetricSpace_denseSeq, dist_eq_norm, ← Rat.cast_sub,
            Padic.eq_padicNorm]
        have htri := dist_triangle ((padicComputableMetricSpace p).denseSeq (q_hzn idxHzn))
          ((z.1.2.2.2.1 zn).get (z.dom_h hznA)) ((padicComputableMetricSpace p).denseSeq cU)
        have hreal : (padicNorm p (Denumerable.ofNat ℚ (q_hzn idxHzn) - Denumerable.ofNat ℚ cU) +
            (1 : ℚ) / 2 ^ l + (1 : ℚ) / 2 ^ idxHzn : ℚ) < (1 : ℚ) / 2 ^ (i + 1) := by
          rw [← Rat.cast_lt (K := ℝ)]; push_cast
          rw [← zpow_natCast (2 : ℝ) l, ← zpow_natCast (2 : ℝ) idxHzn,
            ← zpow_natCast (2 : ℝ) (i + 1), one_div, one_div, one_div, ← zpow_neg,
            ← zpow_neg, ← zpow_neg]
          linarith
        exact hreal
      · have hVH_get : (φ_VH (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n l))
            Lmach))[rF b]? = some (q_VH (rF b)) :=
          hφVH.getElem?_eq_some (prefixWord_isPrefix_iff.mpr ((Finset.le_sup hb).trans
            (le_max_right _ _))) (hLVHF b)
        obtain ⟨hr_len, hr_val⟩ := List.getElem?_eq_some_iff.mp hVH_get
        have hcr : listGetNat (φ_VH (prefixWord (interleaveSeq w_z (fun _ ↦ Nat.pair n l))
            Lmach)) (rF b) = q_VH (rF b) := by
          rw [listGetNat_apply, hVH_get, Option.getD_some]
        refine ⟨hr_len, ?_⟩
        rw [hcr, Bool.and_eq_true, decide_eq_true_eq]
        obtain ⟨hr1, hjb⟩ := hrF_spec b hb
        exact ⟨hr1, hjb jx ((Finset.le_sup hb).trans (le_max_right _ _))⟩
    · exact Or.inl hb

private lemma thmBPred_complete_of_notMem {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {p : ℕ} [Fact p.Prime]
    {hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))}
    {φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ} (hφVG : IsPrefixMonotone φ_VG)
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {z : NonarchRetractInput M p} {x : X}
    {w_z p_x : ℕ → ℕ} (hwz : z ∈ nonarchRetractInputRep M p w_z) (hpx : x ∈ M.cauchyRep p_x)
    (h4 : ∀ ⦃U : OpenSets ℚ_[p]⦄ ⦃q_U : ℕ → ℕ⦄,
      U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum q_U →
      FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U) (i : ℕ)
    (hxA : x ∉ z.1.1.1) :
    ∃ m : ℕ, thmBPred p φ_VG φ_hzn φ_VH φ_I μM
      (prefixWord (interleaveSeq w_z p_x) (m + 1)) i m = true := by
  let y_out := (nonarchimedeanRetractFun M p z).apply x
  obtain ⟨cU, hcU⟩ := exists_dense_lt (padicComputableMetricSpace p) y_out
    (zpow_pos (by norm_num : (0 : ℝ) < 2) (-((i + 1 : ℕ) : ℤ)))
  have hxU : x ∈ ⋃ j, (z.1.2.1.1.1 j).1 := by
    rw [z.1.2.1.2.iUnion_eq_compl, ← z.A_eq_compl]; exact hxA
  have hD := (M.mem_dugundjiSysRep_iff.mp
    (mem_nonarchRetractTupleRep_iff.mp (mem_nonarchRetractInputRep_iff.mp hwz)).2.1).1
  rw [mem_lfRep2_iff] at hD
  rw [hD.2.1] at hxU
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
  have hidx_q : evenSubseq (oddSubseq (evenSubseq (evenSubseq (oddSubseq w_z)))) k =
      w_z (32 * k + 9) := by
    simp only [evenSubseq_apply, oddSubseq_apply]; exact congrArg w_z (by omega)
  rw [hidx_q] at hxk
  have hcV1 : 1 ≤ w_z (32 * k + 9) := by
    cases hval : w_z (32 * k + 9) with
    | zero => rw [hval, BasisNumbering.shift_zero] at hxk; exact False.elim hxk
    | succ _ => omega
  have hxk_ball : x ∈ M.stdBallNum (w_z (32 * k + 9) - 1) := by
    cases hval : w_z (32 * k + 9) with
    | zero => omega
    | succ a => rw [hval, BasisNumbering.shift_succ] at hxk; simpa using hxk
  have hS : ∀ j : ℕ, x ∈ (z.1.2.1.1.1 j).1 →
      j ∈ Finset.equivBitIndices (w_z (32 * k + 25)) := by
    intro j hxj
    have hidx_r : oddSubseq (oddSubseq (evenSubseq (evenSubseq (oddSubseq w_z)))) k =
        w_z (32 * k + 25) := by
      simp only [evenSubseq_apply, oddSubseq_apply]; exact congrArg w_z (by omega)
    rw [← hidx_r, ← mem_fsNat_iff]
    exact hD.2.2 k j ⟨x, hxj, hidx_q.symm ▸ hxk⟩
  let bU := Nat.pair cU (posRatCode ((1 : ℚ) / 2 ^ (i + 1)))
  let U : OpenSets ℚ_[p] := ⟨(padicComputableMetricSpace p).stdBallNum bU,
    (padicComputableMetricSpace p).stdBallNum.isOpen_apply bU⟩
  have hqU : U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum (fun _ ↦ bU + 1) := by
    refine mem_openSetRep_iff.mpr (Set.ext fun y ↦ ?_)
    simp [U, mem_openSetOfName_iff]
  have h4' := h4 hqU; rw [fourMachinesOk_def] at h4'
  obtain ⟨q_VG, hqVG_ev, hqVG_eq⟩ := h4'.1 k
  have hy_in_U : y_out ∈ U.1 := by
    have hrad : (posRatNum (posRatCode ((1 : ℚ) / 2 ^ (i + 1))) : ℝ) =
        (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      rw [posRatNum_posRatCode (by positivity)]; push_cast
      rw [← zpow_natCast (2 : ℝ) (i + 1), one_div, ← zpow_neg, Nat.cast_add, Nat.cast_one]
    dsimp only [U, bU]; rw [ComputableMetricSpace.stdBallNum_apply, Nat.unpair_pair,
      hrad, Metric.mem_ball]; exact hcU
  have hx_rhs : x ∈ {x' : X | ∃ y ∈ (sumEvalRel M p (z, w_z (32 * k + 25))).1 x', y ∈ U.1} := by
    refine ⟨y_out, mem_sumEvalRel_iff.mpr ⟨hD.2.1.symm ▸ Set.mem_iUnion.mpr ⟨k, hidx_q.symm ▸ hxk⟩,
      (nonarchimedeanRetractFun_apply_of_notMem hxA hS).symm⟩, hy_in_U⟩
  obtain ⟨hx_qVG, _⟩ := (Set.ext_iff.mp hqVG_eq x).mpr hx_rhs
  obtain ⟨idxVG, hidxVG1, hx_VG_ball⟩ := mem_openSetOfName_iff.mp hx_qVG
  obtain ⟨N1, hN1⟩ := eventually_ballCheck_true hμM
    (z₁ := x) (z₂ := M.denseSeq (w_z (32 * k + 9) - 1).unpair.1)
    (c₁ := p_x) (c₂ := fun _ ↦ (w_z (32 * k + 9) - 1).unpair.1)
    (r₁ := (0 : ℚ)) (r₂ := posRatNum (w_z (32 * k + 9) - 1).unpair.2)
    (fun t ↦ by
      have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hpx t
      rw [dist_comm] at h1; simpa only [dist_self, add_zero] using h1)
    (by
      rw [M.stdBallNum_apply, Metric.mem_ball] at hxk_ball
      simpa only [Rat.cast_zero, add_zero] using hxk_ball)
  obtain ⟨N2, hN2⟩ := eventually_ballCheck_true hμM
    (z₁ := x) (z₂ := M.denseSeq (q_VG idxVG - 1).unpair.1)
    (c₁ := p_x) (c₂ := fun _ ↦ (q_VG idxVG - 1).unpair.1)
    (r₁ := (0 : ℚ)) (r₂ := posRatNum (q_VG idxVG - 1).unpair.2)
    (fun t ↦ by
      have h1 := M.dist_denseSeq_le_of_mem_cauchyRep hpx t
      rw [dist_comm] at h1; simpa only [dist_self, add_zero] using h1)
    (by
      rw [M.stdBallNum_apply, Metric.mem_ball] at hx_VG_ball
      simpa only [Rat.cast_zero, add_zero] using hx_VG_ball)
  let jx := max N1 N2
  obtain ⟨LVG, hLVG⟩ := (hφVG.mem_evalWordMachine_iff_exists_getElem?.mp hqVG_ev) idxVG
  let Msteps := max LVG (max (2 * (32 * k + 9) + 1) (2 * jx + 2))
  let m := Encodable.encode ([0, cU, k, idxVG, jx, LVG] ++ [Msteps])
  refine ⟨m, ?_⟩
  have hm_ge : Msteps ≤ m := le_encode_append_singleton _ Msteps
  have hep q : epField q m = [0, cU, k, idxVG, jx, LVG, Msteps].getD q 0 := by
    rw [epField_apply, decList_encode]; rfl
  have hLVG_le : LVG ≤ m + 1 := (le_max_left _ _).trans (hm_ge.trans (Nat.le_succ _))
  have hV_lt : 2 * (32 * k + 9) < m + 1 := by
    have := (le_max_left (2 * (32 * k + 9) + 1) (2 * jx + 2)).trans (le_max_right LVG _); omega
  have hPx_lt : 2 * jx + 1 < m + 1 := by
    have := (le_max_right (2 * (32 * k + 9) + 1) (2 * jx + 2)).trans (le_max_right LVG _); omega
  have hVG_val : listGetNat (φ_VG (prefixWord (interleaveSeq (interleaveSeq w_z (fun _ ↦ bU + 1))
      (fun _ ↦ k)) LVG)) idxVG = q_VG idxVG := by
    rw [listGetNat_apply, hLVG, Option.getD_some]
  dsimp only [thmBPred]; rw [hep]; simp only [List.getD_cons_zero, decide_true, Bool.cond_true]
  dsimp only [thmBCase1Pred]
  simp only [hep, List.getD_cons_zero, List.getD_cons_succ, length_prefixWord]
  rw [inVGList_prefixWord w_z p_x hLVG_le (bU + 1) k, hVG_val,
    getD_prefixWord _ hV_lt 0, getD_prefixWord _ hPx_lt 0,
    ← pairStream_eq_interleaveSeq w_z p_x, pairStream_two_mul, pairStream_two_mul_add_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hLVG_le, hV_lt⟩, hPx_lt⟩, hcV1⟩, hidxVG1⟩, hN1 jx (le_max_left _ _)⟩,
    hN2 jx (le_max_right _ _)⟩

private lemma thmBPred_complete {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {p : ℕ} [Fact p.Prime]
    {hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ))))}
    {φ_VG φ_hzn φ_VH φ_I : List ℕ → List ℕ}
    (hφVG : IsPrefixMonotone φ_VG) (hφHzn : IsPrefixMonotone φ_hzn)
    (hφVH : IsPrefixMonotone φ_VH) (hφI : IsPrefixMonotone φ_I)
    {μM : ℕ → ℕ → ℚ} (hμM : IsDistApprox M μM) {z : NonarchRetractInput M p} {x : X}
    {w_z p_x : ℕ → ℕ} (hwz : z ∈ nonarchRetractInputRep M p w_z) (hpx : x ∈ M.cauchyRep p_x)
    (h4 : ∀ ⦃U : OpenSets ℚ_[p]⦄ ⦃q_U : ℕ → ℕ⦄,
      U ∈ openSetRep (padicComputableMetricSpace p).stdBallNum q_U →
      FourMachinesOk M p hK φ_VG φ_hzn φ_VH φ_I z U w_z q_U) (i : ℕ) :
    ∃ m : ℕ, thmBPred p φ_VG φ_hzn φ_VH φ_I μM
      (prefixWord (interleaveSeq w_z p_x) (m + 1)) i m = true := by
  classical
  exact if hxA : x ∈ z.1.1.1 then
    thmBPred_complete_of_mem hφHzn hφVH hφI hμM hwz hpx h4 i hxA
  else
    thmBPred_complete_of_notMem hφVG hμM hwz hpx h4 i hxA

end ThmBHelpers

/-! ### Theorem 2: Computability of `nonarchimedeanRetractOp` (L2675–2700) -/

/-- **Theorem 2** (`short5crev2.tex` L2675–2700): for a computable metric space `X` (in
particular, any zero-dimensional computable metric space) where `(x, N) ↦ closedBall x (2^(-N))` is
well-defined and computable into `coverRep`, the generalized nonarchimedean retraction operator
`nonarchimedeanRetractOp M p` (`θ(A, D, f, h) = h ∘ r`) is `(δ, [δ_X → δ_K])`-computable. -/
theorem isComputableProblem_nonarchimedeanRetractOp {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (p : ℕ) [Fact p.Prime]
    (hK : ∀ (x : X) (N : ℕ), IsCompact (Metric.closedBall x ((2 : ℝ) ^ (-(N : ℤ)))))
    (hβ : IsComputableMap (M.cauchyRep.prod Representation.natRep) M.coverRep
      ((fun xN : X × ℕ ↦ (⟨Metric.closedBall xN.1 ((2 : ℝ) ^ (-(xN.2 : ℤ))),
        hK xN.1 xN.2⟩ : CompactSets X)) : X × ℕ →. CompactSets X)) :
    IsComputableProblem (nonarchimedeanRetractOp M p) := by
  obtain ⟨φ_VG, φ_hzn, φ_VH, φ_I, hφVG_c, hφVG_m, hφHzn_c, hφHzn_m,
    hφVH_c, hφVH_m, hφI_c, hφI_m, h4⟩ := exists_four_machines M p hβ
  obtain ⟨μM, hμM_c, hμM⟩ := exists_dist_rat_approx M
  have hpred_c : Computable fun q : (List ℕ × ℕ) × ℕ ↦
      thmBPred p φ_VG φ_hzn φ_VH φ_I μM q.1.1 q.1.2 q.2 :=
    (Computable.cond (comp_eq ((computable_epField 0).comp c2) (cK 0))
      (computable_thmBCase1Pred hφVG_c hμM_c)
      (computable_thmBCase2Pred p hφHzn_c hφVH_c hφI_c hμM_c)).of_eq fun _ ↦ rfl
  let extFn : List ℕ → ℕ → ℕ → ℕ := fun _ _ m ↦ epField 1 m
  have hext_c : Computable fun q : (List ℕ × ℕ) × ℕ ↦ extFn q.1.1 q.1.2 q.2 :=
    (computable_epField 1).comp c2
  let G_eval : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine
    (wordMachineOfStep (hitStep (thmBPred p φ_VG φ_hzn φ_VH φ_I μM) extFn))
  obtain ⟨hGeval_c, hGeval_r⟩ := evalWordMachine_hitStep_ok hpred_c hext_c
  let evalFn : NonarchRetractInput M p × X → ℚ_[p] :=
    fun zx ↦ (nonarchimedeanRetractFun M p zx.1).apply zx.2
  have hEval_r : IsRealizer ((nonarchRetractInputRep M p).prod M.cauchyRep) (padicRep p)
      (evalFn : NonarchRetractInput M p × X →. ℚ_[p]) G_eval := by
    refine isRealizer_lift_iff.mpr fun w zx hzx ↦ ?_
    obtain ⟨hwz, hpx⟩ := Representation.mem_prod_iff.mp hzx
    have hw_eq : w = interleaveSeq (evenSubseq w) (oddSubseq w) := by
      rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, ← pairStream_eq_interleaveSeq,
        pairStream_fstStream_sndStream]
    obtain ⟨q, hq_ev, hq_sp⟩ := hGeval_r (w := w) fun i ↦ by
      rw [hw_eq]
      exact thmBPred_complete hφVG_m hφHzn_m hφVH_m hφI_m hμM hwz hpx
        (fun U q_U hU ↦ h4 hwz hU) i
    refine ⟨q, hq_ev, mem_cauchyRep_of_approx_succ fun i ↦ ?_⟩
    obtain ⟨m, hm_t, hqm⟩ := hq_sp i
    rw [hw_eq] at hm_t; dsimp only [thmBPred] at hm_t; rw [hqm]
    cases hbr : decide (epField 0 m =
      0) <;> simp only [hbr, Bool.cond_true, Bool.cond_false] at hm_t
    · exact thmBCase2_sound hφHzn_m hφVH_m hφI_m hμM hwz hpx (fun U q_U hU ↦ h4 hwz hU) hm_t
    · exact thmBCase1_sound hφVG_m hμM hwz hpx (fun U q_U hU ↦ h4 hwz hU) hm_t
  obtain ⟨S, hSc, hSeq⟩ :=
    exists_smn_eta ⟨G_eval, isBaireContGDelta_iff_isType2Continuous.mpr hGeval_c.isType2Continuous⟩
      hGeval_c
  have hFout_c : IsType2Computable (fun w ↦ Part.some (interleaveSeq (S w) (fun _ ↦ 0))) :=
    isType2Computable_interleave hSc (isType2Computable_of_fixed_req (cK 0)
      (computable₂_mk (cK 0) fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) fun _ _ ↦ rfl)
  refine isComputableProblem_iff.mpr ⟨_, hFout_c,
    Problem.isPartialRealizer_iff.mpr fun w z hw _ ↦ ?_⟩
  rw [nonarchimedeanRetractOp_ρX] at hw
  refine ⟨_, Part.mem_some _, nonarchimedeanRetractFun M p z, ?_,
    mem_nonarchimedeanRetractOp_iff.mpr rfl⟩
  rw [nonarchimedeanRetractOp_ρY, mem_totContRep_iff, evenSubseq_interleaveSeq]
  refine isRealizer_iff.mpr fun p_x x y hpx hy ↦ ?_
  rw [TotCont.mem_val_iff] at hy
  obtain ⟨q, hq_ev, hq_r⟩ := isRealizer_lift_iff.mp hEval_r
    (p := interleaveSeq w p_x) (x := (z, x)) (Representation.mem_prod_iff.mpr (by
      rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]; exact ⟨hw, hpx⟩))
  refine ⟨q, ?_, ?_⟩
  · rw [hSeq]; exact hq_ev
  · obtain rfl : y = (nonarchimedeanRetractFun M p z).apply x := hy.symm
    exact hq_r

end Papers.arxiv_1801_10280

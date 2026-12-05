module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Defs
public import Papers.toc_v014a016.Circuits
public import Papers.toc_v014a016.DepthThree
public import Papers.toc_v014a016.ShiftedSkewedPartials

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Multi-r-ic Low-Support Depth-Four Circuits (Section 7.4–7.6, Theorem 1.9)

This module formalizes Claim 7.10, Lemma 7.5 / Lemma 7.9, Claim 7.7, Theorem 7.6, Theorem 7.8,
and Theorem 1.9 of Kayal, Saha, and Tavenas (`toc-v014a016`,
`doi:10.4086/toc.2018.v014a016`).

## Main results

* `Papers.toc_v014a016.exists_hamming_packing`: **Claim 7.10**.
* `Papers.toc_v014a016.sspComplexity_sspHardPoly_ge`: **Lemma 7.5 / Lemma 7.9 / Eq. (7.30)**.
* `Papers.toc_v014a016.claim_7_7`: **Claim 7.7**.
* `Papers.toc_v014a016.theorem_7_6`: **Theorem 7.6**.
* `Papers.toc_v014a016.theorem_7_8`: **Theorem 7.8**.
* `Papers.toc_v014a016.theorem_1_9`: **Theorem 1.9**.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

section SSPPacking

variable {K : Type*}

/-- Monotonicity of `u ↦ u * (1 - log u)` on `(0, 1]`, used in Claim 7.10. -/
private theorem mul_one_sub_log_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    u * (1 - Real.log u) ≤ v * (1 - Real.log v) := by
  have hv_pos : 0 < v := lt_of_lt_of_le hu huv
  have hlog_vu : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv_pos hu)
  have hmul : u * Real.log (v / u) ≤ v - u := by
    calc
      u * Real.log (v / u) ≤ u * (v / u - 1) := mul_le_mul_of_nonneg_left hlog_vu hu.le
      _ = v - u := by field_simp [hu.ne']
  have hlog_div : Real.log (v / u) = Real.log v - Real.log u := Real.log_div hv_pos.ne' hu.ne'
  have hlogv_le : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv
  have hdiff : (v - u) * (-Real.log v) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr huv) (neg_nonneg.mpr hlogv_le)
  rw [hlog_div] at hmul
  nlinarith [hmul, hdiff]

/-- Hamming distance between two pairs of `k`-tuples in `[n]^k × [n]^k` (Eq. (7.38)). -/
def pairHammingDist {n k : ℕ} (u v : (Fin k → Fin n) × (Fin k → Fin n)) : ℕ :=
  (Finset.univ.filter fun i ↦ u.1 i ≠ v.1 i).card +
  (Finset.univ.filter fun i ↦ u.2 i ≠ v.2 i).card

/-- **Claim 7.10**: for any `0 < δ ≤ 1/5`, `n ≥ 1`, `k ≥ 0`, and any natural number `q` with
`(q : ℝ) ≤ (n ^ (2 - δ) / 2) ^ k + 1` (in particular `q = ⌊M⌋` and `q = ⌈M⌉` when `1 ≤ k`),
there exists a subset `P` of `([n]^k)^2` of cardinality `q` whose distinct elements have Hamming
distance at least `⌈δ * k⌉`. -/
theorem exists_hamming_packing {n k : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 5)
    {q : ℕ} (hq : (q : ℝ) < (n : ℝ) ^ (2 * k) /
      ((2 * k).choose (Nat.ceil (δ * k) - 1) * (n : ℝ) ^ (Nat.ceil (δ * k) - 1)) + 1) :
    ∃ P : Finset ((Fin k → Fin n) × (Fin k → Fin n)),
      P.card = q ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Nat.ceil (δ * (k : ℝ)) ≤ pairHammingDist u v := by
  classical
  set s : ℕ := Nat.ceil (δ * (k : ℝ))
  set t : ℕ := s - 1
  -- Step 1: every Hamming ball of radius `t` in `([n]^k)^2` has size at most `choose (2k) t * n^t`.
  have hball : ∀ u : (Fin k → Fin n) × (Fin k → Fin n),
      (Finset.univ.filter fun v ↦ pairHammingDist u v ≤ t).card ≤ (2 * k).choose t * n ^ t := by
    intro u
    -- Map `([n]^k)^2` bijectively to `Fin (2 * k) → Fin n`.
    let toVec : (Fin k → Fin n) × (Fin k → Fin n) → (Fin (2 * k) → Fin n) :=
      fun v j ↦ if h : j.val < k then v.1 ⟨j.val, h⟩ else v.2 ⟨j.val - k, by omega⟩
    let ofVec : (Fin (2 * k) → Fin n) → (Fin k → Fin n) × (Fin k → Fin n) :=
      fun w ↦ (fun i ↦ w ⟨i.val, by omega⟩, fun i ↦ w ⟨i.val + k, by omega⟩)
    have hinv : ∀ v, ofVec (toVec v) = v := fun v ↦ by
      ext i
      · simp [ofVec, toVec, i.isLt]
      · simp only [ofVec, toVec]
        have hnot : ¬ (i.val + k < k) := by omega
        simp [hnot]
    have hdist_eq : ∀ v, pairHammingDist u v =
        (Finset.univ.filter fun j : Fin (2 * k) ↦ toVec u j ≠ toVec v j).card := by
      intro v
      let e1 : Fin k → Fin (2 * k) := fun i ↦ ⟨i.val, by omega⟩
      let e2 : Fin k → Fin (2 * k) := fun i ↦ ⟨i.val + k, by omega⟩
      have hsplit : (Finset.univ.filter fun j : Fin (2 * k) ↦ toVec u j ≠ toVec v j) =
          (Finset.univ.filter fun i : Fin k ↦ u.1 i ≠ v.1 i).image e1 ∪
          (Finset.univ.filter fun i : Fin k ↦ u.2 i ≠ v.2 i).image e2 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hne
          by_cases hj : j.val < k
          · left; refine ⟨⟨j.val, hj⟩, ?_, Fin.ext rfl⟩
            simpa [toVec, hj] using hne
          · right; refine ⟨⟨j.val - k, by omega⟩, ?_, Fin.ext (by dsimp only [e2]; omega)⟩
            simpa [toVec, hj] using hne
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · simpa [e1, toVec, i.isLt] using hi
          · have hnot : ¬ (i.val + k < k) := by omega
            simpa [e2, toVec, hnot] using hi
      have hdisj : Disjoint
          ((Finset.univ.filter fun i : Fin k ↦ u.1 i ≠ v.1 i).image e1)
          ((Finset.univ.filter fun i : Fin k ↦ u.2 i ≠ v.2 i).image e2) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2
        have hv := congrArg Fin.val heq
        simp only [e1, e2] at hv; omega
      have he1_inj : Function.Injective e1 := fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp only [e1] at this; exact this)
      have he2_inj : Function.Injective e2 := fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp only [e2] at this; omega)
      rw [pairHammingDist, hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ he1_inj,
        Finset.card_image_of_injective _ he2_inj]
    have ht_le : t ≤ 2 * k := by
      by_cases hk0 : k = 0
      · simp [t, s, hk0]
      · have hδk : δ * (k : ℝ) ≤ (k : ℝ) := by
          have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hs_le : s ≤ k := Nat.ceil_le.mpr (by exact_mod_cast hδk)
        omega
    -- Every `v` in the ball agrees with `u` outside some `t`-subset `S ∈ univ.powersetCard t`.
    let patch (S : Finset (Fin (2 * k))) (f : Fin (2 * k) → Fin n) :
        (Fin k → Fin n) × (Fin k → Fin n) :=
      ofVec fun j ↦ if j ∈ S then f j else toVec u j
    have hsub : (Finset.univ.filter fun v ↦ pairHammingDist u v ≤ t) ⊆
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun S ↦
          let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
          (Finset.univ : Finset (Fin S.card → Fin n)).image fun g ↦
            ofVec fun j ↦ if hj : j ∈ S then g (eS.symm ⟨j, hj⟩) else toVec u j := by
      intro v hv
      have hdle : (Finset.univ.filter fun j : Fin (2 * k) ↦ toVec u j ≠ toVec v j).card ≤ t := by
        rw [← hdist_eq v]; exact (Finset.mem_filter.mp hv).2
      set D := Finset.univ.filter fun j : Fin (2 * k) ↦ toVec u j ≠ toVec v j
      have hexS : ∃ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t, D ⊆ S := by
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ D)
          (n := t - D.card) (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
              Fintype.card_fin]
            omega)
        refine ⟨D ∪ E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_left⟩
        have hdisj : Disjoint D E := Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
      obtain ⟨S, hS, hDS⟩ := hexS
      refine Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_image.mpr ?_⟩
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      refine ⟨fun idx ↦ toVec v (eS idx).1, Finset.mem_univ _, ?_⟩
      have hvec : (fun j ↦ if hj : j ∈ S then toVec v (eS (eS.symm ⟨j, hj⟩)).1 else toVec u j) =
          toVec v := by
        funext j
        by_cases hj : j ∈ S
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          by_contra hne
          exact hj (hDS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      rw [hvec, hinv v]
    calc
      (Finset.univ.filter fun v ↦ pairHammingDist u v ≤ t).card
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
              ((Finset.univ : Finset (Fin S.card → Fin n)).image _).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t, n ^ t := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hSc : S.card = t := (Finset.mem_powersetCard.mp hS).2
            calc
              ((Finset.univ : Finset (Fin S.card → Fin n)).image _).card
                  ≤ (Finset.univ : Finset (Fin S.card → Fin n)).card := Finset.card_image_le
              _ = n ^ S.card := by simp
              _ = n ^ t := by rw [hSc]
      _ = (2 * k).choose t * n ^ t := by
            simp [Finset.card_powersetCard]
  -- Step 2: greedy construction by induction on `q`.
  set B : ℕ := (2 * k).choose t * n ^ t
  have hB_pos : 0 < B := by
    have ht_le : t ≤ 2 * k := by
      cases k with
      | zero => simp [t, s]
      | succ k' =>
        have hs_le : s ≤ k' + 1 := Nat.ceil_le.mpr (by nlinarith)
        omega
    exact Nat.mul_pos (Nat.choose_pos ht_le) (Nat.pow_pos hn)
  have hq_nat : (q - 1) * B < n ^ (2 * k) := by
    cases q with
    | zero => simp only [Nat.zero_sub, zero_mul]; exact Nat.pow_pos hn
    | succ q' =>
      have hq' : (q' : ℝ) < (n : ℝ) ^ (2 * k) / (B : ℝ) := by
        have h1 : ((q' + 1 : ℕ) : ℝ) < (n : ℝ) ^ (2 * k) / (B : ℝ) + 1 := by
          simpa [B, Nat.cast_mul, Nat.cast_pow] using hq
        push_cast at h1; linarith
      have hmul : (q' : ℝ) * (B : ℝ) < (n : ℝ) ^ (2 * k) :=
        (lt_div_iff₀ (Nat.cast_pos.mpr hB_pos)).mp hq'
      exact_mod_cast hmul
  suffices hbuild : ∀ m ≤ q,
      ∃ P : Finset ((Fin k → Fin n) × (Fin k → Fin n)),
        P.card = m ∧ ∀ u ∈ P, ∀ v ∈ P, u ≠ v → s ≤ pairHammingDist u v from
    hbuild q le_rfl
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, rfl, fun _ h ↦ by simp at h⟩
  | succ m ih =>
    intro hm
    obtain ⟨P, hPcard, hPdist⟩ := ih (Nat.le_of_succ_le hm)
    let covered : Finset ((Fin k → Fin n) × (Fin k → Fin n)) :=
      P.biUnion fun u ↦ Finset.univ.filter fun v ↦ pairHammingDist u v ≤ t
    have hcov_card : covered.card < Fintype.card ((Fin k → Fin n) × (Fin k → Fin n)) := by
      have hcard_tot : Fintype.card ((Fin k → Fin n) × (Fin k → Fin n)) = n ^ (2 * k) := by
        simp [Fintype.card_prod]; ring
      rw [hcard_tot]
      calc
        covered.card ≤ ∑ u ∈ P, (Finset.univ.filter fun v ↦ pairHammingDist u v ≤ t).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ P, B := Finset.sum_le_sum fun u _ ↦ hball u
        _ = m * B := by simp [hPcard]
        _ ≤ (q - 1) * B := Nat.mul_le_mul_right B (by omega)
        _ < n ^ (2 * k) := hq_nat
    have hne : (Finset.univ \ covered).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin n))) ⊆ covered :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨w, hw⟩ := hne
    have hw_not : w ∉ covered := (Finset.mem_sdiff.mp hw).2
    have hw_dist : ∀ u ∈ P, s ≤ pairHammingDist u w := by
      intro u hu
      have hnot : ¬ pairHammingDist u w ≤ t := fun hle ↦
        hw_not (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩⟩)
      omega
    have hw_notP : w ∉ P := fun hwP ↦ by
      have := hw_dist w hwP
      have h0 : pairHammingDist w w = 0 := by simp [pairHammingDist]
      have hspos : s = 0 ∨ 1 ≤ s := by omega
      rcases hspos with hs0 | hs1
      · -- Wait: if `s = 0` (`k = 0`), then `m + 1 ≤ q ≤ 1`, so `m = 0`, contradicting `w ∈ P`!
        have hPempty : P = ∅ := Finset.card_eq_zero.mp (by
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hpos : (0 : ℝ) < δ * (k : ℝ) :=
              mul_pos hδ0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne))
            have : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
            omega
          have hB1 : B = 1 := by simp [B, t, s, hk0]
          rw [hk0, hB1] at hq_nat
          simp at hq_nat
          omega)
        simp [hPempty] at hwP
      · omega
    refine ⟨insert w P, by rw [Finset.card_insert_of_notMem hw_notP, hPcard],
      fun u hu v hv hne ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huP <;>
      rcases Finset.mem_insert.mp hv with rfl | hvP
    · exact absurd rfl hne
    · have hsym : pairHammingDist u v = pairHammingDist v u := by
        simp only [pairHammingDist, ne_comm]
      rw [hsym]; exact hw_dist v hvP
    · exact hw_dist u huP
    · exact hPdist u huP v hvP hne

/-- Numeric bound for Claim 7.10: for `0 < δ ≤ 1/5` and `1 ≤ n`, the Hamming ball of radius
`t = ⌈δ * k⌉ - 1` satisfies `choose (2k) t * n^t ≤ (2 * n^δ)^k`. -/
theorem hamming_ball_bound_le {n k : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 5) :
    ((2 * k).choose (Nat.ceil (δ * k) - 1) : ℝ) * (n : ℝ) ^ (Nat.ceil (δ * k) - 1) ≤
      (2 * (n : ℝ) ^ δ) ^ k := by
  set t : ℕ := Nat.ceil (δ * (k : ℝ)) - 1
  by_cases ht0 : t = 0
  · rw [ht0, Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one]
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ δ := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnp : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ0.le
      linarith
    exact one_le_pow₀ h1
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hk_pos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0; simp [t] at ht0
    have ht_lt : (t : ℝ) < δ * (k : ℝ) := by
      have hceil : (Nat.ceil (δ * (k : ℝ)) : ℝ) < δ * (k : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hδ0.le (Nat.cast_nonneg k))
      have h1 : 1 ≤ Nat.ceil (δ * (k : ℝ)) := by omega
      have ht_cast : (t : ℝ) = (Nat.ceil (δ * (k : ℝ)) : ℝ) - 1 := by
        simp [t, Nat.cast_sub h1]
      linarith
    have hn_pow : (n : ℝ) ^ t ≤ ((n : ℝ) ^ δ) ^ k := by
      rw [← Real.rpow_natCast (n : ℝ) t, ← Real.rpow_natCast ((n : ℝ) ^ δ) k,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ht_lt.le
    have hch : ((2 * k).choose t : ℝ) ≤ (2 : ℝ) ^ k := by
      have ht_le : t ≤ 2 * k := by
        have hs_le : Nat.ceil (δ * (k : ℝ)) ≤ k := Nat.ceil_le.mpr (by nlinarith)
        omega
      have h1 := choose_le_exp_mul_div_pow (n := 2 * k) ht_le
      rw [mul_comm (Real.exp 1)] at h1
      -- Show `t * log (2 k e / t) ≤ k * log 2` via `mul_one_sub_log_mono`.
      have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      have hu_pos : (0 : ℝ) < (t : ℝ) / (2 * (k : ℝ)) := div_pos (by positivity) h2k_pos
      have hv_val : (t : ℝ) / (2 * (k : ℝ)) ≤ 1 / 10 := by
        rw [div_le_iff₀ h2k_pos]
        nlinarith
      have hmono := mul_one_sub_log_mono hu_pos hv_val (by norm_num)
      have hlog_lhs : Real.log (((2 * k : ℕ) : ℝ) * Real.exp 1 / (t : ℝ)) =
          1 - Real.log ((t : ℝ) / (2 * (k : ℝ))) := by
        have hpos1 : (0 : ℝ) < (t : ℝ) := by positivity
        have hrew : ((2 * k : ℕ) : ℝ) * Real.exp 1 / (t : ℝ) =
            Real.exp 1 / ((t : ℝ) / (2 * (k : ℝ))) := by
          push_cast; field_simp [hpos1.ne', h2k_pos.ne']
        rw [hrew, Real.log_div (Real.exp_pos 1).ne' hu_pos.ne', Real.log_exp]
      have hlog_rhs : (1 / 10 : ℝ) * (1 - Real.log (1 / 10)) ≤ (1 / 2) * Real.log 2 := by
        -- Equivalent to `(10 * e) ≤ 2^5 = 32`!
        have h10e : 10 * Real.exp 1 ≤ (2 : ℝ) ^ (5 : ℕ) := by
          have := Real.exp_one_lt_d9
          norm_num at this ⊢; linarith
        have hlog10e : Real.log (10 * Real.exp 1) ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
          Real.log_le_log (by positivity) h10e
        rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow] at hlog10e
        have hinv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
          rw [one_div, Real.log_inv]
        rw [hinv]
        push_cast at hlog10e
        linarith
      have hlog_tot : (t : ℝ) * Real.log (((2 * k : ℕ) : ℝ) * Real.exp 1 / (t : ℝ)) ≤
          (k : ℝ) * Real.log 2 := by
        rw [hlog_lhs]
        have hmul := mul_le_mul_of_nonneg_left (hmono.trans hlog_rhs) h2k_pos.le
        have hsimp_l :
            2 * (k : ℝ) * ((t : ℝ) / (2 * (k : ℝ)) * (1 - Real.log ((t : ℝ) / (2 * (k : ℝ))))) =
            (t : ℝ) * (1 - Real.log ((t : ℝ) / (2 * (k : ℝ)))) := by
          field_simp [h2k_pos.ne']
        have hsimp_r : 2 * (k : ℝ) * ((1 / 2) * Real.log 2) = (k : ℝ) * Real.log 2 := by ring
        linarith
      have hpow_le : (((2 * k : ℕ) : ℝ) * Real.exp 1 / (t : ℝ)) ^ t ≤ (2 : ℝ) ^ k := by
        have hpos_base : (0 : ℝ) < ((2 * k : ℕ) : ℝ) * Real.exp 1 / (t : ℝ) := by positivity
        rw [← Real.exp_log (pow_pos hpos_base t),
          ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) k)]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow, Real.log_pow]
        exact hlog_tot
      exact h1.trans hpow_le
    rw [mul_pow]
    exact mul_le_mul hch hn_pow (by positivity) (by positivity)

/-- **Lemma 7.5 / Lemma 7.9 / Eq. (7.30)** (unified for arbitrary `e ≥ 1`):
for `0 < δ ≤ 1/5`, `n ≥ 3`, `α, k, ℓ`, `1 ≤ e`, and `M = (n^(2 - δ) / 2)^k`,
`SSP_{ℓ, Y, k}(F_{n, α, k, e}) ≥ M * choose (m + ℓ) m - (M^2 / 2) * I`, where `m = 2 * α * n * k`
and `I = if ⌈δ * k⌉ * α * e ≤ ℓ then choose (m + (ℓ - ⌈δ * k⌉ * α * e)) m else 0`. -/
theorem sspComplexity_sspHardPoly_ge_strong [Field K] {n α k ℓ e : ℕ} {δ : ℝ}
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 5) :
    let m := 2 * α * n * k
    let M : ℝ := ((n : ℝ) ^ (2 - δ) / 2) ^ k
    let d_shift := Nat.ceil (δ * (k : ℝ)) * α * e
    let interBound : ℝ := if d_shift ≤ ℓ then ((m + (ℓ - d_shift)).choose m : ℝ) else 0
    M * ((m + ℓ).choose m : ℝ) - (M ^ 2 / 2) * interBound ≤
      (sspComplexity K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) : ℝ) := by
  classical
  intro m M d_shift interBound
  -- Step 1: exact `k`-th order `y`-derivatives `∂_{a, b} F = monomial (zExp (a, b)) 1`.
  let zExp : (Fin k → Fin n) × (Fin k → Fin n) → (SSPVar n α k →₀ ℕ) :=
    fun p ↦ ∑ i : Fin k, ∑ c : Fin α,
      (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, p.1 i)) e +
       Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, p.2 i)) e)
  have hzExp_apply : ∀ (p : (Fin k → Fin n) × (Fin k → Fin n)) (i : Fin k)
      (q : Fin (2 * α)) (d : Fin n),
      zExp p (Sum.inr (i, q, d)) =
        if q.val < α then (if d = p.1 i then e else 0)
        else (if d = p.2 i then e else 0) := by
    intro p i q d
    change Finsupp.applyAddHom (Sum.inr (i, q, d)) (∑ j : Fin k, ∑ c : Fin α, _) = _
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_sum]
      by_cases hq : q.val < α
      · rw [ite_eq_left hq, Finset.sum_eq_single ⟨q.val, hq⟩]
        · simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
            Sum.inr.injEq, Prod.mk.injEq]
          have hq2 : (⟨q.val + α, by omega⟩ : Fin (2 * α)) ≠ q := fun h ↦ by
            have := congrArg Fin.val h; simp only at this; omega
          simp [hq2, eq_comm]
        · intro c _ hc
          simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
            Sum.inr.injEq, Prod.mk.injEq]
          have h1 : (⟨c.val, by omega⟩ : Fin (2 * α)) ≠ q := fun h ↦
            hc (Fin.ext (by have := congrArg Fin.val h; simp only at this ⊢; exact this))
          have h2 : (⟨c.val + α, by omega⟩ : Fin (2 * α)) ≠ q := fun h ↦ by
            have := congrArg Fin.val h; simp only at this; omega
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hq, Finset.sum_eq_single ⟨q.val - α, by omega⟩]
        · simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
            Sum.inr.injEq, Prod.mk.injEq]
          have hq1 : (⟨q.val - α, by omega⟩ : Fin (2 * α)) ≠ q := fun h ↦ by
            have := congrArg Fin.val h; simp only at this; omega
          have hq2 : (⟨q.val - α + α, by omega⟩ : Fin (2 * α)) = q :=
            Fin.ext (by simp only; omega)
          simp [hq1, hq2, eq_comm]
        · intro c _ hc
          simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
            Sum.inr.injEq, Prod.mk.injEq]
          have h1 : (⟨c.val, by omega⟩ : Fin (2 * α)) ≠ q := fun h ↦ by
            have := congrArg Fin.val h; simp only at this; omega
          have h2 : (⟨c.val + α, by omega⟩ : Fin (2 * α)) ≠ q := fun h ↦
            hc (Fin.ext (by have := congrArg Fin.val h; simp only at this ⊢; omega))
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hji
      rw [map_sum]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hderiv : ∀ p : (Fin k → Fin n) × (Fin k → Fin n),
      zeroOut K (sspY n α k)
        (iteratedPDeriv (fun i : Fin k ↦ (Sum.inl (i, p.1 i, p.2 i) : SSPVar n α k))
          (sspHardPoly K n α k e)) = monomial (zExp p) 1 := by
    intro p
    have hpderiv_fac : ∀ (i j : Fin k) (a b : Fin n),
        pderiv (Sum.inl (i, a, b) : SSPVar n α k) (sspHardFactor K n α k e j) =
          if j = i then
            ∏ c : Fin α,
              X (Sum.inr (i, ⟨c.val, by omega⟩, a)) ^ e *
              X (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) ^ e
          else 0 := by
      intro i j a b
      rw [sspHardFactor_eq, map_sum]
      simp_rw [map_sum]
      have hterm : ∀ a' b' : Fin n,
          pderiv (Sum.inl (i, a, b) : SSPVar n α k)
            (X (Sum.inl (j, a', b')) *
              ∏ c : Fin α,
                X (Sum.inr (j, ⟨c.val, by omega⟩, a')) ^ e *
                X (Sum.inr (j, ⟨c.val + α, by omega⟩, b')) ^ e :
              MvPolynomial (SSPVar n α k) K) =
          if j = i ∧ a' = a ∧ b' = b then
            ∏ c : Fin α,
              X (Sum.inr (i, ⟨c.val, by omega⟩, a)) ^ e *
              X (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) ^ e
          else 0 := by
        intro a' b'
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
        have hprod_z : pderiv (Sum.inl (i, a, b) : SSPVar n α k)
            (∏ c : Fin α,
              (X (Sum.inr (j, ⟨c.val, by omega⟩, a')) : MvPolynomial (SSPVar n α k) K) ^ e *
              X (Sum.inr (j, ⟨c.val + α, by omega⟩, b')) ^ e) = 0 := by
          rw [pderiv_finset_prod]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rw [Derivation.leibniz, pderiv_pow, pderiv_pow, pderiv_X, pderiv_X]
          simp
        rw [hprod_z, mul_zero, zero_add, Pi.single_apply]
        simp only [Sum.inl.injEq, Prod.mk.injEq]
        split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · simp
      simp_rw [hterm]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hji]
        exact Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [hji]
    rw [sspHardPoly_eq, iteratedPDeriv_prod_disjoint]
    · have hprod_eq : (∏ i : Fin k, pderiv (Sum.inl (i, p.1 i, p.2 i))
          (sspHardFactor K n α k e i)) = monomial (zExp p) 1 := by
        have hstep : ∀ s : Finset (Fin k),
            (∏ i ∈ s, pderiv (Sum.inl (i, p.1 i, p.2 i)) (sspHardFactor K n α k e i)) =
              monomial (∑ i ∈ s, ∑ c : Fin α,
                (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, p.1 i) : SSPVar n α k) e +
                 Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, p.2 i)) e)) 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ihs =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ihs, hpderiv_fac, ite_eq_left rfl]
            have hinner : ∀ t : Finset (Fin α),
                (∏ c ∈ t,
                  (X (Sum.inr (i, ⟨c.val, by omega⟩, p.1 i)) : MvPolynomial (SSPVar n α k) K) ^ e *
                  X (Sum.inr (i, ⟨c.val + α, by omega⟩, p.2 i)) ^ e) =
                monomial (∑ c ∈ t,
                  (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, p.1 i) : SSPVar n α k) e +
                   Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, p.2 i)) e)) 1 := by
              intro t
              induction t using Finset.induction_on with
              | empty => simp
              | insert c t hc iht =>
                rw [Finset.prod_insert hc, Finset.sum_insert hc, iht,
                  MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
                  MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
                  one_mul, one_mul]
            rw [hinner Finset.univ, MvPolynomial.monomial_mul_monomial, one_mul]
        exact hstep Finset.univ
      rw [hprod_eq, zeroOut_monomial_of_disjoint]
      intro v hv
      have hne0 := Finsupp.mem_support_iff.mp hv
      cases v with
      | inl w =>
        exfalso; apply hne0
        change Finsupp.applyAddHom (Sum.inl w) (∑ i : Fin k, ∑ c : Fin α, _) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [map_sum]; exact Finset.sum_eq_zero fun c _ ↦ by simp
      | inr w => exact notMem_sspY_inr n α k w
    · intro i j hij
      rw [hpderiv_fac, ite_eq_right hij]
  -- Step 2: for any packing `P` of size `q` with pairwise Hamming distance `≥ ⌈δ * k⌉`,
  -- Bonferroni inclusion-exclusion bounds `sspComplexity` from below!
  have hbonf : ∀ (P : Finset ((Fin k → Fin n) × (Fin k → Fin n))),
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Nat.ceil (δ * (k : ℝ)) ≤ pairHammingDist u v) →
      (P.card : ℝ) * ((m + ℓ).choose m : ℝ) -
        ((P.card : ℝ) * ((P.card : ℝ) - 1) / 2) * interBound ≤
        (sspComplexity K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) : ℝ) := by
    intro P hPdist
    -- Shifted exponent set for each `p ∈ P`: `Sh p = (expVectorsLe Z ℓ).image (· + zExp p)`.
    let Sh : (Fin k → Fin n) × (Fin k → Fin n) → Finset (SSPVar n α k →₀ ℕ) :=
      fun p ↦ (expVectorsLe (sspZ n α k) ℓ).image fun u ↦ u + zExp p
    have hSh_card : ∀ p, (Sh p).card = (m + ℓ).choose m := fun p ↦ by
      rw [Finset.card_image_of_injective _ (add_left_injective (zExp p)), card_expVectorsLe,
        card_sspZ]
    have hSh_sub : ∀ μ ∈ P.biUnion Sh,
        (monomial μ 1 : MvPolynomial (SSPVar n α k) K) ∈
          sspSpace K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) := by
      intro μ hμ
      obtain ⟨p, _, hμp⟩ := Finset.mem_biUnion.mp hμ
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hμp
      rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, ← hderiv p]
      exact Submodule.subset_span
        ⟨u, fun i ↦ ⟨Sum.inl (i, p.1 i, p.2 i), mem_sspY_inl n α k _⟩, hu, rfl⟩
    have hdim_ge : (P.biUnion Sh).card ≤
        sspComplexity K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) := by
      let U : Submodule K (MvPolynomial (SSPVar n α k) K) :=
        Submodule.span K (Set.range fun μ : (P.biUnion Sh) ↦ (monomial μ.1 1 : MvPolynomial _ K))
      have hU_le : U ≤ sspSpace K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨μ, hμ⟩, rfl⟩
        exact hSh_sub μ hμ
      have hli : LinearIndependent K
          (fun μ : (P.biUnion Sh) ↦ (monomial μ.1 1 : MvPolynomial _ K)) :=
        linearIndependent_monomial_one (fun μ : (P.biUnion Sh) ↦ μ.1) Subtype.val_injective
      have : Module.Finite K (sspSpace K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e)) :=
        sspSpace_finite _ _ _ _ _
      calc
        (P.biUnion Sh).card = Fintype.card (P.biUnion Sh) := (Fintype.card_coe _).symm
        _ = Module.finrank K U := (finrank_span_eq_card hli).symm
        _ ≤ sspComplexity K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) :=
          Submodule.finrank_mono hU_le
    -- Pairwise intersection bound: Eq. (7.43).
    have hinter : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ((Sh p₁ ∩ Sh p₂).card : ℝ) ≤ interBound := by
      intro p₁ hp₁ p₂ hp₂ hne
      have hdist := hPdist p₁ hp₁ p₂ hp₂ hne
      -- Build the forced `z`-exponent difference `diffExp = (zExp p₂ - zExp p₁)`.
      let diffExp : SSPVar n α k →₀ ℕ := zExp p₂ - zExp p₁
      have hdiff_supp : ∀ v ∈ diffExp.support, v ∈ sspZ n α k := by
        intro v hv
        have hne0 := Finsupp.mem_support_iff.mp hv
        have hpos : 0 < zExp p₂ v := by
          simp only [diffExp, Finsupp.tsub_apply] at hne0; omega
        cases v with
        | inl w =>
          exfalso
          have h0 : zExp p₂ (Sum.inl w) = 0 := by
            change Finsupp.applyAddHom (Sum.inl w) (∑ i : Fin k, ∑ c : Fin α, _) = 0
            rw [map_sum]
            exact Finset.sum_eq_zero fun i _ ↦ by
              rw [map_sum]; exact Finset.sum_eq_zero fun c _ ↦ by simp
          omega
        | inr w => exact mem_sspZ_inr n α k w
      have hdiff_sum : d_shift ≤ diffExp.sum (fun _ v ↦ v) := by
        -- Count coordinates `(i, c, p₂.1 i)` where `p₁.1 i ≠ p₂.1 i`
        -- and `(i, c+α, p₂.2 i)` where `p₁.2 i ≠ p₂.2 i`.
        let S1 : Finset (SSPVar n α k) :=
          ((Finset.univ.filter fun i : Fin k ↦ p₁.1 i ≠ p₂.1 i) ×ˢ
              (Finset.univ : Finset (Fin α))).image
            fun x ↦ Sum.inr (x.1, ⟨x.2.val, by omega⟩, p₂.1 x.1)
        let S2 : Finset (SSPVar n α k) :=
          ((Finset.univ.filter fun i : Fin k ↦ p₁.2 i ≠ p₂.2 i) ×ˢ
              (Finset.univ : Finset (Fin α))).image
            fun x ↦ Sum.inr (x.1, ⟨x.2.val + α, by omega⟩, p₂.2 x.1)
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          obtain ⟨⟨i₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨i₂, c₂⟩, _, heq⟩ := Finset.mem_image.mp h2
          simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          omega
        have hval1 : ∀ v ∈ S1, diffExp v = e := by
          intro v hv
          obtain ⟨⟨i, c⟩, hic, rfl⟩ := Finset.mem_image.mp hv
          have hne_i : p₁.1 i ≠ p₂.1 i := (Finset.mem_filter.mp (Finset.mem_product.mp hic).1).2
          simp only [diffExp, Finsupp.tsub_apply, hzExp_apply, c.isLt, ↓reduceIte,
            Ne.symm hne_i, Nat.sub_zero]
        have hval2 : ∀ v ∈ S2, diffExp v = e := by
          intro v hv
          obtain ⟨⟨i, c⟩, hic, rfl⟩ := Finset.mem_image.mp hv
          have hne_i : p₁.2 i ≠ p₂.2 i := (Finset.mem_filter.mp (Finset.mem_product.mp hic).1).2
          have hnot : ¬ (c.val + α < α) := by omega
          simp only [diffExp, Finsupp.tsub_apply, hzExp_apply, hnot, ↓reduceIte,
            Ne.symm hne_i, Nat.sub_zero]
        have hS1_card :
            S1.card = (Finset.univ.filter fun i : Fin k ↦ p₁.1 i ≠ p₂.1 i).card * α := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_product]
          · intro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h
            exact Prod.ext (Fin.ext h.1) (Fin.ext h.2.1)
        have hS2_card :
            S2.card = (Finset.univ.filter fun i : Fin k ↦ p₁.2 i ≠ p₂.2 i).card * α := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_product]
          · intro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
            dsimp only at h
            simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            have hv : c₁.val + α = c₂.val + α := congrArg Fin.val h.2.1
            exact Prod.ext h.1 (Fin.ext (Nat.add_right_cancel hv))
        have hle_sum : ∑ v ∈ S1 ∪ S2, diffExp v ≤ diffExp.sum (fun _ v ↦ v) := by
          rw [Finsupp.sum]
          have hsub : (S1 ∪ S2).filter (fun v ↦ diffExp v ≠ 0) ⊆ diffExp.support := fun v hv ↦
            Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hv).2
          calc
            ∑ v ∈ S1 ∪ S2, diffExp v =
                ∑ v ∈ (S1 ∪ S2).filter (fun v ↦ diffExp v ≠ 0), diffExp v := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases h0 : diffExp v = 0 <;> simp [h0]
            _ ≤ ∑ v ∈ diffExp.support, diffExp v := Finset.sum_le_sum_of_subset hsub
        have heq_sum : ∑ v ∈ S1 ∪ S2, diffExp v = pairHammingDist p₁ p₂ * α * e := by
          rw [Finset.sum_union hdisj,
            Finset.sum_congr rfl hval1, Finset.sum_congr rfl hval2,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hS1_card, hS2_card,
            pairHammingDist]
          ring
        calc
          d_shift = Nat.ceil (δ * (k : ℝ)) * α * e := rfl
          _ ≤ pairHammingDist p₁ p₂ * α * e :=
            Nat.mul_le_mul_right e (Nat.mul_le_mul_right α hdist)
          _ = ∑ v ∈ S1 ∪ S2, diffExp v := heq_sum.symm
          _ ≤ diffExp.sum (fun _ v ↦ v) := hle_sum
      -- Any `μ ∈ Sh p₁ ∩ Sh p₂` has `μ = u₁ + zExp p₁ = u₂ + zExp p₂`, so `diffExp ≤ u₁`!
      by_cases hle : d_shift ≤ ℓ
      · simp only [interBound, hle, ↓reduceIte]
        have hsub : Sh p₁ ∩ Sh p₂ ⊆
            (expVectorsLe (sspZ n α k) (ℓ - d_shift)).image fun w ↦ w + diffExp + zExp p₁ := by
          intro μ hμ
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hμ).1
          obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hμ).2
          have hle_u1 : diffExp ≤ u₁ := fun v ↦ by
            have hv := congrArg (fun f : SSPVar n α k →₀ ℕ ↦ f v) heq
            simp only [Finsupp.add_apply] at hv
            simp only [diffExp, Finsupp.tsub_apply]
            omega
          let w : SSPVar n α k →₀ ℕ := u₁ - diffExp
          have hw_add : w + diffExp = u₁ := tsub_add_cancel_of_le hle_u1
          refine Finset.mem_image.mpr ⟨w, ?_, by rw [hw_add]⟩
          rw [mem_expVectorsLe_iff] at hu₁ ⊢
          refine ⟨fun v hv ↦ hu₁.1 v ?_, ?_⟩
          · simp only [w, Finsupp.tsub_apply] at hv
            omega
          · have hsum_add :
                w.sum (fun _ v ↦ v) + diffExp.sum (fun _ v ↦ v) = u₁.sum (fun _ v ↦ v) := by
              rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hw_add]
            omega
        have hcard_le : (Sh p₁ ∩ Sh p₂).card ≤ (m + (ℓ - d_shift)).choose m := by
          calc
            (Sh p₁ ∩ Sh p₂).card
                ≤ ((expVectorsLe (sspZ n α k) (ℓ - d_shift)).image _).card :=
                  Finset.card_le_card hsub
            _ ≤ (expVectorsLe (sspZ n α k) (ℓ - d_shift)).card := Finset.card_image_le
            _ = (m + (ℓ - d_shift)).choose m := by rw [card_expVectorsLe, card_sspZ]
        exact_mod_cast hcard_le
      · simp only [interBound, hle, ↓reduceIte]
        have hemp : Sh p₁ ∩ Sh p₂ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro μ hμ
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hμ).1
          obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hμ).2
          have hle_u1 : diffExp ≤ u₁ := fun v ↦ by
            have hv := congrArg (fun f : SSPVar n α k →₀ ℕ ↦ f v) heq
            simp only [Finsupp.add_apply] at hv
            simp only [diffExp, Finsupp.tsub_apply]
            omega
          have hsum_le : diffExp.sum (fun _ v ↦ v) ≤ u₁.sum (fun _ v ↦ v) := by
            have h1 := tsub_add_cancel_of_le hle_u1
            have h2 : (u₁ - diffExp).sum (fun _ v ↦ v) + diffExp.sum (fun _ v ↦ v) =
                u₁.sum (fun _ v ↦ v) := by
              rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1]
            omega
          have hu1_le := (mem_expVectorsLe_iff.mp hu₁).2
          omega
        simp [hemp]
    -- Standard Bonferroni inequality for finite union `|⋃_{p ∈ P} Sh p|`.
    have hbonf_nat : ∀ (Q : Finset ((Fin k → Fin n) × (Fin k → Fin n))),
        Q ⊆ P →
        (Q.card : ℝ) * ((m + ℓ).choose m : ℝ) -
          ((Q.card : ℝ) * ((Q.card : ℝ) - 1) / 2) * interBound ≤ ((Q.biUnion Sh).card : ℝ) := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => intro _; simp
      | insert a Q ha ih =>
        intro hsub
        have hQsub : Q ⊆ P := (Finset.subset_insert a Q).trans hsub
        have haP : a ∈ P := hsub (Finset.mem_insert_self a Q)
        have hih := ih hQsub
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
        have hunion : ((Sh a ∪ Q.biUnion Sh).card : ℝ) + ((Sh a ∩ Q.biUnion Sh).card : ℝ) =
            ((Sh a).card : ℝ) + ((Q.biUnion Sh).card : ℝ) := by
          exact_mod_cast Finset.card_union_add_card_inter (Sh a) (Q.biUnion Sh)
        have hinter_Q : ((Sh a ∩ Q.biUnion Sh).card : ℝ) ≤ (Q.card : ℝ) * interBound := by
          have hdist : Sh a ∩ Q.biUnion Sh = Q.biUnion fun b ↦ Sh a ∩ Sh b := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_biUnion]
            exact ⟨fun ⟨h1, b, hb, h2⟩ ↦ ⟨b, hb, h1, h2⟩,
              fun ⟨b, hb, h1, h2⟩ ↦ ⟨h1, b, hb, h2⟩⟩
          rw [hdist]
          have hle : ((Q.biUnion fun b ↦ Sh a ∩ Sh b).card : ℝ) ≤
              ∑ b ∈ Q, ((Sh a ∩ Sh b).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          refine hle.trans ?_
          calc
            ∑ b ∈ Q, ((Sh a ∩ Sh b).card : ℝ) ≤ ∑ _b ∈ Q, interBound :=
              Finset.sum_le_sum fun b hb ↦ hinter a haP b (hQsub hb) (fun h ↦ ha (h ▸ hb))
            _ = (Q.card : ℝ) * interBound := by simp
        rw [hSh_card a] at hunion
        push_cast
        linarith
    exact (hbonf_nat P (Finset.Subset.refl P)).trans (Nat.cast_le.mpr hdim_ge)
  -- Step 3: choose `q = ⌈M⌉` or `q = ⌊M⌋` to beat `M * A - M^2 / 2 * interBound` exactly!
  set A : ℝ := ((m + ℓ).choose m : ℝ)
  have hM_ge_one : 1 ≤ M := by
    have hbase : (1 : ℝ) ≤ (n : ℝ) ^ (2 - δ) / 2 := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (2 : ℝ) ≤ (n : ℝ) ^ (2 - δ) := by
        calc
          (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := by norm_num
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
          _ ≤ (n : ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    exact one_le_pow₀ hbase
  have hM_le_ratio : M ≤ (n : ℝ) ^ (2 * k) /
      (((2 * k).choose (Nat.ceil (δ * k) - 1) : ℝ) * (n : ℝ) ^ (Nat.ceil (δ * k) - 1)) := by
    have hball := hamming_ball_bound_le (n := n) (k := k) (by omega) hδ0 hδ
    have hball_pos : (0 : ℝ) <
        ((2 * k).choose (Nat.ceil (δ * k) - 1) : ℝ) * (n : ℝ) ^ (Nat.ceil (δ * k) - 1) := by
      have ht_le : Nat.ceil (δ * (k : ℝ)) - 1 ≤ 2 * k := by
        cases k with
        | zero => simp
        | succ k' =>
          have hs_le : Nat.ceil (δ * ((k' + 1 : ℕ) : ℝ)) ≤ k' + 1 := Nat.ceil_le.mpr (by nlinarith)
          omega
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ht_le)) (by positivity)
    rw [le_div_iff₀ hball_pos]
    calc
      M * (((2 * k).choose (Nat.ceil (δ * k) - 1) : ℝ) * (n : ℝ) ^ (Nat.ceil (δ * k) - 1))
          ≤ M * (2 * (n : ℝ) ^ δ) ^ k := mul_le_mul_of_nonneg_left hball (by positivity)
      _ = ((n : ℝ) ^ (2 - δ) / 2 * (2 * (n : ℝ) ^ δ)) ^ k := by rw [← mul_pow]
      _ = ((n : ℝ) ^ (2 : ℝ)) ^ k := by
          congr 1
          have h1 : (n : ℝ) ^ (2 - δ) / 2 * (2 * (n : ℝ) ^ δ) =
              (n : ℝ) ^ (2 - δ) * (n : ℝ) ^ δ := by
            ring
          rw [h1, ← Real.rpow_add (by positivity)]
          congr 1; ring
      _ = (n : ℝ) ^ (2 * k) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 : ℝ)) k, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (n : ℝ) (2 * k)]
          congr 1; push_cast; ring
  by_cases hcase1 : M * interBound ≤ A
  · -- Take `q = ⌈M⌉`: `M ≤ q < M + 1`.
    set q : ℕ := Nat.ceil M
    have hMq : M ≤ (q : ℝ) := Nat.le_ceil M
    have hqM : (q : ℝ) < M + 1 := Nat.ceil_lt_add_one (by positivity)
    obtain ⟨P, hPcard, hPdist⟩ := exists_hamming_packing (n := n) (k := k) (by omega) hδ0 hδ
      (hq := lt_of_lt_of_le hqM (by linarith))
    have hb := hbonf P hPdist
    rw [hPcard] at hb
    refine le_trans ?_ hb
    have hθ_nonneg : 0 ≤ (q : ℝ) - M := sub_nonneg.mpr hMq
    have hθ_le : (q : ℝ) - M ≤ 1 := by linarith
    have hinter_nn : 0 ≤ interBound := by
      simp only [interBound]; split_ifs <;> positivity
    nlinarith [mul_nonneg hθ_nonneg (sub_nonneg.mpr hcase1),
      mul_nonneg (mul_nonneg hθ_nonneg (sub_nonneg.mpr hθ_le)) hinter_nn,
      mul_nonneg (by positivity : (0 : ℝ) ≤ M) hinter_nn]
  · push Not at hcase1
    by_cases hcase2 : M * interBound ≤ 2 * A
    · -- Take `q = ⌊M⌋`: `1 ≤ q ≤ M < q + 1`.
      set q : ℕ := Nat.floor M
      have hqM : (q : ℝ) ≤ M := Nat.floor_le (by positivity)
      have hMq : M < (q : ℝ) + 1 := Nat.lt_floor_add_one M
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hM_ge_one).ne')
      obtain ⟨P, hPcard, hPdist⟩ := exists_hamming_packing (n := n) (k := k) (by omega) hδ0 hδ
        (hq := lt_of_le_of_lt hqM (by linarith))
      have hb := hbonf P hPdist
      rw [hPcard] at hb
      refine le_trans ?_ hb
      have hφ_nn : 0 ≤ M - (q : ℝ) := sub_nonneg.mpr hqM
      have hφ_le : M - (q : ℝ) ≤ 1 := by linarith
      have hinter_nn : 0 ≤ interBound := by
        simp only [interBound]; split_ifs <;> positivity
      have hq_sub : 0 ≤ (q : ℝ) - (M - (q : ℝ)) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hφ_nn (sub_nonneg.mpr hcase1.le),
        mul_nonneg hq_sub hinter_nn]
    · -- `2 * A < M * interBound`: LHS is negative while RHS `≥ 0`.
      push Not at hcase2
      have hneg : M * A - M ^ 2 / 2 * interBound ≤ 0 := by nlinarith
      exact hneg.trans (Nat.cast_nonneg _)

/-- **Lemma 7.5 / Lemma 7.9 / Eq. (7.30)** (verbatim form matching Eq. (7.15) & Eq. (7.30)). -/
theorem sspComplexity_sspHardPoly_ge [Field K] {n α k ℓ e : ℕ} {δ : ℝ}
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 5) :
    let m := 2 * α * n * k
    let M : ℝ := ((n : ℝ) ^ (2 - δ) / 2) ^ k
    let d_shift := Nat.ceil (δ * (k : ℝ)) * α * e
    M * ((m + ℓ).choose m : ℝ) - (M ^ 2 / 2) * ((m + ℓ - d_shift).choose m : ℝ) ≤
      (sspComplexity K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) : ℝ) := by
  intro m M d_shift
  have hstrong := sspComplexity_sspHardPoly_ge_strong (K := K) (α := α) (k := k) (ℓ := ℓ) (e := e)
    hn hδ0 hδ
  refine le_trans ?_ hstrong
  have hle : (if d_shift ≤ ℓ then ((m + (ℓ - d_shift)).choose m : ℝ) else 0) ≤
      ((m + ℓ - d_shift).choose m : ℝ) := by
    split_ifs with h
    · have heq : m + (ℓ - d_shift) = m + ℓ - d_shift := by omega
      rw [heq]
    · positivity
  have hM2 : 0 ≤ M ^ 2 / 2 := by positivity
  nlinarith

end SSPPacking

/-! ### Claim 7.7, Theorem 7.6, Theorem 7.8, and Theorem 1.9 -/

section MainBounds7

variable {K : Type*}

/-- Binomial ratio downward bound: for `d ≤ ℓ`,
`choose (m + (ℓ - d)) m / choose (m + ℓ) m ≤ (ℓ / (m + ℓ)) ^ d`. -/
private theorem choose_sub_div_choose_le (m : ℕ) :
    ∀ {ℓ d : ℕ}, d ≤ ℓ →
      ((m + (ℓ - d)).choose m : ℝ) / ((m + ℓ).choose m : ℝ) ≤
        ((ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ))) ^ d := by
  intro ℓ d
  induction d with
  | zero => intro _; simp only [Nat.sub_zero, pow_zero]; exact div_self_le_one _
  | succ d ih =>
    intro hle
    have hpos_den : (0 : ℝ) < ((m + ℓ).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m ℓ))
    have hpos_mid : (0 : ℝ) < ((m + (ℓ - d)).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m _))
    set a : ℕ := ℓ - (d + 1)
    have ha1 : ℓ - d = a + 1 := by omega
    have hstep_nat : (m + a).choose m * (m + a + 1) = (m + (a + 1)).choose m * (a + 1) := by
      have h1 := Nat.choose_mul_succ_eq (m + a) m
      -- `choose (m + a) m * (m + a + 1) = choose (m + a + 1) (m + 1) * (m + 1)` isn't the one;
      -- use `Nat.succ_mul_choose_eq` on symmetric index `a`:
      have hsym1 : (m + a).choose m = (m + a).choose a := by
        rw [Nat.choose_symm_add]
      have hsym2 : (m + (a + 1)).choose m = (m + a + 1).choose (a + 1) := by
        rw [show m + (a + 1) = m + a + 1 by omega, ← Nat.choose_symm (by omega)]
        congr 1; omega
      rw [hsym1, hsym2]
      have h2 := Nat.add_one_mul_choose_eq (m + a) a
      linarith
    have hstep : ((m + a).choose m : ℝ) / ((m + (a + 1)).choose m : ℝ) ≤
        (ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ)) := by
      have ha1_pos : (0 : ℝ) < ((m : ℝ) + (a : ℝ) + 1) := by positivity
      have hch_pos : (0 : ℝ) < ((m + (a + 1)).choose m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m _))
      have heq : ((m + a).choose m : ℝ) / ((m + (a + 1)).choose m : ℝ) =
          ((a : ℝ) + 1) / ((m : ℝ) + (a : ℝ) + 1) := by
        rw [div_eq_div_iff hch_pos.ne' ha1_pos.ne']
        rw [mul_comm ((m + (a + 1)).choose m)] at hstep_nat
        exact_mod_cast hstep_nat
      have hl_pos : (0 : ℝ) < (m : ℝ) + (ℓ : ℝ) := by
        have : 0 < ℓ := by omega
        positivity
      rw [heq, div_le_div_iff₀ ha1_pos hl_pos]
      have hal : (a : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ ℓ)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hih := ih (Nat.le_of_succ_le hle)
    rw [ha1] at hih
    calc
      ((m + a).choose m : ℝ) / ((m + ℓ).choose m : ℝ)
          = (((m + a).choose m : ℝ) / ((m + (a + 1)).choose m : ℝ)) *
              (((m + (a + 1)).choose m : ℝ) / ((m + ℓ).choose m : ℝ)) := by
            field_simp [hpos_den.ne', (show ((m + (a + 1)).choose m : ℝ) ≠ 0 by
              exact_mod_cast (Nat.choose_pos (Nat.le_add_right m _)).ne')]
      _ ≤ ((ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ))) * ((ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ))) ^ d :=
            mul_le_mul hstep hih (by positivity) (by positivity)
      _ = ((ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ))) ^ (d + 1) := by rw [pow_succ']

/-- Binomial ratio upward bound: for any `D`,
`choose (m + ℓ + D) m / choose (m + ℓ) m ≤ Real.exp ((m : ℝ) / ((ℓ : ℝ) + 1) * D)`. -/
private theorem choose_add_div_choose_le (m ℓ : ℕ) :
    ∀ D : ℕ,
      ((m + ℓ + D).choose m : ℝ) / ((m + ℓ).choose m : ℝ) ≤
        Real.exp ((m : ℝ) / ((ℓ : ℝ) + 1) * (D : ℝ)) := by
  intro D
  induction D with
  | zero => simp only [add_zero, Nat.cast_zero, mul_zero, Real.exp_zero]; exact div_self_le_one _
  | succ D ih =>
    have hch_pos : (0 : ℝ) < ((m + ℓ + D).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch0_pos : (0 : ℝ) < ((m + ℓ).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hstep_nat : (m + ℓ + D + 1).choose m * (ℓ + D + 1) =
        (m + ℓ + D).choose m * (m + ℓ + D + 1) := by
      have hsym1 : (m + ℓ + D).choose m = (m + ℓ + D).choose (ℓ + D) := by
        rw [← Nat.choose_symm (by omega)]; congr 1; omega
      have hsym2 : (m + ℓ + D + 1).choose m = (m + ℓ + D + 1).choose (ℓ + D + 1) := by
        rw [← Nat.choose_symm (by omega)]; congr 1; omega
      rw [hsym1, hsym2]
      have h2 := Nat.add_one_mul_choose_eq (m + ℓ + D) (ℓ + D)
      linarith
    have hstep : ((m + ℓ + D + 1).choose m : ℝ) / ((m + ℓ + D).choose m : ℝ) ≤
        Real.exp ((m : ℝ) / ((ℓ : ℝ) + 1)) := by
      have hden : (0 : ℝ) < ((ℓ : ℝ) + (D : ℝ) + 1) := by positivity
      have heq : ((m + ℓ + D + 1).choose m : ℝ) / ((m + ℓ + D).choose m : ℝ) =
          1 + (m : ℝ) / ((ℓ : ℝ) + (D : ℝ) + 1) := by
        rw [div_eq_iff hch_pos.ne']
        have hr : ((m + ℓ + D + 1).choose m : ℝ) * ((ℓ : ℝ) + (D : ℝ) + 1) =
            ((m + ℓ + D).choose m : ℝ) * ((m : ℝ) + (ℓ : ℝ) + (D : ℝ) + 1) := by
          exact_mod_cast hstep_nat
        have h1 : (1 + (m : ℝ) / ((ℓ : ℝ) + (D : ℝ) + 1)) * ((ℓ : ℝ) + (D : ℝ) + 1) =
            (m : ℝ) + (ℓ : ℝ) + (D : ℝ) + 1 := by field_simp [hden.ne']; ring
        nlinarith
      rw [heq]
      have hle : 1 + (m : ℝ) / ((ℓ : ℝ) + (D : ℝ) + 1) ≤ 1 + (m : ℝ) / ((ℓ : ℝ) + 1) := by
        gcongr
        linarith
      exact hle.trans (by linarith [Real.add_one_le_exp ((m : ℝ) / ((ℓ : ℝ) + 1))])
    calc
      ((m + ℓ + (D + 1)).choose m : ℝ) / ((m + ℓ).choose m : ℝ)
          = (((m + ℓ + D + 1).choose m : ℝ) / ((m + ℓ + D).choose m : ℝ)) *
              (((m + ℓ + D).choose m : ℝ) / ((m + ℓ).choose m : ℝ)) := by
            rw [show m + ℓ + (D + 1) = m + ℓ + D + 1 by omega]
            field_simp [hch_pos.ne', hch0_pos.ne']
      _ ≤ Real.exp ((m : ℝ) / ((ℓ : ℝ) + 1)) * Real.exp ((m : ℝ) / ((ℓ : ℝ) + 1) * (D : ℝ)) :=
            mul_le_mul hstep ih (by positivity) (by positivity)
      _ = Real.exp ((m : ℝ) / ((ℓ : ℝ) + 1) * ((D + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Claim 7.7** (generalized for arbitrary `e ≥ 1` and parameters `ε, δ, β` satisfying
`α * e = r * τ / (2 * ε)`, `2 - δ - δ * β / 4 ≤ 0`, and `m ≤ ℓ ≤ m * r * τ / (ε * β * ln n)`):
the second term in Lemma 7.5 is at most half the first term. -/
theorem claim_7_7 {n α k ℓ e r τ : ℕ} {ε δ β : ℝ}
    (hn : 3 ≤ n) (hα : 1 ≤ α) (hε : 0 < ε) (hδ0 : 0 < δ) (hβ0 : 0 < β)
    (hβ : 2 - δ - δ * β / 4 ≤ 0)
    (hαe : (α : ℝ) * (e : ℝ) = (r : ℝ) * (τ : ℝ) / (2 * ε))
    (hm_le_l : 2 * α * n * k ≤ ℓ)
    (hl_le : (ℓ : ℝ) ≤ ((2 * α * n * k : ℕ) : ℝ) * (r : ℝ) * (τ : ℝ) / (ε * β * Real.log n)) :
    let m := 2 * α * n * k
    let M : ℝ := ((n : ℝ) ^ (2 - δ) / 2) ^ k
    let d_shift := Nat.ceil (δ * (k : ℝ)) * α * e
    let interBound : ℝ := if d_shift ≤ ℓ then ((m + (ℓ - d_shift)).choose m : ℝ) else 0
    (1 / 2 : ℝ) * M * ((m + ℓ).choose m : ℝ) ≤
      M * ((m + ℓ).choose m : ℝ) - (M ^ 2 / 2) * interBound := by
  intro m M d_shift interBound
  have hM_nn : 0 ≤ M := by positivity
  suffices hdom : M * interBound ≤ ((m + ℓ).choose m : ℝ) by nlinarith
  by_cases hle : d_shift ≤ ℓ
  · simp only [interBound, hle, ↓reduceIte]
    have hch_pos : (0 : ℝ) < ((m + ℓ).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m ℓ))
    rw [← div_le_one hch_pos, mul_div_assoc]
    by_cases hk0 : k = 0
    · subst hk0; simp [M, m, d_shift]
    · have hm_pos : 0 < m := by
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hn_pos : 0 < n := by omega
        positivity
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hl_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos hm_le_l)
      have hratio := choose_sub_div_choose_le m hle
      have hstep1 : ((ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ))) ^ d_shift ≤
          Real.exp (-((m : ℝ) / (2 * (ℓ : ℝ)) * (d_shift : ℝ))) := by
        have h1 : (ℓ : ℝ) / ((m : ℝ) + (ℓ : ℝ)) = 1 - (m : ℝ) / ((m : ℝ) + (ℓ : ℝ)) := by
          have hden : (0 : ℝ) < (m : ℝ) + (ℓ : ℝ) := by positivity
          field_simp [hden.ne']; ring
        rw [h1]
        have h2 : 1 - (m : ℝ) / ((m : ℝ) + (ℓ : ℝ)) ≤
            Real.exp (-((m : ℝ) / ((m : ℝ) + (ℓ : ℝ)))) := by
          linarith [Real.add_one_le_exp (-((m : ℝ) / ((m : ℝ) + (ℓ : ℝ))))]
        have h3 : 0 ≤ 1 - (m : ℝ) / ((m : ℝ) + (ℓ : ℝ)) := by
          rw [← h1]; positivity
        calc
          (1 - (m : ℝ) / ((m : ℝ) + (ℓ : ℝ))) ^ d_shift
              ≤ (Real.exp (-((m : ℝ) / ((m : ℝ) + (ℓ : ℝ))))) ^ d_shift :=
                pow_le_pow_left₀ h3 h2 d_shift
          _ = Real.exp (-((m : ℝ) / ((m : ℝ) + (ℓ : ℝ))) * (d_shift : ℝ)) := by
                rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-((m : ℝ) / (2 * (ℓ : ℝ)) * (d_shift : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have hml : (m : ℝ) + (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) := by
                  have : (m : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hm_le_l
                  linarith
                have hdiv : (m : ℝ) / (2 * (ℓ : ℝ)) ≤ (m : ℝ) / ((m : ℝ) + (ℓ : ℝ)) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hml
                have hd_nn : (0 : ℝ) ≤ (d_shift : ℝ) := Nat.cast_nonneg _
                nlinarith
      have h24 : (β / 2) * Real.log (n : ℝ) ≤ (m : ℝ) * ((α : ℝ) * (e : ℝ)) / (ℓ : ℝ) := by
        rw [hαe, le_div_iff₀ hl_pos]
        have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < ε * β * Real.log (n : ℝ))).mp hl_le
        have hm_cast : ((2 * α * n * k : ℕ) : ℝ) = (m : ℝ) := rfl
        rw [hm_cast] at hmul
        have h2ε : (0 : ℝ) < 2 * ε := by positivity
        rw [mul_div_assoc', le_div_iff₀ h2ε]
        nlinarith
      have hd_ge : δ * (k : ℝ) * ((α : ℝ) * (e : ℝ)) ≤ (d_shift : ℝ) := by
        have hceil : δ * (k : ℝ) ≤ (Nat.ceil (δ * (k : ℝ)) : ℝ) := Nat.le_ceil _
        simp only [d_shift, Nat.cast_mul]
        have hae_nn : 0 ≤ (α : ℝ) * (e : ℝ) := by positivity
        nlinarith
      have hexp_le : -((m : ℝ) / (2 * (ℓ : ℝ)) * (d_shift : ℝ)) ≤
          -(δ * β / 4 * Real.log (n : ℝ) * (k : ℝ)) := by
        have h1 : (m : ℝ) / (2 * (ℓ : ℝ)) * (δ * (k : ℝ) * ((α : ℝ) * (e : ℝ))) ≤
            (m : ℝ) / (2 * (ℓ : ℝ)) * (d_shift : ℝ) :=
          mul_le_mul_of_nonneg_left hd_ge (by positivity)
        have h2 : (m : ℝ) / (2 * (ℓ : ℝ)) * (δ * (k : ℝ) * ((α : ℝ) * (e : ℝ))) =
            ((m : ℝ) * ((α : ℝ) * (e : ℝ)) / (ℓ : ℝ)) * (δ * (k : ℝ) / 2) := by ring
        have h3 : (β / 2 * Real.log (n : ℝ)) * (δ * (k : ℝ) / 2) ≤
            ((m : ℝ) * ((α : ℝ) * (e : ℝ)) / (ℓ : ℝ)) * (δ * (k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h24 (by positivity)
        linarith
      have hM_le : M ≤ Real.exp ((2 - δ) * Real.log (n : ℝ) * (k : ℝ)) := by
        have h1 : (n : ℝ) ^ (2 - δ) / 2 ≤ (n : ℝ) ^ (2 - δ) := by
          have : 0 ≤ (n : ℝ) ^ (2 - δ) := by positivity
          linarith
        calc
          M ≤ ((n : ℝ) ^ (2 - δ)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
          _ = Real.exp ((2 - δ) * Real.log (n : ℝ) * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_nat_mul]
            congr 1; ring
      calc
        M * (((m + (ℓ - d_shift)).choose m : ℝ) / ((m + ℓ).choose m : ℝ))
            ≤ Real.exp ((2 - δ) * Real.log (n : ℝ) * (k : ℝ)) *
                Real.exp (-(δ * β / 4 * Real.log (n : ℝ) * (k : ℝ))) :=
              mul_le_mul hM_le (hratio.trans (hstep1.trans (Real.exp_le_exp.mpr hexp_le)))
                (by positivity) (by positivity)
        _ = Real.exp ((2 - δ - δ * β / 4) * Real.log (n : ℝ) * (k : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := by
              apply Real.exp_le_exp.mpr
              have hpos : 0 ≤ Real.log (n : ℝ) * (k : ℝ) := by positivity
              nlinarith
        _ = 1 := Real.exp_zero
  · simp only [interBound, hle, ↓reduceIte, mul_zero]
    positivity

/-- Unified core SSP lower bound driving both Theorem 7.6 (`e = 1`) and Theorem 7.8 (`e = r`):
if `C` is a multi-`r`-ic `ΣΠΣΠ` circuit with `Z`-bottom support at most `τ` computing
`sspHardPoly K n α k e` where `α * e = r * τ / (2 * ε)`, `2 - δ - δ * β / 4 ≤ 0`,
`ε * β * ln n ≤ r * τ`, and `k ≤ 2 * (2 * α * n * k) / τ`, then
`(1 / 2) * (ε * n^(1 - δ - ε * β) / (4 * e * (r / e)))^k ≤ C.top` (precisely:
`(1 / 2) * (ε * e * n^(1 - δ - ε * β) / (4 * Real.exp 1 * r))^k ≤ C.top`). -/
theorem ssp_depthFour_core_lower_bound [Field K] {n α k e r τ : ℕ} {ε δ β : ℝ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) (hτ : 1 ≤ τ) (hα : 1 ≤ α) (he : 1 ≤ e)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 5) (hβ0 : 0 < β)
    (hβ : 2 - δ - δ * β / 4 ≤ 0)
    (hαe : (α : ℝ) * (e : ℝ) = (r : ℝ) * (τ : ℝ) / (2 * ε))
    (hrτ_log : ε * β * Real.log (n : ℝ) ≤ (r : ℝ) * (τ : ℝ))
    (hk_le : k ≤ 2 * (2 * α * n * k) / τ)
    (C : DepthFourCircuit K (SSPVar n α k)) (hC : C.IsMultiR r)
    (hsupp : C.ZSupportAtMost (sspZ n α k : Set _) τ)
    (hpoly : C.polynomial = sspHardPoly K n α k e) :
    (1 / 2 : ℝ) *
      (ε * (e : ℝ) * (n : ℝ) ^ (1 - δ - ε * β) / (4 * Real.exp 1 * (r : ℝ))) ^ k ≤
      (C.top : ℝ) := by
  set m : ℕ := 2 * α * n * k
  set ℓ : ℕ := Nat.floor ((m : ℝ) * (r : ℝ) * (τ : ℝ) / (ε * β * Real.log (n : ℝ)))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_le_l : m ≤ ℓ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hl_le : (ℓ : ℝ) ≤ (m : ℝ) * (r : ℝ) * (τ : ℝ) / (ε * β * Real.log (n : ℝ)) :=
    Nat.floor_le (by positivity)
  have hl_lt : (m : ℝ) * (r : ℝ) * (τ : ℝ) / (ε * β * Real.log (n : ℝ)) < (ℓ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hub := sspComplexity_depthFour_le (ℓ := ℓ) (k := k) (sspY_iff_notMem_Z n α k) hr hτ
    (by rw [card_sspZ]; exact hk_le) C hC hsupp
  rw [hpoly, card_sspZ] at hub
  have hlb1 := sspComplexity_sspHardPoly_ge_strong (K := K) (α := α) (k := k) (ℓ := ℓ) (e := e)
    hn hδ0 hδ
  have hlb2 := claim_7_7 (n := n) (α := α) (k := k) (ℓ := ℓ) (e := e) (r := r) (τ := τ)
    hn hα hε hδ0 hβ0 hβ hαe hm_le_l hl_le
  have hcomb : (1 / 2 : ℝ) * (((n : ℝ) ^ (2 - δ) / 2) ^ k) * ((m + ℓ).choose m : ℝ) ≤
      (C.top : ℝ) * ((2 * m / τ).choose k : ℝ) * ((m + ℓ + k * r * τ).choose m : ℝ) := by
    have hub_r : (sspComplexity K (sspY n α k) (sspZ n α k) ℓ k (sspHardPoly K n α k e) : ℝ) ≤
        (C.top : ℝ) * ((2 * m / τ).choose k : ℝ) * ((m + ℓ + k * r * τ).choose m : ℝ) := by
      exact_mod_cast hub
    exact (hlb2.trans hlb1).trans hub_r
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, mul_one]
    simp only [m, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_mul,
      add_zero] at hcomb
    linarith
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hch_pos : (0 : ℝ) < ((m + ℓ).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m ℓ))
    -- Bound `choose (2 * m / τ) k ≤ (2 * m * e / (τ * k)) ^ k`.
    have hch1 : ((2 * m / τ).choose k : ℝ) ≤
        (2 * (m : ℝ) * Real.exp 1 / ((τ : ℝ) * (k : ℝ))) ^ k := by
      have h1 := choose_le_exp_mul_div_pow (n := 2 * m / τ) hk_le
      rw [mul_comm (Real.exp 1)] at h1
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
      have hdiv_le : ((2 * m / τ : ℕ) : ℝ) ≤ 2 * (m : ℝ) / (τ : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * m) τ
      calc
        ((2 * m / τ : ℕ) : ℝ) * Real.exp 1 / (k : ℝ)
            ≤ (2 * (m : ℝ) / (τ : ℝ)) * Real.exp 1 / (k : ℝ) := by gcongr
        _ = 2 * (m : ℝ) * Real.exp 1 / ((τ : ℝ) * (k : ℝ)) := by ring
    -- Bound `choose (m + ℓ + k * r * τ) m / choose (m + ℓ) m ≤ n ^ (ε * β * k)`.
    have hch2 : ((m + ℓ + k * r * τ).choose m : ℝ) / ((m + ℓ).choose m : ℝ) ≤
        ((n : ℝ) ^ (ε * β)) ^ k := by
      have h1 := choose_add_div_choose_le m ℓ (k * r * τ)
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hmul_l : (m : ℝ) * (r : ℝ) * (τ : ℝ) ≤
          ((ℓ : ℝ) + 1) * (ε * β * Real.log (n : ℝ)) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε * β * Real.log (n : ℝ))).mp hl_lt
        linarith
      have hdiv_l : (m : ℝ) / ((ℓ : ℝ) + 1) * ((k * r * τ : ℕ) : ℝ) ≤
          (k : ℝ) * (Real.log (n : ℝ) * (ε * β)) := by
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      exact hdiv_l
    -- Combine both upper bounds to isolate `C.top`.
    have hratio_simp : ((n : ℝ) ^ (2 - δ) / 2) /
        ((2 * (m : ℝ) * Real.exp 1 / ((τ : ℝ) * (k : ℝ))) * (n : ℝ) ^ (ε * β)) =
        ε * (e : ℝ) * (n : ℝ) ^ (1 - δ - ε * β) / (4 * Real.exp 1 * (r : ℝ)) := by
      have hm_r : (m : ℝ) = 2 * (α : ℝ) * (n : ℝ) * (k : ℝ) := by simp [m]
      have hα_val : (α : ℝ) = (r : ℝ) * (τ : ℝ) / (2 * ε * (e : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        have h1 := (eq_div_iff (by positivity : (2 : ℝ) * ε ≠ 0)).mp hαe
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrpow_eq : (n : ℝ) ^ (2 - δ) / ((n : ℝ) * (n : ℝ) ^ (ε * β)) =
          (n : ℝ) ^ (1 - δ - ε * β) := by
        conv_lhs => rhs; lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
        congr 1; ring
      rw [hm_r, hα_val]
      have hk0' : (k : ℝ) ≠ 0 := by positivity
      have hτ0' : (τ : ℝ) ≠ 0 := by positivity
      have hr0' : (r : ℝ) ≠ 0 := by positivity
      have he0' : (e : ℝ) ≠ 0 := by positivity
      have hε0' : ε ≠ 0 := hε.ne'
      have hexp0' : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hne_np : (n : ℝ) ^ (ε * β) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      rw [← hrpow_eq]
      field_simp [hk0', hτ0', hr0', he0', hε0', hexp0', hne_n, hne_np]
      ring
    have hden_pos : (0 : ℝ) <
        (2 * (m : ℝ) * Real.exp 1 / ((τ : ℝ) * (k : ℝ)) * (n : ℝ) ^ (ε * β)) ^ k := by
      have hm_pos : 0 < m := by positivity
      positivity
    have hstep_comb : (1 / 2 : ℝ) * ((n : ℝ) ^ (2 - δ) / 2) ^ k ≤
        (C.top : ℝ) * (2 * (m : ℝ) * Real.exp 1 / ((τ : ℝ) * (k : ℝ)) * (n : ℝ) ^ (ε * β)) ^ k := by
      have hdiv := (le_div_iff₀ hch_pos).mpr hcomb
      have h1 : (1 / 2 : ℝ) * ((n : ℝ) ^ (2 - δ) / 2) ^ k ≤
          (C.top : ℝ) * ((2 * m / τ).choose k : ℝ) *
            (((m + ℓ + k * r * τ).choose m : ℝ) / ((m + ℓ).choose m : ℝ)) := by
        have heq1 : (1 / 2 : ℝ) * ((n : ℝ) ^ (2 - δ) / 2) ^ k =
            (1 / 2 : ℝ) * ((n : ℝ) ^ (2 - δ) / 2) ^ k *
              ((m + ℓ).choose m : ℝ) / ((m + ℓ).choose m : ℝ) := by
          field_simp [hch_pos.ne']
        have heq2 : (C.top : ℝ) * ((2 * m / τ).choose k : ℝ) * ((m + ℓ + k * r * τ).choose m : ℝ) /
              ((m + ℓ).choose m : ℝ) =
            (C.top : ℝ) * ((2 * m / τ).choose k : ℝ) *
              (((m + ℓ + k * r * τ).choose m : ℝ) / ((m + ℓ).choose m : ℝ)) := by ring
        rw [heq1, ← heq2]
        exact div_le_div_of_nonneg_right hcomb hch_pos.le
      refine h1.trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hch1 hch2 (by positivity) (by positivity)) (Nat.cast_nonneg _)
    rw [← hratio_simp, div_pow, mul_div_assoc', div_le_iff₀ hden_pos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hstep_comb

/-- **Theorem 7.6** (explicit form, Eq. (7.19)): for `α = 2500 * r * τ`, `1 ≤ r`, `1 ≤ τ`,
`3 ≤ n`, `Real.log n ≤ 25 * r * τ` (in particular `r * τ ≥ Real.log n`), any multi-`r`-ic
`ΣΠΣΠ^{τ}` circuit computing `F_{n, d, k} = sspHardPoly K n (2500 * r * τ) k 1` (of degree
`d = (5000 * r * τ + 1) * k`) has top fan-in at least
`(1 / 2) * (n ^ (23 / 25) / (20000 * e * r)) ^ k`. -/
theorem theorem_7_6 [Field K] {n k r τ : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hτ : 1 ≤ τ)
    (hrτ_log : Real.log (n : ℝ) ≤ 25 * (r : ℝ) * (τ : ℝ))
    (C : DepthFourCircuit K (SSPVar n (2500 * r * τ) k)) (hC : C.IsMultiR r)
    (hsupp : C.ZSupportAtMost (sspZ n (2500 * r * τ) k : Set _) τ)
    (hpoly : C.polynomial = sspHardPoly K n (2500 * r * τ) k 1) :
    (1 / 2 : ℝ) * ((n : ℝ) ^ ((23 : ℝ) / 25) / (20000 * Real.exp 1 * (r : ℝ))) ^ k ≤
      (C.top : ℝ) := by
  have hk_le : k ≤ 2 * (2 * (2500 * r * τ) * n * k) / τ := by
    rw [Nat.le_div_iff_mul_le hτ]
    have : k * τ ≤ (10000 * r * n * k) * τ := by
      have h1 : 1 ≤ 10000 * r * n := by nlinarith
      exact Nat.mul_le_mul_right τ (by nlinarith)
    linarith
  have hcore := ssp_depthFour_core_lower_bound (K := K) (n := n) (α := 2500 * r * τ) (k := k)
    (e := 1) (r := r) (τ := τ) (ε := 1 / 5000) (δ := 1 / 25) (β := 200)
    hn hr hτ (by nlinarith) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; ring) (by linarith) hk_le C hC hsupp hpoly
  have hsimp : (1 / 5000 : ℝ) * ((1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (1 / 25 : ℝ) - (1 / 5000) * 200) /
      (4 * Real.exp 1 * (r : ℝ)) =
      (n : ℝ) ^ ((23 : ℝ) / 25) / (20000 * Real.exp 1 * (r : ℝ)) := by
    have hexp : (1 : ℝ) - 1 / 25 - 1 / 5000 * 200 = 23 / 25 := by norm_num
    rw [hexp, Nat.cast_one, mul_one]
    ring
  rwa [hsimp] at hcore

/-- **Theorem 7.8**: with `n = 2^17`, `α = 380 * τ`, for every `r ≥ 1`, `τ ≥ 2`, `k ≥ 1`, the
explicit `N`-variate multi-`r`-ic polynomial `F_{n, k, r, α} = sspHardPoly K (2^17) (380 * τ) k r`
(on `N = ((2^17)^2 + 760 * 2^17 * τ) * k` variables) is computed by a `poly(N * r)`-sized
multi-`r`-ic `ΠΣΠ^{760 τ + 1}` circuit, while every multi-`r`-ic `ΣΠΣΠ^{τ}` circuit computing it
has top fan-in at least `(1 / 2) * 2 ^ (k / 2) = 2 ^ Ω(N / τ)`. -/
theorem theorem_7_8 [Field K] {k r τ : ℕ} (hr : 1 ≤ r) (hτ : 2 ≤ τ) :
    (∃ C : PiSigmaPiCircuit K (SSPVar (2 ^ 17) (380 * τ) k),
      C.polynomial = sspHardPoly K (2 ^ 17) (380 * τ) k r ∧
      C.IsMultiR r ∧
      C.SupportAtMost (760 * τ + 1) ∧
      C.size = 1 + k + k * (2 ^ 17 * 2 ^ 17 + (760 * τ * r + 1) * (2 ^ 17 * 2 ^ 17))) ∧
    (∀ C : DepthFourCircuit K (SSPVar (2 ^ 17) (380 * τ) k),
      C.IsMultiR r →
      C.ZSupportAtMost (sspZ (2 ^ 17) (380 * τ) k : Set _) τ →
      C.polynomial = sspHardPoly K (2 ^ 17) (380 * τ) k r →
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (C.top : ℝ)) := by
  constructor
  · obtain ⟨C, hpoly, hmr, hsupp, hsize⟩ :=
      sspHardPoly_piSigmaPi (K := K) (n := 2 ^ 17) (α := 380 * τ) (k := k) hr
    refine ⟨C, hpoly, hmr, ?_, ?_⟩
    · simpa [show 2 * (380 * τ) + 1 = 760 * τ + 1 by ring] using hsupp
    · rw [hsize]; ring_nf
  · intro C hC hsupp hpoly
    have hτ1 : 1 ≤ τ := by omega
    have hk_le : k ≤ 2 * (2 * (380 * τ) * (2 ^ 17) * k) / τ := by
      rw [Nat.le_div_iff_mul_le hτ1]
      have : k * τ ≤ (1520 * (2 ^ 17) * k) * τ := by
        exact Nat.mul_le_mul_right τ (by nlinarith)
      linarith
    have hlog_bound : (1 / 760 : ℝ) * 76 * Real.log (((2 ^ 17 : ℕ) : ℝ)) ≤ (r : ℝ) * (τ : ℝ) := by
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        linarith
      have hlog17 : Real.log (((2 ^ 17 : ℕ) : ℝ)) = 17 * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      rw [hlog17]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hτ2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      nlinarith
    have hcore := ssp_depthFour_core_lower_bound (K := K) (n := 2 ^ 17) (α := 380 * τ) (k := k)
      (e := r) (r := r) (τ := τ) (ε := 1 / 760) (δ := 1 / 10) (β := 76)
      (by norm_num) hr hτ1 (by omega) hr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by push_cast; ring) hlog_bound hk_le C hC hsupp hpoly
    -- Show the base `(1 / 760) * r * (2^17)^(4/5) / (4 * e * r) ≥ 2^(1/2)`.
    have hbase : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤
        (1 / 760 : ℝ) * (r : ℝ) * ((2 ^ 17 : ℕ) : ℝ) ^ (1 - (1 / 10 : ℝ) - (1 / 760) * 76) /
          (4 * Real.exp 1 * (r : ℝ)) := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hexp : (1 : ℝ) - 1 / 10 - 1 / 760 * 76 = 4 / 5 := by norm_num
      rw [hexp]
      have hcancel : (1 / 760 : ℝ) * (r : ℝ) * ((2 ^ 17 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) /
          (4 * Real.exp 1 * (r : ℝ)) =
          ((2 ^ 17 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) / (3040 * Real.exp 1) := by
        field_simp [hr0]; ring
      rw [hcancel, le_div_iff₀ (by positivity)]
      -- Raise both sides to the 10th power: `2^5 * (3040 * e)^10 ≤ 2^136`!
      have he_lt : Real.exp 1 < 2.72 := by
        have := Real.exp_one_lt_d9; linarith
      have hpow10 : ((2 : ℝ) ^ ((1 : ℝ) / 2) * (3040 * Real.exp 1)) ^ (10 : ℕ) ≤
          (((2 ^ 17 : ℕ) : ℝ) ^ ((4 : ℝ) / 5)) ^ (10 : ℕ) := by
        have hlhs : ((2 : ℝ) ^ ((1 : ℝ) / 2) * (3040 * Real.exp 1)) ^ (10 : ℕ) =
            (2 : ℝ) ^ (5 : ℕ) * (3040 * Real.exp 1) ^ (10 : ℕ) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) 10,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        have hrhs : (((2 ^ 17 : ℕ) : ℝ) ^ ((4 : ℝ) / 5)) ^ (10 : ℕ) = (2 : ℝ) ^ (136 : ℕ) := by
          rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity),
            Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 17,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) 136]
          congr 1; norm_num
        rw [hlhs, hrhs]
        have h3040 : (3040 * Real.exp 1) ^ (10 : ℕ) ≤ (8270 : ℝ) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by linarith) 10
        calc
          (2 : ℝ) ^ (5 : ℕ) * (3040 * Real.exp 1) ^ (10 : ℕ)
              ≤ (2 : ℝ) ^ (5 : ℕ) * (8270 : ℝ) ^ (10 : ℕ) :=
                mul_le_mul_of_nonneg_left h3040 (by positivity)
          _ ≤ (2 : ℝ) ^ (136 : ℕ) := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) hpow10
    have hpow_ge : (2 : ℝ) ^ ((k : ℝ) / 2) ≤
        ((1 / 760 : ℝ) * (r : ℝ) * ((2 ^ 17 : ℕ) : ℝ) ^ (1 - (1 / 10 : ℝ) - (1 / 760) * 76) /
          (4 * Real.exp 1 * (r : ℝ))) ^ k := by
      have heq : (2 : ℝ) ^ ((k : ℝ) / 2) = ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hbase k
    exact (mul_le_mul_of_nonneg_left hpow_ge (by norm_num)).trans hcore

/-- **Theorem 1.9**: for every `r ≥ 1` and `k ≥ 1`, the explicit `N`-variate multi-`r`-ic
polynomial `G_{N, r} = sspHardPoly K (2^17) 760 k r` (on `N = ((2^17)^2 + 1520 * 2^17) * k`
variables) is computed by a `poly(N * r)`-sized multi-`r`-ic `ΠΣΠ^{1521}` circuit, whereas every
multi-`r`-ic depth-three (`ΣΠΣ`) circuit computing it has top fan-in (and size) at least
`(1 / 2) * 2 ^ (k / 2) = 2 ^ Ω(N)`. -/
theorem theorem_1_9 [Field K] {k r : ℕ} (hr : 1 ≤ r) :
    (∃ C : PiSigmaPiCircuit K (SSPVar (2 ^ 17) 760 k),
      C.polynomial = sspHardPoly K (2 ^ 17) 760 k r ∧
      C.IsMultiR r ∧
      C.SupportAtMost 1521 ∧
      C.size = 1 + k + k * (2 ^ 17 * 2 ^ 17 + (1520 * r + 1) * (2 ^ 17 * 2 ^ 17))) ∧
    (∀ C : DepthThreeCircuit K (SSPVar (2 ^ 17) 760 k),
      C.IsMultiR r →
      C.polynomial = sspHardPoly K (2 ^ 17) 760 k r →
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (C.topFanIn : ℝ)) := by
  classical
  obtain ⟨hup, hlb⟩ := theorem_7_8 (K := K) (k := k) (r := r) (τ := 2) hr le_rfl
  refine ⟨hup, fun C hC hpoly ↦ ?_⟩
  let D4 := DepthFourCircuit.ofDepthThree C
  have hD4_mr : D4.IsMultiR r := DepthFourCircuit.isMultiR_ofDepthThree hC
  have hD4_supp : D4.ZSupportAtMost (sspZ (2 ^ 17) 760 k : Set _) 2 := by
    intro j b hne
    exact (DepthFourCircuit.zSupportAtMost_one_ofDepthThree C _ j b hne).trans (by omega)
  have hD4_poly : D4.polynomial = sspHardPoly K (2 ^ 17) 760 k r := by
    rw [DepthFourCircuit.polynomial_ofDepthThree, hpoly]
  exact hlb D4 hD4_mr hD4_supp hD4_poly

end MainBounds7

end Papers.toc_v014a016

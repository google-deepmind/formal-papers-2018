module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soubhik Deb, Prasanna Chaporkar, Abhay
   Karandikar, "Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks",
   arXiv:1808.03881 (v1), https://arxiv.org/abs/1808.03881. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1808_03881.Lyapunov

import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# IID System Stability Region Characterization

Formalizes Section III (Theorem 1) of Soubhik Deb, Prasanna Chaporkar,
and Abhay Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
(`arXiv:1808.03881v1`), under standard Lean axioms.

## Main declarations

* `tendsto_subseq_le_limsup_and_ge_liminf`: subsequence limit sandwich between `liminf` and
  `limsup` for bounded real sequences.
* `D2DNetwork.systemStabilityRegion_subset_lambdaIID`: converse inclusion showing that every
  arrival-rate vector stabilized by some policy under IID topology evolution lies in `lambdaIID`.
* `D2DNetwork.exists_rateStable_stationaryRandomized`: direct construction of an IID product
  probability space and stationary randomized policy achieving both `IsRateStable` and
  `IsRateStableLiteral` for any rate vector in `lambdaIID`.
* `D2DNetwork.systemStabilityRegionIID_eq_lambdaIID`: exact equality between the intrinsic IID
  system stability region and `lambdaIID`.
* `D2DNetwork.isRateStable_iff_isRateStableLiteral_of_tendsto`: equivalence of `IsRateStable` and
  `IsRateStableLiteral` whenever empirical D2D link rates converge almost surely.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section III (`\label{sec:QuantSysRateReg}`, lines 209--232):
  - Theorem 1: `D2DNetwork.systemStabilityRegion_subset_lambdaIID`,
    `D2DNetwork.exists_rateStable_stationaryRandomized`,
    `D2DNetwork.systemStabilityRegionIID_eq_lambdaIID`.
* Section II (`\label{sec:SysMod}`, Definition 2 `\label{defi:policy1}`):
  - Equivalence of `limsup` and `liminf` relay arrival conditions under empirical rate
    convergence: `D2DNetwork.isRateStable_iff_isRateStableLiteral_of_tendsto`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Subsequence limits versus `liminf` and `limsup` -/

/-- Any limit `a` of a strictly monotone subsequence `u ∘ φ` of a bounded sequence `u : ℕ → ℝ`
satisfies `liminf u atTop ≤ a ≤ limsup u atTop`. -/
theorem tendsto_subseq_le_limsup_and_ge_liminf {u : ℕ → ℝ} {φ : ℕ → ℕ} {a B : ℝ}
    (hφ : StrictMono φ) (hu_lim : Tendsto (u ∘ φ) atTop (𝓝 a))
    (hu_bd : ∀ n, 0 ≤ u n ∧ u n ≤ B) :
    liminf u atTop ≤ a ∧ a ≤ limsup u atTop := by
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ (hu_bd n).1⟩⟩
  have hb_le : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨B, eventually_atTop.mpr ⟨0, fun n _ ↦ (hu_bd n).2⟩⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨b, hab, hblim⟩ := exists_between hlt
    have hev : ∀ᶠ m in atTop, b < u m := Filter.eventually_lt_of_lt_liminf hblim hb_ge
    have hevφ : ∀ᶠ n in atTop, b < (u ∘ φ) n := hφ.tendsto_atTop.eventually hev
    have hle : b ≤ a := ge_of_tendsto hu_lim (hevφ.mono fun _ h ↦ h.le)
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨b, hblim, hba⟩ := exists_between hlt
    have hev : ∀ᶠ m in atTop, u m < b := Filter.eventually_lt_of_limsup_lt hblim hb_le
    have hevφ : ∀ᶠ n in atTop, (u ∘ φ) n < b := hφ.tendsto_atTop.eventually hev
    have hle : a ≤ b := le_of_tendsto hu_lim (hevφ.mono fun _ h ↦ h.le)
    linarith

/-! ### 2. Converse direction (`systemStabilityRegion ⊆ lambdaIID`) -/

section ConverseHelpers

private noncomputable def empCountS {Ω : Type*} {S_card : ℕ} (s : ℕ → Ω → Fin S_card)
    (ω₀ : Ω) (T : ℕ) (s₀ : Fin S_card) : ℝ :=
  ∑ n ∈ Finset.range T, if s n ω₀ = s₀ then (1 : ℝ) else 0

private noncomputable def empCountSK {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (s₀ : Fin S_card) (k : Fin M) : ℝ :=
  ∑ n ∈ Finset.range T, if s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k then (1 : ℝ) else 0

private noncomputable def empCountOwn {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (s₀ : Fin S_card) (k : Fin M) (i : Fin N) : ℝ :=
  ∑ n ∈ Finset.range T,
    if s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k ∧ Δ.ownBSIndicator n ω₀ i = true then (1 : ℝ) else 0

private noncomputable def empWeightW {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (zeroIdx : Fin M)
    (T : ℕ) (s₀ : Fin S_card) (k : Fin M) : ℝ :=
  if empCountS s ω₀ T s₀ = 0 then (if k = zeroIdx then 1 else 0)
  else empCountSK s Δ ω₀ T s₀ k / empCountS s ω₀ T s₀

private noncomputable def empWeightQ {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω)
    (T : ℕ) (i : Fin N) (s₀ : Fin S_card) (k : Fin M) : ℝ :=
  if empCountSK s Δ ω₀ T s₀ k = 0 then 0
  else empCountOwn s Δ ω₀ T s₀ k i / empCountSK s Δ ω₀ T s₀ k

private lemma empCountOwn_nonneg {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (s₀ : Fin S_card) (k : Fin M) (i : Fin N) :
    0 ≤ empCountOwn s Δ ω₀ T s₀ k i :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma empCountOwn_le_empCountSK {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (s₀ : Fin S_card) (k : Fin M) (i : Fin N) :
    empCountOwn s Δ ω₀ T s₀ k i ≤ empCountSK s Δ ω₀ T s₀ k := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with h1 h2 h2 <;> norm_num at *
  tauto

private lemma empCountSK_nonneg {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (s₀ : Fin S_card) (k : Fin M) :
    0 ≤ empCountSK s Δ ω₀ T s₀ k :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma empCountSK_le_empCountS {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (s₀ : Fin S_card) (k : Fin M) :
    empCountSK s Δ ω₀ T s₀ k ≤ empCountS s ω₀ T s₀ := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  by_cases hs : s n ω₀ = s₀ <;> by_cases hk : Δ.schedule n ω₀ = k <;> simp [hs, hk]

private lemma empCountS_nonneg {Ω : Type*} {S_card : ℕ}
    (s : ℕ → Ω → Fin S_card) (ω₀ : Ω) (T : ℕ) (s₀ : Fin S_card) :
    0 ≤ empCountS s ω₀ T s₀ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma sum_empCountSK_eq_empCountS {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ) (s₀ : Fin S_card) :
    ∑ k : Fin M, empCountSK s Δ ω₀ T s₀ k = empCountS s ω₀ T s₀ := by
  classical
  simp only [empCountSK, empCountS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hs : s n ω₀ = s₀
  · simp [hs]
  · simp [hs]

private lemma empWeightW_mem_Icc {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (zeroIdx : Fin M)
    (T : ℕ) (s₀ : Fin S_card) (k : Fin M) :
    empWeightW s Δ ω₀ zeroIdx T s₀ k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empWeightW]
  split_ifs with h0 hk
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < empCountS s ω₀ T s₀ :=
      lt_of_le_of_ne (empCountS_nonneg s ω₀ T s₀) (Ne.symm h0)
    exact ⟨div_nonneg (empCountSK_nonneg s Δ ω₀ T s₀ k) hpos.le,
      div_le_one_of_le₀ (empCountSK_le_empCountS s Δ ω₀ T s₀ k) hpos.le⟩

private lemma sum_empWeightW_eq_one {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (zeroIdx : Fin M)
    (T : ℕ) (s₀ : Fin S_card) :
    ∑ k : Fin M, empWeightW s Δ ω₀ zeroIdx T s₀ k = 1 := by
  classical
  dsimp only [empWeightW]
  by_cases h0 : empCountS s ω₀ T s₀ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, ← Finset.sum_div, sum_empCountSK_eq_empCountS]
    exact div_self h0

private lemma empWeightQ_mem_Icc {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω)
    (T : ℕ) (i : Fin N) (s₀ : Fin S_card) (k : Fin M) :
    empWeightQ s Δ ω₀ T i s₀ k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empWeightQ]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < empCountSK s Δ ω₀ T s₀ k :=
      lt_of_le_of_ne (empCountSK_nonneg s Δ ω₀ T s₀ k) (Ne.symm h0)
    exact ⟨div_nonneg (empCountOwn_nonneg s Δ ω₀ T s₀ k i) hpos.le,
      div_le_one_of_le₀ (empCountOwn_le_empCountSK s Δ ω₀ T s₀ k i) hpos.le⟩

private lemma empCountSK_eq_mul {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (zeroIdx : Fin M)
    (T : ℕ) (s₀ : Fin S_card) (k : Fin M) :
    empCountSK s Δ ω₀ T s₀ k = empCountS s ω₀ T s₀ * empWeightW s Δ ω₀ zeroIdx T s₀ k := by
  dsimp only [empWeightW]
  by_cases h0 : empCountS s ω₀ T s₀ = 0
  · simp only [h0, ↓reduceIte]
    have hle := empCountSK_le_empCountS s Δ ω₀ T s₀ k
    have hge := empCountSK_nonneg s Δ ω₀ T s₀ k
    rw [h0] at hle
    have hz : empCountSK s Δ ω₀ T s₀ k = 0 := by linarith
    simp [hz]
  · simp only [h0, ↓reduceIte]
    exact (mul_div_cancel₀ _ h0).symm

private lemma empCountOwn_eq_mul {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (zeroIdx : Fin M)
    (T : ℕ) (i : Fin N) (s₀ : Fin S_card) (k : Fin M) :
    empCountOwn s Δ ω₀ T s₀ k i =
      empCountS s ω₀ T s₀ * empWeightW s Δ ω₀ zeroIdx T s₀ k *
        empWeightQ s Δ ω₀ T i s₀ k := by
  rw [← empCountSK_eq_mul s Δ ω₀ zeroIdx T s₀ k, empWeightQ]
  split_ifs with h0
  · have hle := empCountOwn_le_empCountSK s Δ ω₀ T s₀ k i
    have hge := empCountOwn_nonneg s Δ ω₀ T s₀ k i
    rw [h0] at hle
    linarith
  · exact (mul_div_cancel₀ _ h0).symm

private lemma sum_range_factor_SK {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ)
    (f : Fin S_card → Fin M → ℝ) :
    ∑ n ∈ Finset.range T, f (s n ω₀) (Δ.schedule n ω₀) =
      ∑ s₀ : Fin S_card, ∑ k : Fin M, empCountSK s Δ ω₀ T s₀ k * f s₀ k := by
  classical
  simp only [empCountSK, Finset.sum_mul]
  have h1 : ∀ s₀ : Fin S_card,
      (∑ k : Fin M, ∑ n ∈ Finset.range T,
        (if s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k then (1 : ℝ) else 0) * f s₀ k) =
      ∑ n ∈ Finset.range T, ∑ k : Fin M,
        (if s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k then f s₀ k else 0) := fun s₀ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single (s n ω₀) (fun s₀ _ hs₀ ↦ by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hs₀]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (Δ.schedule n ω₀) (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma sum_range_factor_indReal {Ω : Type*} {S_card N M : ℕ}
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω₀ : Ω) (T : ℕ) (i : Fin N)
    (f : Fin S_card → Fin M → ℝ) :
    ∑ n ∈ Finset.range T, f (s n ω₀) (Δ.schedule n ω₀) * Δ.indReal n ω₀ i =
      ∑ s₀ : Fin S_card, ∑ k : Fin M, empCountOwn s Δ ω₀ T s₀ k i * f s₀ k := by
  classical
  simp only [empCountOwn, Finset.sum_mul]
  have h1 : ∀ s₀ : Fin S_card,
      (∑ k : Fin M, ∑ n ∈ Finset.range T,
        (if s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k ∧ Δ.ownBSIndicator n ω₀ i = true
          then (1 : ℝ) else 0) * f s₀ k) =
      ∑ n ∈ Finset.range T, ∑ k : Fin M,
        if s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k ∧ Δ.ownBSIndicator n ω₀ i = true
          then f s₀ k else 0 := fun s₀ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : s n ω₀ = s₀ ∧ Δ.schedule n ω₀ = k ∧ Δ.ownBSIndicator n ω₀ i = true <;>
      simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single (s n ω₀) (fun s₀ _ hs₀ ↦ by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hs₀]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (Δ.schedule n ω₀) (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Policy.indReal_apply]
  cases Δ.ownBSIndicator n ω₀ i <;> simp

private lemma empPower_eq_weighted {Ω : Type*} {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω₀ : Ω) (T : ℕ) (i : Fin N) :
    net.empPower Δ T ω₀ i =
      ∑ s₀ : Fin S_card, ∑ k : Fin M,
        (empCountS s ω₀ T s₀ / (T : ℝ)) *
          empWeightW s Δ ω₀ net.zeroIdx T s₀ k * net.totalPower k i := by
  rw [D2DNetwork.empPower_apply, sum_range_factor_SK s Δ ω₀ T (fun _ k ↦ net.totalPower k i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [empCountSK_eq_mul s Δ ω₀ net.zeroIdx T s₀ k]
  ring

private lemma empLinkRate_eq_weighted {Ω : Type*} {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω₀ : Ω) (T : ℕ) (i j : Fin N) :
    net.empLinkRate s Δ T ω₀ i j =
      ∑ s₀ : Fin S_card, ∑ k : Fin M,
        (empCountS s ω₀ T s₀ / (T : ℝ)) *
          empWeightW s Δ ω₀ net.zeroIdx T s₀ k * net.rateD2D s₀ k i j := by
  rw [D2DNetwork.empLinkRate_apply,
    sum_range_factor_SK s Δ ω₀ T (fun s₀ k ↦ net.rateD2D s₀ k i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [empCountSK_eq_mul s Δ ω₀ net.zeroIdx T s₀ k]
  ring

private lemma empOwnBSRate_eq_weighted {Ω : Type*} {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω₀ : Ω) (T : ℕ) (i : Fin N) :
    net.empOwnBSRate s Δ T ω₀ i =
      ∑ s₀ : Fin S_card, ∑ k : Fin M,
        (empCountS s ω₀ T s₀ / (T : ℝ)) *
          empWeightW s Δ ω₀ net.zeroIdx T s₀ k *
          (net.rateBS s₀ k i * empWeightQ s Δ ω₀ T i s₀ k) := by
  rw [D2DNetwork.empOwnBSRate_apply,
    sum_range_factor_indReal s Δ ω₀ T i (fun s₀ k ↦ net.rateBS s₀ k i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [empCountOwn_eq_mul s Δ ω₀ net.zeroIdx T i s₀ k]
  ring

private lemma empRelayBSRate_eq_weighted {Ω : Type*} {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω₀ : Ω) (T : ℕ) (i : Fin N) :
    net.empRelayBSRate s Δ T ω₀ i =
      ∑ s₀ : Fin S_card, ∑ k : Fin M,
        (empCountS s ω₀ T s₀ / (T : ℝ)) *
          (1 - empWeightQ s Δ ω₀ T i s₀ k) *
          empWeightW s Δ ω₀ net.zeroIdx T s₀ k * net.rateBS s₀ k i := by
  rw [D2DNetwork.empRelayBSRate_apply]
  have hsum :
      (∑ n ∈ Finset.range T,
        net.rateBS (s n ω₀) (Δ.schedule n ω₀) i * (1 - Δ.indReal n ω₀ i)) =
      (∑ n ∈ Finset.range T, net.rateBS (s n ω₀) (Δ.schedule n ω₀) i) -
        ∑ n ∈ Finset.range T,
          net.rateBS (s n ω₀) (Δ.schedule n ω₀) i * Δ.indReal n ω₀ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum, sum_range_factor_SK s Δ ω₀ T (fun s₀ k ↦ net.rateBS s₀ k i),
    sum_range_factor_indReal s Δ ω₀ T i (fun s₀ k ↦ net.rateBS s₀ k i),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [empCountSK_eq_mul s Δ ω₀ net.zeroIdx T s₀ k,
    empCountOwn_eq_mul s Δ ω₀ net.zeroIdx T i s₀ k]
  ring

private lemma empRelayArrivalRate_eq_weighted {Ω : Type*} {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω₀ : Ω) (T : ℕ) (i : Fin N) :
    net.empRelayArrivalRate s Δ T ω₀ i =
      ∑ s₀ : Fin S_card, ∑ k : Fin M, ∑ j ∈ Finset.univ.erase i,
        (empCountS s ω₀ T s₀ / (T : ℝ)) *
          empWeightW s Δ ω₀ net.zeroIdx T s₀ k * net.rateD2D s₀ k j i := by
  rw [net.empRelayArrivalRate_eq_sum_empLinkRate]
  simp_rw [empLinkRate_eq_weighted net s Δ ω₀ T _ i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.sum_comm]

end ConverseHelpers

/-- Converse of the IID stability region characterization: any rate vector stabilized by some
policy under IID topology evolution belongs to `net.lambdaIID`. -/
theorem D2DNetwork.systemStabilityRegion_subset_lambdaIID {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    {π : PMF (Fin S_card)} {s : ℕ → Ω → Fin S_card}
    (hs_meas : ∀ n, Measurable (s n)) (hs_indep : iIndepFun s P)
    (hs_law : ∀ n, HasLaw (s n) π.toMeasure P) {lam : Fin N → ℝ}
    (hlam : lam ∈ net.systemStabilityRegion P s) :
    lam ∈ net.lambdaIID (fun s₀ ↦ (π s₀).toReal) := by
  classical
  rw [D2DNetwork.mem_systemStabilityRegion_iff] at hlam
  rcases hlam with ⟨Δ, hΔ⟩
  rw [D2DNetwork.isRateStable_iff, D2DNetwork.isFeasible_iff] at hΔ
  rcases hΔ with ⟨hlam0, hpow_ae, hown_ae, hrel_ae⟩
  have hslln_s₀ : ∀ s₀ : Fin S_card, ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ empCountS s ω T s₀ / (T : ℝ)) atTop (𝓝 (π s₀).toReal) := by
    intro s₀
    let g : Fin S_card → ℝ := fun x ↦ if x = s₀ then 1 else 0
    let X : ℕ → Ω → ℝ := fun n ↦ g ∘ s n
    have hg_meas : Measurable g := Measurable.of_discrete
    have hX_meas : ∀ n, Measurable (X n) := fun n ↦ hg_meas.comp (hs_meas n)
    have hX_int : Integrable (X 0) P :=
      Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
        simp only [X, Function.comp_apply, g]
        split_ifs <;> norm_num)
    have hX_indep : Pairwise fun m n ↦ X m ⟂ᵢ[P] X n := fun m n hmn ↦
      (hs_indep.indepFun hmn).comp hg_meas hg_meas
    have hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
      IdentDistrib.comp
        ⟨(hs_law n).aemeasurable, (hs_law 0).aemeasurable,
          (hs_law n).map_eq.trans (hs_law 0).map_eq.symm⟩ hg_meas
    have hmean : P[X 0] = (π s₀).toReal := by
      have hint_g : Integrable g π.toMeasure :=
        Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
          dsimp only [g]
          split_ifs <;> norm_num)
      rw [(hs_law 0).integral_comp hg_meas.aestronglyMeasurable, integral_fintype hint_g]
      simp_rw [Measure.real_def, PMF.toMeasure_apply_singleton π _ (measurableSet_singleton _),
        smul_eq_mul, g]
      rw [Finset.sum_eq_single s₀ (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hslln := ProbabilityTheory.strong_law_ae_real X hX_int hX_indep hX_ident
    filter_upwards [hslln] with ω hω
    rw [hmean] at hω
    simpa only [empCountS, X, Function.comp_apply, g] using hω
  have hcomb_ae : ∀ᵐ ω ∂P,
      (∀ s₀ : Fin S_card,
        Tendsto (fun T : ℕ ↦ empCountS s ω T s₀ / (T : ℝ)) atTop (𝓝 (π s₀).toReal)) ∧
      (∀ i : Fin N, net.avgPower Δ ω i ≤ net.avgPowerLimit i) ∧
      (∀ i : Fin N,
        lam i ≤ net.avgOwnBSRate s Δ ω i + ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω i j) ∧
      (∀ i : Fin N, net.avgRelayArrivalRate s Δ ω i ≤ net.avgRelayBSRate s Δ ω i) :=
    (ae_all_iff.mpr hslln_s₀).and
      ((ae_all_iff.mpr hpow_ae).and ((ae_all_iff.mpr hown_ae).and (ae_all_iff.mpr hrel_ae)))
  obtain ⟨ω₀, hSLLN, hpow₀, hown₀, hrel₀⟩ := hcomb_ae.exists
  let seqW : ℕ → Fin S_card → Fin M → ℝ :=
    fun T s₀ k ↦ empWeightW s Δ ω₀ net.zeroIdx (T + 1) s₀ k
  let seqQ : ℕ → Fin N → Fin S_card → Fin M → ℝ :=
    fun T i s₀ k ↦ empWeightQ s Δ ω₀ (T + 1) i s₀ k
  let KW : Set (Fin S_card → Fin M → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let KQ : Set (Fin N → Fin S_card → Fin M → ℝ) :=
    Set.pi Set.univ fun _ ↦ KW
  have hKW : IsCompact KW :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKQ : IsCompact KQ := isCompact_univ_pi fun _ ↦ hKW
  have hmem_seq : ∀ T : ℕ, (seqW T, seqQ T) ∈ KW ×ˢ KQ := fun T ↦
    ⟨fun s₀ _ k _ ↦ empWeightW_mem_Icc s Δ ω₀ net.zeroIdx (T + 1) s₀ k,
     fun i _ s₀ _ k _ ↦ empWeightQ_mem_Icc s Δ ω₀ (T + 1) i s₀ k⟩
  obtain ⟨⟨wStar, qStar⟩, hlim_mem, φ, hφ_mono, hlim⟩ :=
    (hKW.prod hKQ).tendsto_subseq hmem_seq
  have hw_lim : ∀ s₀ k, Tendsto (fun n ↦ seqW (φ n) s₀ k) atTop (𝓝 (wStar s₀ k)) :=
    fun s₀ k ↦ tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp hlim) s₀) k
  have hq_lim : ∀ i s₀ k, Tendsto (fun n ↦ seqQ (φ n) i s₀ k) atTop (𝓝 (qStar i s₀ k)) :=
    fun i s₀ k ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp hlim) i) s₀) k
  have hsum_wStar : ∀ s₀, ∑ k : Fin M, wStar s₀ k = 1 := fun s₀ ↦ by
    have hsum_lim : Tendsto (fun n ↦ ∑ k : Fin M, seqW (φ n) s₀ k) atTop
        (𝓝 (∑ k : Fin M, wStar s₀ k)) :=
      tendsto_finsetSum _ fun k _ ↦ hw_lim s₀ k
    have hconst : (fun n ↦ ∑ k : Fin M, seqW (φ n) s₀ k) = fun _ ↦ 1 := funext fun n ↦
      sum_empWeightW_eq_one s Δ ω₀ net.zeroIdx (φ n + 1) s₀
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  let rp : StationaryRandomizedPolicy N S_card M :=
    { w := wStar
      q := qStar
      w_nonneg := fun s₀ k ↦ (hlim_mem.1 s₀ trivial k trivial).1
      sum_w_le_one := fun s₀ ↦ (hsum_wStar s₀).le
      q_nonneg := fun i s₀ k ↦ (hlim_mem.2 i trivial s₀ trivial k trivial).1
      q_le_one := fun i s₀ k ↦ (hlim_mem.2 i trivial s₀ trivial k trivial).2 }
  let ψ : ℕ → ℕ := fun n ↦ φ n + 1
  have hψ_mono : StrictMono ψ := fun m n h ↦ Nat.add_lt_add_right (hφ_mono h) 1
  have hcnt_lim : ∀ s₀ : Fin S_card,
      Tendsto (fun n ↦ empCountS s ω₀ (ψ n) s₀ / (ψ n : ℝ)) atTop (𝓝 (π s₀).toReal) :=
    fun s₀ ↦ (hSLLN s₀).comp hψ_mono.tendsto_atTop
  let πReal : Fin S_card → ℝ := fun s₀ ↦ (π s₀).toReal
  rw [D2DNetwork.mem_lambdaIID_iff]
  refine ⟨hlam0, rp, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hown_lim :
        Tendsto (fun n ↦ net.empOwnBSRate s Δ (ψ n) ω₀ i) atTop
          (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M,
            πReal s₀ * wStar s₀ k * (net.rateBS s₀ k i * qStar i s₀ k))) := by
      simp_rw [empOwnBSRate_eq_weighted]
      refine tendsto_finsetSum _ fun s₀ _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
      exact (((hcnt_lim s₀).mul (hw_lim s₀ k)).mul
        (tendsto_const_nhds.mul (hq_lim i s₀ k)))
    have hown_bd : ∀ T : ℕ, net.empOwnBSRate s Δ T ω₀ i ∈ Set.Icc 0 net.muMax := fun T ↦ by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp [D2DNetwork.empOwnBSRate_apply, net.muMax_nonneg]
      · exact net.empOwnBSRate_mem_Icc s Δ hT ω₀ i
    have hown_le : net.avgOwnBSRate s Δ ω₀ i ≤
        ∑ s₀ : Fin S_card, ∑ k : Fin M,
          πReal s₀ * wStar s₀ k * (net.rateBS s₀ k i * qStar i s₀ k) := by
      rw [D2DNetwork.avgOwnBSRate_def]
      exact (tendsto_subseq_le_limsup_and_ge_liminf (u := fun T ↦ net.empOwnBSRate s Δ T ω₀ i)
        hψ_mono hown_lim (fun T ↦ hown_bd T)).1
    have hlink_le : ∀ j : Fin N,
        net.avgLinkRate s Δ ω₀ i j ≤
          ∑ s₀ : Fin S_card, ∑ k : Fin M, πReal s₀ * wStar s₀ k * net.rateD2D s₀ k i j := by
      intro j
      have hlink_lim :
          Tendsto (fun n ↦ net.empLinkRate s Δ (ψ n) ω₀ i j) atTop
            (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M,
              πReal s₀ * wStar s₀ k * net.rateD2D s₀ k i j)) := by
        simp_rw [empLinkRate_eq_weighted]
        refine tendsto_finsetSum _ fun s₀ _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
        exact ((hcnt_lim s₀).mul (hw_lim s₀ k)).mul tendsto_const_nhds
      have hlink_bd : ∀ T : ℕ, net.empLinkRate s Δ T ω₀ i j ∈ Set.Icc 0 net.muMax := fun T ↦ by
        rcases Nat.eq_zero_or_pos T with rfl | hT
        · simp [D2DNetwork.empLinkRate_apply, net.muMax_nonneg]
        · exact net.empLinkRate_mem_Icc s Δ hT ω₀ i j
      rw [D2DNetwork.avgLinkRate_def]
      exact (tendsto_subseq_le_limsup_and_ge_liminf
        (u := fun T ↦ net.empLinkRate s Δ T ω₀ i j) hψ_mono hlink_lim (fun T ↦ hlink_bd T)).1
    have hsum_link :
        ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω₀ i j ≤
          ∑ s₀ : Fin S_card, ∑ k : Fin M,
            ∑ j ∈ Finset.univ.erase i, πReal s₀ * wStar s₀ k * net.rateD2D s₀ k i j := by
      calc ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω₀ i j
          ≤ ∑ j ∈ Finset.univ.erase i,
              ∑ s₀ : Fin S_card, ∑ k : Fin M, πReal s₀ * wStar s₀ k * net.rateD2D s₀ k i j :=
            Finset.sum_le_sum fun j _ ↦ hlink_le j
        _ = ∑ s₀ : Fin S_card, ∑ k : Fin M,
              ∑ j ∈ Finset.univ.erase i, πReal s₀ * wStar s₀ k * net.rateD2D s₀ k i j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hstat_eq :
        (∑ s₀ : Fin S_card, ∑ k : Fin M,
          πReal s₀ * wStar s₀ k * (net.rateBS s₀ k i * qStar i s₀ k)) +
        (∑ s₀ : Fin S_card, ∑ k : Fin M,
          ∑ j ∈ Finset.univ.erase i, πReal s₀ * wStar s₀ k * net.rateD2D s₀ k i j) =
          net.stationaryOwnService πReal rp i := by
      rw [D2DNetwork.stationaryOwnService_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      dsimp only [rp]
      ring
    linarith [hown₀ i]
  · have harr_lim :
        Tendsto (fun n ↦ net.empRelayArrivalRate s Δ (ψ n) ω₀ i) atTop
          (𝓝 (net.stationaryRelayArrival πReal rp i)) := by
      rw [D2DNetwork.stationaryRelayArrival_apply]
      simp_rw [empRelayArrivalRate_eq_weighted]
      refine tendsto_finsetSum _ fun s₀ _ ↦ tendsto_finsetSum _ fun k _ ↦
        tendsto_finsetSum _ fun j _ ↦ ?_
      exact ((hcnt_lim s₀).mul (hw_lim s₀ k)).mul tendsto_const_nhds
    have harr_bd : ∀ T : ℕ,
        net.empRelayArrivalRate s Δ T ω₀ i ∈ Set.Icc 0 ((N : ℝ) * net.muMax) := fun T ↦ by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp [D2DNetwork.empRelayArrivalRate_apply, mul_nonneg (Nat.cast_nonneg N) net.muMax_nonneg]
      · exact net.empRelayArrivalRate_mem_Icc s Δ hT ω₀ i
    have harr_le : net.stationaryRelayArrival πReal rp i ≤ net.avgRelayArrivalRate s Δ ω₀ i := by
      rw [D2DNetwork.avgRelayArrivalRate_def]
      exact (tendsto_subseq_le_limsup_and_ge_liminf
        (u := fun T ↦ net.empRelayArrivalRate s Δ T ω₀ i)
        hψ_mono harr_lim (fun T ↦ harr_bd T)).2
    have hserv_lim :
        Tendsto (fun n ↦ net.empRelayBSRate s Δ (ψ n) ω₀ i) atTop
          (𝓝 (net.stationaryRelayService πReal rp i)) := by
      rw [D2DNetwork.stationaryRelayService_apply]
      simp_rw [empRelayBSRate_eq_weighted]
      refine tendsto_finsetSum _ fun s₀ _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
      exact (((hcnt_lim s₀).mul (tendsto_const_nhds.sub (hq_lim i s₀ k))).mul
        (hw_lim s₀ k)).mul tendsto_const_nhds
    have hserv_bd : ∀ T : ℕ, net.empRelayBSRate s Δ T ω₀ i ∈ Set.Icc 0 net.muMax := fun T ↦ by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp [D2DNetwork.empRelayBSRate_apply, net.muMax_nonneg]
      · exact net.empRelayBSRate_mem_Icc s Δ hT ω₀ i
    have hserv_le : net.avgRelayBSRate s Δ ω₀ i ≤ net.stationaryRelayService πReal rp i := by
      rw [D2DNetwork.avgRelayBSRate_def]
      exact (tendsto_subseq_le_limsup_and_ge_liminf
        (u := fun T ↦ net.empRelayBSRate s Δ T ω₀ i) hψ_mono hserv_lim (fun T ↦ hserv_bd T)).1
    exact le_trans harr_le (le_trans (hrel₀ i) hserv_le)
  · have hpow_lim :
        Tendsto (fun n ↦ net.empPower Δ (ψ n) ω₀ i) atTop
          (𝓝 (net.stationaryPower πReal rp i)) := by
      rw [D2DNetwork.stationaryPower_apply]
      simp_rw [empPower_eq_weighted net s Δ]
      refine tendsto_finsetSum _ fun s₀ _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
      exact ((hcnt_lim s₀).mul (hw_lim s₀ k)).mul tendsto_const_nhds
    have hpow_bd : ∀ T : ℕ, net.empPower Δ T ω₀ i ∈ Set.Icc 0 net.pMax := fun T ↦ by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp [D2DNetwork.empPower_apply, net.pMax_nonneg]
      · exact net.empPower_mem_Icc Δ hT ω₀ i
    have hpow_le : net.stationaryPower πReal rp i ≤ net.avgPower Δ ω₀ i := by
      rw [D2DNetwork.avgPower_def]
      exact (tendsto_subseq_le_limsup_and_ge_liminf
        (u := fun T ↦ net.empPower Δ T ω₀ i) hψ_mono hpow_lim (fun T ↦ hpow_bd T)).2
    exact le_trans hpow_le (hpow₀ i)

/-! ### 3. Direct direction (`lambdaIID ⊆ systemStabilityRegionIID`) -/

section DirectHelpers

private noncomputable def fullScheduleWeight {N S_card M : ℕ}
    (zeroIdx : Fin M) (rp : StationaryRandomizedPolicy N S_card M)
    (s : Fin S_card) (k : Fin M) : ℝ :=
  if k = zeroIdx then rp.w s k + (1 - ∑ k' : Fin M, rp.w s k') else rp.w s k

private lemma fullScheduleWeight_nonneg {N S_card M : ℕ}
    (zeroIdx : Fin M) (rp : StationaryRandomizedPolicy N S_card M)
    (s : Fin S_card) (k : Fin M) :
    0 ≤ fullScheduleWeight zeroIdx rp s k := by
  rw [fullScheduleWeight]
  split_ifs
  · exact add_nonneg (rp.w_nonneg s k) (sub_nonneg.mpr (rp.sum_w_le_one s))
  · exact rp.w_nonneg s k

private lemma sum_fullScheduleWeight_eq_one {N S_card M : ℕ}
    (zeroIdx : Fin M) (rp : StationaryRandomizedPolicy N S_card M)
    (s : Fin S_card) :
    ∑ k : Fin M, fullScheduleWeight zeroIdx rp s k = 1 := by
  classical
  have hsplit : ∀ k : Fin M,
      fullScheduleWeight zeroIdx rp s k =
        rp.w s k + if k = zeroIdx then 1 - ∑ k' : Fin M, rp.w s k' else 0 := fun k ↦ by
    rw [fullScheduleWeight]
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private def boolSplitWeight {N S_card M : ℕ}
    (rp : StationaryRandomizedPolicy N S_card M)
    (i : Fin N) (s : Fin S_card) (k : Fin M) (b : Bool) : ℝ :=
  if b then rp.q i s k else 1 - rp.q i s k

private lemma boolSplitWeight_nonneg {N S_card M : ℕ}
    (rp : StationaryRandomizedPolicy N S_card M)
    (i : Fin N) (s : Fin S_card) (k : Fin M) (b : Bool) :
    0 ≤ boolSplitWeight rp i s k b := by
  rw [boolSplitWeight]
  cases b
  · exact sub_nonneg.mpr (rp.q_le_one i s k)
  · exact rp.q_nonneg i s k

private lemma sum_boolSplitWeight_eq_one {N S_card M : ℕ}
    (rp : StationaryRandomizedPolicy N S_card M)
    (i : Fin N) (s : Fin S_card) (k : Fin M) :
    ∑ b : Bool, boolSplitWeight rp i s k b = 1 := by
  simp [boolSplitWeight]

private lemma sum_pi_boolSplitWeight_eq_one {N S_card M : ℕ}
    (rp : StationaryRandomizedPolicy N S_card M) (s : Fin S_card) (k : Fin M) :
    ∑ b : Fin N → Bool, ∏ i : Fin N, boolSplitWeight rp i s k (b i) = 1 := by
  rw [← Fintype.prod_sum (fun i bi ↦ boolSplitWeight rp i s k bi)]
  exact Finset.prod_eq_one fun i _ ↦ sum_boolSplitWeight_eq_one rp i s k

private lemma sum_pi_boolSplitWeight_mul_coord {N S_card M : ℕ}
    (rp : StationaryRandomizedPolicy N S_card M) (s : Fin S_card) (k : Fin M)
    (i₀ : Fin N) (h : Bool → ℝ) :
    ∑ b : Fin N → Bool, (∏ i : Fin N, boolSplitWeight rp i s k (b i)) * h (b i₀) =
      rp.q i₀ s k * h true + (1 - rp.q i₀ s k) * h false := by
  classical
  have hterm (b : Fin N → Bool) :
      (∏ i : Fin N, boolSplitWeight rp i s k (b i)) * h (b i₀) =
        ∏ i : Fin N,
          if i = i₀ then boolSplitWeight rp i s k (b i) * h (b i)
          else boolSplitWeight rp i s k (b i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀,
          if i = i₀ then boolSplitWeight rp i s k (b i) * h (b i)
          else boolSplitWeight rp i s k (b i)) =
          ∏ i ∈ Finset.univ.erase i₀, boolSplitWeight rp i s k (b i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i bi ↦
    if i = i₀ then boolSplitWeight rp i s k bi * h bi else boolSplitWeight rp i s k bi),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
  have hother :
      (∏ i ∈ Finset.univ.erase i₀, ∑ bi : Bool,
        if i = i₀ then boolSplitWeight rp i s k bi * h bi
        else boolSplitWeight rp i s k bi) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne := Finset.ne_of_mem_erase hi
    simpa [hne] using sum_boolSplitWeight_eq_one rp i s k
  rw [hother, one_mul]
  simp [boolSplitWeight]

private noncomputable def stationarySlotPMF {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (π : PMF (Fin S_card))
    (rp : StationaryRandomizedPolicy N S_card M) :
    PMF (Fin S_card × Fin M × (Fin N → Bool)) :=
  PMF.ofFintype (fun x : Fin S_card × Fin M × (Fin N → Bool) ↦
    π x.1 * ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp x.1 x.2.1 *
      ∏ i : Fin N, boolSplitWeight rp i x.1 x.2.1 (x.2.2 i))) (by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ s : Fin S_card,
        (∑ k : Fin M, ∑ b : Fin N → Bool,
          ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp s k *
            ∏ i : Fin N, boolSplitWeight rp i s k (b i))) = 1 := fun s ↦ by
      have hterm : ∀ k : Fin M,
          (∑ b : Fin N → Bool,
            ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp s k *
              ∏ i : Fin N, boolSplitWeight rp i s k (b i))) =
            ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp s k) := fun k ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦
          mul_nonneg (fullScheduleWeight_nonneg net.zeroIdx rp s k)
            (Finset.prod_nonneg fun i _ ↦ boolSplitWeight_nonneg rp i s k (b i))),
          ← Finset.mul_sum, sum_pi_boolSplitWeight_eq_one, mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
        fullScheduleWeight_nonneg net.zeroIdx rp s k),
        sum_fullScheduleWeight_eq_one, ENNReal.ofReal_one]
    simp_rw [hinner, mul_one]
    exact (tsum_fintype π).symm.trans π.tsum_coe)

private lemma stationarySlotPMF_toReal {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (π : PMF (Fin S_card))
    (rp : StationaryRandomizedPolicy N S_card M)
    (x : Fin S_card × Fin M × (Fin N → Bool)) :
    (stationarySlotPMF net π rp x).toReal =
      (π x.1).toReal * fullScheduleWeight net.zeroIdx rp x.1 x.2.1 *
        ∏ i : Fin N, boolSplitWeight rp i x.1 x.2.1 (x.2.2 i) := by
  rw [stationarySlotPMF, PMF.ofFintype_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg
      (fullScheduleWeight_nonneg net.zeroIdx rp x.1 x.2.1)
      (Finset.prod_nonneg fun i _ ↦ boolSplitWeight_nonneg rp i x.1 x.2.1 (x.2.2 i)))]
  ring

private lemma stationarySlotPMF_map_fst {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (π : PMF (Fin S_card))
    (rp : StationaryRandomizedPolicy N S_card M) :
    (stationarySlotPMF net π rp).map Prod.fst = π := by
  classical
  ext s₀
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hs]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, stationarySlotPMF, PMF.ofFintype_apply]
  simp_rw [← Finset.mul_sum]
  have hinner :
      (∑ k : Fin M, ∑ b : Fin N → Bool,
        ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp s₀ k *
          ∏ i : Fin N, boolSplitWeight rp i s₀ k (b i))) = 1 := by
    have hterm : ∀ k : Fin M,
        (∑ b : Fin N → Bool,
          ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp s₀ k *
            ∏ i : Fin N, boolSplitWeight rp i s₀ k (b i))) =
          ENNReal.ofReal (fullScheduleWeight net.zeroIdx rp s₀ k) := fun k ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦
        mul_nonneg (fullScheduleWeight_nonneg net.zeroIdx rp s₀ k)
          (Finset.prod_nonneg fun i _ ↦ boolSplitWeight_nonneg rp i s₀ k (b i))),
        ← Finset.mul_sum, sum_pi_boolSplitWeight_eq_one, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      fullScheduleWeight_nonneg net.zeroIdx rp s₀ k),
      sum_fullScheduleWeight_eq_one, ENNReal.ofReal_one]
  rw [hinner, mul_one]

private lemma strong_law_infinitePi_slot {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (Y : α → ℝ) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, Y (ω n)) atTop
        (𝓝 (∑ x : α, (p x).toReal * Y x)) := by
  let P : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
  let Z : ℕ → (ℕ → α) → ℝ := fun n ω ↦ Y (ω n)
  have hY_meas : Measurable Y := Measurable.of_discrete
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ hY_meas.comp (measurable_pi_apply n)
  have hZ_int : Integrable (Z 0) P :=
    Integrable.of_bound (hZ_meas 0).aestronglyMeasurable (∑ x : α, ‖Y x‖)
      (ae_of_all P fun ω ↦
        Finset.single_le_sum (fun x _ ↦ norm_nonneg (Y x)) (Finset.mem_univ (ω 0)))
  have h_eval_indep := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ p.toMeasure)
  have hZ_indep : Pairwise fun m n ↦ Z m ⟂ᵢ[P] Z n := fun m n hmn ↦
    (h_eval_indep.indepFun hmn).comp hY_meas hY_meas
  have hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P := fun n ↦
    (Measure.identDistrib_eval_infinitePi p.toMeasure n 0).comp hY_meas
  have hLaw0 : HasLaw (fun ω : ℕ → α ↦ ω 0) p.toMeasure P :=
    ⟨(measurable_pi_apply 0).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ p.toMeasure) 0⟩
  have hmean : P[Z 0] = ∑ x : α, (p x).toReal * Y x := by
    have hint_Y : Integrable Y p.toMeasure :=
      Integrable.of_bound hY_meas.aestronglyMeasurable (∑ x : α, ‖Y x‖)
        (ae_of_all _ fun x ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x))
    change P[Y ∘ fun ω : ℕ → α ↦ ω 0] = _
    rw [hLaw0.integral_comp hY_meas.aestronglyMeasurable, integral_fintype hint_Y]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real_def, PMF.toMeasure_apply_singleton p _ (measurableSet_singleton _),
      smul_eq_mul]
  have hslln := ProbabilityTheory.strong_law_ae_real Z hZ_int hZ_indep hZ_ident
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  simpa only [inv_mul_eq_div, Z] using hω

private lemma sum_slot_sk_mul {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (π : PMF (Fin S_card)) (rp : StationaryRandomizedPolicy N S_card M)
    (g : Fin S_card → Fin M → ℝ) (hg0 : ∀ s, g s net.zeroIdx = 0) :
    (∑ x : Fin S_card × Fin M × (Fin N → Bool),
      (stationarySlotPMF net π rp x).toReal * g x.1 x.2.1) =
      ∑ s : Fin S_card, ∑ k : Fin M, (π s).toReal * rp.w s k * g s k := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum_b :
      (∑ b : Fin N → Bool,
        (stationarySlotPMF net π rp (s, k, b)).toReal * g s k) =
        (π s).toReal * fullScheduleWeight net.zeroIdx rp s k * g s k := by
    simp_rw [stationarySlotPMF_toReal]
    have hfactor : ∀ b : Fin N → Bool,
        (π s).toReal * fullScheduleWeight net.zeroIdx rp s k *
            (∏ i : Fin N, boolSplitWeight rp i s k (b i)) * g s k =
          ((π s).toReal * fullScheduleWeight net.zeroIdx rp s k * g s k) *
            ∏ i : Fin N, boolSplitWeight rp i s k (b i) := fun b ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum, sum_pi_boolSplitWeight_eq_one, mul_one]
  rw [hsum_b]
  by_cases hk : k = net.zeroIdx
  · subst hk
    simp [hg0 s]
  · simp [fullScheduleWeight, hk]

private lemma sum_slot_skb_mul {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (π : PMF (Fin S_card)) (rp : StationaryRandomizedPolicy N S_card M)
    (i₀ : Fin N) (g : Fin S_card → Fin M → ℝ) (hg0 : ∀ s, g s net.zeroIdx = 0)
    (h : Bool → ℝ) :
    (∑ x : Fin S_card × Fin M × (Fin N → Bool),
      (stationarySlotPMF net π rp x).toReal * (g x.1 x.2.1 * h (x.2.2 i₀))) =
      ∑ s : Fin S_card, ∑ k : Fin M,
        (π s).toReal * rp.w s k * g s k * (rp.q i₀ s k * h true + (1 - rp.q i₀ s k) * h false) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum_b :
      (∑ b : Fin N → Bool,
        (stationarySlotPMF net π rp (s, k, b)).toReal * (g s k * h (b i₀))) =
        (π s).toReal * fullScheduleWeight net.zeroIdx rp s k * g s k *
          (rp.q i₀ s k * h true + (1 - rp.q i₀ s k) * h false) := by
    simp_rw [stationarySlotPMF_toReal]
    have hfactor : ∀ b : Fin N → Bool,
        (π s).toReal * fullScheduleWeight net.zeroIdx rp s k *
            (∏ i : Fin N, boolSplitWeight rp i s k (b i)) * (g s k * h (b i₀)) =
          ((π s).toReal * fullScheduleWeight net.zeroIdx rp s k * g s k) *
            ((∏ i : Fin N, boolSplitWeight rp i s k (b i)) * h (b i₀)) := fun b ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum, sum_pi_boolSplitWeight_mul_coord]
  rw [hsum_b]
  by_cases hk : k = net.zeroIdx
  · subst hk
    simp [hg0 s]
  · simp [fullScheduleWeight, hk]

end DirectHelpers

/-- Direct half of the IID stability region characterization: every arrival rate vector in
`net.lambdaIID` admits an IID probability space and stationary randomized policy that is both
`IsRateStable` and `IsRateStableLiteral`. -/
theorem D2DNetwork.exists_rateStable_stationaryRandomized {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (π : PMF (Fin S_card)) {lam : Fin N → ℝ}
    (hlam : lam ∈ net.lambdaIID (fun s ↦ (π s).toReal)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
      (s : ℕ → Ω' → Fin S_card),
      (∀ n, Measurable (s n)) ∧
      ProbabilityTheory.iIndepFun s P ∧
      (∀ n, HasLaw (s n) π.toMeasure P) ∧
      ∃ Δ : Policy Ω' N M,
        net.IsRateStable P s Δ lam ∧ net.IsRateStableLiteral P s Δ lam := by
  rw [D2DNetwork.mem_lambdaIID_iff] at hlam
  rcases hlam with ⟨hlam0, rp, hown, hrel, hpow⟩
  let Ω0 : Type := Fin S_card × Fin M × (Fin N → Bool)
  let slotP : PMF Ω0 := stationarySlotPMF net π rp
  let P : Measure (ℕ → Ω0) := Measure.infinitePi (fun _ : ℕ ↦ slotP.toMeasure)
  let s : ℕ → (ℕ → Ω0) → Fin S_card := fun n ω ↦ (ω n).1
  let Δ : Policy (ℕ → Ω0) N M :=
    { schedule := fun n ω ↦ (ω n).2.1
      ownBSIndicator := fun n ω i ↦ (ω n).2.2 i }
  have hs_meas : ∀ n, Measurable (s n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have h_eval_indep := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ slotP.toMeasure)
  have hs_indep : iIndepFun s P :=
    Kernel.iIndepFun.comp h_eval_indep (fun _ x ↦ x.1) (fun _ ↦ measurable_fst)
  have hs_law : ∀ n, HasLaw (s n) π.toMeasure P := fun n ↦ by
    have hLaw_n : HasLaw (fun ω : ℕ → Ω0 ↦ ω n) slotP.toMeasure P :=
      ⟨(measurable_pi_apply n).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ slotP.toMeasure) n⟩
    have hLaw_fst : HasLaw Prod.fst π.toMeasure slotP.toMeasure :=
      ⟨measurable_fst.aemeasurable, by
        rw [PMF.toMeasure_map _ _ measurable_fst, stationarySlotPMF_map_fst]⟩
    exact hLaw_fst.fun_comp hLaw_n
  let πReal : Fin S_card → ℝ := fun s₀ ↦ (π s₀).toReal
  have hpow_ae : ∀ i : Fin N, ∀ᵐ ω ∂P, net.avgPower Δ ω i ≤ net.avgPowerLimit i := fun i ↦ by
    have hlim := strong_law_infinitePi_slot slotP (fun x : Ω0 ↦ net.totalPower x.2.1 i)
    have hmean_eq :
        (∑ x : Ω0, (slotP x).toReal * net.totalPower x.2.1 i) = net.stationaryPower πReal rp i := by
      rw [sum_slot_sk_mul net π rp (fun _ k ↦ net.totalPower k i)
        (fun _ ↦ net.totalPower_zeroIdx i), D2DNetwork.stationaryPower_apply]
    filter_upwards [hlim] with ω hω
    rw [hmean_eq] at hω
    have hev_eq : (fun T : ℕ ↦ net.empPower Δ T ω i) =
        fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, net.totalPower (ω n).2.1 i := by
      ext T
      rw [D2DNetwork.empPower_apply]
    rw [D2DNetwork.avgPower_def, hev_eq, hω.limsup_eq]
    exact hpow i
  have hlink_ae : ∀ i j : Fin N, ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ net.empLinkRate s Δ T ω i j) atTop
        (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M, πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k i j)) :=
    fun i j ↦ by
      have hlim := strong_law_infinitePi_slot slotP (fun x : Ω0 ↦ net.rateD2D x.1 x.2.1 i j)
      have hmean_eq :
          (∑ x : Ω0, (slotP x).toReal * net.rateD2D x.1 x.2.1 i j) =
            ∑ s₀ : Fin S_card, ∑ k : Fin M, πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k i j :=
        sum_slot_sk_mul net π rp (fun s₀ k ↦ net.rateD2D s₀ k i j)
          (fun s₀ ↦ net.rateD2D_zeroIdx s₀ i j)
      filter_upwards [hlim] with ω hω
      rw [hmean_eq] at hω
      simpa only [D2DNetwork.empLinkRate_apply, s, Δ] using hω
  have hownBS_ae : ∀ i : Fin N, ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ net.empOwnBSRate s Δ T ω i) atTop
        (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M,
          πReal s₀ * rp.w s₀ k * (net.rateBS s₀ k i * rp.q i s₀ k))) := fun i ↦ by
    have hlim := strong_law_infinitePi_slot slotP
      (fun x : Ω0 ↦ net.rateBS x.1 x.2.1 i * (if x.2.2 i then 1 else 0))
    have hmean_eq :
        (∑ x : Ω0, (slotP x).toReal * (net.rateBS x.1 x.2.1 i * (if x.2.2 i then 1 else 0))) =
          ∑ s₀ : Fin S_card, ∑ k : Fin M,
            πReal s₀ * rp.w s₀ k * (net.rateBS s₀ k i * rp.q i s₀ k) := by
      rw [sum_slot_skb_mul net π rp i (fun s₀ k ↦ net.rateBS s₀ k i)
        (fun s₀ ↦ net.rateBS_zeroIdx s₀ i) (fun b ↦ if b then 1 else 0)]
      refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [↓reduceIte, Bool.false_eq_true]
        dsimp only [πReal]
        ring
    filter_upwards [hlim] with ω hω
    rw [hmean_eq] at hω
    have hev_eq : (fun T : ℕ ↦ net.empOwnBSRate s Δ T ω i) =
        fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T,
          net.rateBS (ω n).1 (ω n).2.1 i * (if (ω n).2.2 i then 1 else 0) := by
      ext T
      simp [D2DNetwork.empOwnBSRate_apply, Policy.indReal_apply, s, Δ]
    rwa [hev_eq]
  have hrelBS_ae : ∀ i : Fin N, ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ net.empRelayBSRate s Δ T ω i) atTop
        (𝓝 (net.stationaryRelayService πReal rp i)) := fun i ↦ by
    have hlim := strong_law_infinitePi_slot slotP
      (fun x : Ω0 ↦ net.rateBS x.1 x.2.1 i * (1 - if x.2.2 i then 1 else 0))
    have hmean_eq :
        (∑ x : Ω0, (slotP x).toReal *
            (net.rateBS x.1 x.2.1 i * (1 - if x.2.2 i then 1 else 0))) =
          net.stationaryRelayService πReal rp i := by
      rw [sum_slot_skb_mul net π rp i (fun s₀ k ↦ net.rateBS s₀ k i)
        (fun s₀ ↦ net.rateBS_zeroIdx s₀ i) (fun b ↦ 1 - if b then 1 else 0),
        D2DNetwork.stationaryRelayService_apply]
      refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [↓reduceIte, Bool.false_eq_true]
        dsimp only [πReal]
        ring
    filter_upwards [hlim] with ω hω
    rw [hmean_eq] at hω
    have hev_eq : (fun T : ℕ ↦ net.empRelayBSRate s Δ T ω i) =
        fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T,
          net.rateBS (ω n).1 (ω n).2.1 i * (1 - if (ω n).2.2 i then 1 else 0) := by
      ext T
      simp [D2DNetwork.empRelayBSRate_apply, Policy.indReal_apply, s, Δ]
    rwa [hev_eq]
  have hown_ae : ∀ i : Fin N, ∀ᵐ ω ∂P,
      lam i ≤ net.avgOwnBSRate s Δ ω i + ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω i j :=
    fun i ↦ by
      have hall_j : ∀ᵐ ω ∂P, ∀ j : Fin N,
          Tendsto (fun T : ℕ ↦ net.empLinkRate s Δ T ω i j) atTop
            (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M,
              πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k i j)) :=
        ae_all_iff.mpr fun j ↦ hlink_ae i j
      filter_upwards [hownBS_ae i, hall_j] with ω hω_bs hω_link
      rw [D2DNetwork.avgOwnBSRate_def, hω_bs.liminf_eq]
      simp_rw [D2DNetwork.avgLinkRate_def, fun j ↦ (hω_link j).liminf_eq]
      have hsum_eq :
          (∑ s₀ : Fin S_card, ∑ k : Fin M,
              πReal s₀ * rp.w s₀ k * (net.rateBS s₀ k i * rp.q i s₀ k)) +
            ∑ j ∈ Finset.univ.erase i, ∑ s₀ : Fin S_card, ∑ k : Fin M,
              πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k i j =
            net.stationaryOwnService πReal rp i := by
        have hswap :
            (∑ j ∈ Finset.univ.erase i, ∑ s₀ : Fin S_card, ∑ k : Fin M,
              πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k i j) =
              ∑ s₀ : Fin S_card, ∑ k : Fin M, ∑ j ∈ Finset.univ.erase i,
                πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap, D2DNetwork.stationaryOwnService_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        ring
      rw [hsum_eq]
      exact hown i
  have hrel_ae : ∀ i : Fin N, ∀ᵐ ω ∂P,
      net.avgRelayArrivalRate s Δ ω i ≤ net.avgRelayBSRate s Δ ω i := fun i ↦ by
    have hall_j : ∀ᵐ ω ∂P, ∀ j : Fin N,
        Tendsto (fun T : ℕ ↦ net.empLinkRate s Δ T ω j i) atTop
          (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M,
            πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k j i)) :=
      ae_all_iff.mpr fun j ↦ hlink_ae j i
    filter_upwards [hall_j, hrelBS_ae i] with ω hω_link hω_bs
    have harr_lim :
        Tendsto (fun T : ℕ ↦ net.empRelayArrivalRate s Δ T ω i) atTop
          (𝓝 (net.stationaryRelayArrival πReal rp i)) := by
      have heq_arr : (fun T : ℕ ↦ net.empRelayArrivalRate s Δ T ω i) =
          fun T : ℕ ↦ ∑ j ∈ Finset.univ.erase i, net.empLinkRate s Δ T ω j i :=
        funext fun T ↦ net.empRelayArrivalRate_eq_sum_empLinkRate s Δ T ω i
      have hlim_sum := tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ hω_link j
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase i, ∑ s₀ : Fin S_card, ∑ k : Fin M,
            πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k j i) =
            net.stationaryRelayArrival πReal rp i := by
        rw [D2DNetwork.stationaryRelayArrival_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rwa [← heq_arr, hsum_eq] at hlim_sum
    rw [D2DNetwork.avgRelayArrivalRate_def, harr_lim.limsup_eq,
      D2DNetwork.avgRelayBSRate_def, hω_bs.liminf_eq]
    exact hrel i
  have hrel_lit_ae : ∀ i : Fin N, ∀ᵐ ω ∂P,
      ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω j i ≤ net.avgRelayBSRate s Δ ω i :=
    fun i ↦ by
      have hall_j : ∀ᵐ ω ∂P, ∀ j : Fin N,
          Tendsto (fun T : ℕ ↦ net.empLinkRate s Δ T ω j i) atTop
            (𝓝 (∑ s₀ : Fin S_card, ∑ k : Fin M,
              πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k j i)) :=
        ae_all_iff.mpr fun j ↦ hlink_ae j i
      filter_upwards [hall_j, hrelBS_ae i] with ω hω_link hω_bs
      simp_rw [D2DNetwork.avgLinkRate_def, fun j ↦ (hω_link j).liminf_eq]
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase i, ∑ s₀ : Fin S_card, ∑ k : Fin M,
            πReal s₀ * rp.w s₀ k * net.rateD2D s₀ k j i) =
            net.stationaryRelayArrival πReal rp i := by
        rw [D2DNetwork.stationaryRelayArrival_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hsum_eq, D2DNetwork.avgRelayBSRate_def, hω_bs.liminf_eq]
      exact hrel i
  refine ⟨(ℕ → Ω0), inferInstance, P, inferInstance, s, hs_meas, hs_indep, hs_law, Δ, ?_, ?_⟩
  · rw [D2DNetwork.isRateStable_iff, D2DNetwork.isFeasible_iff]
    exact ⟨hlam0, hpow_ae, hown_ae, hrel_ae⟩
  · rw [D2DNetwork.isRateStableLiteral_iff, D2DNetwork.isFeasible_iff]
    exact ⟨hlam0, hpow_ae, hown_ae, hrel_lit_ae⟩

/-! ### 4. System stability region under IID topology evolution (Theorem 1) -/

/-- Exact characterization of the intrinsic IID system stability region:
`net.systemStabilityRegionIID π` coincides with `net.lambdaIID (fun s ↦ (π s).toReal)`. -/
theorem D2DNetwork.systemStabilityRegionIID_eq_lambdaIID {N S_card M : ℕ}
    (net : D2DNetwork N S_card M) (π : PMF (Fin S_card)) :
    net.systemStabilityRegionIID π = net.lambdaIID (fun s ↦ (π s).toReal) := by
  ext lam
  constructor
  · intro hlam
    rw [D2DNetwork.mem_systemStabilityRegionIID_iff] at hlam
    rcases hlam with ⟨Ω', _, P, _, s, hs_meas, hs_indep, hs_law, Δ, hΔ⟩
    exact net.systemStabilityRegion_subset_lambdaIID hs_meas hs_indep hs_law
      ((net.mem_systemStabilityRegion_iff P s lam).mpr ⟨Δ, hΔ⟩)
  · intro hlam
    obtain ⟨Ω', hM, P, hP, s, hs_meas, hs_indep, hs_law, Δ, hΔ, _⟩ :=
      net.exists_rateStable_stationaryRandomized π hlam
    rw [D2DNetwork.mem_systemStabilityRegionIID_iff]
    exact ⟨Ω', hM, P, hP, s, hs_meas, hs_indep, hs_law, Δ, hΔ⟩

/-! ### 5. Equivalence of `IsRateStable` and `IsRateStableLiteral` under link convergence -/

/-- When empirical D2D link rates converge almost surely, the `limsup` incoming relay condition in
`IsRateStable` is equivalent to the `∑ liminf` incoming relay condition in `IsRateStableLiteral`. -/
theorem D2DNetwork.isRateStable_iff_isRateStableLiteral_of_tendsto {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (lam : Fin N → ℝ)
    (htend : ∀ i j, ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun T ↦ net.empLinkRate s Δ T ω i j) atTop (𝓝 l)) :
    net.IsRateStable P s Δ lam ↔ net.IsRateStableLiteral P s Δ lam := by
  have heq_ae : ∀ i : Fin N, ∀ᵐ ω ∂P,
      net.avgRelayArrivalRate s Δ ω i = ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω j i :=
    fun i ↦ by
      have hall_j : ∀ᵐ ω ∂P, ∀ j : Fin N, ∃ l : ℝ,
          Tendsto (fun T ↦ net.empLinkRate s Δ T ω j i) atTop (𝓝 l) :=
        ae_all_iff.mpr fun j ↦ htend j i
      filter_upwards [hall_j] with ω hω
      choose l hl using hω
      have harr_lim :
          Tendsto (fun T ↦ net.empRelayArrivalRate s Δ T ω i) atTop
            (𝓝 (∑ j ∈ Finset.univ.erase i, l j)) := by
        have heq_arr : (fun T ↦ net.empRelayArrivalRate s Δ T ω i) =
            fun T ↦ ∑ j ∈ Finset.univ.erase i, net.empLinkRate s Δ T ω j i :=
          funext fun T ↦ net.empRelayArrivalRate_eq_sum_empLinkRate s Δ T ω i
        rw [heq_arr]
        exact tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ hl j
      rw [D2DNetwork.avgRelayArrivalRate_def, harr_lim.limsup_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [D2DNetwork.avgLinkRate_def, (hl j).liminf_eq]
  rw [D2DNetwork.isRateStable_iff, D2DNetwork.isRateStableLiteral_iff]
  constructor
  · rintro ⟨hlam0, hfeas, hown, hrel⟩
    refine ⟨hlam0, hfeas, hown, fun i ↦ ?_⟩
    filter_upwards [hrel i, heq_ae i] with ω h1 h2
    rwa [← h2]
  · rintro ⟨hlam0, hfeas, hown, hrel⟩
    refine ⟨hlam0, hfeas, hown, fun i ↦ ?_⟩
    filter_upwards [hrel i, heq_ae i] with ω h1 h2
    rwa [h2]

end Papers.arxiv_1808_03881

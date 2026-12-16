/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.AffineComplexity
public import Papers.arxiv_1810_11158.UniformToNormal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# From Many Dimensions to One: Univariate Lower Bounds (Section 4)

This module formalizes Proposition 4.1, Lemma 4.1, and Theorem 4.1 (Appendices A.8–A.9) of
`arXiv:1810.11158v1`:

- **Proposition 4.1 (`piecewiseaffinecdf`)**: if `f : ℝ → ℝ` is continuous and piecewise affine
  on `[0, 1]` with `N_A` pieces, then `cdf (uniformUnit.map f)` is piecewise affine on `ℝ` with
  at most `N_A + 2` pieces. Also includes `piecewiseaffinecdf_discontinuous_counterexample`
  showing that a discontinuous 2-piece map can induce a 5-piece CDF.
- **Lemma 4.1 (`affineapproxbound`)**: for any `a < b`, there exists a constant `K > 0` such that
  every univariate piecewise affine function `f` with `N_A ≥ 1` pieces satisfies
  `∫⁻ x in [a, b], ‖Φ(x) - f(x)‖ₑ ≥ K / N_A^4` (proved directly via a second-difference curvature
  bound yielding the stronger `K / N_A^3` rate without external dependencies).
- **Theorem 4.1 (`uniform_to_normal_lower_bound`, `uniform_to_normal_nodes_lower_bound`)**:
  any ReLU generative network `Φ : ℝ → ℝ` with at most `N` total nodes pushing `U([0, 1])` to
  approximate `N(0, 1)` incurs Wasserstein-1 error `≥ K' * exp (-4 N)`, so accuracy `ε` requires
  `Ω(log(1/ε))` total nodes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 1. Proposition 4.1 (`piecewiseaffinecdf`): CDF of a Piecewise Affine Pushforward -/

/-- Any continuous piecewise affine function on `[a, b]` (`a ≤ b`) with `k ≥ 1` convex pieces
admits an ordered partition `a = t 0 ≤ t 1 ≤ ... ≤ t k = b` such that `f` is affine on every
closed subinterval `[t i, t (i + 1)]`. -/
private lemma exists_ordered_affine_partition {f : ℝ → ℝ} :
    ∀ (k : ℕ) {a b : ℝ}, a ≤ b → ContinuousOn f (Set.Icc a b) →
      (∃ pieces : Fin k → Set ℝ,
        (∀ i, Convex ℝ (pieces i)) ∧
        Set.Icc a b ⊆ ⋃ i, pieces i ∧
        ∀ i, ∃ m c : ℝ, ∀ x ∈ pieces i, f x = m * x + c) →
      ∃ t : Fin (k + 1) → ℝ,
        t 0 = a ∧ t ⟨k, Nat.lt_succ_self k⟩ = b ∧
        Monotone t ∧
        ∀ i : Fin k, ∃ m c : ℝ, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), f x = m * x + c
  | 0, a, b, hab, _, ⟨pieces, _, hcov, _⟩ => by
      have ha : a ∈ (⋃ i : Fin 0, pieces i) := hcov ⟨le_rfl, hab⟩
      simp at ha
  | 1, a, b, hab, _, ⟨pieces, _, hcov, haff⟩ => by
      obtain ⟨m, c, hmc⟩ := haff 0
      refine ⟨![a, b], rfl, rfl, ?_, fun i ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i
        refine ⟨m, c, fun x hx ↦ hmc x ?_⟩
        have hx' : x ∈ (⋃ j : Fin 1, pieces j) := hcov hx
        simpa using hx'
  | k + 2, a, b, hab, hcont, ⟨pieces, hconv, hcov, haff⟩ => by
      have ha_cov : a ∈ ⋃ i : Fin (k + 2), pieces i := hcov ⟨le_rfl, hab⟩
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ha_cov
      obtain ⟨m₀, c₀, hmc₀⟩ := haff i₀
      let S₀ : Set ℝ := pieces i₀ ∩ Set.Icc a b
      have hS₀_ne : S₀.Nonempty := ⟨a, hi₀, le_rfl, hab⟩
      have hS₀_bdd : BddAbove S₀ := ⟨b, fun _ hx ↦ hx.2.2⟩
      set c_pt : ℝ := sSup S₀
      have ha_le_c : a ≤ c_pt := le_csSup hS₀_bdd ⟨hi₀, le_rfl, hab⟩
      have hc_le_b : c_pt ≤ b := csSup_le hS₀_ne fun _ hx ↦ hx.2.2
      -- `f` agrees with `m₀ x + c₀` on `[a, c_pt]` by convexity of `pieces i₀` and continuity
      have hf_ac : ∀ x ∈ Set.Icc a c_pt, f x = m₀ * x + c₀ := by
        intro x hx
        rcases hx.2.eq_or_lt with rfl | hlt
        · -- `x = c_pt`: approximate from below in `S₀`
          by_cases hmem : c_pt ∈ S₀
          · exact hmc₀ c_pt hmem.1
          · -- There is a sequence in `S₀` converging to `c_pt`
            have hseq : ∀ n : ℕ, ∃ y ∈ S₀, c_pt - ((n : ℝ) + 1)⁻¹ < y := fun n ↦
              exists_lt_of_lt_csSup hS₀_ne
                (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
            choose y hyS hygt using hseq
            have hyle : ∀ n, y n ≤ c_pt := fun n ↦ le_csSup hS₀_bdd (hyS n)
            have htend_y : Filter.Tendsto y Filter.atTop (nhds c_pt) := by
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le
                (g := fun n : ℕ ↦ c_pt - ((n : ℝ) + 1)⁻¹) (h := fun _ ↦ c_pt) ?_ tendsto_const_nhds
                (fun n ↦ (hygt n).le) hyle
              have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub hinv
            have hfy : Filter.Tendsto (fun n ↦ f (y n)) Filter.atTop (nhds (f c_pt)) := by
              have hwithin : Filter.Tendsto y Filter.atTop (nhdsWithin c_pt (Set.Icc a b)) :=
                tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y htend_y
                  (Filter.Eventually.of_forall fun n ↦ (hyS n).2)
              exact (hcont c_pt ⟨ha_le_c, hc_le_b⟩).tendsto.comp hwithin
            have haff_y : Filter.Tendsto (fun n ↦ m₀ * y n + c₀) Filter.atTop
                (nhds (m₀ * c_pt + c₀)) :=
              ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.comp
                htend_y
            have heq_y : (fun n ↦ f (y n)) = fun n ↦ m₀ * y n + c₀ :=
              funext fun n ↦ hmc₀ (y n) (hyS n).1
            rw [heq_y] at hfy
            exact tendsto_nhds_unique hfy haff_y
        · -- `a ≤ x < c_pt`: find `y ∈ S₀` with `x < y`, then `x ∈ [a, y] ⊆ pieces i₀`
          obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hS₀_ne hlt
          have hx_in : x ∈ pieces i₀ := by
            have hseg := (hconv i₀).ordConnected
            exact hseg.out hi₀ hyS.1 ⟨hx.1, hxy.le⟩
          exact hmc₀ x hx_in
      -- If `c_pt = b`, we are done immediately with constant tail `b`
      by_cases hcb : c_pt = b
      · refine ⟨fun i ↦ if i = 0 then a else b, rfl, by simp, ?_, fun i ↦ ?_⟩
        · intro i j hij
          by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all
        · refine ⟨m₀, c₀, fun x hx ↦ hf_ac x ⟨?_, ?_⟩⟩
          · by_cases hi : i.castSucc = 0
            · simpa [hi] using hx.1
            · simp only [hi, ↓reduceIte] at hx; exact hab.trans hx.1
          · have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
            rw [hcb]; simpa [hne] using hx.2
      · -- `c_pt < b`: every `x ∈ (c_pt, b]` is covered by `{pieces j | j ≠ i₀}`
        have hc_lt_b : c_pt < b := lt_of_le_of_ne hc_le_b hcb
        let remEquiv : Fin (k + 1) ≃ {j : Fin (k + 2) // j ≠ i₀} :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        -- Some remaining piece `j₁` has points arbitrarily close to `c_pt` from the right
        have hnear : ∃ r₁ : Fin (k + 1), ∀ δ > 0,
            ∃ y ∈ pieces (remEquiv r₁).val ∩ Set.Ioc c_pt b, y < c_pt + δ := by
          by_contra hnone
          push Not at hnone
          choose δ hδ_pos hδ_bd using hnone
          let δs : Finset ℝ := Finset.univ.image δ
          have hδs_ne : δs.Nonempty := ⟨δ 0, Finset.mem_image_of_mem δ (Finset.mem_univ 0)⟩
          set δ_min : ℝ := min (b - c_pt) (δs.min' hδs_ne)
          have hδ_min_pos : 0 < δ_min := by
            refine lt_min (sub_pos.mpr hc_lt_b) ?_
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.min'_mem δs hδs_ne)
            rw [← hr]; exact hδ_pos r
          set y₀ : ℝ := c_pt + δ_min / 2
          have hy₀_eq : y₀ = c_pt + δ_min / 2 := rfl
          have hy₀_mem : y₀ ∈ Set.Icc a b :=
            ⟨by linarith, by linarith [min_le_left (b - c_pt) (δs.min' hδs_ne)]⟩
          have hy₀_not_i₀ : y₀ ∉ pieces i₀ := fun hmem ↦ by
            have hle : y₀ ≤ c_pt := le_csSup hS₀_bdd ⟨hmem, hy₀_mem⟩
            linarith
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hy₀_mem)
          have hj_ne : j ≠ i₀ := fun heq ↦ hy₀_not_i₀ (heq ▸ hj)
          set r := remEquiv.symm ⟨j, hj_ne⟩
          have hr_val : (remEquiv r).val = j := by simp [r]
          have hge := hδ_bd r y₀ ⟨hr_val.symm ▸ hj, by linarith, hy₀_mem.2⟩
          have hle_δ : δ_min ≤ δ r :=
            (min_le_right _ _).trans (Finset.min'_le δs (δ r)
              (Finset.mem_image_of_mem δ (Finset.mem_univ r)))
          linarith
        obtain ⟨r₁, hr₁⟩ := hnear
        let pieces' : Fin (k + 1) → Set ℝ := fun r ↦
          if r = r₁ then insert c_pt (pieces (remEquiv r).val ∩ Set.Icc c_pt b)
          else pieces (remEquiv r).val ∩ Set.Icc c_pt b
        have hconv' : ∀ r, Convex ℝ (pieces' r) := fun r ↦ by
          dsimp only [pieces']
          split_ifs with hr
          · rw [hr, convex_iff_ordConnected]
            refine Set.ordConnected_iff.mpr fun x hx y hy hxy z hz ↦ ?_
            rcases hx with rfl | hx_in
            · rcases hy with rfl | hy_in
              · left; linarith [hz.1, hz.2]
              · rcases hz.1.eq_or_lt with rfl | hcz
                · left; rfl
                · right
                  obtain ⟨w, ⟨hw_p, hw_gt, hw_le⟩, hw_lt⟩ := hr₁ (z - c_pt) (sub_pos.mpr hcz)
                  have hw_lt_z : w < z := by linarith
                  refine ⟨(hconv (remEquiv r₁).val).ordConnected.out hw_p hy_in.1
                    ⟨hw_lt_z.le, hz.2⟩, hz.1, hz.2.trans hy_in.2.2⟩
            · rcases hy with rfl | hy_in
              · have hxc : c_pt ≤ x := hx_in.2.1
                left; linarith [hz.1, hz.2]
              · right
                exact ⟨(hconv (remEquiv r₁).val).ordConnected.out hx_in.1 hy_in.1 hz,
                  hx_in.2.1.trans hz.1, hz.2.trans hy_in.2.2⟩
          · exact (hconv (remEquiv r).val).inter (convex_Icc c_pt b)
        have hcov' : Set.Icc c_pt b ⊆ ⋃ r : Fin (k + 1), pieces' r := by
          intro x hx
          rcases hx.1.eq_or_lt with rfl | hgt
          · exact Set.mem_iUnion.mpr ⟨r₁, by simp [pieces']⟩
          · have hx_not_i₀ : x ∉ pieces i₀ := fun hmem ↦ by
              have hle : x ≤ c_pt := le_csSup hS₀_bdd ⟨hmem, ha_le_c.trans hx.1, hx.2⟩
              linarith
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ⟨ha_le_c.trans hx.1, hx.2⟩)
            have hj_ne : j ≠ i₀ := fun heq ↦ hx_not_i₀ (heq ▸ hj)
            set r := remEquiv.symm ⟨j, hj_ne⟩
            refine Set.mem_iUnion.mpr ⟨r, ?_⟩
            have hmem : x ∈ pieces (remEquiv r).val ∩ Set.Icc c_pt b := by
              have : (remEquiv r).val = j := by simp [r]
              exact ⟨this.symm ▸ hj, hx⟩
            dsimp only [pieces']
            split_ifs
            · exact Or.inr hmem
            · exact hmem
        have haff' : ∀ r : Fin (k + 1), ∃ m c : ℝ, ∀ x ∈ pieces' r, f x = m * x + c := by
          intro r
          obtain ⟨m, c, hmc⟩ := haff (remEquiv r).val
          refine ⟨m, c, fun x hx ↦ ?_⟩
          dsimp only [pieces'] at hx
          split_ifs at hx with hr
          · rcases hx with rfl | hx_in
            · -- `x = c_pt` for `r = r₁`: pass to limit from the right using `hr₁`
              have hseq : ∀ n : ℕ, ∃ y ∈ pieces (remEquiv r₁).val ∩ Set.Ioc c_pt b,
                  y < c_pt + ((n : ℝ) + 1)⁻¹ := fun n ↦ hr₁ _ (inv_pos.mpr (by positivity))
              choose y hyS hylt using hseq
              have htend_y : Filter.Tendsto y Filter.atTop (nhds c_pt) := by
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le
                  (g := fun _ ↦ c_pt) (h := fun n : ℕ ↦ c_pt + ((n : ℝ) + 1)⁻¹)
                  tendsto_const_nhds ?_ (fun n ↦ (hyS n).2.1.le) (fun n ↦ (hylt n).le)
                have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
                  tendsto_inv_atTop_zero.comp
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa using tendsto_const_nhds.add hinv
              have hfy : Filter.Tendsto (fun n ↦ f (y n)) Filter.atTop (nhds (f c_pt)) := by
                have hwithin : Filter.Tendsto y Filter.atTop (nhdsWithin c_pt (Set.Icc a b)) :=
                  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y htend_y
                    (Filter.Eventually.of_forall fun n ↦
                      ⟨ha_le_c.trans (hyS n).2.1.le, (hyS n).2.2⟩)
                exact (hcont c_pt ⟨ha_le_c, hc_le_b⟩).tendsto.comp hwithin
              have haff_y : Filter.Tendsto (fun n ↦ m * y n + c) Filter.atTop
                  (nhds (m * c_pt + c)) :=
                ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto
                  |>.comp htend_y
              have heq_y : (fun n ↦ f (y n)) = fun n ↦ m * y n + c :=
                funext fun n ↦ hmc (y n) (hr ▸ (hyS n).1)
              rw [heq_y] at hfy
              exact tendsto_nhds_unique hfy haff_y
            · exact hmc x hx_in.1
          · exact hmc x hx.1
        obtain ⟨s, hs0, hsend, hs_mono, hs_aff⟩ :=
          exists_ordered_affine_partition (k + 1) hc_lt_b.le
            (hcont.mono (Set.Icc_subset_Icc_left ha_le_c)) ⟨pieces', hconv', hcov', haff'⟩
        -- Prepend `a` to `s`
        have hcons_end :
            (Fin.cons a s : Fin (k + 3) → ℝ) ⟨k + 2, Nat.lt_succ_self (k + 2)⟩ = b := by
          have hidx : (⟨k + 2, Nat.lt_succ_self (k + 2)⟩ : Fin (k + 3)) =
              Fin.succ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
          rw [hidx]
          exact (Fin.cons_succ (α := fun _ ↦ ℝ) a s ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).trans hsend
        refine ⟨Fin.cons a s, rfl, hcons_end, ?_, fun i ↦ ?_⟩
        · intro i j hij
          revert hij
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · refine Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ ?_) j
            simpa using ha_le_c.trans (hs0 ▸ hs_mono (Fin.zero_le j'))
          · refine Fin.cases (fun h ↦ by simp at h) (fun j' h ↦ ?_) j
            exact hs_mono (Fin.succ_le_succ_iff.mp h)
        · refine Fin.cases ?_ (fun i' ↦ ?_) i
          · refine ⟨m₀, c₀, fun x hx ↦ hf_ac x ?_⟩
            simpa [hs0] using hx
          · simpa using hs_aff i'

/-- CDF contribution of a single affine segment `x ↦ m x + c` on `[u, v]` (`u ≤ v`):
`y ↦ (volume ({t ∈ [u, v] | m * t + c ≤ y})).toReal` is affine on any interval disjoint from
`{m u + c, m v + c}` in its interior. -/
private lemma segment_measure_affine_on_Ico {u v m c z₁ z₂ : ℝ} (huv : u ≤ v)
    (_hz : z₁ < z₂)
    (hno1 : ¬ (z₁ < m * u + c ∧ m * u + c < z₂))
    (hno2 : ¬ (z₁ < m * v + c ∧ m * v + c < z₂)) :
    ∃ α β : ℝ, ∀ y ∈ Set.Ico z₁ z₂,
      (volume ({t ∈ Set.Icc u v | m * t + c ≤ y})).toReal = α * y + β := by
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · -- Decreasing: `m * v + c ≤ m * u + c`
    have hlo_le : m * v + c ≤ m * u + c := by nlinarith
    by_cases h1 : m * u + c ≤ z₁
    · -- All points satisfy `m t + c ≤ y`
      refine ⟨0, v - u, fun y hy ↦ ?_⟩
      have hset : {t ∈ Set.Icc u v | m * t + c ≤ y} = Set.Icc u v := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
        intro ht; nlinarith [hy.1]
      rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]; ring
    · push Not at h1
      have hge1 : z₂ ≤ m * u + c := not_lt.mp fun hlt ↦ hno1 ⟨h1, hlt⟩
      by_cases h2 : z₂ ≤ m * v + c
      · -- No points (or at most endpoint `v`) satisfy `m t + c ≤ y`
        refine ⟨0, 0, fun y hy ↦ ?_⟩
        have hsub : {t ∈ Set.Icc u v | m * t + c ≤ y} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨ht, hle⟩; nlinarith [hy.2]
        rw [hsub, measure_empty, ENNReal.toReal_zero]; ring
      · push Not at h2
        have hle2 : m * v + c ≤ z₁ := not_lt.mp fun hlt ↦ hno2 ⟨hlt, h2⟩
        -- Active interval: `m * v + c ≤ z₁ ≤ y < z₂ ≤ m * u + c`, so `{...} = [(y - c) / m, v]`
        refine ⟨-m⁻¹, v + c / m, fun y hy ↦ ?_⟩
        have ht_lo : u ≤ (y - c) / m := by
          rw [le_div_iff_of_neg hm_neg]; nlinarith [hy.2]
        have ht_hi : (y - c) / m ≤ v := by
          rw [div_le_iff_of_neg hm_neg]; nlinarith [hy.1]
        have hset : {t ∈ Set.Icc u v | m * t + c ≤ y} = Set.Icc ((y - c) / m) v := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · intro ⟨⟨_, htv⟩, hle⟩
            exact ⟨(div_le_iff_of_neg hm_neg).mpr (by linarith), htv⟩
          · intro ⟨h1', h2'⟩
            exact ⟨⟨ht_lo.trans h1', h2'⟩, by
              have := (div_le_iff_of_neg hm_neg).mp h1'; linarith⟩
        rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht_hi)]
        field_simp [hm_neg.ne]
        ring
  · -- Constant: `m = 0`
    simp only [zero_mul, zero_add] at hno1 ⊢
    by_cases hc : c ≤ z₁
    · refine ⟨0, v - u, fun y hy ↦ ?_⟩
      have hset : {t ∈ Set.Icc u v | c ≤ y} = Set.Icc u v := by
        ext t; simp [le_trans hc hy.1]
      rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]; ring
    · push Not at hc
      have hge : z₂ ≤ c := not_lt.mp fun hlt ↦ hno1 ⟨hc, hlt⟩
      refine ⟨0, 0, fun y hy ↦ ?_⟩
      have hset : {t ∈ Set.Icc u v | c ≤ y} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨_, hle⟩; linarith [hy.2]
      rw [hset, measure_empty, ENNReal.toReal_zero]; ring
  · -- Increasing: `m * u + c ≤ m * v + c`
    by_cases h1 : m * v + c ≤ z₁
    · refine ⟨0, v - u, fun y hy ↦ ?_⟩
      have hset : {t ∈ Set.Icc u v | m * t + c ≤ y} = Set.Icc u v := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
        intro ht; nlinarith [hy.1]
      rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]; ring
    · push Not at h1
      have hge1 : z₂ ≤ m * v + c := not_lt.mp fun hlt ↦ hno2 ⟨h1, hlt⟩
      by_cases h2 : z₂ ≤ m * u + c
      · refine ⟨0, 0, fun y hy ↦ ?_⟩
        have hsub : {t ∈ Set.Icc u v | m * t + c ≤ y} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨ht, hle⟩; nlinarith [hy.2]
        rw [hsub, measure_empty, ENNReal.toReal_zero]; ring
      · push Not at h2
        have hle2 : m * u + c ≤ z₁ := not_lt.mp fun hlt ↦ hno1 ⟨hlt, h2⟩
        refine ⟨m⁻¹, -(c / m + u), fun y hy ↦ ?_⟩
        have ht_lo : u ≤ (y - c) / m := by
          rw [le_div_iff₀ hm_pos]; nlinarith [hy.1]
        have ht_hi : (y - c) / m ≤ v := by
          rw [div_le_iff₀ hm_pos]; nlinarith [hy.2]
        have hset : {t ∈ Set.Icc u v | m * t + c ≤ y} = Set.Icc u ((y - c) / m) := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · intro ⟨⟨htu, _⟩, hle⟩
            exact ⟨htu, (le_div_iff₀ hm_pos).mpr (by linarith)⟩
          · intro ⟨h1', h2'⟩
            exact ⟨⟨h1', h2'.trans ht_hi⟩, by
              have := (le_div_iff₀ hm_pos).mp h2'; linarith⟩
        rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht_lo)]
        field_simp [hm_pos.ne']
        ring

/-- **Proposition 4.1 (`piecewiseaffinecdf`)**: For any continuous piecewise affine function
`f : ℝ → ℝ` on `[0, 1]` with `N_A` pieces, the CDF of the pushforward distribution
`f # U([0, 1])` is piecewise affine on `ℝ` with at most `N_A + 2` pieces. -/
theorem piecewiseaffinecdf {f : ℝ → ℝ} {N_A : ℕ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hf_meas : Measurable f)
    (hf_pa : IsPiecewiseAffine1D f (Set.Icc 0 1) N_A) :
    IsPiecewiseAffine1D (cdf (uniformUnit.map f)) Set.univ (N_A + 2) := by
  obtain ⟨k, hk_le, pieces, hconv, hcov, haff⟩ := hf_pa
  obtain ⟨t, ht0, htk, ht_mono, ht_aff⟩ :=
    exists_ordered_affine_partition k zero_le_one hf_cont ⟨pieces, hconv, hcov, haff⟩
  choose m_seg c_seg hmc_seg using ht_aff
  -- Collect the `k + 1` knot values `f (t j)` and sort them
  let knotVals : Fin (k + 1) → ℝ := fun j ↦ f (t j)
  let σ := Tuple.sort knotVals
  let z : Fin (k + 1) → ℝ := knotVals ∘ σ
  have hz_mono : Monotone z := Tuple.monotone_sort knotVals
  -- Build the `k + 2` convex intervals covering `ℝ`:
  -- `0 => Iio (z 0)`, `j + 1` (`j < k`) `=> Ico (z j) (z (j + 1))`, `k + 1 => Ici (z k)`
  let zPieces : Fin (k + 2) → Set ℝ := fun idx ↦
    if h0 : idx.val = 0 then Set.Iio (z 0)
    else if hk : idx.val = k + 1 then Set.Ici (z ⟨k, Nat.lt_succ_self k⟩)
    else Set.Ico (z ⟨idx.val - 1, by omega⟩) (z ⟨idx.val, by omega⟩)
  -- Express `cdf (uniformUnit.map f) y` as the sum over the `k` segments `[t i, t (i + 1)]`
  have hcdf_sum : ∀ y : ℝ,
      cdf (uniformUnit.map f) y =
        ∑ i : Fin k, (volume ({x ∈ Set.Icc (t i.castSucc) (t i.succ) |
          m_seg i * x + c_seg i ≤ y})).toReal := by
    intro y
    have hprob : IsProbabilityMeasure (uniformUnit.map f) :=
      ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [ProbabilityTheory.cdf_eq_real, Measure.real,
      Measure.map_apply hf_meas measurableSet_Iic, uniformUnit_def,
      Measure.restrict_apply (measurableSet_Iic.preimage hf_meas)]
    -- Split `[0, 1] = ⋃ i, [t i, t (i + 1)]` modulo finite overlaps `{t i}` (measure 0!)
    let S : Fin k → Set ℝ := fun i ↦
      {x ∈ Set.Icc (t i.castSucc) (t i.succ) | f x ≤ y}
    let S_open : Fin k → Set ℝ := fun i ↦
      {x ∈ Set.Ioo (t i.castSucc) (t i.succ) | f x ≤ y}
    have hS_meas : ∀ i : Fin k, MeasurableSet (S i) := fun i ↦
      measurableSet_Icc.inter (measurableSet_Iic.preimage hf_meas)
    have hS_open_meas : ∀ i : Fin k, MeasurableSet (S_open i) := fun i ↦
      measurableSet_Ioo.inter (measurableSet_Iic.preimage hf_meas)
    have hS_ae : ∀ i : Fin k, volume (S i) = volume (S_open i) := fun i ↦ by
      apply le_antisymm
      · have hsub : S i ⊆ S_open i ∪ {t i.castSucc, t i.succ} := by
          intro x ⟨hxI, hfx⟩
          rcases hxI.1.eq_or_lt with rfl | h1
          · exact Or.inr (Or.inl rfl)
          · rcases hxI.2.eq_or_lt with rfl | h2
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨⟨h1, h2⟩, hfx⟩
        calc volume (S i) ≤ volume (S_open i ∪ {t i.castSucc, t i.succ}) := measure_mono hsub
          _ ≤ volume (S_open i) + volume ({t i.castSucc, t i.succ} : Set ℝ) := measure_union_le _ _
          _ = volume (S_open i) + 0 := by
              congr 1
              exact (Set.toFinite ({t i.castSucc, t i.succ} : Set ℝ)).measure_zero volume
          _ = volume (S_open i) := add_zero _
      · exact measure_mono fun x hx ↦ ⟨Set.Ioo_subset_Icc_self hx.1, hx.2⟩
    have hdisj_open : Pairwise (Function.onFun Disjoint S_open) := by
      intro i₁ i₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t i₁.succ ≤ t i₂.castSucc := ht_mono (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [hx₁.1.2, hx₂.1.1]
      · have hle : t i₂.succ ≤ t i₁.castSucc := ht_mono (Fin.succ_le_castSucc_iff.mpr hgt)
        linarith [hx₂.1.2, hx₁.1.1]
    have hvol_eq : volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) = ∑ i : Fin k, volume (S i) := by
      have hsub_u : (⋃ i : Fin k, S_open i) ⊆ f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 := by
        refine Set.iUnion_subset fun i x hx ↦ ⟨hx.2, ?_, ?_⟩
        · exact (ht0 ▸ ht_mono (Fin.zero_le i.castSucc)).trans hx.1.1.le
        · exact hx.1.2.le.trans (htk ▸ ht_mono (Fin.le_last i.succ))
      have hcov_u : f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 ⊆
          (⋃ i : Fin k, S_open i) ∪ Set.range t := by
        intro x ⟨hfx, hx0, hx1⟩
        by_cases hrt : x ∈ Set.range t
        · exact Or.inr hrt
        · left
          -- Find the largest index `j` with `t j < x`; then `x ∈ (t j, t (j + 1))`
          let lower : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ t j ≤ x
          have hlow_ne : lower.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht0.symm ▸ hx0⟩⟩
          set j_max := lower.max' hlow_ne
          have hj_le : t j_max ≤ x := (Finset.mem_filter.mp (Finset.max'_mem lower hlow_ne)).2
          have hj_lt : t j_max < x := lt_of_le_of_ne hj_le fun heq ↦ hrt ⟨j_max, heq⟩
          have hj_lt_k : j_max.val < k := by
            by_contra hge
            have hlast : j_max = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext (by dsimp; have := j_max.isLt; omega)
            rw [hlast, htk] at hj_lt; linarith
          let i : Fin k := ⟨j_max.val, hj_lt_k⟩
          refine Set.mem_iUnion.mpr ⟨i, ⟨?_, ?_⟩, hfx⟩
          · exact hj_lt
          · have hnot : ¬ (t i.succ ≤ x) := fun hle ↦ by
              have hmem : i.succ ∈ lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
              have := Finset.le_max' lower i.succ hmem
              change j_max.val + 1 ≤ j_max.val at this
              omega
            exact lt_of_not_ge hnot
      have hge : ∑ i : Fin k, volume (S_open i) ≤
          volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) := by
        calc ∑ i : Fin k, volume (S_open i)
            = ∑' i : Fin k, volume (S_open i) := (tsum_fintype _).symm
          _ = volume (⋃ i : Fin k, S_open i) := (measure_iUnion hdisj_open hS_open_meas).symm
          _ ≤ volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub_u
      have hle : volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) ≤ ∑ i : Fin k, volume (S_open i) := by
        calc volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1)
            ≤ volume ((⋃ i : Fin k, S_open i) ∪ Set.range t) := measure_mono hcov_u
          _ ≤ volume (⋃ i : Fin k, S_open i) + volume (Set.range t) := measure_union_le _ _
          _ = volume (⋃ i : Fin k, S_open i) + 0 := by
              congr 1; exact (Set.finite_range t).measure_zero volume
          _ = ∑ i : Fin k, volume (S_open i) := by
              rw [add_zero, measure_iUnion hdisj_open hS_open_meas, tsum_fintype]
      have heq_open := le_antisymm hle hge
      rw [heq_open]
      exact Finset.sum_congr rfl fun i _ ↦ (hS_ae i).symm
    rw [hvol_eq, ENNReal.toReal_sum fun i _ ↦ by
      have hsub : S i ⊆ Set.Icc (t i.castSucc) (t i.succ) := fun _ hx ↦ hx.1
      exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono hsub)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ext x
    simp only [S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, (hmc_seg i x hx).symm ▸ hle⟩,
      fun ⟨hx, hle⟩ ↦ ⟨hx, (hmc_seg i x hx) ▸ hle⟩⟩
  refine ⟨k + 2, by omega, zPieces, ?_, ?_, ?_⟩
  · -- Convexity of each `zPieces idx`
    intro idx
    dsimp only [zPieces]
    split_ifs
    · exact convex_Iio _
    · exact convex_Ici _
    · exact convex_Ico _ _
  · -- Coverage of `Set.univ`
    intro y _
    refine Set.mem_iUnion.mpr ?_
    by_cases hlt0 : y < z 0
    · exact ⟨0, by simp [zPieces, hlt0]⟩
    · push Not at hlt0
      by_cases hgek : z ⟨k, Nat.lt_succ_self k⟩ ≤ y
      · exact ⟨⟨k + 1, by omega⟩, by simp [zPieces, hgek]⟩
      · push Not at hgek
        let leSet : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ z j ≤ y
        have hne : leSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hlt0⟩⟩
        set j_max := leSet.max' hne
        have hj_le : z j_max ≤ y := (Finset.mem_filter.mp (Finset.max'_mem leSet hne)).2
        have hj_lt_k : j_max.val < k := by
          by_contra hge
          have hlast : j_max = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (by dsimp; have := j_max.isLt; omega)
          rw [hlast] at hj_le; linarith
        refine ⟨⟨j_max.val + 1, by omega⟩, ?_⟩
        have h1 : j_max.val + 1 ≠ 0 := by omega
        have h2 : j_max.val + 1 ≠ k + 1 := by omega
        simp only [zPieces, h1, h2, ↓reduceDIte, Nat.add_sub_cancel, Set.mem_Ico]
        refine ⟨hj_le, ?_⟩
        by_contra hge_next
        push Not at hge_next
        have hmem : (⟨j_max.val + 1, by omega⟩ : Fin (k + 1)) ∈ leSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_next⟩
        have := Finset.le_max' leSet _ hmem
        change j_max.val + 1 ≤ j_max.val at this
        omega
  · -- Affineness of `cdf (uniformUnit.map f)` on each `zPieces idx`
    intro idx
    dsimp only [zPieces]
    split_ifs with h0 hk_top
    · -- `Iio (z 0)`: CDF is identically `0`!
      refine ⟨0, 0, fun y hy ↦ ?_⟩
      rw [hcdf_sum y]
      have hzero : ∀ i : Fin k,
          (volume ({x ∈ Set.Icc (t i.castSucc) (t i.succ) | m_seg i * x + c_seg i ≤ y})).toReal =
            0 := fun i ↦ by
        have hu_ge : z 0 ≤ f (t i.castSucc) := by
          have : f (t i.castSucc) = z (σ.symm i.castSucc) := by
            simp [z, knotVals]
          rw [this]; exact hz_mono (Fin.zero_le _)
        have hv_ge : z 0 ≤ f (t i.succ) := by
          have : f (t i.succ) = z (σ.symm i.succ) := by
            simp [z, knotVals]
          rw [this]; exact hz_mono (Fin.zero_le _)
        have hle_t : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
        have hfu := hmc_seg i (t i.castSucc) ⟨le_rfl, hle_t⟩
        have hfv := hmc_seg i (t i.succ) ⟨hle_t, le_rfl⟩
        have hemp : {x ∈ Set.Icc (t i.castSucc) (t i.succ) | m_seg i * x + c_seg i ≤ y} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨⟨hx1, hx2⟩, hle⟩
          rcases le_total (m_seg i) 0 with hm | hm
          · have : m_seg i * t i.succ + c_seg i ≤ m_seg i * x + c_seg i := by nlinarith
            linarith [Set.mem_Iio.mp hy]
          · have : m_seg i * t i.castSucc + c_seg i ≤ m_seg i * x + c_seg i := by nlinarith
            linarith [Set.mem_Iio.mp hy]
        rw [hemp, measure_empty, ENNReal.toReal_zero]
      simp_rw [hzero]
      simp
    · -- `Ici (z k)`: CDF is identically `1`!
      refine ⟨0, 1, fun y hy ↦ ?_⟩
      rw [hcdf_sum y]
      have hone : ∀ i : Fin k,
          (volume ({x ∈ Set.Icc (t i.castSucc) (t i.succ) | m_seg i * x + c_seg i ≤ y})).toReal =
            t i.succ - t i.castSucc := fun i ↦ by
        have hu_le : f (t i.castSucc) ≤ z ⟨k, Nat.lt_succ_self k⟩ := by
          have : f (t i.castSucc) = z (σ.symm i.castSucc) := by simp [z, knotVals]
          rw [this]; exact hz_mono (Fin.le_last _)
        have hv_le : f (t i.succ) ≤ z ⟨k, Nat.lt_succ_self k⟩ := by
          have : f (t i.succ) = z (σ.symm i.succ) := by simp [z, knotVals]
          rw [this]; exact hz_mono (Fin.le_last _)
        have hle_t : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
        have hfu := hmc_seg i (t i.castSucc) ⟨le_rfl, hle_t⟩
        have hfv := hmc_seg i (t i.succ) ⟨hle_t, le_rfl⟩
        have hall : {x ∈ Set.Icc (t i.castSucc) (t i.succ) | m_seg i * x + c_seg i ≤ y} =
            Set.Icc (t i.castSucc) (t i.succ) := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
          intro ⟨hx1, hx2⟩
          rcases le_total (m_seg i) 0 with hm | hm
          · have : m_seg i * x + c_seg i ≤ m_seg i * t i.castSucc + c_seg i := by nlinarith
            linarith [Set.mem_Ici.mp hy]
          · have : m_seg i * x + c_seg i ≤ m_seg i * t i.succ + c_seg i := by nlinarith
            linarith [Set.mem_Ici.mp hy]
        rw [hall, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle_t)]
      simp_rw [hone]
      have htel : ∑ i : Fin k, (t i.succ - t i.castSucc) =
          t ⟨k, Nat.lt_succ_self k⟩ - t 0 := by
        have hrew : ∑ i : Fin k, (t i.succ - t i.castSucc) =
            ∑ i : Fin k,
              (if h : i.val < k then t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩ else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [i.isLt, ↓reduceDIte]
            rfl
        rw [hrew, Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < k then
          t ⟨j + 1, by omega⟩ - t ⟨j, by omega⟩ else 0) k]
        have hgen : ∀ n (hn : n ≤ k),
            ∑ j ∈ Finset.range n,
              (if h : j < k then t ⟨j + 1, by omega⟩ - t ⟨j, by omega⟩ else 0) =
            t ⟨n, by omega⟩ - t 0 := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            rw [Finset.sum_range_succ, ih (by omega), dite_eq_left (by omega)]
            ring
        exact hgen k le_rfl
      rw [htel, htk, ht0]; ring
    · -- Interior interval `Ico (z (idx - 1)) (z idx)`
      set z₁ := z ⟨idx.val - 1, by omega⟩
      set z₂ := z ⟨idx.val, by omega⟩
      by_cases hlt : z₁ < z₂
      · -- No knot value lies strictly between `z₁` and `z₂`!
        have hno_knot : ∀ j : Fin (k + 1), ¬ (z₁ < f (t j) ∧ f (t j) < z₂) := by
          intro j ⟨h1, h2⟩
          have hfj : f (t j) = z (σ.symm j) := by simp [z, knotVals]
          rw [hfj] at h1 h2
          have hlt1 : (⟨idx.val - 1, by omega⟩ : Fin (k + 1)) < σ.symm j :=
            lt_of_not_ge fun hge ↦ not_lt.mpr (hz_mono hge) h1
          have hlt2 : σ.symm j < ⟨idx.val, by omega⟩ :=
            lt_of_not_ge fun hge ↦ not_lt.mpr (hz_mono hge) h2
          change idx.val - 1 < (σ.symm j).val at hlt1
          change (σ.symm j).val < idx.val at hlt2
          omega
        have hseg_aff : ∀ i : Fin k, ∃ α β : ℝ, ∀ y ∈ Set.Ico z₁ z₂,
            (volume ({x ∈ Set.Icc (t i.castSucc) (t i.succ) |
              m_seg i * x + c_seg i ≤ y})).toReal = α * y + β := fun i ↦ by
          have hle_t : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
          have hfu := hmc_seg i (t i.castSucc) ⟨le_rfl, hle_t⟩
          have hfv := hmc_seg i (t i.succ) ⟨hle_t, le_rfl⟩
          exact segment_measure_affine_on_Ico hle_t hlt
            (hfu ▸ hno_knot i.castSucc) (hfv ▸ hno_knot i.succ)
        choose α β hαβ using hseg_aff
        refine ⟨∑ i : Fin k, α i, ∑ i : Fin k, β i, fun y hy ↦ ?_⟩
        rw [hcdf_sum y, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hαβ i y hy
      · -- `z₁ = z₂`, so `Ico z₁ z₂ = ∅`
        refine ⟨0, 0, fun y hy ↦ ?_⟩
        exact False.elim (hlt (lt_of_le_of_lt hy.1 hy.2))

/-- **Discontinuous counterexample to literal Proposition 4.1**: the discontinuous 2-piece affine
function `f(t) = t` on `[0, 1/2)` and `f(t) = t + 10` on `[1/2, 1]` has `N_A = 2` pieces, yet
the CDF `F` of `f # U([0, 1])` has strictly distinct slopes on 5 disjoint intervals (values at
`-1, 0, 1/4, 1/2, 5, 10.5, 10.75, 11, 12`), so `F` cannot be covered by `N_A + 2 = 4` affine
pieces. -/
theorem piecewiseaffinecdf_discontinuous_counterexample :
    let f : ℝ → ℝ := fun t ↦ if t < 1 / 2 then t else t + 10
    IsPiecewiseAffine1D f (Set.Icc 0 1) 2 ∧
    ¬ IsPiecewiseAffine1D (cdf (uniformUnit.map f)) Set.univ 4 := by
  intro f
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_id
      (measurable_id.add measurable_const)
  constructor
  · refine ⟨2, le_rfl, fun i ↦ if i = 0 then Set.Iio (1 / 2) else Set.Ici (1 / 2), ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [convex_Iio, convex_Ici]
    · intro x _; refine Set.mem_iUnion.mpr ?_
      by_cases h : x < 1 / 2
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using not_lt.mp h⟩
    · intro i; fin_cases i
      · exact ⟨1, 0, fun x hx ↦ by
          have hx' : x < 1 / 2 := by simpa using hx
          simp only [f, ite_eq_left hx']; ring⟩
      · exact ⟨1, 10, fun x hx ↦ by
          have hx' : ¬ x < 1 / 2 := not_lt.mpr (by simpa using hx)
          simp only [f, ite_eq_right hx']; ring⟩
  · -- Compute exact CDF values at 10 test points (2 per each of the 5 affine regimes):
    -- `(-∞, 0)`: 0; `(0, 1/2)`: y; `(1/2, 21/2)`: 1/2; `(21/2, 11)`: y - 10; `(11, ∞)`: 1
    have hprob : IsProbabilityMeasure (uniformUnit.map f) :=
      ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hcdf_eval : ∀ y : ℝ, cdf (uniformUnit.map f) y =
        if y ≤ 0 then 0
        else if y ≤ 1 / 2 then y
        else if y ≤ 21 / 2 then 1 / 2
        else if y ≤ 11 then y - 10
        else 1 := by
      intro y
      rw [ProbabilityTheory.cdf_eq_real, Measure.real,
        Measure.map_apply hf_meas measurableSet_Iic, uniformUnit_def,
        Measure.restrict_apply (measurableSet_Iic.preimage hf_meas)]
      split_ifs with h1 h2 h3 h4
      · have hemp : f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = if y = 0 then {0} else ∅ := by
          ext x; split_ifs with hy0
          · subst hy0; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
              Set.mem_singleton_iff, f]
            constructor
            · rintro ⟨hfx, hx0, _⟩; split_ifs at hfx <;> linarith
            · rintro rfl; norm_num
          · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
              Set.mem_empty_iff_false, iff_false, f]
            rintro ⟨hfx, hx0, _⟩
            have hy_neg : y < 0 := lt_of_le_of_ne h1 hy0
            split_ifs at hfx <;> linarith
        rw [hemp]; split_ifs <;> simp
      · have hsub1 : Set.Ioo (0 : ℝ) y ⊆ f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 := by
          intro x ⟨hx0, hxy⟩
          refine ⟨?_, hx0.le, by linarith⟩
          simp only [Set.mem_preimage, Set.mem_Iic, f, show x < 1 / 2 by linarith, ↓reduceIte]
          exact hxy.le
        have hsub2 : f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) y := by
          intro x ⟨hfx, hx0, _⟩
          simp only [Set.mem_preimage, Set.mem_Iic, f] at hfx
          split_ifs at hfx <;> exact ⟨hx0, by linarith⟩
        have hvol : volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) = ENNReal.ofReal y := by
          apply le_antisymm
          · exact (measure_mono hsub2).trans (by rw [Real.volume_Icc, sub_zero])
          · calc ENNReal.ofReal y = volume (Set.Ioo (0 : ℝ) y) := by rw [Real.volume_Ioo, sub_zero]
              _ ≤ volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub1
        rw [hvol, ENNReal.toReal_ofReal (by linarith)]
      · have hsub1 : Set.Ioo (0 : ℝ) (1 / 2) ⊆ f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 := by
          intro x ⟨hx0, hx12⟩
          refine ⟨?_, hx0.le, by linarith⟩
          simp only [Set.mem_preimage, Set.mem_Iic, f, hx12, ↓reduceIte]; linarith
        have hsub2 : f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) (1 / 2) := by
          intro x ⟨hfx, hx0, _⟩
          simp only [Set.mem_preimage, Set.mem_Iic, f] at hfx
          split_ifs at hfx with hlt
          · exact ⟨hx0, hlt.le⟩
          · exact ⟨hx0, by linarith⟩
        have hvol : volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
          apply le_antisymm
          · exact (measure_mono hsub2).trans (by rw [Real.volume_Icc, sub_zero])
          · calc ENNReal.ofReal (1 / 2) = volume (Set.Ioo (0 : ℝ) (1 / 2)) := by
                  rw [Real.volume_Ioo, sub_zero]
              _ ≤ volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub1
        rw [hvol, ENNReal.toReal_ofReal (by norm_num)]
      · have hsub1 : Set.Ioo (0 : ℝ) (y - 10) ⊆ f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 := by
          intro x ⟨hx0, hxy⟩
          refine ⟨?_, hx0.le, by linarith⟩
          simp only [Set.mem_preimage, Set.mem_Iic, f]
          split_ifs <;> linarith
        have hsub2 : f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) (y - 10) := by
          intro x ⟨hfx, hx0, _⟩
          simp only [Set.mem_preimage, Set.mem_Iic, f] at hfx
          split_ifs at hfx <;> exact ⟨hx0, by linarith⟩
        have hvol : volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (y - 10) := by
          apply le_antisymm
          · exact (measure_mono hsub2).trans (by rw [Real.volume_Icc, sub_zero])
          · calc ENNReal.ofReal (y - 10) = volume (Set.Ioo (0 : ℝ) (y - 10)) := by
                  rw [Real.volume_Ioo, sub_zero]
              _ ≤ volume (f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub1
        rw [hvol, ENNReal.toReal_ofReal (by linarith)]
      · have hall : f ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
            and_iff_right_iff_imp, f]
          intro ⟨hx0, hx1⟩; split_ifs <;> linarith
        rw [hall, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    -- Suppose 4 convex pieces cover `ℝ`; 5 open intervals have 5 pairwise distinct affine lines
    rintro ⟨k, hk_le, pieces, hconv, hcov, haff⟩
    choose m c hmc using haff
    let intervals : Fin 5 → ℝ × ℝ := ![(-2, -1), (1 / 8, 3 / 8), (2, 6), (43 / 4, 87 / 8), (12, 14)]
    let lines : Fin 5 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1 / 2), (1, -10), (0, 1)]
    have hline_eq : ∀ r : Fin 5, ∀ x ∈ Set.Ioo (intervals r).1 (intervals r).2,
        cdf (uniformUnit.map f) x = (lines r).1 * x + (lines r).2 := by
      intro r x hx
      rw [hcdf_eval]
      fin_cases r <;> dsimp [intervals, lines] at hx ⊢ <;>
        (split_ifs <;> linarith [hx.1, hx.2])
    have hassign : ∀ r : Fin 5, ∃ i : Fin k, m i = (lines r).1 ∧ c i = (lines r).2 := by
      intro r
      have hlt : (intervals r).1 < (intervals r).2 := by
        fin_cases r <;> dsimp [intervals] <;> norm_num
      have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo (intervals r).1 (intervals r).2) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
      -- Some piece `i` has two distinct points in `Ioo (intervals r).1 (intervals r).2`
      have hex_two : ∃ i : Fin k, ∃ x₁ ∈ pieces i ∩ Set.Ioo (intervals r).1 (intervals r).2,
          ∃ x₂ ∈ pieces i ∩ Set.Ioo (intervals r).1 (intervals r).2, x₁ ≠ x₂ := by
        by_contra hnone
        push Not at hnone
        have hsub : Set.Ioo (intervals r).1 (intervals r).2 ⊆
            ⋃ i : Fin k, pieces i ∩ Set.Ioo (intervals r).1 (intervals r).2 := by
          intro x hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
          exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
        have hzero : volume (Set.Ioo (intervals r).1 (intervals r).2) = 0 := by
          refine le_antisymm ?_ bot_le
          calc volume (Set.Ioo (intervals r).1 (intervals r).2)
              ≤ volume (⋃ i : Fin k, pieces i ∩ Set.Ioo (intervals r).1 (intervals r).2) :=
                measure_mono hsub
            _ ≤ ∑' i : Fin k, volume (pieces i ∩ Set.Ioo (intervals r).1 (intervals r).2) :=
                measure_iUnion_le _
            _ = 0 := by
                rw [tsum_fintype]
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                have hss : (pieces i ∩ Set.Ioo (intervals r).1 (intervals r).2).Subsingleton :=
                  fun x₁ hx₁ x₂ hx₂ ↦ hnone i x₁ hx₁ x₂ hx₂
                exact hss.finite.measure_zero volume
        exact hvol_pos.ne' hzero
      obtain ⟨i, x₁, ⟨hx₁p, hx₁I⟩, x₂, ⟨hx₂p, hx₂I⟩, hne⟩ := hex_two
      have heq1 : m i * x₁ + c i = (lines r).1 * x₁ + (lines r).2 :=
        (hmc i x₁ hx₁p).symm.trans (hline_eq r x₁ hx₁I)
      have heq2 : m i * x₂ + c i = (lines r).1 * x₂ + (lines r).2 :=
        (hmc i x₂ hx₂p).symm.trans (hline_eq r x₂ hx₂I)
      have hm_eq : m i = (lines r).1 := by
        have hdiff : (m i - (lines r).1) * (x₁ - x₂) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne))
      exact ⟨i, hm_eq, by rw [hm_eq] at heq1; linarith⟩
    choose g hg using hassign
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ heq
      have h1 : lines r₁ = lines r₂ := by
        ext
        · exact (hg r₁).1.symm.trans (heq ▸ (hg r₂).1)
        · exact (hg r₁).2.symm.trans (heq ▸ (hg r₂).2)
      fin_cases r₁ <;> fin_cases r₂ <;> first
        | rfl
        | (exfalso; norm_num [lines] at h1)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    omega

/-! ### 2. Lemma 4.1 (`affineapproxbound`): Curvature Lower Bound for Piecewise Affine Maps -/

/-- Second-derivative curvature lower bound for `stdNormalCDF` on `[u, v]` (`0 < u < v`):
for any `x₀, h` with `u ≤ x₀`, `0 < h`, `x₀ + 2 h ≤ v`,
`-(Φ(x₀ + 2 h) - 2 Φ(x₀ + h) + Φ(x₀)) ≥ h^2 * (u * (√(2π))⁻¹ * exp (-v^2 / 2))`. -/
private lemma second_diff_stdNormalCDF_ge {u v x₀ h : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hx₀ : u ≤ x₀) (hhi : x₀ + 2 * h ≤ v) :
    h ^ 2 * (u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2))) ≤
      -(stdNormalCDF (x₀ + 2 * h) - 2 * stdNormalCDF (x₀ + h) + stdNormalCDF x₀) := by
  have hderiv_Φ : ∀ t : ℝ, HasDerivAt stdNormalCDF (gaussianPDFReal 0 1 t) t := fun t ↦ by
    rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hderiv_pdf : ∀ t : ℝ, HasDerivAt (gaussianPDFReal 0 1)
      (-t * gaussianPDFReal 0 1 t) t := fun t ↦ by
    have hfun : gaussianPDFReal 0 1 = fun x ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
      funext x; simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert this using 1; ring
    have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h2 using 1; ring
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; continuity
  -- Express `Φ(x₀ + 2h) - 2 Φ(x₀ + h) + Φ(x₀) = ∫ r in 0..h, (φ(x₀ + h + r) - φ(x₀ + r))`
  have hftc1 : stdNormalCDF (x₀ + 2 * h) - stdNormalCDF (x₀ + h) =
      ∫ r in (0 : ℝ)..h, gaussianPDFReal 0 1 (x₀ + h + r) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ stdNormalCDF (x₀ + h + r))
      (f' := fun r ↦ gaussianPDFReal 0 1 (x₀ + h + r))
      (fun r _ ↦ by
        have hd := (hderiv_Φ (x₀ + h + r)).comp r ((hasDerivAt_id r).const_add (x₀ + h))
        simpa [Function.comp_def, mul_one] using hd)
      ((hcont_pdf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
    rw [h]; congr 1 <;> ring_nf
  have hftc2 : stdNormalCDF (x₀ + h) - stdNormalCDF x₀ =
      ∫ r in (0 : ℝ)..h, gaussianPDFReal 0 1 (x₀ + r) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ stdNormalCDF (x₀ + r))
      (f' := fun r ↦ gaussianPDFReal 0 1 (x₀ + r))
      (fun r _ ↦ by
        have hd := (hderiv_Φ (x₀ + r)).comp r ((hasDerivAt_id r).const_add x₀)
        simpa [Function.comp_def, mul_one] using hd)
      ((hcont_pdf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
    rw [h]; congr 1; ring_nf
  have hdiff_eq : -(stdNormalCDF (x₀ + 2 * h) - 2 * stdNormalCDF (x₀ + h) + stdNormalCDF x₀) =
      ∫ r in (0 : ℝ)..h, (gaussianPDFReal 0 1 (x₀ + r) - gaussianPDFReal 0 1 (x₀ + h + r)) := by
    have hc1 : Continuous fun r : ℝ ↦ gaussianPDFReal 0 1 (x₀ + r) :=
      hcont_pdf.comp (by fun_prop)
    have hc2 : Continuous fun r : ℝ ↦ gaussianPDFReal 0 1 (x₀ + h + r) :=
      hcont_pdf.comp (by fun_prop)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h) (hc2.intervalIntegrable 0 h),
      ← hftc2, ← hftc1]
    ring
  rw [hdiff_eq]
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) h,
      h * (u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2))) ≤
        gaussianPDFReal 0 1 (x₀ + r) - gaussianPDFReal 0 1 (x₀ + h + r) := by
    intro r hr
    have hlt : x₀ + r < x₀ + h + r := by linarith
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (gaussianPDFReal 0 1)
      (fun t ↦ -t * gaussianPDFReal 0 1 t) hlt hcont_pdf.continuousOn
      (fun t _ ↦ hderiv_pdf t)
    have hmc' : gaussianPDFReal 0 1 (x₀ + h + r) - gaussianPDFReal 0 1 (x₀ + r) =
        (-c * gaussianPDFReal 0 1 c) * h := by
      have hden : (x₀ + h + r) - (x₀ + r) = h := by ring
      rw [hden] at hmc
      exact ((eq_div_iff hh.ne').mp hmc).symm
    have hsub : gaussianPDFReal 0 1 (x₀ + r) - gaussianPDFReal 0 1 (x₀ + h + r) =
        h * (c * gaussianPDFReal 0 1 c) := by linarith
    rw [hsub]
    have hc_lo : u ≤ c := by linarith [hc.1, hr.1]
    have hc_hi : c ≤ v := by linarith [hc.2, hr.2]
    have hc_sq : c ^ 2 ≤ v ^ 2 := by nlinarith
    have hpdf_c : gaussianPDFReal 0 1 c =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c ^ 2 / 2)) := by
      simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
    rw [hpdf_c]
    have hexp_ge : Real.exp (-(v ^ 2 / 2)) ≤ Real.exp (-(c ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul1 : u * (Real.sqrt (2 * Real.pi))⁻¹ ≤ c * (Real.sqrt (2 * Real.pi))⁻¹ :=
      mul_le_mul_of_nonneg_right hc_lo (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hmul2 : u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2)) ≤
        c * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c ^ 2 / 2))) := by
      rw [← mul_assoc]
      exact mul_le_mul hmul1 hexp_ge (Real.exp_pos _).le
        (mul_nonneg (by linarith [hc_lo, hu]) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    exact mul_le_mul_of_nonneg_left hmul2 hh.le
  calc h ^ 2 * (u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2)))
      = ∫ _ in (0 : ℝ)..h, h * (u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ r in (0 : ℝ)..h, (gaussianPDFReal 0 1 (x₀ + r) - gaussianPDFReal 0 1 (x₀ + h + r)) :=
        intervalIntegral.integral_mono_on hh.le intervalIntegrable_const
          (((hcont_pdf.comp (continuous_const.add continuous_id)).sub
            (hcont_pdf.comp (continuous_const.add continuous_id))).intervalIntegrable 0 h) hpt

/-- Concrete curvature lower bound on `[u, v]` (`0 < u < v`): every piecewise affine function `f`
on `[u, v]` with `N_A ≥ 1` pieces satisfies
`∫⁻ x in [u, v], ‖Φ(x) - f(x)‖ₑ ≥ ((u * (√(2π))⁻¹ * exp (-v^2 / 2)) / 256) * (v - u)^3 / N_A^3`. -/
private lemma lintegral_stdNormalCDF_sub_pa_ge_of_pos {u v : ℝ} (hu : 0 < u) (huv : u < v)
    {N_A : ℕ} (hNA : 1 ≤ N_A) {f : ℝ → ℝ} (hf : IsPiecewiseAffine1D f (Set.Icc u v) N_A) :
    ENNReal.ofReal
      ((u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2)) / 256) *
        (v - u) ^ 3 / (N_A : ℝ) ^ 3) ≤
      ∫⁻ x in Set.Icc u v, ‖stdNormalCDF x - f x‖ₑ := by
  obtain ⟨k, hk_le, pieces, hconv, hcov, haff⟩ := hf
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have := hcov ⟨le_rfl, huv.le⟩
    simp at this
  -- By pigeonhole, some convex piece `P_i ∩ [u, v]` has `volume ≥ (v - u) / k ≥ (v - u) / N_A`
  have hpig : ∃ i : Fin k, ENNReal.ofReal ((v - u) / (N_A : ℝ)) ≤
      volume (pieces i ∩ Set.Icc u v) := by
    by_contra hnone
    push Not at hnone
    have hfin : ∀ i : Fin k, volume (pieces i ∩ Set.Icc u v) ≠ ⊤ := fun i ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnone i).le
    have hsum_real : ∑ i : Fin k, (volume (pieces i ∩ Set.Icc u v)).toReal < v - u := by
      have hlt_i : ∀ i : Fin k,
          (volume (pieces i ∩ Set.Icc u v)).toReal < (v - u) / (N_A : ℝ) := fun i ↦ by
        have h1 := (ENNReal.toReal_lt_toReal (hfin i) ENNReal.ofReal_ne_top).mpr (hnone i)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      have h1 : ∑ i : Fin k, (volume (pieces i ∩ Set.Icc u v)).toReal <
          ∑ _i : Fin k, ((v - u) / (N_A : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ hlt_i i
      refine h1.trans_le ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_le_r : (k : ℝ) ≤ (N_A : ℝ) := Nat.cast_le.mpr hk_le
      have hNA_pos : (0 : ℝ) < (N_A : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (k : ℝ) * ((v - u) / (N_A : ℝ))
          ≤ (N_A : ℝ) * ((v - u) / (N_A : ℝ)) := by gcongr
        _ = v - u := mul_div_cancel₀ _ hNA_pos.ne'
    have hcov_le : ENNReal.ofReal (v - u) ≤ ∑ i : Fin k, volume (pieces i ∩ Set.Icc u v) := by
      rw [← Real.volume_Icc]
      have hsub : Set.Icc u v ⊆ ⋃ i : Fin k, pieces i ∩ Set.Icc u v := fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
        exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
      calc volume (Set.Icc u v)
          ≤ volume (⋃ i : Fin k, pieces i ∩ Set.Icc u v) := measure_mono hsub
        _ ≤ ∑' i : Fin k, volume (pieces i ∩ Set.Icc u v) := measure_iUnion_le _
        _ = ∑ i : Fin k, volume (pieces i ∩ Set.Icc u v) := tsum_fintype _
    have hcov_real : v - u ≤ ∑ i : Fin k, (volume (pieces i ∩ Set.Icc u v)).toReal := by
      have hsum_fin : ∑ i : Fin k, volume (pieces i ∩ Set.Icc u v) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i
      have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hsum_fin).mpr hcov_le
      rwa [ENNReal.toReal_ofReal (sub_pos.mpr huv).le, ENNReal.toReal_sum fun i _ ↦ hfin i] at h1
    linarith
  obtain ⟨i, hi_vol⟩ := hpig
  obtain ⟨m, c, hmc⟩ := haff i
  let S : Set ℝ := pieces i ∩ Set.Icc u v
  have hS_conv : Convex ℝ S := (hconv i).inter (convex_Icc u v)
  have hL_pos : 0 < (v - u) / (N_A : ℝ) := div_pos (sub_pos.mpr huv) (Nat.cast_pos.mpr (by omega))
  have hS_ne : S.Nonempty := by
    by_contra hemp
    have hemp' : pieces i ∩ Set.Icc u v = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    rw [hemp', measure_empty] at hi_vol
    exact (ENNReal.ofReal_pos.mpr hL_pos).not_ge hi_vol
  have hS_bdd_below : BddBelow S := ⟨u, fun _ hx ↦ hx.2.1⟩
  have hS_bdd_above : BddAbove S := ⟨v, fun _ hx ↦ hx.2.2⟩
  set p := sInf S
  set q := sSup S
  have hp_ge : u ≤ p := le_csInf hS_ne fun _ hx ↦ hx.2.1
  have hq_le : q ≤ v := csSup_le hS_ne fun _ hx ↦ hx.2.2
  have hsub_pq : S ⊆ Set.Icc p q := fun _ hx ↦ ⟨csInf_le hS_bdd_below hx, le_csSup hS_bdd_above hx⟩
  have hlen_ge : (v - u) / (N_A : ℝ) ≤ q - p := by
    have hvol : ENNReal.ofReal ((v - u) / (N_A : ℝ)) ≤ ENNReal.ofReal (q - p) := by
      rw [← Real.volume_Icc]
      exact hi_vol.trans (measure_mono hsub_pq)
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr
      (le_trans (csInf_le hS_bdd_below hS_ne.some_mem)
        (le_csSup hS_bdd_above hS_ne.some_mem)))).mp hvol
  -- Any open interval `(p, q)` is contained in `S` by convexity!
  have hIoo_sub : Set.Ioo p q ⊆ S := by
    intro x ⟨hpx, hxq⟩
    obtain ⟨y₁, hy₁, hy₁x⟩ := exists_lt_of_csInf_lt hS_ne hpx
    obtain ⟨y₂, hy₂, hxy₂⟩ := exists_lt_of_lt_csSup hS_ne hxq
    exact hS_conv.ordConnected.out hy₁ hy₂ ⟨hy₁x.le, hxy₂.le⟩
  -- Take `h := (v - u) / (4 * N_A) > 0`; then `(p + h/2, p + h/2 + 3 h) ⊆ (p, q) ⊆ S`!
  set h : ℝ := (v - u) / (4 * (N_A : ℝ))
  have hh_pos : 0 < h := by positivity
  set x₀ : ℝ := p + h / 2
  have hx₀_def : x₀ = p + h / 2 := rfl
  have hx₀_ge : u ≤ x₀ := by linarith
  have hx₀_hi : x₀ + 3 * h < q := by
    have : 4 * h = (v - u) / (N_A : ℝ) := by dsimp only [h]; field_simp
    linarith
  have hsub_3h : Set.Ioo x₀ (x₀ + 3 * h) ⊆ S :=
    (Set.Ioo_subset_Ioo (by linarith) hx₀_hi.le).trans hIoo_sub
  -- On `(0, h)`, `x₀ + t`, `x₀ + t + h`, `x₀ + t + 2h` all lie in `(x₀, x₀ + 3h) ⊆ S`!
  set α : ℝ := u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2))
  have hα_pos : 0 < α := by positivity
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) h,
      ENNReal.ofReal (h ^ 2 * α) ≤
        ‖stdNormalCDF (x₀ + t + 2 * h) - f (x₀ + t + 2 * h)‖ₑ +
        2 * ‖stdNormalCDF (x₀ + t + h) - f (x₀ + t + h)‖ₑ +
        ‖stdNormalCDF (x₀ + t) - f (x₀ + t)‖ₑ := by
    intro t ht
    have h1_mem : x₀ + t ∈ S := hsub_3h ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2_mem : x₀ + t + h ∈ S := hsub_3h ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3_mem : x₀ + t + 2 * h ∈ S := hsub_3h ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hf1 := hmc (x₀ + t) h1_mem.1
    have hf2 := hmc (x₀ + t + h) h2_mem.1
    have hf3 := hmc (x₀ + t + 2 * h) h3_mem.1
    have hcurv := second_diff_stdNormalCDF_ge hu hh_pos (by linarith [ht.1] : u ≤ x₀ + t)
      (by linarith [ht.2, hx₀_hi, hq_le] : x₀ + t + 2 * h ≤ v)
    have hcancel : (stdNormalCDF (x₀ + t + 2 * h) - 2 * stdNormalCDF (x₀ + t + h) +
        stdNormalCDF (x₀ + t)) =
      (stdNormalCDF (x₀ + t + 2 * h) - f (x₀ + t + 2 * h)) -
        2 * (stdNormalCDF (x₀ + t + h) - f (x₀ + t + h)) +
        (stdNormalCDF (x₀ + t) - f (x₀ + t)) := by
      rw [hf1, hf2, hf3]; ring
    have hreal : h ^ 2 * α ≤
        |stdNormalCDF (x₀ + t + 2 * h) - f (x₀ + t + 2 * h)| +
        2 * |stdNormalCDF (x₀ + t + h) - f (x₀ + t + h)| +
        |stdNormalCDF (x₀ + t) - f (x₀ + t)| := by
      have htri : |stdNormalCDF (x₀ + t + 2 * h) - 2 * stdNormalCDF (x₀ + t + h) +
          stdNormalCDF (x₀ + t)| ≤
        |stdNormalCDF (x₀ + t + 2 * h) - f (x₀ + t + 2 * h)| +
        2 * |stdNormalCDF (x₀ + t + h) - f (x₀ + t + h)| +
        |stdNormalCDF (x₀ + t) - f (x₀ + t)| := by
        rw [hcancel]
        have h_1 := abs_add_le
          ((stdNormalCDF (x₀ + t + 2 * h) - f (x₀ + t + 2 * h)) -
            2 * (stdNormalCDF (x₀ + t + h) - f (x₀ + t + h)))
          (stdNormalCDF (x₀ + t) - f (x₀ + t))
        have h_2 := abs_sub
          (stdNormalCDF (x₀ + t + 2 * h) - f (x₀ + t + 2 * h))
          (2 * (stdNormalCDF (x₀ + t + h) - f (x₀ + t + h)))
        rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos] at h_2
        linarith
      have hneg := neg_le_abs (stdNormalCDF (x₀ + t + 2 * h) - 2 * stdNormalCDF (x₀ + t + h) +
        stdNormalCDF (x₀ + t))
      linarith
    have he1 : ∀ a : ℝ, ‖a‖ₑ = ENNReal.ofReal |a| := fun a ↦ by
      rw [← edist_zero_right, edist_dist, dist_zero_right, Real.norm_eq_abs]
    simp_rw [he1]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Integrate over `t ∈ (0, h)`; on the 3 shifted intervals, `f(z) = m * z + c` is continuous
  let e_aff : ℝ → ℝ≥0∞ := fun z ↦ ‖stdNormalCDF z - (m * z + c)‖ₑ
  have hcont_cdf : Continuous stdNormalCDF := by
    rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have he_meas : Measurable e_aff :=
    (hcont_cdf.sub ((continuous_const.mul continuous_id).add continuous_const)).eNorm.measurable
  have hpt_aff : ∀ t ∈ Set.Ioo (0 : ℝ) h,
      ENNReal.ofReal (h ^ 2 * α) ≤
        e_aff (x₀ + t + 2 * h) + 2 * e_aff (x₀ + t + h) + e_aff (x₀ + t) := fun t ht ↦ by
    have h1 := hmc (x₀ + t) (hsub_3h ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have h2 := hmc (x₀ + t + h) (hsub_3h ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have h3 := hmc (x₀ + t + 2 * h) (hsub_3h ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    simpa only [e_aff, h1, h2, h3] using hpt t ht
  have hint_shift : ∀ s : ℝ, ∫⁻ t in Set.Ioo (0 : ℝ) h, e_aff (s + t) =
      ∫⁻ z in Set.Ioo s (s + h), e_aff z := fun s ↦ by
    have hpres := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) s
    have hpre : (fun t ↦ s + t) ⁻¹' Set.Ioo s (s + h) = Set.Ioo 0 h := by
      ext t; simp [Set.mem_Ioo]
    have hmap : (volume.restrict (Set.Ioo 0 h)).map (fun t ↦ s + t) =
        volume.restrict (Set.Ioo s (s + h)) := by
      rw [← hpre]; exact (hpres.restrict_preimage measurableSet_Ioo).map_eq
    rw [← hmap, lintegral_map he_meas (by fun_prop : Measurable fun t : ℝ ↦ s + t)]
  have h4_sum : ENNReal.ofReal (h ^ 3 * α) ≤
      4 * ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z := by
    have h1 : ENNReal.ofReal (h ^ 3 * α) ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) h,
          (e_aff (x₀ + t + 2 * h) + 2 * e_aff (x₀ + t + h) + e_aff (x₀ + t)) := by
      calc ENNReal.ofReal (h ^ 3 * α)
          = ENNReal.ofReal (h ^ 2 * α) * volume (Set.Ioo (0 : ℝ) h) := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ = ∫⁻ _ in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (h ^ 2 * α) := (setLIntegral_const _ _).symm
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hpt_aff
    have hmeas1 : Measurable (fun t : ℝ ↦ e_aff (x₀ + t + 2 * h)) :=
      he_meas.comp (by fun_prop)
    have hmeas2_inner : Measurable (fun t : ℝ ↦ e_aff (x₀ + t + h)) :=
      he_meas.comp (by fun_prop)
    have hmeas2 : Measurable (fun t : ℝ ↦ 2 * e_aff (x₀ + t + h)) :=
      measurable_const.mul hmeas2_inner
    have hmeas12 : Measurable (fun t : ℝ ↦ e_aff (x₀ + t + 2 * h) + 2 * e_aff (x₀ + t + h)) :=
      hmeas1.add hmeas2
    rw [lintegral_add_left hmeas12, lintegral_add_left hmeas1,
      lintegral_const_mul _ hmeas2_inner] at h1
    have hrew1 : (fun t : ℝ ↦ e_aff (x₀ + t + 2 * h)) = fun t ↦ e_aff ((x₀ + 2 * h) + t) := by
      funext t; congr 1; ring
    have hrew2 : (fun t : ℝ ↦ e_aff (x₀ + t + h)) = fun t ↦ e_aff ((x₀ + h) + t) := by
      funext t; congr 1; ring
    rw [hrew1, hrew2, hint_shift, hint_shift, hint_shift] at h1
    have hsubA : Set.Ioo (x₀ + 2 * h) (x₀ + 2 * h + h) ⊆ Set.Ioo x₀ (x₀ + 3 * h) :=
      Set.Ioo_subset_Ioo (by linarith) (by linarith)
    have hsubB : Set.Ioo (x₀ + h) (x₀ + h + h) ⊆ Set.Ioo x₀ (x₀ + 3 * h) :=
      Set.Ioo_subset_Ioo (by linarith) (by linarith)
    have hsubC : Set.Ioo x₀ (x₀ + h) ⊆ Set.Ioo x₀ (x₀ + 3 * h) :=
      Set.Ioo_subset_Ioo le_rfl (by linarith)
    have hA : ∫⁻ z in Set.Ioo (x₀ + 2 * h) (x₀ + 2 * h + h), e_aff z ≤
        ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z := lintegral_mono_set hsubA
    have hB : ∫⁻ z in Set.Ioo (x₀ + h) (x₀ + h + h), e_aff z ≤
        ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z := lintegral_mono_set hsubB
    have hC : ∫⁻ z in Set.Ioo x₀ (x₀ + h), e_aff z ≤
        ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z := lintegral_mono_set hsubC
    refine h1.trans ?_
    set I := ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z
    have h2B : 2 * ∫⁻ z in Set.Ioo (x₀ + h) (x₀ + h + h), e_aff z ≤ 2 * I := by gcongr
    calc (∫⁻ z in Set.Ioo (x₀ + 2 * h) (x₀ + 2 * h + h), e_aff z) +
          2 * (∫⁻ z in Set.Ioo (x₀ + h) (x₀ + h + h), e_aff z) +
          (∫⁻ z in Set.Ioo x₀ (x₀ + h), e_aff z)
        ≤ I + 2 * I + I := add_le_add (add_le_add hA h2B) hC
      _ = 4 * I := by ring
  have hdiv4 : ENNReal.ofReal (h ^ 3 * α / 4) ≤ ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z := by
    have h4_ne0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hmul : 4 * ENNReal.ofReal (h ^ 3 * α / 4) = ENNReal.ofReal (h ^ 3 * α) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    exact (ENNReal.mul_le_mul_iff_right h4_ne0 h4_top).mp (hmul.symm ▸ h4_sum)
  have hconst_eq : (u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2)) / 256) *
      (v - u) ^ 3 / (N_A : ℝ) ^ 3 = h ^ 3 * α / 4 := by
    dsimp only [h, α]; ring
  rw [hconst_eq]
  calc ENNReal.ofReal (h ^ 3 * α / 4)
      ≤ ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), e_aff z := hdiv4
    _ = ∫⁻ z in Set.Ioo x₀ (x₀ + 3 * h), ‖stdNormalCDF z - f z‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
        dsimp only [e_aff]
        rw [hmc z (hsub_3h hz).1]
    _ ≤ ∫⁻ z in Set.Icc u v, ‖stdNormalCDF z - f z‖ₑ :=
        lintegral_mono_set fun z hz ↦ (hsub_3h hz).2

/-- **Lemma 4.1 (`affineapproxbound`)**: For any non-degenerate interval `[a, b]` (`a < b`),
there exists a constant `K > 0` such that for every `N_A ≥ 1` and every univariate piecewise
affine function `f` on `[a, b]` with `N_A` pieces,
`∫⁻ x in [a, b], ‖Φ(x) - f(x)‖ₑ ≥ ENNReal.ofReal (K / N_A^4)`. -/
theorem affineapproxbound {a b : ℝ} (hab : a < b) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N_A : ℕ} (_hNA : 1 ≤ N_A) {f : ℝ → ℝ},
        IsPiecewiseAffine1D f (Set.Icc a b) N_A →
        ENNReal.ofReal (K / (N_A : ℝ) ^ 4) ≤ ∫⁻ x in Set.Icc a b, ‖stdNormalCDF x - f x‖ₑ := by
  -- Choose `[u, v] ⊆ [a, b]` with `0 < u < v` or `u < v < 0`
  by_cases hb_pos : 0 < b
  · set u : ℝ := max (b / 2) ((a + b) / 2)
    have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have huv : u < b := max_lt (by linarith) (by linarith)
    have ha_le_u : a ≤ u := le_trans (by linarith) (le_max_right _ _)
    set K : ℝ := (u * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2 / 2)) / 256) *
      (b - u) ^ 3
    have hK_pos : 0 < K := by positivity
    refine ⟨K, hK_pos, fun {N_A} hNA {f} hf ↦ ?_⟩
    have hsub_uv : Set.Icc u b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ha_le_u
    have hf_uv : IsPiecewiseAffine1D f (Set.Icc u b) N_A := by
      obtain ⟨k, hk, pieces, hconv, hcov, haff⟩ := hf
      exact ⟨k, hk, pieces, hconv, hsub_uv.trans hcov, haff⟩
    have hge := lintegral_stdNormalCDF_sub_pa_ge_of_pos hu_pos huv hNA hf_uv
    have hNA1 : (1 : ℝ) ≤ (N_A : ℝ) := by exact_mod_cast hNA
    have hpow : (N_A : ℝ) ^ 3 ≤ (N_A : ℝ) ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (N_A : ℝ)) 3]
    have hdiv : K / (N_A : ℝ) ^ 4 ≤ K / (N_A : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left hK_pos.le (by positivity) hpow
    exact (ENNReal.ofReal_le_ofReal hdiv).trans (hge.trans (lintegral_mono_set hsub_uv))
  · -- `b ≤ 0`, so `a < b ≤ 0`: reflect `x ↦ -x` using `Φ(-x) = 1 - Φ(x)`!
    push Not at hb_pos
    set u' : ℝ := max (-a / 2) (-(a + b) / 2)
    set v' : ℝ := -a
    have hu'_pos : 0 < u' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have huv' : u' < v' := max_lt (by linarith) (by linarith)
    have hneg_sub : Set.Icc u' v' ⊆ Neg.neg ⁻¹' Set.Icc a b := by
      intro x hx; simp only [Set.mem_preimage, Set.mem_Icc]
      have h1 : -b ≤ u' := le_trans (by linarith) (le_max_right _ _)
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    set K : ℝ := (u' * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v' ^ 2 / 2)) / 256) *
      (v' - u') ^ 3
    have hK_pos : 0 < K := by positivity
    refine ⟨K, hK_pos, fun {N_A} hNA {f} hf ↦ ?_⟩
    let g : ℝ → ℝ := fun x ↦ 1 - f (-x)
    have hg_pa : IsPiecewiseAffine1D g (Set.Icc u' v') N_A := by
      obtain ⟨k, hk, pieces, hconv, hcov, haff⟩ := hf
      refine ⟨k, hk, fun i ↦ Neg.neg ⁻¹' pieces i, ?_, ?_, ?_⟩
      · intro i
        exact (hconv i).linear_preimage (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      · intro x hx
        have hmem := hcov (hneg_sub hx)
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      · intro i
        obtain ⟨m, c, hmc⟩ := haff i
        refine ⟨m, 1 - c, fun x hx ↦ ?_⟩
        dsimp only [g]; rw [hmc (-x) hx]; ring
    have hge := lintegral_stdNormalCDF_sub_pa_ge_of_pos hu'_pos huv' hNA hg_pa
    have hNA1 : (1 : ℝ) ≤ (N_A : ℝ) := by exact_mod_cast hNA
    have hpow : (N_A : ℝ) ^ 3 ≤ (N_A : ℝ) ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (N_A : ℝ)) 3]
    have hdiv : K / (N_A : ℝ) ^ 4 ≤ K / (N_A : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left hK_pos.le (by positivity) hpow
    refine (ENNReal.ofReal_le_ofReal hdiv).trans (hge.trans ?_)
    -- Negation preserves `volume` and `‖Φ(x) - (1 - f(-x))‖ = ‖Φ(-x) - f(-x)‖`
    have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hmap : (volume.restrict (Set.Icc (-v') (-u'))).map Neg.neg =
        volume.restrict (Set.Icc u' v') := by
      have hpre : Neg.neg ⁻¹' Set.Icc u' v' = Set.Icc (-v') (-u') := by
        ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      rw [← hpre]; exact (hpres.restrict_preimage measurableSet_Icc).map_eq
    have hsym : ∀ x : ℝ, ‖stdNormalCDF x - g x‖ₑ = ‖stdNormalCDF (-x) - f (-x)‖ₑ := fun x ↦ by
      have h1 : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
        rw [stdNormalCDF_eq, stdNormalCDF_eq]
        exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x
      have h2 : stdNormalCDF x - g x = -(stdNormalCDF (-x) - f (-x)) := by
        dsimp only [g]; linarith
      rw [h2, eNorm_neg]
    have hsub_ab : Set.Icc (-v') (-u') ⊆ Set.Icc a b := by
      intro x hx
      have h1 : -x ∈ Set.Icc u' v' := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h2 := hneg_sub h1
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    calc ∫⁻ x in Set.Icc u' v', ‖stdNormalCDF x - g x‖ₑ
        = ∫⁻ x in Set.Icc (-v') (-u'), ‖stdNormalCDF x - f x‖ₑ := by
          rw [← hmap]
          have heq_map : (volume.restrict (Set.Icc (-v') (-u'))).map Neg.neg =
              (volume.restrict (Set.Icc (-v') (-u'))).map (MeasurableEquiv.neg ℝ) := rfl
          rw [heq_map, MeasureTheory.lintegral_map_equiv _ (MeasurableEquiv.neg ℝ)]
          refine lintegral_congr fun x ↦ ?_
          simpa [MeasurableEquiv.neg] using hsym (-x)
      _ ≤ ∫⁻ x in Set.Icc a b, ‖stdNormalCDF x - f x‖ₑ := lintegral_mono_set hsub_ab

/-! ### 3. Theorem 4.1: Exponential Lower Bound for Uniform-to-Normal ReLU Networks -/

/-- **Theorem 4.1 (`uniform_to_normal_lower_bound`)**: There exists a universal constant `K' > 0`
such that every ReLU generative network `Φ : ℝ → ℝ` with `totalNodes Φ ≤ N` satisfies
`W₁(Φ # U([0, 1]), N(0, 1)) ≥ K' * exp (-4 N)`. -/
theorem uniform_to_normal_lower_bound :
    ∃ K' : ℝ, 0 < K' ∧
      ∀ (N : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
        totalNodes Φ ≤ N →
        ENNReal.ofReal (K' * Real.exp (-4 * (N : ℝ))) ≤
          wasserstein1 (uniformUnit.map (realizeScalar Φ hin hout)) stdNormal := by
  obtain ⟨K, hK_pos, hK_bd⟩ := affineapproxbound (a := 1) (b := 2) (by norm_num)
  refine ⟨K / 81, by positivity, fun N Φ hin hout hN ↦ ?_⟩
  let f : ℝ → ℝ := realizeScalar Φ hin hout
  have hf_cont : Continuous f := continuous_realizeScalar Φ hin hout
  have hprob : IsProbabilityMeasure (uniformUnit.map f) :=
    ⟨by rw [Measure.map_apply hf_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  -- `f` is piecewise affine on `[0, 1]` with `N_A` pieces where `(N_A : ℝ) ≤ exp N`
  obtain ⟨N_A, hpa_all, hNA_exp⟩ := univariate_affinePieces_le_exp Φ hin hN
  have hpa_unit : IsPiecewiseAffine1D f (Set.Icc 0 1) N_A := by
    obtain ⟨k, hk, pieces, hconv, hcov, haff⟩ := hpa_all
    let embedLin : ℝ →ₗ[ℝ] (Fin Φ.inDim → ℝ) :=
      { toFun := fun t ↦ NeuralNetwork.castVec hin ![t]
        map_add' := fun x y ↦ by
          funext i; simp [NeuralNetwork.castVec_apply, Fin.eq_zero (i.cast hin)]
        map_smul' := fun c x ↦ by
          funext i; simp [NeuralNetwork.castVec_apply, Fin.eq_zero (i.cast hin)] }
    refine ⟨k, hk, fun i ↦ embedLin ⁻¹' pieces i,
      fun i ↦ (hconv i).linear_preimage embedLin,
      fun t _ ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (embedLin t))
        exact Set.mem_iUnion.mpr ⟨i, hi⟩,
      fun i ↦ ?_⟩
    obtain ⟨A, b, hAb⟩ := haff i
    let idx0 : Fin Φ.inDim := (0 : Fin 1).cast hin.symm
    let out0 : Fin Φ.outDim := (0 : Fin 1).cast hout.symm
    refine ⟨A out0 idx0, b out0, fun t ht ↦ ?_⟩
    have hval := congrFun (hAb (embedLin t) ht) out0
    have hreal : f t = Φ.realize NeuralNetwork.relu (embedLin t) out0 := by
      dsimp only [f, embedLin]
      rw [realizeScalar_def]
      rfl
    rw [hreal, hval]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, embedLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ j : Fin Φ.inDim, A out0 j * NeuralNetwork.castVec hin ![t] j =
        A out0 idx0 * t := by
      rw [Finset.sum_eq_single idx0]
      · simp [idx0, NeuralNetwork.castVec_apply]
      · intro j _ hj
        exact False.elim (hj (Fin.ext (by
          have h1 : j.val < 1 := hin ▸ j.isLt
          have h2 : idx0.val = 0 := rfl
          omega)))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum]
  have hcdf_pa : IsPiecewiseAffine1D (cdf (uniformUnit.map f)) Set.univ (N_A + 2) :=
    piecewiseaffinecdf hf_cont.continuousOn hf_cont.measurable hpa_unit
  have hcdf_12 : IsPiecewiseAffine1D (cdf (uniformUnit.map f)) (Set.Icc 1 2) (N_A + 2) := by
    obtain ⟨k, hk, pieces, hconv, hcov, haff⟩ := hcdf_pa
    exact ⟨k, hk, pieces, hconv, (Set.subset_univ _).trans hcov, haff⟩
  -- Apply Proposition 3.1 (`cdfdifference`) and Lemma 4.1 (`affineapproxbound`) on `[1, 2]`
  rw [cdfdifference]
  have hNA2_pos : 1 ≤ N_A + 2 := by omega
  have hlow := hK_bd hNA2_pos hcdf_12
  have hNA2_le : ((N_A + 2 : ℕ) : ℝ) ≤ 3 * Real.exp (N : ℝ) := by
    have he1 : (1 : ℝ) ≤ Real.exp (N : ℝ) := Real.one_le_exp (Nat.cast_nonneg N)
    push_cast; linarith
  have hpow4 : ((N_A + 2 : ℕ) : ℝ) ^ 4 ≤ 81 * Real.exp (4 * (N : ℝ)) := by
    calc ((N_A + 2 : ℕ) : ℝ) ^ 4
        ≤ (3 * Real.exp (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hNA2_le 4
      _ = 81 * (Real.exp (N : ℝ)) ^ 4 := by ring
      _ = 81 * Real.exp (4 * (N : ℝ)) := by
          rw [← Real.exp_nat_mul]; norm_num
  have hreal_le : K / 81 * Real.exp (-4 * (N : ℝ)) ≤ K / ((N_A + 2 : ℕ) : ℝ) ^ 4 := by
    rw [show -4 * (N : ℝ) = -(4 * (N : ℝ)) by ring, Real.exp_neg]
    have h1 : K / 81 * (Real.exp (4 * (N : ℝ)))⁻¹ = K / (81 * Real.exp (4 * (N : ℝ))) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_left hK_pos.le (by positivity) hpow4
  calc ENNReal.ofReal (K / 81 * Real.exp (-4 * (N : ℝ)))
      ≤ ENNReal.ofReal (K / ((N_A + 2 : ℕ) : ℝ) ^ 4) := ENNReal.ofReal_le_ofReal hreal_le
    _ ≤ ∫⁻ x in Set.Icc (1 : ℝ) 2, ‖stdNormalCDF x - cdf (uniformUnit.map f) x‖ₑ := hlow
    _ = ∫⁻ x in Set.Icc (1 : ℝ) 2, ‖cdf (uniformUnit.map f) x - cdf stdNormal x‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        rw [stdNormalCDF_eq, ← stdNormal_def, ← eNorm_neg, neg_sub]
    _ ≤ ∫⁻ x, ‖cdf (uniformUnit.map f) x - cdf stdNormal x‖ₑ := setLIntegral_le_lintegral _ _

/-- **Theorem 4.1 (node-count corollary)**: Achieving Wasserstein-1 distance `≤ ε` from `N(0, 1)`
using univariate uniform noise requires `Ω(log(1/ε))` total nodes. -/
theorem uniform_to_normal_nodes_lower_bound :
    ∃ K' : ℝ, 0 < K' ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ (N : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
          totalNodes Φ ≤ N →
          wasserstein1 (uniformUnit.map (realizeScalar Φ hin hout)) stdNormal ≤
            ENNReal.ofReal ε →
          (1 / 4 : ℝ) * Real.log (K' / ε) ≤ (N : ℝ) := by
  obtain ⟨K', hK'_pos, hK'_bd⟩ := uniform_to_normal_lower_bound
  refine ⟨K', hK'_pos, fun {ε} hε N Φ hin hout hN hw ↦ ?_⟩
  have hle : ENNReal.ofReal (K' * Real.exp (-4 * (N : ℝ))) ≤ ENNReal.ofReal ε :=
    (hK'_bd N Φ hin hout hN).trans hw
  have hreal : K' * Real.exp (-4 * (N : ℝ)) ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle
  have hdiv : K' / ε ≤ Real.exp (4 * (N : ℝ)) := by
    rw [div_le_iff₀ hε]
    have h1 : K' ≤ ε * Real.exp (4 * (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hreal (Real.exp_pos (4 * (N : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -4 * (N : ℝ) + 4 * (N : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at this
      exact this
    linarith
  have hlog := Real.log_le_log (by positivity) hdiv
  rw [Real.log_exp] at hlog
  linarith


end Papers.arxiv_1810_11158

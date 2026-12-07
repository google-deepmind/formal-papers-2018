module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.UltrametricVitali
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1806_04636.CantorSpace
public import Papers.arxiv_1806_04636.Defs

import Mathlib.MeasureTheory.Function.EssSup

/-!
# Ultrametric Closed-Ball Correspondence and Dimension Equalities on `CantorSeq`

Formalization of the exact closed-ball/cylinder correspondence under the canonical ultrametric on
$\{0, 1\}^{\mathbb{N}}$, local multifractal dimension computation from cylinder asymptotics, and the
ultrametric multifractal dimension equality (via prefix-minimal disjoint cylinder covers and
`IsUltrametricDist.exists_disjoint_closedBall_covering_ae`) for Example 3.2 of Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 988–1005), proved under standard Lean axioms.

## Source correspondence

- `main.tex:988-1005`: `cantorLevel`, `cantorLevel_spec`, `closedBall_eq_cantorCyl_of_Ioo`,
  `localMultifractalDim_eq_of_tendsto_cantorCyl`, `dim_eq_of_ae_localMultifractalDim_eq_cantor`.

## Formalization notes

None.
-/

public section

open MeasureTheory PaperLib.MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

/-! ### 1. Ultrametric Closed-Ball Correspondence and Dimension Equalities on `CantorSeq` -/

section CantorLocalAndGlobalDims

private lemma exists_pow_le_half {r : ℝ} (hr0 : 0 < r) : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ r :=
  let ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 2 : ℝ) < 1)
  ⟨n, hn.le⟩

/-- Minimal integer `n ≥ 1` with `(1 / 2) ^ n ≤ r < (1 / 2) ^ (n - 1)` for `r ∈ (0, 1)`. -/
noncomputable def cantorLevel (r : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : 0 < r ∧ r < 1 then Nat.find (exists_pow_le_half h.1) else 0

/-- Bracketing inequalities `1 ≤ cantorLevel r` and `(1 / 2) ^ n ≤ r < (1 / 2) ^ (n - 1)` for
`r ∈ (0, 1)`. -/
theorem cantorLevel_spec {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 ≤ cantorLevel r ∧
      (1 / 2 : ℝ) ^ cantorLevel r ≤ r ∧
      r < (1 / 2 : ℝ) ^ (cantorLevel r - 1) := by
  have h : 0 < r ∧ r < 1 := ⟨hr0, hr1⟩
  have hfind := Nat.find_spec (exists_pow_le_half hr0)
  have hne0 : Nat.find (exists_pow_le_half hr0) ≠ 0 := by
    intro h0; have h1 := h0 ▸ hfind; norm_num at h1; linarith
  have hlt : Nat.find (exists_pow_le_half hr0) - 1 < Nat.find (exists_pow_le_half hr0) := by
    omega
  have hmin := not_le.mp (Nat.find_min (exists_pow_le_half hr0) hlt)
  simp only [cantorLevel, h]
  exact ⟨Nat.one_le_iff_ne_zero.mpr hne0, hfind, hmin⟩

/-- Every closed ball of radius `r ∈ (0, 1)` in `CantorSeq` coincides with the cylinder of length
`cantorLevel r`. -/
theorem closedBall_eq_cantorCyl_of_Ioo (x : CantorSeq) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Metric.closedBall x r = cantorCyl x (cantorLevel r) := by
  obtain ⟨hn1, hle, hlt⟩ := cantorLevel_spec hr0 hr1
  refine Subset.antisymm (fun y hy ↦ mem_cantorCyl_iff.mpr fun i hi ↦ ?_) ?_
  · let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
    have hdist : dist y.toSeq x.toSeq < (1 / 2 : ℝ) ^ (cantorLevel r - 1) :=
      (Metric.mem_closedBall.mp hy).trans_lt hlt
    exact PiNat.apply_eq_of_dist_lt hdist (by omega)
  · rw [← closedBall_pow_half_eq_cantorCyl]
    exact Metric.closedBall_subset_closedBall hle

/-- Closed balls of radius `r ≥ 1` cover all of `CantorSeq`. -/
theorem closedBall_eq_univ_of_one_le (x : CantorSeq) {r : ℝ} (hr : 1 ≤ r) :
    Metric.closedBall x r = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro y
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  exact (PiNat.dist_le_one y.toSeq x.toSeq).trans hr

/-- `cantorLevel r` tends to `∞` as `r → 0⁺`. -/
theorem tendsto_cantorLevel_atTop : Tendsto cantorLevel (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hpos zero_lt_one)] with r hr
  have hr1 : r < 1 := hr.2.trans_le (min_le_right _ _)
  have hrN : r < (1 / 2 : ℝ) ^ N := hr.2.trans_le (min_le_left _ _)
  obtain ⟨_, hle, _⟩ := cantorLevel_spec hr.1 hr1
  by_contra hlt; push Not at hlt
  have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ cantorLevel r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
  linarith

/-- Logarithmic scale equivalence `-(cantorLevel r * log 2) / log r → 1` as `r → 0⁺`. -/
theorem tendsto_neg_cantorLevel_mul_log_div_log :
    Tendsto (fun r : ℝ ↦ -((cantorLevel r : ℝ) * Real.log 2) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_inv : Tendsto (fun r : ℝ ↦ -Real.log r / ((cantorLevel r : ℝ) * Real.log 2))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlow : Tendsto (fun r : ℝ ↦ 1 - 1 / (cantorLevel r : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_cantorLevel_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      obtain ⟨hn1, _, hlt⟩ := cantorLevel_spec hr.1 hr.2
      have hn_pos : (0 : ℝ) < cantorLevel r := Nat.cast_pos.mpr hn1
      have hlog_lt : Real.log r < -((cantorLevel r : ℝ) - 1) * Real.log 2 := by
        have hl := Real.log_lt_log hr.1 hlt
        rwa [Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
          Nat.cast_sub hn1, Nat.cast_one, mul_neg, ← neg_mul] at hl
      have h1 : ((cantorLevel r : ℝ) - 1) * Real.log 2 < -Real.log r := by linarith
      have h2 := div_lt_div_of_pos_right h1 (mul_pos hn_pos hlog2)
      have heq : ((cantorLevel r : ℝ) - 1) * Real.log 2 / ((cantorLevel r : ℝ) * Real.log 2) =
          1 - 1 / (cantorLevel r : ℝ) := by
        field_simp [hn_pos.ne', hlog2.ne']
      exact (heq ▸ h2).le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      obtain ⟨hn1, hle, _⟩ := cantorLevel_spec hr.1 hr.2
      have hn_pos : (0 : ℝ) < cantorLevel r := Nat.cast_pos.mpr hn1
      have hlog_le : -(cantorLevel r : ℝ) * Real.log 2 ≤ Real.log r := by
        have hl := Real.log_le_log (by positivity) hle
        rwa [Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
          mul_neg, ← neg_mul] at hl
      exact (div_le_one (mul_pos hn_pos hlog2)).mpr (by linarith)
  have hrec := h_inv.inv₀ one_ne_zero
  simp only [inv_one, inv_div] at hrec
  refine hrec.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hlogr : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
  field_simp [hlogr]

/-- If $\log_2 \mu(I_n(x)) / (-n) \to \alpha$ and $\log_2 \nu(I_n(x)) / (-n) \to \beta$ at
$x \in \mathrm{supp}(\nu)$, then both $\underline{\alpha}_{\mu,\nu}^q(x)$ and
$\overline{\alpha}_{\mu,\nu}^q(x)$ equal $\beta - q \alpha$. -/
theorem localMultifractalDim_eq_of_tendsto_cantorCyl {μ ν : Measure CantorSeq}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q α β : ℝ} {x : CantorSeq}
    (hx : x ∈ ν.support) (hμ_pos : q = 0 ∨ ∀ n : ℕ, 0 < μ (cantorCyl x n))
    (hμ : Tendsto (fun n : ℕ ↦ Real.logb 2 (μ.real (cantorCyl x n)) / (-n)) atTop (𝓝 α))
    (hν : Tendsto (fun n : ℕ ↦ Real.logb 2 (ν.real (cantorCyl x n)) / (-n)) atTop (𝓝 β)) :
    lowerLocalMultifractalDim μ ν q x = ((β - q * α : ℝ) : EReal) ∧
      upperLocalMultifractalDim μ ν q x = ((β - q * α : ℝ) : EReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have ht_ν : Tendsto (fun r ↦ Real.log (ν.real (Metric.closedBall x r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 β) := by
    have hcomp := (hν.comp tendsto_cantorLevel_atTop).mul tendsto_neg_cantorLevel_mul_log_div_log
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    obtain ⟨hn1, _, _⟩ := cantorLevel_spec hr.1 hr.2
    have hn0 : (cantorLevel r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogr : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
    rw [closedBall_eq_cantorCyl_of_Ioo x hr.1 hr.2, Function.comp_apply, Real.logb]
    field_simp [hlog2, hn0, hlogr]
  have ht_ratio : Tendsto (localMultifractalRatio μ ν q x) (𝓝[>] (0 : ℝ))
      (𝓝 ((β - q * α : ℝ) : EReal)) := by
    rcases hμ_pos with rfl | hμp
    · simp only [zero_mul, sub_zero]
      refine (continuous_coe_real_ereal.continuousAt.tendsto.comp ht_ν).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hν0 : 0 < ν (Metric.closedBall x r) :=
        ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x r)
          (Metric.ball_mem_nhds x hr.1)).trans_le (measure_mono Metric.ball_subset_closedBall)
      exact (localMultifractalRatio_zero_of_pos_ne_top μ hν0 (measure_ne_top ν _)).symm
    · have ht_μ : Tendsto (fun r ↦ Real.log (μ.real (Metric.closedBall x r)) / Real.log r)
          (𝓝[>] (0 : ℝ)) (𝓝 α) := by
        have hcomp :=
          (hμ.comp tendsto_cantorLevel_atTop).mul tendsto_neg_cantorLevel_mul_log_div_log
        rw [mul_one] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        obtain ⟨hn1, _, _⟩ := cantorLevel_spec hr.1 hr.2
        have hn0 : (cantorLevel r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlogr : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
        rw [closedBall_eq_cantorCyl_of_Ioo x hr.1 hr.2, Function.comp_apply, Real.logb]
        field_simp [hlog2, hn0, hlogr]
      refine (continuous_coe_real_ereal.continuousAt.tendsto.comp
        (ht_ν.sub (tendsto_const_nhds.mul ht_μ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hν0 : 0 < ν (Metric.closedBall x r) :=
        ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x r)
          (Metric.ball_mem_nhds x hr.1)).trans_le (measure_mono Metric.ball_subset_closedBall)
      have hμ0 : 0 < μ (Metric.closedBall x r) := by
        rw [closedBall_eq_cantorCyl_of_Ioo x hr.1 hr.2]; exact hμp _
      dsimp only [Function.comp_apply]
      rw [localMultifractalRatio_eq_real_of_pos_ne_top q hν0 (measure_ne_top ν _) hμ0
        (measure_ne_top μ _), sub_div, mul_div_assoc]
  rw [lowerLocalMultifractalDim_def, upperLocalMultifractalDim_def]
  exact ⟨ht_ratio.liminf_eq, ht_ratio.limsup_eq⟩

private lemma ofReal_two_rpow_mul_eq_multifractalWeight_cantor (μ : Measure CantorSeq)
    (q t : ℝ) (x : CantorSeq) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2 ^ t) * (μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t)) =
      multifractalWeight μ q t x r := by
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two t).le,
    ← Real.mul_rpow zero_lt_two.le hr.le, ← ENNReal.ofReal_rpow_of_pos (by positivity),
    multifractalWeight_def]

private lemma ereal_le_of_forall_coe_lt_cantor {a b : EReal}
    (h : ∀ t : ℝ, (t : EReal) < a → (t : EReal) ≤ b) : a ≤ b :=
  le_of_not_gt fun hlt ↦
    let ⟨t, hbt, hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt; hbt.not_ge (h t hta)

private lemma ereal_le_of_forall_coe_gt_cantor {a : EReal} {b : ℝ}
    (h : ∀ t : ℝ, b < t → a ≤ (t : EReal)) : a ≤ (b : EReal) :=
  le_of_not_gt fun hlt ↦
    let ⟨t, hbt, hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    hta.not_ge (h t (EReal.coe_lt_coe_iff.mp hbt))

private lemma measure_inter_subBallSet_le_cantor (μ ν : Measure CantorSeq) (q α : ℝ)
    (S : Set CantorSeq) (n : ℕ) :
    ENNReal.ofReal (2 ^ α) *
        ν (S ∩ {x : CantorSeq | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)),
          ν (Metric.closedBall x r) <
            μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ α)}) ≤
      multifractalHausdorffMeasure μ q α S := by
  let A := {x : CantorSeq | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)),
    ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ α)}
  let δ : ℝ := 1 / (n + 2 : ℝ)
  have hδ : 0 < δ := by positivity
  have haux : ENNReal.ofReal (2 ^ α) * ν (S ∩ A) ≤
      multifractalHausdorffPreMeasureAux μ q α δ (S ∩ A) := by
    rcases (S ∩ A).eq_empty_or_nonempty with h_emp | h_ne
    · simp [h_emp]
    rw [multifractalHausdorffPreMeasureAux_def, iSup_pos h_ne]
    refine le_iInf₂ fun I x ↦ le_iInf₂ fun r hc ↦ ?_
    have hcov : S ∩ A ⊆ ⋃ i : I, Metric.closedBall (x i.1) (r i.1) :=
      fun _ hz ↦ let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.subset_iUnion hz)
        mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
    calc ENNReal.ofReal (2 ^ α) * ν (S ∩ A)
      _ ≤ ENNReal.ofReal (2 ^ α) * ∑' i : I, ν (Metric.closedBall (x i.1) (r i.1)) :=
          mul_le_mul' le_rfl ((measure_mono hcov).trans (measure_iUnion_le _))
      _ = ∑' i : I, ENNReal.ofReal (2 ^ α) * ν (Metric.closedBall (x i.1) (r i.1)) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i : I, multifractalWeight μ q α (x i.1) (r i.1) := tsum_le_tsum fun i ↦ by
          have hri : r i.1 ∈ Set.Ioo (0 : ℝ) δ := ⟨hc.radius_pos i.2, hc.radius_lt i.2⟩
          exact (mul_le_mul' le_rfl ((hc.center_mem i.2).2 (r i.1) hri).le).trans_eq
            (ofReal_two_rpow_mul_eq_multifractalWeight_cantor μ q α (x i.1) hri.1)
  exact haux.trans ((multifractalHausdorffPreMeasureAux_le_preMeasure μ q α hδ _).trans
    ((multifractalHausdorffPreMeasure_le_outerMeasure μ q α _).trans
      ((multifractalHausdorffOuterMeasure_le_multifractalHausdorffMeasure μ q α _).trans
        (measure_mono inter_subset_left))))

private lemma essInf_le_lowerMultifractalHausdorffDim_cantor (μ ν : Measure CantorSeq)
    [IsProbabilityMeasure ν] (q : ℝ) {α : ℝ}
    (h : ∀ᵐ x ∂ν, (α : EReal) ≤ lowerLocalMultifractalDim μ ν q x) :
    (α : EReal) ≤ lowerMultifractalHausdorffDim μ ν q := by
  classical
  refine ereal_le_of_forall_coe_lt_cantor fun s hs ↦ ?_
  rw [lowerMultifractalHausdorffDim_def]
  refine le_iInf₂ fun E hνE ↦ le_of_not_gt fun hEs ↦ ?_
  have hsα : (s : EReal) < (α : EReal) := hs
  let subSet : ℕ → Set CantorSeq := fun n ↦
    {x : CantorSeq | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)),
      ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ s)}
  have hU_compl : ν (⋃ n : ℕ, subSet n)ᶜ = 0 := ae_iff.mp (by
    filter_upwards [Measure.support_mem_ae (μ := ν), h] with x hx hα
    have hlt : (s : EReal) < lowerLocalMultifractalDim μ ν q x := hsα.trans_le hα
    obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (eventually_measure_closedBall_lt_of_lt_lowerLocalMultifractalDim hx hlt)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨n, fun r hr ↦ hIoo ⟨hr.1, hr.2.trans_le ?_⟩⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le)
  have hpos_inter : 0 < ν (E ∩ ⋃ n : ℕ, subSet n) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hνE.ne' (le_antisymm ?_ zero_le)
    have hsub : E ⊆ (E ∩ ⋃ n, subSet n) ∪ (⋃ n, subSet n)ᶜ := fun x hx ↦
      if hxU : x ∈ ⋃ n, subSet n then Or.inl ⟨hx, hxU⟩ else Or.inr hxU
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, hU_compl, add_zero]))
  have hsub_union : E ∩ ⋃ n, subSet n ⊆ ⋃ n, E ∩ subSet n :=
    fun _ ⟨hxE, hxU⟩ ↦ let ⟨n, hn⟩ := mem_iUnion.mp hxU; mem_iUnion.mpr ⟨n, hxE, hn⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < ν (E ∩ subSet n) := by
    by_contra hnone; simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hnone
    exact hpos_inter.ne' (measure_mono_null hsub_union (measure_iUnion_null hnone))
  have hMpos : 0 < multifractalHausdorffMeasure μ q s E :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two s)).ne'
      hn.ne').trans_le (measure_inter_subBallSet_le_cantor μ ν q s E n)
  exact hMpos.ne' (multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt hEs)

private lemma upperMultifractalHausdorffDim_le_of_ae_cantor (μ ν : Measure CantorSeq)
    [IsProbabilityMeasure ν] (q : ℝ) {α : ℝ}
    (h : ∀ᵐ x ∂ν, lowerLocalMultifractalDim μ ν q x ≤ (α : EReal)) :
    upperMultifractalHausdorffDim μ ν q ≤ (α : EReal) := by
  classical
  refine ereal_le_of_forall_coe_gt_cantor fun t ht ↦ ?_
  obtain ⟨t', hαt', ht't⟩ := exists_between ht
  let C : Set CantorSeq :=
    {x : CantorSeq | ∀ k : ℕ, ∃ n ≥ k, ∃ _hn : 1 ≤ n,
      μ (cantorCyl x n) ^ q * ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ t) < ν (cantorCyl x n)}
  have hCm : MeasurableSet C := by
    have heq : C = ⋂ k : ℕ, ⋃ n ∈ Set.Ici (max k 1),
        ⋃ w ∈ (wordsOfLength n).filter (fun w ↦
          μ (wordCyl w) ^ q * ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ t) < ν (wordCyl w)),
          wordCyl w := by
      ext x
      simp only [C, mem_iInter, mem_iUnion, mem_Ici, Finset.mem_filter, mem_wordsOfLength,
        exists_prop]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · obtain ⟨n, hnk, _, hlt⟩ := h (max k 1)
        exact ⟨n, hnk, List.ofFn (fun i : Fin n ↦ x.toSeq i.1),
          ⟨⟨by simp, by rwa [← cantorCyl_def]⟩, mem_wordCyl_iff.mpr fun i ↦ by simp⟩⟩
      · obtain ⟨n, hnk, w, ⟨⟨hwlen, hlt⟩, hxw⟩⟩ := h k
        have hceq : cantorCyl x n = wordCyl w := by
          rw [cantorCyl_def]; congr 1
          refine List.ext_getElem (by simp [hwlen]) fun i hi₁ hi₂ ↦ ?_
          simpa using mem_wordCyl_iff.mp hxw ⟨i, hi₂⟩
        exact ⟨n, (le_max_left k 1).trans hnk, (le_max_right k 1).trans hnk, hceq ▸ hlt⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦
      MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ measurableSet_wordCyl _
  have hνC : ν C = 1 := by
    rw [← prob_compl_eq_zero_iff hCm]
    refine ae_iff.mp ?_
    filter_upwards [Measure.support_mem_ae (μ := ν), h] with x hx hα
    have hlt : lowerLocalMultifractalDim μ ν q x < (t' : EReal) :=
      hα.trans_lt (EReal.coe_lt_coe_iff.mpr hαt')
    have hfreq := frequently_lt_measure_closedBall_of_lowerLocalMultifractalDim_lt hx hlt
    intro k
    have hKpos : (0 : ℝ) < max 1 (2 ^ (-t)) := lt_max_of_lt_left zero_lt_one
    have htt' : 0 < t - t' := sub_pos.mpr ht't
    obtain ⟨r₀, hr₀, hr₀_pow⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        max 1 (2 ^ (-t)) * r ^ (t - t') ≤ 1 := by
      have hbd : Tendsto (fun r : ℝ ↦ max 1 (2 ^ (-t)) * r ^ (t - t')) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow htt'.ne'] using (tendsto_const_nhds (x := max 1 (2 ^ (-t)))).mul
          ((Real.continuous_rpow_const htt'.le).continuousWithinAt (s := Set.Ioi 0)
            (x := (0 : ℝ))).tendsto
      obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hbd.eventually (Iio_mem_nhds zero_lt_one))
      exact ⟨δ, hδ, fun r hr ↦ (hIoo hr).le⟩
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        r ∈ Set.Ioo (0 : ℝ) (min (min 1 r₀) ((1 / 2 : ℝ) ^ k)) :=
      Ioo_mem_nhdsGT (lt_min (lt_min zero_lt_one hr₀) (by positivity))
    obtain ⟨r, hr_lt, hr_mem⟩ := (hfreq.and_eventually hsmall).exists
    have hr1 : r < 1 := hr_mem.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hrr₀ : r < r₀ := hr_mem.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hrk : r < (1 / 2 : ℝ) ^ k := hr_mem.2.trans_le (min_le_right _ _)
    obtain ⟨hn1, hle, hlt_prev⟩ := cantorLevel_spec hr_mem.1 hr1
    set n := cantorLevel r
    have hkn : k ≤ n := by
      by_contra! hnk
      have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk.le
      linarith
    have hpow_le : ((1 / 2 : ℝ) ^ n) ^ t ≤ r ^ t' := by
      have h1 : ((1 / 2 : ℝ) ^ n) ^ t ≤ max 1 (2 ^ (-t)) * r ^ t := by
        rcases le_or_gt 0 t with ht0 | htneg
        · calc ((1 / 2 : ℝ) ^ n) ^ t ≤ r ^ t :=
              Real.rpow_le_rpow (by positivity) hle ht0
            _ = 1 * r ^ t := (one_mul _).symm
            _ ≤ max 1 (2 ^ (-t)) * r ^ t :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr_mem.1.le _)
        · have h2n : (1 / 2 : ℝ) ^ n = 2⁻¹ * (1 / 2 : ℝ) ^ (n - 1) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            rw [hm]; simp [pow_succ']
          have hlt2 : r < 2 * (1 / 2 : ℝ) ^ n := by
            rw [h2n]; linarith [hlt_prev]
          have hr_div : r / 2 < (1 / 2 : ℝ) ^ n := by linarith
          calc ((1 / 2 : ℝ) ^ n) ^ t ≤ (r / 2) ^ t :=
                Real.rpow_le_rpow_of_nonpos (div_pos hr_mem.1 zero_lt_two) hr_div.le htneg.le
            _ = 2 ^ (-t) * r ^ t := by
                rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hr_mem.1.le,
                  ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two]; ring_nf
            _ ≤ max 1 (2 ^ (-t)) * r ^ t :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_mem.1.le _)
      calc ((1 / 2 : ℝ) ^ n) ^ t ≤ max 1 (2 ^ (-t)) * r ^ t := h1
        _ = (max 1 (2 ^ (-t)) * r ^ (t - t')) * r ^ t' := by
            rw [mul_assoc, ← Real.rpow_add hr_mem.1, sub_add_cancel]
        _ ≤ 1 * r ^ t' := mul_le_mul_of_nonneg_right (hr₀_pow r ⟨hr_mem.1, hrr₀⟩)
            (Real.rpow_nonneg hr_mem.1.le _)
        _ = r ^ t' := one_mul _
    refine ⟨n, hkn, hn1, ?_⟩
    rw [← closedBall_eq_cantorCyl_of_Ioo x hr_mem.1 hr1]
    exact (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hpow_le)).trans_lt hr_lt
  have hpre_le : ∀ F : Set CantorSeq, F ⊆ C →
      multifractalHausdorffPreMeasure μ q t F ≤
        ENNReal.ofReal (2 ^ t) * ν Set.univ := fun F hFC ↦ by
    rw [multifractalHausdorffPreMeasure_def]
    refine iSup₂_le fun δ hδ ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀F⟩
    · simp
    obtain ⟨k, hk⟩ :=
      exists_pow_lt_of_lt_one (lt_min hδ zero_lt_one) (by norm_num : (1 / 2 : ℝ) < 1)
    have hchoose : ∀ x : F, ∃ w : List Bool, x.1 ∈ wordCyl w ∧ k ≤ w.length ∧ 1 ≤ w.length ∧
        μ (wordCyl w) ^ q * ENNReal.ofReal (((1 / 2 : ℝ) ^ w.length) ^ t) < ν (wordCyl w) := by
      intro ⟨x, hxF⟩
      obtain ⟨n, hnk, hn1, hlt⟩ := hFC hxF k
      let w := List.ofFn (fun i : Fin n ↦ x.toSeq i.1)
      refine ⟨w, mem_wordCyl_iff.mpr fun i ↦ by simp [w],
        by simpa [w] using hnk, by simpa [w] using hn1, ?_⟩
      simpa [w, cantorCyl_def] using hlt
    choose wOf hw_mem hw_len hw_pos hw_lt using hchoose
    let W : Set (List Bool) := Set.range wOf
    let Wmin : Set (List Bool) := {w ∈ W | ∀ u ∈ W, u <+: w → u = w}
    have hmin_cov : ∀ w ∈ W, ∃ u ∈ Wmin, u <+: w := fun w hw ↦ by
      have hex_len : ∃ n : ℕ, ∃ u ∈ W, u <+: w ∧ u.length = n :=
        ⟨w.length, w, hw, List.prefix_rfl, rfl⟩
      classical
      let m := Nat.find hex_len
      obtain ⟨u, huW, huw, hulen⟩ := Nat.find_spec hex_len
      refine ⟨u, ⟨huW, fun v hvW hvu ↦ ?_⟩, huw⟩
      have hlen_le : m ≤ v.length := Nat.find_min' hex_len ⟨v, hvW, hvu.trans huw, rfl⟩
      exact hvu.eq_of_length (le_antisymm (hulen ▸ hvu.length_le) (hulen ▸ hlen_le))
    have hWmin_cnt : Wmin.Countable := Set.Countable.mono (Set.subset_univ _) Set.countable_univ
    have hxW : ∀ u : Wmin, ∃ x : F, wOf x = u.1 := fun u ↦ u.2.1
    choose xOf hxOf using hxW
    let enc : Encodable Wmin := hWmin_cnt.toEncodable
    let I : Set ℕ := Set.range (@Encodable.encode _ enc)
    obtain ⟨u₀_val, hu₀, _⟩ := hmin_cov _ ⟨⟨x₀, hx₀F⟩, rfl⟩
    let u₀ : Wmin := ⟨u₀_val, hu₀⟩
    let dec : ℕ → Wmin := fun m ↦ (@Encodable.decode _ enc m).getD u₀
    let xMap : ℕ → CantorSeq := fun m ↦ (xOf (dec m)).1
    let rMap : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (dec m).1.length
    have hdec (u : Wmin) : dec (@Encodable.encode _ enc u) = u := by
      dsimp [dec]; rw [@Encodable.encodek _ enc u]; rfl
    have hcov : IsCenteredBallCover δ F I xMap rMap := by
      rw [isCenteredBallCover_iff]
      refine ⟨fun m ⟨u, hu⟩ ↦ ?_, fun z hzF ↦ ?_⟩
      · subst hu; dsimp [xMap, rMap]; rw [hdec]
        have hlen : k ≤ u.1.length := by
          obtain ⟨x, hx⟩ := u.2.1; rw [← hx]; exact hw_len x
        have hpow_le : (1 / 2 : ℝ) ^ u.1.length ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
        exact ⟨(xOf u).2, by positivity, hpow_le.trans_lt (hk.trans_le (min_le_left _ _))⟩
      · obtain ⟨u, huMin, huw⟩ := hmin_cov (wOf ⟨z, hzF⟩) ⟨⟨z, hzF⟩, rfl⟩
        refine mem_iUnion₂.mpr ⟨@Encodable.encode _ enc ⟨u, huMin⟩, Set.mem_range_self _, ?_⟩
        dsimp [xMap, rMap]; rw [hdec ⟨u, huMin⟩, closedBall_pow_half_eq_cantorCyl]
        have hx_cyl : cantorCyl (xOf ⟨u, huMin⟩).1 u.length = wordCyl u := by
          have hx_mem : (xOf ⟨u, huMin⟩).1 ∈ wordCyl u := by
            have := hw_mem (xOf ⟨u, huMin⟩); rwa [hxOf ⟨u, huMin⟩] at this
          rw [cantorCyl_def, mem_wordCyl_iff_ofFn.mp hx_mem]
        rw [hx_cyl]
        have hsub : wordCyl (wOf ⟨z, hzF⟩) ⊆ wordCyl u := fun y hy ↦ by
          rw [mem_wordCyl_iff] at hy ⊢
          intro i
          obtain ⟨t, ht⟩ := huw
          have h1 := hy ⟨i.1, by simp [← ht]; omega⟩
          simpa [← ht, List.getElem_append_left i.2] using h1
        exact hsub (hw_mem ⟨z, hzF⟩)
    have hpair : Pairwise (Function.onFun Disjoint fun u : Wmin ↦ wordCyl u.1) := by
      intro u₁ u₂ hne
      apply wordCyl_disjoint_of_not_prefix
      · intro hpre; exact hne (Subtype.ext (u₂.2.2 u₁.1 u₁.2.1 hpre))
      · intro hpre; exact hne (Subtype.ext (u₁.2.2 u₂.1 u₂.2.1 hpre)).symm
    calc multifractalHausdorffPreMeasureAux μ q t δ F
      _ ≤ ∑' m : I, multifractalWeight μ q t (xMap m.1) (rMap m.1) :=
          multifractalHausdorffPreMeasureAux_le hcov
      _ = ∑' u : Wmin, multifractalWeight μ q t (xOf u).1 ((1 / 2 : ℝ) ^ u.1.length) := by
          let e : Wmin ≃ I :=
            { toFun := fun u ↦ ⟨@Encodable.encode _ enc u, Set.mem_range_self _⟩
              invFun := fun m ↦ dec m.1
              left_inv := fun u ↦ hdec u
              right_inv := fun ⟨_, u, rfl⟩ ↦ Subtype.ext (by simp [hdec]) }
          rw [← e.tsum_eq]
          refine tsum_congr fun u ↦ ?_
          dsimp [xMap, rMap, e]; rw [hdec]
      _ ≤ ∑' u : Wmin, ENNReal.ofReal (2 ^ t) * ν (wordCyl u.1) := tsum_le_tsum fun u ↦ by
          have hx_cyl : cantorCyl (xOf u).1 u.1.length = wordCyl u.1 := by
            have hx_mem : (xOf u).1 ∈ wordCyl u.1 := by
              have := hw_mem (xOf u); rwa [hxOf u] at this
            rw [cantorCyl_def, mem_wordCyl_iff_ofFn.mp hx_mem]
          have hlt := hxOf u ▸ hw_lt (xOf u)
          rw [← ofReal_two_rpow_mul_eq_multifractalWeight_cantor μ q t (xOf u).1 (by positivity),
            closedBall_pow_half_eq_cantorCyl, hx_cyl]
          exact mul_le_mul' le_rfl hlt.le
      _ = ENNReal.ofReal (2 ^ t) * ∑' u : Wmin, ν (wordCyl u.1) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (2 ^ t) * ν (⋃ u : Wmin, wordCyl u.1) := by
          have : Countable Wmin := hWmin_cnt.to_subtype
          rw [measure_iUnion hpair (fun _ ↦ measurableSet_wordCyl _)]
      _ ≤ ENNReal.ofReal (2 ^ t) * ν Set.univ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
  have houter : multifractalHausdorffOuterMeasure μ q t C ≤ ENNReal.ofReal (2 ^ t) * ν Set.univ :=
    (multifractalHausdorffOuterMeasure_apply μ q t C).le.trans (iSup₂_le hpre_le)
  have hne_top : multifractalHausdorffMeasure μ q t C ≠ ⊤ := by
    rw [multifractalHausdorffMeasure_apply μ q t hCm]
    exact (houter.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top ν Set.univ))).ne
  exact (upperMultifractalHausdorffDim_le_of_eq_one hνC).trans
    (multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_ne_top hne_top)

private lemma measure_inter_le_multifractalPackingPreMeasure_cantor (μ ν : Measure CantorSeq)
    [IsFiniteMeasure ν] (q α : ℝ) (U : Set CantorSeq) :
    ENNReal.ofReal (2 ^ α) *
        ν (U ∩ {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}) ≤
      multifractalPackingPreMeasure μ q α U := by
  let s := U ∩ {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}
  let f : CantorSeq → Set ℝ := fun x ↦
    {r : ℝ | 0 < r ∧ ν (Metric.closedBall x r) <
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ α)}
  have hf : ∀ x ∈ s, ∀ δ' > 0, (f x ∩ Set.Ioo (0 : ℝ) δ').Nonempty := fun _ hx δ' hδ' ↦
    let ⟨r, hr, hlt⟩ := exists_measure_closedBall_lt_of_lt_upperLocalMultifractalDim
      hx.2.1 hx.2.2 hδ'
    ⟨r, ⟨hr.1, hlt⟩, hr⟩
  rw [multifractalPackingPreMeasure_def]
  refine le_iInf₂ fun δ hδ ↦ ?_
  obtain ⟨t, r, ht_cnt, ht_sub, hr, hnull, hdisj⟩ :=
    IsUltrametricDist.exists_disjoint_closedBall_covering_ae ν f s hf (fun _ ↦ δ) (fun _ _ ↦ hδ)
  rcases t.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀t⟩
  · have hs0 : ν s = 0 := by simpa using hnull
    simp [s, hs0]
  let enc : Encodable ↥t := ht_cnt.toEncodable
  let I : Set ℕ := Set.range (@Encodable.encode _ enc)
  let dec : ℕ → ↥t := fun k ↦ (@Encodable.decode _ enc k).getD ⟨x₀, hx₀t⟩
  have hdec (y : ↥t) : dec (@Encodable.encode _ enc y) = y := by
    dsimp [dec]; rw [@Encodable.encodek _ enc y]; rfl
  let xi : ℕ → CantorSeq := fun k ↦ (dec k).1
  let ri : ℕ → ℝ := fun k ↦ r (dec k).1
  have hp : IsCenteredBallPacking δ U I xi ri := by
    rw [isCenteredBallPacking_iff]
    refine ⟨fun k ⟨y, hy⟩ ↦ ?_, fun k₁ ⟨y₁, hy₁⟩ k₂ ⟨y₂, hy₂⟩ hk ↦ ?_⟩
    · subst hy; dsimp [xi, ri]; rw [hdec]
      exact ⟨(ht_sub y.2).1, (hr y.1 y.2).2.1, (hr y.1 y.2).2.2⟩
    · subst hy₁; subst hy₂; dsimp [Function.onFun, xi, ri]; rw [hdec, hdec]
      exact hdisj y₁.2 y₂.2 fun heq ↦ hk (congrArg (@Encodable.encode _ enc) (Subtype.ext heq))
  have hpair : Pairwise
      (Function.onFun Disjoint fun k : I ↦ Metric.closedBall (xi k.1) (ri k.1)) :=
    fun a b hab ↦ hp.pairwise_disjoint a.2 b.2 (Subtype.coe_injective.ne hab)
  have hsub_cov : s ⊆ (⋃ k : I, Metric.closedBall (xi k.1) (ri k.1)) ∪
      (s \ ⋃ y ∈ t, Metric.closedBall y (r y)) := fun z hz ↦ by
    by_cases hzc : z ∈ ⋃ y ∈ t, Metric.closedBall y (r y)
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hzc
      refine Or.inl (mem_iUnion.mpr ⟨⟨@Encodable.encode _ enc ⟨y, hy⟩, Set.mem_range_self _⟩, ?_⟩)
      simpa [xi, ri, hdec] using hzy
    · exact Or.inr ⟨hz, hzc⟩
  calc ENNReal.ofReal (2 ^ α) * ν s
    _ ≤ ENNReal.ofReal (2 ^ α) * ν (⋃ k : I, Metric.closedBall (xi k.1) (ri k.1)) :=
        mul_le_mul' le_rfl ((measure_mono hsub_cov).trans
          ((measure_union_le _ _).trans (by simp [hnull])))
    _ = ∑' k : I, ENNReal.ofReal (2 ^ α) * ν (Metric.closedBall (xi k.1) (ri k.1)) := by
        rw [measure_iUnion hpair (fun _ ↦ measurableSet_closedBall), ENNReal.tsum_mul_left]
    _ ≤ ∑' k : I, multifractalWeight μ q α (xi k.1) (ri k.1) := tsum_le_tsum fun ⟨k, ⟨y, hy⟩⟩ ↦ by
        subst hy; dsimp [xi, ri]; rw [hdec]
        exact (mul_le_mul' le_rfl (hr y.1 y.2).1.2.le).trans_eq
          (ofReal_two_rpow_mul_eq_multifractalWeight_cantor μ q α y.1 (hr y.1 y.2).2.1)
    _ ≤ multifractalPackingPreMeasureAux μ q α δ U := le_multifractalPackingPreMeasureAux hp

private lemma le_lowerMultifractalPackingDim_of_ae_cantor (μ ν : Measure CantorSeq)
    [IsProbabilityMeasure ν] (q : ℝ) {α : ℝ}
    (h : ∀ᵐ x ∂ν, (α : EReal) ≤ upperLocalMultifractalDim μ ν q x) :
    (α : EReal) ≤ lowerMultifractalPackingDim μ ν q := by
  classical
  refine ereal_le_of_forall_coe_lt_cantor fun s hs ↦ ?_
  rw [lowerMultifractalPackingDim_def]
  refine le_iInf₂ fun E hνE ↦ le_of_not_gt fun hEs ↦ ?_
  let F := {x ∈ ν.support | (s : EReal) < upperLocalMultifractalDim μ ν q x}
  have hF_compl : ν Fᶜ = 0 := ae_iff.mp (by
    filter_upwards [Measure.support_mem_ae (μ := ν), h] with x hx hα
    exact ⟨hx, hs.trans_le hα⟩)
  have hpos_EF : 0 < ν (E ∩ F) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hνE.ne' (le_antisymm ?_ zero_le)
    have hsub : E ⊆ (E ∩ F) ∪ Fᶜ := fun x hx ↦
      if hxF : x ∈ F then Or.inl ⟨hx, hxF⟩ else Or.inr hxF
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [h0, hF_compl]))
  have hM : ENNReal.ofReal (2 ^ s) * ν (E ∩ F) ≤ multifractalPackingMeasure μ q s E := by
    refine le_trans ?_ (multifractalPackingOuterMeasure_le_multifractalPackingMeasure μ q s E)
    rw [multifractalPackingOuterMeasure_apply]
    refine le_iInf₂ fun u hu ↦ ?_
    have hcov : E ∩ F ⊆ ⋃ n, u n ∩ F := fun _ ⟨hxE, hxF⟩ ↦
      let ⟨n, hn⟩ := mem_iUnion.mp (hu hxE); mem_iUnion.mpr ⟨n, hn, hxF⟩
    calc ENNReal.ofReal (2 ^ s) * ν (E ∩ F)
      _ ≤ ENNReal.ofReal (2 ^ s) * ∑' n, ν (u n ∩ F) :=
          mul_le_mul' le_rfl ((measure_mono hcov).trans (measure_iUnion_le _))
      _ = ∑' n, ENNReal.ofReal (2 ^ s) * ν (u n ∩ F) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' n, multifractalPackingPreMeasure μ q s (u n) :=
          tsum_le_tsum fun n ↦ measure_inter_le_multifractalPackingPreMeasure_cantor μ ν q s (u n)
  have hMpos : 0 < multifractalPackingMeasure μ q s E :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two s)).ne'
      hpos_EF.ne').trans_le hM
  exact hMpos.ne' (multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt hEs)

private lemma upperMultifractalPackingDim_le_of_ae_cantor (μ ν : Measure CantorSeq)
    [IsProbabilityMeasure ν] (q : ℝ) {α : ℝ}
    (h : ∀ᵐ x ∂ν, upperLocalMultifractalDim μ ν q x ≤ (α : EReal)) :
    upperMultifractalPackingDim μ ν q ≤ (α : EReal) := by
  classical
  refine ereal_le_of_forall_coe_gt_cantor fun t ht ↦ ?_
  let D : ℕ → Set CantorSeq := fun N ↦
    {x ∈ ν.support | ∀ n ≥ N, 1 ≤ n →
      μ (cantorCyl x n) ^ q * ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ t) ≤ ν (cantorCyl x n)}
  have hDm : ∀ N, MeasurableSet (D N) := fun N ↦ by
    have heq : D N = ν.support ∩ ⋂ n ∈ Set.Ici (max N 1),
        ⋃ w ∈ (wordsOfLength n).filter (fun w ↦
          μ (wordCyl w) ^ q * ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ t) ≤ ν (wordCyl w)),
          wordCyl w := by
      ext x
      simp only [D, mem_inter_iff, mem_iInter, mem_Ici, mem_iUnion, Finset.mem_filter,
        mem_wordsOfLength, exists_prop]
      refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h n hnN hn1 ↦ ?_⟩
      · have hle_n := h n ((le_max_left N 1).trans hn) ((le_max_right N 1).trans hn)
        refine ⟨List.ofFn (fun i : Fin n ↦ x.toSeq i.1), ⟨⟨by simp, by rwa [← cantorCyl_def]⟩,
          mem_wordCyl_iff.mpr fun i ↦ by simp⟩⟩
      · obtain ⟨w, ⟨⟨hwlen, hle⟩, hxw⟩⟩ := h n (max_le hnN hn1)
        have hceq : cantorCyl x n = wordCyl w := by
          rw [cantorCyl_def]; congr 1
          refine List.ext_getElem (by simp [hwlen]) fun i hi₁ hi₂ ↦ ?_
          simpa using mem_wordCyl_iff.mp hxw ⟨i, hi₂⟩
        exact hceq ▸ hle
    rw [heq]
    exact Measure.isClosed_support.measurableSet.inter
      (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ measurableSet_wordCyl _)
  have hνD : ν (⋃ N : ℕ, D N) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hDm)]
    refine ae_iff.mp ?_
    filter_upwards [Measure.support_mem_ae (μ := ν), h] with x hx hα
    rw [mem_iUnion]
    have hev := eventually_lt_measure_closedBall_of_upperLocalMultifractalDim_lt hx
      (hα.trans_lt (EReal.coe_lt_coe_iff.mpr ht))
    obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (lt_min hδ zero_lt_one) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, hx, fun n hnN _ ↦ ?_⟩
    have hpow_lt : (1 / 2 : ℝ) ^ n < δ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN).trans_lt
        (hN.trans_le (min_le_left _ _))
    rw [← closedBall_pow_half_eq_cantorCyl x n]
    exact (hIoo ⟨by positivity, hpow_lt⟩).le
  have hdim_D : ∀ N : ℕ, multifractalPackingDim μ q (D N) ≤ (t : EReal) := fun N ↦ by
    let δ₀ : ℝ := (1 / 2 : ℝ) ^ (N + 1)
    have hδ₀ : 0 < δ₀ := by positivity
    let Mt : ℝ := max (2 ^ t) (4 ^ t)
    have hMt_pos : 0 < Mt := lt_max_of_lt_left (Real.rpow_pos_of_pos zero_lt_two t)
    have haux : multifractalPackingPreMeasureAux μ q t δ₀ (D N) ≤
        ENNReal.ofReal Mt * ν Set.univ := by
      refine multifractalPackingPreMeasureAux_le fun I x r hp ↦ ?_
      have hpair : Pairwise (Function.onFun Disjoint
          fun i : ↥I ↦ Metric.closedBall (x i.1) (r i.1)) :=
        fun a b hab ↦ hp.pairwise_disjoint a.2 b.2 (Subtype.coe_injective.ne hab)
      calc ∑' i : I, multifractalWeight μ q t (x i.1) (r i.1)
        _ ≤ ∑' i : I, ENNReal.ofReal Mt * ν (Metric.closedBall (x i.1) (r i.1)) :=
            tsum_le_tsum fun i ↦ by
              have hr0 : 0 < r i.1 := hp.radius_pos i.2
              have hrδ : r i.1 < δ₀ := hp.radius_lt i.2
              have hr1 : r i.1 < 1 := hrδ.trans_le
                (pow_le_one₀ (by norm_num) (by norm_num))
              obtain ⟨hn1, hle, hlt⟩ := cantorLevel_spec hr0 hr1
              set n := cantorLevel (r i.1)
              have hnN : N ≤ n := by
                by_contra! hltN
                have h1 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ n :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                linarith
              have h2r_le : (2 * r i.1) ^ t ≤ Mt * ((1 / 2 : ℝ) ^ n) ^ t := by
                rcases le_or_gt 0 t with ht0 | htneg
                · have h2n : (1 / 2 : ℝ) ^ n = 2⁻¹ * (1 / 2 : ℝ) ^ (n - 1) := by
                    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
                    rw [hm]; simp [pow_succ']
                  have hr2 : 2 * r i.1 ≤ 4 * (1 / 2 : ℝ) ^ n := by
                    rw [h2n]; linarith [hlt]
                  calc (2 * r i.1) ^ t ≤ (4 * (1 / 2 : ℝ) ^ n) ^ t :=
                        Real.rpow_le_rpow (by positivity) hr2 ht0
                    _ = 4 ^ t * ((1 / 2 : ℝ) ^ n) ^ t :=
                        Real.mul_rpow (by norm_num) (by positivity)
                    _ ≤ Mt * ((1 / 2 : ℝ) ^ n) ^ t :=
                        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
                · calc (2 * r i.1) ^ t ≤ (2 * (1 / 2 : ℝ) ^ n) ^ t :=
                      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) htneg.le
                    _ = 2 ^ t * ((1 / 2 : ℝ) ^ n) ^ t :=
                        Real.mul_rpow (by norm_num) (by positivity)
                    _ ≤ Mt * ((1 / 2 : ℝ) ^ n) ^ t :=
                        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
              have hw_le : multifractalWeight μ q t (x i.1) (r i.1) ≤
                  ENNReal.ofReal Mt * (μ (cantorCyl (x i.1) n) ^ q *
                    ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ t)) := by
                rw [multifractalWeight_def, closedBall_eq_cantorCyl_of_Ioo (x i.1) hr0 hr1,
                  ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r i.1),
                  mul_left_comm, ← ENNReal.ofReal_mul hMt_pos.le]
                exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h2r_le)
              refine hw_le.trans (mul_le_mul' le_rfl ?_)
              rw [closedBall_eq_cantorCyl_of_Ioo (x i.1) hr0 hr1]
              exact (hp.center_mem i.2).2 n hnN hn1
        _ = ENNReal.ofReal Mt * ∑' i : I, ν (Metric.closedBall (x i.1) (r i.1)) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal Mt * ν (⋃ i : I, Metric.closedBall (x i.1) (r i.1)) := by
            rw [measure_iUnion hpair (fun _ ↦ measurableSet_closedBall)]
        _ ≤ ENNReal.ofReal Mt * ν Set.univ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
    have hne_top : multifractalPackingMeasure μ q t (D N) ≠ ⊤ :=
      (((multifractalPackingMeasure_le_preMeasure μ q t (hDm N)).trans
        ((multifractalPackingPreMeasure_le_aux μ q t hδ₀ _).trans haux)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ))).ne
    exact multifractalPackingDim_le_of_multifractalPackingMeasure_ne_top hne_top
  have hdimU : multifractalPackingDim μ q (⋃ N : ℕ, D N) ≤ (t : EReal) := by
    rw [multifractalPackingDim_iUnion]; exact iSup_le hdim_D
  exact (upperMultifractalPackingDim_le_of_eq_one hνD).trans hdimU

/-- Constant $\nu$-almost-everywhere local multifractal dimension on `CantorSeq` implies
$(q, \mu)$-unidimensionality, exact packing dimension, and all four global dimensions equal to
$\alpha$ (ultrametric substitute for Theorem 3.2 / Remark 3.3 without Besicovitch). -/
theorem dim_eq_of_ae_localMultifractalDim_eq_cantor (μ ν : Measure CantorSeq)
    [IsProbabilityMeasure ν] (q : ℝ) (α : ℝ)
    (h : ∀ᵐ x ∂ν, lowerLocalMultifractalDim μ ν q x = (α : EReal) ∧
      upperLocalMultifractalDim μ ν q x = (α : EReal)) :
    IsMultifractalUnidimensional μ ν q ∧ IsExactMultifractalPackingDim μ ν q ∧
      lowerMultifractalHausdorffDim μ ν q = (α : EReal) ∧
      upperMultifractalHausdorffDim μ ν q = (α : EReal) ∧
      lowerMultifractalPackingDim μ ν q = (α : EReal) ∧
      upperMultifractalPackingDim μ ν q = (α : EReal) := by
  have hloH := le_antisymm
    ((lowerMultifractalHausdorffDim_le_upper μ ν q).trans
      (upperMultifractalHausdorffDim_le_of_ae_cantor μ ν q (h.mono fun _ hx ↦ hx.1.le)))
    (essInf_le_lowerMultifractalHausdorffDim_cantor μ ν q (h.mono fun _ hx ↦ hx.1.symm.le))
  have hhiH := le_antisymm
    (upperMultifractalHausdorffDim_le_of_ae_cantor μ ν q (h.mono fun _ hx ↦ hx.1.le))
    (hloH ▸ lowerMultifractalHausdorffDim_le_upper μ ν q)
  have hloP := le_antisymm
    ((lowerMultifractalPackingDim_le_upper μ ν q).trans
      (upperMultifractalPackingDim_le_of_ae_cantor μ ν q (h.mono fun _ hx ↦ hx.2.le)))
    (le_lowerMultifractalPackingDim_of_ae_cantor μ ν q (h.mono fun _ hx ↦ hx.2.symm.le))
  have hhiP := le_antisymm
    (upperMultifractalPackingDim_le_of_ae_cantor μ ν q (h.mono fun _ hx ↦ hx.2.le))
    (hloP ▸ lowerMultifractalPackingDim_le_upper μ ν q)
  rw [isMultifractalUnidimensional_iff, isExactMultifractalPackingDim_iff]
  exact ⟨hhiH.trans hloH.symm, hhiP.trans hloP.symm, hloH, hhiH, hloP, hhiP⟩

end CantorLocalAndGlobalDims

end Papers.arxiv_1806_04636

end

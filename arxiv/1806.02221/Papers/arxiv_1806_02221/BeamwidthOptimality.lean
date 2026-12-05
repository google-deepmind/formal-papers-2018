module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Mohammad
   Shikh-Bahaei, Wei Xu, Ming Chen, Maged Elkashlan, Arumugam Nallanathan, "Joint Altitude,
   Beamwidth, Location and Bandwidth Optimization for UAV-Enabled Communications",
   arXiv:1806.02221 (v1), https://arxiv.org/abs/1806.02221. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_02221.AltitudeBeamwidth
import Mathlib.Topology.Order.Compact

/-!
# Case-2 Interval Reduction and Global Optimality Assembly for Problem (6)

This module completes the formalization of Section III.A of Yang et al., *Joint Altitude,
Beamwidth, Location and Bandwidth Optimization for UAV-Enabled Communications*
(`arXiv:1806.02221v1`), proving:

1. The closed-interval reduction (Eq. (18)) and exact feasibility criterion
   $\bar{\Theta}_{\min} \le \bar{\Theta}_{\max}$ for Case 2 (Problem (11) with the upper
   altitude constraint $H^* \le H_{\max}$ from (6d) restored) when $\alpha = 2$.
2. Existence and uniqueness of the Case-2 optimal beamwidth $\Theta_2^*$ whenever Case 2 is
   feasible for $\alpha = 2$.
3. Exhaustiveness of Case 1 and Case 2 for Problem (6) and the Case-1-vs-Case-2 objective
   comparison theorem solving Problem (6) globally for general $\alpha \ge 2$ and constructively
   for $\alpha = 2$.

## Main declarations

- `Papers.arxiv_1806_02221.UavSystem.case2UserFeasibleSet`,
  `Papers.arxiv_1806_02221.UavSystem.case2UserThetaMin`,
  `Papers.arxiv_1806_02221.UavSystem.case2UserThetaMax`: per-terminal Case-2 feasible
  beamwidth intervals $[\Theta_k^{\min}, \Theta_k^{\max}]$ on $[\Theta_{\min}, \Theta_{\max}]$.
- `Papers.arxiv_1806_02221.UavSystem.case2ThetaMin`,
  `Papers.arxiv_1806_02221.UavSystem.case2ThetaMax`: intersected Case-2 interval endpoints
  $\bar{\Theta}_{\min}, \bar{\Theta}_{\max}$ of Eq. (18).
- `Papers.arxiv_1806_02221.UavSystem.isCase2Feasible_iff_mem_Icc_alpha_eq_two`,
  `Papers.arxiv_1806_02221.UavSystem.case2_alphaTwo_feasible_iff`: closed-interval reduction
  (Eq. (18)) and exact Case-2 feasibility criterion $\bar{\Theta}_{\min} \le \bar{\Theta}_{\max}$.
- `Papers.arxiv_1806_02221.UavSystem.case2_alphaTwo_existsUnique_globalMin`: existence and
  uniqueness of the Case-2 global minimizer for $\alpha = 2$.
- `Papers.arxiv_1806_02221.UavSystem.subproblem1_feasible_cases`,
  `Papers.arxiv_1806_02221.UavSystem.subproblem1_feasible_iff_case1_or_case2`,
  `Papers.arxiv_1806_02221.UavSystem.subproblem1_globalMin_of_case1_and_case2`,
  `Papers.arxiv_1806_02221.UavSystem.subproblem1_exists_globalMin_of_alpha_eq_two`: Case-1-vs-Case-2
  reduction and global optimality comparison solving Problem (6).

## Source correspondence

- `case2UserThetaMin`, `case2UserThetaMax`, `case2ThetaMin`, `case2ThetaMax`,
  `isCase2Feasible_iff_mem_Icc_alpha_eq_two`, `case2_alphaTwo_feasible_iff`: Section III.A,
  Eq. (18) and feasibility criterion.
- `case2_alphaTwo_existsUnique_globalMin`: Section III.A, Case-2 three-case global minimization.
- `subproblem1_feasible_cases`, `subproblem1_globalMin_of_case1_and_case2`,
  `subproblem1_exists_globalMin_of_alpha_eq_two`: Section III.A, Case-1-vs-Case-2 comparison for
  Problem (6).
-/

public section

namespace Papers.arxiv_1806_02221

namespace UavSystem

variable {K : ℕ} (sys : UavSystem K)

/-! ### Case-2 Closed-Interval Reduction (Eq. (18)) for `\alpha = 2` -/

/-- Per-terminal Case-2 power-feasible beamwidth subset on `[\Theta_{\min}, \Theta_{\max}]`
for `\alpha = 2`. -/
def case2UserFeasibleSet (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (k : Fin K) : Set ℝ :=
  {Θ ∈ Set.Icc sys.thetaMin sys.thetaMax |
    sys.subproblem1Coeff w k *
      beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ ≤ sys.maxPower k}

theorem mem_case2UserFeasibleSet_iff {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} {k : Fin K}
    {Θ : ℝ} :
    Θ ∈ sys.case2UserFeasibleSet y w k ↔
      (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax) ∧
      sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ ≤ sys.maxPower k :=
  Iff.rfl

/-- Lower endpoint `\Theta_k^{\min}` of terminal `k`'s Case-2 feasible beamwidth interval on
`[\Theta_{\min}, \Theta_{\max}]` for `\alpha = 2` (set to `\Theta_{\max} + 1` when empty). -/
noncomputable def case2UserThetaMin (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (k : Fin K) : ℝ := by
  classical
  exact if (sys.case2UserFeasibleSet y w k).Nonempty then
    sInf (sys.case2UserFeasibleSet y w k)
  else sys.thetaMax + 1

/-- Upper endpoint `\Theta_k^{\max}` of terminal `k`'s Case-2 feasible beamwidth interval on
`[\Theta_{\min}, \Theta_{\max}]` for `\alpha = 2` (set to `\Theta_{\min} - 1` when empty). -/
noncomputable def case2UserThetaMax (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (k : Fin K) : ℝ := by
  classical
  exact if (sys.case2UserFeasibleSet y w k).Nonempty then
    sSup (sys.case2UserFeasibleSet y w k)
  else sys.thetaMin - 1

/-- Intersected Case-2 lower endpoint
`\bar{\Theta}_{\min} = \max\{\max_k \Theta_k^{\min}, \Theta_{\min},
\arctan(\sqrt{D_{\max}} / H_{\max})\}` in Eq. (18) (with `H^* \le H_{\max}` restored). -/
noncomputable def case2ThetaMin (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) : ℝ :=
  max (max (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩)
      (sys.case2UserThetaMin y w)) sys.thetaMin)
    (Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMax))

/-- Intersected Case-2 upper endpoint
`\bar{\Theta}_{\max} = \min\{\min_k \Theta_k^{\max}, \Theta_{\max},
\arctan(\sqrt{D_{\max}} / H_{\min})\}` in Eq. (18). -/
noncomputable def case2ThetaMax (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) : ℝ :=
  min (min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩)
      (sys.case2UserThetaMax y w)) sys.thetaMax)
    (Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin))

private lemma isClosed_case2UserFeasibleSet (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (k : Fin K) : IsClosed (sys.case2UserFeasibleSet y w k) := by
  have hsub : Set.Icc sys.thetaMin sys.thetaMax ⊆ Set.Ioo 0 (Real.pi / 2) :=
    fun Θ hΘ ↦ ⟨lt_of_lt_of_le sys.hThetaMin hΘ.1, lt_of_le_of_lt hΘ.2 sys.hThetaMax⟩
  have hcont : ContinuousOn (fun Θ ↦ sys.subproblem1Coeff w k *
      beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ)
      (Set.Icc sys.thetaMin sys.thetaMax) := fun Θ hΘ ↦
    (continuousAt_const.mul
      (hasDerivAt_beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y)
        (hsub hΘ)).continuousAt).continuousWithinAt
  have hset : sys.case2UserFeasibleSet y w k = Set.Icc sys.thetaMin sys.thetaMax ∩
      (fun Θ ↦ sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ) ⁻¹'
        Set.Iic (sys.maxPower k) := rfl
  rw [hset]
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

private lemma isCompact_case2UserFeasibleSet (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (k : Fin K) : IsCompact (sys.case2UserFeasibleSet y w k) :=
  IsCompact.of_isClosed_subset isCompact_Icc
    (sys.isClosed_case2UserFeasibleSet y w k) (fun _ h ↦ h.1)

private lemma convex_case2UserFeasibleSet {y : EuclideanSpace ℝ (Fin 2)}
    (hDmax : 0 < sys.maxGtHorizDistSq y) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (k : Fin K) :
    Convex ℝ (sys.case2UserFeasibleSet y w k) := by
  have hset : sys.case2UserFeasibleSet y w k = Set.Icc sys.thetaMin sys.thetaMax ∩
      {x ∈ Set.Ioo 0 (Real.pi / 2) | sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) x ≤ sys.maxPower k} := by
    ext Θ
    simp only [mem_case2UserFeasibleSet_iff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
      Set.mem_Ioo]
    exact ⟨fun ⟨hI, hP⟩ ↦ ⟨hI, ⟨lt_of_lt_of_le sys.hThetaMin hI.1,
        lt_of_le_of_lt hI.2 sys.hThetaMax⟩, hP⟩,
      fun ⟨hI, _, hP⟩ ↦ ⟨hI, hP⟩⟩
  rw [hset]
  exact (convex_Icc _ _).inter (convex_beamObjTerm_sublevel hDmax
    (sys.gtHorizDistSq_nonneg y k) (sys.subproblem1Coeff_pos hw k))

private lemma isCompact_convex_eq_Icc {S : Set ℝ} (hne : S.Nonempty) (hc : IsCompact S)
    (hconv : Convex ℝ S) : S = Set.Icc (sInf S) (sSup S) := by
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩
  · rintro ⟨hlo, hhi⟩
    have hinf : sInf S ∈ S := hc.isClosed.csInf_mem hne hc.bddBelow
    have hsup : sSup S ∈ S := hc.isClosed.csSup_mem hne hc.bddAbove
    rcases eq_or_lt_of_le (le_trans hlo hhi) with heq | hlt
    · have hx : x = sInf S := le_antisymm (heq ▸ hhi) hlo
      rwa [hx]
    · set t : ℝ := (x - sInf S) / (sSup S - sInf S)
      have hden : 0 < sSup S - sInf S := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
      have ht1 : 0 ≤ 1 - t := by
        rw [sub_nonneg, div_le_one hden]
        linarith
      have hsum : (1 - t) + t = 1 := by ring
      have hcomb : (1 - t) • sInf S + t • sSup S = x := by
        simp only [smul_eq_mul, t]
        field_simp [hden.ne']
        ring
      rw [← hcomb]
      exact hconv hinf hsup ht1 ht0 hsum

/-- Each terminal's power sublevel set on `[\Theta_{\min}, \Theta_{\max}]` equals the closed
interval `[\Theta_k^{\min}, \Theta_k^{\max}]` when `D_{\max} > 0` and `\alpha = 2`. -/
theorem case2UserFeasibleSet_eq_Icc {y : EuclideanSpace ℝ (Fin 2)}
    (hDmax : 0 < sys.maxGtHorizDistSq y) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (k : Fin K) :
    sys.case2UserFeasibleSet y w k =
      Set.Icc (sys.case2UserThetaMin y w k) (sys.case2UserThetaMax y w k) := by
  unfold case2UserThetaMin case2UserThetaMax
  split_ifs with hne
  · exact isCompact_convex_eq_Icc hne (sys.isCompact_case2UserFeasibleSet y w k)
      (sys.convex_case2UserFeasibleSet hDmax hw k)
  · have hemp : sys.case2UserFeasibleSet y w k = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]
    exact (Set.Icc_eq_empty_iff.mpr (by linarith [sys.hThetaBounds])).symm

/-- Exact closed-interval reduction (Eq. (18)) of Case-2 feasibility for `\alpha = 2`:
`\Theta` is Case-2 feasible if and only if `\bar{\Theta}_{\min} \le \Theta \le
\bar{\Theta}_{\max}`. -/
theorem isCase2Feasible_iff_mem_Icc_alpha_eq_two (hAlpha : sys.pathLossExp = 2)
    {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) {Θ : ℝ} :
    sys.IsCase2Feasible y w Θ ↔
      sys.case2ThetaMin y w ≤ Θ ∧ Θ ≤ sys.case2ThetaMax y w := by
  constructor
  · intro hf
    have hDmax : 0 < sys.maxGtHorizDistSq y := sys.maxGtHorizDistSq_pos_of_isCase2Feasible hf
    obtain ⟨hp, harc_min, harc_max, hθmin, hθmax⟩ :=
      (sys.isCase2Feasible_iff_alpha_eq_two hAlpha).mp hf
    have hk_mem : ∀ k, sys.case2UserThetaMin y w k ≤ Θ ∧ Θ ≤ sys.case2UserThetaMax y w k := by
      intro k
      have hm : Θ ∈ sys.case2UserFeasibleSet y w k := ⟨⟨hθmin, hθmax⟩, hp k⟩
      rw [sys.case2UserFeasibleSet_eq_Icc hDmax hw k] at hm
      exact hm
    unfold case2ThetaMin case2ThetaMax
    refine ⟨max_le (max_le ?_ hθmin) harc_min, le_min (le_min ?_ hθmax) harc_max⟩
    · rw [Finset.sup'_le_iff]
      exact fun k _ ↦ (hk_mem k).1
    · rw [Finset.le_inf'_iff]
      exact fun k _ ↦ (hk_mem k).2
  · rintro ⟨hlo, hhi⟩
    unfold case2ThetaMin at hlo
    unfold case2ThetaMax at hhi
    have hsup_le : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩)
        (sys.case2UserThetaMin y w) ≤ Θ :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlo)
    have hθmin : sys.thetaMin ≤ Θ :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlo)
    have harc_min : Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMax) ≤ Θ :=
      le_trans (le_max_right _ _) hlo
    have hinf_ge : Θ ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩)
        (sys.case2UserThetaMax y w) :=
      le_trans hhi (le_trans (min_le_left _ _) (min_le_left _ _))
    have hθmax : Θ ≤ sys.thetaMax :=
      le_trans hhi (le_trans (min_le_left _ _) (min_le_right _ _))
    have harc_max : Θ ≤ Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) :=
      le_trans hhi (min_le_right _ _)
    have harc_pos : 0 < Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) :=
      lt_of_lt_of_le (lt_of_lt_of_le sys.hThetaMin hθmin) harc_max
    have hdiv_pos : 0 < Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin := by
      by_contra hle
      push Not at hle
      have h0 : Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) ≤ Real.arctan 0 :=
        Real.arctan_le_arctan_iff.mpr hle
      rw [Real.arctan_zero] at h0
      linarith
    have hDmax : 0 < sys.maxGtHorizDistSq y :=
      Real.sqrt_pos.mp ((div_pos_iff_of_pos_right sys.hHMin).mp hdiv_pos)
    rw [sys.isCase2Feasible_iff_alpha_eq_two hAlpha]
    refine ⟨fun k ↦ ?_, harc_min, harc_max, hθmin, hθmax⟩
    have hm : Θ ∈ Set.Icc (sys.case2UserThetaMin y w k) (sys.case2UserThetaMax y w k) :=
      ⟨le_trans (Finset.le_sup' (sys.case2UserThetaMin y w) (Finset.mem_univ k)) hsup_le,
       le_trans hinf_ge (Finset.inf'_le (sys.case2UserThetaMax y w) (Finset.mem_univ k))⟩
    rw [← sys.case2UserFeasibleSet_eq_Icc hDmax hw k] at hm
    exact hm.2

/-- Exact feasibility criterion for Case 2 when `\alpha = 2` (Section III.A, Eq. (18)):
Problem (11) (with `H^* \le H_{\max}`) is feasible if and only if
`\bar{\Theta}_{\min} \le \bar{\Theta}_{\max}`. -/
theorem case2_alphaTwo_feasible_iff (hAlpha : sys.pathLossExp = 2)
    {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    (∃ Θ, sys.IsCase2Feasible y w Θ) ↔ sys.case2ThetaMin y w ≤ sys.case2ThetaMax y w := by
  constructor
  · rintro ⟨Θ, hf⟩
    obtain ⟨hlo, hhi⟩ := (sys.isCase2Feasible_iff_mem_Icc_alpha_eq_two hAlpha hw).mp hf
    exact le_trans hlo hhi
  · intro hle
    exact ⟨sys.case2ThetaMin y w,
      (sys.isCase2Feasible_iff_mem_Icc_alpha_eq_two hAlpha hw).mpr ⟨le_rfl, hle⟩⟩

/-- Existence and uniqueness of the Case-2 global minimizer `\Theta_2^*` for `\alpha = 2`
whenever `\bar{\Theta}_{\min} \le \bar{\Theta}_{\max}`. -/
theorem case2_alphaTwo_existsUnique_globalMin (hAlpha : sys.pathLossExp = 2)
    {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hfeas : sys.case2ThetaMin y w ≤ sys.case2ThetaMax y w) :
    ∃! ΘStar : ℝ, sys.IsCase2Feasible y w ΘStar ∧
      ∀ Θ, sys.IsCase2Feasible y w Θ →
        sys.weightedBeamObj y w ΘStar ≤ sys.weightedBeamObj y w Θ := by
  have hiff : ∀ Θ, sys.IsCase2Feasible y w Θ ↔
      Θ ∈ Set.Icc (sys.case2ThetaMin y w) (sys.case2ThetaMax y w) :=
    fun _ ↦ sys.isCase2Feasible_iff_mem_Icc_alpha_eq_two hAlpha hw
  have hf_min : sys.IsCase2Feasible y w (sys.case2ThetaMin y w) :=
    (hiff _).mpr ⟨le_rfl, hfeas⟩
  have hDmax : 0 < sys.maxGtHorizDistSq y := sys.maxGtHorizDistSq_pos_of_isCase2Feasible hf_min
  have hbarMin : 0 < sys.case2ThetaMin y w := by
    unfold case2ThetaMin
    exact lt_of_lt_of_le sys.hThetaMin (le_trans (le_max_right _ _) (le_max_left _ _))
  have hbarMax : sys.case2ThetaMax y w < Real.pi / 2 := by
    unfold case2ThetaMax
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) sys.hThetaMax
  obtain ⟨hc1, hc2, hc3⟩ := sys.case2_alphaTwo_three_cases_optimal hDmax hw hbarMin hbarMax hfeas
  by_cases h1 : 0 ≤ sys.weightedBeamDerivFactor y w (sys.case2ThetaMin y w)
  · obtain ⟨hmono, hopt⟩ := hc1 h1
    refine ⟨sys.case2ThetaMin y w, ⟨hf_min, fun Θ hf ↦ hopt Θ ((hiff Θ).mp hf)⟩, ?_⟩
    rintro Θ' ⟨hf', hopt'⟩
    by_contra hne
    have hlt : sys.case2ThetaMin y w < Θ' := lt_of_le_of_ne ((hiff Θ').mp hf').1 (Ne.symm hne)
    exact not_lt_of_ge (hopt' _ hf_min) (hmono ⟨le_rfl, hfeas⟩ ((hiff Θ').mp hf') hlt)
  · push Not at h1
    by_cases h2 : sys.weightedBeamDerivFactor y w (sys.case2ThetaMax y w) ≤ 0
    · obtain ⟨hanti, hopt⟩ := hc2 h2
      have hf_max : sys.IsCase2Feasible y w (sys.case2ThetaMax y w) :=
        (hiff _).mpr ⟨hfeas, le_rfl⟩
      refine ⟨sys.case2ThetaMax y w, ⟨hf_max, fun Θ hf ↦ hopt Θ ((hiff Θ).mp hf)⟩, ?_⟩
      rintro Θ' ⟨hf', hopt'⟩
      by_contra hne
      have hlt : Θ' < sys.case2ThetaMax y w := lt_of_le_of_ne ((hiff Θ').mp hf').2 hne
      exact not_lt_of_ge (hopt' _ hf_max) (hanti ((hiff Θ').mp hf') ⟨hfeas, le_rfl⟩ hlt)
    · push Not at h2
      obtain ⟨ΘStar, ⟨hmem, _, hanti, hmono, hopt⟩, _⟩ := hc3 ⟨h1, h2⟩
      have hf_star : sys.IsCase2Feasible y w ΘStar := (hiff _).mpr ⟨hmem.1.le, hmem.2.le⟩
      refine ⟨ΘStar, ⟨hf_star, fun Θ hf ↦ hopt Θ ((hiff Θ).mp hf)⟩, ?_⟩
      rintro Θ' ⟨hf', hopt'⟩
      have hmem' := (hiff Θ').mp hf'
      rcases lt_trichotomy Θ' ΘStar with hlt | rfl | hgt
      · exact False.elim (not_lt_of_ge (hopt' _ hf_star)
          (hanti ⟨hmem'.1, hlt.le⟩ ⟨hmem.1.le, le_rfl⟩ hlt))
      · rfl
      · exact False.elim (not_lt_of_ge (hopt' _ hf_star)
          (hmono ⟨le_rfl, hmem.2.le⟩ ⟨hgt.le, hmem'.2⟩ hgt))

/-! ### Case-1-vs-Case-2 Reduction and Global Optimality Comparison for Problem (6) -/

/-- Exhaustiveness of Case 1 and Case 2 for Problem (6): every feasible `(H, \Theta)` of
Problem (6) is dominated (in objective value) either by the Case-1 candidate `(H_{\min}, \Theta)`
or by the Case-2 candidate `(\sqrt{D_{\max}} / \tan\Theta, \Theta)`. -/
theorem subproblem1_feasible_cases {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ) :
    (sys.IsCase1Feasible y w Θ ∧
      sys.subproblem1Obj y w sys.hMin Θ ≤ sys.subproblem1Obj y w H Θ) ∨
    (sys.IsCase2Feasible y w Θ ∧
      sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) Θ ≤
        sys.subproblem1Obj y w H Θ) := by
  obtain ⟨hf_opt, _, hobj_opt, _⟩ := sys.optAltitude_feasible_and_le hw hf
  rcases le_total (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) sys.hMin with hle | hge
  · have hopt_eq : sys.optAltitude y Θ = sys.hMin := by
      rw [optAltitude_def, max_eq_right hle]
    rw [hopt_eq] at hf_opt hobj_opt
    exact Or.inl ⟨sys.isCase1Feasible_iff_isSubproblem1Feasible.mpr hf_opt, hobj_opt⟩
  · have hopt_eq : sys.optAltitude y Θ = Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ := by
      rw [optAltitude_def, max_eq_left hge]
    rw [hopt_eq] at hf_opt hobj_opt
    exact Or.inr ⟨sys.isCase2Feasible_iff_isSubproblem1Feasible.mpr hf_opt, hobj_opt⟩

/-- Problem (6) is feasible if and only if either Case 1 (Problem (8)) or Case 2 (Problem (11)
with `H^* \le H_{\max}`) is feasible. -/
theorem subproblem1_feasible_iff_case1_or_case2 {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) :
    (∃ H Θ, sys.IsSubproblem1Feasible y w H Θ) ↔
      (∃ Θ, sys.IsCase1Feasible y w Θ) ∨ (∃ Θ, sys.IsCase2Feasible y w Θ) := by
  constructor
  · rintro ⟨H, Θ, hf⟩
    rcases sys.subproblem1_feasible_cases hw hf with ⟨hc1, _⟩ | ⟨hc2, _⟩
    · exact Or.inl ⟨Θ, hc1⟩
    · exact Or.inr ⟨Θ, hc2⟩
  · rintro (⟨Θ, hc1⟩ | ⟨Θ, hc2⟩)
    · exact ⟨sys.hMin, Θ, sys.isCase1Feasible_iff_isSubproblem1Feasible.mp hc1⟩
    · exact ⟨Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ, Θ,
        sys.isCase2Feasible_iff_isSubproblem1Feasible.mp hc2⟩

/-- Whenever `H^*(\Theta) = \sqrt{D_{\max}} / \tan\Theta` at a feasible `(H, \Theta)` of
Problem (6), any Case-2 global minimizer `\Theta_2` yields a feasible solution
`(\sqrt{D_{\max}} / \tan\Theta_2, \Theta_2)` of Problem (6) with no larger objective value. -/
theorem case2_beats_subproblem1_of_optAltitude_eq_case2 {y : EuclideanSpace ℝ (Fin 2)}
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) {H Θ Θ₂ : ℝ}
    (hf : sys.IsSubproblem1Feasible y w H Θ)
    (hh : sys.optAltitude y Θ = Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ)
    (hc2 : sys.IsCase2Feasible y w Θ₂)
    (hmin2 : ∀ Θ', sys.IsCase2Feasible y w Θ' →
      sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ≤
        sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ') Θ') :
    sys.IsSubproblem1Feasible y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ∧
    sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ≤
      sys.subproblem1Obj y w H Θ := by
  obtain ⟨hf_opt, _, hobj1, _⟩ := sys.optAltitude_feasible_and_le hw hf
  rw [hh] at hf_opt hobj1
  have hf_c2 : sys.IsCase2Feasible y w Θ :=
    sys.isCase2Feasible_iff_isSubproblem1Feasible.mpr hf_opt
  exact ⟨sys.isCase2Feasible_iff_isSubproblem1Feasible.mp hc2,
    le_trans (hmin2 Θ hf_c2) hobj1⟩

/-- Case-1-vs-Case-2 global optimality comparison for Problem (6) (Section III.A): when both
Case 1 and Case 2 are feasible and `\Theta_2` minimizes Case 2, choosing the candidate between
`(H_{\min}, \Theta_1^*)` and `(\sqrt{D_{\max}} / \tan\Theta_2, \Theta_2)` with the lower
objective value yields a global minimizer of Problem (6). -/
theorem subproblem1_globalMin_of_case1_and_case2 {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hc1 : sys.IsCase1Feasible y w (sys.case1OptTheta y)) {Θ₂ : ℝ}
    (hc2 : sys.IsCase2Feasible y w Θ₂)
    (hmin2 : ∀ Θ', sys.IsCase2Feasible y w Θ' →
      sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ≤
        sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ') Θ') :
    let H₂ := Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂
    (sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) ≤ sys.subproblem1Obj y w H₂ Θ₂ →
      sys.IsSubproblem1Feasible y w sys.hMin (sys.case1OptTheta y) ∧
      ∀ H Θ, sys.IsSubproblem1Feasible y w H Θ →
        sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) ≤ sys.subproblem1Obj y w H Θ) ∧
    (sys.subproblem1Obj y w H₂ Θ₂ ≤ sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) →
      sys.IsSubproblem1Feasible y w H₂ Θ₂ ∧
      ∀ H Θ, sys.IsSubproblem1Feasible y w H Θ →
        sys.subproblem1Obj y w H₂ Θ₂ ≤ sys.subproblem1Obj y w H Θ) := by
  intro H₂
  have hf1 : sys.IsSubproblem1Feasible y w sys.hMin (sys.case1OptTheta y) :=
    sys.isCase1Feasible_iff_isSubproblem1Feasible.mp hc1
  have hf2 : sys.IsSubproblem1Feasible y w H₂ Θ₂ :=
    sys.isCase2Feasible_iff_isSubproblem1Feasible.mp hc2
  refine ⟨fun h12 ↦ ⟨hf1, fun H Θ hf ↦ ?_⟩, fun h21 ↦ ⟨hf2, fun H Θ hf ↦ ?_⟩⟩
  · rcases sys.subproblem1_feasible_cases hw hf with ⟨hf_c1, hobj⟩ | ⟨hf_c2, hobj⟩
    · exact le_trans (sys.case1_isGlobalMin hw hf_c1).2.2.1 hobj
    · exact le_trans h12 (le_trans (hmin2 Θ hf_c2) hobj)
  · rcases sys.subproblem1_feasible_cases hw hf with ⟨hf_c1, hobj⟩ | ⟨hf_c2, hobj⟩
    · exact le_trans h21 (le_trans (sys.case1_isGlobalMin hw hf_c1).2.2.1 hobj)
    · exact le_trans (hmin2 Θ hf_c2) hobj

/-- Single-case Problem (6) optimality when only Case 1 is feasible. -/
theorem subproblem1_globalMin_of_case1_only {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hc1 : sys.IsCase1Feasible y w (sys.case1OptTheta y))
    (hno2 : ¬ ∃ Θ, sys.IsCase2Feasible y w Θ) :
    sys.IsSubproblem1Feasible y w sys.hMin (sys.case1OptTheta y) ∧
    ∀ H Θ, sys.IsSubproblem1Feasible y w H Θ →
      sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) ≤ sys.subproblem1Obj y w H Θ := by
  refine ⟨sys.isCase1Feasible_iff_isSubproblem1Feasible.mp hc1, fun H Θ hf ↦ ?_⟩
  rcases sys.subproblem1_feasible_cases hw hf with ⟨hf_c1, hobj⟩ | ⟨hf_c2, _⟩
  · exact le_trans (sys.case1_isGlobalMin hw hf_c1).2.2.1 hobj
  · exact False.elim (hno2 ⟨Θ, hf_c2⟩)

/-- Single-case Problem (6) optimality when only Case 2 is feasible. -/
theorem subproblem1_globalMin_of_case2_only {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hno1 : ¬ ∃ Θ, sys.IsCase1Feasible y w Θ) {Θ₂ : ℝ}
    (hc2 : sys.IsCase2Feasible y w Θ₂)
    (hmin2 : ∀ Θ', sys.IsCase2Feasible y w Θ' →
      sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ≤
        sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ') Θ') :
    sys.IsSubproblem1Feasible y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ∧
    ∀ H Θ, sys.IsSubproblem1Feasible y w H Θ →
      sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ≤
        sys.subproblem1Obj y w H Θ := by
  refine ⟨sys.isCase2Feasible_iff_isSubproblem1Feasible.mp hc2, fun H Θ hf ↦ ?_⟩
  rcases sys.subproblem1_feasible_cases hw hf with ⟨hf_c1, _⟩ | ⟨hf_c2, hobj⟩
  · exact False.elim (hno1 ⟨Θ, hf_c1⟩)
  · exact le_trans (hmin2 Θ hf_c2) hobj

/-- Complete global optimality existence for Problem (6) when `\alpha = 2`: whenever Problem (6)
is feasible, comparing the closed-form Case-1 solution and the unique Case-2 minimizer yields a
global minimizer `(H^*, \Theta^*)` of Problem (6). -/
theorem subproblem1_exists_globalMin_of_alpha_eq_two (hAlpha : sys.pathLossExp = 2)
    {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hfeas : ∃ H Θ, sys.IsSubproblem1Feasible y w H Θ) :
    ∃ HStar ΘStar, sys.IsSubproblem1Feasible y w HStar ΘStar ∧
      ∀ H Θ, sys.IsSubproblem1Feasible y w H Θ →
        sys.subproblem1Obj y w HStar ΘStar ≤ sys.subproblem1Obj y w H Θ := by
  by_cases h2 : ∃ Θ, sys.IsCase2Feasible y w Θ
  · have hbar : sys.case2ThetaMin y w ≤ sys.case2ThetaMax y w :=
      (sys.case2_alphaTwo_feasible_iff hAlpha hw).mp h2
    obtain ⟨Θ₂, ⟨hc2, hmin2w⟩, _⟩ := sys.case2_alphaTwo_existsUnique_globalMin hAlpha hw hbar
    have hmin2 : ∀ Θ', sys.IsCase2Feasible y w Θ' →
        sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂ ≤
          sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ') Θ' := by
      intro Θ' hf'
      rw [← sys.weightedBeamObj_eq_subproblem1Obj_of_alpha_eq_two hAlpha y w Θ₂,
        ← sys.weightedBeamObj_eq_subproblem1Obj_of_alpha_eq_two hAlpha y w Θ']
      exact hmin2w Θ' hf'
    by_cases h1 : ∃ Θ, sys.IsCase1Feasible y w Θ
    · obtain ⟨Θ₁, hf₁⟩ := h1
      have hc1 : sys.IsCase1Feasible y w (sys.case1OptTheta y) :=
        (sys.case1_isGlobalMin hw hf₁).1
      have hcmp := sys.subproblem1_globalMin_of_case1_and_case2 hw hc1 hc2 hmin2
      rcases le_total (sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y))
          (sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂) Θ₂)
          with hle | hge
      · exact ⟨sys.hMin, sys.case1OptTheta y, hcmp.1 hle⟩
      · exact ⟨Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂, Θ₂, hcmp.2 hge⟩
    · exact ⟨Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ₂, Θ₂,
        sys.subproblem1_globalMin_of_case2_only hw h1 hc2 hmin2⟩
  · have h1 : ∃ Θ, sys.IsCase1Feasible y w Θ :=
      ((sys.subproblem1_feasible_iff_case1_or_case2 hw).mp hfeas).resolve_right h2
    obtain ⟨Θ₁, hf₁⟩ := h1
    have hc1 : sys.IsCase1Feasible y w (sys.case1OptTheta y) :=
      (sys.case1_isGlobalMin hw hf₁).1
    exact ⟨sys.hMin, sys.case1OptTheta y,
      sys.subproblem1_globalMin_of_case1_only hw hc1 h2⟩

end UavSystem

end Papers.arxiv_1806_02221

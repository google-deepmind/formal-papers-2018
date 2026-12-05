module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and new
   synergetic formula generating infinite set of $\zeta$-cooperative three-parametric
   invariants", arXiv:1810.01697 (v1), https://arxiv.org/abs/1810.01697. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01697.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact $\tilde{Z}^2$-Factorization Identity and Uniform $L_0$-Setup

This module derives the exact $\tilde{Z}^2$-factorization formula (eqs. `(2.3)`, `(2.7)`, `(3.3)`
at the level of general admissible weights $f \in \tilde{C}_0[T, T + U]$) from Moser's canonical
factorization seeds in `PaperLib.NumberTheory.CriticalLineMoments.ZetaFactorization`, and
specializes it uniformly to intervals $[\pi L, \pi L + U]$ for $L \ge L_0$ and
$U \in (0, \pi / 2)$.

## Main declarations

- `Papers.arxiv_1810_01697.zetaFactorization_tildeZSq_exact`: exact $\tilde{Z}^2$-factorization
  identity, positivity of $\omega_\mu$ and $\tilde{Z}_\mu^2$, nonvanishing of $\zeta(1/2 + it)$
  at all factorization nodes, and pairwise disjointness of components.
- `Papers.arxiv_1810_01697.exists_L0_exact_setup`: uniform integer threshold $L_0 > 0$ valid
  for all $L \ge L_0$, $U \in (0, \pi / 2)$, $1 \le k \le k_0$, and admissible weights on
  $[\pi L, \pi L + U]$.

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, eqs. `(1.2)`–`(1.5)`, `(2.2)`–`(2.4)`, `(2.6)`–`(2.8)`,
  `(3.2)`–`(3.4)`).

## Formalization notes

None.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real RiemannZeta Set Topology

namespace Papers.arxiv_1810_01697

private lemma hasDerivAt_iterate_jacobsLadder_tildeZSq {μ : ℝ → ℝ} {T₀ y : ℝ}
    (hderiv : ∀ x : ℝ, T₀ ≤ x → HasDerivAt (jacobsLadder μ) (tildeZSq μ x) x)
    (m : ℕ) (hy : ∀ j : ℕ, j < m → T₀ ≤ (jacobsLadder μ)^[j] y) :
    HasDerivAt (fun z : ℝ ↦ (jacobsLadder μ)^[m] z)
      (∏ j ∈ Finset.range m, tildeZSq μ ((jacobsLadder μ)^[j] y)) y := by
  induction m with
  | zero =>
      simp only [Function.iterate_zero_apply, Finset.prod_range_zero]
      exact (hasDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  | succ m ih =>
      have ih' := ih fun j hj ↦ hy j (Nat.lt_succ_of_lt hj)
      have hm := hderiv ((jacobsLadder μ)^[m] y) (hy m (Nat.lt_succ_self m))
      have hcomp := hm.comp y ih'
      rw [Finset.prod_range_succ, mul_comm]
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp [Function.iterate_succ_apply'])

private lemma prod_range_eq_prod_Icc {g : ℝ → ℝ} (φ : ℝ → ℝ) (y : ℝ) (k : ℕ) :
    (∏ j ∈ Finset.range k, g (φ^[j] y)) =
      ∏ r ∈ Finset.Icc 1 k, g (φ^[k - r] y) := by
  refine Finset.prod_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.sub_sub_self hj.le]

/-- Exact $\tilde{Z}^2$-factorization identity (after Moser `[2]`, `[5]`): for any admissible
cutoff $\mu$, depth bound $k_0$, and width bound $U_0(T) = o(T / \log T)$, there exists $T_0 \ge 2$
such that for all $T \ge T_0$, $U \in (0, U_0(T)]$, $1 \le k \le k_0$, and every
$f \in \tilde{C}_0[T, T + U]$, the points $\alpha_r^k$ and $\beta_r^k$ lie in their respective
open components with $\omega_\mu > 0$, $\tilde{Z}_\mu^2 > 0$, and
$$\prod_{r=1}^k \frac{\tilde{Z}_\mu^2(\alpha_r^k)}{\tilde{Z}_\mu^2(\beta_r^k)}
  = \frac{\mathrm{intervalMean}\,T\,(T + U)\,f}{f(\alpha_0^k)}.$$ -/
theorem zetaFactorization_tildeZSq_exact {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    (k₀ : ℕ) {U₀ : ℝ → ℝ} (hU_nn : ∀ᶠ T : ℝ in atTop, 0 ≤ U₀ T)
    (hU_lo : U₀ =o[atTop] fun T : ℝ ↦ T / Real.log T) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      StrictMonoOn (jacobsLadder μ) (Set.Ici T₀) ∧
      ContinuousOn (jacobsLadder μ) (Set.Ici T₀) ∧
      (∀ r ≤ k₀, StrictMonoOn (jacobsLadderRevIter μ r) (Set.Ici T₀) ∧
        ContinuousOn (jacobsLadderRevIter μ r) (Set.Ici T₀)) ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ U : ℝ, 0 < U → U ≤ U₀ T →
        (∀ r s : ℕ, r ≤ k₀ → s ≤ k₀ → r < s →
          Disjoint (Set.Icc (jacobsLadderRevIter μ r T) (jacobsLadderRevIter μ r (T + U)))
            (Set.Icc (jacobsLadderRevIter μ s T) (jacobsLadderRevIter μ s (T + U)))) ∧
        (∀ r < k₀,
          jacobsLadderRevIter μ r (T + U) < jacobsLadderRevIter μ (r + 1) T) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ k₀ → ∀ f : ℝ → ℝ, IsZetaAdmissibleOn f T (T + U) →
          zetaFactorizationAlpha μ U T k 0 f ∈ Set.Ioo T (T + U) ∧
          0 < f (zetaFactorizationAlpha μ U T k 0 f) ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ k →
            zetaFactorizationAlpha μ U T k r f ∈
              Set.Ioo (jacobsLadderRevIter μ r T) (jacobsLadderRevIter μ r (T + U)) ∧
            zetaFactorizationBeta μ U T k r ∈
              Set.Ioo (jacobsLadderRevIter μ r T) (jacobsLadderRevIter μ r (T + U)) ∧
            0 < omega μ (zetaFactorizationAlpha μ U T k r f) ∧
            0 < omega μ (zetaFactorizationBeta μ U T k r) ∧
            0 < tildeZSq μ (zetaFactorizationAlpha μ U T k r f) ∧
            0 < tildeZSq μ (zetaFactorizationBeta μ U T k r) ∧
            riemannZeta ((1 / 2 : ℂ) +
              (zetaFactorizationAlpha μ U T k r f : ℂ) * Complex.I) ≠ 0 ∧
            riemannZeta ((1 / 2 : ℂ) +
              (zetaFactorizationBeta μ U T k r : ℂ) * Complex.I) ≠ 0) ∧
          (∏ r ∈ Finset.Icc 1 k,
            tildeZSq μ (zetaFactorizationAlpha μ U T k r f) /
              tildeZSq μ (zetaFactorizationBeta μ U T k r)) =
            intervalMean T (T + U) f / f (zetaFactorizationAlpha μ U T k 0 f) := by
  obtain ⟨T₀, hT₀_2, hT₀_mono, hT₀_cont, hT₀_deriv, hT₀_iter, hT₀_disj⟩ :=
    eventually_jacobsLadderRevIter_disjoint hμ k₀ hU_nn hU_lo
  refine ⟨T₀, hT₀_2, hT₀_mono, hT₀_cont, hT₀_iter, ?_⟩
  intro T hT U hU_pos hU_le
  obtain ⟨hseg_lt, hgap_lt, hrev_end, himg_Icc, himg_Ioo, _, _, hdisj⟩ :=
    hT₀_disj T hT U hU_pos hU_le
  refine ⟨hdisj, hgap_lt, ?_⟩
  intro k hk1 hkk0 f hf
  let a := jacobsLadderRevIter μ k T
  let b := jacobsLadderRevIter μ k (T + U)
  have hab : a < b := hseg_lt k hkk0
  have hchain_T : ∀ r ≤ k, T ≤ jacobsLadderRevIter μ r T := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
        have hlt := hgap_lt r (Nat.lt_of_succ_le (hr.trans hkk0))
        have hseg := (hseg_lt r (Nat.le_of_succ_le (hr.trans hkk0))).le
        exact (ih (Nat.le_of_succ_le hr)).trans (hseg.trans hlt.le)
  have hderiv_pt : ∀ x : ℝ, T₀ ≤ x → HasDerivAt (jacobsLadder μ) (tildeZSq μ x) x := by
    intro x hx
    simpa only [tildeZSq_apply, omega_apply] using (hT₀_deriv x hx).2.2
  have homega_pos_of : ∀ x : ℝ, T₀ ≤ x → 0 < omega μ x := by
    intro x hx
    have hcs := (hT₀_deriv x hx).1
    rw [← two_mul_jacobsLadder] at hcs
    have hdp := (hasDerivAt_zetaCutoffLaplace_of_isAdmissible hμ hcs.le).2
    rw [omega_apply]
    positivity
  have h_ind_Icc : ∀ m : ℕ, m ≤ k →
      ContinuousOn (fun y : ℝ ↦ (jacobsLadder μ)^[m] y) (Set.Icc a b) ∧
        (∀ y ∈ Set.Icc a b,
          (jacobsLadder μ)^[m] y ∈
            Set.Icc (jacobsLadderRevIter μ (k - m) T) (jacobsLadderRevIter μ (k - m) (T + U)) ∧
            T₀ ≤ (jacobsLadder μ)^[m] y) ∧
        ((jacobsLadder μ)^[m] a = jacobsLadderRevIter μ (k - m) T ∧
          (jacobsLadder μ)^[m] b = jacobsLadderRevIter μ (k - m) (T + U)) := by
    intro m hm
    induction m with
    | zero =>
        have ha_T : T ≤ a := hchain_T k le_rfl
        refine ⟨continuousOn_id, fun y hy ↦ ?_, by simp [a, b]⟩
        simpa using ⟨hy, hT.trans (ha_T.trans hy.1)⟩
    | succ m ihm =>
        obtain ⟨ih_cont, ih_mem, ih_a, ih_b⟩ := ihm (Nat.le_of_succ_le hm)
        have h_succ_k : k - m = (k - (m + 1)) + 1 := by omega
        have h_lt_k0 : k - (m + 1) < k₀ := by omega
        refine ⟨?_, ?_, ?_⟩
        · refine (hT₀_cont.comp ih_cont fun y hy ↦ Set.mem_Ici.mpr (ih_mem y hy).2).congr
            fun y _ ↦ ?_
          rw [Function.comp_apply, Function.iterate_succ_apply']
        · intro y hy
          have hy_mem := (ih_mem y hy).1
          rw [h_succ_k] at hy_mem
          have himg : (jacobsLadder μ)^[m + 1] y ∈
              Set.Icc (jacobsLadderRevIter μ (k - (m + 1)) T)
                (jacobsLadderRevIter μ (k - (m + 1)) (T + U)) := by
            rw [Function.iterate_succ_apply', ← himg_Icc (k - (m + 1)) h_lt_k0]
            exact ⟨(jacobsLadder μ)^[m] y, hy_mem, rfl⟩
          exact ⟨himg, hT.trans ((hchain_T (k - (m + 1)) (Nat.sub_le k _)).trans himg.1)⟩
        · constructor
          · rw [Function.iterate_succ_apply', ih_a, h_succ_k]
            exact (hrev_end (k - (m + 1)) h_lt_k0).1
          · rw [Function.iterate_succ_apply', ih_b, h_succ_k]
            exact (hrev_end (k - (m + 1)) h_lt_k0).2
  have h_ind_Ioo : ∀ m : ℕ, m ≤ k → ∀ y : ℝ, y ∈ Set.Ioo a b →
      (jacobsLadder μ)^[m] y ∈
        Set.Ioo (jacobsLadderRevIter μ (k - m) T) (jacobsLadderRevIter μ (k - m) (T + U)) ∧
        T₀ ≤ (jacobsLadder μ)^[m] y := by
    intro m hm y hy
    induction m with
    | zero =>
        have ha_T : T ≤ a := hchain_T k le_rfl
        simpa using ⟨hy, hT.trans (ha_T.trans hy.1.le)⟩
    | succ m ihm =>
        have hy_prev := (ihm (Nat.le_of_succ_le hm)).1
        have h_succ_k : k - m = (k - (m + 1)) + 1 := by omega
        have h_lt_k0 : k - (m + 1) < k₀ := by omega
        rw [h_succ_k] at hy_prev
        have himg : (jacobsLadder μ)^[m + 1] y ∈
            Set.Ioo (jacobsLadderRevIter μ (k - (m + 1)) T)
              (jacobsLadderRevIter μ (k - (m + 1)) (T + U)) := by
          rw [Function.iterate_succ_apply', ← himg_Ioo (k - (m + 1)) h_lt_k0]
          exact ⟨(jacobsLadder μ)^[m] y, hy_prev, rfl⟩
        exact ⟨himg, hT.trans ((hchain_T (k - (m + 1)) (Nat.sub_le k _)).trans himg.1.le)⟩
  obtain ⟨h_Φ_cont, h_Φ_mem, h_Φ_a, h_Φ_b⟩ := h_ind_Icc k le_rfl
  rw [Nat.sub_self] at h_Φ_mem h_Φ_a h_Φ_b
  simp only [jacobsLadderRevIter_zero] at h_Φ_mem h_Φ_a h_Φ_b
  let Φ' : ℝ → ℝ := fun y ↦ ∏ r ∈ Finset.Icc 1 k, tildeZSq μ ((jacobsLadder μ)^[k - r] y)
  have h_Φ_deriv : ∀ y ∈ Set.Ioo a b,
      HasDerivAt (fun z : ℝ ↦ (jacobsLadder μ)^[k] z) (Φ' y) y := by
    intro y hy
    have hd := hasDerivAt_iterate_jacobsLadder_tildeZSq hderiv_pt k
      fun j hj ↦ (h_ind_Ioo j hj.le y hy).2
    refine hd.congr_deriv ?_
    exact prod_range_eq_prod_Icc (g := tildeZSq μ) (jacobsLadder μ) y k
  have hex_e : ∃ e : ℝ,
      e ∈ Set.Ioo a b ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k →
        riemannZeta ((1 / 2 : ℂ) + ((jacobsLadder μ)^[k - r] e : ℂ) * Complex.I) ≠ 0) ∧
      (b - a) *
          (∏ r ∈ Finset.Icc 1 k,
            (‖riemannZeta ((1 / 2 : ℂ) +
                ((jacobsLadder μ)^[k - r] e : ℂ) * Complex.I)‖ ^ 2 /
              (2 * deriv (zetaCutoffLaplace μ)
                (2 * jacobsLadder μ ((jacobsLadder μ)^[k - r] e))))) = U := by
    obtain ⟨e₀, he₀, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ (jacobsLadder μ)^[k] z) Φ'
      hab h_Φ_cont h_Φ_deriv
    have hmul_eq : (b - a) * Φ' e₀ = U := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hslope, h_Φ_a, h_Φ_b]
      field_simp [hba]
      ring
    have h_nz : ∀ r : ℕ, 1 ≤ r → r ≤ k →
        riemannZeta ((1 / 2 : ℂ) + ((jacobsLadder μ)^[k - r] e₀ : ℂ) * Complex.I) ≠ 0 := by
      intro r hr1 hrk hzero
      have hfac : tildeZSq μ ((jacobsLadder μ)^[k - r] e₀) = 0 := by
        rw [tildeZSq_apply, hzero, norm_zero, zero_pow two_ne_zero, zero_div]
      have hprod0 : Φ' e₀ = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hr1, hrk⟩) hfac
      rw [hprod0, mul_zero] at hmul_eq
      linarith
    exact ⟨e₀, he₀, h_nz, by simpa only [Φ', tildeZSq_apply, omega_apply] using hmul_eq⟩
  have he_seed_mem : zetaFactorizationBetaSeed μ U T k ∈ Set.Ioo a b ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k →
        riemannZeta ((1 / 2 : ℂ) + (zetaFactorizationBeta μ U T k r : ℂ) * Complex.I) ≠ 0) ∧
      (b - a) * (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (zetaFactorizationBeta μ U T k r)) = U := by
    classical
    have hchoose : zetaFactorizationBetaSeed μ U T k = Classical.choose hex_e := by
      rw [zetaFactorizationBetaSeed_def]
      split_ifs with h_if
      · rfl
      · exact absurd hex_e h_if
    have hspec := Classical.choose_spec hex_e
    rw [← hchoose] at hspec
    simpa only [zetaFactorizationBeta_def, tildeZSq_apply, omega_apply] using hspec
  have ⟨hf_lt, hf_cont, hf_nn, _⟩ := hf
  have hTU_le : T ≤ T + U := by linarith
  have hf_int : IntegrableOn f (Set.uIcc T (T + U)) volume := by
    rw [Set.uIcc_of_le hTU_le]
    exact hf_cont.integrableOn_Icc
  let H_f : ℝ → ℝ := fun z ↦ ∫ t in T..((jacobsLadder μ)^[k] z), f t
  have h_Hf_cont : ContinuousOn H_f (Set.Icc a b) := by
    have hprim : ContinuousOn (fun w : ℝ ↦ ∫ t in T..w, f t) (Set.uIcc T (T + U)) :=
      intervalIntegral.continuousOn_primitive_interval hf_int
    rw [Set.uIcc_of_le hTU_le] at hprim
    exact hprim.comp h_Φ_cont fun z hz ↦ (h_Φ_mem z hz).1
  have h_Hf_deriv : ∀ y ∈ Set.Ioo a b,
      HasDerivAt H_f (f ((jacobsLadder μ)^[k] y) * Φ' y) y := by
    intro y hy
    have hy0 := h_ind_Ioo k le_rfl y hy
    rw [Nat.sub_self, jacobsLadderRevIter_zero] at hy0
    have hx_mem : (jacobsLadder μ)^[k] y ∈ Set.Ioo T (T + U) := hy0.1
    have h_f_at : ContinuousAt f ((jacobsLadder μ)^[k] y) :=
      hf_cont.continuousAt (Icc_mem_nhds hx_mem.1 hx_mem.2)
    have h_f_meas : StronglyMeasurableAtFilter f (𝓝 ((jacobsLadder μ)^[k] y)) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf_cont.mono Ioo_subset_Icc_self) _
        hx_mem
    have h_f_int : IntervalIntegrable f volume T ((jacobsLadder μ)^[k] y) :=
      ContinuousOn.intervalIntegrable_of_Icc hx_mem.1.le
        (hf_cont.mono (Set.Icc_subset_Icc_right hx_mem.2.le))
    have h_ftc : HasDerivAt (fun w : ℝ ↦ ∫ t in T..w, f t) (f ((jacobsLadder μ)^[k] y))
        ((jacobsLadder μ)^[k] y) :=
      intervalIntegral.integral_hasDerivAt_right h_f_int h_f_meas h_f_at
    exact h_ftc.comp y (h_Φ_deriv y hy)
  have hint_pos : 0 < ∫ t in T..(T + U), f t := by
    have hm := intervalMean_pos_of_isZetaAdmissibleOn hf
    rw [intervalMean_add] at hm
    have hmul := mul_pos hU_pos hm
    have hUne : U ≠ 0 := hU_pos.ne'
    field_simp [hUne] at hmul
    exact hmul
  have hex_d : ∃ d : ℝ,
      d ∈ Set.Ioo a b ∧
      0 < f ((jacobsLadder μ)^[k] d) ∧
      (b - a) * (f ((jacobsLadder μ)^[k] d) * Φ' d) = ∫ t in T..(T + U), f t := by
    obtain ⟨d₀, hd₀, hslope⟩ := exists_hasDerivAt_eq_slope H_f
      (fun y ↦ f ((jacobsLadder μ)^[k] y) * Φ' y) hab h_Hf_cont h_Hf_deriv
    have hH_a : H_f a = 0 := by dsimp only [H_f]; rw [h_Φ_a, intervalIntegral.integral_same]
    have hH_b : H_f b = ∫ t in T..(T + U), f t := by dsimp only [H_f]; rw [h_Φ_b]
    have hmul_eq : (b - a) * (f ((jacobsLadder μ)^[k] d₀) * Φ' d₀) = ∫ t in T..(T + U), f t := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hslope, hH_a, hH_b, sub_zero]
      field_simp [hba]
    have hd_mem : (jacobsLadder μ)^[k] d₀ ∈ Set.Icc T (T + U) :=
      (h_Φ_mem d₀ ⟨hd₀.1.le, hd₀.2.le⟩).1
    have hd_pos : 0 < f ((jacobsLadder μ)^[k] d₀) := by
      rcases eq_or_lt_of_le (hf_nn _ hd_mem) with h0 | hpos
      · exfalso
        rw [← h0, zero_mul, mul_zero] at hmul_eq
        linarith
      · exact hpos
    exact ⟨d₀, hd₀, hd_pos, hmul_eq⟩
  have hex_d' : ∃ d : ℝ,
      d ∈ Set.Ioo a b ∧
      0 < f ((jacobsLadder μ)^[k] d) ∧
      (b - a) * (f ((jacobsLadder μ)^[k] d) *
        ∏ r ∈ Finset.Icc 1 k,
          (‖riemannZeta ((1 / 2 : ℂ) + ((jacobsLadder μ)^[k - r] d : ℂ) * Complex.I)‖ ^ 2 /
            (2 * deriv (zetaCutoffLaplace μ)
              (2 * jacobsLadder μ ((jacobsLadder μ)^[k - r] d))))) =
        ∫ t in T..(T + U), f t := by
    simpa only [Φ', tildeZSq_apply, omega_apply] using hex_d
  have hd_seed_mem : zetaFactorizationAlphaSeed μ U T k f ∈ Set.Ioo a b ∧
      0 < f (zetaFactorizationAlpha μ U T k 0 f) ∧
      (b - a) * (f (zetaFactorizationAlpha μ U T k 0 f) *
        ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (zetaFactorizationAlpha μ U T k r f)) =
        ∫ t in T..(T + U), f t := by
    classical
    have hchoose : zetaFactorizationAlphaSeed μ U T k f = Classical.choose hex_d' := by
      rw [zetaFactorizationAlphaSeed_def]
      split_ifs with h_if
      · rfl
      · exact absurd hex_d' h_if
    have hspec := Classical.choose_spec hex_d'
    rw [← hchoose] at hspec
    simpa only [zetaFactorizationAlpha_def, Nat.sub_zero, tildeZSq_apply, omega_apply] using hspec
  have h_alpha_mem : ∀ r : ℕ, r ≤ k →
      zetaFactorizationAlpha μ U T k r f ∈
        Set.Ioo (jacobsLadderRevIter μ r T) (jacobsLadderRevIter μ r (T + U)) ∧
        T₀ ≤ zetaFactorizationAlpha μ U T k r f := fun r hr ↦ by
    rw [zetaFactorizationAlpha_def]
    have h := h_ind_Ioo (k - r) (Nat.sub_le k r) _ hd_seed_mem.1
    rwa [Nat.sub_sub_self hr] at h
  have h_beta_mem : ∀ r : ℕ, r ≤ k →
      zetaFactorizationBeta μ U T k r ∈
        Set.Ioo (jacobsLadderRevIter μ r T) (jacobsLadderRevIter μ r (T + U)) ∧
        T₀ ≤ zetaFactorizationBeta μ U T k r := fun r hr ↦ by
    rw [zetaFactorizationBeta_def]
    have h := h_ind_Ioo (k - r) (Nat.sub_le k r) _ he_seed_mem.1
    rwa [Nat.sub_sub_self hr] at h
  have h_alpha_zeta_nz : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      riemannZeta ((1 / 2 : ℂ) +
        (zetaFactorizationAlpha μ U T k r f : ℂ) * Complex.I) ≠ 0 := by
    intro r hr1 hrk hzero
    have hfac : tildeZSq μ (zetaFactorizationAlpha μ U T k r f) = 0 := by
      rw [tildeZSq_apply, hzero, norm_zero, zero_pow two_ne_zero, zero_div]
    have hprod0 : ∏ j ∈ Finset.Icc 1 k, tildeZSq μ (zetaFactorizationAlpha μ U T k j f) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hr1, hrk⟩) hfac
    have htot := hd_seed_mem.2.2
    rw [hprod0, mul_zero, mul_zero] at htot
    linarith
  let P_a : ℝ := ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (zetaFactorizationAlpha μ U T k r f)
  let P_b : ℝ := ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (zetaFactorizationBeta μ U T k r)
  have hPb_pos : 0 < P_b := by
    refine Finset.prod_pos fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hω := homega_pos_of _ (h_beta_mem r hr.2).2
    have hζ := he_seed_mem.2.1 r hr.1 hr.2
    rw [tildeZSq_apply]
    exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hζ)) hω
  have hP_ratio : (∏ r ∈ Finset.Icc 1 k,
      tildeZSq μ (zetaFactorizationAlpha μ U T k r f) /
        tildeZSq μ (zetaFactorizationBeta μ U T k r)) = P_a / P_b :=
    Finset.prod_div_distrib _ _
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have heq_Pa_Pb :
      P_a / P_b = intervalMean T (T + U) f / f (zetaFactorizationAlpha μ U T k 0 f) := by
    rw [intervalMean_add, ← div_eq_inv_mul, div_div,
      div_eq_div_iff hPb_pos.ne' (mul_ne_zero hU_pos.ne' hd_seed_mem.2.1.ne')]
    have he1 : (b - a) * (f (zetaFactorizationAlpha μ U T k 0 f) * P_a) = ∫ t in T..(T + U), f t :=
      hd_seed_mem.2.2
    have he2 : (b - a) * P_b = U := he_seed_mem.2.2
    apply mul_right_cancel₀ hba_pos.ne'
    calc
      (P_a * (U * f (zetaFactorizationAlpha μ U T k 0 f))) * (b - a)
          = ((b - a) * (f (zetaFactorizationAlpha μ U T k 0 f) * P_a)) * U := by ring
      _ = (∫ t in T..(T + U), f t) * ((b - a) * P_b) := by rw [he1, he2]
      _ = ((∫ t in T..(T + U), f t) * P_b) * (b - a) := by ring
  refine ⟨(h_alpha_mem 0 (Nat.zero_le k)).1, hd_seed_mem.2.1, ?_, hP_ratio.trans heq_Pa_Pb⟩
  intro r hr1 hrk
  have hωa := homega_pos_of _ (h_alpha_mem r hrk).2
  have hωb := homega_pos_of _ (h_beta_mem r hrk).2
  have hζa := h_alpha_zeta_nz r hr1 hrk
  have hζb := he_seed_mem.2.1 r hr1 hrk
  exact ⟨(h_alpha_mem r hrk).1, (h_beta_mem r hrk).1, hωa, hωb,
    by rw [tildeZSq_apply]; exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hζa)) hωa,
    by rw [tildeZSq_apply]; exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hζb)) hωb,
    hζa, hζb⟩

/-- Uniform `L₀ : ℕ` threshold specialization of `zetaFactorization_tildeZSq_exact` for
intervals $[\pi L, \pi L + U]$ with $U \in (0, \pi / 2)$ and $1 \le k \le k_0$ (eqs. `(1.2)`,
`(1.4)`, `(1.5)`). -/
theorem exists_L0_exact_setup {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        (∀ r s : ℕ, r ≤ k₀ → s ≤ k₀ → r < s →
          Disjoint (disconnectedComponent μ L U r) (disconnectedComponent μ L U s)) ∧
        (∀ r < k₀,
          jacobsLadderRevIter μ r (Real.pi * L + U) <
            jacobsLadderRevIter μ (r + 1) (Real.pi * L)) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ k₀ → ∀ f : ℝ → ℝ,
          IsZetaAdmissibleOn f (Real.pi * L) (Real.pi * L + U) →
            zetaFactorizationAlpha μ U (Real.pi * L) k 0 f ∈
              Set.Ioo (Real.pi * L) (Real.pi * L + U) ∧
            0 < f (zetaFactorizationAlpha μ U (Real.pi * L) k 0 f) ∧
            (∀ r : ℕ, 1 ≤ r → r ≤ k →
              zetaFactorizationAlpha μ U (Real.pi * L) k r f ∈
                Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                  (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
              betaPt μ U L k r ∈
                Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                  (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
              0 < omega μ (zetaFactorizationAlpha μ U (Real.pi * L) k r f) ∧
              0 < omega μ (betaPt μ U L k r) ∧
              0 < tildeZSq μ (zetaFactorizationAlpha μ U (Real.pi * L) k r f) ∧
              0 < tildeZSq μ (betaPt μ U L k r) ∧
              riemannZeta ((1 / 2 : ℂ) +
                (zetaFactorizationAlpha μ U (Real.pi * L) k r f : ℂ) * Complex.I) ≠ 0 ∧
              riemannZeta ((1 / 2 : ℂ) + (betaPt μ U L k r : ℂ) * Complex.I) ≠ 0) ∧
            (∏ r ∈ Finset.Icc 1 k,
              tildeZSq μ (zetaFactorizationAlpha μ U (Real.pi * L) k r f) /
                tildeZSq μ (betaPt μ U L k r)) =
              intervalMean (Real.pi * L) (Real.pi * L + U) f /
                f (zetaFactorizationAlpha μ U (Real.pi * L) k 0 f)) := by
  have hU_nn : ∀ᶠ _ : ℝ in atTop, 0 ≤ Real.pi / 2 :=
    Eventually.of_forall fun _ ↦ by positivity
  have hU_lo : (fun _ : ℝ ↦ Real.pi / 2) =o[atTop] fun T : ℝ ↦ T / Real.log T :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_div_log_atTop))
  obtain ⟨T₀, hT₀_2, _, _, _, hmain⟩ := zetaFactorization_tildeZSq_exact hμ k₀ hU_nn hU_lo
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (T₀ / Real.pi)
  have hL₀_pos : 0 < L₀ := by
    have hpos : 0 < T₀ / Real.pi := div_pos (by linarith) Real.pi_pos
    exact_mod_cast (by exact_mod_cast hpos.trans hL₀ : (0 : ℝ) < (L₀ : ℝ))
  refine ⟨L₀, hL₀_pos, fun L hL U hU ↦ ?_⟩
  have hTL : T₀ ≤ Real.pi * (L : ℝ) := by
    have h1 : T₀ / Real.pi < (L : ℝ) := hL₀.trans_le (by exact_mod_cast hL)
    exact ((div_lt_iff₀ Real.pi_pos).mp h1).le.trans_eq (mul_comm _ _)
  obtain ⟨hdisj, hgap, hfac⟩ := hmain (Real.pi * L) hTL U hU.1 hU.2.le
  refine ⟨fun r s hr hs hrs ↦ ?_, hgap, ?_⟩
  · simpa only [disconnectedComponent_def] using hdisj r s hr hs hrs
  · intro k hk1 hkk0 f hf
    simpa only [betaPt_apply] using hfac k hk1 hkk0 f hf

end Papers.arxiv_1810_01697

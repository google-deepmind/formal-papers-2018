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

public import Papers.arxiv_1810_01697.SecondaryHybridFormulas

/-!
# Disconnected Component Distance Asymptotic (1.6) and Asymptotic Secondary Formula (1.7)

This module proves the remaining asymptotic statements of Section 1 of `arXiv:1810.01697v1`:

- Eq. `(1.6)` directly for the set distance `sInf` between consecutive components of
  $\Delta(\pi L, U, \bar{k})$ (`disconnectedComponent_sInf_isEquivalent_primeCounting`,
  `disconnectedComponent_sInf_isEquivalent_div_log`, `tendsto_disconnectedComponent_sInf_atTop`).
- Repaired eq. `(1.7)` (`asymptoticSecondaryFormula`, `tendsto_asymptoticSecondaryFormula`):
  asymptotic equivalence of the $\zeta$-amplitude hybrid expression to $\frac{81}{250}\sqrt{10}$
  as $L \to \infty$, deduced from `(1.1)` and `(1.3)` (`omega_isEquivalent_log`).

## Main declarations

- `Papers.arxiv_1810_01697.disconnectedComponent_sInf_isEquivalent_primeCounting`
- `Papers.arxiv_1810_01697.disconnectedComponent_sInf_isEquivalent_div_log`
- `Papers.arxiv_1810_01697.tendsto_disconnectedComponent_sInf_atTop`
- `Papers.arxiv_1810_01697.asymptoticSecondaryFormula`
- `Papers.arxiv_1810_01697.tendsto_asymptoticSecondaryFormula`

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, Section 1 eqs. `(1.6)`–`(1.7)`).

## Formalization notes

- Eq. `(1.7)` (`main.tex:343-344`) prints stray indices $\alpha_r^{3, k_3}, \alpha_r^{4, k_4}$
  inside $\prod_{r=1}^{k_2}$; `asymptoticSecondaryFormula` and
  `tendsto_asymptoticSecondaryFormula` formalize the repaired statement with $k_2$
  (see `README.md` `## Formalization Notes` for details).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real RiemannZeta Set Topology

namespace Papers.arxiv_1810_01697

/-! ### 1. Set-Distance Form of Eq. (1.6) -/

private lemma eventually_disconnectedComponent_sInf_eq {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun L : ℕ ↦ sInf { d : ℝ | ∃ x ∈ disconnectedComponent μ L U r,
        ∃ y ∈ disconnectedComponent μ L U (r + 1), d = |x - y| }) =ᶠ[atTop]
      fun L : ℕ ↦ jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
        jacobsLadderRevIter μ r (Real.pi * L + U) := by
  obtain ⟨L₀, _, hsetup⟩ := exists_L0_exact_setup hμ (r + 1)
  filter_upwards [eventually_ge_atTop L₀] with L hL
  obtain ⟨_, hgap, hfac⟩ := hsetup L hL U hU
  have hlt : Real.pi * L < Real.pi * L + U := by linarith [hU.1]
  have hf := hfac (r + 1) (Nat.le_add_left 1 r) le_rfl sinSqWeight
    (isZetaAdmissibleOn_sinSqWeight hlt)
  have hle₂ : jacobsLadderRevIter μ (r + 1) (Real.pi * L) ≤
      jacobsLadderRevIter μ (r + 1) (Real.pi * L + U) := by
    have hr1 := (hf.2.2.1 (r + 1) (Nat.le_add_left 1 r) le_rfl).1
    exact hr1.1.le.trans hr1.2.le
  have hle₁ : jacobsLadderRevIter μ r (Real.pi * L) ≤
      jacobsLadderRevIter μ r (Real.pi * L + U) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [jacobsLadderRevIter_zero]
      linarith [hU.1]
    · have hr0 := (hf.2.2.1 r hr_pos (Nat.le_succ r)).1
      exact hr0.1.le.trans hr0.2.le
  exact disconnectedComponent_gap_eq_sInf hle₁ (hgap r (Nat.lt_succ_self r)) hle₂

/-- Set-distance form of `(1.6)` in terms of $\pi(\lfloor \pi L \rfloor)$ as $L \to \infty$. -/
theorem disconnectedComponent_sInf_isEquivalent_primeCounting {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun L : ℕ ↦ sInf { d : ℝ | ∃ x ∈ disconnectedComponent μ L U r,
        ∃ y ∈ disconnectedComponent μ L U (r + 1), d = |x - y| }) ~[atTop]
      fun L : ℕ ↦ (1 - Real.eulerMascheroniConstant) *
        (Nat.primeCounting ⌊Real.pi * L⌋₊ : ℝ) :=
  (eventually_disconnectedComponent_sInf_eq hμ r hU).trans_isEquivalent
    (disconnectedSet_gap_isEquivalent_primeCounting hμ r U hU)

/-- Set-distance logarithmic asymptotic `(1.6)` as $L \to \infty$. -/
theorem disconnectedComponent_sInf_isEquivalent_div_log {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun L : ℕ ↦ sInf { d : ℝ | ∃ x ∈ disconnectedComponent μ L U r,
        ∃ y ∈ disconnectedComponent μ L U (r + 1), d = |x - y| }) ~[atTop]
      fun L : ℕ ↦ Real.pi * (1 - Real.eulerMascheroniConstant) * ((L : ℝ) / Real.log L) :=
  (eventually_disconnectedComponent_sInf_eq hμ r hU).trans_isEquivalent
    (disconnectedSet_gap_isEquivalent_div_log hμ r U hU)

/-- Divergence of the set-distance between consecutive components of $\Delta(\pi L, U, \bar{k})$
(`(1.6)`) as $L \to \infty$. -/
theorem tendsto_disconnectedComponent_sInf_atTop {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    Tendsto (fun L : ℕ ↦ sInf { d : ℝ | ∃ x ∈ disconnectedComponent μ L U r,
        ∃ y ∈ disconnectedComponent μ L U (r + 1), d = |x - y| })
      atTop atTop :=
  (tendsto_disconnectedSet_gap_atTop hμ r U hU).congr'
    (eventually_disconnectedComponent_sInf_eq hμ r hU).symm

/-! ### 2. Repaired Asymptotic Secondary Hybrid Formula (Eq. (1.7)) -/

private lemma tendsto_div_piL_of_isEquivalent {u : ℕ → ℝ}
    (hu : u ~[atTop] fun L : ℕ ↦ Real.pi * (L : ℝ)) :
    Tendsto (fun L : ℕ ↦ u L / (Real.pi * (L : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℕ ↦ (u L - Real.pi * (L : ℝ)) / (Real.pi * (L : ℝ))) atTop (𝓝 0) :=
    hu.isLittleO.tendsto_div_nhds_zero
  have h1 : Tendsto (fun L : ℕ ↦ 1 + (u L - Real.pi * (L : ℝ)) / (Real.pi * (L : ℝ)))
      atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hne : Real.pi * (L : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  field_simp [hne]
  ring

private lemma tendsto_sqrt_omega_div_log_of_mem_revIter {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) (U : ℝ) {x : ℕ → ℝ}
    (hx : ∀ᶠ L : ℕ in atTop,
      x L ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
        (jacobsLadderRevIter μ r (Real.pi * L + U))) :
    Tendsto (fun L : ℕ ↦ Real.sqrt (omega μ (x L) / Real.log (L : ℝ))) atTop (𝓝 1) := by
  have htend_piL : Tendsto (fun L : ℕ ↦ Real.pi * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  have htend_piLU : Tendsto (fun L : ℕ ↦ Real.pi * (L : ℝ) + U) atTop atTop :=
    htend_piL.atTop_add tendsto_const_nhds
  have hlo : (fun L : ℕ ↦ jacobsLadderRevIter μ r (Real.pi * L)) ~[atTop]
      fun L : ℕ ↦ Real.pi * (L : ℝ) :=
    (jacobsLadderRevIter_isEquivalent_id hμ r).comp_tendsto htend_piL
  have hhi : (fun L : ℕ ↦ jacobsLadderRevIter μ r (Real.pi * L + U)) ~[atTop]
      fun L : ℕ ↦ Real.pi * (L : ℝ) := by
    have h1 := (jacobsLadderRevIter_isEquivalent_id hμ r).comp_tendsto htend_piLU
    have h2 : (fun L : ℕ ↦ Real.pi * (L : ℝ) + U) ~[atTop] fun L : ℕ ↦ Real.pi * (L : ℝ) :=
      (IsEquivalent.refl (u := fun L : ℕ ↦ Real.pi * (L : ℝ))).add_isLittleO
        (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp htend_piL)))
    exact h1.trans h2
  have hx_div : Tendsto (fun L : ℕ ↦ x L / (Real.pi * (L : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_div_piL_of_isEquivalent hlo)
      (tendsto_div_piL_of_isEquivalent hhi) ?_ ?_ <;>
      filter_upwards [hx, eventually_ge_atTop (1 : ℕ)] with L hL _
    · exact div_le_div_of_nonneg_right hL.1 (by positivity)
    · exact div_le_div_of_nonneg_right hL.2 (by positivity)
  have hx_top : Tendsto x atTop atTop :=
    tendsto_atTop_mono' atTop (hx.mono fun _ h ↦ h.1) (hlo.symm.tendsto_atTop htend_piL)
  have htend_logL : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx_log_div : Tendsto (fun L : ℕ ↦ Real.log (x L) / Real.log (L : ℝ)) atTop (𝓝 1) := by
    have hpi_mul : Tendsto (fun L : ℕ ↦ Real.pi * (x L / (Real.pi * (L : ℝ))))
        atTop (𝓝 Real.pi) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hx_div
    have hlog_pi : Tendsto (fun L : ℕ ↦ Real.log (Real.pi * (x L / (Real.pi * (L : ℝ)))))
        atTop (𝓝 (Real.log Real.pi)) :=
      (Real.continuousAt_log Real.pi_ne_zero).tendsto.comp hpi_mul
    have h0 : Tendsto (fun L : ℕ ↦
        Real.log (Real.pi * (x L / (Real.pi * (L : ℝ)))) / Real.log (L : ℝ)) atTop (𝓝 0) :=
      hlog_pi.div_atTop htend_logL
    have h1 : Tendsto (fun L : ℕ ↦
        1 + Real.log (Real.pi * (x L / (Real.pi * (L : ℝ)))) / Real.log (L : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add h0
    refine h1.congr' ?_
    filter_upwards [hx_div.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_ge_atTop (2 : ℕ)] with L hq hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    have hpiL_ne : Real.pi * (L : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hL_pos.ne'
    have h_eq : x L = (L : ℝ) * (Real.pi * (x L / (Real.pi * (L : ℝ)))) := by
      field_simp [hpiL_ne]
    have hprod_pos : 0 < Real.pi * (x L / (Real.pi * (L : ℝ))) := mul_pos Real.pi_pos hq
    rw [h_eq, Real.log_mul hL_pos.ne' hprod_pos.ne']
    field_simp [hlogL_pos.ne']
  have hω_div_logx : Tendsto (fun L : ℕ ↦ omega μ (x L) / Real.log (x L)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℕ ↦ (omega μ (x L) - Real.log (x L)) / Real.log (x L))
        atTop (𝓝 0) :=
      ((omega_isEquivalent_log hμ).comp_tendsto hx_top).isLittleO.tendsto_div_nhds_zero
    have h1 : Tendsto (fun L : ℕ ↦ 1 + (omega μ (x L) - Real.log (x L)) / Real.log (x L))
        atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add h0
    refine h1.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp hx_top).eventually_gt_atTop 0] with L hlogx
    dsimp only [Function.comp_apply] at hlogx
    field_simp [hlogx.ne']
    ring
  have hω_div_logL : Tendsto (fun L : ℕ ↦ omega μ (x L) / Real.log (L : ℝ)) atTop (𝓝 1) := by
    have hmul : Tendsto (fun L : ℕ ↦
        (omega μ (x L) / Real.log (x L)) * (Real.log (x L) / Real.log (L : ℝ))) atTop (𝓝 1) := by
      simpa only [mul_one] using hω_div_logx.mul hx_log_div
    refine hmul.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp hx_top).eventually_gt_atTop 0] with L hlogx
    dsimp only [Function.comp_apply] at hlogx
    field_simp [hlogx.ne']
  simpa only [Function.comp_def, Real.sqrt_one] using
    (Real.continuous_sqrt.tendsto 1).comp hω_div_logL

private lemma tendsto_finset_prod_nhds {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (c : ι → ℝ) {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
      simp only [Finset.prod_insert his]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma zetaFactor_eq_tildeZFactor_mul_omega {μ : ℝ → ℝ} {a b c logL : ℝ}
    (ha : 0 < omega μ a) (hb : 0 < omega μ b) (hc : 0 < omega μ c) (hlog : 0 < logL) :
    ‖riemannZeta ((1 / 2 : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2 *
        ‖riemannZeta ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)‖ ^ 3 /
        ‖riemannZeta ((1 / 2 : ℂ) + (c : ℂ) * Complex.I)‖ ^ 5 =
      (|tildeZ μ a| ^ 2 * |tildeZ μ b| ^ 3 / |tildeZ μ c| ^ 5) *
        ((Real.sqrt (omega μ a / logL)) ^ 2 * (Real.sqrt (omega μ b / logL)) ^ 3 /
          (Real.sqrt (omega μ c / logL)) ^ 5) := by
  have hnorm : ∀ t : ℝ, 0 < omega μ t →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ =
        |tildeZ μ t| * Real.sqrt (omega μ t) := fun t hω ↦ by
    have hsq : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = (hardyZ t) ^ 2 :=
      norm_riemannZeta_half_add_mul_I_sq_eq_hardyZ_sq t
    have hhz : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = |hardyZ t| := by
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
    rw [hhz, tildeZ_apply, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hω).ne']
  have hsL_pos : 0 < Real.sqrt logL := Real.sqrt_pos.mpr hlog
  rw [hnorm a ha, hnorm b hb, hnorm c hc,
    Real.sqrt_div ha.le, Real.sqrt_div hb.le, Real.sqrt_div hc.le]
  field_simp [hsL_pos.ne']

private lemma isEquivalent_add_add_eventually_nonneg {u v t w : ℕ → ℝ}
    (hv : ∀ᶠ L : ℕ in atTop, 0 ≤ v L) (hw : ∀ᶠ L : ℕ in atTop, 0 ≤ w L)
    (htu : u ~[atTop] v) (hvw : t ~[atTop] w) :
    (fun L : ℕ ↦ u L + t L) ~[atTop] (fun L : ℕ ↦ v L + w L) := by
  let v' : ℕ → ℝ := fun L ↦ max (v L) 0
  let w' : ℕ → ℝ := fun L ↦ max (w L) 0
  have hv'_eq : v =ᶠ[atTop] v' := hv.mono fun _ hL ↦ (max_eq_left hL).symm
  have hw'_eq : w =ᶠ[atTop] w' := hw.mono fun _ hL ↦ (max_eq_left hL).symm
  exact ((htu.trans_eventuallyEq hv'_eq).add_add_of_nonneg (fun _ ↦ le_max_right _ _)
    (fun _ ↦ le_max_right _ _) (hvw.trans_eventuallyEq hw'_eq)).trans_eventuallyEq
    (hv'_eq.symm.add hw'_eq.symm)

/-- Repaired asymptotic secondary hybrid formula (eq. `(1.7)`): for any $1 \le k_1, k_2$ and
$U \in (0, \pi / 2)$, replacing $\lvert\tilde{Z}\rvert$ by $\lvert\zeta(1/2 + i\cdot)\rvert$
yields the asymptotic equivalence
$$\left(\frac{\alpha_0^{3, k_2} - \pi L}{\alpha_0^{4, k_2} - \pi L}\right)^{1/2}
  \left\{\prod_{r=1}^{k_2} \frac{\lvert\zeta(\frac12 + i\alpha_r^{2, k_2})\rvert^2
    \lvert\zeta(\frac12 + i\alpha_r^{3, k_2})\rvert^3}{
    \lvert\zeta(\frac12 + i\alpha_r^{4, k_2})\rvert^5}\right\}\cos^2(\alpha_0^{2, k_2}) +
\left(\frac{\alpha_0^{3, k_1} - \pi L}{\alpha_0^{4, k_1} - \pi L}\right)^{1/2}
  \left\{\prod_{r=1}^{k_1} \frac{\lvert\zeta(\frac12 + i\alpha_r^{1, k_1})\rvert^2
    \lvert\zeta(\frac12 + i\alpha_r^{3, k_1})\rvert^3}{
    \lvert\zeta(\frac12 + i\alpha_r^{4, k_1})\rvert^5}\right\}\sin^2(\alpha_0^{1, k_1})
  \sim \frac{81}{250}\sqrt{10}$$
as $L \to \infty$ (stated here for all $1 \le k_1, k_2$, specializing to $1 \le k_1, k_2 \le k_0$).
-/
theorem asymptoticSecondaryFormula {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {U : ℝ} (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun L : ℕ ↦
      ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₂,
          ‖riemannZeta ((1 / 2 : ℂ) + (alpha2 μ U L k₂ r : ℂ) * Complex.I)‖ ^ 2 *
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₂ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₂ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) *
        (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
      ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₁,
          ‖riemannZeta ((1 / 2 : ℂ) + (alpha1 μ U L k₁ r : ℂ) * Complex.I)‖ ^ 2 *
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₁ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₁ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) *
        (Real.sin (alpha1 μ U L k₁ 0)) ^ 2) ~[atTop]
      fun _ : ℕ ↦ (81 / 250 : ℝ) * Real.sqrt 10 := by
  let k₀ := max k₁ k₂
  obtain ⟨L₁, _, hsetup⟩ := exists_L0_exact_setup hμ k₀
  obtain ⟨L₂, _, h11⟩ := exactSecondaryFormula_oneThird_oneFifth hμ k₀
  let L_start := max (max L₁ L₂) 2
  let term2Z : ℕ → ℝ := fun L ↦
    ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
        (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
      (∏ r ∈ Finset.Icc 1 k₂,
        |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
          |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
          |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5) *
      (Real.cos (alpha2 μ U L k₂ 0)) ^ 2
  let term1Z : ℕ → ℝ := fun L ↦
    ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
        (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
      (∏ r ∈ Finset.Icc 1 k₁,
        |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
          |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
          |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) *
      (Real.sin (alpha1 μ U L k₁ 0)) ^ 2
  let term2ζ : ℕ → ℝ := fun L ↦
    ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
        (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
      (∏ r ∈ Finset.Icc 1 k₂,
        ‖riemannZeta ((1 / 2 : ℂ) + (alpha2 μ U L k₂ r : ℂ) * Complex.I)‖ ^ 2 *
          ‖riemannZeta ((1 / 2 : ℂ) +
              (alphaPow μ U L k₂ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
          ‖riemannZeta ((1 / 2 : ℂ) +
              (alphaPow μ U L k₂ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) *
      (Real.cos (alpha2 μ U L k₂ 0)) ^ 2
  let term1ζ : ℕ → ℝ := fun L ↦
    ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
        (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
      (∏ r ∈ Finset.Icc 1 k₁,
        ‖riemannZeta ((1 / 2 : ℂ) + (alpha1 μ U L k₁ r : ℂ) * Complex.I)‖ ^ 2 *
          ‖riemannZeta ((1 / 2 : ℂ) +
              (alphaPow μ U L k₁ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
          ‖riemannZeta ((1 / 2 : ℂ) +
              (alphaPow μ U L k₁ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) *
      (Real.sin (alpha1 μ U L k₁ 0)) ^ 2
  let w2 : ℕ → ℕ → ℝ := fun r L ↦
    (Real.sqrt (omega μ (alpha2 μ U L k₂ r) / Real.log L)) ^ 2 *
      (Real.sqrt (omega μ (alphaPow μ U L k₂ r (1 / 3)) / Real.log L)) ^ 3 /
      (Real.sqrt (omega μ (alphaPow μ U L k₂ r (1 / 5)) / Real.log L)) ^ 5
  let w1 : ℕ → ℕ → ℝ := fun r L ↦
    (Real.sqrt (omega μ (alpha1 μ U L k₁ r) / Real.log L)) ^ 2 *
      (Real.sqrt (omega μ (alphaPow μ U L k₁ r (1 / 3)) / Real.log L)) ^ 3 /
      (Real.sqrt (omega μ (alphaPow μ U L k₁ r (1 / 5)) / Real.log L)) ^ 5
  have hsetup_info : ∀ L : ℕ, L_start ≤ L →
      (0 < alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L ∧
        0 < alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L ∧
        0 < alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L ∧
        0 < alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L) ∧
      (∀ r ∈ Finset.Icc 1 k₂,
        alpha2 μ U L k₂ r ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
            (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
          alphaPow μ U L k₂ r (1 / 3) ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
            (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
          alphaPow μ U L k₂ r (1 / 5) ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
            (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
          0 < omega μ (alpha2 μ U L k₂ r) ∧
          0 < omega μ (alphaPow μ U L k₂ r (1 / 3)) ∧
          0 < omega μ (alphaPow μ U L k₂ r (1 / 5))) ∧
      (∀ r ∈ Finset.Icc 1 k₁,
        alpha1 μ U L k₁ r ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
            (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
          alphaPow μ U L k₁ r (1 / 3) ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
            (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
          alphaPow μ U L k₁ r (1 / 5) ∈ Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
            (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
          0 < omega μ (alpha1 μ U L k₁ r) ∧
          0 < omega μ (alphaPow μ U L k₁ r (1 / 3)) ∧
          0 < omega μ (alphaPow μ U L k₁ r (1 / 5))) := by
    intro L hL
    have hL1 : L₁ ≤ L := ((le_max_left L₁ L₂).trans (le_max_left _ 2)).trans hL
    have hlt : Real.pi * L < Real.pi * L + U := by linarith [hU.1]
    have hΔ₃ : (0 : ℝ) < 1 / 3 := by norm_num
    have hΔ₄ : (0 : ℝ) < 1 / 5 := by norm_num
    have hf1 := (hsetup L hL1 U hU).2.2 k₁ hk₁ (le_max_left k₁ k₂) sinSqWeight
      (isZetaAdmissibleOn_sinSqWeight hlt)
    have hf2 := (hsetup L hL1 U hU).2.2 k₂ hk₂ (le_max_right k₁ k₂) cosSqWeight
      (isZetaAdmissibleOn_cosSqWeight hlt)
    have hf31 := (hsetup L hL1 U hU).2.2 k₁ hk₁ (le_max_left k₁ k₂)
      (shiftedPowWeight (Real.pi * L) (1 / 3))
      (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₃)
    have hf41 := (hsetup L hL1 U hU).2.2 k₁ hk₁ (le_max_left k₁ k₂)
      (shiftedPowWeight (Real.pi * L) (1 / 5))
      (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₄)
    have hf32 := (hsetup L hL1 U hU).2.2 k₂ hk₂ (le_max_right k₁ k₂)
      (shiftedPowWeight (Real.pi * L) (1 / 3))
      (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₃)
    have hf42 := (hsetup L hL1 U hU).2.2 k₂ hk₂ (le_max_right k₁ k₂)
      (shiftedPowWeight (Real.pi * L) (1 / 5))
      (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₄)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [alphaPow_apply]; exact sub_pos.mpr hf32.1.1
    · rw [alphaPow_apply]; exact sub_pos.mpr hf42.1.1
    · rw [alphaPow_apply]; exact sub_pos.mpr hf31.1.1
    · rw [alphaPow_apply]; exact sub_pos.mpr hf41.1.1
    · rw [Finset.mem_Icc] at hr
      have p2 := hf2.2.2.1 r hr.1 hr.2
      have p32 := hf32.2.2.1 r hr.1 hr.2
      have p42 := hf42.2.2.1 r hr.1 hr.2
      rw [← alpha2_apply] at p2
      rw [← alphaPow_apply] at p32 p42
      exact ⟨⟨p2.1.1.le, p2.1.2.le⟩, ⟨p32.1.1.le, p32.1.2.le⟩, ⟨p42.1.1.le, p42.1.2.le⟩,
        p2.2.2.1, p32.2.2.1, p42.2.2.1⟩
    · rw [Finset.mem_Icc] at hr
      have p1 := hf1.2.2.1 r hr.1 hr.2
      have p31 := hf31.2.2.1 r hr.1 hr.2
      have p41 := hf41.2.2.1 r hr.1 hr.2
      rw [← alpha1_apply] at p1
      rw [← alphaPow_apply] at p31 p41
      exact ⟨⟨p1.1.1.le, p1.1.2.le⟩, ⟨p31.1.1.le, p31.1.2.le⟩, ⟨p41.1.1.le, p41.1.2.le⟩,
        p1.2.2.1, p31.2.2.1, p41.2.2.1⟩
  have hw2_tend : Tendsto (fun L : ℕ ↦ ∏ r ∈ Finset.Icc 1 k₂, w2 r L) atTop (𝓝 1) := by
    have hone : (∏ _r ∈ Finset.Icc 1 k₂, (1 : ℝ)) = 1 := Finset.prod_const_one
    rw [← hone]
    refine tendsto_finset_prod_nhds (Finset.Icc 1 k₂) w2 _ fun r hr ↦ ?_
    have ha := tendsto_sqrt_omega_div_log_of_mem_revIter hμ r U
      ((eventually_ge_atTop L_start).mono fun L hL ↦ ((hsetup_info L hL).2.1 r hr).1)
    have hb := tendsto_sqrt_omega_div_log_of_mem_revIter hμ r U
      ((eventually_ge_atTop L_start).mono fun L hL ↦ ((hsetup_info L hL).2.1 r hr).2.1)
    have hc := tendsto_sqrt_omega_div_log_of_mem_revIter hμ r U
      ((eventually_ge_atTop L_start).mono fun L hL ↦ ((hsetup_info L hL).2.1 r hr).2.2.1)
    dsimp only [w2]
    simpa only [Pi.div_def, Pi.mul_def, Pi.pow_def, one_pow, mul_one, div_one] using
      ((ha.pow 2).mul (hb.pow 3)).div (hc.pow 5) (by norm_num : (1 : ℝ) ^ 5 ≠ 0)
  have hw1_tend : Tendsto (fun L : ℕ ↦ ∏ r ∈ Finset.Icc 1 k₁, w1 r L) atTop (𝓝 1) := by
    have hone : (∏ _r ∈ Finset.Icc 1 k₁, (1 : ℝ)) = 1 := Finset.prod_const_one
    rw [← hone]
    refine tendsto_finset_prod_nhds (Finset.Icc 1 k₁) w1 _ fun r hr ↦ ?_
    have ha := tendsto_sqrt_omega_div_log_of_mem_revIter hμ r U
      ((eventually_ge_atTop L_start).mono fun L hL ↦ ((hsetup_info L hL).2.2 r hr).1)
    have hb := tendsto_sqrt_omega_div_log_of_mem_revIter hμ r U
      ((eventually_ge_atTop L_start).mono fun L hL ↦ ((hsetup_info L hL).2.2 r hr).2.1)
    have hc := tendsto_sqrt_omega_div_log_of_mem_revIter hμ r U
      ((eventually_ge_atTop L_start).mono fun L hL ↦ ((hsetup_info L hL).2.2 r hr).2.2.1)
    dsimp only [w1]
    simpa only [Pi.div_def, Pi.mul_def, Pi.pow_def, one_pow, mul_one, div_one] using
      ((ha.pow 2).mul (hb.pow 3)).div (hc.pow 5) (by norm_num : (1 : ℝ) ^ 5 ≠ 0)
  have h2_eqv : term2ζ ~[atTop] term2Z := by
    have hprod_eq : term2ζ =ᶠ[atTop] fun L ↦ term2Z L * ∏ r ∈ Finset.Icc 1 k₂, w2 r L := by
      filter_upwards [eventually_ge_atTop L_start] with L hL
      have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
      have hcongr :
          (∏ r ∈ Finset.Icc 1 k₂,
            ‖riemannZeta ((1 / 2 : ℂ) + (alpha2 μ U L k₂ r : ℂ) * Complex.I)‖ ^ 2 *
              ‖riemannZeta ((1 / 2 : ℂ) +
                  (alphaPow μ U L k₂ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
              ‖riemannZeta ((1 / 2 : ℂ) +
                  (alphaPow μ U L k₂ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) =
            (∏ r ∈ Finset.Icc 1 k₂,
              |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
                |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
                |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5) *
              ∏ r ∈ Finset.Icc 1 k₂, w2 r L := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hinf := (hsetup_info L hL).2.1 r hr
        exact zetaFactor_eq_tildeZFactor_mul_omega hinf.2.2.2.1 hinf.2.2.2.2.1
          hinf.2.2.2.2.2 hlog
      dsimp only [term2ζ, term2Z]
      rw [hcongr]
      ring
    have hw_eqv : (fun L : ℕ ↦ ∏ r ∈ Finset.Icc 1 k₂, w2 r L) ~[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
      refine ⟨fun L ↦ ∏ r ∈ Finset.Icc 1 k₂, w2 r L, hw2_tend,
        Eventually.of_forall fun _ ↦ (mul_one _).symm⟩
    have hmul := (IsEquivalent.refl (u := term2Z)).mul hw_eqv
    exact hprod_eq.trans_isEquivalent
      (hmul.congr_right (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring))
  have h1_eqv : term1ζ ~[atTop] term1Z := by
    have hprod_eq : term1ζ =ᶠ[atTop] fun L ↦ term1Z L * ∏ r ∈ Finset.Icc 1 k₁, w1 r L := by
      filter_upwards [eventually_ge_atTop L_start] with L hL
      have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
      have hcongr :
          (∏ r ∈ Finset.Icc 1 k₁,
            ‖riemannZeta ((1 / 2 : ℂ) + (alpha1 μ U L k₁ r : ℂ) * Complex.I)‖ ^ 2 *
              ‖riemannZeta ((1 / 2 : ℂ) +
                  (alphaPow μ U L k₁ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
              ‖riemannZeta ((1 / 2 : ℂ) +
                  (alphaPow μ U L k₁ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) =
            (∏ r ∈ Finset.Icc 1 k₁,
              |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
                |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
                |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) *
              ∏ r ∈ Finset.Icc 1 k₁, w1 r L := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hinf := (hsetup_info L hL).2.2 r hr
        exact zetaFactor_eq_tildeZFactor_mul_omega hinf.2.2.2.1 hinf.2.2.2.2.1
          hinf.2.2.2.2.2 hlog
      dsimp only [term1ζ, term1Z]
      rw [hcongr]
      ring
    have hw_eqv : (fun L : ℕ ↦ ∏ r ∈ Finset.Icc 1 k₁, w1 r L) ~[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
      refine ⟨fun L ↦ ∏ r ∈ Finset.Icc 1 k₁, w1 r L, hw1_tend,
        Eventually.of_forall fun _ ↦ (mul_one _).symm⟩
    have hmul := (IsEquivalent.refl (u := term1Z)).mul hw_eqv
    exact hprod_eq.trans_isEquivalent
      (hmul.congr_right (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring))
  have h2_nn : ∀ᶠ L : ℕ in atTop, 0 ≤ term2Z L := by
    filter_upwards [eventually_ge_atTop L_start] with L hL
    have ⟨ha, hb, _⟩ := (hsetup_info L hL).1
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg ha.le hb.le) _)
      (Finset.prod_nonneg fun _ _ ↦ div_nonneg
        (mul_nonneg (sq_nonneg _) (pow_nonneg (abs_nonneg _) _))
        (pow_nonneg (abs_nonneg _) _))) (sq_nonneg _)
  have h1_nn : ∀ᶠ L : ℕ in atTop, 0 ≤ term1Z L := by
    filter_upwards [eventually_ge_atTop L_start] with L hL
    have ⟨_, _, hc, hd⟩ := (hsetup_info L hL).1
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hc.le hd.le) _)
      (Finset.prod_nonneg fun _ _ ↦ div_nonneg
        (mul_nonneg (sq_nonneg _) (pow_nonneg (abs_nonneg _) _))
        (pow_nonneg (abs_nonneg _) _))) (sq_nonneg _)
  have hsum_eq : (fun L : ℕ ↦ term2Z L + term1Z L) =ᶠ[atTop]
      fun _ : ℕ ↦ (81 / 250 : ℝ) * Real.sqrt 10 := by
    filter_upwards [eventually_ge_atTop L_start] with L hL
    have hL2 : L₂ ≤ L := ((le_max_right L₁ L₂).trans (le_max_left _ 2)).trans hL
    exact h11 L hL2 U hU k₁ k₂ hk₁ (le_max_left k₁ k₂) hk₂ (le_max_right k₁ k₂)
  exact (isEquivalent_add_add_eventually_nonneg h2_nn h1_nn h2_eqv h1_eqv).trans_eventuallyEq
    hsum_eq

/-- Convergence limit form of the repaired asymptotic secondary hybrid formula `(1.7)`. -/
theorem tendsto_asymptoticSecondaryFormula {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {U : ℝ} (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    Tendsto (fun L : ℕ ↦
      ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₂,
          ‖riemannZeta ((1 / 2 : ℂ) + (alpha2 μ U L k₂ r : ℂ) * Complex.I)‖ ^ 2 *
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₂ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₂ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) *
        (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
      ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₁,
          ‖riemannZeta ((1 / 2 : ℂ) + (alpha1 μ U L k₁ r : ℂ) * Complex.I)‖ ^ 2 *
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₁ r (1 / 3) : ℂ) * Complex.I)‖ ^ 3 /
            ‖riemannZeta ((1 / 2 : ℂ) +
                (alphaPow μ U L k₁ r (1 / 5) : ℂ) * Complex.I)‖ ^ 5) *
        (Real.sin (alpha1 μ U L k₁ 0)) ^ 2)
      atTop (𝓝 ((81 / 250 : ℝ) * Real.sqrt 10)) :=
  (asymptoticSecondaryFormula hμ hk₁ hk₂ hU).tendsto_const

end Papers.arxiv_1810_01697

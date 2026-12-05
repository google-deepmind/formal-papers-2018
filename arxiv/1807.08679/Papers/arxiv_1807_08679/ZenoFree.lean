module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Bansode, Sharad Jadhav, Mukesh
   Patil, Navdeep Singh, "On a Potential Game-theoretic Approach to Event-triggered Distributed
   Resource Allocation", arXiv:1807.08679v1, https://arxiv.org/abs/1807.08679v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_1807_08679.Replicator

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Zeno-Free Inter-Event Time Bounds and Microgrid Economic Dispatch

Formalizes Section 4.2.2 (Theorems 4.3 and 4.4) and Section 4.3 of Bansode, Jadhav, Patil, and
Singh (`arXiv:1807.08679v1`) under standard Lean axioms:
1. The Riccati comparison function $x(\tau, 0) = \frac{c\tau}{1 - c\tau}$ (Eq. (20)) and a
   right-derivative comparison bound for $\dot{x} \le c(1 + x)^2$ with $x(t_0) \le 0$.
2. Norm-ratio right-derivative bounds for $\frac{d}{dt}\frac{\|e\|}{\|f\|} \le c(1 +
   \frac{\|e\|}{\|f\|})^2$ (Eq. (19)) along sampled fitness trajectories $\dot{f} =
   -N(p)(f + e)$, holding unconditionally including at reset instants where $e(t) = 0$.
3. Theorem 4.3 (Eqs. (18)–(21)): centralized minimum inter-event time
   $\tau = \frac{1}{\|\Pi\|\eta + \|\Pi\|\eta\phi} > 0$ and Zeno-freeness.
4. Theorem 4.4 (Eq. (22)): decentralized minimum inter-event time
   $\tau^i = \frac{\beta_i}{\|\Pi\|\eta(\beta_i + q_i)} > 0$ with
   $\beta_i = \sqrt{\frac{\rho_i a (\lambda_2 - a |\mathcal{N}_i|)}{|\mathcal{N}_i|}}$,
   pigeonhole Zeno exclusion across finite networks, and an asynchronous-reset witness showing
   that resetting only $e_i = 0$ leaves $\|e\| / \|f\| > 0$ in general.
5. Section 4.3 (Table 1, Eqs. (23)–(24)): exact rational KKT optimal dispatch and global cost
   minimization over the demand-supply simplex $\Delta(140)$ for the 4-generator islanded
   microgrid.

## Main declarations

- `riccatiMajorant`, `riccatiMajorant_zero`, `riccatiMajorant_nonneg`,
  `hasDerivAt_riccatiMajorant`, `riccati_comparison_bound`
- `norm_fitness_deriv_le`, `hasDerivWithinAt_norm_ratio_le`
- `centralizedMinInterEventTime`, `centralizedMinInterEventTime_pos`,
  `centralized_inter_event_time_ge`, `centralized_inter_event_time_ge_of_trajectory`,
  `centralized_zeno_free`
- `decentralizedBeta`, `decentralizedBeta_pos`, `decentralizedMinInterEventTime`,
  `decentralizedMinInterEventTime_pos`, `decentralized_inter_event_time_ge`,
  `decentralized_zeno_free`, `decentralized_not_exists_strictMono_events`,
  `decentralized_async_reset_nonzero_norm_example`
- `microgridAlpha`, `microgridBeta`, `microgridGamma`, `microgridTotalDemand`, `microgridCost`,
  `neg_microgridCost_eq_separableUtility`, `microgridOptimalDispatch`,
  `microgridOptimalDispatch_pos`, `sum_microgridOptimalDispatch`,
  `microgridOptimalDispatch_equal_fitness`, `microgrid_optimal_dispatch_isMinOn`

## Source correspondence

`ieee_temp.tex` (`arXiv:1807.08679v1`):
- Section 4.2.2, Theorem 4.3 (Eqs. (18)–(21)):
  `riccatiMajorant`, `riccati_comparison_bound`, `norm_fitness_deriv_le`,
  `hasDerivWithinAt_norm_ratio_le`, `centralizedMinInterEventTime`,
  `centralized_inter_event_time_ge`, `centralized_inter_event_time_ge_of_trajectory`,
  `centralized_zeno_free`.
- Section 4.2.2, Theorem 4.4 (Eq. (22)):
  `decentralizedBeta`, `decentralizedMinInterEventTime`, `decentralized_inter_event_time_ge`,
  `decentralized_zeno_free`, `decentralized_not_exists_strictMono_events`,
  `decentralized_async_reset_nonzero_norm_example`.
- Section 4.3 (Table 1, Eqs. (23)–(24)):
  `microgridAlpha`, `microgridBeta`, `microgridGamma`, `microgridTotalDemand`, `microgridCost`,
  `neg_microgridCost_eq_separableUtility`, `microgridOptimalDispatch`,
  `microgrid_optimal_dispatch_isMinOn`.

## Formalization notes

- In Theorem 4.4 (Eq. (22)), substituting the zero-initial-condition Riccati majorant
  $\|e\|/\|f\| \le x(\tau^i, 0)$ requires synchronous global error resets (as witnessed by
  `decentralized_async_reset_nonzero_norm_example`, resetting only $e_i = 0$ leaves
  $\|e\|/\|f\| > 0$ when another agent retains a nonzero gap), and the proof also relies on a
  ratio bound such as $\|f\| \le q_i |f_i|$. Both hypotheses are stated explicitly in
  `decentralized_inter_event_time_ge`.
- In Section 4.3 (Table 1, Eqs. (23)–(24)), `microgridAlpha` formalizes the printed Table 1
  value $\alpha_2 = 0.072$; the decimal dispatch values quoted in the prose correspond to
  $\alpha_2 = 0.0072$. See `README.md`.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_1807_08679

/-! ### 1. Riccati Comparison Principle -/

section RiccatiMajorant

/-- Exact solution $x(\tau, 0) = \frac{c\tau}{1 - c\tau}$ of the scalar Riccati comparison ODE
$\dot{x} = c(1 + x)^2$ with $x(0) = 0$ (Eq. (20)). -/
@[expose] noncomputable def riccatiMajorant (c s : ℝ) : ℝ :=
  c * s / (1 - c * s)

/-- Definitional expansion of `riccatiMajorant`. -/
theorem riccatiMajorant_def (c s : ℝ) :
    riccatiMajorant c s = c * s / (1 - c * s) := rfl

/-- At elapsed time `s = 0`, `riccatiMajorant c 0 = 0`. -/
@[simp, grind =]
theorem riccatiMajorant_zero (c : ℝ) : riccatiMajorant c 0 = 0 := by
  simp [riccatiMajorant_def]

/-- Nonnegativity of `riccatiMajorant c s` on `[0, c⁻¹)`. -/
theorem riccatiMajorant_nonneg {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c * s < 1) :
    0 ≤ riccatiMajorant c s := by
  rw [riccatiMajorant_def]
  exact div_nonneg (mul_nonneg hc hs) (sub_nonneg.mpr hcs.le)

/-- Rational identity $1 + \frac{c s}{1 - c s} = \frac{1}{1 - c s}$ away from the blowup pole. -/
theorem one_add_riccatiMajorant {c s : ℝ} (hcs : 1 - c * s ≠ 0) :
    1 + riccatiMajorant c s = 1 / (1 - c * s) := by
  rw [riccatiMajorant_def]
  field_simp [hcs]
  ring

/-- `riccatiMajorant c` solves $\dot{x}(s) = c (1 + x(s))^2$ whenever $1 - c s \ne 0$. -/
theorem hasDerivAt_riccatiMajorant {c s : ℝ} (hcs : 1 - c * s ≠ 0) :
    HasDerivAt (riccatiMajorant c) (c * (1 + riccatiMajorant c s) ^ 2) s := by
  have hnum : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have hden : HasDerivAt (fun u : ℝ ↦ 1 - c * u) (-c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_sub (1 : ℝ)
  change HasDerivAt (fun u : ℝ ↦ (c * u) / (1 - c * u)) _ s
  refine (hnum.div hden hcs).congr_deriv ?_
  rw [one_add_riccatiMajorant hcs]
  field_simp [hcs]
  ring

/-- Right-derivative scalar Riccati comparison bound: if `x` is continuous on `[t₀, t₀ + τ]`
with `x t₀ ≤ 0` and right derivative `dx s ≤ c * (1 + x (t₀ + s)) ^ 2` on `[0, τ)`, where
`0 < c`, `0 ≤ τ`, and `c * τ < 1`, then `x (t₀ + τ) ≤ riccatiMajorant c τ`. -/
theorem riccati_comparison_bound {x dx : ℝ → ℝ} {c t₀ τ : ℝ}
    (hc : 0 < c) (hτ : 0 ≤ τ) (hcτ : c * τ < 1)
    (hx : ContinuousOn x (Icc t₀ (t₀ + τ)))
    (hxd : ∀ s ∈ Ico (0 : ℝ) τ, HasDerivWithinAt (fun u ↦ x (t₀ + u)) (dx s) (Ici s) s)
    (hx₀ : x t₀ ≤ 0)
    (hle : ∀ s ∈ Ico (0 : ℝ) τ, dx s ≤ c * (1 + x (t₀ + s)) ^ 2) :
    x (t₀ + τ) ≤ riccatiMajorant c τ := by
  let y : ℝ → ℝ := fun s ↦ x (t₀ + s)
  have hy_cont : ContinuousOn y (Icc 0 τ) :=
    hx.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_const.add hy_cont).norm).bddAbove
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ s ∈ Icc (0 : ℝ) τ, |1 + y s| ≤ M := fun s hs ↦
    (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left M₀ 0)
  let K : ℝ := c * M
  have hK_nonneg : 0 ≤ K := mul_nonneg hc.le hM_nonneg
  let u : ℝ → ℝ := fun s ↦ (1 + y s) * (1 - c * s) - 1
  have hu_cont : ContinuousOn u (Icc 0 τ) :=
    ((continuousOn_const.add hy_cont).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).sub continuousOn_const
  let u' : ℝ → ℝ := fun s ↦ dx s * (1 - c * s) - c * (1 + y s)
  have hu_deriv : ∀ s ∈ Ico (0 : ℝ) τ, HasDerivWithinAt u (u' s) (Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r ↦ 1 + y r) (dx s) (Ici s) s :=
      (hxd s hs).const_add (1 : ℝ)
    have h2 : HasDerivWithinAt (fun r ↦ 1 - c * r) (-c) (Ici s) s := by
      simpa using (((hasDerivAt_id s).const_mul c).const_sub (1 : ℝ)).hasDerivWithinAt
    refine ((h1.mul h2).sub_const (1 : ℝ)).congr_deriv ?_
    dsimp [u']
    ring
  have hu0 : u 0 ≤ 0 := by
    simp only [u, y, add_zero, mul_zero, sub_zero, mul_one]
    linarith
  have huτ : u τ ≤ 0 := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) τ | u s ≤ 0}
    have hS_closed : IsClosed S := hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar : ℝ := sSup S
    have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, hτ⟩, hu0⟩ ⟨τ, fun _ hs ↦ hs.1.2⟩
    have htstar_lt : tstar < τ := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
    have hu_pos_after : ∀ s ∈ Ioc tstar τ, 0 < u s := fun s hs ↦ by
      by_contra hle0
      exact (not_le_of_gt hs.1)
        (le_csSup ⟨τ, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle0⟩)
    have hu_tstar : u tstar = 0 := by
      have hcont : ContinuousWithinAt u (Ioc tstar τ) tstar :=
        (hu_cont tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
      have hne : (𝓝[Ioc tstar τ] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]
        infer_instance
      have hge0 : 0 ≤ u tstar :=
        ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hu_pos_after s hs).le)
      exact le_antisymm hmem.2 hge0
    have hu_nn_Ico : ∀ s ∈ Ico tstar τ, 0 ≤ u s := fun s hs ↦
      hs.1.eq_or_lt.elim (fun h ↦ h ▸ hu_tstar.ge) fun hgt ↦ (hu_pos_after s ⟨hgt, hs.2.le⟩).le
    have hu_le : ∀ s ∈ Ico tstar τ, u' s ≤ -(-K) * u s := by
      intro s hs
      have hs0 : s ∈ Ico (0 : ℝ) τ := ⟨hmem.1.1.trans hs.1, hs.2⟩
      have h1cs_pos : 0 < 1 - c * s := by
        have : c * s < c * τ := mul_lt_mul_of_pos_left hs.2 hc
        linarith
      have hmain : u' s ≤ (c * (1 + y s)) * u s := by
        have hmul : dx s * (1 - c * s) ≤ (c * (1 + y s) ^ 2) * (1 - c * s) :=
          mul_le_mul_of_nonneg_right (hle s hs0) h1cs_pos.le
        dsimp [u', u]
        linarith [show (c * (1 + y s) ^ 2) * (1 - c * s) - c * (1 + y s) =
          (c * (1 + y s)) * ((1 + y s) * (1 - c * s) - 1) by ring]
      have hy1_nn : 0 ≤ 1 + y s := by
        have hprod_nn : 0 ≤ (1 + y s) * (1 - c * s) := by
          have := hu_nn_Ico s hs
          dsimp [u] at this
          linarith
        exact nonneg_of_mul_nonneg_left hprod_nn h1cs_pos
      have hcy_le : c * (1 + y s) ≤ K := by
        have habs : 1 + y s ≤ M :=
          (le_abs_self (1 + y s)).trans (hM_bound s (Ico_subset_Icc_self hs0))
        exact mul_le_mul_of_nonneg_left habs hc.le
      rw [neg_neg]
      exact hmain.trans (mul_le_mul_of_nonneg_right hcy_le (hu_nn_Ico s hs))
    have hgronwall := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -K)
      (hu_cont.mono fun s hs ↦ ⟨hmem.1.1.trans hs.1, hs.2⟩)
      (fun s hs ↦ hu_deriv s ⟨hmem.1.1.trans hs.1, hs.2⟩)
      hu_le (t := τ) ⟨htstar_lt.le, le_rfl⟩
    rw [hu_tstar, zero_mul] at hgronwall
    linarith
  have h1cτ_pos : 0 < 1 - c * τ := sub_pos.mpr hcτ
  have hprod_le : (1 + x (t₀ + τ)) * (1 - c * τ) ≤ 1 := by
    dsimp [u, y] at huτ
    linarith
  have hdiv_le : 1 + x (t₀ + τ) ≤ 1 / (1 - c * τ) :=
    (le_div_iff₀ h1cτ_pos).mpr hprod_le
  rw [riccatiMajorant_def]
  have hid : 1 / (1 - c * τ) - 1 = c * τ / (1 - c * τ) := by
    field_simp [h1cτ_pos.ne']
    ring
  linarith

end RiccatiMajorant

/-! ### 2. Norm-Ratio Differential Bound -/

section NormRatioBound

/-- Euclidean norm bound on the sampled fitness derivative $\dot{f} = -N(p)(f + e)$ (Eq. (19)):
$\|\dot{f}\|_2 \le \|\Pi\|_2 \eta (\|f\|_2 + \|e\|_2)$ whenever $\|\Pi\|_2 \le \text{normPi}$ and
$\|L(p)\|_2 \le \eta$. -/
theorem norm_fitness_deriv_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Matrix V V ℝ) (p f e df : V → ℝ) {normPi eta : ℝ}
    (hdf : df = -(fitnessOperator G P p *ᵥ (f + e)))
    (hP : spectralNorm P ≤ normPi)
    (hL : spectralNorm (stateLaplacian G p) ≤ eta) :
    ‖WithLp.toLp 2 df‖ ≤ normPi * eta * (‖WithLp.toLp 2 f‖ + ‖WithLp.toLp 2 e‖) := by
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 (f + e)
  have hPi_nn : 0 ≤ normPi := (spectralNorm_nonneg P).trans hP
  have heta_nn : 0 ≤ eta := (spectralNorm_nonneg (stateLaplacian G p)).trans hL
  have hN_le : spectralNorm (fitnessOperator G P p) ≤ normPi * eta := by
    calc
      spectralNorm (fitnessOperator G P p)
          ≤ spectralNorm P * spectralNorm (stateLaplacian G p) :=
            spectralNorm_mul_le P (stateLaplacian G p)
      _ ≤ normPi * eta :=
            mul_le_mul hP hL (spectralNorm_nonneg _) hPi_nn
  have hx_le : ‖x‖ ≤ ‖WithLp.toLp 2 f‖ + ‖WithLp.toLp 2 e‖ := by
    have hx_eq : x = WithLp.toLp 2 f + WithLp.toLp 2 e := rfl
    rw [hx_eq]
    exact norm_add_le _ _
  have hdf_vec : WithLp.toLp 2 df = -(WithLp.toLp 2 (fitnessOperator G P p *ᵥ x.ofLp)) := by
    rw [hdf]
    rfl
  calc
    ‖WithLp.toLp 2 df‖
        = ‖WithLp.toLp 2 (fitnessOperator G P p *ᵥ x.ofLp)‖ := by rw [hdf_vec, norm_neg]
    _ ≤ spectralNorm (fitnessOperator G P p) * ‖x‖ :=
          spectralNorm_mulVec_le (fitnessOperator G P p) x
    _ ≤ (normPi * eta) * (‖WithLp.toLp 2 f‖ + ‖WithLp.toLp 2 e‖) :=
          mul_le_mul hN_le hx_le (norm_nonneg x) (mul_nonneg hPi_nn heta_nn)

/-- Right-hand derivative bound for the norm ratio $r(t) = \|e(t)\| / \|f(t)\|$ (Eq. (19)):
when `f t ≠ 0`, `‖e'‖ ≤ ‖f'‖` (in particular when `e(s) = f_hat - f(s)` so `e' = -f'`), and
`‖f'‖ ≤ c * (‖f t‖ + ‖e t‖)`, the right derivative `dr` of `‖e‖ / ‖f‖` at `t` exists
unconditionally (including at reset instants where `e t = 0`) and satisfies
`dr ≤ c * (1 + ‖e t‖ / ‖f t‖) ^ 2`. -/
theorem hasDerivWithinAt_norm_ratio_le {V : Type*} [Fintype V]
    {f e : ℝ → EuclideanSpace ℝ V} {f' e' : EuclideanSpace ℝ V} {c t : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t) t)
    (he : HasDerivWithinAt e e' (Ici t) t)
    (he'_norm : ‖e'‖ ≤ ‖f'‖)
    (hf'_bound : ‖f'‖ ≤ c * (‖f t‖ + ‖e t‖))
    (hft : f t ≠ 0) :
    ∃ dr : ℝ,
      HasDerivWithinAt (fun u ↦ ‖e u‖ / ‖f u‖) dr (Ici t) t ∧
      dr ≤ c * (1 + ‖e t‖ / ‖f t‖) ^ 2 := by
  have hfnorm_pos : 0 < ‖f t‖ := norm_pos_iff.mpr hft
  have hfd : HasDerivWithinAt (fun u ↦ ‖f u‖) (⟪f t, f'⟫ / ‖f t‖) (Ici t) t := by
    simpa only [ODE.normTangentPos_eq_inner_div_norm hft f'] using ODE.hasDerivWithinAt_norm hf
  have hed : HasDerivWithinAt (fun u ↦ ‖e u‖) (NormedSpace.normTangentPos (e t) e') (Ici t) t :=
    ODE.hasDerivWithinAt_norm he
  let dr : ℝ :=
    (NormedSpace.normTangentPos (e t) e' * ‖f t‖ - ‖e t‖ * (⟪f t, f'⟫ / ‖f t‖)) / ‖f t‖ ^ 2
  refine ⟨dr, hed.div hfd hfnorm_pos.ne', ?_⟩
  have he_quot : NormedSpace.normTangentPos (e t) e' ≤ ‖f'‖ :=
    (NormedSpace.normTangentPos_le_norm (e t) e').trans he'_norm
  have hf_quot : -(⟪f t, f'⟫ / ‖f t‖) ≤ ‖f'‖ := by
    rw [← neg_div, div_le_iff₀ hfnorm_pos, mul_comm]
    linarith [(abs_le.mp (abs_real_inner_le_norm (f t) f')).1]
  have hnum_le :
      NormedSpace.normTangentPos (e t) e' * ‖f t‖ - ‖e t‖ * (⟪f t, f'⟫ / ‖f t‖) ≤
        ‖f'‖ * (‖f t‖ + ‖e t‖) := by
    have h1 : NormedSpace.normTangentPos (e t) e' * ‖f t‖ ≤ ‖f'‖ * ‖f t‖ :=
      mul_le_mul_of_nonneg_right he_quot hfnorm_pos.le
    have h2 : -(‖e t‖ * (⟪f t, f'⟫ / ‖f t‖)) ≤ ‖e t‖ * ‖f'‖ := by
      have : -(‖e t‖ * (⟪f t, f'⟫ / ‖f t‖)) = ‖e t‖ * (-(⟪f t, f'⟫ / ‖f t‖)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hf_quot (norm_nonneg (e t))
    linarith
  have hsum_nn : 0 ≤ ‖f t‖ + ‖e t‖ := add_nonneg hfnorm_pos.le (norm_nonneg (e t))
  calc
    dr ≤ (‖f'‖ * (‖f t‖ + ‖e t‖)) / ‖f t‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ ≤ ((c * (‖f t‖ + ‖e t‖)) * (‖f t‖ + ‖e t‖)) / ‖f t‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf'_bound hsum_nn) (sq_nonneg _)
    _ = c * (1 + ‖e t‖ / ‖f t‖) ^ 2 := by
          field_simp [hfnorm_pos.ne']

end NormRatioBound

/-! ### 3. Theorem 4.3: Centralized Minimum Inter-Event Time and Zeno Exclusion -/

section CentralizedZenoFree

/-- Centralized minimum inter-event time $\tau = \frac{1}{\|\Pi\|\eta + \|\Pi\|\eta\phi}$
from Theorem 4.3 (Eq. (21)). -/
@[expose] noncomputable def centralizedMinInterEventTime (normPi eta phi : ℝ) : ℝ :=
  1 / (normPi * eta + normPi * eta * phi)

/-- Definitional expansion of `centralizedMinInterEventTime`. -/
theorem centralizedMinInterEventTime_def (normPi eta phi : ℝ) :
    centralizedMinInterEventTime normPi eta phi =
      1 / (normPi * eta + normPi * eta * phi) := rfl

/-- Strict positivity of the centralized minimum inter-event time (Theorem 4.3). -/
theorem centralizedMinInterEventTime_pos {normPi eta phi : ℝ}
    (hPi : 0 < normPi) (heta : 0 < eta) (hphi : 0 < phi) :
    0 < centralizedMinInterEventTime normPi eta phi := by
  rw [centralizedMinInterEventTime_def]
  positivity

/-- Theorem 4.3 (Eq. (21)): if the norm ratio `x_next` at the next triggering instant `t_next`
satisfies `x_next ≤ riccatiMajorant (normPi * eta) (t_next - t_k)` and the centralized trigger
violation `phi⁻¹ ≤ x_next` holds (Eq. (18) with `phi = (Real.sqrt γ)⁻¹`), then
`t_next - t_k ≥ centralizedMinInterEventTime normPi eta phi`. -/
theorem centralized_inter_event_time_ge {normPi eta phi t_k t_next x_next : ℝ}
    (hPi : 0 < normPi) (heta : 0 < eta) (hphi : 0 < phi)
    (hsub : normPi * eta * (t_next - t_k) < 1)
    (hriccati : x_next ≤ riccatiMajorant (normPi * eta) (t_next - t_k))
    (htrig : phi⁻¹ ≤ x_next) :
    centralizedMinInterEventTime normPi eta phi ≤ t_next - t_k := by
  set c : ℝ := normPi * eta
  set τ : ℝ := t_next - t_k
  have hc : 0 < c := mul_pos hPi heta
  have h1cτ : 0 < 1 - c * τ := sub_pos.mpr hsub
  have hle_majorant : phi⁻¹ ≤ c * τ / (1 - c * τ) := htrig.trans hriccati
  have hmul1 : phi⁻¹ * (1 - c * τ) ≤ c * τ := (le_div_iff₀ h1cτ).mp hle_majorant
  have hmul2 : 1 - c * τ ≤ c * τ * phi := by
    have h := mul_le_mul_of_nonneg_left hmul1 hphi.le
    have hcancel : phi * (phi⁻¹ * (1 - c * τ)) = 1 - c * τ := by
      rw [← mul_assoc, mul_inv_cancel₀ hphi.ne', one_mul]
    linarith [hcancel]
  have hden_pos : 0 < normPi * eta + normPi * eta * phi := by positivity
  rw [centralizedMinInterEventTime_def, div_le_iff₀ hden_pos]
  dsimp [c, τ] at hmul2
  linarith

/-- Trajectory-level corollary of Theorem 4.3: any continuous norm ratio `x : ℝ → ℝ` with
`x t_k ≤ 0` and right derivative `dx s ≤ normPi * eta * (1 + x (t_k + s)) ^ 2` on
`[0, t_next - t_k)` takes at least `centralizedMinInterEventTime normPi eta phi` to reach
`phi⁻¹ ≤ x t_next`. -/
theorem centralized_inter_event_time_ge_of_trajectory
    {x dx : ℝ → ℝ} {normPi eta phi t_k t_next : ℝ}
    (hPi : 0 < normPi) (heta : 0 < eta) (hphi : 0 < phi) (ht : t_k ≤ t_next)
    (hx : ContinuousOn x (Icc t_k t_next))
    (hxd : ∀ s ∈ Ico (0 : ℝ) (t_next - t_k),
      HasDerivWithinAt (fun u ↦ x (t_k + u)) (dx s) (Ici s) s)
    (hx₀ : x t_k ≤ 0)
    (hle : ∀ s ∈ Ico (0 : ℝ) (t_next - t_k), dx s ≤ normPi * eta * (1 + x (t_k + s)) ^ 2)
    (htrig : phi⁻¹ ≤ x t_next) :
    centralizedMinInterEventTime normPi eta phi ≤ t_next - t_k := by
  rcases lt_or_ge (normPi * eta * (t_next - t_k)) 1 with hsub | hge1
  · have hriccati := riccati_comparison_bound (mul_pos hPi heta) (sub_nonneg.mpr ht) hsub
      (by simpa only [add_sub_cancel] using hx) hxd hx₀ hle
    rw [add_sub_cancel] at hriccati
    exact centralized_inter_event_time_ge hPi heta hphi hsub hriccati htrig
  · have hden_pos : 0 < normPi * eta + normPi * eta * phi := by positivity
    rw [centralizedMinInterEventTime_def, div_le_iff₀ hden_pos]
    have hnonneg : 0 ≤ (normPi * eta * phi) * (t_next - t_k) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ht)
    linarith

private lemma pair_gap_of_succ_gap {t : ℕ → ℝ} {τ : ℝ}
    (ht : Monotone t) (hsucc : ∀ k : ℕ, τ ≤ t (k + 1) - t k) :
    ∀ k₁ k₂ : ℕ, k₁ < k₂ → τ ≤ t k₂ - t k₁ := by
  intro k₁ k₂ hlt
  induction k₂ with
  | zero => omega
  | succ n ih =>
      rcases (Nat.lt_succ_iff.mp hlt).lt_or_eq with hlt' | heq
      · have h1 := ih hlt'
        have h2 : 0 ≤ t (n + 1) - t n := sub_nonneg.mpr (ht (Nat.le_succ n))
        linarith
      · subst heq
        exact hsucc k₁

/-- Zeno exclusion in Theorem 4.3: any monotone sequence of centralized event instants
`t : ℕ → ℝ` whose consecutive intervals are bounded below by
`centralizedMinInterEventTime normPi eta phi > 0` diverges to `+∞`. -/
theorem centralized_zeno_free {normPi eta phi : ℝ}
    (hPi : 0 < normPi) (heta : 0 < eta) (hphi : 0 < phi)
    {t : ℕ → ℝ} (ht : Monotone t)
    (hgap : ∀ k : ℕ, centralizedMinInterEventTime normPi eta phi ≤ t (k + 1) - t k) :
    Tendsto t atTop atTop := by
  have hτ := centralizedMinInterEventTime_pos hPi heta hphi
  exact ODE.tendsto_atTop_of_finite_agent_gap (ι := Unit)
    (τ := fun _ ↦ centralizedMinInterEventTime normPi eta phi) (fun _ ↦ hτ) ht
    (owner := fun _ ↦ ())
    (fun k₁ k₂ hlt _ ↦ pair_gap_of_succ_gap ht hgap k₁ k₂ hlt)

end CentralizedZenoFree

/-! ### 4. Theorem 4.4: Decentralized Minimum Inter-Event Time and Zeno Exclusion -/

section DecentralizedZenoFree

/-- Decentralized event-trigger threshold gain
$\beta_i = \sqrt{\frac{\rho_i a (\lambda_2 - a |\mathcal{N}_i|)}{|\mathcal{N}_i|}}$
from Theorem 4.1 (Eq. (17)) and Theorem 4.4. -/
@[expose] noncomputable def decentralizedBeta (rho_i a lam2 deg_i : ℝ) : ℝ :=
  Real.sqrt (rho_i * a * (lam2 - a * deg_i) / deg_i)

/-- Definitional expansion of `decentralizedBeta`. -/
theorem decentralizedBeta_def (rho_i a lam2 deg_i : ℝ) :
    decentralizedBeta rho_i a lam2 deg_i =
      Real.sqrt (rho_i * a * (lam2 - a * deg_i) / deg_i) := rfl

/-- Strict positivity of `decentralizedBeta` when $\rho_i > 0$, $a > 0$, $|\mathcal{N}_i| > 0$,
and $\lambda_2 - a |\mathcal{N}_i| > 0$. -/
theorem decentralizedBeta_pos {rho_i a lam2 deg_i : ℝ}
    (hrho : 0 < rho_i) (ha : 0 < a) (hdeg : 0 < deg_i) (hlam : a * deg_i < lam2) :
    0 < decentralizedBeta rho_i a lam2 deg_i := by
  rw [decentralizedBeta_def]
  have hsub : 0 < lam2 - a * deg_i := sub_pos.mpr hlam
  exact Real.sqrt_pos.mpr (by positivity)

/-- Decentralized per-agent minimum inter-event time
$\tau^i = \frac{\beta_i}{\|\Pi\|\eta(\beta_i + q_i)}$ from Theorem 4.4. -/
@[expose] noncomputable def decentralizedMinInterEventTime (normPi eta beta_i q_i : ℝ) : ℝ :=
  beta_i / (normPi * eta * (beta_i + q_i))

/-- Definitional expansion of `decentralizedMinInterEventTime`. -/
theorem decentralizedMinInterEventTime_def (normPi eta beta_i q_i : ℝ) :
    decentralizedMinInterEventTime normPi eta beta_i q_i =
      beta_i / (normPi * eta * (beta_i + q_i)) := rfl

/-- Strict positivity of the decentralized per-agent minimum inter-event time (Theorem 4.4). -/
theorem decentralizedMinInterEventTime_pos {normPi eta beta_i q_i : ℝ}
    (hPi : 0 < normPi) (heta : 0 < eta) (hbeta : 0 < beta_i) (hq : 0 < q_i) :
    0 < decentralizedMinInterEventTime normPi eta beta_i q_i := by
  rw [decentralizedMinInterEventTime_def]
  positivity

/-- Theorem 4.4 (Eq. (22)): whenever `normPi * eta * (t_next - t_k) < 1` implies the global
Riccati ratio bound `‖e_next‖ / ‖f_next‖ ≤ riccatiMajorant (normPi * eta) (t_next - t_k)` at the
next event instant `t_next ≥ t_k`, the coordinate bound `‖f_next‖ ≤ q_i * |f_next i|` holds with
`f_next i ≠ 0`, and agent `i` violates the decentralized trigger condition
`beta_i * |f_next i| ≤ |e_next i|`, the inter-sampling interval satisfies
`decentralizedMinInterEventTime normPi eta beta_i q_i ≤ t_next - t_k`. -/
theorem decentralized_inter_event_time_ge {V : Type*} [Fintype V]
    {normPi eta beta_i q_i t_k t_next : ℝ}
    (hPi : 0 < normPi) (heta : 0 < eta) (hbeta : 0 < beta_i) (hq : 0 < q_i)
    (ht : t_k ≤ t_next)
    {e_next f_next : EuclideanSpace ℝ V} (i : V)
    (hriccati : normPi * eta * (t_next - t_k) < 1 →
      ‖e_next‖ / ‖f_next‖ ≤ riccatiMajorant (normPi * eta) (t_next - t_k))
    (hf_coord : ‖f_next‖ ≤ q_i * |f_next i|)
    (hf_ne : f_next i ≠ 0)
    (htrig : beta_i * |f_next i| ≤ |e_next i|) :
    decentralizedMinInterEventTime normPi eta beta_i q_i ≤ t_next - t_k := by
  set c : ℝ := normPi * eta
  set τ : ℝ := t_next - t_k
  have hc : 0 < c := mul_pos hPi heta
  have hden_pos : 0 < normPi * eta * (beta_i + q_i) := by positivity
  rcases lt_or_ge (c * τ) 1 with hsub | hge1
  · have h1cτ : 0 < 1 - c * τ := sub_pos.mpr hsub
    have hfi_pos : 0 < |f_next i| := abs_pos.mpr hf_ne
    have he_coord : |e_next i| ≤ ‖e_next‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le e_next i
    have hfnorm_pos : 0 < ‖f_next‖ := by
      have hle : |f_next i| ≤ ‖f_next‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le f_next i
      exact hfi_pos.trans_le hle
    have hr_nn : 0 ≤ riccatiMajorant c τ :=
      riccatiMajorant_nonneg hc.le (sub_nonneg.mpr ht) hsub
    have hchain :
        beta_i * |f_next i| ≤ (q_i * riccatiMajorant c τ) * |f_next i| := by
      calc
        beta_i * |f_next i| ≤ |e_next i| := htrig
        _ ≤ ‖e_next‖ := he_coord
        _ = (‖e_next‖ / ‖f_next‖) * ‖f_next‖ := (div_mul_cancel₀ _ hfnorm_pos.ne').symm
        _ ≤ riccatiMajorant c τ * (q_i * |f_next i|) :=
              mul_le_mul (hriccati hsub) hf_coord (norm_nonneg _) hr_nn
        _ = (q_i * riccatiMajorant c τ) * |f_next i| := by ring
    have hbeta_le : beta_i ≤ q_i * (c * τ / (1 - c * τ)) := by
      have h := le_of_mul_le_mul_right hchain hfi_pos
      rwa [riccatiMajorant_def] at h
    have hmul : beta_i * (1 - c * τ) ≤ q_i * (c * τ) := by
      have h := (le_div_iff₀ h1cτ).mp (by
        have : beta_i ≤ (q_i * (c * τ)) / (1 - c * τ) := by
          simpa only [mul_div_assoc] using hbeta_le
        exact this)
      exact h
    rw [decentralizedMinInterEventTime_def, div_le_iff₀ hden_pos]
    dsimp [c, τ] at hmul
    linarith
  · rw [decentralizedMinInterEventTime_def, div_le_iff₀ hden_pos]
    dsimp [c, τ] at hge1
    nlinarith

/-- Zeno exclusion across a finite multi-agent network in Theorem 4.4: if `t` is monotone and
every pair of trigger events owned by the same agent `i : V` is separated by at least `τ i > 0`,
then `t k → +∞`. -/
theorem decentralized_zeno_free {V : Type*} [Finite V] {τ : V → ℝ}
    (hτ : ∀ i : V, 0 < τ i) {t : ℕ → ℝ} (ht : Monotone t) {owner : ℕ → V}
    (hgap : ∀ k₁ k₂ : ℕ, k₁ < k₂ → owner k₁ = owner k₂ → τ (owner k₁) ≤ t k₂ - t k₁) :
    Tendsto t atTop atTop :=
  ODE.tendsto_atTop_of_finite_agent_gap hτ ht hgap

/-- Pigeonhole Zeno exclusion in Theorem 4.4: over a finite network `V` where each agent enforces
a positive inter-event time bound `τ i > 0`, no infinite strictly increasing aggregate event
sequence can accumulate inside `[0, T)`. -/
theorem decentralized_not_exists_strictMono_events {V : Type*} [Finite V] {τ : V → ℝ}
    (hτ : ∀ i : V, 0 < τ i) (T : ℝ) :
    ¬ ∃ (t : ℕ → ℝ) (owner : ℕ → V), StrictMono t ∧ (∀ k, t k ∈ Ico 0 T) ∧
      (∀ k₁ k₂ : ℕ, k₁ < k₂ → owner k₁ = owner k₂ → τ (owner k₁) ≤ t k₂ - t k₁) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  rintro ⟨t, owner, ht, ht_mem, hgap⟩
  refine ODE.not_exists_strictMono_events_of_finite_agent_gap
    (τ := fun j ↦ τ (e.symm j)) (fun j ↦ hτ (e.symm j)) T
    ⟨t, fun k ↦ e (owner k), ht, ht_mem, fun k₁ k₂ hlt heq ↦ ?_⟩
  have howner : owner k₁ = owner k₂ := e.injective heq
  simpa using hgap k₁ k₂ hlt howner

/-- Asynchronous-reset witness for Theorem 4.4: resetting only agent `0`'s local gap `e₀ 0 = 0`
on `EuclideanSpace ℝ (Fin 2)` leaves the global error-to-fitness norm ratio `‖e₀‖ / ‖f₀‖`
strictly positive when another agent retains a nonzero gap `e₀ 1 ≠ 0`, so the
zero-initial-condition Riccati comparison bound `‖e‖ / ‖f‖ ≤ riccatiMajorant (‖Π‖η) τ` does not
apply without synchronous global resets. -/
theorem decentralized_async_reset_nonzero_norm_example :
    ∃ (e₀ f₀ : EuclideanSpace ℝ (Fin 2)),
      e₀ 0 = 0 ∧ f₀ ≠ 0 ∧ 0 < ‖e₀‖ / ‖f₀‖ := by
  refine ⟨WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1], rfl, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  · refine div_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr ?_)
    · intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      norm_num at h1
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      norm_num at h0

end DecentralizedZenoFree

/-! ### 5. Section 4.3: 4-Generator Microgrid Economic Dispatch Instantiation -/

section MicrogridDispatch

/-- Quadratic generator cost coefficients $\alpha = [0.096, 0.072, 0.105, 0.082]$ from Table 1. -/
@[expose] def microgridAlpha : Fin 4 → ℝ :=
  ![0.096, 0.072, 0.105, 0.082]

/-- Definitional expansion of `microgridAlpha`. -/
theorem microgridAlpha_def :
    microgridAlpha = ![0.096, 0.072, 0.105, 0.082] := rfl

/-- Linear generator cost coefficients $\beta = [1.22, 3.41, 2.53, 4.02]$ from Table 1. -/
@[expose] def microgridBeta : Fin 4 → ℝ :=
  ![1.22, 3.41, 2.53, 4.02]

/-- Definitional expansion of `microgridBeta`. -/
theorem microgridBeta_def :
    microgridBeta = ![1.22, 3.41, 2.53, 4.02] := rfl

/-- Constant generator cost coefficients $\gamma = [51, 31, 72, 48]$ from Table 1. -/
@[expose] def microgridGamma : Fin 4 → ℝ :=
  ![51, 31, 72, 48]

/-- Definitional expansion of `microgridGamma`. -/
theorem microgridGamma_def :
    microgridGamma = ![51, 31, 72, 48] := rfl

/-- Total microgrid load demand $P_D = 50 + 50 + 20 + 20 = 140\text{ kW}$ (Section 4.3). -/
@[expose] def microgridTotalDemand : ℝ := 140

/-- Definitional expansion of `microgridTotalDemand`. -/
theorem microgridTotalDemand_def : microgridTotalDemand = 140 := rfl

/-- Total operational cost $\sum_{i=1}^4 C_i(P_i) = \sum_{i=1}^4 (\alpha_i P_i^2 + \beta_i P_i +
\gamma_i)$ of the 4-DG microgrid (Eqs. (23)–(24)). -/
@[expose] def microgridCost (P : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (microgridAlpha i * P i ^ 2 + microgridBeta i * P i + microgridGamma i)

/-- Definitional expansion of `microgridCost`. -/
theorem microgridCost_def (P : Fin 4 → ℝ) :
    microgridCost P =
      ∑ i : Fin 4, (microgridAlpha i * P i ^ 2 + microgridBeta i * P i + microgridGamma i) := rfl

/-- Equivalence of cost minimization (Eq. (24)) and separable concave utility maximization:
$-C(P) = U(P)$ with $\pi_i = 2\alpha_i$, $b_i = -\beta_i$, and $c_i = -\gamma_i$. -/
theorem neg_microgridCost_eq_separableUtility (P : Fin 4 → ℝ) :
    -microgridCost P =
      separableUtility (fun i ↦ 2 * microgridAlpha i) (fun i ↦ -microgridBeta i)
        (fun i ↦ -microgridGamma i) P := by
  simp only [microgridCost_def, separableUtility_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact rational KKT optimal active-power dispatch vector $P^*$ solving the equal incremental
cost condition $f_i(P^*) = -2\alpha_i P^*_i - \beta_i = -\frac{8538139}{951050}$ subject to
$\sum_{i=1}^4 P^*_i = 140$. -/
@[expose] noncomputable def microgridOptimalDispatch : Fin 4 → ℝ :=
  ![6148215 / 152168, 17650195 / 456504, 1751995 / 57063, 574990 / 19021]

/-- Definitional expansion of `microgridOptimalDispatch`. -/
theorem microgridOptimalDispatch_def :
    microgridOptimalDispatch =
      ![6148215 / 152168, 17650195 / 456504, 1751995 / 57063, 574990 / 19021] := rfl

/-- Every generator dispatch component of `microgridOptimalDispatch` is strictly positive. -/
theorem microgridOptimalDispatch_pos (i : Fin 4) : 0 < microgridOptimalDispatch i := by
  fin_cases i <;> simp [microgridOptimalDispatch_def]

/-- `microgridOptimalDispatch` satisfies the demand-supply balance
$\sum_{i=1}^4 P^*_i = 140$ (Eq. (24)). -/
theorem sum_microgridOptimalDispatch :
    ∑ i : Fin 4, microgridOptimalDispatch i = microgridTotalDemand := by
  simp [Fin.sum_univ_four, microgridOptimalDispatch_def, microgridTotalDemand_def]
  norm_num

/-- `microgridOptimalDispatch` belongs to the microgrid demand-supply simplex
$\Delta(140)$. -/
theorem microgridOptimalDispatch_mem_simplex :
    microgridOptimalDispatch ∈ populationSimplex (Fin 4) microgridTotalDemand :=
  ⟨fun i ↦ (microgridOptimalDispatch_pos i).le, sum_microgridOptimalDispatch⟩

/-- Equal marginal fitness (incremental operational cost consensus) at `microgridOptimalDispatch`:
$f_i(P^*) = f_j(P^*)$ for all $i, j \in \{1, 2, 3, 4\}$. -/
theorem microgridOptimalDispatch_equal_fitness (i j : Fin 4) :
    quadraticFitness (Matrix.diagonal (fun k ↦ 2 * microgridAlpha k))
        (fun k ↦ -microgridBeta k) microgridOptimalDispatch i =
      quadraticFitness (Matrix.diagonal (fun k ↦ 2 * microgridAlpha k))
        (fun k ↦ -microgridBeta k) microgridOptimalDispatch j := by
  fin_cases i <;> fin_cases j <;>
    simp [quadraticFitness_apply, mulVec_diagonal, microgridAlpha_def, microgridBeta_def,
      microgridOptimalDispatch_def] <;> norm_num

/-- Global optimality of `microgridOptimalDispatch` for the 4-DG microgrid economic dispatch
problem (Eq. (24)): `microgridCost microgridOptimalDispatch ≤ microgridCost P` for every
feasible dispatch `P ∈ populationSimplex (Fin 4) 140`. -/
theorem microgrid_optimal_dispatch_isMinOn {P : Fin 4 → ℝ}
    (hP : P ∈ populationSimplex (Fin 4) microgridTotalDemand) :
    microgridCost microgridOptimalDispatch ≤ microgridCost P := by
  have hpos : ∀ i : Fin 4, 0 < 2 * microgridAlpha i := fun i ↦ by
    fin_cases i <;> simp [microgridAlpha_def] <;> norm_num
  have hPD : (Matrix.diagonal (fun k ↦ 2 * microgridAlpha k)).PosDef :=
    posDef_diagonal_of_pos hpos
  have hmax : IsMaxOn
      (quadraticPotential (Matrix.diagonal (fun k ↦ 2 * microgridAlpha k))
        (fun k ↦ -microgridBeta k) (∑ k : Fin 4, -microgridGamma k))
      (populationSimplex (Fin 4) microgridTotalDemand) microgridOptimalDispatch :=
    isMaxOn_quadraticPotential_of_equal_fitness hPD _ _ _
      microgridOptimalDispatch_mem_simplex microgridOptimalDispatch_equal_fitness
  have hle :
      quadraticPotential (Matrix.diagonal (fun k ↦ 2 * microgridAlpha k))
        (fun k ↦ -microgridBeta k) (∑ k : Fin 4, -microgridGamma k) P ≤
      quadraticPotential (Matrix.diagonal (fun k ↦ 2 * microgridAlpha k))
        (fun k ↦ -microgridBeta k) (∑ k : Fin 4, -microgridGamma k)
        microgridOptimalDispatch :=
    hmax hP
  rw [← separableUtility_eq_quadraticPotential, ← separableUtility_eq_quadraticPotential,
    ← neg_microgridCost_eq_separableUtility, ← neg_microgridCost_eq_separableUtility] at hle
  linarith

end MicrogridDispatch

end Papers.arxiv_1807_08679

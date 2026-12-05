module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Analyzing stability of a
   delay differential equation involving two delays", arXiv:1806.07958 (v1),
   https://arxiv.org/abs/1806.07958, DOI: https://doi.org/10.1007/s12043-019-1783-6. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_07958.StabilityAnalysis
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Illustrative Examples: Fractional Ucar and Ikeda Systems

Formalizes Section 5 of Sachin Bhalekar, *Analyzing stability of a delay differential equation
involving two delays* (`arXiv:1806.07958v1`, *Pramana - J. Phys.* 93, 24, 2019).

## Main declarations

- `Papers.arxiv_1806_07958.ucarRHS` and `Papers.arxiv_1806_07958.IsUcarTwoDelaySol`:
  fractional-order Ucar system $D^\alpha x(t) = \delta x(t-\tau_1) - \epsilon [x(t-\tau_2)]^3$
  (Example 5.1, Eq. (19)).
- `Papers.arxiv_1806_07958.ucar_isEquilibrium_iff`: classification of the three equilibria
  $0$ and $\pm\sqrt{\delta/\epsilon}$, plus zero-delay instability at $0$ and stability at
  $\pm\sqrt{\delta/\epsilon}$.
- `Papers.arxiv_1806_07958.ucarCriticalTau1` and `Papers.arxiv_1806_07958.ucarCriticalTau2`:
  critical delay curves (Eqs. (21)–(22)) for $\delta = 1$.
- `Papers.arxiv_1806_07958.ucar_sharp_stability_case1` and
  `Papers.arxiv_1806_07958.ucar_sharp_stability_case2`: certified local asymptotic stability
  theorems for the integer-order ($\alpha = 1$) Ucar system (Theorem 5.1), paired with
  `Papers.arxiv_1806_07958.ucar_thm3_case1_boundary_counterexample` and
  `Papers.arxiv_1806_07958.ucar_thm3_case2_boundary_counterexample` showing that both rounded
  upper bounds admit purely imaginary characteristic roots.
- `Papers.arxiv_1806_07958.ikedaRHS` and `Papers.arxiv_1806_07958.IsIkedaTwoDelaySol`:
  fractional-order two-delay Ikeda system
  $D^\alpha x(t) = -3 x(t-\tau_1) + 24 \sin(x(t-\tau_2))$ (Example 5.2, Eq. (23)).
- `Papers.arxiv_1806_07958.ikeda_existsUnique_equilibria`: exact existence and uniqueness of
  the seven equilibria $x_0 = 0$, $x_{1,2} \approx \pm 2.7859$, $x_{3,4} \approx \pm 7.49775$,
  $x_{5,6} \approx \pm 7.95732$, together with their zero-delay stability classification.

## Source correspondence

- Section 5, Example 5.1 (Eqs. (19)–(22)), Theorem 5.1, and Example 5.2 (Eqs. (23)–(25)) of
  `arXiv:1806.07958v1`.

## Formalization notes

- In Theorem 5.1, the paper quotes rounded numerical upper bounds $0.366667/\delta$ (whereas
  $\min_{w \in [2,4]} \tau_2(w) \approx 0.36620606/\delta$ is attained near $w \approx 3.75007$,
  with certified safe lower bound $0.366155/\delta$) and $0.43521/\delta$ (whereas
  $\tau_2(2\sqrt{2}) = \arccos(1/3)/(2\sqrt{2}\delta) \approx 0.43520987568/\delta$). Because both
  intervals are half-open on the right, purely imaginary roots ($\mathrm{Re}(\lambda) = 0$) appear
  inside the stated endpoints; see `ucar_thm3_case1_boundary_counterexample`,
  `ucar_thm3_case2_boundary_counterexample`, and `README.md`.
-/

public section

namespace Papers.arxiv_1806_07958

open MeasureTheory Set

/-! ### Elementary polynomial and concavity bounds for trigonometric functions -/

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hf0 : 0 ≤ f 0) (hd : ∀ t > 0, HasDerivAt f (f' t) t) (hge : ∀ t > 0, 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf
      (fun t ht ↦ (hd t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t ht).deriv]; exact hge t ht)
  exact le_trans hf0 (hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx)

private lemma nonpos_of_hasDerivAt_nonpos_Ici {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hf0 : f 0 ≤ 0) (hd : ∀ t > 0, HasDerivAt f (f' t) t) (hle : ∀ t > 0, f' t ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) : f x ≤ 0 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
    hf.neg (by linarith) (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ by linarith [hle t ht]) hx
  linarith

private lemma cos_ge_taylor2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t ↦ -Real.sin t + t) (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
    (fun t ht ↦ by linarith [Real.sin_le (le_of_lt ht)]) hx
  linarith

private lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
    (fun t ht ↦ by linarith [cos_ge_taylor2 (le_of_lt ht)]) hx
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonpos_of_hasDerivAt_nonpos_Ici
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24))
    (f' := fun t ↦ -Real.sin t + (t - t ^ 3 / 6)) (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_cos t).sub (((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24))).congr_deriv
      (by ring))
    (fun t ht ↦ by linarith [sin_ge_taylor3 (le_of_lt ht)]) hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonpos_of_hasDerivAt_nonpos_Ici
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)) (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_sin t).sub (((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv
      (by ring))
    (fun t ht ↦ by linarith [cos_le_taylor4 (le_of_lt ht)]) hx
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ -Real.sin t + (t - t ^ 3 / 6 + t ^ 5 / 120)) (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring))
    (fun t ht ↦ by linarith [sin_le_taylor5 (le_of_lt ht)]) hx
  linarith

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring))
    (fun t ht ↦ by linarith [cos_ge_taylor6 (le_of_lt ht)]) hx
  linarith

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonpos_of_hasDerivAt_nonpos_Ici
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320))
    (f' := fun t ↦ -Real.sin t + (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_cos t).sub (((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320))).congr_deriv
      (by ring))
    (fun t ht ↦ by linarith [sin_ge_taylor7 (le_of_lt ht)]) hx
  linarith

private lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonpos_of_hasDerivAt_nonpos_Ici
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320))
    (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_sin t).sub (((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040)).add
      ((hasDerivAt_pow 9 t).div_const 362880))).congr_deriv (by ring))
    (fun t ht ↦ by linarith [cos_le_taylor8 (le_of_lt ht)]) hx
  linarith

private lemma cos_ge_taylor10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t ↦ Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t ↦ -Real.sin t +
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880))
    (by fun_prop) (by simp)
    (fun t _ ↦ ((Real.hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320)).sub
      ((hasDerivAt_pow 10 t).div_const 3628800))).congr_deriv (by ring))
    (fun t ht ↦ by linarith [sin_le_taylor9 (le_of_lt ht)]) hx
  linarith

private lemma cos_ge_of_le_bounds (b lb : ℝ) {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hb_pi : b ≤ Real.pi) (hlb : lb ≤ 1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720) :
    lb ≤ Real.cos x := by
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hx hb_pi hxb
  have h2 := cos_ge_taylor6 (le_trans hx hxb)
  linarith

private lemma cos_ge_of_le_bounds2 (b lb : ℝ) {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hb_pi : b ≤ Real.pi) (hlb : lb ≤ 1 - b ^ 2 / 2) :
    lb ≤ Real.cos x := by
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hx hb_pi hxb
  have h2 := cos_ge_taylor2 (le_trans hx hxb)
  linarith

private lemma sin_ge_of_ge_bounds (a lb : ℝ) {x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hx_pi2 : x ≤ Real.pi / 2)
    (hlb : lb ≤ a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040) :
    lb ≤ Real.sin x := by
  have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx_pi2 hax
  have h2 := sin_ge_taylor7 ha
  linarith

/-- Tangent-line upper bound $\sin t \le \sin t_0 + \cos t_0 (t - t_0)$ for $t_0, t \in [0, \pi]$
(concavity of $\sin$ on $[0, \pi]$). -/
private lemma sin_le_tangent {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi) (ht : t ∈ Icc 0 Real.pi) :
    Real.sin t ≤ Real.sin t₀ + Real.cos t₀ * (t - t₀) := by
  let g : ℝ → ℝ := fun s ↦ Real.sin s - (Real.sin t₀ + Real.cos t₀ * (s - t₀))
  have hg_cont : ContinuousOn g (Icc 0 Real.pi) := by unfold g; fun_prop
  have hg_deriv : ∀ s ∈ Ioo 0 Real.pi,
      HasDerivAt g (Real.cos s - Real.cos t₀) s := by
    intro s _
    exact ((Real.hasDerivAt_sin s).sub
      ((hasDerivAt_const s (Real.sin t₀)).add
        ((hasDerivAt_const s (Real.cos t₀)).mul
          ((hasDerivAt_id s).sub (hasDerivAt_const s t₀))))).congr_deriv (by ring)
  rcases le_total t₀ t with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope g (fun s ↦ Real.cos s - Real.cos t₀) hlt
          (hg_cont.mono (Icc_subset_Icc ht₀.1 ht.2))
          (fun s hs ↦ hg_deriv s ⟨lt_of_le_of_lt ht₀.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      have hg0 : g t₀ = 0 := by simp [g]
      rw [hg0, sub_zero] at hslope
      have hcos_le : Real.cos ξ ≤ Real.cos t₀ :=
        Real.cos_le_cos_of_nonneg_of_le_pi ht₀.1 (le_trans (le_of_lt hξ.2) ht.2) (le_of_lt hξ.1)
      have hgt_nonpos : g t ≤ 0 := by
        have h1 : g t = (Real.cos ξ - Real.cos t₀) * (t - t₀) := by
          rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))] at hslope
          linarith
        rw [h1]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcos_le) (sub_nonneg.mpr hle)
      dsimp [g] at hgt_nonpos
      linarith
  · rcases eq_or_lt_of_le hge with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope g (fun s ↦ Real.cos s - Real.cos t₀) hlt
          (hg_cont.mono (Icc_subset_Icc ht.1 ht₀.2))
          (fun s hs ↦ hg_deriv s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 ht₀.2⟩)
      have hg0 : g t₀ = 0 := by simp [g]
      rw [hg0, zero_sub] at hslope
      have hcos_ge : Real.cos t₀ ≤ Real.cos ξ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_trans ht.1 (le_of_lt hξ.1)) ht₀.2 (le_of_lt hξ.2)
      have hgt_nonpos : g t ≤ 0 := by
        have h1 : -g t = (Real.cos ξ - Real.cos t₀) * (t₀ - t) := by
          rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))] at hslope
          linarith
        have hprod : 0 ≤ (Real.cos ξ - Real.cos t₀) * (t₀ - t) :=
          mul_nonneg (sub_nonneg.mpr hcos_ge) (sub_nonneg.mpr hge)
        linarith
      dsimp [g] at hgt_nonpos
      linarith

/-! ### Example 5.1: Fractional-order Ucar system (Eq. (19)) -/

/-- Right-hand side $g(u_1, u_2) = \delta u_1 - \epsilon u_2^3$ of the fractional-order
two-delay Ucar system (Eq. (19)). -/
@[expose] def ucarRHS (δ ε u₁ u₂ : ℝ) : ℝ :=
  δ * u₁ - ε * u₂ ^ 3

/-- Solution predicate for the fractional-order Ucar system
$D^\alpha x(t) = \delta x(t - \tau_1) - \epsilon [x(t - \tau_2)]^3$ (Eq. (19)). -/
def IsUcarTwoDelaySol (α δ ε τ₁ τ₂ : ℝ) (x : ℝ → ℝ) : Prop :=
  IsTwoDelayGDDESol α (ucarRHS δ ε) τ₁ τ₂ x

/-- The Ucar system (Eq. (19)) with $\delta > 0, \epsilon > 0$ has exactly three
equilibrium points: $0$ and $\pm\sqrt{\delta / \epsilon}$. -/
theorem ucar_isEquilibrium_iff {δ ε x : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    IsEquilibrium (ucarRHS δ ε) x ↔
      x = 0 ∨ x = Real.sqrt (δ / ε) ∨ x = -Real.sqrt (δ / ε) := by
  rw [isEquilibrium_iff]
  unfold ucarRHS
  constructor
  · intro h
    have hfac : x * (δ - ε * x ^ 2) = 0 := by
      linarith [show x * (δ - ε * x ^ 2) = δ * x - ε * x ^ 3 by ring]
    rcases mul_eq_zero.mp hfac with rfl | h2
    · exact Or.inl rfl
    · right
      have hsq : x ^ 2 = δ / ε := by
        rw [eq_div_iff (ne_of_gt hε)]
        linarith
      have habs : |x| = Real.sqrt (δ / ε) := by
        rw [← Real.sqrt_sq_eq_abs, hsq]
      rcases abs_cases x with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · left; linarith
      · right; linarith
  · rintro (rfl | rfl | rfl)
    · ring
    · have hsq : Real.sqrt (δ / ε) ^ 2 = δ / ε := Real.sq_sqrt (by positivity)
      calc δ * Real.sqrt (δ / ε) - ε * Real.sqrt (δ / ε) ^ 3
          = Real.sqrt (δ / ε) * (δ - ε * Real.sqrt (δ / ε) ^ 2) := by ring
        _ = Real.sqrt (δ / ε) * (δ - ε * (δ / ε)) := by rw [hsq]
        _ = 0 := by field_simp [ne_of_gt hε]; ring
    · have hsq : Real.sqrt (δ / ε) ^ 2 = δ / ε := Real.sq_sqrt (by positivity)
      calc δ * (-Real.sqrt (δ / ε)) - ε * (-Real.sqrt (δ / ε)) ^ 3
          = -Real.sqrt (δ / ε) * (δ - ε * Real.sqrt (δ / ε) ^ 2) := by ring
        _ = -Real.sqrt (δ / ε) * (δ - ε * (δ / ε)) := by rw [hsq]
        _ = 0 := by field_simp [ne_of_gt hε]; ring

/-- Linearization coefficient $a = \partial_1 g(x^*, x^*) = \delta$ of the Ucar system. -/
@[expose] def ucarLinearA (δ : ℝ) : ℝ := δ

/-- Linearization coefficient $b = \partial_2 g(x^*, x^*) = -3 \epsilon (x^*)^2$ of the Ucar
system. -/
@[expose] def ucarLinearB (_δ ε xStar : ℝ) : ℝ := -3 * ε * xStar ^ 2

theorem ucarLinearB_pos_eq {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ucarLinearB δ ε (Real.sqrt (δ / ε)) = -3 * δ := by
  unfold ucarLinearB
  rw [Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hε]

theorem ucarLinearB_neg_eq {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ucarLinearB δ ε (-Real.sqrt (δ / ε)) = -3 * δ := by
  unfold ucarLinearB
  rw [neg_sq, Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hε]

/-- At $\tau_1 = \tau_2 = 0$, the origin $x^* = 0$ of the Ucar system is unstable for every
$\alpha \in (0, 1]$ and $\delta > 0$. -/
theorem ucar_zero_delay_origin_unstable {α δ ε : ℝ} (hα0 : 0 < α) (hδ : 0 < δ) :
    ¬ IsAsymptoticallyStableSpectrum α (ucarLinearA δ) (ucarLinearB δ ε 0) 0 0 := by
  refine zero_delay_not_asymptotically_stable_of_nonneg hα0 ?_
  unfold ucarLinearA ucarLinearB
  linarith

/-- At $\tau_1 = \tau_2 = 0$, the nonzero equilibria $x^* = \pm\sqrt{\delta/\epsilon}$ of the
Ucar system are asymptotically stable for every $\alpha \in (0, 1]$ and $\delta, \epsilon > 0$. -/
theorem ucar_zero_delay_nonzero_stable {α δ ε xStar : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hx : xStar = Real.sqrt (δ / ε) ∨ xStar = -Real.sqrt (δ / ε)) :
    IsAsymptoticallyStableSpectrum α (ucarLinearA δ) (ucarLinearB δ ε xStar) 0 0 := by
  refine zero_delay_asymptotically_stable hα0 hα1 ?_
  rcases hx with rfl | rfl
  · rw [ucarLinearB_pos_eq hδ hε]; unfold ucarLinearA; linarith
  · rw [ucarLinearB_neg_eq hδ hε]; unfold ucarLinearA; linarith

/-- Characteristic root equivalence of the Ucar system at $x^* = \pm\sqrt{\delta/\epsilon}$:
$\lambda^\alpha = \delta e^{-\lambda\tau_1} - 3\delta e^{-\lambda\tau_2}$ (independent of
$\epsilon > 0$). -/
theorem ucar_isCharRoot_iff {α δ ε xStar τ₁ τ₂ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hx : xStar = Real.sqrt (δ / ε) ∨ xStar = -Real.sqrt (δ / ε)) {lam : ℂ} :
    IsCharRoot α (ucarLinearA δ) (ucarLinearB δ ε xStar) τ₁ τ₂ lam ↔
      lam ^ (α : ℂ) = (δ : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) -
        3 * (δ : ℂ) * Complex.exp (-lam * (τ₂ : ℂ)) := by
  have hb : ucarLinearB δ ε xStar = -3 * δ := by
    rcases hx with rfl | rfl
    · exact ucarLinearB_pos_eq hδ hε
    · exact ucarLinearB_neg_eq hδ hε
  rw [isCharRoot_iff, hb]
  unfold ucarLinearA
  push_cast
  ring_nf

/-- Parametric critical delay $\tau_1(v)$ (Eq. (21)) of the Ucar system at $\delta = 1$. -/
noncomputable def ucarCriticalTau1 (α v : ℝ) : ℝ :=
  (1 / v) * (-α * Real.pi / 2 + Real.arccos ((v ^ (2 * α) - 8) / (2 * v ^ α)))

/-- Parametric critical delay $\tau_2(v)$ (Eq. (22)) of the Ucar system at $\delta = 1$. -/
noncomputable def ucarCriticalTau2 (α v : ℝ) : ℝ :=
  (1 / v) * (-α * Real.pi / 2 + Real.arccos ((v ^ (2 * α) + 8) / (-6 * v ^ α)))

theorem ucarCriticalTau1_eq_criticalTau1 {α v : ℝ} (hv : 0 < v)
    (hlo : -1 ≤ (v ^ (2 * α) - 8) / (2 * v ^ α))
    (hhi : (v ^ (2 * α) - 8) / (2 * v ^ α) ≤ 1) :
    ucarCriticalTau1 α v = criticalTau1 α 1 (-3) v := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hvα_ne : v ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv α)
  have hang : α * Real.pi / 2 + v * ucarCriticalTau1 α v =
      Real.arccos ((v ^ (2 * α) - 8) / (2 * v ^ α)) := by
    unfold ucarCriticalTau1
    field_simp [hv_ne]
    ring
  refine eq_criticalTau1_of_elim hv (by norm_num)
    (by rw [hang]; exact Real.arccos_nonneg _)
    (by rw [hang]; exact Real.arccos_le_pi _) ?_
  rw [hang, Real.cos_arccos hlo hhi]
  field_simp [hvα_ne]
  ring

theorem ucarCriticalTau2_eq_criticalTau2 {α v : ℝ} (hv : 0 < v)
    (hlo : -1 ≤ (v ^ (2 * α) + 8) / (-6 * v ^ α))
    (hhi : (v ^ (2 * α) + 8) / (-6 * v ^ α) ≤ 1) :
    ucarCriticalTau2 α v = criticalTau2 α 1 (-3) v := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hvα_ne : v ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv α)
  have hang : α * Real.pi / 2 + v * ucarCriticalTau2 α v =
      Real.arccos ((v ^ (2 * α) + 8) / (-6 * v ^ α)) := by
    unfold ucarCriticalTau2
    field_simp [hv_ne]
    ring
  refine eq_criticalTau2_of_elim hv (by norm_num)
    (by rw [hang]; exact Real.arccos_nonneg _)
    (by rw [hang]; exact Real.arccos_le_pi _) ?_
  rw [hang, Real.cos_arccos hlo hhi]
  field_simp [hvα_ne]
  ring

/-- For $w = v^\alpha > 0$, both arccos arguments in Eqs. (21) and (22) lie in
$[-1, 1]$ if and only if $w \in [2, 4]$. -/
theorem ucar_critical_domain_iff {w : ℝ} (hw : 0 < w) :
    ((w ^ 2 - 8) / (2 * w) ∈ Icc (-1) 1 ∧ (w ^ 2 + 8) / (-6 * w) ∈ Icc (-1) 1) ↔
      w ∈ Icc 2 4 := by
  rw [mem_Icc, mem_Icc, mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
    div_le_iff_of_neg (by linarith), le_div_iff_of_neg (by linarith)]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (w - 2)]
    · nlinarith [sq_nonneg (w - 4)]
  · rintro ⟨hw2, hw4⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-! ### Theorem 5.1: Counterexamples to Rounded Bounds and Sharp Stability -/

/-- Counterexample to the rounded upper bound $0.366667/\delta$ in Theorem 5.1, case (i):
for every $\delta > 0, \epsilon > 0$, at $\tau_2 = \frac{4}{15\delta}\arcsin(353/360) \in
[0, 0.366667/\delta)$ there exists $\tau_1 > 0$ admitting the purely imaginary characteristic
root $\lambda = i \cdot \frac{15}{4}\delta$ ($\mathrm{Re}(\lambda) = 0$) at
$x^* = \pm\sqrt{\delta/\epsilon}$. -/
theorem ucar_thm3_case1_boundary_counterexample {δ ε xStar : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hx : xStar = Real.sqrt (δ / ε) ∨ xStar = -Real.sqrt (δ / ε)) :
    let τ₂ : ℝ := (4 / 15 : ℝ) * Real.arcsin (353 / 360) / δ
    let lam : ℂ := Complex.I * ((15 / 4 * δ : ℝ) : ℂ)
    τ₂ ∈ Ico 0 (0.366667 / δ) ∧
      ∃ τ₁ > 0, IsCharRoot 1 (ucarLinearA δ) (ucarLinearB δ ε xStar) τ₁ τ₂ lam ∧
        lam.re = 0 := by
  dsimp only
  have hτ₂_mem : (4 / 15 : ℝ) * Real.arcsin (353 / 360) / δ ∈ Ico 0 (0.366667 / δ) := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (Real.arcsin_nonneg.2 (by norm_num))) hδ.le,
      ?_⟩
    have hu_nn : 0 ≤ Real.pi / 2 - 1.375 := by linarith [Real.pi_gt_three]
    have hu_ub : Real.pi / 2 - 1.375 ≤ 0.1958 := by linarith [Real.pi_lt_d4]
    have hcos_lb : (353 / 360 : ℝ) < Real.cos (Real.pi / 2 - 1.375) :=
      lt_of_lt_of_le (by norm_num)
        (cos_ge_of_le_bounds2 0.1958 (353 / 360 + 1 / 10000) hu_nn hu_ub
          (by linarith [Real.pi_gt_three]) (by norm_num))
    have harcsin_lt : Real.arcsin (353 / 360) < 1.375 :=
      (Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).2
        (by rwa [← Real.cos_pi_div_two_sub])
    rw [div_lt_div_iff_of_pos_right hδ]
    linarith
  have helim : (15 / 4 * δ : ℝ) ^ (2 * (1 : ℝ)) + (-3 * δ : ℝ) ^ 2 -
      2 * (-3 * δ : ℝ) * (15 / 4 * δ : ℝ) ^ (1 : ℝ) *
        Real.cos (1 * Real.pi / 2 +
          (15 / 4 * δ) * ((4 / 15 : ℝ) * Real.arcsin (353 / 360) / δ)) =
      δ ^ 2 := by
    have hmul : (15 / 4 * δ) * ((4 / 15 : ℝ) * Real.arcsin (353 / 360) / δ) =
        Real.arcsin (353 / 360) := by field_simp [hδ.ne']
    rw [hmul, show 1 * Real.pi / 2 + Real.arcsin (353 / 360) =
      Real.arcsin (353 / 360) + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_arcsin (by norm_num) (by norm_num), mul_one, Real.rpow_two, Real.rpow_one]
    ring
  obtain ⟨τ₁, hτ₁_pos, hroot'⟩ := exists_pos_delay_charRoot_of_elim (α := 1) (a := -3 * δ)
    (b := δ) (τ₁ := (4 / 15 : ℝ) * Real.arcsin (353 / 360) / δ) (v := 15 / 4 * δ)
    (by positivity) hδ.ne' helim
  have hb : ucarLinearB δ ε xStar = -3 * δ :=
    hx.elim (fun h ↦ h ▸ ucarLinearB_pos_eq hδ hε)
      (fun h ↦ h ▸ ucarLinearB_neg_eq hδ hε)
  refine ⟨hτ₂_mem, τ₁, hτ₁_pos, ?_, by simp⟩
  rw [isCharRoot_iff] at hroot' ⊢; unfold ucarLinearA; rw [hb]
  convert hroot' using 1; push_cast; ring

/-- Counterexample to the rounded upper bound $0.43521/\delta$ in Theorem 5.1, case (ii):
for every $\delta > 0, \epsilon > 0$, the delay pair $\tau_1 = 0$ and
$\tau_2 = \arccos(1/3)/(2\sqrt{2}\delta)$ lies inside $[0, 0.0697127/\delta) \times
[0.366667/\delta, 0.43521/\delta)$, yet $\lambda = i \cdot 2\sqrt{2}\delta$ is a purely
imaginary characteristic root ($\mathrm{Re}(\lambda) = 0$) at $x^* = \pm\sqrt{\delta/\epsilon}$. -/
theorem ucar_thm3_case2_boundary_counterexample {δ ε xStar : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hx : xStar = Real.sqrt (δ / ε) ∨ xStar = -Real.sqrt (δ / ε)) :
    let τ₁ : ℝ := 0
    let τ₂ : ℝ := Real.arccos (1 / 3) / (2 * Real.sqrt 2 * δ)
    let lam : ℂ := Complex.I * (2 * Real.sqrt 2 * δ)
    τ₂ ∈ Ico (0.366667 / δ) (0.43521 / δ) ∧
      τ₁ ∈ Ico 0 (0.0697127 / δ) ∧
      IsCharRoot 1 (ucarLinearA δ) (ucarLinearB δ ε xStar) τ₁ τ₂ lam ∧
      lam.re = 0 := by
  dsimp only
  have hsqrt8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 8 := by norm_num
  have hsqrt_gt : (2.828427 : ℝ) < 2 * Real.sqrt 2 := by
    nlinarith only [hsqrt8, Real.sqrt_nonneg 2]
  have hsqrt_lt : 2 * Real.sqrt 2 < (2.828428 : ℝ) := by
    nlinarith only [hsqrt8, Real.sqrt_nonneg 2]
  have hphi_gt : (0.3398368 : ℝ) < Real.arcsin (1 / 3) := by
    have hs9 := sin_le_taylor9 (x := (0.3398368 : ℝ)) (by norm_num)
    have hnum : (0.3398368 : ℝ) - (0.3398368 : ℝ) ^ 3 / 6 +
        (0.3398368 : ℝ) ^ 5 / 120 - (0.3398368 : ℝ) ^ 7 / 5040 +
        (0.3398368 : ℝ) ^ 9 / 362880 < (1 : ℝ) / 3 := by norm_num
    have hlt13 : Real.sin (0.3398368 : ℝ) < (1 : ℝ) / 3 := lt_of_le_of_lt hs9 hnum
    have h1 : Real.arcsin (Real.sin 0.3398368) = 0.3398368 :=
      Real.arcsin_sin (by linarith [Real.pi_gt_d6]) (by linarith [Real.pi_gt_d6])
    rw [← h1]
    exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hlt13 (by norm_num)
  have hphi_lt : Real.arcsin (1 / 3) < (0.339837 : ℝ) := by
    have hs7 := sin_ge_taylor7 (x := (0.339837 : ℝ)) (by norm_num)
    have hnum : (1 : ℝ) / 3 < (0.339837 : ℝ) - (0.339837 : ℝ) ^ 3 / 6 +
        (0.339837 : ℝ) ^ 5 / 120 - (0.339837 : ℝ) ^ 7 / 5040 := by norm_num
    have hgt13 : (1 : ℝ) / 3 < Real.sin (0.339837 : ℝ) := lt_of_lt_of_le hnum hs7
    have h1 : Real.arcsin (Real.sin 0.339837) = 0.339837 :=
      Real.arcsin_sin (by linarith [Real.pi_gt_d6]) (by linarith [Real.pi_gt_d6])
    rw [← h1]
    exact Real.arcsin_lt_arcsin (by norm_num) hgt13 (Real.sin_le_one _)
  have harccos_eq : Real.arccos (1 / 3) = Real.pi / 2 - Real.arcsin (1 / 3) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have harccos_gt : (1.230959 : ℝ) < Real.arccos (1 / 3) := by
    linarith [Real.pi_gt_d6, harccos_eq]
  have harccos_lt : Real.arccos (1 / 3) < (1.2309597 : ℝ) := by
    linarith [Real.pi_lt_d6, harccos_eq]
  refine ⟨⟨?_, ?_⟩, ⟨le_refl 0, by positivity⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ hδ (by positivity)]
    nlinarith only [hδ, hsqrt_lt, harccos_gt]
  · rw [div_lt_div_iff₀ (by positivity) hδ]
    nlinarith only [hδ, hsqrt_gt, harccos_lt]
  · rw [isCharRoot_iff]
    have hb : ucarLinearB δ ε xStar = -3 * δ := by
      rcases hx with rfl | rfl
      · exact ucarLinearB_pos_eq hδ hε
      · exact ucarLinearB_neg_eq hδ hε
    unfold ucarLinearA
    rw [hb, Complex.ofReal_one, Complex.cpow_one]
    have hcos_val : Real.cos (2 * Real.sqrt 2 * δ *
        (Real.arccos (1 / 3) / (2 * Real.sqrt 2 * δ))) = 1 / 3 := by
      have hne : 2 * Real.sqrt 2 * δ ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hne]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    have hsin_val : Real.sin (2 * Real.sqrt 2 * δ *
        (Real.arccos (1 / 3) / (2 * Real.sqrt 2 * δ))) = 2 * Real.sqrt 2 / 3 := by
      have hne : 2 * Real.sqrt 2 * δ ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hne, Real.sin_arccos]
      have h89 : (1 : ℝ) - (1 / 3) ^ 2 = (2 * Real.sqrt 2 / 3) ^ 2 := by
        calc (1 : ℝ) - (1 / 3) ^ 2 = 8 / 9 := by norm_num
          _ = (2 * Real.sqrt 2) ^ 2 / 9 := by rw [hsqrt8]
          _ = (2 * Real.sqrt 2 / 3) ^ 2 := by ring
      rw [h89, Real.sqrt_sq (by positivity)]
    have hne_c : (2 : ℂ) * (Real.sqrt 2 : ℂ) * (δ : ℂ) ≠ 0 := by
      have hne : 2 * Real.sqrt 2 * δ ≠ 0 := by positivity
      exact_mod_cast hne
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ)
    have hexp_arg :
        -(Complex.I * (2 * (Real.sqrt 2 : ℂ) * (δ : ℂ))) *
          ((Real.arccos (1 / 3) / (2 * Real.sqrt 2 * δ) : ℝ) : ℂ) =
        ((-Real.arccos (1 / 3) : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hne_c, hδc]
    rw [hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg,
      show Real.arccos (1 / 3) =
          2 * Real.sqrt 2 * δ * (Real.arccos (1 / 3) / (2 * Real.sqrt 2 * δ)) by
        have hne : 2 * Real.sqrt 2 * δ ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne],
      hcos_val, hsin_val]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    push_cast
    ring
  · simp

private lemma ucar_unit_charRoot_iff_re_im {s₁ s₂ : ℝ} {z : ℂ} :
    IsCharRoot 1 1 (-3) s₁ s₂ z ↔
      z.re + 3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂) =
        Real.exp (-z.re * s₁) * Real.cos (z.im * s₁) ∧
      z.im - 3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂) =
        -Real.exp (-z.re * s₁) * Real.sin (z.im * s₁) := by
  rw [isCharRoot_iff, Complex.ofReal_one, Complex.cpow_one, Complex.ext_iff]
  simp only [Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.re_ofNat, Complex.im_ofNat, neg_mul,
    one_mul, zero_mul, mul_zero, sub_zero, add_zero, zero_add, Real.cos_neg, Real.sin_neg]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩ <;> linarith

private lemma ucar_unit_mod_le_four {s₁ s₂ : ℝ} {z : ℂ}
    (hz : IsCharRoot 1 1 (-3) s₁ s₂ z) (hx : 0 ≤ z.re) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    z.re ^ 2 + z.im ^ 2 ≤ 16 ∧ z.re ≤ 4 ∧ |z.im| ≤ 4 := by
  obtain ⟨hre, him⟩ := ucar_unit_charRoot_iff_re_im.mp hz
  have hexp1 : Real.exp (-z.re * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hx, hs₁])
  have hexp2 : Real.exp (-z.re * s₂) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hx, hs₂])
  have hexp1_pos : 0 ≤ Real.exp (-z.re * s₁) := Real.exp_nonneg _
  have hexp2_pos : 0 ≤ Real.exp (-z.re * s₂) := Real.exp_nonneg _
  have h1 :
      (Real.exp (-z.re * s₁) * Real.cos (z.im * s₁) -
        3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂)) ^ 2 +
      (-Real.exp (-z.re * s₁) * Real.sin (z.im * s₁) +
        3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂)) ^ 2 ≤ 16 := by
    have hid :
        (Real.exp (-z.re * s₁) * Real.cos (z.im * s₁) -
          3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂)) ^ 2 +
        (-Real.exp (-z.re * s₁) * Real.sin (z.im * s₁) +
          3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂)) ^ 2 =
        Real.exp (-z.re * s₁) ^ 2 * (Real.cos (z.im * s₁) ^ 2 + Real.sin (z.im * s₁) ^ 2) +
          9 * Real.exp (-z.re * s₂) ^ 2 * (Real.cos (z.im * s₂) ^ 2 + Real.sin (z.im * s₂) ^ 2) -
          6 * Real.exp (-z.re * s₁) * Real.exp (-z.re * s₂) *
            (Real.cos (z.im * s₁) * Real.cos (z.im * s₂) +
              Real.sin (z.im * s₁) * Real.sin (z.im * s₂)) := by ring
    rw [hid, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
    have hcos_ge : -1 ≤ Real.cos (z.im * s₁ - z.im * s₂) := Real.neg_one_le_cos _
    have hprod : 0 ≤ Real.exp (-z.re * s₁) * Real.exp (-z.re * s₂) :=
      mul_nonneg hexp1_pos hexp2_pos
    nlinarith only [hexp1, hexp2, hexp1_pos, hexp2_pos, hcos_ge, hprod]
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 16 := by
    have hzr : z.re = Real.exp (-z.re * s₁) * Real.cos (z.im * s₁) -
        3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂) := by linarith
    have hzi : z.im = -Real.exp (-z.re * s₁) * Real.sin (z.im * s₁) +
        3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂) := by linarith
    have hsq_eq : z.re ^ 2 + z.im ^ 2 =
        (Real.exp (-z.re * s₁) * Real.cos (z.im * s₁) -
          3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂)) ^ 2 +
        (-Real.exp (-z.re * s₁) * Real.sin (z.im * s₁) +
          3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂)) ^ 2 := by
      rw [← hzr, ← hzi]
    linarith
  refine ⟨hsq, by nlinarith only [hsq, sq_nonneg z.im, hx], ?_⟩
  rw [abs_le]
  constructor <;> nlinarith only [hsq, sq_nonneg z.re]

private lemma ucar_unit_sum_sq_of_cos_nonneg {s₁ s₂ : ℝ} {z : ℂ}
    (hz : IsCharRoot 1 1 (-3) s₁ s₂ z) (hx : 0 ≤ z.re) (hs₁ : 0 ≤ s₁)
    (hcos : 0 ≤ Real.cos (z.im * s₂)) :
    z.re ≤ 1 ∧
      |z.im| ^ 2 + 9 * Real.exp (-z.re * s₂) ^ 2 -
        6 * Real.exp (-z.re * s₂) * (|z.im| * Real.sin (|z.im| * s₂)) ≤ 1 := by
  obtain ⟨hre, him⟩ := ucar_unit_charRoot_iff_re_im.mp hz
  have hexp2_pos : 0 ≤ Real.exp (-z.re * s₂) := Real.exp_nonneg _
  have hcos1 : Real.cos (z.im * s₁) ≤ 1 := Real.cos_le_one _
  have hexp1 : Real.exp (-z.re * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hx, hs₁])
  have hexp1_pos : 0 ≤ Real.exp (-z.re * s₁) := Real.exp_nonneg _
  have hxr : z.re ≤ 1 := by
    have hterm : 0 ≤ 3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂) := by positivity
    nlinarith only [hre, hterm, hcos1, hexp1, hexp1_pos]
  have hsq_eq :
      (z.re + 3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂)) ^ 2 +
        (z.im - 3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂)) ^ 2 =
      Real.exp (-z.re * s₁) ^ 2 := by
    rw [hre, him]
    calc (Real.exp (-z.re * s₁) * Real.cos (z.im * s₁)) ^ 2 +
          (-Real.exp (-z.re * s₁) * Real.sin (z.im * s₁)) ^ 2
        = Real.exp (-z.re * s₁) ^ 2 * (Real.cos (z.im * s₁) ^ 2 + Real.sin (z.im * s₁) ^ 2) := by
          ring
      _ = Real.exp (-z.re * s₁) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have habs_sin : |z.im| * Real.sin (|z.im| * s₂) = z.im * Real.sin (z.im * s₂) := by
    rcases le_total 0 z.im with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hneg, show -z.im * s₂ = -(z.im * s₂) by ring, Real.sin_neg]
      ring
  have habs_sq : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
  have hcross : 0 ≤ 6 * z.re * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂) := by positivity
  refine ⟨hxr, ?_⟩
  rw [habs_sq, habs_sin]
  have h1 : Real.exp (-z.re * s₁) ^ 2 ≤ 1 := by nlinarith only [hexp1, hexp1_pos]
  have htrig := Real.cos_sq_add_sin_sq (z.im * s₂)
  have hre2 := sq_nonneg z.re
  have hre_exp : z.re ^ 2 + 6 * z.re * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂) +
      9 * Real.exp (-z.re * s₂) ^ 2 * Real.cos (z.im * s₂) ^ 2 +
      (z.im ^ 2 - 6 * z.im * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂) +
        9 * Real.exp (-z.re * s₂) ^ 2 * Real.sin (z.im * s₂) ^ 2) =
      (z.re + 3 * Real.exp (-z.re * s₂) * Real.cos (z.im * s₂)) ^ 2 +
        (z.im - 3 * Real.exp (-z.re * s₂) * Real.sin (z.im * s₂)) ^ 2 := by ring
  have hpyth : 9 * Real.exp (-z.re * s₂) ^ 2 *
      (Real.cos (z.im * s₂) ^ 2 + Real.sin (z.im * s₂) ^ 2) =
      9 * Real.exp (-z.re * s₂) ^ 2 := by rw [htrig, mul_one]
  linarith

private lemma ucar_tangent_13729 :
    Real.sin 1.3729 ≤ (0.9805188 : ℝ) ∧
      (0.19642 : ℝ) ≤ Real.cos 1.3729 ∧
      Real.cos 1.3729 ≤ (0.19662 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := sin_le_taylor9 (x := (1.3729 : ℝ)) (by norm_num)
    exact le_trans h (by norm_num)
  · have h := cos_ge_taylor10 (x := (1.3729 : ℝ)) (by norm_num)
    exact le_trans (by norm_num) h
  · have h := cos_le_taylor8 (x := (1.3729 : ℝ)) (by norm_num)
    exact le_trans h (by norm_num)

private lemma ucar_tangent_1230961 :
    Real.sin 1.230960 ≤ (0.9428102 : ℝ) ∧
      Real.sin 1.230959 ≤ (0.9428095 : ℝ) ∧
      Real.cos 1.230959 ≤ (0.333337 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (sin_le_taylor9 (x := (1.230960 : ℝ)) (by norm_num)) (by norm_num)
  · exact le_trans (sin_le_taylor9 (x := (1.230959 : ℝ)) (by norm_num)) (by norm_num)
  · exact le_trans (cos_le_taylor8 (x := (1.230959 : ℝ)) (by norm_num)) (by norm_num)

private lemma ucar_unit_no_right_half_case1 {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂0 : 0 ≤ s₂) (hs₂ : s₂ ≤ 0.366155)
    {z : ℂ} (hz : IsCharRoot 1 1 (-3) s₁ s₂ z) :
    z.re < 0 := by
  by_contra hge
  push Not at hge
  obtain ⟨_, _, hy4⟩ := ucar_unit_mod_le_four hz hge hs₁ hs₂0
  set r : ℝ := |z.im|
  have hr0 : 0 ≤ r := abs_nonneg z.im
  have hrs₂_le : r * s₂ ≤ 1.46462 := by nlinarith only [hr0, hy4, hs₂0, hs₂]
  have hpi2 : (1.46462 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d6]
  have hcos_abs : Real.cos (z.im * s₂) = Real.cos (r * s₂) := by
    rcases le_total 0 z.im with hp | hn
    · dsimp [r]; rw [abs_of_nonneg hp]
    · dsimp [r]; rw [abs_of_nonpos hn, neg_mul, Real.cos_neg]
  have hcos_nonneg : 0 ≤ Real.cos (z.im * s₂) := by
    rw [hcos_abs]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg hr0 hs₂0],
      le_trans hrs₂_le hpi2⟩
  obtain ⟨hxr, hsum⟩ := ucar_unit_sum_sq_of_cos_nonneg hz hge hs₁ hcos_nonneg
  set u : ℝ := Real.exp (-z.re * s₂)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hge, hs₂0])
  by_cases hr2 : r ≤ 2
  · have hcos_lb : (0.7318 : ℝ) ≤ Real.cos (z.im * s₂) := by
      rw [hcos_abs]
      have hmul : r * s₂ ≤ 2 * 0.366155 := mul_le_mul hr2 hs₂ hs₂0 (by norm_num)
      exact cos_ge_of_le_bounds2 0.73231 0.7318 (mul_nonneg hr0 hs₂0)
        (by linarith) (by linarith [Real.pi_gt_d6]) (by norm_num)
    have hu_lb : (0.633845 : ℝ) ≤ u := by
      have hexp := Real.add_one_le_exp (-z.re * s₂)
      dsimp [u]
      nlinarith only [hexp, hge, hxr, hs₂0, hs₂]
    obtain ⟨hre, _⟩ := ucar_unit_charRoot_iff_re_im.mp hz
    have hre_rhs : Real.exp (-z.re * s₁) * Real.cos (z.im * s₁) ≤ 1 := by
      have h1 : Real.exp (-z.re * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hge, hs₁])
      have h2 : Real.cos (z.im * s₁) ≤ 1 := Real.cos_le_one _
      have h3 : 0 ≤ Real.exp (-z.re * s₁) := Real.exp_nonneg _
      nlinarith only [h1, h2, h3]
    nlinarith only [hre, hre_rhs, hge, hu_lb, hcos_lb]
  · push Not at hr2
    by_cases hr325 : r ≤ 3.25
    · have hcsq : r ^ 2 * Real.cos (r * s₂) ^ 2 ≤ 1 := by
        have hid : r ^ 2 * Real.cos (r * s₂) ^ 2 + (3 * u - r * Real.sin (r * s₂)) ^ 2 =
            r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by
          calc r ^ 2 * Real.cos (r * s₂) ^ 2 + (3 * u - r * Real.sin (r * s₂)) ^ 2
              = r ^ 2 * (Real.cos (r * s₂) ^ 2 + Real.sin (r * s₂) ^ 2) +
                  9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by ring
            _ = r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
        have hsq_nn := sq_nonneg (3 * u - r * Real.sin (r * s₂))
        dsimp [r, u] at hid hsq_nn ⊢
        linarith
      by_cases hr275 : r ≤ 2.75
      · have hmul : r * s₂ ≤ 2.75 * 0.366155 := mul_le_mul hr275 hs₂ hs₂0 (by norm_num)
        have hnum : 2.75 * (0.366155 : ℝ) ≤ 1.00693 := by norm_num
        have hc : (0.534 : ℝ) ≤ Real.cos (r * s₂) :=
          cos_ge_of_le_bounds 1.00693 0.534 (mul_nonneg hr0 hs₂0)
            (by linarith) (by linarith [Real.pi_gt_d6]) (by norm_num)
        have hrc : 1 < r * Real.cos (r * s₂) := by nlinarith only [hr2, hc]
        nlinarith only [hcsq, hrc]
      · push Not at hr275
        have hmul : r * s₂ ≤ 3.25 * 0.366155 := mul_le_mul hr325 hs₂ hs₂0 (by norm_num)
        have hnum : 3.25 * (0.366155 : ℝ) ≤ 1.190004 := by norm_num
        have hc : (0.37155 : ℝ) ≤ Real.cos (r * s₂) :=
          cos_ge_of_le_bounds 1.190004 0.37155 (mul_nonneg hr0 hs₂0)
            (by linarith) (by linarith [Real.pi_gt_d6]) (by norm_num)
        have hrc : 1 < r * Real.cos (r * s₂) := by nlinarith only [hr275, hc]
        nlinarith only [hcsq, hrc]
    · push Not at hr325
      obtain ⟨hsin0_ub, hcos0_lb, hcos0_ub⟩ := ucar_tangent_13729
      have hsin_ub : Real.sin (r * s₂) ≤
          Real.sin 1.3729 + Real.cos 1.3729 * (0.366155 * r - 1.3729) := by
        have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_gt_d6, mul_nonneg hr0 hs₂0])
          (by linarith [Real.pi_gt_d6, show 0.366155 * r ≤ 1.46462 by nlinarith only [hy4]])
          (show r * s₂ ≤ 0.366155 * r by nlinarith only [hr0, hs₂])
        have htang := sin_le_tangent (t₀ := 1.3729) (t := 0.366155 * r)
          ⟨by norm_num, by linarith [Real.pi_gt_d6]⟩
          ⟨by positivity, by linarith [Real.pi_gt_d6]⟩
        linarith
      have hsin_gt3 : 3 < r * Real.sin (r * s₂) := by
        by_cases hrs_small : r * s₂ ≤ 1.19
        · have hc : (0.3715 : ℝ) ≤ Real.cos (r * s₂) :=
            cos_ge_of_le_bounds 1.19 0.3715 (mul_nonneg hr0 hs₂0) hrs_small
              (by linarith [Real.pi_gt_d6]) (by norm_num)
          have hcsq : r ^ 2 * Real.cos (r * s₂) ^ 2 ≤ 1 := by
            have hid : r ^ 2 * Real.cos (r * s₂) ^ 2 + (3 * u - r * Real.sin (r * s₂)) ^ 2 =
                r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by
              calc r ^ 2 * Real.cos (r * s₂) ^ 2 + (3 * u - r * Real.sin (r * s₂)) ^ 2
                  = r ^ 2 * (Real.cos (r * s₂) ^ 2 + Real.sin (r * s₂) ^ 2) +
                      9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by ring
                _ = r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by
                  rw [Real.cos_sq_add_sin_sq, mul_one]
            have hsq_nn := sq_nonneg (3 * u - r * Real.sin (r * s₂))
            dsimp [r, u] at hid hsq_nn ⊢
            linarith
          have hrc : 1 < r * Real.cos (r * s₂) := by nlinarith only [hr325, hc]
          exfalso
          nlinarith only [hcsq, hrc]
        · push Not at hrs_small
          have hs : (0.9283 : ℝ) ≤ Real.sin (r * s₂) :=
            sin_ge_of_ge_bounds 1.19 0.9283 (by norm_num) (le_of_lt hrs_small)
              (le_trans hrs₂_le hpi2) (by norm_num)
          nlinarith only [hr325, hs]
      have hu_red : r ^ 2 + 9 - 6 * (r * Real.sin (r * s₂)) ≤
          r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) := by
        have hdiff : (r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂))) -
            (r ^ 2 + 9 - 6 * (r * Real.sin (r * s₂))) =
            3 * (1 - u) * (2 * (r * Real.sin (r * s₂)) - 3 * (1 + u)) := by ring
        have h1u : 0 ≤ 1 - u := by linarith
        have h2u : 0 ≤ 2 * (r * Real.sin (r * s₂)) - 3 * (1 + u) := by linarith
        have hpos_prod := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h1u) h2u
        linarith
      have hsum_r : r ^ 2 + 9 * u ^ 2 - 6 * u * (r * Real.sin (r * s₂)) ≤ 1 := hsum
      rcases le_total 0 (0.366155 * r - 1.3729) with hp | hn
      · have h1 : r * Real.sin (r * s₂) ≤
            r * (Real.sin 1.3729 + Real.cos 1.3729 * (0.366155 * r - 1.3729)) :=
          mul_le_mul_of_nonneg_left hsin_ub hr0
        have h2 : Real.sin 1.3729 + Real.cos 1.3729 * (0.366155 * r - 1.3729) ≤
            0.9805188 + 0.19662 * (0.366155 * r - 1.3729) := by
          nlinarith only [hsin0_ub, hcos0_ub, hp]
        have hrtang : r * Real.sin (r * s₂) ≤
            r * (0.9805188 + 0.19662 * (0.366155 * r - 1.3729)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 hr0)
        ring_nf at hrtang
        have hsq_r : 0 ≤ (r - (3752797 / 1000000 : ℝ)) ^ 2 := sq_nonneg _
        ring_nf at hsq_r
        have hr4 : r ≤ 4 := hy4
        linarith [hsum_r, hu_red, hrtang, hsq_r, hr4]
      · have h1 : r * Real.sin (r * s₂) ≤
            r * (Real.sin 1.3729 + Real.cos 1.3729 * (0.366155 * r - 1.3729)) :=
          mul_le_mul_of_nonneg_left hsin_ub hr0
        have h2 : Real.sin 1.3729 + Real.cos 1.3729 * (0.366155 * r - 1.3729) ≤
            0.9805188 + 0.19642 * (0.366155 * r - 1.3729) := by
          nlinarith only [hsin0_ub, hcos0_lb, hn]
        have hrtang : r * Real.sin (r * s₂) ≤
            r * (0.9805188 + 0.19642 * (0.366155 * r - 1.3729)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 hr0)
        ring_nf at hrtang
        have hsq_r : 0 ≤ (r - (37495 / 10000 : ℝ)) ^ 2 := sq_nonneg _
        ring_nf at hsq_r
        have hr4 : r ≤ 4 := hy4
        linarith [hsum_r, hu_red, hrtang, hsq_r, hr4]

private lemma ucar_unit_no_right_half_case2 {s₁ s₂ : ℝ}
    (hs₁0 : 0 ≤ s₁) (hs₁ : s₁ ≤ 0.0697127) (hs₂0 : 0 ≤ s₂) (hs₂ : s₂ ≤ 0.43520)
    {z : ℂ} (hz : IsCharRoot 1 1 (-3) s₁ s₂ z) :
    z.re < 0 := by
  by_cases hs₂_small : s₂ ≤ 0.366155
  · exact ucar_unit_no_right_half_case1 hs₁0 hs₂0 hs₂_small hz
  push Not at hs₂_small
  by_contra hge
  push Not at hge
  obtain ⟨_, _, hy4⟩ := ucar_unit_mod_le_four hz hge hs₁0 hs₂0
  suffices hnonneg_im : ∀ w : ℂ, IsCharRoot 1 1 (-3) s₁ s₂ w → 0 ≤ w.re → 0 ≤ w.im →
      |w.im| ≤ 4 → False by
    rcases le_total 0 z.im with hp | hn
    · exact hnonneg_im z hz hge hp hy4
    · have hz_conj : IsCharRoot 1 1 (-3) s₁ s₂ (star z) := by
        rw [isCharRoot_iff, Complex.ofReal_one, Complex.cpow_one] at hz ⊢
        have hconj := congrArg star hz
        simp only [map_add, map_mul, Complex.star_def, ← Complex.exp_conj,
          Complex.conj_ofReal] at hconj
        simpa [Complex.star_def] using hconj
      exact hnonneg_im (star z) hz_conj (by simpa using hge)
        (by simp; linarith) (by simpa using hy4)
  intro w hw hwre hwim hwy4
  have hwy_le4 : w.im ≤ 4 := le_of_abs_le hwy4
  obtain ⟨hwre_eq, hwim_eq⟩ := ucar_unit_charRoot_iff_re_im.mp hw
  set u : ℝ := Real.exp (-w.re * s₂)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hwre, hs₂0])
  have hsin_s1_nonneg : 0 ≤ Real.sin (w.im * s₁) := by
    have hmul1 : w.im * s₁ ≤ 4 * 0.0697127 := mul_le_mul hwy_le4 hs₁ hs₁0 (by norm_num)
    exact Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, mul_nonneg hwim hs₁0], by linarith [Real.pi_gt_d6]⟩
  have hsin_s2_nonneg : 0 ≤ Real.sin (w.im * s₂) := by
    have hmul2 : w.im * s₂ ≤ 4 * 0.43520 := mul_le_mul hwy_le4 hs₂ hs₂0 (by norm_num)
    exact Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, mul_nonneg hwim hs₂0], by linarith [Real.pi_gt_d6]⟩
  have hexp1_nonneg : 0 ≤ Real.exp (-w.re * s₁) := Real.exp_nonneg _
  have hwim_le : w.im ≤ 3 * Real.sin (w.im * s₂) := by
    have h1 : 0 ≤ Real.exp (-w.re * s₁) * Real.sin (w.im * s₁) :=
      mul_nonneg hexp1_nonneg hsin_s1_nonneg
    have h2 : 3 * u * Real.sin (w.im * s₂) ≤ 3 * Real.sin (w.im * s₂) := by
      nlinarith only [hu_le1, hsin_s2_nonneg]
    dsimp [u] at hwim_eq h2
    linarith
  by_cases hy_large : 2.828431 < w.im
  · by_cases hy285 : w.im ≤ 2.8284926
    · obtain ⟨hsin0_ub, _, _⟩ := ucar_tangent_1230961
      have hsin_le : Real.sin (w.im * s₂) ≤ Real.sin 1.230960 :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_gt_d6, mul_nonneg hwim hs₂0])
          (by linarith [Real.pi_gt_d6])
          (by nlinarith only [hwim, hs₂, hy285])
      linarith [hwim_le, hsin_le, hsin0_ub, hy_large]
    · push Not at hy285
      by_cases hy36 : w.im ≤ 3.609
      · have hsin_s2_mono : Real.sin (w.im * s₂) ≤ Real.sin (0.43520 * w.im) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_gt_d6, mul_nonneg hwim hs₂0])
            (by linarith [Real.pi_gt_d6, show 0.43520 * w.im ≤ 0.43520 * 3.609 by linarith])
            (by nlinarith only [hwim, hs₂])
        obtain ⟨_, hsin0_ub, hcos0_ub⟩ := ucar_tangent_1230961
        have htang := sin_le_tangent (t₀ := 1.230959) (t := 0.43520 * w.im)
          ⟨by norm_num, by linarith [Real.pi_gt_d6]⟩
          ⟨by positivity, by linarith [Real.pi_gt_d6]⟩
        have hdiff_nn : 0 ≤ 0.43520 * w.im - 1.230959 := by nlinarith only [hy285]
        have hlin_ub : Real.sin (0.43520 * w.im) ≤
            0.9428095 + 0.333337 * (0.43520 * w.im - 1.230959) := by
          nlinarith only [htang, hsin0_ub, hcos0_ub, hdiff_nn]
        nlinarith only [hwim_le, hsin_s2_mono, hlin_ub, hy285]
      · push Not at hy36
        have hsin_le1 : Real.sin (w.im * s₂) ≤ 1 := Real.sin_le_one _
        linarith
  · push Not at hy_large
    have hwys₂_le : w.im * s₂ ≤ 1.230934 := by
      have hmul : w.im * s₂ ≤ 2.828431 * 0.43520 :=
        mul_le_mul hy_large hs₂ hs₂0 (by norm_num)
      have hnum : (2.828431 : ℝ) * 0.43520 ≤ 1.230934 := by norm_num
      linarith
    have hpi2 : (1.230934 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d6]
    have hcos_nonneg : 0 ≤ Real.cos (w.im * s₂) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg hwim hs₂0],
        le_trans hwys₂_le hpi2⟩
    have habs_w : |w.im| = w.im := abs_of_nonneg hwim
    obtain ⟨hxr, hsum⟩ := ucar_unit_sum_sq_of_cos_nonneg hw hwre hs₁0 hcos_nonneg
    rw [habs_w] at hsum
    have hre_rhs : Real.exp (-w.re * s₁) * Real.cos (w.im * s₁) ≤ 1 := by
      have h1 : Real.exp (-w.re * s₁) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hwre, hs₁0])
      have h2 : Real.cos (w.im * s₁) ≤ 1 := Real.cos_le_one _
      have h3 : 0 ≤ Real.exp (-w.re * s₁) := Real.exp_nonneg _
      nlinarith only [h1, h2, h3]
    by_cases hy2 : w.im ≤ 2
    · have hmul2 : w.im * s₂ ≤ 2 * 0.43520 := mul_le_mul hy2 hs₂ hs₂0 (by norm_num)
      have hc : (0.621 : ℝ) ≤ Real.cos (w.im * s₂) :=
        cos_ge_of_le_bounds2 0.8704 0.621 (mul_nonneg hwim hs₂0)
          (by linarith) (by linarith [Real.pi_gt_d6]) (by norm_num)
      have hu_lb : (0.5648 : ℝ) ≤ u := by
        have hexp := Real.add_one_le_exp (-w.re * s₂)
        dsimp [u]
        nlinarith only [hexp, hwre, hxr, hs₂0, hs₂]
      dsimp [u] at hwre_eq hu_lb
      nlinarith only [hwre_eq, hre_rhs, hwre, hu_lb, hc]
    · push Not at hy2
      have hcsq : w.im ^ 2 * Real.cos (w.im * s₂) ^ 2 ≤ 1 := by
        have hid : w.im ^ 2 * Real.cos (w.im * s₂) ^ 2 + (3 * u - w.im * Real.sin (w.im * s₂)) ^ 2 =
            w.im ^ 2 + 9 * u ^ 2 - 6 * u * (w.im * Real.sin (w.im * s₂)) := by
          calc w.im ^ 2 * Real.cos (w.im * s₂) ^ 2 + (3 * u - w.im * Real.sin (w.im * s₂)) ^ 2
              = w.im ^ 2 * (Real.cos (w.im * s₂) ^ 2 + Real.sin (w.im * s₂) ^ 2) +
                  9 * u ^ 2 - 6 * u * (w.im * Real.sin (w.im * s₂)) := by ring
            _ = w.im ^ 2 + 9 * u ^ 2 - 6 * u * (w.im * Real.sin (w.im * s₂)) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
        have hsq_nn := sq_nonneg (3 * u - w.im * Real.sin (w.im * s₂))
        dsimp [u] at hid hsq_nn ⊢
        linarith
      by_cases hy24 : w.im ≤ 2.4
      · have hmul24 : w.im * s₂ ≤ 2.4 * 0.43520 := mul_le_mul hy24 hs₂ hs₂0 (by norm_num)
        have hc : (0.502 : ℝ) ≤ Real.cos (w.im * s₂) :=
          cos_ge_of_le_bounds 1.04448 0.502 (mul_nonneg hwim hs₂0)
            (by linarith) (by linarith [Real.pi_gt_d6]) (by norm_num)
        have hrc : 1 < w.im * Real.cos (w.im * s₂) := by nlinarith only [hy2, hc]
        nlinarith only [hcsq, hrc]
      · push Not at hy24
        by_cases hy26 : w.im ≤ 2.6
        · have hmul26 : w.im * s₂ ≤ 2.6 * 0.43520 := mul_le_mul hy26 hs₂ hs₂0 (by norm_num)
          have hnum26 : (2.6 : ℝ) * 0.43520 ≤ 1.13152 := by norm_num
          have hc : (0.425 : ℝ) ≤ Real.cos (w.im * s₂) :=
            cos_ge_of_le_bounds 1.13152 0.425 (mul_nonneg hwim hs₂0)
              (le_trans hmul26 hnum26) (by linarith [Real.pi_gt_d6]) (by norm_num)
          have hrc : 1 < w.im * Real.cos (w.im * s₂) := by nlinarith only [hy24, hc]
          nlinarith only [hcsq, hrc]
        · push Not at hy26
          by_cases hy27 : w.im ≤ 2.7
          · have hmul27 : w.im * s₂ ≤ 2.7 * 0.43520 := mul_le_mul hy27 hs₂ hs₂0 (by norm_num)
            have hnum27 : (2.7 : ℝ) * 0.43520 ≤ 1.17504 := by norm_num
            have hc : (0.385 : ℝ) ≤ Real.cos (w.im * s₂) :=
              cos_ge_of_le_bounds 1.17504 0.385 (mul_nonneg hwim hs₂0)
                (le_trans hmul27 hnum27) (by linarith [Real.pi_gt_d6]) (by norm_num)
            have hrc : 1 < w.im * Real.cos (w.im * s₂) := by nlinarith only [hy26, hc]
            nlinarith only [hcsq, hrc]
          · push Not at hy27
            have hc : (0.333357 : ℝ) ≤ Real.cos (w.im * s₂) := by
              have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hwim hs₂0)
                (by linarith [Real.pi_gt_d6]) hwys₂_le
              have ht := cos_ge_taylor10 (x := (1.230934 : ℝ)) (by norm_num)
              have hnum : (0.333357 : ℝ) ≤ 1 - (1.230934 : ℝ) ^ 2 / 2 +
                  (1.230934 : ℝ) ^ 4 / 24 - (1.230934 : ℝ) ^ 6 / 720 +
                  (1.230934 : ℝ) ^ 8 / 40320 - (1.230934 : ℝ) ^ 10 / 3628800 := by norm_num
              linarith
            have hexp := Real.add_one_le_exp (-w.re * s₂)
            dsimp [u] at hwre_eq hu_pos hu_le1
            nlinarith only [hexp, hwre, hs₂0, hs₂, hu_pos, hu_le1, hc, hwre_eq, hre_rhs]

private lemma ucar_rescale_isCharRoot {δ τ₁ τ₂ : ℝ} (hδ : 0 < δ) {lam : ℂ}
    (hroot : IsCharRoot 1 δ (-3 * δ) τ₁ τ₂ lam) :
    IsCharRoot 1 1 (-3) (δ * τ₁) (δ * τ₂) (lam / (δ : ℂ)) := by
  rw [isCharRoot_iff, Complex.ofReal_one, Complex.cpow_one] at hroot ⊢
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ)
  have hexp1 : -(lam / (δ : ℂ)) * ((δ * τ₁ : ℝ) : ℂ) = -lam * (τ₁ : ℂ) := by
    push_cast
    field_simp [hδc]
  have hexp2 : -(lam / (δ : ℂ)) * ((δ * τ₂ : ℝ) : ℂ) = -lam * (τ₂ : ℂ) := by
    push_cast
    field_simp [hδc]
  rw [hexp1, hexp2]
  push_cast at hroot ⊢
  calc lam / (δ : ℂ)
      = ((δ : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) +
          -3 * (δ : ℂ) * Complex.exp (-lam * (τ₂ : ℂ))) / (δ : ℂ) := by
            conv_lhs => rw [hroot]
    _ = 1 * Complex.exp (-lam * (τ₁ : ℂ)) +
          -3 * Complex.exp (-lam * (τ₂ : ℂ)) := by field_simp [hδc]

/-- Certified stability bound for Theorem 5.1, case (i): for $\alpha = 1$, $\delta > 0$,
$\epsilon > 0$, every $\tau_1 \ge 0$, and every $\tau_2 \in [0, 0.366155/\delta)$, all
characteristic roots at $x^* = \pm\sqrt{\delta/\epsilon}$ satisfy $\mathrm{Re}(\lambda) < 0$. -/
theorem ucar_sharp_stability_case1 {δ ε xStar τ₁ τ₂ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hx : xStar = Real.sqrt (δ / ε) ∨ xStar = -Real.sqrt (δ / ε))
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₂ ∈ Ico 0 (0.366155 / δ)) :
    IsAsymptoticallyStableSpectrum 1 (ucarLinearA δ) (ucarLinearB δ ε xStar) τ₁ τ₂ := by
  intro lam hroot
  have hb : ucarLinearB δ ε xStar = -3 * δ := by
    rcases hx with rfl | rfl
    · exact ucarLinearB_pos_eq hδ hε
    · exact ucarLinearB_neg_eq hδ hε
  unfold ucarLinearA at hroot
  rw [hb] at hroot
  have hz := ucar_rescale_isCharRoot hδ hroot
  have hs₂_lt : δ * τ₂ ≤ 0.366155 := by
    have := (lt_div_iff₀' hδ).mp hτ₂.2
    linarith
  have hz_re := ucar_unit_no_right_half_case1 (mul_nonneg (le_of_lt hδ) hτ₁)
    (mul_nonneg (le_of_lt hδ) hτ₂.1) hs₂_lt hz
  have hdiv : (lam / (δ : ℂ)).re = lam.re / δ := by simp
  rw [hdiv, div_lt_iff₀ hδ, zero_mul] at hz_re
  exact hz_re

/-- Certified stability bound for Theorem 5.1, case (ii): for $\alpha = 1$, $\delta > 0$,
$\epsilon > 0$, $\tau_1 \in [0, 0.0697127/\delta)$, and $\tau_2 \in [0, 0.43520/\delta)$, all
characteristic roots at $x^* = \pm\sqrt{\delta/\epsilon}$ satisfy $\mathrm{Re}(\lambda) < 0$. -/
theorem ucar_sharp_stability_case2 {δ ε xStar τ₁ τ₂ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hx : xStar = Real.sqrt (δ / ε) ∨ xStar = -Real.sqrt (δ / ε))
    (hτ₁ : τ₁ ∈ Ico 0 (0.0697127 / δ)) (hτ₂ : τ₂ ∈ Ico 0 (0.43520 / δ)) :
    IsAsymptoticallyStableSpectrum 1 (ucarLinearA δ) (ucarLinearB δ ε xStar) τ₁ τ₂ := by
  intro lam hroot
  have hb : ucarLinearB δ ε xStar = -3 * δ := by
    rcases hx with rfl | rfl
    · exact ucarLinearB_pos_eq hδ hε
    · exact ucarLinearB_neg_eq hδ hε
  unfold ucarLinearA at hroot
  rw [hb] at hroot
  have hz := ucar_rescale_isCharRoot hδ hroot
  have hs₁_le : δ * τ₁ ≤ 0.0697127 := le_of_lt ((lt_div_iff₀' hδ).mp hτ₁.2)
  have hs₂_le : δ * τ₂ ≤ 0.43520 := le_of_lt ((lt_div_iff₀' hδ).mp hτ₂.2)
  have hz_re := ucar_unit_no_right_half_case2 (mul_nonneg (le_of_lt hδ) hτ₁.1) hs₁_le
    (mul_nonneg (le_of_lt hδ) hτ₂.1) hs₂_le hz
  have hdiv : (lam / (δ : ℂ)).re = lam.re / δ := by simp
  rw [hdiv, div_lt_iff₀ hδ, zero_mul] at hz_re
  exact hz_re

/-! ### Example 5.2: Fractional-order two-delay Ikeda system (Eq. (23)) -/

/-- Right-hand side $g(u_1, u_2) = -3 u_1 + 24 \sin u_2$ of the fractional-order
two-delay Ikeda equation (Eq. (23)). -/
@[expose] noncomputable def ikedaRHS (u₁ u₂ : ℝ) : ℝ :=
  -3 * u₁ + 24 * Real.sin u₂

/-- Solution predicate for the fractional-order two-delay Ikeda equation
$D^\alpha x(t) = -3 x(t - \tau_1) + 24 \sin(x(t - \tau_2))$ (Eq. (23)). -/
def IsIkedaTwoDelaySol (α τ₁ τ₂ : ℝ) (x : ℝ → ℝ) : Prop :=
  IsTwoDelayGDDESol α ikedaRHS τ₁ τ₂ x

/-- Equilibrium condition for the Ikeda system (Eq. (23)): $x^* = 8 \sin x^*$. -/
theorem ikeda_isEquilibrium_iff {x : ℝ} :
    IsEquilibrium ikedaRHS x ↔ x = 8 * Real.sin x := by
  rw [isEquilibrium_iff]
  unfold ikedaRHS
  constructor <;> intro h <;> linarith

theorem ikeda_isEquilibrium_zero : IsEquilibrium ikedaRHS 0 := by
  rw [ikeda_isEquilibrium_iff]; simp

theorem ikeda_isEquilibrium_neg_iff {x : ℝ} :
    IsEquilibrium ikedaRHS (-x) ↔ IsEquilibrium ikedaRHS x := by
  simp only [ikeda_isEquilibrium_iff, Real.sin_neg]
  constructor <;> intro h <;> linarith

theorem ikeda_abs_le_eight_of_isEquilibrium {x : ℝ} (hx : IsEquilibrium ikedaRHS x) :
    |x| ≤ 8 := by
  rw [ikeda_isEquilibrium_iff] at hx
  rw [hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  nlinarith only [Real.abs_sin_le_one x]

private noncomputable def ikedaAux (x : ℝ) : ℝ := 8 * Real.sin x - x

private lemma ikedaAux_deriv (x : ℝ) :
    HasDerivAt ikedaAux (8 * Real.cos x - 1) x :=
  ((Real.hasDerivAt_sin x).const_mul (8 : ℝ)).sub (hasDerivAt_id x)

private lemma ikedaAux_cont : Continuous ikedaAux := by
  unfold ikedaAux; fun_prop

/-- Existence, uniqueness, and tight rational localization of the seven equilibria of the
Ikeda system (Example 5.2, Eq. (23)): $x_0 = 0$, $x_{1,2} \approx \pm 2.7859$,
$x_{3,4} \approx \pm 7.49775$, and $x_{5,6} \approx \pm 7.95732$. -/
theorem ikeda_existsUnique_equilibria :
    ∃ x₁ x₃ x₅ : ℝ,
      x₁ ∈ Ioo 2.785 2.787 ∧
      x₃ ∈ Ioo 7.497 7.499 ∧
      x₅ ∈ Ioo 7.956 7.959 ∧
      (∀ x : ℝ, IsEquilibrium ikedaRHS x ↔
        x = 0 ∨ x = x₁ ∨ x = -x₁ ∨ x = x₃ ∨ x = -x₃ ∨ x = x₅ ∨ x = -x₅) := by
  -- 1. Existence of x₁ ∈ (2.785, 2.787)
  have hf_2785 : 0 < ikedaAux 2.785 := by
    have hpi : 0 ≤ Real.pi - 2.785 := by linarith [Real.pi_gt_d6]
    have hs3 := sin_ge_taylor3 hpi
    have hsin_eq : Real.sin 2.785 = Real.sin (Real.pi - 2.785) := by
      rw [Real.sin_pi_sub]
    have hge : (0.356592 : ℝ) ≤ Real.pi - 2.785 := by linarith [Real.pi_gt_d6]
    have hle : Real.pi - 2.785 ≤ 0.356593 := by linarith [Real.pi_lt_d6]
    have hpow : (Real.pi - 2.785) ^ 3 ≤ 0.356593 ^ 3 :=
      pow_le_pow_left₀ hpi hle 3
    have hnum : (2.785 : ℝ) < 8 * (0.356592 - 0.356593 ^ 3 / 6) := by norm_num
    dsimp [ikedaAux]
    rw [hsin_eq]
    linarith
  have hf_2787 : ikedaAux 2.787 < 0 := by
    have hpi : 0 ≤ Real.pi - 2.787 := by linarith [Real.pi_gt_d6]
    have hs5 := sin_le_taylor5 hpi
    have hsin_eq : Real.sin 2.787 = Real.sin (Real.pi - 2.787) := by
      rw [Real.sin_pi_sub]
    have hge : (0.354592 : ℝ) ≤ Real.pi - 2.787 := by linarith [Real.pi_gt_d6]
    have hle : Real.pi - 2.787 ≤ 0.354593 := by linarith [Real.pi_lt_d6]
    have hpow3 : (0.354592 : ℝ) ^ 3 ≤ (Real.pi - 2.787) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    have hpow5 : (Real.pi - 2.787) ^ 5 ≤ 0.354593 ^ 5 :=
      pow_le_pow_left₀ hpi hle 5
    have hnum : 8 * ((0.354593 : ℝ) - 0.354592 ^ 3 / 6 + 0.354593 ^ 5 / 120) < 2.787 := by
      norm_num
    dsimp [ikedaAux]
    rw [hsin_eq]
    linarith
  obtain ⟨x₁, hx₁_mem, hx₁_zero⟩ := intermediate_value_Icc' (by norm_num : (2.785 : ℝ) ≤ 2.787)
    ikedaAux_cont.continuousOn ⟨le_of_lt hf_2787, le_of_lt hf_2785⟩
  have hx₁_Ioo : x₁ ∈ Ioo 2.785 2.787 := by
    refine ⟨lt_of_le_of_ne hx₁_mem.1 ?_, lt_of_le_of_ne hx₁_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  -- 2. Existence of x₃ ∈ (7.497, 7.499)
  have hf_7497 : ikedaAux 7.497 < 0 := by
    have hu : 0 ≤ 7.497 - 2 * Real.pi := by linarith [Real.pi_lt_d6]
    have hsin_eq : Real.sin 7.497 = Real.sin (7.497 - 2 * Real.pi) := by
      conv_lhs => rw [show (7.497 : ℝ) = (7.497 - 2 * Real.pi) + 2 * Real.pi by ring]
      rw [Real.sin_add_two_pi]
    have hs9 := sin_le_taylor9 hu
    have hle : 7.497 - 2 * Real.pi ≤ 1.213816 := by linarith [Real.pi_gt_d6]
    have hge : (1.213814 : ℝ) ≤ 7.497 - 2 * Real.pi := by linarith [Real.pi_lt_d6]
    have hpow3 : (1.213814 : ℝ) ^ 3 ≤ (7.497 - 2 * Real.pi) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    have hpow5 : (7.497 - 2 * Real.pi) ^ 5 ≤ 1.213816 ^ 5 :=
      pow_le_pow_left₀ hu hle 5
    have hpow7 : (1.213814 : ℝ) ^ 7 ≤ (7.497 - 2 * Real.pi) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) hge 7
    have hpow9 : (7.497 - 2 * Real.pi) ^ 9 ≤ 1.213816 ^ 9 :=
      pow_le_pow_left₀ hu hle 9
    have hsin_ub : Real.sin (7.497 - 2 * Real.pi) ≤
        1.213816 - (1.213814 : ℝ) ^ 3 / 6 + 1.213816 ^ 5 / 120 -
          (1.213814 : ℝ) ^ 7 / 5040 + 1.213816 ^ 9 / 362880 := by
      linarith [hs9, hle, hpow3, hpow5, hpow7, hpow9]
    have hnum : 8 * ((1.213816 : ℝ) - (1.213814 : ℝ) ^ 3 / 6 + 1.213816 ^ 5 / 120 -
        (1.213814 : ℝ) ^ 7 / 5040 + 1.213816 ^ 9 / 362880) < 7.497 := by
      norm_num
    dsimp [ikedaAux]
    rw [hsin_eq]
    linarith [hsin_ub, hnum]
  have hf_7499 : 0 < ikedaAux 7.499 := by
    have hu : 0 ≤ 7.499 - 2 * Real.pi := by linarith [Real.pi_lt_d6]
    have hsin_eq : Real.sin 7.499 = Real.sin (7.499 - 2 * Real.pi) := by
      conv_lhs => rw [show (7.499 : ℝ) = (7.499 - 2 * Real.pi) + 2 * Real.pi by ring]
      rw [Real.sin_add_two_pi]
    have hs7 := sin_ge_taylor7 hu
    have hle : 7.499 - 2 * Real.pi ≤ 1.215816 := by linarith [Real.pi_gt_d6]
    have hge : (1.215814 : ℝ) ≤ 7.499 - 2 * Real.pi := by linarith [Real.pi_lt_d6]
    have hpow3 : (7.499 - 2 * Real.pi) ^ 3 ≤ 1.215816 ^ 3 :=
      pow_le_pow_left₀ hu hle 3
    have hpow5 : (1.215814 : ℝ) ^ 5 ≤ (7.499 - 2 * Real.pi) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hge 5
    have hpow7 : (7.499 - 2 * Real.pi) ^ 7 ≤ 1.215816 ^ 7 :=
      pow_le_pow_left₀ hu hle 7
    have hnum : (7.499 : ℝ) < 8 * (1.215814 - 1.215816 ^ 3 / 6 +
        1.215814 ^ 5 / 120 - 1.215816 ^ 7 / 5040) := by norm_num
    dsimp [ikedaAux]
    rw [hsin_eq]
    linarith
  obtain ⟨x₃, hx₃_mem, hx₃_zero⟩ := intermediate_value_Icc (by norm_num : (7.497 : ℝ) ≤ 7.499)
    ikedaAux_cont.continuousOn ⟨le_of_lt hf_7497, le_of_lt hf_7499⟩
  have hx₃_Ioo : x₃ ∈ Ioo 7.497 7.499 := by
    refine ⟨lt_of_le_of_ne hx₃_mem.1 ?_, lt_of_le_of_ne hx₃_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  -- 3. Existence of x₅ ∈ (7.956, 7.959)
  have hf_7956 : 0 < ikedaAux 7.956 := by
    have hu : 0 ≤ 7.956 - 5 * Real.pi / 2 := by linarith [Real.pi_lt_d6]
    have hsin_eq : Real.sin 7.956 = Real.cos (7.956 - 5 * Real.pi / 2) := by
      conv_lhs =>
        rw [show (7.956 : ℝ) = (7.956 - 5 * Real.pi / 2) + Real.pi / 2 + 2 * Real.pi by ring]
      rw [Real.sin_add_two_pi, Real.sin_add_pi_div_two]
    have hc2 := cos_ge_taylor2 hu
    have hle : 7.956 - 5 * Real.pi / 2 ≤ 0.10202 := by linarith [Real.pi_gt_d6]
    have hsq : (7.956 - 5 * Real.pi / 2) ^ 2 ≤ 0.10202 ^ 2 :=
      pow_le_pow_left₀ hu hle 2
    have hnum : (7.956 : ℝ) < 8 * (1 - 0.10202 ^ 2 / 2) := by norm_num
    dsimp [ikedaAux]
    rw [hsin_eq]
    linarith
  have hf_7959 : ikedaAux 7.959 < 0 := by
    have hu : 0 ≤ 7.959 - 5 * Real.pi / 2 := by linarith [Real.pi_lt_d6]
    have hsin_eq : Real.sin 7.959 = Real.cos (7.959 - 5 * Real.pi / 2) := by
      conv_lhs =>
        rw [show (7.959 : ℝ) = (7.959 - 5 * Real.pi / 2) + Real.pi / 2 + 2 * Real.pi by ring]
      rw [Real.sin_add_two_pi, Real.sin_add_pi_div_two]
    have hc4 := cos_le_taylor4 hu
    have hge : (0.10501 : ℝ) ≤ 7.959 - 5 * Real.pi / 2 := by linarith [Real.pi_lt_d6]
    have hle : 7.959 - 5 * Real.pi / 2 ≤ 0.10502 := by linarith [Real.pi_gt_d6]
    have hsq : (0.10501 : ℝ) ^ 2 ≤ (7.959 - 5 * Real.pi / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    have hpow4 : (7.959 - 5 * Real.pi / 2) ^ 4 ≤ 0.10502 ^ 4 :=
      pow_le_pow_left₀ hu hle 4
    have hnum : 8 * ((1 : ℝ) - 0.10501 ^ 2 / 2 + 0.10502 ^ 4 / 24) < 7.959 := by norm_num
    dsimp [ikedaAux]
    rw [hsin_eq]
    linarith
  obtain ⟨x₅, hx₅_mem, hx₅_zero⟩ := intermediate_value_Icc' (by norm_num : (7.956 : ℝ) ≤ 7.959)
    ikedaAux_cont.continuousOn ⟨le_of_lt hf_7959, le_of_lt hf_7956⟩
  have hx₅_Ioo : x₅ ∈ Ioo 7.956 7.959 := by
    refine ⟨lt_of_le_of_ne hx₅_mem.1 ?_, lt_of_le_of_ne hx₅_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  -- 4. Uniqueness of positive roots via strict monotonicity on each subinterval of (0, 8]
  have hpos_uniq : ∀ x : ℝ, 0 < x → ikedaAux x = 0 → x = x₁ ∨ x = x₃ ∨ x = x₅ := by
    intro x hx0 hxz
    have hx8 : x ≤ 8 := by
      have heq : IsEquilibrium ikedaRHS x := by
        rw [ikeda_isEquilibrium_iff]; dsimp [ikedaAux] at hxz; linarith
      exact (abs_le.mp (ikeda_abs_le_eight_of_isEquilibrium heq)).2
    have hA : ¬ x ≤ Real.pi / 2 := by
      intro hle
      have hs3 := sin_ge_taylor3 (le_of_lt hx0)
      have hpi2 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_d6]
      have hx2 : x ^ 2 ≤ 4 := by nlinarith only [hx0, hle, hpi2]
      have hx3 : x ^ 3 ≤ 4 * x := by nlinarith only [hx0, hx2]
      dsimp [ikedaAux] at hxz
      linarith
    push Not at hA
    by_cases hB : x ≤ Real.pi
    · left
      have hanti : StrictAntiOn ikedaAux (Icc (Real.pi / 2) Real.pi) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          ikedaAux_cont.continuousOn (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        rw [(ikedaAux_deriv t).deriv]
        have hcos : Real.cos t ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt ht.1)
            (by linarith [Real.pi_pos, ht.2])
        linarith
      have hx₁_in : x₁ ∈ Icc (Real.pi / 2) Real.pi :=
        ⟨by linarith [Real.pi_lt_d6, hx₁_Ioo.1], by linarith [Real.pi_gt_d6, hx₁_Ioo.2]⟩
      exact hanti.injOn ⟨le_of_lt hA, hB⟩ hx₁_in (hxz.trans hx₁_zero.symm)
    push Not at hB
    have hC : ¬ x ≤ 2 * Real.pi := by
      intro hle
      have hsin_nonpos : Real.sin x ≤ 0 := by
        have h1 : Real.sin x = -Real.sin (x - Real.pi) := by
          conv_lhs => rw [show x = (x - Real.pi) + Real.pi by ring]
          rw [Real.sin_add_pi]
        have h2 : 0 ≤ Real.sin (x - Real.pi) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith
      dsimp [ikedaAux] at hxz
      linarith
    push Not at hC
    let xm : ℝ := 2 * Real.pi + Real.arccos (1 / 8)
    have hxm_gt : (7.728 : ℝ) < xm := by
      have hc_gt : (1 / 8 : ℝ) < Real.cos 1.445 := by
        have h := cos_ge_taylor6 (x := 1.445) (by norm_num)
        have hnum : (1 / 8 : ℝ) < 1 - 1.445 ^ 2 / 2 + 1.445 ^ 4 / 24 - 1.445 ^ 6 / 720 := by
          norm_num
        linarith
      have harc : (1.445 : ℝ) < Real.arccos (1 / 8) := by
        have h1 : Real.arccos (Real.cos 1.445) = 1.445 :=
          Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d6])
        rw [← h1]
        exact Real.arccos_lt_arccos (by norm_num) hc_gt (Real.cos_le_one _)
      dsimp [xm]
      linarith [Real.pi_gt_d6]
    have hxm_lt : xm < (7.75 : ℝ) := by
      have hc_lt : Real.cos 1.46 < 1 / 8 := by
        have h := cos_le_taylor4 (x := 1.46) (by norm_num)
        have hnum : (1 : ℝ) - 1.46 ^ 2 / 2 + 1.46 ^ 4 / 24 < 1 / 8 := by norm_num
        linarith
      have harc : Real.arccos (1 / 8) < (1.46 : ℝ) := by
        have h1 : Real.arccos (Real.cos 1.46) = 1.46 :=
          Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d6])
        rw [← h1]
        exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc_lt (by norm_num)
      dsimp [xm]
      linarith [Real.pi_lt_d6]
    by_cases hD : x ≤ xm
    · right; left
      have hmono : StrictMonoOn ikedaAux (Icc (2 * Real.pi) xm) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ikedaAux_cont.continuousOn (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        rw [(ikedaAux_deriv t).deriv]
        have hcos_gt : 1 / 8 < Real.cos t := by
          have ht_shift : Real.cos t = Real.cos (t - 2 * Real.pi) := by
            conv_lhs => rw [show t = (t - 2 * Real.pi) + 2 * Real.pi by ring]
            rw [Real.cos_add_two_pi]
          rw [ht_shift]
          have hlt_arc : t - 2 * Real.pi < Real.arccos (1 / 8) := by
            dsimp [xm] at ht; linarith [ht.2]
          have hcos_mono := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.1])
            (Real.arccos_le_pi _) hlt_arc
          rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hcos_mono
        linarith
      have hx₃_in : x₃ ∈ Icc (2 * Real.pi) xm :=
        ⟨by linarith [Real.pi_lt_d6, hx₃_Ioo.1], by linarith [hx₃_Ioo.2]⟩
      exact hmono.injOn ⟨le_of_lt hC, hD⟩ hx₃_in (hxz.trans hx₃_zero.symm)
    · push Not at hD
      right; right
      have hanti : StrictAntiOn ikedaAux (Icc xm 8) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          ikedaAux_cont.continuousOn (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        rw [(ikedaAux_deriv t).deriv]
        have hcos_lt : Real.cos t < 1 / 8 := by
          have ht_shift : Real.cos t = Real.cos (t - 2 * Real.pi) := by
            conv_lhs => rw [show t = (t - 2 * Real.pi) + 2 * Real.pi by ring]
            rw [Real.cos_add_two_pi]
          rw [ht_shift]
          have hgt_arc : Real.arccos (1 / 8) < t - 2 * Real.pi := by
            dsimp [xm] at ht; linarith [ht.1]
          have hcos_mono := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
            (by linarith [ht.2, Real.pi_gt_d6]) hgt_arc
          rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hcos_mono
        linarith
      have hx₅_in : x₅ ∈ Icc xm 8 := ⟨by linarith [hx₅_Ioo.1], by linarith [hx₅_Ioo.2]⟩
      exact hanti.injOn ⟨le_of_lt hD, hx8⟩ hx₅_in (hxz.trans hx₅_zero.symm)
  refine ⟨x₁, x₃, x₅, hx₁_Ioo, hx₃_Ioo, hx₅_Ioo, fun x ↦ ?_⟩
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hx_neg : IsEquilibrium ikedaRHS (-x) := ikeda_isEquilibrium_neg_iff.mpr hx
      rw [ikeda_isEquilibrium_iff] at hx_neg
      have haux : ikedaAux (-x) = 0 := by dsimp [ikedaAux]; linarith
      rcases hpos_uniq (-x) (neg_pos.mpr hneg) haux with h1 | h3 | h5
      · right; right; left; linarith
      · right; right; right; right; left; linarith
      · right; right; right; right; right; right; linarith
    · exact Or.inl rfl
    · rw [ikeda_isEquilibrium_iff] at hx
      have haux : ikedaAux x = 0 := by dsimp [ikedaAux]; linarith
      rcases hpos_uniq x hpos haux with h1 | h3 | h5
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ikeda_isEquilibrium_zero
    · rw [ikeda_isEquilibrium_iff]; dsimp [ikedaAux] at hx₁_zero; linarith
    · rw [ikeda_isEquilibrium_neg_iff, ikeda_isEquilibrium_iff]
      dsimp [ikedaAux] at hx₁_zero; linarith
    · rw [ikeda_isEquilibrium_iff]; dsimp [ikedaAux] at hx₃_zero; linarith
    · rw [ikeda_isEquilibrium_neg_iff, ikeda_isEquilibrium_iff]
      dsimp [ikedaAux] at hx₃_zero; linarith
    · rw [ikeda_isEquilibrium_iff]; dsimp [ikedaAux] at hx₅_zero; linarith
    · rw [ikeda_isEquilibrium_neg_iff, ikeda_isEquilibrium_iff]
      dsimp [ikedaAux] at hx₅_zero; linarith

/-- Linearization coefficient $a = \partial_1 g(x^*, x^*) = -3$ of the Ikeda system. -/
@[expose] def ikedaLinearA : ℝ := -3

/-- Linearization coefficient $b = \partial_2 g(x^*, x^*) = 24 \cos x^*$ of the Ikeda system. -/
@[expose] noncomputable def ikedaLinearB (xStar : ℝ) : ℝ := 24 * Real.cos xStar

/-- Zero-delay stability classification of all seven Ikeda equilibria (Example 5.2, Eqs. (23)–(25)):
for every $\alpha \in (0, 1]$, $x_0 = 0$ and $x_{3,4} \in \pm(7.497, 7.499)$ are unstable at
$\tau_1 = \tau_2 = 0$, whereas $x_{1,2} \in \pm(2.785, 2.787)$ and
$x_{5,6} \in \pm(7.956, 7.959)$ are asymptotically stable at $\tau_1 = \tau_2 = 0$, with
$b = 24 \cos x_1 \in (-22.52, -22.48)$ matching Eq. (25)'s $b \approx -22.4977$. -/
theorem ikeda_zero_delay_stability_classification {α x₁ x₃ x₅ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx₁ : x₁ ∈ Ioo 2.785 2.787) (hx₃ : x₃ ∈ Ioo 7.497 7.499) (hx₅ : x₅ ∈ Ioo 7.956 7.959) :
    ¬ IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB 0) 0 0 ∧
    IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB x₁) 0 0 ∧
    IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB (-x₁)) 0 0 ∧
    ¬ IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB x₃) 0 0 ∧
    ¬ IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB (-x₃)) 0 0 ∧
    IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB x₅) 0 0 ∧
    IsAsymptoticallyStableSpectrum α ikedaLinearA (ikedaLinearB (-x₅)) 0 0 ∧
    ikedaLinearB x₁ ∈ Ioo (-22.52) (-22.48) := by
  have hb1_bounds : ikedaLinearB x₁ ∈ Ioo (-22.52) (-22.48) := by
    have hcos_eq : Real.cos x₁ = -Real.cos (Real.pi - x₁) := by
      rw [Real.cos_pi_sub, neg_neg]
    have hu_nn : 0 ≤ Real.pi - x₁ := by linarith [Real.pi_gt_d6, hx₁.2]
    have hu_ge : (0.354592 : ℝ) ≤ Real.pi - x₁ := by linarith [Real.pi_gt_d6, hx₁.2]
    have hu_le : Real.pi - x₁ ≤ 0.356593 := by linarith [Real.pi_lt_d6, hx₁.1]
    have hc6 := cos_ge_taylor6 hu_nn
    have hc4 := cos_le_taylor4 hu_nn
    have hsq_lo : (0.354592 : ℝ) ^ 2 ≤ (Real.pi - x₁) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hu_ge 2
    have hsq_hi : (Real.pi - x₁) ^ 2 ≤ 0.356593 ^ 2 :=
      pow_le_pow_left₀ hu_nn hu_le 2
    have hpow4_lo : (0.354592 : ℝ) ^ 4 ≤ (Real.pi - x₁) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hu_ge 4
    have hpow4_hi : (Real.pi - x₁) ^ 4 ≤ 0.356593 ^ 4 :=
      pow_le_pow_left₀ hu_nn hu_le 4
    have hpow6_hi : (Real.pi - x₁) ^ 6 ≤ 0.356593 ^ 6 :=
      pow_le_pow_left₀ hu_nn hu_le 6
    have hcos_ub : Real.cos (Real.pi - x₁) ≤
        1 - (0.354592 : ℝ) ^ 2 / 2 + 0.356593 ^ 4 / 24 := by
      linarith
    have hcos_lb : 1 - (0.356593 : ℝ) ^ 2 / 2 + (0.354592 : ℝ) ^ 4 / 24 -
        0.356593 ^ 6 / 720 ≤ Real.cos (Real.pi - x₁) := by
      linarith
    have hnum_lo : (-22.52 : ℝ) < -24 * (1 - (0.354592 : ℝ) ^ 2 / 2 + 0.356593 ^ 4 / 24) := by
      norm_num
    have hnum_hi : -24 * (1 - (0.356593 : ℝ) ^ 2 / 2 + (0.354592 : ℝ) ^ 4 / 24 -
        0.356593 ^ 6 / 720) < (-22.48 : ℝ) := by norm_num
    dsimp [ikedaLinearB]
    rw [hcos_eq]
    refine ⟨?_, ?_⟩ <;> linarith
  have hb3_gt : (8 : ℝ) < ikedaLinearB x₃ := by
    have hcos_eq : Real.cos x₃ = Real.cos (x₃ - 2 * Real.pi) := by
      conv_lhs => rw [show x₃ = (x₃ - 2 * Real.pi) + 2 * Real.pi by ring]
      rw [Real.cos_add_two_pi]
    have hu_nn : 0 ≤ x₃ - 2 * Real.pi := by linarith [Real.pi_lt_d6, hx₃.1]
    have hu_ge : (1.213814 : ℝ) ≤ x₃ - 2 * Real.pi := by linarith [Real.pi_lt_d6, hx₃.1]
    have hu_le : x₃ - 2 * Real.pi ≤ 1.215816 := by linarith [Real.pi_gt_d6, hx₃.2]
    have hc6 := cos_ge_taylor6 hu_nn
    have hsq : (x₃ - 2 * Real.pi) ^ 2 ≤ 1.215816 ^ 2 :=
      pow_le_pow_left₀ hu_nn hu_le 2
    have hpow4 : (1.213814 : ℝ) ^ 4 ≤ (x₃ - 2 * Real.pi) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hu_ge 4
    have hpow6 : (x₃ - 2 * Real.pi) ^ 6 ≤ 1.215816 ^ 6 :=
      pow_le_pow_left₀ hu_nn hu_le 6
    have hcos_lb : 1 - 1.215816 ^ 2 / 2 + 1.213814 ^ 4 / 24 - 1.215816 ^ 6 / 720 ≤
        Real.cos (x₃ - 2 * Real.pi) := by linarith
    have hnum : (8 : ℝ) < 24 * (1 - 1.215816 ^ 2 / 2 +
        1.213814 ^ 4 / 24 - 1.215816 ^ 6 / 720) := by norm_num
    dsimp [ikedaLinearB]
    rw [hcos_eq]
    linarith
  have hb5_lt : ikedaLinearB x₅ < 0 := by
    have hcos_eq : Real.cos x₅ = -Real.sin (x₅ - 5 * Real.pi / 2) := by
      conv_lhs => rw [show x₅ = (x₅ - 5 * Real.pi / 2) + Real.pi / 2 + 2 * Real.pi by ring]
      rw [Real.cos_add_two_pi, Real.cos_add_pi_div_two]
    have hu_nn : 0 ≤ x₅ - 5 * Real.pi / 2 := by linarith [Real.pi_lt_d6, hx₅.1]
    have hu_ge : (0.10201 : ℝ) ≤ x₅ - 5 * Real.pi / 2 := by linarith [Real.pi_lt_d6, hx₅.1]
    have hu_le : x₅ - 5 * Real.pi / 2 ≤ 0.10502 := by linarith [Real.pi_gt_d6, hx₅.2]
    have hs3 := sin_ge_taylor3 hu_nn
    have hpow3 : (x₅ - 5 * Real.pi / 2) ^ 3 ≤ 0.10502 ^ 3 :=
      pow_le_pow_left₀ hu_nn hu_le 3
    have hsin_lb : 0.10201 - 0.10502 ^ 3 / 6 ≤ Real.sin (x₅ - 5 * Real.pi / 2) := by linarith
    have hnum : -24 * (0.10201 - 0.10502 ^ 3 / 6) < (0 : ℝ) := by norm_num
    dsimp [ikedaLinearB]
    rw [hcos_eq]
    linarith
  have hb_neg_eq : ∀ y : ℝ, ikedaLinearB (-y) = ikedaLinearB y := fun y ↦ by
    simp [ikedaLinearB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hb1_bounds⟩
  · refine zero_delay_not_asymptotically_stable_of_nonneg hα0 ?_
    simp [ikedaLinearA, ikedaLinearB]
    norm_num
  · refine zero_delay_asymptotically_stable hα0 hα1 ?_
    dsimp [ikedaLinearA]; linarith [hb1_bounds.2]
  · rw [hb_neg_eq]; refine zero_delay_asymptotically_stable hα0 hα1 ?_
    dsimp [ikedaLinearA]; linarith [hb1_bounds.2]
  · refine zero_delay_not_asymptotically_stable_of_nonneg hα0 ?_
    dsimp [ikedaLinearA]; linarith
  · rw [hb_neg_eq]; refine zero_delay_not_asymptotically_stable_of_nonneg hα0 ?_
    dsimp [ikedaLinearA]; linarith
  · refine zero_delay_asymptotically_stable hα0 hα1 ?_
    dsimp [ikedaLinearA]; linarith
  · rw [hb_neg_eq]; refine zero_delay_asymptotically_stable hα0 hα1 ?_
    dsimp [ikedaLinearA]; linarith

end Papers.arxiv_1806_07958

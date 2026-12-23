/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.LocalIndependence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Existence of compensators

Section E of the supplementary material of arXiv:1802.10163v2: if a process `Z` has a
compensator with respect to a filtration `𝓕` of the form `Λ₀ + ∫₀ᵗ λ_s ds`, then
`Λ₀ + ∫₀ᵗ E(λ_s ∣ 𝓖_s) ds` is a compensator of `Z` with respect to a smaller filtration `𝓖`
(the innovation theorem, `exists_isCompensator_of_condExp_density`), and the resulting
criterion for local independence, Proposition E.1 (`locallyIndependent_of_condExp_density`).

The time integral `∫₀ᵗ h_s ds` of a path `h : ℝ≥0 → ℝ` is written as the interval integral
`∫ s in (0 : ℝ)..t, h s.toNNReal` over `ℝ`, since Mathlib has no Lebesgue measure on `ℝ≥0`.

The source does not give a proof of Proposition E.1 but derives it from the discussion that
precedes it, where the martingale property is stated to be clear. The proof given here is:
the optional projection onto `𝓖` of the `𝓕`-martingale `E(Z_t ∣ 𝓕_t) - Λ₀ - ∫₀ᵗ λ_s ds` is a
`𝓖`-martingale, and `E(∫₀ᵗ λ_s ds ∣ 𝓖_t) - ∫₀ᵗ E(λ_s ∣ 𝓖_s) ds` is a `𝓖`-martingale by
Fubini's theorem. Predictability follows from continuity of the paths, after the density has
been set to zero on the null set of sample points where its path is not integrable. That null
set belongs to the smaller filtration because the filtration is complete.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

open MeasureTheory Filter
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Lebesgue measure on `(0, ∞)`. -/
local notation "ν₀" => (Measure.restrict volume (Set.Ioi (0 : ℝ)) : Measure ℝ)

/-! ### Martingales and smaller filtrations -/

/-- The optional projection of a martingale onto a smaller filtration is a martingale. -/
theorem martingale_condExp_of_le {ι : Type*} [Preorder ι] [IsFiniteMeasure μ]
    {𝓖 𝓕 : Filtration ι mΩ} (h : 𝓖 ≤ 𝓕) {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 μ) :
    Martingale (fun t => μ[M t | 𝓖 t]) 𝓖 μ := by
  refine ⟨fun t => stronglyMeasurable_condExp, fun i j hij => ?_⟩
  calc μ[μ[M j | 𝓖 j] | 𝓖 i] =ᵐ[μ] μ[M j | 𝓖 i] :=
        condExp_condExp_of_le (𝓖.mono hij) (𝓖.le j)
    _ =ᵐ[μ] μ[μ[M j | 𝓕 i] | 𝓖 i] := (condExp_condExp_of_le (h i) (𝓕.le i)).symm
    _ =ᵐ[μ] μ[M i | 𝓖 i] := condExp_congr_ae (hM.2 i j hij)

/-- If `Λ` is adapted to `𝓖` and the increments of `L - Λ` have mean zero on the sets of `𝓖`,
then `E(L_t ∣ 𝓖_t) - Λ_t` is a `𝓖`-martingale. The process `L` is not assumed to be
adapted. -/
theorem martingale_condExp_sub_of_setIntegral_eq {ι : Type*} [Preorder ι] [IsFiniteMeasure μ]
    {𝓖 : Filtration ι mΩ} {L Λ : ι → Ω → ℝ} (hL : ∀ t, Integrable (L t) μ)
    (hΛ : ∀ t, Integrable (Λ t) μ) (hΛa : StronglyAdapted 𝓖 Λ)
    (hset : ∀ i j, i ≤ j → ∀ G, MeasurableSet[𝓖 i] G →
      ∫ ω in G, (L j ω - Λ j ω) ∂μ = ∫ ω in G, (L i ω - Λ i ω) ∂μ) :
    Martingale (fun t => μ[L t | 𝓖 t] - Λ t) 𝓖 μ := by
  refine ⟨fun t => stronglyMeasurable_condExp.sub (hΛa t), fun i j hij => ?_⟩
  have hkey : μ[L i - Λ i | 𝓖 i] =ᵐ[μ] μ[L j - Λ j | 𝓖 i] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le i) ((hL j).sub (hΛ j))
      (fun G _ _ => integrable_condExp.integrableOn) (fun G hG _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp (𝓖.le i) ((hL i).sub (hΛ i)) hG]
    exact (hset i j hij G hG).symm
  have h1 : μ[μ[L j | 𝓖 j] - Λ j | 𝓖 i] =ᵐ[μ] μ[μ[L j | 𝓖 j] | 𝓖 i] - μ[Λ j | 𝓖 i] :=
    condExp_sub integrable_condExp (hΛ j) _
  have h2 : μ[μ[L j | 𝓖 j] | 𝓖 i] =ᵐ[μ] μ[L j | 𝓖 i] :=
    condExp_condExp_of_le (𝓖.mono hij) (𝓖.le j)
  have h3 : μ[L j - Λ j | 𝓖 i] =ᵐ[μ] μ[L j | 𝓖 i] - μ[Λ j | 𝓖 i] :=
    condExp_sub (hL j) (hΛ j) _
  have h4 : μ[L i - Λ i | 𝓖 i] =ᵐ[μ] μ[L i | 𝓖 i] - μ[Λ i | 𝓖 i] :=
    condExp_sub (hL i) (hΛ i) _
  have h5 : μ[Λ i | 𝓖 i] = Λ i := condExp_of_stronglyMeasurable (𝓖.le i) (hΛa i) (hΛ i)
  rw [h5] at h4
  change μ[μ[L j | 𝓖 j] - Λ j | 𝓖 i] =ᵐ[μ] μ[L i | 𝓖 i] - Λ i
  filter_upwards [hkey, h1, h2, h3, h4] with ω e0 e1 e2 e3 e4
  simp only [Pi.sub_apply] at e1 e3 e4 ⊢
  rw [e1, e2]
  linarith

/-- The innovation theorem in abstract form: if `E(Z_t ∣ 𝓕_t) - L_t` is an `𝓕`-martingale,
`𝓖` is a smaller filtration, `Λ` is adapted to `𝓖`, and the increments of `L - Λ` have mean
zero on the sets of `𝓖`, then `E(Z_t ∣ 𝓖_t) - Λ_t` is a `𝓖`-martingale. -/
theorem martingale_condExp_sub_of_le {ι : Type*} [Preorder ι] [IsFiniteMeasure μ]
    {𝓖 𝓕 : Filtration ι mΩ} (h𝓖𝓕 : 𝓖 ≤ 𝓕) {Z L Λ : ι → Ω → ℝ}
    (hmart : Martingale (fun t => μ[Z t | 𝓕 t] - L t) 𝓕 μ) (hL : ∀ t, Integrable (L t) μ)
    (hΛ : ∀ t, Integrable (Λ t) μ) (hΛa : StronglyAdapted 𝓖 Λ)
    (hset : ∀ i j, i ≤ j → ∀ G, MeasurableSet[𝓖 i] G →
      ∫ ω in G, (L j ω - Λ j ω) ∂μ = ∫ ω in G, (L i ω - Λ i ω) ∂μ) :
    Martingale (fun t => μ[Z t | 𝓖 t] - Λ t) 𝓖 μ := by
  have hPQ := (martingale_condExp_of_le h𝓖𝓕 hmart).add
    (martingale_condExp_sub_of_setIntegral_eq hL hΛ hΛa hset)
  have hN : ∀ t, μ[Z t | 𝓖 t] - Λ t =ᵐ[μ]
      μ[μ[Z t | 𝓕 t] - L t | 𝓖 t] + (μ[L t | 𝓖 t] - Λ t) := by
    intro t
    have h1 : μ[μ[Z t | 𝓕 t] | 𝓖 t] =ᵐ[μ] μ[Z t | 𝓖 t] :=
      condExp_condExp_of_le (h𝓖𝓕 t) (𝓕.le t)
    have h2 : μ[μ[Z t | 𝓕 t] - L t | 𝓖 t] =ᵐ[μ] μ[μ[Z t | 𝓕 t] | 𝓖 t] - μ[L t | 𝓖 t] :=
      condExp_sub integrable_condExp (hL t) _
    filter_upwards [h1, h2] with ω e1 e2
    simp only [Pi.sub_apply, Pi.add_apply] at e2 ⊢
    rw [e2, e1]
    ring
  refine ⟨fun t => stronglyMeasurable_condExp.sub (hΛa t), fun i j hij => ?_⟩
  exact ((condExp_congr_ae (hN j)).trans (hPQ.2 i j hij)).trans (hN i).symm

/-! ### Time integrals -/

/-- On `[a, b]` with `0 ≤ a`, integrating with respect to Lebesgue measure on `(0, ∞)` is the
same as integrating with respect to Lebesgue measure. -/
private theorem intervalIntegral_restrict_Ioi (h : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : ∫ s in a..b, h s ∂ν₀ = ∫ s in a..b, h s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 fun x (hx : x ∈ Set.Ioc a b) => lt_of_le_of_lt ha hx.1]

/-- The primitive of a path that is integrable on `(0, ∞)` is continuous. -/
private theorem continuous_primitive_nnreal {h : ℝ → ℝ} (hint : IntegrableOn h (Set.Ioi 0)) :
    Continuous fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t, h s := by
  have hc := (intervalIntegral.continuous_primitive (μ := ν₀)
    (fun _ _ => Integrable.intervalIntegrable hint) 0).comp NNReal.continuous_coe
  refine hc.congr fun t => ?_
  exact intervalIntegral_restrict_Ioi h le_rfl t.coe_nonneg

/-- The total variation of the primitive of a path that is integrable on `(0, ∞)` is at most
the integral of the absolute value of the path. -/
private theorem eVariationOn_primitive_le {h : ℝ → ℝ} (hint : IntegrableOn h (Set.Ioi 0))
    (c : ℝ) :
    eVariationOn (fun t : ℝ≥0 => c + ∫ s in (0 : ℝ)..t, h s) Set.univ ≤
      ENNReal.ofReal (∫ s in Set.Ioi 0, ‖h s‖) := by
  have hn : Integrable (fun s => ‖h s‖) ν₀ := Integrable.norm hint
  have hI : ∀ a b : ℝ, IntervalIntegrable h ν₀ a b :=
    fun _ _ => Integrable.intervalIntegrable hint
  have hIa : ∀ a b : ℝ, IntervalIntegrable (fun s => ‖h s‖) ν₀ a b :=
    fun _ _ => Integrable.intervalIntegrable hn
  have hJ0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ ∫ s in (0 : ℝ)..t, ‖h s‖ ∂ν₀ :=
    fun t ht => intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  have hJle : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, ‖h s‖ ∂ν₀ ≤ ∫ s in Set.Ioi 0, ‖h s‖ := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_le_integral hn (ae_of_all _ fun _ => norm_nonneg _)
  have hstep : ∀ a b : ℝ≥0, a ≤ b →
      |(c + ∫ s in (0 : ℝ)..b, h s) - (c + ∫ s in (0 : ℝ)..a, h s)| ≤
        (∫ s in (0 : ℝ)..b, ‖h s‖ ∂ν₀) - ∫ s in (0 : ℝ)..a, ‖h s‖ ∂ν₀ := by
    intro a b hab
    rw [add_sub_add_left_eq_sub, ← intervalIntegral_restrict_Ioi h le_rfl b.coe_nonneg,
      ← intervalIntegral_restrict_Ioi h le_rfl a.coe_nonneg,
      intervalIntegral.integral_interval_sub_left (hI _ _) (hI _ _),
      intervalIntegral.integral_interval_sub_left (hIa _ _) (hIa _ _)]
    exact intervalIntegral.abs_integral_le_integral_abs (NNReal.coe_le_coe.2 hab)
  rw [eVariationOn]
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, -⟩ := p
  calc ∑ i ∈ Finset.range n, edist (c + ∫ s in (0 : ℝ)..(u (i + 1)), h s)
        (c + ∫ s in (0 : ℝ)..(u i), h s)
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
        ((∫ s in (0 : ℝ)..(u (i + 1)), ‖h s‖ ∂ν₀) - ∫ s in (0 : ℝ)..(u i), ‖h s‖ ∂ν₀) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hstep _ _ (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
        ((∫ s in (0 : ℝ)..(u (i + 1)), ‖h s‖ ∂ν₀) - ∫ s in (0 : ℝ)..(u i), ‖h s‖ ∂ν₀)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        exact fun i _ => (abs_nonneg _).trans (hstep _ _ (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal ((∫ s in (0 : ℝ)..(u n), ‖h s‖ ∂ν₀) -
        ∫ s in (0 : ℝ)..(u 0), ‖h s‖ ∂ν₀) := by
        rw [Finset.sum_range_sub fun i => ∫ s in (0 : ℝ)..(u i), ‖h s‖ ∂ν₀]
    _ ≤ ENNReal.ofReal (∫ s in Set.Ioi 0, ‖h s‖) :=
        ENNReal.ofReal_le_ofReal (by
          linarith [hJle (u n) (u n).coe_nonneg, hJ0 (u 0) (u 0).coe_nonneg])

section Fubini

variable [IsFiniteMeasure μ] {f : ℝ → Ω → ℝ}

/-- Joint integrability on `(0, ∞) × Ω` gives joint integrability on `G × S` for `S ⊆ (0, ∞)`,
with the factors in the opposite order. -/
private theorem integrable_swap_restrict (hf : Integrable (Function.uncurry f) (Measure.prod ν₀ μ))
    {S : Set ℝ} (hS : S ⊆ Set.Ioi 0) (G : Set Ω) :
    Integrable (Function.uncurry fun ω s => f s ω)
      ((μ.restrict G).prod (volume.restrict S)) := by
  have h1 := hf.swap
  exact h1.mono_measure
    (Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hS le_rfl))

/-- The time integral of a jointly integrable process is integrable. -/
private theorem integrable_primitive (hf : Integrable (Function.uncurry f) (Measure.prod ν₀ μ))
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω => c + ∫ s in (0 : ℝ)..t, f s ω) μ := by
  have h := (integrable_swap_restrict hf (Set.Ioc_subset_Ioi_self : Set.Ioc 0 t ⊆ Set.Ioi 0)
    Set.univ).integral_prod_left
  rw [Measure.restrict_univ] at h
  simp only [intervalIntegral.integral_of_le ht]
  exact (integrable_const c).add h

/-- The integral over a set `G` of a jointly integrable process is integrable in time. -/
private theorem intervalIntegrable_setIntegral
    (hf : Integrable (Function.uncurry f) (Measure.prod ν₀ μ)) (G : Set Ω) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => ∫ ω in G, f s ω ∂μ) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    (integrable_swap_restrict hf Set.Ioc_subset_Ioi_self G).integral_prod_right

/-- Fubini's theorem for the time integral and the integral over a set `G`. -/
private theorem setIntegral_primitive (hf : Integrable (Function.uncurry f) (Measure.prod ν₀ μ))
    (G : Set Ω) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω in G, (∫ s in (0 : ℝ)..t, f s ω) ∂μ = ∫ s in (0 : ℝ)..t, (∫ ω in G, f s ω ∂μ) := by
  simp only [intervalIntegral.integral_of_le ht]
  exact integral_integral_swap (integrable_swap_restrict hf Set.Ioc_subset_Ioi_self G)

/-- If the integrals over `G` of two jointly integrable processes `f` and `g` agree at almost
all times in `(a, b]`, then the integrals over `G` of the difference of their time integrals
agree at the times `a` and `b`. -/
private theorem setIntegral_primitive_sub_eq {g : ℝ → Ω → ℝ}
    (hf : Integrable (Function.uncurry f) (Measure.prod ν₀ μ))
    (hg : Integrable (Function.uncurry g) (Measure.prod ν₀ μ)) (G : Set Ω) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b)
    (h : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioc a b →
      ∫ ω in G, f s ω ∂μ = ∫ ω in G, g s ω ∂μ) (c : ℝ) :
    ∫ ω in G, ((c + ∫ s in (0 : ℝ)..b, f s ω) - (c + ∫ s in (0 : ℝ)..b, g s ω)) ∂μ =
      ∫ ω in G, ((c + ∫ s in (0 : ℝ)..a, f s ω) - (c + ∫ s in (0 : ℝ)..a, g s ω)) ∂μ := by
  have key : ∀ t : ℝ, 0 ≤ t →
      ∫ ω in G, ((c + ∫ s in (0 : ℝ)..t, f s ω) - (c + ∫ s in (0 : ℝ)..t, g s ω)) ∂μ =
        (∫ s in (0 : ℝ)..t, (∫ ω in G, f s ω ∂μ)) - ∫ s in (0 : ℝ)..t, (∫ ω in G, g s ω ∂μ) := by
    intro t ht
    rw [← setIntegral_primitive hf G ht, ← setIntegral_primitive hg G ht,
      ← integral_sub ((integrable_primitive hf 0 ht).integrableOn.congr_fun_ae
        (ae_of_all _ fun ω => zero_add _))
        ((integrable_primitive hg 0 ht).integrableOn.congr_fun_ae
          (ae_of_all _ fun ω => zero_add _))]
    simp only [add_sub_add_left_eq_sub]
  have hb : 0 ≤ b := ha.trans hab
  have e1 := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_setIntegral hf G hb) (intervalIntegrable_setIntegral hf G ha)
  have e2 := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_setIntegral hg G hb) (intervalIntegrable_setIntegral hg G ha)
  have e3 : ∫ s in a..b, (∫ ω in G, f s ω ∂μ) = ∫ s in a..b, (∫ ω in G, g s ω ∂μ) :=
    intervalIntegral.integral_congr_ae (by rw [Set.uIoc_of_le hab]; exact h)
  rw [key b hb, key a ha]
  linarith

end Fubini

/-! ### The innovation theorem and Proposition E.1 -/

/-- The process `m` in real time, set to zero at the sample points outside `E`. -/
private noncomputable def cut (E : Set Ω) (m : ℝ≥0 → Ω → ℝ) (s : ℝ) : Ω → ℝ :=
  E.indicator fun ω => m s.toNNReal ω

/-- A jointly integrable process has integrable paths outside a measurable null set. -/
private theorem exists_measurableSet_integrableOn [IsFiniteMeasure μ] {f : ℝ → Ω → ℝ}
    (hmeas : Measurable (Function.uncurry f))
    (hf : Integrable (Function.uncurry f) (Measure.prod ν₀ μ)) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧
      ∀ ω ∈ E, IntegrableOn (fun s => f s ω) (Set.Ioi 0) := by
  refine ⟨{ω | Integrable (fun s => f s ω) ν₀}, ?_, ?_, fun ω hω => hω⟩
  · exact measurableSet_integrable (f := fun ω s => f s ω)
      (hmeas.comp measurable_swap).stronglyMeasurable
  · exact mem_ae_iff.1 hf.prod_left_ae

/-- A process with right-continuous paths and measurable coordinates whose absolute value has
finite expected time integral is jointly integrable. -/
theorem integrable_of_rightContinuous_of_lintegral_lt_top [SFinite μ] {lam : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (lam t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => lam s ω) (Set.Ici t) t)
    (hint : ∫⁻ ω, (∫⁻ s in Set.Ioi (0 : ℝ), ‖lam s.toNNReal ω‖ₑ) ∂μ < ⊤) :
    Integrable (fun p : ℝ × Ω => lam p.1.toNNReal p.2) (Measure.prod ν₀ μ) := by
  have h1 : Measurable (Function.uncurry fun (s : ℝ) ω => lam s.toNNReal ω) :=
    measurable_uncurry_of_rightContinuous (fun s => hmeas _)
      (fun ω s => continuousWithinAt_Ici_comp (hrc ω) continuous_real_toNNReal
        (fun _ _ h => Real.toNNReal_le_toNNReal h) s)
  have h2 : ∫⁻ p : ℝ × Ω, ‖lam p.1.toNNReal p.2‖ₑ ∂(Measure.prod ν₀ μ) =
      ∫⁻ ω, (∫⁻ s in Set.Ioi (0 : ℝ), ‖lam s.toNNReal ω‖ₑ) ∂μ :=
    lintegral_prod_symm' _ h1.eNorm
  refine ⟨h1.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  rw [h2]
  exact hint

/-- **The innovation theorem** (Section E). Let `𝓗 ≤ 𝓖 ≤ 𝓕` be filtrations such that `𝓗`
contains the measurable sets of measure zero, and let `Z` be a process such that
`E(Z_t ∣ 𝓕_t) - Λ₀ - ∫₀ᵗ λ_s ds` is an `𝓕`-martingale for a jointly integrable process `λ`.
If there is a right-continuous `𝓗`-adapted process `m` with `m_t = E(λ_t ∣ 𝓖_t)` almost surely
for all `t`, then `Z` has a compensator with respect to `𝓖` that is `𝓗`-predictable, namely
`Λ₀ + ∫₀ᵗ m_s ds` with `m` set to zero on a null set. -/
theorem exists_isCompensator_of_condExp_density [IsFiniteMeasure μ]
    {𝓗 𝓖 𝓕 : Filtration ℝ≥0 mΩ} (h𝓗𝓖 : 𝓗 ≤ 𝓖) (h𝓖𝓕 : 𝓖 ≤ 𝓕)
    (hnull : ∀ N : Set Ω, MeasurableSet N → μ N = 0 → MeasurableSet[𝓗 0] N)
    {Z : ℝ≥0 → Ω → ℝ} {Λ₀ : ℝ} {lam m : ℝ≥0 → Ω → ℝ}
    (hmart : Martingale
      (fun t => μ[Z t | 𝓕 t] - fun ω => Λ₀ + ∫ s in (0 : ℝ)..t, lam s.toNNReal ω) 𝓕 μ)
    (hlam : Integrable (fun p : ℝ × Ω => lam p.1.toNNReal p.2) (Measure.prod ν₀ μ))
    (hm_adapted : StronglyAdapted 𝓗 m)
    (hm_rc : ∀ ω t, ContinuousWithinAt (fun s => m s ω) (Set.Ici t) t)
    (hm : ∀ t, m t =ᵐ[μ] μ[lam t | 𝓖 t]) :
    ∃ Λ : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓗 Λ ∧ IsCompensator 𝓖 μ Z Λ := by
  have hlam' : Integrable (Function.uncurry fun (s : ℝ) ω => lam s.toNNReal ω)
      (Measure.prod ν₀ μ) := hlam
  have hmono : Monotone Real.toNNReal := fun _ _ h => Real.toNNReal_le_toNNReal h
  -- the `𝓗`-adapted version of the optional projection is jointly measurable and integrable
  have hm_meas : Measurable (Function.uncurry fun (s : ℝ) ω => m s.toNNReal ω) :=
    measurable_uncurry_of_rightContinuous
      (fun s => ((hm_adapted _).mono (𝓗.le _)).measurable)
      (fun ω s => continuousWithinAt_Ici_comp (hm_rc ω) continuous_real_toNNReal hmono s)
  have hm_int : Integrable (Function.uncurry fun (s : ℝ) ω => m s.toNNReal ω)
      (Measure.prod ν₀ μ) := by
    have h1 : ∀ s : ℝ, ∫⁻ ω, ‖m s.toNNReal ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖lam s.toNNReal ω‖ₑ ∂μ := by
      intro s
      have e : ∫⁻ ω, ‖m s.toNNReal ω‖ₑ ∂μ =
          ∫⁻ ω, ‖(μ[lam s.toNNReal | 𝓖 s.toNNReal]) ω‖ₑ ∂μ :=
        lintegral_congr_ae ((hm s.toNNReal).mono fun ω h => by simp only [h])
      rw [e]
      by_cases hi : Integrable (lam s.toNNReal) μ
      · have h : eLpNorm (μ[lam s.toNNReal | 𝓖 s.toNNReal]) 1 μ ≤
            eLpNorm (lam s.toNNReal) 1 μ := eLpNorm_condExp_le_eLpNorm _ le_rfl
        rwa [eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable] at h
      · simp [condExp_of_not_integrable hi]
    have h2 : ∫⁻ p : ℝ × Ω, ‖m p.1.toNNReal p.2‖ₑ ∂(Measure.prod ν₀ μ) =
        ∫⁻ s, ∫⁻ ω, ‖m s.toNNReal ω‖ₑ ∂μ ∂ν₀ :=
      lintegral_prod _ hm_meas.eNorm.aemeasurable
    have h3 : ∫⁻ p : ℝ × Ω, ‖lam p.1.toNNReal p.2‖ₑ ∂(Measure.prod ν₀ μ) =
        ∫⁻ s, ∫⁻ ω, ‖lam s.toNNReal ω‖ₑ ∂μ ∂ν₀ :=
      lintegral_prod _ hlam.aestronglyMeasurable.eNorm
    refine ⟨hm_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
    change ∫⁻ p : ℝ × Ω, ‖m p.1.toNNReal p.2‖ₑ ∂(Measure.prod ν₀ μ) < ⊤
    rw [h2]
    refine lt_of_le_of_lt (lintegral_mono fun s => h1 s) ?_
    rw [← h3]
    exact hasFiniteIntegral_iff_eNorm.1 hlam.hasFiniteIntegral
  -- set the version to zero on the null set where its path is not integrable
  obtain ⟨E, hE, hE0, hEint⟩ := exists_measurableSet_integrableOn hm_meas hm_int
  have hEae : ∀ᵐ ω ∂μ, ω ∈ E := mem_ae_iff.2 hE0
  have hmt_int : Integrable (Function.uncurry (cut E m)) (Measure.prod ν₀ μ) := by
    have h : Function.uncurry (cut E m) =
        (Prod.snd ⁻¹' E).indicator (Function.uncurry fun (s : ℝ) ω => m s.toNNReal ω) := by
      ext ⟨s, ω⟩
      rfl
    rw [h]
    exact hm_int.indicator (measurable_snd hE)
  have hmt_path : ∀ ω, IntegrableOn (fun s => cut E m s ω) (Set.Ioi 0) := by
    intro ω
    by_cases hω : ω ∈ E
    · simpa only [cut, Set.indicator_of_mem hω] using hEint ω hω
    · simpa only [cut, Set.indicator_of_notMem hω] using integrableOn_zero
  have hmt_ae : ∀ s : ℝ, cut E m s =ᵐ[μ] m s.toNNReal := fun s => by
    filter_upwards [hEae] with ω hω
    simp only [cut, Set.indicator_of_mem hω]
  -- the candidate compensator is adapted to `𝓗` and has continuous paths
  have hΛ_adapted : StronglyAdapted 𝓗
      fun (t : ℝ≥0) ω => Λ₀ + ∫ s in (0 : ℝ)..t, cut E m s ω := by
    intro t
    have hEt : MeasurableSet[𝓗 t] E :=
      (𝓗.mono (zero_le (a := t)) _ (hnull Eᶜ hE.compl hE0)).of_compl
    have hk := @measurable_uncurry_indicator Ω (𝓗 t)
      (fun (s : ℝ) ω => m (min s.toNNReal t) ω)
      (@measurable_uncurry_of_rightContinuous Ω (𝓗 t)
        (fun (s : ℝ) ω => m (min s.toNNReal t) ω)
        (fun s => ((hm_adapted _).mono (𝓗.mono (min_le_right _ _))).measurable)
        (fun ω s => continuousWithinAt_Ici_comp (hm_rc ω)
          (continuous_real_toNNReal.min continuous_const)
          (fun _ _ h => min_le_min_right t (hmono h)) s)) E hEt
    have hI := @measurable_intervalIntegral_of_measurable_uncurry Ω (𝓗 t) _ hk t t.coe_nonneg
    have heq : (fun ω => Λ₀ + ∫ s in (0 : ℝ)..t, cut E m s ω) =
        fun ω => Λ₀ + ∫ s in (0 : ℝ)..t, E.indicator (fun ω => m (min s.toNNReal t) ω) ω := by
      funext ω
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      have hmin : min s.toNNReal t = s.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)
      simp only [cut, hmin]
    change StronglyMeasurable[𝓗 t] fun ω => Λ₀ + ∫ s in (0 : ℝ)..t, cut E m s ω
    rw [heq]
    exact (measurable_const.add hI).stronglyMeasurable
  have hΛ_cont : ∀ ω, Continuous fun t : ℝ≥0 => Λ₀ + ∫ s in (0 : ℝ)..t, cut E m s ω :=
    fun ω => continuous_const.add (continuous_primitive_nnreal (hmt_path ω))
  have hΛ_pred : IsStronglyPredictable 𝓗
      fun (t : ℝ≥0) ω => Λ₀ + ∫ s in (0 : ℝ)..t, cut E m s ω :=
    isStronglyPredictable_of_continuous hΛ_adapted hΛ_cont
  refine ⟨_, hΛ_pred, isStronglyPredictable_of_le h𝓗𝓖 hΛ_pred, ?_, ?_⟩
  · -- finite and integrable variation
    exact hasIntegrableVariation_def.2 ⟨fun ω => ∫ s in Set.Ioi 0, ‖cut E m s ω‖,
      hmt_int.integral_norm_prod_right, fun ω => eVariationOn_primitive_le (hmt_path ω) Λ₀⟩
  · -- the martingale property
    refine martingale_condExp_sub_of_le h𝓖𝓕 hmart
      (fun t => integrable_primitive hlam' Λ₀ t.coe_nonneg)
      (fun t => integrable_primitive hmt_int Λ₀ t.coe_nonneg)
      (fun t => (hΛ_adapted t).mono (h𝓗𝓖 t)) ?_
    intro i j hij G hG
    refine setIntegral_primitive_sub_eq hlam' hmt_int G i.coe_nonneg
      (NNReal.coe_le_coe.2 hij) ?_ Λ₀
    have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioi (0 : ℝ) →
        Integrable (fun ω => lam s.toNNReal ω) μ :=
      (ae_restrict_iff' measurableSet_Ioi).1 hlam'.prod_right_ae
    filter_upwards [hae] with s hs hsij
    have hs0 : 0 < s := lt_of_le_of_lt i.coe_nonneg hsij.1
    have hi : i ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le hs0.le).2 hsij.1.le
    calc ∫ ω in G, lam s.toNNReal ω ∂μ
        = ∫ ω in G, (μ[lam s.toNNReal | 𝓖 s.toNNReal]) ω ∂μ :=
          (setIntegral_condExp (𝓖.le _) (hs hs0) (𝓖.mono hi G hG)).symm
      _ = ∫ ω in G, m s.toNNReal ω ∂μ := integral_congr_ae (ae_restrict_of_ae (hm _).symm)
      _ = ∫ ω in G, cut E m s ω ∂μ := integral_congr_ae (ae_restrict_of_ae (hmt_ae s).symm)

/-- **Proposition E.1**. Assume that `X^β` has a compensator with respect to the filtration
`F^V` of the form `Λ_t^{V,β} = Λ₀ + ∫₀ᵗ λ_s ds` for an integrable right-continuous process `λ`
and a deterministic constant `Λ₀`. Then `X^β` is locally independent of `X^A` given `X^C` if
the optional projection `E(λ_t ∣ F_t^{A ∪ C})` has an `F^C`-adapted version: a right-continuous
`F^C`-adapted process `m` with `m_t = E(λ_t ∣ F_t^{A ∪ C})` almost surely for all `t`. -/
theorem locallyIndependent_of_condExp_density {V : Type u} {X : V → ℝ≥0 → Ω → ℝ}
    {hX : ∀ α t, Measurable (X α t)} [IsFiniteMeasure μ] {β : V} {A C : Set V} {Λ₀ : ℝ}
    {lam : ℝ≥0 → Ω → ℝ}
    (hcomp : IsCompensator (filtration hX μ Set.univ) μ (X β)
      fun t ω => Λ₀ + ∫ s in (0 : ℝ)..t, lam s.toNNReal ω)
    (hlam_meas : ∀ t, Measurable (lam t))
    (hlam_rc : ∀ ω t, ContinuousWithinAt (fun s => lam s ω) (Set.Ici t) t)
    (hlam_int : ∫⁻ ω, (∫⁻ s in Set.Ioi (0 : ℝ), ‖lam s.toNNReal ω‖ₑ) ∂μ < ⊤)
    {m : ℝ≥0 → Ω → ℝ} (hm_adapted : StronglyAdapted (filtration hX μ C) m)
    (hm_rc : ∀ ω t, ContinuousWithinAt (fun s => m s ω) (Set.Ici t) t)
    (hm : ∀ t, m t =ᵐ[μ] μ[lam t | filtration hX μ (A ∪ C) t]) :
    LocallyIndependent hX μ A {β} C := by
  refine locallyIndependent_iff.2 ?_
  rintro _ rfl
  exact exists_isCompensator_of_condExp_density (filtration_mono Set.subset_union_right)
    (filtration_mono (Set.subset_univ _))
    (fun N hN h0 => measurableSet_filtration_of_null C 0 hN h0) hcomp.martingale
    (integrable_of_rightContinuous_of_lintegral_lt_top hlam_meas hlam_rc hlam_int)
    hm_adapted hm_rc hm

end

end Papers.arxiv_1802_10163

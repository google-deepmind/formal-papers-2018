module

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Papers.arxiv_1809_05251.RestrictedClass
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Coefficient Estimates for Harmonic Mappings with Restricted Analytic Part

Formalizes Lemmas 1.1--1.2, Theorem 2.1,
and Corollary 2.1 of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic
univalent mappings with a restricted analytic part"*, `arXiv:1809.05251v1`:

1. **Schur dilatation bound (Lemma 1.1, line 144)**: for `f ∈ IsHarmonicRestrictedAnalytic`,
   the second complex dilatation `secondDilatation f` belongs to `Complex.IsDiskSchur` and satisfies
   `‖taylorCoeffZero (secondDilatation f) n‖ ≤ 1 - β ^ 2` for `n ≥ 1` via Wiener's inequality
   `Complex.IsDiskSchur.norm_taylorCoeffZero_le`.
2. **Sharp Kumar analytic coefficient bound (Lemma 1.2, line 148)**: for every
   `h ∈ IsKumarStarlike δ α` and `n ≥ 2`,
   `‖taylorCoeffZero h n‖ ≤ (1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α))`, with equality on `ball 0 1`
   if and only if `h` agrees on `ball 0 1` with the extremal polynomial
   `z ↦ z + ((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) * exp (I * θ) * z ^ n` for some `θ : ℝ`.
3. **Co-analytic coefficient bounds (Theorem 2.1, lines 167--175, and Corollary 2.1,
   lines 225--229)**: for `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ` and
   `g = harmonicCoanalyticPart f`, proves the Cauchy-product relation Eq. (2.4), the bounds on
   `‖taylorCoeffZero g 2‖` and `‖taylorCoeffZero g n‖` (`n ≥ 3`), and the specialization to
   `β = 0`, `δ = 1` in terms of `Real.digamma` (`\Psi(n - \alpha) - \Psi(1 - \alpha)`).

## Main declarations

* `IsHarmonicRestrictedAnalytic.isDiskSchur_secondDilatation`,
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_secondDilatation_le`:
  dilatation Schur membership and Lemma 1.1 specialization.
* `IsKumarStarlike.norm_taylorCoeffZero_le`, `kumarExtremal`, `isKumarStarlike_kumarExtremal`,
  `IsKumarStarlike.norm_taylorCoeffZero_eq_iff`: Lemma 1.2 and its iff
  equality characterization.
* `IsHarmonicRestrictedAnalytic.mul_taylorCoeffZero_coanalyticPart`,
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_two_le`,
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_le`:
  Cauchy-product relation Eq. (2.4) and Theorem 2.1.
* `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_digamma_le`:
  Corollary 2.1 (`β = 0`, `δ = 1`).

## Source correspondence

* Lemma 1.1 (lines 144--146): reuses `Complex.IsDiskSchur.norm_taylorCoeffZero_le` via
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_secondDilatation_le`.
* Lemma 1.2 (lines 148--153): `IsKumarStarlike.norm_taylorCoeffZero_le`, `kumarExtremal`,
  `isKumarStarlike_kumarExtremal`, `IsKumarStarlike.norm_taylorCoeffZero_eq_iff`.
* Theorem 2.1, Eq. (2.1), Eq. (2.4) (lines 167--224):
  `IsHarmonicRestrictedAnalytic.mul_taylorCoeffZero_coanalyticPart`,
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_two_le`,
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_le`.
* Corollary 2.1 (lines 225--229):
  `IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_digamma_le`.

## Formalization Notes

None in this module (note that line 214 of the proof of Theorem 2.1 has a harmless index typo
`(p + 1)` for `(k + 1)` inside the intermediate display, which is immediately simplified to
`k^{1 - δ}` on line 217).
-/

@[expose] public section

namespace Papers.arxiv_1809_05251

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. Dilatation Schur membership and Lemma 1.1 -/

section DilatationSchur

/-- For every sense-preserving harmonic mapping `f` on `Metric.ball (0 : ℂ) 1`, its second complex
dilatation `secondDilatation f` belongs to the disk Schur class `Complex.IsDiskSchur`. -/
theorem IsSensePreservingHarmonic.isDiskSchur_secondDilatation {f : ℂ → ℂ}
    (hf : IsSensePreservingHarmonic f) : IsDiskSchur (secondDilatation f) := by
  obtain ⟨hdiff, _, hlt, _⟩ := hf.secondDilatation_spec
  exact isDiskSchur_iff.mpr ⟨hdiff, fun z hz ↦ (hlt z hz).le⟩

/-- For `f ∈ IsHarmonicRestrictedAnalytic δ α β`, `secondDilatation f ∈ IsDiskSchur`. -/
theorem IsHarmonicRestrictedAnalytic.isDiskSchur_secondDilatation {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) : IsDiskSchur (secondDilatation f) :=
  hf.2.2.2.2.1.isDiskSchur_secondDilatation

/-- **Specialization of Wiener's bound (Lemma 1.1) to `secondDilatation f`:** for every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` and `n ≥ 1`,
`‖taylorCoeffZero (secondDilatation f) n‖ ≤ 1 - β ^ 2`. -/
theorem IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_secondDilatation_le {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (secondDilatation f) n‖ ≤ 1 - β ^ 2 := by
  have hschur := hf.isDiskSchur_secondDilatation.norm_taylorCoeffZero_le hn
  obtain ⟨_, _, _, _, _, _, _, hdil0, _, _⟩ := hf.canonical_parts
  rwa [taylorCoeffZero_zero, hdil0] at hschur

end DilatationSchur

/-! ### 2. Sharp coefficient inequality for Kumar's class (Lemma 1.2) -/

section KumarCoefficientBound

/-- Extremal polynomial $f_{n, \theta}(z) = z + \frac{1 - \alpha}{n^\delta(n - \alpha)} e^{i\theta}
z^n$ in Kumar's class $\mathcal{S}^\delta[\alpha]$ (Lemma 1.2, line 152). -/
noncomputable def kumarExtremal (δ α : ℝ) (n : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  z + (((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ)) * z ^ n

/-- Unfolding lemma for `Complex.kumarExtremal`. -/
lemma kumarExtremal_def (δ α : ℝ) (n : ℕ) (θ : ℝ) :
    kumarExtremal δ α n θ = fun z ↦
      z + (((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ)) * z ^ n := rfl

/-- Pointwise evaluation of `Complex.kumarExtremal`. -/
@[simp, grind =]
lemma kumarExtremal_apply (δ α : ℝ) (n : ℕ) (θ : ℝ) (z : ℂ) :
    kumarExtremal δ α n θ z =
      z + (((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ)) * z ^ n := rfl

/-- Taylor coefficients at `0` of `kumarExtremal δ α n θ` for `n ≥ 2`. -/
lemma taylorCoeffZero_kumarExtremal (δ α : ℝ) {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (k : ℕ) :
    taylorCoeffZero (kumarExtremal δ α n θ) k =
      if k = 1 then 1
      else if k = n then
        (((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ))
      else 0 := by
  let c : ℕ → ℂ := fun m ↦
    if m = 1 then 1
    else if m = n then
      (((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ))
    else 0
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ c m * z ^ m) (kumarExtremal δ α n θ z) := fun z _ ↦ by
    have hfin : HasSum (fun m : ℕ ↦ c m * z ^ m)
        (∑ m ∈ ({1, n} : Finset ℕ), c m * z ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [c, hm.1, hm.2]
    have h1n : (1 : ℕ) ≠ n := by omega
    rw [Finset.sum_pair h1n] at hfin
    simpa [c, h1n.symm, kumarExtremal_apply, mul_assoc] using hfin
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

/-- Membership of the extremal polynomial `kumarExtremal δ α n θ` in `IsKumarStarlike δ α` for
`0 ≤ α < 1` and `n ≥ 2`. -/
theorem isKumarStarlike_kumarExtremal (δ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    IsKumarStarlike δ α (kumarExtremal δ α n θ) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hnum : 0 < (n : ℝ) - α := by linarith
  have hden : 0 < 1 - α := by linarith
  have hwt_pos : 0 < (n : ℝ) ^ δ * ((n : ℝ) - α) := mul_pos (rpow_pos_of_pos hn_pos δ) hnum
  have hnorm_an : ‖(((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ))‖ =
      (1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (div_pos hden hwt_pos).le,
      mul_comm I, norm_exp_ofReal_mul_I, mul_one]
  have hnorm : IsNormalizedAnalytic (kumarExtremal δ α n θ) := by
    rw [← isNormalizedHolomorphicOn_ball_iff]
    have hdiff : DifferentiableOn ℂ (kumarExtremal δ α n θ) (ball 0 1) :=
      differentiableOn_id.add ((differentiableOn_id.pow n).const_mul _)
    have h0 : kumarExtremal δ α n θ 0 = 0 := by
      simp [kumarExtremal_apply, zero_pow (by omega : n ≠ 0)]
    have hd0 : deriv (kumarExtremal δ α n θ) 0 = 1 := by
      have htc1 := taylorCoeffZero_kumarExtremal δ α hn θ 1
      rwa [taylorCoeffZero_one, ite_eq_left rfl] at htc1
    exact ⟨hdiff, h0, hd0⟩
  let u : ℕ → ℝ := fun m ↦
    kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero (kumarExtremal δ α n θ) (m + 2)‖
  have hu_single : ∀ m : ℕ, u m = if m = n - 2 then 1 else 0 := fun m ↦ by
    dsimp only [u]
    rw [taylorCoeffZero_kumarExtremal δ α hn θ (m + 2),
      ite_eq_right (by omega : m + 2 ≠ 1)]
    by_cases hmn : m = n - 2
    · have hm2 : m + 2 = n := by omega
      rw [ite_eq_left hm2, ite_eq_left hmn, hnorm_an, hm2, kumarStarlikeWeight_apply]
      field_simp [hden.ne', (rpow_pos_of_pos hn_pos δ).ne', hnum.ne']
    · have hm2 : m + 2 ≠ n := by omega
      rw [ite_eq_right hm2, ite_eq_right hmn, norm_zero, mul_zero]
  have hhas : HasSum u 1 := by
    have hs := hasSum_ite_eq (n - 2) (1 : ℝ)
    exact hs.congr_fun fun m ↦ hu_single m
  exact ⟨hα0, hα1, hnorm, hhas.summable, hhas.tsum_eq.le⟩

/-- **Kumar's coefficient inequality (Lemma 1.2, lines 148--150):** if
`h ∈ IsKumarStarlike δ α` and `2 ≤ n`, then
`‖taylorCoeffZero h n‖ ≤ (1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α))`. -/
theorem IsKumarStarlike.norm_taylorCoeffZero_le {δ α : ℝ} {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ ≤ (1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hα1 : α < 1 := hh.alpha_lt_one
  have hnum : 0 < (n : ℝ) - α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hden : 0 < (n : ℝ) ^ δ * ((n : ℝ) - α) := mul_pos (rpow_pos_of_pos hn_pos δ) hnum
  have hterm_le : kumarStarlikeWeight δ α n * ‖taylorCoeffZero h n‖ ≤ 1 := by
    have hle := hh.summable.le_tsum (n - 2) fun m _ ↦
      mul_nonneg (kumarStarlikeWeight_pos hα1 (by omega)).le (norm_nonneg _)
    have hidx : n - 2 + 2 = n := by omega
    rw [hidx] at hle
    exact hle.trans hh.tsum_le_one
  rw [kumarStarlikeWeight_apply, div_mul_eq_mul_div, div_le_one h1α] at hterm_le
  rwa [le_div_iff₀ hden, mul_comm]

/-- **Sharp equality characterization for Kumar's coefficient bound (Lemma 1.2,
lines 151--153):** for `h ∈ IsKumarStarlike δ α` and `2 ≤ n`, equality
`‖taylorCoeffZero h n‖ = (1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α))` holds if and only if there
exists `θ : ℝ` such that `h` agrees with `kumarExtremal δ α n θ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsKumarStarlike.norm_taylorCoeffZero_eq_iff {δ α : ℝ} {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ = (1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) ↔
      ∃ θ : ℝ, EqOn h (kumarExtremal δ α n θ) (ball 0 1) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hα1 : α < 1 := hh.alpha_lt_one
  have hnum : 0 < (n : ℝ) - α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hden : 0 < (n : ℝ) ^ δ * ((n : ℝ) - α) := mul_pos (rpow_pos_of_pos hn_pos δ) hnum
  constructor
  · intro heq
    let u : ℕ → ℝ := fun m ↦ kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖
    have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m ↦
      mul_nonneg (kumarStarlikeWeight_pos hα1 (by omega)).le (norm_nonneg _)
    have hu_n : u (n - 2) = 1 := by
      dsimp only [u]
      have hidx : n - 2 + 2 = n := by omega
      rw [hidx, heq, kumarStarlikeWeight_apply]
      field_simp [h1α.ne', (rpow_pos_of_pos hn_pos δ).ne', hnum.ne']
    have hu_zero : ∀ m : ℕ, m ≠ n - 2 → taylorCoeffZero h (m + 2) = 0 := by
      intro m hm
      by_contra hne
      have hum_pos : 0 < u m :=
        mul_pos (kumarStarlikeWeight_pos hα1 (by omega)) (norm_pos_iff.mpr hne)
      have hpair : u (n - 2) + u m ≤ ∑' k : ℕ, u k := by
        have h12 : (n - 2 : ℕ) ≠ m := hm.symm
        rw [← Finset.sum_pair h12]
        exact hh.summable.sum_le_tsum ({n - 2, m} : Finset ℕ) fun k _ ↦ hu_nn k
      have htsum_le : ∑' k : ℕ, u k ≤ 1 := hh.tsum_le_one
      linarith
    have ha_pos : 0 < ‖taylorCoeffZero h n‖ := by rw [heq]; exact div_pos h1α hden
    have ha_ne : taylorCoeffZero h n ≠ 0 := norm_pos_iff.mp ha_pos
    let θ : ℝ := arg (taylorCoeffZero h n)
    have hpolar : taylorCoeffZero h n =
        (((1 - α) / ((n : ℝ) ^ δ * ((n : ℝ) - α)) : ℝ) : ℂ) * exp (I * (θ : ℂ)) := by
      have hp := norm_mul_exp_arg_mul_I (taylorCoeffZero h n)
      rw [heq, mul_comm (θ : ℂ) I] at hp
      exact hp.symm
    refine ⟨θ, fun z hz ↦ ?_⟩
    obtain ⟨hsum_h, _⟩ := hasSum_sub_id_and_mul_deriv_of_isNormalizedAnalytic
      hh.isNormalizedAnalytic hz
    have hsingle : HasSum (fun m : ℕ ↦ taylorCoeffZero h (m + 2) * z ^ (m + 2))
        (taylorCoeffZero h n * z ^ n) := by
      have hs := hasSum_single (α := ℂ) (n - 2)
        (f := fun m : ℕ ↦ taylorCoeffZero h (m + 2) * z ^ (m + 2)) fun m hm ↦ by
          rw [hu_zero m hm, zero_mul]
      have hidx : n - 2 + 2 = n := by omega
      rwa [hidx] at hs
    have hsub_eq : h z - z = taylorCoeffZero h n * z ^ n := hsum_h.unique hsingle
    rw [eq_add_of_sub_eq' hsub_eq, hpolar, kumarExtremal_apply, add_comm]
  · rintro ⟨θ, heq⟩
    have hev : h =ᶠ[𝓝 (0 : ℂ)] kumarExtremal δ α n θ :=
      heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have htc : taylorCoeffZero h n = taylorCoeffZero (kumarExtremal δ α n θ) n := by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
    rw [htc, taylorCoeffZero_kumarExtremal δ α hn θ n, ite_eq_right (by omega : n ≠ 1),
      ite_eq_left rfl, norm_mul, norm_real, Real.norm_of_nonneg (div_pos h1α hden).le, mul_comm I,
      norm_exp_ofReal_mul_I, mul_one]

end KumarCoefficientBound

/-! ### 3. Co-analytic coefficient bounds (Theorem 2.1) and Digamma specialization -/

section CoanalyticCoefficientBounds

private lemma taylorCoeffZero_deriv_eq {φ : ℂ → ℂ} (n : ℕ) :
    taylorCoeffZero (deriv φ) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero φ (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hfac_ne, hn1_ne]

/-- **Cauchy-product identity Eq. (2.4) (line 196):** for every sense-preserving harmonic
mapping `f` on `Metric.ball (0 : ℂ) 1` and every `n ≥ 1`, with `h = harmonicAnalyticPart f`,
`g = harmonicCoanalyticPart f`, and `w = secondDilatation f`,
`(n : ℂ) * taylorCoeffZero g n = ∑ k ∈ Finset.range n, (k + 1) * a_{k+1} * c_{n - 1 - k}`. -/
theorem IsSensePreservingHarmonic.mul_taylorCoeffZero_coanalyticPart {f : ℂ → ℂ}
    (hf : IsSensePreservingHarmonic f) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) * taylorCoeffZero (harmonicCoanalyticPart f) n =
      ∑ k ∈ Finset.range n,
        ((k + 1 : ℕ) : ℂ) * taylorCoeffZero (harmonicAnalyticPart f) (k + 1) *
          taylorCoeffZero (secondDilatation f) (n - 1 - k) := by
  obtain ⟨hh_an, hg_an, _, _⟩ := harmonicAnalyticPart_spec hf.1
  obtain ⟨hw_diff, _, _, hmul_eq⟩ := hf.secondDilatation_spec
  let h := harmonicAnalyticPart f
  let g := harmonicCoanalyticPart f
  let w := secondDilatation f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ w z * deriv h z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun z hz ↦ hmul_eq z hz
  have hcw : ContDiffAt ℂ m w 0 := (hw_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)).contDiffAt
  have hch' : ContDiffAt ℂ m (deriv h) 0 :=
    ((hh_an.differentiableOn.deriv isOpen_ball).analyticAt (isOpen_ball.mem_nhds h0_mem)).contDiffAt
  have hit := hev.iteratedDeriv_eq m
  rw [iteratedDeriv_fun_mul hcw hch'] at hit
  have htc_lhs := taylorCoeffZero_deriv_eq (φ := g) m
  rw [taylorCoeffZero_def, hit] at htc_lhs
  have hm_fac_ne : ((m.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← htc_lhs]
  -- Rewrite `∑ i ∈ range (m + 1)` by reindexing `i ↦ m - k` via `Finset.sum_range_reflect`.
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel_right]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m - (m - k) = k := Nat.sub_sub_self hkm
  rw [hsub]
  have hchoose : (m.choose (m - k) : ℂ) / (m.factorial : ℂ) =
      (((m - k).factorial : ℂ) * (k.factorial : ℂ))⁻¹ := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hkm
    have h1 : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) = (m.factorial : ℂ) :=
      by exact_mod_cast hnat
    rw [Nat.choose_symm hkm]
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    field_simp [hm_fac_ne, hk_ne, hmk_ne]
    linear_combination h1
  have hrew : ((m.choose (m - k) : ℂ) * iteratedDeriv (m - k) w 0 *
        iteratedDeriv k (deriv h) 0) / (m.factorial : ℂ) =
      taylorCoeffZero w (m - k) * taylorCoeffZero (deriv h) k := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def]
    calc ((m.choose (m - k) : ℂ) * iteratedDeriv (m - k) w 0 * iteratedDeriv k (deriv h) 0) /
          (m.factorial : ℂ)
        = ((m.choose (m - k) : ℂ) / (m.factorial : ℂ)) *
            (iteratedDeriv (m - k) w 0 * iteratedDeriv k (deriv h) 0) := by ring
      _ = (((m - k).factorial : ℂ) * (k.factorial : ℂ))⁻¹ *
            (iteratedDeriv (m - k) w 0 * iteratedDeriv k (deriv h) 0) := by rw [hchoose]
      _ = (iteratedDeriv (m - k) w 0 / ((m - k).factorial : ℂ)) *
            (iteratedDeriv k (deriv h) 0 / (k.factorial : ℂ)) := by ring
  rw [hrew, taylorCoeffZero_deriv_eq (φ := h) k]
  ring

/-- Re-export of Eq. (2.4) directly on `IsHarmonicRestrictedAnalytic`. -/
theorem IsHarmonicRestrictedAnalytic.mul_taylorCoeffZero_coanalyticPart {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) * taylorCoeffZero (harmonicCoanalyticPart f) n =
      ∑ k ∈ Finset.range n,
        ((k + 1 : ℕ) : ℂ) * taylorCoeffZero (harmonicAnalyticPart f) (k + 1) *
          taylorCoeffZero (secondDilatation f) (n - 1 - k) :=
  hf.2.2.2.2.1.mul_taylorCoeffZero_coanalyticPart hn

/-- **Second co-analytic coefficient bound (Theorem 2.1, $n = 2$, line 171):** for every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` (valid for all `δ ∈ ℝ`),
`‖taylorCoeffZero (harmonicCoanalyticPart f) 2‖ ≤
  (1 - α) * β / (2 ^ δ * (2 - α)) + (1 - β ^ 2) / 2`. -/
theorem IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_two_le {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ‖taylorCoeffZero (harmonicCoanalyticPart f) 2‖ ≤
      (1 - α) * β / ((2 : ℝ) ^ δ * (2 - α)) + (1 - β ^ 2) / 2 := by
  obtain ⟨hh_kumar, _, _, _, hhd0, _, _, hdil0, _, _⟩ := hf.canonical_parts
  have hrel := hf.mul_taylorCoeffZero_coanalyticPart (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hrel
  have ha1 : taylorCoeffZero (harmonicAnalyticPart f) 1 = 1 := by
    rw [taylorCoeffZero_one]; exact hhd0
  have hc0 : ‖taylorCoeffZero (secondDilatation f) 0‖ = β := by
    rw [taylorCoeffZero_zero]; exact hdil0
  have hc1 : ‖taylorCoeffZero (secondDilatation f) 1‖ ≤ 1 - β ^ 2 :=
    hf.norm_taylorCoeffZero_secondDilatation_le (by omega)
  have ha2 : ‖taylorCoeffZero (harmonicAnalyticPart f) 2‖ ≤
      (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) := by
    simpa using hh_kumar.norm_taylorCoeffZero_le (n := 2) (by omega)
  have hnorm := congrArg norm hrel
  rw [norm_mul, Complex.norm_natCast, Nat.cast_ofNat] at hnorm
  have htri : 2 * ‖taylorCoeffZero (harmonicCoanalyticPart f) 2‖ ≤
      ‖taylorCoeffZero (secondDilatation f) 1‖ +
        2 * ‖taylorCoeffZero (harmonicAnalyticPart f) 2‖ * β := by
    rw [hnorm]
    refine (norm_add_le _ _).trans ?_
    simp only [ha1, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat, norm_mul,
      Complex.norm_ofNat, hc0, Nat.sub_self]
    linarith
  have hmul_a2 : 2 * ‖taylorCoeffZero (harmonicAnalyticPart f) 2‖ * β ≤
      2 * ((1 - α) * β / ((2 : ℝ) ^ δ * (2 - α))) := by
    calc 2 * ‖taylorCoeffZero (harmonicAnalyticPart f) 2‖ * β
        ≤ 2 * ((1 - α) / ((2 : ℝ) ^ δ * (2 - α))) * β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 two_pos.le) hf.2.2.1
      _ = 2 * ((1 - α) * β / ((2 : ℝ) ^ δ * (2 - α))) := by ring
  linarith

/-- **General co-analytic coefficient bound (Theorem 2.1, $n \ge 3$, line 173):** for every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` (valid for all `δ ∈ ℝ`, including the paper's `0 ≤ δ`) and
every `n ≥ 3`,
`‖taylorCoeffZero (harmonicCoanalyticPart f) n‖ ≤ ((1 - α) * (1 - β ^ 2) / n) *
  (∑ k ∈ Finset.Ico 1 n, k ^ (1 - δ) / (k - α)) + (1 - α) * β / (n ^ δ * (n - α))`. -/
theorem IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_le {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {n : ℕ} (hn : 3 ≤ n) :
    ‖taylorCoeffZero (harmonicCoanalyticPart f) n‖ ≤
      (1 - α) * (1 - β ^ 2) / (n : ℝ) *
          (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (1 - δ) / ((k : ℝ) - α)) +
        (1 - α) * β / ((n : ℝ) ^ δ * ((n : ℝ) - α)) := by
  obtain ⟨hh_kumar, _, _, _, hhd0, _, _, hdil0, _, _⟩ := hf.canonical_parts
  have hα1 : α < 1 := hf.2.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hβ0 : 0 ≤ β := hf.2.2.1
  have hβ1 : β < 1 := hf.2.2.2.1
  have h1β2 : 0 ≤ 1 - β ^ 2 := by nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  -- Here `n = m + 1` with `m ≥ 2`.
  have hm2 : 2 ≤ m := by omega
  have hrel := hf.mul_taylorCoeffZero_coanalyticPart (n := m + 1) (by omega)
  rw [Finset.sum_range_succ] at hrel
  have hnorm := congrArg norm hrel
  rw [norm_mul, Complex.norm_natCast] at hnorm
  have hc0 : ‖taylorCoeffZero (secondDilatation f) (m + 1 - 1 - m)‖ = β := by
    simpa [taylorCoeffZero_zero] using hdil0
  have hlast : ‖((m + 1 : ℕ) : ℂ) * taylorCoeffZero (harmonicAnalyticPart f) (m + 1) *
        taylorCoeffZero (secondDilatation f) (m + 1 - 1 - m)‖ ≤
      ((m + 1 : ℕ) : ℝ) * ((1 - α) * β / (((m + 1 : ℕ) : ℝ) ^ δ * (((m + 1 : ℕ) : ℝ) - α))) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, hc0]
    have ha_m1 := hh_kumar.norm_taylorCoeffZero_le (n := m + 1) (by omega)
    calc ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (harmonicAnalyticPart f) (m + 1)‖ * β
        ≤ ((m + 1 : ℕ) : ℝ) *
            ((1 - α) / (((m + 1 : ℕ) : ℝ) ^ δ * (((m + 1 : ℕ) : ℝ) - α))) * β := by
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) *
            ((1 - α) * β / (((m + 1 : ℕ) : ℝ) ^ δ * (((m + 1 : ℕ) : ℝ) - α))) := by ring
  have hterm_bound : ∀ k ∈ Finset.range m,
      ‖((k + 1 : ℕ) : ℂ) * taylorCoeffZero (harmonicAnalyticPart f) (k + 1) *
          taylorCoeffZero (secondDilatation f) (m + 1 - 1 - k)‖ ≤
        (1 - α) * (1 - β ^ 2) *
          (((k + 1 : ℕ) : ℝ) ^ (1 - δ) / (((k + 1 : ℕ) : ℝ) - α)) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hc_le : ‖taylorCoeffZero (secondDilatation f) (m + 1 - 1 - k)‖ ≤ 1 - β ^ 2 :=
      hf.norm_taylorCoeffZero_secondDilatation_le (by omega)
    rcases eq_or_ne k 0 with rfl | hk0
    · -- `k = 0`: `a_1 = 1` and `(1 - α) * (1 ^ (1 - δ) / (1 - α)) = 1`.
      have ha1 : ‖taylorCoeffZero (harmonicAnalyticPart f) 1‖ = 1 := by
        rw [taylorCoeffZero_one, hhd0, norm_one]
      simp only [zero_add, Nat.cast_one, one_mul, ha1, one_rpow]
      rw [mul_comm (1 - α), mul_assoc, mul_div_cancel₀ _ h1α.ne', mul_one]
      exact hc_le
    · -- `k ≥ 1`, so `k + 1 ≥ 2`.
      have hk1_ge : 2 ≤ k + 1 := by omega
      have ha_k := hh_kumar.norm_taylorCoeffZero_le hk1_ge
      have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk_sub_pos : 0 < ((k + 1 : ℕ) : ℝ) - α := by
        have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1_ge
        linarith
      have hrpow : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ δ =
          ((k + 1 : ℕ) : ℝ) ^ (1 - δ) := by
        rw [rpow_sub hk_pos, rpow_one]
      calc ((k + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (harmonicAnalyticPart f) (k + 1)‖ *
              ‖taylorCoeffZero (secondDilatation f) (m + 1 - 1 - k)‖
          ≤ ((k + 1 : ℕ) : ℝ) *
              ((1 - α) / (((k + 1 : ℕ) : ℝ) ^ δ * (((k + 1 : ℕ) : ℝ) - α))) *
              (1 - β ^ 2) := by
            gcongr
        _ = (1 - α) * (1 - β ^ 2) *
              ((((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ δ) / (((k + 1 : ℕ) : ℝ) - α)) := by
            field_simp [(rpow_pos_of_pos hk_pos δ).ne', hk_sub_pos.ne']
        _ = (1 - α) * (1 - β ^ 2) *
              (((k + 1 : ℕ) : ℝ) ^ (1 - δ) / (((k + 1 : ℕ) : ℝ) - α)) := by
            rw [hrpow]
  have hsum_bound :
      ‖∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ) *
          taylorCoeffZero (harmonicAnalyticPart f) (k + 1) *
          taylorCoeffZero (secondDilatation f) (m + 1 - 1 - k)‖ ≤
        (1 - α) * (1 - β ^ 2) *
          ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) ^ (1 - δ) / ((k : ℝ) - α) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm_bound).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    simpa [add_comm] using
      (Finset.sum_Ico_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ (1 - δ) / ((k : ℝ) - α)) 1 (m + 1)).symm
  have htot : ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (harmonicCoanalyticPart f) (m + 1)‖ ≤
      (1 - α) * (1 - β ^ 2) *
          (∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) ^ (1 - δ) / ((k : ℝ) - α)) +
        ((m + 1 : ℕ) : ℝ) *
          ((1 - α) * β / (((m + 1 : ℕ) : ℝ) ^ δ * (((m + 1 : ℕ) : ℝ) - α))) := by
    rw [hnorm]
    exact (norm_add_le _ _).trans (add_le_add hsum_bound hlast)
  have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hdiv := div_le_div_of_nonneg_right htot hm1_pos.le
  rw [mul_div_cancel_left₀ _ hm1_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hm1_pos.ne']

/-- **Digamma co-analytic coefficient bound (`β = 0`, `δ = 1`, lines 225--229):**
for every `f ∈ IsHarmonicRestrictedAnalytic 1 α 0`, with `g = harmonicCoanalyticPart f`:
`‖taylorCoeffZero g 1‖ = 0`, `‖taylorCoeffZero g 2‖ ≤ 1 / 2`, and for every `n ≥ 3`,
`‖taylorCoeffZero g n‖ ≤ ((1 - α) / n) * (Real.digamma (n - α) - Real.digamma (1 - α))`. -/
theorem IsHarmonicRestrictedAnalytic.norm_taylorCoeffZero_coanalyticPart_digamma_le {α : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic 1 α 0 f) :
    ‖taylorCoeffZero (harmonicCoanalyticPart f) 1‖ = 0 ∧
      ‖taylorCoeffZero (harmonicCoanalyticPart f) 2‖ ≤ 1 / 2 ∧
      ∀ n : ℕ, 3 ≤ n →
        ‖taylorCoeffZero (harmonicCoanalyticPart f) n‖ ≤
          ((1 - α) / (n : ℝ)) * (Real.digamma ((n : ℝ) - α) - Real.digamma (1 - α)) := by
  obtain ⟨_, _, _, _, _, _, htc1, _, _, _⟩ := hf.canonical_parts
  have hb2 := hf.norm_taylorCoeffZero_coanalyticPart_two_le
  simp only [mul_zero, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hb2
  refine ⟨htc1, hb2, fun n hn ↦ ?_⟩
  have hbn := hf.norm_taylorCoeffZero_coanalyticPart_le hn
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hf.2.1
  have hreg : ∀ m : ℕ, 1 - α ≠ -(m : ℝ) := fun m ↦ by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hdig := Real.digamma_apply_add_nat hreg m
  have hshift : (1 - α) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) - α := by push_cast; ring
  rw [hshift] at hdig
  have hsum_eq : (∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) ^ ((1 : ℝ) - 1) / ((k : ℝ) - α)) =
      Real.digamma (((m + 1 : ℕ) : ℝ) - α) - Real.digamma (1 - α) := by
    rw [hdig, add_sub_cancel_left, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, sub_self, rpow_zero, one_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  refine hbn.trans_eq ?_
  rw [hsum_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one, mul_zero,
    zero_div, add_zero]

end CoanalyticCoefficientBounds

end Papers.arxiv_1809_05251

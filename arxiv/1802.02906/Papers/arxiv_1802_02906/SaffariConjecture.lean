module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Polynomial.RudinShapiro.SaffariDistribution
public import Papers.arxiv_1802_02906.CircleMeans
public import Papers.arxiv_1802_02906.DyadicNodes

/-!
# Saffari's Conjecture for Rudin–Shapiro Polynomials

This module formalizes Saffari's conjecture on the unit-circle $L^q$-means and uniform
squared-modulus distribution of the Rudin–Shapiro polynomials $P_k, Q_k$ of degree $2^k - 1$ from
Section 1 (`main.tex`, lines 120–139, Conjecture 1.1) of Tamás Erdélyi, *Improved results on the
oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle*
(`arXiv:1802.02906`), proved from standard Lean axioms:

1. **Saffari's $L^q$-mean asymptotics (`main.tex`, lines 124–128)**:
   - Exact equality $M_q(P_k) = M_q(Q_k)$ (`saffari_circleLpNorm_eq`, `saffari_circleLqMean_eq`),
   - Normalization identity $\sqrt{2^{k+1}} = 2^{(k+1)/2}$ (`sqrt_two_pow_succ_eq_rpow`),
   - Normalized convergence and ratio-one limits (`saffari_tendsto_div_rpow_P`,
     `saffari_tendsto_div_rpow_Q`, `saffari_tendsto_ratio_one_P`, `saffari_tendsto_ratio_one_Q`),
   - Asymptotic equivalence $M_q(P_k) = M_q(Q_k) \sim 2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ for every
     real exponent $q > 0$, both in polynomial `circleLpNorm` form (`saffari_isEquivalent_P`,
     `saffari_isEquivalent_Q`, `conjecture_1_1_lq`) and directly in terms of `circleLqMean`
     (`conjecture_1_1_circleLqMean`).
2. **Saffari's uniform squared-modulus distribution (`main.tex`, lines 129–135)**:
   - Pointwise bridges between `rsModSqP`, `rsModSqQ`, `rsModSqPCircle`, `rsModSqQCircle` divided
     by $2^{k+1}$ and the normalized circle evaluations (`rsModSqP_div_two_pow_eq_norm_sq`,
     `rsModSqQ_div_two_pow_eq_norm_sq`, `rsModSqPCircle_div_two_pow_eq_norm_sq`,
     `rsModSqQCircle_div_two_pow_eq_norm_sq`),
   - Convergence of one-dimensional Lebesgue measure on both $K = \mathbb{R} / 2\pi\mathbb{Z}$
     (`AddCircle (2 * Real.pi)`) and $[0, 2\pi)$ to $2\pi(\beta - \alpha)$ in `.toReal` and
     `ENNReal` forms (`saffari_tendsto_volume_rsModSqPCircle`,
     `saffari_tendsto_volume_rsModSqQCircle`, `saffari_tendsto_volume_rsModSqPCircle_ennreal`,
     `saffari_tendsto_volume_rsModSqQCircle_ennreal`, `saffari_tendsto_volume_rsModSqP_Ico`,
     `saffari_tendsto_volume_rsModSqQ_Ico`, `saffari_tendsto_volume_rsModSqP_Ico_ennreal`,
     `saffari_tendsto_volume_rsModSqQ_Ico_ennreal`, `conjecture_1_1_distribution`).
-/

public section

open scoped Polynomial Real ENNReal Asymptotics

namespace Papers.arxiv_1802_02906

local instance instFactTwoPiPosSaffariConjecture : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Saffari's $L^q$-Mean Asymptotics -/

section SaffariLqAsymptotics

/-- Exponent identity $\sqrt{2^{k+1}} = 2^{(k+1)/2}$ for every $k \in \mathbb{N}$. -/
theorem sqrt_two_pow_succ_eq_rpow (k : ℕ) :
    √((2 : ℝ) ^ (k + 1)) = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (k + 1),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

/-- Exact $L^q$-mean symmetry $M_q(P_k) = M_q(Q_k)$ in `Polynomial.circleLpNorm` form for all
$k \in \mathbb{N}$ and $q \in \mathbb{R}$. -/
theorem saffari_circleLpNorm_eq (k : ℕ) (q : ℝ) :
    (Polynomial.rudinShapiroP k).circleLpNorm q = (Polynomial.rudinShapiroQ k).circleLpNorm q :=
  Polynomial.circleLpNorm_rudinShapiroP_eq_Q k q

/-- Exact $L^q$-mean symmetry $M_q(P_k) = M_q(Q_k)$ in `circleLqMean` form for all
$k \in \mathbb{N}$ and $q \in \mathbb{R}$. -/
theorem saffari_circleLqMean_eq (k : ℕ) (q : ℝ) :
    circleLqMean q (fun z ↦ (Polynomial.rudinShapiroP k).eval z) =
      circleLqMean q (fun z ↦ (Polynomial.rudinShapiroQ k).eval z) := by
  simp only [circleLqMean_polynomial_eval, saffari_circleLpNorm_eq]

/-- Normalized $L^q$-mean convergence for $P_k$:
$M_q(P_k) / 2^{(k+1)/2} \to (q / 2 + 1)^{-1/q}$ as $k \to \infty$ for every real $q > 0$. -/
theorem saffari_tendsto_div_rpow_P {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Polynomial.rudinShapiroP k).circleLpNorm q /
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))
      Filter.atTop (nhds ((q / 2 + 1) ^ (-q⁻¹))) := by
  simpa only [← sqrt_two_pow_succ_eq_rpow] using
    Polynomial.tendsto_circleLpNorm_rudinShapiroP_div_sqrt q hq

/-- Normalized $L^q$-mean convergence for $Q_k$:
$M_q(Q_k) / 2^{(k+1)/2} \to (q / 2 + 1)^{-1/q}$ as $k \to \infty$ for every real $q > 0$. -/
theorem saffari_tendsto_div_rpow_Q {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Polynomial.rudinShapiroQ k).circleLpNorm q /
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))
      Filter.atTop (nhds ((q / 2 + 1) ^ (-q⁻¹))) := by
  simpa only [← sqrt_two_pow_succ_eq_rpow] using
    Polynomial.tendsto_circleLpNorm_rudinShapiroQ_div_sqrt q hq

/-- Ratio convergence to $1$ for $M_q(P_k)$ relative to $2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ for
every real $q > 0$. -/
theorem saffari_tendsto_ratio_one_P {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Polynomial.rudinShapiroP k).circleLpNorm q /
        ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹))
      Filter.atTop (nhds 1) := by
  have heq := Polynomial.isEquivalent_circleLpNorm_rudinShapiroP q hq
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun _ ↦ by positivity)] at heq
  exact heq.congr fun k ↦ by rw [Pi.div_apply, sqrt_two_pow_succ_eq_rpow]

/-- Ratio convergence to $1$ for $M_q(Q_k)$ relative to $2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ for
every real $q > 0$. -/
theorem saffari_tendsto_ratio_one_Q {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Polynomial.rudinShapiroQ k).circleLpNorm q /
        ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹))
      Filter.atTop (nhds 1) :=
  (saffari_tendsto_ratio_one_P hq).congr fun k ↦ by rw [saffari_circleLpNorm_eq]

/-- Asymptotic equivalence $M_q(P_k) \sim 2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ as $k \to \infty$ for
every real $q > 0$. -/
theorem saffari_isEquivalent_P {q : ℝ} (hq : 0 < q) :
    (fun k : ℕ ↦ (Polynomial.rudinShapiroP k).circleLpNorm q) ~[Filter.atTop]
      (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹) := by
  simpa only [← sqrt_two_pow_succ_eq_rpow] using
    Polynomial.isEquivalent_circleLpNorm_rudinShapiroP q hq

/-- Asymptotic equivalence $M_q(Q_k) \sim 2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ as $k \to \infty$ for
every real $q > 0$. -/
theorem saffari_isEquivalent_Q {q : ℝ} (hq : 0 < q) :
    (fun k : ℕ ↦ (Polynomial.rudinShapiroQ k).circleLpNorm q) ~[Filter.atTop]
      (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹) := by
  simpa only [← sqrt_two_pow_succ_eq_rpow] using
    Polynomial.isEquivalent_circleLpNorm_rudinShapiroQ q hq

/-- Combined $L^q$-mean resolution of Saffari's conjecture in `Polynomial.circleLpNorm` form: for
every real $q > 0$, $M_q(P_k) = M_q(Q_k)$ for all $k \in \mathbb{N}$ and both sequences are
asymptotically equivalent to $2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ as $k \to \infty$. -/
theorem conjecture_1_1_lq {q : ℝ} (hq : 0 < q) :
    (∀ k : ℕ, (Polynomial.rudinShapiroP k).circleLpNorm q =
        (Polynomial.rudinShapiroQ k).circleLpNorm q) ∧
      ((fun k : ℕ ↦ (Polynomial.rudinShapiroP k).circleLpNorm q) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ∧
      ((fun k : ℕ ↦ (Polynomial.rudinShapiroQ k).circleLpNorm q) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) :=
  ⟨fun k ↦ saffari_circleLpNorm_eq k q, saffari_isEquivalent_P hq, saffari_isEquivalent_Q hq⟩

/-- Combined $L^q$-mean resolution of Saffari's conjecture stated directly in terms of
`circleLqMean`: for every real $q > 0$, $M_q(P_k) = M_q(Q_k)$ for all $k \in \mathbb{N}$ and both
sequences are asymptotically equivalent to $2^{(k+1)/2} / (q / 2 + 1)^{1/q}$ as $k \to \infty$. -/
theorem conjecture_1_1_circleLqMean {q : ℝ} (hq : 0 < q) :
    (∀ k : ℕ, circleLqMean q (fun z ↦ (Polynomial.rudinShapiroP k).eval z) =
        circleLqMean q (fun z ↦ (Polynomial.rudinShapiroQ k).eval z)) ∧
      ((fun k : ℕ ↦ circleLqMean q (fun z ↦ (Polynomial.rudinShapiroP k).eval z)) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ∧
      ((fun k : ℕ ↦ circleLqMean q (fun z ↦ (Polynomial.rudinShapiroQ k).eval z)) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) := by
  simpa only [circleLqMean_polynomial_eval] using conjecture_1_1_lq hq

end SaffariLqAsymptotics

/-! ### Saffari's Uniform Squared-Modulus Distribution -/

section SaffariDistribution

/-- Pointwise identification between `rsModSqP k t / 2 ^ (k + 1)` and
`‖Polynomial.rudinShapiroNormP k t‖ ^ 2`. -/
theorem rsModSqP_div_two_pow_eq_norm_sq (k : ℕ) (t : ℝ) :
    rsModSqP k t / (2 : ℝ) ^ (k + 1) = ‖Polynomial.rudinShapiroNormP k t‖ ^ 2 := by
  rw [Polynomial.rudinShapiroNormP_def, rsModSqP_def, norm_div,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity)]

/-- Pointwise identification between `rsModSqQ k t / 2 ^ (k + 1)` and
`‖Polynomial.rudinShapiroNormQ k t‖ ^ 2`. -/
theorem rsModSqQ_div_two_pow_eq_norm_sq (k : ℕ) (t : ℝ) :
    rsModSqQ k t / (2 : ℝ) ^ (k + 1) = ‖Polynomial.rudinShapiroNormQ k t‖ ^ 2 := by
  rw [Polynomial.rudinShapiroNormQ_def, rsModSqQ_def, norm_div,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity)]

/-- Pointwise identification on `AddCircle (2 * Real.pi)` between `rsModSqPCircle k x / 2 ^ (k + 1)`
and `‖(rudinShapiroP k).toAddCircle x / √(2^(k+1))‖ ^ 2`. -/
theorem rsModSqPCircle_div_two_pow_eq_norm_sq (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) =
      ‖(Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 :=
  QuotientAddGroup.induction_on x fun t ↦ by
    rw [rsModSqPCircle_coe, Polynomial.toAddCircle_coe_eq_eval_exp,
      ← Polynomial.rudinShapiroNormP_def, rsModSqP_div_two_pow_eq_norm_sq]

/-- Pointwise identification on `AddCircle (2 * Real.pi)` between `rsModSqQCircle k x / 2 ^ (k + 1)`
and `‖(rudinShapiroQ k).toAddCircle x / √(2^(k+1))‖ ^ 2`. -/
theorem rsModSqQCircle_div_two_pow_eq_norm_sq (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) =
      ‖(Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 :=
  QuotientAddGroup.induction_on x fun t ↦ by
    rw [rsModSqQCircle_coe, Polynomial.toAddCircle_coe_eq_eval_exp,
      ← Polynomial.rudinShapiroNormQ_def, rsModSqQ_div_two_pow_eq_norm_sq]

/-- Uniform squared-modulus distribution on `AddCircle (2 * Real.pi)` for `rsModSqPCircle`
(`.toReal` form): for all `0 ≤ α ≤ β ≤ 1`,
`m({x ∈ K : |P_k(e^{ix})|^2 / 2^(k+1) ∈ [α, β]}) → 2π (β - α)` as `k → ∞`. -/
theorem saffari_tendsto_volume_rsModSqPCircle {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  simpa only [rsModSqPCircle_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc hα hαβ hβ

/-- Uniform squared-modulus distribution on `AddCircle (2 * Real.pi)` for `rsModSqQCircle`
(`.toReal` form): for all `0 ≤ α ≤ β ≤ 1`,
`m({x ∈ K : |Q_k(e^{ix})|^2 / 2^(k+1) ∈ [α, β]}) → 2π (β - α)` as `k → ∞`. -/
theorem saffari_tendsto_volume_rsModSqQCircle {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  simpa only [rsModSqQCircle_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc hα hαβ hβ

/-- Uniform squared-modulus distribution on `AddCircle (2 * Real.pi)` for `rsModSqPCircle`
(`ENNReal` measure form). -/
theorem saffari_tendsto_volume_rsModSqPCircle_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) := by
  simpa only [rsModSqPCircle_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc_ennreal hα hαβ hβ

/-- Uniform squared-modulus distribution on `AddCircle (2 * Real.pi)` for `rsModSqQCircle`
(`ENNReal` measure form). -/
theorem saffari_tendsto_volume_rsModSqQCircle_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) := by
  simpa only [rsModSqQCircle_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc_ennreal hα hαβ hβ

/-- Uniform squared-modulus distribution on `[0, 2π)` for `rsModSqP` (`.toReal` form). -/
theorem saffari_tendsto_volume_rsModSqP_Ico {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        rsModSqP k t / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  simpa only [rsModSqP_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_rudinShapiroNormP_sq_mem_Icc hα hαβ hβ

/-- Uniform squared-modulus distribution on `[0, 2π)` for `rsModSqQ` (`.toReal` form). -/
theorem saffari_tendsto_volume_rsModSqQ_Ico {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        rsModSqQ k t / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  simpa only [rsModSqQ_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_rudinShapiroNormQ_sq_mem_Icc hα hαβ hβ

/-- Uniform squared-modulus distribution on `[0, 2π)` for `rsModSqP` (`ENNReal` measure form). -/
theorem saffari_tendsto_volume_rsModSqP_Ico_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        rsModSqP k t / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) := by
  simpa only [rsModSqP_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_rudinShapiroNormP_sq_mem_Icc_ennreal hα hαβ hβ

/-- Uniform squared-modulus distribution on `[0, 2π)` for `rsModSqQ` (`ENNReal` measure form). -/
theorem saffari_tendsto_volume_rsModSqQ_Ico_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        rsModSqQ k t / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) := by
  simpa only [rsModSqQ_div_two_pow_eq_norm_sq] using
    Polynomial.tendsto_volume_rudinShapiroNormQ_sq_mem_Icc_ennreal hα hαβ hβ

/-- Combined squared-modulus distribution resolution of Saffari's conjecture for all
$0 \le \alpha < \beta \le 1$, on both $K = \mathbb{R} / 2\pi\mathbb{Z}$ and $[0, 2\pi)$. -/
theorem conjecture_1_1_distribution {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) ∧
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) ∧
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        rsModSqP k t / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) ∧
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        rsModSqQ k t / (2 : ℝ) ^ (k + 1) ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) :=
  ⟨saffari_tendsto_volume_rsModSqPCircle hα hαβ.le hβ,
    saffari_tendsto_volume_rsModSqQCircle hα hαβ.le hβ,
    saffari_tendsto_volume_rsModSqP_Ico hα hαβ.le hβ,
    saffari_tendsto_volume_rsModSqQ_Ico hα hαβ.le hβ⟩

end SaffariDistribution

end Papers.arxiv_1802_02906

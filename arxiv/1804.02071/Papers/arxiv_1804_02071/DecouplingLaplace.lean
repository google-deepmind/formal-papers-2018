module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Liming Wu, "Large deviations for
   empirical measures of mean-field Gibbs measures", arXiv:1804.02071,
   https://arxiv.org/abs/1804.02071, DOI: https://doi.org/10.1016/j.spa.2019.01.008. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticDecoupling
import PaperLib.Statistics.Asymptotic.UStatisticLaplace
public import Papers.arxiv_1804_02071.Defs

/-!
# Decoupling Inequality of de la Peña and the $U$-Statistic Laplace Bound

Section 3.2 definitions and 1-to-1 paper-namespace recalls for Wei Liu and Liming Wu,
*Large deviations for empirical measures of mean-field Gibbs measures* (`arXiv:1804.02071v2`),
under standard Lean axioms.

## Main declarations

- `lintegral_de_la_pena_decoupling_uStat`, `ereal_de_la_pena_decoupling_uStat`,
  `integral_de_la_pena_decoupling_uStat`, `lintegral_de_la_pena_decoupling_of_iIndepFun_uStat`,
  `integral_de_la_pena_decoupling_of_iIndepFun_uStat`: convex decoupling inequalities for
  order-$k$ $U$-statistics on product spaces and i.i.d. random variables.
- `ereal_log_lintegral_exp_decoupled_le_sum_uStat`,
  `ereal_log_lintegral_exp_decoupled_le_sum_of_iIndepFun_uStat`: decoupled multi-sample Laplace
  inequalities on product spaces and mutually independent random-variable arrays.
- `uStatLogMGF`, `uStatLogMGF_def`, `uStatLogMGF_apply`: scaled logarithmic moment generating
  function $\Lambda_n(\lambda; W^{(k)})$ of an order-$k$ $U$-statistic.
- `uStatLogMGF_le`, `ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le_of_iIndepFun_uStat`:
  key $U$-statistic cumulant-generating function bound.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Section 3.2,
lines 455–536):
- Proposition 3.3 (`main.tex:459–465`):
  `lintegral_de_la_pena_decoupling_uStat`, `ereal_de_la_pena_decoupling_uStat`,
  `integral_de_la_pena_decoupling_uStat`, `lintegral_de_la_pena_decoupling_of_iIndepFun_uStat`,
  `integral_de_la_pena_decoupling_of_iIndepFun_uStat`.
- Lemma 3.4 (`main.tex:469–474`):
  `ereal_log_lintegral_exp_decoupled_le_sum_uStat`,
  `ereal_log_lintegral_exp_decoupled_le_sum_of_iIndepFun_uStat`.
- Eq. (3.15) (`main.tex:519`):
  `uStatLogMGF`, `uStatLogMGF_def`, `uStatLogMGF_apply`.
- Lemma 3.5 (`main.tex:522–525`):
  `uStatLogMGF_le`, `ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le_of_iIndepFun_uStat`.
-/

public section
noncomputable section

namespace Papers.arxiv_1804_02071

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. de la Peña's Convex Decoupling Inequality -/

/-- Lower-integral form of de la Peña's convex decoupling inequality for symmetric integrable
$U$-statistic kernels over product probability measures. -/
theorem lintegral_de_la_pena_decoupling_uStat {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ)
    (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) (hΨ0 : 0 ≤ Ψ 0) :
    ∫⁻ x, ENNReal.ofReal (Ψ |uStatOffDiagSum Φ x|) ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) :=
  lintegral_de_la_pena_decoupling hkn α hΦ_sym hΦ_meas hΦ_int hΨ_conv hΨ_mono hΨ0

/-- Extended-real form of de la Peña's convex decoupling inequality without requiring
$\Psi(0) \ge 0$. -/
theorem ereal_de_la_pena_decoupling_uStat {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) :
    ((Ψ 0 : ℝ) : EReal) + ((∫⁻ x, ENNReal.ofReal (Ψ |uStatOffDiagSum Φ x| - Ψ 0)
        ∂(Measure.pi fun _ : Fin n ↦ α) : ℝ≥0∞) : EReal) ≤
      ((Ψ 0 : ℝ) : EReal) +
        ((∫⁻ y, ENNReal.ofReal
            (Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|) - Ψ 0)
          ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) : ℝ≥0∞) : EReal) :=
  ereal_de_la_pena_decoupling hkn α hΦ_sym hΦ_meas hΦ_int hΨ_conv hΨ_mono

/-- Bochner-integrable form of de la Peña's convex decoupling inequality over product
probability measures. -/
theorem integral_de_la_pena_decoupling_uStat {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0))
    (hΨ_rhs : Integrable (fun y : Fin k → Fin n → S ↦
      Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α)) :
    Integrable (fun x : Fin n → S ↦ Ψ |uStatOffDiagSum Φ x|) (Measure.pi fun _ : Fin n ↦ α) ∧
    ∫ x, Ψ |uStatOffDiagSum Φ x| ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫ y, Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) :=
  integral_de_la_pena_decoupling hkn α hΦ_sym hΦ_meas hΦ_int hΨ_conv hΨ_mono hΨ_rhs

/-- Random-variable lower-integral form of de la Peña's convex decoupling inequality for an
i.i.d. sample and $k$ independent copies. -/
theorem lintegral_de_la_pena_decoupling_of_iIndepFun_uStat {k n : ℕ} (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} (α : Measure S) [IsProbabilityMeasure α]
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P)
    {Y : Fin k → Fin n → Ω → S} (hY_ind : iIndepFun (fun p : Fin k × Fin n ↦ Y p.1 p.2) P)
    (hY_law : ∀ (r : Fin k) (i : Fin n), HasLaw (Y r i) α P)
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ)
    (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) (hΨ0 : 0 ≤ Ψ 0) :
    ∫⁻ ω, ENNReal.ofReal (Ψ |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ X (e r) ω)|) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal
        (Ψ ((deLaPenaConst k : ℝ) * |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ Y r (e r) ω)|)) ∂P :=
  lintegral_de_la_pena_decoupling_of_iIndepFun hkn α hX_ind hX_law hY_ind hY_law
    hΦ_sym hΦ_meas hΦ_int hΨ_conv hΨ_mono hΨ0

/-- Random-variable Bochner-integral form of de la Peña's convex decoupling inequality for an
i.i.d. sample and $k$ independent copies. -/
theorem integral_de_la_pena_decoupling_of_iIndepFun_uStat {k n : ℕ} (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} (α : Measure S) [IsProbabilityMeasure α]
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P)
    {Y : Fin k → Fin n → Ω → S} (hY_ind : iIndepFun (fun p : Fin k × Fin n ↦ Y p.1 p.2) P)
    (hY_law : ∀ (r : Fin k) (i : Fin n), HasLaw (Y r i) α P)
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0))
    (hΨ_rhs : Integrable (fun ω : Ω ↦
      Ψ ((deLaPenaConst k : ℝ) * |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ Y r (e r) ω)|)) P) :
    Integrable (fun ω : Ω ↦ Ψ |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ X (e r) ω)|) P ∧
    ∫ ω, Ψ |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ X (e r) ω)| ∂P ≤
      ∫ ω, Ψ ((deLaPenaConst k : ℝ) * |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ Y r (e r) ω)|) ∂P :=
  integral_de_la_pena_decoupling_of_iIndepFun hkn α hX_ind hX_law hY_ind hY_law
    hΦ_sym hΦ_meas hΦ_int hΨ_conv hΨ_mono hΨ_rhs

/-! ### 2. Decoupled Multi-Sample Laplace Inequality -/

/-- Decoupled multi-sample Laplace inequality in extended-real logarithmic form over row-product
probability measures. -/
theorem ereal_log_lintegral_exp_decoupled_le_sum_uStat {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ENNReal.log (∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ y r (e r))))
        ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)) ≤
      ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ *
        ∑ e : Fin k ↪ Fin n, ENNReal.log (∫⁻ y : Fin k → Fin n → S,
          ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e (fun r ↦ y r (e r))))
          ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)) :=
  ereal_log_lintegral_exp_decoupled_le_sum hk1 hkn μ hΦ

/-- Random-variable decoupled multi-sample Laplace inequality for a mutually independent array
of random variables. -/
theorem ereal_log_lintegral_exp_decoupled_le_sum_of_iIndepFun_uStat {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {X : Fin k → Fin n → Ω → S}
    (hX_ind : iIndepFun (fun p : Fin k × Fin n ↦ X p.1 p.2) P)
    (hX_law : ∀ (r : Fin k) (i : Fin n), HasLaw (X r i) (μ i r) P)
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
        ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ X r (e r) ω))) ∂P) ≤
      ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ *
        ∑ e : Fin k ↪ Fin n, ENNReal.log (∫⁻ ω, ENNReal.ofReal
          (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e (fun r ↦ X r (e r) ω))) ∂P) :=
  ereal_log_lintegral_exp_decoupled_le_sum_of_iIndepFun hk1 hkn μ hX_ind hX_law hΦ

/-! ### 3. Logarithmic Moment Generating Function and Key Cumulant Bound -/

/-- Scaled logarithmic moment generating function
$\Lambda_n(\lambda; W) := n^{-1} \log \int \exp(\lambda n U_n(W))\,\mathrm{d}\alpha^{\otimes n}$
of an order-$k$ $U$-statistic. -/
def uStatLogMGF {k : ℕ} {S : Type*} [MeasurableSpace S] (α : Measure S)
    (W : (Fin k → S) → ℝ) (n : ℕ) (lam : ℝ) : EReal :=
  ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → S,
    ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))
    ∂(Measure.pi fun _ : Fin n ↦ α))

/-- Definitional formula for `uStatLogMGF`. -/
theorem uStatLogMGF_def {k : ℕ} {S : Type*} [MeasurableSpace S] (α : Measure S)
    (W : (Fin k → S) → ℝ) (n : ℕ) :
    uStatLogMGF α W n = fun lam : ℝ ↦
      ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))
        ∂(Measure.pi fun _ : Fin n ↦ α)) := by
  ext lam; rw [uStatLogMGF]

/-- Evaluation of `uStatLogMGF`. -/
@[simp]
theorem uStatLogMGF_apply {k : ℕ} {S : Type*} [MeasurableSpace S] (α : Measure S)
    (W : (Fin k → S) → ℝ) (n : ℕ) (lam : ℝ) :
    uStatLogMGF α W n lam =
      ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))
        ∂(Measure.pi fun _ : Fin n ↦ α)) := by
  rw [uStatLogMGF]

/-- Upper bound on the scaled $U$-statistic logarithmic moment generating function in terms of
a single-block exponential moment over $\alpha^{\otimes k}$. -/
theorem uStatLogMGF_le {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 < lam) :
    uStatLogMGF α W n lam ≤
      ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) :=
  ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le hk2 hkn α hW_meas hW_int hlam

/-- Random-variable form of the scaled $U$-statistic logarithmic moment generating function
bound for an i.i.d. sample with common law $\alpha$. -/
theorem ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le_of_iIndepFun_uStat {k n : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (α : Measure S) [IsProbabilityMeasure α]
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P)
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 < lam) :
    ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ ω,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W (fun i ↦ X i ω))) ∂P) ≤
      ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) :=
  ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le_of_iIndepFun hk2 hkn α hX_ind hX_law
    hW_meas hW_int hlam

end Papers.arxiv_1804_02071

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.NumericalAnalysis.Collocation.LegendreIndefiniteIntegration
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Collocation Applications: ODE Initial Value Problems and Wiener–Hopf Integral Equations

This module formalizes Subsections 4.3(iv)–(v) of Frank Stenger, *Indefinite Integration Operators
Identities and their Approximations* (`arXiv:1809.05607v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1809_05607.ode_ivp_iff_integral_eq`,
  `Papers.arxiv_1809_05607.volterra_picard_exist_unique`,
  `Papers.arxiv_1809_05607.ode_colloc_contracting_exist_unique`,
  `Papers.arxiv_1809_05607.ode_colloc_residual_eq`,
  `Papers.arxiv_1809_05607.tan_solves_riccati_ivp`,
  `Papers.arxiv_1809_05607.riccati_colloc_system_eq`,
  `Papers.arxiv_1809_05607.riccati_colloc_affine_zero_half`: Volterra equivalence, Picard and
  collocation Banach contraction existence and uniqueness, collocation residual vanishing for
  polynomial right-hand sides, the analytic Riccati solution $y(t) = \tan t$, and the algebraic
  Riccati collocation equation $Y = X + C Y_2$ on $(0, 1 / 2)$ (§4.3(iv)).
- `Papers.arxiv_1809_05607.wienerHopf_integral_split`,
  `Papers.arxiv_1809_05607.wienerHopfKernel`,
  `Papers.arxiv_1809_05607.wienerHopf_solution_iff`,
  `Papers.arxiv_1809_05607.wienerHopf_special_g_coeff`,
  `Papers.arxiv_1809_05607.wienerHopf_transforms_eq`,
  `Papers.arxiv_1809_05607.counterexample_eq_4_28_sign`,
  `Papers.arxiv_1809_05607.wienerHopf_colloc_matrix_eq`,
  `Papers.arxiv_1809_05607.wienerHopf_colloc_pos_diagonalizable`,
  `Papers.arxiv_1809_05607.wienerHopf_colloc_neg_diagonalizable`: half-line convolution splitting,
  exact existence and uniqueness of $f(t) = g(t) - c\,e^{-t}$ ($c = \frac{1}{2}\int_0^1 e^t g$)
  for the piecewise exponential Wiener–Hopf equation on $(0, 1)$, exact evaluation $c = \sinh(1/2)$,
  half-line transforms $\widehat{k^+}$ and $\widehat{k^-}$, and matrix operational collocation
  identities (§4.3(v)).

## Source correspondence

- Subsection 4.3(iv), Equations (4.16)–(4.21): `ode_ivp_iff_integral_eq` through
  `riccati_colloc_affine_zero_half`.
- Subsection 4.3(v), Equations (4.22)–(4.29): `wienerHopf_integral_split` through
  `wienerHopf_colloc_neg_diagonalizable`.

## Formalization notes

1. **Affine scaling factor on $(0, 1 / 2)$ in Subsection 4.3(iv) (`arXiv:1809.05607v2`, lines
   1273–1275)**: Mapping $(-1, 1)$ onto $(0, 1 / 2)$ ($b - a = 1 / 2$) uses
   $\xi_j = (1 + x_j) / 4$ and $C = \frac{1}{4} A^+$ rather than $(1 + x_j) / 2$ and
   $\frac{1}{2} A^+$ (`riccati_colloc_affine_zero_half`, `counterexample_riccati_half_scaling`).
2. **Sign of $\widehat{k^-}$ in Equation (4.28) (`arXiv:1809.05607v2`, lines 1441–1443)**:
   With $k^-(x) = -e^{-x}$ on $(-2, 0)$, the integral evaluates to
   $-\int_{-2}^0 e^{i x t} e^{-t}\,dt = -2\,\exp(1 - i x)\,\frac{\sinh(1 - i x)}{1 - i x}$,
   opposite in sign to $+2\,\exp(1 - i x)\,\frac{\sinh(1 - i x)}{1 - i x}$ printed in Eq. (4.28)
   (`wienerHopf_transforms_eq`, `counterexample_eq_4_28_sign`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix PaperLib Polynomial Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1809_05607

private lemma mem_spectrum_of_diagonalizable {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X.det) (hM : M = X * Matrix.diagonal lam * X⁻¹) (j : Fin n) :
    lam j ∈ spectrum ℂ M := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  let ej : Fin n → ℂ := Pi.single j 1
  have hej_ne : ej ≠ 0 := fun h0 ↦ by simpa [ej] using congrFun h0 j
  have hXej_ne : X *ᵥ ej ≠ 0 := by
    intro h0
    have h1 := congrArg (X⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact hej_ne h1
  refine ⟨X *ᵥ ej, hXej_ne, ?_⟩
  calc M *ᵥ (X *ᵥ ej)
      = (X * Matrix.diagonal lam * X⁻¹) *ᵥ (X *ᵥ ej) := by rw [hM]
    _ = ((X * Matrix.diagonal lam) * (X⁻¹ * X)) *ᵥ ej := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (X * Matrix.diagonal lam) *ᵥ ej := by
        rw [Matrix.nonsing_inv_mul _ hX, Matrix.mul_one]
    _ = X *ᵥ (Matrix.diagonal lam *ᵥ ej) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = X *ᵥ (lam j • ej) := by
        congr 1
        ext k
        by_cases hkj : k = j <;> simp [ej, hkj]
    _ = lam j • (X *ᵥ ej) := Matrix.mulVec_smul X (lam j) ej

private lemma inv_eq_of_diagonalizable {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X.det) (hM : M = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, lam j ≠ 0) :
    M⁻¹ = X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hM]
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfn : (fun j : Fin n ↦ lam j * (lam j)⁻¹) = fun _ ↦ 1 :=
      funext fun j ↦ mul_inv_cancel₀ (hlam j)
    rw [hfn, Matrix.diagonal_one]
  calc X * Matrix.diagonal lam * X⁻¹ * (X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹)
      = X * Matrix.diagonal lam * (X⁻¹ * X) * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ := by
          simp only [mul_assoc]
    _ = X * (Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * X⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hX, mul_one, mul_assoc X]
    _ = 1 := by rw [hdiag, mul_one, Matrix.mul_nonsing_inv _ hX]

private lemma analyticCalc_one_sub_I_mul_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC_unit : IsUnit C) (hC_re : ∀ z ∈ spectrum ℂ C, 0 ≤ z.re) :
    Matrix.analyticCalc (fun z : ℂ ↦ (1 - Complex.I * z)⁻¹) (Complex.I • C⁻¹) =
      C * (1 + C)⁻¹ := by
  let M : Matrix (Fin n) (Fin n) ℂ := Complex.I • C⁻¹
  let U : Set ℂ := {(-Complex.I)}ᶜ
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl
  have hdetC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC_unit
  have hMU : spectrum ℂ M ⊆ U := by
    intro μ hμ hmem
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv, hMv⟩ := hμ
    have hCM : C *ᵥ (M *ᵥ v) = Complex.I • v := by
      dsimp [M]
      rw [Matrix.mulVec_mulVec, mul_smul_comm, Matrix.mul_nonsing_inv _ hdetC,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_smul] at hCM
    have hv_eig : C *ᵥ v = (-1 : ℂ) • v := by
      have h1 := congrArg (Complex.I • ·) hCM
      simp only [smul_smul] at h1
      have hI1 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rwa [hI1, hI2, one_smul] at h1
    have hmemC : (-1 : ℂ) ∈ spectrum ℂ C :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hv_eig⟩
    have hre := hC_re (-1) hmemC
    norm_num at hre
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - Complex.I * z)⁻¹) U :=
    ((differentiableOn_const 1).sub (differentiableOn_id.const_mul Complex.I)).fun_inv
      fun z hz h0 ↦ hz <| by
        rw [Set.mem_singleton_iff]
        have hIz : Complex.I * z = 1 := (sub_eq_zero.mp h0).symm
        calc z = -Complex.I * (Complex.I * z) := by
              rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
          _ = -Complex.I := by rw [hIz, mul_one]
  have hdiff_den : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - Complex.I * z) U :=
    (differentiableOn_const 1).sub (differentiableOn_id.const_mul Complex.I)
  have hden_eq : Matrix.holoCalc U (fun z : ℂ ↦ 1 - Complex.I * z) M = 1 + C⁻¹ := by
    have h1 : Matrix.holoCalc U (fun z : ℂ ↦ (1 : ℂ) - Complex.I * z) M =
        Matrix.holoCalc U (fun _ : ℂ ↦ (1 : ℂ)) M -
          Matrix.holoCalc U (fun z : ℂ ↦ Complex.I * z) M :=
      Matrix.holoCalc_sub hU_open hMU (differentiableOn_const 1)
        (differentiableOn_id.const_mul Complex.I)
    have h2 : Matrix.holoCalc U (fun z : ℂ ↦ Complex.I * z) M = Complex.I • M := by
      have hid' : (fun z : ℂ ↦ Complex.I * z) = fun z : ℂ ↦ Complex.I * id z := rfl
      rw [hid', Matrix.holoCalc_smul U Complex.I id M, Matrix.holoCalc_id hU_open hMU]
    rw [h1, Matrix.holoCalc_one hU_open hMU, h2]
    dsimp [M]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  have hden_unit : IsUnit (1 + C⁻¹) := by
    rw [← hden_eq]
    have hspec_den : spectrum ℂ (Matrix.holoCalc U (fun z : ℂ ↦ 1 - Complex.I * z) M) ⊆
        {(0 : ℂ)}ᶜ := by
      have hG_an : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.I * z) μ :=
        fun _ _ ↦ analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
      rw [← Matrix.analyticCalc_eq_holoCalc hU_open hMU hdiff_den,
        Matrix.spectrum_analyticCalc hG_an]
      rintro _ ⟨μ, hμ, rfl⟩ h0
      rw [Set.mem_singleton_iff] at h0
      exact hMU hμ <| by
        rw [Set.mem_singleton_iff]
        have hIμ : Complex.I * μ = 1 := (sub_eq_zero.mp h0).symm
        calc μ = -Complex.I * (Complex.I * μ) := by
              rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
          _ = -Complex.I := by rw [hIμ, mul_one]
    exact (spectrum.zero_notMem_iff (R := ℂ)).mp fun h0 ↦ hspec_den h0 rfl
  have hholo : Matrix.holoCalc U (fun z : ℂ ↦ (1 - Complex.I * z)⁻¹) M = (1 + C⁻¹)⁻¹ := by
    have hmul : Matrix.holoCalc U (fun z : ℂ ↦ (1 - Complex.I * z)⁻¹) M *
        Matrix.holoCalc U (fun z : ℂ ↦ 1 - Complex.I * z) M = 1 := by
      rw [← Matrix.holoCalc_mul hU_open hMU hdiff hdiff_den]
      have hcongr : Matrix.holoCalc U (fun z : ℂ ↦ (1 - Complex.I * z)⁻¹ * (1 - Complex.I * z)) M =
          Matrix.holoCalc U (fun _ : ℂ ↦ (1 : ℂ)) M := by
        refine Matrix.holoCalc_congr hU_open hMU fun z hz ↦ inv_mul_cancel₀ fun h0 ↦ hz <| by
          rw [Set.mem_singleton_iff]
          have hIz : Complex.I * z = 1 := (sub_eq_zero.mp h0).symm
          calc z = -Complex.I * (Complex.I * z) := by
                rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
            _ = -Complex.I := by rw [hIz, mul_one]
      rw [hcongr, Matrix.holoCalc_one hU_open hMU]
    rw [hden_eq] at hmul
    exact Matrix.inv_eq_left_inv hmul |>.symm
  rw [Matrix.analyticCalc_eq_holoCalc hU_open hMU hdiff, hholo]
  have h1C_unit : IsUnit (1 + C) := by
    have hC1 : 1 + C = C * (1 + C⁻¹) := by
      rw [mul_add, mul_one, Matrix.mul_nonsing_inv _ hdetC, add_comm]
    rw [hC1]
    exact hC_unit.mul hden_unit
  have hdet1C : IsUnit (1 + C).det := (Matrix.isUnit_iff_isUnit_det _).mp h1C_unit
  refine Matrix.inv_eq_right_inv ?_
  calc (1 + C⁻¹) * (C * (1 + C)⁻¹)
      = ((1 + C⁻¹) * C) * (1 + C)⁻¹ := by rw [mul_assoc]
    _ = (C + C⁻¹ * C) * (1 + C)⁻¹ := by rw [add_mul, one_mul]
    _ = (C + 1) * (1 + C)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdetC]
    _ = (1 + C) * (1 + C)⁻¹ := by rw [add_comm C 1]
    _ = 1 := Matrix.mul_nonsing_inv _ hdet1C

private lemma integral_Ioi_exp_neg_smul_cexp {z : ℂ} (hz : -(1 : ℝ) < z.im) :
    -(∫ y in Ioi (0 : ℝ), Real.exp (-y) • Complex.exp (Complex.I * z * y)) =
      -((1 - Complex.I * z)⁻¹) := by
  let α : ℂ := 1 - Complex.I * z
  have hre : 0 < α.re := by
    simp only [α, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub]
    linarith
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have h1 : (fun y : ℝ ↦ Real.exp (-y) • Complex.exp (Complex.I * z * y)) =
      fun y : ℝ ↦ Complex.exp (-α * y) := by
    ext y
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [α, Complex.ofReal_neg]; ring
  rw [h1]
  have hd : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -α⁻¹ * Complex.exp (-α * t)) (Complex.exp (-α * y)) y :=
    fun y _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -α * (t : ℂ)) (-α) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-α)
      convert h1.cexp.const_mul (-α⁻¹) using 1; field_simp [hα_ne]
  have hint : IntegrableOn (fun y : ℝ ↦ Complex.exp (-α * y)) (Ioi 0) volume :=
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hre) 0)
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-α * y)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re])
  have htend : Tendsto (fun t : ℝ ↦ -α⁻¹ * Complex.exp (-α * t)) atTop (𝓝 0) := by
    rw [← mul_zero (-α⁻¹)]
    refine Tendsto.const_mul (-α⁻¹) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-α * t)‖) = fun t : ℝ ↦ Real.exp (-α.re * t) := by
      ext t; rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hre))
  have hint_eq : ∫ y in Ioi (0 : ℝ), Complex.exp (-α * y) = α⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]; simp
  rw [hint_eq]

/-! ### 5. ODE Initial Value Problems and the Riccati Equation (§4.3(iv), Eqs. 4.16–4.21) -/

section OrdinaryDifferentialEquations

/-- **Equivalence between a first-order ODE IVP and the Volterra integral equation**: for a
continuous function $y$ on $[a, b]$ and a continuous right-hand side $t \mapsto f(t, y(t))$ on
$[a, b]$, $y$ satisfies $y(a) = y_a$ and $y'(t) = f(t, y(t))$ on $[a, b]$ if and only if
$y(x) = y_a + \int_a^x f(t, y(t))\,dt$ for all $x \in [a, b]$. -/
theorem ode_ivp_iff_integral_eq {a b : ℝ} (hab : a ≤ b) (ya : ℝ) {f : ℝ → ℝ → ℝ}
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Set.Icc a b))
    (hfy_cont : ContinuousOn (fun t ↦ f t (y t)) (Set.Icc a b)) :
    (y a = ya ∧ ∀ x ∈ Set.Icc a b, HasDerivWithinAt y (f x (y x)) (Set.Icc a b) x) ↔
      ∀ x ∈ Set.Icc a b, y x = ya + ∫ t in a..x, f t (y t) := by
  constructor
  · rintro ⟨hya, hderiv⟩ x hx
    have hsub : Set.uIcc a x ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hx.1]
      exact Set.Icc_subset_Icc le_rfl hx.2
    have hint : IntervalIntegrable (fun t ↦ f t (y t)) volume a x :=
      (hfy_cont.mono hsub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hy_cont.mono (Set.Icc_subset_Icc le_rfl hx.2))
      (fun t ht ↦ (hderiv t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))) hint
    linarith
  · intro hint_eq
    refine ⟨?_, ?_⟩
    · have h0 := hint_eq a ⟨le_rfl, hab⟩
      simpa using h0
    · intro x hx
      have hsub : Set.uIcc a x ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc le_rfl hx.2
      have hint_ax : IntervalIntegrable (fun t ↦ f t (y t)) volume a x :=
        (hfy_cont.mono hsub).intervalIntegrable
      have hG : HasDerivWithinAt (fun u ↦ ya + ∫ t in a..u, f t (y t)) (f x (y x))
          (Set.Icc a b) x := by
        have hderiv_right : HasDerivWithinAt (fun u ↦ ∫ t in a..u, f t (y t)) (f x (y x))
            (Set.Icc a b) x := by
          rcases eq_or_lt_of_le hab with rfl | hab_lt
          · have hax : x = a := le_antisymm hx.2 hx.1
            subst hax
            rw [Set.Icc_self]
            refine hasDerivWithinAt_iff_tendsto.mpr ?_
            rw [nhdsWithin_singleton, tendsto_pure_left]
            intro s hs
            exact mem_of_mem_nhds (by simpa using hs)
          · rcases eq_or_lt_of_le hx.2 with rfl | hxb
            · have hmeas : StronglyMeasurableAtFilter (fun t ↦ f t (y t))
                  (𝓝[Set.Iic x] x) volume := by
                refine ⟨Set.Icc a x, ?_, (hfy_cont.mono (by rfl)).aestronglyMeasurable
                  measurableSet_Icc⟩
                rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                exact ⟨Set.Ioi a, Ioi_mem_nhds hab_lt, fun t ht ↦ ⟨ht.1.le, ht.2⟩⟩
              have hftc := intervalIntegral.integral_hasDerivWithinAt_right hint_ax
                (s := Set.Iic x) (t := Set.Iic x) hmeas
                ((hfy_cont.continuousWithinAt hx).mono_of_mem_nhdsWithin (by
                  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                  exact ⟨Set.Ioi a, Ioi_mem_nhds hab_lt, fun t ht ↦ ⟨ht.1.le, ht.2⟩⟩))
              exact hftc.mono Set.Icc_subset_Iic_self
            · rcases eq_or_lt_of_le hx.1 with rfl | hax
              · have hmeas' : StronglyMeasurableAtFilter (fun t ↦ f t (y t))
                    (𝓝[>] a) volume := by
                  refine ⟨Set.Icc a b, ?_, hfy_cont.aestronglyMeasurable measurableSet_Icc⟩
                  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                  exact ⟨Set.Iio b, Iio_mem_nhds hxb, fun t ht ↦ ⟨ht.2.le, ht.1.le⟩⟩
                have hlim' : ContinuousWithinAt (fun t ↦ f t (y t)) (Set.Ioi a) a :=
                  (hfy_cont.continuousWithinAt hx).mono_of_mem_nhdsWithin (by
                    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                    exact ⟨Set.Iio b, Iio_mem_nhds hxb, fun t ht ↦ ⟨ht.2.le, ht.1.le⟩⟩)
                have hftc := intervalIntegral.integral_hasDerivWithinAt_right hint_ax
                  (s := Set.Ici a) (t := Set.Ioi a) hmeas' hlim'
                exact hftc.mono Set.Icc_subset_Ici_self
              · have hopen : Set.Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hax hxb
                have hcont_at : ContinuousAt (fun t ↦ f t (y t)) x :=
                  hfy_cont.continuousAt (Filter.mem_of_superset hopen Set.Ioo_subset_Icc_self)
                have hmeas : StronglyMeasurableAtFilter (fun t ↦ f t (y t)) (𝓝 x) volume :=
                  ⟨Set.Icc a b, Filter.mem_of_superset hopen Set.Ioo_subset_Icc_self,
                    hfy_cont.aestronglyMeasurable measurableSet_Icc⟩
                exact (intervalIntegral.integral_hasDerivAt_right hint_ax
                  hmeas hcont_at).hasDerivWithinAt
        have hconst := (hasDerivWithinAt_const x (Set.Icc a b) ya).add hderiv_right
        rw [zero_add] at hconst
        exact hconst
      have heq_f : y =ᶠ[𝓝[Set.Icc a b] x] fun u ↦ ya + ∫ t in a..u, f t (y t) :=
        eventually_nhdsWithin_of_forall fun u hu ↦ hint_eq u hu
      exact hG.congr_of_eventuallyEq heq_f (hint_eq x hx)

/-- **Picard–Lindelöf global existence and uniqueness on $[a, b]$ via Banach contraction on the
Picard operator**: if $f \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is continuous on
$[a, b] \times \mathbb{R}$ and uniformly $K$-Lipschitz in $y$ on $[a, b]$ with $K(b - a) < 1$,
then the Volterra integral equation $y(x) = y_a + \int_a^x f(t, y(t))\,dt$ has a unique continuous
solution on $[a, b]$. -/
theorem volterra_picard_exist_unique {a b : ℝ} (hab : a ≤ b) (ya : ℝ) {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2))
    {K : NNReal} (hf_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K (f t))
    (hK : (K : ℝ) * (b - a) < 1) :
    ∃! y : C(Set.Icc a b, ℝ),
      ∀ x : Set.Icc a b, y x = ya + ∫ t in a..(x : ℝ), f t (y ⟨max a (min t b),
        ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩⟩) := by
  let X := C(Set.Icc a b, ℝ)
  let clamp : ℝ → Set.Icc a b := fun t ↦
    ⟨max a (min t b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hclamp_id : ∀ t ∈ Set.Icc a b, (clamp t : ℝ) = t := fun t ht ↦ by
    change max a (min t b) = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  let T : X → X := fun y ↦
    ⟨fun x ↦ ya + ∫ t in a..(x : ℝ), f t (y (clamp t)), by
      have hcont_g : Continuous (fun t : ℝ ↦ f t (y (clamp t))) :=
        hf_cont.comp (continuous_id.prodMk (y.continuous.comp hclamp_cont))
      have hint_g : Continuous fun u : ℝ ↦ ∫ t in a..u, f t (y (clamp t)) :=
        intervalIntegral.continuous_primitive (fun u v ↦ hcont_g.intervalIntegrable u v) a
      exact continuous_const.add (hint_g.comp continuous_subtype_val)⟩
  let r : NNReal := K * Real.toNNReal (b - a)
  have hr_val : (r : ℝ) = (K : ℝ) * (b - a) := by
    dsimp [r]
    rw [max_eq_left (sub_nonneg.mpr hab)]
  have hr : r < 1 := by exact_mod_cast hr_val.symm ▸ hK
  have hcontract : ContractingWith r T := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg r) dist_nonneg)]
    intro x
    dsimp [T]
    rw [Real.dist_eq, add_sub_add_left_eq_sub]
    have hcont₁ : Continuous (fun t : ℝ ↦ f t (y₁ (clamp t))) :=
      hf_cont.comp (continuous_id.prodMk (y₁.continuous.comp hclamp_cont))
    have hcont₂ : Continuous (fun t : ℝ ↦ f t (y₂ (clamp t))) :=
      hf_cont.comp (continuous_id.prodMk (y₂.continuous.comp hclamp_cont))
    have hsub_le : ‖∫ t in a..(x : ℝ), (f t (y₁ (clamp t)) - f t (y₂ (clamp t)))‖ ≤
        (K : ℝ) * dist y₁ y₂ * |(x : ℝ) - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro t ht
      rw [Set.uIoc_of_le x.2.1] at ht
      have ht_mem : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.trans x.2.2⟩
      have hlip := (hf_lip t ht_mem).dist_le_mul (y₁ (clamp t)) (y₂ (clamp t))
      rw [Real.dist_eq] at hlip
      have hdist_le : dist (y₁ (clamp t)) (y₂ (clamp t)) ≤ dist y₁ y₂ :=
        ContinuousMap.dist_apply_le_dist _
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg K))
    rw [intervalIntegral.integral_sub (hcont₁.intervalIntegrable a x)
      (hcont₂.intervalIntegrable a x)] at hsub_le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr x.2.1)] at hsub_le
    have hlen : (x : ℝ) - a ≤ b - a := sub_le_sub_right x.2.2 a
    have hle_rhs : (K : ℝ) * dist y₁ y₂ * ((x : ℝ) - a) ≤ (K : ℝ) * dist y₁ y₂ * (b - a) :=
      mul_le_mul_of_nonneg_left hlen (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)
    have hr_eq : (r : ℝ) * dist y₁ y₂ = (K : ℝ) * dist y₁ y₂ * (b - a) := by
      rw [hr_val]; ring
    exact hsub_le.trans (hle_rhs.trans_eq hr_eq.symm)
  refine ⟨hcontract.fixedPoint T, ?_, fun y hy ↦ ?_⟩
  · intro x
    have hfix := hcontract.fixedPoint_isFixedPt
    exact (congrArg (fun φ : X ↦ φ x) hfix).symm
  · refine hcontract.fixedPoint_unique ?_
    ext x
    exact (hy x).symm

/-- **Collocation nonlinear algebraic equation for first-order ODE IVPs**: given distinct nodes
$x_j$ and an integrable weight $w$, a solution $y$ of
$y(x_j) = y_a + \int_a^{x_j} w(t) f(t, y(t))\,dt$ satisfies the exact collocation fixed-point
equation $y(x_j) = y_a + \sum_k C_{jk} f(x_k, y(x_k))$ whenever $t \mapsto f(t, y(t))$ is a
polynomial of degree $< n$. -/
theorem ode_colloc_residual_eq {n : ℕ} {a : ℝ} {x : Fin n → ℝ} (hx : Set.InjOn x Set.univ)
    {w : ℝ → ℝ} (hw : ∀ t, IntervalIntegrable w volume a t) (ya : ℝ) {f : ℝ → ℝ → ℝ}
    {y : ℝ → ℝ} (hode : ∀ j : Fin n, y (x j) = ya + ∫ t in a..x j, w t * f t (y t))
    {P : ℝ[X]} (hPdeg : P.degree < (n : WithBot ℕ))
    (hpoly : ∀ t, P.eval t = f t (y t)) :
    let C := Collocation.indefIntMatrixPos a x w
    ∀ j : Fin n, y (x j) = ya + (C *ᵥ fun k ↦ f (x k) (y (x k))) j := by
  intro C j
  rw [hode j]
  congr 1
  have hL : P = ∑ k : Fin n, Polynomial.C (f (x k) (y (x k))) *
      Lagrange.basis Finset.univ x k := by
    have hcard : P.degree < ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
      simpa using hPdeg
    have hx' : Set.InjOn x (Finset.univ : Finset (Fin n)) :=
      fun a _ b _ h ↦ hx trivial trivial h
    exact Lagrange.eq_interpolate_of_eval_eq (fun k ↦ f (x k) (y (x k))) hx' hcard
      fun k _ ↦ hpoly (x k)
  have hfun : (fun t : ℝ ↦ w t * f t (y t)) = fun t : ℝ ↦ ∑ k : Fin n,
      f (x k) (y (x k)) * (w t * (Lagrange.basis Finset.univ x k).eval t) := by
    ext t
    rw [← hpoly t, hL, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp only [Matrix.mulVec, dotProduct, C, Collocation.indefIntMatrixPos_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul (f (x k) (y (x k))),
      mul_comm (∫ t in a..x j, (Lagrange.basis Finset.univ x k).eval t * w t)
        (f (x k) (y (x k)))]
    refine congrArg (f (x k) (y (x k)) * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
    exact mul_comm (w t) ((Lagrange.basis Finset.univ x k).eval t)
  · intro k _
    have hcont_b : Continuous (fun t : ℝ ↦ (Lagrange.basis Finset.univ x k).eval t) :=
      Polynomial.continuous_eval₂ (Lagrange.basis Finset.univ x k) (RingHom.id ℝ)
    exact ((hw (x j)).mul_continuousOn hcont_b.continuousOn).const_mul _

private lemma riccati_tan_hasDerivAt {b : ℝ} (hb : b < Real.pi / 2) :
    ∀ x ∈ Set.Icc 0 b, HasDerivAt Real.tan (1 + (Real.tan x) ^ 2) x := fun x hx ↦ by
  have hcos : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt hb⟩).ne'
  refine (Real.hasDerivAt_tan hcos).congr_deriv ?_
  have hid := Real.sin_sq_add_cos_sq x
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  linarith [hid]

/-- **Exact analytic solution to the Riccati IVP**: $y(t) = \tan t$ solves $y'(t) = 1 + y(t)^2$,
$y(0) = 0$ uniquely on $[0, 1 / 2]$, and satisfies the Volterra integral equation
$\tan x = \int_0^x (1 + \tan^2 t)\,dt$. -/
theorem tan_solves_riccati_ivp :
    Real.tan 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt Real.tan (1 + Real.tan t ^ 2) t) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        Real.tan x = ∫ t in (0 : ℝ)..x, (1 + Real.tan t ^ 2)) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 2)) →
        g 0 = 0 →
        (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (1 + g t ^ 2) t) →
        Set.EqOn g Real.tan (Set.Icc 0 (1 / 2))) := by
  have hpi2 : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt Real.tan (1 + Real.tan t ^ 2) t :=
    riccati_tan_hasDerivAt hpi2
  have hcont_tan : ContinuousOn Real.tan (Set.Icc 0 (1 / 2)) := fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt
  refine ⟨Real.tan_zero, hd, ?_, ?_⟩
  · intro x hx
    have hint : IntervalIntegrable (fun t ↦ 1 + Real.tan t ^ 2) volume 0 x :=
      ((continuousOn_const.add (hcont_tan.pow 2)).mono
        (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd t (by
      rw [Set.uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩)) hint, Real.tan_zero,
      sub_zero]
  · intro g hg_cont hg0 hgd
    let φ : ℝ → ℝ := fun t ↦ Real.arctan (g t) - t
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt φ 0 t := by
      intro t ht
      have harc : HasDerivAt (fun s ↦ Real.arctan (g s))
          (1 / (1 + g t ^ 2) * (1 + g t ^ 2)) t :=
        (Real.hasDerivAt_arctan (g t)).comp t (hgd t ht)
      have hpos : 1 + g t ^ 2 ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hpos] at harc
      exact (harc.sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hφ_const : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), φ t = φ 0 := by
      intro t ht
      have hφ_cont : ContinuousOn φ (Set.Icc 0 (1 / 2)) :=
        (Real.continuous_arctan.comp_continuousOn hg_cont).sub continuousOn_id
      have hge : φ 0 ≤ φ t :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 2)) hφ_cont
          (fun s hs ↦ (hφ_deriv s (interior_subset hs)).hasDerivWithinAt)
          (fun _ _ ↦ le_rfl) ⟨le_rfl, by norm_num⟩ ht ht.1
      have hle : φ t ≤ φ 0 :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) (1 / 2)) hφ_cont
          (fun s hs ↦ (hφ_deriv s (interior_subset hs)).hasDerivWithinAt)
          (fun _ _ ↦ le_rfl) ⟨le_rfl, by norm_num⟩ ht ht.1
      exact le_antisymm hle hge
    intro t ht
    have h0 : φ t = 0 := by
      rw [hφ_const t ht]
      simp [φ, hg0]
    have harc_eq : Real.arctan (g t) = t := sub_eq_zero.mp h0
    calc g t = Real.tan (Real.arctan (g t)) := (Real.tan_arctan (g t)).symm
      _ = Real.tan t := by rw [harc_eq]

/-- **Algebraic Riccati collocation equation $Y = x + C Y_2$**: for $1 \le n$ and any $n$ distinct
nodes $x_j$, the unweighted forward integration matrix $C = \mathrm{indefIntMatrixPos}\ 0\ x\ 1$
satisfies $C \mathbf{1} = x$ and $C (1 + Y^2) = x + C Y^2$. -/
theorem riccati_colloc_system_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Set.InjOn x Set.univ) (Y : Fin n → ℝ) :
    let C := Collocation.indefIntMatrixPos 0 x (fun _ ↦ 1)
    C *ᵥ (fun _ ↦ (1 : ℝ)) = x ∧
      C *ᵥ (fun k ↦ 1 + Y k ^ 2) = x + C *ᵥ (fun k ↦ Y k ^ 2) := by
  intro C
  have h1 : C *ᵥ (fun _ ↦ (1 : ℝ)) = x := by
    ext j
    have hdeg : (1 : ℝ[X]).degree < (n : WithBot ℕ) := by
      rw [Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le zero_lt_one hn)
    have hode := ode_colloc_residual_eq (a := 0) (w := fun _ ↦ (1 : ℝ)) hx
      (fun _ ↦ intervalIntegrable_const) 0
      (f := fun _ _ ↦ 1) (y := id) (fun i ↦ by simp [smul_eq_mul])
      hdeg (fun _ ↦ by simp) j
    simpa [C] using hode.symm
  refine ⟨h1, ?_⟩
  have hsplit : (fun k : Fin n ↦ 1 + Y k ^ 2) = (fun _ ↦ (1 : ℝ)) + (fun k ↦ Y k ^ 2) := rfl
  rw [hsplit, Matrix.mulVec_add, h1]

/-- **Banach contraction existence and uniqueness for the collocated ODE algebraic system**
(Note (1), Eqs. 4.18–4.19): on `Fin n → ℝ`, if `f (ξ k)` is `K`-Lipschitz for each node `ξ k` and
the scaled integration matrix `C = ((b - a) / 2) • A` satisfies
`|(b - a) / 2| * K * ∑ k, |A j k| ≤ r < 1` for every row `j`, then
`Y ↦ y_a • 1 + C *ᵥ (fun k ↦ f (ξ k) (Y k))` is a strict contraction with a unique fixed point. -/
theorem ode_colloc_contracting_exist_unique {n : ℕ} {a b : ℝ} (ya : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {f : ℝ → ℝ → ℝ}
    {K r : NNReal} (hr : r < 1)
    (hf_lip : ∀ k : Fin n, LipschitzWith K (f (ξ k)))
    (hrow : ∀ j : Fin n, |(b - a) / 2| * (K : ℝ) * (∑ k : Fin n, |A j k|) ≤ (r : ℝ)) :
    let C := ((b - a) / 2) • A
    let T : (Fin n → ℝ) → (Fin n → ℝ) := fun Y ↦ (fun _ ↦ ya) + C *ᵥ fun k ↦ f (ξ k) (Y k)
    ContractingWith r T ∧ ∃! Y : Fin n → ℝ, T Y = Y := by
  intro C T
  have hcontract : ContractingWith r T := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_⟩
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg r) dist_nonneg)]
    intro j
    dsimp [T, C]
    rw [Real.dist_eq, add_sub_add_left_eq_sub]
    have hdiff : ((((b - a) / 2) • A) *ᵥ fun k ↦ f (ξ k) (Y₁ k)) j -
        ((((b - a) / 2) • A) *ᵥ fun k ↦ f (ξ k) (Y₂ k)) j =
        ∑ k : Fin n, ((b - a) / 2 * A j k) * (f (ξ k) (Y₁ k) - f (ξ k) (Y₂ k)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff]
    calc |∑ k : Fin n, ((b - a) / 2 * A j k) * (f (ξ k) (Y₁ k) - f (ξ k) (Y₂ k))|
        ≤ ∑ k : Fin n, |((b - a) / 2 * A j k) * (f (ξ k) (Y₁ k) - f (ξ k) (Y₂ k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (|(b - a) / 2| * |A j k| * (K : ℝ)) * dist Y₁ Y₂ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hk := (hf_lip k).dist_le_mul (Y₁ k) (Y₂ k)
          rw [Real.dist_eq] at hk
          have hk' : |f (ξ k) (Y₁ k) - f (ξ k) (Y₂ k)| ≤ (K : ℝ) * dist Y₁ Y₂ :=
            hk.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist Y₁ Y₂ k) (NNReal.coe_nonneg K))
          have hmul := mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ |(b - a) / 2| * |A j k|)
          linarith
      _ = (|(b - a) / 2| * (K : ℝ) * ∑ k : Fin n, |A j k|) * dist Y₁ Y₂ := by
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (r : ℝ) * dist Y₁ Y₂ := mul_le_mul_of_nonneg_right (hrow j) dist_nonneg
  exact ⟨hcontract, hcontract.fixedPoint T, hcontract.fixedPoint_isFixedPt,
    fun Y hY ↦ hcontract.fixedPoint_unique hY⟩

/-- **Affine Riccati collocation scaling from `(-1, 1)` to `(0, 1 / 2)`** (Eq. 4.21): for `1 ≤ n`
and distinct interior nodes `x` in `(-1, 1)`, the affine nodes `ξ j = (1 + x j) / 4 ∈ (0, 1 / 2)`
have forward integration matrix `C = (1 / 4) • indefIntMatrixPos (-1) x 1` and satisfy
`C *ᵥ (1 + Y^2) = ξ + C *ᵥ Y^2`. -/
theorem riccati_colloc_affine_zero_half {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx_inj : Set.InjOn x Set.univ) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) (Y : Fin n → ℝ) :
    let ξ : Fin n → ℝ := fun j ↦ (1 + x j) / 4
    let A := Collocation.indefIntMatrixPos (-1) x (fun _ ↦ 1)
    let C := (1 / 4 : ℝ) • A
    (∀ j, ξ j ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      Collocation.indefIntMatrixPos 0 ξ (fun _ ↦ 1) = C ∧
      C *ᵥ (fun k ↦ 1 + Y k ^ 2) = ξ + C *ᵥ (fun k ↦ Y k ^ 2) := by
  intro ξ A C
  have hξ_mem : ∀ j, ξ j ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun j ↦ by
    have hj := hx_mem j
    exact ⟨by dsimp [ξ]; linarith [hj.1], by dsimp [ξ]; linarith [hj.2]⟩
  have hξ_eq : ξ = fun j ↦ (0 + (1 / 2 : ℝ)) / 2 + ((1 / 2 : ℝ) - 0) / 2 * x j := by
    ext j; dsimp [ξ]; ring
  have haff : Collocation.indefIntMatrixPos 0 ξ (fun _ ↦ 1) = C := by
    rw [hξ_eq, Collocation.indefIntMatrixPos_affine_const_one (by norm_num : (0 : ℝ) < 1 / 2) x]
    dsimp [C, A]; norm_num
  have hξ_inj : Set.InjOn ξ Set.univ := fun i _ j _ hij ↦ hx_inj trivial trivial (by
    dsimp [ξ] at hij; linarith)
  refine ⟨hξ_mem, haff, ?_⟩
  rw [← haff]
  exact (riccati_colloc_system_eq hn hξ_inj Y).2

/-- **Counterexample to unhalved scaling `(1 + x_j) / 2` and `(1 / 2) • A⁺` on `(0, 1 / 2)`**: for
`n = 1` and node `x = ![1 / 2] ∈ (-1, 1)`, `(1 + x 0) / 2 = 3 / 4 ∉ (0, 1 / 2)` and
`((1 / 2) • A⁺) *ᵥ 1 = ![3 / 4] ≠ ![(1 + x 0) / 4]`. -/
theorem counterexample_riccati_half_scaling :
    let x : Fin 1 → ℝ := ![1 / 2]
    let A := Collocation.indefIntMatrixPos (-1) x (fun _ ↦ 1)
    x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (1 + x 0) / 2 ∉ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (((1 / 2 : ℝ) • A) *ᵥ (fun _ ↦ (1 : ℝ))) 0 ≠ (1 + x 0) / 4 := by
  intro x A
  have hmem : x 0 ∈ Set.Ioo (-1 : ℝ) 1 := by simp [x]; norm_num
  have hnot : (1 + x 0) / 2 ∉ Set.Ioo (0 : ℝ) (1 / 2) := by simp [x]; norm_num
  have hA00 : A 0 0 = 3 / 2 := by
    change Collocation.indefIntMatrixPos (-1) x (fun _ ↦ 1) 0 0 = 3 / 2
    rw [Collocation.indefIntMatrixPos_apply]
    have hb : Lagrange.basis Finset.univ x 0 = 1 := by
      simp [Lagrange.basis_singleton (0 : Fin 1) (v := x)]
    rw [hb]; simp [x]; norm_num
  refine ⟨hmem, hnot, ?_⟩
  simp [Matrix.mulVec, dotProduct, hA00, x]
  norm_num

end OrdinaryDifferentialEquations

/-! ### 6. Wiener–Hopf Integral Equations (§4.3(v), Eqs. 4.22–4.29) -/

section WienerHopf

/-- **Half-line Wiener–Hopf convolution splitting** (Eqs. 4.22–4.23): for `x > 0` and integrable
`t ↦ k(x - t) f(t)` on `(0, ∞)`, the convolution splits into forward and backward parts
`∫_0^∞ k(x - t) f(t) dt = ∫_0^x k(x - t) f(t) dt + ∫_x^∞ k(x - t) f(t) dt`. -/
theorem wienerHopf_integral_split {k f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hint : IntegrableOn (fun t ↦ k (x - t) * f t) (Ioi 0) volume) :
    (∫ t in Ioi (0 : ℝ), k (x - t) * f t) =
      (∫ t in (0 : ℝ)..x, k (x - t) * f t) + ∫ t in Ioi x, k (x - t) * f t := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx.le).symm
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx.le)),
    intervalIntegral.integral_of_le hx.le]

/-- **Piecewise exponential Wiener–Hopf kernel** of Equation (4.27):
`k(x) = -e^{-x}` on `(-1, 0)` and on `(0, ∞)`, and `0` otherwise. -/
def wienerHopfKernel (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 0 then -Real.exp (-x)
  else if 0 < x then -Real.exp (-x)
  else 0

theorem wienerHopfKernel_def (x : ℝ) :
    wienerHopfKernel x =
      if -1 < x ∧ x < 0 then -Real.exp (-x)
      else if 0 < x then -Real.exp (-x)
      else 0 := rfl

private lemma wienerHopfKernel_half_sub_eq {t : ℝ} (ht0 : -1 / 2 < t) (ht1 : t < 3 / 2)
    (hne : t ≠ 1 / 2) :
    wienerHopfKernel (1 / 2 - t) = -Real.exp (t - 1 / 2) := by
  unfold wienerHopfKernel
  split_ifs with h1 h2
  · rw [neg_sub]
  · rw [neg_sub]
  · exfalso
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · exact h2 (sub_pos.mpr hlt)
    · exact hne rfl
    · exact h1 ⟨by linarith, sub_neg.mpr hgt⟩

/-- **Counterexample to the backward operator sign in Equation (4.24)**: for `k = wienerHopfKernel`,
`f ≡ 1` on `[0, 1]`, and `x = 1 / 2`, the true residual
`f x - ∫ t in 0..1, k (x - t) f t` equals `1 + Real.exp (1 / 2) - Real.exp (-1 / 2)`, whereas
subtracting the backward integral inside the outer minus sign (`f x - (q⁺ - q⁻)`) yields
`3 - Real.exp (-1 / 2) - Real.exp (1 / 2)`. -/
theorem counterexample_eq_4_24_sign :
    let f : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ := 1 / 2
    let qPos := ∫ t in (0 : ℝ)..x, wienerHopfKernel (x - t) * f t
    let qNeg := ∫ t in x..1, wienerHopfKernel (x - t) * f t
    qPos = Real.exp (-1 / 2) - 1 ∧
      qNeg = 1 - Real.exp (1 / 2) ∧
      f x - ∫ t in (0 : ℝ)..1, wienerHopfKernel (x - t) * f t =
        1 + Real.exp (1 / 2) - Real.exp (-1 / 2) ∧
      f x - (qPos - qNeg) = 3 - Real.exp (-1 / 2) - Real.exp (1 / 2) ∧
      f x - ∫ t in (0 : ℝ)..1, wienerHopfKernel (x - t) * f t ≠ f x - (qPos - qNeg) := by
  intro f x qPos qNeg
  have h_exp_int : ∀ a b : ℝ,
      ∫ t in a..b, (-Real.exp (t - 1 / 2)) = Real.exp (a - 1 / 2) - Real.exp (b - 1 / 2) :=
    fun a b ↦ by
      have hd : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun u : ℝ ↦ -Real.exp (u - 1 / 2)) (-Real.exp (t - 1 / 2)) t :=
        fun t _ ↦ by
          convert ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).exp.neg using 1
          · ext u; simp
          · simp
      have hint : IntervalIntegrable (fun t : ℝ ↦ -Real.exp (t - 1 / 2)) volume a b :=
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).neg.intervalIntegrable a b)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
  have hae_all : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 2 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (1 / 2 : ℝ))
  have hqPos : qPos = Real.exp (-1 / 2) - 1 := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), wienerHopfKernel (1 / 2 - t) * 1) =
        ∫ t in (0 : ℝ)..(1 / 2), -Real.exp (t - 1 / 2) :=
      intervalIntegral.integral_congr_ae (hae_all.mono fun t ht hmem ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
        rw [mul_one, wienerHopfKernel_half_sub_eq (by linarith [hmem.1]) (by linarith [hmem.2]) ht])
    change (∫ t in (0 : ℝ)..(1 / 2), wienerHopfKernel (1 / 2 - t) * 1) = _
    rw [hcongr, h_exp_int 0 (1 / 2)]; norm_num
  have hqNeg : qNeg = 1 - Real.exp (1 / 2) := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..1, wienerHopfKernel (1 / 2 - t) * 1) =
        ∫ t in (1 / 2 : ℝ)..1, -Real.exp (t - 1 / 2) :=
      intervalIntegral.integral_congr_ae (hae_all.mono fun t ht hmem ↦ by
        rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hmem
        rw [mul_one, wienerHopfKernel_half_sub_eq (by linarith [hmem.1]) (by linarith [hmem.2]) ht])
    change (∫ t in (1 / 2 : ℝ)..1, wienerHopfKernel (1 / 2 - t) * 1) = _
    rw [hcongr, h_exp_int (1 / 2) 1]; norm_num
  have htot : ∫ t in (0 : ℝ)..1, wienerHopfKernel (x - t) * f t =
      Real.exp (-1 / 2) - Real.exp (1 / 2) := by
    have hcongr : (∫ t in (0 : ℝ)..1, wienerHopfKernel (1 / 2 - t) * 1) =
        ∫ t in (0 : ℝ)..1, -Real.exp (t - 1 / 2) :=
      intervalIntegral.integral_congr_ae (hae_all.mono fun t ht hmem ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
        rw [mul_one, wienerHopfKernel_half_sub_eq (by linarith [hmem.1]) (by linarith [hmem.2]) ht])
    change (∫ t in (0 : ℝ)..1, wienerHopfKernel (1 / 2 - t) * 1) = _
    rw [hcongr, h_exp_int 0 1]; norm_num
  have h1 : f x - ∫ t in (0 : ℝ)..1, wienerHopfKernel (x - t) * f t =
      1 + Real.exp (1 / 2) - Real.exp (-1 / 2) := by
    rw [htot]; dsimp [f]; ring
  have h2 : f x - (qPos - qNeg) = 3 - Real.exp (-1 / 2) - Real.exp (1 / 2) := by
    rw [hqPos, hqNeg]; dsimp [f]; ring
  have hexp_gt : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  exact ⟨hqPos, hqNeg, h1, h2, by rw [h1, h2]; intro h; linarith⟩

private lemma integral_wienerHopfKernel_mul {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ wienerHopfKernel (x - t) * f t) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, wienerHopfKernel (x - t) * f t) =
        -Real.exp (-x) * ∫ t in (0 : ℝ)..1, Real.exp t * f t := by
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      (-Real.exp (-x)) * (Real.exp t * f t) = wienerHopfKernel (x - t) * f t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x),
      compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t htx ht1 ht_mem
    rw [Set.uIoc_of_le zero_le_one] at ht_mem
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht_mem.2 ht1
    have hk : wienerHopfKernel (x - t) = -Real.exp (-(x - t)) := by
      rw [wienerHopfKernel_def]
      rcases lt_or_gt_of_ne htx with hlt | hgt
      · have hpos : 0 < x - t := sub_pos.mpr hlt
        have hnot0 : ¬(x - t < 0) := not_lt.mpr hpos.le
        simp [hpos, hnot0]
      · have hneg : -1 < x - t ∧ x - t < 0 := ⟨by linarith [hx.1, ht_lt1], sub_neg.mpr hgt⟩
        simp [hneg]
    rw [hk, show -(x - t) = -x + t by ring, Real.exp_add]
    ring
  have hint_rhs : IntervalIntegrable (fun t ↦ (-Real.exp (-x)) * (Real.exp t * f t)) volume 0 1 :=
    (hf.continuousOn_mul Real.continuous_exp.continuousOn).const_mul (-Real.exp (-x))
  have hint_lhs : IntervalIntegrable (fun t ↦ wienerHopfKernel (x - t) * f t) volume 0 1 :=
    hint_rhs.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
  refine ⟨hint_lhs, ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]

/-- **Exact existence and uniqueness for the exponential Wiener–Hopf equation on `(0, 1)`**
(Eqs. 4.26–4.27): for any integrable `g` and `f` on `[0, 1]`, the convolution integrand
`t ↦ k(x - t) f(t)` is integrable on `[0, 1]` for every `x ∈ (0, 1)`, and `f` satisfies
`f(x) - ∫_0^1 k(x - t) f(t) dt = g(x)` on `(0, 1)` if and only if
`f(x) = g(x) - c e^{-x}` on `(0, 1)` with `c = (1 / 2) ∫_0^1 e^t g(t) dt`. -/
theorem wienerHopf_solution_iff {g f : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hf : IntervalIntegrable f volume 0 1) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun t ↦ wienerHopfKernel (x - t) * f t) volume 0 1) ∧
    ((∀ x ∈ Set.Ioo (0 : ℝ) 1,
      f x - (∫ t in (0 : ℝ)..1, wienerHopfKernel (x - t) * f t) = g x) ↔
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      f x = g x - ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.exp t * g t) * Real.exp (-x))) := by
  refine ⟨fun x hx ↦ (integral_wienerHopfKernel_mul hf hx).1, ?_⟩
  set c : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.exp t * g t
  have hexp_g : IntervalIntegrable (fun t ↦ Real.exp t * g t) volume 0 1 :=
    hg.continuousOn_mul Real.continuous_exp.continuousOn
  have hexp_c : ∀ d : ℝ, (∫ t in (0 : ℝ)..1, Real.exp t * (d * Real.exp (-t))) = d := fun d ↦ by
    have hfun : (fun t : ℝ ↦ Real.exp t * (d * Real.exp (-t))) = fun _ ↦ d := by
      ext t
      rw [show Real.exp t * (d * Real.exp (-t)) = d * (Real.exp t * Real.exp (-t)) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hfun]; simp [smul_eq_mul]
  constructor
  · intro hsol
    set cf : ℝ := ∫ t in (0 : ℝ)..1, Real.exp t * f t
    have hform : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x - cf * Real.exp (-x) := fun x hx ↦ by
      have hx_eq := hsol x hx
      rw [(integral_wienerHopfKernel_mul hf hx).2] at hx_eq
      linarith
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.exp t * f t = Real.exp t * g t - Real.exp t * (cf * Real.exp (-t)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht_mem
      rw [Set.uIoc_of_le zero_le_one] at ht_mem
      rw [hform t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩]
      ring
    have hcf_eq : cf = (∫ t in (0 : ℝ)..1, Real.exp t * g t) - cf := by
      calc cf = ∫ t in (0 : ℝ)..1, Real.exp t * f t := rfl
        _ = ∫ t in (0 : ℝ)..1, (Real.exp t * g t - Real.exp t * (cf * Real.exp (-t))) :=
            intervalIntegral.integral_congr_ae hae
        _ = (∫ t in (0 : ℝ)..1, Real.exp t * g t) -
              ∫ t in (0 : ℝ)..1, Real.exp t * (cf * Real.exp (-t)) :=
            intervalIntegral.integral_sub hexp_g
              ((by fun_prop : Continuous fun t : ℝ ↦
                Real.exp t * (cf * Real.exp (-t))).intervalIntegrable 0 1)
        _ = (∫ t in (0 : ℝ)..1, Real.exp t * g t) - cf := by rw [hexp_c cf]
    have hcf_c : cf = c := by dsimp [c]; linarith
    intro x hx
    rw [hform x hx, hcf_c]
  · intro hform x hx
    rw [(integral_wienerHopfKernel_mul hf hx).2]
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.exp t * f t = Real.exp t * g t - Real.exp t * (c * Real.exp (-t)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht_mem
      rw [Set.uIoc_of_le zero_le_one] at ht_mem
      rw [hform t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩]
      ring
    have hint_f : (∫ t in (0 : ℝ)..1, Real.exp t * f t) = c := by
      calc (∫ t in (0 : ℝ)..1, Real.exp t * f t)
          = ∫ t in (0 : ℝ)..1, (Real.exp t * g t - Real.exp t * (c * Real.exp (-t))) :=
            intervalIntegral.integral_congr_ae hae
        _ = (∫ t in (0 : ℝ)..1, Real.exp t * g t) -
              ∫ t in (0 : ℝ)..1, Real.exp t * (c * Real.exp (-t)) :=
            intervalIntegral.integral_sub hexp_g
              ((by fun_prop : Continuous fun t : ℝ ↦
                Real.exp t * (c * Real.exp (-t))).intervalIntegrable 0 1)
        _ = (∫ t in (0 : ℝ)..1, Real.exp t * g t) - c := by rw [hexp_c c]
        _ = c := by dsimp [c]; ring
    rw [hint_f, hform x hx]
    ring

/-- **Exponential moment identity for $g(t) = 2 e^{-1/2} t e^{t^2 - t}$**:
$\frac{1}{2}\int_0^1 e^t\,g(t)\,dt = \sinh(1/2)$. -/
theorem wienerHopf_special_g_coeff :
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      Real.exp t * (2 * Real.exp (-1 / 2 : ℝ) * t * Real.exp (t ^ 2 - t)) =
      Real.sinh (1 / 2) := by
  have hfun : (fun t : ℝ ↦ Real.exp t * (2 * Real.exp (-1 / 2 : ℝ) * t * Real.exp (t ^ 2 - t))) =
      fun t : ℝ ↦ Real.exp (-1 / 2 : ℝ) * (2 * t * Real.exp (t ^ 2)) := by
    ext t
    rw [show Real.exp t * (2 * Real.exp (-1 / 2 : ℝ) * t * Real.exp (t ^ 2 - t)) =
        Real.exp (-1 / 2 : ℝ) * (2 * t * (Real.exp t * Real.exp (t ^ 2 - t))) by ring,
      ← Real.exp_add, show t + (t ^ 2 - t) = t ^ 2 by ring]
  rw [hfun, intervalIntegral.integral_const_mul]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (2 * t * Real.exp (t ^ 2)) t := fun t _ ↦ by
    simpa [mul_comm] using (hasDerivAt_pow 2 t).exp
  have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * t * Real.exp (t ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ 2 * t * Real.exp (t ^ 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, one_pow, zero_pow two_ne_zero,
    Real.exp_zero, Real.sinh_eq]
  calc (1 / 2 : ℝ) * (Real.exp (-1 / 2 : ℝ) * (Real.exp 1 - 1))
      = (Real.exp (-1 / 2 : ℝ) * Real.exp 1 - Real.exp (-1 / 2 : ℝ)) / 2 := by ring
    _ = (Real.exp (-1 / 2 + 1 : ℝ) - Real.exp (-1 / 2 : ℝ)) / 2 := by rw [← Real.exp_add]
    _ = (Real.exp (1 / 2) - Real.exp (-(1 / 2))) / 2 := by norm_num

/-- **Exact half-line Fourier transforms $\widehat{k^+}$ and $\widehat{k^-}$ for the piecewise
exponential Wiener–Hopf kernel** (Eq. 4.28):
- $\widehat{k^+}(z) = -\int_0^\infty e^{i z y} e^{-y}\,dy = -(1 - i z)^{-1}$ for
  $\mathrm{Im}\,z > -1$;
- $-\int_{-2}^0 e^{i z t} e^{-t}\,dt = -2\,\exp(1 - i z)\,\frac{\sinh(1 - i z)}{1 - i z}$ for all
  $z \in \mathbb{C}$ with $1 - i z \ne 0$. -/
theorem wienerHopf_transforms_eq (z : ℂ) :
    ((-(1 : ℝ) < z.im) →
      -(∫ y in Ioi (0 : ℝ), Complex.exp (Complex.I * z * y) * (Real.exp (-y) : ℂ)) =
        -((1 - Complex.I * z)⁻¹)) ∧
    ((1 - Complex.I * z ≠ 0) →
      -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ)) =
        -2 * Complex.exp (1 - Complex.I * z) *
          (Complex.sinh (1 - Complex.I * z) / (1 - Complex.I * z))) := by
  refine ⟨fun hz ↦ ?_, fun hne ↦ ?_⟩
  · have heq : (∫ y in Ioi (0 : ℝ), Complex.exp (Complex.I * z * y) * (Real.exp (-y) : ℂ)) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-y) • Complex.exp (Complex.I * z * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [Complex.real_smul, mul_comm]
    rw [heq, integral_Ioi_exp_neg_smul_cexp hz]
  · let α : ℂ := 1 - Complex.I * z
    have heq : (fun t : ℝ ↦ Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-α * t) := funext fun t ↦ by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [α, Complex.ofReal_neg]; ring
    rw [heq]
    have hd : ∀ t ∈ Set.uIcc (-2 : ℝ) 0,
        HasDerivAt (fun u : ℝ ↦ -α⁻¹ * Complex.exp (-α * u)) (Complex.exp (-α * t)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -α * (u : ℂ)) (-α) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-α)
        refine (h1.cexp.const_mul (-α⁻¹)).congr_deriv ?_
        calc -α⁻¹ * (Complex.exp (-α * t) * -α)
            = (α * α⁻¹) * Complex.exp (-α * t) := by ring
          _ = 1 * Complex.exp (-α * t) := by rw [mul_inv_cancel₀ hne]
          _ = Complex.exp (-α * t) := one_mul _
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-α * t)) volume (-2) 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-α * t)).intervalIntegrable (-2) 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      show ((-2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num]
    have hexp : Complex.exp (2 * α) - 1 = 2 * Complex.exp α * Complex.sinh α := by
      rw [Complex.sinh, two_mul, Complex.exp_add]
      have h1 : Complex.exp α * Complex.exp (-α) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      field_simp
      rw [← h1]
      ring
    calc -(-α⁻¹ - -α⁻¹ * Complex.exp (-α * -2))
        = -(Complex.exp (2 * α) - 1) / α := by
            rw [show -α * (-2 : ℂ) = 2 * α by ring]
            field_simp [hne]; ring
      _ = -(2 * Complex.exp α * Complex.sinh α) / α := by rw [hexp]
      _ = -2 * Complex.exp (1 - Complex.I * z) *
            (Complex.sinh (1 - Complex.I * z) / (1 - Complex.I * z)) := by
            dsimp [α]; ring

/-- **Counterexample to an unsigned $+2$ factor in $\widehat{k^-}$**: at $z = 0$, the exact
integral $-\int_{-2}^0 e^{-t}\,dt$ equals $1 - e^2 = -2 e \sinh(1) \ne +2 e \sinh(1)$. -/
theorem counterexample_eq_4_28_sign :
    -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * (0 : ℂ) * t) * (Real.exp (-t) : ℂ)) =
      -2 * Complex.exp 1 * Complex.sinh 1 ∧
    -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * (0 : ℂ) * t) * (Real.exp (-t) : ℂ)) ≠
      2 * Complex.exp 1 * Complex.sinh 1 := by
  have h := (wienerHopf_transforms_eq 0).2 (by norm_num)
  have h' : -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * (0 : ℂ) * t) * (Real.exp (-t) : ℂ)) =
      -2 * Complex.exp 1 * Complex.sinh 1 := by
    rw [show Complex.I * (0 : ℂ) = 0 by ring] at h ⊢
    simpa [zero_mul, sub_zero, div_one] using h
  refine ⟨h', ?_⟩
  rw [h']
  intro heq
  have hsinh_ne : Complex.sinh 1 ≠ 0 := by
    rw [Complex.sinh]
    refine div_ne_zero (sub_ne_zero.mpr fun h0 ↦ ?_) (by norm_num)
    have hre := congrArg Complex.re h0
    have h1 : (Complex.exp (1 : ℂ)).re = Real.exp 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
    have h2 : (Complex.exp (-1 : ℂ)).re = Real.exp (-1) := by
      rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [h1, h2] at hre
    exact (Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)).ne' hre
  have hexp_ne : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
  have hprod : Complex.exp 1 * Complex.sinh 1 ≠ 0 := mul_ne_zero hexp_ne hsinh_ne
  have h2 : (-2 : ℂ) = 2 := by
    have hmul := congrArg (· * (Complex.exp 1 * Complex.sinh 1)⁻¹) heq
    have hL : (-2 * Complex.exp 1 * Complex.sinh 1) * (Complex.exp 1 * Complex.sinh 1)⁻¹ =
        (-2 : ℂ) := by
      rw [mul_assoc (-2 : ℂ), mul_assoc (-2 : ℂ), mul_inv_cancel₀ hprod, mul_one]
    have hR : (2 * Complex.exp 1 * Complex.sinh 1) * (Complex.exp 1 * Complex.sinh 1)⁻¹ =
        (2 : ℂ) := by
      rw [mul_assoc (2 : ℂ), mul_assoc (2 : ℂ), mul_inv_cancel₀ hprod, mul_one]
    exact hL.symm.trans (hmul.trans hR)
  norm_num at h2

/-- **Entire truncated Fourier–Laplace transform
$\widehat{k^-}(z) = -\int_{-2}^0 e^{i z t} e^{-t}\,dt$** (Eq. 4.28) of
$k^-(t) = -e^{-t}\mathbf{1}_{(-2, 0)}(t)$, taking the value `-2` at the removable singularity
$z = -i$. -/
noncomputable def wienerHopfHatNeg (z : ℂ) : ℂ :=
  -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ))

theorem wienerHopfHatNeg_def :
    wienerHopfHatNeg =
      fun z ↦ -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ)) :=
  rfl

@[simp, grind =]
theorem wienerHopfHatNeg_apply (z : ℂ) :
    wienerHopfHatNeg z =
      -(∫ t in (-2 : ℝ)..0, Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ)) :=
  rfl

/-- Closed-form ratio representation of `wienerHopfHatNeg z` away from `z = -i`. -/
theorem wienerHopfHatNeg_eq_of_ne {z : ℂ} (hne : 1 - Complex.I * z ≠ 0) :
    wienerHopfHatNeg z =
      -2 * Complex.exp (1 - Complex.I * z) *
        (Complex.sinh (1 - Complex.I * z) / (1 - Complex.I * z)) :=
  (wienerHopf_transforms_eq z).2 hne

/-- Removable-singularity value `wienerHopfHatNeg (-Complex.I) = -2`. -/
theorem wienerHopfHatNeg_neg_I : wienerHopfHatNeg (-Complex.I) = -2 := by
  rw [wienerHopfHatNeg_apply]
  have hfun : (fun t : ℝ ↦ Complex.exp (Complex.I * (-Complex.I) * t) * (Real.exp (-t) : ℂ)) =
      fun _ ↦ (1 : ℂ) := by
    ext t
    rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.ofReal_neg, add_neg_cancel, Complex.exp_zero]
  rw [hfun]
  simp only [intervalIntegral.integral_const]
  norm_num

/-- `wienerHopfHatNeg` is entire on `ℂ` (in particular holomorphic on `{z : ℂ | z.im < 0}`). -/
theorem differentiable_wienerHopfHatNeg : Differentiable ℂ wienerHopfHatNeg := by
  intro z₀
  let μ := volume.restrict (Set.Ioc (-2 : ℝ) 0)
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * z * t) * (Real.exp (-t) : ℂ)
  let B : ℝ := 2 * Real.exp (2 * (‖z₀‖ + 1) + 2)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    .of_forall fun z ↦ (by fun_prop : Continuous (F z)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ :=
    (by fun_prop : Continuous (F z₀)).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
    (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨ht.1.le, ht.2.trans (by norm_num)⟩
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hexp1 : ‖Complex.exp (Complex.I * z * t)‖ ≤ Real.exp (2 * (‖z₀‖ + 1)) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (Complex.I * z * (t : ℂ)).re ≤ ‖Complex.I * z * (t : ℂ)‖ :=
        Complex.re_le_norm _
      have hn : ‖Complex.I * z * (t : ℂ)‖ ≤ 2 * (‖z₀‖ + 1) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_nonneg z]
      linarith
    have hexp2 : ‖(Real.exp (-t) : ℂ)‖ ≤ Real.exp 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by linarith [ht.1])
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.exp_add]
    calc |t| * ‖Complex.exp (Complex.I * z * t)‖ * ‖(Real.exp (-t) : ℂ)‖
        ≤ 2 * Real.exp (2 * (‖z₀‖ + 1)) * Real.exp 2 := by
          have h1 : |t| * ‖Complex.exp (Complex.I * z * t)‖ ≤
              2 * Real.exp (2 * (‖z₀‖ + 1)) :=
            mul_le_mul ht_abs hexp1 (norm_nonneg _) (by norm_num)
          exact mul_le_mul h1 hexp2 (norm_nonneg _) (by positivity)
      _ = 2 * (Real.exp (2 * (‖z₀‖ + 1)) * Real.exp 2) := by ring
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hdiff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    refine .of_forall fun t z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (t : ℂ)) (Complex.I * (t : ℂ)) z := by
      simpa [mul_assoc] using ((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)
    exact (h1.cexp.mul_const (Real.exp (-t) : ℂ)).congr_deriv (by dsimp [F']; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound hB_int hdiff).2
  have heq : wienerHopfHatNeg = fun z ↦ -(∫ t, F z t ∂μ) := by
    ext z
    rw [wienerHopfHatNeg_apply, intervalIntegral.integral_of_le (by norm_num)]
  rw [heq]
  exact hd.neg.differentiableAt

/-- **Matrix operational identities for the Wiener–Hopf kernels**: for any real matrices $A^+, A^-$
with strictly positive real spectrum, letting $A^+_{\mathbb{C}}, A^-_{\mathbb{C}}$ denote their
complex lifts:
1. $\widehat{k^+}(i (A^+_{\mathbb{C}})^{-1}) = -A^+_{\mathbb{C}}\,(I + A^+_{\mathbb{C}})^{-1}$;
2. letting $Z_- = I - (A^-_{\mathbb{C}})^{-1}$, whenever $Z_-$ is invertible,
   $\widehat{k^-}(-i (A^-_{\mathbb{C}})^{-1}) =
   -2\,\exp(Z_-)\,\sinh(Z_-)\,Z_-^{-1}$. -/
theorem wienerHopf_colloc_matrix_eq {n : ℕ} {Ap Am : Matrix (Fin n) (Fin n) ℝ}
    (hAp : Collocation.HasPositiveRealSpectrum Ap)
    (hAm : Collocation.HasPositiveRealSpectrum Am)
    (hZm_unit : IsUnit (1 - (Am.map Complex.ofReal)⁻¹)) :
    let ApC := Ap.map Complex.ofReal
    let AmC := Am.map Complex.ofReal
    let kHatPos : ℂ → ℂ := fun z ↦ -(1 - Complex.I * z)⁻¹
    Matrix.analyticCalc kHatPos (Complex.I • ApC⁻¹) = -(ApC * (1 + ApC)⁻¹) ∧
    Matrix.analyticCalc wienerHopfHatNeg ((-Complex.I) • AmC⁻¹) =
      (-2 : ℂ) • (Matrix.analyticCalc Complex.exp (1 - AmC⁻¹) *
        Matrix.analyticCalc Complex.sinh (1 - AmC⁻¹) * (1 - AmC⁻¹)⁻¹) := by
  intro ApC AmC kHatPos
  have _ : IsUnit AmC := (Collocation.isUnit_of_hasPositiveRealSpectrum hAm).1
  have hAp_unit : IsUnit ApC := (Collocation.isUnit_of_hasPositiveRealSpectrum hAp).1
  have hAp_nonneg : ∀ z ∈ spectrum ℂ ApC, 0 ≤ z.re := fun z hz ↦ (hAp z hz).le
  have hpos_eq : Matrix.analyticCalc kHatPos (Complex.I • ApC⁻¹) = -(ApC * (1 + ApC)⁻¹) := by
    have hU : IsOpen ({(-Complex.I)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hMU : spectrum ℂ (Complex.I • ApC⁻¹) ⊆ {(-Complex.I)}ᶜ := by
      intro μ hμ hmem
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
      obtain ⟨v, hv, hMv⟩ := hμ
      have hdetC : IsUnit ApC.det := (Matrix.isUnit_iff_isUnit_det _).mp hAp_unit
      have hCM : ApC *ᵥ ((Complex.I • ApC⁻¹) *ᵥ v) = Complex.I • v := by
        rw [Matrix.mulVec_mulVec, mul_smul_comm, Matrix.mul_nonsing_inv _ hdetC,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hMv, Matrix.mulVec_smul] at hCM
      have hv_eig : ApC *ᵥ v = (-1 : ℂ) • v := by
        have h1 := congrArg (Complex.I • ·) hCM
        simp only [smul_smul] at h1
        have hI1 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        rwa [hI1, hI2, one_smul] at h1
      have hre := hAp (-1) (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hv_eig⟩)
      norm_num at hre
    have hf_diff : DifferentiableOn ℂ (fun z ↦ (1 - Complex.I * z)⁻¹) {(-Complex.I)}ᶜ :=
      ((differentiableOn_const 1).sub (differentiableOn_id.const_mul Complex.I)).fun_inv
        fun z hz h0 ↦ hz <| by
          rw [Set.mem_singleton_iff]
          have hIz : Complex.I * z = 1 := (sub_eq_zero.mp h0).symm
          calc z = -Complex.I * (Complex.I * z) := by
                rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
            _ = -Complex.I := by rw [hIz, mul_one]
    have hneg_fn : kHatPos = fun z : ℂ ↦ (-1 : ℂ) * (1 - Complex.I * z)⁻¹ := by
      ext z; dsimp [kHatPos]; ring
    change Matrix.analyticCalc kHatPos (Complex.I • ApC⁻¹) = _
    rw [hneg_fn, Matrix.analyticCalc_eq_holoCalc hU hMU (hf_diff.const_mul (-1)),
      Matrix.holoCalc_smul {(-Complex.I)}ᶜ (-1 : ℂ) (fun z ↦ (1 - Complex.I * z)⁻¹)
        (Complex.I • ApC⁻¹),
      ← Matrix.analyticCalc_eq_holoCalc hU hMU hf_diff,
      analyticCalc_one_sub_I_mul_inv hAp_unit hAp_nonneg, neg_one_smul]
  refine ⟨hpos_eq, ?_⟩
  let M : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • AmC⁻¹
  let Z : Matrix (Fin n) (Fin n) ℂ := 1 - AmC⁻¹
  let φ_neg : ℂ → ℂ := fun z ↦ 1 - Complex.I * z
  have hφ_an : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ_neg μ := fun _ _ ↦
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hφ_M : Matrix.analyticCalc φ_neg M = Z := by
    have hφ_diff : DifferentiableOn ℂ φ_neg univ :=
      (differentiableOn_const 1).sub (differentiableOn_id.const_mul Complex.I)
    have hφ_eq : φ_neg = fun z : ℂ ↦ (1 : ℂ) - Complex.I * id z := by
      ext z; simp [φ_neg]
    change Matrix.analyticCalc φ_neg M = Z
    rw [Matrix.analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _) hφ_diff]
    rw [show φ_neg = fun z : ℂ ↦ (1 : ℂ) - (fun w : ℂ ↦ Complex.I * id w) z from hφ_eq]
    rw [Matrix.holoCalc_sub isOpen_univ (Set.subset_univ _)
        (differentiableOn_const 1) (differentiableOn_id.const_mul Complex.I),
      Matrix.holoCalc_one isOpen_univ (Set.subset_univ _),
      Matrix.holoCalc_smul, Matrix.holoCalc_id isOpen_univ (Set.subset_univ _)]
    dsimp [M, Z]
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  let g_neg : ℂ → ℂ := fun w ↦ -2 * Complex.exp w * (Complex.sinh w * w⁻¹)
  have hspecZ : spectrum ℂ Z ⊆ {(0 : ℂ)}ᶜ := fun w hw h0 ↦ by
    subst h0
    exact (spectrum.zero_notMem_iff (R := ℂ) (a := Z)).mpr hZm_unit hw
  have hφ_ne : ∀ μ ∈ spectrum ℂ M, φ_neg μ ≠ 0 := fun μ hμ ↦ by
    have hmem : φ_neg μ ∈ spectrum ℂ Z := by
      rw [← hφ_M, Matrix.spectrum_analyticCalc (fun _ _ ↦ hφ_an _ (by assumption))]
      exact ⟨μ, hμ, rfl⟩
    exact hspecZ hmem
  have hg_an : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ g_neg (φ_neg μ) := fun μ hμ ↦
    (analyticAt_const.mul analyticAt_cexp).mul
      (Complex.analyticAt_sinh.mul (analyticAt_id.inv (hφ_ne μ hμ)))
  have hcomp := Matrix.analyticCalc_comp hφ_an hg_an
  have hcongr : Matrix.analyticCalc wienerHopfHatNeg M = Matrix.analyticCalc (g_neg ∘ φ_neg) M := by
    let W : Set ℂ := {z : ℂ | φ_neg z ≠ 0}
    have hW_open : IsOpen W :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hMW : spectrum ℂ M ⊆ W := fun μ hμ ↦ hφ_ne μ hμ
    have hgφ_diff : DifferentiableOn ℂ (g_neg ∘ φ_neg) W := fun z hz ↦ by
      have hg_pt : AnalyticAt ℂ g_neg (φ_neg z) :=
        (analyticAt_const.mul analyticAt_cexp).mul
          (Complex.analyticAt_sinh.mul (analyticAt_id.inv hz))
      have hφ_pt : AnalyticAt ℂ φ_neg z :=
        analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
      exact (hg_pt.comp hφ_pt).differentiableAt.differentiableWithinAt
    rw [Matrix.analyticCalc_eq_holoCalc hW_open hMW
        differentiable_wienerHopfHatNeg.differentiableOn,
      Matrix.analyticCalc_eq_holoCalc hW_open hMW hgφ_diff]
    refine Matrix.holoCalc_congr hW_open hMW fun z hz ↦ ?_
    rw [wienerHopfHatNeg_eq_of_ne hz, Function.comp_apply]
    dsimp only [g_neg, φ_neg]
    rw [div_eq_mul_inv]
  rw [← hcongr, hφ_M] at hcomp
  change Matrix.analyticCalc wienerHopfHatNeg M =
    (-2 : ℂ) • (Matrix.analyticCalc Complex.exp Z * Matrix.analyticCalc Complex.sinh Z * Z⁻¹)
  rw [hcomp]
  let V : Set ℂ := {(0 : ℂ)}ᶜ
  have hV_open : IsOpen V := isClosed_singleton.isOpen_compl
  have hg_diff : DifferentiableOn ℂ g_neg V := fun w hw ↦
    ((analyticAt_const.mul analyticAt_cexp).mul
      (Complex.analyticAt_sinh.mul (analyticAt_id.inv hw))).differentiableAt.differentiableWithinAt
  have hexp_diff : DifferentiableOn ℂ Complex.exp V := Complex.differentiable_exp.differentiableOn
  have hsinh_diff : DifferentiableOn ℂ Complex.sinh V :=
    Complex.differentiable_sinh.differentiableOn
  have hinv_diff : DifferentiableOn ℂ Inv.inv V :=
    differentiableOn_id.fun_inv fun _ hw ↦ hw
  have hsplit : Matrix.holoCalc V g_neg Z =
      (-2 : ℂ) • (Matrix.holoCalc V Complex.exp Z * Matrix.holoCalc V Complex.sinh Z *
        Matrix.holoCalc V Inv.inv Z) := by
    have hfun : g_neg = fun w ↦ (-2 : ℂ) * (Complex.exp w * (Complex.sinh w * w⁻¹)) := by
      ext w; dsimp [g_neg]; ring
    rw [hfun, Matrix.holoCalc_smul V (-2 : ℂ)
        (fun w ↦ Complex.exp w * (Complex.sinh w * w⁻¹)) Z]
    congr 1
    calc Matrix.holoCalc V (fun w ↦ Complex.exp w * (Complex.sinh w * w⁻¹)) Z
        = Matrix.holoCalc V Complex.exp Z *
            Matrix.holoCalc V (fun w ↦ Complex.sinh w * w⁻¹) Z :=
          Matrix.holoCalc_mul hV_open hspecZ hexp_diff (hsinh_diff.mul hinv_diff)
      _ = Matrix.holoCalc V Complex.exp Z *
            (Matrix.holoCalc V Complex.sinh Z * Matrix.holoCalc V Inv.inv Z) := by
          rw [Matrix.holoCalc_mul hV_open hspecZ hsinh_diff hinv_diff]
      _ = Matrix.holoCalc V Complex.exp Z * Matrix.holoCalc V Complex.sinh Z *
            Matrix.holoCalc V Inv.inv Z := (mul_assoc _ _ _).symm
  rw [Matrix.analyticCalc_eq_holoCalc hV_open hspecZ hg_diff, hsplit,
    ← Matrix.analyticCalc_eq_holoCalc hV_open hspecZ hexp_diff,
    ← Matrix.analyticCalc_eq_holoCalc hV_open hspecZ hsinh_diff,
    (Matrix.holoCalc_inv hV_open hspecZ (by simp [V])).2]

/-- **Diagonalized form of $\widehat{k^+}(i (A^+_{\mathbb{C}})^{-1})$**: when
$A^+_{\mathbb{C}} = X\,\mathrm{diag}(\lambda)\,X^{-1}$ with `HasPositiveRealSpectrum Ap`,
$$\widehat{k^+}(i (A^+_{\mathbb{C}})^{-1})
  = X\,\mathrm{diag}(-\lambda_j (1 + \lambda_j)^{-1})\,X^{-1}
  = X\,\mathrm{diag}(-(1 + \lambda_j^{-1})^{-1})\,X^{-1}.$$ -/
theorem wienerHopf_colloc_pos_diagonalizable {n : ℕ} {Ap : Matrix (Fin n) (Fin n) ℝ}
    (hAp : Collocation.HasPositiveRealSpectrum Ap)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X.det) {lam : Fin n → ℂ}
    (hdiag : Ap.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹) :
    let ApC := Ap.map Complex.ofReal
    let kHatPos : ℂ → ℂ := fun z ↦ -(1 - Complex.I * z)⁻¹
    Matrix.analyticCalc kHatPos (Complex.I • ApC⁻¹) =
      X * Matrix.diagonal (fun j ↦ -(1 + (lam j)⁻¹)⁻¹) * X⁻¹ ∧
    Matrix.analyticCalc kHatPos (Complex.I • ApC⁻¹) =
      X * Matrix.diagonal (fun j ↦ -(lam j * (1 + lam j)⁻¹)) * X⁻¹ := by
  intro ApC kHatPos
  have hlam_re : ∀ j : Fin n, 0 < (lam j).re := fun j ↦
    hAp (lam j) (mem_spectrum_of_diagonalizable hX hdiag j)
  have hlam_ne : ∀ j : Fin n, lam j ≠ 0 := fun j h0 ↦ by
    have := hlam_re j; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hAp_inv : ApC⁻¹ = X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ :=
    inv_eq_of_diagonalizable hX hdiag hlam_ne
  have hM_diag : Complex.I • ApC⁻¹ =
      X * Matrix.diagonal (fun j ↦ Complex.I * (lam j)⁻¹) * X⁻¹ := by
    rw [hAp_inv, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  have h1 : Matrix.analyticCalc kHatPos (Complex.I • ApC⁻¹) =
      X * Matrix.diagonal (fun j ↦ -(1 + (lam j)⁻¹)⁻¹) * X⁻¹ := by
    refine (Matrix.analyticCalc_eq_of_diagonalizable hX hM_diag fun j ↦ ?_).trans ?_
    · have harg_ne : 1 - Complex.I * (Complex.I * (lam j)⁻¹) ≠ 0 := by
        have hmul : 1 - Complex.I * (Complex.I * (lam j)⁻¹) = 1 + (lam j)⁻¹ := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add]
        rw [hmul]
        intro h0
        have hre := congrArg Complex.re h0
        rw [Complex.add_re, Complex.one_re, Complex.inv_re, Complex.zero_re] at hre
        have hpos : 0 < (lam j).re / Complex.normSq (lam j) :=
          div_pos (hlam_re j) (Complex.normSq_pos.mpr (hlam_ne j))
        linarith
      exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv harg_ne).neg
    · refine congrArg (fun d ↦ X * d * X⁻¹) (congrArg Matrix.diagonal (funext fun j ↦ ?_))
      dsimp only [kHatPos]
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add]
  refine ⟨h1, h1.trans ?_⟩
  refine congrArg (fun d ↦ X * d * X⁻¹) (congrArg Matrix.diagonal (funext fun j ↦ ?_))
  have h1_add_ne : 1 + lam j ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hlam_re j]
  have hinv_eq : (1 + (lam j)⁻¹)⁻¹ = lam j * (1 + lam j)⁻¹ := by
    have hsum : 1 + (lam j)⁻¹ = (1 + lam j) * (lam j)⁻¹ := by
      field_simp [hlam_ne j]; ring
    rw [hsum, _root_.mul_inv_rev, inv_inv]
  rw [hinv_eq]

/-- **Diagonalized form of $\widehat{k^-}(-i (A^-_{\mathbb{C}})^{-1})$**: when
$A^-_{\mathbb{C}} = Y\,\mathrm{diag}(\lambda)\,Y^{-1}$ with `HasPositiveRealSpectrum Am` and all
$\lambda_j \ne 1$, letting $w_j = -2\,\exp(1 - \lambda_j^{-1})\,\sinh(1 - \lambda_j^{-1}) /
(1 - \lambda_j^{-1})$, we have
$\widehat{k^-}(-i (A^-_{\mathbb{C}})^{-1}) = Y\,\mathrm{diag}(w)\,Y^{-1}$. -/
theorem wienerHopf_colloc_neg_diagonalizable {n : ℕ} {Am : Matrix (Fin n) (Fin n) ℝ}
    (hAm : Collocation.HasPositiveRealSpectrum Am)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : IsUnit Y.det) {lam : Fin n → ℂ}
    (hdiag : Am.map Complex.ofReal = Y * Matrix.diagonal lam * Y⁻¹)
    (hlam_one : ∀ j : Fin n, lam j ≠ 1) :
    let AmC := Am.map Complex.ofReal
    Matrix.analyticCalc wienerHopfHatNeg ((-Complex.I) • AmC⁻¹) =
      Y * Matrix.diagonal (fun j ↦
        -2 * Complex.exp (1 - (lam j)⁻¹) *
          (Complex.sinh (1 - (lam j)⁻¹) * (1 - (lam j)⁻¹)⁻¹)) * Y⁻¹ := by
  intro AmC
  have hlam_ne : ∀ j : Fin n, lam j ≠ 0 := fun j h0 ↦ by
    have hre := hAm (lam j) (mem_spectrum_of_diagonalizable hY hdiag j)
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hAm_inv : AmC⁻¹ = Y * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Y⁻¹ :=
    inv_eq_of_diagonalizable hY hdiag hlam_ne
  have hM_diag : (-Complex.I) • AmC⁻¹ =
      Y * Matrix.diagonal (fun j ↦ (-Complex.I) * (lam j)⁻¹) * Y⁻¹ := by
    rw [hAm_inv]
    calc (-Complex.I) • (Y * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Y⁻¹)
        = (-Complex.I) • (Y * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * Y⁻¹ := by
            rw [Matrix.smul_mul]
      _ = (Y * ((-Complex.I) • Matrix.diagonal (fun j ↦ (lam j)⁻¹))) * Y⁻¹ := by
            rw [Matrix.mul_smul]
      _ = Y * Matrix.diagonal (fun j ↦ (-Complex.I) * (lam j)⁻¹) * Y⁻¹ := by
            rw [← Matrix.diagonal_smul]; rfl
  refine (Matrix.analyticCalc_eq_of_diagonalizable hY hM_diag fun j ↦
    differentiable_wienerHopfHatNeg.analyticAt _).trans ?_
  refine congrArg (fun d ↦ Y * d * Y⁻¹) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  have hmul : Complex.I * ((-Complex.I) * (lam i)⁻¹) = (lam i)⁻¹ := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have harg_ne : 1 - Complex.I * ((-Complex.I) * (lam i)⁻¹) ≠ 0 := by
    rw [hmul]
    intro h0
    have h1 : (lam i)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    exact hlam_one i (inv_inj.mp (h1.trans inv_one.symm))
  rw [wienerHopfHatNeg_eq_of_ne harg_ne, hmul, div_eq_mul_inv]

end WienerHopf

end Papers.arxiv_1809_05607

end

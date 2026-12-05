module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Rundell, Masahiro Yamamoto,
   "Recovery of a potential in a fractional diffusion equation", arXiv:1811.05971 (v1),
   https://arxiv.org/abs/1811.05971. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SingularSturmLiouville.InverseDirichlet
public import Papers.arxiv_1811_05971.SturmLiouvilleBridge

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Inverse Sturm–Liouville Uniqueness Theorems (`arXiv:1811.05971`, Section 3)

Formalizes the inverse Sturm–Liouville uniqueness results and Gel'fand–Levitan endpoint-norming
conversion identities from Section 3 of Rundell and Yamamoto (`pot_paper.tex`, lines 384–522):

* `IsDirichletEigenvalueSeqL2`, `IsNeumannEigenvalueSeqL2`: complete Dirichlet and
  Dirichlet–Neumann eigenvalue sequences of `slSol q` (`-φ'' + q φ = λ φ`, `φ(0) = 0`, `φ'(0) = 1`)
  for `q ∈ L²(0, 1)`.
* `slNormingConstant`: endpoint-normalized norming constants `ρ_n = ∫₀¹ φ(x; q, λ_n)² dx`.
* `eqn_rh_data_mul`, `eqn_rh_data_div`, `eqn_rh_data_div_complex` (`eqn:rh_data`,
  `eqn:rho_endpt`): exact conversion between norming constants `ρ_n` and right-endpoint flux
  values `φ'(1; q, λ_n)` via `ρ_n = ∂_λ φ(1; q, λ_n) · φ'(1; q, λ_n)`, where `∂_λ φ(1; q, λ_n)`
  is determined by the Dirichlet spectrum alone (`deriv_slSol_end_eq_of_same_dirichlet_spectrum`).
* `lem_isl_nc_endpt_part2`, `lem_isl_nc_endpt_part1`, `lem_isl_nc_endpt` (`lem:isl_nc_endpt`):
  unique recovery of `q ∈ L²(0, 1)` a.e. on `(0, 1]` from `{λ_n, ρ_n}` (via the allowlisted
  `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness` pillar) and from
  `{λ_n, φ'(1; q, λ_n)}`.
* `cor_isl_nc_endpt` (`cor:isl_nc_endpt`): unique recovery of `q ∈ L²(0, 1)` a.e. from the
  Dirichlet spectrum `{λ_n}` together with `[φ'(1; q, λ_n)]² / ρ_n`.
* `lem_isl_two_spec`, `lem_isl_two_spec_of_neumann_zeros` (`lem:isl_two_spec`, Borg 1946): unique
  recovery of `q ∈ L²(0, 1)` a.e. from the Dirichlet spectrum `{λ_n}` and Neumann spectrum
  `{μ_n}`.
* `reflectedPotential`, `remark_leftmost_reflection`: spatial reflection duality
  `q*(x) = q(1 - x)` reducing leftmost-boundary flux measurements to right-boundary spectral
  data (`pot_paper.tex:519-522`).
* `isl_joint_nonvacuity`: constructive joint non-vacuity witness (`q = 0`) realizing both
  eigenvalue sequences, `eqn:rh_data`, reflection duality, and all uniqueness hypotheses.

All declarations live in `namespace Papers.arxiv_1811_05971`. `slNormingConstant` and
`eqn:rh_data` rely only on standard Lean axioms; inverse uniqueness theorems (`lem_isl_*`,
`cor_isl_nc_endpt`, `remark_leftmost_reflection`) additionally depend on the allowlisted
`SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness` megatheorem.
-/

namespace Papers.arxiv_1811_05971

open MeasureTheory Set

public section

/-! ### 1. Dirichlet and Neumann Eigenvalue Sequences and Norming Constants -/

/-- Complete strictly increasing Dirichlet eigenvalue sequence `{ν_n}` of `-φ'' + q φ = λ φ` on
`(0, 1)` with `φ(0) = 0`, `φ'(0) = 1`, `φ(1) = 0`. -/
def IsDirichletEigenvalueSeqL2 (q : ℝ → ℝ) (ν : ℕ → ℝ) : Prop :=
  StrictMono ν ∧ ∀ lam : ℂ, slSol q 1 lam = 0 ↔ ∃ n : ℕ, (ν n : ℂ) = lam

@[simp, grind =]
theorem isDirichletEigenvalueSeqL2_iff {q : ℝ → ℝ} {ν : ℕ → ℝ} :
    IsDirichletEigenvalueSeqL2 q ν ↔
      StrictMono ν ∧ ∀ lam : ℂ, slSol q 1 lam = 0 ↔ ∃ n : ℕ, (ν n : ℂ) = lam := by
  rfl

/-- Bridge between `IsDirichletEigenvalueSeqL2` and
`SingularSturmLiouville.IsDirichletEigenvalueSeq` on the primitive `σ_q = ∫₀ˣ q(t) dt`. -/
theorem isDirichletEigenvalueSeqL2_iff_singular (q : ℝ → ℝ) (ν : ℕ → ℝ) :
    IsDirichletEigenvalueSeqL2 q ν ↔
      SingularSturmLiouville.IsDirichletEigenvalueSeq 1 (potentialPrimitive q) ν := by
  simp only [isDirichletEigenvalueSeqL2_iff, SingularSturmLiouville.isDirichletEigenvalueSeq_iff,
    slSol_apply]

theorem IsDirichletEigenvalueSeqL2.strictMono {q : ℝ → ℝ} {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeqL2 q ν) : StrictMono ν := hν.1

theorem IsDirichletEigenvalueSeqL2.apply_eq_zero {q : ℝ → ℝ} {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeqL2 q ν) (n : ℕ) : slSol q 1 (ν n) = 0 :=
  (hν.2 (ν n)).mpr ⟨n, rfl⟩

/-- Complete strictly increasing Dirichlet–Neumann eigenvalue sequence `{μ_n}` of
`-φ'' + q φ = λ φ` on `(0, 1)` with `φ(0) = 0`, `φ'(0) = 1`, `φ'(1) = 0`. -/
def IsNeumannEigenvalueSeqL2 (q : ℝ → ℝ) (μ : ℕ → ℝ) : Prop :=
  StrictMono μ ∧ ∀ lam : ℂ, slSolDeriv q 1 lam = 0 ↔ ∃ n : ℕ, (μ n : ℂ) = lam

@[simp, grind =]
theorem isNeumannEigenvalueSeqL2_iff {q : ℝ → ℝ} {μ : ℕ → ℝ} :
    IsNeumannEigenvalueSeqL2 q μ ↔
      StrictMono μ ∧ ∀ lam : ℂ, slSolDeriv q 1 lam = 0 ↔ ∃ n : ℕ, (μ n : ℂ) = lam := by
  rfl

theorem IsNeumannEigenvalueSeqL2.strictMono {q : ℝ → ℝ} {μ : ℕ → ℝ}
    (hμ : IsNeumannEigenvalueSeqL2 q μ) : StrictMono μ := hμ.1

theorem IsNeumannEigenvalueSeqL2.apply_eq_zero {q : ℝ → ℝ} {μ : ℕ → ℝ}
    (hμ : IsNeumannEigenvalueSeqL2 q μ) (n : ℕ) : slSolDeriv q 1 (μ n) = 0 :=
  (hμ.2 (μ n)).mpr ⟨n, rfl⟩

/-- Endpoint-normalized Dirichlet norming constant `ρ_n = ∫₀¹ φ(x; q, ν)² dx` for real spectral
parameter `ν`. -/
noncomputable def slNormingConstant (q : ℝ → ℝ) (ν : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((slSol q x ν).re) ^ 2

theorem slNormingConstant_def (q : ℝ → ℝ) (ν : ℝ) :
    slNormingConstant q ν = ∫ x in (0 : ℝ)..1, ((slSol q x ν).re) ^ 2 := by
  rfl

@[simp, grind =]
theorem slNormingConstant_apply (q : ℝ → ℝ) (ν : ℝ) :
    slNormingConstant q ν = ∫ x in (0 : ℝ)..1, ((slSol q x ν).re) ^ 2 := by
  rfl

/-- Bridge between `slNormingConstant` and `SingularSturmLiouville.dirichletNormingConstant`. -/
theorem slNormingConstant_eq_singular (q : ℝ → ℝ) (ν : ℝ) :
    slNormingConstant q ν =
      SingularSturmLiouville.dirichletNormingConstant 1 (potentialPrimitive q) ν := by
  rw [slNormingConstant_def, SingularSturmLiouville.dirichletNormingConstant_def]
  simp_rw [slSol_apply]

/-- Norming constant as the `L²(0, 1)` squared norm `∫₀¹ ‖φ(x; q, ν)‖² dx`. -/
theorem slNormingConstant_eq_integral_norm_sq {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (ν : ℝ) :
    slNormingConstant q ν = ∫ x in (0 : ℝ)..1, ‖slSol q x ν‖ ^ 2 := by
  rw [slNormingConstant_apply]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have him : (slSol q x (ν : ℂ)).im = 0 :=
    slSol_im_eq_zero hq (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx) ν
  have hre : ((slSol q x ν).re : ℂ) = slSol q x ν := Complex.ext rfl him.symm
  rw [← hre, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Complex-cast integral identity `((slNormingConstant q ν : ℝ) : ℂ) = ∫₀¹ φ(x; q, ν)² dx`. -/
theorem slNormingConstant_coe_eq_integral_sq {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (ν : ℝ) :
    ((slNormingConstant q ν : ℝ) : ℂ) = ∫ x in (0 : ℝ)..1, slSol q x ν ^ 2 := by
  have hc : IntervalIntegrable (fun x ↦ ((slSol q x ν).re) ^ 2) volume 0 1 := by
    have hcont : ContinuousOn (fun x ↦ (slSol q x (ν : ℂ)).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn
        ((continuousOn_slSol hq).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, trivial⟩)
    exact (hcont.pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [slNormingConstant_apply,
    show ((∫ x in (0 : ℝ)..1, ((slSol q x ν).re) ^ 2 : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..1, ((((slSol q x ν).re) ^ 2 : ℝ) : ℂ) by
        simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hc).symm]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have him : (slSol q x (ν : ℂ)).im = 0 :=
    slSol_im_eq_zero hq (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx) ν
  have hre : ((slSol q x ν).re : ℂ) = slSol q x ν := Complex.ext rfl him.symm
  rw [Complex.ofReal_pow, hre]

/-- Positivity of `slNormingConstant q ν` for any `q ∈ L²(0, 1)` and `ν ∈ ℝ`. -/
theorem slNormingConstant_pos {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (ν : ℝ) : 0 < slNormingConstant q ν := by
  rw [slNormingConstant_eq_singular]
  exact SingularSturmLiouville.dirichletNormingConstant_pos zero_lt_one
    (memLp_potentialPrimitive hq) ν

/-! ### 2. Gel'fand–Levitan Norming-to-Endpoint Conversion (`eqn:rh_data`, `eqn:rho_endpt`) -/

/-- Complex product form of `eqn:rh_data` at a Dirichlet eigenvalue `ν`:
`(ρ(ν) : ℂ) = ∂_λ φ(1; q, ν) · φ'(1; q, ν)`. -/
theorem slNormingConstant_coe_eq_deriv_mul_slSolDeriv {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    ((slNormingConstant q ν : ℝ) : ℂ) =
      deriv (fun lam ↦ slSol q 1 lam) ν * slSolDeriv q 1 ν := by
  have hS : SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 ν = 0 := by
    simpa only [slSol_apply] using hz
  have hQ : slSolDeriv q 1 (ν : ℂ) =
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 ν := by
    rw [slSolDeriv_apply, hz, mul_zero, zero_add]
  rw [slNormingConstant_eq_singular, hQ]
  simpa only [slSol_def] using
    SingularSturmLiouville.dirichletNormingConstant_coe_eq_deriv_mul_fundSQuasi
      zero_le_one (memLp_potentialPrimitive hq) hS

/-- Equation (`eqn:rh_data`): `ρ_n = Re(∂_λ φ(1; q, ν)) · Re(φ'(1; q, ν))` at a Dirichlet
eigenvalue `ν`. -/
theorem eqn_rh_data_mul {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    slNormingConstant q ν =
      (deriv (fun lam ↦ slSol q 1 lam) ν).re * (slSolDeriv q 1 ν).re := by
  have hS : SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 ν = 0 := by
    simpa only [slSol_apply] using hz
  have hQ : slSolDeriv q 1 (ν : ℂ) =
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 ν := by
    rw [slSolDeriv_apply, hz, mul_zero, zero_add]
  rw [slNormingConstant_eq_singular, hQ]
  simpa only [slSol_def] using
    SingularSturmLiouville.dirichletNormingConstant_eq_re_deriv_mul_re_fundSQuasi
      zero_le_one (memLp_potentialPrimitive hq) hS

/-- Non-vanishing of `slSolDeriv q 1 ν` at any Dirichlet eigenvalue `ν`. -/
theorem slSolDeriv_end_ne_zero_of_slSol_end_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    slSolDeriv q 1 ν ≠ 0 := by
  intro h0
  have hid := slNormingConstant_coe_eq_deriv_mul_slSolDeriv hq hz
  rw [h0, mul_zero] at hid
  exact (slNormingConstant_pos hq ν).ne' (Complex.ofReal_eq_zero.mp hid)

/-- Non-vanishing and reality of `deriv (slSol q 1) ν` at any Dirichlet eigenvalue `ν`. -/
theorem deriv_slSol_end_im_eq_zero_of_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    (deriv (fun lam ↦ slSol q 1 lam) ν).im = 0 ∧
      (deriv (fun lam ↦ slSol q 1 lam) ν).re ≠ 0 := by
  have hid := slNormingConstant_coe_eq_deriv_mul_slSolDeriv hq hz
  have him_s : (slSolDeriv q 1 (ν : ℂ)).im = 0 :=
    slSolDeriv_im_eq_zero hq ⟨zero_le_one, le_rfl⟩ ν
  have hne_s : slSolDeriv q 1 (ν : ℂ) ≠ 0 :=
    slSolDeriv_end_ne_zero_of_slSol_end_eq_zero hq hz
  have hs_re_ne : (slSolDeriv q 1 (ν : ℂ)).re ≠ 0 := fun hr ↦
    hne_s (Complex.ext hr him_s)
  have him := congrArg Complex.im hid
  rw [Complex.ofReal_im, Complex.mul_im, him_s, mul_zero, zero_add] at him
  have hd_im : (deriv (fun lam ↦ slSol q 1 lam) ν).im = 0 :=
    (mul_eq_zero.mp him.symm).resolve_right hs_re_ne
  refine ⟨hd_im, fun hr ↦ ?_⟩
  exact (deriv_slSol_end_ne_zero_of_eq_zero hq hz) (Complex.ext hr hd_im)

/-- Equation (`eqn:rh_data`) quotient form: `φ'(1; q, ν) = ρ_n / ∂_λ φ(1; q, ν)` in `ℂ`. -/
theorem eqn_rh_data_div_complex {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    slSolDeriv q 1 ν =
      (slNormingConstant q ν : ℂ) / deriv (fun lam ↦ slSol q 1 lam) ν := by
  have hd_ne := deriv_slSol_end_ne_zero_of_eq_zero hq hz
  have hid := slNormingConstant_coe_eq_deriv_mul_slSolDeriv hq hz
  exact eq_div_of_mul_eq hd_ne (by rw [mul_comm]; exact hid.symm)

/-- Real quotient form of `eqn:rh_data`: `(φ'(1; q, ν)).re = ρ_n / (∂_λ φ(1; q, ν)).re`. -/
theorem eqn_rh_data_div {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    (slSolDeriv q 1 ν).re =
      slNormingConstant q ν / (deriv (fun lam ↦ slSol q 1 lam) ν).re := by
  have hd_re_ne := (deriv_slSol_end_im_eq_zero_of_eq_zero hq hz).2
  exact eq_div_of_mul_eq hd_re_ne (by rw [mul_comm]; exact (eqn_rh_data_mul hq hz).symm)

/-- The Dirichlet spectrum alone determines `∂_λ φ(1; q, λ)` everywhere in `ℂ`. -/
theorem deriv_slSol_end_eq_of_same_dirichlet_spectrum {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    (hz : ∀ lam : ℂ, slSol q₁ 1 lam = 0 ↔ slSol q₂ 1 lam = 0) (lam : ℂ) :
    deriv (fun z ↦ slSol q₁ 1 z) lam = deriv (fun z ↦ slSol q₂ 1 z) lam := by
  have hfun : (fun z ↦ slSol q₁ 1 z) = fun z ↦ slSol q₂ 1 z :=
    funext (slSol_end_eq_of_same_dirichlet_spectrum hq₁ hq₂ hz)
  rw [hfun]

/-- Quantitative Gel'fand–Levitan endpoint-to-norming conversion (`eqn:rho_endpt`): equal Dirichlet
spectra and equal `φ'(1; q, ν n)` imply equal norming constants `ρ_n`. -/
theorem slNormingConstant_eq_of_same_dirichlet_endpt_deriv {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hderiv : ∀ n : ℕ, slSolDeriv q₁ 1 (ν n) = slSolDeriv q₂ 1 (ν n)) (n : ℕ) :
    slNormingConstant q₁ (ν n) = slNormingConstant q₂ (ν n) := by
  have hz : ∀ lam : ℂ, slSol q₁ 1 lam = 0 ↔ slSol q₂ 1 lam = 0 := fun lam ↦
    (hν₁.2 lam).trans (hν₂.2 lam).symm
  have hd_eq := deriv_slSol_end_eq_of_same_dirichlet_spectrum hq₁ hq₂ hz (ν n)
  rw [eqn_rh_data_mul hq₁ (hν₁.apply_eq_zero n), eqn_rh_data_mul hq₂ (hν₂.apply_eq_zero n),
    hd_eq, hderiv n]

/-- Quantitative norming-to-endpoint conversion (`eqn:rho_endpt`): equal Dirichlet spectra and
equal norming constants `ρ_n` imply equal endpoint derivatives `φ'(1; q, ν n)`. -/
theorem slSolDeriv_end_eq_of_same_dirichlet_norming {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hρ : ∀ n : ℕ, slNormingConstant q₁ (ν n) = slNormingConstant q₂ (ν n)) (n : ℕ) :
    slSolDeriv q₁ 1 (ν n) = slSolDeriv q₂ 1 (ν n) := by
  have hz : ∀ lam : ℂ, slSol q₁ 1 lam = 0 ↔ slSol q₂ 1 lam = 0 := fun lam ↦
    (hν₁.2 lam).trans (hν₂.2 lam).symm
  have hd_eq := deriv_slSol_end_eq_of_same_dirichlet_spectrum hq₁ hq₂ hz (ν n)
  rw [eqn_rh_data_div_complex hq₁ (hν₁.apply_eq_zero n),
    eqn_rh_data_div_complex hq₂ (hν₂.apply_eq_zero n), hd_eq, hρ n]

/-! ### 3. Main Inverse Sturm–Liouville Theorems (`lem:isl_nc_endpt`, `cor:isl_nc_endpt`,
`lem:isl_two_spec`) -/

/-- Lemma (`lem:isl_nc_endpt`, part 2): the Dirichlet spectrum `{λ_n}` together with the norming
constants `{ρ_n}` uniquely determines `q ∈ L²(0, 1)` almost everywhere on `(0, 1]`. -/
theorem lem_isl_nc_endpt_part2 {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hρ : ∀ n : ℕ, slNormingConstant q₁ (ν n) = slNormingConstant q₂ (ν n)) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  have hσ₁ := memLp_potentialPrimitive hq₁
  have hσ₂ := memLp_potentialPrimitive hq₂
  have hν₁' := (isDirichletEigenvalueSeqL2_iff_singular q₁ ν).mp hν₁
  have hν₂' := (isDirichletEigenvalueSeqL2_iff_singular q₂ ν).mp hν₂
  have hβ : ∀ n : ℕ,
      SingularSturmLiouville.dirichletNormingConstant 1 (potentialPrimitive q₁) (ν n) =
        SingularSturmLiouville.dirichletNormingConstant 1 (potentialPrimitive q₂) (ν n) :=
    fun n ↦ by simpa only [slNormingConstant_eq_singular] using hρ n
  exact ae_eq_of_potentialPrimitive_eq_add_const hq₁ hq₂
    (SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness_unit hσ₁ hσ₂ hν₁' hν₂' hβ)

/-- Lemma (`lem:isl_nc_endpt`, part 1): the Dirichlet spectrum `{λ_n}` together with the endpoint
derivatives `{φ'(1; q, λ_n)}` uniquely determines `q ∈ L²(0, 1)` almost everywhere on `(0, 1]`. -/
theorem lem_isl_nc_endpt_part1 {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hderiv : ∀ n : ℕ, slSolDeriv q₁ 1 (ν n) = slSolDeriv q₂ 1 (ν n)) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ :=
  lem_isl_nc_endpt_part2 hq₁ hq₂ hν₁ hν₂
    (slNormingConstant_eq_of_same_dirichlet_endpt_deriv hq₁ hq₂ hν₁ hν₂ hderiv)

/-- Lemma (`lem:isl_nc_endpt`, `pot_paper.tex:499-510`): either `{λ_n, φ'(1; q, λ_n)}` or
`{λ_n, ρ_n}` uniquely determines `q ∈ L²(0, 1)` almost everywhere on `(0, 1]`. -/
theorem lem_isl_nc_endpt {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hdata : (∀ n : ℕ, slSolDeriv q₁ 1 (ν n) = slSolDeriv q₂ 1 (ν n)) ∨
      (∀ n : ℕ, slNormingConstant q₁ (ν n) = slNormingConstant q₂ (ν n))) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  rcases hdata with hderiv | hρ
  · exact lem_isl_nc_endpt_part1 hq₁ hq₂ hν₁ hν₂ hderiv
  · exact lem_isl_nc_endpt_part2 hq₁ hq₂ hν₁ hν₂ hρ

/-- Corollary (`cor:isl_nc_endpt`, `pot_paper.tex:513-517`): the Dirichlet spectrum `{λ_n}`
together with the quotients `[φ'(1; q, λ_n)]² / ρ_n` uniquely determines `q ∈ L²(0, 1)` almost
everywhere on `(0, 1]`. -/
theorem cor_isl_nc_endpt {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hratio : ∀ n : ℕ,
      (slSolDeriv q₁ 1 (ν n)).re ^ 2 / slNormingConstant q₁ (ν n) =
        (slSolDeriv q₂ 1 (ν n)).re ^ 2 / slNormingConstant q₂ (ν n)) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  refine lem_isl_nc_endpt_part1 hq₁ hq₂ hν₁ hν₂ fun n ↦ ?_
  have hz₁ := hν₁.apply_eq_zero n
  have hz₂ := hν₂.apply_eq_zero n
  have h1 := eqn_rh_data_mul hq₁ hz₁
  have h2 := eqn_rh_data_mul hq₂ hz₂
  have hs1_im := slSolDeriv_im_eq_zero hq₁ ⟨zero_le_one, le_rfl⟩ (ν n)
  have hs2_im := slSolDeriv_im_eq_zero hq₂ ⟨zero_le_one, le_rfl⟩ (ν n)
  have hs1_ne : (slSolDeriv q₁ 1 (ν n : ℂ)).re ≠ 0 := fun hr ↦
    slSolDeriv_end_ne_zero_of_slSol_end_eq_zero hq₁ hz₁ (Complex.ext hr hs1_im)
  have hs2_ne : (slSolDeriv q₂ 1 (ν n : ℂ)).re ≠ 0 := fun hr ↦
    slSolDeriv_end_ne_zero_of_slSol_end_eq_zero hq₂ hz₂ (Complex.ext hr hs2_im)
  have hd1_ne := (deriv_slSol_end_im_eq_zero_of_eq_zero hq₁ hz₁).2
  have hd2_ne := (deriv_slSol_end_im_eq_zero_of_eq_zero hq₂ hz₂).2
  have hd_eq : (deriv (fun lam ↦ slSol q₁ 1 lam) (ν n)).re =
      (deriv (fun lam ↦ slSol q₂ 1 lam) (ν n)).re :=
    congrArg Complex.re <| deriv_slSol_end_eq_of_same_dirichlet_spectrum hq₁ hq₂
      (fun lam ↦ (hν₁.2 lam).trans (hν₂.2 lam).symm) (ν n)
  have hq1_eq : (slSolDeriv q₁ 1 (ν n)).re ^ 2 / slNormingConstant q₁ (ν n) =
      (slSolDeriv q₁ 1 (ν n)).re / (deriv (fun lam ↦ slSol q₁ 1 lam) (ν n)).re := by
    rw [h1]; field_simp [hs1_ne, hd1_ne]
  have hq2_eq : (slSolDeriv q₂ 1 (ν n)).re ^ 2 / slNormingConstant q₂ (ν n) =
      (slSolDeriv q₂ 1 (ν n)).re / (deriv (fun lam ↦ slSol q₂ 1 lam) (ν n)).re := by
    rw [h2]; field_simp [hs2_ne, hd2_ne]
  have hratio_n := hratio n
  rw [hq1_eq, hq2_eq, hd_eq] at hratio_n
  exact Complex.ext
    (mul_right_cancel₀ (inv_ne_zero hd2_ne) (by simpa [div_eq_mul_inv] using hratio_n))
    (hs1_im.trans hs2_im.symm)

/-- Complex quotient variant of `cor_isl_nc_endpt` matching `[φ'(1)]² / ρ_n` in `ℂ`. -/
theorem cor_isl_nc_endpt_complex {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hratio : ∀ n : ℕ,
      slSolDeriv q₁ 1 (ν n) ^ 2 / (slNormingConstant q₁ (ν n) : ℂ) =
        slSolDeriv q₂ 1 (ν n) ^ 2 / (slNormingConstant q₂ (ν n) : ℂ)) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  refine cor_isl_nc_endpt hq₁ hq₂ hν₁ hν₂ fun n ↦ ?_
  have hre := congrArg Complex.re (hratio n)
  have him1 := slSolDeriv_im_eq_zero hq₁ ⟨zero_le_one, le_rfl⟩ (ν n)
  have him2 := slSolDeriv_im_eq_zero hq₂ ⟨zero_le_one, le_rfl⟩ (ν n)
  have h1 : ((slSolDeriv q₁ 1 (ν n)).re : ℂ) = slSolDeriv q₁ 1 (ν n) :=
    Complex.ext rfl him1.symm
  have h2 : ((slSolDeriv q₂ 1 (ν n)).re : ℂ) = slSolDeriv q₂ 1 (ν n) :=
    Complex.ext rfl him2.symm
  rw [← h1, ← h2, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- Lemma (`lem:isl_two_spec`, Borg 1946, zero-set Neumann form): if `q₁, q₂ ∈ L²(0, 1)` share
the Dirichlet eigenvalue sequence `{ν_n}` and the same Neumann zeros of `φ'(1; q, μ) = 0`, then
`q₁ = q₂` almost everywhere on `(0, 1]`. -/
theorem lem_isl_two_spec_of_neumann_zeros {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hμ : ∀ lam : ℝ, slSolDeriv q₁ 1 (lam : ℂ) = 0 ↔ slSolDeriv q₂ 1 (lam : ℂ) = 0) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ :=
  lem_isl_nc_endpt_part1 hq₁ hq₂ hν₁ hν₂ fun n ↦
    slSolDeriv_end_eq_of_same_real_neumann_spectrum hq₁ hq₂ hμ (ν n)

/-- Lemma (`lem:isl_two_spec`, Borg 1946, `pot_paper.tex:384-392`): if `q₁, q₂ ∈ L²(0, 1)` share
both the Dirichlet eigenvalue sequence `{λ_n}` and the Dirichlet–Neumann eigenvalue sequence
`{μ_n}`, then `q₁ = q₂` almost everywhere on `(0, 1]`. -/
theorem lem_isl_two_spec {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν μ : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hμ₁ : IsNeumannEigenvalueSeqL2 q₁ μ) (hμ₂ : IsNeumannEigenvalueSeqL2 q₂ μ) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ :=
  lem_isl_two_spec_of_neumann_zeros hq₁ hq₂ hν₁ hν₂ fun lam ↦
    (hμ₁.2 (lam : ℂ)).trans (hμ₂.2 (lam : ℂ)).symm

/-! ### 4. Spatial Reflection Duality (`Remark`, `pot_paper.tex:519-522`) -/

/-- Spatially reflected potential `q*(x) = q(1 - x)` swapping the leftmost (`x = 0`) and
rightmost (`x = 1`) lateral boundaries. -/
def reflectedPotential (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q (1 - x)

theorem reflectedPotential_def (q : ℝ → ℝ) :
    reflectedPotential q = fun x ↦ q (1 - x) := by rfl

@[simp, grind =]
theorem reflectedPotential_apply (q : ℝ → ℝ) (x : ℝ) :
    reflectedPotential q x = q (1 - x) := by rfl

@[simp, grind =]
theorem reflectedPotential_reflectedPotential (q : ℝ → ℝ) :
    reflectedPotential (reflectedPotential q) = q := by
  ext x; simp [reflectedPotential_apply]

/-- Reflection `x ↦ q(1 - x)` preserves `L²(0, 1)`. -/
theorem memLp_reflectedPotential {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    MemLp (reflectedPotential q) 2 (volume.restrict (Ioc 0 1)) := by
  have hrev := SingularSturmLiouville.memLp_timeRevPotential zero_le_one hq.neg
  simpa only [SingularSturmLiouville.timeRevPotential_def, Pi.neg_apply, neg_neg,
    reflectedPotential_def] using hrev

/-- Primitive identity under reflection: for `q ∈ L²(0, 1)` and `x ∈ [0, 1]`,
`σ_{q*}(x) = -σ_q(1 - x) + σ_q(1) = timeRevPotential 1 σ_q x + σ_q(1)`. -/
theorem potentialPrimitive_reflectedPotential {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    potentialPrimitive (reflectedPotential q) x =
      SingularSturmLiouville.timeRevPotential 1 (potentialPrimitive q) x +
        potentialPrimitive q 1 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hq_int : IntervalIntegrable q volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hq.integrable one_le_two)
  have hx' : 1 - x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hq_int.mono_set (uIcc_subset_uIcc_left hx')) (hq_int.mono_set (uIcc_subset_uIcc_right hx'))
  rw [potentialPrimitive_apply,
    show (∫ t in (0 : ℝ)..x, reflectedPotential q t) = ∫ t in (0 : ℝ)..x, q (1 - t) from rfl,
    intervalIntegral.integral_comp_sub_left q 1, sub_zero]
  simp only [SingularSturmLiouville.timeRevPotential_apply, potentialPrimitive_apply]
  linarith

/-- Reflection invariance of the Dirichlet characteristic function `φ(1; q*, λ) = φ(1; q, λ)`. -/
theorem slSol_reflectedPotential_end {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) :
    slSol (reflectedPotential q) 1 lam = slSol q 1 lam := by
  have hσ := memLp_potentialPrimitive hq
  have hae : potentialPrimitive (reflectedPotential q) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t ↦ SingularSturmLiouville.timeRevPotential 1 (potentialPrimitive q) t +
        potentialPrimitive q 1 := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
    exact potentialPrimitive_reflectedPotential hq (Ioc_subset_Icc_self ht)
  rw [slSol_apply, SingularSturmLiouville.fundS_eq_of_ae_eq hae 1 lam,
    SingularSturmLiouville.fundS_add_const zero_le_one
      (SingularSturmLiouville.memLp_timeRevPotential zero_le_one hσ)
      (potentialPrimitive q 1) ⟨zero_le_one, le_rfl⟩ lam,
    SingularSturmLiouville.fundS_timeRevPotential_end zero_le_one hσ lam, ← slSol_apply]

/-- Reflection invariance of the Dirichlet eigenvalue sequence `IsDirichletEigenvalueSeqL2`. -/
theorem isDirichletEigenvalueSeqL2_reflectedPotential {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (ν : ℕ → ℝ) :
    IsDirichletEigenvalueSeqL2 (reflectedPotential q) ν ↔ IsDirichletEigenvalueSeqL2 q ν := by
  simp only [isDirichletEigenvalueSeqL2_iff, slSol_reflectedPotential_end hq]

/-- Endpoint derivative duality under reflection at any Dirichlet eigenvalue `ν`:
`φ'(1; q*, ν) · φ'(1; q, ν) = 1`. -/
theorem slSolDeriv_reflectedPotential_end_mul {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {ν : ℝ} (hz : slSol q 1 ν = 0) :
    slSolDeriv (reflectedPotential q) 1 ν * slSolDeriv q 1 ν = 1 := by
  have hσ := memLp_potentialPrimitive hq
  have hS : SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 (ν : ℂ) = 0 := by
    simpa only [slSol_apply] using hz
  have hae : potentialPrimitive (reflectedPotential q) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t ↦ SingularSturmLiouville.timeRevPotential 1 (potentialPrimitive q) t +
        potentialPrimitive q 1 := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
    exact potentialPrimitive_reflectedPotential hq (Ioc_subset_Icc_self ht)
  have hz_rev : slSol (reflectedPotential q) 1 ν = 0 := by
    rw [slSol_reflectedPotential_end hq]; exact hz
  have hQ_orig : slSolDeriv q 1 (ν : ℂ) =
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 ν := by
    rw [slSolDeriv_apply, hz, mul_zero, zero_add]
  have hQ_rev : slSolDeriv (reflectedPotential q) 1 (ν : ℂ) =
      SingularSturmLiouville.fundC 1 (potentialPrimitive q) 1 ν := by
    rw [slSolDeriv_apply, hz_rev, mul_zero, zero_add,
      SingularSturmLiouville.fundSQuasi_eq_of_ae_eq hae 1 (ν : ℂ),
      SingularSturmLiouville.fundSQuasi_add_const zero_le_one
        (SingularSturmLiouville.memLp_timeRevPotential zero_le_one hσ)
        (potentialPrimitive q 1) ⟨zero_le_one, le_rfl⟩ (ν : ℂ),
      SingularSturmLiouville.fundS_timeRevPotential_end zero_le_one hσ (ν : ℂ),
      hS, mul_zero, sub_zero,
      ← SingularSturmLiouville.fundC_eq_fundSQuasi_timeRevPotential zero_le_one hσ (ν : ℂ)]
  have hW := SingularSturmLiouville.fund_wronskian_eq_one zero_le_one hσ ⟨zero_le_one, le_rfl⟩
    (ν : ℂ)
  rw [hS, mul_zero, sub_zero] at hW
  rw [hQ_rev, hQ_orig]; exact hW

/-- Reflection preserves equality almost everywhere on `(0, 1]`. -/
theorem ae_eq_of_reflectedPotential_ae_eq {q₁ q₂ : ℝ → ℝ}
    (h : reflectedPotential q₁ =ᵐ[volume.restrict (Ioc 0 1)] reflectedPotential q₂) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume := by
    have h_neg : MeasurePreserving (fun u : ℝ ↦ -1 * u) volume volume :=
      ⟨measurable_const_mul (-1), by simp⟩
    simpa [Function.comp_def, sub_eq_add_neg] using (measurePreserving_add_left volume 1).comp h_neg
  have hIoc : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioc (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1 := by
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioc (0 : ℝ) 1 = Ico (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> intro hx <;> constructor <;> linarith
    rw [hpre]
    exact Ico_ae_eq_Ioc
  have h_ae : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 → q₁ x = q₂ x := by
    have h' : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 →
        reflectedPotential q₁ x = reflectedPotential q₂ x :=
      (ae_restrict_iff' measurableSet_Ioc).mp h
    have h1 := hmp.quasiMeasurePreserving.tendsto_ae.eventually h'
    filter_upwards [h1, hIoc.mem_iff] with x hx hx_mem
    intro hxIoc
    have hx' : 1 - x ∈ Ioc (0 : ℝ) 1 := hx_mem.mpr hxIoc
    simpa [reflectedPotential_apply, sub_sub_cancel] using hx hx'
  exact (ae_restrict_iff' measurableSet_Ioc).mpr h_ae

/-- Remark (`pot_paper.tex:519-522`, leftmost-boundary flux uniqueness): spectral data for the
reflected potential `q*(x) = q(1 - x)` (i.e., either `{λ_n, φ'(1; q*, λ_n)}` or
`{λ_n, ρ_n(q*)}`) uniquely determines `q ∈ L²(0, 1)` almost everywhere on `(0, 1]`. -/
theorem remark_leftmost_reflection {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeqL2 q₁ ν) (hν₂ : IsDirichletEigenvalueSeqL2 q₂ ν)
    (hdata :
      (∀ n : ℕ, slSolDeriv (reflectedPotential q₁) 1 (ν n) =
        slSolDeriv (reflectedPotential q₂) 1 (ν n)) ∨
      (∀ n : ℕ, slNormingConstant (reflectedPotential q₁) (ν n) =
        slNormingConstant (reflectedPotential q₂) (ν n))) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ :=
  ae_eq_of_reflectedPotential_ae_eq <|
    lem_isl_nc_endpt (memLp_reflectedPotential hq₁) (memLp_reflectedPotential hq₂)
      ((isDirichletEigenvalueSeqL2_reflectedPotential hq₁ ν).mpr hν₁)
      ((isDirichletEigenvalueSeqL2_reflectedPotential hq₂ ν).mpr hν₂)
      hdata

/-! ### 5. Joint Non-Vacuity Witness (`q = 0`) -/

private lemma exists_complex_sq (lam : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = lam := by
  by_cases h : lam = 0
  · exact ⟨0, by simp [h]⟩
  · exact ⟨Complex.exp (Complex.log lam / 2), by
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h]⟩

/-- Complete Dirichlet eigenvalue sequence for `q = 0` on `(0, 1)`:
`ν_n = ((n + 1) π)²`. -/
theorem isDirichletEigenvalueSeqL2_zero :
    IsDirichletEigenvalueSeqL2 (0 : ℝ → ℝ) (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by
  rw [isDirichletEigenvalueSeqL2_iff_singular]
  have hσ : potentialPrimitive (0 : ℝ → ℝ) = 0 := by ext t; simp [potentialPrimitive_apply]
  rw [hσ]
  simpa only [div_one] using SingularSturmLiouville.isDirichletEigenvalueSeq_zero_potential
    zero_lt_one

/-- Complete Dirichlet–Neumann eigenvalue sequence for `q = 0` on `(0, 1)`:
`μ_n = ((n + 1/2) π)²`. -/
theorem isNeumannEigenvalueSeqL2_zero :
    IsNeumannEigenvalueSeqL2 (0 : ℝ → ℝ) (fun n : ℕ ↦ (((n : ℝ) + 1 / 2) * Real.pi) ^ 2) := by
  rw [isNeumannEigenvalueSeqL2_iff]
  refine ⟨fun a b hab ↦ ?_, fun lam ↦ ⟨?_, ?_⟩⟩
  · have hlt : ((a : ℝ) + 1 / 2) * Real.pi < ((b : ℝ) + 1 / 2) * Real.pi := by
      have hab' : (a : ℝ) < b := Nat.cast_lt.mpr hab
      nlinarith [Real.pi_pos]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr hlt
  · intro hz
    obtain ⟨ρ, rfl⟩ := exists_complex_sq lam
    rw [slSolDeriv_zero_potential ⟨zero_le_one, le_rfl⟩ ρ, Complex.ofReal_one, mul_one,
      Complex.cos_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hsq_int : (((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) / 2) ^ 2 = ρ ^ 2 := by
      rw [hk]; push_cast; rfl
    by_cases hk0 : 0 ≤ k
    · refine ⟨k.toNat, ?_⟩
      have hr : (((k.toNat : ℝ) + 1 / 2) * Real.pi : ℝ) =
          ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by
        have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
        rw [hk_cast]; push_cast; ring
      rw [← hsq_int, Complex.ofReal_pow, hr]
      push_cast; ring
    · push Not at hk0
      refine ⟨(-k - 1).toNat, ?_⟩
      have hn_nonneg : 0 ≤ -k - 1 := by omega
      have hr : ((((-k - 1).toNat : ℝ) + 1 / 2) * Real.pi : ℝ) =
          -((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by
        have hk_cast : ((-k - 1).toNat : ℝ) = ((-k - 1 : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hn_nonneg
        rw [hk_cast]; push_cast; ring
      rw [← hsq_int, Complex.ofReal_pow, hr]
      push_cast; ring
  · rintro ⟨n, rfl⟩
    let r : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
    rw [show ((r ^ 2 : ℝ) : ℂ) = ((r : ℂ)) ^ 2 by push_cast; rfl,
      slSolDeriv_zero_potential ⟨zero_le_one, le_rfl⟩ (r : ℂ),
      Complex.ofReal_one, mul_one, Complex.cos_eq_zero_iff]
    refine ⟨(n : ℤ), ?_⟩
    dsimp [r]; push_cast; ring

/-- Joint non-vacuity witness showing all hypotheses of `lem_isl_two_spec`, `lem_isl_nc_endpt`,
`cor_isl_nc_endpt`, `eqn_rh_data_mul`, and `remark_leftmost_reflection` are jointly realized by
`q = 0` with `ν_n = ((n + 1) π)²`, `μ_n = ((n + 1/2) π)²`,
`φ'(1; 0, ν_n) = (-1)^(n+1)`, and `ρ_n = 1 / (2 (n + 1)² π²)`. -/
theorem isl_joint_nonvacuity :
    ∃ (q : ℝ → ℝ) (ν μ : ℕ → ℝ),
      MemLp q 2 (volume.restrict (Ioc 0 1)) ∧
      IsDirichletEigenvalueSeqL2 q ν ∧
      IsNeumannEigenvalueSeqL2 q μ ∧
      (∀ n : ℕ, 0 < slNormingConstant q (ν n)) ∧
      (∀ n : ℕ, slSolDeriv q 1 (ν n) ^ 2 = 1) ∧
      (∀ n : ℕ, (slSolDeriv q 1 (ν n)).re ^ 2 / slNormingConstant q (ν n) =
        2 * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) ∧
      (∀ n : ℕ, slSolDeriv (reflectedPotential q) 1 (ν n) * slSolDeriv q 1 (ν n) = 1) := by
  let ν : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
  let μ : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1 / 2) * Real.pi) ^ 2
  have hσ0 : potentialPrimitive (0 : ℝ → ℝ) = 0 := by ext t; simp [potentialPrimitive_apply]
  have hderiv : ∀ n : ℕ, slSolDeriv 0 1 (ν n) = (-1 : ℂ) ^ (n + 1) := fun n ↦ by
    dsimp [ν]
    rw [show (((((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) =
        (((n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 by push_cast; rfl,
      slSolDeriv_zero_potential ⟨zero_le_one, le_rfl⟩, Complex.ofReal_one, mul_one,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_nat_mul_pi]
    push_cast; rfl
  have hnorm : ∀ n : ℕ, slNormingConstant 0 (ν n) =
      1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := fun n ↦ by
    dsimp [ν]
    rw [slNormingConstant_eq_singular, hσ0]
    simpa only [div_one, one_pow] using
      SingularSturmLiouville.dirichletNormingConstant_zero_potential zero_lt_one n
  refine ⟨0, ν, μ, MemLp.zero, isDirichletEigenvalueSeqL2_zero, isNeumannEigenvalueSeqL2_zero,
    fun n ↦ slNormingConstant_pos MemLp.zero _, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hderiv n, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow]
  · rw [hderiv n, show (-1 : ℂ) ^ (n + 1) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, hnorm n]
    have hpos : (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) Real.pi_ne_zero)
    field_simp [hpos]
  · exact slSolDeriv_reflectedPotential_end_mul MemLp.zero
      (isDirichletEigenvalueSeqL2_zero.apply_eq_zero n)

end

end Papers.arxiv_1811_05971

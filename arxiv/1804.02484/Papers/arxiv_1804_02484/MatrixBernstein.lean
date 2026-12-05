module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Rudi, Leonard Wossnig, Carlo
   Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini, "Approximating Hamiltonian
   dynamics with the Nyström method", arXiv:1804.02484, https://arxiv.org/abs/1804.02484, DOI:
   https://doi.org/10.22331/q-2020-02-20-234. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Papers.arxiv_1804_02484.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lieb's Concavity Theorem and Intrinsic-Dimension Matrix Bernstein

This module provides a self-contained proof under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the intrinsic-dimension Matrix Bernstein concentration
inequality (Tropp 2015, Theorem 7.3.1; Minsker 2017, Theorem 3.1) for finite independent sums
of Hermitian matrices, used in Lemma 3 and Theorem 2 of `arXiv:1804.02484`:

1. **Unnormalized Gibbs variational inequality** (`gibbs_variational_le`), deduced directly from
   `Cslib.Quantum.relativeEntropyReal_nonneg` and `Cslib.Quantum.relativeEntropyReal_smul`.
2. **Lieb's concavity theorem** (`lieb_concavity_trace_exp`), following Tropp (2012) from joint
   convexity of quantum relative entropy (`Cslib.Quantum.relativeEntropy_sum_smul_le`).
3. **Trace-exponential monotonicity** (`trace_exp_add_log_mono`), deduced from
   `Cslib.Quantum.relativeEntropy_antitone_reference`.
4. **Tropp's master CGF subadditivity** (`tropp_master_trace_exp`) on `Cslib.Probability.PMF.pi`.
5. **Intrinsic-dimension Matrix Bernstein** (one-sided `intrinsic_matrix_bernstein_upper` and
   two-sided `intrinsic_matrix_bernstein_norm`).
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_1804_02484

section SpectralCFC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace of a real continuous functional calculus applied to a Hermitian matrix equals the sum
of `f` over its eigenvalues. -/
theorem trace_cfc_re {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      (star hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU' : (star hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag, Function.comp_def]

/-- `cfc Real.exp A` is positive definite for any Hermitian matrix `A`. -/
theorem cfc_exp_posDef {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (cfc Real.exp A).PosDef := by
  rw [hA.cfc_eq Real.exp, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (diagonal (RCLike.ofReal ∘ Real.exp ∘ hA.eigenvalues : ι → ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast Real.exp_pos (hA.eigenvalues i)
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hinj : Function.Injective (fun v => v ᵥ* (hA.eigenvectorUnitary : Matrix ι ι ℂ)) := by
    intro x y hxy
    have h1 := congrArg (fun v => v ᵥ* (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) hxy
    simpa [Matrix.vecMul_vecMul, hU] using h1
  simpa [Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same hinj

/-- `cfc Real.log (cfc Real.exp A) = A` for any Hermitian matrix `A`. -/
theorem cfc_log_cfc_exp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    cfc Real.log (cfc Real.exp A) = A := by
  rw [← cfc_comp Real.log Real.exp A
    (hg := (A.finite_real_spectrum.image Real.exp).continuousOn Real.log)
    (hf := A.finite_real_spectrum.continuousOn Real.exp) (ha := hA.isSelfAdjoint)]
  have hfun : (Real.log ∘ Real.exp) = id := funext Real.log_exp
  rw [hfun, cfc_id (p := IsSelfAdjoint) ℝ A hA.isSelfAdjoint]

/-- `cfc Real.exp (cfc Real.log A) = A` for any positive definite matrix `A`. -/
theorem cfc_exp_cfc_log {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    cfc Real.exp (cfc Real.log A) = A := by
  have hAh : A.IsHermitian := hA.isHermitian
  rw [← cfc_comp Real.exp Real.log A
    (hg := (A.finite_real_spectrum.image Real.log).continuousOn Real.exp)
    (hf := A.finite_real_spectrum.continuousOn Real.log) (ha := hAh.isSelfAdjoint)]
  have hcongr : Set.EqOn (Real.exp ∘ Real.log) id (spectrum ℝ A) := by
    intro x hx
    rw [hAh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.exp_log (hA.eigenvalues_pos i)
  rw [cfc_congr hcongr, cfc_id (p := IsSelfAdjoint) ℝ A hAh.isSelfAdjoint]

private theorem cfc_isHermitian {A : Matrix ι ι ℂ} (_hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  exact cfc_predicate f A

/-- Pointwise dominance on eigenvalues implies Loewner order for `cfc`. -/
theorem cfc_le_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i : ι, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff, ← cfc_sub (hf := A.finite_real_spectrum.continuousOn g)
    (hg := A.finite_real_spectrum.continuousOn f) (a := A)]
  rw [hA.cfc_eq (fun x => g x - f x), Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag :
      (diagonal (RCLike.ofReal ∘ (fun x => g x - f x) ∘ hA.eigenvalues : ι → ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast sub_nonneg.mpr (hfg i)
  simpa [Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℂ)

end SpectralCFC

section SpectralHelpersNoDecEq

variable {ι : Type*} [Fintype ι]

/-- Any positive semidefinite matrix has support contained in any positive definite matrix. -/
private theorem supportLE_of_posDef (ρ : Matrix ι ι ℂ) {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    Cslib.Quantum.SupportLE ρ σ := by
  intro x hx
  have hx0 : x = 0 := by
    by_contra hne
    have hpos := hσ.re_dotProduct_pos hne
    rw [hx, dotProduct_zero, map_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hx0, Matrix.mulVec_zero]

/-- A positive semidefinite matrix with zero real trace is zero. -/
theorem eq_zero_of_posSemidef_trace_re_eq_zero {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re = 0) : ρ = 0 := by
  classical
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = 0 := by
    have ht := hρ.isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re ht
    simp only [htr, Complex.re_sum] at hre
    exact hre.symm
  have heig : ∀ i, hρ.isHermitian.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hρ.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  rw [hρ.isHermitian.spectral_theorem]
  have hdiag : diagonal (Complex.ofReal ∘ hρ.isHermitian.eigenvalues : ι → ℂ) = 0 := by
    ext i j
    simp [Matrix.diagonal, heig]
  rw [Unitary.conjStarAlgAut_apply]
  have hcomp : (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues : ι → ℂ) =
      Complex.ofReal ∘ hρ.isHermitian.eigenvalues := rfl
  rw [hcomp, hdiag, Matrix.mul_zero, Matrix.zero_mul]

end SpectralHelpersNoDecEq

section LiebAndMono

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized Gibbs variational inequality:
`D(ρ ‖ B) + Tr(B) - Tr(ρ) ≥ 0` for `ρ ≥ 0` and `B > 0`. -/
private theorem gibbs_variational_le {ρ B : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hB : B.PosDef) :
    ρ.trace.re - Cslib.Quantum.relativeEntropyReal ρ B ≤ B.trace.re := by
  by_cases hρtr : ρ.trace.re = 0
  · have hρ0 : ρ = 0 := eq_zero_of_posSemidef_trace_re_eq_zero hρ hρtr
    subst hρ0
    simp only [Cslib.Quantum.relativeEntropyReal, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re, sub_self]
    exact posSemidef_trace_re_nonneg hB.posSemidef
  · have ha : 0 < ρ.trace.re := lt_of_le_of_ne (posSemidef_trace_re_nonneg hρ) (Ne.symm hρtr)
    have hne : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at ha
      exact lt_irrefl 0 ha
    have hb : 0 < B.trace.re := by
      have ht := hB.isHermitian.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re ht
      simp only [Complex.re_sum] at hre
      rw [hre]
      exact Finset.sum_pos (fun i _ => hB.eigenvalues_pos i) Finset.univ_nonempty
    let a := ρ.trace.re
    let b := B.trace.re
    let ρ' : Matrix ι ι ℂ := a⁻¹ • ρ
    let B' : Matrix ι ι ℂ := b⁻¹ • B
    have hρ' : Cslib.Quantum.IsDensityMatrix ρ' := by
      refine ⟨hρ.smul (inv_nonneg.mpr ha.le), ?_⟩
      have him : ρ.trace.im = 0 := (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
      rw [Matrix.trace_smul, Complex.real_smul]
      apply Complex.ext
      · simp [Complex.mul_re, him, a, inv_mul_cancel₀ ha.ne']
      · simp [Complex.mul_im, him]
    have hB' : Cslib.Quantum.IsDensityMatrix B' := by
      refine ⟨hB.posSemidef.smul (inv_nonneg.mpr hb.le), ?_⟩
      have him : B.trace.im = 0 := (Complex.nonneg_iff.mp hB.posSemidef.trace_nonneg).2.symm
      rw [Matrix.trace_smul, Complex.real_smul]
      apply Complex.ext
      · simp [Complex.mul_re, him, b, inv_mul_cancel₀ hb.ne']
      · simp [Complex.mul_im, him]
    have hsupp : Cslib.Quantum.SupportLE ρ' B' :=
      supportLE_of_posDef ρ' (hB.smul (inv_pos.mpr hb))
    have hρ_eq : a • ρ' = ρ := smul_inv_smul₀ ha.ne' ρ
    have hB_eq : b • B' = B := smul_inv_smul₀ hb.ne' B
    have hsmul := Cslib.Quantum.relativeEntropyReal_smul hρ' hB' hsupp ha hb
    rw [hρ_eq, hB_eq] at hsmul
    have hnn : 0 ≤ Cslib.Quantum.relativeEntropyReal ρ' B' :=
      Cslib.Quantum.relativeEntropyReal_nonneg hρ' hB' hsupp
    have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have hlog' : 1 - b / a ≤ Real.log (a / b) := by
      have : Real.log (b / a) = -Real.log (a / b) := by
        rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring
      linarith
    have hmul : a - b ≤ a * Real.log (a / b) := by
      have h1 := mul_le_mul_of_nonneg_left hlog' ha.le
      have h2 : a * (1 - b / a) = a - b := by simp only [a]; field_simp [ha.ne']
      linarith
    have hge : a - b ≤ Cslib.Quantum.relativeEntropyReal ρ B := by
      rw [hsmul]
      nlinarith
    linarith

/-- Variational characterization of `Tr(exp(H + log A))` at any `ρ ≥ 0`:
`Tr(ρ H) + Tr(ρ) - D(ρ ‖ A) ≤ Tr(exp(H + log A))`. -/
private theorem trace_exp_add_log_ge {H A ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef)
    (hρ : ρ.PosSemidef) :
    (ρ * H).trace.re + ρ.trace.re - Cslib.Quantum.relativeEntropyReal ρ A ≤
      (cfc Real.exp (H + cfc Real.log A)).trace.re := by
  have hsumH : (H + cfc Real.log A).IsHermitian := hH.add (cfc_isHermitian hA.isHermitian Real.log)
  set B := cfc Real.exp (H + cfc Real.log A)
  have hB : B.PosDef := cfc_exp_posDef hsumH
  have hlogB : cfc Real.log B = H + cfc Real.log A := cfc_log_cfc_exp hsumH
  have hent : Cslib.Quantum.relativeEntropyReal ρ B =
      Cslib.Quantum.relativeEntropyReal ρ A - (ρ * H).trace.re := by
    simp only [Cslib.Quantum.relativeEntropyReal, hlogB]
    have heq : ρ * (cfc Real.log ρ - (H + cfc Real.log A)) =
        ρ * (cfc Real.log ρ - cfc Real.log A) - ρ * H := by
      rw [sub_add_eq_sub_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub]
      abel
    rw [heq, Matrix.trace_sub, Complex.sub_re]
  have hvar := gibbs_variational_le hρ hB
  rw [hent] at hvar
  linarith

/-- Equality holds in the variational bound at `ρ = exp(H + log A)`. -/
private theorem trace_exp_add_log_eq_variational {H A : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hA : A.PosDef) :
    let ρ := cfc Real.exp (H + cfc Real.log A)
    (ρ * H).trace.re + ρ.trace.re - Cslib.Quantum.relativeEntropyReal ρ A = ρ.trace.re := by
  intro ρ
  have hsumH : (H + cfc Real.log A).IsHermitian := hH.add (cfc_isHermitian hA.isHermitian Real.log)
  have hlogρ : cfc Real.log ρ = H + cfc Real.log A := cfc_log_cfc_exp hsumH
  have hent : Cslib.Quantum.relativeEntropyReal ρ A = (ρ * H).trace.re := by
    simp only [Cslib.Quantum.relativeEntropyReal, hlogρ, add_sub_cancel_right]
  linarith

/-- **Lieb's Concavity Theorem** (Lieb 1973; Tropp 2012):
For fixed Hermitian `H`, the map `A ↦ Tr(exp(H + log A))` is concave on positive definite
matrices. -/
theorem lieb_concavity_trace_exp {κ : Type*} [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    ∑ k, w k * (cfc Real.exp (H + cfc Real.log (A k))).trace.re ≤
      (cfc Real.exp (H + cfc Real.log (∑ k, w k • A k))).trace.re := by
  have hex : ∃ k₀ : κ, 0 < w k₀ := by
    by_contra h
    push Not at h
    have hz : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (h k) (hw k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hAsum_posDef : (∑ k, w k • A k).PosDef := by
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have h1 : (w k₀ • A k₀).PosDef := (hA k₀).smul hk₀
    have h2 : (∑ k ∈ Finset.univ.erase k₀, w k • A k).PosSemidef :=
      Matrix.posSemidef_sum _ fun k _ => (hA k).posSemidef.smul (hw k)
    exact h1.add_posSemidef h2
  let ρ : κ → Matrix ι ι ℂ := fun k => cfc Real.exp (H + cfc Real.log (A k))
  have hρ_psd : ∀ k, (ρ k).PosSemidef := fun k =>
    (cfc_exp_posDef (hH.add (cfc_isHermitian (hA k).isHermitian Real.log))).posSemidef
  have hρ_sum_psd : (∑ k, w k • ρ k).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => (hρ_psd k).smul (hw k)
  have hconv := Cslib.Quantum.relativeEntropy_sum_smul_le w hw ρ A hρ_psd
    (fun k => (hA k).posSemidef)
  have hsupp_sum : Cslib.Quantum.SupportLE (∑ k, w k • ρ k) (∑ k, w k • A k) :=
    supportLE_of_posDef _ hAsum_posDef
  have hsupp_k : ∀ k, Cslib.Quantum.SupportLE (ρ k) (A k) := fun k =>
    supportLE_of_posDef _ (hA k)
  rw [Cslib.Quantum.relativeEntropy_of_supportLE hsupp_sum] at hconv
  have hrhs : ∑ k, (w k : WithTop ℝ) * Cslib.Quantum.relativeEntropy (ρ k) (A k) =
      ((∑ k, w k * Cslib.Quantum.relativeEntropyReal (ρ k) (A k) : ℝ) : WithTop ℝ) := by
    simp only [Cslib.Quantum.relativeEntropy_of_supportLE (hsupp_k _), ← WithTop.coe_mul,
      ← WithTop.coe_sum]
  rw [hrhs, WithTop.coe_le_coe] at hconv
  have hvar := trace_exp_add_log_ge hH hAsum_posDef hρ_sum_psd
  have hlin1 : ((∑ k, w k • ρ k) * H).trace.re = ∑ k, w k * (ρ k * H).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
    simp [Complex.mul_re]
  have hlin2 : (∑ k, w k • ρ k).trace.re = ∑ k, w k * (ρ k).trace.re := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, Complex.real_smul]
    simp [Complex.mul_re]
  have heq_sum : ∑ k, w k * (ρ k).trace.re =
      ∑ k, w k * ((ρ k * H).trace.re + (ρ k).trace.re -
        Cslib.Quantum.relativeEntropyReal (ρ k) (A k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (trace_exp_add_log_eq_variational hH (hA k)).symm
  calc
    ∑ k, w k * (ρ k).trace.re
        = ∑ k, w k * (ρ k * H).trace.re + ∑ k, w k * (ρ k).trace.re -
            ∑ k, w k * Cslib.Quantum.relativeEntropyReal (ρ k) (A k) := by
          conv_lhs => rw [heq_sum]
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ ((∑ k, w k • ρ k) * H).trace.re + (∑ k, w k • ρ k).trace.re -
          Cslib.Quantum.relativeEntropyReal (∑ k, w k • ρ k) (∑ k, w k • A k) := by
          rw [hlin1, hlin2]
          linarith
    _ ≤ (cfc Real.exp (H + cfc Real.log (∑ k, w k • A k))).trace.re := hvar

/-- Monotonicity of `A ↦ Tr(exp(H + log A))` in the Loewner order on positive definite matrices. -/
theorem trace_exp_add_log_mono {H A B : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    (cfc Real.exp (H + cfc Real.log A)).trace.re ≤
      (cfc Real.exp (H + cfc Real.log B)).trace.re := by
  let ρ := cfc Real.exp (H + cfc Real.log A)
  have hρ_psd : ρ.PosSemidef :=
    (cfc_exp_posDef (hH.add (cfc_isHermitian hA.isHermitian Real.log))).posSemidef
  have hant := Cslib.Quantum.relativeEntropy_antitone_reference hρ_psd hA.posSemidef
    hB.posSemidef hAB
  rw [Cslib.Quantum.relativeEntropy_of_supportLE (supportLE_of_posDef ρ hB),
    Cslib.Quantum.relativeEntropy_of_supportLE (supportLE_of_posDef ρ hA),
    WithTop.coe_le_coe] at hant
  have hvar := trace_exp_add_log_ge hH hB hρ_psd
  have heq := trace_exp_add_log_eq_variational hH hA
  linarith

/-- Monotonicity of `A ↦ Tr(exp A)` in the Loewner order on Hermitian matrices. -/
theorem trace_exp_mono {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) :
    (cfc Real.exp A).trace.re ≤ (cfc Real.exp B).trace.re := by
  -- Use `trace_exp_add_log_mono` via `A + 0`? Even simpler: interpolate `A + s (B - A)` or
  -- note `B - A ≥ 0` implies `Tr(exp(A)) ≤ Tr(exp(B))` by `cfc Real.exp`?
  -- Wait: use Golden-Thompson-free direct proof via `gibbs_variational_le`!
  -- Set `ρ = exp A`, `C = exp B`!
  -- By `gibbs_variational_le`: `Tr(ρ) - D(ρ ‖ C) ≤ Tr(C)`.
  -- Compute `D(ρ ‖ C) = Tr(ρ (A - B)) = - Tr(ρ (B - A)) ≤ 0` since `ρ ≥ 0` and `B - A ≥ 0`!!
  have hρ_pd : (cfc Real.exp A).PosDef := cfc_exp_posDef hA
  have hC_pd : (cfc Real.exp B).PosDef := cfc_exp_posDef hB
  have hvar := gibbs_variational_le hρ_pd.posSemidef hC_pd
  have hent : Cslib.Quantum.relativeEntropyReal (cfc Real.exp A) (cfc Real.exp B) =
      -((cfc Real.exp A) * (B - A)).trace.re := by
    simp only [Cslib.Quantum.relativeEntropyReal, cfc_log_cfc_exp hA, cfc_log_cfc_exp hB]
    have hsub : cfc Real.exp A * (A - B) = -(cfc Real.exp A * (B - A)) := by
      rw [Matrix.mul_sub, Matrix.mul_sub, neg_sub]
    rw [hsub, Matrix.trace_neg, Complex.neg_re]
  have hnonneg : 0 ≤ ((cfc Real.exp A) * (B - A)).trace.re := by
    have htr := hρ_pd.posSemidef.trace_mul_nonneg (Matrix.le_iff.mp hAB)
    exact (Complex.nonneg_iff.mp htr).1
  linarith

end LiebAndMono

section TroppMaster

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Sum of real PMF weights over a finite type is `1`. -/
theorem sum_pmf_toReal (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ => p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Positive definiteness of a PMF-weighted average of matrix exponentials. -/
theorem posDef_expect_cfc_exp (p : PMF α) (X : α → Matrix ι ι ℂ)
    (hX : ∀ a, (X a).IsHermitian) :
    (∑ a : α, (p a).toReal • cfc Real.exp (X a)).PosDef := by
  have hsum : ∑ a : α, (p a).toReal = 1 := sum_pmf_toReal p
  have hex : ∃ a₀ : α, 0 < (p a₀).toReal := by
    by_contra h
    push Not at h
    have hz : ∑ a : α, (p a).toReal = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (h a) ENNReal.toReal_nonneg
    linarith
  obtain ⟨a₀, ha₀⟩ := hex
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have h1 : ((p a₀).toReal • cfc Real.exp (X a₀)).PosDef :=
    (cfc_exp_posDef (hX a₀)).smul ha₀
  have h2 : (∑ a ∈ Finset.univ.erase a₀, (p a).toReal • cfc Real.exp (X a)).PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ =>
      (cfc_exp_posDef (hX a)).posSemidef.smul ENNReal.toReal_nonneg
  exact h1.add_posSemidef h2

/-- **Tropp's Master CGF Subadditivity** (Tropp 2012, Lemma 3.4; Tropp 2015, Theorem 3.6.1) for
independent random Hermitian matrices on `Cslib.Probability.PMF.pi`. -/
theorem tropp_master_trace_exp :
    ∀ {M : ℕ} (p : Fin M → PMF α) (X : Fin M → α → Matrix ι ι ℂ)
      (_hX : ∀ j a, (X j a).IsHermitian) (H : Matrix ι ι ℂ) (_hH : H.IsHermitian),
      ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
          (cfc Real.exp (H + ∑ j : Fin M, X j (ω j))).trace.re ≤
        (cfc Real.exp (H + ∑ j : Fin M,
          cfc Real.log (∑ a : α, (p j a).toReal • cfc Real.exp (X j a)))).trace.re
  | 0, p, X, _, H, _ => by
    have hsum := sum_pmf_toReal (Cslib.Probability.PMF.pi p)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [← Finset.sum_mul, hsum, one_mul]
  | M + 1, p, X, hX, H, hH => by
    let p0 : PMF α := p 0
    let pRest : Fin M → PMF α := fun j => p j.succ
    let X0 : α → Matrix ι ι ℂ := X 0
    let XRest : Fin M → α → Matrix ι ι ℂ := fun j => X j.succ
    let L0 : Matrix ι ι ℂ := cfc Real.log (∑ a : α, (p0 a).toReal • cfc Real.exp (X0 a))
    have hL0_herm : L0.IsHermitian :=
      cfc_isHermitian (posDef_expect_cfc_exp p0 X0 (hX 0)).isHermitian Real.log
    -- Split the sum over `Fin (M + 1) → α` into `(a : α) × (ω' : Fin M → α)` via `Fin.cons`
    have hpi_factor : ∀ (a : α) (ω' : Fin M → α),
        (Cslib.Probability.PMF.pi p (Fin.cons a ω')).toReal =
          (p0 a).toReal * (Cslib.Probability.PMF.pi pRest ω').toReal := by
      intro a ω'
      have h1 : Cslib.Probability.PMF.pi p (Fin.cons a ω') =
          p0 a * Cslib.Probability.PMF.pi pRest ω' := by
        simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, p0, pRest]
      rw [h1, ENNReal.toReal_mul]
    have hsum_split :
        ∑ ω : Fin (M + 1) → α, (Cslib.Probability.PMF.pi p ω).toReal *
            (cfc Real.exp (H + ∑ j : Fin (M + 1), X j (ω j))).trace.re =
          ∑ ω' : Fin M → α, (Cslib.Probability.PMF.pi pRest ω').toReal *
            (∑ a : α, (p0 a).toReal *
              (cfc Real.exp ((H + ∑ j : Fin M, XRest j (ω' j)) + X0 a)).trace.re) := by
      let e : α × (Fin M → α) ≃ (Fin (M + 1) → α) :=
        { toFun := fun q => Fin.cons q.1 q.2
          invFun := fun ω => (ω 0, fun j => ω j.succ)
          left_inv := fun ⟨a, ω'⟩ => by ext <;> simp
          right_inv := fun ω => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp }
      have he_apply : ∀ (a : α) (ω' : Fin M → α), e (a, ω') = Fin.cons a ω' := fun _ _ => rfl
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [he_apply a ω', hpi_factor a ω', Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, X0, XRest]
      have hrearr : H + (X 0 a + ∑ j : Fin M, X j.succ (ω' j)) =
          (H + ∑ j : Fin M, X j.succ (ω' j)) + X 0 a := by abel
      rw [hrearr]
      ring
    rw [hsum_split]
    have hstep1 :
        ∑ ω' : Fin M → α, (Cslib.Probability.PMF.pi pRest ω').toReal *
            (∑ a : α, (p0 a).toReal *
              (cfc Real.exp ((H + ∑ j : Fin M, XRest j (ω' j)) + X0 a)).trace.re) ≤
          ∑ ω' : Fin M → α, (Cslib.Probability.PMF.pi pRest ω').toReal *
            (cfc Real.exp ((H + L0) + ∑ j : Fin M, XRest j (ω' j))).trace.re := by
      refine Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hH' : (H + ∑ j : Fin M, XRest j (ω' j)).IsHermitian :=
        hH.add (isHermitian_finset_sum Finset.univ _ fun j _ => hX j.succ (ω' j))
      have hlieb := lieb_concavity_trace_exp hH' (fun a => (p0 a).toReal)
        (fun _ => ENNReal.toReal_nonneg) (sum_pmf_toReal p0)
        (fun a => cfc Real.exp (X0 a)) (fun a => cfc_exp_posDef (hX 0 a))
      have hsimp_lhs :
          ∑ a : α, (p0 a).toReal *
              (cfc Real.exp ((H + ∑ j : Fin M, XRest j (ω' j)) +
                cfc Real.log (cfc Real.exp (X0 a)))).trace.re =
            ∑ a : α, (p0 a).toReal *
              (cfc Real.exp ((H + ∑ j : Fin M, XRest j (ω' j)) + X0 a)).trace.re := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [cfc_log_cfc_exp (hX 0 a)]
      rw [hsimp_lhs] at hlieb
      have hrearr : (H + ∑ j : Fin M, XRest j (ω' j)) + L0 =
          (H + L0) + ∑ j : Fin M, XRest j (ω' j) := by abel
      rw [← hrearr]
      exact hlieb
    have hstep2 := tropp_master_trace_exp pRest XRest (fun j a => hX j.succ a) (H + L0)
      (hH.add hL0_herm)
    have hfin : H + L0 + ∑ j : Fin M,
        cfc Real.log (∑ a : α, (pRest j a).toReal • cfc Real.exp (XRest j a)) =
        H + ∑ j : Fin (M + 1),
          cfc Real.log (∑ a : α, (p j a).toReal • cfc Real.exp (X j a)) := by
      rw [Fin.sum_univ_succ]
      simp only [L0, p0, pRest, X0, XRest]
      abel
    rw [hfin] at hstep2
    exact hstep1.trans hstep2

end TroppMaster

section ScalarBernstein

/-- Elementary factorial lower bound `(m + 2)! ≥ 2 * 3^m`. -/
private theorem two_mul_three_pow_le_factorial (m : ℕ) :
    2 * 3 ^ m ≤ (m + 2).factorial := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h1 : 3 ≤ k + 3 := by omega
    calc
      2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul h1 ih
      _ = (k + 3).factorial := rfl

/-- For `u ∈ ℝ`, `e^u (u - 1) + 1 ≥ 0`. -/
private theorem exp_mul_sub_one_add_one_nonneg (u : ℝ) :
    0 ≤ Real.exp u * (u - 1) + 1 := by
  have h := Real.add_one_le_exp (-u)
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hmul := mul_le_mul_of_nonneg_left h hpos.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- For `u ∈ ℝ`, `u * ((u - 2) e^u + u + 2) ≥ 0`. -/
private theorem bernstein_aux_deriv_nonneg (u : ℝ) :
    0 ≤ u * ((u - 2) * Real.exp u + u + 2) := by
  let g : ℝ → ℝ := fun x => (x - 2) * Real.exp x + x + 2
  have hg_deriv : ∀ x, HasDerivAt g (Real.exp x * (x - 1) + 1) x := by
    intro x
    have h1 : HasDerivAt (fun t => t - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have h2 : HasDerivAt (fun t => (t - 2) * Real.exp t)
        (1 * Real.exp x + (x - 2) * Real.exp x) x := h1.mul (Real.hasDerivAt_exp x)
    have h3 : HasDerivAt g ((1 * Real.exp x + (x - 2) * Real.exp x) + 1) x :=
      (h2.add (hasDerivAt_id x)).add_const 2
    convert h3 using 1
    ring
  have hmono : Monotone g :=
    monotone_of_deriv_nonneg (fun x => (hg_deriv x).differentiableAt)
      (fun x => by rw [(hg_deriv x).deriv]; exact exp_mul_sub_one_add_one_nonneg x)
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 u with hu | hu
  · have hgu : 0 ≤ g u := hg0 ▸ hmono hu
    exact mul_nonneg hu hgu
  · have hgu : g u ≤ 0 := hg0 ▸ hmono hu
    exact mul_nonneg_of_nonpos_of_nonpos hu hgu

/-- Scalar Bernstein MGF inequality: for `θ > 0`, `L > 0`, and `x ≤ L`,
`e^{θ x} ≤ 1 + θ x + ((e^{θ L} - θ L - 1) / L^2) * x^2`. -/
theorem exp_le_one_add_add_bernstein {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hx : x ≤ L) :
    Real.exp (θ * x) ≤ 1 + θ * x + ((Real.exp (θ * L) - θ * L - 1) / L ^ 2) * x ^ 2 := by
  let u := θ * x
  let b := θ * L
  have hb : 0 < b := mul_pos hθ hL
  have hub : u ≤ b := mul_le_mul_of_nonneg_left hx hθ.le
  suffices h : Real.exp u - u - 1 ≤ ((Real.exp b - b - 1) / b ^ 2) * u ^ 2 by
    have heq : ((Real.exp b - b - 1) / b ^ 2) * u ^ 2 =
        ((Real.exp (θ * L) - θ * L - 1) / L ^ 2) * x ^ 2 := by
      simp only [u, b]
      field_simp [hθ.ne', hL.ne']
    linarith
  by_cases hu0 : u = 0
  · simp [hu0]
  · let φ : ℝ → ℝ := fun t => if t = 0 then (1 : ℝ) / 2 else (Real.exp t - t - 1) / t ^ 2
    suffices hφ : φ u ≤ φ b by
      simp only [φ, hu0, hb.ne', ↓reduceIte] at hφ
      have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
      have hmul := mul_le_mul_of_nonneg_right hφ hu2.le
      rwa [div_mul_cancel₀ _ hu2.ne'] at hmul
    -- Show `φ` is continuous at 0 and increasing on `(-∞, 0)` and `(0, ∞)`
    have hderiv_nz : ∀ t ≠ 0,
        HasDerivAt (fun s => (Real.exp s - s - 1) / s ^ 2)
          ((t * ((t - 2) * Real.exp t + t + 2)) / t ^ 4) t := by
      intro t ht
      have hnum : HasDerivAt (fun s => Real.exp s - s - 1) (Real.exp t - 1) t :=
        ((Real.hasDerivAt_exp t).sub (hasDerivAt_id t)).sub_const 1
      have hden : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hq := hnum.div hden (pow_ne_zero 2 ht)
      convert hq using 1
      field_simp [ht]
      ring
    have hφ_pos_mono : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → φ s ≤ φ t := by
      intro s t hs hst
      simp only [φ, hs.ne', (lt_of_lt_of_le hs hst).ne', ↓reduceIte]
      refine monotoneOn_of_deriv_nonneg (f := fun x : ℝ => (Real.exp x - x - 1) / x ^ 2)
        (convex_Ioi (0 : ℝ)) ?_ ?_ ?_ hs (lt_of_lt_of_le hs hst) hst
      · exact (continuousOn_iff_continuous_domRestrict.mpr <| by
          refine Continuous.div ?_ ?_ fun ⟨y, hy⟩ => pow_ne_zero 2 hy.ne'
          · fun_prop
          · fun_prop)
      · intro y hy
        rw [interior_Ioi] at hy
        exact (hderiv_nz y hy.ne').differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ioi] at hy
        rw [(hderiv_nz y hy.ne').deriv]
        exact div_nonneg (bernstein_aux_deriv_nonneg y) (by positivity)
    have hφ_le_half_of_neg : ∀ ⦃t : ℝ⦄, t < 0 → φ t ≤ 1 / 2 := by
      intro t ht
      simp only [φ, ht.ne, ↓reduceIte]
      rw [div_le_iff₀ (sq_pos_of_ne_zero ht.ne)]
      -- Need `e^t - t - 1 ≤ t^2 / 2` for `t < 0`
      let h : ℝ → ℝ := fun s => s ^ 2 / 2 + s + 1 - Real.exp s
      have hh' : ∀ s, HasDerivAt h (s + 1 - Real.exp s) s := by
        intro s
        have h1 : HasDerivAt (fun x => x ^ 2 / 2) s s := by
          have := (hasDerivAt_pow 2 s).div_const 2
          convert this using 1; ring
        exact ((h1.add (hasDerivAt_id s)).add_const 1).sub (Real.hasDerivAt_exp s)
      have hanti : Antitone h :=
        antitone_of_deriv_nonpos (fun s => (hh' s).differentiableAt)
          (fun s => by rw [(hh' s).deriv]; linarith [Real.add_one_le_exp s])
      have h0 : h 0 ≤ h t := hanti ht.le
      simp only [h, zero_pow two_ne_zero, zero_div, zero_add, Real.exp_zero, sub_self] at h0
      linarith
    have hhalf_le_φ_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → 1 / 2 ≤ φ t := by
      intro t ht
      simp only [φ, ht.ne', ↓reduceIte]
      rw [le_div_iff₀ (sq_pos_of_ne_zero ht.ne')]
      have hsum := Real.sum_le_exp_of_nonneg ht.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · exact (hφ_le_half_of_neg hu_neg).trans (hhalf_le_φ_of_pos hb)
    · exact hφ_pos_mono hu_pos hub

/-- Classic Bernstein variance-denominator bound:
for `0 < θ`, `0 < L`, `θ * L < 3`,
`(e^{θ L} - θ L - 1) / L^2 ≤ (θ^2 / 2) / (1 - θ L / 3)`. -/
theorem bernstein_psi_le {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hθL : θ * L < 3) :
    (Real.exp (θ * L) - θ * L - 1) / L ^ 2 ≤ (θ ^ 2 / 2) / (1 - θ * L / 3) := by
  let u := θ * L
  have hu_pos : 0 < u := mul_pos hθ hL
  have hu3 : u / 3 < 1 := by linarith
  have h1 : Real.exp u - u - 1 ≤ (u ^ 2 / 2) / (1 - u / 3) := by
    have hexp : HasSum (fun k : ℕ => u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
      simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
    have htail : HasSum (fun m : ℕ => u ^ (m + 2) / ((m + 2).factorial : ℝ))
        (Real.exp u - (1 + u)) := by
      have hshift := (hasSum_nat_add_iff' 2).mpr hexp
      simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one] using hshift
    have hgeom : HasSum (fun m : ℕ => (u ^ 2 / 2) * (u / 3) ^ m)
        ((u ^ 2 / 2) * (1 - u / 3)⁻¹) :=
      (hasSum_geometric_of_lt_one (div_nonneg hu_pos.le (by norm_num)) hu3).mul_left _
    have hle : ∀ m : ℕ, u ^ (m + 2) / ((m + 2).factorial : ℝ) ≤
        (u ^ 2 / 2) * (u / 3) ^ m := by
      intro m
      have hfac : (2 * 3 ^ m : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast two_mul_three_pow_le_factorial m
      have hpos1 : (0 : ℝ) < 2 * 3 ^ m := by positivity
      calc
        u ^ (m + 2) / ((m + 2).factorial : ℝ)
            ≤ u ^ (m + 2) / (2 * 3 ^ m : ℝ) :=
              div_le_div_of_nonneg_left (pow_nonneg hu_pos.le _) hpos1 hfac
        _ = (u ^ 2 / 2) * (u / 3) ^ m := by
              rw [div_pow, pow_add]; ring
    have hsum_le := hasSum_le hle htail hgeom
    rw [div_eq_mul_inv]
    linarith
  have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg L)
  have hrhs : (u ^ 2 / 2) / (1 - u / 3) / L ^ 2 = (θ ^ 2 / 2) / (1 - θ * L / 3) := by
    simp only [u]
    field_simp [hL.ne']
  linarith

end ScalarBernstein

section MatrixBernsteinProof

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]

/-- One-sided Bernstein MGF matrix inequality for a single centered Hermitian random matrix. -/
theorem expect_exp_le_exp_variance (p : PMF α) (X : α → Matrix ι ι ℂ)
    (hX : ∀ a, (X a).IsHermitian)
    (hmean : ∑ a : α, (p a).toReal • X a = 0)
    {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) (hθL : θ * L < 3)
    (hbound : ∀ a ∈ p.support, maxEig (hX a) ≤ L) :
    ∑ a : α, (p a).toReal • cfc Real.exp (θ • X a) ≤
      cfc Real.exp ((((θ ^ 2 / 2) / (1 - θ * L / 3)) : ℝ) •
        ∑ a : α, (p a).toReal • (X a * X a)) := by
  let ψ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  have hψ_ge : (Real.exp (θ * L) - θ * L - 1) / L ^ 2 ≤ ψ := bernstein_psi_le hθ hL hθL
  have hpoint : ∀ a : α, (p a).toReal • cfc Real.exp (θ • X a) ≤
      (p a).toReal • ((1 : Matrix ι ι ℂ) + θ • X a + ψ • (X a * X a)) := by
    intro a
    by_cases ha : a ∈ p.support
    · have hXa := hX a
      have hmax : ∀ i : ι, hXa.eigenvalues i ≤ L :=
        (maxEig_le_iff hXa).mp (hbound a ha)
      have hscalar : ∀ i : ι, Real.exp (θ * hXa.eigenvalues i) ≤
          1 + θ * hXa.eigenvalues i + ψ * hXa.eigenvalues i ^ 2 := by
        intro i
        have h1 := exp_le_one_add_add_bernstein hθ hL (hmax i)
        have h2 := mul_le_mul_of_nonneg_right hψ_ge (sq_nonneg (hXa.eigenvalues i))
        linarith
      have hcfc1 : cfc Real.exp (θ • X a) = cfc (fun x => Real.exp (θ * x)) (X a) := by
        exact (cfc_comp_const_mul (p := IsSelfAdjoint) θ Real.exp (X a)
          (((X a).finite_real_spectrum.image _).continuousOn Real.exp) hXa.isSelfAdjoint).symm
      have hcfc2 : cfc (fun x => 1 + θ * x + ψ * x ^ 2) (X a) =
          (1 : Matrix ι ι ℂ) + θ • X a + ψ • (X a * X a) := by
        have hcont : ContinuousOn (fun x : ℝ => 1 + θ * x) (spectrum ℝ (X a)) :=
          (X a).finite_real_spectrum.continuousOn _
        rw [cfc_add (a := X a) (hf := hcont)
              (hg := (X a).finite_real_spectrum.continuousOn _),
            cfc_add (a := X a)
              (hf := (X a).finite_real_spectrum.continuousOn _)
              (hg := (X a).finite_real_spectrum.continuousOn _),
            cfc_const (p := IsSelfAdjoint) (1 : ℝ) (X a) hXa.isSelfAdjoint, map_one,
            cfc_const_mul θ (fun x : ℝ => x) (X a),
            cfc_id' (p := IsSelfAdjoint) ℝ (X a) hXa.isSelfAdjoint,
            cfc_const_mul ψ (fun x : ℝ => x ^ 2) (X a),
            cfc_pow_id (R := ℝ) (X a) 2 (ha := hXa.isSelfAdjoint), sq]
      have hmat : cfc Real.exp (θ • X a) ≤
          (1 : Matrix ι ι ℂ) + θ • X a + ψ • (X a * X a) := by
        rw [hcfc1, ← hcfc2]
        exact cfc_le_cfc hXa hscalar
      rw [Matrix.le_iff] at hmat ⊢
      rw [← smul_sub]
      exact hmat.smul ENNReal.toReal_nonneg
    · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hp0]
  have hsum_le : ∑ a : α, (p a).toReal • cfc Real.exp (θ • X a) ≤
      ∑ a : α, (p a).toReal • ((1 : Matrix ι ι ℂ) + θ • X a + ψ • (X a * X a)) :=
    Finset.sum_le_sum fun a _ => hpoint a
  have hrhs_simp :
      ∑ a : α, (p a).toReal • ((1 : Matrix ι ι ℂ) + θ • X a + ψ • (X a * X a)) =
        (1 : Matrix ι ι ℂ) + ψ • ∑ a : α, (p a).toReal • (X a * X a) := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sum_pmf_toReal, one_smul]
    have hmid : ∑ a : α, (p a).toReal • (θ • X a) = 0 := by
      have : ∑ a : α, (p a).toReal • (θ • X a) = θ • ∑ a : α, (p a).toReal • X a := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_comm]
      rw [this, hmean, smul_zero]
    have hlast : ∑ a : α, (p a).toReal • (ψ • (X a * X a)) =
        ψ • ∑ a : α, (p a).toReal • (X a * X a) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_comm]
    rw [hmid, add_zero, hlast]
  have hV_herm : (ψ • ∑ a : α, (p a).toReal • (X a * X a)).IsHermitian := by
    have hsq : ∀ a, (X a * X a).IsHermitian := fun a => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hX a).eq]
    have hsum : (∑ a : α, (p a).toReal • (X a * X a)).IsHermitian :=
      isHermitian_finset_sum Finset.univ _ fun a _ => isHermitian_smul_real (hsq a) _
    exact isHermitian_smul_real hsum ψ
  have hone_add_le_exp :
      (1 : Matrix ι ι ℂ) + ψ • ∑ a : α, (p a).toReal • (X a * X a) ≤
        cfc Real.exp (ψ • ∑ a : α, (p a).toReal • (X a * X a)) := by
    set V := ψ • ∑ a : α, (p a).toReal • (X a * X a)
    have hcfc_lin : cfc (fun x : ℝ => 1 + x) V = (1 : Matrix ι ι ℂ) + V := by
      rw [cfc_add (a := V)
            (hf := V.finite_real_spectrum.continuousOn _)
            (hg := V.finite_real_spectrum.continuousOn _),
          cfc_const (p := IsSelfAdjoint) (1 : ℝ) V hV_herm.isSelfAdjoint, map_one,
          cfc_id' (p := IsSelfAdjoint) ℝ V hV_herm.isSelfAdjoint]
    rw [← hcfc_lin]
    exact cfc_le_cfc hV_herm fun i => by linarith [Real.add_one_le_exp (hV_herm.eigenvalues i)]
  rw [hrhs_simp] at hsum_le
  exact hsum_le.trans hone_add_le_exp

/-- **Intrinsic-Dimension Matrix Bernstein Inequality (one-sided)** (Tropp 2015, Theorem 7.3.1;
Minsker 2017, Theorem 3.1):
For independent centered Hermitian matrices `X_j` with `λ_max(X_j) ≤ L` on the support and
variance matrix `∑_j E[X_j^2] ≤ W` (`W ≥ 0`, `‖W‖ ≤ v`, `v > 0`), for all `u ≥ √v + L / 3`,
`P(λ_max(∑_j X_j) ≥ u) ≤ 4 * (Tr(W) / v) * exp(-(u^2 / 2) / (v + L * u / 3))`. -/
theorem intrinsic_matrix_bernstein_upper {M : ℕ} (p : Fin M → PMF α)
    (X : Fin M → α → Matrix ι ι ℂ) (hX : ∀ j a, (X j a).IsHermitian)
    (hmean : ∀ j, ∑ a : α, (p j a).toReal • X j a = 0)
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ j, ∀ a ∈ (p j).support, maxEig (hX j a) ≤ L)
    {W : Matrix ι ι ℂ} (hW : W.PosSemidef)
    (hvar : ∑ j : Fin M, ∑ a : α, (p j a).toReal • (X j a * X j a) ≤ W)
    {v : ℝ} (hv : 0 < v) (hWv : ‖W‖ ≤ v)
    {u : ℝ} (hu : Real.sqrt v + L / 3 ≤ u) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | u ≤ maxEig (isHermitian_finset_sum Finset.univ _ fun j _ => hX j (ω j))}).toReal ≤
      4 * (W.trace.re / v) * Real.exp (-(u ^ 2 / 2) / (v + L * u / 3)) := by
  have hu_pos : 0 < u := by
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    linarith
  let θ : ℝ := u / (v + L * u / 3)
  have hden_pos : 0 < v + L * u / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos hu_pos hden_pos
  have hθL : θ * L < 3 := by
    simp only [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  have hθu_ge_one : 1 ≤ θ * u := by
    simp only [θ]
    rw [div_mul_eq_mul_div, one_le_div hden_pos]
    have hsq : (Real.sqrt v + L / 3) ^ 2 ≤ u ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu 2
    have hexp : (Real.sqrt v + L / 3) ^ 2 = v + 2 / 3 * L * Real.sqrt v + (L / 3) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hv.le]; ring
    have h1 : L * u / 3 = (L / 3) * u := by ring
    -- Since `u ≥ √v + L/3`, `u^2 - (L/3) u = u (u - L/3) ≥ (√v + L/3) * √v ≥ v`!
    have h2 : Real.sqrt v ≤ u - L / 3 := by linarith
    have h3 : Real.sqrt v ≤ u := by linarith
    have h4 : v ≤ u * (u - L / 3) := by
      calc
        v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv.le).symm
        _ ≤ u * (u - L / 3) := mul_le_mul h3 h2 (Real.sqrt_nonneg v) hu_pos.le
    nlinarith
  let ψ : ℝ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  have hψ_nonneg : 0 ≤ ψ := by
    have : 0 < 1 - θ * L / 3 := by linarith
    positivity
  -- Step 1: Bound `E[Tr(exp(θ S))] ≤ Tr(exp(ψ W))` via Tropp master + MGF + monotonicity
  have hmgf_all : ∀ j : Fin M,
      ∑ a : α, (p j a).toReal • cfc Real.exp (θ • X j a) ≤
        cfc Real.exp (ψ • ∑ a : α, (p j a).toReal • (X j a * X j a)) :=
    fun j => expect_exp_le_exp_variance (p j) (X j) (hX j) (hmean j) hL hθ_pos hθL (hbound j)
  -- Replace each `log E[exp(θ X_j)]` by `ψ E[X_j^2]` using `trace_exp_add_log_mono`
  have htropp := tropp_master_trace_exp p (fun j a => θ • X j a)
    (fun j a => isHermitian_smul_real (hX j a) θ) (0 : Matrix ι ι ℂ) Matrix.isHermitian_zero
  simp only [zero_add] at htropp
  have hsum_smul : ∀ ω : Fin M → α,
      ∑ j : Fin M, θ • X j (ω j) = θ • ∑ j : Fin M, X j (ω j) := fun ω =>
    (Finset.smul_sum).symm
  have hstep_mono :
      (cfc Real.exp (∑ j : Fin M,
        cfc Real.log (∑ a : α, (p j a).toReal • cfc Real.exp (θ • X j a)))).trace.re ≤
      (cfc Real.exp (∑ j : Fin M,
        ψ • ∑ a : α, (p j a).toReal • (X j a * X j a))).trace.re := by
    let F : Fin M → Matrix ι ι ℂ := fun j =>
      cfc Real.log (∑ a : α, (p j a).toReal • cfc Real.exp (θ • X j a))
    let G : Fin M → Matrix ι ι ℂ := fun j =>
      ψ • ∑ a : α, (p j a).toReal • (X j a * X j a)
    have hF_herm : ∀ j, (F j).IsHermitian := fun j =>
      cfc_isHermitian (posDef_expect_cfc_exp (p j) (fun a => θ • X j a)
        (fun a => isHermitian_smul_real (hX j a) θ)).isHermitian Real.log
    have hG_herm : ∀ j, (G j).IsHermitian := fun j => by
      have hsq : ∀ a, (X j a * X j a).IsHermitian := fun a => by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hX j a).eq]
      exact isHermitian_smul_real
        (isHermitian_finset_sum Finset.univ _ fun a _ => isHermitian_smul_real (hsq a) _) ψ
    have hreplace : ∀ (s : Finset (Fin M)),
        (cfc Real.exp (∑ j ∈ s, F j + ∑ j ∈ sᶜ, G j)).trace.re ≤
        (cfc Real.exp (∑ j : Fin M, G j)).trace.re := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s' hk ih =>
        have hcomp : (insert k s')ᶜ = s'ᶜ.erase k := by ext x; simp
        have hk_mem : k ∈ s'ᶜ := by simp [hk]
        have hsplit1 : ∑ j ∈ insert k s', F j + ∑ j ∈ (insert k s')ᶜ, G j =
            (∑ j ∈ s', F j + ∑ j ∈ (insert k s')ᶜ, G j) + F k := by
          rw [Finset.sum_insert hk]; abel
        have hsplit2 : ∑ j ∈ s', F j + ∑ j ∈ s'ᶜ, G j =
            (∑ j ∈ s', F j + ∑ j ∈ (insert k s')ᶜ, G j) + G k := by
          rw [hcomp, ← Finset.add_sum_erase _ _ hk_mem]; abel
        have hH0 : (∑ j ∈ s', F j + ∑ j ∈ (insert k s')ᶜ, G j).IsHermitian :=
          (isHermitian_finset_sum s' _ fun j _ => hF_herm j).add
            (isHermitian_finset_sum (insert k s')ᶜ _ fun j _ => hG_herm j)
        have hA_pd : (∑ a : α, (p k a).toReal • cfc Real.exp (θ • X k a)).PosDef :=
          posDef_expect_cfc_exp (p k) (fun a => θ • X k a)
            (fun a => isHermitian_smul_real (hX k a) θ)
        have hB_pd : (cfc Real.exp (G k)).PosDef := cfc_exp_posDef (hG_herm k)
        have hmono_k := trace_exp_add_log_mono hH0 hA_pd hB_pd (hmgf_all k)
        rw [cfc_log_cfc_exp (hG_herm k)] at hmono_k
        rw [hsplit1]
        exact hmono_k.trans (hsplit2 ▸ ih)
    simpa [F, G] using hreplace Finset.univ
  have hvar_mono :
      (cfc Real.exp (∑ j : Fin M, ψ • ∑ a : α, (p j a).toReal • (X j a * X j a))).trace.re ≤
      (cfc Real.exp (ψ • W)).trace.re := by
    have hL_herm : (∑ j : Fin M, ψ • ∑ a : α, (p j a).toReal • (X j a * X j a)).IsHermitian :=
      isHermitian_finset_sum Finset.univ _ fun j _ =>
        isHermitian_smul_real
          (isHermitian_finset_sum Finset.univ _ fun a _ =>
            isHermitian_smul_real
              (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hX j a).eq] :
                (X j a * X j a).IsHermitian) _) ψ
    have hle : ∑ j : Fin M, ψ • ∑ a : α, (p j a).toReal • (X j a * X j a) ≤ ψ • W := by
      rw [← Finset.smul_sum, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hvar).smul hψ_nonneg
    exact trace_exp_mono hL_herm (isHermitian_smul_real hW.isHermitian ψ) hle
  have hE_exp :
      ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
          (cfc Real.exp (θ • ∑ j : Fin M, X j (ω j))).trace.re ≤
        (cfc Real.exp (ψ • W)).trace.re := by
    calc
      ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
          (cfc Real.exp (θ • ∑ j : Fin M, X j (ω j))).trace.re
          = ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
              (cfc Real.exp (∑ j : Fin M, θ • X j (ω j))).trace.re := by
            refine Finset.sum_congr rfl fun ω _ => by rw [hsum_smul]
      _ ≤ (cfc Real.exp (∑ j : Fin M,
            cfc Real.log (∑ a : α, (p j a).toReal • cfc Real.exp (θ • X j a)))).trace.re := htropp
      _ ≤ (cfc Real.exp (∑ j : Fin M, ψ • ∑ a : α, (p j a).toReal • (X j a * X j a))).trace.re :=
            hstep_mono
      _ ≤ (cfc Real.exp (ψ • W)).trace.re := hvar_mono
  -- Step 2: Subtract `E[Tr(θ S)] = 0` and `Tr(I)` for intrinsic-dimension Markov!
  let φ : ℝ → ℝ := fun x => Real.exp (θ * x) - θ * x - 1
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x := fun x => by
    simp only [φ]; linarith [Real.add_one_le_exp (θ * x)]
  have hφ_mono_nonneg : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → φ x ≤ φ y := by
    intro x y hx hxy
    have hd : ∀ t, HasDerivAt φ (θ * (Real.exp (θ * t) - 1)) t := by
      intro t
      have h1 : HasDerivAt (fun s => Real.exp (θ * s)) (Real.exp (θ * t) * θ) t := by
        have hmul : HasDerivAt (fun s => θ * s) θ t := by
          simpa using (hasDerivAt_id t).const_mul θ
        exact hmul.exp
      have h2 : HasDerivAt (fun s => θ * s) θ t := by
        simpa using (hasDerivAt_id t).const_mul θ
      convert (h1.sub h2).sub_const 1 using 1
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_ hx (hx.trans hxy) hxy
    · exact (by fun_prop : Continuous φ).continuousOn
    · intro t _
      exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have : 1 ≤ Real.exp (θ * t) := Real.one_le_exp (mul_nonneg hθ_pos.le ht.le)
      exact mul_nonneg hθ_pos.le (sub_nonneg.mpr this)
  have hφu_pos : 0 < φ u := by
    have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg hθ_pos.le hu_pos.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h1
    have hsq : 0 < (θ * u) ^ 2 / 2 := by positivity
    simp only [φ]
    linarith
  -- Pointwise lower bound: if `u ≤ maxEig(S(ω))`, then `φ u ≤ Tr(φ(S(ω)))`
  let S : (Fin M → α) → Matrix ι ι ℂ := fun ω => ∑ j : Fin M, X j (ω j)
  have hS_herm : ∀ ω, (S ω).IsHermitian := fun ω =>
    isHermitian_finset_sum Finset.univ _ fun j _ => hX j (ω j)
  have htrace_φ : ∀ ω,
      (cfc Real.exp (θ • S ω)).trace.re - θ * (S ω).trace.re - (Fintype.card ι : ℝ) =
        ∑ i : ι, φ ((hS_herm ω).eigenvalues i) := by
    intro ω
    have hcfc_smul : cfc Real.exp (θ • S ω) = cfc (fun x => Real.exp (θ * x)) (S ω) :=
      (cfc_comp_const_mul (p := IsSelfAdjoint) θ Real.exp (S ω)
        (((S ω).finite_real_spectrum.image _).continuousOn Real.exp) (hS_herm ω).isSelfAdjoint).symm
    rw [hcfc_smul, trace_cfc_re (hS_herm ω)]
    have htrS : (S ω).trace.re = ∑ i : ι, (hS_herm ω).eigenvalues i := by
      have ht := (hS_herm ω).trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re ht
      simpa [Complex.re_sum, Complex.ofReal_re] using hre
    rw [htrS, Finset.mul_sum]
    simp only [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  -- Expectation of `Tr(S(ω))` is `0`
  have hE_trS : ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal * (S ω).trace.re = 0 := by
    have hE_mat : ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal • S ω = 0 := by
      classical
      simp only [S, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      -- Marginal of `pi p` on coordinate `j` is `p j`!
      have hmarg : ∀ a : α,
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α => ω j = a),
            (Cslib.Probability.PMF.pi p ω).toReal = (p j a).toReal := by
        intro a
        have hev := Cslib.Probability.PMF.toOuterMeasure_apply_toReal (Cslib.Probability.PMF.pi p)
          {ω : Fin M → α | ω j = a}
        have hmap : ((Cslib.Probability.PMF.pi p).map (fun ω => ω j)) a = p j a := by
          rw [Cslib.Probability.PMF.pi_map_eval]
        have hprob : (Cslib.Probability.PMF.pi p).toOuterMeasure {ω | ω j = a} = p j a := by
          rw [← hmap, PMF.map_apply]
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine tsum_congr fun ω => ?_
          by_cases h : ω j = a
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hprob] at hev
        simpa [Finset.sum_filter] using hev.symm
      calc
        ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal • X j (ω j)
            = ∑ a : α, ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α => ω j = a),
                (Cslib.Probability.PMF.pi p ω).toReal • X j (ω j) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω => ω j)
                (fun _ _ => Finset.mem_univ _)]
        _ = ∑ a : α, (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α => ω j = a),
              (Cslib.Probability.PMF.pi p ω).toReal) • X j a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun ω hω => ?_
              rw [(Finset.mem_filter.mp hω).2]
        _ = ∑ a : α, (p j a).toReal • X j a := by
              refine Finset.sum_congr rfl fun a _ => by rw [hmarg a]
        _ = 0 := hmean j
    have htr := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) hE_mat
    rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_zero, Complex.zero_re] at htr
    rw [← htr]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Matrix.trace_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Markov inequality on `{ω | u ≤ maxEig (hS_herm ω)}`
  let E : Set (Fin M → α) := {ω | u ≤ maxEig (hS_herm ω)}
  have hmarkov :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal * φ u ≤
        (cfc Real.exp (ψ • W)).trace.re - (Fintype.card ι : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    have hle1 :
        ∑ ω : Fin M → α, (if ω ∈ E then (Cslib.Probability.PMF.pi p ω).toReal else 0) * φ u ≤
          ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
            ∑ i : ι, φ ((hS_herm ω).eigenvalues i) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hω : ω ∈ E
      · simp only [hω, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_maxEig (hS_herm ω)
        have hmem : φ u ≤ φ ((hS_herm ω).eigenvalues i₀) :=
          hφ_mono_nonneg hu_pos.le (hi₀.symm ▸ hω)
        exact hmem.trans (Finset.single_le_sum (fun i _ => hφ_nonneg _) (Finset.mem_univ i₀))
      · simp only [hω, ↓reduceIte, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => hφ_nonneg _)
    have hsum_eq :
        ∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
            ∑ i : ι, φ ((hS_herm ω).eigenvalues i) =
          (∑ ω : Fin M → α, (Cslib.Probability.PMF.pi p ω).toReal *
              (cfc Real.exp (θ • S ω)).trace.re) - (Fintype.card ι : ℝ) := by
      have h1 : ∀ ω, (Cslib.Probability.PMF.pi p ω).toReal *
            ∑ i : ι, φ ((hS_herm ω).eigenvalues i) =
          (Cslib.Probability.PMF.pi p ω).toReal * (cfc Real.exp (θ • S ω)).trace.re -
          θ * ((Cslib.Probability.PMF.pi p ω).toReal * (S ω).trace.re) -
          (Cslib.Probability.PMF.pi p ω).toReal * (Fintype.card ι : ℝ) := fun ω => by
        rw [← htrace_φ ω]; ring
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hE_trS, mul_zero, sub_zero, sum_pmf_toReal, one_mul]
    rw [hsum_eq] at hle1
    linarith
  -- Step 3: Intrinsic-dimension bound on `Tr(exp(ψ W) - I) ≤ (Tr(W) / v) * exp(ψ v)`
  have hintdim : (cfc Real.exp (ψ • W)).trace.re - (Fintype.card ι : ℝ) ≤
      (W.trace.re / v) * Real.exp (ψ * v) := by
    have hcfc_W : cfc Real.exp (ψ • W) = cfc (fun x => Real.exp (ψ * x)) W :=
      (cfc_comp_const_mul (p := IsSelfAdjoint) ψ Real.exp W
        ((W.finite_real_spectrum.image _).continuousOn Real.exp)
        hW.isHermitian.isSelfAdjoint).symm
    rw [hcfc_W, trace_cfc_re hW.isHermitian]
    have htrW : W.trace.re = ∑ i : ι, hW.isHermitian.eigenvalues i := by
      have ht := hW.isHermitian.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re ht
      simpa [Complex.re_sum, Complex.ofReal_re] using hre
    rw [htrW, Finset.sum_div, Finset.sum_mul]
    have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have heig_nn : 0 ≤ hW.isHermitian.eigenvalues i := hW.eigenvalues_nonneg i
    have heig_le : hW.isHermitian.eigenvalues i ≤ v := by
      have h1 : |hW.isHermitian.eigenvalues i| ≤ ‖W‖ := by
        rw [hW.isHermitian.l2_opNorm_eq_norm_eigenvalues]
        exact norm_le_pi_norm hW.isHermitian.eigenvalues i
      rw [abs_of_nonneg heig_nn] at h1
      exact h1.trans hWv
    -- Convexity of `x ↦ exp(ψ * x) - 1` on `[0, v]`
    let t : ℝ := hW.isHermitian.eigenvalues i / v
    have ht0 : 0 ≤ t := div_nonneg heig_nn hv.le
    have ht1 : t ≤ 1 := (div_le_one hv).mpr heig_le
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (ψ * v))
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : t * (ψ * v) = ψ * hW.isHermitian.eigenvalues i := by
      simp only [t]; field_simp [hv.ne']
    rw [harg] at hconv
    have hexp_sub : Real.exp (ψ * hW.isHermitian.eigenvalues i) - 1 ≤
        t * (Real.exp (ψ * v) - 1) := by linarith
    have hexp_le : t * (Real.exp (ψ * v) - 1) ≤ t * Real.exp (ψ * v) := by
      nlinarith
    exact hexp_sub.trans hexp_le
  -- Step 4: Combine with `1 / φ(u) ≤ 4 * exp(-θ u)` and `θ u - ψ v = (u^2/2)/(v + L u/3)`
  have hprob_le : ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal ≤
      ((W.trace.re / v) * Real.exp (ψ * v)) / φ u :=
    (le_div_iff₀ hφu_pos).mpr (hmarkov.trans hintdim)
  have hdenom : Real.exp (θ * u) / 4 ≤ φ u := by
    -- Since `θ u ≥ 1`, `φ u / exp(θ u) = 1 - (θ u + 1) exp(-θ u) ≥ 1 - 2 exp(-1) ≥ 1/4`
    have hdec : (θ * u + 1) * Real.exp (-(θ * u)) ≤ 2 * Real.exp (-1) := by
      let r : ℝ → ℝ := fun x => (x + 1) * Real.exp (-x)
      have hr' : ∀ x, HasDerivAt r (-x * Real.exp (-x)) x := by
        intro x
        have h1 : HasDerivAt (fun s => s + 1) 1 x := (hasDerivAt_id x).add_const 1
        have h2 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-x) * (-1)) x :=
          (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        convert h1.mul h2 using 1
        ring
      have hanti : AntitoneOn r (Set.Ici 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ)) ?_ ?_ ?_
        · exact (by fun_prop : Continuous r).continuousOn
        · intro x _; exact (hr' x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx1 : 1 < x := Set.mem_Ioi.mp hx
          rw [(hr' x).deriv]
          have : 0 ≤ x * Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
          linarith
      have hle_r := hanti (show (1 : ℝ) ∈ Set.Ici 1 from le_refl 1) hθu_ge_one hθu_ge_one
      simp only [r] at hle_r
      linarith
    -- `2 * exp(-1) ≤ 3/4` because `exp 1 ≥ 2.718... > 8/3`!
    have hexp1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    have h2e : 2 * Real.exp (-1) ≤ 3 / 4 := by
      rw [Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ ≤ 3 / 8 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      linarith
    have hbound_mul : (θ * u + 1) * Real.exp (-(θ * u)) ≤ 3 / 4 := hdec.trans h2e
    have hpos_e : 0 < Real.exp (θ * u) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hbound_mul hpos_e.le
    have hcancel : Real.exp (θ * u) * ((θ * u + 1) * Real.exp (-(θ * u))) = θ * u + 1 := by
      calc
        Real.exp (θ * u) * ((θ * u + 1) * Real.exp (-(θ * u)))
            = (θ * u + 1) * (Real.exp (θ * u) * Real.exp (-(θ * u))) := by ring
        _ = (θ * u + 1) * Real.exp (θ * u + -(θ * u)) := by rw [← Real.exp_add]
        _ = θ * u + 1 := by simp
    rw [hcancel] at hmul
    simp only [φ]
    linarith
  have hexp_ident : ψ * v - θ * u = -(u ^ 2 / 2) / (v + L * u / 3) := by
    have h1 : 1 - θ * L / 3 = v / (v + L * u / 3) := by
      simp only [θ]
      field_simp [hden_pos.ne']
      ring
    simp only [ψ, h1, θ]
    field_simp [hden_pos.ne', hv.ne']
    ring
  have htrW_nn : 0 ≤ W.trace.re / v := div_nonneg (posSemidef_trace_re_nonneg hW) hv.le
  calc
    ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal
        ≤ ((W.trace.re / v) * Real.exp (ψ * v)) / φ u := hprob_le
    _ ≤ ((W.trace.re / v) * Real.exp (ψ * v)) / (Real.exp (θ * u) / 4) := by
          refine div_le_div_of_nonneg_left (mul_nonneg htrW_nn (Real.exp_pos _).le)
            (by positivity) hdenom
    _ = 4 * (W.trace.re / v) * (Real.exp (ψ * v) / Real.exp (θ * u)) := by ring
    _ = 4 * (W.trace.re / v) * Real.exp (ψ * v - θ * u) := by rw [Real.exp_sub]
    _ = 4 * (W.trace.re / v) * Real.exp (-(u ^ 2 / 2) / (v + L * u / 3)) := by rw [hexp_ident]

/-- **Intrinsic-Dimension Matrix Bernstein Inequality (two-sided operator norm)**
(Tropp 2015, Theorem 7.3.1; Minsker 2017, Theorem 3.1):
Under `‖X_j‖ ≤ L` on the support and `∑_j E[X_j^2] ≤ W` (`W ≥ 0`, `‖W‖ ≤ v`, `v > 0`), for all
`u ≥ √v + L / 3`,
`P(‖∑_j X_j‖ ≥ u) ≤ 8 * (Tr(W) / v) * exp(-(u^2 / 2) / (v + L * u / 3))`. -/
theorem intrinsic_matrix_bernstein_norm {M : ℕ} (p : Fin M → PMF α)
    (X : Fin M → α → Matrix ι ι ℂ) (hX : ∀ j a, (X j a).IsHermitian)
    (hmean : ∀ j, ∑ a : α, (p j a).toReal • X j a = 0)
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ j, ∀ a ∈ (p j).support, ‖X j a‖ ≤ L)
    {W : Matrix ι ι ℂ} (hW : W.PosSemidef)
    (hvar : ∑ j : Fin M, ∑ a : α, (p j a).toReal • (X j a * X j a) ≤ W)
    {v : ℝ} (hv : 0 < v) (hWv : ‖W‖ ≤ v)
    {u : ℝ} (hu : Real.sqrt v + L / 3 ≤ u) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | u ≤ ‖∑ j : Fin M, X j (ω j)‖}).toReal ≤
      8 * (W.trace.re / v) * Real.exp (-(u ^ 2 / 2) / (v + L * u / 3)) := by
  have hmax_le_norm : ∀ (A : Matrix ι ι ℂ) (hA : A.IsHermitian), maxEig hA ≤ ‖A‖ := by
    intro A hA
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEig hA
    rw [← hi, hA.l2_opNorm_eq_norm_eigenvalues]
    exact (le_abs_self _).trans (norm_le_pi_norm hA.eigenvalues i)
  have hXneg : ∀ j a, (-X j a).IsHermitian := fun j a => (hX j a).neg
  have hmean_neg : ∀ j, ∑ a : α, (p j a).toReal • (-X j a) = 0 := fun j => by
    simp only [smul_neg, Finset.sum_neg_distrib, hmean j, neg_zero]
  have hbound_pos : ∀ j, ∀ a ∈ (p j).support, maxEig (hX j a) ≤ L :=
    fun j a ha => (hmax_le_norm _ (hX j a)).trans (hbound j a ha)
  have hbound_neg : ∀ j, ∀ a ∈ (p j).support, maxEig (hXneg j a) ≤ L :=
    fun j a ha => (hmax_le_norm _ (hXneg j a)).trans (by rw [norm_neg]; exact hbound j a ha)
  have hvar_neg : ∑ j : Fin M, ∑ a : α, (p j a).toReal • ((-X j a) * (-X j a)) ≤ W := by
    simpa [neg_mul_neg] using hvar
  have hpos := intrinsic_matrix_bernstein_upper p X hX hmean hL hbound_pos hW hvar hv hWv hu
  have hneg := intrinsic_matrix_bernstein_upper p (fun j a => -X j a) hXneg hmean_neg hL
    hbound_neg hW hvar_neg hv hWv hu
  let E := {ω : Fin M → α | u ≤ ‖∑ j : Fin M, X j (ω j)‖}
  let E₁ := {ω : Fin M → α |
    u ≤ maxEig (isHermitian_finset_sum Finset.univ _ fun j _ => hX j (ω j))}
  let E₂ := {ω : Fin M → α |
    u ≤ maxEig (isHermitian_finset_sum Finset.univ _ fun j _ => hXneg j (ω j))}
  have hsub : E ⊆ E₁ ∪ E₂ := by
    intro ω hω
    let S := ∑ j : Fin M, X j (ω j)
    have hS : S.IsHermitian := isHermitian_finset_sum Finset.univ _ fun j _ => hX j (ω j)
    have hSneg : (∑ j : Fin M, -X j (ω j)).IsHermitian :=
      isHermitian_finset_sum Finset.univ _ fun j _ => hXneg j (ω j)
    have hSneg_eq : (∑ j : Fin M, -X j (ω j)) = -S :=
      Finset.sum_neg_distrib (f := fun j => X j (ω j))
    have hnorm_eq : ‖S‖ = max (maxEig hS) (maxEig hSneg) := by
      rw [hS.l2_opNorm_eq_norm_eigenvalues]
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i => ?_
        · -- `0 ≤ max (maxEig hS) (maxEig hSneg)`
          have h1 : hS.eigenvalues (Classical.arbitrary ι) ≤ maxEig hS :=
            eigenvalues_le_maxEig hS _
          have hneg_le : -hS.eigenvalues (Classical.arbitrary ι) ≤ maxEig hSneg := by
            have hloew : (maxEig hSneg • (1 : Matrix ι ι ℂ) + S).PosSemidef := by
              have h0 := (maxEig_le_iff_loewner hSneg).mp (le_refl (maxEig hSneg))
              have heq : maxEig hSneg • (1 : Matrix ι ι ℂ) - ∑ j : Fin M, -X j (ω j) =
                  maxEig hSneg • (1 : Matrix ι ι ℂ) + S :=
                (congrArg (maxEig hSneg • (1 : Matrix ι ι ℂ) - ·) hSneg_eq).trans
                  (sub_neg_eq_add _ _)
              rwa [heq] at h0
            have hv_eig := hloew.dotProduct_mulVec_nonneg
              (hS.eigenvectorBasis (Classical.arbitrary ι)).ofLp
            have hmul : (maxEig hSneg • (1 : Matrix ι ι ℂ) + S) *ᵥ
                (hS.eigenvectorBasis (Classical.arbitrary ι)).ofLp =
                ((maxEig hSneg + hS.eigenvalues (Classical.arbitrary ι) : ℝ) : ℂ) •
                  (hS.eigenvectorBasis (Classical.arbitrary ι)).ofLp := by
              rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                hS.mulVec_eigenvectorBasis]
              simp [add_smul]
            rw [hmul, dotProduct_smul] at hv_eig
            have hunit : star (hS.eigenvectorBasis (Classical.arbitrary ι)).ofLp ⬝ᵥ
                (hS.eigenvectorBasis (Classical.arbitrary ι)).ofLp = 1 := by
              have h1 : inner ℂ (hS.eigenvectorBasis (Classical.arbitrary ι))
                  (hS.eigenvectorBasis (Classical.arbitrary ι)) = 1 := by
                simp
              rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
            rw [hunit, smul_eq_mul, mul_one] at hv_eig
            have hre := (Complex.nonneg_iff.mp hv_eig).1
            simp only [Complex.ofReal_re] at hre
            linarith
          rcases le_total 0 (hS.eigenvalues (Classical.arbitrary ι)) with hge | hle
          · exact le_trans (hge.trans h1) (le_max_left _ _)
          · exact le_trans (by linarith) (le_max_right _ _)
        · rw [Real.norm_eq_abs, abs_le]
          constructor
          · have hloew : (maxEig hSneg • (1 : Matrix ι ι ℂ) + S).PosSemidef := by
              have h0 := (maxEig_le_iff_loewner hSneg).mp (le_refl (maxEig hSneg))
              have heq : maxEig hSneg • (1 : Matrix ι ι ℂ) - ∑ j : Fin M, -X j (ω j) =
                  maxEig hSneg • (1 : Matrix ι ι ℂ) + S :=
                (congrArg (maxEig hSneg • (1 : Matrix ι ι ℂ) - ·) hSneg_eq).trans
                  (sub_neg_eq_add _ _)
              rwa [heq] at h0
            have hv_eig := hloew.dotProduct_mulVec_nonneg (hS.eigenvectorBasis i).ofLp
            have hmul : (maxEig hSneg • (1 : Matrix ι ι ℂ) + S) *ᵥ
                (hS.eigenvectorBasis i).ofLp =
                ((maxEig hSneg + hS.eigenvalues i : ℝ) : ℂ) •
                  (hS.eigenvectorBasis i).ofLp := by
              rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                hS.mulVec_eigenvectorBasis]
              simp [add_smul]
            rw [hmul, dotProduct_smul] at hv_eig
            have hunit : star (hS.eigenvectorBasis i).ofLp ⬝ᵥ
                (hS.eigenvectorBasis i).ofLp = 1 := by
              have h1 : inner ℂ (hS.eigenvectorBasis i) (hS.eigenvectorBasis i) = 1 := by
                simp
              rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
            rw [hunit, smul_eq_mul, mul_one] at hv_eig
            have hre := (Complex.nonneg_iff.mp hv_eig).1
            simp only [Complex.ofReal_re] at hre
            have := le_max_right (maxEig hS) (maxEig hSneg)
            linarith
          · exact (eigenvalues_le_maxEig hS i).trans (le_max_left _ _)
      · rw [max_le_iff]
        constructor
        · rw [← hS.l2_opNorm_eq_norm_eigenvalues]
          exact hmax_le_norm S hS
        · rw [← hS.l2_opNorm_eq_norm_eigenvalues]
          exact (hmax_le_norm _ hSneg).trans_eq (by rw [hSneg_eq, norm_neg])
    change u ≤ ‖S‖ at hω
    rw [hnorm_eq, le_max_iff] at hω
    exact hω
  have hunion : ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure E₁).toReal +
        ((Cslib.Probability.PMF.pi p).toOuterMeasure E₂).toReal := by
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hω : ω ∈ E
    · rcases hsub hω with h1 | h2
      · simp only [hω, h1, ↓reduceIte]
        split_ifs <;> linarith [ENNReal.toReal_nonneg (a := Cslib.Probability.PMF.pi p ω)]
      · simp only [hω, h2, ↓reduceIte]
        split_ifs <;> linarith [ENNReal.toReal_nonneg (a := Cslib.Probability.PMF.pi p ω)]
    · simp only [hω, ↓reduceIte]
      split_ifs <;> linarith [ENNReal.toReal_nonneg (a := Cslib.Probability.PMF.pi p ω)]
  linarith

end MatrixBernsteinProof

end Papers.arxiv_1804_02484

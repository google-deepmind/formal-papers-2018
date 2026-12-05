module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, "On the Curved Geometry of
   Accelerated Optimization", arXiv:1812.04634, https://arxiv.org/abs/1812.04634 (NeurIPS 2019).
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1812_04634.ContinuousTimeODE
public import Papers.arxiv_1812_04634.LinearODEDecay
public import Papers.arxiv_1812_04634.PrimalDualAcceleration
public import Papers.arxiv_1812_04634.Reformulations

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Source Statement Discrepancies

This module proves compiling, standard-Lean-axioms counterexamples on genuine canonical carriers
for every mathematical discrepancy documented in `README.md` (`## Formalization Notes`) against
`curved_geom2019.tex` (`arXiv:1812.04634`, NeurIPS 2019 camera-ready):

1. **Lemma 2 (`lem:ode-exp`, lines 1022–1032)**: `erratum_lemma1_counterexample` — a
   real diagonalizable non-normal `2 × 2` matrix violates the unscaled spectral decay bound
   `‖u(t) - u*‖ ≤ max_j exp(t Re λ_j) ‖u(0) - u*‖` because the eigenvector condition number
   `‖U‖ * ‖U⁻¹‖` is omitted.
2. **Theorem 3 (`thm:prox-ode-linear`, lines 1072–1095) and Theorem 1 (line 689)**:
   - `erratum_thm2_not_diagonalizable_counterexample` (`μ = L = 1`) and
     `erratum_thm2_not_diagonalizable_strict_counterexample` (`μ = 1 < L = 4`): when an
     eigenvalue of `H` equals `η = √(μ L)`, `proxODEMatrix H η` is not diagonalizable over `ℂ`.
   - `erratum_thm2_unit_prefactor_counterexample`: for `μ = 1 < L = 100`, the Euclidean-norm
     inequality with unit prefactor `1` fails for small `t > 0`.
3. **Theorem 4 (lines 1217–1272) and Theorem 1 (line 689)**:
   - `erratum_thm3_not_diagonalizable_counterexample`: at `μ = L = 1`, `α = 1`, `agmODEMatrix`
     fails diagonalizability over `ℂ`.
   - `erratum_thm3_unit_prefactor_counterexample`: for `μ = 1 < L = 100` and EVERY `α ∈ [0, 1]`,
     the Euclidean-norm inequality with unit prefactor `1` fails for small `t > 0`.
4. **Theorem 5 (lines 1302–1322)**: `erratum_thm4_unit_prefactor_counterexample` — for
   `μ = 1 < L = 4`, the heavy-ball ODE violates the Euclidean-norm unit-prefactor bound.
5. **Table 1 (`tab:nes`, lines 298, 312, 314) & Appendix A (line 988)**:
   - `erratum_table1_xHat_typo`: literal `xHat^k = (1 - θ) xHat^k + θ z^{k+1}` fails when
     `z^{k+1} ≠ xHat^k`.
   - `erratum_table1_lan_eta_mismatch`: literal Table 1 `η_Lan = γ_AT / θ_AT` fails to match
     Auslender–Teboulle (`1 / η_Lan = γ_AT / θ_AT` in Appendix A line 1017).
   - `erratum_table1_appA_lan_at_index_shift`: literal `x_Lan^k = z_AT^k` alongside
     `xBar_Lan^k = y_AT^k` fails for `k ≥ 1` (the exact match is `x_Lan^k = z_AT^{k+1}`).
6. **Section 6 discrete-time rate parameters (Eq. 6, lines 538–549)**:
   `erratum_sec6_bregman_agm_rate_unit_cond` (`μ = L = 1`) and
   `erratum_sec6_bregman_agm_rate_asymptotic` (`μ = 1 < L = 4`): `bregmanAGMStep` with
   `η = √(μ L), τ = L / η, α = τ / (1 + τ)` does not achieve rate `1 - √(μ / L)`.
-/

public section

namespace Papers.arxiv_1812_04634

open Filter Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Private ODE, Spectral, and Matrix-Power Helpers -/

section Helpers

private noncomputable def mulVecConstCLM {m : Type*} [Fintype m] (v : m → ℝ) :
    Matrix m m ℝ →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M v }

private noncomputable def toLpCLM (m : Type*) [Fintype m] :
    (m → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma exp_ode_solution {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (u₀ uStar : m → ℝ) :
    let u : ℝ → (m → ℝ) := fun t ↦ uStar + NormedSpace.exp (t • A) *ᵥ (u₀ - uStar)
    u 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t := by
  intro u
  refine ⟨?_, fun t ↦ ?_⟩
  · simp [u, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  · have h_exp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (NormedSpace.exp (t • A) * A) t :=
      hasDerivAt_exp_smul_const A t
    have h_mv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ (u₀ - uStar))
        ((NormedSpace.exp (t • A) * A) *ᵥ (u₀ - uStar)) t :=
      (mulVecConstCLM (u₀ - uStar)).hasFDerivAt.comp_hasDerivAt t h_exp
    have h_comm : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
      ((Commute.refl A).smul_right t).exp_right.symm
    have h_eq : (NormedSpace.exp (t • A) * A) *ᵥ (u₀ - uStar) = A *ᵥ (u t - uStar) := by
      rw [h_comm, ← Matrix.mulVec_mulVec]
      simp [u]
    have h_add := h_mv.const_add uStar
    rwa [h_eq] at h_add

private lemma exists_pos_norm_sub_gt_exp_of_inner_gt {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (u : ℝ → (m → ℝ)) (u₀ uStar : m → ℝ) (ρ : ℝ)
    (hu0 : u 0 = u₀) (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t)
    (h_gt : -ρ * ‖WithLp.toLp (2 : ENNReal) (u₀ - uStar)‖ ^ 2 <
      ⟪WithLp.toLp (2 : ENNReal) (u₀ - uStar),
        WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - uStar))⟫_ℝ) :
    ∃ t : ℝ, 0 < t ∧
      Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u₀ - uStar)‖ <
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ := by
  let w : ℝ → EuclideanSpace ℝ m := fun t ↦ toLpCLM m (u t - uStar)
  let w₀ : EuclideanSpace ℝ m := WithLp.toLp (2 : ENNReal) (u₀ - uStar)
  let Aw₀ : EuclideanSpace ℝ m := WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - uStar))
  have hw0 : w 0 = w₀ := by dsimp only [w, toLpCLM, w₀]; rw [hu0]; rfl
  have hw_deriv : HasDerivAt w Aw₀ 0 := by
    have h0 : HasDerivAt (fun t ↦ u t - uStar) (A *ᵥ (u₀ - uStar)) 0 := by
      have hsub := (hu 0).sub_const uStar
      rwa [hu0] at hsub
    exact (toLpCLM m).hasFDerivAt.comp_hasDerivAt 0 h0
  have hnorm_deriv : HasDerivAt (fun t ↦ ‖w t‖ ^ 2) (2 * ⟪w₀, Aw₀⟫_ℝ) 0 := by
    have h_inner : HasDerivAt (fun t ↦ ⟪w t, w t⟫_ℝ) (⟪w₀, Aw₀⟫_ℝ + ⟪Aw₀, w₀⟫_ℝ) 0 := by
      have hi := hw_deriv.inner ℝ hw_deriv
      rwa [hw0] at hi
    have h_eq : (fun t ↦ ‖w t‖ ^ 2) = fun t ↦ ⟪w t, w t⟫_ℝ :=
      funext fun t ↦ (real_inner_self_eq_norm_sq (w t)).symm
    rw [h_eq, real_inner_comm Aw₀ w₀, ← two_mul] at *
    exact h_inner
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t * ρ) * ‖w₀‖ ^ 2)
      ((-2 * ρ) * ‖w₀‖ ^ 2) 0 := by
    have h_lin : HasDerivAt (fun t : ℝ ↦ -2 * t * ρ) (-2 * ρ) 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ (-2 * ρ) * t) (-2 * ρ) 0 := by
        have h0 := (hasDerivAt_id (0 : ℝ)).const_mul (-2 * ρ)
        simpa only [id_eq, mul_one] using h0
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      ring
    have h_e : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t * ρ)) (-2 * ρ) 0 := by
      have he := h_lin.exp
      simpa [Real.exp_zero] using he
    exact h_e.mul_const (‖w₀‖ ^ 2)
  let ψ : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2 - Real.exp (-2 * t * ρ) * ‖w₀‖ ^ 2
  have hψ0 : ψ 0 = 0 := by simp [ψ, hw0, Real.exp_zero]
  have hψ_deriv : HasDerivAt ψ (2 * ⟪w₀, Aw₀⟫_ℝ - (-2 * ρ) * ‖w₀‖ ^ 2) 0 :=
    hnorm_deriv.sub hexp_deriv
  have hd_pos : 0 < 2 * ⟪w₀, Aw₀⟫_ℝ - (-2 * ρ) * ‖w₀‖ ^ 2 := by
    linarith [h_gt]
  have h_slope : Filter.Tendsto (slope ψ 0) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ⟪w₀, Aw₀⟫_ℝ - (-2 * ρ) * ‖w₀‖ ^ 2)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hψ_deriv.hasDerivWithinAt
  have h_ev := (h_slope.eventually (Ioi_mem_nhds hd_pos)).and self_mem_nhdsWithin
  obtain ⟨t, h_sl, ht_pos⟩ := h_ev.exists
  change 0 < t at ht_pos
  have hψ_pos : 0 < ψ t := by
    rw [slope_def_field, hψ0, sub_zero, sub_zero, lt_div_iff₀ ht_pos] at h_sl
    linarith
  have hsq_lt : (Real.exp (-t * ρ) * ‖w₀‖) ^ 2 < ‖w t‖ ^ 2 := by
    have h_exp_sq : (Real.exp (-t * ρ)) ^ 2 = Real.exp (-2 * t * ρ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h_sub : 0 < ‖w t‖ ^ 2 - Real.exp (-2 * t * ρ) * ‖w₀‖ ^ 2 := hψ_pos
    rw [mul_pow, h_exp_sq]; linarith
  refine ⟨t, ht_pos, ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (w t)) hsq_lt

private lemma hermitian_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

private lemma diagonal_eigenvalue_bounds {n : ℕ} {d : Fin n → ℝ}
    (hH : (Matrix.diagonal d).IsHermitian) {μ L : ℝ}
    (hμ : ∀ k, μ ≤ d k) (hL : ∀ k, d k ≤ L) (i : Fin n) :
    μ ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ L := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU := hH.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hU
  set e : Fin n → ℝ := Pi.single i 1
  set w : Fin n → ℝ := U *ᵥ e
  have hw_sq : ∑ k : Fin n, (w k) ^ 2 = 1 := by
    have h1 : w ⬝ᵥ w = e ⬝ᵥ ((Uᵀ * U) *ᵥ e) := by
      calc w ⬝ᵥ w = (U *ᵥ e) ⬝ᵥ (U *ᵥ e) := rfl
        _ = (e ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ e) := by
          conv_lhs => lhs; rw [← Matrix.transpose_transpose U, Matrix.mulVec_transpose]
        _ = e ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ e)) := (Matrix.dotProduct_mulVec e Uᵀ _).symm
        _ = e ⬝ᵥ ((Uᵀ * U) *ᵥ e) := by rw [Matrix.mulVec_mulVec]
    rw [hUtU, Matrix.one_mulVec] at h1
    have hee : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have hww : w ⬝ᵥ w = ∑ k : Fin n, (w k) ^ 2 := by
      simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    linarith
  have heig : hH.eigenvalues i = ∑ k : Fin n, d k * (w k) ^ 2 := by
    have h1 : e ⬝ᵥ ((Uᵀ * Matrix.diagonal d * U) *ᵥ e) = hH.eigenvalues i := by
      rw [conj_eigenvectorUnitary_eq_diagonal hH]
      simp [e, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have h2 : e ⬝ᵥ ((Uᵀ * Matrix.diagonal d * U) *ᵥ e) = w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
      calc e ⬝ᵥ ((Uᵀ * Matrix.diagonal d * U) *ᵥ e)
        _ = e ⬝ᵥ (Uᵀ *ᵥ (Matrix.diagonal d *ᵥ (U *ᵥ e))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (e ᵥ* Uᵀ) ⬝ᵥ (Matrix.diagonal d *ᵥ w) := Matrix.dotProduct_mulVec e Uᵀ _
        _ = w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
          conv_lhs => lhs; rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have h3 : w ⬝ᵥ (Matrix.diagonal d *ᵥ w) = ∑ k : Fin n, d k * (w k) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    linarith
  rw [heig]
  have hlo : ∑ k : Fin n, μ * (w k) ^ 2 ≤ ∑ k : Fin n, d k * (w k) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hμ k) (sq_nonneg _)
  have hhi : ∑ k : Fin n, d k * (w k) ^ 2 ≤ ∑ k : Fin n, L * (w k) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hL k) (sq_nonneg _)
  rw [← Finset.mul_sum, hw_sq, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma diagonal_eigenvalue_mem {n : ℕ} {d : Fin n → ℝ}
    (hH : (Matrix.diagonal d).IsHermitian) (k : Fin n) :
    ∃ i : Fin n, hH.eigenvalues i = d k := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU := hH.eigenvectorUnitary.2
  have hUU : U * Uᵀ = 1 := unitary_mul_transpose_self hU
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hU
  let w : Fin n → ℝ := Uᵀ *ᵥ Pi.single k 1
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h1 : U *ᵥ w = Pi.single k (1 : ℝ) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    rw [hw0, Matrix.mulVec_zero] at h1
    have h1k := congrFun h1 k
    simp at h1k
  obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hw_ne
  refine ⟨i, ?_⟩
  have hker : (H - d k • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single k 1 = 0 := by
    ext j
    rcases eq_or_ne j k with rfl | hjk
    · simp [H]
    · simp [H, hjk]
  have hconj : Uᵀ * (H - d k • (1 : Matrix (Fin n) (Fin n) ℝ)) * U =
      Matrix.diagonal (fun j ↦ hH.eigenvalues j - d k) := by
    calc Uᵀ * (H - d k • (1 : Matrix (Fin n) (Fin n) ℝ)) * U
      _ = Uᵀ * H * U - d k • (Uᵀ * U) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = Matrix.diagonal hH.eigenvalues - d k • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [conj_eigenvectorUnitary_eq_diagonal hH, hUtU]
      _ = Matrix.diagonal (fun j ↦ hH.eigenvalues j - d k) := by
        ext a b
        rcases eq_or_ne a b with rfl | hab
        · simp
        · simp [hab]
  have hUw : U *ᵥ w = Pi.single k 1 := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hzero : Matrix.diagonal (fun j ↦ hH.eigenvalues j - d k) *ᵥ w = 0 := by
    rw [← hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUw, hker, Matrix.mulVec_zero]
  have hi0 := congrFun hzero i
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_right hi_ne)

end Helpers

/-! ### 1. Lemma 2 (`lem:ode-exp`, lines 1022–1032) -/

section Lemma1Erratum

/-- **Counterexample to Lemma 2 (`lem:ode-exp`, lines 1022–1032)**:
`A = ![![-1, 10], ![0, -2]]` is real and diagonalizable (even over `ℝ` and `ℂ`), all complex
eigenvalues `ν` satisfy `ν = -1 ∨ ν = -2` (hence `exp(t * ν.re) ≤ exp(-t)` for `t ≥ 0`), and
`u(t) = ![10 * (exp (-t) - exp (-2 * t)), exp (-2 * t)]` solves `u' = A *ᵥ (u - 0)`, yet at
`t = 1` we have `exp (-1) * ‖u 0‖ < ‖u 1‖` because the condition number factor `‖U‖ * ‖U⁻¹‖`
is omitted in the source statement. -/
theorem erratum_lemma1_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → (Fin 2 → ℝ)) (uStar : Fin 2 → ℝ),
      (A.map Complex.ofReal).IsDiagonalizable ∧
      (∀ ν : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = ν • v) →
        ν.re ≤ -1) ∧
      (∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) ∧
      Real.exp (-1) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ <
        ‖WithLp.toLp (2 : ENNReal) (u 1 - uStar)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 10], ![0, -2]]
  let u : ℝ → (Fin 2 → ℝ) := fun t ↦ ![10 * (Real.exp (-t) - Real.exp (-2 * t)), Real.exp (-2 * t)]
  refine ⟨A, u, 0, ?_, ?_, ?_, ?_⟩
  · rw [PaperLib.Matrix.isDiagonalizable_iff]
    let Pmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 10], ![0, -1]]
    have hPP : Pmat * Pmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two]
    let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨Pmat, Pmat, hPP, hPP⟩
    refine ⟨P, ![-1, -2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [P, Pmat, A, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two];
      norm_num
  · intro ν hν
    have hchar := fin_two_charpoly_eq_zero A ν hν
    have h_tr : A 0 0 + A 1 1 = -3 := by simp [A]; norm_num
    have h_det : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 2 := by simp [A]
    rw [h_tr, h_det] at hchar
    push_cast at hchar
    have hfac : (ν + 1) * (ν + 2) = 0 := by linear_combination hchar
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hν1 : ν = -1 := eq_neg_of_add_eq_zero_left h1
      rw [hν1]; norm_num
    · have hν2 : ν = -2 := eq_neg_of_add_eq_zero_left h2
      rw [hν2]; norm_num
  · intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (hasDerivAt_id t).neg.exp
      simpa using h
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have h_lin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [mul_comm] using h_lin.exp
    have hd0 : HasDerivAt (fun s : ℝ ↦ 10 * (Real.exp (-s) - Real.exp (-2 * s)))
        (10 * (-Real.exp (-t) - -2 * Real.exp (-2 * t))) t :=
      (hd1.sub hd2).const_mul (10 : ℝ)
    let φ : Fin 2 → ℝ → ℝ := fun i s ↦
      if i = 0 then 10 * (Real.exp (-s) - Real.exp (-2 * s)) else Real.exp (-2 * s)
    let φ' : Fin 2 → ℝ →L[ℝ] ℝ := fun i ↦
      ContinuousLinearMap.toSpanSingleton ℝ ((A *ᵥ (u t - 0)) i)
    have hu_eq : u = fun s i ↦ φ i s := by
      ext s i; fin_cases i <;> simp [u, φ]
    have hpi : HasFDerivAt (fun s i ↦ φ i s) (ContinuousLinearMap.pi φ') t := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · have h0eq : (A *ᵥ (u t - 0)) 0 = 10 * (-Real.exp (-t) - -2 * Real.exp (-2 * t)) := by
          simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have h_if : φ 0 = fun s ↦ 10 * (Real.exp (-s) - Real.exp (-2 * s)) := by
          ext s; simp [φ]
        have h_d : φ' 0 = ContinuousLinearMap.toSpanSingleton ℝ
            (10 * (-Real.exp (-t) - -2 * Real.exp (-2 * t))) := by
          dsimp only [φ']; rw [h0eq]
        change HasFDerivAt (φ 0) (φ' 0) t
        rw [h_if, h_d]
        exact hd0.hasFDerivAt
      · have h1eq : (A *ᵥ (u t - 0)) 1 = -2 * Real.exp (-2 * t) := by
          simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h_if : φ 1 = fun s ↦ Real.exp (-2 * s) := by
          ext s; simp [φ]
        have h_d : φ' 1 = ContinuousLinearMap.toSpanSingleton ℝ (-2 * Real.exp (-2 * t)) := by
          dsimp only [φ']; rw [h1eq]
        change HasFDerivAt (φ 1) (φ' 1) t
        rw [h_if, h_d]
        exact hd2.hasFDerivAt
    rw [← hu_eq] at hpi
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hpi.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    ext i
    rfl
  · have hu0 : ‖WithLp.toLp (2 : ENNReal) (u 0 - (0 : Fin 2 → ℝ))‖ = 1 := by
      have hsq : ‖WithLp.toLp (2 : ENNReal) (u 0 - (0 : Fin 2 → ℝ))‖ ^ 2 = 1 := by
        simp [EuclideanSpace.norm_sq_eq, u, Real.exp_zero]
      nlinarith [norm_nonneg (WithLp.toLp (2 : ENNReal) (u 0 - (0 : Fin 2 → ℝ)))]
    rw [hu0, mul_one]
    have hexp_ge : 2 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    have hexp_inv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp_ge
    have hexp2 : Real.exp (-2 * (1 : ℝ)) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu1_0 : Real.exp (-1 : ℝ) < u 1 0 := by
      dsimp only [u]
      simp only [Matrix.cons_val_zero, hexp2]
      nlinarith
    have hcomp : u 1 0 ≤ ‖WithLp.toLp (2 : ENNReal) (u 1 - (0 : Fin 2 → ℝ))‖ := by
      have hle := PiLp.norm_apply_le (WithLp.toLp (2 : ENNReal) (u 1 - (0 : Fin 2 → ℝ))) 0
      simpa using le_trans (le_abs_self _) hle
    exact lt_of_lt_of_le hu1_0 hcomp

end Lemma1Erratum

/-! ### 2. Theorems 1, 3, 4, and 5 Continuous-Time ODE Counterexamples -/

section Theorem1234Errata

/-- **Counterexample to diagonalizability assumption in Theorem 3 (`thm:prox-ode-linear`)
at `μ = L = 1`**: for `n = 1`, `H = 1`, `μ = L = 1`, `H` has minimum and maximum eigenvalue `1`,
and `proxODEMatrix H (√(μ L))` is NOT diagonalizable over `ℂ` (a nontrivial `2 × 2` Jordan block).
-/
theorem erratum_thm2_not_diagonalizable_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (μ L : ℝ) (_ : 0 < μ) (_ : μ ≤ L)
      (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i, μ ≤ hH.eigenvalues i) ∧ (∀ i, hH.eigenvalues i ≤ L) ∧
      (∃ i, hH.eigenvalues i = μ) ∧ (∃ j, hH.eigenvalues j = L) ∧
      ¬ ((proxODEMatrix H (Real.sqrt (μ * L))).map Complex.ofReal).IsDiagonalizable := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))
  have hH : H.IsHermitian := hermitian_diagonal _
  have h_eig : ∀ i : Fin 1, hH.eigenvalues i = 1 := fun i ↦ by
    have hb := diagonal_eigenvalue_bounds hH (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) i
    linarith
  refine ⟨1, zero_lt_one, 1, 1, zero_lt_one, le_rfl, H, hH,
    fun i ↦ by rw [h_eig i], fun i ↦ by rw [h_eig i],
    ⟨0, h_eig 0⟩, ⟨0, h_eig 0⟩, ?_⟩
  rw [mul_one, Real.sqrt_one, proxODEMatrix_isDiagonalizable_iff hH
    (fun i ↦ by rw [h_eig i]; norm_num) zero_lt_one]
  push Not
  exact ⟨0, h_eig 0⟩

/-- **Strict `μ < L` counterexample to diagonalizability in Theorem 3
(`thm:prox-ode-linear`)**: for `n = 3`, `μ = 1 < L = 4`, and `H = diagonal ![1, 2, 4]`, the
middle eigenvalue `λ = 2` equals `η = √(1 * 4) = 2`, so `proxODEMatrix H η` is NOT diagonalizable
over `ℂ`. -/
theorem erratum_thm2_not_diagonalizable_strict_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (μ L : ℝ) (_ : 0 < μ) (_ : μ < L)
      (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i, μ ≤ hH.eigenvalues i) ∧ (∀ i, hH.eigenvalues i ≤ L) ∧
      (∃ i, hH.eigenvalues i = μ) ∧ (∃ j, hH.eigenvalues j = L) ∧
      ¬ ((proxODEMatrix H (Real.sqrt (μ * L))).map Complex.ofReal).IsDiagonalizable := by
  let d : Fin 3 → ℝ := ![1, 2, 4]
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  have hH : H.IsHermitian := hermitian_diagonal d
  have hd_lo : ∀ k : Fin 3, (1 : ℝ) ≤ d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hd_hi : ∀ k : Fin 3, d k ≤ 4 := fun k ↦ by fin_cases k <;> norm_num [d]
  have h_bnds : ∀ i : Fin 3, 1 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 4 :=
    diagonal_eigenvalue_bounds hH hd_lo hd_hi
  obtain ⟨i1, hi1⟩ := diagonal_eigenvalue_mem hH 0
  obtain ⟨i2, hi2⟩ := diagonal_eigenvalue_mem hH 1
  obtain ⟨i4, hi4⟩ := diagonal_eigenvalue_mem hH 2
  have hη : Real.sqrt ((1 : ℝ) * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨3, by norm_num, 1, 4, zero_lt_one, by norm_num, H, hH,
    fun i ↦ (h_bnds i).1, fun i ↦ (h_bnds i).2,
    ⟨i1, by simpa [d] using hi1⟩, ⟨i4, by simpa [d] using hi4⟩, ?_⟩
  rw [hη, proxODEMatrix_isDiagonalizable_iff hH
    (fun i ↦ by linarith [(h_bnds i).1]) (by norm_num)]
  push Not
  exact ⟨i2, by simpa [d] using hi2⟩

/-- **Unit-prefactor counterexample to Theorem 3 (`thm:prox-ode-linear`, line 1090) and
Theorem 1 (line 689)**: for `n = 2`, `μ = 1`, `L = 100`, `H = diagonal ![1, 100]`, `η = 10`,
and `ρ = √μ / (√μ + √L) = 1 / 11`, there exist a solution `u` to
`u' = proxODEMatrix H η *ᵥ (u - u*)` and `t > 0` with `exp (-t * ρ) * ‖u 0 - u*‖ < ‖u t - u*‖`. -/
theorem erratum_thm2_unit_prefactor_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (μ L : ℝ) (_ : 0 < μ) (_ : μ < L)
      (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i, μ ≤ hH.eigenvalues i) ∧ (∀ i, hH.eigenvalues i ≤ L) ∧
      (∃ i, hH.eigenvalues i = μ) ∧ (∃ j, hH.eigenvalues j = L) ∧
      ∃ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ) (t : ℝ),
        0 < t ∧
        (∀ s : ℝ, HasDerivAt u (proxODEMatrix H (Real.sqrt (μ * L)) *ᵥ (u s - uStar)) s) ∧
        Real.exp (-t * (Real.sqrt μ / (Real.sqrt μ + Real.sqrt L))) *
          ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ <
          ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ := by
  let d : Fin 2 → ℝ := ![1, 100]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hH : H.IsHermitian := hermitian_diagonal d
  have hd_lo : ∀ k : Fin 2, (1 : ℝ) ≤ d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hd_hi : ∀ k : Fin 2, d k ≤ 100 := fun k ↦ by fin_cases k <;> norm_num [d]
  have h_bnds : ∀ i : Fin 2, 1 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 100 :=
    diagonal_eigenvalue_bounds hH hd_lo hd_hi
  obtain ⟨i1, hi1⟩ := diagonal_eigenvalue_mem hH 0
  obtain ⟨i100, hi100⟩ := diagonal_eigenvalue_mem hH 1
  let η : ℝ := Real.sqrt (1 * 100)
  have hη : η = 10 := by
    dsimp [η]; rw [one_mul, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let ρ : ℝ := Real.sqrt 1 / (Real.sqrt 1 + Real.sqrt 100)
  have hρ : ρ = 1 / 11 := by
    dsimp [ρ]; rw [Real.sqrt_one, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  let u₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![2, 0] ![1, 0]
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := proxODEMatrix H η
  let u : ℝ → (Fin 2 ⊕ Fin 2 → ℝ) := fun t ↦ NormedSpace.exp (t • A) *ᵥ u₀
  have h_sol := exp_ode_solution A u₀ 0
  have hu0 : u 0 = u₀ := by simp [u]
  have hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - 0)) t := by simpa [u] using h_sol.2
  have h_inv : H⁻¹ = Matrix.diagonal ![1, (100 : ℝ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, d, Matrix.mul_apply, Fin.sum_univ_two]
  have h_gt : -ρ * ‖WithLp.toLp (2 : ENNReal) (u₀ - 0)‖ ^ 2 <
      ⟪WithLp.toLp (2 : ENNReal) (u₀ - 0), WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - 0))⟫_ℝ := by
    have hnorm : ‖WithLp.toLp (2 : ENNReal) (u₀ - 0)‖ ^ 2 = 5 := by
      simp only [sub_zero, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Fintype.sum_sum_type, Fin.sum_univ_two, u₀, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h_inner : ⟪WithLp.toLp (2 : ENNReal) (u₀ - 0),
        WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - 0))⟫_ℝ = 39 / 5 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, sub_zero, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.mulVec, u₀, A, proxODEMatrix_apply_inl_inl, proxODEMatrix_apply_inl_inr,
        proxODEMatrix_apply_inr_inl, proxODEMatrix_apply_inr_inr, h_inv, hη, Sum.elim_inl,
        Sum.elim_inr]
      norm_num
    rw [hnorm, h_inner, hρ]
    norm_num
  obtain ⟨t, ht_pos, h_lt⟩ := exists_pos_norm_sub_gt_exp_of_inner_gt A u u₀ 0 ρ hu0 hu h_gt
  refine ⟨2, by norm_num, 1, 100, zero_lt_one, by norm_num, H, hH,
    fun i ↦ (h_bnds i).1, fun i ↦ (h_bnds i).2,
    ⟨i1, by simpa [d] using hi1⟩, ⟨i100, by simpa [d] using hi100⟩,
    u, 0, t, ht_pos, hu, ?_⟩
  simpa only [hu0, sub_zero] using h_lt

/-- **Counterexample to diagonalizability assumption in Theorem 4 (lines 1217–1272)**:
at `n = 1`, `μ = L = 1`, `α = 1`, `H = 1`, `agmODEMatrix H 1 1 1` is NOT diagonalizable over `ℂ`
(repeated eigenvalue `-1` with nonzero off-diagonal `1`). -/
theorem erratum_thm3_not_diagonalizable_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (μ L α : ℝ) (_ : 0 < μ) (_ : μ ≤ L) (_ : 0 ≤ α) (_ : α ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i, μ ≤ hH.eigenvalues i) ∧ (∀ i, hH.eigenvalues i ≤ L) ∧
      (∃ i, hH.eigenvalues i = μ) ∧ (∃ j, hH.eigenvalues j = L) ∧
      ¬ ((agmODEMatrix H (Real.sqrt (μ * L)) (L / Real.sqrt (μ * L)) α).map
          Complex.ofReal).IsDiagonalizable := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))
  have hH : H.IsHermitian := hermitian_diagonal _
  have h_eig : ∀ i : Fin 1, hH.eigenvalues i = 1 := fun i ↦ by
    have hb := diagonal_eigenvalue_bounds hH (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) i
    linarith
  refine ⟨1, zero_lt_one, 1, 1, 1, zero_lt_one, le_rfl, zero_le_one, le_rfl, H, hH,
    fun i ↦ by rw [h_eig i], fun i ↦ by rw [h_eig i],
    ⟨0, h_eig 0⟩, ⟨0, h_eig 0⟩, ?_⟩
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun j ↦ if j = 0 then Sum.inl 0 else Sum.inr 0
      invFun := fun s ↦ match s with | Sum.inl _ => 0 | Sum.inr _ => 1
      left_inv := fun j ↦ by fin_cases j <;> rfl
      right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
  let M := agmODEMatrix H (Real.sqrt ((1 : ℝ) * 1)) (1 / Real.sqrt ((1 : ℝ) * 1)) 1
  rw [← PaperLib.Matrix.isDiagonalizable_submatrix_equiv_iff _ e]
  have hH1 : H = 1 := Matrix.diagonal_one
  have hsub : ((M.map Complex.ofReal).submatrix e e) =
      Matrix.of ![![(-1 : ℂ), 0], ![1, -1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, e, hH1, agmODEMatrix_def]
  rw [hsub]
  have hoff : (Matrix.of ![![(-1 : ℂ), 0], ![1, -1]]) 1 0 ≠ 0 := by simp
  rw [PaperLib.Matrix.isDiagonalizable_fin_two_of_offDiag_ne_zero
    (by norm_num : (2 : ℂ) ≠ 0) (Or.inr hoff)]
  simp

/-- **Unit-prefactor counterexample to Theorem 4 (line 1237) and Theorem 1 (line 689)**:
for `n = 2`, `μ = 1`, `L = 100`, `H = diagonal ![1, 100]`, `η = 10`, `τ = 10`, `ρ = 1 / 20`, and
EVERY `α ∈ [0, 1]`, there exist a solution `u` to `u' = agmODEMatrix H η τ α *ᵥ (u - u*)` and
`t > 0` with `exp (-t * ρ) * ‖u 0 - u*‖ < ‖u t - u*‖`. -/
theorem erratum_thm3_unit_prefactor_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (μ L : ℝ) (_ : 0 < μ) (_ : μ < L)
      (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i, μ ≤ hH.eigenvalues i) ∧ (∀ i, hH.eigenvalues i ≤ L) ∧
      (∃ i, hH.eigenvalues i = μ) ∧ (∃ j, hH.eigenvalues j = L) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let η : ℝ := Real.sqrt (μ * L)
        let τ : ℝ := L / η
        let ρ : ℝ := (1 / 2 : ℝ) * Real.sqrt (μ / L)
        ∃ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ) (t : ℝ),
          0 < t ∧
          (∀ s : ℝ, HasDerivAt u (agmODEMatrix H η τ α *ᵥ (u s - uStar)) s) ∧
          Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ <
            ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ := by
  let d : Fin 2 → ℝ := ![1, 100]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hH : H.IsHermitian := hermitian_diagonal d
  have hd_lo : ∀ k : Fin 2, (1 : ℝ) ≤ d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hd_hi : ∀ k : Fin 2, d k ≤ 100 := fun k ↦ by fin_cases k <;> norm_num [d]
  have h_bnds : ∀ i : Fin 2, 1 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 100 :=
    diagonal_eigenvalue_bounds hH hd_lo hd_hi
  obtain ⟨i1, hi1⟩ := diagonal_eigenvalue_mem hH 0
  obtain ⟨i100, hi100⟩ := diagonal_eigenvalue_mem hH 1
  refine ⟨2, by norm_num, 1, 100, zero_lt_one, by norm_num, H, hH,
    fun i ↦ (h_bnds i).1, fun i ↦ (h_bnds i).2,
    ⟨i1, by simpa [d] using hi1⟩, ⟨i100, by simpa [d] using hi100⟩, ?_⟩
  intro α hα0 hα1 η τ ρ
  have hη : η = 10 := by
    dsimp [η]; rw [one_mul, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτ : τ = 10 := by dsimp [τ]; rw [hη]; norm_num
  have hρ : ρ = 1 / 20 := by
    dsimp [ρ]; rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  let u₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] ![0, 1]
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := agmODEMatrix H η τ α
  let u : ℝ → (Fin 2 ⊕ Fin 2 → ℝ) := fun t ↦ NormedSpace.exp (t • A) *ᵥ u₀
  have h_sol := exp_ode_solution A u₀ 0
  have hu0 : u 0 = u₀ := by simp [u]
  have hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - 0)) t := by simpa [u] using h_sol.2
  have h_gt : -ρ * ‖WithLp.toLp (2 : ENNReal) (u₀ - 0)‖ ^ 2 <
      ⟪WithLp.toLp (2 : ENNReal) (u₀ - 0), WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - 0))⟫_ℝ := by
    have hnorm : ‖WithLp.toLp (2 : ENNReal) (u₀ - 0)‖ ^ 2 = 2 := by
      simp only [sub_zero, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Fintype.sum_sum_type, Fin.sum_univ_two, u₀, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h_inner : ⟪WithLp.toLp (2 : ENNReal) (u₀ - 0),
        WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - 0))⟫_ℝ = 98 / 10 - (99 / 100) * α := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, sub_zero, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.mulVec, u₀, A, agmODEMatrix_apply_inl_inl, agmODEMatrix_apply_inl_inr,
        agmODEMatrix_apply_inr_inl, agmODEMatrix_apply_inr_inr, H, d, hη, hτ, Sum.elim_inl,
        Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.one_apply, smul_eq_mul, Fin.isValue]
      norm_num
      ring
    rw [hnorm, h_inner, hρ]
    linarith
  obtain ⟨t, ht_pos, h_lt⟩ := exists_pos_norm_sub_gt_exp_of_inner_gt A u u₀ 0 ρ hu0 hu h_gt
  refine ⟨u, 0, t, ht_pos, hu, ?_⟩
  simpa only [hu0, sub_zero] using h_lt

/-- **Unit-prefactor counterexample to Theorem 5 (line 1317)**:
for `n = 2`, `μ = 1`, `L = 4`, `H = diagonal ![1, 4]`, `β = (√L - √μ)/(√L + √μ) = 1 / 3`,
`γ = 4 / (√L + √μ)^2 = 4 / 9`, and `ρ = √μ / (√L + √μ) = 1 / 3`, there exist a solution `u` to
`u' = heavyBallODEMatrix H β γ *ᵥ (u - u*)` and `t > 0` with
`exp (-t * ρ) * ‖u 0 - u*‖ < ‖u t - u*‖`. -/
theorem erratum_thm4_unit_prefactor_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (μ L : ℝ) (_ : 0 < μ) (_ : μ < L)
      (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i, μ ≤ hH.eigenvalues i) ∧ (∀ i, hH.eigenvalues i ≤ L) ∧
      (∃ i, hH.eigenvalues i = μ) ∧ (∃ j, hH.eigenvalues j = L) ∧
      let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
      let γ : ℝ := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2
      let ρ : ℝ := Real.sqrt μ / (Real.sqrt L + Real.sqrt μ)
      ∃ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ) (t : ℝ),
        0 < t ∧
        (∀ s : ℝ, HasDerivAt u (heavyBallODEMatrix H β γ *ᵥ (u s - uStar)) s) ∧
        Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ <
          ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ := by
  let d : Fin 2 → ℝ := ![1, 4]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hH : H.IsHermitian := hermitian_diagonal d
  have hd_lo : ∀ k : Fin 2, (1 : ℝ) ≤ d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hd_hi : ∀ k : Fin 2, d k ≤ 4 := fun k ↦ by fin_cases k <;> norm_num [d]
  have h_bnds : ∀ i : Fin 2, 1 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 4 :=
    diagonal_eigenvalue_bounds hH hd_lo hd_hi
  obtain ⟨i1, hi1⟩ := diagonal_eigenvalue_mem hH 0
  obtain ⟨i4, hi4⟩ := diagonal_eigenvalue_mem hH 1
  refine ⟨2, by norm_num, 1, 4, zero_lt_one, by norm_num, H, hH,
    fun i ↦ (h_bnds i).1, fun i ↦ (h_bnds i).2,
    ⟨i1, by simpa [d] using hi1⟩, ⟨i4, by simpa [d] using hi4⟩, ?_⟩
  intro β γ ρ
  have h4sqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ : β = 1 / 3 := by dsimp [β]; rw [h4sqrt, Real.sqrt_one]; norm_num
  have hγ : γ = 4 / 9 := by dsimp [γ]; rw [h4sqrt, Real.sqrt_one]; norm_num
  have hρ : ρ = 1 / 3 := by dsimp [ρ]; rw [h4sqrt, Real.sqrt_one]; norm_num
  let u₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 0]
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := heavyBallODEMatrix H β γ
  let u : ℝ → (Fin 2 ⊕ Fin 2 → ℝ) := fun t ↦ NormedSpace.exp (t • A) *ᵥ u₀
  have h_sol := exp_ode_solution A u₀ 0
  have hu0 : u 0 = u₀ := by simp [u]
  have hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - 0)) t := by simpa [u] using h_sol.2
  have h_gt : -ρ * ‖WithLp.toLp (2 : ENNReal) (u₀ - 0)‖ ^ 2 <
      ⟪WithLp.toLp (2 : ENNReal) (u₀ - 0), WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - 0))⟫_ℝ := by
    have hnorm : ‖WithLp.toLp (2 : ENNReal) (u₀ - 0)‖ ^ 2 = 1 := by
      simp only [sub_zero, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Fintype.sum_sum_type, Fin.sum_univ_two, u₀, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h_inner : ⟪WithLp.toLp (2 : ENNReal) (u₀ - 0),
        WithLp.toLp (2 : ENNReal) (A *ᵥ (u₀ - 0))⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, sub_zero, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.mulVec, u₀, A, heavyBallODEMatrix_apply_inl_inl, heavyBallODEMatrix_apply_inl_inr,
        heavyBallODEMatrix_apply_inr_inl, heavyBallODEMatrix_apply_inr_inr, H, d, hβ, hγ,
        Sum.elim_inl, Sum.elim_inr]
      norm_num
    rw [hnorm, h_inner, hρ]
    norm_num
  obtain ⟨t, ht_pos, h_lt⟩ := exists_pos_norm_sub_gt_exp_of_inner_gt A u u₀ 0 ρ hu0 hu h_gt
  refine ⟨u, 0, t, ht_pos, hu, ?_⟩
  simpa only [hu0, sub_zero] using h_lt

end Theorem1234Errata

/-! ### 3. Table 1, Appendix A, and Section 6 Discrete-Time Counterexamples -/

section DiscreteTimeErrata

/-- **Counterexample to Table 1 (`tab:nes`, line 298)**:
reading line 298 literally as `xHat^0 = (1 - θ) * xHat^0 + θ * z^1` forces `xHat^0 = z^1`
(since `θ ≠ 0`), which fails for `f(x) = (1 / 2) * x^2`, `μ = 1, L = 4`, `xHat^0 = 1, z^0 = 1`.
-/
theorem erratum_table1_xHat_typo :
    let μ : ℝ := 1
    let L : ℝ := 4
    let θ : ℝ := 1 - nesterovBeta μ L
    let γ : ℝ := 1 / L
    let s₀ : ℝ × ℝ := (1, 1)
    let y₀ : ℝ := auslenderTeboulleY id γ θ s₀ 0
    let z₁ : ℝ := auslenderTeboulleZ id γ θ s₀ 1
    auslenderTeboulleXHat id γ θ s₀ 0 ≠ (1 - θ) * auslenderTeboulleXHat id γ θ s₀ 0 + θ * z₁ ∧
      y₀ = 1 ∧ z₁ = 5 / 8 := by
  intro μ L θ γ s₀ y₀ z₁
  have h4sqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθ : θ = 2 / 3 := by
    dsimp [θ]; rw [nesterovBeta_def, h4sqrt, Real.sqrt_one]; norm_num
  have hy₀ : y₀ = 1 := by
    dsimp [y₀]; rw [auslenderTeboulleY_def, auslenderTeboulleXHat_zero, auslenderTeboulleZ_zero, hθ]
    dsimp [s₀]; norm_num
  have hy₀' : auslenderTeboulleY id γ θ s₀ 0 = 1 := hy₀
  have hz₁ : z₁ = 5 / 8 := by
    dsimp [z₁]
    rw [auslenderTeboulleZ_succ, auslenderTeboulleZ_zero, hy₀', hθ]
    dsimp [s₀, γ, L]; norm_num
  refine ⟨?_, hy₀, hz₁⟩
  rw [auslenderTeboulleXHat_zero, hz₁, hθ]
  dsimp [s₀]; norm_num

/-- **Counterexample to Table 1 (`tab:nes`, line 314)**:
using the literal Table 1 formula `η_Table1 = γ_AT / θ_AT` (inverted relative to Appendix A line
1017 `1 / η_Lan = γ_AT / θ_AT`) for `μ = 1, L = 4`, `f(x) = (1 / 2) * x^2`, `sAT₀ = (0, 1)` yields
`xLan₁ = 3 / 4 - (8 / 3) * (2 / 3) = -37 / 36`, disagreeing with both
`auslenderTeboulleZ ... 1 = 3 / 4` and `auslenderTeboulleZ ... 2 = 1 / 2`. -/
theorem erratum_table1_lan_eta_mismatch :
    let μ : ℝ := 1
    let L : ℝ := 4
    let θ : ℝ := 1 - nesterovBeta μ L
    let γ : ℝ := 1 / L
    let ηTable1 : ℝ := γ / θ
    let τLan : ℝ := (1 - θ) / θ
    let αLan : ℝ := 1 - θ
    let sAT₀ : ℝ × ℝ := (0, 1)
    let y₀ : ℝ := auslenderTeboulleY id γ θ sAT₀ 0
    let z₁ : ℝ := auslenderTeboulleZ id γ θ sAT₀ 1
    let z₂ : ℝ := auslenderTeboulleZ id γ θ sAT₀ 2
    let xLan₁ : ℝ := lanX id ηTable1 τLan αLan (1, z₁, y₀) 0 -
      (1 / ηTable1) * id y₀
    ηTable1 ≠ θ / γ ∧ xLan₁ ≠ z₁ ∧ xLan₁ ≠ z₂ := by
  intro μ L θ γ ηTable1 τLan αLan sAT₀ y₀ z₁ z₂ xLan₁
  have h4sqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθ : θ = 2 / 3 := by
    dsimp [θ]; rw [nesterovBeta_def, h4sqrt, Real.sqrt_one]; norm_num
  have hη : ηTable1 = 3 / 8 := by dsimp [ηTable1, γ, L]; rw [hθ]; norm_num
  have hη_app : θ / γ = 8 / 3 := by dsimp [γ, L]; rw [hθ]; norm_num
  have hy₀ : y₀ = 2 / 3 := by
    dsimp [y₀]; rw [auslenderTeboulleY_def, auslenderTeboulleXHat_zero, auslenderTeboulleZ_zero, hθ]
    dsimp [sAT₀]; norm_num
  have hy₀' : auslenderTeboulleY id γ θ sAT₀ 0 = 2 / 3 := hy₀
  have hz₁ : z₁ = 3 / 4 := by
    dsimp [z₁]
    rw [auslenderTeboulleZ_succ, auslenderTeboulleZ_zero, hy₀', hθ]
    dsimp [sAT₀, γ, L]; norm_num
  have hz₁' : auslenderTeboulleZ id γ θ sAT₀ 1 = 3 / 4 := hz₁
  have hxHat₁ : auslenderTeboulleXHat id γ θ sAT₀ 1 = 1 / 2 := by
    rw [auslenderTeboulleXHat_succ, auslenderTeboulleXHat_zero, hz₁', hθ]
    dsimp [sAT₀]; norm_num
  have hy₁ : auslenderTeboulleY id γ θ sAT₀ 1 = 2 / 3 := by
    rw [auslenderTeboulleY_def, hxHat₁, hz₁', hθ]
    simp only [smul_eq_mul]; norm_num
  have hz₂ : z₂ = 1 / 2 := by
    dsimp [z₂]
    rw [auslenderTeboulleZ_succ, hz₁', hy₁, hθ]
    dsimp [γ, L]; norm_num
  have hxLan : xLan₁ = -37 / 36 := by
    dsimp [xLan₁]; rw [lanX_zero, hz₁, hy₀, hη]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hη, hη_app]; norm_num
  · rw [hxLan, hz₁]; norm_num
  · rw [hxLan, hz₂]; norm_num

/-- **Counterexample to Table 1 (line 312) & Appendix A (line 988) iterate alignment**:
for `μ = 1, L = 4`, `f(x) = (1 / 2) * x^2`, `θ = 2 / 3`, `γ = 1 / 4`, `η = θ / γ = 8 / 3`, and
initial state `(xHat₀, z₀) = (1, 1)`, no Lan initialization `(xNeg1, x₀, xBar₀)` can satisfy
`lanX k = auslenderTeboulleZ k` and `lanXBar k = auslenderTeboulleY k` simultaneously for
`k = 0, 1`: the exact match proved in `auslenderTeboulle_eq_bregmanAGM` is
`lanX k = auslenderTeboulleZ (k + 1)`. -/
theorem erratum_table1_appA_lan_at_index_shift :
    let μ : ℝ := 1
    let L : ℝ := 4
    let θ : ℝ := 1 - nesterovBeta μ L
    let γ : ℝ := 1 / L
    let η : ℝ := θ / γ
    let τ : ℝ := (1 - θ) / θ
    let α : ℝ := 1 - θ
    let sAT₀ : ℝ × ℝ := (1, 1)
    ¬ ∃ sLan₀ : ℝ × ℝ × ℝ,
        (∀ k : ℕ, k ≤ 1 →
          lanX id η τ α sLan₀ k = auslenderTeboulleZ id γ θ sAT₀ k ∧
          lanXBar id η τ α sLan₀ k = auslenderTeboulleY id γ θ sAT₀ k) := by
  intro μ L θ γ η τ α sAT₀ ⟨sLan₀, hmatch⟩
  have h4sqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθ : θ = 2 / 3 := by
    dsimp [θ]; rw [nesterovBeta_def, h4sqrt, Real.sqrt_one]; norm_num
  have hη : η = 8 / 3 := by dsimp [η, γ, L]; rw [hθ]; norm_num
  have hy₀ : auslenderTeboulleY id γ θ sAT₀ 0 = 1 := by
    rw [auslenderTeboulleY_def, auslenderTeboulleXHat_zero, auslenderTeboulleZ_zero, hθ]
    dsimp [sAT₀]; norm_num
  have hz₁ : auslenderTeboulleZ id γ θ sAT₀ 1 = 5 / 8 := by
    rw [auslenderTeboulleZ_succ, auslenderTeboulleZ_zero, hy₀, hθ]; dsimp [γ, L, sAT₀]; norm_num
  have hxHat₁ : auslenderTeboulleXHat id γ θ sAT₀ 1 = 3 / 4 := by
    rw [auslenderTeboulleXHat_succ, auslenderTeboulleXHat_zero, hz₁, hθ]; dsimp [sAT₀]; norm_num
  have hy₁ : auslenderTeboulleY id γ θ sAT₀ 1 = 2 / 3 := by
    rw [auslenderTeboulleY_def, hxHat₁, hz₁, hθ]; norm_num
  have h0 := (hmatch 0 (by omega)).1
  have h1 := hmatch 1 (by omega)
  have hx1_eq := lanX_succ id η τ α sLan₀ 0
  rw [h0, h1.1, h1.2, auslenderTeboulleZ_zero, hz₁, hy₁, hη] at hx1_eq
  dsimp [sAT₀] at hx1_eq
  norm_num at hx1_eq

/-- **Counterexample to Section 6 rate claim (`curved_geom2019.tex`, lines 538–549) at
`μ = L = 1`**: for `f(x) = (1 / 2) * x ^ 2` (`1`-strongly convex and `1`-smooth, unique minimizer
`x* = 0`), `1 - √(μ / L) = 0`, yet `bregmanAGMStep` with line 543 parameters
`η = bregmanAGMEta 1 1 = 1`, `τ = bregmanAGMTau 1 1 = 1`, `α = bregmanAGMAlpha 1 1 = 1 / 2`
starting at `(1, 1)` gives `x_1 = 1 / 4 ≠ 0` and `y_1 = 3 / 4 ≠ 0` (and `(x_k, y_k) ≠ (0, 0)` for
every `k : ℕ`). Similarly for line 548 (`proxPointEta`, `proxPointTau`, `proxPointAlpha`),
`x_1 = 1 / 2 ≠ 0`. -/
theorem erratum_sec6_bregman_agm_rate_unit_cond :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let μ : ℝ := 1
    let L : ℝ := 1
    StrongConvexOn Set.univ μ f ∧
    TauCeti.IsSmoothWrt Set.univ norm L f ∧
    1 - Real.sqrt (μ / L) = 0 ∧
    (∀ k : ℕ,
      (bregmanAGMX id (bregmanAGMEta μ L) (bregmanAGMTau μ L) (bregmanAGMAlpha μ L)
          ((1 : ℝ), (1 : ℝ)) k,
       bregmanAGMY id (bregmanAGMEta μ L) (bregmanAGMTau μ L) (bregmanAGMAlpha μ L)
          ((1 : ℝ), (1 : ℝ)) k) ≠
        ((0 : ℝ), (0 : ℝ))) ∧
    bregmanAGMX id (bregmanAGMEta μ L) (bregmanAGMTau μ L) (bregmanAGMAlpha μ L)
        ((1 : ℝ), (1 : ℝ)) 1 = 1 / 4 ∧
    bregmanAGMX id (proxPointEta μ L) (proxPointTau μ L) proxPointAlpha
        ((1 : ℝ), (1 : ℝ)) 1 = 1 / 2 := by
  intro f μ L
  have hf_norm : f = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := funext fun z ↦ by
    simp [f, Real.norm_eq_abs, sq_abs]
  have hsc : StrongConvexOn Set.univ 1 f := by
    rw [hf_norm]
    exact Optimization.strongConvexOn_half_norm_sq (H := ℝ) convex_univ
  have hsm : TauCeti.IsSmoothWrt Set.univ norm 1 f := by
    rw [TauCeti.isSmoothWrt_iff]
    refine ⟨fun x _ ↦ by dsimp [f]; fun_prop, fun x _ y _ ↦ ?_⟩
    rw [hf_norm, bregmanDivergence_half_norm_sq]
  have hη : bregmanAGMEta 1 1 = 1 := by change Real.sqrt (1 * 1) = 1; norm_num
  have hτ : bregmanAGMTau 1 1 = 1 := by change 1 / bregmanAGMEta 1 1 = 1; rw [hη]; norm_num
  have hα : bregmanAGMAlpha 1 1 = 1 / 2 := by
    change bregmanAGMTau 1 1 / (1 + bregmanAGMTau 1 1) = 1 / 2; rw [hτ]; norm_num
  have hpη : proxPointEta 1 1 = 1 := by change Real.sqrt (1 * 1) = 1; norm_num
  have hpτ : proxPointTau 1 1 = 1 := by change 1 / proxPointEta 1 1 = 1; rw [hpη]; norm_num
  have hpα : proxPointAlpha = 1 := rfl
  have h_inv : ∀ x y : ℝ,
      bregmanAGMStep id 1 1 (1 / 2) (x, y) = (0, 0) → (x, y) = (0, 0) := by
    intro x y hxy
    rw [bregmanAGMStep_def] at hxy
    simp only [id_eq, smul_eq_mul, Prod.mk.injEq] at hxy
    ext <;> linarith [hxy.1, hxy.2]
  have h_ne : ∀ k : ℕ, bregmanAGMIter id 1 1 (1 / 2) ((1 : ℝ), (1 : ℝ)) k ≠ (0, 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [bregmanAGMIter_succ]
      intro h0
      exact ih (h_inv _ _ h0)
  refine ⟨hsc, hsm, by simp [μ, L], fun k ↦ ?_, ?_, ?_⟩
  · rw [hη, hτ, hα, bregmanAGMX_def, bregmanAGMY_def]
    exact h_ne k
  · rw [hη, hτ, hα, bregmanAGMX_succ, bregmanAGMX_zero, bregmanAGMG_succ, bregmanAGMY_succ,
      bregmanAGMX_zero, bregmanAGMG_def, bregmanAGMY_zero]
    simp only [id_eq, smul_eq_mul]
    norm_num
  · rw [hpη, hpτ, hpα, bregmanAGMX_succ, bregmanAGMX_zero, bregmanAGMG_succ,
      bregmanAGMY_succ, bregmanAGMX_zero, bregmanAGMG_def, bregmanAGMY_zero]
    simp only [id_eq, smul_eq_mul]
    norm_num

private lemma matrix_fin_two_det_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    (M ^ k).det = M.det ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.det_mul, ih, pow_succ]

/-- **Asymptotic counterexample to Section 6 rate claim (`curved_geom2019.tex`, line 543) for strict
`μ = 1 < L = 4`**: on `f(x) = (1 / 2) * x^2` (which is `1`-strongly convex and `4`-smooth), the
step matrix `M` of `bregmanAGMStep` at `η = √(μ L) = 2, τ = L / η = 2, α = τ / (1 + τ) = 2 / 3`
has determinant `5 / 9 > 1 / 4 = (1 - √(μ / L)) ^ 2`. Hence no geometric rate `(1 - √(μ / L)) ^ k`
can bound the iterates `(x_k, y_k)` for all `k` and unit initial data `(x₀, y₀)`. -/
theorem erratum_sec6_bregman_agm_rate_asymptotic :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let μ : ℝ := 1
    let L : ℝ := 4
    StrongConvexOn Set.univ μ f ∧
    TauCeti.IsSmoothWrt Set.univ norm L f ∧
    ∀ C : ℝ, ∃ (k : ℕ) (x₀ y₀ : ℝ),
      |x₀| ≤ 1 ∧ |y₀| ≤ 1 ∧
      C * (1 - Real.sqrt (μ / L)) ^ k <
        max
          |bregmanAGMX id (bregmanAGMEta μ L) (bregmanAGMTau μ L) (bregmanAGMAlpha μ L)
            (x₀, y₀) k|
          |bregmanAGMY id (bregmanAGMEta μ L) (bregmanAGMTau μ L) (bregmanAGMAlpha μ L)
            (x₀, y₀) k| := by
  intro f μ L
  have hf_norm : f = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := funext fun z ↦ by
    simp [f, Real.norm_eq_abs, sq_abs]
  have hsc : StrongConvexOn Set.univ 1 f := by
    rw [hf_norm]
    exact Optimization.strongConvexOn_half_norm_sq (H := ℝ) convex_univ
  have hsm : TauCeti.IsSmoothWrt Set.univ norm 4 f := by
    rw [TauCeti.isSmoothWrt_iff]
    refine ⟨fun x _ ↦ by dsimp [f]; fun_prop, fun x _ y _ ↦ ?_⟩
    rw [hf_norm, bregmanDivergence_half_norm_sq]
    linarith [sq_nonneg ‖y - x‖]
  have h4sqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : bregmanAGMEta 1 4 = 2 := by
    change Real.sqrt (1 * 4) = 2; rw [one_mul, h4sqrt]
  have hτ : bregmanAGMTau 1 4 = 2 := by
    change 4 / bregmanAGMEta 1 4 = 2; rw [hη]; norm_num
  have hα : bregmanAGMAlpha 1 4 = 2 / 3 := by
    change bregmanAGMTau 1 4 / (1 + bregmanAGMTau 1 4) = 2 / 3; rw [hτ]; norm_num
  have hrate : 1 - Real.sqrt (μ / L) = 1 / 2 := by
    dsimp [μ, L]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5 / 6, -5 / 18], ![1 / 3, 5 / 9]]
  have hstep_eq : ∀ x y : ℝ,
      bregmanAGMStep id 2 2 (2 / 3) (x, y) =
        ((M *ᵥ ![x, y]) 0, (M *ᵥ ![x, y]) 1) := by
    intro x y
    rw [bregmanAGMStep_def]
    simp only [id_eq, smul_eq_mul, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
    constructor <;> ring
  have hiter_eq : ∀ (x₀ y₀ : ℝ) (k : ℕ),
      bregmanAGMX id 2 2 (2 / 3) (x₀, y₀) k = ((M ^ k) *ᵥ ![x₀, y₀]) 0 ∧
      bregmanAGMY id 2 2 (2 / 3) (x₀, y₀) k = ((M ^ k) *ᵥ ![x₀, y₀]) 1 := by
    intro x₀ y₀ k
    induction k with
    | zero => simp [bregmanAGMX_zero, bregmanAGMY_zero]
    | succ k ih =>
      have hk_vec : ![(bregmanAGMX id 2 2 (2 / 3) (x₀, y₀) k),
          (bregmanAGMY id 2 2 (2 / 3) (x₀, y₀) k)] = (M ^ k) *ᵥ ![x₀, y₀] := by
        ext i; fin_cases i <;> [exact ih.1; exact ih.2]
      have h_next : bregmanAGMIter id 2 2 (2 / 3) (x₀, y₀) (k + 1) =
          bregmanAGMStep id 2 2 (2 / 3)
            (bregmanAGMX id 2 2 (2 / 3) (x₀, y₀) k, bregmanAGMY id 2 2 (2 / 3) (x₀, y₀) k) := by
        rw [bregmanAGMIter_succ]; rfl
      rw [bregmanAGMX_def, bregmanAGMY_def, h_next, hstep_eq, hk_vec, Matrix.mulVec_mulVec,
        pow_succ']
      exact ⟨rfl, rfl⟩
  have hdetM : M.det = 5 / 9 := by
    rw [Matrix.det_fin_two]
    simp [M]; norm_num
  refine ⟨hsc, hsm, fun C ↦ ?_⟩
  rw [hη, hτ, hα, hrate]
  set B : ℝ := max C 0
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * B ^ 2 + 1) (by norm_num : (1 : ℝ) < 20 / 9)
  have hpow_gt : 2 * B ^ 2 * (1 / 2 : ℝ) ^ (2 * k) < (5 / 9 : ℝ) ^ k := by
    have h20 : (20 / 9 : ℝ) ^ k = (5 / 9 : ℝ) ^ k / (1 / 2 : ℝ) ^ (2 * k) := by
      rw [show (2 * k : ℕ) = 2 * k from rfl, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
        ← div_pow]
      norm_num
    have hpos_half : 0 < (1 / 2 : ℝ) ^ (2 * k) := by positivity
    rw [h20, lt_div_iff₀ hpos_half] at hk
    nlinarith [hpos_half]
  let Mk := M ^ k
  have hMk_det : Mk.det = (5 / 9 : ℝ) ^ k := by
    dsimp [Mk]; rw [matrix_fin_two_det_pow, hdetM]
  have h_max_entry : ∃ i j : Fin 2, B * (1 / 2 : ℝ) ^ k < |Mk i j| := by
    by_contra h_all
    push Not at h_all
    have hdet_le : Mk.det ≤ 2 * (B * (1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [Matrix.det_fin_two]
      have h00 := h_all 0 0; have h11 := h_all 1 1
      have h01 := h_all 0 1; have h10 := h_all 1 0
      have h1 : Mk 0 0 * Mk 1 1 ≤ |Mk 0 0 * Mk 1 1| := le_abs_self _
      have h2 : -(Mk 0 1 * Mk 1 0) ≤ |Mk 0 1 * Mk 1 0| := neg_le_abs _
      rw [abs_mul] at h1 h2
      have hB_nn : 0 ≤ B * (1 / 2 : ℝ) ^ k := by positivity
      have ha : |Mk 0 0| * |Mk 1 1| ≤ (B * (1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [sq]; exact mul_le_mul h00 h11 (abs_nonneg _) hB_nn
      have hb : |Mk 0 1| * |Mk 1 0| ≤ (B * (1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [sq]; exact mul_le_mul h01 h10 (abs_nonneg _) hB_nn
      linarith
    rw [hMk_det, mul_pow, ← pow_mul, mul_comm k 2] at hdet_le
    linarith
  obtain ⟨i, j, hij⟩ := h_max_entry
  let x₀ : ℝ := if j = 0 then 1 else 0
  let y₀ : ℝ := if j = 0 then 0 else 1
  have hx₀_le : |x₀| ≤ 1 := by fin_cases j <;> norm_num [x₀]
  have hy₀_le : |y₀| ≤ 1 := by fin_cases j <;> norm_num [y₀]
  have hvec : ![x₀, y₀] = Pi.single j 1 := by
    ext r; fin_cases j <;> fin_cases r <;> simp [x₀, y₀]
  have hval : (Mk *ᵥ ![x₀, y₀]) i = Mk i j := by
    rw [hvec, Matrix.mulVec_single]
    simp only [Matrix.col_apply, MulOpposite.op_one, one_smul]
  have hC_le : C * (1 / 2 : ℝ) ^ k ≤ B * (1 / 2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨k, x₀, y₀, hx₀_le, hy₀_le, ?_⟩
  have hit := hiter_eq x₀ y₀ k
  rw [hit.1, hit.2]
  change C * (1 / 2 : ℝ) ^ k < max |(Mk *ᵥ ![x₀, y₀]) 0| |(Mk *ᵥ ![x₀, y₀]) 1|
  have hi_le : |(Mk *ᵥ ![x₀, y₀]) i| ≤
      max |(Mk *ᵥ ![x₀, y₀]) 0| |(Mk *ᵥ ![x₀, y₀]) 1| := by
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [hval] at hi_le
  exact lt_of_le_of_lt hC_le (lt_of_lt_of_le hij hi_le)

end DiscreteTimeErrata

end Papers.arxiv_1812_04634

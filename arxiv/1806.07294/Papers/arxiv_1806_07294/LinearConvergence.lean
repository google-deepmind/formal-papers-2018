module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v1),
   https://arxiv.org/abs/1806.07294v1 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.MasterLyapunov

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Convergence of Sparse and Dense VR-TOS

Formalizes Theorem 3 (`index.tex:629–639, 1669–1727`) of
Pedregosa–Fatras–Casotto (`arXiv:1806.07294v1`), building on `stepExpect_lyapunov_inequality` in
`MasterLyapunov.lean`.

## Main declarations

* `linear_convergence_at_step`: geometric convergence in expectation at canonical step size
  `γ = 1 / (3 * Lf)` (Theorem 3) with repaired constant
  `(dMax / c) * V_0 = dMax * (‖y_0 - yStar‖² + c⁻¹ * H_0)`.
* `linear_convergence`: general-step-size (`0 < γ ≤ 1 / (3 * Lf)`) extension via effective
  smoothness `Leff = 1 / (3 * γ)`.
* `linear_convergence_dense`: specialization to Dense VR-TOS (Algorithm 1, `dMax = 1`, `D = 1`).

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v1`):
Theorem 3 (`index.tex:629–639` and `1669–1727`). See
`LinearConvergenceExamples.lean` for `exists_counterexample_linear_convergence_printed_D0` and
`exists_nontrivial_linear_convergence_witness`.

## Formalization notes

* **Missing `c⁻¹` factor in `D_0` (Theorem 3, `index.tex:635, 1703, 1722`)**:
  Line 1703 omits `c⁻¹` when passing from `c ‖y_{t+1} - y⋆‖² ≤ V_{t+1}` to
  `‖y_{t+1} - y⋆‖² ≤ V_{t+1}`, giving `D_0 = d_max * V_0` instead of
  `(d_max / c) * V_0 = d_max * (‖y_0 - y⋆‖² + c⁻¹ * H_0)`.
* **Norm index in linear-convergence proof (`index.tex:1709–1717`)**: Line 1709 writes
  `‖z_{t+1} - x⋆‖_D² ≤ ‖y_{t+1} - y⋆‖_D²` using the uninverted `D`-norm; the conclusion
  `‖z_{t+1} - x⋆‖² ≤ d_max ‖y_{t+1} - y⋆‖²` remains valid via `D⁻¹`-nonexpansiveness
  (`d_max⁻¹ ‖u‖² ≤ ‖u‖_{D⁻¹}² ≤ ‖u‖²`).
* **Support restriction on initial memory (`index.tex:354, 629–639, 1325, 1703, 2182`)**:
  Algorithm 2 and Theorem 3 state arbitrary `α_0 ∈ ℝ^{n×p}`, whereas the variance/Lyapunov proof
  requires `P_{T_j} α_{j,0} = α_{j,0}` (`hinit`, satisfied by `α_0 = 0` and unconditional in
  `linear_convergence_dense`). Off-support initial memory violates both the `y_{t+1}` and
  `z_{t+1}` bounds of Theorem 3, as verified by
  `exists_counterexample_linear_convergence_unrestricted_mem` in `LinearConvergenceExamples.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

section LinearConvergence

variable {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- **Linear convergence at canonical step size `γ = 1 / (3 * Lf)`
(Theorem 3, `index.tex:629–639, 1669–1727`).** For `μ = μψ + μω > 0`,
`L_h`-smooth `h`, uniform `q`-memorization (`q > 0`), and `yStar ∈ Fix(tosMap ...)`, both the
dual-space error `‖y_{t+1} - yStar‖^2` and primal error `‖z_{t+1} - xStar‖^2` contract geometrically
at rate `1 - min (q / (4 * n)) (1 / (3 * dMax ^ 3 * δ ^ 2 * κ))` with initial constant
`(dMax / c) * V_0 = dMax * (‖y_0 - yStar‖^2 + c⁻¹ * H_0)`. -/
theorem linear_convergence_at_step {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (hq : 0 < q)
    (blockOf : ι → β) (T : Fin n → Finset β) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → EReal)
    (hReal : EuclideanSpace ℝ ι → ℝ) (dh : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hg_sep : IsBlockSeparableSubdiff blockOf g)
    {μψ μω Lψ Lω Lh : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω) (hμ_pos : 0 < μψ + μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hh_conv : ConvexOn ℝ Set.univ hReal) (hh_smooth : TauCeti.HasLipschitzGrad Lh hReal dh)
    {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) (1 / (3 * (Lψ + maxReweight T * Lω)))
      (smoothGrad dψ dω) g (fun x ↦ (hReal x : EReal)) yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (hinit : ∀ j : Fin n, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) :
    let D := reweightMatrix blockOf T
    let Lf := Lψ + maxReweight T * Lω
    let μ := μψ + μω
    let γ := 1 / (3 * Lf)
    let dMax := maxReweight T
    let δ := 1 + Lh / (3 * Lf)
    let κ := Lf / μ
    let ρ := min (q / (4 * (n : ℝ))) (1 / (3 * dMax ^ 3 * δ ^ 2 * κ))
    let c := q / (2 * γ * (1 - γ * μ) * (n : ℝ))
    let h : EuclideanSpace ℝ ι → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx D⁻¹ γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    ∀ t : ℕ,
      0 < ρ ∧ ρ < 1 ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2) ≤
        (1 - ρ) ^ (t + 1) * (V0 / c) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 -
          xStar‖ ^ 2) ≤
        (1 - ρ) ^ (t + 1) * ((dMax / c) * V0) := by
  intro D Lf μ γ dMax δ κ ρ c h xStar m0 V0 t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hqn : q ≤ (n : ℝ) := q_le_n n law
  have hdMax_ge : 1 ≤ dMax := one_le_maxReweight hcov.2
  have hdMax_pos : 0 < dMax := zero_lt_one.trans_le hdMax_ge
  have hμ_le_Lf : μ ≤ Lf := by
    obtain ⟨c₀⟩ := ‹Nonempty ι›
    have hnt : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨EuclideanSpace.single c₀ 1, 0, fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v c₀) heq; simp at h0⟩⟩
    linarith [(hψ_sc ⟨0, law.n_pos⟩).le_of_hasLipschitzGrad (hψ_smooth ⟨0, law.n_pos⟩),
      hω_sc.le_of_hasLipschitzGrad hω_smooth,
      le_mul_of_one_le_left hω_smooth.nonneg hdMax_ge]
  have hLf_pos : 0 < Lf := hμ_pos.trans_le hμ_le_Lf
  have hγ_pos : 0 < γ := div_pos zero_lt_one (by positivity)
  have hγμ_le : γ * μ ≤ 1 / 3 := by
    rw [show γ = 1 / (3 * Lf) from rfl, one_div_mul_eq_div, div_le_div_iff₀ (by positivity)
      (by norm_num : (0 : ℝ) < 3)]; linarith
  have h1γμ_ge : 2 / 3 ≤ 1 - γ * μ := by linarith
  have h1γμ_pos : 0 < 1 - γ * μ := (by norm_num : (0 : ℝ) < 2 / 3).trans_le h1γμ_ge
  have hc_pos : 0 < c := div_pos hq (by positivity)
  have hδ_pos : 1 ≤ δ := by
    have : 0 ≤ Lh / (3 * Lf) := div_nonneg hh_smooth.nonneg (by positivity)
    dsimp only [δ]; linarith
  have hκ_pos : 1 ≤ κ := (one_le_div hμ_pos).2 hμ_le_Lf
  have hρ_pos : 0 < ρ := lt_min (div_pos hq (by positivity)) (div_pos zero_lt_one (by positivity))
  have hρ_le_q : ρ ≤ q / (4 * (n : ℝ)) := min_le_left _ _
  have hρ_lt_one : ρ < 1 := hρ_le_q.trans_lt <|
    ((div_le_div_iff_of_pos_right (by positivity : 0 < 4 * (n : ℝ))).2 hqn).trans_lt
      (by rw [div_lt_one (by positivity)]; linarith)
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.2 hρ_lt_one.le
  have hh_reg : IsProperConvexLSC h := isProperConvexLSC_of_real_smooth hh_conv hh_smooth
  have hstep_dec (y : EuclideanSpace ℝ ι) (α : Fin n → EuclideanSpace ℝ ι)
      (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i) (m : Fin n → ℝ)
      (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i) (hm_nn : ∀ i : Fin n, 0 ≤ m i) :
      stepExpect law.prob (fun draw ↦
          lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
            (memLyapunovStep ψ ω (scaledProx D⁻¹ γ h y) xStar draw.2 m)) ≤
        (1 - ρ) * lyapunovVal c y yStar m := by
    have hly := stepExpect_lyapunov_inequality law blockOf T ψ ω dψ dω g h hcov hω_sep hg hh_reg
      hg_sep hμψ hμω hψ_sc hω_sc hψ_smooth hω_smooth hLf_pos hγ_pos (by norm_num : (0 : ℝ) < 2)
      zero_lt_one hc_pos.le (y := y) hyStar hα hm
    dsimp only at hly
    set z := scaledProx D⁻¹ γ h y
    have hD := posDef_reweightMatrix blockOf hcov.2
    have hinv_lip := norm_sub_le_one_add_mul_norm_variableMetricProx_sub hD hγ_pos hh_conv
      hh_smooth y yStar
    dsimp only at hinv_lip
    rw [← scaledProx_def, ← scaledProx_def] at hinv_lip
    have hσMax : hD.isHermitian.maxEigenvalue ≤ dMax :=
      maxEigenvalue_reweightMatrix_le blockOf hcov.2
    have hcoef_δ : 1 + γ * Lh * hD.isHermitian.maxEigenvalue ≤ dMax * δ := by
      have hγLh : 0 ≤ γ * Lh := mul_nonneg hγ_pos.le hh_smooth.nonneg
      have h1 : 1 + γ * Lh * hD.isHermitian.maxEigenvalue ≤ 1 + γ * Lh * dMax :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hσMax hγLh)
      have h2 : 1 + γ * Lh * dMax ≤ dMax * (1 + γ * Lh) := by
        nlinarith [hdMax_ge, hγLh]
      have hγL : γ * Lh = Lh / (3 * Lf) := by dsimp only [γ]; ring
      exact (h1.trans h2).trans_eq (by dsimp only [δ]; rw [hγL])
    have hy_sq : ‖y - yStar‖ ^ 2 ≤ (dMax * δ) ^ 2 * ‖z - xStar‖ ^ 2 := by
      have hle : ‖y - yStar‖ ≤ (dMax * δ) * ‖z - xStar‖ :=
        hinv_lip.trans (mul_le_mul_of_nonneg_right hcoef_δ (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [mul_pow] at hsq
    have hzx_bound :
        (γ * μ / dMax) * ‖z - xStar‖ ^ 2 ≥
          (1 / (3 * dMax ^ 3 * δ ^ 2 * κ)) * ‖y - yStar‖ ^ 2 := by
      have hdiv := mul_le_mul_of_nonneg_left hy_sq
        (div_nonneg zero_le_one (by positivity : 0 ≤ dMax ^ 2 * δ ^ 2))
      have hmul := mul_le_mul_of_nonneg_left
        (show 1 / (dMax ^ 2 * δ ^ 2) * ‖y - yStar‖ ^ 2 ≤ ‖z - xStar‖ ^ 2 by
          rwa [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < dMax ^ 2 * δ ^ 2),
            mul_comm, ← mul_pow])
        (div_nonneg (mul_nonneg hγ_pos.le hμ_pos.le) hdMax_pos.le)
      refine hmul.trans_eq' ?_
      dsimp only [γ, κ]
      field_simp [hLf_pos.ne', hdMax_pos.ne', (zero_lt_one.trans_le hδ_pos).ne',
        hμ_pos.ne']; ring
    have hbr1 : ρ - 1 / (3 * dMax ^ 3 * δ ^ 2 * κ) ≤ 0 := sub_nonpos.2 (min_le_right _ _)
    have hbr2 : ρ + (2 * Lf * c * γ ^ 2 / 1 * (1 + (2 : ℝ)⁻¹) - q / (n : ℝ)) ≤ 0 := by
      have hterm :
          2 * Lf * c * γ ^ 2 / 1 * (1 + (2 : ℝ)⁻¹) = (q / (2 * (n : ℝ))) / (1 - γ * μ) := by
        dsimp only [c, γ]; field_simp [hn_pos.ne', hLf_pos.ne', h1γμ_pos.ne']; ring
      have hle34 : (q / (2 * (n : ℝ))) / (1 - γ * μ) ≤ 3 * q / (4 * (n : ℝ)) := by
        rw [div_le_iff₀ h1γμ_pos]
        have h1 : 3 * q / (4 * (n : ℝ)) * (2 / 3) ≤ 3 * q / (4 * (n : ℝ)) * (1 - γ * μ) :=
          mul_le_mul_of_nonneg_left h1γμ_ge (by positivity)
        have h2 : 3 * q / (4 * (n : ℝ)) * (2 / 3) = q / (2 * (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith only [h1, h2]
      have hq4 : q / (4 * (n : ℝ)) + 3 * q / (4 * (n : ℝ)) = q / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      linarith only [hρ_le_q, hterm, hle34, hq4]
    have hbr3 : γ ^ 2 / 1 * (1 + (2 : ℝ)) - γ / Lf = 0 := by
      dsimp only [γ]; field_simp [hLf_pos.ne']; ring
    have hbr4 : -2 * (c * γ ^ 2 * 2 / 1) * μ - 2 * c * γ * ((Lf - μ) / Lf) + q / (n : ℝ) = 0 := by
      have h3Lfμ : 3 * Lf - μ ≠ 0 := by linarith only [hμ_le_Lf, hLf_pos]
      dsimp only [c, γ]; field_simp [hn_pos.ne', hLf_pos.ne', h3Lfμ]; ring
    have hterm1 : c * (ρ - 1 / (3 * dMax ^ 3 * δ ^ 2 * κ)) * ‖y - yStar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hbr1) (sq_nonneg _)
    have hterm2 :
        (ρ + (2 * Lf * c * γ ^ 2 / 1 * (1 + (2 : ℝ)⁻¹) - q / (n : ℝ))) * lyapunovH m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hbr2 (lyapunovH_nonneg hm_nn)
    have hterm5 : c * ((1 / (3 * dMax ^ 3 * δ ^ 2 * κ)) * ‖y - yStar‖ ^ 2) ≤
        c * ((γ * μ / dMax) * ‖z - xStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hzx_bound hc_pos.le
    rw [sub_self, mul_zero, zero_mul, add_zero] at hly
    have hly1 :
        stepExpect law.prob (fun draw ↦
            lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
              (memLyapunovStep ψ ω z xStar draw.2 m)) ≤
          lyapunovVal c y yStar m +
            (2 * Lf * c * γ ^ 2 / 1 * (1 + (2 : ℝ)⁻¹) - q / (n : ℝ)) * lyapunovH m -
            c * (γ * μ / dMax) * ‖z - xStar‖ ^ 2 := by
      change stepExpect law.prob (fun draw ↦
          lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
            (memLyapunovStep ψ ω z xStar draw.2 m)) ≤
        lyapunovVal c y yStar m +
          (2 * Lf * c * γ ^ 2 / 1 * (1 + (2 : ℝ)⁻¹) - q / (n : ℝ)) * lyapunovH m +
          c * (γ ^ 2 / 1 * (1 + (2 : ℝ)) - γ / Lf) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖auxSmoothCompGrad blockOf T dψ dω i z -
              auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
          (-2 * (c * γ ^ 2 * 2 / 1) * μ - 2 * c * γ * ((Lf - μ) / Lf) + q / (n : ℝ)) *
            bregmanDivergence (smoothObj ψ ω) z xStar -
          c * (γ * μ / dMax) * ‖z - xStar‖ ^ 2 at hly
      rw [hbr3, mul_zero, zero_mul, add_zero, hbr4, zero_mul, add_zero] at hly
      exact hly
    rw [lyapunovVal_def] at hly1 ⊢
    linarith only [hly1, hterm1, hterm2, hterm5]
  have hpath_le : ∀ k : ℕ,
      pathExpect law.prob k (fun ωPath ↦
        lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
          (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath)) ≤
      (1 - ρ) ^ k * V0 := by
    intro k; induction k with
    | zero =>
      rw [pow_zero, one_mul, pathExpect_zero, vrtosSparseIter_zero, memLyapunov_zero]
    | succ k ih =>
      rw [pathExpect_succ]
      have hmono : pathExpect law.prob k (fun ωPath ↦ stepExpect law.prob (fun s ↦
          lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init (k + 1)
            (Fin.snoc ωPath s)).1 yStar
            (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar (k + 1)
              (Fin.snoc ωPath s)))) ≤
          pathExpect law.prob k (fun ωPath ↦ (1 - ρ) *
            lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
              (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath)) := by
        refine pathExpect_mono law.prob_nonneg k fun ωPath ↦ ?_
        have hsnoc_iter : ∀ s, vrtosSparseIter blockOf T dψ dω g h γ init (k + 1)
            (Fin.snoc ωPath s) = vrtosSparseStep blockOf T dψ dω g h γ
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath) s := fun s ↦ by
          rw [vrtosSparseIter_succ]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hsnoc_mem : ∀ s, memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar (k + 1)
            (Fin.snoc ωPath s) = memLyapunovStep ψ ω (scaledProx D⁻¹ γ h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1) xStar s.2
              (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath) := fun s ↦ by
          rw [memLyapunov_succ]
          simp only [Fin.snoc_last, Fin.snoc_castSucc]; rfl
        have hψ_conv (j : Fin n) : ConvexOn ℝ Set.univ (ψ j) :=
          (hψ_sc j).convexOn fun r ↦ mul_nonneg (div_nonneg hμψ zero_le_two) (sq_nonneg r)
        have hω_conv : ConvexOn ℝ Set.univ ω :=
          hω_sc.convexOn fun r ↦ mul_nonneg (div_nonneg hμω zero_le_two) (sq_nonneg r)
        simp_rw [hsnoc_iter, hsnoc_mem]
        exact hstep_dec _ _
          (blockProj_vrtosSparseIter_mem_eq blockOf T dψ dω g h γ init hcov hinit k ωPath)
          _ (norm_vrtosSparseIter_mem_sub_sq_le blockOf T ψ ω dψ dω g h hLf_pos
            (by linarith [mul_nonneg (zero_le_one.trans hdMax_ge) hω_smooth.nonneg] : Lψ ≤ Lf)
            hψ_conv hψ_smooth hω_conv
            (fun w ↦ (hω_smooth.hasFDerivAt w).differentiableAt) init xStar k ωPath)
          (memLyapunov_nonneg blockOf T ψ ω dψ dω g h γ (Lf := Lf) init xStar hLf_pos.le
            (fun j ↦ convexOn_smoothComp j (hψ_conv j) hω_conv)
            (fun j w ↦ ((hasLipschitzGrad_smoothComp j (hψ_smooth j)
              hω_smooth).hasFDerivAt w).differentiableAt) k ωPath)
      have hpull : pathExpect law.prob k (fun ωPath ↦ (1 - ρ) *
          lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
            (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath)) =
          (1 - ρ) * pathExpect law.prob k (fun ωPath ↦
            lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
              (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath)) := by
        simp only [pathExpect_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull] at hmono
      exact hmono.trans
        ((mul_le_mul_of_nonneg_left ih h1ρ_nn).trans_eq (by rw [pow_succ', mul_assoc]))
  have hy_bound :
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2) ≤
      (1 - ρ) ^ (t + 1) * (V0 / c) := by
    have hpt (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2 ≤
          c⁻¹ * lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 yStar
            (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar (t + 1) ωPath) := by
      have hm_nn := lyapunovH_nonneg (memLyapunov_nonneg blockOf T ψ ω dψ dω g h γ (Lf := Lf) init
        xStar hLf_pos.le (fun j ↦ convexOn_smoothComp j
          ((hψ_sc j).convexOn fun r ↦ mul_nonneg (div_nonneg hμψ zero_le_two) (sq_nonneg r))
          (hω_sc.convexOn fun r ↦ mul_nonneg (div_nonneg hμω zero_le_two) (sq_nonneg r)))
        (fun j w ↦ ((hasLipschitzGrad_smoothComp j (hψ_smooth j)
          hω_smooth).hasFDerivAt w).differentiableAt) (t + 1) ωPath)
      rw [lyapunovVal_def]
      calc ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2
          = c⁻¹ * (c * ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 -
              yStar‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ c⁻¹ * (c * ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 -
              yStar‖ ^ 2 + lyapunovH (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar
              (t + 1) ωPath)) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm_nn)
              (inv_nonneg.2 hc_pos.le)
    have hpm := pathExpect_mono law.prob_nonneg (t + 1) hpt
    rw [show pathExpect law.prob (t + 1) (fun ωPath ↦ c⁻¹ * lyapunovVal c _ yStar _) =
        c⁻¹ * pathExpect law.prob (t + 1) (fun ωPath ↦ lyapunovVal c _ yStar _) by
      simp only [pathExpect_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hpm
    refine hpm.trans
      ((mul_le_mul_of_nonneg_left (hpath_le (t + 1)) (inv_nonneg.2 hc_pos.le)).trans_eq ?_)
    rw [div_eq_mul_inv]; ring
  have hz_bound :
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 -
          xStar‖ ^ 2) ≤
      (1 - ρ) ^ (t + 1) * ((dMax / c) * V0) := by
    have hpm := pathExpect_mono law.prob_nonneg (t + 1) fun ωPath ↦
      norm_scaledProx_sub_le_maxReweight blockOf hcov.2 hγ_pos hh_reg
        (vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 yStar
    rw [show pathExpect law.prob (t + 1) (fun ωPath ↦
        dMax * ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2) =
        dMax * pathExpect law.prob (t + 1) (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2) by
      simp only [pathExpect_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hpm
    refine hpm.trans ((mul_le_mul_of_nonneg_left hy_bound hdMax_pos.le).trans_eq ?_)
    ring
  exact ⟨hρ_pos, hρ_lt_one, hy_bound, hz_bound⟩

/-- **Linear convergence for arbitrary step size `0 < γ ≤ 1 / (3 * Lf)`
(Theorem 3, `index.tex:631`).** Follows by lifting the Lipschitz gradient
constant of `ψ_i` to `L_ψ + (1 / (3 * γ) - Lf)` so that the effective Lipschitz constant equals
`1 / (3 * γ)` while `m_0(1 / (3 * γ)) ≤ m_0(Lf)`. -/
theorem linear_convergence {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (hq : 0 < q)
    (blockOf : ι → β) (T : Fin n → Finset β) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → EReal)
    (hReal : EuclideanSpace ℝ ι → ℝ) (dh : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hg_sep : IsBlockSeparableSubdiff blockOf g)
    {μψ μω Lψ Lω Lh γ : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω) (hμ_pos : 0 < μψ + μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hh_conv : ConvexOn ℝ Set.univ hReal) (hh_smooth : TauCeti.HasLipschitzGrad Lh hReal dh)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * (Lψ + maxReweight T * Lω)))
    {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g
      (fun x ↦ (hReal x : EReal)) yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (hinit : ∀ j : Fin n, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) :
    let D := reweightMatrix blockOf T
    let Lf := Lψ + maxReweight T * Lω
    let Leff := 1 / (3 * γ)
    let μ := μψ + μω
    let dMax := maxReweight T
    let δ := 1 + γ * Lh
    let κ := Leff / μ
    let ρ := min (q / (4 * (n : ℝ))) (1 / (3 * dMax ^ 3 * δ ^ 2 * κ))
    let c := q / (2 * γ * (1 - γ * μ) * (n : ℝ))
    let h : EuclideanSpace ℝ ι → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx D⁻¹ γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    ∀ t : ℕ,
      0 < ρ ∧ ρ < 1 ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 - yStar‖ ^ 2) ≤
        (1 - ρ) ^ (t + 1) * (V0 / c) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (t + 1) ωPath).1 -
          xStar‖ ^ 2) ≤
        (1 - ρ) ^ (t + 1) * ((dMax / c) * V0) := by
  intro D Lf Leff μ dMax δ κ ρ c h xStar m0 V0 t
  have hμ_le_Lf : μ ≤ Lf := by
    obtain ⟨c₀⟩ := ‹Nonempty ι›
    have hnt : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨EuclideanSpace.single c₀ 1, 0, fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v c₀) heq; simp at h0⟩⟩
    linarith [(hψ_sc ⟨0, law.n_pos⟩).le_of_hasLipschitzGrad (hψ_smooth ⟨0, law.n_pos⟩),
      hω_sc.le_of_hasLipschitzGrad hω_smooth,
      le_mul_of_one_le_left hω_smooth.nonneg (one_le_maxReweight hcov.2)]
  have hLf_pos : 0 < Lf := hμ_pos.trans_le hμ_le_Lf
  have hLf_le_Leff : Lf ≤ Leff := by
    rw [show Leff = 1 / (3 * γ) from rfl, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 3 * Lf)
    rw [mul_one_div_cancel (by positivity : 3 * Lf ≠ 0)] at hmul
    linarith
  let Lψ' := Lψ + (Leff - Lf)
  have hLψ'_eq : Lψ' + maxReweight T * Lω = Leff := by dsimp only [Lψ', Lf]; ring
  have hγ_eq : 1 / (3 * (Lψ' + maxReweight T * Lω)) = γ := by
    rw [hLψ'_eq]; dsimp only [Leff]; field_simp [hγ_pos.ne']
  have hLeff_eq : 1 / (3 * Leff) = γ := by dsimp only [Leff]; field_simp [hγ_pos.ne']
  have hres := linear_convergence_at_step law hq blockOf T ψ ω dψ dω g hReal dh hcov hω_sep hg
    hg_sep hμψ hμω hμ_pos hψ_sc hω_sc
    (fun i ↦ hasLipschitzGrad_mono (by linarith : Lψ ≤ Lψ') (hψ_smooth i)) hω_smooth hh_conv
    hh_smooth (by rwa [hγ_eq]) init hinit t
  rw [hLψ'_eq, hLeff_eq,
    show Lh / (3 * Leff) = γ * Lh by dsimp only [Leff]; field_simp [hγ_pos.ne']] at hres
  obtain ⟨hρ_pos, hρ_lt, hy_eff, hz_eff⟩ := hres
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.2 hρ_lt.le
  have hc_pos : 0 < c := by
    have hγμ : γ * μ ≤ 1 / 3 := by
      have h1 : γ * μ ≤ 1 / (3 * Lf) * Lf :=
        mul_le_mul hγ_le hμ_le_Lf hμ_pos.le (by positivity)
      have h2 : 1 / (3 * Lf) * Lf = 1 / 3 := by field_simp [hLf_pos.ne']
      linarith only [h1, h2]
    have h1γμ_pos : 0 < 1 - γ * μ := by linarith only [hγμ]
    exact div_pos hq
      (mul_pos (mul_pos (mul_pos zero_lt_two hγ_pos) h1γμ_pos) (Nat.cast_pos.2 law.n_pos))
  have hdMax_pos : 0 < dMax := zero_lt_one.trans_le (one_le_maxReweight hcov.2)
  have hV_le :
      lyapunovVal c init.1 yStar (fun j ↦ (1 / (2 * Leff)) * ‖init.2 j - dψ j xStar‖ ^ 2) ≤
        V0 := by
    dsimp only [V0]; rw [lyapunovVal_def, lyapunovVal_def]
    refine add_le_add le_rfl ?_
    rw [lyapunovH_def, lyapunovH_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
      (inv_nonneg.2 (Nat.cast_nonneg n))
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity : 0 < 2 * Lf) (by linarith)) (sq_nonneg _)
  refine ⟨hρ_pos, hρ_lt, hy_eff.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hV_le hc_pos.le) (pow_nonneg h1ρ_nn _)),
    hz_eff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hV_le (div_nonneg hdMax_pos.le hc_pos.le))
      (pow_nonneg h1ρ_nn _))⟩

/-- **Dense VR-TOS linear convergence (Algorithm 1, `d_max = 1`, `D = I`, `index.tex:631–635`).**
Specializes `linear_convergence` to dense `vrtosStep` iterates without block-separability or
support-cover assumptions. -/
theorem linear_convergence_dense {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (hq : 0 < q)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → EReal)
    (hReal : EuclideanSpace ℝ ι → ℝ) (dh : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hg : IsProperConvexLSC g)
    {μψ μω Lψ Lω Lh γ : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω) (hμ_pos : 0 < μψ + μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hh_conv : ConvexOn ℝ Set.univ hReal) (hh_smooth : TauCeti.HasLipschitzGrad Lh hReal dh)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * (Lψ + Lω)))
    {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap 1 γ (smoothGrad dψ dω) g (fun x ↦ (hReal x : EReal)) yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) :
    let Lf := Lψ + Lω
    let Leff := 1 / (3 * γ)
    let μ := μψ + μω
    let δ := 1 + γ * Lh
    let κ := Leff / μ
    let ρ := min (q / (4 * (n : ℝ))) (1 / (3 * δ ^ 2 * κ))
    let c := q / (2 * γ * (1 - γ * μ) * (n : ℝ))
    let h : EuclideanSpace ℝ ι → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx 1 γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    ∀ t : ℕ,
      0 < ρ ∧ ρ < 1 ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖(vrtosSparseIter id (fun _ ↦ Finset.univ) dψ dω g h γ init (t + 1) ωPath).1 -
          yStar‖ ^ 2) ≤
        (1 - ρ) ^ (t + 1) * (V0 / c) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖scaledProx 1 γ h (vrtosSparseIter id (fun _ ↦ Finset.univ) dψ dω g h γ
          init (t + 1) ωPath).1 - xStar‖ ^ 2) ≤
        (1 - ρ) ^ (t + 1) * (V0 / c) := by
  intro Lf Leff μ δ κ ρ c h xStar m0 V0 t
  let blockOf : ι → Unit := fun _ ↦ ()
  let T : Fin n → Finset Unit := fun _ ↦ Finset.univ
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i z ↦ ?_, fun _ ↦ ⟨⟨0, law.n_pos⟩, Finset.mem_univ _⟩⟩
    rw [blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω :=
    ⟨hω_smooth.hasFDerivAt, fun _ ↦ ω, fun _ x ↦ by
      rw [show (blockProj blockOf {()} : Matrix ι ι ℝ) = 1 by
        ext a b; simp [blockProj_apply, Matrix.one_apply, blockOf],
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
      fun x ↦ by simp⟩
  have hg_sep : IsBlockSeparableSubdiff blockOf g := by
    rw [isBlockSeparableSubdiff_iff]
    intro z zTilde u uTilde hz hzTilde _
    have hm :=
      TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hzTilde hz
    simp only [innerₗ_apply_apply] at hm
    rw [← sub_nonneg, ← inner_sub_right] at hm
    have hsum : ∑ c : ι, (z c - zTilde c) * (u c - uTilde c) =
        inner ℝ (z - zTilde) (u - uTilde) := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]
    rw [Finset.filter_true_of_mem (fun c _ ↦ by simp [blockOf]), hsum]
    exact hm
  have hdMax : maxReweight T = 1 := maxReweight_univ law.n_pos
  have hD : reweightMatrix blockOf T = 1 := reweightMatrix_univ law.n_pos blockOf
  have hDinv : (reweightMatrix blockOf T)⁻¹ = 1 := by rw [hD, inv_one]
  have hinit : ∀ j : Fin n, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j := by
    intro j; dsimp only [T]
    rw [blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hres := linear_convergence law hq blockOf T ψ ω dψ dω g hReal dh hcov hω_sep hg hg_sep
    hμψ hμω hμ_pos hψ_sc hω_sc hψ_smooth hω_smooth hh_conv hh_smooth hγ_pos
    (by simpa [hdMax] using hγ_le) (by simpa [hD] using hyStar) init hinit t
  have hiter_eq : ∀ (k : ℕ) (ωPath : Fin k → Fin n × Finset (Fin n)),
      vrtosSparseIter blockOf T dψ dω g (fun x ↦ (hReal x : EReal)) γ init k ωPath =
        vrtosSparseIter id (fun _ ↦ Finset.univ) dψ dω g (fun x ↦ (hReal x : EReal)) γ init k
          ωPath := by
    intro k; induction k with
    | zero => intro ωPath; rfl
    | succ k ih =>
      intro ωPath
      rw [vrtosSparseIter_succ, vrtosSparseIter_succ, ih,
        vrtosSparseStep_univ_eq_vrtosStep blockOf, vrtosStep_def]
  rw [hdMax, one_mul, one_pow, hDinv] at hres
  have h13 : (3 : ℝ) * 1 * (1 + γ * Lh) ^ 2 * (Leff / μ) = 3 * δ ^ 2 * κ := by
    dsimp only [δ, κ]; ring
  rw [h13] at hres
  refine ⟨hres.1, hres.2.1, ?_, ?_⟩
  · simpa only [hiter_eq (t + 1)] using hres.2.2.1
  · have hz := hres.2.2.2
    rw [one_div_mul_eq_div] at hz
    simpa only [hiter_eq (t + 1)] using hz

end LinearConvergence

end Papers.arxiv_1806_07294

end

end

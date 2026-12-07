module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v2),
   https://arxiv.org/abs/1806.07294v2 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.LinearConvergence

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Linear Convergence Counterexamples and Joint Non-Vacuity Witness

Provides concrete counterexamples refuting:
1. the printed `D₀ = d_max * V₀` bound in Theorem 3 (`index.tex:635, 1703, 1722`), and
2. Theorem 3 (`linear_convergence_at_step` and the `y_{t+1}` bound at Appendix C.2,
   `index.tex:1703`) without the initial-memory support restriction `hinit`
   (`index.tex:354, 1325, 2182`),

together with a joint intended-domain non-vacuity witness instantiating `linear_convergence_at_step`
on a 2-dimensional non-uniform block problem.

## Main declarations

* `exists_counterexample_linear_convergence_printed_D0`: 1-dimensional `n = 1` counterexample to
  the printed constant `D_0 = d_max * V_0` missing the `c⁻¹` factor in `index.tex:635, 1703, 1722`.
* `exists_nontrivial_linear_convergence_witness`: joint non-vacuity witness instantiating Theorem 3
  on a 2-dimensional non-smooth `ℓ₁`-regularized problem with non-uniform block reweighting.
* `exists_counterexample_linear_convergence_unrestricted_mem`: `n = 2` SVRG counterexample
  refuting all five candidate bounds (`(1 - ρ)^{100} (V_0 / c)`, `(1 - ρ)^{100} ((d_max / c) V_0)`,
  `(1 - ρ)^{99} ((d_max / c) V_0)`, `(1 - ρ)^{100} (d_max V_0)`, `(1 - ρ)^{99} (d_max V_0)`)
  when initial memory `init.2` is unrestricted (`index.tex:354, 1325, 2182`).

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`):
Theorem 3 (`index.tex:629–639, 1669–1727`).

## Formalization notes

* **Missing `c⁻¹` factor in `D_0` (Theorem 3, `index.tex:635, 1703, 1722`)**:
  Verified by `exists_counterexample_linear_convergence_printed_D0`.
* **Initial memory support restriction (`index.tex:354, 629–639, 1325, 1703, 2182`)**: Algorithm 2
  and Theorem 3 state arbitrary `α_0 ∈ ℝ^{n×p}`, yet off-support initial memory violates both the
  `y_{t+1}` and `z_{t+1}` geometric bounds of Theorem 3, as verified by
  `exists_counterexample_linear_convergence_unrestricted_mem`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

section ErrataAndWitness

private lemma strongConvexOn_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ (0 : ℝ) (fun _ : E ↦ (0 : ℝ)) := by
  rw [strongConvexOn_iff_convex]
  simpa using convexOn_const (0 : ℝ) convex_univ

private lemma hasLipschitzGrad_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : E ↦ (0 : ℝ)) fun _ ↦ 0 :=
  ⟨le_rfl, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x, fun _ _ ↦ by simp⟩

private lemma hasFDerivAt_const_zero_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (innerSL ℝ (0 : E)) x :=
  (hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext v; simp)

private lemma isBlockSeparableSubdiff_zero {ι β : Type*} [Fintype ι] [DecidableEq β]
    (blockOf : ι → β) : IsBlockSeparableSubdiff blockOf (fun _ ↦ (0 : EReal)) := by
  rw [isBlockSeparableSubdiff_iff]
  intro z zTilde u uTilde hu huTilde b
  have hu0 : u = 0 := by
    rw [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
        (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL z)] at hu
    exact hu
  have huT0 : uTilde = 0 := by
    rw [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
        (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL zTilde)] at huTilde
    exact huTilde
  simp [hu0, huT0]

private lemma diagonal_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (c : ι) :
    (Matrix.diagonal d).toEuclideanLin x c = d c * x c := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    WithLp.ofLp_toLp]

/-- **Counterexample to the printed `D_0 = d_max * V_0` constant in
Theorem 3 (`index.tex:635, 1703, 1722`).**
On `EuclideanSpace ℝ (Fin 1)` with `n = 1`, `sagaMemLaw`, `ψ_0(x) = (1 / 2000) ‖x‖²`
(`μ = 1 / 1000`, `L_f = 2 / 1000`), `ω = g = h = 0`, `γ = 1 / (3 * L_f) = 500 / 3`,
`y_0 = 1`, `α_0 = 0`, and `t = 0`:
all hypotheses of Theorem 3 hold, `x⋆ = y⋆ = 0`, `c = 9 / 2500 < 1`, `V_0 = 9 / 2500`, and
`printed_D0 = d_max * V_0 = 9 / 2500`, yet `E[‖z_1 - x⋆‖²] = 25 / 36 > 9 / 2500 = (1 - ρ)^0 *
printed_D0`. Meanwhile `(d_max / c) * V_0 = 1` gives `25 / 36 ≤ (1 - ρ)^1 * ((d_max / c) * V_0) =
5 / 6`. -/
theorem exists_counterexample_linear_convergence_printed_D0 :
    let blockOf : Fin 1 → Fin 1 := id
    let T : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    let law := sagaMemLaw (n := 1) Nat.one_pos
    let ψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2000 : ℝ) * ‖x‖ ^ 2
    let ω : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1 / 1000 : ℝ) • x
    let dω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
    let hReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let dh : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let μψ : ℝ := 1 / 1000; let μω : ℝ := 0
    let Lψ : ℝ := 2 / 1000; let Lω : ℝ := 0; let Lh : ℝ := 0
    let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf)
    let yStar : EuclideanSpace ℝ (Fin 1) := 0
    let init : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      (WithLp.toLp 2 ![1], fun _ ↦ 0)
    let D := reweightMatrix blockOf T
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx D⁻¹ γ h yStar
    let dMax := maxReweight T
    let c := (1 : ℝ) / (2 * γ * (1 - γ * (μψ + μω)) * 1)
    let ρ := min ((1 : ℝ) / (4 * 1)) (1 / (3 * dMax ^ 3 * (1 + Lh / (3 * Lf)) ^ 2 *
      (Lf / (μψ + μω))))
    let m0 (j : Fin 1) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let printedD0 := dMax * lyapunovVal c init.1 yStar m0
    IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧
      IsProperConvexLSC g ∧
      IsBlockSeparableSubdiff blockOf g ∧
      (∀ i : Fin 1, StrongConvexOn Set.univ μψ (ψ i)) ∧
      StrongConvexOn Set.univ μω ω ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      ConvexOn ℝ Set.univ hReal ∧
      TauCeti.HasLipschitzGrad Lh hReal dh ∧
      tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      (1 - ρ) ^ 0 * printedD0 < pathExpect law.prob 1 (fun ωPath ↦
        ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 -
          xStar‖ ^ 2) := by
  intro blockOf T law ψ ω dψ dω g hReal dh μψ μω Lψ Lω Lh Lf γ yStar init D h xStar dMax c ρ
    m0 printedD0
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i z ↦ ?_, fun b ↦ ⟨0, Finset.mem_univ b⟩⟩
    rw [blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω :=
    ⟨hasLipschitzGrad_const_zero.hasFDerivAt, fun _ _ ↦ 0, fun _ _ ↦ rfl,
      fun _ ↦ by simp [ω]⟩
  have hg : IsProperConvexLSC g := isProperConvexLSC_of_real_smooth
    (convexOn_const (0 : ℝ) convex_univ) hasLipschitzGrad_const_zero
  have hg_sep : IsBlockSeparableSubdiff blockOf g := isBlockSeparableSubdiff_zero blockOf
  have hψ_sc : ∀ i : Fin 1, StrongConvexOn Set.univ μψ (ψ i) := fun _ ↦ by
    simpa only [ψ, μψ, show (1 / 1000 : ℝ) / 2 = 1 / 2000 by norm_num] using
      TauCeti.strongConvexOn_half_mul_norm_sq (1 / 1000 : ℝ)
  have hω_sc : StrongConvexOn Set.univ μω ω := strongConvexOn_const_zero
  have hψ_smooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := fun _ ↦
    hasLipschitzGrad_mono (L₁ := 1 / 1000) (by norm_num [Lψ]) <| by
      simpa only [ψ, dψ, show (1 / 1000 : ℝ) / 2 = 1 / 2000 by norm_num] using
        TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 1))
          (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := hasLipschitzGrad_const_zero
  have hh_conv : ConvexOn ℝ Set.univ hReal := convexOn_const (0 : ℝ) convex_univ
  have hh_smooth : TauCeti.HasLipschitzGrad Lh hReal dh := hasLipschitzGrad_const_zero
  have hD : D = 1 := reweightMatrix_univ Nat.one_pos blockOf
  have hdMax : dMax = 1 := maxReweight_univ Nat.one_pos
  have hLf_eq : Lf = 2 / 1000 := by
    dsimp only [Lf, Lψ, Lω]; rw [maxReweight_univ Nat.one_pos]; norm_num
  have hγ_eq : γ = 500 / 3 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hprox_zero (w : EuclideanSpace ℝ (Fin 1)) : scaledProx (1 : Matrix (Fin 1) (Fin 1) ℝ) γ
      (fun _ ↦ (0 : EReal)) w = w := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential Matrix.PosDef.one
      (by rw [hγ_eq]; norm_num : 0 < γ) hg.1 hg.2.1 hg.2.2]
    dsimp only [g]
    rw [show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
        (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL w)]
    simp
  have hg_zero : g = fun _ ↦ (0 : EReal) := rfl
  have hh_zero : h = fun _ ↦ (0 : EReal) := rfl
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_def, hD, inv_one, hg_zero, hh_zero]; dsimp only
    rw [hprox_zero yStar, show yStar = 0 from rfl,
      show smoothGrad dψ dω 0 = 0 by simp [smoothGrad_def, dψ, dω, TauCeti.finiteSumGrad_def],
      map_zero, smul_zero, sub_self, smul_zero, sub_self, hprox_zero 0, add_zero]
  have hxStar : xStar = 0 := by dsimp only [xStar]; rw [hD, inv_one, hh_zero, hprox_zero]
  have hD0_val : (1 - ρ) ^ 0 * printedD0 = 9 / 2500 := by
    have hc_val : c = 9 / 2500 := by dsimp only [c, μψ, μω]; rw [hγ_eq]; norm_num
    have hy0 : ‖init.1 - yStar‖ ^ 2 = 1 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [init]
    have hm0_val : m0 0 = 0 := by simp [m0, init, hxStar, dψ]
    have hH0 : lyapunovH m0 = 0 := by simp [lyapunovH_def, hm0_val]
    rw [pow_zero, one_mul]; dsimp only [printedD0]; rw [hdMax, one_mul, lyapunovVal_def, hc_val,
      hy0, hH0]; norm_num
  have hexp_val : pathExpect law.prob 1 (fun ωPath ↦
      ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 - xStar‖ ^ 2) =
      25 / 36 := by
    have hiter_pt (ωPath : Fin 1 → Fin 1 × Finset (Fin 1)) :
        ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 - xStar‖ ^ 2 =
          25 / 36 := by
      have hz0 : scaledProx D⁻¹ γ h init.1 = init.1 := by
        rw [hD, inv_one, hh_zero, hprox_zero]
      have hv0 : vrtosGradEst blockOf T dψ dω init.1 init.2 0 = (1 / 1000 : ℝ) • init.1 := by
        dsimp only [T, dψ, dω]
        rw [vrtosGradEst_univ Nat.one_pos]
        simp [memAvg_def, init]
      have hy1 : (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 =
          (5 / 6 : ℝ) • init.1 := by
        rw [vrtosSparseIter_succ, vrtosSparseStep_def]; dsimp only; dsimp only [T]
        rw [show vrtosSparseIter blockOf (fun _ ↦ Finset.univ) dψ dω g h γ init 0
            (fun k ↦ ωPath k.castSucc) = init from rfl,
          ← show D = reweightMatrix blockOf (fun _ ↦ Finset.univ) from rfl, hz0,
          Fin.eq_zero (ωPath (Fin.last 0)).1, hv0, hD, inv_one, hg_zero,
          show (2 : ℝ) • init.1 - init.1 - γ • (1 / 1000 : ℝ) • init.1 = (5 / 6 : ℝ) • init.1 by
            rw [hγ_eq, smul_smul]; ext c
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          hprox_zero, blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply]
        abel
      rw [hy1, hD, inv_one, hh_zero, hprox_zero, hxStar, sub_zero, norm_smul, Real.norm_of_nonneg
        (by norm_num), mul_pow, show ‖init.1‖ ^ 2 = 1 by
          rw [EuclideanSpace.norm_sq_eq]; simp [init]]
      norm_num
    simp_rw [hiter_pt, pathExpect_def, ← Finset.sum_mul,
      sum_pathProb_eq_one law.sum_prob_eq_one 1, one_mul]
  refine ⟨hcov, hω_sep, hg, hg_sep, hψ_sc, hω_sc, hψ_smooth, hω_smooth, hh_conv, hh_smooth,
    htos, ?_⟩
  rw [hD0_val, hexp_val]; norm_num

/-- **Joint intended-domain non-vacuity witness for `linear_convergence_at_step`.**
Instantiates all hypotheses jointly on a 2-dimensional problem with non-uniform block cover
`T 0 = {0}`, `T 1 = {0, 1}` (`maxReweight T = 2`), `μψ = 0`, `μω = 1`, non-smooth `ℓ₁`
regulariser `g(x) = |x 0| + |x 1|`, and `1`-smooth `h(x) = (1 / 2) ‖x‖²`. -/
theorem exists_nontrivial_linear_convergence_witness :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let law := sagaMemLaw (n := 2) (by decide)
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ (x 0) ^ 2, fun x ↦ (x 0) ^ 2 + (x 1) ^ 2]
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let dψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun x ↦ WithLp.toLp 2 ![2 * x 0, 0], fun x ↦ WithLp.toLp 2 ![2 * x 0, 2 * x 1]]
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let hReal : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let dh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let μψ : ℝ := 0; let μω : ℝ := 1
    let Lψ : ℝ := 2; let Lω : ℝ := 1; let Lh : ℝ := 1
    let D := reweightMatrix blockOf T
    let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf)
    let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let init : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.toLp 2 ![1, 1], fun _ ↦ 0)
    maxReweight T = 2 ∧
      IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧
      IsProperConvexLSC g ∧
      IsBlockSeparableSubdiff blockOf g ∧
      (∀ i : Fin 2, StrongConvexOn Set.univ μψ (ψ i)) ∧
      StrongConvexOn Set.univ μω ω ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      ConvexOn ℝ Set.univ hReal ∧
      TauCeti.HasLipschitzGrad Lh hReal dh ∧
      tosMap D γ (smoothGrad dψ dω) g (fun x ↦ (hReal x : EReal)) yStar = yStar ∧
      ∀ t : ℕ, pathExpect law.prob (t + 1) (fun ωPath ↦
        ‖scaledProx D⁻¹ γ (fun x ↦ (hReal x : EReal))
            (vrtosSparseIter blockOf T dψ dω g (fun x ↦ (hReal x : EReal)) γ init
              (t + 1) ωPath).1 -
          scaledProx D⁻¹ γ (fun x ↦ (hReal x : EReal)) yStar‖ ^ 2) ≤
        (1 - min ((1 : ℝ) / (4 * 2)) (1 / (3 * (2 : ℝ) ^ 3 * (1 + 1 / (3 * 4)) ^ 2 * 4))) ^
          (t + 1) * ((2 / ((1 : ℝ) / (2 * (1 / 12) * (1 - 1 / 12) * 2))) *
          lyapunovVal ((1 : ℝ) / (2 * (1 / 12) * (1 - 1 / 12) * 2)) init.1 yStar
            (fun j ↦ (1 / (2 * 4)) *
              ‖init.2 j - dψ j (scaledProx D⁻¹ γ (fun x ↦ (hReal x : EReal)) yStar)‖ ^ 2)) := by
  intro blockOf T law ψ ω dψ dω g hReal dh μψ μω Lψ Lω Lh D Lf γ yStar init
  have hd0 : blockInvFreq T 0 = 1 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ T i) = Finset.univ
      by ext i; fin_cases i <;> simp [T]]
    simp
  have hd1 : blockInvFreq T 1 = 2 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ T i) = {1} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hdMax : maxReweight T = 2 := by
    rw [maxReweight_def, dite_eq_left Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · fin_cases b
      · exact hd0.le.trans (by norm_num)
      · exact hd1.le
    · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨1, by fin_cases b <;> simp [T]⟩⟩
    dsimp only [T, blockOf, dψ]
    fin_cases i <;>
      · ext c
        rw [blockProj_toEuclideanLin_apply]
        fin_cases c <;> simp
  have hω_deriv : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt ω (innerSL ℝ (dω x)) x := fun x ↦ by
    simpa only [one_smul] using
      (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2))
        zero_le_one).hasFDerivAt x
  let ωB : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun b x ↦ (1 / 2 : ℝ) * (x b) ^ 2
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω := by
    refine ⟨hω_deriv, ωB, fun b x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases b <;> simp [ωB, blockOf]
    · simp only [ω, ωB, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
  have hgB (b : Fin 2) :
      IsProperConvexLSC (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x b| : ℝ) : EReal)) := by
    have hc : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x b|) :=
      ⟨convex_univ, fun u _ v _ a c ha hc _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_nonneg hc])⟩
    exact ⟨TauCeti.isProper_coe _, by simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hc,
      (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous⟩
  have hg_sepER : IsBlockSeparableEReal blockOf g := by
    refine ⟨fun b x ↦ ((|x b| : ℝ) : EReal), hgB, fun b x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases b <;> simp [blockOf]
    · simp [g, Fin.sum_univ_two, EReal.coe_add]
  have hg : IsProperConvexLSC g := isProperConvexLSC_of_isBlockSeparableEReal hg_sepER
  have hg_sep : IsBlockSeparableSubdiff blockOf g :=
    isBlockSeparableSubdiff_of_isBlockSeparableEReal hg_sepER
  have hψ_sc : ∀ i : Fin 2, StrongConvexOn Set.univ μψ (ψ i) := by
    intro i; refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [μψ]; rw [zero_div, zero_mul, mul_zero, sub_zero]
    fin_cases i
    · dsimp only [ψ]; norm_num [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
    · dsimp only [ψ]; norm_num [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 1 - v 1))]
  have hω_sc : StrongConvexOn Set.univ μω ω := by
    simpa only [ω, μω, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  have hψ_smooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
    have he0 (z : EuclideanSpace ℝ (Fin 2)) : e0 z = z 0 := by
      simp [e0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have he1 (z : EuclideanSpace ℝ (Fin 2)) : e1 z = z 1 := by
      simp [e1, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro i; refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
          (innerSL ℝ (WithLp.toLp 2 ![2 * x 0, 0])) x := by
        simpa only [he0] using ((e0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by
          ext v; simp [he0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2)
          (innerSL ℝ (WithLp.toLp 2 ![0, 2 * x 1])) x := by
        simpa only [he1] using ((e1.hasFDerivAt (x := x)).pow 2).congr_fderiv (by
          ext v; simp [he1, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      fin_cases i
      · exact h0
      · exact (h0.add h1).congr_fderiv (by
          ext v; simp [dψ, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two])
    · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num [Lψ]) (norm_nonneg _))
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      fin_cases i <;>
        · simp [dψ, Lψ, Real.norm_eq_abs, PiLp.sub_apply]
          nlinarith [sq_nonneg (x 1 - y 1)]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := by
    simpa only [one_smul] using
      TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hh_conv : ConvexOn ℝ Set.univ hReal :=
    hω_sc.convexOn fun r ↦ mul_nonneg (by norm_num [μω]) (sq_nonneg r)
  have hh_smooth : TauCeti.HasLipschitzGrad Lh hReal dh := hω_smooth
  have hLf_eq : Lf = 4 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hγ_eq : γ = 1 / 12 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hDpos := posDef_reweightMatrix blockOf hcov.2
  have hg0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.subdifferential (innerₗ _) g 0 := by
    rw [show g = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1| : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [Fin.isValue, PiLp.zero_apply, abs_zero, add_zero, sub_zero, innerₗ_apply_apply,
      inner_zero_right]
    positivity
  have hh0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      TauCeti.subdifferential (innerₗ _) (fun x ↦ (hReal x : EReal)) 0 :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hh_conv
      (hh_smooth.hasFDerivAt 0)).2 rfl
  have hh_reg : IsProperConvexLSC (fun x ↦ (hReal x : EReal)) :=
    isProperConvexLSC_of_real_smooth hh_conv hh_smooth
  have hprox_h0 : scaledProx D⁻¹ γ (fun x ↦ (hReal x : EReal)) yStar = 0 := by
    symm
    rw [eq_scaledProx_iff_mem_subdifferential hDpos.inv hγ_pos hh_reg.1 hh_reg.2.1 hh_reg.2.2]
    dsimp only [yStar]; rw [sub_self, map_zero, smul_zero]; exact hh0
  have hprox_g0 : scaledProx D⁻¹ γ g 0 = 0 := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential hDpos.inv hγ_pos hg.1 hg.2.1 hg.2.2]
    simpa using hg0
  have htos : tosMap D γ (smoothGrad dψ dω) g (fun x ↦ (hReal x : EReal)) yStar = yStar := by
    rw [tosMap_def]; dsimp only
    have hsg0 : smoothGrad dψ dω 0 = 0 := by
      ext c; fin_cases c <;>
        simp [smoothGrad_def, TauCeti.finiteSumGrad_def, dψ, dω, Fin.sum_univ_two]
    rw [hprox_h0, show yStar = 0 from rfl, hsg0, map_zero, smul_zero, sub_zero, smul_zero,
      sub_zero, hprox_g0, add_zero]
  have hmain := linear_convergence_at_step law (by norm_num : (0 : ℝ) < 1) blockOf T ψ ω dψ dω
    g hReal dh hcov hω_sep hg hg_sep le_rfl zero_le_one (by norm_num : (0 : ℝ) < 0 + 1)
    hψ_sc hω_sc hψ_smooth hω_smooth hh_conv hh_smooth htos init (fun j ↦ by simp [init])
  refine ⟨hdMax, hcov, hω_sep, hg, hg_sep, hψ_sc, hω_sc, hψ_smooth, hω_smooth, hh_conv,
    hh_smooth, htos, fun t ↦ ?_⟩
  have hbound := (hmain t).2.2.2
  dsimp only [D, Lf, γ]
  rw [hdMax] at hbound ⊢
  simp only [Lψ, Lω, Lh, zero_add, div_one, Nat.cast_ofNat] at hbound ⊢
  norm_num at hbound ⊢
  exact hbound

private lemma svrgMemLaw_stepExpect_empty_pair {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q)
    (hqn : q ≤ n) (φ : Fin n → ℝ) :
    stepExpect (svrgMemLaw hn hq0 hqn).prob (fun s ↦ if s.2 = ∅ then φ s.1 else 0) =
      ((1 - q / (n : ℝ)) / (n : ℝ)) * ∑ i : Fin n, φ i := by
  rw [stepExpect_def, Fintype.sum_prod_type]
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h0 ↦ by
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h0 ▸ Finset.mem_univ _
    simp at hmem
  have hrow (i : Fin n) :
      ∑ J : Finset (Fin n), (svrgMemLaw hn hq0 hqn).prob (i, J) * (if J = ∅ then φ i else 0) =
        ((1 - q / (n : ℝ)) / (n : ℝ)) * φ i := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp [svrgMemLaw_prob, hne]
    · intro J _ hJ; simp [hJ]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hrow]; rw [← Finset.mul_sum]

private lemma svrgMemLaw_pathExpect_allEmpty_const {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q)
    (hqn : q ≤ n) (k : ℕ) :
    pathExpect (svrgMemLaw hn hq0 hqn).prob k
        (fun ωPath ↦ if ∀ m : Fin k, (ωPath m).2 = ∅ then (1 : ℝ) else 0) =
      (1 - q / (n : ℝ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pathExpect_succ]
    let snoc (ωPath : Fin k → Fin n × Finset (Fin n)) (s : Fin n × Finset (Fin n)) :
        Fin (k + 1) → Fin n × Finset (Fin n) := Fin.snoc ωPath s
    have hstep (ωPath : Fin k → Fin n × Finset (Fin n)) :
        stepExpect (svrgMemLaw hn hq0 hqn).prob
            (fun s ↦ if ∀ m : Fin (k + 1), (snoc ωPath s m).2 = ∅ then (1 : ℝ) else 0) =
          (if ∀ m : Fin k, (ωPath m).2 = ∅ then (1 : ℝ) else 0) * (1 - q / (n : ℝ)) := by
      by_cases h : ∀ m : Fin k, (ωPath m).2 = ∅
      · have hiff (s : Fin n × Finset (Fin n)) :
            (∀ m : Fin (k + 1), (snoc ωPath s m).2 = ∅) ↔ s.2 = ∅ := by
          refine ⟨fun h1 ↦ by simpa [snoc] using h1 (Fin.last k), fun hs m ↦
            Fin.lastCases (by simpa [snoc] using hs) (fun m₀ ↦ by simpa [snoc] using h m₀) m⟩
        rw [ite_eq_left h, one_mul]
        simp_rw [hiff]
        rw [svrgMemLaw_stepExpect_empty_pair hn hq0 hqn (fun _ ↦ (1 : ℝ)), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [Nat.cast_ne_zero.2 hn.ne']
      · have hnot (s : Fin n × Finset (Fin n)) :
            ¬ ∀ m : Fin (k + 1), (snoc ωPath s m).2 = ∅ := fun h1 ↦
          h fun m ↦ by simpa [snoc] using h1 m.castSucc
        rw [ite_eq_right h, zero_mul]
        simp [stepExpect_def, hnot]
    simp_rw [show ∀ (ωPath : Fin k → Fin n × Finset (Fin n)) (s : Fin n × Finset (Fin n)),
      (Fin.snoc ωPath s : Fin (k + 1) → Fin n × Finset (Fin n)) = snoc ωPath s from fun _ _ ↦ rfl]
    simp_rw [hstep]
    rw [pathExpect_def]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← pathExpect_def, ih, pow_succ]

private lemma unrestricted_mem_G_eq (γ : ℝ)
    (hD_diag : reweightMatrix (id : Fin 2 → Fin 2) ![{0}, {0, 1}] =
      Matrix.diagonal (fun c₀ : Fin 2 ↦ if c₀ = 0 then (1 : ℝ) else 2))
    (hmem_avg : memAvg (![WithLp.toLp 2 ![0, 1], 0] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![0, 1 / 2])
    (hprox_zero : ∀ w : EuclideanSpace ℝ (Fin 2),
      scaledProx (reweightMatrix (id : Fin 2 → Fin 2) ![{0}, {0, 1}])⁻¹ γ
        (fun _ ↦ (0 : EReal)) w = w) :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let law := svrgMemLaw (n := 2) (q := 1 / 100) (by decide) (by norm_num) (by norm_num)
    let dψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![x 0, 0]
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let init : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      (0, ![WithLp.toLp 2 ![0, 1], 0])
    ∀ m : ℕ, pathExpect law.prob m (fun ωPath ↦
      if ∀ k : Fin m, (ωPath k).2 = ∅ then
        -(vrtosSparseIter blockOf T dψ dω g g γ init m ωPath).1 1
      else 0) = (199 / 200 : ℝ) ^ m * ((1 / 2 : ℝ) * (1 - (1 - γ) ^ m)) := by
  intro blockOf T law dψ dω g init
  let st (m : ℕ) (ωPath : Fin m → Fin 2 × Finset (Fin 2)) :=
    vrtosSparseIter blockOf T dψ dω g g γ init m ωPath
  have hstep_empty (y : EuclideanSpace ℝ (Fin 2)) (hy0 : y 0 = 0) :
      (vrtosSparseStep blockOf T dψ dω g g γ (y, init.2) (0, ∅)).1 = y ∧
      (vrtosSparseStep blockOf T dψ dω g g γ (y, init.2) (1, ∅)).1 0 = 0 ∧
      -((vrtosSparseStep blockOf T dψ dω g g γ (y, init.2) (1, ∅)).1 1) =
        (1 - 2 * γ) * (-y 1) + γ := by
    have hdψy (i : Fin 2) : dψ i y = 0 := by ext c₀; fin_cases c₀ <;> simp [dψ, hy0]
    have hv00 : (vrtosGradEst blockOf T dψ dω y init.2 0) 0 = 0 := by
      rw [vrtosGradEst_def, hdψy 0, hD_diag, hmem_avg, zero_sub, PiLp.add_apply,
        PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply, blockProj_toEuclideanLin_apply,
        diagonal_toEuclideanLin_apply]
      simp [T, blockOf, init, dω, hy0]
    have hv1 : vrtosGradEst blockOf T dψ dω y init.2 1 =
        WithLp.toLp 2 ![0, 1 + 2 * y 1] := by
      rw [vrtosGradEst_def, hdψy 1, hD_diag, hmem_avg]
      ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
        blockProj_toEuclideanLin_apply, diagonal_toEuclideanLin_apply]
      fin_cases c₀
      · simp [T, blockOf, init, dω, hy0]
      · simp [T, blockOf, init, dω]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [vrtosSparseStep_def]; dsimp only
      rw [hprox_zero, hprox_zero]
      ext c₀; rw [PiLp.add_apply, blockProj_toEuclideanLin_apply]
      fin_cases c₀
      · simp [T, blockOf, hv00]; ring
      · simp [T, blockOf]
    · rw [vrtosSparseStep_def]; dsimp only
      rw [hprox_zero, hprox_zero, hv1, PiLp.add_apply, blockProj_toEuclideanLin_apply]
      simp [T, blockOf, hy0]
    · rw [vrtosSparseStep_def]; dsimp only
      rw [hprox_zero, hprox_zero, hv1, PiLp.add_apply, blockProj_toEuclideanLin_apply]
      simp [T, blockOf]; ring
  have hpath_inv (m : ℕ) (ωPath : Fin m → Fin 2 × Finset (Fin 2))
      (hE : ∀ k : Fin m, (ωPath k).2 = ∅) :
      (st m ωPath).1 0 = 0 ∧ (st m ωPath).2 = init.2 := by
    induction m with
    | zero => dsimp only [st]; rw [vrtosSparseIter_zero]; exact ⟨by simp [init], rfl⟩
    | succ m ih =>
      obtain ⟨ih0, ih2⟩ := ih (fun k ↦ ωPath k.castSucc) fun k ↦ hE k.castSucc
      have hlast : (ωPath (Fin.last m)).2 = ∅ := hE (Fin.last m)
      have hpair : vrtosSparseIter blockOf T dψ dω g g γ init m (fun k ↦ ωPath k.castSucc) =
          ((st m (fun k ↦ ωPath k.castSucc)).1, init.2) := Prod.ext rfl ih2
      have hlast_eq : ωPath (Fin.last m) = ((ωPath (Fin.last m)).1, ∅) := Prod.ext rfl hlast
      dsimp only [st]; rw [vrtosSparseIter_succ]
      refine ⟨?_, ?_⟩
      · rw [hpair, hlast_eq]
        have hi : (ωPath (Fin.last m)).1 = 0 ∨ (ωPath (Fin.last m)).1 = 1 := by
          have := (ωPath (Fin.last m)).1.isLt; simp only [Fin.ext_iff]; omega
        rcases hi with hi0 | hi1
        · rw [hi0, (hstep_empty _ ih0).1]; exact ih0
        · rw [hi1]; exact (hstep_empty _ ih0).2.1
      · rw [vrtosSparseStep_def]; dsimp only
        funext j; rw [memUpdate_def, ite_eq_right (by simp [hlast])]
        exact congrFun ih2 j
  let P (m : ℕ) : ℝ :=
    pathExpect law.prob m (fun ωPath ↦ if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0)
  let G (m : ℕ) : ℝ :=
    pathExpect law.prob m (fun ωPath ↦
      if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0)
  have hP_eq (m : ℕ) : P m = (199 / 200 : ℝ) ^ m := by
    have heq := svrgMemLaw_pathExpect_allEmpty_const (n := 2) (q := 1 / 100) (by decide)
      (by norm_num) (by norm_num) m
    dsimp only [P, law]; norm_num at heq ⊢; exact heq
  intro m
  induction m with
  | zero => dsimp only [st]; simp [init]
  | succ m ih =>
    let snoc (ωPath : Fin m → Fin 2 × Finset (Fin 2)) (s : Fin 2 × Finset (Fin 2)) :
        Fin (m + 1) → Fin 2 × Finset (Fin 2) := Fin.snoc ωPath s
    change G (m + 1) = _
    rw [show G (m + 1) = pathExpect law.prob m (fun ωPath ↦ stepExpect law.prob (fun s ↦
        if ∀ k : Fin (m + 1), (snoc ωPath s k).2 = ∅ then
          -(st (m + 1) (snoc ωPath s)).1 1 else 0)) from pathExpect_succ _ _ _]
    have hstep (ωPath : Fin m → Fin 2 × Finset (Fin 2)) :
        stepExpect law.prob (fun s ↦
            if ∀ k : Fin (m + 1), (snoc ωPath s k).2 = ∅ then
              -(st (m + 1) (snoc ωPath s)).1 1 else 0) =
          (199 / 200 : ℝ) * ((1 - γ) *
            (if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0) +
            (γ / 2) * (if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0)) := by
      by_cases hE : ∀ k : Fin m, (ωPath k).2 = ∅
      · obtain ⟨hy0, hα⟩ := hpath_inv m ωPath hE
        have hiff (s : Fin 2 × Finset (Fin 2)) :
            (∀ k : Fin (m + 1), (snoc ωPath s k).2 = ∅) ↔ s.2 = ∅ := by
          refine ⟨fun h1 ↦ by simpa [snoc] using h1 (Fin.last m), fun hs k ↦
            Fin.lastCases (by simpa [snoc] using hs) (fun k₀ ↦ by simpa [snoc] using hE k₀) k⟩
        have hstep_snoc (i : Fin 2) :
            -(st (m + 1) (snoc ωPath (i, ∅))).1 1 =
              -(vrtosSparseStep blockOf T dψ dω g g γ ((st m ωPath).1, init.2) (i, ∅)).1 1 := by
          dsimp only [st, snoc]; rw [vrtosSparseIter_succ]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact congrArg (fun p ↦ -(vrtosSparseStep blockOf T dψ dω g g γ p (i, ∅)).1 1)
            (Prod.ext rfl hα)
        have hcongr :
            (fun s : Fin 2 × Finset (Fin 2) ↦
              if ∀ k : Fin (m + 1), (snoc ωPath s k).2 = ∅ then
                -(st (m + 1) (snoc ωPath s)).1 1 else 0) =
            fun s : Fin 2 × Finset (Fin 2) ↦
              if s.2 = ∅ then
                -(vrtosSparseStep blockOf T dψ dω g g γ ((st m ωPath).1, init.2) (s.1, ∅)).1 1
              else 0 := by
          ext s; simp_rw [hiff s]; split_ifs with hs
          · rw [show s = (s.1, ∅) from Prod.ext rfl hs, hstep_snoc]
          · rfl
        dsimp only [law]
        have hexp := svrgMemLaw_stepExpect_empty_pair (n := 2) (q := 1 / 100) (by decide)
          (by norm_num) (by norm_num)
          (fun i ↦ -(vrtosSparseStep blockOf T dψ dω g g γ
            ((st m ωPath).1, init.2) (i, ∅)).1 1)
        rw [hcongr]
        refine hexp.trans ?_
        rw [Fin.sum_univ_two]
        obtain ⟨h0, _, h1⟩ := hstep_empty (st m ωPath).1 hy0
        rw [h0, h1, ite_eq_left hE, ite_eq_left hE]
        push_cast; ring
      · have hnot (s : Fin 2 × Finset (Fin 2)) :
            ¬ ∀ k : Fin (m + 1), (snoc ωPath s k).2 = ∅ := fun h1 ↦
          hE fun k ↦ by simpa [snoc] using h1 k.castSucc
        simp only [stepExpect_def, hnot, ite_false, mul_zero, Finset.sum_const_zero,
          ite_eq_right hE, add_zero]
    simp_rw [hstep, pathExpect_def, mul_add, mul_left_comm, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← pathExpect_def]
    change (1 - γ) * ((199 / 200 : ℝ) * G m) + (γ / 2) * ((199 / 200 : ℝ) * P m) = _
    rw [show G m = _ from ih, hP_eq m]
    ring

private lemma unrestricted_mem_lower_bound {q : ℝ}
    (law : UniformQMemLaw 2 q)
    (hlaw : law.prob =
      (svrgMemLaw (n := 2) (q := 1 / 100) (by decide) (by norm_num) (by norm_num)).prob)
    (st : ∀ m : ℕ, (Fin m → Fin 2 × Finset (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ) (hγ_eq : γ = 1 / 606) (yStar : EuclideanSpace ℝ (Fin 2)) (hyStar : yStar = 0)
    (hG : ∀ m : ℕ,
      pathExpect law.prob m (fun ωPath ↦
        if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0) =
        (199 / 200 : ℝ) ^ m * ((1 / 2 : ℝ) * (1 - (1 - γ) ^ m))) :
    (625 / 249218 : ℝ) ≤
      pathExpect law.prob (99 + 1) (fun ωPath ↦ ‖(st (99 + 1) ωPath).1 - yStar‖ ^ 2) := by
  subst hyStar
  let P (m : ℕ) : ℝ :=
    pathExpect law.prob m (fun ωPath ↦ if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0)
  let G (m : ℕ) : ℝ :=
    pathExpect law.prob m (fun ωPath ↦
      if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0)
  have hP_eq (m : ℕ) : P m = (199 / 200 : ℝ) ^ m := by
    have heq := svrgMemLaw_pathExpect_allEmpty_const (n := 2) (q := 1 / 100) (by decide)
      (by norm_num) (by norm_num) m
    dsimp only [P]; rw [hlaw]; norm_num at heq ⊢; exact heq
  have hjensen (m : ℕ) :
      P m * ((1 / 2 : ℝ) * (1 - (1 - γ) ^ m)) ^ 2 ≤
        pathExpect law.prob m (fun ωPath ↦ ‖(st m ωPath).1 - 0‖ ^ 2) := by
    have hnn : 0 ≤ pathExpect law.prob m (fun ωPath ↦
        if ∀ k : Fin m, (ωPath k).2 = ∅ then (P m * (-(st m ωPath).1 1) - G m) ^ 2 else 0) :=
      Finset.sum_nonneg fun ωPath _ ↦
        mul_nonneg (pathProb_nonneg law.prob_nonneg m ωPath)
          (by dsimp only; split_ifs <;> positivity)
    have hexpand (ωPath : Fin m → Fin 2 × Finset (Fin 2)) :
        (if ∀ k : Fin m, (ωPath k).2 = ∅ then (P m * (-(st m ωPath).1 1) - G m) ^ 2 else 0) =
          P m ^ 2 * (if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) -
            2 * P m * G m *
              (if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0) +
            G m ^ 2 * (if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0) := by
      split_ifs <;> ring
    simp_rw [hexpand] at hnn
    rw [pathExpect_def] at hnn
    have hsplit : ∑ ωPath : Fin m → Fin 2 × Finset (Fin 2), pathProb law.prob m ωPath *
        (P m ^ 2 * (if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) -
          2 * P m * G m *
            (if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0) +
          G m ^ 2 * (if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0)) =
        P m ^ 2 * pathExpect law.prob m (fun ωPath ↦
            if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) -
          2 * P m * G m * G m + G m ^ 2 * P m := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ ωPath : Fin m → Fin 2 × Finset (Fin 2),
          pathProb law.prob m ωPath * (P m ^ 2 *
            (if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0)) =
          P m ^ 2 * pathExpect law.prob m (fun ωPath ↦
            if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) := by
        rw [pathExpect_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have s2 : ∑ ωPath : Fin m → Fin 2 × Finset (Fin 2),
          pathProb law.prob m ωPath * (2 * P m * G m *
            (if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0)) =
          2 * P m * G m * G m := by
        rw [show 2 * P m * G m * G m = (2 * P m * G m) * pathExpect law.prob m (fun ωPath ↦
            if ∀ k : Fin m, (ωPath k).2 = ∅ then -(st m ωPath).1 1 else 0) from rfl,
          pathExpect_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have s3 : ∑ ωPath : Fin m → Fin 2 × Finset (Fin 2),
          pathProb law.prob m ωPath * (G m ^ 2 *
            (if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0)) =
          G m ^ 2 * P m := by
        rw [show G m ^ 2 * P m = G m ^ 2 * pathExpect law.prob m (fun ωPath ↦
            if ∀ k : Fin m, (ωPath k).2 = ∅ then (1 : ℝ) else 0) from rfl,
          pathExpect_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [s1, s2, s3]
    rw [hsplit] at hnn
    have hP_pos : 0 < P m := by rw [hP_eq]; positivity
    have hfact : P m * (P m * pathExpect law.prob m (fun ωPath ↦
        if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) -
        G m ^ 2) ≥ 0 := by linarith only [hnn]
    have hcs : G m ^ 2 ≤ P m * pathExpect law.prob m (fun ωPath ↦
        if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) :=
      sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hP_pos).1 hfact)
    rw [show G m = _ from hG m, ← hP_eq m, mul_pow, pow_two (P m), mul_assoc] at hcs
    have hdiv := (mul_le_mul_iff_of_pos_left hP_pos).1 hcs
    have hle_norm : pathExpect law.prob m (fun ωPath ↦
        if ∀ k : Fin m, (ωPath k).2 = ∅ then ((st m ωPath).1 1) ^ 2 else 0) ≤
        pathExpect law.prob m (fun ωPath ↦ ‖(st m ωPath).1 - 0‖ ^ 2) := by
      refine pathExpect_mono law.prob_nonneg m fun ωPath ↦ ?_
      split_ifs
      · rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((st m ωPath).1 0)]
      · positivity
    exact hdiv.trans hle_norm
  have hP100 : (1 / 2 : ℝ) ≤ P (99 + 1) := by
    rw [hP_eq]
    have h1 : 1 + ((99 + 1 : ℕ) : ℝ) * (-(1 / 200 : ℝ)) ≤ (1 + (-(1 / 200 : ℝ))) ^ (99 + 1) :=
      one_add_mul_le_pow (by norm_num) (99 + 1)
    rw [show (1 : ℝ) + -(1 / 200 : ℝ) = 199 / 200 by norm_num] at h1
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1 + ((99 + 1 : ℕ) : ℝ) * (-(1 / 200 : ℝ))).trans h1
  have hγ100 : (1 - γ) ^ (99 + 1) ≤ 303 / 353 := by
    have h1 : 1 + ((99 + 1 : ℕ) : ℝ) * γ ≤ (1 + γ) ^ (99 + 1) :=
      one_add_mul_le_pow (by rw [hγ_eq]; norm_num) (99 + 1)
    have h2 : (1 - γ) ^ (99 + 1) * (1 + γ) ^ (99 + 1) ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by rw [hγ_eq]; norm_num) (by rw [hγ_eq]; norm_num)
    have h1' : (353 / 303 : ℝ) ≤ (1 + γ) ^ (99 + 1) := by
      have hlin : (353 / 303 : ℝ) ≤ 1 + ((99 + 1 : ℕ) : ℝ) * γ := by rw [hγ_eq]; norm_num
      exact hlin.trans h1
    have h3 : (1 - γ) ^ (99 + 1) * (353 / 303 : ℝ) ≤ 1 := by
      have hpos : 0 ≤ (1 - γ) ^ (99 + 1) := pow_nonneg (by rw [hγ_eq]; norm_num) _
      exact (mul_le_mul_of_nonneg_left h1' hpos).trans h2
    linarith only [h3]
  have hsq : ((1 / 2 : ℝ) * (50 / 353 : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) * (1 - (1 - γ) ^ (99 + 1))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hγ100]) 2
  have hcomb : (625 / 249218 : ℝ) ≤ P (99 + 1) * ((1 / 2 : ℝ) * (1 - (1 - γ) ^ (99 + 1))) ^ 2 :=
    calc (625 / 249218 : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (50 / 353 : ℝ)) ^ 2 := by norm_num
      _ ≤ P (99 + 1) * ((1 / 2 : ℝ) * (50 / 353 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hP100 (sq_nonneg _)
      _ ≤ P (99 + 1) * ((1 / 2 : ℝ) * (1 - (1 - γ) ^ (99 + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by rw [hP_eq]; positivity)
  exact hcomb.trans (hjensen (99 + 1))

/-- **Counterexample to Theorem 3 (Appendix C.2, `index.tex:1703`, and
`linear_convergence_at_step`) without `hinit`.**
On `EuclideanSpace ℝ (Fin 2)` with `n = 2`, `q = 1 / 100`, `svrgMemLaw`, `T = ![{0}, {0, 1}]`
(`maxReweight T = 2`), `ψ_i(x) = (1 / 2) (x 0)^2` (`μψ = 0`, `Lψ = 200`),
`ω(x) = (1 / 2) ‖x‖^2` (`μω = 1`, `Lω = 1`, `Lf = 202`, `γ = 1 / 606`), `g = h = 0`,
`y_0 = yStar = xStar = 0`, `init.2 = ![e1, 0]` (`e1 = ![0, 1]` outside `T 0 = {0}`), and
`t = 99`: all Theorem 3 hypotheses except `hinit` hold, yet weighted Jensen over all-empty SVRG
tapes yields `E[‖y_{100} - yStar‖^2] = E[‖z_{100} - xStar‖^2] ≥ 625 / 249218 ≈ 0.0025078`,
exceeding `(1 - ρ)^{100} * (V_0 / c)`, `(1 - ρ)^{100} * ((dMax / c) * V_0)`,
`(1 - ρ)^{99} * ((dMax / c) * V_0)`, `(1 - ρ)^{100} * (dMax * V_0)`, and
`(1 - ρ)^{99} * (dMax * V_0)` (since `(dMax / c) * V_0 = 15125 / 9272709 ≈ 0.0016311` and
`dMax * V_0 = 1 / 404 ≈ 0.0024752`). -/
theorem exists_counterexample_linear_convergence_unrestricted_mem :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let q : ℝ := 1 / 100
    let law := svrgMemLaw (n := 2) (q := q) (by decide) (by norm_num [q]) (by norm_num [q])
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let dψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![x 0, 0]
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let hReal : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let dh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let μψ : ℝ := 0; let μω : ℝ := 1
    let Lψ : ℝ := 200; let Lω : ℝ := 1; let Lh : ℝ := 0
    let Lf := Lψ + maxReweight T * Lω
    let μ := μψ + μω
    let γ := 1 / (3 * Lf)
    let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let init : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      (0, ![WithLp.toLp 2 ![0, 1], 0])
    let D := reweightMatrix blockOf T
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx D⁻¹ γ h yStar
    let dMax := maxReweight T
    let δ := 1 + Lh / (3 * Lf)
    let κ := Lf / μ
    let ρ := min (q / (4 * (2 : ℝ))) (1 / (3 * dMax ^ 3 * δ ^ 2 * κ))
    let c := q / (2 * γ * (1 - γ * μ) * (2 : ℝ))
    let m0 (j : Fin 2) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    0 < q ∧
      maxReweight T = 2 ∧
      IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧
      IsProperConvexLSC g ∧
      IsProperConvexLSC h ∧
      HasRelintQualification g h ∧
      IsBlockSeparableSubdiff blockOf g ∧
      0 < μ ∧
      (∀ i : Fin 2, StrongConvexOn Set.univ μψ (ψ i)) ∧
      StrongConvexOn Set.univ μω ω ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      ConvexOn ℝ Set.univ hReal ∧
      TauCeti.HasLipschitzGrad Lh hReal dh ∧
      tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      0 < ρ ∧ ρ < 1 ∧
      (1 - ρ) ^ (99 + 1) * (V0 / c) <
        pathExpect law.prob (99 + 1) (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init (99 + 1) ωPath).1 - yStar‖ ^ 2) ∧
      (1 - ρ) ^ (99 + 1) * ((dMax / c) * V0) <
        pathExpect law.prob (99 + 1) (fun ωPath ↦
          ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (99 + 1) ωPath).1 -
            xStar‖ ^ 2) ∧
      (1 - ρ) ^ 99 * ((dMax / c) * V0) <
        pathExpect law.prob (99 + 1) (fun ωPath ↦
          ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (99 + 1) ωPath).1 -
            xStar‖ ^ 2) ∧
      (1 - ρ) ^ (99 + 1) * (dMax * V0) <
        pathExpect law.prob (99 + 1) (fun ωPath ↦
          ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (99 + 1) ωPath).1 -
            xStar‖ ^ 2) ∧
      (1 - ρ) ^ 99 * (dMax * V0) <
        pathExpect law.prob (99 + 1) (fun ωPath ↦
          ‖scaledProx D⁻¹ γ h (vrtosSparseIter blockOf T dψ dω g h γ init (99 + 1) ωPath).1 -
            xStar‖ ^ 2) := by
  intro blockOf T q law ψ ω dψ dω g hReal dh μψ μω Lψ Lω Lh Lf μ γ yStar init D h xStar
    dMax δ κ ρ c m0 V0
  have hd0 : blockInvFreq T 0 = 1 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ T i) = Finset.univ
      by ext i; fin_cases i <;> simp [T]]
    simp
  have hd1 : blockInvFreq T 1 = 2 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ T i) = {1} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hdMax : maxReweight T = 2 := by
    rw [maxReweight_def, dite_eq_left Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · fin_cases b
      · exact hd0.le.trans (by norm_num)
      · exact hd1.le
    · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
  have hLf_eq : Lf = 202 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hγ_eq : γ = 1 / 606 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨1, by fin_cases b <;> simp [T]⟩⟩
    fin_cases i <;>
      · ext c₀; rw [blockProj_toEuclideanLin_apply]; fin_cases c₀ <;> simp [T, blockOf, dψ]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := by
    simpa only [one_smul] using
      TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_sc : StrongConvexOn Set.univ μω ω := by
    simpa only [ω, μω, one_div] using
      TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  have hω_conv : ConvexOn ℝ Set.univ ω :=
    hω_sc.convexOn fun r ↦ mul_nonneg (by norm_num [μω]) (sq_nonneg r)
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω := by
    refine ⟨hω_smooth.hasFDerivAt, fun b x ↦ (1 / 2 : ℝ) * (x b) ^ 2, fun b x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases b <;> simp [blockOf]
    · simp only [ω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
  have hg : IsProperConvexLSC g :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  have hh_conv : ConvexOn ℝ Set.univ hReal := convexOn_const (0 : ℝ) convex_univ
  have hh_smooth : TauCeti.HasLipschitzGrad Lh hReal dh := hasLipschitzGrad_const_zero
  have hh : IsProperConvexLSC h := isProperConvexLSC_of_real_smooth hh_conv hh_smooth
  have hqual : HasRelintQualification g h := by
    rw [hasRelintQualification_iff,
      show {x : EuclideanSpace ℝ (Fin 2) | g x ≠ ⊤} = Set.univ from
        Set.eq_univ_iff_forall.2 (fun _ ↦ by simp [g]),
      show {x : EuclideanSpace ℝ (Fin 2) | h x ≠ ⊤} = Set.univ from
        Set.eq_univ_iff_forall.2 (fun _ ↦ by simp [h])]
    exact ⟨0, interior_subset_intrinsicInterior (by simp),
      interior_subset_intrinsicInterior (by simp)⟩
  have hg_sep : IsBlockSeparableSubdiff blockOf g := isBlockSeparableSubdiff_zero blockOf
  have hψ_sc : ∀ i : Fin 2, StrongConvexOn Set.univ μψ (ψ i) := by
    intro _; refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    dsimp only [μψ]; rw [zero_div, zero_mul, mul_zero, sub_zero]
    simp only [ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
  have hψ_smooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have hp0 (x : EuclideanSpace ℝ (Fin 2)) : p0 x = x 0 := by
      simp [p0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have h1 : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (ψ i) (dψ i) := fun _ ↦ by
      refine ⟨zero_le_one, fun x ↦ ?_, fun x w ↦ ?_⟩
      · simp only [ψ, dψ]
        have hd := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
        simpa only [hp0] using hd.congr_fderiv
          (by ext v; simp [hp0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      · simp only [dψ, one_mul]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (x 1 - w 1)]
    exact fun i ↦ hasLipschitzGrad_mono (by norm_num [Lψ]) (h1 i)
  have hdψ0 (i : Fin 2) : dψ i 0 = 0 := by ext c₀; fin_cases c₀ <;> simp [dψ]
  have hsg0 : smoothGrad dψ dω 0 = 0 := by
    ext c₀; fin_cases c₀ <;> simp [smoothGrad_def, TauCeti.finiteSumGrad_def, hdψ0, dω]
  have hDinv_pos : D⁻¹.PosDef := posDef_reweightMatrix_inv blockOf hcov.2
  have hprox_zero (w : EuclideanSpace ℝ (Fin 2)) :
      scaledProx D⁻¹ γ (fun _ ↦ (0 : EReal)) w = w := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential hDinv_pos hγ_pos hg.1 hg.2.1 hg.2.2]
    change _ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ ((0 : ℝ) : EReal)) w
    rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
      (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL w)]
    simp
  have hxStar : xStar = 0 := by
    dsimp only [xStar]; rw [show h = fun _ ↦ (0 : EReal) from rfl, hprox_zero]
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_def, show g = fun _ ↦ (0 : EReal) from rfl, show h = fun _ ↦ (0 : EReal) from rfl]
    dsimp only
    rw [hprox_zero yStar, show yStar = 0 from rfl, hsg0, map_zero, smul_zero, sub_self, smul_zero,
      sub_self, hprox_zero 0, add_zero]
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ, q, δ, κ, dMax, μ, μψ, μω, Lh]; rw [hdMax, hLf_eq]; norm_num
  have hρ_lt : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num [q])
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.2 hρ_lt.le
  have h1ρ_le : 1 - ρ ≤ 1 := by linarith only [hρ_pos]
  have hc_val : c = 91809 / 60500 := by
    dsimp only [c, q, μ, μψ, μω]; rw [hγ_eq]; norm_num
  have hV0_val : V0 = 1 / 808 := by
    have hm00 : m0 0 = 1 / 404 := by
      have hn1 : ‖init.2 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [init]
      dsimp only [m0]; rw [hxStar, hdψ0 0, sub_zero, hLf_eq, hn1]; norm_num
    have hm01 : m0 1 = 0 := by simp [m0, init, hxStar, hdψ0 1]
    have hH0 : lyapunovH m0 = 1 / 808 := by
      rw [lyapunovH_def, Fin.sum_univ_two, hm00, hm01]; norm_num
    dsimp only [V0]; rw [lyapunovVal_def, show init.1 = 0 from rfl, show yStar = 0 from rfl,
      sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, hH0]
  have hD_diag : D = Matrix.diagonal (fun c₀ : Fin 2 ↦ if c₀ = 0 then (1 : ℝ) else 2) := by
    dsimp only [D]; rw [reweightMatrix_def]; ext a b
    fin_cases a <;> fin_cases b <;> simp [blockOf, hd0, hd1]
  have hmem_avg : memAvg init.2 = WithLp.toLp 2 ![0, 1 / 2] := by
    rw [memAvg_def, Fin.sum_univ_two]; ext c₀; fin_cases c₀ <;> simp [init]
  let st (m : ℕ) (ωPath : Fin m → Fin 2 × Finset (Fin 2)) :=
    vrtosSparseIter blockOf T dψ dω g h γ init m ωPath
  have hE100 : (625 / 249218 : ℝ) ≤
      pathExpect law.prob (99 + 1) (fun ωPath ↦ ‖(st (99 + 1) ωPath).1 - yStar‖ ^ 2) := by
    refine unrestricted_mem_lower_bound law (by dsimp only [law, q]) st γ hγ_eq yStar rfl
      fun m ↦ ?_
    dsimp only [law, q, st, blockOf, T, dψ, dω, g, init]
    rw [show h = fun _ ↦ (0 : EReal) from rfl]
    exact unrestricted_mem_G_eq γ hD_diag hmem_avg hprox_zero m
  have hz_eq_y :
      pathExpect law.prob (99 + 1) (fun ωPath ↦
        ‖scaledProx D⁻¹ γ h (st (99 + 1) ωPath).1 - xStar‖ ^ 2) =
      pathExpect law.prob (99 + 1) (fun ωPath ↦ ‖(st (99 + 1) ωPath).1 - yStar‖ ^ 2) := by
    refine Finset.sum_congr rfl fun ωPath _ ↦ ?_
    dsimp only
    rw [show h = fun _ ↦ (0 : EReal) from rfl, hprox_zero, hxStar, show yStar = 0 from rfl]
  have hDmaxV0 : dMax * V0 = 1 / 404 := by dsimp only [dMax]; rw [hdMax, hV0_val]; norm_num
  have hdMaxcV0 : (dMax / c) * V0 = 15125 / 9272709 := by
    dsimp only [dMax]; rw [hdMax, hc_val, hV0_val]; norm_num
  have hVc_lt : V0 / c < (dMax / c) * V0 := by
    dsimp only [dMax]; rw [hc_val, hV0_val, hdMax]; norm_num
  have hpow100_le : (1 - ρ) ^ (99 + 1) ≤ 1 := pow_le_one₀ h1ρ_nn h1ρ_le
  have hpow99_le : (1 - ρ) ^ 99 ≤ 1 := pow_le_one₀ h1ρ_nn h1ρ_le
  have hdMaxcV0_nn : 0 ≤ (dMax / c) * V0 := by rw [hdMaxcV0]; norm_num
  have hDmaxV0_nn : 0 ≤ dMax * V0 := by rw [hDmaxV0]; norm_num
  have hVc_nn : 0 ≤ V0 / c := by rw [hc_val, hV0_val]; norm_num
  have hlt1 : (dMax / c) * V0 < 625 / 249218 := by rw [hdMaxcV0]; norm_num
  have hlt2 : dMax * V0 < 625 / 249218 := by rw [hDmaxV0]; norm_num
  have hlt0 : V0 / c < 625 / 249218 := lt_trans hVc_lt hlt1
  refine ⟨by norm_num [q], hdMax, hcov, hω_sep, hg, hh, hqual, hg_sep, by norm_num [μ, μψ, μω],
    hψ_sc, hω_sc, hψ_smooth, hω_smooth, hh_conv, hh_smooth, htos, hρ_pos, hρ_lt, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact (lt_of_le_of_lt (mul_le_of_le_one_left hVc_nn hpow100_le) hlt0).trans_le hE100
  · rw [hz_eq_y]
    exact (lt_of_le_of_lt (mul_le_of_le_one_left hdMaxcV0_nn hpow100_le) hlt1).trans_le hE100
  · rw [hz_eq_y]
    exact (lt_of_le_of_lt (mul_le_of_le_one_left hdMaxcV0_nn hpow99_le) hlt1).trans_le hE100
  · rw [hz_eq_y]
    exact (lt_of_le_of_lt (mul_le_of_le_one_left hDmaxV0_nn hpow100_le) hlt2).trans_le hE100
  · rw [hz_eq_y]
    exact (lt_of_le_of_lt (mul_le_of_le_one_left hDmaxV0_nn hpow99_le) hlt2).trans_le hE100

end ErrataAndWitness

end Papers.arxiv_1806_07294

end

end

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

public import Papers.arxiv_1806_07294.SparseSublinear

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Sparse Sublinear Convergence Counterexamples and Non-Vacuity Witness

Provides concrete counterexamples to:
1. the doubly-divided radical `√(C₀ / (L_f * q * (t + 1)))` in Theorem 2
   (Eq. (9), `index.tex:616–618, 1944`),
2. the one-step Lyapunov inequalities `stepExpect_sparse_sublinear_lyapunov[_weighted]` without the
   support-initialization restriction `hα`, and
3. Theorem 2 (`sparse_sublinear_convergence_at_step`) without the initial-memory support restriction
   `hinit`,

together with a joint intended-domain non-vacuity witness instantiating
`sparse_sublinear_convergence_at_step` on a 2-dimensional non-strongly-convex problem with
non-smooth `ℓ₁` and fused-difference penalties and non-uniform block reweighting.

## Main declarations

* `exists_counterexample_sparse_sublinear_printed_rhs`: 1-dimensional `n = 1` counterexample to
  the doubly-divided expression `√(C_0 / (L_f * q * (t + 1)))` in `index.tex:616–618, 1944`.
* `exists_nontrivial_sparse_sublinear_witness`: joint non-vacuity witness instantiating Theorem 2
  on a 2-dimensional non-strongly-convex problem with non-smooth `ℓ₁` and fused-difference
  penalties and non-uniform block cover `T = ![{0}, {0, 1}]`.
* `exists_counterexample_sparse_sublinear_lyapunov_unrestricted_mem`: `n = 4` SAGA counterexample
  refuting the one-step Lyapunov inequalities without `hα`.
* `exists_counterexample_sparse_sublinear_unrestricted_mem`: `n = 2000` SVRG counterexample
  refuting both the squared and expected-norm bounds of Theorem 2 at `t = 80000` when initial
  memory `init.2` is unrestricted (`index.tex:354, 1325, 2182`).

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v1`):
Theorem 2 (`index.tex:613–622, 1939–2008`).

## Formalization notes

* **Duplicate division by `L_f * q * (t + 1)` in Theorem 2
  (Eq. (9), `index.tex:616–618, 1944`)**: `C_0` already includes division by `L_f * q * (t + 1)`, so
  dividing a second time under the square root yields a false bound, refuted by
  `exists_counterexample_sparse_sublinear_printed_rhs`.
* **Initial memory support restriction (`index.tex:354, 613–622, 1325, 2182`)**: Algorithm 2 and
  Theorem 2 leave `α_0` unrestricted in `ℝ^{n×p}`, yet off-support initial memory violates both the
  one-step Lyapunov inequalities and both residual bounds of Theorem 2, as witnessed by
  `exists_counterexample_sparse_sublinear_lyapunov_unrestricted_mem` and
  `exists_counterexample_sparse_sublinear_unrestricted_mem`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

section ErrataAndWitness

private lemma hasLipschitzGrad_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : E ↦ (0 : ℝ)) fun _ ↦ 0 :=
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

private lemma hasRelintQualification_of_ne_top {ι : Type*} [Fintype ι]
    {g h : EuclideanSpace ℝ ι → EReal} (hg : ∀ x, g x ≠ ⊤) (hh : ∀ x, h x ≠ ⊤) :
    HasRelintQualification g h := by
  rw [hasRelintQualification_iff,
    show {x : EuclideanSpace ℝ ι | g x ≠ ⊤} = Set.univ from Set.eq_univ_iff_forall.2 hg,
    show {x : EuclideanSpace ℝ ι | h x ≠ ⊤} = Set.univ from Set.eq_univ_iff_forall.2 hh]
  exact ⟨0, interior_subset_intrinsicInterior (by simp),
    interior_subset_intrinsicInterior (by simp)⟩

private lemma scaledProx_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ}
    (hγ : 0 < γ) (w : EuclideanSpace ℝ ι) :
    scaledProx (1 : Matrix ι ι ℝ) γ (fun _ ↦ (0 : EReal)) w = w := by
  have hz : IsProperConvexLSC (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  symm
  rw [eq_scaledProx_iff_mem_subdifferential Matrix.PosDef.one hγ hz.1 hz.2.1 hz.2.2]
  rw [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
      (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL w)]
  simp

/-- **Counterexample to the doubly-divided `√(C_0 / (L_f * q * (t + 1)))` bound in
Theorem 2 (Eq. (9), `index.tex:616–618, 1944`).**
On `EuclideanSpace ℝ (Fin 1)` with `n = 1`, `sagaMemLaw`, `ψ_0(x) = 500 ‖x‖²` (`L_f = 1000`),
`ω = g = h = 0`, `γ = 1 / 3000`, `y_0 = 1`, `α_0 = 0`, and `t = 1`: all theorem hypotheses
hold, `C_0(1) = 5`, and `√(C_0(1) / (L_f * q * (1 + 1))) = 1 / 20`, whereas the expected operator
residual norm is `1 / 3` at `k = 0` and `2 / 9` at `k = 1`, giving `min_{k ≤ 1} = 2 / 9 > 1 / 20`.
-/
theorem exists_counterexample_sparse_sublinear_printed_rhs :
    let blockOf : Fin 1 → Fin 1 := id
    let T : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    let law := sagaMemLaw (n := 1) Nat.one_pos
    let ψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (500 : ℝ) * ‖x‖ ^ 2
    let ω : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1000 : ℝ) • x
    let dω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
    let Lψ : ℝ := 1000; let Lω : ℝ := 0
    let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf)
    let D := reweightMatrix blockOf T
    let yStar : EuclideanSpace ℝ (Fin 1) := 0
    let init : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      (WithLp.toLp 2 ![1], fun _ ↦ 0)
    let dMax := maxReweight T
    let c := 2 * Lf * 1 / 1
    let xStar := scaledProx D⁻¹ γ h yStar
    let m0 (j : Fin 1) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    let C0 (t : ℕ) := (5 * dMax * 1 / (Lf * 1 * ((t : ℝ) + 1))) * V0
    1 ≤ (1 : ℕ) ∧ 0 < Lf ∧ IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧ IsProperConvexLSC g ∧ IsProperConvexLSC h ∧
      HasRelintQualification g h ∧ IsBlockSeparableSubdiff blockOf g ∧
      (∀ i : Fin 1, ConvexOn ℝ Set.univ (ψ i)) ∧ ConvexOn ℝ Set.univ ω ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧ tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      (∀ j : Fin 1, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) ∧
      Real.sqrt (C0 1 / (Lf * 1 * ((1 : ℝ) + 1))) <
        (Finset.range (1 + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos 1)⟩ (fun k ↦
          pathExpect law.prob k (fun ωPath ↦
            ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
              tosMap D γ (smoothGrad dψ dω) g h
                (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖)) := by
  intro blockOf T law ψ ω dψ dω g h Lψ Lω Lf γ D yStar init dMax c xStar m0 V0 C0
  have hdMax : dMax = 1 := maxReweight_univ Nat.one_pos
  have hD : D = 1 := reweightMatrix_univ Nat.one_pos blockOf
  have hLf_eq : Lf = 1000 := by
    dsimp only [Lf, Lψ, Lω]; rw [maxReweight_univ Nat.one_pos]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hγ_eq : γ = 1 / 3000 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i z ↦ ?_, fun b ↦ ⟨0, Finset.mem_univ b⟩⟩
    rw [blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω :=
    ⟨hasLipschitzGrad_const_zero.hasFDerivAt, fun _ _ ↦ 0, fun _ _ ↦ rfl,
      fun _ ↦ by simp [ω]⟩
  have hg : IsProperConvexLSC g :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  have hh : IsProperConvexLSC h := hg
  have hqual : HasRelintQualification g h :=
    hasRelintQualification_of_ne_top (fun _ ↦ by simp [g]) (fun _ ↦ by simp [h])
  have hg_sep : IsBlockSeparableSubdiff blockOf g := isBlockSeparableSubdiff_zero blockOf
  have hψ_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (ψ i) := fun _ ↦
    (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 1)) (1000 : ℝ)).convexOn
      (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r)) |> fun hc ↦ by
      simpa only [ψ, show (1000 : ℝ) / 2 = 500 by norm_num] using hc
  have hω_conv : ConvexOn ℝ Set.univ ω := convexOn_const (0 : ℝ) convex_univ
  have hψ_smooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := fun _ ↦ by
    simpa only [ψ, dψ, Lψ, show (1000 : ℝ) / 2 = 500 by norm_num] using
      TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 1))
        (by norm_num : (0 : ℝ) ≤ 1000)
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := hasLipschitzGrad_const_zero
  have hsg (y : EuclideanSpace ℝ (Fin 1)) : smoothGrad dψ dω y = (1000 : ℝ) • y := by
    simp [smoothGrad_def, TauCeti.finiteSumGrad_def, dψ, dω]
  have htos_pt (y : EuclideanSpace ℝ (Fin 1)) :
      tosMap D γ (smoothGrad dψ dω) g h y = (2 / 3 : ℝ) • y := by
    rw [tosMap_def, hD, inv_one]; dsimp only [g, h]
    rw [scaledProx_one_zero hγ_pos y, hsg, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, scaledProx_one_zero hγ_pos]
    rw [show y - y + ((2 : ℝ) • y - y - γ • (1000 : ℝ) • y) = (2 / 3 : ℝ) • y by
      rw [hγ_eq, smul_smul]; ext a
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [htos_pt, show yStar = 0 from rfl, smul_zero]
  have hinit : ∀ j : Fin 1, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j :=
    fun j ↦ by simp [init]
  have hxStar : xStar = 0 := by
    dsimp only [xStar]; rw [hD, inv_one]; exact scaledProx_one_zero hγ_pos yStar
  have hinit_norm : ‖init.1‖ = 1 := by
    have hsq : ‖init.1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [init]
    nlinarith [norm_nonneg init.1]
  have hlhs : Real.sqrt (C0 1 / (Lf * 1 * ((1 : ℝ) + 1))) = 1 / 20 := by
    have hc_val : c = 2000 := by dsimp only [c]; rw [hLf_eq]; norm_num
    have hy0 : ‖init.1 - yStar‖ ^ 2 = 1 := by
      rw [show yStar = 0 from rfl, sub_zero, hinit_norm, one_pow]
    have hm0_val : m0 0 = 0 := by simp [m0, init, hxStar, dψ]
    have hH0 : lyapunovH m0 = 0 := by simp [lyapunovH_def, hm0_val]
    have hV0_val : V0 = 2000 := by
      dsimp only [V0]; rw [lyapunovVal_def, hc_val, hy0, hH0]; norm_num
    have hC0_val : C0 1 = 5 := by
      dsimp only [C0]; rw [hdMax, hLf_eq, hV0_val]; norm_num
    rw [hC0_val, hLf_eq, show (5 : ℝ) / (1000 * 1 * ((1 : ℝ) + 1)) = (1 / 20 : ℝ) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hk0 : pathExpect law.prob 0 (fun ωPath ↦
      ‖(vrtosSparseIter blockOf T dψ dω g h γ init 0 ωPath).1 -
        tosMap D γ (smoothGrad dψ dω) g h
          (vrtosSparseIter blockOf T dψ dω g h γ init 0 ωPath).1‖) = 1 / 3 := by
    rw [pathExpect_zero, vrtosSparseIter_zero, htos_pt,
      show init.1 - (2 / 3 : ℝ) • init.1 = (1 / 3 : ℝ) • init.1 by
        ext a; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      norm_smul, Real.norm_of_nonneg (by norm_num), hinit_norm, mul_one]
  have hk1 : pathExpect law.prob 1 (fun ωPath ↦
      ‖(vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 -
        tosMap D γ (smoothGrad dψ dω) g h
          (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1‖) = 2 / 9 := by
    have hpt (ωPath : Fin 1 → Fin 1 × Finset (Fin 1)) :
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 -
          tosMap D γ (smoothGrad dψ dω) g h
            (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1‖ = 2 / 9 := by
      have hv0 : vrtosGradEst blockOf T dψ dω init.1 init.2 0 = (1000 : ℝ) • init.1 := by
        dsimp only [T, dψ, dω]; rw [vrtosGradEst_univ Nat.one_pos]; simp [memAvg_def, init]
      have hy1 : (vrtosSparseIter blockOf T dψ dω g h γ init 1 ωPath).1 =
          (2 / 3 : ℝ) • init.1 := by
        rw [vrtosSparseIter_succ, vrtosSparseStep_def]; dsimp only; dsimp only [T]
        rw [show vrtosSparseIter blockOf (fun _ ↦ Finset.univ) dψ dω g h γ init 0
            (fun k ↦ ωPath k.castSucc) = init from rfl,
          ← show D = reweightMatrix blockOf (fun _ ↦ Finset.univ) from rfl,
          hD, inv_one, scaledProx_one_zero hγ_pos init.1, Fin.eq_zero (ωPath (Fin.last 0)).1,
          hv0, scaledProx_one_zero hγ_pos, blockProj_univ, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply]
        rw [show init.1 + ((2 : ℝ) • init.1 - init.1 - γ • (1000 : ℝ) • init.1 - init.1) =
            (2 / 3 : ℝ) • init.1 by
          rw [hγ_eq, smul_smul]; ext a
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      rw [hy1, htos_pt,
        show (2 / 3 : ℝ) • init.1 - (2 / 3 : ℝ) • (2 / 3 : ℝ) • init.1 =
            (2 / 9 : ℝ) • init.1 by
          ext a; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_of_nonneg (by norm_num), hinit_norm, mul_one]
    simp_rw [hpt, pathExpect_def, ← Finset.sum_mul, sum_pathProb_eq_one law.sum_prob_eq_one 1,
      one_mul]
  refine ⟨le_rfl, hLf_pos, hcov, hω_sep, hg, hh, hqual, hg_sep, hψ_conv, hω_conv, hψ_smooth,
    hω_smooth, htos, hinit, ?_⟩
  rw [hlhs]
  refine (Finset.lt_inf'_iff _).2 fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  interval_cases k
  · rw [hk0]; norm_num
  · rw [hk1]; norm_num

/-- **Joint intended-domain non-vacuity witness for `sparse_sublinear_convergence_at_step`.**
Instantiates all hypotheses jointly on `EuclideanSpace ℝ (Fin 2)` with non-uniform block cover
`T = ![{0}, {0, 1}]` (`maxReweight T = 2`), non-strongly-convex `ψ_i(x) = (x 0)²`, `ω = 0`,
non-smooth `ℓ₁` penalty `g(x) = |x 0| + |x 1|`, and non-smooth, non-coordinate-separable
fused-difference penalty `h(x) = |x 0 - x 1|`. -/
theorem exists_nontrivial_sparse_sublinear_witness :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let law := sagaMemLaw (n := 2) (by decide)
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (x 0) ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let dψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![2 * x 0, 0]
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0 - x 1| : ℝ) : EReal)
    let Lψ : ℝ := 2; let Lω : ℝ := 0
    let D := reweightMatrix blockOf T
    let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf)
    let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let init : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.toLp 2 ![1, -1], fun _ ↦ 0)
    maxReweight T = 2 ∧ 0 < Lf ∧ IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧ IsProperConvexLSC g ∧
      IsProperConvexLSC h ∧ HasRelintQualification g h ∧ IsBlockSeparableSubdiff blockOf g ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (ψ i)) ∧
      ConvexOn ℝ Set.univ ω ∧ (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧ tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      (∀ j : Fin 2, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) ∧
      ∀ t : ℕ,
        (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩ (fun k ↦
          pathExpect law.prob k (fun ωPath ↦
            ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
              tosMap D γ (smoothGrad dψ dω) g h
                (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2)) ≤
          40 / ((t : ℝ) + 1) ∧
        (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩ (fun k ↦
          pathExpect law.prob k (fun ωPath ↦
            ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
              tosMap D γ (smoothGrad dψ dω) g h
                (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖)) ≤
          Real.sqrt (40 / ((t : ℝ) + 1)) := by
  intro blockOf T law ψ ω dψ dω g h Lψ Lω D Lf γ yStar init
  have hd0 : blockInvFreq T 0 = 1 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ T i) =
      Finset.univ by ext i; fin_cases i <;> simp [T]]
    simp
  have hd1 : blockInvFreq T 1 = 2 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ T i) = {1} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hdMax : maxReweight T = 2 := by
    rw [maxReweight_def]; split_ifs with hne
    · refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
      · fin_cases b
        · exact hd0.le.trans (by norm_num)
        · exact hd1.le
      · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
    · exact (hne Finset.univ_nonempty).elim
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨1, by fin_cases b <;> simp [T]⟩⟩
    dsimp only [T, blockOf, dψ]
    fin_cases i <;>
      · ext c
        rw [blockProj_toEuclideanLin_apply]
        fin_cases c <;> simp
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω :=
    ⟨hasLipschitzGrad_const_zero.hasFDerivAt, fun _ _ ↦ 0, fun _ _ ↦ rfl,
      fun _ ↦ by simp [ω]⟩
  have hgB (b : Fin 2) :
      IsProperConvexLSC (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x b| : ℝ) : EReal)) := by
    have hc : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x b|) :=
      ⟨convex_univ, fun u _ v _ a c ha hc _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])⟩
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
  have hh : IsProperConvexLSC h := by
    have hc : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - x 1|) :=
      ⟨convex_univ, fun u _ v _ a c ha hc _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show a * u 0 + c * v 0 - (a * u 1 + c * v 1) =
          a * (u 0 - u 1) + c * (v 0 - v 1) by ring]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])⟩
    exact ⟨TauCeti.isProper_coe _, by simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hc,
      (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous⟩
  have hqual : HasRelintQualification g h :=
    hasRelintQualification_of_ne_top (fun _ ↦ by simp [g]) (fun _ ↦ by simp [h])
  have hψ_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (ψ i) := fun _ ↦
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      dsimp only [ψ]; norm_num [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]⟩
  have hω_conv : ConvexOn ℝ Set.univ ω := convexOn_const (0 : ℝ) convex_univ
  have hψ_smooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have he0 (z : EuclideanSpace ℝ (Fin 2)) : e0 z = z 0 := by
      simp [e0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro _
    refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa only [ψ, he0] using ((e0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by
        ext v; simp [dψ, he0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
    · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num [Lψ]) (norm_nonneg _))
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [dψ, Lψ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg (x 1 - y 1)]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := hasLipschitzGrad_const_zero
  have hLf_eq : Lf = 2 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hγ_eq : γ = 1 / 6 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hDinv_pos : D⁻¹.PosDef := posDef_reweightMatrix_inv blockOf hcov.2
  have hg0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.subdifferential (innerₗ _) g 0 := by
    rw [show g = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1| : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [Fin.isValue, PiLp.zero_apply, abs_zero, add_zero, sub_zero, innerₗ_apply_apply,
      inner_zero_right]
    positivity
  have hh0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.subdifferential (innerₗ _) h 0 := by
    rw [show h = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0 - x 1| : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [Fin.isValue, PiLp.zero_apply, sub_zero, abs_zero, innerₗ_apply_apply,
      inner_zero_right, add_zero, abs_nonneg]
  have hprox_h0 : scaledProx D⁻¹ γ h yStar = 0 := by
    symm
    rw [eq_scaledProx_iff_mem_subdifferential hDinv_pos hγ_pos hh.1 hh.2.1 hh.2.2]
    dsimp only [yStar]; rw [sub_self, map_zero, smul_zero]; exact hh0
  have hprox_g0 : scaledProx D⁻¹ γ g 0 = 0 := by
    symm
    rw [eq_scaledProx_iff_mem_subdifferential hDinv_pos hγ_pos hg.1 hg.2.1 hg.2.2]
    simpa using hg0
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_def]; dsimp only
    have hsg0 : smoothGrad dψ dω 0 = 0 := by
      ext c; fin_cases c <;>
        simp [smoothGrad_def, TauCeti.finiteSumGrad_def, dψ, dω]
    rw [hprox_h0, show yStar = 0 from rfl, hsg0, map_zero, smul_zero, sub_zero, smul_zero,
      sub_zero, hprox_g0, add_zero]
  have hinit : ∀ j : Fin 2, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j :=
    fun j ↦ by simp [init]
  have hmain := sparse_sublinear_convergence_at_step law one_pos blockOf T ψ ω dψ dω g h
    hcov hω_sep hg hh hg_sep hψ_conv hω_conv hLf_pos hψ_smooth hω_smooth htos init hinit
  refine ⟨hdMax, hLf_pos, hcov, hω_sep, hg, hh, hqual, hg_sep, hψ_conv, hω_conv, hψ_smooth,
    hω_smooth, htos, hinit, fun t ↦ ?_⟩
  have ht := hmain t
  have hC0_eq :
      (5 * maxReweight T * (2 : ℝ) / ((Lψ + maxReweight T * Lω) * 1 * ((t : ℝ) + 1))) *
        lyapunovVal (2 * (Lψ + maxReweight T * Lω) * 1 / (2 : ℝ)) init.1 yStar
          (fun j ↦ (1 / (2 * (Lψ + maxReweight T * Lω))) *
            ‖init.2 j - dψ j (scaledProx (reweightMatrix blockOf T)⁻¹
              (1 / (3 * (Lψ + maxReweight T * Lω))) h yStar)‖ ^ 2) =
        40 / ((t : ℝ) + 1) := by
    have hLf' : Lψ + maxReweight T * Lω = 2 := hLf_eq
    have hxStar' : scaledProx (reweightMatrix blockOf T)⁻¹
        (1 / (3 * (Lψ + maxReweight T * Lω))) h yStar = 0 := hprox_h0
    have hy0 : ‖init.1 - yStar‖ ^ 2 = 2 := by
      rw [show yStar = 0 from rfl, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [init]
    have hm0' (j : Fin 2) : (1 / (2 * (Lψ + maxReweight T * Lω))) *
        ‖init.2 j - dψ j (scaledProx (reweightMatrix blockOf T)⁻¹
          (1 / (3 * (Lψ + maxReweight T * Lω))) h yStar)‖ ^ 2 = 0 := by
      rw [hxStar']
      have hzero : init.2 j - dψ j 0 = 0 := by
        ext c; fin_cases c <;> simp [init, dψ]
      rw [hzero, norm_zero]; norm_num
    rw [lyapunovVal_def, lyapunovH_def]
    simp_rw [hm0']
    rw [hLf', hdMax, hy0]
    field_simp; ring
  dsimp only [D, Lf, γ] at ht ⊢
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at ht
  rw [hC0_eq] at ht
  exact ht

private lemma svrgMemLaw_stepExpect_empty {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q)
    (hqn : q ≤ n) :
    stepExpect (svrgMemLaw hn hq0 hqn).prob (fun s ↦ if s.2 = ∅ then (1 : ℝ) else 0) =
      1 - q / (n : ℝ) := by
  rw [stepExpect_def, Fintype.sum_prod_type]
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h0 ↦ by
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h0 ▸ Finset.mem_univ _
    simp at hmem
  have hrow (i : Fin n) :
      ∑ J : Finset (Fin n), (svrgMemLaw hn hq0 hqn).prob (i, J) * (if J = ∅ then (1 : ℝ) else 0) =
        (1 - q / (n : ℝ)) / (n : ℝ) := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp [svrgMemLaw_prob, hne]
    · intro J _ hJ; simp [hJ]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.2 hn.ne']

private lemma svrgMemLaw_pathExpect_allEmpty {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q)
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
        exact svrgMemLaw_stepExpect_empty hn hq0 hqn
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

/-- **Counterexample to one-step Lyapunov decrease (`stepExpect_sparse_sublinear_lyapunov` and
`stepExpect_sparse_sublinear_lyapunov_weighted`) without `hα`.**
On `EuclideanSpace ℝ (Fin 2)` with `n = 4`, `sagaMemLaw`, `T = ![{0}, {0}, {0}, {0, 1}]`
(`maxReweight T = 4`), `ψ_0..ψ_2(x) = (1 / 2) (x 0)^2`, `ψ_3(x) = (1 / 2) ‖x‖^2` (`Lψ = 1`),
`ω(x) = (1 / 2) ‖x‖^2` (`Lω = 1`, `Lf = 5`), `g = h = 0`, `γ = 1 / 15`, `y = yStar = 0`, and
`α = ![e1, e1, e1, 0]` (`e1 = ![0, 1]`): all hypotheses except `hα` hold, `V_t = 3 / 40`, and
both RHSs equal `3 / 40`, whereas `E[V_{t+1}] = 13 / 160 > 3 / 40`. -/
theorem exists_counterexample_sparse_sublinear_lyapunov_unrestricted_mem :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 4 → Finset (Fin 2) := ![{0}, {0}, {0}, {0, 1}]
    let law := sagaMemLaw (n := 4) (by decide)
    let ψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i.val < 3 then (1 / 2 : ℝ) * (x 0) ^ 2 else (1 / 2 : ℝ) * ‖x‖ ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let dψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ if i.val < 3 then WithLp.toLp 2 ![x 0, 0] else x
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let Lψ : ℝ := 1; let Lω : ℝ := 1
    let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf); let dMax := maxReweight T; let c := 2 * Lf * 1 / (4 : ℝ)
    let D := reweightMatrix blockOf T
    let y : EuclideanSpace ℝ (Fin 2) := 0; let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let z := scaledProx D⁻¹ γ h y; let xStar := scaledProx D⁻¹ γ h yStar
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let α : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e1, e1, e1, 0]
    let m : Fin 4 → ℝ := fun i ↦ (1 / (2 * Lf)) * ‖α i - dψ i xStar‖ ^ 2
    maxReweight T = 4 ∧ 0 < Lf ∧
      IsBlockSupportCover blockOf dψ T ∧ IsBlockSeparableSmooth blockOf ω dω ∧
      IsProperConvexLSC g ∧ IsProperConvexLSC h ∧
      HasRelintQualification g h ∧ IsBlockSeparableSubdiff blockOf g ∧
      (∀ i : Fin 4, ConvexOn ℝ Set.univ (ψ i)) ∧ ConvexOn ℝ Set.univ ω ∧
      (∀ i : Fin 4, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      (∀ i : Fin 4, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i) ∧
      (lyapunovVal c y yStar m -
        (Lf * 1 / (5 * (4 : ℝ))) *
          Matrix.weightedNorm D⁻¹ (y - tosMap D γ (smoothGrad dψ dω) g h y) ^ 2) <
        stepExpect law.prob (fun draw ↦
          lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
            (memLyapunovStep ψ ω z xStar draw.2 m)) ∧
      (lyapunovVal c y yStar m -
        (Lf * 1 / (5 * dMax * (4 : ℝ))) *
          ‖y - tosMap D γ (smoothGrad dψ dω) g h y‖ ^ 2) <
        stepExpect law.prob (fun draw ↦
          lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
            (memLyapunovStep ψ ω z xStar draw.2 m)) := by
  intro blockOf T law ψ ω dψ dω g h Lψ Lω Lf γ dMax c D y yStar z xStar e1 α m
  have hd0 : blockInvFreq T 0 = 1 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 4 ↦ (0 : Fin 2) ∈ T i) =
      Finset.univ by ext i; fin_cases i <;> simp [T]]
    simp
  have hd1 : blockInvFreq T 1 = 4 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 4 ↦ (1 : Fin 2) ∈ T i) = {3} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hdMax : maxReweight T = 4 := by
    rw [maxReweight_def, dite_eq_left Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · fin_cases b
      · exact hd0.le.trans (by norm_num)
      · exact hd1.le
    · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
  have hLf_eq : Lf = 5 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hγ_eq : γ = 1 / 15 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hc_eq : c = 5 / 2 := by dsimp only [c]; rw [hLf_eq]; norm_num
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨3, by fin_cases b <;> simp [T]⟩⟩
    fin_cases i <;>
      · ext c₀; rw [blockProj_toEuclideanLin_apply]; fin_cases c₀ <;> simp [T, blockOf, dψ]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := by
    simpa only [one_smul] using
      TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_conv : ConvexOn ℝ Set.univ ω := by
    simpa only [ω, one_div] using
      TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω := by
    refine ⟨hω_smooth.hasFDerivAt, fun b x ↦ (1 / 2 : ℝ) * (x b) ^ 2, fun b x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases b <;> simp [blockOf]
    · simp only [ω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
  have hg : IsProperConvexLSC g :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  have hh : IsProperConvexLSC h := hg
  have hqual : HasRelintQualification g h :=
    hasRelintQualification_of_ne_top (fun _ ↦ by simp [g]) (fun _ ↦ by simp [h])
  have hg_sep : IsBlockSeparableSubdiff blockOf g := isBlockSeparableSubdiff_zero blockOf
  have hψ_conv : ∀ i : Fin 4, ConvexOn ℝ Set.univ (ψ i) := by
    intro i; by_cases hi : i.val < 3
    · refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
      simp only [ψ, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
    · simpa only [ψ, hi, ↓reduceIte] using hω_conv
  have hψ_smooth : ∀ i : Fin 4, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have hp0 (x : EuclideanSpace ℝ (Fin 2)) : p0 x = x 0 := by
      simp [p0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro i; by_cases hi : i.val < 3
    · refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x w ↦ ?_⟩
      · simp only [ψ, dψ, hi, ↓reduceIte]
        have hd := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
        simpa only [hp0] using hd.congr_fderiv
          (by ext v; simp [hp0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      · simp only [dψ, hi, ↓reduceIte, Lψ, one_mul]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (x 1 - w 1)]
    · simpa only [ψ, dψ, hi, ↓reduceIte, Lψ] using hω_smooth
  have hdψ0 (i : Fin 4) : dψ i 0 = 0 := by
    ext c₀; by_cases hi : i.val < 3 <;> fin_cases c₀ <;> simp [dψ, hi]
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
  have hz0 : z = 0 := by dsimp only [z]; rw [show h = fun _ ↦ (0 : EReal) from rfl, hprox_zero]
  have hxS0 : xStar = 0 := by
    dsimp only [xStar]; rw [show h = fun _ ↦ (0 : EReal) from rfl, hprox_zero]
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_def, show g = fun _ ↦ (0 : EReal) from rfl, show h = fun _ ↦ (0 : EReal) from rfl]
    dsimp only
    rw [hprox_zero yStar, show yStar = 0 from rfl, hsg0, map_zero, smul_zero, sub_self, smul_zero,
      sub_self, hprox_zero 0, add_zero]
  have hm_le (i : Fin 4) : ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i := by
    dsimp only [m]; rw [← mul_assoc, mul_one_div_cancel (by rw [hLf_eq]; norm_num), one_mul]
  have hH : lyapunovH m = 3 / 40 := by
    have he1_sq : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e1]
    rw [lyapunovH_def, Fin.sum_univ_four]
    have hm_val (i : Fin 4) : m i = if i.val < 3 then 1 / 10 else 0 := by
      fin_cases i <;> simp [m, hxS0, hdψ0, α, he1_sq, hLf_eq] <;> norm_num
    rw [hm_val 0, hm_val 1, hm_val 2, hm_val 3]; norm_num
  have hD_diag : D = Matrix.diagonal (fun c₀ : Fin 2 ↦ if c₀ = 0 then (1 : ℝ) else 4) := by
    dsimp only [D]; rw [reweightMatrix_def]; ext a b
    fin_cases a <;> fin_cases b <;> simp [blockOf, hd0, hd1]
  have hmem : memAvg α = WithLp.toLp 2 ![0, 3 / 4] := by
    rw [memAvg_def, Fin.sum_univ_four]; ext c₀; fin_cases c₀
    · simp [α, e1]
    · simp [α, e1]; norm_num
  have hy_step (draw : Fin 4 × Finset (Fin 4)) :
      (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 =
        if draw.1.val < 3 then 0 else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)] := by
    rw [vrtosSparseStep_def]; dsimp only
    rw [← show z = scaledProx (reweightMatrix blockOf T)⁻¹ γ h y from rfl, hz0,
      show g = fun _ ↦ (0 : EReal) from rfl, show reweightMatrix blockOf T = D from rfl,
      hprox_zero]
    have hv : vrtosGradEst blockOf T dψ dω 0 α draw.1 =
        if draw.1.val < 3 then -e1 else WithLp.toLp 2 ![0, 3] := by
      rw [vrtosGradEst_def, hdψ0, show dω 0 = 0 from rfl, add_zero,
        show reweightMatrix blockOf T = D from rfl, hD_diag, hmem]
      rcases draw with ⟨i, J⟩; dsimp only
      fin_cases i
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀ <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀ <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀ <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀
        · simp [T, blockOf, α, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        · simp [T, blockOf, α, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
          norm_num
    rw [hv, show y = 0 from rfl, smul_zero, sub_self, zero_sub, zero_add, sub_zero]
    split_ifs with hi
    · ext c₀; rw [map_neg, map_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        blockProj_toEuclideanLin_apply]
      have hT : T draw.1 = {0} := by
        rcases draw with ⟨i, _⟩; fin_cases i <;> simp_all [T]
      fin_cases c₀ <;> simp [hT, blockOf, e1]
    · have hi3 : draw.1 = 3 := by rcases draw with ⟨i, _⟩; fin_cases i <;> simp_all
      ext c₀; rw [map_neg, map_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        blockProj_toEuclideanLin_apply]
      fin_cases c₀
      · simp [hi3, T, blockOf]
      · simp [hi3, T, blockOf, hγ_eq]; norm_num
  have hEy_sq : stepExpect law.prob (fun draw ↦
      ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) = 1 / 100 := by
    simp_rw [hy_step]
    rw [stepExpect_fst_eq_avg law (fun i ↦
        ‖(if i.val < 3 then (0 : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)]) -
          yStar‖ ^ 2),
      Fin.sum_univ_four]
    have h012 (i : Fin 4) (hi : i.val < 3) :
        ‖(if i.val < 3 then (0 : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)]) -
          yStar‖ ^ 2 = 0 := by simp [hi, yStar]
    have h3 : ‖(if (3 : Fin 4).val < 3 then (0 : EuclideanSpace ℝ (Fin 2))
        else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)]) - yStar‖ ^ 2 = 1 / 25 := by
      simp only [show ¬((3 : Fin 4).val < 3) by decide, ↓reduceIte, show yStar = 0 from rfl,
        sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    rw [h012 0 (by decide), h012 1 (by decide), h012 2 (by decide), h3]; norm_num
  have hLHS : stepExpect law.prob (fun draw ↦
      lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
        (memLyapunovStep ψ ω z xStar draw.2 m)) = 13 / 160 := by
    have hsum : stepExpect law.prob (fun draw ↦
        lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
          (memLyapunovStep ψ ω z xStar draw.2 m)) =
        c * stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) +
        stepExpect law.prob (fun draw ↦ lyapunovH (memLyapunovStep ψ ω z xStar draw.2 m)) := by
      simp_rw [lyapunovVal_def]; rw [stepExpect_add, stepExpect_const_mul]
    have hHstep : stepExpect law.prob (fun draw ↦
        lyapunovH (memLyapunovStep ψ ω z xStar draw.2 m)) = 9 / 160 := by
      rw [stepExpect_lyapunovH_memLyapunovStep_bregman law z xStar
          (fun j ↦ ((hψ_smooth j).hasFDerivAt xStar).differentiableAt)
          (hω_smooth.hasFDerivAt xStar).differentiableAt m,
        hz0, hxS0, bregmanDivergence_self, mul_zero, zero_add, hH]
      norm_num
    rw [hsum, hc_eq, hEy_sq, hHstep]; norm_num
  have hV0 : lyapunovVal c y yStar m = 3 / 40 := by
    rw [lyapunovVal_def, show y = yStar from rfl, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, zero_add, hH]
  refine ⟨hdMax, hLf_pos, hcov, hω_sep, hg, hh, hqual, hg_sep, hψ_conv, hω_conv, hψ_smooth,
    hω_smooth, htos, hm_le, ?_, ?_⟩
  · rw [show y = yStar from rfl, htos, sub_self, Matrix.weightedNorm_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero, hV0, hLHS]; norm_num
  · rw [show y = yStar from rfl, htos, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      sub_zero, hV0, hLHS]; norm_num

/-- **Counterexample to Theorem 2 (`sparse_sublinear_convergence_at_step`) without `hinit`.**
On `EuclideanSpace ℝ (Fin 2)` with `n = 2000`, `q = 1 / 100`, `svrgMemLaw`,
`T i = if i.val < 1999 then {0} else {0, 1}` (`maxReweight T = 2000`),
`ψ_i(x) = (1/2) (x 0)^2` for `i < 1999`, `ψ_1999(x) = (1/2) ‖x‖^2` (`Lψ = 1`),
`ω = 0` (`Lf = 1`, `γ = 1 / 3`), `g = 0`, `h = erealIndicator {0}`, `yStar = 0`,
`y_0 = ![0, 1]`, and off-support initial memory `α_{j, 0} = ![0, 1 / 500]` for `j < 1999`
(`α_{1999, 0} = 0`): all Theorem 2 hypotheses except `hinit` hold, yet at `t = 80000`,
`C_0(80000) = 23998 / 80001 < 9 / 25 < 3 / 5`, whereas every empty-update trajectory keeps
`‖y_k - G_γ(y_k)‖ ≥ 1`, giving `min_{k ≤ 80000} E‖·‖^2 ≥ 3 / 5 > C_0(80000)` and
`min_{k ≤ 80000} E‖·‖ ≥ 3 / 5 > √(C_0(80000))`. -/
theorem exists_counterexample_sparse_sublinear_unrestricted_mem :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 2000 → Finset (Fin 2) := fun i ↦ if i.val < 1999 then {0} else {0, 1}
    let q : ℝ := 1 / 100
    let law := svrgMemLaw (n := 2000) (q := q) (by decide) (by norm_num [q]) (by norm_num [q])
    let ψ : Fin 2000 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i.val < 1999 then (1 / 2 : ℝ) * (x 0) ^ 2 else (1 / 2 : ℝ) * ‖x‖ ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let dψ : Fin 2000 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ if i.val < 1999 then WithLp.toLp 2 ![x 0, 0] else x
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ @ite EReal (x = 0) (Classical.propDecidable _) (0 : EReal) ⊤
    let Lψ : ℝ := 1; let Lω : ℝ := 0
    let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf)
    let D := reweightMatrix blockOf T
    let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let init : EuclideanSpace ℝ (Fin 2) × (Fin 2000 → EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.toLp 2 ![0, 1],
        fun j ↦ if j.val < 1999 then WithLp.toLp 2 ![0, 1 / 500] else 0)
    let dMax := maxReweight T
    let c := 2 * Lf * q / (2000 : ℝ)
    let xStar := scaledProx D⁻¹ γ h yStar
    let m0 (j : Fin 2000) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    let C0 (t : ℕ) := (5 * dMax * (2000 : ℝ) / (Lf * q * ((t : ℝ) + 1))) * V0
    0 < q ∧ maxReweight T = 2000 ∧ 0 < Lf ∧
      IsBlockSupportCover blockOf dψ T ∧ IsBlockSeparableSmooth blockOf ω dω ∧
      IsProperConvexLSC g ∧ IsProperConvexLSC h ∧ HasRelintQualification g h ∧
      IsBlockSeparableSubdiff blockOf g ∧ (∀ i : Fin 2000, ConvexOn ℝ Set.univ (ψ i)) ∧
      ConvexOn ℝ Set.univ ω ∧ (∀ i : Fin 2000, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧ tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      C0 80000 <
        (Finset.range (80000 + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos 80000)⟩ (fun k ↦
          pathExpect law.prob k (fun ωPath ↦
            ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
              tosMap D γ (smoothGrad dψ dω) g h
                (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2)) ∧
      Real.sqrt (C0 80000) <
        (Finset.range (80000 + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos 80000)⟩ (fun k ↦
          pathExpect law.prob k (fun ωPath ↦
            ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
              tosMap D γ (smoothGrad dψ dω) g h
                (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖)) := by
  classical
  intro blockOf T q law ψ ω dψ dω g h Lψ Lω Lf γ D yStar init dMax c xStar m0 V0 C0
  have hd0 : blockInvFreq T 0 = 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 2000 ↦ (0 : Fin 2) ∈ T i) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T]
      split_ifs <;> simp
    rw [blockInvFreq_def, hfilt]; simp
  have hd1 : blockInvFreq T 1 = 2000 := by
    have hfilt : Finset.univ.filter (fun i : Fin 2000 ↦ (1 : Fin 2) ∈ T i) =
        {⟨1999, by decide⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, T]
      have hi_lt : i.val < 2000 := i.isLt
      split_ifs with hi <;> simp [Fin.ext_iff] <;> omega
    rw [blockInvFreq_def, hfilt]; simp
  have hdMax : maxReweight T = 2000 := by
    rw [maxReweight_def, dite_eq_left Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · fin_cases b
      · exact hd0.le.trans (by norm_num)
      · exact hd1.le
    · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
  have hLf_eq : Lf = 1 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hLf_pos : 0 < Lf := by rw [hLf_eq]; norm_num
  have hγ_eq : γ = 1 / 3 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨⟨1999, by decide⟩, by fin_cases b <;> simp [T]⟩⟩
    by_cases hi : i.val < 1999 <;> ext c₀ <;> rw [blockProj_toEuclideanLin_apply] <;>
      fin_cases c₀ <;> simp [T, blockOf, dψ, hi]
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω :=
    ⟨hasLipschitzGrad_const_zero.hasFDerivAt, fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ by simp [ω]⟩
  have hg : IsProperConvexLSC g :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ)
      hasLipschitzGrad_const_zero
  have hh_eq : h = fun x : EuclideanSpace ℝ (Fin 2) ↦ if x = 0 then (0 : EReal) else ⊤ := by
    ext x; simp [h]
  have hh : IsProperConvexLSC h := by
    rw [hh_eq]
    have hh_prop : TauCeti.IsProper
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ if x = 0 then (0 : EReal) else ⊤) :=
      TauCeti.isProper_ite (s := {(0 : EuclideanSpace ℝ (Fin 2))}) ⟨0, rfl⟩ (fun _ ↦ 0)
    have hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        (if p.1 = (0 : EuclideanSpace ℝ (Fin 2)) then (0 : EReal) else ⊤) ≤ p.2} := by
      simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1
        (convexOn_const (0 : ℝ) (convex_singleton (0 : EuclideanSpace ℝ (Fin 2))))
    refine ⟨hh_prop, hh_conv, lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_⟩
    by_cases ha : a = ⊤
    · subst ha
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ if x = 0 then (0 : EReal) else ⊤) ⁻¹' Iic ⊤ =
        Set.univ by ext _; simp]
      exact isClosed_univ
    · by_cases ha0 : (0 : EReal) ≤ a
      · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ if x = 0 then (0 : EReal) else ⊤) ⁻¹' Iic a =
          {(0 : EuclideanSpace ℝ (Fin 2))} by ext w; by_cases hw : w = 0 <;> simp [hw, ha0, ha]]
        exact isClosed_singleton
      · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ if x = 0 then (0 : EReal) else ⊤) ⁻¹' Iic a =
          ∅ by ext w; by_cases hw : w = 0 <;> simp [hw, ha0, ha]]
        exact isClosed_empty
  have hqual : HasRelintQualification g h := by
    rw [hasRelintQualification_iff,
      show {x : EuclideanSpace ℝ (Fin 2) | g x ≠ ⊤} = Set.univ from
        Set.eq_univ_iff_forall.2 (fun _ ↦ by simp [g]),
      show {x : EuclideanSpace ℝ (Fin 2) | h x ≠ ⊤} = {(0 : EuclideanSpace ℝ (Fin 2))} from by
        ext x; by_cases hx : x = 0 <;> simp [h, hx],
      intrinsicInterior_singleton]
    exact ⟨0, interior_subset_intrinsicInterior (by simp), rfl⟩
  have hg_sep : IsBlockSeparableSubdiff blockOf g := isBlockSeparableSubdiff_zero blockOf
  have hψ_conv : ∀ i : Fin 2000, ConvexOn ℝ Set.univ (ψ i) := by
    intro i; by_cases hi : i.val < 1999
    · refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
      simp only [ψ, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
    · simp only [ψ, hi, ↓reduceIte]
      simpa only [one_div] using
        TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_conv : ConvexOn ℝ Set.univ ω := convexOn_const (0 : ℝ) convex_univ
  have hψ_smooth : ∀ i : Fin 2000, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have hp0 (x : EuclideanSpace ℝ (Fin 2)) : p0 x = x 0 := by
      simp [p0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro i; by_cases hi : i.val < 1999
    · refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x w ↦ ?_⟩
      · simp only [ψ, dψ, hi, ↓reduceIte]
        have hd := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
        simpa only [hp0] using hd.congr_fderiv
          (by ext v; simp [hp0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      · simp only [dψ, hi, ↓reduceIte, Lψ, one_mul]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (x 1 - w 1)]
    · simp only [ψ, dψ, hi, ↓reduceIte, Lψ]
      simpa only [one_smul] using
        TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := hasLipschitzGrad_const_zero
  have hdψ0 (i : Fin 2000) : dψ i 0 = 0 := by
    ext c₀; by_cases hi : i.val < 1999 <;> fin_cases c₀ <;> simp [dψ, hi]
  have hsg0 : smoothGrad dψ dω 0 = 0 := by
    ext c₀; fin_cases c₀ <;> simp [smoothGrad_def, TauCeti.finiteSumGrad_def, hdψ0, dω]
  have hDinv_pos : D⁻¹.PosDef := posDef_reweightMatrix_inv blockOf hcov.2
  have hprox_g (w : EuclideanSpace ℝ (Fin 2)) : scaledProx D⁻¹ γ g w = w := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential hDinv_pos hγ_pos hg.1 hg.2.1 hg.2.2]
    change _ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ ((0 : ℝ) : EReal)) w
    rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
      (convexOn_const (0 : ℝ) convex_univ) (hasFDerivAt_const_zero_innerSL w)]
    simp
  have hprox_h (w : EuclideanSpace ℝ (Fin 2)) : scaledProx D⁻¹ γ h w = 0 := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential hDinv_pos hγ_pos hh.1 hh.2.1 hh.2.2,
      TauCeti.mem_subdifferential_iff]
    refine ⟨hh.1.ne_bot 0, by simp [h], fun x' ↦ ?_⟩
    by_cases hx : x' = 0
    · subst hx; simp [h]
    · simp [h, hx]
  have hxStar : xStar = 0 := by dsimp only [xStar]; exact hprox_h yStar
  have htos_pt (y : EuclideanSpace ℝ (Fin 2)) :
      tosMap D γ (smoothGrad dψ dω) g h y = 0 := by
    rw [tosMap_def]; dsimp only
    rw [hprox_h y, hsg0, map_zero, smul_zero, sub_zero, smul_zero, sub_zero, hprox_g]; abel
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar :=
    htos_pt yStar
  have hC0_val : C0 80000 = 23998 / 80001 := by
    have hm_val (j : Fin 2000) :
        m0 j = if j.val < 1999 then (1 / 500000 : ℝ) else 0 := by
      dsimp only [m0]; rw [hxStar, hdψ0, sub_zero, hLf_eq]; dsimp only [init]
      split_ifs with hj
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      · simp
    have hm_sum : ∑ j : Fin 2000, m0 j = 1999 / 500000 := by
      simp_rw [hm_val]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨1999, by decide⟩ : Fin 2000))]
      have hlast : (if (⟨1999, by decide⟩ : Fin 2000).val < 1999 then (1 / 500000 : ℝ) else 0) =
          0 := by simp
      have hrest : ∑ j ∈ Finset.univ.erase (⟨1999, by decide⟩ : Fin 2000),
          (if j.val < 1999 then (1 / 500000 : ℝ) else 0) = 1999 / 500000 := by
        have hcongr : ∑ j ∈ Finset.univ.erase (⟨1999, by decide⟩ : Fin 2000),
            (if j.val < 1999 then (1 / 500000 : ℝ) else 0) =
            ∑ _j ∈ Finset.univ.erase (⟨1999, by decide⟩ : Fin 2000), (1 / 500000 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ ⟨1999, by decide⟩ := Finset.ne_of_mem_erase hj
          have hne' : j.val ≠ 1999 := fun h ↦ hne (Fin.ext h)
          have hj_lt := j.isLt
          have hlt : j.val < 1999 := by omega
          simp [hlt]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hlast, hrest, zero_add]
    have hH0 : lyapunovH m0 = 1999 / 1000000000 := by
      rw [lyapunovH_def, hm_sum]; norm_num
    have hy0 : ‖init.1 - yStar‖ ^ 2 = 1 := by
      rw [show yStar = 0 from rfl, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [init]
    have hc_val : c = 1 / 100000 := by dsimp only [c, q]; rw [hLf_eq]; norm_num
    have hV0_val : V0 = 11999 / 1000000000 := by
      dsimp only [V0]; rw [lyapunovVal_def, hc_val, hy0, hH0]; norm_num
    dsimp only [C0, dMax, q]; rw [hdMax, hLf_eq, hV0_val]; norm_num
  have hD_diag : D = Matrix.diagonal (fun c₀ : Fin 2 ↦ if c₀ = 0 then (1 : ℝ) else 2000) := by
    dsimp only [D]; rw [reweightMatrix_def]; ext a b
    fin_cases a <;> fin_cases b <;> simp [blockOf, hd0, hd1]
  have hmem_avg : memAvg init.2 = WithLp.toLp 2 ![0, 1999 / 1000000] := by
    rw [memAvg_def, ← Finset.add_sum_erase Finset.univ init.2
      (Finset.mem_univ (⟨1999, by decide⟩ : Fin 2000))]
    have hlast : init.2 ⟨1999, by decide⟩ = 0 := by simp [init]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨1999, by decide⟩ : Fin 2000), init.2 j =
        (1999 : ℕ) • WithLp.toLp 2 ![0, (1 / 500 : ℝ)] := by
      calc ∑ j ∈ Finset.univ.erase (⟨1999, by decide⟩ : Fin 2000), init.2 j
          = ∑ _j ∈ Finset.univ.erase (⟨1999, by decide⟩ : Fin 2000),
              WithLp.toLp 2 ![0, (1 / 500 : ℝ)] := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne' : j.val ≠ 1999 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
            have hj_lt := j.isLt
            simp [init, show j.val < 1999 by omega]
        _ = (1999 : ℕ) • WithLp.toLp 2 ![0, (1 / 500 : ℝ)] := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
    rw [hlast, zero_add, hrest]
    ext c₀; fin_cases c₀ <;> simp; norm_num
  have hpath_inv (k : ℕ) (ωPath : Fin k → Fin 2000 × Finset (Fin 2000))
      (hE : ∀ m : Fin k, (ωPath m).2 = ∅) :
      ((vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 1 = 1 ∨
        (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 1 = -(1999 / 1500 : ℝ)) ∧
      (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).2 = init.2 := by
    induction k with
    | zero => rw [vrtosSparseIter_zero]; exact ⟨Or.inl (by simp [init]), rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun m ↦ ωPath m.castSucc) fun m ↦ hE m.castSucc
      have hlast : (ωPath (Fin.last k)).2 = ∅ := hE (Fin.last k)
      rw [vrtosSparseIter_succ, vrtosSparseStep_def]; dsimp only
      rw [ih2, hprox_h, hprox_g, sub_zero]
      refine ⟨?_, ?_⟩
      · set i := (ωPath (Fin.last k)).1
        have hv1 : (vrtosGradEst blockOf T dψ dω 0 init.2 i) 1 =
            if i.val < 1999 then -(1 / 500 : ℝ) else 1999 / 500 := by
          rw [vrtosGradEst_def, hdψ0, show dω 0 = 0 from rfl, add_zero,
            show reweightMatrix blockOf T = D from rfl, hD_diag, hmem_avg,
            PiLp.add_apply, PiLp.sub_apply, Matrix.mul_toEuclideanLin_apply,
            blockProj_toEuclideanLin_apply]
          by_cases hi : i.val < 1999
          · simp [hi, T, blockOf, init]
          · simp [hi, T, blockOf, init, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              Matrix.mulVec_diagonal]
            norm_num
        rw [PiLp.add_apply, blockProj_toEuclideanLin_apply]
        by_cases hi : i.val < 1999
        · have hnotin : blockOf 1 ∉ T i := by simp [T, hi, blockOf]
          simp only [hnotin, ↓reduceIte, add_zero]
          exact ih1
        · right
          have hin : blockOf 1 ∈ T i := by simp [T, hi, blockOf]
          have hv1' : vrtosGradEst blockOf T dψ dω 0 init.2 i 1 = 1999 / 500 := by
            rw [hv1]; simp [hi]
          simp only [hin, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_zero, smul_eq_mul, hv1', hγ_eq]
          ring
      · ext j c₀; rw [memUpdate_def]; simp [hlast]
  have hmin_ge (k : ℕ) (hk : k ≤ 80000) :
      (3 / 5 : ℝ) ≤ pathExpect law.prob k (fun ωPath ↦
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
          tosMap D γ (smoothGrad dψ dω) g h
            (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2) ∧
      (3 / 5 : ℝ) ≤ pathExpect law.prob k (fun ωPath ↦
        ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
          tosMap D γ (smoothGrad dψ dω) g h
            (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖) := by
    have hpow : (3 / 5 : ℝ) ≤ (1 - q / (2000 : ℝ)) ^ k := by
      have h1 : 1 - (k : ℝ) * (q / (2000 : ℝ)) ≤ (1 - q / (2000 : ℝ)) ^ k := by
        simpa [sub_eq_add_neg, mul_neg] using
          one_add_mul_le_pow (a := -(q / (2000 : ℝ))) (by dsimp only [q]; norm_num) k
      have hk_le : (k : ℝ) ≤ 80000 := by exact_mod_cast hk
      have h2 : (3 / 5 : ℝ) ≤ 1 - (k : ℝ) * (q / (2000 : ℝ)) := by
        dsimp only [q]; nlinarith
      exact h2.trans h1
    have hprob_eq : pathExpect law.prob k
        (fun ωPath ↦ if ∀ m : Fin k, (ωPath m).2 = ∅ then (1 : ℝ) else 0) =
        (1 - q / (2000 : ℝ)) ^ k :=
      svrgMemLaw_pathExpect_allEmpty (by decide) (by norm_num) (by norm_num) k
    have hle_sq : pathExpect law.prob k
        (fun ωPath ↦ if ∀ m : Fin k, (ωPath m).2 = ∅ then (1 : ℝ) else 0) ≤
        pathExpect law.prob k (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
            tosMap D γ (smoothGrad dψ dω) g h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2) := by
      refine pathExpect_mono law.prob_nonneg k fun ωPath ↦ ?_
      split_ifs with hE
      · rw [htos_pt, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        obtain ⟨h1 | h1, _⟩ := hpath_inv k ωPath hE
        · rw [h1]; norm_num
          nlinarith [sq_nonneg ((vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 0)]
        · rw [h1]; norm_num
          nlinarith [sq_nonneg ((vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 0)]
      · positivity
    have hle_norm : pathExpect law.prob k
        (fun ωPath ↦ if ∀ m : Fin k, (ωPath m).2 = ∅ then (1 : ℝ) else 0) ≤
        pathExpect law.prob k (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
            tosMap D γ (smoothGrad dψ dω) g h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖) := by
      refine pathExpect_mono law.prob_nonneg k fun ωPath ↦ ?_
      split_ifs with hE
      · rw [htos_pt, sub_zero]
        have hsq1 : (1 : ℝ) ≤
            ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          obtain ⟨h1 | h1, _⟩ := hpath_inv k ωPath hE
          · rw [h1]; norm_num
            nlinarith [sq_nonneg ((vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 0)]
          · rw [h1]; norm_num
            nlinarith [sq_nonneg ((vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 0)]
        by_contra! hlt
        nlinarith [norm_nonneg (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1]
      · positivity
    exact ⟨hpow.trans (hprob_eq ▸ hle_sq), hpow.trans (hprob_eq ▸ hle_norm)⟩
  refine ⟨by norm_num [q], hdMax, hLf_pos, hcov, hω_sep, hg, hh, hqual, hg_sep, hψ_conv,
    hω_conv, hψ_smooth, hω_smooth, htos, ?_, ?_⟩
  · rw [hC0_val]
    refine (Finset.lt_inf'_iff _).2 fun k hk ↦ ?_
    have hk_le : k ≤ 80000 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact (by norm_num : (23998 / 80001 : ℝ) < 3 / 5).trans_le (hmin_ge k hk_le).1
  · rw [hC0_val]
    refine (Finset.lt_inf'_iff _).2 fun k hk ↦ ?_
    have hk_le : k ≤ 80000 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsqrt_lt : Real.sqrt (23998 / 80001 : ℝ) < 3 / 5 :=
      Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    exact hsqrt_lt.trans_le (hmin_ge k hk_le).2

end ErrataAndWitness

end Papers.arxiv_1806_07294

end

end

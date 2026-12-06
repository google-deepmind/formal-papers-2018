module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wei Shi, Cesar A. Uribe,
   Angelia Nedich, Anna Scaglione, "Accelerating Incremental Gradient Optimization with
   Curvature Information", arXiv:1806.00125v2, https://arxiv.org/abs/1806.00125. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Gradient

/-!
# Curvature-Aided Incremental Aggregated Gradient Definitions and Foundations

Core definitions, problem assumptions, incremental memory invariants, and linear-model
specializations for Curvature-Aided Incremental Aggregated Gradient (`CIAG`) and Accelerated `CIAG`
(`A-CIAG`) optimization on arbitrary real Hilbert spaces `H`.

## Main declarations

* Finite-sum objective: `finiteSumObj`, `differentiable_finiteSumObj`,
  `gradient_finiteSumObj`, `hessianOperator_finiteSumObj`,
  `hasLipschitzHessian_finiteSumObj`, `hasLipschitzGrad_finiteSumObj`.
* Global minimizer under strong convexity and smoothness:
  `existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad`,
  `optMinimizer`, `isMinOn_optMinimizer`,
  `optMinimizer_eq_of_isMinOn`, `gradient_optMinimizer_eq_zero`,
  `half_mul_norm_sub_optMinimizer_sq_le`,
  `sub_optMinimizer_le_half_mul_norm_sub_sq`.
* Component selection and bounded staleness: `delayIndex`,
  `IsBoundedDelay`, `cyclicSel`, `isBoundedDelay_cyclicSel`.
* Curvature-aided gradient surrogates, `CIAG`, and `A-CIAG`:
  `curvatureGradSurrogate`, `curvatureGradSurrogate_eq_sum_taylor`,
  `ciagIter`, `ciagGrad`, `ciagGradError`,
  `ciagIterGap`, `aciagState`, `aciagIter`,
  `aciagExtrap`, `aciagPrevIter`, `aciagGrad`,
  `aciagGradError`, `aciagFuncGap`.
* Incremental memory state and loop invariants: `IncrementalMemory`,
  `initIncrementalMemory`, `stepIncrementalMemory`,
  `incrementalMemoryRun`, `b_incrementalMemoryRun`,
  `hOp_incrementalMemoryRun`,
  `surrogate_eq_incrementalMemoryRun_of_visited_eq_univ`.
* Regularized linear-model specialization and rank-one updates:
  `linearModelComp`, `gradient_linearModelComp`,
  `hessianOperator_linearModelComp`, `linearModelComp_b_increment`,
  `linearModelComp_hOp_increment`.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), using 0-based iteration indices
`k : ℕ` for the paper's 1-based `k + 1`:

* Eq. (1), Assumption 3: `finiteSumObj`,
  `gradient_finiteSumObj`, `hessianOperator_finiteSumObj`,
  `hasLipschitzHessian_finiteSumObj`, `hasLipschitzGrad_finiteSumObj`.
* Assumption 2 and Section 4 quadratic optimality sandwich:
  `existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad`,
  `optMinimizer`, `half_mul_norm_sub_optMinimizer_sq_le`,
  `sub_optMinimizer_le_half_mul_norm_sub_sq`.
* Eq. (6), Assumption 1: `delayIndex`,
  `IsBoundedDelay`, `cyclicSel`, `isBoundedDelay_cyclicSel`.
* Lemma 1, Eq. (19), Eqs. (20a)–(20b), Eq. (21):
  `curvatureGradSurrogate`, `curvatureGradSurrogate_eq_sum_taylor`,
  `norm_curvatureGradSurrogate_sub_gradient_le`, `ciagIter`,
  `ciagGrad`, `ciagGradError`, `ciagIterGap`,
  `aciagState`, `aciagIter`, `aciagExtrap`,
  `aciagPrevIter`, `aciagGrad`, `aciagGradError`,
  `aciagFuncGap`.
* Algorithm 1, Eqs. (13)–(17), Eq. (23):
  `IncrementalMemory`, `initIncrementalMemory`,
  `stepIncrementalMemory`, `incrementalMemoryRun`,
  `b_incrementalMemoryRun`, `hOp_incrementalMemoryRun`,
  `θMem_incrementalMemoryRun_succ_of_mem`,
  `surrogate_eq_incrementalMemoryRun_of_visited_eq_univ`.
* Eq. (24) and Section 3.1 incremental rank-one updates:
  `linearModelComp`, `gradient_linearModelComp`,
  `hessianOperator_linearModelComp`, `linearModelComp_b_increment`,
  `linearModelComp_hOp_increment`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_1806_00125

/-! ### 1. Finite-sum objective and smoothness aggregation -/

section FiniteSumBasic

variable {H : Type*}

/-- Finite-sum objective `F(θ) = ∑ i : Fin m, f i θ` over `m` component functions on `H`. -/
def finiteSumObj {m : ℕ} (f : Fin m → H → ℝ) (θ : H) : ℝ :=
  ∑ i : Fin m, f i θ

/-- Function-level unfolding of `finiteSumObj`. -/
theorem finiteSumObj_def {m : ℕ} (f : Fin m → H → ℝ) :
    finiteSumObj f = fun θ ↦ ∑ i : Fin m, f i θ := rfl

@[simp, grind =]
theorem finiteSumObj_apply {m : ℕ} (f : Fin m → H → ℝ) (θ : H) :
    finiteSumObj f θ = ∑ i : Fin m, f i θ := rfl

/-- Over zero components, `finiteSumObj f` vanishes identically. -/
theorem finiteSumObj_zero_comp (f : Fin 0 → H → ℝ) (θ : H) :
    finiteSumObj f θ = 0 := by
  simp [finiteSumObj_apply]

end FiniteSumBasic

section FiniteSumNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pointwise Fréchet differentiability of `finiteSumObj f` from component differentiability. -/
theorem differentiableAt_finiteSumObj {m : ℕ} {f : Fin m → H → ℝ} {θ : H}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) θ) :
    DifferentiableAt ℝ (finiteSumObj f) θ := by
  rw [finiteSumObj_def]
  exact DifferentiableAt.fun_sum fun i _ ↦ hf i

/-- Global Fréchet differentiability of `finiteSumObj f` from component differentiability. -/
theorem differentiable_finiteSumObj {m : ℕ} {f : Fin m → H → ℝ}
    (hf : ∀ i : Fin m, Differentiable ℝ (f i)) :
    Differentiable ℝ (finiteSumObj f) :=
  fun θ ↦ differentiableAt_finiteSumObj fun i ↦ hf i θ

end FiniteSumNormed

section FiniteSumHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Hilbert-space gradient of `finiteSumObj f` at `θ` is the sum of the component gradients. -/
theorem gradient_finiteSumObj {m : ℕ} {f : Fin m → H → ℝ} {θ : H}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) θ) :
    gradient (finiteSumObj f) θ = ∑ i : Fin m, gradient (f i) θ := by
  rw [finiteSumObj_def]
  exact TauCeti.gradient_sum Finset.univ f fun i _ ↦ hf i

/-- The Hessian operator of `finiteSumObj f` at `θ` is the sum of the component Hessian
operators. -/
theorem hessianOperator_finiteSumObj {m : ℕ} {f : Fin m → H → ℝ} {θ : H}
    (hf : ∀ i : Fin m, Differentiable ℝ (f i))
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (gradient (f i)) θ) :
    TauCeti.hessianOperator (finiteSumObj f) θ =
      ∑ i : Fin m, TauCeti.hessianOperator (f i) θ := by
  rw [finiteSumObj_def]
  exact TauCeti.hessianOperator_sum Finset.univ f (fun i _ ↦ hf i) (fun i _ ↦ hg i)

/-- If each component `f i` has `L_Hi i`-Lipschitz Hessian, then `finiteSumObj f` has
`(∑ i, L_Hi i)`-Lipschitz Hessian. -/
theorem hasLipschitzHessian_finiteSumObj {m : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    (h : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) :
    TauCeti.HasLipschitzHessian (∑ i : Fin m, L_Hi i) (finiteSumObj f) := by
  rw [TauCeti.hasLipschitzHessian_iff]
  have hdiff : ∀ i : Fin m, Differentiable ℝ (f i) := fun i ↦ (h i).differentiable
  have hgdiff : ∀ i : Fin m, Differentiable ℝ (gradient (f i)) :=
    fun i ↦ (h i).differentiable_gradient
  refine ⟨Finset.sum_nonneg fun i _ ↦ (h i).nonneg, differentiable_finiteSumObj hdiff, ?_, ?_⟩
  · have hgrad_eq : gradient (finiteSumObj f) = fun θ ↦ ∑ i : Fin m, gradient (f i) θ :=
      funext fun θ ↦ gradient_finiteSumObj fun i ↦ hdiff i θ
    rw [hgrad_eq]
    exact fun θ ↦ DifferentiableAt.fun_sum fun i _ ↦ hgdiff i θ
  · intro x y
    rw [hessianOperator_finiteSumObj hdiff (fun i ↦ hgdiff i x),
      hessianOperator_finiteSumObj hdiff (fun i ↦ hgdiff i y),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (h i).lipschitz_hessian x y)

/-- If each component `f i` has `L_i i`-Lipschitz gradient, then `finiteSumObj f` has
`(∑ i, L_i i)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_finiteSumObj {m : ℕ} {L_i : Fin m → ℝ} {f : Fin m → H → ℝ}
    (h : ∀ i : Fin m, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i))) :
    TauCeti.HasLipschitzGrad (∑ i : Fin m, L_i i) (finiteSumObj f) (gradient (finiteSumObj f)) := by
  rw [TauCeti.hasLipschitzGrad_gradient_iff]
  have hdiff : ∀ i : Fin m, Differentiable ℝ (f i) := fun i ↦ (h i).differentiable
  refine ⟨Finset.sum_nonneg fun i _ ↦ (h i).nonneg, differentiable_finiteSumObj hdiff, ?_⟩
  intro x y
  rw [gradient_finiteSumObj fun i ↦ hdiff i x, gradient_finiteSumObj fun i ↦ hdiff i y,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (h i).lipschitz x y)

end FiniteSumHilbert

/-! ### 2. Unique global minimizer under strong convexity and smoothness -/

section MinimizerZero

variable {H : Type*} [Zero H]

/-- Canonical global minimizer of `F : H → ℝ` on `Set.univ` when one exists, defaulting to `0`
otherwise. -/
def optMinimizer (F : H → ℝ) : H :=
  @dite H (∃ x, IsMinOn F univ x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Defining `dite` formula for `optMinimizer`. -/
theorem optMinimizer_def (F : H → ℝ) :
    optMinimizer F = @dite H (∃ x, IsMinOn F univ x) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Whenever `F` attains a global minimum on `Set.univ`, `optMinimizer F` is a global minimizer. -/
theorem isMinOn_optMinimizer_of_exists {F : H → ℝ} (h : ∃ x : H, IsMinOn F univ x) :
    IsMinOn F univ (optMinimizer F) := by
  simp only [optMinimizer_def, h, ↓reduceDIte]
  exact Classical.choose_spec h

end MinimizerZero

section MinimizerNorm

variable {H : Type*} [NormedAddCommGroup H]

@[simp]
theorem optMinimizer_norm_sub_sq (x₀ : H) :
    optMinimizer (fun x : H ↦ ‖x - x₀‖ ^ 2) = x₀ := by
  have hmin : IsMinOn (fun x : H ↦ ‖x - x₀‖ ^ 2) univ x₀ := fun x _ ↦ by
    change ‖x₀ - x₀‖ ^ 2 ≤ ‖x - x₀‖ ^ 2
    simp
  have hex : ∃ x : H, IsMinOn (fun x : H ↦ ‖x - x₀‖ ^ 2) univ x := ⟨x₀, hmin⟩
  have hopt : IsMinOn (fun x : H ↦ ‖x - x₀‖ ^ 2) univ
      (optMinimizer (fun x : H ↦ ‖x - x₀‖ ^ 2)) := isMinOn_optMinimizer_of_exists hex
  have hle : ‖optMinimizer (fun x : H ↦ ‖x - x₀‖ ^ 2) - x₀‖ ^ 2 ≤ 0 := by
    simpa using hopt (mem_univ x₀)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))))

end MinimizerNorm

section MinimizerInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any two global minimizers of a `μ`-strongly convex function (`0 < μ`) on `Set.univ` coincide. -/
theorem eq_of_isMinOn_of_strongConvexOn {μ : ℝ} {F : H → ℝ} {x y : H} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ F) (hx : IsMinOn F univ x) (hy : IsMinOn F univ y) :
    x = y := by
  have hquad : μ / 2 * ‖x - y‖ ^ 2 ≤ F x - F y := hconv.half_mul_norm_sub_sq_le_of_isMin hy x
  have hle : F x ≤ F y := hx (mem_univ y)
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- If `F` is `μ`-strongly convex (`0 < μ`) and `θ` minimizes `F` on `Set.univ`, then
`optMinimizer F = θ`. -/
theorem optMinimizer_eq_of_isMinOn {μ : ℝ} {F : H → ℝ} {θ : H} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ F) (hmin : IsMinOn F univ θ) :
    optMinimizer F = θ :=
  eq_of_isMinOn_of_strongConvexOn hμ hconv (isMinOn_optMinimizer_of_exists ⟨θ, hmin⟩) hmin

end MinimizerInner

section MinimizerHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every `μ`-strongly convex (`0 < μ`) and `L`-smooth (`0 < L`) functional `F` on a real Hilbert
space `H` admits a unique global minimizer on `Set.univ`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad {μ L : ℝ} {F : H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) :
    ∃! θStar : H, IsMinOn F univ θStar := by
  by_cases hsub : Subsingleton H
  · refine ⟨0, fun y _ ↦ ?_, fun y _ ↦ hsub.elim y 0⟩
    change F 0 ≤ F y
    rw [hsub.elim 0 y]
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hsum_pos : 0 < μ + L := add_pos hμ hL
    have hα0 : 0 ≤ 1 / L := one_div_nonneg.2 hL.le
    have hα : 1 / L ≤ 2 / (μ + L) := by
      rw [div_le_div_iff₀ hL hsum_pos]
      linarith
    have hmα : μ * (1 / L) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hL).2 hμL
    let K : ℝ≥0 := Real.toNNReal (1 - μ * (1 / L))
    let T : H → H := fun x ↦ x - (1 / L) • gradient F x
    have hlip : LipschitzWith K T :=
      TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad
        hμ hL hconv hsmooth hα0 hα hmα
    have hK_lt : K < 1 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.2 hmα), NNReal.coe_one]
      have hpos : 0 < μ * (1 / L) := mul_pos hμ (one_div_pos.2 hL)
      linarith
    have hcontr : ContractingWith K T := ⟨hK_lt, hlip⟩
    obtain ⟨θStar, hfix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 (T 0))
    have hgrad0 : gradient F θStar = 0 := by
      have hsub_eq : θStar - (1 / L) • gradient F θStar = θStar := hfix
      have hsmul : (1 / L) • gradient F θStar = 0 := sub_eq_self.1 hsub_eq
      exact (smul_eq_zero.1 hsmul).resolve_left (one_div_ne_zero hL.ne')
    have hmin : IsMinOn F univ θStar := by
      intro θ _
      change F θStar ≤ F θ
      have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt θStar) θ
      rw [hgrad0, inner_zero_left, add_zero] at hlow
      have hnn : 0 ≤ μ / 2 * ‖θ - θStar‖ ^ 2 := by positivity
      linarith
    exact ⟨θStar, hmin, fun y hy ↦ eq_of_isMinOn_of_strongConvexOn hμ hconv hy hmin⟩

/-- Under `0 < μ`, `0 < L`, `StrongConvexOn Set.univ μ F`, and `HasLipschitzGrad L F (gradient F)`,
`optMinimizer F` globally minimizes `F` on `Set.univ`. -/
theorem isMinOn_optMinimizer {μ L : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) :
    IsMinOn F univ (optMinimizer F) :=
  isMinOn_optMinimizer_of_exists
    (existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad hμ hL hconv hsmooth).exists

/-- Global optimality inequality `F (optMinimizer F) ≤ F θ` under strong convexity and
smoothness. -/
theorem apply_optMinimizer_le {μ L : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    (θ : H) : F (optMinimizer F) ≤ F θ :=
  isMinOn_optMinimizer hμ hL hconv hsmooth (mem_univ θ)

/-- First-order stationarity `gradient F (optMinimizer F) = 0` at the unique global minimizer. -/
theorem gradient_optMinimizer_eq_zero {μ L : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) :
    gradient F (optMinimizer F) = 0 :=
  hsmooth.grad_eq_zero_of_isMin (isMinOn_optMinimizer hμ hL hconv hsmooth)

/-- Quadratic lower bound `(μ / 2) * ‖θ - optMinimizer F‖ ^ 2 ≤ F θ - F (optMinimizer F)`. -/
theorem half_mul_norm_sub_optMinimizer_sq_le {μ L : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    (θ : H) : μ / 2 * ‖θ - optMinimizer F‖ ^ 2 ≤ F θ - F (optMinimizer F) :=
  hconv.half_mul_norm_sub_sq_le_of_isMin (isMinOn_optMinimizer hμ hL hconv hsmooth) θ

/-- Quadratic upper bound `F θ - F (optMinimizer F) ≤ (L / 2) * ‖θ - optMinimizer F‖ ^ 2`. -/
theorem sub_optMinimizer_le_half_mul_norm_sub_sq {μ L : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    (θ : H) : F θ - F (optMinimizer F) ≤ L / 2 * ‖θ - optMinimizer F‖ ^ 2 :=
  hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin (isMinOn_optMinimizer hμ hL hconv hsmooth) θ

/-- Gradient norm bound `‖gradient F θ‖ ≤ L * ‖θ - optMinimizer F‖` relative to the global
minimizer. -/
theorem norm_gradient_le_mul_norm_sub_optMinimizer {μ L : ℝ} {F : H → ℝ} (hμ : 0 < μ)
    (hL : 0 < L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) (θ : H) :
    ‖gradient F θ‖ ≤ L * ‖θ - optMinimizer F‖ := by
  simpa [gradient_optMinimizer_eq_zero hμ hL hconv hsmooth] using
    hsmooth.lipschitz θ (optMinimizer F)

end MinimizerHilbert

/-! ### 3. Delay schedule, bounded staleness, and cyclic selection -/

section DelaySchedule

/-- Last iteration index `t ≤ k` at which component `i` was selected by `sel`, defaulting to `0`
if `i` has not yet been selected up to step `k`. -/
def delayIndex {m : ℕ} (sel : ℕ → Fin m) (k : ℕ) (i : Fin m) : ℕ :=
  Nat.findGreatest (fun t ↦ sel t = i) k

/-- Defining formula for `delayIndex`. -/
theorem delayIndex_def {m : ℕ} (sel : ℕ → Fin m) (k : ℕ) (i : Fin m) :
    delayIndex sel k i = Nat.findGreatest (fun t ↦ sel t = i) k := rfl

@[simp, grind =]
theorem delayIndex_zero {m : ℕ} (sel : ℕ → Fin m) (i : Fin m) :
    delayIndex sel 0 i = 0 := rfl

/-- One-step recursion for `delayIndex` at `k + 1`. -/
theorem delayIndex_succ {m : ℕ} (sel : ℕ → Fin m) (k : ℕ) (i : Fin m) :
    delayIndex sel (k + 1) i = if sel (k + 1) = i then k + 1 else delayIndex sel k i := rfl

@[simp]
theorem delayIndex_le {m : ℕ} (sel : ℕ → Fin m) (k : ℕ) (i : Fin m) :
    delayIndex sel k i ≤ k :=
  Nat.findGreatest_le k

@[simp, grind =]
theorem delayIndex_sel_self {m : ℕ} (sel : ℕ → Fin m) (k : ℕ) :
    delayIndex sel k (sel k) = k :=
  Nat.findGreatest_eq rfl

/-- When `sel k = i`, the last-access index at step `k` equals `k`. -/
theorem delayIndex_eq_self_of_sel_eq {m : ℕ} {sel : ℕ → Fin m} {k : ℕ} {i : Fin m}
    (h : sel k = i) : delayIndex sel k i = k :=
  Nat.findGreatest_eq h

/-- When `sel (k + 1) ≠ i`, the last-access index for `i` is unchanged from step `k`. -/
theorem delayIndex_succ_of_ne {m : ℕ} {sel : ℕ → Fin m} {k : ℕ} {i : Fin m}
    (h : sel (k + 1) ≠ i) : delayIndex sel (k + 1) i = delayIndex sel k i :=
  Nat.findGreatest_of_not h

/-- If component `i` has been selected at some step `t ≤ k`, then `sel (delayIndex sel k i) = i`. -/
theorem sel_delayIndex_of_exists {m : ℕ} {sel : ℕ → Fin m} {k : ℕ} {i : Fin m}
    (h : ∃ t ≤ k, sel t = i) : sel (delayIndex sel k i) = i := by
  obtain ⟨t, htk, hti⟩ := h
  exact Nat.findGreatest_spec (P := fun s ↦ sel s = i) htk hti

/-- Maximality of `delayIndex`: every step `t ≤ k` with `sel t = i` satisfies
`t ≤ delayIndex sel k i`. -/
theorem le_delayIndex {m : ℕ} {sel : ℕ → Fin m} {k t : ℕ} {i : Fin m}
    (htk : t ≤ k) (hti : sel t = i) : t ≤ delayIndex sel k i :=
  Nat.le_findGreatest (P := fun s ↦ sel s = i) htk hti

/-- If component `i` is never selected in `[0, k]`, then `delayIndex sel k i = 0`. -/
theorem delayIndex_eq_zero_of_forall_ne {m : ℕ} {sel : ℕ → Fin m} {k : ℕ} {i : Fin m}
    (h : ∀ t ≤ k, sel t ≠ i) : delayIndex sel k i = 0 :=
  Nat.findGreatest_eq_zero_iff.2 fun _ _ htk ↦ h _ htk

/-- Monotonicity of `delayIndex sel · i` in the iteration counter `k`. -/
theorem delayIndex_mono {m : ℕ} (sel : ℕ → Fin m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin m) :
    delayIndex sel k₁ i ≤ delayIndex sel k₂ i :=
  Nat.findGreatest_mono_right _ hk

/-- Bounded-staleness condition on a delayed-index schedule `τ : ℕ → Fin m → ℕ` with maximum delay
`K : ℕ`: for all `k` and `i`, `τ k i ≤ k` and `k - K ≤ τ k i`. -/
def IsBoundedDelay {m : ℕ} (K : ℕ) (τ : ℕ → Fin m → ℕ) : Prop :=
  ∀ (k : ℕ) (i : Fin m), τ k i ≤ k ∧ k - K ≤ τ k i

/-- Defining condition for `IsBoundedDelay`. -/
theorem isBoundedDelay_def {m : ℕ} (K : ℕ) (τ : ℕ → Fin m → ℕ) :
    IsBoundedDelay K τ = ∀ (k : ℕ) (i : Fin m), τ k i ≤ k ∧ k - K ≤ τ k i := rfl

@[simp, grind =]
theorem isBoundedDelay_iff {m K : ℕ} {τ : ℕ → Fin m → ℕ} :
    IsBoundedDelay K τ ↔ ∀ (k : ℕ) (i : Fin m), τ k i ≤ k ∧ k - K ≤ τ k i := Iff.rfl

namespace IsBoundedDelay

/-- Causality bound `τ k i ≤ k`. -/
theorem le {m K : ℕ} {τ : ℕ → Fin m → ℕ} (h : IsBoundedDelay K τ) (k : ℕ) (i : Fin m) :
    τ k i ≤ k :=
  (h k i).1

/-- Lower staleness bound `k - K ≤ τ k i`. -/
theorem sub_le {m K : ℕ} {τ : ℕ → Fin m → ℕ} (h : IsBoundedDelay K τ) (k : ℕ) (i : Fin m) :
    k - K ≤ τ k i :=
  (h k i).2

/-- Equivalent lag bound `k - τ k i ≤ K`. -/
theorem dist_le {m K : ℕ} {τ : ℕ → Fin m → ℕ} (h : IsBoundedDelay K τ) (k : ℕ) (i : Fin m) :
    k - τ k i ≤ K := by
  have hsub := h.sub_le k i
  omega

/-- Under `IsBoundedDelay`, clamping `min (τ k i) k` simplifies to `τ k i`. -/
theorem min_eq {m K : ℕ} {τ : ℕ → Fin m → ℕ} (h : IsBoundedDelay K τ) (k : ℕ) (i : Fin m) :
    min (τ k i) k = τ k i :=
  Nat.min_eq_left (h.le k i)

/-- Monotonicity of `IsBoundedDelay` in the delay bound `K ≤ K'`. -/
theorem mono {m K K' : ℕ} {τ : ℕ → Fin m → ℕ} (hK : K ≤ K') (h : IsBoundedDelay K τ) :
    IsBoundedDelay K' τ :=
  fun k i ↦ ⟨h.le k i, (Nat.sub_le_sub_left hK k).trans (h.sub_le k i)⟩

end IsBoundedDelay

/-- Deterministic cyclic component selection `k ↦ k mod m` for `0 < m`. -/
def cyclicSel {m : ℕ} (hm : 0 < m) (k : ℕ) : Fin m :=
  ⟨k % m, Nat.mod_lt k hm⟩

/-- Defining formula for `cyclicSel`. -/
theorem cyclicSel_def {m : ℕ} (hm : 0 < m) (k : ℕ) :
    cyclicSel hm k = ⟨k % m, Nat.mod_lt k hm⟩ := rfl

@[simp, grind =]
theorem val_cyclicSel {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (cyclicSel hm k : ℕ) = k % m := rfl

/-- Over any window of `m` consecutive steps (`m - 1 ≤ k`), cyclic selection visits every component
`i : Fin m` at some `t ∈ [k - (m - 1), k]`. -/
theorem exists_cyclicSel_eq_of_sub_one_le {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : m - 1 ≤ k)
    (i : Fin m) : ∃ t, k - (m - 1) ≤ t ∧ t ≤ k ∧ cyclicSel hm t = i := by
  let a : ℕ := k - (m - 1)
  let r : ℕ := (i.1 + m - a % m) % m
  refine ⟨a + r, Nat.le_add_right a r, ?_, ?_⟩
  · have hr_lt : r < m := Nat.mod_lt _ hm
    dsimp only [a]
    omega
  · apply Fin.ext
    rw [val_cyclicSel]
    have ha_lt : a % m < m := Nat.mod_lt a hm
    have hsum : a % m + (i.1 + m - a % m) = i.1 + m := by omega
    calc (a + r) % m
        = (a % m + r % m) % m := Nat.add_mod a r m
      _ = (a % m + (i.1 + m - a % m) % m) % m := by simp [r]
      _ = (a % m + (i.1 + m - a % m)) % m := by rw [Nat.add_mod_mod]
      _ = (i.1 + m) % m := by rw [hsum]
      _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Cyclic selection satisfies `IsBoundedDelay` with sharp delay bound `m - 1`. -/
theorem isBoundedDelay_cyclicSel {m : ℕ} (hm : 0 < m) :
    IsBoundedDelay (m - 1) (delayIndex (cyclicSel hm)) := by
  intro k i
  refine ⟨delayIndex_le _ k i, ?_⟩
  by_cases hk : m - 1 ≤ k
  · obtain ⟨t, hta, htk, hti⟩ := exists_cyclicSel_eq_of_sub_one_le hm hk i
    exact hta.trans (le_delayIndex htk hti)
  · have hzero : k - (m - 1) = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

/-- Cyclic selection satisfies `IsBoundedDelay m`. -/
theorem isBoundedDelay_self_cyclicSel {m : ℕ} (hm : 0 < m) :
    IsBoundedDelay m (delayIndex (cyclicSel hm)) :=
  (isBoundedDelay_cyclicSel hm).mono (Nat.sub_le m 1)

end DelaySchedule

/-! ### 4. Curvature-aided gradient surrogates, CIAG, and A-CIAG -/

section Algorithms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Curvature-aided aggregated gradient surrogate evaluated at `θ` from component stale memory
points `θMem : Fin m → H`:
`(∑ i, (∇ f_i(θMem i) - ∇² f_i(θMem i) (θMem i))) + (∑ i, ∇² f_i(θMem i)) θ`. -/
def curvatureGradSurrogate {m : ℕ} (f : Fin m → H → ℝ) (θMem : Fin m → H) (θ : H) : H :=
  (∑ i : Fin m, (gradient (f i) (θMem i) - TauCeti.hessianOperator (f i) (θMem i) (θMem i))) +
    (∑ i : Fin m, TauCeti.hessianOperator (f i) (θMem i)) θ

/-- Defining formula for `curvatureGradSurrogate`. -/
theorem curvatureGradSurrogate_def {m : ℕ} (f : Fin m → H → ℝ) (θMem : Fin m → H) (θ : H) :
    curvatureGradSurrogate f θMem θ =
      (∑ i : Fin m, (gradient (f i) (θMem i) - TauCeti.hessianOperator (f i) (θMem i) (θMem i))) +
        (∑ i : Fin m, TauCeti.hessianOperator (f i) (θMem i)) θ := rfl

@[simp, grind =]
theorem curvatureGradSurrogate_zero_comp (f : Fin 0 → H → ℝ) (θMem : Fin 0 → H) (θ : H) :
    curvatureGradSurrogate f θMem θ = 0 := by
  simp [curvatureGradSurrogate_def]

@[simp, grind =]
theorem curvatureGradSurrogate_const_mem {m : ℕ} (f : Fin m → H → ℝ) (θ : H) :
    curvatureGradSurrogate f (fun _ ↦ θ) θ = ∑ i : Fin m, gradient (f i) θ := by
  rw [curvatureGradSurrogate_def, sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ sub_add_cancel _ _

/-- Equivalent sum-of-first-order-Taylor-expansions form of `curvatureGradSurrogate`. -/
theorem curvatureGradSurrogate_eq_sum_taylor {m : ℕ} (f : Fin m → H → ℝ) (θMem : Fin m → H)
    (θ : H) :
    curvatureGradSurrogate f θMem θ =
      ∑ i : Fin m,
        (gradient (f i) (θMem i) + TauCeti.hessianOperator (f i) (θMem i) (θ - θMem i)) := by
  rw [curvatureGradSurrogate_def, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub]
  abel

/-- Quadratic Taylor error bound for `curvatureGradSurrogate` when each component `f i` has
`L_Hi i`-Lipschitz Hessian. -/
theorem norm_curvatureGradSurrogate_sub_gradient_le {m : ℕ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} (h : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (θMem : Fin m → H) (θ : H) :
    ‖curvatureGradSurrogate f θMem θ - gradient (finiteSumObj f) θ‖ ≤
      ∑ i : Fin m, L_Hi i / 2 * ‖θ - θMem i‖ ^ 2 := by
  rw [curvatureGradSurrogate_eq_sum_taylor,
    gradient_finiteSumObj fun i ↦ (h i).differentiable θ, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsub : gradient (f i) (θMem i) + TauCeti.hessianOperator (f i) (θMem i) (θ - θMem i) -
      gradient (f i) θ =
      -(gradient (f i) θ - gradient (f i) (θMem i) -
        TauCeti.hessianOperator (f i) (θMem i) (θ - θMem i)) := by abel
  rw [hsub, norm_neg]
  exact (h i).norm_gradient_sub_sub_hessian_le (θMem i) θ

/-- Iterate sequence `θ^k` of the `CIAG` algorithm starting at `θ₀` with step size `γ` and
delay schedule `τ` (clamped via `min (τ k i) k` so causality requires no side hypotheses). -/
def ciagIter {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (k : ℕ) : H :=
  match k with
  | 0 => θ₀
  | n + 1 =>
    ciagIter f τ γ θ₀ n -
      γ • curvatureGradSurrogate f (fun i ↦ ciagIter f τ γ θ₀ (min (τ n i) n))
        (ciagIter f τ γ θ₀ n)
  termination_by k
  decreasing_by
    all_goals
      first
      | exact Nat.lt_succ_self _
      | exact Nat.lt_succ_of_le (Nat.min_le_right _ _)

/-- Defining recursion for `ciagIter`. -/
theorem ciagIter_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (k : ℕ) :
    ciagIter f τ γ θ₀ k =
      match k with
      | 0 => θ₀
      | n + 1 =>
        ciagIter f τ γ θ₀ n -
          γ • curvatureGradSurrogate f (fun i ↦ ciagIter f τ γ θ₀ (min (τ n i) n))
            (ciagIter f τ γ θ₀ n) := by
  cases k <;> rw [ciagIter]

@[simp, grind =]
theorem ciagIter_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) :
    ciagIter f τ γ θ₀ 0 = θ₀ := by
  rw [ciagIter]

/-- Curvature-aided aggregated gradient estimator `g_CIAG^k` at step `k`. -/
def ciagGrad {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (k : ℕ) : H :=
  curvatureGradSurrogate f (fun i ↦ ciagIter f τ γ θ₀ (min (τ k i) k)) (ciagIter f τ γ θ₀ k)

/-- Defining formula for `ciagGrad`. -/
theorem ciagGrad_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (k : ℕ) :
    ciagGrad f τ γ θ₀ k =
      curvatureGradSurrogate f (fun i ↦ ciagIter f τ γ θ₀ (min (τ k i) k))
        (ciagIter f τ γ θ₀ k) := rfl

@[simp, grind =]
theorem ciagGrad_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) :
    ciagGrad f τ γ θ₀ 0 = ∑ i : Fin m, gradient (f i) θ₀ := by
  simp [ciagGrad_def]

/-- Under `IsBoundedDelay K τ`, `ciagGrad` evaluates component memory directly at `τ k i`. -/
theorem ciagGrad_eq_of_isBoundedDelay {m K : ℕ} {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay K τ) (γ : ℝ) (θ₀ : H) (k : ℕ) :
    ciagGrad f τ γ θ₀ k =
      curvatureGradSurrogate f (fun i ↦ ciagIter f τ γ θ₀ (τ k i)) (ciagIter f τ γ θ₀ k) := by
  simp only [ciagGrad_def, hτ.min_eq]

@[simp, grind =]
theorem ciagIter_succ {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (k : ℕ) :
    ciagIter f τ γ θ₀ (k + 1) = ciagIter f τ γ θ₀ k - γ • ciagGrad f τ γ θ₀ k := by
  rw [ciagIter_def, ciagGrad_def]

/-- Gradient tracking error `e_CIAG^k = g_CIAG^k - ∇ F(θ^k)` of `CIAG` at step `k`. -/
def ciagGradError {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (k : ℕ) : H :=
  ciagGrad f τ γ θ₀ k - gradient (finiteSumObj f) (ciagIter f τ γ θ₀ k)

/-- Defining formula for `ciagGradError`. -/
theorem ciagGradError_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H)
    (k : ℕ) :
    ciagGradError f τ γ θ₀ k =
      ciagGrad f τ γ θ₀ k - gradient (finiteSumObj f) (ciagIter f τ γ θ₀ k) := rfl

/-- Decomposition `ciagGrad = gradient (finiteSumObj f) + ciagGradError`. -/
theorem ciagGrad_eq_grad_add_err {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ)
    (θ₀ : H) (k : ℕ) :
    ciagGrad f τ γ θ₀ k =
      gradient (finiteSumObj f) (ciagIter f τ γ θ₀ k) + ciagGradError f τ γ θ₀ k := by
  rw [ciagGradError_def, add_sub_cancel]

/-- Perturbed full-gradient form of the `CIAG` step:
`θ^{k+1} = θ^k - γ • (∇ F(θ^k) + e_CIAG^k)`. -/
theorem ciagIter_succ_eq_sub_grad_add_err {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    (γ : ℝ) (θ₀ : H) (k : ℕ) :
    ciagIter f τ γ θ₀ (k + 1) =
      ciagIter f τ γ θ₀ k -
        γ • (gradient (finiteSumObj f) (ciagIter f τ γ θ₀ k) + ciagGradError f τ γ θ₀ k) := by
  rw [ciagIter_succ, ciagGrad_eq_grad_add_err]

/-- Quadratic Taylor bound on `‖ciagGradError‖` under Lipschitz component Hessians and bounded
delay. -/
theorem norm_ciagGradError_le {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (h : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hτ : IsBoundedDelay K τ) (γ : ℝ) (θ₀ : H) (k : ℕ) :
    ‖ciagGradError f τ γ θ₀ k‖ ≤
      ∑ i : Fin m, L_Hi i / 2 * ‖ciagIter f τ γ θ₀ k - ciagIter f τ γ θ₀ (τ k i)‖ ^ 2 := by
  rw [ciagGradError_def, ciagGrad_eq_of_isBoundedDelay hτ]
  exact norm_curvatureGradSurrogate_sub_gradient_le h _ _

/-- Squared-distance optimality gap `V^{(k)} = ‖θ^k - θ^⋆‖ ^ 2` for `CIAG`. -/
def ciagIterGap {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ θStar : H)
    (k : ℕ) : ℝ :=
  ‖ciagIter f τ γ θ₀ k - θStar‖ ^ 2

/-- Defining formula for `ciagIterGap`. -/
theorem ciagIterGap_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ θStar : H)
    (k : ℕ) :
    ciagIterGap f τ γ θ₀ θStar k = ‖ciagIter f τ γ θ₀ k - θStar‖ ^ 2 := rfl

@[simp, grind =]
theorem ciagIterGap_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ)
    (θ₀ θStar : H) :
    ciagIterGap f τ γ θ₀ θStar 0 = ‖θ₀ - θStar‖ ^ 2 := by
  simp [ciagIterGap_def]

/-- Nonnegativity of `ciagIterGap`. -/
theorem ciagIterGap_nonneg {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ)
    (θ₀ θStar : H) (k : ℕ) : 0 ≤ ciagIterGap f τ γ θ₀ θStar k :=
  sq_nonneg _

@[simp, grind =]
theorem sqrt_ciagIterGap {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ)
    (θ₀ θStar : H) (k : ℕ) :
    Real.sqrt (ciagIterGap f τ γ θ₀ θStar k) = ‖ciagIter f τ γ θ₀ k - θStar‖ :=
  Real.sqrt_sq (norm_nonneg _)

/-- Coupled `(θ^k, θ_ex^k)` state sequence of the `A-CIAG` algorithm starting at `(θ₀, θ₀)`. -/
def aciagState {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    H × H :=
  match k with
  | 0 => (θ₀, θ₀)
  | n + 1 =>
    let g := curvatureGradSurrogate f
      (fun i ↦ (aciagState f τ γ α θ₀ (min (τ n i) n)).2) (aciagState f τ γ α θ₀ n).2
    let θNext := (aciagState f τ γ α θ₀ n).2 - γ • g
    (θNext, θNext + α • (θNext - (aciagState f τ γ α θ₀ n).1))
  termination_by k
  decreasing_by
    all_goals
      first
      | exact Nat.lt_succ_self _
      | exact Nat.lt_succ_of_le (Nat.min_le_right _ _)

/-- Defining recursion for `aciagState`. -/
theorem aciagState_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagState f τ γ α θ₀ k =
      match k with
      | 0 => (θ₀, θ₀)
      | n + 1 =>
        let g := curvatureGradSurrogate f
          (fun i ↦ (aciagState f τ γ α θ₀ (min (τ n i) n)).2) (aciagState f τ γ α θ₀ n).2
        let θNext := (aciagState f τ γ α θ₀ n).2 - γ • g
        (θNext, θNext + α • (θNext - (aciagState f τ γ α θ₀ n).1)) := by
  cases k <;> rw [aciagState]

@[simp, grind =]
theorem aciagState_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) :
    aciagState f τ γ α θ₀ 0 = (θ₀, θ₀) := by
  rw [aciagState]

/-- Primary iterate sequence `θ^k` of the `A-CIAG` algorithm. -/
def aciagIter {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) : H :=
  (aciagState f τ γ α θ₀ k).1

/-- Extrapolated iterate sequence `θ_ex^k` of the `A-CIAG` algorithm. -/
def aciagExtrap {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) : H :=
  (aciagState f τ γ α θ₀ k).2

/-- Shifted previous iterate `θ^{k-1}` for `A-CIAG` (equal to `θ₀` at `k = 0`). -/
def aciagPrevIter {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) : ℕ → H
  | 0 => θ₀
  | k + 1 => aciagIter f τ γ α θ₀ k

/-- Curvature-aided aggregated gradient estimator `g_ACIAG^k` evaluated at `θ_ex^k`. -/
def aciagGrad {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) : H :=
  curvatureGradSurrogate f (fun i ↦ aciagExtrap f τ γ α θ₀ (min (τ k i) k))
    (aciagExtrap f τ γ α θ₀ k)

/-- Defining formula for `aciagGrad`. -/
theorem aciagGrad_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagGrad f τ γ α θ₀ k =
      curvatureGradSurrogate f (fun i ↦ aciagExtrap f τ γ α θ₀ (min (τ k i) k))
        (aciagExtrap f τ γ α θ₀ k) := rfl

/-- Defining recursion for `aciagIter`. -/
theorem aciagIter_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagIter f τ γ α θ₀ k =
      match k with
      | 0 => θ₀
      | n + 1 => aciagExtrap f τ γ α θ₀ n - γ • aciagGrad f τ γ α θ₀ n := by
  cases k with
  | zero => simp [aciagIter]
  | succ n =>
    simp only [aciagIter, aciagExtrap, aciagGrad_def]
    rw [aciagState_def]

/-- Defining recursion for `aciagExtrap`. -/
theorem aciagExtrap_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagExtrap f τ γ α θ₀ k =
      match k with
      | 0 => θ₀
      | n + 1 =>
        aciagIter f τ γ α θ₀ (n + 1) +
          α • (aciagIter f τ γ α θ₀ (n + 1) - aciagIter f τ γ α θ₀ n) := by
  cases k with
  | zero => simp [aciagExtrap]
  | succ n =>
    simp only [aciagIter, aciagExtrap]
    rw [aciagState_def]

/-- Defining recursion for `aciagPrevIter`. -/
theorem aciagPrevIter_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagPrevIter f τ γ α θ₀ k =
      match k with
      | 0 => θ₀
      | n + 1 => aciagIter f τ γ α θ₀ n := by
  cases k <;> rfl

@[simp, grind =]
theorem aciagIter_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) :
    aciagIter f τ γ α θ₀ 0 = θ₀ := by
  rw [aciagIter_def]

@[simp, grind =]
theorem aciagExtrap_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) :
    aciagExtrap f τ γ α θ₀ 0 = θ₀ := by
  rw [aciagExtrap_def]

@[simp, grind =]
theorem aciagPrevIter_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) :
    aciagPrevIter f τ γ α θ₀ 0 = θ₀ := rfl

@[simp, grind =]
theorem aciagPrevIter_succ {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagPrevIter f τ γ α θ₀ (k + 1) = aciagIter f τ γ α θ₀ k := rfl

@[simp, grind =]
theorem aciagGrad_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) :
    aciagGrad f τ γ α θ₀ 0 = ∑ i : Fin m, gradient (f i) θ₀ := by
  simp [aciagGrad_def]

@[simp, grind =]
theorem aciagIter_succ {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagIter f τ γ α θ₀ (k + 1) = aciagExtrap f τ γ α θ₀ k - γ • aciagGrad f τ γ α θ₀ k := by
  rw [aciagIter_def]

@[simp, grind =]
theorem aciagExtrap_succ {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagExtrap f τ γ α θ₀ (k + 1) =
      aciagIter f τ γ α θ₀ (k + 1) +
        α • (aciagIter f τ γ α θ₀ (k + 1) - aciagIter f τ γ α θ₀ k) := by
  rw [aciagExtrap_def]

/-- Uniform Nesterov extrapolation formula `θ_ex^k = θ^k + α • (θ^k - θ^{k-1})` valid for every
`k : ℕ` (including `k = 0`). -/
theorem aciagExtrap_eq_add_smul_sub_prev {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    aciagExtrap f τ γ α θ₀ k =
      aciagIter f τ γ α θ₀ k +
        α • (aciagIter f τ γ α θ₀ k - aciagPrevIter f τ γ α θ₀ k) := by
  cases k <;> simp

/-- Extrapolation displacement `θ_ex^k - θ^k = α • (θ^k - θ^{k-1})` for all `k : ℕ`. -/
theorem aciagExtrap_sub_aciagIter {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (k : ℕ) :
    aciagExtrap f τ γ α θ₀ k - aciagIter f τ γ α θ₀ k =
      α • (aciagIter f τ γ α θ₀ k - aciagPrevIter f τ γ α θ₀ k) := by
  rw [aciagExtrap_eq_add_smul_sub_prev, add_sub_cancel_left]

/-- Under `IsBoundedDelay K τ`, `aciagGrad` evaluates component memory directly at `τ k i`. -/
theorem aciagGrad_eq_of_isBoundedDelay {m K : ℕ} {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay K τ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    aciagGrad f τ γ α θ₀ k =
      curvatureGradSurrogate f (fun i ↦ aciagExtrap f τ γ α θ₀ (τ k i))
        (aciagExtrap f τ γ α θ₀ k) := by
  simp only [aciagGrad_def, hτ.min_eq]

/-- Gradient tracking error `e_ACIAG^k = g_ACIAG^k - ∇ F(θ_ex^k)` of `A-CIAG` at step `k`. -/
def aciagGradError {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) : H :=
  aciagGrad f τ γ α θ₀ k - gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ k)

/-- Defining formula for `aciagGradError`. -/
theorem aciagGradError_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (k : ℕ) :
    aciagGradError f τ γ α θ₀ k =
      aciagGrad f τ γ α θ₀ k - gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ k) := rfl

/-- Decomposition `aciagGrad = gradient (finiteSumObj f) (aciagExtrap) + aciagGradError`. -/
theorem aciagGrad_eq_grad_add_err {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (k : ℕ) :
    aciagGrad f τ γ α θ₀ k =
      gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ k) + aciagGradError f τ γ α θ₀ k := by
  rw [aciagGradError_def, add_sub_cancel]

/-- Perturbed accelerated-gradient form of the `A-CIAG` update:
`θ^{k+1} = θ_ex^k - γ • (∇ F(θ_ex^k) + e_ACIAG^k)`. -/
theorem aciagIter_succ_eq_sub_grad_add_err {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    aciagIter f τ γ α θ₀ (k + 1) =
      aciagExtrap f τ γ α θ₀ k -
        γ • (gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ k) +
          aciagGradError f τ γ α θ₀ k) := by
  rw [aciagIter_succ, aciagGrad_eq_grad_add_err]

/-- Quadratic Taylor bound on `‖aciagGradError‖` under Lipschitz component Hessians and bounded
delay. -/
theorem norm_aciagGradError_le {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (h : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hτ : IsBoundedDelay K τ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    ‖aciagGradError f τ γ α θ₀ k‖ ≤
      ∑ i : Fin m,
        L_Hi i / 2 * ‖aciagExtrap f τ γ α θ₀ k - aciagExtrap f τ γ α θ₀ (τ k i)‖ ^ 2 := by
  rw [aciagGradError_def, aciagGrad_eq_of_isBoundedDelay hτ]
  exact norm_curvatureGradSurrogate_sub_gradient_le h _ _

/-- At zero momentum (`α = 0`), `A-CIAG` extrapolated and primary iterates coincide with `CIAG`. -/
theorem aciagIter_zero_extrap {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) :
    ∀ k : ℕ, aciagIter f τ γ 0 θ₀ k = ciagIter f τ γ θ₀ k ∧
      aciagExtrap f τ γ 0 θ₀ k = ciagIter f τ γ θ₀ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ n =>
      have hn : aciagIter f τ γ 0 θ₀ n = ciagIter f τ γ θ₀ n ∧
          aciagExtrap f τ γ 0 θ₀ n = ciagIter f τ γ θ₀ n := ih n (Nat.lt_succ_self n)
      have hgrad : aciagGrad f τ γ 0 θ₀ n = ciagGrad f τ γ θ₀ n := by
        rw [aciagGrad_def, ciagGrad_def, hn.2]
        congr 1
        ext i
        exact (ih (min (τ n i) n) (Nat.lt_succ_of_le (Nat.min_le_right _ _))).2
      have hnext : aciagIter f τ γ 0 θ₀ (n + 1) = ciagIter f τ γ θ₀ (n + 1) := by
        rw [aciagIter_succ, ciagIter_succ, hn.2, hgrad]
      refine ⟨hnext, ?_⟩
      rw [aciagExtrap_succ, zero_smul, add_zero, hnext]

/-- Function-value optimality gap `h^{(k)} = F(θ^k) - F(θ^⋆)` for `A-CIAG`. -/
def aciagFuncGap {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ θStar : H)
    (k : ℕ) : ℝ :=
  finiteSumObj f (aciagIter f τ γ α θ₀ k) - finiteSumObj f θStar

/-- Defining formula for `aciagFuncGap`. -/
theorem aciagFuncGap_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ θStar : H) (k : ℕ) :
    aciagFuncGap f τ γ α θ₀ θStar k =
      finiteSumObj f (aciagIter f τ γ α θ₀ k) - finiteSumObj f θStar := rfl

@[simp, grind =]
theorem aciagFuncGap_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ θStar : H) :
    aciagFuncGap f τ γ α θ₀ θStar 0 = finiteSumObj f θ₀ - finiteSumObj f θStar := by
  simp [aciagFuncGap_def]

end Algorithms

/-! ### 5. Incremental memory state and loop invariants -/

/-- Incremental curvature-tracking memory state storing the visited component indices, stale
component parameter vectors `θMem`, accumulated affine vector `b`, and accumulated Hessian
continuous linear operator `hOp`. -/
@[ext]
structure IncrementalMemory (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (m : ℕ) where
  /-- Component indices accessed at least once so far. -/
  visited : Finset (Fin m)
  /-- Stored stale parameter vector for each component index. -/
  θMem : Fin m → H
  /-- Accumulated affine gradient-minus-curvature vector `b^k`. -/
  b : H
  /-- Accumulated Hessian continuous linear operator `H^k`. -/
  hOp : H →L[ℝ] H

section IncrementalMemoryInit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Initial empty incremental memory `(∅, fun _ ↦ θ₀, 0, 0)`. -/
def initIncrementalMemory {m : ℕ} (θ₀ : H) : IncrementalMemory H m :=
  ⟨∅, fun _ ↦ θ₀, 0, 0⟩

/-- Defining formula for `initIncrementalMemory`. -/
theorem initIncrementalMemory_def {m : ℕ} (θ₀ : H) :
    initIncrementalMemory θ₀ = (⟨∅, fun _ ↦ θ₀, 0, 0⟩ : IncrementalMemory H m) := rfl

@[simp, grind =]
theorem visited_initIncrementalMemory {m : ℕ} (θ₀ : H) :
    (initIncrementalMemory θ₀ : IncrementalMemory H m).visited = ∅ := rfl

@[simp, grind =]
theorem θMem_initIncrementalMemory {m : ℕ} (θ₀ : H) (i : Fin m) :
    (initIncrementalMemory θ₀ : IncrementalMemory H m).θMem i = θ₀ := rfl

@[simp, grind =]
theorem b_initIncrementalMemory {m : ℕ} (θ₀ : H) :
    (initIncrementalMemory θ₀ : IncrementalMemory H m).b = 0 := rfl

@[simp, grind =]
theorem hOp_initIncrementalMemory {m : ℕ} (θ₀ : H) :
    (initIncrementalMemory θ₀ : IncrementalMemory H m).hOp = 0 := rfl

end IncrementalMemoryInit

section IncrementalMemory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step incremental memory update when component `i` is accessed with new memory vector
`vNew`, performing self-initialization if `i ∉ state.visited` and rank-one replacement if
`i ∈ state.visited`. -/
def stepIncrementalMemory {m : ℕ} (f : Fin m → H → ℝ) (state : IncrementalMemory H m)
    (i : Fin m) (vNew : H) : IncrementalMemory H m :=
  let θNext := Function.update state.θMem i vNew
  if i ∈ state.visited then
    let θOld := state.θMem i
    ⟨insert i state.visited, θNext,
      state.b - gradient (f i) θOld + gradient (f i) vNew +
        TauCeti.hessianOperator (f i) θOld θOld - TauCeti.hessianOperator (f i) vNew vNew,
      state.hOp - TauCeti.hessianOperator (f i) θOld + TauCeti.hessianOperator (f i) vNew⟩
  else
    ⟨insert i state.visited, θNext,
      state.b + gradient (f i) vNew - TauCeti.hessianOperator (f i) vNew vNew,
      state.hOp + TauCeti.hessianOperator (f i) vNew⟩

/-- Defining formula for `stepIncrementalMemory`. -/
theorem stepIncrementalMemory_def {m : ℕ} (f : Fin m → H → ℝ) (state : IncrementalMemory H m)
    (i : Fin m) (vNew : H) :
    stepIncrementalMemory f state i vNew =
      let θNext := Function.update state.θMem i vNew
      if i ∈ state.visited then
        let θOld := state.θMem i
        ⟨insert i state.visited, θNext,
          state.b - gradient (f i) θOld + gradient (f i) vNew +
            TauCeti.hessianOperator (f i) θOld θOld - TauCeti.hessianOperator (f i) vNew vNew,
          state.hOp - TauCeti.hessianOperator (f i) θOld + TauCeti.hessianOperator (f i) vNew⟩
      else
        ⟨insert i state.visited, θNext,
          state.b + gradient (f i) vNew - TauCeti.hessianOperator (f i) vNew vNew,
          state.hOp + TauCeti.hessianOperator (f i) vNew⟩ := rfl

@[simp, grind =]
theorem visited_stepIncrementalMemory {m : ℕ} (f : Fin m → H → ℝ) (state : IncrementalMemory H m)
    (i : Fin m) (vNew : H) :
    (stepIncrementalMemory f state i vNew).visited = insert i state.visited := by
  rw [stepIncrementalMemory_def]
  split_ifs <;> rfl

@[simp, grind =]
theorem θMem_stepIncrementalMemory {m : ℕ} (f : Fin m → H → ℝ) (state : IncrementalMemory H m)
    (i : Fin m) (vNew : H) :
    (stepIncrementalMemory f state i vNew).θMem = Function.update state.θMem i vNew := by
  rw [stepIncrementalMemory_def]
  split_ifs <;> rfl

/-- Self-initialization branch (`i ∉ state.visited`) of `stepIncrementalMemory`. -/
theorem stepIncrementalMemory_of_notMem {m : ℕ} (f : Fin m → H → ℝ)
    (state : IncrementalMemory H m) {i : Fin m} (hi : i ∉ state.visited) (vNew : H) :
    stepIncrementalMemory f state i vNew =
      ⟨insert i state.visited, Function.update state.θMem i vNew,
        state.b + gradient (f i) vNew - TauCeti.hessianOperator (f i) vNew vNew,
        state.hOp + TauCeti.hessianOperator (f i) vNew⟩ := by
  simp [stepIncrementalMemory_def, hi]

/-- Replacement branch (`i ∈ state.visited`) of `stepIncrementalMemory`. -/
theorem stepIncrementalMemory_of_mem {m : ℕ} (f : Fin m → H → ℝ)
    (state : IncrementalMemory H m) {i : Fin m} (hi : i ∈ state.visited) (vNew : H) :
    stepIncrementalMemory f state i vNew =
      ⟨insert i state.visited, Function.update state.θMem i vNew,
        state.b - gradient (f i) (state.θMem i) + gradient (f i) vNew +
          TauCeti.hessianOperator (f i) (state.θMem i) (state.θMem i) -
          TauCeti.hessianOperator (f i) vNew vNew,
        state.hOp - TauCeti.hessianOperator (f i) (state.θMem i) +
          TauCeti.hessianOperator (f i) vNew⟩ := by
  simp [stepIncrementalMemory_def, hi]

/-- Accumulated incremental memory state after `n` component updates `(sel 0, v 0), ...,
(sel (n - 1), v (n - 1))`. At iteration `k`, after updating component `sel k` with `v k`, the
active memory state is `incrementalMemoryRun f sel v θ₀ (k + 1)`. -/
def incrementalMemoryRun {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m) (v : ℕ → H) (θ₀ : H) :
    ℕ → IncrementalMemory H m
  | 0 => initIncrementalMemory θ₀
  | k + 1 => stepIncrementalMemory f (incrementalMemoryRun f sel v θ₀ k) (sel k) (v k)

/-- Defining recursion for `incrementalMemoryRun`. -/
theorem incrementalMemoryRun_def {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m) (v : ℕ → H)
    (θ₀ : H) (n : ℕ) :
    incrementalMemoryRun f sel v θ₀ n =
      match n with
      | 0 => initIncrementalMemory θ₀
      | k + 1 => stepIncrementalMemory f (incrementalMemoryRun f sel v θ₀ k) (sel k) (v k) := by
  cases n <;> rfl

@[simp, grind =]
theorem incrementalMemoryRun_zero {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m) (v : ℕ → H)
    (θ₀ : H) :
    incrementalMemoryRun f sel v θ₀ 0 = initIncrementalMemory θ₀ := rfl

@[simp, grind =]
theorem incrementalMemoryRun_succ {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m) (v : ℕ → H)
    (θ₀ : H) (k : ℕ) :
    incrementalMemoryRun f sel v θ₀ (k + 1) =
      stepIncrementalMemory f (incrementalMemoryRun f sel v θ₀ k) (sel k) (v k) := rfl

/-- Loop invariant for `b`: at every step `n`, `b` equals the sum over `visited` of
`∇ f_i(θMem i) - ∇² f_i(θMem i)(θMem i)`. -/
theorem b_incrementalMemoryRun {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m) (v : ℕ → H)
    (θ₀ : H) (n : ℕ) :
    (incrementalMemoryRun f sel v θ₀ n).b =
      ∑ i ∈ (incrementalMemoryRun f sel v θ₀ n).visited,
        (gradient (f i) ((incrementalMemoryRun f sel v θ₀ n).θMem i) -
          TauCeti.hessianOperator (f i) ((incrementalMemoryRun f sel v θ₀ n).θMem i)
            ((incrementalMemoryRun f sel v θ₀ n).θMem i)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    set st := incrementalMemoryRun f sel v θ₀ k
    set ik := sel k
    set vk := v k
    let φ : Fin m → H → H := fun i w ↦
      gradient (f i) w - TauCeti.hessianOperator (f i) w w
    rw [incrementalMemoryRun_succ, visited_stepIncrementalMemory, θMem_stepIncrementalMemory]
    by_cases hik : ik ∈ st.visited
    · rw [stepIncrementalMemory_of_mem f st hik vk, Finset.insert_eq_of_mem hik]
      dsimp only
      have hprev : ∑ i ∈ st.visited, φ i (st.θMem i) =
          φ ik (st.θMem ik) + ∑ i ∈ st.visited.erase ik, φ i (st.θMem i) :=
        (Finset.add_sum_erase st.visited (fun i ↦ φ i (st.θMem i)) hik).symm
      have hnext : ∑ i ∈ st.visited, φ i (Function.update st.θMem ik vk i) =
          φ ik vk + ∑ i ∈ st.visited.erase ik, φ i (st.θMem i) := by
        rw [← Finset.add_sum_erase st.visited _ hik, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      change st.b - gradient (f ik) (st.θMem ik) + gradient (f ik) vk +
          TauCeti.hessianOperator (f ik) (st.θMem ik) (st.θMem ik) -
          TauCeti.hessianOperator (f ik) vk vk =
        ∑ i ∈ st.visited, φ i (Function.update st.θMem ik vk i)
      rw [hnext, ih, hprev]
      dsimp only [φ]
      abel
    · rw [stepIncrementalMemory_of_notMem f st hik vk, Finset.sum_insert hik,
        Function.update_self]
      dsimp only
      have hrest : ∑ i ∈ st.visited,
          φ i (Function.update st.θMem ik vk i) = ∑ i ∈ st.visited, φ i (st.θMem i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ ik := fun h ↦ hik (h ▸ hj)
        rw [Function.update_of_ne hne]
      change st.b + gradient (f ik) vk - TauCeti.hessianOperator (f ik) vk vk =
        φ ik vk + ∑ i ∈ st.visited, φ i (Function.update st.θMem ik vk i)
      rw [hrest, ih]
      dsimp only [φ]
      abel

/-- Loop invariant for `hOp`: at every step `n`, `hOp` equals the sum over `visited` of
`∇² f_i(θMem i)`. -/
theorem hOp_incrementalMemoryRun {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m) (v : ℕ → H)
    (θ₀ : H) (n : ℕ) :
    (incrementalMemoryRun f sel v θ₀ n).hOp =
      ∑ i ∈ (incrementalMemoryRun f sel v θ₀ n).visited,
        TauCeti.hessianOperator (f i) ((incrementalMemoryRun f sel v θ₀ n).θMem i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    set st := incrementalMemoryRun f sel v θ₀ k
    set ik := sel k
    set vk := v k
    rw [incrementalMemoryRun_succ, visited_stepIncrementalMemory, θMem_stepIncrementalMemory]
    by_cases hik : ik ∈ st.visited
    · rw [stepIncrementalMemory_of_mem f st hik vk, Finset.insert_eq_of_mem hik]
      dsimp only
      have hprev : ∑ i ∈ st.visited, TauCeti.hessianOperator (f i) (st.θMem i) =
          TauCeti.hessianOperator (f ik) (st.θMem ik) +
            ∑ i ∈ st.visited.erase ik, TauCeti.hessianOperator (f i) (st.θMem i) :=
        (Finset.add_sum_erase st.visited _ hik).symm
      have hnext : ∑ i ∈ st.visited,
            TauCeti.hessianOperator (f i) (Function.update st.θMem ik vk i) =
          TauCeti.hessianOperator (f ik) vk +
            ∑ i ∈ st.visited.erase ik, TauCeti.hessianOperator (f i) (st.θMem i) := by
        rw [← Finset.add_sum_erase st.visited _ hik, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hnext, ih, hprev]
      abel
    · rw [stepIncrementalMemory_of_notMem f st hik vk, Finset.sum_insert hik,
        Function.update_self]
      dsimp only
      have hrest : ∑ i ∈ st.visited,
            TauCeti.hessianOperator (f i) (Function.update st.θMem ik vk i) =
          ∑ i ∈ st.visited, TauCeti.hessianOperator (f i) (st.θMem i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ ik := fun h ↦ hik (h ▸ hj)
        rw [Function.update_of_ne hne]
      rw [hrest, ih]
      abel

/-- Characterization of `visited` after step `k`: `i ∈ visited` iff `sel t = i` for some `t ≤ k`. -/
theorem mem_visited_incrementalMemoryRun_succ_iff {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m)
    (v : ℕ → H) (θ₀ : H) (k : ℕ) (i : Fin m) :
    i ∈ (incrementalMemoryRun f sel v θ₀ (k + 1)).visited ↔ ∃ t ≤ k, sel t = i := by
  induction k with
  | zero =>
    simp only [incrementalMemoryRun_succ, incrementalMemoryRun_zero,
      visited_stepIncrementalMemory, visited_initIncrementalMemory, Finset.mem_insert,
      Finset.notMem_empty, or_false, Nat.le_zero, exists_eq_left]
    exact eq_comm
  | succ k ih =>
    rw [incrementalMemoryRun_succ, visited_stepIncrementalMemory, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨t, htk, hti⟩)
      · exact ⟨k + 1, le_rfl, rfl⟩
      · exact ⟨t, Nat.le_succ_of_le htk, hti⟩
    · rintro ⟨t, htk, hti⟩
      rcases Nat.of_le_succ htk with hle | rfl
      · exact Or.inr ⟨t, hle, hti⟩
      · exact Or.inl hti.symm

/-- Loop invariant for `θMem`: after step `k`, every visited component `i` stores
`v (delayIndex sel k i)`. -/
theorem θMem_incrementalMemoryRun_succ_of_mem {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m)
    (v : ℕ → H) (θ₀ : H) (k : ℕ) {i : Fin m}
    (hi : i ∈ (incrementalMemoryRun f sel v θ₀ (k + 1)).visited) :
    (incrementalMemoryRun f sel v θ₀ (k + 1)).θMem i = v (delayIndex sel k i) := by
  induction k with
  | zero =>
    rw [mem_visited_incrementalMemoryRun_succ_iff] at hi
    obtain ⟨t, ht0, hti⟩ := hi
    have ht : t = 0 := Nat.le_zero.1 ht0
    subst ht
    subst hti
    simp
  | succ k ih =>
    by_cases hsel : sel (k + 1) = i
    · subst hsel
      simp [Function.update_self]
    · have hi_prev : i ∈ (incrementalMemoryRun f sel v θ₀ (k + 1)).visited := by
        rw [incrementalMemoryRun_succ, visited_stepIncrementalMemory, Finset.mem_insert] at hi
        exact hi.resolve_left (Ne.symm hsel)
      rw [incrementalMemoryRun_succ, θMem_stepIncrementalMemory,
        Function.update_of_ne (Ne.symm hsel), delayIndex_succ_of_ne hsel]
      exact ih hi_prev

/-- When `v 0 = θ₀` (as in both `CIAG` and `A-CIAG`), `θMem i = v (delayIndex sel k i)` holds for
every component `i : Fin m` at every step `k` (even before `i` is first visited). -/
theorem θMem_incrementalMemoryRun_succ_of_init_eq {m : ℕ} (f : Fin m → H → ℝ) (sel : ℕ → Fin m)
    {v : ℕ → H} {θ₀ : H} (hv0 : v 0 = θ₀) (k : ℕ) (i : Fin m) :
    (incrementalMemoryRun f sel v θ₀ (k + 1)).θMem i = v (delayIndex sel k i) := by
  by_cases hi : i ∈ (incrementalMemoryRun f sel v θ₀ (k + 1)).visited
  · exact θMem_incrementalMemoryRun_succ_of_mem f sel v θ₀ k hi
  · have hne : ∀ t ≤ k, sel t ≠ i := by
      intro t htk hti
      exact hi ((mem_visited_incrementalMemoryRun_succ_iff f sel v θ₀ k i).2 ⟨t, htk, hti⟩)
    have hunvis : ∀ n ≤ k + 1, (incrementalMemoryRun f sel v θ₀ n).θMem i = θ₀ := by
      intro n hn
      induction n with
      | zero => rfl
      | succ r ihr =>
        have hrk : r ≤ k := Nat.lt_succ_iff.1 hn
        rw [incrementalMemoryRun_succ, θMem_stepIncrementalMemory,
          Function.update_of_ne (Ne.symm (hne r hrk))]
        exact ihr (Nat.le_of_lt hn)
    rw [hunvis (k + 1) le_rfl, delayIndex_eq_zero_of_forall_ne hne, hv0]

/-- Once every component has been visited (`visited = Finset.univ`), the incremental affine form
`b + hOp θ` equals `curvatureGradSurrogate f θMem θ` and `curvatureGradSurrogate` at
`i ↦ v (delayIndex sel k i)`. -/
theorem surrogate_eq_incrementalMemoryRun_of_visited_eq_univ {m : ℕ} (f : Fin m → H → ℝ)
    (sel : ℕ → Fin m) (v : ℕ → H) (θ₀ : H) {k : ℕ}
    (hvis : (incrementalMemoryRun f sel v θ₀ (k + 1)).visited = Finset.univ) (θ : H) :
    (incrementalMemoryRun f sel v θ₀ (k + 1)).b +
        (incrementalMemoryRun f sel v θ₀ (k + 1)).hOp θ =
      curvatureGradSurrogate f (incrementalMemoryRun f sel v θ₀ (k + 1)).θMem θ ∧
    curvatureGradSurrogate f (incrementalMemoryRun f sel v θ₀ (k + 1)).θMem θ =
      curvatureGradSurrogate f (fun i ↦ v (delayIndex sel k i)) θ := by
  refine ⟨?_, ?_⟩
  · rw [b_incrementalMemoryRun, hOp_incrementalMemoryRun, hvis, curvatureGradSurrogate_def]
  · congr 1
    ext i
    exact θMem_incrementalMemoryRun_succ_of_mem f sel v θ₀ k (hvis.symm ▸ Finset.mem_univ i)

/-- Under cyclic selection `cyclicSel hm` with `m - 1 ≤ k`, every component has been visited by
step `k` (`visited = Finset.univ`). -/
theorem visited_incrementalMemoryRun_cyclicSel_eq_univ {m : ℕ} (hm : 0 < m)
    (f : Fin m → H → ℝ) (v : ℕ → H) (θ₀ : H) {k : ℕ} (hk : m - 1 ≤ k) :
    (incrementalMemoryRun f (cyclicSel hm) v θ₀ (k + 1)).visited = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true, mem_visited_incrementalMemoryRun_succ_iff]
  obtain ⟨t, -, htk, hti⟩ := exists_cyclicSel_eq_of_sub_one_le hm hk i
  exact ⟨t, htk, hti⟩

end IncrementalMemory

/-! ### 6. Regularized linear-model specialization and rank-one updates -/

section LinearModelDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Regularized linear-model component objective
`f_i(θ) = g(⟪θ, x⟫_ℝ) + (ρ / 2) * ‖θ‖ ^ 2`. -/
def linearModelComp (g : ℝ → ℝ) (x : H) (ρ : ℝ) (θ : H) : ℝ :=
  g ⟪θ, x⟫_ℝ + (ρ / 2) * ‖θ‖ ^ 2

/-- Function-level unfolding of `linearModelComp`. -/
theorem linearModelComp_def (g : ℝ → ℝ) (x : H) (ρ : ℝ) :
    linearModelComp g x ρ = fun θ ↦ g ⟪θ, x⟫_ℝ + (ρ / 2) * ‖θ‖ ^ 2 := rfl

@[simp, grind =]
theorem linearModelComp_apply (g : ℝ → ℝ) (x : H) (ρ : ℝ) (θ : H) :
    linearModelComp g x ρ θ = g ⟪θ, x⟫_ℝ + (ρ / 2) * ‖θ‖ ^ 2 := rfl

end LinearModelDef

section LinearModelCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise `HasGradientAt` formula for `linearModelComp g x ρ` at `θ`. -/
theorem hasGradientAt_linearModelComp {g : ℝ → ℝ} {x θ : H} (hg : DifferentiableAt ℝ g ⟪θ, x⟫_ℝ)
    (ρ : ℝ) :
    HasGradientAt (linearModelComp g x ρ) (deriv g ⟪θ, x⟫_ℝ • x + ρ • θ) θ := by
  have hinner : HasGradientAt (fun y : H ↦ ⟪y, x⟫_ℝ) x θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomm : (fun y : H ↦ ⟪y, x⟫_ℝ) = innerSL ℝ x := funext fun y ↦ real_inner_comm x y
    rw [hcomm]
    exact (innerSL ℝ x).hasFDerivAt.congr_fderiv (by ext v; simp)
  have hterm1 : HasGradientAt (fun y : H ↦ g ⟪y, x⟫_ℝ) (deriv g ⟪θ, x⟫_ℝ • x) θ :=
    HasDerivAt.comp_hasGradientAt (g := fun y : H ↦ ⟪y, x⟫_ℝ) hg.hasDerivAt hinner
  have hterm2 : HasGradientAt (fun y : H ↦ (ρ / 2) * ‖y‖ ^ 2) (ρ • θ) θ := by
    simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add ρ 0 θ
  rw [hasGradientAt_iff_hasFDerivAt] at hterm1 hterm2 ⊢
  rw [linearModelComp_def, map_add]
  exact hterm1.add hterm2

/-- Global Fréchet differentiability of `linearModelComp g x ρ` when `g` is differentiable. -/
theorem differentiable_linearModelComp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x : H) (ρ : ℝ) :
    Differentiable ℝ (linearModelComp g x ρ) :=
  fun θ ↦ (hasGradientAt_linearModelComp (hg ⟪θ, x⟫_ℝ) ρ).differentiableAt

/-- Gradient formula `∇ f_i(θ) = g'(⟪θ, x⟫_ℝ) • x + ρ • θ` for a regularized linear-model
component. -/
theorem gradient_linearModelComp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x : H) (ρ : ℝ) (θ : H) :
    gradient (linearModelComp g x ρ) θ = deriv g ⟪θ, x⟫_ℝ • x + ρ • θ :=
  (hasGradientAt_linearModelComp (hg ⟪θ, x⟫_ℝ) ρ).gradient

/-- Rank-one-plus-identity Hessian operator formula
`∇² f_i(θ) = g''(⟪θ, x⟫_ℝ) • (innerSL ℝ x).smulRight x + ρ • id` for a regularized linear-model
component. -/
theorem hessianOperator_linearModelComp {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (x : H) (ρ : ℝ) (θ : H) :
    TauCeti.hessianOperator (linearModelComp g x ρ) θ =
      deriv (deriv g) ⟪θ, x⟫_ℝ • (innerSL ℝ x).smulRight x + ρ • ContinuousLinearMap.id ℝ H := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad_eq : gradient (linearModelComp g x ρ) = fun y : H ↦ deriv g ⟪y, x⟫_ℝ • x + ρ • y :=
    funext fun y ↦ gradient_linearModelComp hg x ρ y
  rw [hgrad_eq]
  have hinner : HasFDerivAt (fun y : H ↦ ⟪y, x⟫_ℝ) (innerSL ℝ x) θ := by
    have hcomm : (fun y : H ↦ ⟪y, x⟫_ℝ) = innerSL ℝ x := funext fun y ↦ real_inner_comm x y
    rw [hcomm]
    exact (innerSL ℝ x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : H ↦ deriv g ⟪y, x⟫_ℝ)
      (deriv (deriv g) ⟪θ, x⟫_ℝ • innerSL ℝ x) θ := by
    refine ((hg' ⟪θ, x⟫_ℝ).hasDerivAt.comp_hasFDerivAt θ hinner).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hterm1 : HasFDerivAt (fun y : H ↦ deriv g ⟪y, x⟫_ℝ • x)
      (deriv (deriv g) ⟪θ, x⟫_ℝ • (innerSL ℝ x).smulRight x) θ := by
    refine (hcomp.smul_const x).congr_fderiv ?_
    ext v
    simp [smul_smul]
  have hterm2 : HasFDerivAt (fun y : H ↦ ρ • y) (ρ • ContinuousLinearMap.id ℝ H) θ :=
    (hasFDerivAt_id θ).const_smul ρ
  exact (hterm1.add hterm2).fderiv

/-- Pointwise action of `hessianOperator (linearModelComp g x ρ) θ` on a vector `v : H`. -/
theorem hessianOperator_linearModelComp_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (x : H) (ρ : ℝ) (θ v : H) :
    TauCeti.hessianOperator (linearModelComp g x ρ) θ v =
      (deriv (deriv g) ⟪θ, x⟫_ℝ * ⟪v, x⟫_ℝ) • x + ρ • v := by
  rw [hessianOperator_linearModelComp hg hg' x ρ θ]
  simp [real_inner_comm x v, smul_smul]

/-- Single-point cancellation of `ρ • θ` in `∇ f_i(θ) - ∇² f_i(θ) θ`: the affine curvature-aided
offset lies along `x` and depends on `θ` solely through the scalar inner product `⟪θ, x⟫_ℝ`. -/
theorem gradient_sub_hessianOperator_self_linearModelComp {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (x : H) (ρ : ℝ) (θ : H) :
    gradient (linearModelComp g x ρ) θ -
        TauCeti.hessianOperator (linearModelComp g x ρ) θ θ =
      (deriv g ⟪θ, x⟫_ℝ - deriv (deriv g) ⟪θ, x⟫_ℝ * ⟪θ, x⟫_ℝ) • x := by
  rw [gradient_linearModelComp hg x ρ θ, hessianOperator_linearModelComp_apply hg hg' x ρ θ θ,
    sub_smul]
  abel

/-- Incremental `b^k` difference identity for `linearModelComp`: the `ρ` regularization terms
cancel out completely, so the update depends on `θOld` and `θNew` strictly via `⟪θOld, x⟫_ℝ` and
`⟪θNew, x⟫_ℝ`. -/
theorem linearModelComp_b_increment {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (x : H) (ρ : ℝ) (bPrev θOld θNew : H) :
    bPrev - gradient (linearModelComp g x ρ) θOld + gradient (linearModelComp g x ρ) θNew +
        TauCeti.hessianOperator (linearModelComp g x ρ) θOld θOld -
        TauCeti.hessianOperator (linearModelComp g x ρ) θNew θNew =
      bPrev + (deriv g ⟪θNew, x⟫_ℝ - deriv g ⟪θOld, x⟫_ℝ) • x +
        (deriv (deriv g) ⟪θOld, x⟫_ℝ * ⟪θOld, x⟫_ℝ) • x -
        (deriv (deriv g) ⟪θNew, x⟫_ℝ * ⟪θNew, x⟫_ℝ) • x := by
  have hold := gradient_sub_hessianOperator_self_linearModelComp hg hg' x ρ θOld
  have hnew := gradient_sub_hessianOperator_self_linearModelComp hg hg' x ρ θNew
  have hrew : bPrev - gradient (linearModelComp g x ρ) θOld +
        gradient (linearModelComp g x ρ) θNew +
        TauCeti.hessianOperator (linearModelComp g x ρ) θOld θOld -
        TauCeti.hessianOperator (linearModelComp g x ρ) θNew θNew =
      bPrev -
        (gradient (linearModelComp g x ρ) θOld -
          TauCeti.hessianOperator (linearModelComp g x ρ) θOld θOld) +
        (gradient (linearModelComp g x ρ) θNew -
          TauCeti.hessianOperator (linearModelComp g x ρ) θNew θNew) := by abel
  rw [hrew, hold, hnew, sub_smul, sub_smul, sub_smul]
  abel

/-- Incremental `H^k` rank-one difference identity for `linearModelComp`: the `ρ • id` terms
cancel out, leaving `(g''(⟪θNew, x⟫_ℝ) - g''(⟪θOld, x⟫_ℝ)) • (x x^⊤)`. -/
theorem linearModelComp_hOp_increment {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (x : H) (ρ : ℝ) (hPrev : H →L[ℝ] H) (θOld θNew : H) :
    hPrev - TauCeti.hessianOperator (linearModelComp g x ρ) θOld +
        TauCeti.hessianOperator (linearModelComp g x ρ) θNew =
      hPrev + (deriv (deriv g) ⟪θNew, x⟫_ℝ - deriv (deriv g) ⟪θOld, x⟫_ℝ) •
        (innerSL ℝ x).smulRight x := by
  rw [hessianOperator_linearModelComp hg hg' x ρ θOld,
    hessianOperator_linearModelComp hg hg' x ρ θNew, sub_smul]
  abel

/-- Direct specialization of `(stepIncrementalMemory ...).b` and `(stepIncrementalMemory ...).hOp`
in the replacement regime (`i ∈ state.visited`) for a family of regularized linear-model
components `fun j ↦ linearModelComp (g j) (x j) ρ`. -/
theorem stepIncrementalMemory_linearModelComp_of_mem {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hg' : ∀ j : Fin m, Differentiable ℝ (deriv (g j))) (x : Fin m → H) (ρ : ℝ)
    (state : IncrementalMemory H m) {i : Fin m} (hi : i ∈ state.visited) (θNew : H) :
    (stepIncrementalMemory (fun j ↦ linearModelComp (g j) (x j) ρ) state i θNew).b =
      state.b + (deriv (g i) ⟪θNew, x i⟫_ℝ - deriv (g i) ⟪state.θMem i, x i⟫_ℝ) • x i +
        (deriv (deriv (g i)) ⟪state.θMem i, x i⟫_ℝ * ⟪state.θMem i, x i⟫_ℝ) • x i -
        (deriv (deriv (g i)) ⟪θNew, x i⟫_ℝ * ⟪θNew, x i⟫_ℝ) • x i ∧
    (stepIncrementalMemory (fun j ↦ linearModelComp (g j) (x j) ρ) state i θNew).hOp =
      state.hOp +
        (deriv (deriv (g i)) ⟪θNew, x i⟫_ℝ - deriv (deriv (g i)) ⟪state.θMem i, x i⟫_ℝ) •
          (innerSL ℝ (x i)).smulRight (x i) := by
  rw [stepIncrementalMemory_of_mem _ state hi θNew]
  exact ⟨linearModelComp_b_increment (hg i) (hg' i) (x i) ρ state.b (state.θMem i) θNew,
    linearModelComp_hOp_increment (hg i) (hg' i) (x i) ρ state.hOp (state.θMem i) θNew⟩

end LinearModelCalculus

end Papers.arxiv_1806_00125

end

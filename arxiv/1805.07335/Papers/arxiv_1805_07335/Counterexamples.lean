module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sharpness Witnesses and Statement Discrepancies for Maximal Monotone Degree Theory

Explicit counterexamples on canonical Banach and Hilbert carriers documenting the statement
discrepancies and missing hypotheses in `arXiv:1805.07335v2`.

## Main declarations

- `UnsmoothUniformlyConvexPlane`, `uniformConvexSpace_of_finiteDimensional_strictConvexSpace`,
  `UnsmoothUniformlyConvexPlane.upperSupportDual`, `UnsmoothUniformlyConvexPlane.lowerSupportDual`,
  `UnsmoothUniformlyConvexPlane.not_subsingleton_dualitySet_unitHoriz`,
  `UnsmoothUniformlyConvexPlane.not_isSmoothNorm`,
  `exists_uniformConvex_banach_dualitySet_not_subsingleton`:
  a complete, separable, reflexive, uniformly convex two-dimensional real Banach space with norm
  $\|(x_1, x_2)\| = \sqrt{x_1^2 + x_2^2} + |x_2|$ whose duality set $J(1, 0)$ contains two
  distinct functionals.
- `quarterPowNNReal`, `lpTwoQuarterDiagCLM`, `lpTwoSixteenthDiagCLM`, `weightedSubdiffOp`,
  `shiftedWeightedSubdiffOp`, `isMaximalMonotoneAlong_weightedSubdiffOp`,
  `isMaximalMonotoneAlong_shiftedWeightedSubdiffOp`, `not_isBounded_shiftedWeightedSubdiffOp_zero`,
  `not_isLocallyBoundedMap_shiftedWeightedSubdiffOp`,
  `disjoint_weakDual_closure_iUnion_shiftedWeightedSubdiffOp`,
  `disjoint_weakSpace_closure_iUnion_shiftedWeightedSubdiffOp`,
  `not_accPt_weakDual_iUnion_shiftedWeightedSubdiffOp`,
  `not_exists_subseq_tendsto_weakDual_shiftedWeightedSubdiffOp`,
  `not_exists_subseq_tendsto_weakSpace_shiftedWeightedSubdiffOp`:
  an injective, compact, dense-range diagonal embedding
  $i : \ell^2(\mathbb{N}; \mathbb{R}) \toL[\mathbb{R}] \ell^2(\mathbb{N}; \mathbb{R})$ and a
  full-domain $i$-maximal monotone operator $S : Y \to 2^{X^*}$ on separable Hilbert spaces such
  that $S(0)$ is unbounded in $X^*$, $S$ is not locally bounded in $X^*$, and along a sequence
  $y_m \to 0$ in norm in $Y$ the union $\bigcup_m S(y_m)$ has empty weak and weak$^*$ derived set,
  admits no weakly or weak$^*$ convergent subsequence, and has weak and weak$^*$ closures disjoint
  from $S(0)$.
- `harmonicEpsSeq`, `zero_notMem_closure_perturbDuality_const_zero_frontier_unitBall`,
  `exists_epsSelection_frontier_zero_for_harmonicEpsSeq_one`,
  `exists_epsSelection_and_hilbertNorm_lt_frontier_zero_for_harmonicEpsSeq`:
  on $Y = X = \ell^2(\mathbb{N}; \mathbb{R})$ with $F = \text{`lpTwoBrowderTonFiltration`}$,
  $D = B_1(0)$, and $T \equiv \{0\}$, choosing the filtration-independent tolerance sequence
  $\varepsilon_n = 1 / (n + 1) \to 0$ allows valid $\varepsilon_n$-selections $f_n$ of $T_n$
  whose finite-rank regularizations $f_n + \varepsilon J_n$ vanish on $\partial D_n$ for every
  $n \ge 2$ despite $0 \notin \mathrm{cl}\, T^\varepsilon(\partial D)$.
- `literalStepBall`, `zero_notMem_subdifferential_literalStepBall_one`,
  `norm_ge_one_or_eq_zero_of_mem_subdifferential_literalStepBall`,
  `half_id_notMem_iUnion_subdifferential_literalStepBall`,
  `subgradientImage_literalStepBall_ne_univ`:
  on $X = \mathbb{R}$ at $r = 1$ and $f = 0$, the literal step function taking value $0$ on $B_1$,
  $1$ on $S_1$, and $+\infty$ outside $\overline{B}_1$ omits $\frac{1}{2}\,\mathrm{id}_{\mathbb{R}}$
  from the union of its subdifferentials.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`):
- Section 1, introductory discussion of single-valuedness and continuity of $J$ (`main.tex`,
  line 70).
- Section 1, Proposition 1.3 and Lemma 1.6 on sequential norm-to-weak$^*$ upper semicontinuity and
  local boundedness along a general continuous embedding $i : Y \to X$ (`main.tex`, lines 103–111
  and lines 147–185).
- Section 2, Equation (2.1) and Lemma 2.1 on boundary zero-free transfer for
  $\tilde{T}_{n, \varepsilon_n}$ (`main.tex`, lines 193–210).
- Section 3, Proposition 3.2 and Equation (3.1) on convex-analytic surjectivity with
  step-indicator $N_r$ (`main.tex`, lines 532–550).

## Formalization notes

- **Section 1, line 70 (statement discrepancy on single-valuedness of $J$)**: uniform convexity of
  $X$ alone does not make the duality mapping $J : X \to 2^{X^*}$ single-valued; Gâteaux
  smoothness (`NormedSpace.IsSmoothNorm`) is required for single-valuedness and uniform smoothness
  (`NormedSpace.IsUniformlySmooth`) for norm-to-norm continuity, witnessed by
  `UnsmoothUniformlyConvexPlane`.
- **Section 1, Proposition 1.3 (lines 103–111) and Lemma 1.6 (lines 147–185, specifically lines
  156–157, 176; missing local boundedness in $X^*$ when $Y \neq X$)**: when $i : Y \to X$ is not
  onto (even when $Y$ and $X$ are separable Hilbert spaces and $i$ is injective, compact, and has
  dense range), full-domain maximal monotonicity of $T : Y \to 2^{X^*}$ along $i$ bounds $i^* T(y)$
  in $Y^*$ via Baire category, but does not bound $T(y)$ in $X^*$; consequently both local
  boundedness of $T$ in $X^*$ and sequential norm-to-weak / weak$^*$ upper semicontinuity fail
  without an explicit local boundedness hypothesis in $X^*$ (witnessed by
  `shiftedWeightedSubdiffOp`).
- **Section 2, line 193 and Lemma 2.1 (lines 204–210; missing filtration-dependent decay rate on
  $\varepsilon_n$)**: when $j(H_n) = Y_n$ carries a compact embedding $j : H \to Y$, a
  filtration-independent sequence $\varepsilon_n = 1 / (n + 1) \to 0$ does not control
  $\varepsilon_n \|(j|_{H_n})^{-1}\|$ and permits boundary zeros of $T_{n, \varepsilon_n} +
  \varepsilon J_n$ on $\partial D_n$ for every $n \ge 2$, witnessed on
  `lpTwoBrowderTonFiltration`.
- **Section 3, Proposition 3.2 (lines 536–539) and Equation (3.1) (lines 545–550; typo $1$ for
  $+\infty$ off $\overline{B}_r$ in $N_r$)**:
  setting $N_r(x) = 1$ on $S_r$ instead of the convex indicator $\delta_{\overline{B}_r}$ ($0$ on
  $\overline{B}_r$, $+\infty$ outside $\overline{B}_r$) forces $\|\varphi\| \ge 1 / r$ on
  $\partial N_r(x)$ for $x \in S_r$, leaving a gap $(0, 1 / r)$ in the range of $\partial N_r$ at
  $f = 0$, witnessed by `literalStepBall`.
-/

@[expose] public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal lp

namespace Papers.arxiv_1805_07335

/-! ### Counterexample 1: Uniformly convex Banach plane with multi-valued duality set -/

/-- Two-dimensional real vector space $\mathbb{R}^2$ equipped with the strictly and uniformly
convex, non-smooth norm $\|(x_1, x_2)\| = \sqrt{x_1^2 + x_2^2} + |x_2|$. -/
@[ext]
structure UnsmoothUniformlyConvexPlane where
  /-- First real coordinate $x_1$. -/
  fst : ℝ
  /-- Second real coordinate $x_2$. -/
  snd : ℝ

namespace UnsmoothUniformlyConvexPlane

private noncomputable def euclidNormAux (x y : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (x, y) : WithLp 2 (ℝ × ℝ))‖

private lemma euclidNormAux_eq_sqrt (x y : ℝ) : euclidNormAux x y = √(x ^ 2 + y ^ 2) := by
  have hsq : euclidNormAux x y ^ 2 = x ^ 2 + y ^ 2 := by
    rw [euclidNormAux, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ euclidNormAux x y := by rw [euclidNormAux]; exact norm_nonneg _
  rw [← hsq, Real.sqrt_sq hnn]

/-- Zero vector $(0, 0)$ in `UnsmoothUniformlyConvexPlane`. -/
instance instZero : Zero UnsmoothUniformlyConvexPlane := ⟨⟨0, 0⟩⟩
/-- Coordinatewise addition on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instAdd : Add UnsmoothUniformlyConvexPlane :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
/-- Coordinatewise negation on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instNeg : Neg UnsmoothUniformlyConvexPlane := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩
/-- Coordinatewise subtraction on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instSub : Sub UnsmoothUniformlyConvexPlane :=
  ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩
/-- Coordinatewise `ℕ`-scalar action on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instSMulNat : SMul ℕ UnsmoothUniformlyConvexPlane :=
  ⟨fun n p ↦ ⟨n • p.fst, n • p.snd⟩⟩
/-- Coordinatewise `ℤ`-scalar action on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instSMulInt : SMul ℤ UnsmoothUniformlyConvexPlane :=
  ⟨fun n p ↦ ⟨n • p.fst, n • p.snd⟩⟩

/-- Componentwise additive commutative group structure on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instAddCommGroup : AddCommGroup UnsmoothUniformlyConvexPlane :=
  Function.Injective.addCommGroup (fun p ↦ (p.fst, p.snd))
    (fun _ _ h ↦ by cases Prod.mk.inj h; ext <;> assumption)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Normed additive commutative group structure on `UnsmoothUniformlyConvexPlane` with norm
$\|(x_1, x_2)\| = \sqrt{x_1^2 + x_2^2} + |x_2|$. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup UnsmoothUniformlyConvexPlane :=
  { instAddCommGroup with
    norm := fun p ↦ √(p.fst ^ 2 + p.snd ^ 2) + |p.snd|
    dist := fun p q ↦ √((p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2) + |p.snd - q.snd|
    dist_self := fun p ↦ by simp
    dist_comm := fun p q ↦ by
      have h1 : (p.fst - q.fst) ^ 2 = (q.fst - p.fst) ^ 2 := by ring
      have h2 : (p.snd - q.snd) ^ 2 = (q.snd - p.snd) ^ 2 := by ring
      rw [h1, h2, abs_sub_comm]
    dist_triangle := fun p q r ↦ by
      rw [← euclidNormAux_eq_sqrt, ← euclidNormAux_eq_sqrt, ← euclidNormAux_eq_sqrt]
      have htri1 : euclidNormAux (p.fst - r.fst) (p.snd - r.snd) ≤
          euclidNormAux (p.fst - q.fst) (p.snd - q.snd) +
            euclidNormAux (q.fst - r.fst) (q.snd - r.snd) := by
        let L := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm
        have heq : L (p.fst - r.fst, p.snd - r.snd) =
            L (p.fst - q.fst, p.snd - q.snd) + L (q.fst - r.fst, q.snd - r.snd) := by
          rw [← map_add]; congr 1; exact Prod.ext (by dsimp; ring) (by dsimp; ring)
        rw [euclidNormAux, euclidNormAux, euclidNormAux]; change ‖L _‖ ≤ ‖L _‖ + ‖L _‖
        rw [heq]; exact norm_add_le _ _
      linarith [abs_sub_le p.snd q.snd r.snd]
    eq_of_dist_eq_zero := fun {p q} h ↦ by
      have hsq0 : √((p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2) = 0 := by
        linarith [Real.sqrt_nonneg ((p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2),
          abs_nonneg (p.snd - q.snd)]
      have hsum0 : (p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp hsq0
      ext <;> nlinarith [sq_nonneg (p.fst - q.fst), sq_nonneg (p.snd - q.snd)]
    dist_eq := fun x y ↦ by
      change √((x.fst - y.fst) ^ 2 + (x.snd - y.snd) ^ 2) + |x.snd - y.snd| =
        √((-x.fst + y.fst) ^ 2 + (-x.snd + y.snd) ^ 2) + |-x.snd + y.snd|
      have h1 : (x.fst - y.fst) ^ 2 = (-x.fst + y.fst) ^ 2 := by ring
      have h2 : (x.snd - y.snd) ^ 2 = (-x.snd + y.snd) ^ 2 := by ring
      have h3 : |x.snd - y.snd| = |-x.snd + y.snd| := by rw [← abs_neg]; congr 1; ring
      rw [h1, h2, h3] }

@[simp, grind =] theorem zero_fst : (0 : UnsmoothUniformlyConvexPlane).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : UnsmoothUniformlyConvexPlane).snd = 0 := rfl
@[simp, grind =] theorem add_fst (p q : UnsmoothUniformlyConvexPlane) :
    (p + q).fst = p.fst + q.fst := rfl
@[simp, grind =] theorem add_snd (p q : UnsmoothUniformlyConvexPlane) :
    (p + q).snd = p.snd + q.snd := rfl
@[simp, grind =] theorem neg_fst (p : UnsmoothUniformlyConvexPlane) : (-p).fst = -p.fst := rfl
@[simp, grind =] theorem neg_snd (p : UnsmoothUniformlyConvexPlane) : (-p).snd = -p.snd := rfl
@[simp, grind =] theorem sub_fst (p q : UnsmoothUniformlyConvexPlane) :
    (p - q).fst = p.fst - q.fst := rfl
@[simp, grind =] theorem sub_snd (p q : UnsmoothUniformlyConvexPlane) :
    (p - q).snd = p.snd - q.snd := rfl

theorem norm_def (p : UnsmoothUniformlyConvexPlane) :
    ‖p‖ = √(p.fst ^ 2 + p.snd ^ 2) + |p.snd| := rfl

/-- Real normed space structure on `UnsmoothUniformlyConvexPlane`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ UnsmoothUniformlyConvexPlane where
  smul c p := ⟨c * p.fst, c * p.snd⟩
  one_smul p := by ext <;> exact one_mul _
  mul_smul a b p := by ext <;> exact mul_assoc a b _
  smul_zero a := by ext <;> exact mul_zero a
  smul_add a p q := by ext <;> exact mul_add a _ _
  add_smul a b p := by ext <;> exact add_mul a b _
  zero_smul p := by ext <;> exact zero_mul _
  norm_smul_le c p := by
    change √((c * p.fst) ^ 2 + (c * p.snd) ^ 2) + |c * p.snd| ≤
      ‖c‖ * (√(p.fst ^ 2 + p.snd ^ 2) + |p.snd|)
    have hfac : (c * p.fst) ^ 2 + (c * p.snd) ^ 2 = c ^ 2 * (p.fst ^ 2 + p.snd ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_mul, Real.norm_eq_abs, mul_add]

@[simp, grind =] theorem smul_fst (c : ℝ) (p : UnsmoothUniformlyConvexPlane) :
    (c • p).fst = c * p.fst := rfl
@[simp, grind =] theorem smul_snd (c : ℝ) (p : UnsmoothUniformlyConvexPlane) :
    (c • p).snd = c * p.snd := rfl

private noncomputable def toProdL2 : UnsmoothUniformlyConvexPlane ≃ₗ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 (p.fst, p.snd)
  invFun q := ⟨(WithLp.ofLp q).1, (WithLp.ofLp q).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma norm_eq_toProdL2_add_abs (p : UnsmoothUniformlyConvexPlane) :
    ‖p‖ = ‖toProdL2 p‖ + |p.snd| := by
  rw [norm_def, ← euclidNormAux_eq_sqrt, euclidNormAux]; rfl

/-- Coordinate continuous linear equivalence `UnsmoothUniformlyConvexPlane ≃L[ℝ] ℝ × ℝ`. -/
noncomputable def equivProd : UnsmoothUniformlyConvexPlane ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun p : UnsmoothUniformlyConvexPlane ↦ (p.fst, p.snd)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun p ↦ by
        dsimp; rw [one_mul, norm_def]
        refine max_le ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
        calc
          |p.fst| = √(p.fst ^ 2) := (Real.sqrt_sq_eq_abs p.fst).symm
          _ ≤ √(p.fst ^ 2 + p.snd ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ ≤ √(p.fst ^ 2 + p.snd ^ 2) + |p.snd| := le_add_of_nonneg_right (abs_nonneg _))
    (LinearMap.mkContinuous
      { toFun := fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : UnsmoothUniformlyConvexPlane)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      3 fun q ↦ by
        dsimp
        rw [norm_def, Prod.norm_def]
        set m : ℝ := max ‖q.1‖ ‖q.2‖
        have hm0 : 0 ≤ m := le_trans (norm_nonneg q.1) (le_max_left _ _)
        have hq1 : |q.1| ≤ m := by rw [← Real.norm_eq_abs]; exact le_max_left _ _
        have hq2 : |q.2| ≤ m := by rw [← Real.norm_eq_abs]; exact le_max_right _ _
        have hsq : q.1 ^ 2 + q.2 ^ 2 ≤ (2 * m) ^ 2 := by
          have h1 : q.1 ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hm0])
          have h2 : q.2 ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hm0])
          nlinarith
        have hsqrt : √(q.1 ^ 2 + q.2 ^ 2) ≤ 2 * m :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        linarith)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] theorem equivProd_apply (p : UnsmoothUniformlyConvexPlane) :
    equivProd p = (p.fst, p.snd) := rfl
@[simp, grind =] theorem equivProd_symm_apply (q : ℝ × ℝ) :
    equivProd.symm q = ⟨q.1, q.2⟩ := rfl

/-- Finite-dimensionality of `UnsmoothUniformlyConvexPlane`. -/
instance instFiniteDimensional : FiniteDimensional ℝ UnsmoothUniformlyConvexPlane :=
  Module.Finite.equiv equivProd.symm.toLinearEquiv

/-- Completeness of `UnsmoothUniformlyConvexPlane`. -/
instance instCompleteSpace : CompleteSpace UnsmoothUniformlyConvexPlane :=
  FiniteDimensional.completeSpace ℝ UnsmoothUniformlyConvexPlane

/-- Separability of `UnsmoothUniformlyConvexPlane`. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace UnsmoothUniformlyConvexPlane := by
  rw [← TopologicalSpace.isSeparable_univ_iff, ← equivProd.symm.surjective.range_eq]
  exact TopologicalSpace.isSeparable_range equivProd.symm.continuous

/-- Strict convexity of `UnsmoothUniformlyConvexPlane`, deduced from strict convexity of
`WithLp 2 (ℝ × ℝ)` together with the subadditivity of $|x_2|$. -/
instance instStrictConvexSpace : StrictConvexSpace ℝ UnsmoothUniformlyConvexPlane := by
  refine StrictConvexSpace.of_norm_add fun x y hx hy hxy ↦ ?_
  have hsum : ‖x + y‖ = ‖x‖ + ‖y‖ := by rw [hxy, hx, hy]; norm_num
  have htri1 : ‖toProdL2 x + toProdL2 y‖ ≤ ‖toProdL2 x‖ + ‖toProdL2 y‖ := norm_add_le _ _
  have htri2 : |x.snd + y.snd| ≤ |x.snd| + |y.snd| := abs_add_le _ _
  rw [norm_eq_toProdL2_add_abs, norm_eq_toProdL2_add_abs, norm_eq_toProdL2_add_abs, map_add,
    add_snd] at hsum
  have hray := (sameRay_iff_norm_add.mpr (by linarith)).map toProdL2.symm.toLinearMap
  simpa using hray

end UnsmoothUniformlyConvexPlane

/-- Every finite-dimensional strictly convex real normed space is uniformly convex, by compactness
of the separated pair locus on the product of unit spheres. -/
theorem uniformConvexSpace_of_finiteDimensional_strictConvexSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E] :
    UniformConvexSpace E where
  uniform_convex ε hε := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    let S : Set (E × E) :=
      (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) ∩ {p : E × E | ε ≤ ‖p.1 - p.2‖}
    by_cases hne : S.Nonempty
    · have hcomp : IsCompact S :=
        ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).inter_right
          (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
      obtain ⟨p₀, hp₀S, hp₀max⟩ :=
        hcomp.exists_isMaxOn hne (continuous_fst.add continuous_snd).norm.continuousOn
      have hp1 : ‖p₀.1‖ = 1 := by simpa using hp₀S.1.1
      have hp2 : ‖p₀.2‖ = 1 := by simpa using hp₀S.1.2
      have hp_sep : ε ≤ ‖p₀.1 - p₀.2‖ := hp₀S.2
      have hp_ne : p₀.1 ≠ p₀.2 := fun hEq ↦ by simp [hEq] at hp_sep; linarith
      have hlt2 : ‖p₀.1 + p₀.2‖ < 2 := by
        refine lt_of_le_of_ne ((norm_add_le p₀.1 p₀.2).trans_eq (by linarith)) fun hEq ↦ ?_
        exact hp_ne (eq_of_norm_eq_of_norm_add_eq (hp1.trans hp2.symm) (by linarith))
      refine ⟨2 - ‖p₀.1 + p₀.2‖, sub_pos.mpr hlt2, fun x hx y hy hxy ↦ ?_⟩
      have hmem : (x, y) ∈ S := ⟨⟨by simpa using hx, by simpa using hy⟩, hxy⟩
      have hle : ‖x + y‖ ≤ ‖p₀.1 + p₀.2‖ := hp₀max hmem
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
      have hmem : (x, y) ∈ S := ⟨⟨by simpa using hx, by simpa using hy⟩, hxy⟩
      rw [hne] at hmem; exact hmem.elim

namespace UnsmoothUniformlyConvexPlane

/-- Uniform convexity of `UnsmoothUniformlyConvexPlane`. -/
instance instUniformConvexSpace : UniformConvexSpace UnsmoothUniformlyConvexPlane :=
  uniformConvexSpace_of_finiteDimensional_strictConvexSpace

/-- Unit vector $(1, 0)$ in `UnsmoothUniformlyConvexPlane`, at which the norm has a corner in the
vertical direction. -/
def unitHoriz : UnsmoothUniformlyConvexPlane := ⟨1, 0⟩

theorem unitHoriz_def : unitHoriz = ⟨1, 0⟩ := rfl

@[simp, grind =] theorem norm_unitHoriz : ‖unitHoriz‖ = 1 := by simp [unitHoriz_def, norm_def]

private lemma abs_fst_add_abs_snd_le_norm (p : UnsmoothUniformlyConvexPlane) :
    |p.fst| + |p.snd| ≤ ‖p‖ := by
  rw [norm_def]
  have h1 : |p.fst| ≤ √(p.fst ^ 2 + p.snd ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Continuous linear functional $(x_1, x_2) \mapsto x_1 + x_2$ on the plane. -/
noncomputable def upperSupportDual : StrongDual ℝ UnsmoothUniformlyConvexPlane :=
  LinearMap.mkContinuous
    { toFun := fun p : UnsmoothUniformlyConvexPlane ↦ p.fst + p.snd
      map_add' := fun p q ↦ by simp only [add_fst, add_snd]; ring
      map_smul' := fun c p ↦ by simp only [smul_fst, smul_snd, RingHom.id_apply]; ring }
    1 fun p ↦ by
      dsimp; rw [one_mul]
      exact (abs_add_le p.fst p.snd).trans (abs_fst_add_abs_snd_le_norm p)

@[simp, grind =] theorem upperSupportDual_apply (p : UnsmoothUniformlyConvexPlane) :
    upperSupportDual p = p.fst + p.snd := rfl

/-- Continuous linear functional $(x_1, x_2) \mapsto x_1 - x_2$ on the plane. -/
noncomputable def lowerSupportDual : StrongDual ℝ UnsmoothUniformlyConvexPlane :=
  LinearMap.mkContinuous
    { toFun := fun p : UnsmoothUniformlyConvexPlane ↦ p.fst - p.snd
      map_add' := fun p q ↦ by simp only [add_fst, add_snd]; ring
      map_smul' := fun c p ↦ by simp only [smul_fst, smul_snd, RingHom.id_apply]; ring }
    1 fun p ↦ by
      dsimp; rw [one_mul]
      have hsub : |p.fst - p.snd| ≤ |p.fst| + |p.snd| := by
        simpa [sub_eq_add_neg] using abs_add_le p.fst (-p.snd)
      exact hsub.trans (abs_fst_add_abs_snd_le_norm p)

@[simp, grind =] theorem lowerSupportDual_apply (p : UnsmoothUniformlyConvexPlane) :
    lowerSupportDual p = p.fst - p.snd := rfl

/-- `upperSupportDual` and `lowerSupportDual` are distinct continuous linear functionals. -/
theorem upperSupportDual_ne_lowerSupportDual : upperSupportDual ≠ lowerSupportDual := by
  intro hEq
  have hval := DFunLike.congr_fun hEq ⟨0, 1⟩
  simp only [upperSupportDual_apply, lowerSupportDual_apply] at hval
  linarith

/-- `upperSupportDual` belongs to the normalized duality set `TauCeti.dualitySet ℝ unitHoriz`. -/
theorem upperSupportDual_mem_dualitySet :
    upperSupportDual ∈ TauCeti.dualitySet ℝ unitHoriz := by
  rw [TauCeti.mem_dualitySet_iff_norm_le, norm_unitHoriz]
  exact ⟨by rw [unitHoriz_def, upperSupportDual_apply]; norm_num,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

/-- `lowerSupportDual` belongs to the normalized duality set `TauCeti.dualitySet ℝ unitHoriz`. -/
theorem lowerSupportDual_mem_dualitySet :
    lowerSupportDual ∈ TauCeti.dualitySet ℝ unitHoriz := by
  rw [TauCeti.mem_dualitySet_iff_norm_le, norm_unitHoriz]
  exact ⟨by rw [unitHoriz_def, lowerSupportDual_apply]; norm_num,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

/-- The duality set `TauCeti.dualitySet ℝ unitHoriz` on `UnsmoothUniformlyConvexPlane` is not a
subsingleton. -/
theorem not_subsingleton_dualitySet_unitHoriz :
    ¬ (TauCeti.dualitySet ℝ unitHoriz).Subsingleton := fun hsub ↦
  upperSupportDual_ne_lowerSupportDual
    (hsub upperSupportDual_mem_dualitySet lowerSupportDual_mem_dualitySet)

/-- `UnsmoothUniformlyConvexPlane` does not have a Gâteaux-smooth norm, despite being a finite-
dimensional uniformly convex real Banach space. -/
theorem not_isSmoothNorm : ¬ NormedSpace.IsSmoothNorm UnsmoothUniformlyConvexPlane := by
  intro hsmooth
  have hsub := (NormedSpace.isSmoothNorm_iff_forall_dualitySetP_subsingleton
    (E := UnsmoothUniformlyConvexPlane) one_lt_two).mp hsmooth unitHoriz
  rw [NormedSpace.dualitySetP_two_eq_dualitySet] at hsub
  exact not_subsingleton_dualitySet_unitHoriz hsub

end UnsmoothUniformlyConvexPlane

/-- `UnsmoothUniformlyConvexPlane` is a complete, separable, reflexive, uniformly convex real
Banach space whose duality set at `unitHoriz` contains two distinct functionals, witnessing that
uniform convexity alone does not make the duality mapping single-valued. -/
theorem exists_uniformConvex_banach_dualitySet_not_subsingleton :
    CompleteSpace UnsmoothUniformlyConvexPlane ∧
      TopologicalSpace.SeparableSpace UnsmoothUniformlyConvexPlane ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ UnsmoothUniformlyConvexPlane) ∧
      UniformConvexSpace UnsmoothUniformlyConvexPlane ∧
      UnsmoothUniformlyConvexPlane.upperSupportDual ≠
        UnsmoothUniformlyConvexPlane.lowerSupportDual ∧
      UnsmoothUniformlyConvexPlane.upperSupportDual ∈
        TauCeti.dualitySet ℝ UnsmoothUniformlyConvexPlane.unitHoriz ∧
      UnsmoothUniformlyConvexPlane.lowerSupportDual ∈
        TauCeti.dualitySet ℝ UnsmoothUniformlyConvexPlane.unitHoriz ∧
      ¬ (TauCeti.dualitySet ℝ UnsmoothUniformlyConvexPlane.unitHoriz).Subsingleton ∧
      ¬ NormedSpace.IsSmoothNorm UnsmoothUniformlyConvexPlane := by
  refine ⟨inferInstance, inferInstance,
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace, inferInstance, ?_⟩
  exact ⟨UnsmoothUniformlyConvexPlane.upperSupportDual_ne_lowerSupportDual,
    UnsmoothUniformlyConvexPlane.upperSupportDual_mem_dualitySet,
    UnsmoothUniformlyConvexPlane.lowerSupportDual_mem_dualitySet,
    UnsmoothUniformlyConvexPlane.not_subsingleton_dualitySet_unitHoriz,
    UnsmoothUniformlyConvexPlane.not_isSmoothNorm⟩

/-! ### Counterexample 2: Unboundedness and failure of upper semicontinuity when $Y \neq X$ -/

/-- Antitone geometric sequence $k \mapsto 4^{-(k + 1)}$ in $\mathbb{R}_{\ge 0}$. -/
noncomputable def quarterPowNNReal (k : ℕ) : ℝ≥0 := ((4 : ℝ≥0)⁻¹) ^ (k + 1)

theorem quarterPowNNReal_def (k : ℕ) : quarterPowNNReal k = ((4 : ℝ≥0)⁻¹) ^ (k + 1) := rfl

/-- Antitonicity of `quarterPowNNReal`. -/
theorem antitone_quarterPowNNReal : Antitone quarterPowNNReal := fun _ _ hmn ↦
  pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by norm_num))
    (Nat.add_le_add_right hmn 1)

/-- Diagonal multiplier $(y_k) \mapsto (4^{-(k + 1)} y_k)$ on $\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def lpTwoQuarterDiagCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_quarterPowNNReal)

theorem lpTwoQuarterDiagCLM_def :
    lpTwoQuarterDiagCLM = lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_quarterPowNNReal) :=
  rfl

@[simp, grind =] theorem lpTwoQuarterDiagCLM_apply (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    lpTwoQuarterDiagCLM x k = (4 : ℝ)⁻¹ ^ (k + 1) * x k := by
  simp [lpTwoQuarterDiagCLM_def, quarterPowNNReal_def]

private lemma injective_lpTwoQuarterDiagCLM : Function.Injective lpTwoQuarterDiagCLM :=
  fun x₁ x₂ h ↦ by
    ext k
    have hk := congrArg (fun z : ℓ^2(ℕ, ℝ) ↦ z k) h
    simp only [lpTwoQuarterDiagCLM_apply] at hk
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hk

private lemma isCompactOperator_lpTwoQuarterDiagCLM : IsCompactOperator lpTwoQuarterDiagCLM := by
  rw [lpTwoQuarterDiagCLM_def]
  refine lp.isCompactOperator_diagonalCLM (p := 2) (𝕜 := ℝ) _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hpow : Tendsto (fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine hpow.congr fun k ↦ ?_
  rw [lp.norm_ofAntitone_apply, quarterPowNNReal_def]; push_cast; rfl

private lemma denseRange_lpTwoQuarterDiagCLM : DenseRange lpTwoQuarterDiagCLM := by
  rw [Metric.denseRange_iff]; intro y ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp
    ((lp.hasSum_single ENNReal.ofNat_ne_top y).tendsto_sum_nat)) ε hε
  refine ⟨∑ k ∈ Finset.range n, lp.single 2 k ((4 : ℝ) ^ (k + 1) * y k), ?_⟩
  have himg : lpTwoQuarterDiagCLM (∑ k ∈ Finset.range n, lp.single 2 k ((4 : ℝ) ^ (k + 1) * y k)) =
      ∑ k ∈ Finset.range n, lp.single 2 k (y k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext m
    by_cases hmk : m = k
    · subst hmk
      simp only [lpTwoQuarterDiagCLM_apply, lp.single_apply_self]
      rw [← mul_assoc, ← mul_pow]; norm_num
    · simp [lp.single_apply, hmk]
  rw [himg, dist_comm]; exact hn n le_rfl

private lemma inner_lpTwoQuarterDiagCLM_right (u v : ℓ^2(ℕ, ℝ)) :
    inner ℝ u (lpTwoQuarterDiagCLM v) = inner ℝ (lpTwoQuarterDiagCLM u) v := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [lpTwoQuarterDiagCLM_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Continuous, injective, compact, dense-range diagonal embedding
$i : \ell^2(\mathbb{N}; \mathbb{R}) \toL[\mathbb{R}] \ell^2(\mathbb{N}; \mathbb{R})$ with
coordinates $(i y)_k = 16^{-(k + 1)} y_k$. -/
noncomputable def lpTwoSixteenthDiagCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  lpTwoQuarterDiagCLM.comp lpTwoQuarterDiagCLM

theorem lpTwoSixteenthDiagCLM_def :
    lpTwoSixteenthDiagCLM = lpTwoQuarterDiagCLM.comp lpTwoQuarterDiagCLM := rfl

@[simp, grind =] theorem lpTwoSixteenthDiagCLM_apply (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    lpTwoSixteenthDiagCLM x k = (16 : ℝ)⁻¹ ^ (k + 1) * x k := by
  rw [lpTwoSixteenthDiagCLM_def, ContinuousLinearMap.comp_apply, lpTwoQuarterDiagCLM_apply,
    lpTwoQuarterDiagCLM_apply, ← mul_assoc, ← mul_pow]
  norm_num

/-- Injectivity of `lpTwoSixteenthDiagCLM`. -/
theorem injective_lpTwoSixteenthDiagCLM : Function.Injective lpTwoSixteenthDiagCLM :=
  injective_lpTwoQuarterDiagCLM.comp injective_lpTwoQuarterDiagCLM

/-- Compactness of `lpTwoSixteenthDiagCLM`. -/
theorem isCompactOperator_lpTwoSixteenthDiagCLM : IsCompactOperator lpTwoSixteenthDiagCLM :=
  isCompactOperator_lpTwoQuarterDiagCLM.comp_clm lpTwoQuarterDiagCLM

/-- Dense range of `lpTwoSixteenthDiagCLM`. -/
theorem denseRange_lpTwoSixteenthDiagCLM : DenseRange lpTwoSixteenthDiagCLM :=
  denseRange_lpTwoQuarterDiagCLM.comp denseRange_lpTwoQuarterDiagCLM lpTwoQuarterDiagCLM.continuous

private lemma inner_lpTwoSixteenthDiagCLM_right (u v : ℓ^2(ℕ, ℝ)) :
    inner ℝ u (lpTwoSixteenthDiagCLM v) =
      inner ℝ (lpTwoQuarterDiagCLM u) (lpTwoQuarterDiagCLM v) := by
  rw [lpTwoSixteenthDiagCLM_def, ContinuousLinearMap.comp_apply, inner_lpTwoQuarterDiagCLM_right]

private lemma four_pow_mul_sixteen_inv_pow (m : ℕ) :
    (4 : ℝ) ^ (m + 1) * (16 : ℝ)⁻¹ ^ (m + 1) = (4 : ℝ)⁻¹ ^ (m + 1) := by
  rw [← mul_pow]; norm_num

private lemma lpTwoQuarterDiagCLM_single (m : ℕ) :
    lpTwoQuarterDiagCLM (lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1) =
      (4 : ℝ)⁻¹ ^ (m + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1 := by
  ext k; by_cases hkm : k = m
  · subst hkm; simp [lp.single_apply]
  · simp [lp.single_apply, hkm]

/-- Full-domain $i$-subdifferential operator on $\ell^2(\mathbb{N}; \mathbb{R})$ associated with
the continuous convex seminorm $y \mapsto \|\Psi(y)\|_{\ell^2}$ along
$i = \Psi \circ \Psi = \text{`lpTwoSixteenthDiagCLM`}$, where $\Psi = \text{`lpTwoQuarterDiagCLM`}$.
-/
noncomputable def weightedSubdiffOp (y : ℓ^2(ℕ, ℝ)) : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)) :=
  {xstar | ∀ z : ℓ^2(ℕ, ℝ),
    ‖lpTwoQuarterDiagCLM y‖ + xstar (lpTwoSixteenthDiagCLM (z - y)) ≤ ‖lpTwoQuarterDiagCLM z‖}

theorem weightedSubdiffOp_def :
    weightedSubdiffOp = fun y : ℓ^2(ℕ, ℝ) ↦ {xstar : StrongDual ℝ ℓ^2(ℕ, ℝ) |
      ∀ z : ℓ^2(ℕ, ℝ), ‖lpTwoQuarterDiagCLM y‖ + xstar (lpTwoSixteenthDiagCLM (z - y)) ≤
        ‖lpTwoQuarterDiagCLM z‖} := rfl

theorem weightedSubdiffOp_apply (y : ℓ^2(ℕ, ℝ)) :
    weightedSubdiffOp y = {xstar : StrongDual ℝ ℓ^2(ℕ, ℝ) |
      ∀ z : ℓ^2(ℕ, ℝ), ‖lpTwoQuarterDiagCLM y‖ + xstar (lpTwoSixteenthDiagCLM (z - y)) ≤
        ‖lpTwoQuarterDiagCLM z‖} := rfl

@[simp, grind =] theorem mem_weightedSubdiffOp_iff {y : ℓ^2(ℕ, ℝ)}
    {xstar : StrongDual ℝ ℓ^2(ℕ, ℝ)} :
    xstar ∈ weightedSubdiffOp y ↔ ∀ z : ℓ^2(ℕ, ℝ),
      ‖lpTwoQuarterDiagCLM y‖ + xstar (lpTwoSixteenthDiagCLM (z - y)) ≤
        ‖lpTwoQuarterDiagCLM z‖ := Iff.rfl

private lemma weightedSubdiffOp_nonempty (y : ℓ^2(ℕ, ℝ)) : (weightedSubdiffOp y).Nonempty := by
  by_cases hy : y = 0
  · subst hy; exact ⟨0, fun z ↦ by simp⟩
  · have hΨy_ne : lpTwoQuarterDiagCLM y ≠ 0 := fun h0 ↦
      hy (injective_lpTwoQuarterDiagCLM (h0.trans (map_zero _).symm))
    have hpos : 0 < ‖lpTwoQuarterDiagCLM y‖ := norm_pos_iff.mpr hΨy_ne
    refine ⟨InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (‖lpTwoQuarterDiagCLM y‖⁻¹ • y), fun z ↦ ?_⟩
    rw [InnerProductSpace.toDual_apply_apply, inner_lpTwoSixteenthDiagCLM_right, map_smul,
      inner_smul_left, RCLike.conj_to_real, map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm (lpTwoQuarterDiagCLM y) (lpTwoQuarterDiagCLM z)
    have hmul : ‖lpTwoQuarterDiagCLM y‖⁻¹ *
        (inner ℝ (lpTwoQuarterDiagCLM y) (lpTwoQuarterDiagCLM z) - ‖lpTwoQuarterDiagCLM y‖ ^ 2) ≤
        ‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y‖ := by
      calc
        _ ≤ ‖lpTwoQuarterDiagCLM y‖⁻¹ * (‖lpTwoQuarterDiagCLM y‖ * ‖lpTwoQuarterDiagCLM z‖ -
              ‖lpTwoQuarterDiagCLM y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = ‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y‖ := by field_simp [hpos.ne']
    linarith

private lemma isMonotoneAlong_weightedSubdiffOp :
    IsMonotoneAlong lpTwoSixteenthDiagCLM weightedSubdiffOp := by
  rw [isMonotoneAlong_iff]; intro y₁ x₁ hx₁ y₂ x₂ hx₂
  have h1 := mem_weightedSubdiffOp_iff.mp hx₁ y₂
  have h2 := mem_weightedSubdiffOp_iff.mp hx₂ y₁
  have hneg : lpTwoSixteenthDiagCLM (y₂ - y₁) = -lpTwoSixteenthDiagCLM (y₁ - y₂) := by
    rw [← map_neg, neg_sub]
  rw [hneg, map_neg] at h1; rw [sub_apply]; linarith

private lemma le_of_forall_pos_lt_one_linear {Δ : ℝ} (K : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * Δ ≤ t * K) : Δ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set M : ℝ := max 1 (Δ + K)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set t : ℝ := min (1 / 2) (Δ / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_le : t * M ≤ Δ / 2 := by
    calc
      t * M ≤ (Δ / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = Δ / 2 := by field_simp [hM_pos.ne']
  have hineq := h t ht_pos ht_lt
  have hstep : Δ ≤ t * (Δ + K) := by linarith
  have hstep2 : t * (Δ + K) ≤ t * M := mul_le_mul_of_nonneg_left (le_max_right _ _) ht_pos.le
  linarith

private lemma dualityMap_lpTwo_eq_toDual (x : ℓ^2(ℕ, ℝ)) :
    NormedSpace.dualityMap ℝ x = InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) x :=
  (NormedSpace.dualityMapP_two (E := ℓ^2(ℕ, ℝ)) (x := x)).symm.trans
    (InnerProductSpace.dualityMapP_two_eq_toDual x)

private lemma isMaximalMonotoneAlong_perturbDuality_weightedSubdiffOp {ε : ℝ} (hε : 0 ≤ ε) :
    IsMaximalMonotoneAlong lpTwoSixteenthDiagCLM
      (perturbDuality lpTwoSixteenthDiagCLM weightedSubdiffOp ε) := by
  rw [isMaximalMonotoneAlong_iff, isMaximalMonotoneGraphAlong_iff]
  refine ⟨⟨isMonotoneAlong_weightedSubdiffOp.perturbDuality hε, fun y₀ g₀ hg₀ ↦ ?_⟩,
    fun y ↦ (weightedSubdiffOp_nonempty y).image _⟩
  rw [mem_perturbDuality_iff, mem_weightedSubdiffOp_iff]
  set x₀ : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
    g₀ - ε • NormedSpace.dualityMap ℝ (lpTwoSixteenthDiagCLM y₀)
  intro z
  suffices hΔ : x₀ (lpTwoSixteenthDiagCLM (z - y₀)) -
      (‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y₀‖) ≤ 0 by linarith
  refine le_of_forall_pos_lt_one_linear
    (2 * ‖lpTwoQuarterDiagCLM (z - y₀)‖ + ε * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2)
    fun t ht0 ht1 ↦ ?_
  let yt : ℓ^2(ℕ, ℝ) := y₀ + t • (z - y₀)
  obtain ⟨xt, hxt⟩ := weightedSubdiffOp_nonempty yt
  let gt : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
    xt + ε • NormedSpace.dualityMap ℝ (lpTwoSixteenthDiagCLM yt)
  have hmono := hg₀ (y := yt) (x := gt) ⟨xt, hxt, rfl⟩
  have hyt_sub : yt - y₀ = t • (z - y₀) := add_sub_cancel_left _ _
  have hJdiff : NormedSpace.dualityMap ℝ (lpTwoSixteenthDiagCLM yt) -
      NormedSpace.dualityMap ℝ (lpTwoSixteenthDiagCLM y₀) =
      t • InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (lpTwoSixteenthDiagCLM (z - y₀)) := by
    rw [dualityMap_lpTwo_eq_toDual, dualityMap_lpTwo_eq_toDual, ← map_sub, ← map_sub, hyt_sub,
      map_smul, map_smul]
  have hgt_sub : gt - g₀ = (xt - x₀) +
      ε • (t • InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (lpTwoSixteenthDiagCLM (z - y₀))) := by
    dsimp [gt, x₀]; rw [← hJdiff, smul_sub]; abel
  rw [hgt_sub, hyt_sub, map_smul, add_apply, sub_apply, smul_apply, smul_apply, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq] at hmono
  have hx0_le : x₀ (lpTwoSixteenthDiagCLM (z - y₀)) ≤
      xt (lpTwoSixteenthDiagCLM (z - y₀)) + ε * t * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2 := by
    have hfac : t * xt (lpTwoSixteenthDiagCLM (z - y₀)) -
        t * x₀ (lpTwoSixteenthDiagCLM (z - y₀)) +
        ε * (t * (t * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2)) =
        t * ((xt (lpTwoSixteenthDiagCLM (z - y₀)) -
          x₀ (lpTwoSixteenthDiagCLM (z - y₀))) +
          ε * t * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2) := by ring
    rw [hfac] at hmono
    linarith [nonneg_of_mul_nonneg_right hmono ht0]
  have hsub_z : z - yt = (1 - t) • (z - y₀) := by dsimp [yt]; rw [sub_smul, one_smul]; abel
  have hxt_z := mem_weightedSubdiffOp_iff.mp hxt z
  rw [hsub_z, map_smul, map_smul, smul_eq_mul] at hxt_z
  have htri : ‖lpTwoQuarterDiagCLM y₀‖ - ‖lpTwoQuarterDiagCLM yt‖ ≤
      t * ‖lpTwoQuarterDiagCLM (z - y₀)‖ := by
    have h := norm_sub_norm_le (lpTwoQuarterDiagCLM y₀) (lpTwoQuarterDiagCLM yt)
    have hdiff : lpTwoQuarterDiagCLM y₀ - lpTwoQuarterDiagCLM yt =
        -(t • lpTwoQuarterDiagCLM (z - y₀)) := by dsimp [yt]; rw [map_add, map_smul]; abel
    rwa [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le] at h
  have htri2 : ‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y₀‖ ≤
      ‖lpTwoQuarterDiagCLM (z - y₀)‖ := by
    rw [map_sub]; exact norm_sub_norm_le _ _
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hmul : (1 - t) * x₀ (lpTwoSixteenthDiagCLM (z - y₀)) ≤
      (1 - t) * xt (lpTwoSixteenthDiagCLM (z - y₀)) +
        (1 - t) * (ε * t * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hx0_le h1t.le; linarith
  have hsq_le : (1 - t) * (ε * t * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2) ≤
      t * (ε * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2) := by
    have hnn : 0 ≤ ε * t * ‖lpTwoSixteenthDiagCLM (z - y₀)‖ ^ 2 := by positivity
    linarith [mul_le_of_le_one_left hnn (by linarith : 1 - t ≤ 1)]
  have hmul2 : t * (‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y₀‖) ≤
      t * ‖lpTwoQuarterDiagCLM (z - y₀)‖ := mul_le_mul_of_nonneg_left htri2 ht0.le
  have hexp : (1 - t) * (x₀ (lpTwoSixteenthDiagCLM (z - y₀)) -
      (‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y₀‖)) =
      (1 - t) * x₀ (lpTwoSixteenthDiagCLM (z - y₀)) -
        (‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y₀‖) +
        t * (‖lpTwoQuarterDiagCLM z‖ - ‖lpTwoQuarterDiagCLM y₀‖) := by ring
  linarith

/-- `weightedSubdiffOp` is maximal monotone with full effective domain along
`lpTwoSixteenthDiagCLM`. -/
theorem isMaximalMonotoneAlong_weightedSubdiffOp :
    IsMaximalMonotoneAlong lpTwoSixteenthDiagCLM weightedSubdiffOp := by
  simpa using isMaximalMonotoneAlong_perturbDuality_weightedSubdiffOp le_rfl

/-- Duality-regularized operator $S(y) = \text{`weightedSubdiffOp`}(y) + J(i(y))$ along
`lpTwoSixteenthDiagCLM`, which remains maximal monotone with full effective domain yet shifts all
nonzero coordinate fibers strictly outside $S(0)$. -/
noncomputable def shiftedWeightedSubdiffOp (y : ℓ^2(ℕ, ℝ)) : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)) :=
  perturbDuality lpTwoSixteenthDiagCLM weightedSubdiffOp 1 y

theorem shiftedWeightedSubdiffOp_def :
    shiftedWeightedSubdiffOp = perturbDuality lpTwoSixteenthDiagCLM weightedSubdiffOp 1 := rfl

theorem shiftedWeightedSubdiffOp_apply (y : ℓ^2(ℕ, ℝ)) :
    shiftedWeightedSubdiffOp y = perturbDuality lpTwoSixteenthDiagCLM weightedSubdiffOp 1 y := rfl

@[simp, grind =] theorem mem_shiftedWeightedSubdiffOp_iff {y : ℓ^2(ℕ, ℝ)}
    {g : StrongDual ℝ ℓ^2(ℕ, ℝ)} :
    g ∈ shiftedWeightedSubdiffOp y ↔
      g - NormedSpace.dualityMap ℝ (lpTwoSixteenthDiagCLM y) ∈ weightedSubdiffOp y := by
  simp [shiftedWeightedSubdiffOp_apply]

/-- `shiftedWeightedSubdiffOp` is maximal monotone with full effective domain along
`lpTwoSixteenthDiagCLM`. -/
theorem isMaximalMonotoneAlong_shiftedWeightedSubdiffOp :
    IsMaximalMonotoneAlong lpTwoSixteenthDiagCLM shiftedWeightedSubdiffOp :=
  isMaximalMonotoneAlong_perturbDuality_weightedSubdiffOp zero_le_one

private noncomputable def scaledCoordDual (m : ℕ) : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
  InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)
    ((4 : ℝ) ^ (m + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1)

private lemma scaledCoordDual_apply (m : ℕ) (x : ℓ^2(ℕ, ℝ)) :
    scaledCoordDual m x = (4 : ℝ) ^ (m + 1) * x m := by
  simp [scaledCoordDual, InnerProductSpace.toDual_apply_apply, lp.inner_single_left]

private lemma norm_scaledCoordDual (m : ℕ) : ‖scaledCoordDual m‖ = (4 : ℝ) ^ (m + 1) := by
  rw [scaledCoordDual, LinearIsometryEquiv.norm_map, norm_smul, lp.norm_single (by norm_num),
    norm_one, mul_one, Real.norm_of_nonneg (by positivity)]

private lemma scaledCoordDual_mem_weightedSubdiffOp_zero (m : ℕ) :
    scaledCoordDual m ∈ weightedSubdiffOp 0 := by
  rw [mem_weightedSubdiffOp_iff]; intro z
  rw [map_zero, norm_zero, zero_add, sub_zero, scaledCoordDual_apply, lpTwoSixteenthDiagCLM_apply]
  have hcoeff : (4 : ℝ) ^ (m + 1) * ((16 : ℝ)⁻¹ ^ (m + 1) * z m) = lpTwoQuarterDiagCLM z m := by
    rw [lpTwoQuarterDiagCLM_apply, ← mul_assoc, four_pow_mul_sixteen_inv_pow]
  rw [hcoeff]
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (lpTwoQuarterDiagCLM z) m)

@[simp, grind =] theorem shiftedWeightedSubdiffOp_zero :
    shiftedWeightedSubdiffOp 0 = weightedSubdiffOp 0 := by
  ext g; simp [mem_shiftedWeightedSubdiffOp_iff, NormedSpace.dualityMap_zero]

private lemma nat_add_one_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hstep : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := pow_succ' 2 (k + 1)
    rw [hstep]; push_cast; linarith

/-- The fiber `weightedSubdiffOp 0` at the origin is unbounded in `StrongDual ℝ ℓ^2(ℕ, ℝ)`. -/
theorem not_isBounded_weightedSubdiffOp_zero : ¬ Bornology.IsBounded (weightedSubdiffOp 0) := by
  intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hmem := hC (scaledCoordDual m) (scaledCoordDual_mem_weightedSubdiffOp_zero m)
  rw [norm_scaledCoordDual] at hmem
  have h24 : (2 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ zero_le_two (by norm_num) (m + 1)
  linarith [nat_add_one_le_two_pow m]

/-- `weightedSubdiffOp` is not locally bounded into `StrongDual ℝ ℓ^2(ℕ, ℝ)`. -/
theorem not_isLocallyBoundedMap_weightedSubdiffOp : ¬ IsLocallyBoundedMap weightedSubdiffOp :=
  fun hloc ↦ not_isBounded_weightedSubdiffOp_zero (hloc.isBounded_apply 0)

/-- The fiber `shiftedWeightedSubdiffOp 0` is unbounded in `StrongDual ℝ ℓ^2(ℕ, ℝ)`. -/
theorem not_isBounded_shiftedWeightedSubdiffOp_zero :
    ¬ Bornology.IsBounded (shiftedWeightedSubdiffOp 0) := by
  rw [shiftedWeightedSubdiffOp_zero]; exact not_isBounded_weightedSubdiffOp_zero

/-- `shiftedWeightedSubdiffOp` is not locally bounded into `StrongDual ℝ ℓ^2(ℕ, ℝ)`. -/
theorem not_isLocallyBoundedMap_shiftedWeightedSubdiffOp :
    ¬ IsLocallyBoundedMap shiftedWeightedSubdiffOp :=
  fun hloc ↦ not_isBounded_shiftedWeightedSubdiffOp_zero (hloc.isBounded_apply 0)

private lemma weightedSubdiffOp_pos_smul_single (m : ℕ) {c : ℝ} (hc : 0 < c) :
    weightedSubdiffOp (c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1) = {scaledCoordDual m} := by
  let em : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1
  let y : ℓ^2(ℕ, ℝ) := c • em
  have hΨy : lpTwoQuarterDiagCLM y = (c * (4 : ℝ)⁻¹ ^ (m + 1)) • em := by
    rw [show y = c • em from rfl, map_smul, lpTwoQuarterDiagCLM_single, smul_smul]
  have hnormΨy : ‖lpTwoQuarterDiagCLM y‖ = c * (4 : ℝ)⁻¹ ^ (m + 1) := by
    rw [hΨy, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
  ext g; rw [Set.mem_singleton_iff]; constructor
  · intro hg
    have hg0 := mem_weightedSubdiffOp_iff.mp hg 0
    rw [map_zero, norm_zero, zero_sub, map_neg, map_neg] at hg0
    have hg2 := mem_weightedSubdiffOp_iff.mp hg ((2 : ℝ) • y)
    have h2sub : (2 : ℝ) • y - y = y := by rw [two_smul, add_sub_cancel_left]
    rw [h2sub, lpTwoQuarterDiagCLM.map_smul (2 : ℝ) y, norm_smul,
      Real.norm_of_nonneg zero_le_two] at hg2
    have hgiy : g (lpTwoSixteenthDiagCLM y) = ‖lpTwoQuarterDiagCLM y‖ := by linarith
    have hgiem : g (lpTwoSixteenthDiagCLM em) = (4 : ℝ)⁻¹ ^ (m + 1) := by
      rw [show y = c • em from rfl, map_smul, map_smul, smul_eq_mul, hnormΨy] at hgiy
      exact mul_left_cancel₀ hc.ne' hgiy
    have horth : ∀ u : ℓ^2(ℕ, ℝ), u m = 0 → g (lpTwoSixteenthDiagCLM u) = 0 := by
      intro u hum; by_contra hne
      set a : ℝ := g (lpTwoSixteenthDiagCLM u)
      have hinner0 : inner ℝ (lpTwoQuarterDiagCLM y) (lpTwoQuarterDiagCLM u) = 0 := by
        rw [hΨy, inner_smul_left, RCLike.conj_to_real]
        simp [em, lp.inner_single_left, hum]
      have hposΨy : 0 < ‖lpTwoQuarterDiagCLM y‖ := by rw [hnormΨy]; positivity
      let D : ℝ := ‖lpTwoQuarterDiagCLM u‖ ^ 2 + 1
      have hD_pos : 0 < D := by positivity
      let t : ℝ := 2 * ‖lpTwoQuarterDiagCLM y‖ * a / D
      have hgt := mem_weightedSubdiffOp_iff.mp hg (y + t • u)
      rw [add_sub_cancel_left, lpTwoSixteenthDiagCLM.map_smul, g.map_smul, smul_eq_mul] at hgt
      have hpyth : ‖lpTwoQuarterDiagCLM (y + t • u)‖ ^ 2 =
          ‖lpTwoQuarterDiagCLM y‖ ^ 2 + t ^ 2 * ‖lpTwoQuarterDiagCLM u‖ ^ 2 := by
        rw [map_add, lpTwoQuarterDiagCLM.map_smul t u, norm_add_sq_real, inner_smul_right,
          hinner0, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hta_pos : 0 < t * a := by
        have hEq : t * a = 2 * ‖lpTwoQuarterDiagCLM y‖ * a ^ 2 / D := by dsimp [t]; ring
        rw [hEq]; have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hne; positivity
      have hsq_le : (‖lpTwoQuarterDiagCLM y‖ + t * a) ^ 2 ≤
          ‖lpTwoQuarterDiagCLM (y + t • u)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgt 2
      have htD : t * D = 2 * ‖lpTwoQuarterDiagCLM y‖ * a := div_mul_cancel₀ _ hD_pos.ne'
      have ht2 : t ^ 2 * ‖lpTwoQuarterDiagCLM u‖ ^ 2 ≤ 2 * ‖lpTwoQuarterDiagCLM y‖ * (t * a) := by
        calc
          t ^ 2 * ‖lpTwoQuarterDiagCLM u‖ ^ 2 ≤ t ^ 2 * D := by dsimp [D]; nlinarith
          _ = t * (t * D) := by ring
          _ = 2 * ‖lpTwoQuarterDiagCLM y‖ * (t * a) := by rw [htD]; ring
      nlinarith [sq_pos_of_pos hta_pos]
    have heq_on_range : ∀ w : ℓ^2(ℕ, ℝ),
        g (lpTwoSixteenthDiagCLM w) = scaledCoordDual m (lpTwoSixteenthDiagCLM w) := by
      intro w
      let u : ℓ^2(ℕ, ℝ) := w - (w m) • em
      have hum : u m = 0 := by
        simp only [u, em, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self, mul_one, sub_self]
      have hw : w = (w m) • em + u := by simp [u]
      rw [hw, map_add, map_smul, map_add, map_smul, horth u hum, add_zero, map_add, map_smul,
        smul_eq_mul, smul_eq_mul, hgiem]
      simp only [scaledCoordDual_apply, lpTwoSixteenthDiagCLM_apply, em, lp.coeFn_single,
        Pi.single_eq_same, mul_one, u, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, sub_self, mul_zero, add_zero, four_pow_mul_sixteen_inv_pow]
    refine sub_eq_zero.mp (ContinuousLinearMap.ext_on
      (denseRange_lpTwoSixteenthDiagCLM.mono Submodule.subset_span) ?_)
    rintro _ ⟨w, rfl⟩; simp [heq_on_range w]
  · rintro rfl; rw [mem_weightedSubdiffOp_iff]; intro z
    rw [hnormΨy, map_sub, map_sub, scaledCoordDual_apply, scaledCoordDual_apply,
      lpTwoSixteenthDiagCLM_apply, lpTwoSixteenthDiagCLM_apply]
    have hym : y m = c := by simp [y, em, lp.single_apply]
    have h16 : (4 : ℝ) ^ (m + 1) * ((16 : ℝ)⁻¹ ^ (m + 1) * z m) = lpTwoQuarterDiagCLM z m := by
      rw [lpTwoQuarterDiagCLM_apply, ← mul_assoc, four_pow_mul_sixteen_inv_pow]
    have h16c : (4 : ℝ) ^ (m + 1) * ((16 : ℝ)⁻¹ ^ (m + 1) * c) = c * (4 : ℝ)⁻¹ ^ (m + 1) := by
      rw [← mul_assoc, four_pow_mul_sixteen_inv_pow, mul_comm]
    rw [hym, h16, h16c, add_sub_cancel]
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (lpTwoQuarterDiagCLM z) m)

/-- Sequence $y_m = (m + 1)^{-1} e_m$ in $\ell^2(\mathbb{N}; \mathbb{R})$ converging in norm to
$0$. -/
noncomputable def invSuccSingleSeq (m : ℕ) : ℓ^2(ℕ, ℝ) :=
  ((m : ℝ) + 1)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1

theorem invSuccSingleSeq_def (m : ℕ) :
    invSuccSingleSeq m = ((m : ℝ) + 1)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1 := rfl

/-- `invSuccSingleSeq` converges in norm to `0` in `ℓ^2(ℕ, ℝ)`. -/
theorem tendsto_invSuccSingleSeq_zero : Tendsto invSuccSingleSeq atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ ?_
  rw [invSuccSingleSeq_def, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
    Real.norm_of_nonneg (by positivity), one_div]

private lemma lpTwoSixteenthDiagCLM_invSuccSingleSeq (m : ℕ) :
    lpTwoSixteenthDiagCLM (invSuccSingleSeq m) =
      ((16 : ℝ)⁻¹ ^ (m + 1) * ((m : ℝ) + 1)⁻¹) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1 := by
  ext k; by_cases hkm : k = m
  · subst hkm
    simp only [invSuccSingleSeq_def, lpTwoSixteenthDiagCLM_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply_self, mul_one]
  · simp [invSuccSingleSeq_def, lp.single_apply, hkm]

private noncomputable def shiftedCoordDual (m : ℕ) : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
  scaledCoordDual m + NormedSpace.dualityMap ℝ (lpTwoSixteenthDiagCLM (invSuccSingleSeq m))

private lemma shiftedWeightedSubdiffOp_invSuccSingleSeq (m : ℕ) :
    shiftedWeightedSubdiffOp (invSuccSingleSeq m) = {shiftedCoordDual m} := by
  rw [shiftedWeightedSubdiffOp_apply, perturbDuality_apply, invSuccSingleSeq_def,
    weightedSubdiffOp_pos_smul_single m (by positivity), Set.image_singleton, one_smul,
    ← invSuccSingleSeq_def]
  rfl

private lemma iUnion_shiftedWeightedSubdiffOp_invSuccSingleSeq :
    (⋃ m : ℕ, shiftedWeightedSubdiffOp (invSuccSingleSeq m)) = Set.range shiftedCoordDual := by
  ext g; simp [shiftedWeightedSubdiffOp_invSuccSingleSeq, eq_comm]

private noncomputable def geomHalfLpTwo : ℓ^2(ℕ, ℝ) :=
  ⟨fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1),
    Memℓp.of_norm_le_geometric (C := 2⁻¹) (r := 2⁻¹) (by norm_num) (by norm_num)
      (fun k ↦ by rw [pow_succ', Real.norm_of_nonneg (by positivity)]) (by norm_num)⟩

private lemma geomHalfLpTwo_apply (k : ℕ) : geomHalfLpTwo k = (2 : ℝ)⁻¹ ^ (k + 1) := rfl

private lemma two_pow_le_shiftedCoordDual_geomHalfLpTwo (m : ℕ) :
    (2 : ℝ) ^ (m + 1) ≤ shiftedCoordDual m geomHalfLpTwo := by
  rw [shiftedCoordDual, add_apply, scaledCoordDual_apply, geomHalfLpTwo_apply,
    dualityMap_lpTwo_eq_toDual, InnerProductSpace.toDual_apply_apply]
  have h42 : (4 : ℝ) ^ (m + 1) * (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by
    rw [← mul_pow]; norm_num
  have hnonneg : 0 ≤ inner ℝ (lpTwoSixteenthDiagCLM (invSuccSingleSeq m)) geomHalfLpTwo := by
    rw [lpTwoSixteenthDiagCLM_invSuccSingleSeq, inner_smul_left, RCLike.conj_to_real,
      lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one, geomHalfLpTwo_apply]
    positivity
  linarith

private lemma apply_lt_shiftedCoordDual_of_mem_zero (h : StrongDual ℝ ℓ^2(ℕ, ℝ))
    (hh : h ∈ shiftedWeightedSubdiffOp 0) (m : ℕ) :
    h (lpTwoSixteenthDiagCLM (lp.single 2 m 1)) <
      shiftedCoordDual m (lpTwoSixteenthDiagCLM (lp.single 2 m 1)) := by
  rw [shiftedWeightedSubdiffOp_zero, mem_weightedSubdiffOp_iff] at hh
  have hh_le := hh (lp.single 2 m 1)
  rw [map_zero, norm_zero, zero_add, sub_zero, lpTwoQuarterDiagCLM_single, norm_smul,
    lp.norm_single (by norm_num), norm_one, mul_one, Real.norm_of_nonneg (by positivity)] at hh_le
  rw [shiftedCoordDual, add_apply, scaledCoordDual_apply, lpTwoSixteenthDiagCLM_apply,
    lp.single_apply_self, mul_one, four_pow_mul_sixteen_inv_pow, dualityMap_lpTwo_eq_toDual,
    InnerProductSpace.toDual_apply_apply]
  have hpos : 0 < inner ℝ (lpTwoSixteenthDiagCLM (invSuccSingleSeq m))
      (lpTwoSixteenthDiagCLM (lp.single 2 m 1)) := by
    rw [lpTwoSixteenthDiagCLM_invSuccSingleSeq, inner_smul_left, RCLike.conj_to_real,
      lp.inner_single_left, lpTwoSixteenthDiagCLM_apply, lp.single_apply_self, mul_one,
      RCLike.inner_apply, conj_trivial, mul_one]
    positivity
  linarith

private noncomputable def weakSpaceToWeakDualLpTwo :
    WeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ)) →L[ℝ] WeakDual ℝ ℓ^2(ℕ, ℝ) where
  toFun w := StrongDual.toWeakDual ((toWeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ))).symm w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.continuous_of_continuous_eval fun x ↦
    WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ))).flip
      (NormedSpace.inclusionInDoubleDual ℝ ℓ^2(ℕ, ℝ) x)

/-- The union $\bigcup_m S(y_m)$ has no weak$^*$ accumulation point (`AccPt`) anywhere in
`WeakDual ℝ ℓ^2(ℕ, ℝ)`. -/
theorem not_accPt_weakDual_iUnion_shiftedWeightedSubdiffOp (w : WeakDual ℝ ℓ^2(ℕ, ℝ)) :
    ¬ AccPt w (𝓟 (StrongDual.toWeakDual ''
      ⋃ m : ℕ, shiftedWeightedSubdiffOp (invSuccSingleSeq m))) := by
  rw [iUnion_shiftedWeightedSubdiffOp_invSuccSingleSeq, accPt_iff_nhds]
  intro hacc
  classical
  let N : ℕ := ⌈|w geomHalfLpTwo| + 1⌉₊
  let U₀ : Set (WeakDual ℝ ℓ^2(ℕ, ℝ)) := {u | u geomHalfLpTwo < |w geomHalfLpTwo| + 1}
  have hU₀_open : IsOpen U₀ := isOpen_lt (WeakDual.eval_continuous geomHalfLpTwo) continuous_const
  have hw_U₀ : w ∈ U₀ := by
    change w geomHalfLpTwo < |w geomHalfLpTwo| + 1; linarith [le_abs_self (w geomHalfLpTwo)]
  let bad : Finset ℕ := (Finset.range N).filter
    fun m ↦ StrongDual.toWeakDual (shiftedCoordDual m) ≠ w
  have hex_sep : ∀ m ∈ bad, ∃ z : ℓ^2(ℕ, ℝ), shiftedCoordDual m z ≠ w z := by
    intro m hm; by_contra! hall
    exact (Finset.mem_filter.mp hm).2
      (WeakDual.toStrongDual.injective (ContinuousLinearMap.ext hall))
  choose z_sep hz_sep using fun m : {m // m ∈ bad} ↦ hex_sep m.1 m.2
  let U_sep : Set (WeakDual ℝ ℓ^2(ℕ, ℝ)) :=
    ⋂ m : {m // m ∈ bad},
      {u : WeakDual ℝ ℓ^2(ℕ, ℝ) | |u (z_sep m) - w (z_sep m)| <
        |shiftedCoordDual m.1 (z_sep m) - w (z_sep m)|}
  have hU_sep_open : IsOpen U_sep := isOpen_iInter_of_finite fun m ↦
    isOpen_lt ((WeakDual.eval_continuous (z_sep m)).sub continuous_const).abs continuous_const
  have hw_U_sep : w ∈ U_sep := Set.mem_iInter.mpr fun m ↦ by
    change |w (z_sep m) - w (z_sep m)| < _
    rw [sub_self, abs_zero]; exact abs_sub_pos.mpr (hz_sep m)
  obtain ⟨u, ⟨⟨hu_U₀, hu_sep⟩, _, ⟨m, rfl⟩, rfl⟩, hu_ne⟩ :=
    hacc (U₀ ∩ U_sep) ((hU₀_open.inter hU_sep_open).mem_nhds ⟨hw_U₀, hw_U_sep⟩)
  by_cases hm : m < N
  · have hmbad : m ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hu_ne⟩
    have hm_lt := Set.mem_iInter.mp hu_sep ⟨m, hmbad⟩
    change |shiftedCoordDual m _ - w _| < |shiftedCoordDual m _ - w _| at hm_lt
    exact lt_irrefl _ hm_lt
  · have hm_ge : (N : ℝ) ≤ m := by exact_mod_cast le_of_not_gt hm
    have hN_ge : |w geomHalfLpTwo| + 1 ≤ N := Nat.le_ceil _
    have hm_val : shiftedCoordDual m geomHalfLpTwo < |w geomHalfLpTwo| + 1 := hu_U₀
    linarith [(nat_add_one_le_two_pow m).trans (two_pow_le_shiftedCoordDual_geomHalfLpTwo m)]

/-- The weak$^*$ closure of $\bigcup_m S(y_m)$ in `WeakDual ℝ ℓ^2(ℕ, ℝ)` is completely disjoint
from $S(0)$, even though $y_m \to 0$ in norm and $S$ is maximal monotone with full domain along the
injective, compact, dense-range embedding `lpTwoSixteenthDiagCLM`. -/
theorem disjoint_weakDual_closure_iUnion_shiftedWeightedSubdiffOp :
    Disjoint
      (closure (StrongDual.toWeakDual ''
        ⋃ m : ℕ, shiftedWeightedSubdiffOp (invSuccSingleSeq m)))
      (StrongDual.toWeakDual '' shiftedWeightedSubdiffOp 0) := by
  refine Set.disjoint_right.mpr ?_
  rintro _ ⟨h, hh0, rfl⟩ hcl
  have hmem : StrongDual.toWeakDual h ∈ StrongDual.toWeakDual ''
      ⋃ m : ℕ, shiftedWeightedSubdiffOp (invSuccSingleSeq m) := by
    by_contra hnot
    refine not_accPt_weakDual_iUnion_shiftedWeightedSubdiffOp (StrongDual.toWeakDual h)
      (accPt_iff_nhds.mpr fun U hU ↦ ?_)
    obtain ⟨y, hyU, hyC⟩ := mem_closure_iff_nhds.mp hcl U hU
    exact ⟨y, ⟨hyU, hyC⟩, fun hEq ↦ hnot (hEq ▸ hyC)⟩
  rw [iUnion_shiftedWeightedSubdiffOp_invSuccSingleSeq] at hmem
  obtain ⟨_, ⟨m, rfl⟩, heq⟩ := hmem
  have hEq : shiftedCoordDual m = h := StrongDual.toWeakDual.injective heq
  linarith [hEq ▸ apply_lt_shiftedCoordDual_of_mem_zero h hh0 m]

/-- The weak closure of $\bigcup_m S(y_m)$ in `WeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ))` is completely
disjoint from $S(0)$. -/
theorem disjoint_weakSpace_closure_iUnion_shiftedWeightedSubdiffOp :
    Disjoint
      (closure (toWeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ)) ''
        ⋃ m : ℕ, shiftedWeightedSubdiffOp (invSuccSingleSeq m)))
      (toWeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ)) '' shiftedWeightedSubdiffOp 0) := by
  refine Set.disjoint_right.mpr ?_
  rintro _ ⟨h, hh0, rfl⟩ hcl
  have hcl_weakDual : StrongDual.toWeakDual h ∈
      closure (StrongDual.toWeakDual '' ⋃ m, shiftedWeightedSubdiffOp (invSuccSingleSeq m)) := by
    have hsub :=
      image_closure_subset_closure_image weakSpaceToWeakDualLpTwo.continuous ⟨_, hcl, rfl⟩
    rwa [← Set.image_comp] at hsub
  exact Set.disjoint_right.mp disjoint_weakDual_closure_iUnion_shiftedWeightedSubdiffOp
    ⟨h, hh0, rfl⟩ hcl_weakDual

/-- No selection $g_m \in S(y_m)$ along $y_m = (m + 1)^{-1} e_m \to 0$ admits any weak$^*$
convergent subsequence in `WeakDual ℝ ℓ^2(ℕ, ℝ)`. -/
theorem not_exists_subseq_tendsto_weakDual_shiftedWeightedSubdiffOp
    (g : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ))
    (hg : ∀ m : ℕ, g m ∈ shiftedWeightedSubdiffOp (invSuccSingleSeq m)) :
    ¬ ∃ (φ : ℕ → ℕ) (xstar : StrongDual ℝ ℓ^2(ℕ, ℝ)), StrictMono φ ∧
      Tendsto (fun k ↦ StrongDual.toWeakDual (g (φ k))) atTop
        (𝓝 (StrongDual.toWeakDual xstar)) := by
  rintro ⟨φ, xstar, hφ, htend⟩
  have heval : Tendsto (fun k ↦ g (φ k) geomHalfLpTwo) atTop (𝓝 (xstar geomHalfLpTwo)) :=
    ((WeakDual.eval_continuous geomHalfLpTwo).tendsto _).comp htend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp heval 1 zero_lt_one
  let k : ℕ := max K ⌈|xstar geomHalfLpTwo| + 1⌉₊
  have hk_ceil : |xstar geomHalfLpTwo| + 1 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right K _)
  have hdist := hK k (le_max_left _ _)
  rw [Real.dist_eq] at hdist
  have hupper : g (φ k) geomHalfLpTwo < |xstar geomHalfLpTwo| + 1 := by
    linarith [(abs_lt.mp hdist).2, le_abs_self (xstar geomHalfLpTwo)]
  have hg_eq : g (φ k) = shiftedCoordDual (φ k) := by
    have hmem := hg (φ k)
    rwa [shiftedWeightedSubdiffOp_invSuccSingleSeq, Set.mem_singleton_iff] at hmem
  rw [hg_eq] at hupper
  have hk_le_phi : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
  linarith [(nat_add_one_le_two_pow (φ k)).trans
    (two_pow_le_shiftedCoordDual_geomHalfLpTwo (φ k))]

/-- No selection $g_m \in S(y_m)$ along $y_m = (m + 1)^{-1} e_m \to 0$ admits any weakly
convergent subsequence in `WeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ))`. -/
theorem not_exists_subseq_tendsto_weakSpace_shiftedWeightedSubdiffOp
    (g : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ))
    (hg : ∀ m : ℕ, g m ∈ shiftedWeightedSubdiffOp (invSuccSingleSeq m)) :
    ¬ ∃ (φ : ℕ → ℕ) (xstar : StrongDual ℝ ℓ^2(ℕ, ℝ)), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ)) (g (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ)) xstar)) := by
  rintro ⟨φ, xstar, hφ, htend⟩
  exact not_exists_subseq_tendsto_weakDual_shiftedWeightedSubdiffOp g hg
    ⟨φ, xstar, hφ, (weakSpaceToWeakDualLpTwo.continuous.tendsto _).comp htend⟩

/-! ### Counterexample 3: Filtration-independent $\varepsilon_n = 1 / (n + 1)$ boundary zeros -/

/-- Harmonic tolerance sequence $\varepsilon_n = 1 / (n + 1)$. -/
noncomputable def harmonicEpsSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem harmonicEpsSeq_def (n : ℕ) : harmonicEpsSeq n = 1 / ((n : ℝ) + 1) := rfl

@[simp, grind =] theorem harmonicEpsSeq_apply (n : ℕ) :
    harmonicEpsSeq n = 1 / ((n : ℝ) + 1) := rfl

/-- Strict positivity `0 < harmonicEpsSeq n` for every `n : ℕ`. -/
theorem harmonicEpsSeq_pos (n : ℕ) : 0 < harmonicEpsSeq n := by
  rw [harmonicEpsSeq_def]; positivity

/-- Convergence `harmonicEpsSeq n → 0` as `n → ∞`. -/
theorem tendsto_harmonicEpsSeq_zero : Tendsto harmonicEpsSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- For the constant zero maximal monotone operator $T \equiv \{0\}$ on $\ell^2(\mathbb{N};
\mathbb{R})$ and every $\varepsilon > 0$, $0$ lies outside the norm closure of
$T^\varepsilon(\partial B_1(0))$. -/
theorem zero_notMem_closure_perturbDuality_const_zero_frontier_unitBall {ε : ℝ} (hε : 0 < ε) :
    (0 : StrongDual ℝ ℓ^2(ℕ, ℝ)) ∉
      closure (setImage
        (perturbDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ))
          (fun _ : ℓ^2(ℕ, ℝ) ↦ ({0} : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)))) ε)
        (frontier (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1))) := by
  have hsub : setImage
      (perturbDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ))
        (fun _ : ℓ^2(ℕ, ℝ) ↦ ({0} : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)))) ε)
      (frontier (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) ⊆
      (Metric.ball (0 : StrongDual ℝ ℓ^2(ℕ, ℝ)) ε)ᶜ := by
    intro g hg
    obtain ⟨y, hy_fr, hy_mem⟩ := mem_setImage_iff.mp hg
    rw [frontier_ball (0 : ℓ^2(ℕ, ℝ)) one_ne_zero, mem_sphere_zero_iff_norm] at hy_fr
    rw [mem_perturbDuality_iff, Set.mem_singleton_iff, sub_eq_zero,
      ContinuousLinearMap.id_apply] at hy_mem
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hy_mem, norm_smul,
      NormedSpace.norm_dualityMap, hy_fr, mul_one, Real.norm_of_nonneg hε.le]
    exact lt_irrefl ε
  exact fun hcl ↦
    closure_minimal hsub Metric.isOpen_ball.isClosed_compl hcl (Metric.mem_ball_self hε)

private lemma single_pred_mem_lpTwoCoordSubspace {n : ℕ} (hn : 1 ≤ n) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1 ∈ lpTwoCoordSubspace n :=
  Submodule.subset_span ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩

private lemma embed_smul_single_pred {n : ℕ} (hn : 1 ≤ n) :
    lpTwoCompactDiagCLM ((n : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1 := by
  ext k; by_cases hkn : k = n - 1
  · subst hkn
    have hk1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    simp only [lpTwoCompactDiagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply_self, mul_one, hk1]
    exact inv_mul_cancel₀ (by positivity)
  · simp [lp.single_apply, hkn]

private noncomputable def frontierCoordSliceElem (n : ℕ) (hn : 1 ≤ n) :
    lpTwoBrowderTonFiltration.subspace n :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1, by
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1 ∈
      (lpTwoCoordSubspace n).map lpTwoCompactDiagCLM.toLinearMap
    rw [← embed_smul_single_pred hn]
    exact Submodule.mem_map_of_mem
      (Submodule.smul_mem _ _ (single_pred_mem_lpTwoCoordSubspace hn))⟩

private lemma norm_frontierCoordSliceElem {n : ℕ} (hn : 1 ≤ n) :
    ‖frontierCoordSliceElem n hn‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1‖ = 1
  rw [lp.norm_single (by norm_num), norm_one]

private lemma frontierCoordSliceElem_mem_frontier {n : ℕ} (hn : 1 ≤ n) :
    frontierCoordSliceElem n hn ∈
      frontier (lpTwoBrowderTonFiltration.slice n (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) := by
  let zn := frontierCoordSliceElem n hn
  have hnorm : ‖zn‖ = 1 := norm_frontierCoordSliceElem hn
  refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, ?_⟩
  · set r : ℝ := max 0 (1 - δ / 2)
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨r • zn, ?_, ?_⟩
    · rw [lpTwoBrowderTonFiltration.mem_slice_iff, Metric.mem_ball, dist_zero_right,
        SetLike.val_smul, norm_smul, Submodule.norm_coe, hnorm, mul_one, Real.norm_of_nonneg hr0]
      exact hr1
    · rw [dist_eq_norm]
      have hsub : zn - r • zn = (1 - r) • zn := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
      linarith [le_max_right 0 (1 - δ / 2)]
  · rw [(lpTwoBrowderTonFiltration.isOpen_slice n Metric.isOpen_ball).interior_eq,
      lpTwoBrowderTonFiltration.mem_slice_iff, Metric.mem_ball, dist_zero_right,
      Submodule.norm_coe, hnorm]
    exact lt_irrefl 1

private lemma approxDuality_frontierCoordSliceElem {n : ℕ} (hn : 1 ≤ n) :
    lpTwoBrowderTonFiltration.approxDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n
        (frontierCoordSliceElem n hn : ℓ^2(ℕ, ℝ)) =
      (1 / ((n : ℝ) ^ 2)) • frontierCoordSliceElem n hn ∧
    lpTwoBrowderTonFiltration.hilbertNorm n
        (lpTwoBrowderTonFiltration.approxDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n
          (frontierCoordSliceElem n hn : ℓ^2(ℕ, ℝ))) =
      (n : ℝ)⁻¹ := by
  let e : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) 1
  let zn := frontierCoordSliceElem n hn
  have hun_mem : (n : ℝ)⁻¹ • e ∈ lpTwoCoordSubspace n :=
    Submodule.smul_mem _ _ (single_pred_mem_lpTwoCoordSubspace hn)
  let h_un : lpTwoBrowderTonFiltration.hilbertSubspace n := ⟨(n : ℝ)⁻¹ • e, hun_mem⟩
  let un : lpTwoBrowderTonFiltration.subspace n := lpTwoBrowderTonFiltration.subspaceEquiv n h_un
  have hun_eq : un = (1 / ((n : ℝ) ^ 2)) • zn := by
    apply Subtype.ext
    change lpTwoCompactDiagCLM ((n : ℝ)⁻¹ • e) = (1 / ((n : ℝ) ^ 2)) • e
    ext k; by_cases hkn : k = n - 1
    · subst hkn
      have hk1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      simp only [e, lpTwoCompactDiagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply_self, mul_one, hk1]
      ring
    · simp [e, lp.single_apply, hkn]
  have heq : lpTwoBrowderTonFiltration.approxDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n
      (zn : ℓ^2(ℕ, ℝ)) = un := by
    suffices hdiff : lpTwoBrowderTonFiltration.approxDuality
        (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n (zn : ℓ^2(ℕ, ℝ)) - un = 0 from
      sub_eq_zero.mp hdiff
    rw [← lpTwoBrowderTonFiltration.hilbertInner_self_eq_zero n]
    have hall : ∀ v : lpTwoBrowderTonFiltration.subspace n,
        lpTwoBrowderTonFiltration.hilbertInner n
          (lpTwoBrowderTonFiltration.approxDuality (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n
            (zn : ℓ^2(ℕ, ℝ)) - un) v = 0 := by
      intro v
      obtain ⟨hv, hhv, hveq⟩ := lpTwoBrowderTonFiltration.mem_subspace_iff.mp v.2
      have hv_equiv : v = lpTwoBrowderTonFiltration.subspaceEquiv n ⟨hv, hhv⟩ :=
        Subtype.ext hveq.symm
      rw [lpTwoBrowderTonFiltration.hilbertInner_sub_left,
        lpTwoBrowderTonFiltration.hilbertInner_approxDuality, ContinuousLinearMap.id_apply,
        dualityMap_lpTwo_eq_toDual, InnerProductSpace.toDual_apply_apply,
        hv_equiv, lpTwoBrowderTonFiltration.hilbertInner_subspaceEquiv]
      let hv' : ℓ^2(ℕ, ℝ) := hv
      change inner ℝ e (lpTwoCompactDiagCLM hv') - inner ℝ ((n : ℝ)⁻¹ • e) hv' = 0
      have hk1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      rw [lp.inner_single_left, inner_smul_left, RCLike.conj_to_real, lp.inner_single_left,
        lpTwoCompactDiagCLM_apply, hk1, RCLike.inner_apply, RCLike.inner_apply, conj_trivial,
        mul_one, mul_one, sub_self]
    exact hall _
  refine ⟨heq.trans hun_eq, ?_⟩
  rw [heq, lpTwoBrowderTonFiltration.hilbertNorm_subspaceEquiv]
  change ‖(n : ℝ)⁻¹ • e‖ = (n : ℝ)⁻¹
  rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
    Real.norm_of_nonneg (by positivity)]

private lemma norm_embed_lpTwoFiltration_le (h : lpTwoBrowderTonFiltration.H) :
    ‖lpTwoBrowderTonFiltration.embed h‖ ≤ ‖@id ℓ^2(ℕ, ℝ) h‖ := by
  let h' : ℓ^2(ℕ, ℝ) := h
  change ‖lpTwoCompactDiagCLM h'‖ ≤ ‖h'‖
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
  rw [lpTwoCompactDiagCLM_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 k))

private lemma continuous_dampedSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hb : 0 < b) {g : E → ℝ} (hg : Continuous g) {J : E → E} (hJ : Continuous J) :
    Continuous (fun x : E ↦ -(a / max b (g x)) • J x) :=
  ((continuous_const.div (continuous_const.max hg)
    fun _ ↦ (hb.trans_le (le_max_left _ _)).ne').neg).smul hJ

/-- For $\varepsilon = 1$, $T \equiv \{0\}$ on $Y = X = \ell^2(\mathbb{N}; \mathbb{R})$,
$D = B_1(0)$, $F = \text{`lpTwoBrowderTonFiltration`}$, and $\varepsilon_n = 1 / (n + 1)$, every
filtration level $n \ge 2$ admits a valid $\varepsilon_n$-selection $f_n$ of $T_n$ whose
finite-rank regularization $f_n + 1 \cdot J_n$ vanishes at a point of $\partial D_n$, even though
$0 \notin \mathrm{cl}\, T^1(\partial D)$. -/
theorem exists_epsSelection_frontier_zero_for_harmonicEpsSeq_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : lpTwoBrowderTonFiltration.subspace n → lpTwoBrowderTonFiltration.subspace n)
      (z : lpTwoBrowderTonFiltration.subspace n),
      IsEpsSelection
        (fun x : lpTwoBrowderTonFiltration.subspace n ↦
          lpTwoBrowderTonFiltration.approxMap (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n
            (fun _ : ℓ^2(ℕ, ℝ) ↦ ({0} : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)))) (x : ℓ^2(ℕ, ℝ)))
        (harmonicEpsSeq n) f ∧
      z ∈ frontier (lpTwoBrowderTonFiltration.slice n (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) ∧
      f z + (1 : ℝ) • lpTwoBrowderTonFiltration.approxDuality
        (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n (z : ℓ^2(ℕ, ℝ)) = 0 := by
  let F := lpTwoBrowderTonFiltration
  let idCLM := ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)
  have hn1 : 1 ≤ n := by omega
  let c : ℝ := 1 / ((n : ℝ) ^ 2)
  have hc_pos : 0 < c := by positivity
  let Jn : F.subspace n → F.subspace n := fun x ↦ F.approxDuality idCLM n (x : ℓ^2(ℕ, ℝ))
  have hJn_cont : Continuous Jn := (F.continuous_approxDuality idCLM n).comp continuous_subtype_val
  let f : F.subspace n → F.subspace n := fun x ↦ -(c / max c ‖Jn x‖) • Jn x
  have hf_cont : Continuous f := continuous_dampedSmul hc_pos hJn_cont.norm hJn_cont
  have hc_lt : c < harmonicEpsSeq n := by
    rw [harmonicEpsSeq_def]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine ⟨f, frontierCoordSliceElem n hn1, ⟨hf_cont, fun x ↦ ?_⟩,
    frontierCoordSliceElem_mem_frontier hn1, ?_⟩
  · refine ⟨x, 0, ⟨0, rfl, map_zero _⟩, ?_, ?_⟩
    · rw [sub_self, norm_zero]; exact harmonicEpsSeq_pos n
    · rw [sub_zero]; change ‖-(c / max c ‖Jn x‖) • Jn x‖ < harmonicEpsSeq n
      rw [neg_smul, norm_neg, norm_smul]
      have hnonneg : 0 ≤ c / max c ‖Jn x‖ :=
        div_nonneg hc_pos.le (hc_pos.le.trans (le_max_left _ _))
      rw [Real.norm_of_nonneg hnonneg]
      have hbound : (c / max c ‖Jn x‖) * ‖Jn x‖ ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hc_pos.trans_le (le_max_left _ _))]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le
      exact hbound.trans_lt hc_lt
  · obtain ⟨hJeq, -⟩ := approxDuality_frontierCoordSliceElem hn1
    have hnormJ : ‖Jn (frontierCoordSliceElem n hn1)‖ = c := by
      change ‖F.approxDuality idCLM n (frontierCoordSliceElem n hn1 : ℓ^2(ℕ, ℝ))‖ = c
      rw [hJeq, norm_smul, norm_frontierCoordSliceElem hn1, mul_one,
        Real.norm_of_nonneg hc_pos.le]
    change -(c / max c ‖Jn (frontierCoordSliceElem n hn1)‖) • Jn (frontierCoordSliceElem n hn1) +
      (1 : ℝ) • Jn (frontierCoordSliceElem n hn1) = 0
    rw [hnormJ, max_self, div_self hc_pos.ne', neg_one_smul, one_smul, neg_add_cancel]

/-- For $\varepsilon = 1 / 2$, $T \equiv \{0\}$ on $Y = X = \ell^2(\mathbb{N}; \mathbb{R})$,
$D = B_1(0)$, $F = \text{`lpTwoBrowderTonFiltration`}$, and $\varepsilon_n = 1 / (n + 1)$, every
filtration level $n \ge 2$ admits a continuous map $f_n : Y_n \to Y_n$ that is simultaneously an
$\varepsilon_n$-selection in the subspace norm of $Y_n$ and bounded by $\varepsilon_n$ in
`F.hilbertNorm n`, yet satisfies $f_n(z_n) + \frac{1}{2} J_n(z_n) = 0$ at a frontier point
$z_n \in \partial D_n$ despite $0 \notin \mathrm{cl}\, T^{1 / 2}(\partial D)$. -/
theorem exists_epsSelection_and_hilbertNorm_lt_frontier_zero_for_harmonicEpsSeq {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (f : lpTwoBrowderTonFiltration.subspace n → lpTwoBrowderTonFiltration.subspace n)
      (z : lpTwoBrowderTonFiltration.subspace n),
      IsEpsSelection
        (fun x : lpTwoBrowderTonFiltration.subspace n ↦
          lpTwoBrowderTonFiltration.approxMap (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n
            (fun _ : ℓ^2(ℕ, ℝ) ↦ ({0} : Set (StrongDual ℝ ℓ^2(ℕ, ℝ)))) (x : ℓ^2(ℕ, ℝ)))
        (harmonicEpsSeq n) f ∧
      (∀ x : lpTwoBrowderTonFiltration.subspace n,
        lpTwoBrowderTonFiltration.hilbertNorm n (f x) < harmonicEpsSeq n) ∧
      z ∈ frontier (lpTwoBrowderTonFiltration.slice n (Metric.ball (0 : ℓ^2(ℕ, ℝ)) 1)) ∧
      f z + (1 / 2 : ℝ) • lpTwoBrowderTonFiltration.approxDuality
        (ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)) n (z : ℓ^2(ℕ, ℝ)) = 0 := by
  let F := lpTwoBrowderTonFiltration
  let idCLM := ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ)
  have hn1 : 1 ≤ n := by omega
  let r : ℝ := (n : ℝ)⁻¹
  have hr_pos : 0 < r := by positivity
  let Jn : F.subspace n → F.subspace n := fun x ↦ F.approxDuality idCLM n (x : ℓ^2(ℕ, ℝ))
  have hJn_cont : Continuous Jn := (F.continuous_approxDuality idCLM n).comp continuous_subtype_val
  have hHnorm_cont : Continuous (fun x : F.subspace n ↦ F.hilbertNorm n (Jn x)) :=
    ((F.subspaceEquiv n).symm.continuous.comp hJn_cont).norm
  let f : F.subspace n → F.subspace n :=
    fun x ↦ -((r / 2) / max r (F.hilbertNorm n (Jn x))) • Jn x
  have hf_cont : Continuous f := continuous_dampedSmul hr_pos hHnorm_cont hJn_cont
  have hr2_lt : r / 2 < harmonicEpsSeq n := by
    rw [harmonicEpsSeq_def]
    have h2n : r / 2 = 1 / (2 * (n : ℝ)) := by dsimp [r]; field_simp
    rw [h2n]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hHbound : ∀ x : F.subspace n, F.hilbertNorm n (f x) ≤ r / 2 := by
    intro x
    change F.hilbertNorm n (-((r / 2) / max r (F.hilbertNorm n (Jn x))) • Jn x) ≤ r / 2
    rw [F.hilbertNorm_def, map_smul, norm_smul, ← F.hilbertNorm_def]
    have hnonneg : 0 ≤ (r / 2) / max r (F.hilbertNorm n (Jn x)) :=
      div_nonneg (half_pos hr_pos).le (hr_pos.le.trans (le_max_left _ _))
    rw [norm_neg, Real.norm_of_nonneg hnonneg, div_mul_eq_mul_div,
      div_le_iff₀ (hr_pos.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (half_pos hr_pos).le
  refine ⟨f, frontierCoordSliceElem n hn1, ⟨hf_cont, fun x ↦ ?_⟩,
    fun x ↦ (hHbound x).trans_lt hr2_lt, frontierCoordSliceElem_mem_frontier hn1, ?_⟩
  · refine ⟨x, 0, ⟨0, rfl, map_zero _⟩, ?_, ?_⟩
    · rw [sub_self, norm_zero]; exact harmonicEpsSeq_pos n
    · rw [sub_zero]
      have hle_H : ‖f x‖ ≤ F.hilbertNorm n (f x) := by
        rw [← Submodule.norm_coe, ← F.embed_coe_subspaceEquiv_symm n (f x), F.hilbertNorm_def]
        exact norm_embed_lpTwoFiltration_le _
      exact (hle_H.trans (hHbound x)).trans_lt hr2_lt
  · obtain ⟨-, hJhnorm⟩ := approxDuality_frontierCoordSliceElem hn1
    change -((r / 2) / max r (F.hilbertNorm n (Jn (frontierCoordSliceElem n hn1)))) •
        Jn (frontierCoordSliceElem n hn1) +
      (1 / 2 : ℝ) • Jn (frontierCoordSliceElem n hn1) = 0
    have hJh : F.hilbertNorm n (Jn (frontierCoordSliceElem n hn1)) = r := hJhnorm
    rw [hJh, max_self, div_div_cancel_left₀ hr_pos.ne', one_div, neg_smul, neg_add_cancel]

/-! ### Counterexample 4: Literal step-value $1$ on $S_r$ in convex subdifferential surjectivity -/

/-- Literal step function on $\mathbb{R}$ taking value $0$ on $B_1(0)$, value $1$ on $S_1(0)$,
and $+\infty$ (`⊤`) outside $\overline{B}_1(0)$. -/
noncomputable def literalStepBall (x : ℝ) : EReal :=
  if dist x 0 < 1 then 0 else if dist x 0 = 1 then 1 else ⊤

theorem literalStepBall_def (x : ℝ) :
    literalStepBall x = if dist x 0 < 1 then 0 else if dist x 0 = 1 then 1 else ⊤ := rfl

/-- On the open unit ball $B_1(0) \subseteq \mathbb{R}$, `literalStepBall` takes the value `0`. -/
theorem literalStepBall_of_mem_ball {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) 1) :
    literalStepBall x = 0 := by
  have hx' : dist x 0 < 1 := hx
  rw [literalStepBall_def]; split_ifs; rfl

/-- On the unit sphere $S_1(0) = \{-1, 1\} \subseteq \mathbb{R}$, `literalStepBall` takes the
finite value `1`. -/
theorem literalStepBall_of_mem_sphere {x : ℝ} (hx : x ∈ Metric.sphere (0 : ℝ) 1) :
    literalStepBall x = 1 := by
  have hx1 : dist x 0 = 1 := hx
  have hnot : ¬ dist x 0 < 1 := by rw [hx1]; exact lt_irrefl 1
  rw [literalStepBall_def]; split_ifs; rfl

/-- Outside $\overline{B}_1(0) \subseteq \mathbb{R}$, `literalStepBall` takes the value `⊤`. -/
theorem literalStepBall_of_notMem_closedBall {x : ℝ} (hx : x ∉ Metric.closedBall (0 : ℝ) 1) :
    literalStepBall x = ⊤ := by
  have hnot_lt : ¬ dist x 0 < 1 := fun hlt ↦ hx (Metric.mem_closedBall.mpr hlt.le)
  have hnot_eq : ¬ dist x 0 = 1 := fun heq ↦ hx (Metric.mem_closedBall.mpr heq.le)
  rw [literalStepBall_def]; split_ifs; rfl

/-- The zero functional does not belong to the subdifferential of `literalStepBall` at $x = 1 \in
S_1(0)$, showing that $\partial N_1(1) \neq \{\lambda J(1) \mid \lambda \ge 0\}$ when $N_1(1) = 1$.
-/
theorem zero_notMem_subdifferential_literalStepBall_one :
    (0 : StrongDual ℝ ℝ) ∉
      TauCeti.subdifferential (topDualPairing ℝ ℝ).flip literalStepBall 1 := by
  intro hmem
  have hineq := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ ℝ).flip hmem 0
  have h1 : literalStepBall 1 = 1 := literalStepBall_of_mem_sphere (by simp)
  have h0 : literalStepBall 0 = 0 :=
    literalStepBall_of_mem_ball (Metric.mem_ball_self zero_lt_one)
  rw [h1, h0, LinearMap.flip_apply, topDualPairing_apply, zero_apply,
    EReal.coe_zero, add_zero] at hineq
  exact absurd (EReal.coe_le_coe_iff.mp hineq) (by norm_num)

/-- Every subgradient $\varphi \in \partial \text{`literalStepBall`}(x)$ on $\mathbb{R}$ satisfies
either $\varphi = 0$ (when $|x| < 1$) or $1 \le \|\varphi\|$ (when $|x| = 1$). -/
theorem norm_ge_one_or_eq_zero_of_mem_subdifferential_literalStepBall {x : ℝ}
    {φ : StrongDual ℝ ℝ}
    (hφ : φ ∈ TauCeti.subdifferential (topDualPairing ℝ ℝ).flip literalStepBall x) :
    φ = 0 ∨ 1 ≤ ‖φ‖ := by
  by_cases hball : x ∈ Metric.ball (0 : ℝ) 1
  · left
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hball
    have hpos := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ ℝ).flip hφ (x + δ / 2)
    have hneg := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ ℝ).flip hφ (x - δ / 2)
    have hx0 : literalStepBall x = 0 := literalStepBall_of_mem_ball hball
    have hxp : literalStepBall (x + δ / 2) = 0 := literalStepBall_of_mem_ball <| hδ_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hxm : literalStepBall (x - δ / 2) = 0 := literalStepBall_of_mem_ball <| hδ_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    rw [hx0, hxp, zero_add, LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left]
      at hpos
    rw [hx0, hxm, zero_add, LinearMap.flip_apply, topDualPairing_apply, sub_sub_cancel_left,
      map_neg] at hneg
    have hpos_r : φ (δ / 2) ≤ 0 := by exact_mod_cast hpos
    have hneg_r : -φ (δ / 2) ≤ 0 := by exact_mod_cast hneg
    have hφδ : φ (δ / 2) = 0 := le_antisymm hpos_r (neg_nonpos.mp hneg_r)
    have hφ1 : φ 1 = 0 := by
      have hsc : φ ((δ / 2) • (1 : ℝ)) = 0 := by simpa using hφδ
      rw [map_smul, smul_eq_mul] at hsc
      exact (mul_eq_zero.mp hsc).resolve_left (half_pos hδ_pos).ne'
    ext; simpa using hφ1
  · by_cases hsphere : x ∈ Metric.sphere (0 : ℝ) 1
    · right
      have hineq := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ ℝ).flip hφ 0
      have hx1 : literalStepBall x = 1 := literalStepBall_of_mem_sphere hsphere
      have h0 : literalStepBall 0 = 0 :=
        literalStepBall_of_mem_ball (Metric.mem_ball_self zero_lt_one)
      rw [hx1, h0, LinearMap.flip_apply, topDualPairing_apply, zero_sub, map_neg] at hineq
      have hreal : (1 : ℝ) + -φ x ≤ 0 := by exact_mod_cast hineq
      have hnormx : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hsphere
      calc
        (1 : ℝ) ≤ φ x := by linarith
        _ ≤ ‖φ x‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
        _ = ‖φ‖ := by rw [hnormx, mul_one]
    · exfalso
      have hnot_closed : x ∉ Metric.closedBall (0 : ℝ) 1 := by
        rw [← Metric.ball_union_sphere]
        rintro (hb | hs)
        · exact hball hb
        · exact hsphere hs
      exact TauCeti.ne_top_of_mem_subdifferential (topDualPairing ℝ ℝ).flip hφ
        (literalStepBall_of_notMem_closedBall hnot_closed)

/-- The continuous linear functional $\frac{1}{2}\,\mathrm{id}_{\mathbb{R}} \in \mathbb{R}^*$ does
not belong to $\bigcup_{x \in \mathbb{R}} \partial \text{`literalStepBall`}(x)$, witnessing that
$\partial N_1 + 0$ is not surjective onto $\mathbb{R}^*$ when $N_1 = 1$ on $S_1$. -/
theorem half_id_notMem_iUnion_subdifferential_literalStepBall :
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∉
      ⋃ x : ℝ, TauCeti.subdifferential (topDualPairing ℝ ℝ).flip literalStepBall x := by
  rintro ⟨_, ⟨x, rfl⟩, hx⟩
  have hnorm : ‖((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ)‖ = 1 / 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by norm_num)]
  rcases norm_ge_one_or_eq_zero_of_mem_subdifferential_literalStepBall hx with hzero | hge1
  · rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  · rw [hnorm] at hge1; norm_num at hge1

/-- The global subgradient image of `literalStepBall` on the separable uniformly convex Banach
space $\mathbb{R}$ is strictly smaller than `StrongDual ℝ ℝ`. -/
theorem subgradientImage_literalStepBall_ne_univ :
    TauCeti.subgradientImage (topDualPairing ℝ ℝ).flip literalStepBall Set.univ ≠ Set.univ := by
  intro hEq
  have hmem : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
      TauCeti.subgradientImage (topDualPairing ℝ ℝ).flip literalStepBall Set.univ := by
    rw [hEq]; exact Set.mem_univ _
  rw [TauCeti.mem_subgradientImage_iff] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  exact half_id_notMem_iUnion_subdifferential_literalStepBall (Set.mem_iUnion.mpr ⟨x, hx⟩)

end Papers.arxiv_1805_07335

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_1811_01170.HilbertUnitalCone

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dominant Point Characterization of `min c` and Operator Square-Root Continuity (Section 3.4)

Formalization of the dominant-point characterization of the minimal quantization `min c` in
Proposition `\label{pmin11}` (together with the counterexample to the radius-`1` codomain bound and
the sharp radius-`√2` repair) and Remark `\label{remICR}` (norm continuity of operator and matrix
square roots on the positive cone) from Section 3.4 of Anar Dosi's paper *Separable morphisms of
operator Hilbert systems, Pietsch factorizations and entanglement breaking maps*
(`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».IsDominantPointUnitBall`,
  `Papers.«arxiv-1811.01170».IsDominantPoint`: literal radius-`1` dominant-point condition
  (lines 1689–1695) and sharp radius-`√2` dominant-point condition (`‖α(η₀)‖ ≤ √2` with
  `α(0) = I_n`).
* `Papers.«arxiv-1811.01170».pmin11_ball_counterexample`: concrete counterexample on
  `H = EuclideanSpace ℂ (Fin 2)` showing that `ζ = e₀ + e₁ ∈ min c` does not admit a radius-`1`
  factorization `ζ(η₀ + e₀) = α(η₀) b α(η₀)^*`.
* `Papers.«arxiv-1811.01170».remICR_continuousOn_sqrt`, `Papers.«arxiv-1811.01170».remICR_tendsto`,
  `Papers.«arxiv-1811.01170».remICR_interval`, `Papers.«arxiv-1811.01170».remICR`,
  `Papers.«arxiv-1811.01170».continuousOn_matrix_sqrt_posSemidef`: Remark `\label{remICR}`
  (norm continuity of `CFC.sqrt` on positive bounded operators in `H →L[ℂ] H` and on positive
  semidefinite matrices in `Matrix (Fin n) (Fin n) ℂ`).
* `Papers.«arxiv-1811.01170».mem_minQuantization_iff_isDominantPoint`,
  `Papers.«arxiv-1811.01170».pmin11`,
  `Papers.«arxiv-1811.01170».pmin11_ball_counterexample_isDominantPoint`: Proposition
  `\label{pmin11}` (repaired dominant-point characterization of `min c` and full combined
  statement).

## Source correspondence

* `main.tex`, Section 3.4 (lines 1681–1848): dominant point
  definition (lines 1689–1695), Proposition `\label{pmin11}` (lines 1697–1810), and Remark
  `\label{remICR}` (lines 1812–1848).

## Formalization notes

* In `main.tex` (Section 3.4, lines 1689–1695 and Proposition `\label{pmin11}`, lines 1704–1705),
  the dominant-point definition asks for a continuous map
  `α : ball(\overline{H_h^e}) → ball M_n` (operator norm `≤ 1`) with `α(0) = I_n` and
  `ζ(\overline{η₀} + \overline{e}) = α(η₀) b α(η₀)^*`, whereas the proof at line 1759 establishes
  `‖α(η₀)‖ ≤ √2` (and sets `α|_{ker b} = 0`, which equals `I_n` at `0` only when `ker b = {0}`).
  For `H = ℂ²`, `e = e₀`, and `ζ = e₀ + e₁ ∈ c` (`n = 1`), one has `b = 1` and
  `ζ(e₁ + e₀) = 2`, forcing `|α(e₁)| = √2 > 1` (`pmin11_ball_counterexample`). Extending `α` by the
  orthogonal projection onto `ker b` preserves `α(0) = I_n`, norm continuity, and the sharp bound
  `‖α(η₀)‖ ≤ √2` (`IsDominantPoint`, `mem_minQuantization_iff_isDominantPoint`, `pmin11`).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open Filter Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Dominant Point Definitions (Section 3.4, lines 1689–1695) -/

section DominantPointDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]

/-- The zero vector belongs to `closedUnitBallHermPerp e`. -/
theorem zero_mem_closedUnitBallHermPerp (e : H) : (0 : H) ∈ closedUnitBallHermPerp e :=
  mem_closedUnitBallHermPerp_iff.mpr ⟨star_zero H, inner_zero_right e, by simp⟩

/-- Origin of the closed unit ball `ball(H_h^e)`. -/
instance instZeroClosedUnitBallHermPerp (e : H) : Zero (closedUnitBallHermPerp e) :=
  ⟨⟨0, zero_mem_closedUnitBallHermPerp e⟩⟩

@[simp] theorem coe_zero_closedUnitBallHermPerp (e : H) :
    ((0 : closedUnitBallHermPerp e) : H) = 0 := rfl

/-- Negation preserves membership in `closedUnitBallHermPerp e`. -/
theorem neg_mem_closedUnitBallHermPerp {e η₀ : H} (hη₀ : η₀ ∈ closedUnitBallHermPerp e) :
    -η₀ ∈ closedUnitBallHermPerp e := by
  rw [mem_closedUnitBallHermPerp_iff] at hη₀ ⊢
  exact ⟨by rw [star_neg, hη₀.1], by rw [inner_neg_right, hη₀.2.1, neg_zero],
    by rw [norm_neg]; exact hη₀.2.2⟩

/-- Literal dominant-point predicate from `main.tex` (lines 1689–1695) with codomain `ball M_n`
(`Matrix.l2OpNorm (α η₀) ≤ 1`): `b = coeffMatrix ζ e` is positive semidefinite and there exists a
continuous map `α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ` with `α 0 = 1`,
`‖α(η₀)‖ ≤ 1`, and `coeffMatrix ζ (η₀ + e) = α(η₀) * b * α(η₀)ᴴ` for all `η₀`. -/
def IsDominantPointUnitBall (e : H) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) : Prop :=
  (coeffMatrix ζ e).PosSemidef ∧
    ∃ α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ,
      Continuous α ∧
      α 0 = 1 ∧
      (∀ η₀ : closedUnitBallHermPerp e, Matrix.l2OpNorm (α η₀) ≤ 1) ∧
      ∀ η₀ : closedUnitBallHermPerp e,
        coeffMatrix ζ ((η₀ : H) + e) = α η₀ * coeffMatrix ζ e * (α η₀)ᴴ

theorem isDominantPointUnitBall_def (e : H) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    IsDominantPointUnitBall e ζ ↔
      (coeffMatrix ζ e).PosSemidef ∧
        ∃ α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ,
          Continuous α ∧
          α 0 = 1 ∧
          (∀ η₀ : closedUnitBallHermPerp e, Matrix.l2OpNorm (α η₀) ≤ 1) ∧
          ∀ η₀ : closedUnitBallHermPerp e,
            coeffMatrix ζ ((η₀ : H) + e) = α η₀ * coeffMatrix ζ e * (α η₀)ᴴ :=
  Iff.rfl

/-- Repaired dominant-point predicate for Proposition `\label{pmin11}` (lines 1689–1695, 1759):
`b = coeffMatrix ζ e` is positive semidefinite and there exists a continuous map
`α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ` with `α 0 = 1`,
`Matrix.l2OpNorm (α η₀) ≤ √2`, and `coeffMatrix ζ (η₀ + e) = α(η₀) * b * α(η₀)ᴴ` for all `η₀`. -/
def IsDominantPoint (e : H) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) : Prop :=
  (coeffMatrix ζ e).PosSemidef ∧
    ∃ α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ,
      Continuous α ∧
      α 0 = 1 ∧
      (∀ η₀ : closedUnitBallHermPerp e, Matrix.l2OpNorm (α η₀) ≤ Real.sqrt 2) ∧
      ∀ η₀ : closedUnitBallHermPerp e,
        coeffMatrix ζ ((η₀ : H) + e) = α η₀ * coeffMatrix ζ e * (α η₀)ᴴ

theorem isDominantPoint_def (e : H) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    IsDominantPoint e ζ ↔
      (coeffMatrix ζ e).PosSemidef ∧
        ∃ α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ,
          Continuous α ∧
          α 0 = 1 ∧
          (∀ η₀ : closedUnitBallHermPerp e, Matrix.l2OpNorm (α η₀) ≤ Real.sqrt 2) ∧
          ∀ η₀ : closedUnitBallHermPerp e,
            coeffMatrix ζ ((η₀ : H) + e) = α η₀ * coeffMatrix ζ e * (α η₀)ᴴ :=
  Iff.rfl

/-- Every radius-`1` dominant-point factorization is in particular a radius-`√2` dominant-point
factorization. -/
theorem IsDominantPointUnitBall.isDominantPoint {e : H} {n : ℕ} {ζ : Matrix (Fin n) (Fin n) H}
    (h : IsDominantPointUnitBall e ζ) : IsDominantPoint e ζ := by
  obtain ⟨hb, α, hcont, h0, hnorm, heq⟩ := h
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  exact ⟨hb, α, hcont, h0, fun η₀ ↦ (hnorm η₀).trans h1le, heq⟩

end DominantPointDefs

/-! ### 2. Counterexample to the Radius-`1` Dominant Point Bound (`pmin11_ball_counterexample`) -/

section Counterexample

/-- Coordinatewise conjugation on `EuclideanSpace ℂ ι`. -/
scoped instance instStarEuclideanSpace {ι : Type*} : Star (EuclideanSpace ℂ ι) where
  star x := WithLp.toLp 2 (star x.ofLp)

private lemma star_euclideanSpace_apply {ι : Type*} (x : EuclideanSpace ℂ ι) (i : ι) :
    (star x) i = star (x i) := rfl

/-- Coordinatewise conjugation makes `EuclideanSpace ℂ ι` a `StarAddMonoid`. -/
scoped instance instStarAddMonoidEuclideanSpace {ι : Type*} :
    StarAddMonoid (EuclideanSpace ℂ ι) where
  star_involutive x := by ext i; exact star_star (x i)
  star_add x y := by ext i; exact star_add (x i) (y i)

/-- Coordinatewise conjugation makes `EuclideanSpace ℂ ι` a `StarModule ℂ`. -/
scoped instance instStarModuleComplexEuclideanSpace {ι : Type*} :
    StarModule ℂ (EuclideanSpace ℂ ι) where
  star_smul c x := by ext i; exact star_smul c (x i)

/-- `EuclideanSpace ℂ ι` with coordinatewise conjugation is a Hilbert `*`-space. -/
scoped instance instIsHilbertStarSpaceEuclideanSpace {ι : Type*} [Fintype ι] :
    IsHilbertStarSpace (EuclideanSpace ℂ ι) where
  inner_star_star x y := by
    simp only [PiLp.inner_apply, star_euclideanSpace_apply, RCLike.inner_apply,
      starRingEnd_apply, star_sum, star_mul', star_star, mul_comm]

/-- **Counterexample to the radius-`1` dominant point bound in Proposition `\label{pmin11}`**:
On the complete Hilbert `*`-space `H = EuclideanSpace ℂ (Fin 2)` with unit
`e = EuclideanSpace.single 0 1` (`star e = e`, `‖e‖ = 1`), the `1 × 1` Hermitian matrix
`ζ = [e + e₁]` (`e₁ = EuclideanSpace.single 1 1`) belongs to
`minQuantization hilbertPairing e (hilbertCone e) 1`, yet `¬ IsDominantPointUnitBall e ζ` because
`coeffMatrix ζ e = 1` while `coeffMatrix ζ (e₁ + e) = 2 • 1`, forcing `‖α(e₁) 0 0‖ = √2 > 1`. -/
theorem pmin11_ball_counterexample :
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let ζ : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin 2)) :=
      Matrix.of fun _ _ ↦ e + EuclideanSpace.single 1 1
    star e = e ∧
      ‖e‖ = 1 ∧
      ζᴴ = ζ ∧
      ζ ∈ minQuantization hilbertPairing e (hilbertCone e) 1 ∧
      ¬ IsDominantPointUnitBall e ζ := by
  let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let ζ : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin 2)) := Matrix.of fun _ _ ↦ e + f
  have he_star : star e = e := by
    ext i; fin_cases i <;> simp [e, star_euclideanSpace_apply]
  have hf_star : star f = f := by
    ext i; fin_cases i <;> simp [f, star_euclideanSpace_apply]
  have he_norm : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have hf_norm : ‖f‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have hef_orth : ⟪e, f⟫_ℂ = 0 :=
    EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)
  have hfe_orth : ⟪f, e⟫_ℂ = 0 :=
    EuclideanSpace.orthonormal_single.2 (by decide : (1 : Fin 2) ≠ 0)
  have hζ_herm : ζᴴ = ζ := by
    ext i j; fin_cases i; fin_cases j
    simp [ζ, Matrix.conjTranspose_apply, star_add, he_star, hf_star]
  have hef_cone : e + f ∈ hilbertCone e := by
    have hmem := add_smul_unit_mem_hilbertCone he_star he_norm
      (mem_hilbertHermPerp_iff.mpr ⟨hf_star, hef_orth⟩) (r := 1) hf_norm.le
    simpa [add_comm] using hmem
  have hζ_min : ζ ∈ minQuantization hilbertPairing e (hilbertCone e) 1 := by
    rw [pmin11_quadratic he_star he_norm]
    refine ⟨hζ_herm, fun a ↦ ?_⟩
    have hop : (Matrix.opBimodule aᴴ ζ a) 0 0 = (‖a 0 0‖ ^ 2 : ℝ) • (e + f) := by
      simp only [ζ, Matrix.opBimodule_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.conjTranspose_apply, Matrix.of_apply, ← Complex.coe_smul]
      congr 1
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hop]
    exact (isUnitalCone_hilbertCone he_star he_norm).smul_mem (sq_nonneg _) hef_cone
  refine ⟨he_star, he_norm, hζ_herm, hζ_min, ?_⟩
  rintro ⟨_, α, _, _, hα_norm, hα_eq⟩
  let η₀ : closedUnitBallHermPerp e :=
    ⟨f, mem_closedUnitBallHermPerp_iff.mpr ⟨hf_star, hef_orth, hf_norm.le⟩⟩
  have hb00 : coeffMatrix ζ e 0 0 = 1 := by
    simp only [ζ, coeffMatrix_apply, Matrix.of_apply, inner_add_right, hef_orth, add_zero,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; norm_num
  have hfe00 : coeffMatrix ζ ((η₀ : EuclideanSpace ℂ (Fin 2)) + e) 0 0 = 2 := by
    change ⟪f + e, e + f⟫_ℂ = 2
    rw [inner_add_left, inner_add_right, inner_add_right, hef_orth, hfe_orth,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm, hf_norm]
    norm_num
  have hmat : coeffMatrix ζ ((η₀ : EuclideanSpace ℂ (Fin 2)) + e) 0 0 =
      (α η₀ * coeffMatrix ζ e * (α η₀)ᴴ) 0 0 :=
    congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) (hα_eq η₀)
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.conjTranspose_apply] at hmat
  rw [hfe00, hb00, mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmat
  have hsq2 : ‖α η₀ 0 0‖ ^ 2 = 2 := by exact_mod_cast hmat.symm
  have hle1 : ‖α η₀ 0 0‖ ≤ 1 :=
    (Matrix.norm_entry_le_l2OpNorm (α η₀) 0 0).trans (hα_norm η₀)
  have hsq_le1 : ‖α η₀ 0 0‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (α η₀ 0 0)]
  linarith

end Counterexample

/-! ### 3. Remark `remICR`: Continuity of Operator and Matrix Square Roots (lines 1812–1848) -/

section RemarkICR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Remark `\label{remICR}` (continuous functional calculus form, lines 1846–1848)**:
`CFC.sqrt` is norm-continuous on the cone `{a : H →L[ℂ] H | 0 ≤ a}` of positive bounded operators
on a complex Hilbert space `H`. -/
theorem remICR_continuousOn_sqrt :
    ContinuousOn (CFC.sqrt : (H →L[ℂ] H) → (H →L[ℂ] H)) {a | 0 ≤ a} :=
  CFC.continuousOn_sqrt

/-- **Remark `\label{remICR}` (general `r = 0` net/filter form, lines 1815–1817, 1846–1848)**:
if `(a_γ)_γ` is a filter-indexed family of positive operators in `H →L[ℂ] H` converging in operator
norm to `a`, then `(a_γ)^{1/2}` converges in operator norm to `a^{1/2}` (and `0 ≤ a` when the filter
is nontrivial). -/
theorem remICR_tendsto {ι : Type*} {l : Filter ι} {a_γ : ι → H →L[ℂ] H} {a : H →L[ℂ] H}
    (hpos : ∀ᶠ γ in l, 0 ≤ a_γ γ) (htend : Tendsto a_γ l (𝓝 a)) :
    Tendsto (fun γ ↦ CFC.sqrt (a_γ γ)) l (𝓝 (CFC.sqrt a)) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  · have ha : 0 ≤ a := CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend hpos
    exact (remICR_continuousOn_sqrt.continuousWithinAt ha).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htend, hpos⟩)

/-- **Remark `\label{remICR}` (strictly positive interval `[r, s]` form, lines 1813–1817)**:
if `r • 1 ≤ a_γ ≤ s • 1` eventually along `l` for some `r, s > 0` and `a_γ → a` in `H →L[ℂ] H`,
then `(a_γ)^{1/2} → a^{1/2}` in `H →L[ℂ] H`. -/
theorem remICR_interval {ι : Type*} {l : Filter ι} {a_γ : ι → H →L[ℂ] H} {a : H →L[ℂ] H}
    (hbd : ∃ r > 0, ∃ s > 0,
      ∀ᶠ γ in l, r • (1 : H →L[ℂ] H) ≤ a_γ γ ∧ a_γ γ ≤ s • (1 : H →L[ℂ] H))
    (htend : Tendsto a_γ l (𝓝 a)) :
    Tendsto (fun γ ↦ CFC.sqrt (a_γ γ)) l (𝓝 (CFC.sqrt a)) := by
  obtain ⟨r, hr, _, _, h⟩ := hbd
  refine remICR_tendsto (h.mono fun γ hγ ↦ ?_) htend
  exact (smul_nonneg hr.le (zero_le_one' (H →L[ℂ] H))).trans hγ.1

/-- **Remark `\label{remICR}`** (combined statement, lines 1812–1848): norm continuity of `CFC.sqrt`
on positive operators in `H →L[ℂ] H`, together with net/filter convergence both on `[r, s]`
(`r, s > 0`) and on the full positive cone (`r = 0`). -/
theorem remICR :
    ContinuousOn (CFC.sqrt : (H →L[ℂ] H) → (H →L[ℂ] H)) {a | 0 ≤ a} ∧
    (∀ {ι : Type*} {l : Filter ι} {a_γ : ι → H →L[ℂ] H} {a : H →L[ℂ] H},
      (∃ r > 0, ∃ s > 0,
        ∀ᶠ γ in l, r • (1 : H →L[ℂ] H) ≤ a_γ γ ∧ a_γ γ ≤ s • (1 : H →L[ℂ] H)) →
      Tendsto a_γ l (𝓝 a) →
      Tendsto (fun γ ↦ CFC.sqrt (a_γ γ)) l (𝓝 (CFC.sqrt a))) ∧
    ∀ {ι : Type*} {l : Filter ι} {a_γ : ι → H →L[ℂ] H} {a : H →L[ℂ] H},
      (∀ᶠ γ in l, 0 ≤ a_γ γ) →
      Tendsto a_γ l (𝓝 a) →
      Tendsto (fun γ ↦ CFC.sqrt (a_γ γ)) l (𝓝 (CFC.sqrt a)) :=
  ⟨remICR_continuousOn_sqrt,
   fun hbd htend ↦ remICR_interval hbd htend,
   fun hpos htend ↦ remICR_tendsto hpos htend⟩

/-- Matrix version of **Remark `\label{remICR}`**: `CFC.sqrt` is continuous on the cone of positive
semidefinite matrices `{A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef}`. -/
theorem continuousOn_matrix_sqrt_posSemidef (n : ℕ) :
    ContinuousOn (CFC.sqrt : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      {A | A.PosSemidef} := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hset : {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} = {A | 0 ≤ A} := by
    ext A; simp [Matrix.nonneg_iff_posSemidef]
  rw [hset]
  exact CFC.continuousOn_sqrt

end RemarkICR

/-! ### 4. Proposition `pmin11`: Dominant-Point Characterization of `min c` (lines 1697–1810) -/

section PropPmin11

private lemma conj_diagonal_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (d₁ d₂ : Fin n → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma conj_diagonal_hermitian {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
  have hst : (star fun i ↦ (d i : ℂ)) = fun i ↦ (d i : ℂ) := by funext i; simp
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.diagonal_conjTranspose, hst]

private lemma conj_diagonal_posSemidef {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ).PosSemidef := by
  have hD : (Matrix.diagonal (fun i : Fin n ↦ (d i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨hd i, rfl⟩
  simpa [Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U

/-- Moore–Penrose square-root factorization for matrix domination `0 ≤ A ≤ 2 • b`:
given `b.PosSemidef`, there exist Hermitian matrices `bHalfPinv` and `projKer` (depending only on
`b`) such that `CFC.sqrt b * bHalfPinv + projKer = 1`, and for every `A` with `A.PosSemidef` and
`((2 : ℝ) • b - A).PosSemidef`, setting `M = CFC.sqrt A * bHalfPinv + projKer` gives
`M * b * Mᴴ = A` and `Matrix.l2OpNorm M ≤ √2`. -/
private lemma exists_dominant_factor_matrices {n : ℕ} {b : Matrix (Fin n) (Fin n) ℂ}
    (hb : b.PosSemidef) :
    ∃ bHalfPinv projKer : Matrix (Fin n) (Fin n) ℂ,
      CFC.sqrt b * bHalfPinv + projKer = 1 ∧
      ∀ {A : Matrix (Fin n) (Fin n) ℂ},
        A.PosSemidef → ((2 : ℝ) • b - A).PosSemidef →
          (CFC.sqrt A * bHalfPinv + projKer) * b * (CFC.sqrt A * bHalfPinv + projKer)ᴴ = A ∧
          Matrix.l2OpNorm (CFC.sqrt A * bHalfPinv + projKer) ≤ Real.sqrt 2 := by
  let hH := hb.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let ev : Fin n → ℝ := hH.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hb.eigenvalues_nonneg
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hb_spec : b = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  let dHalf : Fin n → ℝ := fun i ↦ Real.sqrt (ev i)
  let dHalfInv : Fin n → ℝ := fun i ↦ if 0 < ev i then (Real.sqrt (ev i))⁻¹ else 0
  let dRange : Fin n → ℝ := fun i ↦ if 0 < ev i then 1 else 0
  let dKer : Fin n → ℝ := fun i ↦ if 0 < ev i then 0 else 1
  let bHalf : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun i ↦ (dHalf i : ℂ)) * Uᴴ
  let bHalfPinv : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun i ↦ (dHalfInv i : ℂ)) * Uᴴ
  let projRange : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun i ↦ (dRange i : ℂ)) * Uᴴ
  let projKer : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun i ↦ (dKer i : ℂ)) * Uᴴ
  have hbHalf_psd : bHalf.PosSemidef :=
    conj_diagonal_posSemidef U fun i ↦ Real.sqrt_nonneg (ev i)
  have hbHalf_sq : bHalf * bHalf = b := by
    rw [conj_diagonal_mul hU'U, hb_spec]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [dHalf, ← Complex.ofReal_mul, Real.mul_self_sqrt (hev i)]
    · simp [hij]
  have hsqrt_b : CFC.sqrt b = bHalf :=
    (CFC.sqrt_eq_iff b bHalf hb.nonneg hbHalf_psd.nonneg).mpr hbHalf_sq
  have hbHalf_mul_pinv : bHalf * bHalfPinv = projRange := by
    rw [conj_diagonal_mul hU'U]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij
      by_cases hp : 0 < ev i
      · have hs : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
        simp [dHalf, dHalfInv, dRange, hp, ← Complex.ofReal_mul, mul_inv_cancel₀ hs]
      · simp [dHalf, dHalfInv, dRange, hp]
    · simp [hij]
  have hpinv_b_pinv : bHalfPinv * b * bHalfPinv = projRange := by
    conv_lhs => rw [hb_spec, conj_diagonal_mul hU'U, conj_diagonal_mul hU'U]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij
      by_cases hp : 0 < ev i
      · have hs : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
        simp only [Matrix.diagonal_apply_eq, dHalfInv, dRange, hp, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
            = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) *
                (Real.sqrt (ev i))⁻¹ := by rw [Real.mul_self_sqrt (hev i)]
          _ = 1 := by field_simp [hs]
      · simp [dHalfInv, dRange, hp]
    · simp [hij]
  have hker_b : projKer * b = 0 := by
    rw [hb_spec, conj_diagonal_mul hU'U]
    have hdiag0 : (Matrix.diagonal fun i ↦ (dKer i : ℂ) * (ev i : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij
        by_cases hp : 0 < ev i
        · simp [dKer, hp]
        · have hev0 : ev i = 0 := le_antisymm (not_lt.mp hp) (hev i)
          simp [dKer, hev0]
      · simp [hij]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hb_ker : b * projKer = 0 := by
    have h := congrArg Matrix.conjTranspose hker_b
    rwa [Matrix.conjTranspose_mul, hb.isHermitian.eq, conj_diagonal_hermitian U dKer,
      Matrix.conjTranspose_zero] at h
  have hker_sq : projKer * projKer = projKer := by
    rw [conj_diagonal_mul hU'U]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; by_cases hp : 0 < ev i <;> simp [dKer, hp]
    · simp [hij]
  have hrange_add_ker : projRange + projKer = 1 := by
    have hsum : Matrix.diagonal (fun i ↦ (dRange i : ℂ)) +
        Matrix.diagonal (fun i ↦ (dKer i : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hp : 0 < ev i <;> simp [dRange, dKer, hp]
      · simp [hij, Matrix.one_apply_ne]
    calc projRange + projKer
        = U * (Matrix.diagonal (fun i ↦ (dRange i : ℂ)) +
            Matrix.diagonal (fun i ↦ (dKer i : ℂ))) * Uᴴ := by
            dsimp only [projRange, projKer]
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = 1 := by rw [hsum, Matrix.mul_one, hUU']
  have hpinv_herm : bHalfPinvᴴ = bHalfPinv := conj_diagonal_hermitian U dHalfInv
  have hker_herm : projKerᴴ = projKer := conj_diagonal_hermitian U dKer
  have hker_psd : projKer.PosSemidef :=
    conj_diagonal_posSemidef U fun i ↦ by by_cases hp : 0 < ev i <;> simp [dKer, hp]
  refine ⟨bHalfPinv, projKer, by rw [hsqrt_b, hbHalf_mul_pinv, hrange_add_ker], ?_⟩
  intro A hA hAb
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hker_A_ker : projKer * A * projKer = 0 := by
    have hge0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ projKer * A * projKer := by
      rw [Matrix.nonneg_iff_posSemidef]
      simpa [hker_herm] using hA.mul_mul_conjTranspose_same projKer
    have hle0 : projKer * A * projKer ≤ 0 := by
      rw [Matrix.le_iff, zero_sub]
      have h1 := hAb.mul_mul_conjTranspose_same projKer
      rw [hker_herm, Matrix.mul_sub, Matrix.sub_mul] at h1
      have h2b0 : projKer * ((2 : ℝ) • b) * projKer = 0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hker_b, Matrix.zero_mul, smul_zero]
      rwa [h2b0, zero_sub] at h1
    exact le_antisymm hle0 hge0
  have hS_ker : S * projKer = 0 := by
    have hcs : (S * projKer)ᴴ * (S * projKer) = 0 := by
      calc (S * projKer)ᴴ * (S * projKer)
          = projKer * (S * S) * projKer := by
              rw [Matrix.conjTranspose_mul, hker_herm, hS_herm]; simp [Matrix.mul_assoc]
        _ = projKer * A * projKer := by rw [hSS]
        _ = 0 := hker_A_ker
    open scoped Matrix.Norms.L2Operator in
    have h0 : ‖(S * projKer)ᴴ * (S * projKer)‖ = 0 := by rw [hcs, norm_zero]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, mul_self_eq_zero] at h0
    exact norm_eq_zero.mp h0
  have hker_S : projKer * S = 0 := by
    have h := congrArg Matrix.conjTranspose hS_ker
    rwa [Matrix.conjTranspose_mul, hker_herm, hS_herm, Matrix.conjTranspose_zero] at h
  have hS_range : S * projRange = S := by
    have hr : projRange = 1 - projKer := eq_sub_of_add_eq hrange_add_ker
    rw [hr, Matrix.mul_sub, Matrix.mul_one, hS_ker, sub_zero]
  let M := S * bHalfPinv + projKer
  have hM_herm_exp : Mᴴ = bHalfPinv * S + projKer := by
    simp [M, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hpinv_herm, hS_herm, hker_herm]
  constructor
  · calc M * b * Mᴴ
        = (S * bHalfPinv * b + projKer * b) * (bHalfPinv * S + projKer) := by
            rw [hM_herm_exp]; simp [M, Matrix.add_mul]
      _ = (S * bHalfPinv * b) * (bHalfPinv * S + projKer) := by rw [hker_b, add_zero]
      _ = S * (bHalfPinv * b * bHalfPinv) * S + S * bHalfPinv * (b * projKer) := by
            simp [Matrix.mul_add, Matrix.mul_assoc]
      _ = S * projRange * S := by rw [hpinv_b_pinv, hb_ker, Matrix.mul_zero, add_zero]
      _ = A := by rw [hS_range, hSS]
  · have hM_gram : Mᴴ * M = bHalfPinv * A * bHalfPinv + projKer := by
      calc Mᴴ * M
          = (bHalfPinv * S + projKer) * (S * bHalfPinv + projKer) := by rw [hM_herm_exp]
        _ = bHalfPinv * (S * S) * bHalfPinv + bHalfPinv * (S * projKer) +
              (projKer * S) * bHalfPinv + projKer * projKer := by
              simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = bHalfPinv * A * bHalfPinv + projKer := by
              rw [hSS, hS_ker, hker_S, hker_sq, Matrix.mul_zero, Matrix.zero_mul, add_zero,
                add_zero]
    have hle_2range : bHalfPinv * A * bHalfPinv ≤ (2 : ℝ) • projRange := by
      rw [Matrix.le_iff]
      have h1 := hAb.mul_mul_conjTranspose_same bHalfPinv
      rwa [hpinv_herm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hpinv_b_pinv] at h1
    have hker_le_2ker : projKer ≤ (2 : ℝ) • projKer := by
      rw [Matrix.le_iff, show (2 : ℝ) • projKer - projKer = projKer by
        ext i j; simp [two_smul]]
      exact hker_psd
    have hgram_le_two : Mᴴ * M ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) 2 := by
      rw [hM_gram, Algebra.algebraMap_eq_smul_one, ← hrange_add_ker, smul_add]
      exact add_le_add hle_2range hker_le_2ker
    have hsq_le : Matrix.l2OpNorm M ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two, sq]
      open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.l2OpNormedAlgebraReal
      have hgram_nonneg : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ Mᴴ * M :=
        (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
      have hnorm_le : ‖Mᴴ * M‖ ≤ 2 :=
        (CStarAlgebra.norm_le_iff_le_algebraMap (Mᴴ * M) zero_le_two hgram_nonneg).mpr
          hgram_le_two
      rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hnorm_le
      exact hnorm_le
    exact (sq_le_sq₀ (Matrix.l2OpNorm_nonneg M) (Real.sqrt_nonneg 2)).mp hsq_le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

/-- Order bounds `0 ≤ coeffMatrix ζ e` and `0 ≤ coeffMatrix ζ (η₀ + e) ≤ 2 • coeffMatrix ζ e`
for `ζ ∈ minQuantization hilbertPairing e (hilbertCone e) n` and `η₀ ∈ closedUnitBallHermPerp e`
(lines 1726–1747). -/
theorem coeffMatrix_bounds_of_mem_minQuantization {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {n : ℕ} {ζ : Matrix (Fin n) (Fin n) H}
    (hζ : ζ ∈ minQuantization hilbertPairing e (hilbertCone e) n)
    {η₀ : H} (hη₀ : η₀ ∈ closedUnitBallHermPerp e) :
    (coeffMatrix ζ e).PosSemidef ∧
      (coeffMatrix ζ (η₀ + e)).PosSemidef ∧
      ((2 : ℝ) • coeffMatrix ζ e - coeffMatrix ζ (η₀ + e)).PosSemidef := by
  rw [mem_minQuantization_iff] at hζ
  have hpsd_of_mem : ∀ u ∈ closedUnitBallHermPerp e, (coeffMatrix ζ (u + e)).PosSemidef :=
    fun u hu ↦ by
      have hw : toConj (u + e) ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
        rw [hilbertCone_pairedStateSpace_eq he_star he_norm]
        exact ⟨u, hu, rfl⟩
      have hp := hζ.2 (toConj (u + e)) hw
      have heq : (Matrix.of fun i j : Fin n ↦ hilbertPairing (ζ i j) (toConj (u + e))) =
          coeffMatrix ζ (u + e) := by
        ext i j; simp [hilbertPairing_apply, coeffMatrix_apply]
      rwa [heq] at hp
  have hb : (coeffMatrix ζ e).PosSemidef := by
    simpa using hpsd_of_mem 0 (zero_mem_closedUnitBallHermPerp e)
  have hpos : (coeffMatrix ζ (η₀ + e)).PosSemidef := hpsd_of_mem η₀ hη₀
  have hneg : (coeffMatrix ζ (-η₀ + e)).PosSemidef :=
    hpsd_of_mem (-η₀) (neg_mem_closedUnitBallHermPerp hη₀)
  have hdiff : (2 : ℝ) • coeffMatrix ζ e - coeffMatrix ζ (η₀ + e) = coeffMatrix ζ (-η₀ + e) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, coeffMatrix_apply, inner_add_left,
      inner_neg_left, two_smul]
    ring
  exact ⟨hb, hpos, hdiff ▸ hneg⟩

/-- Second part of **Proposition `\label{pmin11}`** (repaired dominant-point characterization,
lines 1704–1810): for `ζ ∈ M_n(H)_h`, `ζ ∈ min c` if and only if `\overline{e}` is a dominant point
for `ζ` (with the sharp norm bound `‖α(η₀)‖ ≤ √2`). -/
theorem mem_minQuantization_iff_isDominantPoint {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {n : ℕ} {ζ : Matrix (Fin n) (Fin n) H} (hζ : ζᴴ = ζ) :
    ζ ∈ minQuantization hilbertPairing e (hilbertCone e) n ↔ IsDominantPoint e ζ := by
  constructor
  · intro hmin
    have hb : (coeffMatrix ζ e).PosSemidef :=
      (coeffMatrix_bounds_of_mem_minQuantization he_star he_norm hmin
        (zero_mem_closedUnitBallHermPerp e)).1
    obtain ⟨bHalfPinv, projKer, h0_eq, hfac⟩ := exists_dominant_factor_matrices hb
    let f : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ :=
      fun η₀ ↦ coeffMatrix ζ ((η₀ : H) + e)
    have hf_cont : Continuous f :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_subtype_val.add continuous_const).inner continuous_const
    have hf_psd : ∀ η₀ : closedUnitBallHermPerp e, (f η₀).PosSemidef := fun η₀ ↦
      (coeffMatrix_bounds_of_mem_minQuantization he_star he_norm hmin η₀.2).2.1
    have hf_ub : ∀ η₀ : closedUnitBallHermPerp e,
        ((2 : ℝ) • coeffMatrix ζ e - f η₀).PosSemidef := fun η₀ ↦
      (coeffMatrix_bounds_of_mem_minQuantization he_star he_norm hmin η₀.2).2.2
    let α : closedUnitBallHermPerp e → Matrix (Fin n) (Fin n) ℂ :=
      fun η₀ ↦ CFC.sqrt (f η₀) * bHalfPinv + projKer
    have hsqrt_cont : Continuous (fun η₀ : closedUnitBallHermPerp e ↦ CFC.sqrt (f η₀)) :=
      (continuousOn_matrix_sqrt_posSemidef n).comp_continuous hf_cont hf_psd
    have hα_cont : Continuous α :=
      (hsqrt_cont.mul continuous_const).add continuous_const
    have hα0 : α 0 = 1 := by
      change CFC.sqrt (coeffMatrix ζ ((0 : H) + e)) * bHalfPinv + projKer = 1
      simpa using h0_eq
    refine ⟨hb, α, hα_cont, hα0, fun η₀ ↦ (hfac (hf_psd η₀) (hf_ub η₀)).2,
      fun η₀ ↦ ((hfac (hf_psd η₀) (hf_ub η₀)).1).symm⟩
  · rintro ⟨hb, α, _, _, _, hα_eq⟩
    rw [mem_minQuantization_iff]
    refine ⟨hζ, fun w hw ↦ ?_⟩
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw
    obtain ⟨η₀, hη₀, rfl⟩ := hw
    have heq : (Matrix.of fun i j : Fin n ↦ hilbertPairing (ζ i j) (toConj (η₀ + e))) =
        coeffMatrix ζ ((⟨η₀, hη₀⟩ : closedUnitBallHermPerp e) + e) := by
      ext i j; simp [hilbertPairing_apply, coeffMatrix_apply]
    rw [heq, hα_eq ⟨η₀, hη₀⟩]
    simpa [Matrix.conjTranspose_conjTranspose] using hb.mul_mul_conjTranspose_same (α ⟨η₀, hη₀⟩)

/-- **Proposition `\label{pmin11}`** (full combined statement, lines 1697–1706):
for every `n`, `(min c) ∩ M_n(H)_h = {ζ ∈ M_n(H)_h | ∀ a ∈ M_{n,1}, ‖a^* ζ a‖ ≤ √2 (a^* ζ a, e)}`,
and for `ζ ∈ M_n(H)_h`, `ζ ∈ min c` iff `\overline{e}` is a dominant point for `ζ`. -/
theorem pmin11 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) (n : ℕ) :
    minQuantization hilbertPairing e (hilbertCone e) n =
      {ζ : Matrix (Fin n) (Fin n) H | ζᴴ = ζ ∧
        ∀ a : Matrix (Fin n) (Fin 1) ℂ,
          ‖(Matrix.opBimodule aᴴ ζ a) 0 0‖ ≤
            Real.sqrt 2 * (⟪e, (Matrix.opBimodule aᴴ ζ a) 0 0⟫_ℂ).re} ∧
    ∀ ζ : Matrix (Fin n) (Fin n) H, ζᴴ = ζ →
      (ζ ∈ minQuantization hilbertPairing e (hilbertCone e) n ↔ IsDominantPoint e ζ) := by
  refine ⟨?_, fun _ hζ ↦ mem_minQuantization_iff_isDominantPoint he_star he_norm hζ⟩
  ext ζ
  rw [pmin11_quadratic he_star he_norm, Set.mem_ofPred_eq]
  refine and_congr_right fun hζ ↦ forall_congr' fun a ↦ ?_
  rw [mem_hilbertCone_iff]
  have hherm_a : star ((Matrix.opBimodule aᴴ ζ a) 0 0) = (Matrix.opBimodule aᴴ ζ a) 0 0 := by
    have h := opBimodule_conjTranspose_isHermitian a hζ
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) H ↦ M 0 0) h
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hherm_a, h⟩⟩

/-- Sharpness of the radius-`√2` bound: the counterexample `ζ = [e + e₁]` on
`EuclideanSpace ℂ (Fin 2)` satisfies the repaired `IsDominantPoint e ζ` while failing
`IsDominantPointUnitBall e ζ`. -/
theorem pmin11_ball_counterexample_isDominantPoint :
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let ζ : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin 2)) :=
      Matrix.of fun _ _ ↦ e + EuclideanSpace.single 1 1
    IsDominantPoint e ζ ∧ ¬ IsDominantPointUnitBall e ζ := by
  obtain ⟨he_star, he_norm, hζ_herm, hζ_min, hnot_ball⟩ := pmin11_ball_counterexample
  exact ⟨(mem_minQuantization_iff_isDominantPoint he_star he_norm hζ_herm).mp hζ_min, hnot_ball⟩

end PropPmin11

end

end Papers.arxiv_1811_01170

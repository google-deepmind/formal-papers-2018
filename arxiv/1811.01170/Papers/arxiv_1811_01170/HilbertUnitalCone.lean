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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1811_01170.MatrixHilbertNorm
public import Papers.arxiv_1811_01170.UnitalQuantumCones

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The Unital Cone `c` in a Unital Hilbert `*`-Space and `min`/`max` Duality (Section 3.3–3.4)

Formalization of Section 3.3 (`\label{lHSc11}`, `\label{remDPC}`, `\label{propOKE21}`, `\eqref{X0}`,
`\label{cormincbar}`, `\label{corabsIn}`), the quadratic-form characterization of `min c`
(first half of `\label{pmin11}`), and the `min`/`max` polar duality theorem (`\label{tmax32}`)
from Anar Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».hilbertCone`, `hilbertPerp`, `hilbertHermPerp`,
  `closedUnitBallHermPerp`, `mem_hilbertCone_iff_projPerp`: the closed unital cone
  `\mathfrak{c} = \{ζ ∈ H_h : ‖ζ‖ ≤ √2 (ζ, e)\}` and orthogonal-complement decomposition.
* `Papers.«arxiv-1811.01170».lHSc11`, `hilbertCone_pairedStateSpace_eq`,
  `hilbertCone_coneStateSpace_eq_paired`, `remDPC`: Lemma `\label{lHSc11}` and Remark
  `\label{remDPC}`.
* `Papers.«arxiv-1811.01170».propOKE21`, `orderNorm_hilbertCone_eq_norm_of_hermPerp`:
  Proposition `\label{propOKE21}`, equation `\eqref{X0}`, and norm equivalence
  `5⁻¹ ‖ζ‖ ≤ ‖ζ‖_e ≤ 2 ‖ζ‖`.
* `Papers.«arxiv-1811.01170».cormincbar`, `mem_maxQuantization_of_sum_abs_coeffMatrix_le`:
  Corollary `\label{cormincbar}` (cone generation, dual `min`/`max` identities, and sufficient
  spectral condition for membership in `max c`).
* `Papers.«arxiv-1811.01170».absConvexHull`, `scalarPolar`, `corabsIn_herm`, `corabsIn`:
  Corollary `\label{corabsIn}`.
* `Papers.«arxiv-1811.01170».pmin11_quadratic`, `tmax32`: quadratic-form characterization of
  `min c` (first part of Proposition `\label{pmin11}`) and Theorem `\label{tmax32}`.

## Source correspondence

* `main.tex`, Section 3.3 (lines 1261–1680) and Section 3.4
  (lines 1697–1720, 1853–1872): `\label{lHSc11}`, `\label{remDPC}`, `\label{propOKE21}`,
  `\label{X0}`, `\label{cormincbar}`, `\label{corabsIn}`, `\label{pmin11}`, `\label{tmax32}`.

## Formalization Notes

None in the results proved in this module; see `HilbertDominantPoint.lean` for the dominant-point
radius correction in Proposition `\label{pmin11}`.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. The Unital Cone `c` and Orthogonal Decomposition -/

section HilbertConeDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex orthogonal complement `H^e = {e}ᗮ = {ζ ∈ H | ⟪e, ζ⟫_ℂ = 0}`. -/
def hilbertPerp (e : H) : Submodule ℂ H :=
  (Submodule.span ℂ ({e} : Set H))ᗮ

/-- Closed unit ball `ball(H^e)` of the complex orthogonal complement `H^e`. -/
def closedUnitBallPerp (e : H) : Set H :=
  {ζ : H | ⟪e, ζ⟫_ℂ = 0 ∧ ‖ζ‖ ≤ 1}

@[simp] theorem mem_hilbertPerp_iff {e ζ : H} :
    ζ ∈ hilbertPerp e ↔ ⟪e, ζ⟫_ℂ = 0 := by
  rw [hilbertPerp, Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact ⟨fun h ↦ by rw [← inner_conj_symm, h, map_zero],
    fun h ↦ by rw [← inner_conj_symm, h, map_zero]⟩

theorem inner_projPerp_eq_zero {e : H} (he_norm : ‖e‖ = 1) (ζ : H) : ⟪e, projPerp e ζ⟫_ℂ = 0 := by
  simp [projPerp_apply, inner_sub_right, inner_smul_right, he_norm]

theorem norm_sq_eq_projPerp_sq_add_inner_sq {e : H} (he_norm : ‖e‖ = 1) (ζ : H) :
    ‖ζ‖ ^ 2 = ‖projPerp e ζ‖ ^ 2 + ‖⟪e, ζ⟫_ℂ‖ ^ 2 := by
  have hsplit : ζ = projPerp e ζ + ⟪e, ζ⟫_ℂ • e := by simp [projPerp_apply]
  have horth : ⟪projPerp e ζ, ⟪e, ζ⟫_ℂ • e⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm (projPerp e ζ) e, inner_projPerp_eq_zero he_norm ζ,
      map_zero, mul_zero]
  conv_lhs => rw [hsplit]
  rw [@norm_add_sq ℂ, RCLike.re_to_complex, horth, Complex.zero_re, mul_zero, add_zero,
    norm_smul, he_norm, mul_one]

section WithStar

variable [StarAddMonoid H]

/-- The unital cone `\mathfrak{c} = {ζ ∈ H_h | ‖ζ‖ ≤ √2 * (ζ, e)}` of a unital Hilbert `*`-space
`(H, e)`. Under Mathlib's inner product convention, Dosi's `(ζ, e)` is `⟪e, ζ⟫_ℂ` (which is real
for Hermitian `ζ, e`). -/
def hilbertCone (e : H) : Set H :=
  {ζ : H | star ζ = ζ ∧ ‖ζ‖ ≤ Real.sqrt 2 * (⟪e, ζ⟫_ℂ).re}

/-- Closed unit ball `ball(H_h^e)` of the real Hermitian orthogonal complement `H_h^e`. -/
def closedUnitBallHermPerp (e : H) : Set H :=
  {ζ : H | star ζ = ζ ∧ ⟪e, ζ⟫_ℂ = 0 ∧ ‖ζ‖ ≤ 1}

@[simp] theorem mem_hilbertCone_iff {e ζ : H} :
    ζ ∈ hilbertCone e ↔ star ζ = ζ ∧ ‖ζ‖ ≤ Real.sqrt 2 * (⟪e, ζ⟫_ℂ).re := Iff.rfl

@[simp] theorem mem_closedUnitBallHermPerp_iff {e ζ : H} :
    ζ ∈ closedUnitBallHermPerp e ↔ star ζ = ζ ∧ ⟪e, ζ⟫_ℂ = 0 ∧ ‖ζ‖ ≤ 1 := Iff.rfl

theorem isSeparatedCone_hilbertCone {e : H} : IsSeparatedCone (hilbertCone e) := by
  refine ⟨⟨star_zero H, by simp⟩, fun ζ hζ hneg ↦ ?_⟩
  have h1 : ‖ζ‖ ≤ Real.sqrt 2 * (⟪e, ζ⟫_ℂ).re := hζ.2
  have h2 : ‖-ζ‖ ≤ Real.sqrt 2 * (⟪e, -ζ⟫_ℂ).re := hneg.2
  rw [norm_neg, inner_neg_right, Complex.neg_re] at h2
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg ζ))

variable [StarModule ℂ H]

/-- Real Hermitian orthogonal complement `H_h^e = H_h ∩ H^e`. -/
def hilbertHermPerp (e : H) : Submodule ℝ H where
  carrier := {ζ : H | star ζ = ζ ∧ ⟪e, ζ⟫_ℂ = 0}
  zero_mem' := ⟨star_zero H, inner_zero_right e⟩
  add_mem' {x y} hx hy :=
    ⟨by rw [star_add, hx.1, hy.1], by rw [inner_add_right, hx.2, hy.2, add_zero]⟩
  smul_mem' r {x} hx := ⟨by rw [star_smul, star_trivial, hx.1], by
    rw [← Complex.coe_smul, inner_smul_right, hx.2, mul_zero]⟩

@[simp] theorem mem_hilbertHermPerp_iff {e ζ : H} :
    ζ ∈ hilbertHermPerp e ↔ star ζ = ζ ∧ ⟪e, ζ⟫_ℂ = 0 := Iff.rfl

section OrthDecomp

variable [IsHilbertStarSpace H] {e : H}

omit [StarModule ℂ H] [IsHilbertStarSpace H] in
theorem mem_hilbertCone_toConj_iff {w : ConjHilbert H} :
    w ∈ hilbertCone (toConj e) ↔ w.ofConj ∈ hilbertCone e := by
  simp only [mem_hilbertCone_iff, inner_conjHilbert, ofConj_toConj, norm_ofConj]
  have hre : (⟪w.ofConj, e⟫_ℂ).re = (⟪e, w.ofConj⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) w.ofConj e
  rw [hre]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg ConjHilbert.ofConj h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨ConjHilbert.ext h1, h2⟩⟩

theorem star_projPerp (he_star : star e = e) (ζ : H) :
    star (projPerp e ζ) = projPerp e (star ζ) := by
  simp only [projPerp_apply, star_sub, star_smul, he_star, inner_star_right]

theorem projPerp_mem_hilbertHermPerp (he_star : star e = e) (he_norm : ‖e‖ = 1) {ζ : H}
    (hζ : star ζ = ζ) : projPerp e ζ ∈ hilbertHermPerp e :=
  ⟨by rw [star_projPerp he_star, hζ], inner_projPerp_eq_zero he_norm ζ⟩

/-- Orthogonal-complement characterization of `hilbertCone e`:
for `ζ ∈ H_h`, `ζ ∈ c` iff `‖ζ₀‖ ≤ (ζ, e)` where `ζ₀ = projPerp e ζ` (lines 1274–1277). -/
theorem mem_hilbertCone_iff_projPerp (he_star : star e = e) (he_norm : ‖e‖ = 1) {ζ : H} :
    ζ ∈ hilbertCone e ↔ star ζ = ζ ∧ ‖projPerp e ζ‖ ≤ (⟪e, ζ⟫_ℂ).re := by
  rw [mem_hilbertCone_iff]
  refine and_congr_right fun hζ ↦ ?_
  have him : (⟪e, ζ⟫_ℂ).im = 0 := inner_real_of_hermitian hζ he_star
  have hnorm_in : ‖⟪e, ζ⟫_ℂ‖ ^ 2 = (⟪e, ζ⟫_ℂ).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
  have hpyth : ‖ζ‖ ^ 2 = ‖projPerp e ζ‖ ^ 2 + (⟪e, ζ⟫_ℂ).re ^ 2 := by
    rw [norm_sq_eq_projPerp_sq_add_inner_sq he_norm ζ, hnorm_in]
  constructor
  · intro h
    have hre : 0 ≤ (⟪e, ζ⟫_ℂ).re := by
      have : 0 ≤ Real.sqrt 2 * (⟪e, ζ⟫_ℂ).re := (norm_nonneg ζ).trans h
      exact nonneg_of_mul_nonneg_right this (Real.sqrt_pos.mpr zero_lt_two)
    have hsq : ‖ζ‖ ^ 2 ≤ 2 * (⟪e, ζ⟫_ℂ).re ^ 2 := by
      calc ‖ζ‖ ^ 2 ≤ (Real.sqrt 2 * (⟪e, ζ⟫_ℂ).re) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hre)).mpr h
        _ = 2 * (⟪e, ζ⟫_ℂ).re ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
    exact (sq_le_sq₀ (norm_nonneg _) hre).mp (by linarith)
  · intro h
    have hre : 0 ≤ (⟪e, ζ⟫_ℂ).re := (norm_nonneg _).trans h
    have hsq : ‖projPerp e ζ‖ ^ 2 ≤ (⟪e, ζ⟫_ℂ).re ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hre).mpr h
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hre)).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, hpyth]; linarith

theorem add_smul_unit_mem_hilbertCone (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {ζ₀ : H} (hζ₀ : ζ₀ ∈ hilbertHermPerp e) {r : ℝ} (hr : ‖ζ₀‖ ≤ r) :
    ζ₀ + (r : ℂ) • e ∈ hilbertCone e := by
  rw [mem_hilbertCone_iff_projPerp he_star he_norm]
  have hstar : star (ζ₀ + (r : ℂ) • e) = ζ₀ + (r : ℂ) • e := by
    rw [star_add, hζ₀.1, star_smul, Complex.star_def, Complex.conj_ofReal, he_star]
  have hinner : ⟪e, ζ₀ + (r : ℂ) • e⟫_ℂ = (r : ℂ) := by
    rw [inner_add_right, hζ₀.2, zero_add, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp
  have hproj : projPerp e (ζ₀ + (r : ℂ) • e) = ζ₀ := by
    rw [projPerp_apply, hinner, add_sub_cancel_right]
  rw [hproj, hinner, Complex.ofReal_re]
  exact ⟨hstar, hr⟩

end OrthDecomp

end WithStar

end HilbertConeDefs

/-! ### 2. Lemma `lHSc11` and Remark `remDPC` -/

section LemmaLHSc11

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

theorem isClosed_hilbertCone (e : H) : IsClosed (hilbertCone e) :=
  (isClosed_eq isometry_hilbertStar.continuous continuous_id).inter <|
    isClosed_le continuous_norm
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner continuous_id)))

theorem isUnitalCone_hilbertCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsUnitalCone e (hilbertCone e) := by
  refine ⟨fun _ h ↦ h.1, fun x y hx hy ↦ ?_, fun r hr x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_hilbertCone_iff_projPerp he_star he_norm] at hx hy ⊢
    refine ⟨by rw [star_add, hx.1, hy.1], ?_⟩
    rw [map_add, inner_add_right, Complex.add_re]
    exact (norm_add_le _ _).trans (add_le_add hx.2 hy.2)
  · rw [mem_hilbertCone_iff] at hx ⊢
    refine ⟨by rw [star_smul, star_trivial, hx.1], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hr, ← Complex.coe_smul, inner_smul_right,
      Complex.re_ofReal_mul]
    calc r * ‖x‖ ≤ r * (Real.sqrt 2 * (⟪e, x⟫_ℂ).re) := mul_le_mul_of_nonneg_left hx.2 hr
      _ = Real.sqrt 2 * (r * (⟪e, x⟫_ℂ).re) := by ring
  · let r : ℝ := max (‖projPerp e x‖ - (⟪e, x⟫_ℂ).re) 1
    refine ⟨r, by positivity, ?_⟩
    rw [mem_hilbertCone_iff_projPerp he_star he_norm]
    have hstar : star (x + (r : ℂ) • e) = x + (r : ℂ) • e := by
      rw [star_add, hx, star_smul, Complex.star_def, Complex.conj_ofReal, he_star]
    have h1 : ⟪e, (r : ℂ) • e⟫_ℂ = (r : ℂ) := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp
    have hproj : projPerp e (x + (r : ℂ) • e) = projPerp e x := by
      rw [projPerp_apply, inner_add_right, h1, add_smul, projPerp_apply]; abel
    have hre : (⟪e, x + (r : ℂ) • e⟫_ℂ).re = (⟪e, x⟫_ℂ).re + r := by
      rw [inner_add_right, h1, Complex.add_re, Complex.ofReal_re]
    rw [hproj, hre]
    exact ⟨hstar, by linarith [le_max_left (‖projPerp e x‖ - (⟪e, x⟫_ℂ).re) 1]⟩

theorem isArchimedeanCone_hilbertCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsArchimedeanCone e (hilbertCone e) := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  refine Set.Subset.antisymm (fun ζ hζ ↦ ?_)
    (subset_coneAlgClosure (fun _ _ hx hy ↦ hc.add_mem hx hy)
      (fun _ hr _ hx ↦ hc.smul_mem hr hx) hc.unit_mem)
  rw [mem_coneAlgClosure_iff (fun _ hr _ hx ↦ hc.smul_mem hr hx)] at hζ
  have htend : Filter.Tendsto (fun r : ℝ ↦ ζ + (r : ℂ) • e) (𝓝[>] 0) (𝓝 ζ) := by
    have hcont : Continuous (fun r : ℝ ↦ ζ + (r : ℂ) • e) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact (isClosed_hilbertCone e).mem_of_tendsto htend (eventually_nhdsWithin_of_forall hζ)

/-- Paired state space characterization `S(c) = ball(\overline{H_h^e}) + \overline{e}`
(Lemma `\label{lHSc11}`). -/
theorem hilbertCone_pairedStateSpace_eq {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    pairedStateSpace hilbertPairing e (hilbertCone e) =
      (fun η₀ : H ↦ toConj (η₀ + e)) '' closedUnitBallHermPerp e := by
  ext w
  constructor
  · intro hw
    have hwe : ⟪w.ofConj, e⟫_ℂ = 1 := hw.1
    have hw_star : star w = w :=
      pairedStateSpace_star_eq isDualStarPair_hilbertPairing
        isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone he_star he_norm) hw
    have hη_star : star w.ofConj = w.ofConj := congrArg ConjHilbert.ofConj hw_star
    let η₀ : H := w.ofConj - e
    refine ⟨η₀, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [star_sub, hη_star, he_star]
    · rw [inner_sub_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
      have h1 : ⟪e, w.ofConj⟫_ℂ = 1 := by rw [← inner_conj_symm, hwe, map_one]
      simp [h1]
    · have hge : ∀ ζ₀ ∈ hilbertHermPerp e, -‖ζ₀‖ ≤ (⟪η₀, ζ₀⟫_ℂ).re := fun ζ₀ hζ₀ ↦ by
        have hmem : ζ₀ + (‖ζ₀‖ : ℂ) • e ∈ hilbertCone e :=
          add_smul_unit_mem_hilbertCone he_star he_norm hζ₀ le_rfl
        have hpos := (Complex.nonneg_iff.mp (hw.2 _ hmem)).1
        have hval : hilbertPairing (ζ₀ + (‖ζ₀‖ : ℂ) • e) w = ⟪η₀, ζ₀⟫_ℂ + (‖ζ₀‖ : ℂ) := by
          simp only [hilbertPairing_apply, inner_add_right, inner_smul_right, hwe, mul_one]
          have hsub : ⟪w.ofConj, ζ₀⟫_ℂ = ⟪η₀, ζ₀⟫_ℂ := by
            rw [show w.ofConj = η₀ + e by simp [η₀], inner_add_left, hζ₀.2, add_zero]
          rw [hsub]
        rw [hval, Complex.add_re, Complex.ofReal_re] at hpos; linarith
      have hη₀_mem : η₀ ∈ hilbertHermPerp e :=
        ⟨by rw [star_sub, hη_star, he_star], by
          rw [inner_sub_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm,
            ← inner_conj_symm, hwe, map_one]; simp⟩
      have hneg_mem : -η₀ ∈ hilbertHermPerp e := (hilbertHermPerp e).neg_mem hη₀_mem
      have hbd := hge (-η₀) hneg_mem
      rw [norm_neg, inner_neg_right, Complex.neg_re,
        show (⟪η₀, η₀⟫_ℂ).re = ‖η₀‖ ^ 2 by
          simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) η₀)] at hbd
      nlinarith [norm_nonneg η₀]
    · apply ConjHilbert.ext; simp [η₀]
  · rintro ⟨η₀, ⟨hη₀_star, hη₀_perp, hη₀_norm⟩, rfl⟩
    refine ⟨?_, fun ζ hζ ↦ ?_⟩
    · simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
      have h0 : ⟪η₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hη₀_perp, map_zero]
      simp [h0]
    · rw [mem_hilbertCone_iff_projPerp he_star he_norm] at hζ
      have hζ_split : ζ = projPerp e ζ + ((⟪e, ζ⟫_ℂ).re : ℂ) • e := by
        rw [inner_eq_re_of_hermitian hζ.1 he_star]; simp [projPerp_apply]
      have hpair : hilbertPairing ζ (toConj (η₀ + e)) =
          (((⟪η₀, projPerp e ζ⟫_ℂ).re + (⟪e, ζ⟫_ℂ).re : ℝ) : ℂ) := by
        simp only [hilbertPairing_apply, ofConj_toConj]
        conv_lhs => rw [hζ_split]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_projPerp_eq_zero he_norm ζ, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
        have h0 : ⟪η₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hη₀_perp, map_zero]
        rw [h0, mul_zero, zero_add, add_zero, Complex.ofReal_add,
          inner_eq_re_of_hermitian (projPerp_mem_hilbertHermPerp he_star he_norm hζ.1).1 hη₀_star]
        simp
      rw [hpair, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      have hcs : |(⟪η₀, projPerp e ζ⟫_ℂ).re| ≤ ‖projPerp e ζ‖ := by
        calc |(⟪η₀, projPerp e ζ⟫_ℂ).re| ≤ ‖⟪η₀, projPerp e ζ⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖η₀‖ * ‖projPerp e ζ‖ := norm_inner_le_norm _ _
          _ ≤ 1 * ‖projPerp e ζ‖ := mul_le_mul_of_nonneg_right hη₀_norm (norm_nonneg _)
          _ = ‖projPerp e ζ‖ := one_mul _
      exact ⟨by linarith [(abs_le.mp hcs).1, hζ.2], rfl⟩

/-- Every algebraic state `σ ∈ coneStateSpace e (hilbertCone e)` is bounded with `‖σ ζ‖ ≤ 2√2 ‖ζ‖`,
hence represented by a unique element of `pairedStateSpace hilbertPairing e (hilbertCone e)`
when `H` is complete (Lemma `\label{lHSc11}`). -/
theorem hilbertCone_coneStateSpace_bounded {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {σ : H →ₗ[ℂ] ℂ} (hσ : σ ∈ coneStateSpace e (hilbertCone e)) (ζ : H) :
    ‖σ ζ‖ ≤ 2 * Real.sqrt 2 * ‖ζ‖ := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have hherm : ∀ u : H, star u = u → ‖σ u‖ ≤ 2 * ‖u‖ := fun u hu ↦ by
    let u₀ : H := projPerp e u
    have hu₀_mem : u₀ ∈ hilbertHermPerp e := projPerp_mem_hilbertHermPerp he_star he_norm hu
    have hle1 : ‖σ u₀‖ ≤ ‖u₀‖ := by
      have hp1 : u₀ + (‖u₀‖ : ℂ) • e ∈ hilbertCone e :=
        add_smul_unit_mem_hilbertCone he_star he_norm hu₀_mem le_rfl
      have hp2 : (-u₀) + (‖u₀‖ : ℂ) • e ∈ hilbertCone e :=
        add_smul_unit_mem_hilbertCone he_star he_norm ((hilbertHermPerp e).neg_mem hu₀_mem)
          (by rw [norm_neg])
      have h1 : 0 ≤ (σ u₀).re + ‖u₀‖ := by
        simpa [map_add, map_smul, hσ.1] using (Complex.nonneg_iff.mp (hσ.2 _ hp1)).1
      have h2 : 0 ≤ -(σ u₀).re + ‖u₀‖ := by
        simpa [map_add, map_neg, map_smul, hσ.1] using (Complex.nonneg_iff.mp (hσ.2 _ hp2)).1
      have him : (σ u₀).im = 0 := by
        have hs := congrArg Complex.im (coneStateSpace_map_star hc hσ u₀)
        rw [hu₀_mem.1, Complex.star_def, Complex.conj_im] at hs; linarith
      rw [show ‖σ u₀‖ = |(σ u₀).re| by
        conv_lhs => rw [show σ u₀ = ((σ u₀).re : ℂ) from Complex.ext rfl him]
        rw [Complex.norm_real, Real.norm_eq_abs], abs_le]
      exact ⟨by linarith, by linarith⟩
    have hu_split : u = u₀ + ⟪e, u⟫_ℂ • e := by simp [u₀, projPerp_apply]
    have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq he_norm u
    have hu₀_le : ‖u₀‖ ≤ ‖u‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      have : 0 ≤ ‖⟪e, u⟫_ℂ‖ ^ 2 := sq_nonneg _; linarith)
    have hin_le : ‖⟪e, u⟫_ℂ‖ ≤ ‖u‖ := by simpa [he_norm] using norm_inner_le_norm e u
    calc ‖σ u‖ = ‖σ u₀ + ⟪e, u⟫_ℂ‖ := by
          conv_lhs => rw [hu_split]
          rw [map_add, map_smul, hσ.1, smul_eq_mul, mul_one]
      _ ≤ ‖σ u₀‖ + ‖⟪e, u⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + ‖⟪e, u⟫_ℂ‖ := add_le_add hle1 le_rfl
      _ ≤ ‖u‖ + ‖u‖ := add_le_add hu₀_le hin_le
      _ = 2 * ‖u‖ := by ring
  have hre_le := hherm _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace ζ))
  have him_le := hherm _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace ζ))
  have hpyth := norm_sq_eq_realPart_sq_add_imaginaryPart_sq ζ
  have h2le : 2 * (‖realPart ζ‖ + ‖imaginaryPart ζ‖) ≤ 2 * Real.sqrt 2 * ‖ζ‖ := by
    have hsq : (‖realPart ζ‖ + ‖imaginaryPart ζ‖) ^ 2 ≤ (Real.sqrt 2 * ‖ζ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hpyth]
      nlinarith [sq_nonneg (‖realPart ζ‖ - ‖imaginaryPart ζ‖)]
    have hsum : ‖realPart ζ‖ + ‖imaginaryPart ζ‖ ≤ Real.sqrt 2 * ‖ζ‖ :=
      (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    linarith
  calc ‖σ ζ‖ = ‖σ (realPart ζ) + Complex.I * σ (imaginaryPart ζ)‖ := by
        conv_lhs => rw [← realPart_add_I_smul_imaginaryPart ζ]
        rw [map_add, map_smul, smul_eq_mul]
    _ ≤ ‖σ (realPart ζ)‖ + ‖Complex.I * σ (imaginaryPart ζ)‖ := norm_add_le _ _
    _ = ‖σ (realPart ζ)‖ + ‖σ (imaginaryPart ζ)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 2 * ‖realPart ζ‖ + 2 * ‖imaginaryPart ζ‖ := add_le_add hre_le him_le
    _ ≤ 2 * Real.sqrt 2 * ‖ζ‖ := by linarith

theorem hilbertCone_coneStateSpace_eq_paired [CompleteSpace H] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {σ : H →ₗ[ℂ] ℂ} (hσ : σ ∈ coneStateSpace e (hilbertCone e)) :
    ∃! w ∈ pairedStateSpace hilbertPairing e (hilbertCone e),
      ∀ ζ : H, hilbertPairing ζ w = σ ζ := by
  let f : StrongDual ℂ H := σ.mkContinuous (2 * Real.sqrt 2)
    (hilbertCone_coneStateSpace_bounded he_star he_norm hσ)
  let w : ConjHilbert H := conjHilbertToStrongDual.symm f
  have hpair : ∀ ζ : H, hilbertPairing ζ w = σ ζ := fun ζ ↦ by
    change (conjHilbertToStrongDual w) ζ = σ ζ
    simp [w, f]
  refine ⟨w, ⟨⟨by rw [hpair, hσ.1], fun ζ hζ ↦ by rw [hpair]; exact hσ.2 ζ hζ⟩, hpair⟩,
    fun w' ⟨_, hw'⟩ ↦ ?_⟩
  exact sub_eq_zero.mp (isDualPair_hilbertPairing.2 (w' - w) fun ζ ↦ by
    rw [map_sub, hw' ζ, hpair ζ, sub_self])

/-- **Lemma `\label{lHSc11}`**: combined statement for the unital cone `hilbertCone e`
(lines 1285–1295). -/
theorem lHSc11 [CompleteSpace H] {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsSeparatedCone (hilbertCone e) ∧
    IsUnitalCone e (hilbertCone e) ∧
    (∀ ζ₀ ∈ closedUnitBallHermPerp e, e - ζ₀ ∈ hilbertCone e ∧ ζ₀ + e ∈ hilbertCone e) ∧
    hilbertCone e ∩ (hilbertHermPerp e : Set H) = {0} ∧
    (∀ σ ∈ coneStateSpace e (hilbertCone e),
      ∃! w ∈ pairedStateSpace hilbertPairing e (hilbertCone e), ∀ ζ, hilbertPairing ζ w = σ ζ) ∧
    pairedStateSpace hilbertPairing e (hilbertCone e) =
      (fun η₀ : H ↦ toConj (η₀ + e)) '' closedUnitBallHermPerp e := by
  refine ⟨isSeparatedCone_hilbertCone, isUnitalCone_hilbertCone he_star he_norm,
    fun ζ₀ hζ₀ ↦ ⟨?_, ?_⟩, ?_, fun _ hσ ↦ hilbertCone_coneStateSpace_eq_paired he_star he_norm hσ,
    hilbertCone_pairedStateSpace_eq he_star he_norm⟩
  · have hmem : (-ζ₀) + ((1 : ℝ) : ℂ) • e ∈ hilbertCone e :=
      add_smul_unit_mem_hilbertCone he_star he_norm
        ((hilbertHermPerp e).neg_mem ⟨hζ₀.1, hζ₀.2.1⟩) (by rw [norm_neg]; exact hζ₀.2.2)
    simpa [sub_eq_add_neg, add_comm] using hmem
  · have hmem : ζ₀ + ((1 : ℝ) : ℂ) • e ∈ hilbertCone e :=
      add_smul_unit_mem_hilbertCone he_star he_norm ⟨hζ₀.1, hζ₀.2.1⟩ hζ₀.2.2
    simpa using hmem
  · ext ζ; simp only [Set.mem_inter_iff, mem_hilbertCone_iff, SetLike.mem_coe,
      mem_hilbertHermPerp_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, hle⟩, ⟨_, hperp⟩⟩
      rw [hperp, Complex.zero_re, mul_zero] at hle
      exact norm_le_zero_iff.mp hle
    · rintro rfl; exact ⟨⟨star_zero H, by simp⟩, star_zero H, inner_zero_right e⟩

/-- **Remark `\label{remDPC}`**: `c = {ζ ∈ H_h | ⟨ζ, S(c)⟩ ≥ 0}` (lines 1381–1393). -/
theorem remDPC {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    hilbertCone e = {ζ : H | star ζ = ζ ∧
      ∀ w ∈ pairedStateSpace hilbertPairing e (hilbertCone e), 0 ≤ hilbertPairing ζ w} := by
  ext ζ; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hζ ↦ ⟨hζ.1, fun w hw ↦ hw.2 ζ hζ⟩, fun ⟨hζ_star, hpos⟩ ↦ ?_⟩
  rw [mem_hilbertCone_iff_projPerp he_star he_norm]; refine ⟨hζ_star, ?_⟩
  have he_mem : toConj e ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm]
    exact ⟨0, ⟨star_zero H, inner_zero_right e, by simp⟩, by simp⟩
  have hre_nonneg : 0 ≤ (⟪e, ζ⟫_ℂ).re := (Complex.nonneg_iff.mp (hpos (toConj e) he_mem)).1
  let ζ₀ : H := projPerp e ζ
  by_cases h0 : ‖ζ₀‖ = 0
  · linarith
  · have hpos_norm : 0 < ‖ζ₀‖ := lt_of_le_of_ne (norm_nonneg ζ₀) (Ne.symm h0)
    let η₀ : H := (-‖ζ₀‖⁻¹ : ℝ) • ζ₀
    have hζ₀_mem : ζ₀ ∈ hilbertHermPerp e := projPerp_mem_hilbertHermPerp he_star he_norm hζ_star
    have hη₀ : η₀ ∈ closedUnitBallHermPerp e := by
      refine ⟨by dsimp only [η₀]; rw [star_smul, star_trivial, hζ₀_mem.1],
        by rw [show η₀ = ((-‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm,
          inner_smul_right, hζ₀_mem.2, mul_zero], ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hpos_norm),
        inv_mul_cancel₀ hpos_norm.ne']
    have hw_mem : toConj (η₀ + e) ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
      rw [hilbertCone_pairedStateSpace_eq he_star he_norm]; exact ⟨η₀, hη₀, rfl⟩
    have hge := (Complex.nonneg_iff.mp (hpos _ hw_mem)).1
    have hζ_split : ζ = ζ₀ + ⟪e, ζ⟫_ℂ • e := by simp [ζ₀, projPerp_apply]
    have hval : (hilbertPairing ζ (toConj (η₀ + e))).re = -‖ζ₀‖ + (⟪e, ζ⟫_ℂ).re := by
      simp only [hilbertPairing_apply, ofConj_toConj]
      conv_lhs => rw [hζ_split]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_projPerp_eq_zero he_norm ζ, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
      have h1 : ⟪η₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hη₀.2.1, map_zero]
      rw [h1, mul_zero, zero_add, add_zero, Complex.add_re]
      have h2 : (⟪η₀, ζ₀⟫_ℂ).re = -‖ζ₀‖ := by
        rw [show η₀ = ((-‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm,
          inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
          show (⟪ζ₀, ζ₀⟫_ℂ).re = ‖ζ₀‖ ^ 2 by
            simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) ζ₀)]
        field_simp [hpos_norm.ne']
      rw [h2]; simp
    rw [hval] at hge; linarith

end LemmaLHSc11

/-! ### 3. Proposition `propOKE21`, Corollary `cormincbar`, Corollary `corabsIn` -/

section PropOKE21AndCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

theorem orderNorm_hilbertCone_eq_pairedOrderNorm [CompleteSpace H] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (ζ : H) :
    orderNorm e (hilbertCone e) ζ = pairedOrderNorm hilbertPairing e (hilbertCone e) ζ := by
  rw [orderNorm_def, pairedOrderNorm_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨w, ⟨hw, hpair⟩, _⟩ := hilbertCone_coneStateSpace_eq_paired he_star he_norm hσ
    exact ⟨w, hw, by rw [hpair]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hilbertPairing.flip w, hw, rfl⟩

theorem orderNorm_hilbertCone_le [CompleteSpace H] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (ζ : H) : orderNorm e (hilbertCone e) ζ ≤ 2 * ‖ζ‖ := by
  rw [orderNorm_hilbertCone_eq_pairedOrderNorm he_star he_norm]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨w, hw, rfl⟩
  rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw
  obtain ⟨η₀, hη₀, rfl⟩ := hw
  calc ‖hilbertPairing ζ (toConj (η₀ + e))‖ = ‖⟪η₀ + e, ζ⟫_ℂ‖ := rfl
    _ ≤ ‖η₀ + e‖ * ‖ζ‖ := norm_inner_le_norm _ _
    _ ≤ (‖η₀‖ + ‖e‖) * ‖ζ‖ := mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ ≤ (1 + 1) * ‖ζ‖ := by
        rw [he_norm]
        exact mul_le_mul_of_nonneg_right (by linarith [hη₀.2.2]) (norm_nonneg _)
    _ = 2 * ‖ζ‖ := by ring

theorem orderNorm_hilbertCone_unit [CompleteSpace H] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) : orderNorm e (hilbertCone e) e = 1 := by
  rw [orderNorm_hilbertCone_eq_pairedOrderNorm he_star he_norm]
  have hne : (pairedStateSpace hilbertPairing e (hilbertCone e)).Nonempty := by
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm]
    exact ⟨toConj (0 + e), 0, ⟨star_zero H, inner_zero_right e, by simp⟩, rfl⟩
  have hset : {r : ℝ | ∃ w ∈ pairedStateSpace hilbertPairing e (hilbertCone e),
      r = ‖hilbertPairing e w‖} = {1} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw, hr⟩ ↦ by rw [hr, hw.1, norm_one],
      fun hr ↦ let ⟨w, hw⟩ := hne; ⟨w, hw, by rw [hr, hw.1, norm_one]⟩⟩
  change sSup _ = 1; rw [hset, csSup_singleton]

theorem orderNorm_hilbertCone_realPart_le {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (ζ : H) :
    orderNorm e (hilbertCone e) (realPart ζ) ≤ orderNorm e (hilbertCone e) ζ := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  refine Real.sSup_le ?_ (orderNorm_nonneg _ _ _)
  rintro _ ⟨σ, hσ, rfl⟩
  have hre : σ (realPart ζ) = ((σ ζ).re : ℂ) := by
    rw [realPart_apply, ← Complex.coe_smul, map_smul, map_add, coneStateSpace_map_star hc hσ ζ]
    apply Complex.ext
    · simp; ring
    · simp
  rw [hre, Complex.norm_real]
  exact (Complex.abs_re_le_norm (σ ζ)).trans (norm_apply_le_orderNorm hc hσ ζ)

theorem orderNorm_hilbertCone_imaginaryPart_le {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (ζ : H) :
    orderNorm e (hilbertCone e) (imaginaryPart ζ) ≤ orderNorm e (hilbertCone e) ζ := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  refine Real.sSup_le ?_ (orderNorm_nonneg _ _ _)
  rintro _ ⟨σ, hσ, rfl⟩
  have him : σ (imaginaryPart ζ) = ((σ ζ).im : ℂ) := by
    rw [imaginaryPart_apply, ← Complex.coe_smul, map_smul, map_smul, map_sub,
      coneStateSpace_map_star hc hσ ζ]
    apply Complex.ext
    · simp; ring
    · simp
  rw [him, Complex.norm_real]
  exact (Complex.abs_im_le_norm (σ ζ)).trans (norm_apply_le_orderNorm hc hσ ζ)

/-- Equation `\eqref{X0}`: `‖ζ₀‖_e = ‖ζ₀‖` for every `ζ₀ ∈ H_h^e` (lines 1455–1462). -/
theorem orderNorm_hilbertCone_eq_norm_of_hermPerp [CompleteSpace H] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {ζ₀ : H} (hζ₀ : ζ₀ ∈ hilbertHermPerp e) :
    orderNorm e (hilbertCone e) ζ₀ = ‖ζ₀‖ := by
  rw [orderNorm_hilbertCone_eq_pairedOrderNorm he_star he_norm]
  refine le_antisymm (Real.sSup_le ?_ (norm_nonneg _)) ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw
    obtain ⟨η₀, hη₀, rfl⟩ := hw
    simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left, hζ₀.2, add_zero]
    calc ‖⟪η₀, ζ₀⟫_ℂ‖ ≤ ‖η₀‖ * ‖ζ₀‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖ζ₀‖ := mul_le_mul_of_nonneg_right hη₀.2.2 (norm_nonneg _)
      _ = ‖ζ₀‖ := one_mul _
  · by_cases h0 : ‖ζ₀‖ = 0
    · rw [h0]; exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    · have hpos : 0 < ‖ζ₀‖ := lt_of_le_of_ne (norm_nonneg ζ₀) (Ne.symm h0)
      let η₀ : H := (‖ζ₀‖⁻¹ : ℝ) • ζ₀
      have hη₀ : η₀ ∈ closedUnitBallHermPerp e := by
        refine ⟨by dsimp only [η₀]; rw [star_smul, star_trivial, hζ₀.1],
          by rw [show η₀ = ((‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm,
            inner_smul_right, hζ₀.2, mul_zero], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hw : toConj (η₀ + e) ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
        rw [hilbertCone_pairedStateSpace_eq he_star he_norm]; exact ⟨η₀, hη₀, rfl⟩
      have hval : ‖hilbertPairing ζ₀ (toConj (η₀ + e))‖ = ‖ζ₀‖ := by
        simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left, hζ₀.2, add_zero]
        rw [show η₀ = ((‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm, inner_smul_left,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_mul, norm_pow,
          Complex.norm_real, RCLike.norm_ofReal,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), abs_of_nonneg hpos.le]
        field_simp [hpos.ne']
      rw [← hval]
      have hbdd : BddAbove {r : ℝ | ∃ w ∈ pairedStateSpace hilbertPairing e (hilbertCone e),
          r = ‖hilbertPairing ζ₀ w‖} := by
        refine ⟨2 * ‖ζ₀‖, ?_⟩
        rintro _ ⟨w, hw', rfl⟩
        rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw'
        obtain ⟨u, hu, rfl⟩ := hw'
        calc ‖⟪u + e, ζ₀⟫_ℂ‖ ≤ ‖u + e‖ * ‖ζ₀‖ := norm_inner_le_norm _ _
          _ ≤ (‖u‖ + ‖e‖) * ‖ζ₀‖ := mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ ≤ 2 * ‖ζ₀‖ := by rw [he_norm]; nlinarith [hu.2.2, norm_nonneg ζ₀]
      exact le_csSup hbdd ⟨toConj (η₀ + e), hw, rfl⟩

theorem norm_le_five_mul_orderNorm_hilbertCone [CompleteSpace H] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (ζ : H) : ‖ζ‖ ≤ 5 * orderNorm e (hilbertCone e) ζ := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have he_state : hilbertPairing.flip (toConj e) ∈ coneStateSpace e (hilbertCone e) := by
    change toConj e ∈ pairedStateSpace hilbertPairing e (hilbertCone e)
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm]
    exact ⟨0, ⟨star_zero H, inner_zero_right e, by simp⟩, by simp⟩
  have hherm : ∀ u : H, star u = u → ‖u‖ ≤ 3 * orderNorm e (hilbertCone e) u := fun u hu ↦ by
    let u₀ : H := projPerp e u
    have hu₀_mem : u₀ ∈ hilbertHermPerp e := projPerp_mem_hilbertHermPerp he_star he_norm hu
    have h1 : ‖⟪e, u⟫_ℂ‖ ≤ orderNorm e (hilbertCone e) u :=
      norm_apply_le_orderNorm hc he_state u
    have h2 : ‖u₀‖ ≤ 2 * orderNorm e (hilbertCone e) u := by
      have hu_eq : u₀ = u - ⟪e, u⟫_ℂ • e := by simp [u₀, projPerp_apply]
      calc ‖u₀‖ = orderNorm e (hilbertCone e) u₀ :=
            (orderNorm_hilbertCone_eq_norm_of_hermPerp he_star he_norm hu₀_mem).symm
        _ = orderNorm e (hilbertCone e) (u + (-⟪e, u⟫_ℂ) • e) := by
            rw [hu_eq, sub_eq_add_neg, neg_smul]
        _ ≤ orderNorm e (hilbertCone e) u + orderNorm e (hilbertCone e) ((-⟪e, u⟫_ℂ) • e) :=
            orderNorm_add_le hc _ _
        _ = orderNorm e (hilbertCone e) u + ‖⟪e, u⟫_ℂ‖ := by
            rw [orderNorm_smul hc (-⟪e, u⟫_ℂ) e, norm_neg,
              orderNorm_hilbertCone_unit he_star he_norm, mul_one]
        _ ≤ 2 * orderNorm e (hilbertCone e) u := by linarith
    have hu_split : u = u₀ + ⟪e, u⟫_ℂ • e := by simp [u₀, projPerp_apply]
    calc ‖u‖ = ‖u₀ + ⟪e, u⟫_ℂ • e‖ := by rw [← hu_split]
      _ ≤ ‖u₀‖ + ‖⟪e, u⟫_ℂ • e‖ := norm_add_le _ _
      _ = ‖u₀‖ + ‖⟪e, u⟫_ℂ‖ := by rw [norm_smul, he_norm, mul_one]
      _ ≤ 3 * orderNorm e (hilbertCone e) u := by linarith
  have hr := hherm _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace ζ))
  have hi := hherm _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace ζ))
  have hr_le := orderNorm_hilbertCone_realPart_le he_star he_norm ζ
  have hi_le := orderNorm_hilbertCone_imaginaryPart_le he_star he_norm ζ
  have h0 := orderNorm_nonneg e (hilbertCone e) ζ
  have hsq : ‖ζ‖ ^ 2 ≤ (5 * orderNorm e (hilbertCone e) ζ) ^ 2 := by
    rw [norm_sq_eq_realPart_sq_add_imaginaryPart_sq]
    have h1 : ‖realPart ζ‖ ^ 2 ≤ (3 * orderNorm e (hilbertCone e) ζ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) h0)).mpr (by linarith)
    have h2 : ‖imaginaryPart ζ‖ ^ 2 ≤ (3 * orderNorm e (hilbertCone e) ζ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) h0)).mpr (by linarith)
    nlinarith [sq_nonneg (orderNorm e (hilbertCone e) ζ)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) h0)).mp hsq

/-- **Proposition `\label{propOKE21}`** and Remark (lines 1400–1489): `‖·‖_e` is a unital `*`-norm
equivalent to `‖·‖` (`5⁻¹ ‖ζ‖ ≤ ‖ζ‖_e ≤ 2 ‖ζ‖`) and equals the order gauge on `H_h`. -/
theorem propOKE21 [CompleteSpace H] {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    orderNorm e (hilbertCone e) e = 1 ∧
    (∀ ζ : H, orderNorm e (hilbertCone e) (star ζ) = orderNorm e (hilbertCone e) ζ) ∧
    (∀ ζ : H, (5 : ℝ)⁻¹ * ‖ζ‖ ≤ orderNorm e (hilbertCone e) ζ ∧
      orderNorm e (hilbertCone e) ζ ≤ 2 * ‖ζ‖) ∧
    (∀ ζ : H, star ζ = ζ → orderNorm e (hilbertCone e) ζ = orderGauge e (hilbertCone e) ζ) := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  refine ⟨orderNorm_hilbertCone_unit he_star he_norm, orderNorm_star hc, fun ζ ↦
    ⟨by linarith [norm_le_five_mul_orderNorm_hilbertCone he_star he_norm ζ],
      orderNorm_hilbertCone_le he_star he_norm ζ⟩,
    fun _ hζ ↦ orderNorm_eq_orderGauge hc hζ⟩

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] in
private lemma inner_nonneg_symm {a b : H} (h : 0 ≤ ⟪a, b⟫_ℂ) : 0 ≤ ⟪b, a⟫_ℂ := by
  rw [← inner_conj_symm, Complex.nonneg_iff, Complex.conj_re, Complex.conj_im]
  exact ⟨(Complex.nonneg_iff.mp h).1, by linarith [(Complex.nonneg_iff.mp h).2]⟩

theorem hilbertCone_eq_posSmul_dualStateSpace {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    hilbertCone e = {ζ : H | ∃ (r : ℝ) (η : H), 0 ≤ r ∧
      η ∈ pairedStateSpace hilbertPairing.flip (toConj e) (hilbertCone (toConj e)) ∧
      ζ = r • η} := by
  have hS : pairedStateSpace hilbertPairing.flip (toConj e) (hilbertCone (toConj e)) =
      (fun η₀ : H ↦ η₀ + e) '' closedUnitBallHermPerp e := by
    ext η; simp only [mem_pairedStateSpace_iff, LinearMap.flip_apply, Set.mem_image]
    have heq : (hilbertPairing η (toConj e) = 1 ∧
        ∀ w ∈ hilbertCone (toConj e), 0 ≤ hilbertPairing η w) ↔
        toConj η ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
      simp only [mem_pairedStateSpace_iff, hilbertPairing_apply, ofConj_toConj]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← inner_conj_symm, h1, map_one],
          fun ζ hζ ↦ inner_nonneg_symm (h2 (toConj ζ) (mem_hilbertCone_toConj_iff.mpr hζ))⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← inner_conj_symm, h1, map_one],
          fun w hw ↦ inner_nonneg_symm (h2 w.ofConj (mem_hilbertCone_toConj_iff.mp hw))⟩
    rw [heq, hilbertCone_pairedStateSpace_eq he_star he_norm]
    exact ⟨fun ⟨η₀, hη₀, h⟩ ↦ ⟨η₀, hη₀, congrArg ConjHilbert.ofConj h⟩,
      fun ⟨η₀, hη₀, h⟩ ↦ ⟨η₀, hη₀, h ▸ rfl⟩⟩
  rw [hS]; ext ζ; simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hζ
    rw [mem_hilbertCone_iff_projPerp he_star he_norm] at hζ
    let r : ℝ := (⟪e, ζ⟫_ℂ).re
    have hr : 0 ≤ r := (norm_nonneg _).trans hζ.2
    rcases eq_or_lt_of_le hr with hr0 | hrpos
    · have h0 : projPerp e ζ = 0 := norm_le_zero_iff.mp (by linarith [hζ.2])
      have hζ0 : ζ = 0 := by
        have hsplit : ζ = projPerp e ζ + ⟪e, ζ⟫_ℂ • e := by simp [projPerp_apply]
        have hin0 : ⟪e, ζ⟫_ℂ = 0 := Complex.ext hr0.symm (inner_real_of_hermitian hζ.1 he_star)
        rw [hsplit, h0, hin0, zero_smul, add_zero]
      exact ⟨0, e, le_rfl, ⟨0, ⟨star_zero H, inner_zero_right e, by simp⟩, by simp⟩, by simp [hζ0]⟩
    · let η₀ : H := r⁻¹ • projPerp e ζ
      have hp := projPerp_mem_hilbertHermPerp he_star he_norm hζ.1
      refine ⟨r, η₀ + e, hr, ⟨η₀, ⟨by dsimp only [η₀]; rw [star_smul, star_trivial, hp.1],
        by rw [show η₀ = ((r⁻¹ : ℝ) : ℂ) • projPerp e ζ from (Complex.coe_smul _ _).symm,
          inner_smul_right, hp.2, mul_zero], ?_⟩, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr), inv_mul_le_iff₀ hrpos, mul_one]
        exact hζ.2
      · rw [smul_add, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul, ← Complex.coe_smul,
          inner_eq_re_of_hermitian hζ.1 he_star]; simp [projPerp_apply]
  · rintro ⟨r, _, hr, ⟨η₀, hη₀, rfl⟩, rfl⟩
    have hmem : η₀ + ((1 : ℝ) : ℂ) • e ∈ hilbertCone e :=
      add_smul_unit_mem_hilbertCone he_star he_norm ⟨hη₀.1, hη₀.2.1⟩ hη₀.2.2
    simpa using (isUnitalCone_hilbertCone he_star he_norm).smul_mem hr hmem

/-- **Corollary `\label{cormincbar}`** (duality part, lines 1491–1503):
`min c = \overline{c}^⊞`, `min \overline{c} = c^⊞`, `max c = S(\overline{c})^{⊞⊞}`,
`max \overline{c} = S(c)^{⊞⊞}`. -/
theorem cormincbar {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    minQuantization hilbertPairing e (hilbertCone e) =
      quantumPolar hilbertPairing.flip (levelOneQuantumSet (hilbertCone (toConj e))) ∧
    minQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e)) =
      quantumPolar hilbertPairing (levelOneQuantumSet (hilbertCone e)) ∧
    maxQuantization hilbertPairing (hilbertCone e) =
      quantumPolar hilbertPairing.flip (quantumPolar hilbertPairing
        (levelOneQuantumSet (pairedStateSpace hilbertPairing.flip (toConj e)
          (hilbertCone (toConj e))))) ∧
    maxQuantization hilbertPairing.flip (hilbertCone (toConj e)) =
      quantumPolar hilbertPairing (quantumPolar hilbertPairing.flip
        (levelOneQuantumSet (pairedStateSpace hilbertPairing e (hilbertCone e)))) := by
  have hpol_c : quantumPolar hilbertPairing (levelOneQuantumSet (hilbertCone e)) =
      quantumPolar hilbertPairing
        (levelOneQuantumSet (pairedStateSpace hilbertPairing.flip (toConj e)
          (hilbertCone (toConj e)))) := by
    refine QuantumSet.subset_antisymm
      (quantumPolar_antitone hilbertPairing (levelOneQuantumSet_mono fun η hη ↦ by
        rw [hilbertCone_eq_posSmul_dualStateSpace he_star he_norm]
        exact ⟨1, η, zero_le_one, hη, (one_smul ℝ η).symm⟩)) ?_
    intro n y hy
    rw [mem_quantumPolar_iff, forall_mem_levelOneQuantumSet_iff] at hy ⊢
    refine ⟨hy.1, fun ζ hζ ↦ ?_⟩
    rw [hilbertCone_eq_posSmul_dualStateSpace he_star he_norm] at hζ
    obtain ⟨r, η, hr, hη, rfl⟩ := hζ
    have hsm : matrixPairingProd hilbertPairing (Matrix.of fun (_ _ : Fin 1) ↦ r • η) y =
        r • matrixPairingProd hilbertPairing (Matrix.of fun (_ _ : Fin 1) ↦ η) y := by
      ext ⟨a, s⟩ ⟨b, t⟩; simp [matrixPairingProd_apply, ← Complex.coe_smul]
    rw [hsm]; exact (hy.2 η hη).smul hr
  have hpol_cbar : quantumPolar hilbertPairing.flip (levelOneQuantumSet (hilbertCone (toConj e))) =
      quantumPolar hilbertPairing.flip
        (levelOneQuantumSet (pairedStateSpace hilbertPairing e (hilbertCone e))) := by
    refine QuantumSet.subset_antisymm
      (quantumPolar_antitone hilbertPairing.flip (levelOneQuantumSet_mono fun w hw ↦ by
        rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw
        obtain ⟨η₀, hη₀, rfl⟩ := hw
        rw [mem_hilbertCone_toConj_iff]
        simpa using add_smul_unit_mem_hilbertCone he_star he_norm ⟨hη₀.1, hη₀.2.1⟩ hη₀.2.2)) ?_
    intro n x hx
    rw [mem_quantumPolar_iff, forall_mem_levelOneQuantumSet_iff] at hx ⊢
    refine ⟨hx.1, fun w hw ↦ ?_⟩
    have hη : w.ofConj ∈ hilbertCone e := mem_hilbertCone_toConj_iff.mp hw
    rw [hilbertCone_eq_posSmul_dualStateSpace he_star he_norm] at hη
    obtain ⟨r, η, hr, hη_mem, hη_eq⟩ := hη
    have hw_eq : w = r • toConj η := ConjHilbert.ext <| by
      rw [hη_eq, ← Complex.coe_smul r (toConj η), ofConj_smul, Complex.star_def,
        Complex.conj_ofReal, ofConj_toConj, Complex.coe_smul]
    have htoConj_mem : toConj η ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
      rw [mem_pairedStateSpace_iff]
      refine ⟨?_, fun ζ hζ ↦
        inner_nonneg_symm (hη_mem.2 (toConj ζ) (mem_hilbertCone_toConj_iff.mpr hζ))⟩
      have h1 : ⟪e, η⟫_ℂ = 1 := hη_mem.1
      change ⟪η, e⟫_ℂ = 1; rw [← inner_conj_symm, h1, map_one]
    have hsm : matrixPairingProd hilbertPairing.flip (Matrix.of fun (_ _ : Fin 1) ↦ w) x =
        r • matrixPairingProd hilbertPairing.flip (Matrix.of fun (_ _ : Fin 1) ↦ toConj η) x := by
      rw [hw_eq]; ext ⟨a, s⟩ ⟨b, t⟩; simp [matrixPairingProd_apply, ← Complex.coe_smul]
    rw [hsm]; exact (hx.2 (toConj η) htoConj_mem).smul hr
  refine ⟨hpol_cbar.symm, ?_, ?_, ?_⟩
  · change quantumPolar hilbertPairing.flip.flip _ = _
    rw [LinearMap.flip_flip]; exact hpol_c.symm
  · rw [maxQuantization_def, hpol_c]
  · rw [maxQuantization_def, LinearMap.flip_flip, hpol_cbar]

/-- Helper: for any Hermitian `A : Matrix (Fin n) (Fin n) ℂ` and `f ∈ closedUnitBallHermPerp e`,
`A ⊗ f + |A| ⊗ e ∈ quantumConeHull (levelOneQuantumSet (hilbertCone e)) n`. -/
private lemma coeff_tensor_add_abs_mem_coneHull {e f : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) (hf : f ∈ closedUnitBallHermPerp e) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    (Matrix.of fun i j ↦ A i j • f + CFC.sqrt (A * A) i j • e) ∈
      quantumConeHull (levelOneQuantumSet (hilbertCone e)) n := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let ev : Fin n → ℝ := hA.eigenvalues
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hA.spectral_theorem
  have hAA : A * A = U * Matrix.diagonal (fun i ↦ ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    calc A * A = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by rw [hspec]; simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Matrix.diagonal (fun i ↦ (ev i : ℂ))) *
          Uᴴ := by rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 3; funext i; rw [← Complex.ofReal_mul, sq]
  let AbsA : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun i ↦ ((|ev i| : ℝ) : ℂ)) * Uᴴ
  have hAbsA_psd : AbsA.PosSemidef := by
    have hD : (Matrix.diagonal (fun i : Fin n ↦ ((|ev i| : ℝ) : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨abs_nonneg _, rfl⟩
    simpa [AbsA, Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U
  have hAbsA_sq : AbsA * AbsA = A * A := by
    calc AbsA * AbsA = U * (Matrix.diagonal (fun i ↦ ((|ev i| : ℝ) : ℂ)) *
          (Uᴴ * U) * Matrix.diagonal (fun i ↦ ((|ev i| : ℝ) : ℂ))) * Uᴴ := by
            simp [AbsA, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 3; funext i; rw [← Complex.ofReal_mul, ← sq, sq_abs]
      _ = A * A := hAA.symm
  have hAA_psd : (A * A).PosSemidef := by
    simpa [hA.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  have hsqrt : CFC.sqrt (A * A) = AbsA :=
    (CFC.sqrt_eq_iff (A * A) AbsA (Matrix.nonneg_iff_posSemidef.mpr hAA_psd)
      (Matrix.nonneg_iff_posSemidef.mpr hAbsA_psd)).mpr hAbsA_sq
  rw [hsqrt]
  have hU_cone := isQuantumCone_quantumConeHull (V := H)
    (levelOneQuantumSet_subset_hermitian_iff.mpr (isUnitalCone_hilbertCone he_star he_norm).1)
  have hterm : ∀ k : Fin n,
      (Matrix.of fun i j ↦ (U i k * star (U j k)) • (ev k • f + |ev k| • e)) ∈
        quantumConeHull (levelOneQuantumSet (hilbertCone e)) n := fun k ↦ by
    let v : H := ev k • f + |ev k| • e
    have hv : v ∈ hilbertCone e := by
      have hfm : ev k • f ∈ hilbertHermPerp e := (hilbertHermPerp e).smul_mem (ev k) ⟨hf.1, hf.2.1⟩
      have hnorm : ‖ev k • f‖ ≤ |ev k| := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hf.2.2
      simpa [v, Complex.coe_smul] using add_smul_unit_mem_hilbertCone he_star he_norm hfm hnorm
    let a : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j ↦ star (U j k)
    have hmem := hU_cone.opBimodule_mem a
      (subset_quantumConeHull (levelOneQuantumSet (hilbertCone e)) 1
        (show (Matrix.of fun (_ _ : Fin 1) ↦ v) ∈ levelOneQuantumSet (hilbertCone e) 1 from hv))
    have heq : Matrix.opBimodule aᴴ (Matrix.of fun (_ _ : Fin 1) ↦ v) a =
        Matrix.of fun i j ↦ (U i k * star (U j k)) • v := by
      ext i j; simp [Matrix.opBimodule_apply, a, Matrix.conjTranspose_apply]
    exact heq ▸ hmem
  have hsum_eq : (Matrix.of fun i j ↦ A i j • f + AbsA i j • e) =
      ∑ k : Fin n, Matrix.of fun i j ↦ (U i k * star (U j k)) • (ev k • f + |ev k| • e) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, hspec, AbsA, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_add, ← Complex.coe_smul (ev k), ← Complex.coe_smul |ev k|, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hsum_eq]
  have hfold : ∀ s : Finset (Fin n),
      (∑ k ∈ s, Matrix.of fun i j ↦ (U i k * star (U j k)) • (ev k • f + |ev k| • e)) ∈
        quantumConeHull (levelOneQuantumSet (hilbertCone e)) n := by
    intro s; classical induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have h0 := hU_cone.opBimodule_mem (0 : Matrix (Fin 1) (Fin n) ℂ)
        (subset_quantumConeHull (levelOneQuantumSet (hilbertCone e)) 1
          (show (Matrix.of fun (_ _ : Fin 1) ↦ (0 : H)) ∈ levelOneQuantumSet (hilbertCone e) 1
            from (isUnitalCone_hilbertCone he_star he_norm).zero_mem))
      have h0eq : Matrix.opBimodule (0 : Matrix (Fin 1) (Fin n) ℂ)ᴴ
          (Matrix.of fun (_ _ : Fin 1) ↦ (0 : H)) (0 : Matrix (Fin 1) (Fin n) ℂ) =
          (0 : Matrix (Fin n) (Fin n) H) := by
        ext i j; simp [Matrix.opBimodule_apply]
      exact h0eq ▸ h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact hU_cone.add_mem (hterm a) ih
  exact hfold Finset.univ

/-- **Corollary `\label{cormincbar}`** (final "In particular", lines 1503–1508):
every `ζ ∈ M_n(H)_h` with `∑_{f ≠ e} |⟪ζ, \overline{f}⟫| ≤ ⟪ζ, \overline{e}⟫` in `M_n` belongs
to `max c`. -/
theorem mem_maxQuantization_of_sum_abs_coeffMatrix_le {ι : Type*}
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i) {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {n : ℕ} {ζ : Matrix (Fin n) (Fin n) H} (hζ : ζᴴ = ζ)
    (hdom : ∀ s : Finset ι, i₀ ∉ s →
      (coeffMatrix ζ e -
        ∑ f ∈ s, CFC.sqrt (coeffMatrix ζ (b f) * coeffMatrix ζ (b f))).PosSemidef) :
    ζ ∈ maxQuantization hilbertPairing (hilbertCone e) n := by
  classical
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have hU_cone := isQuantumCone_quantumConeHull (V := H)
    (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1)
  have hcoeff_herm : ∀ f : ι, (coeffMatrix ζ (b f)).IsHermitian := fun f ↦ by
    ext i j; simp only [Matrix.conjTranspose_apply, coeffMatrix_apply]
    have hij : star (ζ j i) = ζ i j := congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i j) hζ
    rw [← hij, inner_star_right, hb_star f]
  have hpartial_mem : ∀ s : Finset ι, i₀ ∉ s →
      (Matrix.of fun i j ↦ (∑ f ∈ s, coeffMatrix ζ (b f) i j • b f) + coeffMatrix ζ e i j • e) ∈
        maxQuantization hilbertPairing (hilbertCone e) n := fun s hs ↦ by
    have hsub_hull : quantumConeHull (levelOneQuantumSet (hilbertCone e)) ⊆q
        maxQuantization hilbertPairing (hilbertCone e) := by
      rw [maxQuantization_def, ← quantumPolar_quantumConeHull hilbertPairing
        (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1)]
      exact subset_quantumBipolar hilbertPairing hU_cone.1
    refine hsub_hull n ?_
    let R : Matrix (Fin n) (Fin n) ℂ :=
      coeffMatrix ζ e - ∑ f ∈ s, CFC.sqrt (coeffMatrix ζ (b f) * coeffMatrix ζ (b f))
    have hR_psd : R.PosSemidef := hdom s hs
    let S := CFC.sqrt R
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
    have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hR_psd.nonneg
    have hR_mem : (Matrix.of fun i j ↦ R i j • e) ∈
        quantumConeHull (levelOneQuantumSet (hilbertCone e)) n := by
      have heq : Matrix.of (fun i j ↦ R i j • e) =
          Matrix.opBimodule Sᴴ (Matrix.diagonal fun _ : Fin n ↦ e) S := by
        ext i j
        simp only [Matrix.of_apply, Matrix.opBimodule_apply, Matrix.diagonal_apply, smul_ite,
          smul_zero, hS_herm.eq, ← hSS, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heq]
      exact hU_cone.opBimodule_mem S
        (diagonal_mem_of_levelOneSlice hU_cone
          (subset_quantumConeHull (levelOneQuantumSet (hilbertCone e)) 1 hc.unit_mem) n)
    have hterms : ∀ t : Finset ι, i₀ ∉ t →
        (∑ f ∈ t, Matrix.of fun i j ↦
          coeffMatrix ζ (b f) i j • b f +
            CFC.sqrt (coeffMatrix ζ (b f) * coeffMatrix ζ (b f)) i j • e) ∈
          quantumConeHull (levelOneQuantumSet (hilbertCone e)) n := by
      intro t; induction t using Finset.induction_on with
      | empty =>
        intro _; rw [Finset.sum_empty]
        have h0 := hU_cone.opBimodule_mem (0 : Matrix (Fin 1) (Fin n) ℂ)
          (subset_quantumConeHull (levelOneQuantumSet (hilbertCone e)) 1
            (show (Matrix.of fun (_ _ : Fin 1) ↦ (0 : H)) ∈ levelOneQuantumSet (hilbertCone e) 1
              from hc.zero_mem))
        have h0eq : Matrix.opBimodule (0 : Matrix (Fin 1) (Fin n) ℂ)ᴴ
            (Matrix.of fun (_ _ : Fin 1) ↦ (0 : H)) (0 : Matrix (Fin 1) (Fin n) ℂ) =
            (0 : Matrix (Fin n) (Fin n) H) := by
          ext i j; simp [Matrix.opBimodule_apply]
        exact h0eq ▸ h0
      | insert a t ha ih =>
        intro hnot
        rw [Finset.sum_insert ha]
        have ha_ne : a ≠ i₀ := fun h ↦ hnot (h ▸ Finset.mem_insert_self a t)
        have hbf : b a ∈ closedUnitBallHermPerp e :=
          ⟨hb_star a, by rw [← hi₀]; exact b.orthonormal.2 ha_ne.symm,
            (b.orthonormal.1 a).le⟩
        exact hU_cone.add_mem
          (coeff_tensor_add_abs_mem_coneHull he_star he_norm hbf _ (hcoeff_herm a))
          (ih fun h ↦ hnot (Finset.mem_insert_of_mem h))
    have hsum_eq : (Matrix.of fun i j ↦ (∑ f ∈ s, coeffMatrix ζ (b f) i j • b f) +
        coeffMatrix ζ e i j • e) =
        (∑ f ∈ s, Matrix.of fun i j ↦ coeffMatrix ζ (b f) i j • b f +
          CFC.sqrt (coeffMatrix ζ (b f) * coeffMatrix ζ (b f)) i j • e) +
        (Matrix.of fun i j ↦ R i j • e) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, R, Matrix.sub_apply,
        sub_smul, Finset.sum_add_distrib, Finset.sum_smul]
      abel
    rw [hsum_eq]; exact hU_cone.add_mem (hterms s hs) hR_mem
  let F : Filter (Finset ι) := Filter.atTop
  let g : Finset ι → Matrix (Fin n) (Fin n) H := fun s ↦
    Matrix.of fun i j ↦ (∑ f ∈ s.erase i₀, coeffMatrix ζ (b f) i j • b f) + coeffMatrix ζ e i j • e
  have htend_norm : Filter.Tendsto g F (𝓝 ζ) := by
    have hpi : Filter.Tendsto (fun s (i : Fin n) (j : Fin n) ↦ g s i j) F
        (@nhds (Fin n → Fin n → H) Pi.topologicalSpace fun i j ↦ ζ i j) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      have hhas : HasSum (fun f : ι ↦ coeffMatrix ζ (b f) i j • b f) (ζ i j) := by
        simpa [coeffMatrix_apply, b.repr_apply_apply] using b.hasSum_repr (ζ i j)
      have hev : ∀ᶠ s : Finset ι in F, g s i j = ∑ f ∈ s, coeffMatrix ζ (b f) i j • b f :=
        Filter.eventually_atTop.mpr ⟨{i₀}, fun s hs ↦ by
          have hi₀_mem : i₀ ∈ s := hs (Finset.mem_singleton_self i₀)
          simp only [g, Matrix.of_apply, ← hi₀]
          rw [add_comm]
          exact Finset.add_sum_erase s (fun f : ι ↦ coeffMatrix ζ (b f) i j • b f) hi₀_mem⟩
      exact Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) hhas
    exact hpi
  let toWeakMat : Matrix (Fin n) (Fin n) H →
      Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing) :=
    fun M ↦ Matrix.of fun i j ↦ (M i j : WeakBilin hilbertPairing)
  have hcont_weak : Continuous toWeakMat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      WeakBilin.continuous_of_continuous_eval hilbertPairing
        (g := fun M : Matrix (Fin n) (Fin n) H ↦ (M i j : WeakBilin hilbertPairing))
        fun w ↦ show Continuous (fun M : Fin n → Fin n → H ↦ ⟪w.ofConj, M i j⟫_ℂ) from
          continuous_const.inner ((continuous_apply j).comp (continuous_apply i))
  exact (isClosed_maxQuantization hilbertPairing isDualStarPair_hilbertPairing
    isDualPair_hilbertPairing.1 (hilbertCone e) n).mem_of_tendsto
      (hcont_weak.continuousAt.tendsto.comp htend_norm)
      (Filter.Eventually.of_forall fun s ↦ hpartial_mem (s.erase i₀) (Finset.notMem_erase i₀ s))

/-- Absolutely convex hull `abc(S)` over `𝕜 ∈ {ℝ, ℂ}`: convex hull of the balanced hull of `S`. -/
def absConvexHull (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module ℝ E] [Module 𝕜 E]
    (S : Set E) : Set E :=
  convexHull ℝ (⋃ (c : 𝕜) (_ : ‖c‖ ≤ 1), (fun x : E ↦ c • x) '' S)

/-- Scalar polar `T^∘ = {x ∈ V | ∀ y ∈ T, ‖pair x y‖ ≤ 1}` in a dual pair `(V, W)`. -/
def scalarPolar {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (T : Set W) : Set V :=
  {x : V | ∀ y ∈ T, ‖pair x y‖ ≤ 1}

/-- Characterization of `abc({e} ∪ ball(H_h^e))` in `H_h`: `ζ = ζ₀ + r e` with
`‖ζ₀‖ + |r| ≤ 1`. -/
private lemma mem_absConvexHull_real_iff {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {ζ : H} :
    ζ ∈ absConvexHull ℝ ({e} ∪ closedUnitBallHermPerp e) ↔
      star ζ = ζ ∧ ‖projPerp e ζ‖ + |(⟪e, ζ⟫_ℂ).re| ≤ 1 := by
  let T : Set H := {x : H | star x = x ∧ ‖projPerp e x‖ + |(⟪e, x⟫_ℂ).re| ≤ 1}
  have hT_conv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨by rw [star_add, star_smul, star_trivial, hx.1, star_smul, star_trivial, hy.1], ?_⟩
    have hproj : projPerp e (a • x + b • y) = a • projPerp e x + b • projPerp e y := by
      rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
        Complex.coe_smul, Complex.coe_smul]
    have hre : (⟪e, a • x + b • y⟫_ℂ).re = a * (⟪e, x⟫_ℂ).re + b * (⟪e, y⟫_ℂ).re := by
      rw [inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right,
        inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [hproj, hre]
    calc ‖a • projPerp e x + b • projPerp e y‖ + |a * (⟪e, x⟫_ℂ).re + b * (⟪e, y⟫_ℂ).re|
        ≤ (‖a • projPerp e x‖ + ‖b • projPerp e y‖) +
          (|a * (⟪e, x⟫_ℂ).re| + |b * (⟪e, y⟫_ℂ).re|) :=
          add_le_add (norm_add_le _ _) (abs_add_le _ _)
      _ = a * (‖projPerp e x‖ + |(⟪e, x⟫_ℂ).re|) + b * (‖projPerp e y‖ + |(⟪e, y⟫_ℂ).re|) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith
  have hsub : (⋃ (c : ℝ) (_ : ‖c‖ ≤ 1),
      (fun x : H ↦ c • x) '' ({e} ∪ closedUnitBallHermPerp e)) ⊆ T := by
    rintro _ ⟨_, ⟨c, rfl⟩, ⟨_, ⟨hc, rfl⟩, x, hx, rfl⟩⟩
    rw [Real.norm_eq_abs] at hc
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff.mp hx]
      refine ⟨by rw [star_smul, star_trivial, he_star], ?_⟩
      have hproj : projPerp e (c • e) = 0 := by
        rw [← Complex.coe_smul, map_smul, projPerp_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          he_norm]; simp
      have hre : (⟪e, c • e⟫_ℂ).re = c := by
        rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
        simp
      rw [hproj, norm_zero, zero_add, hre]; exact hc
    · refine ⟨by rw [star_smul, star_trivial, hx.1], ?_⟩
      have hre : (⟪e, c • x⟫_ℂ).re = 0 := by
        rw [← Complex.coe_smul, inner_smul_right, hx.2.1, mul_zero, Complex.zero_re]
      have hproj : projPerp e (c • x) = c • x := by
        simp [projPerp_apply, ← Complex.coe_smul, hx.2.1]
      rw [hproj, hre, abs_zero, add_zero, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hc hx.2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  refine ⟨fun h ↦ convexHull_min hsub hT_conv h, fun ⟨hζ_star, hle⟩ ↦ ?_⟩
  let ζ₀ : H := projPerp e ζ
  let r : ℝ := (⟪e, ζ⟫_ℂ).re
  have hsplit : ζ = ζ₀ + r • e := by
    rw [← Complex.coe_smul, inner_eq_re_of_hermitian hζ_star he_star]; simp [ζ₀, projPerp_apply]
  let S₀ := ⋃ (c : ℝ) (_ : ‖c‖ ≤ 1), (fun x : H ↦ c • x) '' ({e} ∪ closedUnitBallHermPerp e)
  have he_mem : ∀ c : ℝ, |c| ≤ 1 → c • e ∈ S₀ := fun c hc ↦
    Set.mem_iUnion₂.mpr ⟨c, by rwa [Real.norm_eq_abs], e, Or.inl rfl, rfl⟩
  have h0_mem : (0 : H) ∈ S₀ := by simpa using he_mem 0 (by norm_num)
  by_cases hζ₀ : ‖ζ₀‖ = 0
  · have hζe : ζ = r • e := by rw [hsplit, norm_eq_zero.mp hζ₀, zero_add]
    rw [hζe]; exact subset_convexHull ℝ S₀ (he_mem r (by linarith))
  · have hpos : 0 < ‖ζ₀‖ := lt_of_le_of_ne (norm_nonneg ζ₀) (Ne.symm hζ₀)
    have hζ₀_p := projPerp_mem_hilbertHermPerp he_star he_norm hζ_star
    let u : H := ‖ζ₀‖⁻¹ • ζ₀
    have hu_mem : u ∈ S₀ := Set.mem_iUnion₂.mpr ⟨1, by norm_num, u, Or.inr
      ⟨by dsimp only [u]; rw [star_smul, star_trivial, hζ₀_p.1],
       by rw [show u = ((‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm,
         inner_smul_right, hζ₀_p.2, mul_zero],
       by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩,
      one_smul ℝ u⟩
    rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hrpos
    · have hr' : r = 0 := abs_eq_zero.mp hr0.symm
      have hcomb : ζ = ‖ζ₀‖ • u + (1 - ‖ζ₀‖) • (0 : H) := by
        rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, hsplit, hr',
          zero_smul, add_zero]
      rw [hcomb]
      exact (convex_convexHull ℝ S₀) (subset_convexHull ℝ S₀ hu_mem) (subset_convexHull ℝ S₀ h0_mem)
        hpos.le (by linarith) (by ring)
    · let sgn : ℝ := if 0 ≤ r then 1 else -1
      have hsgn_abs : |sgn| ≤ 1 := by by_cases h : 0 ≤ r <;> simp [sgn, h]
      have hsgn_mul : |r| * sgn = r := by
        by_cases h : 0 ≤ r
        · simp [sgn, h, abs_of_nonneg h]
        · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]
      let a : ℝ := ‖ζ₀‖; let b : ℝ := |r|; let d : ℝ := 1 - a - b
      have hcomb : ζ = a • u + (1 - a) • ((b / (1 - a)) • (sgn • e) + (d / (1 - a)) • (0 : H)) := by
        have h1a : 1 - a ≠ 0 := by linarith
        dsimp only [a, b, u]
        rw [smul_zero, add_zero, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ h1a,
          hsgn_mul, mul_inv_cancel₀ hpos.ne', one_smul, hsplit]
      have h1a_pos : 0 < 1 - a := by linarith
      have hinner_conv : (b / (1 - a)) • (sgn • e) + (d / (1 - a)) • (0 : H) ∈ convexHull ℝ S₀ :=
        (convex_convexHull ℝ S₀) (subset_convexHull ℝ S₀ (he_mem sgn hsgn_abs))
          (subset_convexHull ℝ S₀ h0_mem) (div_nonneg hrpos.le h1a_pos.le)
          (div_nonneg (by linarith) h1a_pos.le) (by field_simp [h1a_pos.ne']; ring)
      rw [hcomb]
      exact (convex_convexHull ℝ S₀) (subset_convexHull ℝ S₀ hu_mem) hinner_conv
        hpos.le h1a_pos.le (by ring)

/-- **Corollary `\label{corabsIn}` (Hermitian part, lines 1582–1585)**:
`S(c)^∘ ∩ H_h = abc({e} ∪ ball(H_h^e))`. -/
theorem corabsIn_herm {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    scalarPolar hilbertPairing (pairedStateSpace hilbertPairing e (hilbertCone e)) ∩
      (hermitianSubspace H : Set H) =
      absConvexHull ℝ ({e} ∪ closedUnitBallHermPerp e) := by
  ext ζ
  rw [Set.mem_inter_iff, SetLike.mem_coe, mem_hermitianSubspace_iff,
    mem_absConvexHull_real_iff he_star he_norm]
  constructor
  · rintro ⟨hpol, hζ_star⟩
    refine ⟨hζ_star, ?_⟩
    let ζ₀ : H := projPerp e ζ
    have he_mem : toConj e ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
      rw [hilbertCone_pairedStateSpace_eq he_star he_norm]
      exact ⟨0, ⟨star_zero H, inner_zero_right e, by simp⟩, by simp⟩
    have hr_le : |(⟪e, ζ⟫_ℂ).re| ≤ 1 := by
      have h1 := hpol (toConj e) he_mem
      rw [hilbertPairing_apply, ofConj_toConj, ← inner_eq_re_of_hermitian hζ_star he_star,
        Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    by_cases h0 : ‖ζ₀‖ = 0
    · linarith
    · have hpos : 0 < ‖ζ₀‖ := lt_of_le_of_ne (norm_nonneg ζ₀) (Ne.symm h0)
      have hζ₀_p := projPerp_mem_hilbertHermPerp he_star he_norm hζ_star
      have hbd : ∀ s : ℝ, |s| ≤ 1 → |(⟪e, ζ⟫_ℂ).re + s * ‖ζ₀‖| ≤ 1 := fun s hs ↦ by
        let η₀ : H := (s * ‖ζ₀‖⁻¹) • ζ₀
        have hη₀ : η₀ ∈ closedUnitBallHermPerp e := by
          refine ⟨by dsimp only [η₀]; rw [star_smul, star_trivial, hζ₀_p.1],
            by rw [show η₀ = ((s * ‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm,
              inner_smul_right, hζ₀_p.2, mul_zero], ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_assoc,
            inv_mul_cancel₀ hpos.ne', mul_one]; exact hs
        have hw : toConj (η₀ + e) ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := by
          rw [hilbertCone_pairedStateSpace_eq he_star he_norm]; exact ⟨η₀, hη₀, rfl⟩
        have h1 := hpol _ hw
        have hval : hilbertPairing ζ (toConj (η₀ + e)) =
            (((⟪e, ζ⟫_ℂ).re + s * ‖ζ₀‖ : ℝ) : ℂ) := by
          have hζ_split : ζ = ζ₀ + ((⟪e, ζ⟫_ℂ).re : ℂ) • e := by
            rw [inner_eq_re_of_hermitian hζ_star he_star]; simp [ζ₀, projPerp_apply]
          simp only [hilbertPairing_apply, ofConj_toConj]
          conv_lhs => rw [hζ_split]
          rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_projPerp_eq_zero he_norm ζ, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
          have hperp : ⟪η₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hη₀.2.1, map_zero]
          rw [hperp, mul_zero, zero_add, add_zero,
            show η₀ = ((s * ‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀ from (Complex.coe_smul _ _).symm,
            inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          push_cast
          simp only [RCLike.ofReal_eq_complex_ofReal]
          have hne : (‖ζ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
          field_simp [hne]; ring
        rw [hval, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
      have hp := hbd 1 (by norm_num); have hm := hbd (-1) (by norm_num)
      rw [abs_le] at hp hm; rcases le_total 0 (⟪e, ζ⟫_ℂ).re with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
  · rintro ⟨hζ_star, hle⟩
    refine ⟨fun w hw ↦ ?_, hζ_star⟩
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw
    obtain ⟨η₀, hη₀, rfl⟩ := hw
    have hζ_split : ζ = projPerp e ζ + ((⟪e, ζ⟫_ℂ).re : ℂ) • e := by
      rw [inner_eq_re_of_hermitian hζ_star he_star]; simp [projPerp_apply]
    have hval : hilbertPairing ζ (toConj (η₀ + e)) =
        ⟪η₀, projPerp e ζ⟫_ℂ + ((⟪e, ζ⟫_ℂ).re : ℂ) := by
      simp only [hilbertPairing_apply, ofConj_toConj]
      conv_lhs => rw [hζ_split]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_projPerp_eq_zero he_norm ζ, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
      have h0 : ⟪η₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hη₀.2.1, map_zero]
      simp [h0]
    rw [hval]
    calc ‖⟪η₀, projPerp e ζ⟫_ℂ + ((⟪e, ζ⟫_ℂ).re : ℂ)‖
        ≤ ‖⟪η₀, projPerp e ζ⟫_ℂ‖ + ‖((⟪e, ζ⟫_ℂ).re : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖η₀‖ * ‖projPerp e ζ‖ + |(⟪e, ζ⟫_ℂ).re| := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add (norm_inner_le_norm _ _) le_rfl
      _ ≤ 1 * ‖projPerp e ζ‖ + |(⟪e, ζ⟫_ℂ).re| :=
          add_le_add (mul_le_mul_of_nonneg_right hη₀.2.2 (norm_nonneg _)) le_rfl
      _ ≤ 1 := by linarith

/-- **Corollary `\label{corabsIn}` (complex inclusions, lines 1585–1590)**:
`abc({e} ∪ ball(H^e)) ⊆ S(c)^∘ ⊆ 2 • abc({e} ∪ ball(H_h^e))`. -/
theorem corabsIn {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    absConvexHull ℂ ({e} ∪ closedUnitBallPerp e) ⊆
      scalarPolar hilbertPairing (pairedStateSpace hilbertPairing e (hilbertCone e)) ∧
    scalarPolar hilbertPairing (pairedStateSpace hilbertPairing e (hilbertCone e)) ⊆
      (2 : ℝ) • absConvexHull ℂ ({e} ∪ closedUnitBallHermPerp e) := by
  have hpol_conv : Convex ℝ
      (scalarPolar hilbertPairing (pairedStateSpace hilbertPairing e (hilbertCone e))) := by
    intro x hx y hy a b ha hb hab w hw
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    calc ‖(a : ℂ) • hilbertPairing x w + (b : ℂ) • hilbertPairing y w‖
        ≤ ‖(a : ℂ) • hilbertPairing x w‖ + ‖(b : ℂ) • hilbertPairing y w‖ := norm_add_le _ _
      _ = a * ‖hilbertPairing x w‖ + b * ‖hilbertPairing y w‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx w hw) ha)
          (mul_le_mul_of_nonneg_left (hy w hw) hb)
      _ = 1 := by linarith
  constructor
  · refine convexHull_min ?_ hpol_conv
    rintro _ ⟨_, ⟨c, rfl⟩, ⟨_, ⟨hc, rfl⟩, x, hx, rfl⟩⟩ w hw
    rw [hilbertCone_pairedStateSpace_eq he_star he_norm] at hw
    obtain ⟨η₀, hη₀, rfl⟩ := hw
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul]
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff.mp hx]
      have h1 : hilbertPairing e (toConj (η₀ + e)) = 1 := by
        simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]
        have h0 : ⟪η₀, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hη₀.2.1, map_zero]
        simp [h0]
      rw [h1, norm_one, mul_one]; exact hc
    · simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left, hx.1, add_zero]
      calc ‖c‖ * ‖⟪η₀, x⟫_ℂ‖ ≤ 1 * (‖η₀‖ * ‖x‖) :=
            mul_le_mul hc (norm_inner_le_norm _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul hη₀.2.2 hx.2 (norm_nonneg _) zero_le_one) zero_le_one
        _ = 1 := by ring
  · intro ζ hζ
    have hre_pol : realPart ζ ∈
        scalarPolar hilbertPairing
          (pairedStateSpace hilbertPairing e (hilbertCone e)) := fun w hw ↦ by
      have hw_star : star w = w :=
        pairedStateSpace_star_eq isDualStarPair_hilbertPairing
          isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone he_star he_norm) hw
      have hval : hilbertPairing (realPart ζ) w = ((hilbertPairing ζ w).re : ℂ) := by
        rw [realPart_apply, ← Complex.coe_smul, map_smul, map_add, LinearMap.smul_apply,
          LinearMap.add_apply, hilbertPairing_star, hw_star]
        set z : ℂ := hilbertPairing ζ w
        apply Complex.ext
        · simp; ring
        · simp
      rw [hval, Complex.norm_real]
      exact (Complex.abs_re_le_norm _).trans (hζ w hw)
    have him_pol : imaginaryPart ζ ∈
        scalarPolar hilbertPairing
          (pairedStateSpace hilbertPairing e (hilbertCone e)) := fun w hw ↦ by
      have hw_star : star w = w :=
        pairedStateSpace_star_eq isDualStarPair_hilbertPairing
          isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone he_star he_norm) hw
      have hval : hilbertPairing (imaginaryPart ζ) w = ((hilbertPairing ζ w).im : ℂ) := by
        rw [imaginaryPart_apply, ← Complex.coe_smul, map_smul, map_smul, map_sub,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          hilbertPairing_star, hw_star]
        set z : ℂ := hilbertPairing ζ w
        apply Complex.ext
        · simp; ring
        · simp
      rw [hval, Complex.norm_real]
      exact (Complex.abs_im_le_norm _).trans (hζ w hw)
    have hre_abc : realPart ζ ∈ absConvexHull ℝ ({e} ∪ closedUnitBallHermPerp e) :=
      (corabsIn_herm he_star he_norm) ▸ ⟨hre_pol, realPart_mem_hermitianSubspace ζ⟩
    have him_abc : imaginaryPart ζ ∈ absConvexHull ℝ ({e} ∪ closedUnitBallHermPerp e) :=
      (corabsIn_herm he_star he_norm) ▸ ⟨him_pol, imaginaryPart_mem_hermitianSubspace ζ⟩
    let SC := ⋃ (c : ℂ) (_ : ‖c‖ ≤ 1), (fun x : H ↦ c • x) '' ({e} ∪ closedUnitBallHermPerp e)
    have hR_sub_C : absConvexHull ℝ ({e} ∪ closedUnitBallHermPerp e) ⊆
        absConvexHull ℂ ({e} ∪ closedUnitBallHermPerp e) :=
      convexHull_mono fun x hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨r, hr, y, hy, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨(r : ℂ), by simpa using hr, y, hy, Complex.coe_smul r y⟩
    have him_I : Complex.I • imaginaryPart ζ ∈
        absConvexHull ℂ ({e} ∪ closedUnitBallHermPerp e) := by
      have hmap := LinearMap.image_convexHull (f := (Complex.I • LinearMap.id : H →ₗ[ℝ] H))
        (⋃ (c : ℂ) (_ : ‖c‖ ≤ 1), (fun x : H ↦ c • x) '' ({e} ∪ closedUnitBallHermPerp e))
      have hsubI : (Complex.I • LinearMap.id : H →ₗ[ℝ] H) '' SC ⊆ SC := by
        rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, ⟨_, ⟨hc, rfl⟩, y, hy, rfl⟩⟩, rfl⟩
        refine Set.mem_iUnion₂.mpr
          ⟨Complex.I * c, by rw [norm_mul, Complex.norm_I, one_mul]; exact hc, y, hy, ?_⟩
        change (Complex.I * c) • y = Complex.I • (c • y); rw [mul_smul]
      exact convexHull_mono hsubI (hmap ▸ ⟨imaginaryPart ζ, hR_sub_C him_abc, rfl⟩)
    refine ⟨(2 : ℝ)⁻¹ • realPart ζ + (2 : ℝ)⁻¹ • (Complex.I • imaginaryPart ζ),
      (convex_convexHull ℝ SC) (hR_sub_C hre_abc) him_I (by norm_num) (by norm_num) (by norm_num),
      ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul,
      realPart_add_I_smul_imaginaryPart]

end PropOKE21AndCorollaries

/-! ### 4. Quadratic-Form Characterization of `min c` and Theorem `tmax32` (Section 3.4) -/

section MinMaxDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

/-- First part of **Proposition `\label{pmin11}`** (lines 1697–1720):
`ζ ∈ min c ∩ M_n(H)_h` iff `ζᴴ = ζ` and `a^* ζ a ∈ c` (equivalently
`‖a^* ζ a‖ ≤ √2 (a^* ζ a, e)`) for every column vector `a ∈ M_{n,1}(ℂ)`. -/
theorem pmin11_quadratic {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) {n : ℕ}
    (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ minQuantization hilbertPairing e (hilbertCone e) n ↔
      ζᴴ = ζ ∧ ∀ a : Matrix (Fin n) (Fin 1) ℂ, (Matrix.opBimodule aᴴ ζ a) 0 0 ∈ hilbertCone e := by
  rw [mem_minQuantization_iff]
  refine and_congr_right fun hζ ↦ ?_
  have hquad : ∀ (w : ConjHilbert H) (a : Matrix (Fin n) (Fin 1) ℂ),
      star (fun i ↦ a i 0) ⬝ᵥ ((Matrix.of fun i j ↦ hilbertPairing (ζ i j) w) *ᵥ fun i ↦ a i 0) =
        hilbertPairing ((Matrix.opBimodule aᴴ ζ a) 0 0) w := fun w a ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
      Matrix.opBimodule_apply, Matrix.conjTranspose_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hherm_a : ∀ a : Matrix (Fin n) (Fin 1) ℂ,
      star ((Matrix.opBimodule aᴴ ζ a) 0 0) = (Matrix.opBimodule aᴴ ζ a) 0 0 := fun a ↦ by
    have h := opBimodule_conjTranspose_isHermitian a hζ
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) H ↦ M 0 0) h
  constructor
  · intro hpos a
    rw [remDPC he_star he_norm]
    refine ⟨hherm_a a, fun w hw ↦ ?_⟩
    rw [← hquad w a]
    exact (hpos w hw).dotProduct_mulVec_nonneg (fun i ↦ a i 0)
  · intro hcone w hw
    have hw_star : star w = w :=
      pairedStateSpace_star_eq isDualStarPair_hilbertPairing
        isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone he_star he_norm) hw
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have hij : star (ζ j i) = ζ i j := congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i j) hζ
      rw [← hij, hilbertPairing_star, hw_star]
    · let a : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ v i
      simpa [a] using (hquad w a).symm ▸ hw.2 _ (hcone a)

/-- **Theorem `\label{tmax32}`** (lines 1853–1872): polar duality between `min` and `max`
quantizations of `hilbertCone e`:
`(max \overline{c})^⊞ = min c` and `(min \overline{c})^⊞ = max c`. -/
theorem tmax32 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    quantumPolar hilbertPairing.flip
      (maxQuantization hilbertPairing.flip (hilbertCone (toConj e))) =
        minQuantization hilbertPairing e (hilbertCone e) ∧
    quantumPolar hilbertPairing.flip
      (minQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e))) =
        maxQuantization hilbertPairing (hilbertCone e) := by
  have ⟨_, hmin_cbar, _, hmax_cbar⟩ := cormincbar he_star he_norm
  have hpol3 : quantumPolar hilbertPairing.flip
      (quantumPolar hilbertPairing
        (quantumPolar hilbertPairing.flip
          (levelOneQuantumSet (pairedStateSpace hilbertPairing e (hilbertCone e))))) =
      quantumPolar hilbertPairing.flip
        (levelOneQuantumSet (pairedStateSpace hilbertPairing e (hilbertCone e))) := by
    have hclosed := isClosed_minQuantization hilbertPairing isDualStarPair_hilbertPairing
      isDualPair_hilbertPairing.1 e (hilbertCone e)
    have hcone := isQuantumCone_minQuantization hilbertPairing e (hilbertCone e)
    have hu := (isUnitalQuantumCone_minQuantization hilbertPairing
      (isUnitalCone_hilbertCone he_star he_norm)).unit_mem_level 1
    have hne : ∃ n, (minQuantization hilbertPairing e (hilbertCone e) n).Nonempty :=
      ⟨1, Matrix.of fun _ _ ↦ e, by
        simpa [show Matrix.diagonal (fun _ : Fin 1 ↦ e) = Matrix.of fun _ _ ↦ e by
          ext i j; fin_cases i; fin_cases j; simp] using hu⟩
    exact t1_bipolar isDualStarPair_hilbertPairing hcone hclosed hne
  refine ⟨by rw [hmax_cbar]; exact hpol3, by rw [hmin_cbar]; rfl⟩

end MinMaxDuality

end

end Papers.arxiv_1811_01170

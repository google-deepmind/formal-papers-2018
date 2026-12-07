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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_1811_01170.HilbertDominantPoint
public import Papers.arxiv_1811_01170.PositiveMapsHilbert
public import Papers.arxiv_1811_01170.SeparableNuclearMorphisms

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Applications: Paulsen–Todorov–Tomforde Problem, `ℓ²(2)`, and `HS_n` (Sections 4.6–4.8)

Formalization of Sections 4.6–4.8 (`main.tex` lines 3858–4286) of
Anar Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170v2`).

## Main declarations

* Section 4.6 (`\label{lemTminmax}`, `\label{tSEP1}`):
  * `swapUnitary`, `conjSwapUnitary`: the Hermitian-basis swap unitary exchanging `u = b i_u` and
    `e = b i_e`, together with its algebraic, self-adjoint, involutive, isometric, and `*`-linear
    properties.
  * `lemTminmax`: bijection of unital cones, dual state spaces, `min`, and `max` quantizations
    under `swapUnitary`.
  * `IsSeparableHilbertMap`, `IsSeparableHilbertMap.isCompactOperator`,
    `IsSeparableHilbertMap.amplification_subset_maxQuantization`, `tSEP1`: separable morphisms
    between unital Hilbert `*`-spaces are automatically compact and `min → max` matrix positive;
    consequently `swapUnitary` is never separable on an infinite-dimensional Hilbert space.
* Section 4.7 (`\label{lemFDC1}`, `\label{propFDC1}`, Corollaries at lines 4177 and 4190):
  * `ell2Unit`, `ell2Second`, `linfPosCone`, `ell2ToLinf3`, `ell2PosExt`, `lemFDC1`:
    characterization of the cone of `ℓ²(2)` via `ε₁, ε₁ ± ε₂`, order embedding into `ℓ∞(3)`, and
    unital positive extension to any unital ordered `*`-space.
  * `propFDC1`: every unital positive map `ℓ²(2) → (H, e)` is automatically separable and
    `min → max` matrix positive.
  * `ell2Two_minQuantization_eq_maxQuantization`: uniqueness of quantization `min = max` for
    `ℓ²(2)` (Corollary at line 4177).
  * `continuousMap_to_ell2Two_isSeparable`: every unital positive map `C(X) → ℓ²(2)` is
    automatically separable (Corollary at line 4190).
* Section 4.8 (`HS_n`, Proposition at line 4226, Remark at line 4268):
  * `HilbertSchmidtMat`, `hsMatCone`: the `n × n` matrix space `HS_n` with normalized trace inner
    product `⟪y, x⟫_ℂ = (n : ℂ)⁻¹ * (x * yᴴ).trace` and its unital Hilbert–Schmidt cone `HS_n^+`.
  * `mem_hsMatCone_iff_posSemidef_of_lt_three`: `HS_n^+ = M_n^+` for `n < 3` (`n = 1, 2`).
  * `exists_mem_hsMatCone_not_posSemidef`: strictness `HS_n^+ ≠ M_n^+` for every `n ≥ 3`.

## Source correspondence

* `main.tex`, Section 4.6 (lines 3858–4018), Section 4.7
  (lines 4020–4202), and Section 4.8 (lines 4203–4286).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory Set Filter
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Section 4.6: Paulsen–Todorov–Tomforde Problem (`lemTminmax`, `tSEP1`) -/

section PaulsenTodorovTomforde

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Swap unitary operator `T ∈ B(H)` exchanging two basis elements `u = b i_u` and `e = b i_e`
and fixing all remaining basis vectors (`main.tex` lines 3863–3867):
`T ζ = ζ + (⟪e, ζ⟫_ℂ - ⟪u, ζ⟫_ℂ) • u + (⟪u, ζ⟫_ℂ - ⟪e, ζ⟫_ℂ) • e`. -/
def swapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H +
    (innerSL ℂ (b i_e) - innerSL ℂ (b i_u)).smulRight (b i_u) +
    (innerSL ℂ (b i_u) - innerSL ℂ (b i_e)).smulRight (b i_e)

theorem swapUnitary_def (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    swapUnitary b i_u i_e =
      ContinuousLinearMap.id ℂ H +
        (innerSL ℂ (b i_e) - innerSL ℂ (b i_u)).smulRight (b i_u) +
        (innerSL ℂ (b i_u) - innerSL ℂ (b i_e)).smulRight (b i_e) := rfl

theorem swapUnitary_apply (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (ζ : H) :
    swapUnitary b i_u i_e ζ =
      ζ + (⟪b i_e, ζ⟫_ℂ - ⟪b i_u, ζ⟫_ℂ) • b i_u +
        (⟪b i_u, ζ⟫_ℂ - ⟪b i_e, ζ⟫_ℂ) • b i_e := rfl

theorem swapUnitary_symm (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    swapUnitary b i_u i_e = swapUnitary b i_e i_u := by
  ext ζ; simp only [swapUnitary_apply]; abel

theorem swapUnitary_apply_left (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    swapUnitary b i_u i_e (b i_u) = b i_e := by
  rw [swapUnitary_apply]
  by_cases h : i_u = i_e
  · subst h; simp
  · rw [b.orthonormal.2 (Ne.symm h), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 i_u]
    simp

theorem swapUnitary_apply_right (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    swapUnitary b i_u i_e (b i_e) = b i_u := by
  rw [swapUnitary_symm]; exact swapUnitary_apply_left b i_e i_u

theorem swapUnitary_apply_of_ne (b : HilbertBasis ι ℂ H) {i_u i_e i : ι}
    (hu : i ≠ i_u) (he : i ≠ i_e) : swapUnitary b i_u i_e (b i) = b i := by
  rw [swapUnitary_apply, b.orthonormal.2 (Ne.symm hu), b.orthonormal.2 (Ne.symm he)]
  simp

theorem inner_swapUnitary_left (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (ζ η : H) :
    ⟪swapUnitary b i_u i_e ζ, η⟫_ℂ = ⟪ζ, swapUnitary b i_u i_e η⟫_ℂ := by
  simp only [swapUnitary_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_sub, inner_conj_symm]
  ring

theorem inner_left_swapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (ζ : H) :
    ⟪b i_u, swapUnitary b i_u i_e ζ⟫_ℂ = ⟪b i_e, ζ⟫_ℂ := by
  rw [← inner_swapUnitary_left, swapUnitary_apply_left]

theorem inner_right_swapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (ζ : H) :
    ⟪b i_e, swapUnitary b i_u i_e ζ⟫_ℂ = ⟪b i_u, ζ⟫_ℂ := by
  rw [← inner_swapUnitary_left, swapUnitary_apply_right]

theorem swapUnitary_apply_self (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (ζ : H) :
    swapUnitary b i_u i_e (swapUnitary b i_u i_e ζ) = ζ := by
  rw [swapUnitary_apply, inner_left_swapUnitary, inner_right_swapUnitary, swapUnitary_apply]
  module

theorem swapUnitary_comp_self (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    (swapUnitary b i_u i_e).comp (swapUnitary b i_u i_e) = 1 :=
  ContinuousLinearMap.ext (swapUnitary_apply_self b i_u i_e)

theorem swapUnitary_adjoint [CompleteSpace H] (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    (swapUnitary b i_u i_e).adjoint = swapUnitary b i_u i_e := by
  refine ContinuousLinearMap.ext fun ζ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_swapUnitary_left]

theorem norm_swapUnitary_apply (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (ζ : H) :
    ‖swapUnitary b i_u i_e ζ‖ = ‖ζ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_swapUnitary_left, swapUnitary_apply_self]

theorem isometry_swapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    Isometry (swapUnitary b i_u i_e) :=
  AddMonoidHomClass.isometry_of_norm (swapUnitary b i_u i_e) (norm_swapUnitary_apply b i_u i_e)

theorem bijective_swapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    Function.Bijective (swapUnitary b i_u i_e) :=
  Function.Involutive.bijective (swapUnitary_apply_self b i_u i_e)

theorem swapUnitary_map_star [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) (ζ : H) :
    swapUnitary b i_u i_e (star ζ) = star (swapUnitary b i_u i_e ζ) := by
  simp only [swapUnitary_apply, star_add, star_smul, star_sub, hb_star,
    inner_hermitianBasis_star b hb_star]

/-- Dual operator `\overline{T} : \overline{H} →ₗ[ℂ] \overline{H}` induced by `swapUnitary`
(`main.tex` lines 3885–3889). -/
def conjSwapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    ConjHilbert H →ₗ[ℂ] ConjHilbert H where
  toFun w := toConj (swapUnitary b i_u i_e w.ofConj)
  map_add' w₁ w₂ := ConjHilbert.ext (by simp only [ofConj_add, ofConj_toConj, map_add])
  map_smul' c w := by
    change toConj (swapUnitary b i_u i_e (star c • w.ofConj)) =
      c • toConj (swapUnitary b i_u i_e w.ofConj)
    rw [map_smul, toConj_smul, star_star]

theorem conjSwapUnitary_def (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (w : ConjHilbert H) :
    conjSwapUnitary b i_u i_e w = toConj (swapUnitary b i_u i_e w.ofConj) := rfl

@[simp] theorem conjSwapUnitary_apply (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (w : ConjHilbert H) :
    conjSwapUnitary b i_u i_e w = toConj (swapUnitary b i_u i_e w.ofConj) := rfl

theorem conjSwapUnitary_symm (b : HilbertBasis ι ℂ H) (i_u i_e : ι) :
    conjSwapUnitary b i_u i_e = conjSwapUnitary b i_e i_u :=
  LinearMap.ext fun w ↦ by simp [swapUnitary_symm]

theorem conjSwapUnitary_apply_self (b : HilbertBasis ι ℂ H) (i_u i_e : ι) (w : ConjHilbert H) :
    conjSwapUnitary b i_u i_e (conjSwapUnitary b i_u i_e w) = w :=
  ConjHilbert.ext (by simp [swapUnitary_apply_self])

theorem hilbertPairing_swapUnitary (b : HilbertBasis ι ℂ H) (i_u i_e : ι)
    (ζ : H) (w : ConjHilbert H) :
    hilbertPairing (swapUnitary b i_u i_e ζ) w =
      hilbertPairing ζ (conjSwapUnitary b i_u i_e w) := by
  simp only [hilbertPairing_apply, conjSwapUnitary_apply, ofConj_toConj]
  exact (inner_swapUnitary_left b i_u i_e w.ofConj ζ).symm

section LemmaTMinMax

variable [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

theorem conjSwapUnitary_map_star (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i)
    (i_u i_e : ι) (w : ConjHilbert H) :
    conjSwapUnitary b i_u i_e (star w) = star (conjSwapUnitary b i_u i_e w) :=
  ConjHilbert.ext (by
    simpa [conjSwapUnitary_apply] using swapUnitary_map_star b hb_star i_u i_e w.ofConj)

theorem swapUnitary_mem_hilbertCone (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i)
    (i_u i_e : ι) {ζ : H} (hζ : ζ ∈ hilbertCone (b i_u)) :
    swapUnitary b i_u i_e ζ ∈ hilbertCone (b i_e) := by
  rw [mem_hilbertCone_iff] at hζ ⊢
  refine ⟨by rw [← swapUnitary_map_star b hb_star, hζ.1], ?_⟩
  rw [norm_swapUnitary_apply, inner_right_swapUnitary]
  exact hζ.2

theorem swapUnitary_image_hilbertCone (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i)
    (i_u i_e : ι) : swapUnitary b i_u i_e '' hilbertCone (b i_u) = hilbertCone (b i_e) := by
  ext η; refine ⟨?_, fun hη ↦ ⟨swapUnitary b i_u i_e η, ?_, swapUnitary_apply_self _ _ _ _⟩⟩
  · rintro ⟨ζ, hζ, rfl⟩; exact swapUnitary_mem_hilbertCone b hb_star i_u i_e hζ
  · rw [swapUnitary_symm]; exact swapUnitary_mem_hilbertCone b hb_star i_e i_u hη

theorem conjSwapUnitary_image_pairedStateSpace (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) :
    conjSwapUnitary b i_u i_e ''
        pairedStateSpace hilbertPairing (b i_e) (hilbertCone (b i_e)) =
      pairedStateSpace hilbertPairing (b i_u) (hilbertCone (b i_u)) := by
  have hsub : ∀ j₁ j₂ : ι, ∀ w ∈ pairedStateSpace hilbertPairing (b j₂) (hilbertCone (b j₂)),
      conjSwapUnitary b j₁ j₂ w ∈ pairedStateSpace hilbertPairing (b j₁) (hilbertCone (b j₁)) :=
    fun j₁ j₂ w hw ↦ ⟨by
        rw [← hilbertPairing_swapUnitary, swapUnitary_apply_left]; exact hw.1,
      fun ζ hζ ↦ by
        rw [← hilbertPairing_swapUnitary]
        exact hw.2 _ (swapUnitary_mem_hilbertCone b hb_star j₁ j₂ hζ)⟩
  ext w; refine ⟨?_, fun hw ↦ ⟨conjSwapUnitary b i_u i_e w, ?_,
      conjSwapUnitary_apply_self _ _ _ _⟩⟩
  · rintro ⟨v, hv, rfl⟩; exact hsub i_u i_e v hv
  · rw [conjSwapUnitary_symm]; exact hsub i_e i_u w hw

theorem conjSwapUnitary_image_hilbertCone_toConj (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) :
    conjSwapUnitary b i_u i_e '' hilbertCone (toConj (b i_u)) = hilbertCone (toConj (b i_e)) := by
  ext w; simp only [Set.mem_image, mem_hilbertCone_toConj_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa using swapUnitary_mem_hilbertCone b hb_star i_u i_e hv
  · intro hw
    refine ⟨conjSwapUnitary b i_u i_e w, ?_, conjSwapUnitary_apply_self _ _ _ _⟩
    simpa [swapUnitary_symm] using swapUnitary_mem_hilbertCone b hb_star i_e i_u hw

theorem swapUnitary_image_pairedStateSpace_flip (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) :
    swapUnitary b i_u i_e ''
        pairedStateSpace hilbertPairing.flip (toConj (b i_e)) (hilbertCone (toConj (b i_e))) =
      pairedStateSpace hilbertPairing.flip (toConj (b i_u)) (hilbertCone (toConj (b i_u))) := by
  have hsub : ∀ j₁ j₂ : ι,
      ∀ ζ ∈ pairedStateSpace hilbertPairing.flip (toConj (b j₂)) (hilbertCone (toConj (b j₂))),
      swapUnitary b j₁ j₂ ζ ∈
        pairedStateSpace hilbertPairing.flip (toConj (b j₁)) (hilbertCone (toConj (b j₁))) :=
    fun j₁ j₂ ζ hζ ↦ ⟨by
        change hilbertPairing (swapUnitary b j₁ j₂ ζ) (toConj (b j₁)) = 1
        rw [hilbertPairing_swapUnitary, conjSwapUnitary_apply, ofConj_toConj,
          swapUnitary_apply_left]; exact hζ.1,
      fun w hw ↦ by
        change 0 ≤ hilbertPairing (swapUnitary b j₁ j₂ ζ) w
        rw [hilbertPairing_swapUnitary]
        have hw' : conjSwapUnitary b j₁ j₂ w ∈ hilbertCone (toConj (b j₂)) := by
          rw [← conjSwapUnitary_image_hilbertCone_toConj b hb_star j₁ j₂]; exact ⟨w, hw, rfl⟩
        exact hζ.2 _ hw'⟩
  ext ζ; refine ⟨?_, fun hζ ↦ ⟨swapUnitary b i_u i_e ζ, ?_, swapUnitary_apply_self _ _ _ _⟩⟩
  · rintro ⟨η, hη, rfl⟩; exact hsub i_u i_e η hη
  · rw [swapUnitary_symm]; exact hsub i_e i_u ζ hζ

theorem swapUnitary_image_minQuantization (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) (n : ℕ) :
    (fun M : Matrix (Fin n) (Fin n) H ↦ M.map (swapUnitary b i_u i_e)) ''
        minQuantization hilbertPairing (b i_u) (hilbertCone (b i_u)) n =
      minQuantization hilbertPairing (b i_e) (hilbertCone (b i_e)) n := by
  have hsub : ∀ j₁ j₂ : ι,
      QuantumSet.map (swapUnitary b j₁ j₂).toLinearMap
        (minQuantization hilbertPairing (b j₁) (hilbertCone (b j₁))) ⊆q
        minQuantization hilbertPairing (b j₂) (hilbertCone (b j₂)) := fun j₁ j₂ ↦ by
    rw [minQuantization_def, minQuantization_def]
    refine lDualM_right_paired (swapUnitary b j₁ j₂).toLinearMap
      (swapUnitary_map_star b hb_star j₁ j₂) (conjSwapUnitary b j₁ j₂)
      (hilbertPairing_swapUnitary b j₁ j₂) ?_
    rintro m _ ⟨M, hM, rfl⟩
    by_cases hm : m = 1
    · subst hm; rw [mem_levelOneQuantumSet_one] at hM ⊢
      dsimp only; rw [Matrix.map_apply, ← conjSwapUnitary_image_pairedStateSpace b hb_star j₁ j₂]
      exact ⟨M 0 0, hM, rfl⟩
    · rw [levelOneQuantumSet_of_ne_one _ hm] at hM; exact hM.elim
  ext M; refine ⟨?_, fun hM ↦ ⟨M.map (swapUnitary b i_u i_e), ?_, by
      ext i j; simp [swapUnitary_apply_self]⟩⟩
  · rintro ⟨N, hN, rfl⟩; exact hsub i_u i_e n ⟨N, hN, rfl⟩
  · have h := hsub i_e i_u n ⟨M, hM, rfl⟩
    simpa [swapUnitary_symm b i_u i_e] using h

theorem swapUnitary_image_maxQuantization (b : HilbertBasis ι ℂ H)
    (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) (n : ℕ) :
    (fun M : Matrix (Fin n) (Fin n) H ↦ M.map (swapUnitary b i_u i_e)) ''
        maxQuantization hilbertPairing (hilbertCone (b i_u)) n =
      maxQuantization hilbertPairing (hilbertCone (b i_e)) n := by
  have hmin_conj : ∀ j₁ j₂ : ι,
      QuantumSet.map (conjSwapUnitary b j₁ j₂)
        (minQuantization hilbertPairing.flip (toConj (b j₂)) (hilbertCone (toConj (b j₂)))) ⊆q
        minQuantization hilbertPairing.flip (toConj (b j₁)) (hilbertCone (toConj (b j₁))) :=
    fun j₁ j₂ ↦ by
      rw [minQuantization_def, minQuantization_def]
      refine lDualM_right_paired (pair₁ := hilbertPairing.flip) (pair₂ := hilbertPairing.flip)
        (conjSwapUnitary b j₁ j₂) (conjSwapUnitary_map_star b hb_star j₁ j₂)
        (swapUnitary b j₁ j₂).toLinearMap (fun w ζ ↦ by
          change hilbertPairing ζ (conjSwapUnitary b j₁ j₂ w) =
            hilbertPairing (swapUnitary b j₁ j₂ ζ) w
          exact (hilbertPairing_swapUnitary b j₁ j₂ ζ w).symm) ?_
      rintro m _ ⟨M, hM, rfl⟩
      by_cases hm : m = 1
      · subst hm; rw [mem_levelOneQuantumSet_one] at hM ⊢
        dsimp only; rw [Matrix.map_apply]
        rw [← swapUnitary_image_pairedStateSpace_flip b hb_star j₂ j₁]
        exact ⟨M 0 0, hM, by simp [swapUnitary_symm]⟩
      · rw [levelOneQuantumSet_of_ne_one _ hm] at hM; exact hM.elim
  have hsub : ∀ j₁ j₂ : ι,
      QuantumSet.map (swapUnitary b j₁ j₂).toLinearMap
        (maxQuantization hilbertPairing (hilbertCone (b j₁))) ⊆q
        maxQuantization hilbertPairing (hilbertCone (b j₂)) := fun j₁ j₂ ↦ by
    rw [← (tmax32 (hb_star j₁) (b.orthonormal.1 j₁)).2,
      ← (tmax32 (hb_star j₂) (b.orthonormal.1 j₂)).2]
    exact lDualM_right_paired (swapUnitary b j₁ j₂).toLinearMap
      (swapUnitary_map_star b hb_star j₁ j₂) (conjSwapUnitary b j₁ j₂)
      (hilbertPairing_swapUnitary b j₁ j₂) (hmin_conj j₁ j₂)
  ext M; refine ⟨?_, fun hM ↦ ⟨M.map (swapUnitary b i_u i_e), ?_, by
      ext i j; simp [swapUnitary_apply_self]⟩⟩
  · rintro ⟨N, hN, rfl⟩; exact hsub i_u i_e n ⟨N, hN, rfl⟩
  · have h := hsub i_e i_u n ⟨M, hM, rfl⟩
    simpa [swapUnitary_symm b i_u i_e] using h

/-- **Lemma `\label{lemTminmax}`** (lines 3898–3956): the swap unitary `T = swapUnitary b i_u i_e`
maps `hilbertCone u` onto `hilbertCone e`, its conjugate maps `S(c_e)` onto `S(c_u)` and
`\overline{c_u}` onto `\overline{c_e}`, `T` maps `S(\overline{c_e})` onto `S(\overline{c_u})`,
and `T^{(n)}` maps `min c_u` onto `min c_e` and `max c_u` onto `max c_e` at every matrix level. -/
theorem lemTminmax (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i) (i_u i_e : ι) :
    swapUnitary b i_u i_e '' hilbertCone (b i_u) = hilbertCone (b i_e) ∧
    conjSwapUnitary b i_u i_e ''
        pairedStateSpace hilbertPairing (b i_e) (hilbertCone (b i_e)) =
      pairedStateSpace hilbertPairing (b i_u) (hilbertCone (b i_u)) ∧
    conjSwapUnitary b i_u i_e '' hilbertCone (toConj (b i_u)) = hilbertCone (toConj (b i_e)) ∧
    swapUnitary b i_u i_e ''
        pairedStateSpace hilbertPairing.flip (toConj (b i_e)) (hilbertCone (toConj (b i_e))) =
      pairedStateSpace hilbertPairing.flip (toConj (b i_u)) (hilbertCone (toConj (b i_u))) ∧
    (∀ n : ℕ, (fun M : Matrix (Fin n) (Fin n) H ↦ M.map (swapUnitary b i_u i_e)) ''
        minQuantization hilbertPairing (b i_u) (hilbertCone (b i_u)) n =
      minQuantization hilbertPairing (b i_e) (hilbertCone (b i_e)) n) ∧
    (∀ n : ℕ, (fun M : Matrix (Fin n) (Fin n) H ↦ M.map (swapUnitary b i_u i_e)) ''
        maxQuantization hilbertPairing (hilbertCone (b i_u)) n =
      maxQuantization hilbertPairing (hilbertCone (b i_e)) n) :=
  ⟨swapUnitary_image_hilbertCone b hb_star i_u i_e,
   conjSwapUnitary_image_pairedStateSpace b hb_star i_u i_e,
   conjSwapUnitary_image_hilbertCone_toConj b hb_star i_u i_e,
   swapUnitary_image_pairedStateSpace_flip b hb_star i_u i_e,
   swapUnitary_image_minQuantization b hb_star i_u i_e,
   swapUnitary_image_maxQuantization b hb_star i_u i_e⟩

end LemmaTMinMax

end PaulsenTodorovTomforde

section SeparableHilbertMaps

/-- A bounded linear map `T : K →L[ℂ] H` between unital Hilbert `*`-spaces `(K, u)` and `(H, e)`
is a *separable morphism* if `T ζ = lim_N ∑_{l < N} ⟨ζ, q_l⟩ • p_l` for sequences `p_l ∈ c_e`
and `q_l ∈ \overline{c_u}` (`main.tex` lines 3971–3975). -/
def IsSeparableHilbertMap {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [StarAddMonoid K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]
    (u : K) (e : H) (T : K →L[ℂ] H) : Prop :=
  ∃ (p : ℕ → H) (q : ℕ → ConjHilbert K),
    (∀ l, p l ∈ hilbertCone e) ∧
    (∀ l, (q l).ofConj ∈ hilbertCone u) ∧
    ∀ ζ : K, Tendsto (fun N ↦ ∑ l ∈ Finset.range N, hilbertPairing ζ (q l) • p l) atTop (𝓝 (T ζ))

theorem isSeparableHilbertMap_def {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [StarAddMonoid K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]
    (u : K) (e : H) (T : K →L[ℂ] H) :
    IsSeparableHilbertMap u e T =
      (∃ (p : ℕ → H) (q : ℕ → ConjHilbert K),
        (∀ l, p l ∈ hilbertCone e) ∧
        (∀ l, (q l).ofConj ∈ hilbertCone u) ∧
        ∀ ζ : K, Tendsto (fun N ↦ ∑ l ∈ Finset.range N, hilbertPairing ζ (q l) • p l)
          atTop (𝓝 (T ζ))) := rfl

@[simp] theorem isSeparableHilbertMap_iff {K H : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [StarAddMonoid K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] {u : K} {e : H} {T : K →L[ℂ] H} :
    IsSeparableHilbertMap u e T ↔
      ∃ (p : ℕ → H) (q : ℕ → ConjHilbert K),
        (∀ l, p l ∈ hilbertCone e) ∧
        (∀ l, (q l).ofConj ∈ hilbertCone u) ∧
        ∀ ζ : K, Tendsto (fun N ↦ ∑ l ∈ Finset.range N, hilbertPairing ζ (q l) • p l)
          atTop (𝓝 (T ζ)) := Iff.rfl

/-- Every separable morphism `T : (K, u) →L[ℂ] (H, e)` into a complete Hilbert `*`-space is a
norm limit of finite-rank operators (in fact nuclear with `∑ ‖p_l‖ ‖q_l‖ ≤ 2 (T u, e)`), hence
a compact operator (`main.tex` lines 4007–4013). -/
theorem IsSeparableHilbertMap.isCompactOperator {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [StarAddMonoid K] [StarModule ℂ K]
    [IsHilbertStarSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [StarAddMonoid H]
    {u : K} (hu_star : star u = u) {e : H} {T : K →L[ℂ] H}
    (hT : IsSeparableHilbertMap u e T) : IsCompactOperator T := by
  obtain ⟨p, q, hp, hq, hlim⟩ := hT
  have hr_nn : ∀ l, 0 ≤ (⟪e, p l⟫_ℂ).re := fun l ↦
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hp l).2) (Real.sqrt_pos.mpr zero_lt_two)
  have hs_nn : ∀ l, 0 ≤ (⟪u, (q l).ofConj⟫_ℂ).re := fun l ↦
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hq l).2) (Real.sqrt_pos.mpr zero_lt_two)
  have hqu_eq : ∀ l, hilbertPairing u (q l) = ((⟪u, (q l).ofConj⟫_ℂ).re : ℂ) := fun l ↦ by
    rw [hilbertPairing_apply, ← inner_conj_symm, ← inner_eq_re_of_hermitian (hq l).1 hu_star]
    simp
  have hsum_rs : HasSum (fun l ↦ (⟪u, (q l).ofConj⟫_ℂ).re * (⟪e, p l⟫_ℂ).re) (⟪e, T u⟫_ℂ).re :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun l ↦ mul_nonneg (hs_nn l) (hr_nn l)) _).mpr <| by
      have hterm : ∀ N, (⟪e, ∑ l ∈ Finset.range N, hilbertPairing u (q l) • p l⟫_ℂ).re =
          ∑ l ∈ Finset.range N, (⟪u, (q l).ofConj⟫_ℂ).re * (⟪e, p l⟫_ℂ).re := fun N ↦ by
        rw [inner_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [hqu_eq l, inner_smul_right, Complex.re_ofReal_mul]
      simp_rw [← hterm]
      exact (Complex.continuous_re.comp (continuous_const.inner continuous_id)).continuousAt.tendsto
        |>.comp (hlim u)
  let R : ℕ → K →L[ℂ] H := fun l ↦ (innerSL ℂ (q l).ofConj).smulRight (p l)
  have hR_norm : ∀ l, ‖R l‖ ≤ 2 * ((⟪u, (q l).ofConj⟫_ℂ).re * (⟪e, p l⟫_ℂ).re) := fun l ↦ by
    have hnorm_eq : ‖R l‖ = ‖(q l).ofConj‖ * ‖p l‖ := by
      simp [R, ContinuousLinearMap.norm_smulRight_apply]
    rw [hnorm_eq]
    calc ‖(q l).ofConj‖ * ‖p l‖
        ≤ (Real.sqrt 2 * (⟪u, (q l).ofConj⟫_ℂ).re) * (Real.sqrt 2 * (⟪e, p l⟫_ℂ).re) :=
          mul_le_mul (hq l).2 (hp l).2 (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (hs_nn l))
      _ = (Real.sqrt 2 * Real.sqrt 2) * ((⟪u, (q l).ofConj⟫_ℂ).re * (⟪e, p l⟫_ℂ).re) := by ring
      _ = 2 * ((⟪u, (q l).ofConj⟫_ℂ).re * (⟪e, p l⟫_ℂ).re) := by
          rw [Real.mul_self_sqrt zero_le_two]
  have hsumm_R : Summable R := Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hR_norm (hsum_rs.summable.mul_left 2)
  have hT_eq : (∑' l, R l) = T := ContinuousLinearMap.ext fun ζ ↦
    tendsto_nhds_unique (hsumm_R.hasSum.mapL (ContinuousLinearMap.apply ℂ H ζ)).tendsto_sum_nat
      (hlim ζ)
  have hR_compact : ∀ l, IsCompactOperator (R l : K → H) := fun l ↦ by
    have h1 : IsCompactOperator (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (p l)) :=
      isCompactOperator_of_locallyCompactSpace_rng _
    exact h1.comp_clm (innerSL ℂ (q l).ofConj)
  have hpart_compact : ∀ N, IsCompactOperator ⇑(∑ l ∈ Finset.range N, R l) := fun N ↦ by
    induction N with
    | zero => simpa using isCompactOperator_zero (M₁ := K) (M₂ := H)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (hR_compact k)
  exact isCompactOperator_of_tendsto (hT_eq ▸ hsumm_R.hasSum.tendsto_sum_nat)
    (Eventually.of_forall hpart_compact)

/-- Every separable morphism `T : (K, u) →L[ℂ] (H, e)` maps `min c_u` into `max c_e` at every
matrix level (`main.tex` lines 4138–4140, 3187–3199). -/
theorem IsSeparableHilbertMap.amplification_subset_maxQuantization {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [StarAddMonoid K] [StarModule ℂ K]
    [IsHilbertStarSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]
    [StarModule ℂ H] [IsHilbertStarSpace H]
    {u : K} (hu_star : star u = u) (hu_norm : ‖u‖ = 1)
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : K →L[ℂ] H} (hT : IsSeparableHilbertMap u e T) :
    QuantumSet.map T.toLinearMap (minQuantization hilbertPairing u (hilbertCone u)) ⊆q
      maxQuantization hilbertPairing (hilbertCone e) := by
  obtain ⟨p, q, hp, hq, hlim⟩ := hT
  have hC := isQuantumCone_maxQuantization hilbertPairing (hilbertCone e)
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have hne : ∃ m, (maxQuantization hilbertPairing (hilbertCone e) m).Nonempty :=
    ⟨1, Matrix.of fun _ _ ↦ e, subset_quantumBipolar hilbertPairing
      (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1) 1 hc.unit_mem⟩
  rintro n _ ⟨ζ, hζ, rfl⟩
  rw [(cormincbar hu_star hu_norm).1] at hζ
  let S : ℕ → Matrix (Fin n) (Fin n) H := fun N ↦
    ∑ l ∈ Finset.range N, Matrix.of fun i j ↦ hilbertPairing (ζ i j) (q l) • p l
  have htend_norm : Tendsto S atTop (𝓝 (ζ.map T.toLinearMap)) := by
    change Tendsto (fun N i j ↦ S N i j) atTop (𝓝 fun i j ↦ T (ζ i j))
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    simpa [S, Matrix.sum_apply] using hlim (ζ i j)
  let toW : Matrix (Fin n) (Fin n) H → Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing) := id
  have hcont_weak : Continuous toW :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      WeakBilin.continuous_of_continuous_eval hilbertPairing
        (g := fun M : Matrix (Fin n) (Fin n) H ↦ (M i j : WeakBilin hilbertPairing)) fun w ↦
        show Continuous (fun M : Fin n → Fin n → H ↦ ⟪w.ofConj, M i j⟫_ℂ) from
          continuous_const.inner ((continuous_apply j).comp (continuous_apply i))
  let e1 : Fin n ≃ Fin 1 × Fin n :=
    { toFun := fun i ↦ (0, i), invFun := Prod.snd,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨a, i⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  exact (isClosed_maxQuantization hilbertPairing isDualStarPair_hilbertPairing
    isDualPair_hilbertPairing.1 (hilbertCone e) n).mem_of_tendsto
      (hcont_weak.continuousAt.tendsto.comp htend_norm) (Eventually.of_forall fun N ↦
        hC.sum_mem hne (Finset.range N) fun l _ ↦ by
          let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ hilbertPairing (ζ i j) (q l)
          have hA_psd : A.PosSemidef := by
            have hq_mem : Matrix.of (fun _ _ : Fin 1 ↦ q l) ∈
                levelOneQuantumSet (hilbertCone (toConj u)) 1 :=
              mem_hilbertCone_toConj_iff.mpr (hq l)
            have hprod := hζ.2 1 (Matrix.of fun _ _ ↦ q l) hq_mem
            have hre : A = (matrixPairingProd hilbertPairing.flip
                (Matrix.of fun (_ _ : Fin 1) ↦ q l) ζ).submatrix e1 e1 := by
              ext i j; simp [A, e1, matrixPairingProd_apply, LinearMap.flip_apply]
            rw [hre, Matrix.posSemidef_submatrix_equiv]; exact hprod
          let B : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt A
          have hBB : Bᴴ * B = A := by
            rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
            exact CFC.sqrt_mul_sqrt_self A hA_psd.nonneg
          have hps : (Matrix.of fun (_ _ : Fin 1) ↦ p l) ∈
              maxQuantization hilbertPairing (hilbertCone e) 1 :=
            subset_quantumBipolar hilbertPairing
              (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1) 1 (hp l)
          exact (show Matrix.opBimodule Bᴴ (Matrix.diagonal fun _ : Fin n ↦ p l) B =
              Matrix.of fun i j ↦ A i j • p l by
            ext i j; simp [Matrix.opBimodule_apply, Matrix.diagonal_apply, Matrix.of_apply, ← hBB,
              Matrix.mul_apply, Finset.sum_smul, Finset.sum_ite_eq]) ▸
            hC.opBimodule_mem B (diagonal_mem_of_levelOneSlice hC hps n))

/-- **Theorem `\label{tSEP1}`** (lines 3962–4015): on an infinite-dimensional Hilbert `*`-space
`H`, the swap unitary `T = swapUnitary b i_u i_e : (H, max c_u) → (H, max c_e)` is a matrix
positive isomorphism that is not separable. -/
theorem tSEP1 {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ i, star (b i) = b i)
    {i_u i_e : ι} (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ IsSeparableHilbertMap (b i_u) (b i_e) (swapUnitary b i_u i_e) := by
  intro hsep
  have hcomp : IsCompactOperator (swapUnitary b i_u i_e : H → H) :=
    hsep.isCompactOperator (hb_star i_u)
  have hid : IsCompactOperator (_root_.id : H → H) := by
    have hcomp2 : IsCompactOperator
        (((swapUnitary b i_u i_e).comp (swapUnitary b i_u i_e)) : H → H) :=
      hcomp.comp_clm (swapUnitary b i_u i_e)
    simpa [swapUnitary_comp_self] using hcomp2
  exact hinf ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mp hid)

end SeparableHilbertMaps

/-! ### 2. Section 4.7: The Operator Hilbert System `ℓ²(2)` (`lemFDC1`, `propFDC1`, Corollaries) -/

section Ell2Two

/-- Distinguished unit vector `ε₁ = (1, 0)` of `ℓ²(2) = EuclideanSpace ℂ (Fin 2)`. -/
def ell2Unit : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- Second basis vector `ε₂ = (0, 1)` of `ℓ²(2) = EuclideanSpace ℂ (Fin 2)`. -/
def ell2Second : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- Positive cone `ℓ∞(n)_+ = {v : Fin n → ℂ | ∀ i, 0 ≤ v i}` of `ℓ∞(n)`. -/
def linfPosCone (n : ℕ) : Set (Fin n → ℂ) := {v : Fin n → ℂ | ∀ i, 0 ≤ v i}

theorem ell2Unit_def : ell2Unit = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := rfl
theorem ell2Second_def : ell2Second = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := rfl
theorem linfPosCone_def (n : ℕ) : linfPosCone n = {v : Fin n → ℂ | ∀ i, 0 ≤ v i} := rfl
@[simp] theorem mem_linfPosCone_iff {n : ℕ} {v : Fin n → ℂ} :
    v ∈ linfPosCone n ↔ ∀ i, 0 ≤ v i := Iff.rfl

private lemma star_euclideanSpace_apply {ι : Type*} (x : EuclideanSpace ℂ ι) (i : ι) :
    (star x) i = star (x i) := rfl

theorem star_ell2Unit : star ell2Unit = ell2Unit := by
  ext i; fin_cases i <;> simp [ell2Unit, star_euclideanSpace_apply]

theorem star_ell2Second : star ell2Second = ell2Second := by
  ext i; fin_cases i <;> simp [ell2Second, star_euclideanSpace_apply]

theorem norm_ell2Unit : ‖ell2Unit‖ = 1 := EuclideanSpace.orthonormal_single.1 0
theorem norm_ell2Second : ‖ell2Second‖ = 1 := EuclideanSpace.orthonormal_single.1 1

theorem inner_ell2Unit_apply (ζ : EuclideanSpace ℂ (Fin 2)) : ⟪ell2Unit, ζ⟫_ℂ = ζ 0 := by
  simp [ell2Unit, PiLp.inner_apply]

theorem inner_ell2Second_apply (ζ : EuclideanSpace ℂ (Fin 2)) : ⟪ell2Second, ζ⟫_ℂ = ζ 1 := by
  simp [ell2Second, PiLp.inner_apply]

theorem ell2_decomp (η : EuclideanSpace ℂ (Fin 2)) :
    η = η 0 • ell2Unit + η 1 • ell2Second := by
  ext i; fin_cases i <;> simp [ell2Unit, ell2Second]

theorem ell2_star_eq_iff (ζ : EuclideanSpace ℂ (Fin 2)) :
    star ζ = ζ ↔ (ζ 0).im = 0 ∧ (ζ 1).im = 0 := by
  constructor
  · intro h
    refine ⟨Complex.conj_eq_iff_im.mp ?_, Complex.conj_eq_iff_im.mp ?_⟩
    · simpa [star_euclideanSpace_apply, Complex.star_def] using
        congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
    · simpa [star_euclideanSpace_apply, Complex.star_def] using
        congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) h
  · rintro ⟨h0, h1⟩; ext i; fin_cases i
    · simpa [star_euclideanSpace_apply, Complex.star_def] using Complex.conj_eq_iff_im.mpr h0
    · simpa [star_euclideanSpace_apply, Complex.star_def] using Complex.conj_eq_iff_im.mpr h1

/-- Unital linear embedding `κ : ℓ²(2) → ℓ∞(3)` sending `(η₁, η₂)` to `(η₁, η₁ + η₂, η₁ - η₂)`
(`main.tex` lines 4040–4045). -/
def ell2ToLinf3 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun η i := if i = 0 then η 0 else if i = 1 then η 0 + η 1 else η 0 - η 1
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem ell2ToLinf3_apply_zero (η : EuclideanSpace ℂ (Fin 2)) :
    ell2ToLinf3 η 0 = η 0 := rfl
@[simp] theorem ell2ToLinf3_apply_one (η : EuclideanSpace ℂ (Fin 2)) :
    ell2ToLinf3 η 1 = η 0 + η 1 := rfl
@[simp] theorem ell2ToLinf3_apply_two (η : EuclideanSpace ℂ (Fin 2)) :
    ell2ToLinf3 η 2 = η 0 - η 1 := rfl

theorem ell2ToLinf3_unit : ell2ToLinf3 ell2Unit = 1 := by
  ext i; fin_cases i <;> simp [ell2Unit]

theorem ell2ToLinf3_injective : Function.Injective ell2ToLinf3 := by
  intro x y h
  have h0 : x 0 = y 0 := congrFun h 0
  have h1 : x 0 + x 1 = y 0 + y 1 := congrFun h 1
  ext i; fin_cases i
  · exact h0
  · exact add_left_cancel (h0 ▸ h1)

/-- Explicit unital positive extension `\widetilde{T} : ℓ∞(3) → V` of a unital positive map
`T : ℓ²(2) → V` into a unital ordered `*`-space `(V, e_V, c_V)` (`main.tex` lines 4095–4102,
choosing `v₁ = 0`, `v₂ = 2⁻¹ (e_V + T ε₂)`). -/
def ell2PosExt {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e_V : V) (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] V) : (Fin 3 → ℂ) →ₗ[ℂ] V where
  toFun v :=
    v 1 • ((2 : ℂ)⁻¹ • (e_V + T ell2Second)) +
    v 2 • ((2 : ℂ)⁻¹ • (e_V - T ell2Second))
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]; abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

theorem ell2PosExt_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e_V : V) (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] V) (v : Fin 3 → ℂ) :
    ell2PosExt e_V T v =
      v 1 • ((2 : ℂ)⁻¹ • (e_V + T ell2Second)) +
      v 2 • ((2 : ℂ)⁻¹ • (e_V - T ell2Second)) := rfl

/-- First part of **Lemma `\label{lemFDC1}`** (lines 4047–4077): for Hermitian `ζ ∈ ℓ²(2)_h`,
`ζ ∈ hilbertCone ε₁` iff `⟨ζ, \overline{ε₁}⟩ ≥ 0` and `⟨ζ, \overline{ε₁} ± \overline{ε₂}⟩ ≥ 0`. -/
theorem mem_hilbertCone_ell2Unit_iff {ζ : EuclideanSpace ℂ (Fin 2)} (hζ : star ζ = ζ) :
    ζ ∈ hilbertCone ell2Unit ↔
      0 ≤ hilbertPairing ζ (toConj ell2Unit) ∧
      0 ≤ hilbertPairing ζ (toConj (ell2Unit + ell2Second)) ∧
      0 ≤ hilbertPairing ζ (toConj (ell2Unit - ell2Second)) := by
  obtain ⟨h0im, h1im⟩ := (ell2_star_eq_iff ζ).mp hζ
  have hproj : projPerp ell2Unit ζ = ζ 1 • ell2Second := by
    rw [projPerp_apply, inner_ell2Unit_apply]
    conv_lhs => rw [ell2_decomp ζ]
    simp [ell2Unit, ell2Second]
  have hnorm_proj : ‖projPerp ell2Unit ζ‖ = |(ζ 1).re| := by
    rw [hproj, norm_smul, norm_ell2Second, mul_one,
      show ζ 1 = ((ζ 1).re : ℂ) from Complex.ext rfl h1im, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hp0 : hilbertPairing ζ (toConj ell2Unit) = ζ 0 := by
    simp [hilbertPairing_apply, inner_ell2Unit_apply]
  have hpp : hilbertPairing ζ (toConj (ell2Unit + ell2Second)) = ζ 0 + ζ 1 := by
    simp [hilbertPairing_apply, inner_add_left, inner_ell2Unit_apply, inner_ell2Second_apply]
  have hpm : hilbertPairing ζ (toConj (ell2Unit - ell2Second)) = ζ 0 - ζ 1 := by
    simp [hilbertPairing_apply, inner_sub_left, inner_ell2Unit_apply, inner_ell2Second_apply]
  rw [mem_hilbertCone_iff_projPerp star_ell2Unit norm_ell2Unit, hnorm_proj, inner_ell2Unit_apply,
    hp0, hpp, hpm, Complex.nonneg_iff, Complex.nonneg_iff, Complex.nonneg_iff,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, h0im, h1im, add_zero, sub_zero]
  simp only [hζ, true_and, and_true, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨_, h2, h3⟩; exact ⟨by linarith, by linarith⟩

theorem ell2Unit_add_second_mem_hilbertCone : ell2Unit + ell2Second ∈ hilbertCone ell2Unit := by
  rw [mem_hilbertCone_ell2Unit_iff (by rw [star_add, star_ell2Unit, star_ell2Second])]
  simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left, inner_sub_left,
    inner_ell2Unit_apply, inner_ell2Second_apply]
  simp [ell2Unit, ell2Second]
  norm_num

theorem ell2Unit_sub_second_mem_hilbertCone : ell2Unit - ell2Second ∈ hilbertCone ell2Unit := by
  rw [mem_hilbertCone_ell2Unit_iff (by rw [star_sub, star_ell2Unit, star_ell2Second])]
  simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left, inner_sub_left,
    inner_ell2Unit_apply, inner_ell2Second_apply]
  simp [ell2Unit, ell2Second]
  norm_num

/-- Second part of **Lemma `\label{lemFDC1}`** (lines 4051–4052, 4079–4086):
`κ(hilbertCone ε₁) = ℓ∞(3)_+ ∩ range κ`. -/
theorem ell2ToLinf3_image_hilbertCone :
    ell2ToLinf3 '' hilbertCone ell2Unit = linfPosCone 3 ∩ Set.range ell2ToLinf3 := by
  have hiff : ∀ ζ : EuclideanSpace ℂ (Fin 2),
      ζ ∈ hilbertCone ell2Unit ↔ ell2ToLinf3 ζ ∈ linfPosCone 3 := fun ζ ↦ by
    constructor
    · intro hζ
      have ⟨h0, hp, hm⟩ := (mem_hilbertCone_ell2Unit_iff hζ.1).mp hζ
      intro i; fin_cases i
      · simpa [hilbertPairing_apply, inner_ell2Unit_apply] using h0
      · simpa [hilbertPairing_apply, inner_add_left, inner_ell2Unit_apply,
          inner_ell2Second_apply] using hp
      · simpa [hilbertPairing_apply, inner_sub_left, inner_ell2Unit_apply,
          inner_ell2Second_apply] using hm
    · intro hpos
      have h0 : 0 ≤ ζ 0 := hpos 0
      have hp : 0 ≤ ζ 0 + ζ 1 := hpos 1
      have hm : 0 ≤ ζ 0 - ζ 1 := hpos 2
      have h0im : (ζ 0).im = 0 := (Complex.nonneg_iff.mp h0).2.symm
      have h1im : (ζ 1).im = 0 := by
        have h := (Complex.nonneg_iff.mp hp).2.symm
        rw [Complex.add_im, h0im, zero_add] at h; exact h
      rw [mem_hilbertCone_ell2Unit_iff ((ell2_star_eq_iff ζ).mpr ⟨h0im, h1im⟩)]
      simp only [hilbertPairing_apply, ofConj_toConj, inner_add_left, inner_sub_left,
        inner_ell2Unit_apply, inner_ell2Second_apply]
      exact ⟨h0, hp, hm⟩
  ext v; constructor
  · rintro ⟨ζ, hζ, rfl⟩; exact ⟨(hiff ζ).mp hζ, ζ, rfl⟩
  · rintro ⟨hv, ζ, rfl⟩; exact ⟨ζ, (hiff ζ).mpr hv, rfl⟩

/-- **Lemma `\label{lemFDC1}`** (lines 4047–4124): cone characterization on `ℓ²(2)`, order
embedding `κ(hilbertCone ε₁) = ℓ∞(3)_+ ∩ range κ`, and existence of an explicit unital positive
extension `\widetilde{T} : ℓ∞(3) →ₗ[ℂ] V` (`\widetilde{T} ∘ κ = T`, `\widetilde{T} 1 = e_V`,
`\widetilde{T}(ℓ∞(3)_+) ⊆ c_V`) for every unital positive linear map `T : ℓ²(2) →ₗ[ℂ] V` into
a unital ordered `*`-space `(V, e_V, c_V)`. -/
theorem lemFDC1 {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    {e_V : V} {c_V : Set V} (hc : IsUnitalCone e_V c_V)
    (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] V)
    (hT_pos : ∀ η ∈ hilbertCone ell2Unit, T η ∈ c_V) (hT_unit : T ell2Unit = e_V) :
    (∀ ζ : EuclideanSpace ℂ (Fin 2), star ζ = ζ →
      (ζ ∈ hilbertCone ell2Unit ↔
        0 ≤ hilbertPairing ζ (toConj ell2Unit) ∧
        0 ≤ hilbertPairing ζ (toConj (ell2Unit + ell2Second)) ∧
        0 ≤ hilbertPairing ζ (toConj (ell2Unit - ell2Second)))) ∧
    ell2ToLinf3 '' hilbertCone ell2Unit = linfPosCone 3 ∩ Set.range ell2ToLinf3 ∧
    (ell2PosExt e_V T).comp ell2ToLinf3 = T ∧
    ell2PosExt e_V T 1 = e_V ∧
    ell2PosExt e_V T '' linfPosCone 3 ⊆ c_V := by
  have hcomp : (ell2PosExt e_V T).comp ell2ToLinf3 = T := LinearMap.ext fun η ↦ by
    change (η 0 + η 1) • ((2 : ℂ)⁻¹ • (e_V + T ell2Second)) +
      (η 0 - η 1) • ((2 : ℂ)⁻¹ • (e_V - T ell2Second)) = T η
    conv_rhs => rw [ell2_decomp η, map_add, map_smul, map_smul, hT_unit]
    rw [smul_smul, smul_smul, smul_add, smul_sub, ← add_sub_assoc]
    have h1 : ((η 0 + η 1) * (2 : ℂ)⁻¹) • e_V + ((η 0 + η 1) * (2 : ℂ)⁻¹) • T ell2Second +
        ((η 0 - η 1) * (2 : ℂ)⁻¹) • e_V - ((η 0 - η 1) * (2 : ℂ)⁻¹) • T ell2Second =
        ((η 0 + η 1) * (2 : ℂ)⁻¹ + (η 0 - η 1) * (2 : ℂ)⁻¹) • e_V +
        ((η 0 + η 1) * (2 : ℂ)⁻¹ - (η 0 - η 1) * (2 : ℂ)⁻¹) • T ell2Second := by
      rw [add_smul, sub_smul]; abel
    have ha : (η 0 + η 1) * (2 : ℂ)⁻¹ + (η 0 - η 1) * (2 : ℂ)⁻¹ = η 0 := by ring
    have hb : (η 0 + η 1) * (2 : ℂ)⁻¹ - (η 0 - η 1) * (2 : ℂ)⁻¹ = η 1 := by ring
    rw [h1, ha, hb]
  have hunit : ell2PosExt e_V T 1 = e_V := by
    rw [← ell2ToLinf3_unit]
    exact (LinearMap.congr_fun hcomp ell2Unit).trans hT_unit
  have hpos : ell2PosExt e_V T '' linfPosCone 3 ⊆ c_V := by
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : 0 ≤ v 1 := hv 1
    have hv2 : 0 ≤ v 2 := hv 2
    have hadd : e_V + T ell2Second ∈ c_V := by
      rw [← hT_unit, ← map_add]; exact hT_pos _ ell2Unit_add_second_mem_hilbertCone
    have hsub : e_V - T ell2Second ∈ c_V := by
      rw [← hT_unit, ← map_sub]; exact hT_pos _ ell2Unit_sub_second_mem_hilbertCone
    have hv1_eq : v 1 = ((v 1).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hv1).2.symm
    have hv2_eq : v 2 = ((v 2).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hv2).2.symm
    have h2_eq : ((2 : ℂ)⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [ell2PosExt_apply, hv1_eq, hv2_eq, h2_eq, Complex.coe_smul, Complex.coe_smul,
      Complex.coe_smul, Complex.coe_smul]
    exact hc.add_mem
      (hc.smul_mem (Complex.nonneg_iff.mp hv1).1 (hc.smul_mem (by positivity) hadd))
      (hc.smul_mem (Complex.nonneg_iff.mp hv2).1 (hc.smul_mem (by positivity) hsub))
  exact ⟨fun _ hζ ↦ mem_hilbertCone_ell2Unit_iff hζ, ell2ToLinf3_image_hilbertCone,
    hcomp, hunit, hpos⟩

/-- **Proposition `\label{propFDC1}`** (lines 4132–4175): every unital positive bounded linear map
`T : (ℓ²(2), ε₁) →L[ℂ] (H, e)` is automatically a separable morphism (with an explicit 2-term
positive decomposition along `ε₁ ± ε₂`), and maps `min c_{ε₁}` into `max c_e` at every matrix
level. -/
theorem propFDC1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : EuclideanSpace ℂ (Fin 2) →L[ℂ] H}
    (hT : IsUnitalPositiveHilbertMap ell2Unit e T.toLinearMap) :
    IsSeparableHilbertMap ell2Unit e T ∧
    QuantumSet.map T.toLinearMap
        (minQuantization hilbertPairing ell2Unit (hilbertCone ell2Unit)) ⊆q
      maxQuantization hilbertPairing (hilbertCone e) := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have hcomp := (lemFDC1 hc T.toLinearMap hT.1 hT.2).2.2.1
  have hTu : T ell2Unit = e := hT.2
  let p : ℕ → H
    | 0 => (2 : ℝ)⁻¹ • (e + T ell2Second)
    | 1 => (2 : ℝ)⁻¹ • (e - T ell2Second)
    | _ + 2 => 0
  let q : ℕ → ConjHilbert (EuclideanSpace ℂ (Fin 2))
    | 0 => toConj (ell2Unit + ell2Second)
    | 1 => toConj (ell2Unit - ell2Second)
    | _ + 2 => 0
  have hp_mem : ∀ l, p l ∈ hilbertCone e := fun l ↦ by
    match l with
    | 0 =>
      refine hc.smul_mem (by positivity) ?_
      have h : e + T ell2Second = T (ell2Unit + ell2Second) := by rw [map_add, hTu]
      exact h ▸ hT.1 _ ell2Unit_add_second_mem_hilbertCone
    | 1 =>
      refine hc.smul_mem (by positivity) ?_
      have h : e - T ell2Second = T (ell2Unit - ell2Second) := by rw [map_sub, hTu]
      exact h ▸ hT.1 _ ell2Unit_sub_second_mem_hilbertCone
    | _ + 2 => exact hc.zero_mem
  have hq_mem : ∀ l, (q l).ofConj ∈ hilbertCone ell2Unit := fun l ↦ by
    match l with
    | 0 => exact ell2Unit_add_second_mem_hilbertCone
    | 1 => exact ell2Unit_sub_second_mem_hilbertCone
    | _ + 2 => exact (isUnitalCone_hilbertCone star_ell2Unit norm_ell2Unit).zero_mem
  have hsep : IsSeparableHilbertMap ell2Unit e T := by
    refine ⟨p, q, hp_mem, hq_mem, fun η ↦ tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN ↦ ?_⟩
    have hsum : ∑ l ∈ Finset.range N, hilbertPairing η (q l) • p l =
        ∑ l ∈ Finset.range 2, hilbertPairing η (q l) • p l :=
      (Finset.sum_subset (Finset.range_mono hN) fun l _ hl ↦ by
        have hl2 : 2 ≤ l := not_lt.mp (by simpa [Finset.mem_range] using hl)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl2
        simp [p]).symm
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
    have h2 : ((2 : ℝ)⁻¹ : ℝ) • (e + T ell2Second) = (2 : ℂ)⁻¹ • (e + T ell2Second) := by
      rw [← Complex.coe_smul]; norm_num
    have h2' : ((2 : ℝ)⁻¹ : ℝ) • (e - T ell2Second) = (2 : ℂ)⁻¹ • (e - T ell2Second) := by
      rw [← Complex.coe_smul]; norm_num
    have heval : (η 0 + η 1) • ((2 : ℂ)⁻¹ • (e + T ell2Second)) +
        (η 0 - η 1) • ((2 : ℂ)⁻¹ • (e - T ell2Second)) = T η :=
      LinearMap.congr_fun hcomp η
    simpa only [p, q, hilbertPairing_apply, ofConj_toConj, inner_add_left, inner_sub_left,
      inner_ell2Unit_apply, inner_ell2Second_apply, h2, h2'] using heval
  exact ⟨hsep, hsep.amplification_subset_maxQuantization star_ell2Unit norm_ell2Unit
    he_star he_norm⟩

/-- **Corollary (Section 4.7, line 4177)**: the operator Hilbert system `ℓ²(2)` admits a unique
quantization, i.e., `min c_{ε₁} = max c_{ε₁}`. -/
theorem ell2Two_minQuantization_eq_maxQuantization :
    minQuantization hilbertPairing ell2Unit (hilbertCone ell2Unit) =
      maxQuantization hilbertPairing (hilbertCone ell2Unit) := by
  have hid : IsUnitalPositiveHilbertMap ell2Unit ell2Unit
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).toLinearMap :=
    ⟨fun _ hη ↦ hη, rfl⟩
  have hmin_le_max :
      minQuantization hilbertPairing ell2Unit (hilbertCone ell2Unit) ⊆q
        maxQuantization hilbertPairing (hilbertCone ell2Unit) := by
    intro n x hx
    have h := (propFDC1 star_ell2Unit norm_ell2Unit hid).2 n ⟨x, hx, rfl⟩
    simpa [Matrix.map_id] using h
  exact QuantumSet.subset_antisymm hmin_le_max
    (maxQuantization_subset_minQuantization isDualStarPair_hilbertPairing
      isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone star_ell2Unit norm_ell2Unit))

/-- **Corollary (Section 4.7, line 4190)**: every unital positive bounded linear map
`T : C(X, ℂ) →L[ℂ] (ℓ²(2), ε₁)` is automatically a separable morphism. -/
theorem continuousMap_to_ell2Two_isSeparable
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {T : C(X, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hT : IsUnitalPositiveContinuousMap ell2Unit T.toLinearMap) :
    IsSeparableContinuousMap ell2Unit T := by
  let b : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  have hb0 : b 0 = ell2Unit := by
    ext i; fin_cases i <;> simp [b, ell2Unit]
  have hb1 : b 1 = ell2Second := by
    ext i; fin_cases i <;> simp [b, ell2Second]
  have hb_star : ∀ i : Fin 2, star (b i) = b i := fun i ↦ by
    fin_cases i
    · change star (b 0) = b 0; rw [hb0]; exact star_ell2Unit
    · change star (b 1) = b 1; rw [hb1]; exact star_ell2Second
  obtain ⟨μ, ⟨hprob, hreg, k, ⟨hk, _, hhas, _⟩, _⟩, _⟩ := lemCRT1 b hb_star hb0 hT
  have hTv : ∀ v : C(X, ℂ),
      T v = ⟪k 0, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • ell2Unit +
        ⟪k 1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ • ell2Second := fun v ↦ by
    have h := (hhas v).tsum_eq
    rw [tsum_fintype, Fin.sum_univ_two, hb0, hb1] at h
    exact h.symm
  have hk1_im : ∀ᵐ t ∂μ, ((k 1 : X → ℂ) t).im = 0 :=
    (lp_star_eq_iff_ae_im_eq_zero (k 1)).mp (hk.star_eq 1)
  have hk1_re_abs : ∀ᵐ t ∂μ, |((k 1 : X → ℂ) t).re| ≤ 1 :=
    (hk.ae_norm_le_one 1).mono fun t ht ↦ (Complex.abs_re_le_norm _).trans ht
  let gR : X → ℝ := fun t ↦ ((k 1 : X → ℂ) t).re
  have hgR_meas : AEStronglyMeasurable gR μ :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (k 1))
  let gpRaw : X → ℝ := fun t ↦ (2 : ℝ)⁻¹ * (1 + gR t)
  let gmRaw : X → ℝ := fun t ↦ (2 : ℝ)⁻¹ * (1 - gR t)
  have hgp_mem : MemLp gpRaw 1 μ :=
    MemLp.of_bound ((aestronglyMeasurable_const.add hgR_meas).const_mul _) 1 <|
      hk1_re_abs.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [gpRaw, gR]
        constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hgm_mem : MemLp gmRaw 1 μ :=
    MemLp.of_bound ((aestronglyMeasurable_const.sub hgR_meas).const_mul _) 1 <|
      hk1_re_abs.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [gmRaw, gR]
        constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  let gp : Lp ℝ 1 μ := hgp_mem.toLp gpRaw
  let gm : Lp ℝ 1 μ := hgm_mem.toLp gmRaw
  let qp : RadonCharge X := hermitianToRadon (withDensityHermitian μ gp)
  let qm : RadonCharge X := hermitianToRadon (withDensityHermitian μ gm)
  have hqp_pos : qp ∈ positiveRadonCharges X := by
    rw [hermitianToRadon_mem_positiveRadonCharges_iff]
    refine withDensityHermitian_nonneg_of_ae_nonneg ?_
    filter_upwards [hgp_mem.coeFn_toLp, hk1_re_abs] with t h1 h2
    rw [h1]; dsimp only [gpRaw, gR]; linarith [(abs_le.mp h2).1]
  have hqm_pos : qm ∈ positiveRadonCharges X := by
    rw [hermitianToRadon_mem_positiveRadonCharges_iff]
    refine withDensityHermitian_nonneg_of_ae_nonneg ?_
    filter_upwards [hgm_mem.coeFn_toLp, hk1_re_abs] with t h1 h2
    rw [h1]; dsimp only [gmRaw, gR]; linarith [(abs_le.mp h2).2]
  have hk1_int : ∀ v : C(X, ℂ),
      ⟪k 1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = ∫ t, v t * ((gR t : ℝ) : ℂ) ∂μ := fun v ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk1_im, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t him hv
    rw [hv, RCLike.inner_apply', Complex.conj_eq_iff_im.mpr him, mul_comm]
    congr 1; exact Complex.ext rfl him
  have hint_vgR : ∀ v : C(X, ℂ), Integrable (fun t ↦ v t * ((gR t : ℝ) : ℂ)) μ := fun v ↦
    ((v.integrable μ).bdd_mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hgR_meas)
      (hk1_re_abs.mono fun t ht ↦ by simpa [Complex.norm_real] using ht)).congr
        (ae_of_all _ fun t ↦ mul_comm _ _)
  have hqp_eval : ∀ v : C(X, ℂ), toDualRadonEquiv qp v =
      (2 : ℂ)⁻¹ * (⟪k 0, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ +
        ⟪k 1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ) := fun v ↦ by
    rw [toDualRadonEquiv_hermitianToRadon_withDensityHermitian,
      hk.inner_unit_index_eq_integral v, hk1_int v,
      ← integral_add (v.integrable μ) (hint_vgR v), ← integral_const_mul]
    refine integral_congr_ae (hgp_mem.coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only [gp]; rw [ht]; dsimp only [gpRaw]; push_cast; ring
  have hqm_eval : ∀ v : C(X, ℂ), toDualRadonEquiv qm v =
      (2 : ℂ)⁻¹ * (⟪k 0, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ -
        ⟪k 1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ) := fun v ↦ by
    rw [toDualRadonEquiv_hermitianToRadon_withDensityHermitian,
      hk.inner_unit_index_eq_integral v, hk1_int v,
      ← integral_sub (v.integrable μ) (hint_vgR v), ← integral_const_mul]
    refine integral_congr_ae (hgm_mem.coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only [gm]; rw [ht]; dsimp only [gmRaw]; push_cast; ring
  let p : ℕ → EuclideanSpace ℂ (Fin 2)
    | 0 => ell2Unit + ell2Second
    | 1 => ell2Unit - ell2Second
    | _ + 2 => 0
  let q : ℕ → RadonCharge X
    | 0 => qp
    | 1 => qm
    | _ + 2 => 0
  refine ⟨p, q, ?_, ?_, fun v ↦ tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN ↦ ?_⟩
  · intro l; match l with
    | 0 => exact ell2Unit_add_second_mem_hilbertCone
    | 1 => exact ell2Unit_sub_second_mem_hilbertCone
    | _ + 2 => exact (isUnitalCone_hilbertCone star_ell2Unit norm_ell2Unit).zero_mem
  · intro l; match l with
    | 0 => exact hqp_pos
    | 1 => exact hqm_pos
    | _ + 2 => exact zero_mem_positiveRadonCharges
  · have hsum : ∑ l ∈ Finset.range N, toDualRadonEquiv (q l) v • p l =
        ∑ l ∈ Finset.range 2, toDualRadonEquiv (q l) v • p l :=
      (Finset.sum_subset (Finset.range_mono hN) fun l _ hl ↦ by
        have hl2 : 2 ≤ l := not_lt.mp (by simpa [Finset.mem_range] using hl)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl2
        simp [p]).symm
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_one, hTv v]
    dsimp only [p, q]
    rw [hqp_eval v, hqm_eval v]
    set c0 : ℂ := ⟪k 0, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ
    set c1 : ℂ := ⟪k 1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ
    rw [smul_add, smul_sub, add_sub_assoc']
    have hrearr :
        ((2 : ℂ)⁻¹ * (c0 + c1)) • ell2Unit + ((2 : ℂ)⁻¹ * (c0 + c1)) • ell2Second +
          ((2 : ℂ)⁻¹ * (c0 - c1)) • ell2Unit - ((2 : ℂ)⁻¹ * (c0 - c1)) • ell2Second =
        ((2 : ℂ)⁻¹ * (c0 + c1) + (2 : ℂ)⁻¹ * (c0 - c1)) • ell2Unit +
        ((2 : ℂ)⁻¹ * (c0 + c1) - (2 : ℂ)⁻¹ * (c0 - c1)) • ell2Second := by
      rw [add_smul, sub_smul]; abel
    have h1 : (2 : ℂ)⁻¹ * (c0 + c1) + (2 : ℂ)⁻¹ * (c0 - c1) = c0 := by ring
    have h2 : (2 : ℂ)⁻¹ * (c0 + c1) - (2 : ℂ)⁻¹ * (c0 - c1) = c1 := by ring
    rw [hrearr, h1, h2]

end Ell2Two

/-! ### 3. Section 4.8: The Operator Hilbert System `HS_n` (Proposition L4226, Remark L4268) -/

section HilbertSchmidtSystem

/-- The `n × n` matrix space `HS_n = M_n(ℂ)` equipped with the normalized Hilbert–Schmidt inner
product `⟪y, x⟫_ℂ = (n : ℂ)⁻¹ * (x * yᴴ).trace` (`main.tex` Section 4.8, lines 4205–4224). -/
@[ext] structure HilbertSchmidtMat (n : ℕ) where
  /-- Underlying `n × n` complex matrix. -/
  toMatrix : Matrix (Fin n) (Fin n) ℂ

/-- Canonical bijection `Matrix (Fin n) (Fin n) ℂ ≃ HilbertSchmidtMat n`. -/
def ofMatrixHS {n : ℕ} : Matrix (Fin n) (Fin n) ℂ ≃ HilbertSchmidtMat n :=
  ⟨HilbertSchmidtMat.mk, HilbertSchmidtMat.toMatrix, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem toMatrix_ofMatrixHS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (ofMatrixHS A).toMatrix = A := rfl
@[simp] theorem ofMatrixHS_toMatrix {n : ℕ} (x : HilbertSchmidtMat n) :
    ofMatrixHS x.toMatrix = x := rfl

section HSInstances

variable {n : ℕ}

instance instAddCommGroupHilbertSchmidtMat : AddCommGroup (HilbertSchmidtMat n) where
  add x y := ⟨x.toMatrix + y.toMatrix⟩
  add_assoc _ _ _ := HilbertSchmidtMat.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := HilbertSchmidtMat.ext (zero_add _)
  add_zero _ := HilbertSchmidtMat.ext (add_zero _)
  nsmul k x := ⟨k • x.toMatrix⟩
  nsmul_zero _ := HilbertSchmidtMat.ext (zero_nsmul _)
  nsmul_succ _ _ := HilbertSchmidtMat.ext (succ_nsmul _ _)
  neg x := ⟨-x.toMatrix⟩
  sub x y := ⟨x.toMatrix - y.toMatrix⟩
  sub_eq_add_neg _ _ := HilbertSchmidtMat.ext (sub_eq_add_neg _ _)
  zsmul k x := ⟨k • x.toMatrix⟩
  zsmul_zero' _ := HilbertSchmidtMat.ext (zero_zsmul _)
  zsmul_succ' _ _ := HilbertSchmidtMat.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := HilbertSchmidtMat.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := HilbertSchmidtMat.ext (neg_add_cancel _)
  add_comm _ _ := HilbertSchmidtMat.ext (add_comm _ _)

instance instOneHilbertSchmidtMat : One (HilbertSchmidtMat n) := ⟨⟨1⟩⟩

instance instSMulComplexHilbertSchmidtMat : SMul ℂ (HilbertSchmidtMat n) where
  smul c x := ⟨c • x.toMatrix⟩

instance instSMulRealHilbertSchmidtMat : SMul ℝ (HilbertSchmidtMat n) where
  smul r x := ⟨(r : ℂ) • x.toMatrix⟩

instance instIsScalarTowerRealComplexHS :
    IsScalarTower ℝ ℂ (HilbertSchmidtMat n) where
  smul_assoc r c x := HilbertSchmidtMat.ext (by
    change ((r • c : ℂ)) • x.toMatrix = (r : ℂ) • (c • x.toMatrix)
    rw [Complex.real_smul, mul_smul])

instance instModuleComplexHilbertSchmidtMat : Module ℂ (HilbertSchmidtMat n) where
  one_smul _ := HilbertSchmidtMat.ext (one_smul _ _)
  mul_smul _ _ _ := HilbertSchmidtMat.ext (mul_smul _ _ _)
  smul_zero _ := HilbertSchmidtMat.ext (smul_zero _)
  smul_add _ _ _ := HilbertSchmidtMat.ext (smul_add _ _ _)
  add_smul _ _ _ := HilbertSchmidtMat.ext (add_smul _ _ _)
  zero_smul _ := HilbertSchmidtMat.ext (zero_smul _ _)

instance instModuleRealHilbertSchmidtMat : Module ℝ (HilbertSchmidtMat n) where
  one_smul x := HilbertSchmidtMat.ext (by change ((1 : ℝ) : ℂ) • x.toMatrix = _; simp)
  mul_smul r₁ r₂ x := HilbertSchmidtMat.ext (by
    change (((r₁ * r₂ : ℝ) : ℂ)) • x.toMatrix = (r₁ : ℂ) • ((r₂ : ℂ) • x.toMatrix)
    rw [Complex.ofReal_mul, mul_smul])
  smul_zero _ := HilbertSchmidtMat.ext (smul_zero _)
  smul_add _ _ _ := HilbertSchmidtMat.ext (smul_add _ _ _)
  add_smul r₁ r₂ x := HilbertSchmidtMat.ext (by
    change (((r₁ + r₂ : ℝ) : ℂ)) • x.toMatrix = (r₁ : ℂ) • x.toMatrix + (r₂ : ℂ) • x.toMatrix
    rw [Complex.ofReal_add, add_smul])
  zero_smul x := HilbertSchmidtMat.ext (by
    change ((0 : ℝ) : ℂ) • x.toMatrix = (0 : Matrix (Fin n) (Fin n) ℂ); simp)

instance instStarAddMonoidHilbertSchmidtMat : StarAddMonoid (HilbertSchmidtMat n) where
  star x := ⟨x.toMatrixᴴ⟩
  star_involutive _ := HilbertSchmidtMat.ext (Matrix.conjTranspose_conjTranspose _)
  star_add _ _ := HilbertSchmidtMat.ext (Matrix.conjTranspose_add _ _)

instance instStarModuleComplexHilbertSchmidtMat : StarModule ℂ (HilbertSchmidtMat n) where
  star_smul c x := HilbertSchmidtMat.ext (Matrix.conjTranspose_smul c x.toMatrix)

@[simp] theorem toMatrix_zero : (0 : HilbertSchmidtMat n).toMatrix = 0 := rfl
@[simp] theorem toMatrix_one : (1 : HilbertSchmidtMat n).toMatrix = 1 := rfl
@[simp] theorem toMatrix_add (x y : HilbertSchmidtMat n) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl
@[simp] theorem toMatrix_sub (x y : HilbertSchmidtMat n) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl
@[simp] theorem toMatrix_neg (x : HilbertSchmidtMat n) : (-x).toMatrix = -x.toMatrix := rfl
@[simp] theorem toMatrix_smul (c : ℂ) (x : HilbertSchmidtMat n) :
    (c • x).toMatrix = c • x.toMatrix := rfl
@[simp] theorem toMatrix_star (x : HilbertSchmidtMat n) : (star x).toMatrix = x.toMatrixᴴ := rfl

/-- Linear embedding `HS_n → EuclideanSpace ℂ (Fin n × Fin n)` scaled by `(√n)⁻¹`. -/
def hsToEuclidean (n : ℕ) : HilbertSchmidtMat n →+ EuclideanSpace ℂ (Fin n × Fin n) where
  toFun x := ((Real.sqrt n)⁻¹ : ℂ) • WithLp.toLp 2 (fun p : Fin n × Fin n ↦ x.toMatrix p.1 p.2)
  map_zero' := by ext ⟨i, j⟩; simp
  map_add' x y := by ext ⟨i, j⟩; simp [mul_add]

theorem hsToEuclidean_injective [NeZero n] : Function.Injective (hsToEuclidean n) := by
  intro x y h
  have hsqrt : ((Real.sqrt n)⁻¹ : ℂ) ≠ 0 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr hn))
  ext i j
  have hij := congrArg (fun v : EuclideanSpace ℂ (Fin n × Fin n) ↦ v (i, j)) h
  exact mul_left_cancel₀ hsqrt hij

instance instNormedAddCommGroupHilbertSchmidtMat [NeZero n] :
    NormedAddCommGroup (HilbertSchmidtMat n) :=
  NormedAddCommGroup.induced (HilbertSchmidtMat n) (EuclideanSpace ℂ (Fin n × Fin n))
    (hsToEuclidean n) (hsToEuclidean_injective (n := n))

theorem norm_hsMat_eq [NeZero n] (x : HilbertSchmidtMat n) :
    ‖x‖ = ‖hsToEuclidean n x‖ := rfl

theorem norm_hsMat_sq [NeZero n] (x : HilbertSchmidtMat n) :
    ‖x‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖x.toMatrix i j‖ ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [norm_hsMat_eq, hsToEuclidean, AddMonoidHom.coe_mk, ZeroHom.coe_mk, norm_smul, mul_pow,
    ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

instance instNormedSpaceComplexHilbertSchmidtMat [NeZero n] :
    NormedSpace ℂ (HilbertSchmidtMat n) where
  norm_smul_le c x := by
    change ‖hsToEuclidean n (c • x)‖ ≤ ‖c‖ * ‖hsToEuclidean n x‖
    have hsm : hsToEuclidean n (c • x) = c • hsToEuclidean n x := by
      ext ⟨i, j⟩; simp only [hsToEuclidean, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.smul_apply,
        toMatrix_smul, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsm, norm_smul]

instance instInnerComplexHilbertSchmidtMat : Inner ℂ (HilbertSchmidtMat n) where
  inner y x := (n : ℂ)⁻¹ * (x.toMatrix * y.toMatrixᴴ).trace

theorem inner_hsMat_def (y x : HilbertSchmidtMat n) :
    ⟪y, x⟫_ℂ = (n : ℂ)⁻¹ * (x.toMatrix * y.toMatrixᴴ).trace := rfl

theorem inner_hsMat_eq_sum (y x : HilbertSchmidtMat n) :
    ⟪y, x⟫_ℂ = (n : ℂ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, star (y.toMatrix i j) * x.toMatrix i j := by
  rw [inner_hsMat_def, Matrix.trace]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

instance instInnerProductSpaceComplexHilbertSchmidtMat [NeZero n] :
    InnerProductSpace ℂ (HilbertSchmidtMat n) where
  norm_sq_eq_re_inner x := by
    rw [norm_hsMat_sq, inner_hsMat_eq_sum, RCLike.re_to_complex, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  conj_inner_symm y x := by
    change star ((n : ℂ)⁻¹ * (y.toMatrix * x.toMatrixᴴ).trace) =
      (n : ℂ)⁻¹ * (x.toMatrix * y.toMatrixᴴ).trace
    rw [star_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_comm]
  add_left x y z := by
    simp only [inner_hsMat_def, toMatrix_add, Matrix.conjTranspose_add, mul_add, Matrix.trace_add]
  smul_left x y c := by
    simp only [inner_hsMat_def, toMatrix_smul, Matrix.conjTranspose_smul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, starRingEnd_apply]
    ring

instance instIsHilbertStarSpaceHilbertSchmidtMat [NeZero n] :
    IsHilbertStarSpace (HilbertSchmidtMat n) where
  inner_star_star y x := by
    simp only [inner_hsMat_def, toMatrix_star, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.trace_mul_comm, star_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_comm]

theorem star_one_hsMat : star (1 : HilbertSchmidtMat n) = 1 :=
  HilbertSchmidtMat.ext Matrix.conjTranspose_one

theorem norm_one_hsMat [NeZero n] : ‖(1 : HilbertSchmidtMat n)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_hsMat_def, toMatrix_one, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hn]
    simp

/-- The unital Hilbert–Schmidt cone `HS_n^+ = hilbertCone 1` (`main.tex` lines 4218–4224). -/
def hsMatCone (n : ℕ) [NeZero n] : Set (HilbertSchmidtMat n) :=
  hilbertCone (1 : HilbertSchmidtMat n)

theorem hsMatCone_def (n : ℕ) [NeZero n] :
    hsMatCone n = hilbertCone (1 : HilbertSchmidtMat n) := rfl

@[simp] theorem mem_hsMatCone_iff [NeZero n] {x : HilbertSchmidtMat n} :
    x ∈ hsMatCone n ↔ x ∈ hilbertCone (1 : HilbertSchmidtMat n) := Iff.rfl

theorem inner_one_hsMat (x : HilbertSchmidtMat n) :
    ⟪(1 : HilbertSchmidtMat n), x⟫_ℂ = (n : ℂ)⁻¹ * x.toMatrix.trace := by
  rw [inner_hsMat_def, toMatrix_one, Matrix.conjTranspose_one, Matrix.mul_one]

end HSInstances

/-- **Proposition (Section 4.8, line 4226)**: for `n < 3` (`n = 1, 2`), the Hilbert–Schmidt unital
cone `HS_n^+` coincides with the standard positive semidefinite cone `M_n^+`. -/
theorem mem_hsMatCone_iff_posSemidef_of_lt_three {n : ℕ} [NeZero n] (hn : n < 3)
    (x : HilbertSchmidtMat n) :
    x ∈ hsMatCone n ↔ x.toMatrix.PosSemidef := by
  obtain rfl | rfl : n = 1 ∨ n = 2 := by have := NeZero.pos n; omega
  · let a : ℂ := x.toMatrix 0 0
    have hstar : star x = x ↔ a.im = 0 := by
      constructor
      · intro h
        have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
          (congrArg HilbertSchmidtMat.toMatrix h)
        exact Complex.conj_eq_iff_im.mp (by simpa [a, Matrix.conjTranspose_apply] using h00)
      · intro him; ext i j; fin_cases i; fin_cases j
        simpa [a, Matrix.conjTranspose_apply] using Complex.conj_eq_iff_im.mpr him
    have hin : ⟪(1 : HilbertSchmidtMat 1), x⟫_ℂ = a := by
      simp [inner_one_hsMat, Matrix.trace, a]
    have hproj0 : projPerp (1 : HilbertSchmidtMat 1) x = 0 := by
      rw [projPerp_apply, hin]; ext i j; fin_cases i; fin_cases j; simp [a]
    rw [mem_hsMatCone_iff, mem_hilbertCone_iff_projPerp star_one_hsMat norm_one_hsMat,
      hproj0, norm_zero, hin, hstar, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨him, hre⟩
      refine ⟨by ext i j; fin_cases i; fin_cases j
                 simpa [a, Matrix.conjTranspose_apply] using Complex.conj_eq_iff_im.mpr him,
              fun v ↦ ?_⟩
      have hval : star v ⬝ᵥ (x.toMatrix *ᵥ v) = ((Complex.normSq (v 0) : ℝ) : ℂ) * a := by
        simp [dotProduct, Matrix.mulVec, Complex.normSq_eq_conj_mul_self, a]; ring
      rw [hval]
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩)
        (Complex.nonneg_iff.mpr ⟨hre, him.symm⟩)
    · rintro ⟨hherm, hpos⟩
      have him : a.im = 0 := hstar.mp (HilbertSchmidtMat.ext hherm)
      have hv := hpos (fun _ ↦ (1 : ℂ))
      have hval : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ (x.toMatrix *ᵥ fun _ ↦ (1 : ℂ)) = a := by
        simp [dotProduct, Matrix.mulVec, a]
      rw [hval, Complex.nonneg_iff] at hv
      exact ⟨him, hv.1⟩
  · let A := x.toMatrix
    have hherm_iff : star x = x ↔ A.IsHermitian :=
      ⟨fun h ↦ congrArg HilbertSchmidtMat.toMatrix h, fun h ↦ HilbertSchmidtMat.ext h⟩
    rw [mem_hsMatCone_iff, mem_hilbertCone_iff_projPerp star_one_hsMat norm_one_hsMat,
      hherm_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine and_congr_right fun hA ↦ ?_
    have h00_im : (A 0 0).im = 0 := Complex.conj_eq_iff_im.mp <| by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix _ _ ℂ ↦ M 0 0) hA.eq
    have h11_im : (A 1 1).im = 0 := Complex.conj_eq_iff_im.mp <| by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix _ _ ℂ ↦ M 1 1) hA.eq
    have h10_eq : A 1 0 = star (A 0 1) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun M : Matrix _ _ ℂ ↦ M 1 0) hA.eq).symm
    let r0 : ℝ := (A 0 0).re
    let r1 : ℝ := (A 1 1).re
    let b : ℂ := A 0 1
    have hA00 : A 0 0 = (r0 : ℂ) := Complex.ext rfl h00_im
    have hA11 : A 1 1 = (r1 : ℂ) := Complex.ext rfl h11_im
    have htr : (⟪(1 : HilbertSchmidtMat 2), x⟫_ℂ).re = (r0 + r1) / 2 := by
      rw [inner_one_hsMat, Matrix.trace, Fin.sum_univ_two]
      simp [A, r0, r1, div_eq_inv_mul]
    have hnorm_sq : ‖x‖ ^ 2 = (r0 ^ 2 + r1 ^ 2 + 2 * ‖b‖ ^ 2) / 2 := by
      rw [norm_hsMat_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      change (2 : ℝ)⁻¹ * ((‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2) + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)) = _
      rw [hA00, hA11, h10_eq, Complex.norm_real, Complex.norm_real, norm_star,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hproj_sq : ‖projPerp (1 : HilbertSchmidtMat 2) x‖ ^ 2 =
        ((r0 - r1) / 2) ^ 2 + ‖b‖ ^ 2 := by
      have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq norm_one_hsMat x
      have hin_norm : ‖⟪(1 : HilbertSchmidtMat 2), x⟫_ℂ‖ ^ 2 = ((r0 + r1) / 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, htr,
          inner_real_of_hermitian (hherm_iff.mpr hA) star_one_hsMat]
        ring
      linarith
    have hcone_iff :
        ‖projPerp (1 : HilbertSchmidtMat 2) x‖ ≤ (⟪(1 : HilbertSchmidtMat 2), x⟫_ℂ).re ↔
        0 ≤ r0 + r1 ∧ ‖b‖ ^ 2 ≤ r0 * r1 := by
      rw [htr]; constructor
      · intro h
        have hnn : 0 ≤ (r0 + r1) / 2 := (norm_nonneg _).trans h
        have hsq := (sq_le_sq₀ (norm_nonneg _) hnn).mpr h
        rw [hproj_sq] at hsq
        exact ⟨by linarith, by nlinarith⟩
      · rintro ⟨hsum, hdet⟩
        exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (by rw [hproj_sq]; nlinarith)
    have hquad : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ (A *ᵥ v) =
        ((r0 * ‖v 0‖ ^ 2 + r1 * ‖v 1‖ ^ 2 + 2 * (star (v 0) * b * v 1).re : ℝ) : ℂ) := fun v ↦ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hA00, hA11, h10_eq]
      have hsq0 : star (v 0) * ((r0 : ℂ) * v 0) = ((r0 * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ (v 0)),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hsq1 : star (v 1) * ((r1 : ℂ) * v 1) = ((r1 * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ (v 1)),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hcross : star (v 0) * (b * v 1) + star (v 1) * (star b * v 0) =
          ((2 * (star (v 0) * b * v 1).re : ℝ) : ℂ) := by
        set z : ℂ := star (v 0) * b * v 1
        have hcz : star (v 1) * (star b * v 0) = star z := by
          simp [z, mul_left_comm, mul_comm]
        rw [show star (v 0) * (b * v 1) = z by simp [z, mul_assoc], hcz, Complex.star_def,
          Complex.add_conj]
      calc star (v 0) * ((r0 : ℂ) * v 0 + b * v 1) + star (v 1) * (star b * v 0 + (r1 : ℂ) * v 1)
          = (star (v 0) * ((r0 : ℂ) * v 0) + star (v 1) * ((r1 : ℂ) * v 1)) +
              (star (v 0) * (b * v 1) + star (v 1) * (star b * v 0)) := by ring
        _ = _ := by rw [hsq0, hsq1, hcross]; push_cast; ring
    rw [hcone_iff]; constructor
    · rintro ⟨hsum, hdet⟩ v
      rw [hquad v, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      have hr0 : 0 ≤ r0 := by nlinarith [sq_nonneg ‖b‖]
      have hr1 : 0 ≤ r1 := by nlinarith [sq_nonneg ‖b‖]
      have hcs : |(star (v 0) * b * v 1).re| ≤ ‖b‖ * ‖v 0‖ * ‖v 1‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, norm_star]; ring)
      have ham : ‖b‖ * ‖v 0‖ * ‖v 1‖ ≤ Real.sqrt r0 * ‖v 0‖ * (Real.sqrt r1 * ‖v 1‖) := by
        have hble : ‖b‖ ≤ Real.sqrt (r0 * r1) :=
          (Real.le_sqrt (norm_nonneg b) (mul_nonneg hr0 hr1)).mpr hdet
        rw [Real.sqrt_mul hr0] at hble
        calc ‖b‖ * ‖v 0‖ * ‖v 1‖
            ≤ (Real.sqrt r0 * Real.sqrt r1) * ‖v 0‖ * ‖v 1‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hble (norm_nonneg _)) (norm_nonneg _)
          _ = Real.sqrt r0 * ‖v 0‖ * (Real.sqrt r1 * ‖v 1‖) := by ring
      have hsq : 2 * (Real.sqrt r0 * ‖v 0‖ * (Real.sqrt r1 * ‖v 1‖)) ≤
          r0 * ‖v 0‖ ^ 2 + r1 * ‖v 1‖ ^ 2 := by
        have h := sq_nonneg (Real.sqrt r0 * ‖v 0‖ - Real.sqrt r1 * ‖v 1‖)
        have h1 : (Real.sqrt r0 * ‖v 0‖) ^ 2 = r0 * ‖v 0‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr0]
        have h2 : (Real.sqrt r1 * ‖v 1‖) ^ 2 = r1 * ‖v 1‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr1]
        nlinarith
      linarith [(abs_le.mp hcs).1]
    · intro hpos
      have hr0 : 0 ≤ r0 := by
        have h := hpos ![1, 0]; rw [hquad, Complex.nonneg_iff] at h; simpa using h.1
      have hr1 : 0 ≤ r1 := by
        have h := hpos ![0, 1]; rw [hquad, Complex.nonneg_iff] at h; simpa using h.1
      refine ⟨by linarith, ?_⟩
      rcases eq_or_lt_of_le hr0 with hr0_zero | hr0_pos
      · by_contra hgt; push Not at hgt
        have hb_pos : 0 < ‖b‖ ^ 2 := by rw [← hr0_zero, zero_mul] at hgt; exact hgt
        let t : ℝ := r1 / ‖b‖ ^ 2 + 1
        let v : Fin 2 → ℂ := ![(-t : ℂ) * b, 1]
        have hv := hpos v
        rw [hquad v, Complex.nonneg_iff, Complex.ofReal_re] at hv
        have hcross : (star (v 0) * b * v 1).re = -t * ‖b‖ ^ 2 := by
          simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, star_mul',
            Complex.star_def, map_neg, Complex.conj_ofReal]
          rw [mul_assoc, mul_comm (starRingEnd ℂ b) b, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            neg_mul, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        have hv_le : 0 ≤ r1 + 2 * (-t * ‖b‖ ^ 2) := by
          have h1 := hv.1
          rw [← hr0_zero, zero_mul, zero_add, hcross] at h1
          simpa [v] using h1
        have ht_mul : t * ‖b‖ ^ 2 = r1 + ‖b‖ ^ 2 := by
          dsimp only [t]; rw [add_mul, div_mul_cancel₀ _ hb_pos.ne', one_mul]
        linarith
      · let v : Fin 2 → ℂ := ![-b, (r0 : ℂ)]
        have hv := hpos v
        rw [hquad v, Complex.nonneg_iff, Complex.ofReal_re] at hv
        have hcross : (star (v 0) * b * v 1).re = -r0 * ‖b‖ ^ 2 := by
          simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, neg_mul,
            Complex.star_def, mul_comm (starRingEnd ℂ b) b, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          rw [← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
          ring
        have hnorm0 : ‖v 0‖ ^ 2 = ‖b‖ ^ 2 := by simp [v]
        have hnorm1 : ‖v 1‖ ^ 2 = r0 ^ 2 := by
          simp [v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hv_re : 0 ≤ r0 * ‖b‖ ^ 2 + r1 * r0 ^ 2 + 2 * (-r0 * ‖b‖ ^ 2) := by
          have h1 := hv.1
          rw [hnorm0, hnorm1, hcross] at h1
          exact h1
        nlinarith

/-- **Remark (Section 4.8, line 4268)**: for every `n ≥ 3`, `HS_n^+ ≠ M_n^+`; specifically,
embedding Dosi's trace-zero Hermitian `3 × 3` matrix
`x₀ = (1/√2) [[1, 0, 1], [0, -1, 1], [1, 1, 0]]` in the upper-left `3 × 3` block yields
`x = x₀ + 1 ∈ hsMatCone n` whose underlying matrix is not positive semidefinite. -/
theorem exists_mem_hsMatCone_not_posSemidef {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ x : HilbertSchmidtMat n, x ∈ hsMatCone n ∧ ¬ x.toMatrix.PosSemidef := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Fin.val h
  have h02 : i0 ≠ i2 := fun h ↦ by simpa [i0, i2] using congrArg Fin.val h
  have h12 : i1 ≠ i2 := fun h ↦ by simpa [i1, i2] using congrArg Fin.val h
  let c : ℝ := (Real.sqrt 2)⁻¹
  let A₀ : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
    if (i = i0 ∧ j = i0) ∨ (i = i0 ∧ j = i2) ∨ (i = i2 ∧ j = i0) ∨
        (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i1) then (c : ℂ)
    else if i = i1 ∧ j = i1 then (-c : ℂ)
    else 0
  let x₀ : HilbertSchmidtMat n := ⟨A₀⟩
  have hA₀_star : A₀ᴴ = A₀ := by
    ext i j; rw [Matrix.conjTranspose_apply]
    have hsymm : A₀ j i = A₀ i j := by
      dsimp only [A₀]
      have hP : ((j = i0 ∧ i = i0) ∨ (j = i0 ∧ i = i2) ∨ (j = i2 ∧ i = i0) ∨
          (j = i1 ∧ i = i2) ∨ (j = i2 ∧ i = i1)) ↔
          ((i = i0 ∧ j = i0) ∨ (i = i0 ∧ j = i2) ∨ (i = i2 ∧ j = i0) ∨
          (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i1)) := by tauto
      have hQ : (j = i1 ∧ i = i1) ↔ (i = i1 ∧ j = i1) := by tauto
      simp only [hP, hQ]
    rw [hsymm]; dsimp only [A₀]; split_ifs <;> simp
  have hx₀_star : star x₀ = x₀ := HilbertSchmidtMat.ext hA₀_star
  have htr0 : A₀.trace = 0 := by
    rw [Matrix.trace]
    have hsub : ∀ i : Fin n, i ∉ ({i0, i1} : Finset (Fin n)) → A₀.diag i = 0 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Matrix.diag, A₀, hi.1, hi.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))
        (fun i _ hi ↦ hsub i hi), Finset.sum_pair h01]
    simp [Matrix.diag, A₀, h01, h02, h12, h01.symm]
  have hx₀_perp : ⟪(1 : HilbertSchmidtMat n), x₀⟫_ℂ = 0 := by
    rw [inner_one_hsMat]; simp [x₀, htr0]
  have hx₀_norm_le : ‖x₀‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_hsMat_sq, one_pow]
    let S3 : Finset (Fin n) := {i0, i1, i2}
    have hrow0 : ∀ i : Fin n, i ∉ S3 → ∑ j : Fin n, ‖A₀ i j‖ ^ 2 = 0 := fun i hi ↦ by
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [A₀, hi.1, hi.2.1, hi.2.2]
    have hcol0 : ∀ i j : Fin n, j ∉ S3 → ‖A₀ i j‖ ^ 2 = 0 := fun i j hj ↦ by
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [A₀, hj.1, hj.2.1, hj.2.2]
    have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt zero_le_two]
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, ‖A₀ i j‖ ^ 2 = 3 := by
      rw [← Finset.sum_subset (Finset.subset_univ S3) (fun i _ hi ↦ hrow0 i hi)]
      have hinner : ∀ i ∈ S3, ∑ j : Fin n, ‖A₀ i j‖ ^ 2 = ∑ j ∈ S3, ‖A₀ i j‖ ^ 2 := fun i _ ↦
        (Finset.sum_subset (Finset.subset_univ S3) (fun j _ hj ↦ hcol0 i j hj)).symm
      rw [Finset.sum_congr rfl hinner]
      simp only [S3, Finset.sum_insert (by simp [h01, h02] : i0 ∉ ({i1, i2} : Finset (Fin n))),
        Finset.sum_pair h12]
      simp [A₀, h01, h02, h12, h01.symm, h02.symm, h12.symm]
      linarith [hc_sq]
    change (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖A₀ i j‖ ^ 2 ≤ 1
    rw [hsum_eq]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    rw [inv_mul_le_iff₀ hn_pos]; linarith
  refine ⟨x₀ + 1, ?_, ?_⟩
  · have hmem := add_smul_unit_mem_hilbertCone star_one_hsMat norm_one_hsMat
      (mem_hilbertHermPerp_iff.mpr ⟨hx₀_star, hx₀_perp⟩) (r := 1) hx₀_norm_le
    simpa using hmem
  · intro hpsd
    let v : Fin n → ℂ := fun i ↦ if i = i1 then 1 else if i = i2 then -1 else 0
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    have h11 : A₀ i1 i1 = (-c : ℂ) := by simp [A₀, h01.symm, h12]
    have h12_v : A₀ i1 i2 = (c : ℂ) := by simp [A₀]
    have h21_v : A₀ i2 i1 = (c : ℂ) := by simp [A₀]
    have h22 : A₀ i2 i2 = 0 := by simp [A₀, h02.symm, h12.symm]
    have hv_val : star v ⬝ᵥ ((x₀ + 1).toMatrix *ᵥ v) = ((2 - 3 * c : ℝ) : ℂ) := by
      have hv_supp : ∀ i : Fin n, i ∉ ({i1, i2} : Finset (Fin n)) → v i = 0 := fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, hi.1, hi.2]
      have hmul : ∀ i : Fin n, ((x₀ + 1).toMatrix *ᵥ v) i =
          (x₀ + 1).toMatrix i i1 * v i1 + (x₀ + 1).toMatrix i i2 * v i2 := fun i ↦ by
        rw [Matrix.mulVec, dotProduct,
          ← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset (Fin n)))
            (fun j _ hj ↦ by rw [hv_supp j hj, mul_zero]),
          Finset.sum_pair h12]
      rw [dotProduct,
        ← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset (Fin n)))
          (fun i _ hi ↦ by simp [hv_supp i hi]),
        Finset.sum_pair h12, hmul i1, hmul i2]
      have hadd_entry : ∀ i j : Fin n,
          (x₀ + 1).toMatrix i j = A₀ i j + (1 : Matrix (Fin n) (Fin n) ℂ) i j := fun _ _ ↦ rfl
      simp only [hadd_entry, h11, h12_v, h21_v, h22, Matrix.one_apply, ↓reduceIte, h12, h12.symm,
        v, Pi.star_apply, star_one, star_neg]
      push_cast; ring
    rw [hv_val, Complex.nonneg_iff, Complex.ofReal_re] at hv
    have hlt : 2 < 3 * c := by
      have hsq2 : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      have h2s : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
      dsimp only [c]
      rw [← div_eq_mul_inv, lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      exact h2s
    linarith [hv.1]

end HilbertSchmidtSystem

end

end Papers.arxiv_1811_01170

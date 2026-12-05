module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Galvin, "An elementary proof of an
   isoperimetric inequality for paths with finite $p$-variation", arXiv:1801.00303v1,
   https://arxiv.org/abs/1801.00303. Original paper copyright (c) 2016-2018 George Galvin
   (August 2016 manuscript, submitted 2017-12-31), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_00303.Winding
public import PaperLib.Analysis.BoundedVariation.PVariation.Basic

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Basepoint-Translated Path Concatenation and Winding Additivity

Basepoint-translated path concatenation `pathStar`, evaluation and continuity properties on
`Set.Icc 0 1`, trace avoidance characterization, general shifted winding-number additivity,
common-basepoint additivity, and an explicit finite-$1$-variation counterexample showing that
unshifted additivity can fail when basepoints disagree, formalized from George Galvin, *An
elementary proof of an isoperimetric inequality for paths with finite $p$-variation*
(`arXiv:1801.00303v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1801_00303.pathStar`,
  `Papers.arxiv_1801_00303.pathStar_def`,
  `Papers.arxiv_1801_00303.pathStar_of_le_half`,
  `Papers.arxiv_1801_00303.pathStar_of_half_lt`,
  `Papers.arxiv_1801_00303.pathStar_of_half_le`,
  `Papers.arxiv_1801_00303.pathStar_zero`,
  `Papers.arxiv_1801_00303.pathStar_half`,
  `Papers.arxiv_1801_00303.pathStar_one`: basepoint-translated concatenation `β₁ ⋆ β₂` on
  `[0, 1]` and its branch evaluation identities.
- `Papers.arxiv_1801_00303.pathStar_closed`,
  `Papers.arxiv_1801_00303.continuousOn_pathStar`,
  `Papers.arxiv_1801_00303.notMem_image_pathStar_iff`: closure, continuity on `Set.Icc 0 1`,
  and trace avoidance characterization for `pathStar`.
- `Papers.arxiv_1801_00303.planarWindingNumber_pathStar`,
  `Papers.arxiv_1801_00303.planarWindingNumber_pathStar_of_eq`,
  `Papers.arxiv_1801_00303.exists_counterexample_planarWindingNumber_pathStar`: shifted
  winding-number additivity, common-basepoint additivity when `β₁ 1 = β₂ 0`, and a counterexample
  to unshifted additivity when `β₁ 1 ≠ β₂ 0`.

## Source correspondence

Corresponds to Lemma 2.1 (Eqs. (2)–(3), `GalvinWindingNumber.tex` lines 117–131) of
`arXiv:1801.00303v1`.

## Formalization notes

- **Lemma 2.1 (Eqs. (2)–(3), `arXiv:1801.00303v1` lines 117–131)**: Equation (2) defines
  $(\beta_1 \star \beta_2)(t) = \beta_2(2t - 1) - \beta_2(0) + \beta_1(1)$ for $t \in [1/2, 1]$,
  translating $\beta_2$ by $\beta_1(1) - \beta_2(0)$ so that $\beta_1 \star \beta_2$ is continuous
  at $t = 1/2$. For general closed loops $\beta_1, \beta_2$ with distinct basepoints
  $\beta_1(1) \neq \beta_2(0)$, this translation shifts the winding number of the second branch to
  $\eta(\beta_2, z + \beta_2(0) - \beta_1(1))$ (`planarWindingNumber_pathStar`), whereas the
  unshifted identity $\eta(\beta_1 \star \beta_2, z) = \eta(\beta_1, z) + \eta(\beta_2, z)$ in
  Eq. (3) need not hold (`exists_counterexample_planarWindingNumber_pathStar`). When
  $\beta_1(1) = \beta_2(0)$ (which holds in the polygonal triangle decomposition of Lemma 2.3 once
  the curve is split at shared vertices), the translation vanishes and unshifted additivity holds
  (`planarWindingNumber_pathStar_of_eq`). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1801_00303

open Set

/-! ### Basepoint-translated path concatenation and winding additivity -/

/-- Basepoint-translated concatenation `β₁ ⋆ β₂` of two planar paths on `[0, 1]`, traversing `β₁`
at double speed on `(-∞, 1/2]` and `β₂` translated by `β₁ 1 - β₂ 0` at double speed on
`(1/2, ∞)`. -/
noncomputable def pathStar (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 2 then β₁ (2 * t) else β₂ (2 * t - 1) - β₂ 0 + β₁ 1

/-- Explicit unfolding of `pathStar`. -/
theorem pathStar_def (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    pathStar β₁ β₂ t =
      if t ≤ 1 / 2 then β₁ (2 * t) else β₂ (2 * t - 1) - β₂ 0 + β₁ 1 := by
  rfl

/-- Evaluation of `pathStar β₁ β₂ t` for `t ≤ 1 / 2`. -/
theorem pathStar_of_le_half (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ≤ 1 / 2) :
    pathStar β₁ β₂ t = β₁ (2 * t) := by
  rw [pathStar_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Evaluation of `pathStar β₁ β₂ t` for `1 / 2 < t`. -/
theorem pathStar_of_half_lt (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 1 / 2 < t) :
    pathStar β₁ β₂ t = β₂ (2 * t - 1) - β₂ 0 + β₁ 1 := by
  rw [pathStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- Evaluation of `pathStar β₁ β₂ t` for `1 / 2 ≤ t` (including `t = 1 / 2`). -/
theorem pathStar_of_half_le (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 1 / 2 ≤ t) :
    pathStar β₁ β₂ t = β₂ (2 * t - 1) - β₂ 0 + β₁ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [pathStar_of_le_half β₁ β₂ le_rfl]; norm_num
  · exact pathStar_of_half_lt β₁ β₂ hlt

/-- Value of `pathStar β₁ β₂` at `t = 0`. -/
@[simp, grind =]
theorem pathStar_zero (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) : pathStar β₁ β₂ 0 = β₁ 0 := by
  rw [pathStar_of_le_half β₁ β₂ (by norm_num), mul_zero]

/-- Value of `pathStar β₁ β₂` at the midpoint `t = 2⁻¹`. -/
@[simp, grind =]
theorem pathStar_half (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) : pathStar β₁ β₂ 2⁻¹ = β₁ 1 := by
  rw [pathStar_of_le_half β₁ β₂ (by norm_num)]; norm_num

/-- Value of `pathStar β₁ β₂` at `t = 1`. -/
@[simp, grind =]
theorem pathStar_one (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    pathStar β₁ β₂ 1 = β₂ 1 - β₂ 0 + β₁ 1 := by
  rw [pathStar_of_half_lt β₁ β₂ (by norm_num)]; norm_num

/-- When `β₁ 1 = β₁ 0` and `β₂ 1 = β₂ 0`, `pathStar β₁ β₂` is closed (`pathStar β₁ β₂ 1 =
pathStar β₁ β₂ 0`). -/
theorem pathStar_closed {β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : β₁ 1 = β₁ 0) (h₂ : β₂ 1 = β₂ 0) :
    pathStar β₁ β₂ 1 = pathStar β₁ β₂ 0 := by
  rw [pathStar_one, pathStar_zero, h₂, sub_self, zero_add, h₁]

/-- Continuity of `pathStar β₁ β₂` on `Set.Icc 0 1` when `β₁` and `β₂` are continuous on
`Set.Icc 0 1`. -/
theorem continuousOn_pathStar {β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hβ₁ : ContinuousOn β₁ (Icc 0 1)) (hβ₂ : ContinuousOn β₂ (Icc 0 1)) :
    ContinuousOn (pathStar β₁ β₂) (Icc 0 1) := by
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have hc1 : ContinuousOn (fun t : ℝ ↦ β₁ (2 * t)) (Icc 0 (1 / 2)) :=
      hβ₁.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hc1.congr fun t ht ↦ pathStar_of_le_half β₁ β₂ ht.2
  · have hc2 : ContinuousOn (fun t : ℝ ↦ β₂ (2 * t - 1) - β₂ 0 + β₁ 1) (Icc (1 / 2) 1) :=
      ((hβ₂.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub continuousOn_const).add
        continuousOn_const
    exact hc2.congr fun t ht ↦ pathStar_of_half_le β₁ β₂ ht.1

/-- Avoidance characterization for `pathStar β₁ β₂ '' Set.Icc 0 1`. -/
theorem notMem_image_pathStar_iff {β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∉ pathStar β₁ β₂ '' Icc 0 1 ↔
      z ∉ β₁ '' Icc 0 1 ∧ z + β₂ 0 - β₁ 1 ∉ β₂ '' Icc 0 1 := by
  constructor
  · intro hz
    refine ⟨fun ⟨s, hs, hzs⟩ ↦ hz ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩,
      fun ⟨s, hs, hzs⟩ ↦ hz ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩⟩
    · rw [pathStar_of_le_half β₁ β₂ (by linarith [hs.2])]
      simpa [mul_div_cancel₀ (s : ℝ) two_ne_zero] using hzs
    · rw [pathStar_of_half_le β₁ β₂ (by linarith [hs.1])]
      have harg : 2 * ((s + 1) / 2) - 1 = s := by ring
      rw [harg, hzs]; abel
  · rintro ⟨hz₁, hz₂⟩ ⟨t, ht, hzt⟩
    by_cases hth : t ≤ 1 / 2
    · rw [pathStar_of_le_half β₁ β₂ hth] at hzt
      exact hz₁ ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, hzt⟩
    · rw [pathStar_of_half_lt β₁ β₂ (not_le.mp hth)] at hzt
      refine hz₂ ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      rw [← hzt]; abel

/-- **Shifted winding-number additivity under `pathStar`.** For continuous closed paths `β₁, β₂`
on `[0, 1]`, `planarWindingNumber (pathStar β₁ β₂) z` equals `planarWindingNumber β₁ z +
planarWindingNumber β₂ (z + β₂ 0 - β₁ 1)` whenever `z ∉ β₁ '' Set.Icc 0 1` and
`z + β₂ 0 - β₁ 1 ∉ β₂ '' Set.Icc 0 1`. -/
theorem planarWindingNumber_pathStar {β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hβ₁ : ContinuousOn β₁ (Icc 0 1))
    (hβ₂ : ContinuousOn β₂ (Icc 0 1)) (hclosed₁ : β₁ 1 = β₁ 0) (hclosed₂ : β₂ 1 = β₂ 0)
    (hz₁ : z ∉ β₁ '' Icc 0 1) (hz₂ : z + β₂ 0 - β₁ 1 ∉ β₂ '' Icc 0 1) :
    planarWindingNumber (pathStar β₁ β₂) z =
      planarWindingNumber β₁ z + planarWindingNumber β₂ (z + β₂ 0 - β₁ 1) := by
  let β₂' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ β₂ t + (β₁ 1 - β₂ 0)
  have hβ₂'_cont : ContinuousOn β₂' (Icc 0 1) := hβ₂.add continuousOn_const
  have hβ₂'_closed : β₂' 0 = β₂' 1 := by simp [β₂', hclosed₂]
  have hz_shift : z - (β₁ 1 - β₂ 0) = z + β₂ 0 - β₁ 1 := by abel
  have hz₂' : z ∉ β₂' '' Icc 0 1 := by
    rintro ⟨t, ht, htz⟩; refine hz₂ ⟨t, ht, ?_⟩; dsimp only [β₂'] at htz; rw [← htz]; abel
  have hz_star : z ∉ pathStar β₁ β₂ '' Icc 0 1 := notMem_image_pathStar_iff.mpr ⟨hz₁, hz₂⟩
  rw [show planarWindingNumber β₂ (z + β₂ 0 - β₁ 1) = planarWindingNumber β₂' z by
      rw [planarWindingNumber_add_const, hz_shift],
    planarWindingNumber_eq_degree (continuousOn_pathStar hβ₁ hβ₂)
      (pathStar_closed hclosed₁ hclosed₂).symm hz_star,
    planarWindingNumber_eq_degree hβ₁ hclosed₁.symm hz₁,
    planarWindingNumber_eq_degree hβ₂'_cont hβ₂'_closed hz₂', ← Int.cast_add]
  congr 1
  have hbase : β₂' 0 = β₁ 0 := by simp [β₂', hclosed₁]
  let L₂ := directionCircleLoop hβ₂'_cont hβ₂'_closed hz₂'
  let L₂_cast : Path (directionCirclePt (β₁ 0) z
      (ne_of_notMem_image_Icc hz₁ (left_mem_Icc.mpr zero_le_one)))
      (directionCirclePt (β₁ 0) z
      (ne_of_notMem_image_Icc hz₁ (left_mem_Icc.mpr zero_le_one))) :=
    { toFun := L₂
      continuous_toFun := L₂.continuous
      source' := Circle.ext <| by
        rw [coe_directionCircleLoop_apply, coe_directionCirclePt,
          ← planeEquivComplex_unitDirection]
        change planeEquivComplex (unitDirection β₂' z 0) =
          planeEquivComplex (unitDirection β₁ z 0)
        simp only [unitDirection_def, hbase]
      target' := Circle.ext <| by
        rw [coe_directionCircleLoop_apply, coe_directionCirclePt,
          ← planeEquivComplex_unitDirection]
        change planeEquivComplex (unitDirection β₂' z 1) =
          planeEquivComplex (unitDirection β₁ z 0)
        simp only [unitDirection_def, ← hβ₂'_closed, hbase] }
  rw [← Circle.degree_congr L₂_cast L₂ (fun _ ↦ rfl), ← Circle.degree_trans]
  refine Circle.degree_congr _ _ fun t ↦ Circle.ext ?_
  rw [coe_directionCircleLoop_apply, Path.trans_apply]
  split_ifs with hth
  · rw [unitDirection_def, pathStar_of_le_half β₁ β₂ hth, ← unitDirection_def,
      coe_directionCircleLoop_apply]
  · have hstar : pathStar β₁ β₂ t = β₂' (2 * t - 1) := by
      rw [pathStar_of_half_lt β₁ β₂ (not_le.mp hth)]; dsimp only [β₂']; abel
    rw [unitDirection_def, hstar, ← unitDirection_def]
    change _ = (L₂ ⟨2 * ↑t - 1, _⟩ : ℂ)
    rw [coe_directionCircleLoop_apply]

/-- **Common-basepoint winding-number additivity under `pathStar`.** When `β₁ 1 = β₂ 0`, the
basepoint translation in `pathStar β₁ β₂` vanishes and unshifted winding-number additivity holds:
`planarWindingNumber (pathStar β₁ β₂) z = planarWindingNumber β₁ z + planarWindingNumber β₂ z`. -/
theorem planarWindingNumber_pathStar_of_eq {β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hβ₁ : ContinuousOn β₁ (Icc 0 1))
    (hβ₂ : ContinuousOn β₂ (Icc 0 1)) (hclosed₁ : β₁ 1 = β₁ 0) (hclosed₂ : β₂ 1 = β₂ 0)
    (hmatch : β₁ 1 = β₂ 0) (hz₁ : z ∉ β₁ '' Icc 0 1) (hz₂ : z ∉ β₂ '' Icc 0 1) :
    planarWindingNumber (pathStar β₁ β₂) z =
      planarWindingNumber β₁ z + planarWindingNumber β₂ z := by
  have hshift : z + β₂ 0 - β₁ 1 = z := by rw [hmatch, add_sub_cancel_right]
  simpa only [hshift] using
    planarWindingNumber_pathStar hβ₁ hβ₂ hclosed₁ hclosed₂ hz₁ (hshift.symm ▸ hz₂)

/-- **Counterexample to unshifted winding-number additivity when `β₁ 1 ≠ β₂ 0`.** The unit circles
`β₁ t = (cos (2πt), sin (2πt))` around `0` and `β₂ t = (4 + cos (2πt), sin (2πt))` around `(4, 0)`
are continuous closed planar curves of finite `1`-variation avoiding `z = (4, 0)` (together with
`pathStar β₁ β₂`), yet `planarWindingNumber (pathStar β₁ β₂) z = 0 ≠ 0 + 1 =
planarWindingNumber β₁ z + planarWindingNumber β₂ z`. -/
theorem exists_counterexample_planarWindingNumber_pathStar :
    ∃ (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)),
      ContinuousOn β₁ (Icc 0 1) ∧ ContinuousOn β₂ (Icc 0 1) ∧
      β₁ 1 = β₁ 0 ∧ β₂ 1 = β₂ 0 ∧
      HasFinitePVariationOn 1 β₁ (Icc 0 1) ∧ HasFinitePVariationOn 1 β₂ (Icc 0 1) ∧
      z ∉ β₁ '' Icc 0 1 ∧ z ∉ β₂ '' Icc 0 1 ∧ z ∉ pathStar β₁ β₂ '' Icc 0 1 ∧
      planarWindingNumber (pathStar β₁ β₂) z ≠
        planarWindingNumber β₁ z + planarWindingNumber β₂ z := by
  let β₁ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ planeVec (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))
  let z : EuclideanSpace ℝ (Fin 2) := planeVec 4 0
  let β₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ β₁ t + z
  have hβ₁_eq : β₁ = fun t ↦ planeEquivComplex.symm
      ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I) := by
    funext t; apply planeEquivComplex.injective
    rw [LinearIsometryEquiv.apply_symm_apply, planeEquivComplex_planeVec]
  have hβ₁_cont : Continuous β₁ := by rw [hβ₁_eq]; fun_prop
  have hβ₂_cont : Continuous β₂ := hβ₁_cont.add continuous_const
  have hβ₁_closed : β₁ 1 = β₁ 0 := by simp [β₁]
  have hβ₂_closed : β₂ 1 = β₂ 0 := by simp [β₂, hβ₁_closed]
  have hβ₁_norm : ∀ t : ℝ, ‖β₁ t‖ = 1 := fun t ↦ by
    rw [norm_planeVec, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hz_norm : ‖z‖ = 4 := by
    rw [norm_planeVec, show (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hβ₁_var : HasFinitePVariationOn 1 β₁ (Icc 0 1) := by
    let Lmul : ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (2 * Real.pi)
    let e₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (planeVec 1 0)
    let e₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (planeVec 0 1)
    have hid : HasFinitePVariationOn 1 (id : ℝ → ℝ) (Icc 0 1) :=
      (hasFinitePVariationOn_one_iff id (Icc 0 1)).mpr (BoundedVariationOn.id_Icc 0 1)
    have hmul_var : HasFinitePVariationOn 1 (Lmul ∘ id) (Icc 0 1) :=
      Lmul.hasFinitePVariationOn_comp zero_le_one hid
    have hcos_var : HasFinitePVariationOn 1 (Real.cos ∘ Lmul ∘ id) (Icc 0 1) :=
      Real.lipschitzWith_cos.hasFinitePVariationOn_comp zero_le_one hmul_var
    have hsin_var : HasFinitePVariationOn 1 (Real.sin ∘ Lmul ∘ id) (Icc 0 1) :=
      Real.lipschitzWith_sin.hasFinitePVariationOn_comp zero_le_one hmul_var
    have hsum_eq : β₁ = (e₀ ∘ Real.cos ∘ Lmul ∘ id) + (e₁ ∘ Real.sin ∘ Lmul ∘ id) := by
      funext t
      simp only [β₁, Lmul, e₀, e₁, Pi.add_apply, Function.comp_apply, id_eq,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        planeVec_smul, mul_one, mul_zero, planeVec_add, add_zero, zero_add]
      rw [mul_comm t (2 * Real.pi)]
    rw [hsum_eq]
    exact (e₀.hasFinitePVariationOn_comp zero_le_one hcos_var).add
      (e₁.hasFinitePVariationOn_comp zero_le_one hsin_var) le_rfl
  have hβ₂_var : HasFinitePVariationOn 1 β₂ (Icc 0 1) := hβ₁_var.add_const z
  have hstar_norm : ∀ t : ℝ, ‖pathStar β₁ β₂ t‖ = 1 := fun t ↦ by
    rw [pathStar_def]; split_ifs
    · exact hβ₁_norm _
    · have h1 : β₁ (2 * t - 1) + z - (β₁ 0 + z) + β₁ 1 = β₁ (2 * t - 1) := by
        rw [hβ₁_closed]; abel
      dsimp only [β₂]; rw [h1, hβ₁_norm]
  have hz_not_β₁ : z ∉ β₁ '' Icc 0 1 := fun ⟨t, _, htz⟩ ↦ by
    have := congrArg norm htz; rw [hβ₁_norm, hz_norm] at this; norm_num at this
  have hz_not_β₂ : z ∉ β₂ '' Icc 0 1 := fun ⟨t, _, htz⟩ ↦ by
    have h0 : β₁ t = 0 := by
      dsimp only [β₂] at htz; exact add_right_cancel (htz.trans (zero_add z).symm)
    have := congrArg norm h0; rw [hβ₁_norm, norm_zero] at this; norm_num at this
  have hz_not_star : z ∉ pathStar β₁ β₂ '' Icc 0 1 := fun ⟨t, _, htz⟩ ↦ by
    have := congrArg norm htz; rw [hstar_norm, hz_norm] at this; norm_num at this
  have hw_β₁ : planarWindingNumber β₁ z = 0 := by
    rw [planarWindingNumber_eq_of_norm_sub_lt hβ₁_cont.continuousOn continuousOn_const
      hβ₁_closed.symm rfl (γ₁ := fun _ ↦ 0) (fun t _ ↦ by
        rw [sub_zero, zero_sub, norm_neg, hβ₁_norm, hz_norm]; norm_num),
      planarWindingNumber_const]
  have hw_star : planarWindingNumber (pathStar β₁ β₂) z = 0 := by
    rw [planarWindingNumber_eq_of_norm_sub_lt
      (continuousOn_pathStar hβ₁_cont.continuousOn hβ₂_cont.continuousOn) continuousOn_const
      (pathStar_closed hβ₁_closed hβ₂_closed).symm rfl (γ₁ := fun _ ↦ 0) (fun t _ ↦ by
        rw [sub_zero, zero_sub, norm_neg, hstar_norm, hz_norm]; norm_num),
      planarWindingNumber_const]
  have hw_β₂ : planarWindingNumber β₂ z = 1 := by
    dsimp only [β₂]; rw [planarWindingNumber_add_const, sub_self]
    have h0_not_β₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∉ β₁ '' Icc 0 1 := fun ⟨t, _, ht0⟩ ↦ by
      have := congrArg norm ht0; rw [hβ₁_norm, norm_zero] at this; norm_num at this
    have hlift : IsAngleLift β₁ 0 (fun t ↦ 2 * Real.pi * t) :=
      isAngleLift_iff.mpr
        ⟨(by fun_prop : Continuous fun t : ℝ ↦ 2 * Real.pi * t).continuousOn, fun t _ ↦ by
          rw [unitDirection_def, sub_zero, hβ₁_norm, inv_one, one_smul]⟩
    rw [planarWindingNumber_eq_of_isAngleLift hβ₁_cont.continuousOn h0_not_β₁ hlift]
    have hcalc : (2 * Real.pi * 1 - 2 * Real.pi * 0) / (2 * Real.pi) = 1 := by
      rw [mul_one, mul_zero, sub_zero, div_self Real.two_pi_pos.ne']
    exact hcalc
  refine ⟨β₁, β₂, z, hβ₁_cont.continuousOn, hβ₂_cont.continuousOn, hβ₁_closed, hβ₂_closed,
    hβ₁_var, hβ₂_var, hz_not_β₁, hz_not_β₂, hz_not_star, ?_⟩
  rw [hw_star, hw_β₁, hw_β₂]; norm_num

end Papers.arxiv_1801_00303

end

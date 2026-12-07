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

public import Papers.arxiv_1811_01170.UnitalMeasuresFactorization

/-!
# `L²`-Supports and `L²(X, μ)`-Factorization of Unital Positive Maps (Sections 5.4–5.5)

Formalization of the `L²`-support factorization setup at the end of Section 5.4 (lines 5305–5349)
and all of Section 5.5 (`K_μ`, `‖·‖_μ`, `\label{lemL111}`, `\label{lemL12}`, `\label{lemL13}`,
`\label{propMXO1}`, and concluding atomic-measure remark at lines 5351–5556) of Anar Dosi,
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking
maps* (`arXiv:1811.01170v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-1811.01170».exists_hermitian_hilbertBasis_stateSpaceL2RangeClosure`,
  `l2SupportOfBasis`, `l2SupportOfBasis_props`, `l2Support_sum_sq_eq_two_of_twoPoint`:
  Hermitian Hilbert basis `B` of `im(P)` extending `u`, the unital `L²`-support `σ` of type `2`
  with `∑_χ ‖σ_χ‖² = ‖ι‖₂² ≤ 2` and `‖σ_χ‖ ≤ 1`, and sharpness of the bound `2`.
* `Papers.«arxiv-1811.01170».l2FactorSubspace`, `l2FactorNorm`, `lemL111`: the real subspace
  `K_μ = im(ι*)_h`, the norm `‖η‖_μ = ‖η'‖₂` (`η = ι*(η')`), and Lemma `\label{lemL111}`.
* `Papers.«arxiv-1811.01170».IsL2Factorable`, `lemL12`, `lemL13`, `propMXO1`: `L²(X, μ)`-factorable
  mappings `T = S ∘ ι`, Lemmas `\label{lemL12}` and `\label{lemL13}`, Proposition
  `\label{propMXO1}`, and finite-rank automatic factorization for finite-support unital atomic
  exact `K`-measures.

## Source correspondence

* `main.tex`, Section 5.4 (lines 5305–5349): `L²`-support setup.
* `main.tex`, Section 5.5 (lines 5351–5556): `\label{lemL111}`,
  `\label{lemL12}`, `\label{lemL13}`, `\label{propMXO1}`.

## Formalization Notes

* In `arXiv:1811.01170v2`, Section 5.4 (lines 5332–5334), the type-`2` bound for the `L²`-support
  `σ` writes `∑_χ ‖σ_χ‖² ≤ ‖ι*‖₂ ≤ √2` (omitting the square on `‖ι*‖₂`); the true identity is
  `∑_χ ‖σ_χ‖² = ‖ι‖₂² ≤ 2` (`l2SupportOfBasis_props`), and `∑_χ ‖σ_χ‖² = 2 > √2` is attained by
  `μ_s` with `‖s₀‖ = 1` (`l2Support_sum_sq_eq_two_of_twoPoint`).
* In `arXiv:1811.01170v2`, Section 5.5 (lines 5555–5556), it is stated that Proposition
  `\label{propMXO1}` applies to every finite-support unital atomic measure `μ` on `X`. In fact,
  exactness is still required: taking `μ = μ_s` with `‖s₀‖ = 1/2` (which is finite-support unital
  atomic yet non-exact) gives `k ⊆ K_μ` with no positive `L²(X, μ)`-factorization
  (`propMXO1_finite_atomic_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ComplexConjugate ComplexOrder ENNReal NNReal InnerProductSpace Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Section 5.4 Factorization Setup: Unital `L²`-Support `σ` on `im(P)` (lines 5305–5349) -/

section L2SupportSetup

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]
variable {e : H} [IsHilbertUnit e]

/-- Existence of a Hermitian Hilbert basis `B` of `im(P) = stateSpaceL2RangeClosure e μ` containing
the unit vector `u = l2Unit μ` (lines 5315–5328). -/
theorem exists_hermitian_hilbertBasis_stateSpaceL2RangeClosure
    {μ : Measure (HilbertStateSpace e)} (_hμ : IsUnitalMeasure e μ)
    [IsProbabilityMeasure μ] :
    ∃ (κ : Type u) (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure e μ)),
      (∀ i : κ, star (b i : Lp ℂ 2 μ) = (b i : Lp ℂ 2 μ)) ∧
      ∃ i₀ : κ, (b i₀ : Lp ℂ 2 μ) = l2Unit μ := by
  let : Star (stateSpaceL2RangeClosure e μ) :=
    ⟨fun x ↦ ⟨star x.1, star_mem_stateSpaceL2RangeClosure x.2⟩⟩
  let : StarAddMonoid (stateSpaceL2RangeClosure e μ) :=
    { star_involutive := fun x ↦ Subtype.ext (star_star x.1)
      star_add := fun x y ↦ Subtype.ext (star_add x.1 y.1) }
  let : StarModule ℂ (stateSpaceL2RangeClosure e μ) :=
    { star_smul := fun c x ↦ Subtype.ext (star_smul c x.1) }
  let : IsHilbertStarSpace (stateSpaceL2RangeClosure e μ) :=
    ⟨fun x y ↦ inner_star_star x.1 y.1⟩
  let u₀ : stateSpaceL2RangeClosure e μ := ⟨l2Unit μ, l2Unit_mem_rangeClosure⟩
  obtain ⟨w, b, hb_st, i₀, hi₀⟩ := exists_hermitian_hilbertBasis_extending
    (Subtype.ext (star_l2Unit μ) : star u₀ = u₀) (norm_l2Unit_of_prob : ‖u₀‖ = 1)
  exact ⟨w, b, fun i ↦ congrArg Subtype.val (hb_st i), i₀, congrArg Subtype.val hi₀⟩

/-- The `L²`-support family `σ_χ = ι^*(χ) ∈ H` associated with a Hermitian Hilbert basis `b` of
`im(P) = stateSpaceL2RangeClosure e μ` (lines 5314–5338). -/
def l2SupportOfBasis (μ : Measure (HilbertStateSpace e)) [IsFiniteMeasure μ]
    {κ : Type*} (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure e μ)) (i : κ) : H :=
  (stateSpaceToL2 e μ).adjoint (b i : Lp ℂ 2 μ)

theorem l2SupportOfBasis_def (μ : Measure (HilbertStateSpace e)) [IsFiniteMeasure μ]
    {κ : Type*} (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure e μ)) (i : κ) :
    l2SupportOfBasis (e := e) μ b i = (stateSpaceToL2 e μ).adjoint (b i : Lp ℂ 2 μ) := rfl

/-- Properties of the unital `L²`-support `σ = l2SupportOfBasis μ b` and its state family
`S = {s_χ : χ ∈ B} ⊆ X` (Section 5.4, lines 5313–5349, with the sharp type-`2` identity
`∑_χ ‖σ_χ‖² = ‖ι‖₂² ≤ 2`). -/
theorem l2SupportOfBasis_props {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ)
    [IsProbabilityMeasure μ] {κ : Type*} (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure e μ))
    (hb_star : ∀ i : κ, star (b i : Lp ℂ 2 μ) = (b i : Lp ℂ 2 μ))
    {i₀ : κ} (hi₀ : (b i₀ : Lp ℂ 2 μ) = l2Unit μ) :
    let σ : κ → H := l2SupportOfBasis (e := e) μ b
    σ i₀ = e ∧
    (∀ i : κ, i ≠ i₀ → σ i ∈ closedUnitBallHermPerp e) ∧
    (∀ (ζ : H) (i : κ), ⟪σ i, ζ⟫_ℂ = ⟪(b i : Lp ℂ 2 μ), stateSpaceToL2 e μ ζ⟫_ℂ) ∧
    (∀ ζ : H, HasSum (fun i : κ ↦ ⟪σ i, ζ⟫_ℂ • (b i : Lp ℂ 2 μ)) (stateSpaceToL2 e μ ζ)) ∧
    IsUnitalHSupportIn e i₀ σ ∧
    IsHSupportOfType 2 e i₀ σ ∧
    (∑' i : κ, ‖σ i‖ ^ 2) = (stateSpaceToL2 e μ).hilbertSchmidtNorm ^ 2 ∧
    (∑' i : κ, ‖σ i‖ ^ 2) ≤ 2 ∧
    (∀ i : κ, i ≠ i₀ →
      toConj ((b i : Lp ℂ 2 μ) + l2Unit μ) ∈
        pairedStateSpace hilbertPairing (l2Unit μ) (l2UnitalCone μ) ∧
      (stateSpaceToL2 e μ).adjoint ((b i : Lp ℂ 2 μ) + l2Unit μ) = σ i + e) ∧
    (∀ ζ₀ ∈ hilbertHermPerp e,
      Summable (fun i : {i : κ // i ≠ i₀} ↦ (⟪σ i.1 + e, ζ₀⟫_ℂ).re ^ 2) ∧
      (∑' i : {i : κ // i ≠ i₀}, (⟪σ i.1 + e, ζ₀⟫_ℂ).re ^ 2) ≤ ‖ζ₀‖ ^ 2) := by
  have : μ.Regular := hμ.regular
  intro σ
  have hσ_i₀ : σ i₀ = e := by
    rw [show σ i₀ = (stateSpaceToL2 e μ).adjoint (b i₀ : Lp ℂ 2 μ) from rfl, hi₀]
    exact adjoint_stateSpaceToL2_l2Unit hμ
  have hσ_inner : ∀ (ζ : H) (i : κ),
      ⟪σ i, ζ⟫_ℂ = ⟪(b i : Lp ℂ 2 μ), stateSpaceToL2 e μ ζ⟫_ℂ := fun ζ i ↦
    ContinuousLinearMap.adjoint_inner_left (stateSpaceToL2 e μ) ζ (b i : Lp ℂ 2 μ)
  have hσ_ball : ∀ i : κ, i ≠ i₀ → σ i ∈ closedUnitBallHermPerp e := fun i hi ↦ by
    have horth : ⟪l2Unit μ, (b i : Lp ℂ 2 μ)⟫_ℂ = 0 := by rw [← hi₀]; exact b.orthonormal.2 hi.symm
    obtain ⟨hmem, hle⟩ :=
      adjoint_stateSpaceToL2_mem_hilbertHermPerp_and_norm_le hμ (hb_star i) horth
    exact ⟨hmem.1, hmem.2, hle.trans_eq (b.orthonormal.1 i)⟩
  have hσ_star : ∀ i : κ, star (σ i) = σ i := fun i ↦ by
    dsimp only [σ, l2SupportOfBasis]; rw [← adjoint_stateSpaceToL2_star, hb_star i]
  have hσ_norm_le : ∀ i : κ, ‖σ i‖ ≤ 1 := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, hσ_i₀, isHilbertUnit_norm e]
    · exact (hσ_ball i hi).2.2
  have hhasSum : ∀ ζ : H,
      HasSum (fun i : κ ↦ ⟪σ i, ζ⟫_ℂ • (b i : Lp ℂ 2 μ)) (stateSpaceToL2 e μ ζ) := fun ζ ↦ by
    let y : stateSpaceL2RangeClosure e μ :=
      ⟨stateSpaceToL2 e μ ζ, stateSpaceToL2_mem_rangeClosure ζ⟩
    refine ((stateSpaceL2RangeClosure e μ).subtypeL.hasSum (b.hasSum_repr y)).congr_fun fun i ↦ ?_
    rw [Submodule.subtypeL_apply, Submodule.coe_smul_of_tower, b.repr_apply_apply,
      Submodule.coe_inner, hσ_inner ζ i]
  have hparseval : ∀ ζ₀ ∈ hilbertHermPerp e,
      Summable (fun i : {i : κ // i ≠ i₀} ↦ (⟪σ i.1, ζ₀⟫_ℂ).re ^ 2) ∧
      (∑' i : {i : κ // i ≠ i₀}, (⟪σ i.1, ζ₀⟫_ℂ).re ^ 2) ≤ ‖ζ₀‖ ^ 2 := fun ζ₀ hζ₀ ↦ by
    let y : stateSpaceL2RangeClosure e μ :=
      ⟨stateSpaceToL2 e μ ζ₀, stateSpaceToL2_mem_rangeClosure ζ₀⟩
    have hsum_full : Summable fun i : κ ↦ ‖⟪σ i, ζ₀⟫_ℂ‖ ^ 2 :=
      (b.summable_norm_sq_inner y).congr fun i ↦ by rw [Submodule.coe_inner, ← hσ_inner ζ₀ i]
    have htsum_eq : (∑' i : κ, ‖⟪σ i, ζ₀⟫_ℂ‖ ^ 2) = ‖stateSpaceToL2 e μ ζ₀‖ ^ 2 := by
      have h := b.tsum_norm_sq_inner y
      change (∑' i : κ, ‖⟪(b i : Lp ℂ 2 μ), stateSpaceToL2 e μ ζ₀⟫_ℂ‖ ^ 2) =
        ‖stateSpaceToL2 e μ ζ₀‖ ^ 2 at h
      rw [← h]; exact tsum_congr fun i ↦ by rw [hσ_inner ζ₀ i]
    have hre_sq : ∀ i : κ, (⟪σ i, ζ₀⟫_ℂ).re ^ 2 = ‖⟪σ i, ζ₀⟫_ℂ‖ ^ 2 := fun i ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        inner_real_of_hermitian hζ₀.1 (hσ_star i)]; ring
    refine ⟨(hsum_full.subtype (· ≠ i₀)).congr fun i ↦ (hre_sq i.1).symm, ?_⟩
    simp_rw [hre_sq]
    calc ∑' i : {i : κ // i ≠ i₀}, ‖⟪σ i.1, ζ₀⟫_ℂ‖ ^ 2
        ≤ ∑' i : κ, ‖⟪σ i, ζ₀⟫_ℂ‖ ^ 2 :=
          Summable.tsum_subtype_le (fun i ↦ ‖⟪σ i, ζ₀⟫_ℂ‖ ^ 2) {i : κ | i ≠ i₀}
            (fun _ ↦ sq_nonneg _) hsum_full
      _ = ‖stateSpaceToL2 e μ ζ₀‖ ^ 2 := htsum_eq
      _ ≤ ‖ζ₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ (mem_hilbertPerp_iff.mpr hζ₀.2)) 2
  have hunital_supp : IsUnitalHSupportIn e i₀ σ :=
    (remUHS_of_eq_unit (isHilbertUnit_star e) (isHilbertUnit_norm e) hσ_star
      ⟨1, by rintro _ ⟨i, rfl⟩; exact hσ_norm_le i⟩ hσ_i₀
      fun i hi ↦ (hσ_ball i hi).2.1).mpr hparseval
  have htsum_hs : Summable (fun i : κ ↦ ‖σ i‖ ^ 2) ∧
      (∑' i : κ, ‖σ i‖ ^ 2) = (stateSpaceToL2 e μ).hilbertSchmidtNorm ^ 2 := by
    obtain ⟨_, bH, -⟩ := exists_hilbertBasis ℂ H
    have hE_eq : (∑' i : κ, ‖σ i‖ₑ ^ 2) = (stateSpaceToL2 e μ).hilbertSchmidtEnergy bH := by
      have hcol : ∀ i : κ, ‖σ i‖ₑ ^ 2 = ∑' j, ‖⟪bH j, σ i⟫_ℂ‖ₑ ^ 2 := fun i ↦
        (bH.tsum_enorm_sq_inner (σ i)).symm
      simp_rw [hcol]; rw [tsum_comm, ContinuousLinearMap.hilbertSchmidtEnergy_def]
      refine tsum_congr fun j ↦ ?_
      let y : stateSpaceL2RangeClosure e μ :=
        ⟨stateSpaceToL2 e μ (bH j), stateSpaceToL2_mem_rangeClosure (bH j)⟩
      have h := b.tsum_enorm_sq_inner y
      change (∑' i : κ, ‖⟪(b i : Lp ℂ 2 μ), stateSpaceToL2 e μ (bH j)⟫_ℂ‖ₑ ^ 2) =
        ‖stateSpaceToL2 e μ (bH j)‖ₑ ^ 2 at h
      rw [← h]
      exact tsum_congr fun i ↦ by
        rw [← hσ_inner (bH j) i, ← ofReal_norm, norm_inner_symm, ofReal_norm]
    have hE_ne_top : (∑' i : κ, ‖σ i‖ₑ ^ 2) ≠ ⊤ :=
      hE_eq ▸ (lemUTM11 hμ).1.hilbertSchmidtEnergy_ne_top bH
    have heq_nn : (fun i : κ ↦ ((‖σ i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) = fun i ↦ ‖σ i‖ₑ ^ 2 :=
      funext fun i ↦ by rw [ENNReal.coe_pow, ← eNorm_eq_nnNorm]
    have hnn : Summable (fun i : κ ↦ ‖σ i‖₊ ^ 2) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (heq_nn ▸ hE_ne_top)
    have hsum_coe : Summable (fun i : κ ↦ ((‖σ i‖₊ ^ 2 : ℝ≥0) : ℝ)) := NNReal.summable_coe.mpr hnn
    have hsum_sq : Summable fun i : κ ↦ ‖σ i‖ ^ 2 := hsum_coe.congr fun i ↦ by
      change (‖σ i‖₊ : ℝ) ^ 2 = ‖σ i‖ ^ 2; rw [coe_nnNorm]
    refine ⟨hsum_sq, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)
      (sq_nonneg _)).mp ?_⟩
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq,
      (stateSpaceToL2 e μ).ofReal_sq_hilbertSchmidtNorm bH
        ((lemUTM11 hμ).1.hilbertSchmidtEnergy_ne_top bH), ← hE_eq]
    exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hle_two : (∑' i : κ, ‖σ i‖ ^ 2) ≤ 2 := by
    rw [htsum_hs.2]
    exact ((sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (Real.sqrt_nonneg 2)).mpr (lemUTM11 hμ).2.1).trans_eq (Real.sq_sqrt zero_le_two)
  have hstates : ∀ i : κ, i ≠ i₀ →
      toConj ((b i : Lp ℂ 2 μ) + l2Unit μ) ∈
        pairedStateSpace hilbertPairing (l2Unit μ) (l2UnitalCone μ) ∧
      (stateSpaceToL2 e μ).adjoint ((b i : Lp ℂ 2 μ) + l2Unit μ) = σ i + e := fun i hi ↦ by
    have horth : ⟪l2Unit μ, (b i : Lp ℂ 2 μ)⟫_ℂ = 0 := by rw [← hi₀]; exact b.orthonormal.2 hi.symm
    refine ⟨?_, by rw [map_add, adjoint_stateSpaceToL2_l2Unit hμ]; rfl⟩
    rw [l2UnitalCone_def, hilbertCone_pairedStateSpace_eq (star_l2Unit μ) norm_l2Unit_of_prob]
    exact ⟨(b i : Lp ℂ 2 μ), ⟨hb_star i, horth, (b.orthonormal.1 i).le⟩, rfl⟩
  have hparseval_s : ∀ ζ₀ ∈ hilbertHermPerp e,
      Summable (fun i : {i : κ // i ≠ i₀} ↦ (⟪σ i.1 + e, ζ₀⟫_ℂ).re ^ 2) ∧
      (∑' i : {i : κ // i ≠ i₀}, (⟪σ i.1 + e, ζ₀⟫_ℂ).re ^ 2) ≤ ‖ζ₀‖ ^ 2 := fun ζ₀ hζ₀ ↦ by
    have heq : (fun i : {i : κ // i ≠ i₀} ↦ (⟪σ i.1 + e, ζ₀⟫_ℂ).re ^ 2) =
        fun i : {i : κ // i ≠ i₀} ↦ (⟪σ i.1, ζ₀⟫_ℂ).re ^ 2 := funext fun i ↦ by
      rw [inner_add_left, hζ₀.2, add_zero]
    rw [heq]; exact hparseval ζ₀ hζ₀
  exact ⟨hσ_i₀, hσ_ball, hσ_inner, hhasSum, hunital_supp, ⟨hunital_supp.1, htsum_hs.1⟩,
    htsum_hs.2, hle_two, hstates, hparseval_s⟩

/-- Sharpness of `∑_χ ‖σ_χ‖² ≤ 2` (documenting the missing square in lines 5332–5334): for
`μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}` with `‖s₀‖ = 1`, `∑_χ ‖σ_χ‖² = 2 > √2`. -/
theorem l2Support_sum_sq_eq_two_of_twoPoint {s : HilbertStateSpace e} (hnorm : ‖s.perpPart‖ = 1) :
    let μ := twoPointSymmMeasure s
    ∃ (κ : Type u) (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure e μ)),
      (∀ i : κ, star (b i : Lp ℂ 2 μ) = (b i : Lp ℂ 2 μ)) ∧
      (∃ i₀ : κ, (b i₀ : Lp ℂ 2 μ) = l2Unit μ) ∧
      (∑' i : κ, ‖l2SupportOfBasis (e := e) μ b i‖ ^ 2) = 2 ∧
      Real.sqrt 2 < ∑' i : κ, ‖l2SupportOfBasis (e := e) μ b i‖ ^ 2 := by
  have hs : s.perpPart ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  let μ := twoPointSymmMeasure s
  have hμ := isUnitalMeasure_twoPointSymmMeasure s
  obtain ⟨κ, b, hb_st, i₀, hi₀⟩ := exists_hermitian_hilbertBasis_stateSpaceL2RangeClosure hμ
  have hprops := l2SupportOfBasis_props hμ b hb_st hi₀
  have hex := (isExactHMeasure_twoPointSymmMeasure_iff hs).mpr hnorm
  have hsum_eq : ∑' i : κ, ‖l2SupportOfBasis (e := e) μ b i‖ ^ 2 = 2 := by
    let σ := l2SupportOfBasis (e := e) μ b
    have hnorm_i : ∀ i : κ, ‖σ i‖ ^ 2 = 1 := fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi, show σ i₀ = e from hprops.1, isHilbertUnit_norm e, one_pow]
      · have horth : ⟪l2Unit μ, (b i : Lp ℂ 2 μ)⟫_ℂ = 0 := by
          rw [← hi₀]; exact b.orthonormal.2 (Ne.symm hi)
        rw [show σ i = (stateSpaceToL2 e μ).adjoint (b i : Lp ℂ 2 μ) from rfl,
          (propEXM1 hμ hex).2.2.2.1 _ ⟨(b i).2, hb_st i, horth⟩,
          Submodule.norm_coe, b.orthonormal.1 i, one_pow]
    have : FiniteDimensional ℂ (Lp ℂ 2 μ) :=
      FiniteDimensional.of_injective (twoPointUnitary hs).toLinearMap (twoPointUnitary hs).injective
    have : Finite κ := b.orthonormal.linearIndependent.finite
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = 2 := by
      have hrank : Module.finrank ℂ (stateSpaceL2RangeClosure e μ) = 2 := by
        rw [(stateSpaceL2RangeClosure_twoPointSymmMeasure hs).1, finrank_top,
          (twoPointUnitary hs).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
      rw [← hrank, ← Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]
    have hsum1 : ∑' i : κ, ‖σ i‖ ^ 2 = ∑' _ : κ, (1 : ℝ) := tsum_congr hnorm_i
    change (∑' i : κ, ‖σ i‖ ^ 2) = 2
    rw [hsum1, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    norm_num
  refine ⟨κ, b, hb_st, ⟨i₀, hi₀⟩, hsum_eq, ?_⟩
  rw [hsum_eq]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end L2SupportSetup

/-! ### 2. Subspace `K_μ`, Norm `‖·‖_μ`, and Lemma `\label{lemL111}` (Section 5.5) -/

section L2FactorSubspace

universe u
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [StarAddMonoid K] [StarModule ℂ K] [IsHilbertStarSpace K] [CompleteSpace K]

/-- Real subspace `K_μ = ι^*(im(P)_h) = im(ι*)_h` of `K_h` (lines 5359–5365). -/
def l2FactorSubspace (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] : Submodule ℝ K where
  carrier := {η : K | ∃ η' : Lp ℂ 2 μ,
    η' ∈ stateSpaceL2RangeClosure u₀ μ ∧ star η' = η' ∧ (stateSpaceToL2 u₀ μ).adjoint η' = η}
  zero_mem' := ⟨0, Submodule.zero_mem _, star_zero _, map_zero _⟩
  add_mem' {x y} := by
    rintro ⟨x', hx_cl, hx_st, rfl⟩ ⟨y', hy_cl, hy_st, rfl⟩
    exact ⟨x' + y', Submodule.add_mem _ hx_cl hy_cl, by rw [star_add, hx_st, hy_st],
      map_add _ _ _⟩
  smul_mem' r {x} := by
    rintro ⟨x', hx_cl, hx_st, rfl⟩
    refine ⟨(r : ℂ) • x', ?_, ?_, ?_⟩
    · exact (stateSpaceL2RangeClosure u₀ μ).smul_mem _ hx_cl
    · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hx_st]
    · rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem l2FactorSubspace_def (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] :
    (l2FactorSubspace u₀ μ : Set K) = {η : K | ∃ η' : Lp ℂ 2 μ,
      η' ∈ stateSpaceL2RangeClosure u₀ μ ∧ star η' = η' ∧
        (stateSpaceToL2 u₀ μ).adjoint η' = η} := rfl

@[simp] theorem mem_l2FactorSubspace_iff {u₀ : K} [IsHilbertUnit u₀]
    {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ] {η : K} :
    η ∈ l2FactorSubspace u₀ μ ↔ ∃ η' : Lp ℂ 2 μ,
      η' ∈ stateSpaceL2RangeClosure u₀ μ ∧ star η' = η' ∧
        (stateSpaceToL2 u₀ μ).adjoint η' = η := Iff.rfl

/-- Unique preimage `η' ∈ im(P)_h` of `η ∈ K_μ` with `ι^*(η') = η` (lines 5364–5367). -/
def l2FactorPreimage (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] (η : K) : Lp ℂ 2 μ := by
  classical
  exact if h : η ∈ l2FactorSubspace u₀ μ then (mem_l2FactorSubspace_iff.mp h).choose else 0

/-- The `L²`-factor norm `‖η‖_μ = ‖η'‖₂` on `K_μ` (lines 5367–5371). -/
def l2FactorNorm (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] (η : K) : ℝ :=
  ‖l2FactorPreimage u₀ μ η‖

theorem l2FactorNorm_def (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] (η : K) :
    l2FactorNorm u₀ μ η = ‖l2FactorPreimage u₀ μ η‖ := rfl

theorem l2FactorNorm_nonneg {u₀ : K} [IsHilbertUnit u₀]
    {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ] (η : K) :
    0 ≤ l2FactorNorm u₀ μ η := by
  rw [l2FactorNorm_def]; exact norm_nonneg _

variable {u₀ : K} [IsHilbertUnit u₀]

/-- Characterization `K_μ = im(ι*)_h` and `K_μ ⊆ K_h` (lines 5359–5363). -/
theorem mem_l2FactorSubspace_iff_range_adjoint {μ : Measure (HilbertStateSpace u₀)}
    [IsFiniteMeasure μ] [μ.Regular] {η : K} :
    η ∈ l2FactorSubspace u₀ μ ↔
      star η = η ∧ ∃ θ : Lp ℂ 2 μ, (stateSpaceToL2 u₀ μ).adjoint θ = η := by
  constructor
  · intro hη
    obtain ⟨η', _, hη'_st, rfl⟩ := mem_l2FactorSubspace_iff.mp hη
    exact ⟨by rw [← adjoint_stateSpaceToL2_star, hη'_st], η', rfl⟩
  · rintro ⟨hη_st, θ, rfl⟩
    refine mem_l2FactorSubspace_iff.mpr
      ⟨stateSpaceL2Proj u₀ μ (realPart θ), stateSpaceL2Proj_mem _, ?_, ?_⟩
    · rw [← stateSpaceL2Proj_star]
      congr 1; exact mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace θ)
    · rw [adjoint_stateSpaceToL2_comp_proj, realPart_apply, ← Complex.coe_smul, map_smul,
        map_add, adjoint_stateSpaceToL2_star, hη_st, ← two_smul ℝ, Complex.coe_smul,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem l2FactorSubspace.star_eq {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ]
    [μ.Regular] {η : K} (hη : η ∈ l2FactorSubspace u₀ μ) : star η = η :=
  (mem_l2FactorSubspace_iff_range_adjoint.mp hη).1

/-- Injectivity of `ι^*` on `im(P)` (and `im(P)_h`) since `ker(ι^*) = ι(H)^⊥` (lines 5362–5364). -/
theorem adjoint_stateSpaceToL2_injOn_rangeClosure {μ : Measure (HilbertStateSpace u₀)}
    [IsFiniteMeasure μ] :
    Set.InjOn (stateSpaceToL2 u₀ μ).adjoint (stateSpaceL2RangeClosure u₀ μ : Set (Lp ℂ 2 μ)) := by
  intro x hx y hy hxy
  have hsub : x - y ∈ (stateSpaceL2RangeClosure u₀ μ)ᗮ :=
    adjoint_stateSpaceToL2_eq_zero_iff.mp (by rw [map_sub, hxy, sub_self])
  have hmem : x - y ∈ stateSpaceL2RangeClosure u₀ μ := Submodule.sub_mem _ hx hy
  have h0 : ⟪x - y, x - y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hsub _ hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem l2FactorPreimage_props {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ]
    {η : K} (hη : η ∈ l2FactorSubspace u₀ μ) :
    l2FactorPreimage u₀ μ η ∈ stateSpaceL2RangeClosure u₀ μ ∧
      star (l2FactorPreimage u₀ μ η) = l2FactorPreimage u₀ μ η ∧
      (stateSpaceToL2 u₀ μ).adjoint (l2FactorPreimage u₀ μ η) = η := by
  classical
  have hdef : l2FactorPreimage u₀ μ η = (mem_l2FactorSubspace_iff.mp hη).choose :=
    dite_eq_left_of_eq_true (eq_true hη)
  rw [hdef]; exact (mem_l2FactorSubspace_iff.mp hη).choose_spec

theorem eq_l2FactorPreimage_of_adjoint_eq {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ]
    {η : K} {θ : Lp ℂ 2 μ} (hθ_cl : θ ∈ stateSpaceL2RangeClosure u₀ μ)
    (hθ_st : star θ = θ) (hadj : (stateSpaceToL2 u₀ μ).adjoint θ = η) :
    θ = l2FactorPreimage u₀ μ η := by
  have hη : η ∈ l2FactorSubspace u₀ μ := mem_l2FactorSubspace_iff.mpr ⟨θ, hθ_cl, hθ_st, hadj⟩
  obtain ⟨hcl, _, hadj'⟩ := l2FactorPreimage_props hη
  exact adjoint_stateSpaceToL2_injOn_rangeClosure hθ_cl hcl (hadj.trans hadj'.symm)

theorem l2FactorNorm_eq_of_preimage {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ]
    {η : K} {θ : Lp ℂ 2 μ} (hθ_cl : θ ∈ stateSpaceL2RangeClosure u₀ μ) (hθ_st : star θ = θ)
    (hadj : (stateSpaceToL2 u₀ μ).adjoint θ = η) :
    l2FactorNorm u₀ μ η = ‖θ‖ := by
  rw [l2FactorNorm_def, ← eq_l2FactorPreimage_of_adjoint_eq hθ_cl hθ_st hadj]

/-- Norm properties on `K_μ`: `‖η‖ ≤ ‖ι^*‖ ‖η‖_μ`, `l2FactorNorm` is a genuine real norm on
`K_μ`, every basis vector `σ_χ ∈ K_μ`, and `K_μ` is finite-dimensional when `μ` is a finite
`K`-measure (lines 5367–5375). -/
theorem l2FactorNorm_props {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ] :
    (∀ η ∈ l2FactorSubspace u₀ μ, ‖η‖ ≤ ‖(stateSpaceToL2 u₀ μ).adjoint‖ * l2FactorNorm u₀ μ η) ∧
    (∀ η ∈ l2FactorSubspace u₀ μ, l2FactorNorm u₀ μ η = 0 ↔ η = 0) ∧
    (∀ (r : ℝ) (η : K), η ∈ l2FactorSubspace u₀ μ →
      l2FactorNorm u₀ μ (r • η) = |r| * l2FactorNorm u₀ μ η) ∧
    (∀ η₁ ∈ l2FactorSubspace u₀ μ, ∀ η₂ ∈ l2FactorSubspace u₀ μ,
      l2FactorNorm u₀ μ (η₁ + η₂) ≤ l2FactorNorm u₀ μ η₁ + l2FactorNorm u₀ μ η₂) ∧
    (∀ {κ : Type*} (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure u₀ μ)),
      (∀ i : κ, star (b i : Lp ℂ 2 μ) = (b i : Lp ℂ 2 μ)) →
      ∀ i : κ, l2SupportOfBasis (e := u₀) μ b i ∈ l2FactorSubspace u₀ μ) ∧
    (IsFiniteHMeasure u₀ μ → FiniteDimensional ℝ (l2FactorSubspace u₀ μ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨_, _, hadj⟩ := l2FactorPreimage_props hη
    rw [l2FactorNorm_def]
    calc ‖η‖ = ‖(stateSpaceToL2 u₀ μ).adjoint (l2FactorPreimage u₀ μ η)‖ := by rw [hadj]
      _ ≤ ‖(stateSpaceToL2 u₀ μ).adjoint‖ * ‖l2FactorPreimage u₀ μ η‖ :=
          (stateSpaceToL2 u₀ μ).adjoint.le_opNorm _
  · intro η hη
    obtain ⟨_, _, hadj⟩ := l2FactorPreimage_props hη
    rw [l2FactorNorm_def, norm_eq_zero]
    exact ⟨fun h0 ↦ by rw [← hadj, h0, map_zero],
      fun h0 ↦ (eq_l2FactorPreimage_of_adjoint_eq (Submodule.zero_mem _) (star_zero _)
        (by rw [map_zero, h0])).symm⟩
  · intro r η hη
    obtain ⟨hcl, hst, hadj⟩ := l2FactorPreimage_props hη
    have hsm : l2FactorPreimage u₀ μ (r • η) = (r : ℂ) • l2FactorPreimage u₀ μ η := by
      refine (eq_l2FactorPreimage_of_adjoint_eq ?_ ?_ ?_).symm
      · exact (stateSpaceL2RangeClosure u₀ μ).smul_mem _ hcl
      · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hst]
      · rw [map_smul, hadj, Complex.coe_smul]
    rw [l2FactorNorm_def, hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs]; rfl
  · intro η₁ hη₁ η₂ hη₂
    obtain ⟨hcl₁, hst₁, hadj₁⟩ := l2FactorPreimage_props hη₁
    obtain ⟨hcl₂, hst₂, hadj₂⟩ := l2FactorPreimage_props hη₂
    have hadd : l2FactorPreimage u₀ μ (η₁ + η₂) =
        l2FactorPreimage u₀ μ η₁ + l2FactorPreimage u₀ μ η₂ :=
      (eq_l2FactorPreimage_of_adjoint_eq (Submodule.add_mem _ hcl₁ hcl₂)
        (by rw [star_add, hst₁, hst₂]) (by rw [map_add, hadj₁, hadj₂])).symm
    rw [l2FactorNorm_def, hadd]; exact norm_add_le _ _
  · intro κ b hb_star i
    exact mem_l2FactorSubspace_iff.mpr ⟨(b i : Lp ℂ 2 μ), (b i).2, hb_star i, rfl⟩
  · intro hfin
    have : FiniteDimensional ℂ (stateSpaceL2RangeClosure u₀ μ) := isFiniteHMeasure_iff.mp hfin
    have : FiniteDimensional ℝ (stateSpaceL2RangeClosure u₀ μ) :=
      Module.Finite.trans ℂ (stateSpaceL2RangeClosure u₀ μ)
    let φ : stateSpaceL2RangeClosure u₀ μ →ₗ[ℝ] K :=
      ((stateSpaceToL2 u₀ μ).adjoint.toLinearMap.restrictScalars ℝ).comp
        ((stateSpaceL2RangeClosure u₀ μ).subtype.restrictScalars ℝ)
    have hle : l2FactorSubspace u₀ μ ≤ LinearMap.range φ := by
      intro η hη
      obtain ⟨θ, hθ_cl, _, rfl⟩ := mem_l2FactorSubspace_iff.mp hη
      exact ⟨⟨θ, hθ_cl⟩, rfl⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)

/-- **Lemma `\label{lemL111}`** (Section 5.5, lines 5377–5405): for `η ∈ K_h`,
`η ∈ K_μ` iff `η = ∑_χ α_χ σ_χ` is the sum of an absolutely convergent series in `K` for some
real square-summable coefficient family `α ∈ ℓ²(B)_h`. In that case, `η' = ∑_χ α_χ χ` and
`‖η‖_μ = ‖α‖₂`. -/
theorem lemL111 {μ : Measure (HilbertStateSpace u₀)} (hμ : IsUnitalMeasure u₀ μ)
    [IsProbabilityMeasure μ] {κ : Type*} (b : HilbertBasis κ ℂ (stateSpaceL2RangeClosure u₀ μ))
    (hb_star : ∀ i : κ, star (b i : Lp ℂ 2 μ) = (b i : Lp ℂ 2 μ)) {η : K} (_ : star η = η) :
    (η ∈ l2FactorSubspace u₀ μ ↔
      ∃ α : κ → ℂ, Memℓp α 2 ∧ (∀ i : κ, star (α i) = α i) ∧
        HasSum (fun i : κ ↦ α i • l2SupportOfBasis (e := u₀) μ b i) η ∧
        Summable fun i : κ ↦ ‖α i • l2SupportOfBasis (e := u₀) μ b i‖) ∧
    (∀ (α : κ → ℂ) (hα : Memℓp α 2) (_ : ∀ i : κ, star (α i) = α i),
      HasSum (fun i : κ ↦ α i • l2SupportOfBasis (e := u₀) μ b i) η →
      ∃ θ : stateSpaceL2RangeClosure u₀ μ,
        HasSum (fun i : κ ↦ α i • b i) θ ∧
        (θ : Lp ℂ 2 μ) = l2FactorPreimage u₀ μ η ∧
        l2FactorNorm u₀ μ η = ‖(⟨α, hα⟩ : lp (fun _ : κ ↦ ℂ) 2)‖) := by
  have : μ.Regular := hμ.regular
  let σ : κ → K := l2SupportOfBasis (e := u₀) μ b
  have hσ_abs : ∀ (α : κ → ℂ), Memℓp α 2 → Summable fun i : κ ↦ ‖α i • σ i‖ := fun α hα ↦ by
    obtain ⟨_, bH, -⟩ := exists_hilbertBasis ℂ K
    have hE_eq : (∑' i : κ, ‖σ i‖ₑ ^ 2) = (stateSpaceToL2 u₀ μ).hilbertSchmidtEnergy bH := by
      have hcol : ∀ i : κ, ‖σ i‖ₑ ^ 2 = ∑' j, ‖⟪bH j, σ i⟫_ℂ‖ₑ ^ 2 := fun i ↦
        (bH.tsum_enorm_sq_inner (σ i)).symm
      simp_rw [hcol]; rw [tsum_comm, ContinuousLinearMap.hilbertSchmidtEnergy_def]
      refine tsum_congr fun j ↦ ?_
      let y : stateSpaceL2RangeClosure u₀ μ :=
        ⟨stateSpaceToL2 u₀ μ (bH j), stateSpaceToL2_mem_rangeClosure (bH j)⟩
      have h := b.tsum_enorm_sq_inner y
      change (∑' i : κ, ‖⟪(b i : Lp ℂ 2 μ), stateSpaceToL2 u₀ μ (bH j)⟫_ℂ‖ₑ ^ 2) =
        ‖stateSpaceToL2 u₀ μ (bH j)‖ₑ ^ 2 at h
      rw [← h]; exact tsum_congr fun i ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left (stateSpaceToL2 u₀ μ) (bH j)
          (b i : Lp ℂ 2 μ), ← ofReal_norm, norm_inner_symm, ofReal_norm]; rfl
    have hE_ne_top : (∑' i : κ, ‖σ i‖ₑ ^ 2) ≠ ⊤ :=
      hE_eq ▸ (lemUTM11 hμ).1.hilbertSchmidtEnergy_ne_top bH
    have hσ_sum2 : Summable fun i : κ ↦ ‖σ i‖ ^ 2 := by
      have heq_nn : (fun i : κ ↦ ((‖σ i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) = fun i ↦ ‖σ i‖ₑ ^ 2 :=
        funext fun i ↦ by rw [ENNReal.coe_pow, ← eNorm_eq_nnNorm]
      have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp (heq_nn ▸ hE_ne_top)
      exact (NNReal.summable_coe.mpr hnn).congr fun i ↦ by
        change (‖σ i‖₊ : ℝ) ^ 2 = ‖σ i‖ ^ 2; rw [coe_nnNorm]
    have hα_sum2 : Summable fun i : κ ↦ ‖α i‖ ^ 2 := by
      simpa [Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hα
    have hle : ∀ i : κ, ‖α i • σ i‖ ≤ 2⁻¹ * (‖α i‖ ^ 2 + ‖σ i‖ ^ 2) := fun i ↦ by
      rw [norm_smul]
      nlinarith [sq_nonneg (‖α i‖ - ‖σ i‖)]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      ((hα_sum2.add hσ_sum2).mul_left (2⁻¹ : ℝ))
  have hbuild : ∀ (α : κ → ℂ) (hα : Memℓp α 2) (hα_st : ∀ i : κ, star (α i) = α i),
      ∃ θ : stateSpaceL2RangeClosure u₀ μ,
        HasSum (fun i : κ ↦ α i • b i) θ ∧
        star (θ : Lp ℂ 2 μ) = (θ : Lp ℂ 2 μ) ∧
        HasSum (fun i : κ ↦ α i • σ i) ((stateSpaceToL2 u₀ μ).adjoint (θ : Lp ℂ 2 μ)) ∧
        ‖(θ : Lp ℂ 2 μ)‖ = ‖(⟨α, hα⟩ : lp (fun _ : κ ↦ ℂ) 2)‖ := fun α hα hα_st ↦ by
    let v : lp (fun _ : κ ↦ ℂ) 2 := ⟨α, hα⟩
    let θ : stateSpaceL2RangeClosure u₀ μ := b.repr.symm v
    have hθ_sum : HasSum (fun i : κ ↦ α i • b i) θ := b.hasSum_repr_symm v
    have hθ_coe_sum : HasSum (fun i : κ ↦ α i • (b i : Lp ℂ 2 μ)) (θ : Lp ℂ 2 μ) :=
      (stateSpaceL2RangeClosure u₀ μ).subtypeL.hasSum hθ_sum
    have hθ_st : star (θ : Lp ℂ 2 μ) = (θ : Lp ℂ 2 μ) := by
      have hmap := hθ_coe_sum.map (starAddEquiv : Lp ℂ 2 μ ≃+ Lp ℂ 2 μ)
        isometry_hilbertStar.continuous
      have hcongr : (⇑(starAddEquiv : Lp ℂ 2 μ ≃+ Lp ℂ 2 μ) ∘
          fun i : κ ↦ α i • (b i : Lp ℂ 2 μ)) = fun i : κ ↦ α i • (b i : Lp ℂ 2 μ) :=
        funext fun i ↦ by
          change star (α i • (b i : Lp ℂ 2 μ)) = _
          rw [star_smul, hα_st i, hb_star i]
      rw [hcongr] at hmap
      exact hmap.unique hθ_coe_sum
    have hadj_sum : HasSum (fun i : κ ↦ α i • σ i) ((stateSpaceToL2 u₀ μ).adjoint (θ : Lp ℂ 2 μ)) :=
      ((stateSpaceToL2 u₀ μ).adjoint.hasSum hθ_coe_sum).congr_fun fun i ↦ by
        rw [ContinuousLinearMap.map_smul]; rfl
    have hnorm : ‖(θ : Lp ℂ 2 μ)‖ = ‖v‖ := by
      change ‖b.repr.symm v‖ = ‖v‖; exact b.repr.symm.norm_map v
    exact ⟨θ, hθ_sum, hθ_st, hadj_sum, hnorm⟩
  constructor
  · constructor
    · intro hη
      obtain ⟨hcl, hst, hadj⟩ := l2FactorPreimage_props hη
      let θ : stateSpaceL2RangeClosure u₀ μ := ⟨l2FactorPreimage (u₀ := u₀) μ η, hcl⟩
      let v : lp (fun _ : κ ↦ ℂ) 2 := b.repr θ
      have hα_st : ∀ i : κ, star ((v : κ → ℂ) i) = (v : κ → ℂ) i := fun i ↦ by
        change star (b.repr θ i) = b.repr θ i
        rw [b.repr_apply_apply, Submodule.coe_inner, ← inner_star_star, hb_star i, hst]
      obtain ⟨θ', hθ'_sum, _, hadj_sum, _⟩ := hbuild v v.2 hα_st
      have hθ_eq : θ' = θ := hθ'_sum.unique (b.hasSum_repr θ)
      rw [hθ_eq, show (θ : Lp ℂ 2 μ) = l2FactorPreimage u₀ μ η from rfl, hadj] at hadj_sum
      exact ⟨v, v.2, hα_st, hadj_sum, hσ_abs v v.2⟩
    · rintro ⟨α, hα, hα_st, hsum, _⟩
      obtain ⟨θ, _, hθ_st, hadj_sum, _⟩ := hbuild α hα hα_st
      exact mem_l2FactorSubspace_iff.mpr ⟨θ, θ.2, hθ_st, hadj_sum.unique hsum⟩
  · intro α hα hα_st hsum
    obtain ⟨θ, hθ_sum, hθ_st, hadj_sum, hnorm⟩ := hbuild α hα hα_st
    have hadj_eq : (stateSpaceToL2 u₀ μ).adjoint (θ : Lp ℂ 2 μ) = η := hadj_sum.unique hsum
    have hpre : (θ : Lp ℂ 2 μ) = l2FactorPreimage u₀ μ η :=
      eq_l2FactorPreimage_of_adjoint_eq θ.2 hθ_st hadj_eq
    exact ⟨θ, hθ_sum, hpre, by rw [l2FactorNorm_def, ← hpre, hnorm]⟩

end L2FactorSubspace

/-! ### 3. `L²(X, μ)`-Factorable Maps, `lemL12`, `lemL13`, and `propMXO1` -/

section FactorizationTheorems

universe u
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [StarAddMonoid K] [StarModule ℂ K] [IsHilbertStarSpace K] [CompleteSpace K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- A continuous linear map `T : K →L[ℂ] H` is *`L²(X, μ)`-factorable* if `T = S ∘ ι` for some
bounded linear operator `S : L²(X, μ) →L[ℂ] H` (lines 5408–5410). -/
def IsL2Factorable (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] (T : K →L[ℂ] H) : Prop :=
  ∃ S : Lp ℂ 2 μ →L[ℂ] H, T = S.comp (stateSpaceToL2 u₀ μ)

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H] in
theorem isL2Factorable_def (u₀ : K) [IsHilbertUnit u₀] (μ : Measure (HilbertStateSpace u₀))
    [IsFiniteMeasure μ] (T : K →L[ℂ] H) :
    IsL2Factorable u₀ μ T = (∃ S : Lp ℂ 2 μ →L[ℂ] H, T = S.comp (stateSpaceToL2 u₀ μ)) := rfl

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H] in
@[simp] theorem isL2Factorable_iff {u₀ : K} [IsHilbertUnit u₀]
    {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ] {T : K →L[ℂ] H} :
    IsL2Factorable u₀ μ T ↔ ∃ S : Lp ℂ 2 μ →L[ℂ] H, T = S.comp (stateSpaceToL2 u₀ μ) := Iff.rfl

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] in
/-- Every `L²(X, μ)`-factorable map `T = S ∘ ι` (with `μ ∈ U(X)`) is Hilbert–Schmidt, and if
`T = supportOp b _ _ hk`, then `k` is automatically of type `2` (lines 5411–5414). -/
theorem IsL2Factorable.isHilbertSchmidt_and_support_type_two {u₀ : K} [IsHilbertUnit u₀]
    {μ : Measure (HilbertStateSpace u₀)} (hμ : IsUnitalMeasure u₀ μ) {T : K →L[ℂ] H}
    (hfac : let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      IsL2Factorable u₀ μ T) :
    T.IsHilbertSchmidt ∧
      ∀ {ι : Type*} (b : HilbertBasis ι ℂ H) {i₀ : ι} {k : ι → K}
        (hk : IsHSupportIn u₀ i₀ k),
        T = supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk →
        IsHSupportOfType 2 u₀ i₀ k := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases hfac with ⟨S, rfl⟩
  have hHS : (S.comp (stateSpaceToL2 u₀ μ)).IsHilbertSchmidt := (lemUTM11 hμ).1.comp_left S
  refine ⟨hHS, fun b i₀ k hk hT ↦ ?_⟩
  rw [← remHSop_isHilbertSchmidt_iff b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk, ← hT]
  exact hHS

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] in
/-- `L²(X, μ)`-factorability norm equivalence (lines 5446–5450): `T` is `L²`-factorable iff
`‖T η‖ ≤ C ‖ι η‖₂` for some `C ≥ 0`, and implies that `T` maps `‖ι ·‖₂`-bounded sequences in
`K` to bounded sequences in `H`. -/
theorem isL2Factorable_iff_norm_le {u₀ : K} [IsHilbertUnit u₀]
    {μ : Measure (HilbertStateSpace u₀)} [IsFiniteMeasure μ] {T : K →L[ℂ] H} :
    IsL2Factorable u₀ μ T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ η : K, ‖T η‖ ≤ C * ‖stateSpaceToL2 u₀ μ η‖ := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨‖S‖, norm_nonneg S, fun η ↦ S.le_opNorm _⟩
  · rintro ⟨C, hC, hbd⟩
    let ran := LinearMap.range (stateSpaceToL2 u₀ μ).toLinearMap
    let S₀ : ran →ₗ[ℂ] H :=
      { toFun y := T y.2.choose
        map_add' y₁ y₂ := by
          let x₁ := y₁.2.choose; let x₂ := y₂.2.choose; let x₁₂ := (y₁ + y₂).2.choose
          have hx₁ : stateSpaceToL2 u₀ μ x₁ = y₁.1 := y₁.2.choose_spec
          have hx₂ : stateSpaceToL2 u₀ μ x₂ = y₂.1 := y₂.2.choose_spec
          have hx₁₂ : stateSpaceToL2 u₀ μ x₁₂ = (y₁ + y₂).1 := (y₁ + y₂).2.choose_spec
          have hker : stateSpaceToL2 u₀ μ (x₁₂ - (x₁ + x₂)) = 0 := by
            rw [map_sub, map_add, hx₁₂, hx₁, hx₂, Submodule.coe_add, sub_self]
          have h0 : ‖T (x₁₂ - (x₁ + x₂))‖ ≤ 0 :=
            (hbd _).trans_eq (by rw [hker, norm_zero, mul_zero])
          have heq := norm_le_zero_iff.mp h0
          rw [map_sub, map_add, sub_eq_zero] at heq; exact heq
        map_smul' c y := by
          let x := y.2.choose; let x' := (c • y).2.choose
          have hx : stateSpaceToL2 u₀ μ x = y.1 := y.2.choose_spec
          have hx' : stateSpaceToL2 u₀ μ x' = (c • y).1 := (c • y).2.choose_spec
          have hker : stateSpaceToL2 u₀ μ (x' - c • x) = 0 := by
            rw [map_sub, map_smul, hx', hx, Submodule.coe_smul, sub_self]
          have h0 : ‖T (x' - c • x)‖ ≤ 0 :=
            (hbd _).trans_eq (by rw [hker, norm_zero, mul_zero])
          have heq := norm_le_zero_iff.mp h0
          rw [map_sub, map_smul, sub_eq_zero] at heq; exact heq }
    let S₀_clm : ran →L[ℂ] H := S₀.mkContinuous C fun y ↦ by
      change ‖T y.2.choose‖ ≤ C * ‖y.1‖
      have hy_spec : stateSpaceToL2 u₀ μ y.2.choose = y.1 := y.2.choose_spec
      exact (hbd y.2.choose).trans_eq (by rw [hy_spec])
    let incl : ran →L[ℂ] stateSpaceL2RangeClosure u₀ μ :=
      (Submodule.inclusion
        (Submodule.le_topologicalClosure ran : ran ≤ stateSpaceL2RangeClosure u₀ μ)).mkContinuous
          1 fun y ↦ by rw [one_mul]; rfl
    have hd : DenseRange incl := by
      intro ⟨x, hx⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases Metric.mem_closure_iff.mp hx ε hε with ⟨y, hy, hdist⟩
      exact ⟨incl ⟨y, hy⟩, Set.mem_range_self _, hdist⟩
    have hind : IsUniformInducing incl :=
      (show Isometry incl from fun x y ↦ rfl).isUniformInducing
    let S_cl : stateSpaceL2RangeClosure u₀ μ →L[ℂ] H := S₀_clm.extend incl
    let P_cod : Lp ℂ 2 μ →L[ℂ] stateSpaceL2RangeClosure u₀ μ :=
      (LinearMap.codRestrict (stateSpaceL2RangeClosure u₀ μ)
        (stateSpaceL2Proj u₀ μ).toLinearMap stateSpaceL2Proj_mem).mkContinuous 1 fun θ ↦ by
        simpa using norm_stateSpaceL2Proj_le θ
    let S : Lp ℂ 2 μ →L[ℂ] H := S_cl.comp P_cod
    refine ⟨S, ContinuousLinearMap.ext fun η ↦ ?_⟩
    have hS_cl : S_cl ⟨stateSpaceToL2 u₀ μ η, stateSpaceToL2_mem_rangeClosure η⟩ = T η := by
      let y0 : ran := ⟨stateSpaceToL2 u₀ μ η, ⟨η, rfl⟩⟩
      have heq := S₀_clm.extend_eq hd hind y0
      change S_cl ⟨stateSpaceToL2 u₀ μ η, stateSpaceToL2_mem_rangeClosure η⟩ = S₀ y0 at heq
      rw [heq]
      change T y0.2.choose = T η
      have hx : stateSpaceToL2 u₀ μ y0.2.choose = stateSpaceToL2 u₀ μ η := y0.2.choose_spec
      have hker : stateSpaceToL2 u₀ μ (y0.2.choose - η) = 0 := by rw [map_sub, hx, sub_self]
      have h0 : ‖T (y0.2.choose - η)‖ ≤ 0 := (hbd _).trans_eq (by rw [hker, norm_zero, mul_zero])
      exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_le_zero_iff.mp h0)
    have hP_cod : P_cod (stateSpaceToL2 u₀ μ η) =
        ⟨stateSpaceToL2 u₀ μ η, stateSpaceToL2_mem_rangeClosure η⟩ := by
      ext1; exact stateSpaceL2Proj_eq_self_iff.mpr (stateSpaceToL2_mem_rangeClosure η)
    change T η = S_cl (P_cod (stateSpaceToL2 u₀ μ η))
    rw [hP_cod]; exact hS_cl.symm

/-- **Lemma `\label{lemL12}`** (Section 5.5, lines 5416–5444): if a unital positive mapping
`T : (K, u₀) → (H, e)` given by a unital `H`-support `k` admits a positive `L²(X, μ)`-factorization
`T = S ∘ ι` (`S : L²(X, μ) → H` positive), then `k ⊆ K_μ` and `sup_f ‖k_f‖_μ < ∞`. -/
theorem lemL12 {u₀ : K} [IsHilbertUnit u₀] {μ : Measure (HilbertStateSpace u₀)}
    (hμ : IsUnitalMeasure u₀ μ) [IsProbabilityMeasure μ]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → K} (hk : IsUnitalHSupportIn u₀ i₀ k)
    {S : Lp ℂ 2 μ →L[ℂ] H}
    (hS_pos : IsPositiveHilbertMap (l2Unit μ) e S.toLinearMap)
    (hT : supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 =
      S.comp (stateSpaceToL2 u₀ μ)) :
    (∀ f : ι, k f ∈ l2FactorSubspace u₀ μ) ∧
      BddAbove (Set.range fun f : ι ↦ l2FactorNorm u₀ μ (k f)) := by
  have : μ.Regular := hμ.regular
  have hS_unit : S (l2Unit μ) = e := by
    rw [← stateSpaceToL2_unit (e := u₀) (μ := μ), ← ContinuousLinearMap.comp_apply, ← hT]
    exact supportOp_unit_of_unital b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hi₀ hk
  obtain ⟨⟨m, ⟨hm, hS_eq⟩, _⟩, hbd⟩ :=
    propKom1_unital b hb_star (star_l2Unit μ) norm_l2Unit_of_prob hi₀ ⟨hS_pos, hS_unit⟩
  have hS_clm : S = supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hm.1 :=
    ContinuousLinearMap.ext hS_eq
  have hkf : ∀ f : ι, k f = (stateSpaceToL2 u₀ μ).adjoint (m f) := fun f ↦ by
    rw [← adjoint_supportOp_basis b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 f,
      hT, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hS_clm,
      adjoint_supportOp_basis]
  have hm_cl : ∀ f : ι, stateSpaceL2Proj u₀ μ (m f) ∈ stateSpaceL2RangeClosure u₀ μ := fun _ ↦
    stateSpaceL2Proj_mem _
  have hm_st : ∀ f : ι, star (stateSpaceL2Proj u₀ μ (m f)) = stateSpaceL2Proj u₀ μ (m f) :=
    fun f ↦ by rw [← stateSpaceL2Proj_star, hm.1.star_eq f]
  have hm_adj : ∀ f : ι, (stateSpaceToL2 u₀ μ).adjoint (stateSpaceL2Proj u₀ μ (m f)) = k f :=
    fun f ↦ by rw [adjoint_stateSpaceToL2_comp_proj, hkf f]
  refine ⟨fun f ↦ mem_l2FactorSubspace_iff.mpr ⟨_, hm_cl f, hm_st f, hm_adj f⟩, ⟨7, ?_⟩⟩
  rintro _ ⟨f, rfl⟩; dsimp only
  rw [l2FactorNorm_eq_of_preimage (hm_cl f) (hm_st f) (hm_adj f)]
  exact (norm_stateSpaceL2Proj_le (m f)).trans (hbd m hm hS_eq f)

/-- **Lemma `\label{lemL13}`** (Section 5.5, lines 5452–5500): if a unital positive mapping
`T : (K, u₀) → (H, e)` with unital `H`-support `k` maps `‖ι ·‖₂`-bounded sequences in `K` to
bounded sequences in `H`, and `k ⊆ K_μ` with `sup_f ‖k_f‖_μ < ∞`, then `T = S ∘ ι` for a bounded
unital `*`-linear mapping `S : L²(X, μ) →L[ℂ] H` satisfying `S ∘ P = S`. -/
theorem lemL13 {u₀ : K} [IsHilbertUnit u₀] {μ : Measure (HilbertStateSpace u₀)}
    (hμ : IsUnitalMeasure u₀ μ) [IsProbabilityMeasure μ]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → K} (hk : IsUnitalHSupportIn u₀ i₀ k)
    (hbdd_seq : ∀ x : ℕ → K, BddAbove (Set.range fun n ↦ ‖stateSpaceToL2 u₀ μ (x n)‖) →
      BddAbove (Set.range fun n ↦ ‖supportOp b (isHilbertUnit_star u₀)
        (isHilbertUnit_norm u₀) hk.1 (x n)‖))
    (hk_sub : ∀ f : ι, k f ∈ l2FactorSubspace u₀ μ)
    (_hk_bdd : BddAbove (Set.range fun f : ι ↦ l2FactorNorm u₀ μ (k f))) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] H,
      S (l2Unit μ) = e ∧
      (∀ θ : Lp ℂ 2 μ, S (star θ) = star (S θ)) ∧
      S.comp (stateSpaceL2Proj u₀ μ) = S ∧
      supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 =
        S.comp (stateSpaceToL2 u₀ μ) := by
  have : μ.Regular := hμ.regular
  let T := supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1
  have hnorm_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : K, ‖T η‖ ≤ C * ‖stateSpaceToL2 u₀ μ η‖ := by
    by_contra hno
    push Not at hno
    have hex_n : ∀ n : ℕ, ∃ η : K, ((n + 1 : ℝ) * ‖stateSpaceToL2 u₀ μ η‖) < ‖T η‖ := fun n ↦
      hno (n + 1) (by positivity)
    choose η hη using hex_n
    have hι_ne : ∀ n : ℕ, ‖stateSpaceToL2 u₀ μ (η n)‖ ≠ 0 := fun n h0 ↦ by
      have h1 := hη n
      rw [h0, mul_zero] at h1
      have hT0 : T (η n) = 0 := b.repr.injective <| lp.ext <| funext fun f ↦ by
        rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_supportOp, inner_zero_right]
        obtain ⟨_, _, hadj⟩ := l2FactorPreimage_props (hk_sub f)
        rw [← hadj, ContinuousLinearMap.adjoint_inner_left, norm_eq_zero.mp h0, inner_zero_right]
      rw [hT0, norm_zero] at h1; exact lt_irrefl 0 h1
    let x : ℕ → K := fun n ↦ ((‖stateSpaceToL2 u₀ μ (η n)‖⁻¹ : ℝ) : ℂ) • η n
    have hx_norm : ∀ n : ℕ, ‖stateSpaceToL2 u₀ μ (x n)‖ = 1 := fun n ↦ by
      dsimp only [x]
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hι_ne n)]
    have hx_bdd : BddAbove (Set.range fun n ↦ ‖stateSpaceToL2 u₀ μ (x n)‖) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (hx_norm n).le⟩
    obtain ⟨M, hM⟩ := hbdd_seq x hx_bdd
    obtain ⟨n, hn⟩ := exists_nat_gt (M + 1)
    have hTx : ((n + 1 : ℝ)) < ‖T (x n)‖ := by
      dsimp only [x]
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hpos : 0 < ‖stateSpaceToL2 u₀ μ (η n)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hι_ne n))
      have hlt : ‖stateSpaceToL2 u₀ μ (η n)‖ * (n + 1 : ℝ) <
          ‖stateSpaceToL2 u₀ μ (η n)‖ * (‖stateSpaceToL2 u₀ μ (η n)‖⁻¹ * ‖T (η n)‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        simpa [mul_comm] using hη n
      exact (mul_lt_mul_iff_right₀ hpos).mp hlt
    have hleM : ‖T (x n)‖ ≤ M := hM ⟨n, rfl⟩
    linarith
  obtain ⟨S₀, hS₀_eq⟩ := isL2Factorable_iff_norm_le.mpr hnorm_bd
  let S : Lp ℂ 2 μ →L[ℂ] H := S₀.comp (stateSpaceL2Proj u₀ μ)
  have hS_comp : S.comp (stateSpaceToL2 u₀ μ) = T := by
    ext η
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      stateSpaceL2Proj_eq_self_iff.mpr (stateSpaceToL2_mem_rangeClosure η),
      ← ContinuousLinearMap.comp_apply, ← hS₀_eq]
  have hS_P : S.comp (stateSpaceL2Proj u₀ μ) = S := by
    ext θ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      stateSpaceL2Proj_eq_self_iff.mpr (stateSpaceL2Proj_mem θ)]
  have hS_unit : S (l2Unit μ) = e := by
    rw [← stateSpaceToL2_unit (e := u₀) (μ := μ), ← ContinuousLinearMap.comp_apply, hS_comp]
    exact supportOp_unit_of_unital b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hi₀ hk
  have hS_star : ∀ θ : Lp ℂ 2 μ, S (star θ) = star (S θ) := fun θ ↦ by
    have hcl : stateSpaceL2Proj u₀ μ θ ∈ stateSpaceL2RangeClosure u₀ μ := stateSpaceL2Proj_mem θ
    have hagree : ∀ x ∈ stateSpaceL2RangeClosure u₀ μ, S (star x) = star (S x) := by
      let C : Set (Lp ℂ 2 μ) := {x | S (star x) = star (S x)}
      have hC_closed : IsClosed C :=
        isClosed_eq (S.continuous.comp isometry_hilbertStar.continuous)
          (isometry_hilbertStar.continuous.comp S.continuous)
      have hsub : (LinearMap.range (stateSpaceToL2 u₀ μ).toLinearMap : Set (Lp ℂ 2 μ)) ⊆ C := by
        rintro _ ⟨η, rfl⟩
        change S (star (stateSpaceToL2 u₀ μ η)) = star (S (stateSpaceToL2 u₀ μ η))
        have h1 : S (star (stateSpaceToL2 u₀ μ η)) =
            supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 (star η) := by
          rw [← stateSpaceToL2_star, ← ContinuousLinearMap.comp_apply, hS_comp]
        have h2 : S (stateSpaceToL2 u₀ μ η) =
            supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 η := by
          rw [← ContinuousLinearMap.comp_apply, hS_comp]
        rw [h1, h2]
        exact supportOp_star b hb_star (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 η
      exact fun x hx ↦ (hC_closed.closure_subset_iff.mpr hsub) hx
    calc S (star θ) = S (stateSpaceL2Proj u₀ μ (star θ)) := by
          rw [← ContinuousLinearMap.comp_apply, hS_P]
      _ = S (star (stateSpaceL2Proj u₀ μ θ)) := by rw [stateSpaceL2Proj_star]
      _ = star (S (stateSpaceL2Proj u₀ μ θ)) := hagree _ hcl
      _ = star (S θ) := by rw [← ContinuousLinearMap.comp_apply, hS_P]
  exact ⟨S, hS_unit, hS_star, hS_P, hS_comp.symm⟩

/-- **Proposition `\label{propMXO1}`** (Section 5.5, lines 5506–5553, including `\eqref{est1}`):
if `μ` is an exact `K`-measure on `X = S(c_{u₀})`, then a unital positive mapping
`T = supportOp b _ _ hk` factors as `T = S ∘ ι` through a unital positive mapping
`S : L²(X, μ) →L[ℂ] H` if and only if `k ⊆ K_μ`; moreover, `T` is automatically of finite rank
(`FiniteDimensional ℂ (range T)`). -/
theorem propMXO1 {u₀ : K} [IsHilbertUnit u₀] {μ : Measure (HilbertStateSpace u₀)}
    (hμ : IsUnitalMeasure u₀ μ) (hex : let _prob := hμ.isProbabilityMeasure; IsExactHMeasure u₀ μ)
    {ι : Type*} (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → K} (hk : IsUnitalHSupportIn u₀ i₀ k) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let T := supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1
    ((∃ S : Lp ℂ 2 μ →L[ℂ] H,
        IsUnitalPositiveHilbertMap (l2Unit μ) e S.toLinearMap ∧
        T = S.comp (stateSpaceToL2 u₀ μ)) ↔
      ∀ f : ι, k f ∈ l2FactorSubspace u₀ μ) ∧
    ((∀ f : ι, k f ∈ l2FactorSubspace u₀ μ) →
      FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  intro _ T
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  obtain ⟨hfin, _, hcone_eq, hisom, _⟩ := propEXM1 hμ hex
  have hfin_imp : FiniteDimensional ℂ (stateSpaceL2RangeClosure u₀ μ) :=
    isFiniteHMeasure_iff.mp hfin
  have hfin_rank : ∀ S : Lp ℂ 2 μ →L[ℂ] H, S.comp (stateSpaceL2Proj u₀ μ) = S →
      T = S.comp (stateSpaceToL2 u₀ μ) → FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := by
    intro S hSP hST
    have hle : LinearMap.range T.toLinearMap ≤
        LinearMap.range (S.toLinearMap.comp (stateSpaceL2RangeClosure u₀ μ).subtype) := by
      rintro _ ⟨η, rfl⟩
      exact ⟨⟨stateSpaceToL2 u₀ μ η, stateSpaceToL2_mem_rangeClosure η⟩, by
        rw [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
          ← ContinuousLinearMap.comp_apply, ← hST]; rfl⟩
    have hfin_dom : FiniteDimensional ℂ
        (LinearMap.range (S.toLinearMap.comp (stateSpaceL2RangeClosure u₀ μ).subtype)) :=
      Module.Finite.range _
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  have hiff : (∃ S : Lp ℂ 2 μ →L[ℂ] H,
        IsUnitalPositiveHilbertMap (l2Unit μ) e S.toLinearMap ∧
        T = S.comp (stateSpaceToL2 u₀ μ)) ↔
      ∀ f : ι, k f ∈ l2FactorSubspace u₀ μ := by
    constructor
    · rintro ⟨S, hS, hT⟩
      exact (lemL12 hμ b hb_star hi₀ hk hS.1 hT).1
    · intro hk_sub
      let m : ι → Lp ℂ 2 μ := fun f ↦ l2FactorPreimage u₀ μ (k f)
      have hm_cl : ∀ f : ι, m f ∈ stateSpaceL2RangeClosure u₀ μ := fun f ↦
        (l2FactorPreimage_props (hk_sub f)).1
      have hm_st : ∀ f : ι, star (m f) = m f := fun f ↦
        (l2FactorPreimage_props (hk_sub f)).2.1
      have hm_adj : ∀ f : ι, (stateSpaceToL2 u₀ μ).adjoint (m f) = k f := fun f ↦
        (l2FactorPreimage_props (hk_sub f)).2.2
      have hm_perp : ∀ f : ι, f ≠ i₀ → ⟪l2Unit μ, m f⟫_ℂ = 0 := fun f hf ↦ by
        rw [← stateSpaceToL2_unit (e := u₀) (μ := μ),
          ← ContinuousLinearMap.adjoint_inner_right, hm_adj f]
        exact hk.2.2 f hf
      have hm_inner : ∀ (f : ι) (η : K), ⟪stateSpaceToL2 u₀ μ η, m f⟫_ℂ = ⟪η, k f⟫_ℂ := fun f η ↦
        by rw [← ContinuousLinearMap.adjoint_inner_right, hm_adj f]
      have hm_norm_le : ∀ f : ι, f ≠ i₀ → ‖m f‖ = ‖k f‖ := fun f hf ↦ by
        rw [← hisom (m f) ⟨hm_cl f, hm_st f, hm_perp f hf⟩, hm_adj f]
      have hmu_eq : ⟪l2Unit μ, m i₀⟫_ℂ = 1 := by
        rw [← stateSpaceToL2_unit (e := u₀) (μ := μ),
          ← ContinuousLinearMap.adjoint_inner_right, hm_adj i₀]
        exact hk.2.1
      have hm_bdd : BddAbove (Set.range fun f : ι ↦ ‖m f‖) := by
        obtain ⟨M, hM⟩ := hk.1.bddAbove
        refine ⟨max M ‖m i₀‖, ?_⟩
        rintro _ ⟨f, rfl⟩; dsimp only
        by_cases hf : f = i₀
        · subst hf; exact le_max_right _ _
        · rw [hm_norm_le f hf]; exact (hM ⟨f, rfl⟩).trans (le_max_left _ _)
      have hm_supp : IsUnitalHSupportIn (l2Unit μ) i₀ m := by
        refine ⟨⟨hm_st, hm_bdd, ?_, fun θ hθ ↦ ?_⟩, hmu_eq, hm_perp⟩
        · have hmi₀_u : m i₀ - l2Unit μ ∈ stateSpaceL2RangeHermPerpUnit u₀ μ :=
            ⟨Submodule.sub_mem _ (hm_cl i₀) l2Unit_mem_rangeClosure,
              by rw [star_sub, hm_st i₀, star_l2Unit],
              by rw [inner_sub_right, hmu_eq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
                norm_l2Unit_of_prob]; simp⟩
          have hadj_sub : (stateSpaceToL2 u₀ μ).adjoint (m i₀ - l2Unit μ) = k i₀ - u₀ := by
            rw [map_sub, hm_adj i₀, adjoint_stateSpaceToL2_l2Unit hμ]
          have hnorm_sub : ‖m i₀ - l2Unit μ‖ ≤ 1 := by
            rw [← hisom _ hmi₀_u, hadj_sub]
            exact (hk.sub_unit_mem_closedUnitBallHermPerp (isHilbertUnit_star u₀)
              (isHilbertUnit_norm u₀)).2.2
          have hadd := add_smul_unit_mem_hilbertCone (star_l2Unit μ) norm_l2Unit_of_prob
            ⟨hmi₀_u.2.1, hmi₀_u.2.2⟩ hnorm_sub
          simpa [l2UnitalCone_def] using hadd
        · -- Approximation of `P(θ) ∈ im(P) ∩ L²(X, μ)_+ = closure(ι(c_{u₀}))` using `\eqref{est1}`.
          have hPθ_cl : stateSpaceL2Proj u₀ μ θ ∈
              (stateSpaceL2RangeClosure u₀ μ : Set (Lp ℂ 2 μ)) ∩ l2UnitalCone μ :=
            ⟨stateSpaceL2Proj_mem θ, (lemUTM2 hμ).2.2.2.2.2.2.2 ⟨θ, hθ, rfl⟩⟩
          rw [hcone_eq] at hPθ_cl
          obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hPθ_cl
          choose x hx_cone hx_eq using hseq_mem
          have hm_fin_ineq : ∀ (F : Finset ι) (_ : i₀ ∉ F),
              ∑ f ∈ F, (⟪m f, θ⟫_ℂ).re ^ 2 ≤ (⟪m i₀, θ⟫_ℂ).re ^ 2 := fun F hi₀F ↦ by
            have hterm_lim : ∀ f : ι, Tendsto (fun n ↦ (⟪m f, stateSpaceToL2 u₀ μ (x n)⟫_ℂ).re ^ 2)
                atTop (𝓝 ((⟪m f, θ⟫_ℂ).re ^ 2)) := fun f ↦ by
              have hP_in : ⟪m f, stateSpaceL2Proj u₀ μ θ⟫_ℂ = ⟪m f, θ⟫_ℂ := by
                have hdiff := (stateSpaceL2RangeClosure u₀ μ).sub_starProjection_mem_orthogonal θ
                have horth := Submodule.mem_orthogonal _ _ |>.mp hdiff (m f) (hm_cl f)
                rw [inner_sub_right] at horth
                exact (sub_eq_zero.mp horth).symm
              have hlim0 : Tendsto (fun n ↦ stateSpaceToL2 u₀ μ (x n)) atTop
                  (𝓝 (stateSpaceL2Proj u₀ μ θ)) := by
                simpa [hx_eq] using hseq_lim
              rw [← hP_in]
              exact (((Complex.continuous_re.comp
                (continuous_const.inner continuous_id)).pow 2).continuousAt.tendsto.comp hlim0)
            have hsum_lim : Tendsto
                (fun n ↦ ∑ f ∈ F, (⟪m f, stateSpaceToL2 u₀ μ (x n)⟫_ℂ).re ^ 2) atTop
                (𝓝 (∑ f ∈ F, (⟪m f, θ⟫_ℂ).re ^ 2)) :=
              tendsto_finsetSum F fun f _ ↦ hterm_lim f
            -- Equation `\eqref{est1}` for each `x n ∈ hilbertCone u₀`.
            have hest1 : ∀ n : ℕ,
                ∑ f ∈ F, (⟪m f, stateSpaceToL2 u₀ μ (x n)⟫_ℂ).re ^ 2 ≤
                  (⟪m i₀, stateSpaceToL2 u₀ μ (x n)⟫_ℂ).re ^ 2 := fun n ↦ by
              have hid : ∀ f : ι,
                  (⟪m f, stateSpaceToL2 u₀ μ (x n)⟫_ℂ).re ^ 2 = (⟪k f, x n⟫_ℂ).re ^ 2 :=
                fun f ↦ by
                  have hre1 : (⟪m f, stateSpaceToL2 u₀ μ (x n)⟫_ℂ).re =
                      (⟪stateSpaceToL2 u₀ μ (x n), m f⟫_ℂ).re := by
                    simpa using inner_re_symm (𝕜 := ℂ) (m f) (stateSpaceToL2 u₀ μ (x n))
                  have hre2 : (⟪k f, x n⟫_ℂ).re = (⟪x n, k f⟫_ℂ).re := by
                    simpa using inner_re_symm (𝕜 := ℂ) (k f) (x n)
                  rw [hre1, hm_inner f (x n), ← hre2]
              simp_rw [hid]
              exact (isHSupportIn_iff_finset_sum.mp hk.1).2.2.2 (x n) (hx_cone n) F hi₀F
            exact le_of_tendsto_of_tendsto hsum_lim (hterm_lim i₀) (Eventually.of_forall hest1)
          have hsumm_le : ∀ F : Finset {f : ι // f ≠ i₀},
              ∑ f ∈ F, (⟪m f.1, θ⟫_ℂ).re ^ 2 ≤ (⟪m i₀, θ⟫_ℂ).re ^ 2 := fun F ↦ by
            let F' : Finset ι := F.map ⟨Subtype.val, Subtype.val_injective⟩
            have hi₀F' : i₀ ∉ F' := fun hm ↦ by
              obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm; exact x.2 hx
            simpa [F'] using hm_fin_ineq F' hi₀F'
          have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hsumm_le
          exact ⟨hsum, hsum.tsum_le_of_sum_le hsumm_le⟩
      let S : Lp ℂ 2 μ →L[ℂ] H := supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hm_supp.1
      have hS_pos : IsUnitalPositiveHilbertMap (l2Unit μ) e S.toLinearMap :=
        isUnitalPositiveHilbertMap_supportOp b hb_star (star_l2Unit μ) norm_l2Unit_of_prob hi₀
          hm_supp
      have hST : T = S.comp (stateSpaceToL2 u₀ μ) := by
        ext η; refine b.repr.injective ?_; ext f
        rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.comp_apply,
          inner_basis_supportOp, inner_basis_supportOp, ← inner_conj_symm (m f),
          hm_inner f η, inner_conj_symm]
      exact ⟨S, hS_pos, hST⟩
  refine ⟨hiff, fun hk_sub ↦ ?_⟩
  obtain ⟨S, hS, hST⟩ := hiff.mpr hk_sub
  let S' : Lp ℂ 2 μ →L[ℂ] H := S.comp (stateSpaceL2Proj u₀ μ)
  have hS'P : S'.comp (stateSpaceL2Proj u₀ μ) = S' := by
    ext θ; simp [S', stateSpaceL2Proj_eq_self_iff.mpr (stateSpaceL2Proj_mem θ)]
  have hS'T : T = S'.comp (stateSpaceToL2 u₀ μ) := by
    ext η; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      stateSpaceL2Proj_eq_self_iff.mpr (stateSpaceToL2_mem_rangeClosure η),
      ← ContinuousLinearMap.comp_apply, ← hST]
  exact hfin_rank S' hS'P hS'T

end FactorizationTheorems

/-! ### 4. Counterexample to `propMXO1` for Non-Exact Finite-Support Atomic `μ` -/

section NonExactAtomicCounterexample

private lemma dirac_compl_zero_pair {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (a b c : α) (hc : c = a ∨ c = b) :
    Measure.dirac c (({a, b} : Finset α) : Set α)ᶜ = 0 := by
  rw [Measure.dirac_apply' c (Finset.measurableSet _).compl, Set.indicator_of_notMem]
  intro h; apply h; rcases hc with rfl | rfl <;> simp

/-- Counterexample showing that lines 5555–5556 of `arXiv:1811.01170v2` (which assert that
Proposition `\label{propMXO1}` applies to every finite-support unital atomic measure `μ` on `X`)
fail when `μ` is finite-support unital atomic yet non-exact: taking `μ = μ_s` with `‖s₀‖ = 1/2`
and `k_0 = u`, `k_1 = 2 s₀ ∈ K_μ` yields a unital positive map `T : (K, u) → (L²(Bool), e)` with
`k ⊆ K_μ` that admits **no** positive `L²(X, μ)`-factorization `T = S ∘ ι`. -/
theorem propMXO1_finite_atomic_counterexample :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : StarAddMonoid K)
      (_ : StarModule ℂ K) (_ : IsHilbertStarSpace K) (_ : CompleteSpace K)
      (u₀ : K) (_ : IsHilbertUnit u₀) (μ : Measure (HilbertStateSpace u₀))
      (hμ : IsUnitalMeasure u₀ μ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : StarAddMonoid H)
      (_ : StarModule ℂ H) (_ : IsHilbertStarSpace H) (_ : CompleteSpace H),
      let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      IsFiniteHMeasure u₀ μ ∧
      (∃ F : Finset (HilbertStateSpace u₀), μ (F : Set (HilbertStateSpace u₀))ᶜ = 0) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (i₀ : ι) (k : ι → K),
        (∀ f, star (b f) = b f) ∧
        ∃ hk : IsUnitalHSupportIn u₀ i₀ k,
          (∀ f : ι, k f ∈ l2FactorSubspace u₀ μ) ∧
          ¬ ∃ S : Lp ℂ 2 μ →L[ℂ] H,
            IsUnitalPositiveHilbertMap (l2Unit μ) (b i₀) S.toLinearMap ∧
            supportOp b (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk.1 =
              S.comp (stateSpaceToL2 u₀ μ) := by
  classical
  obtain ⟨K, _, _, _, _, _, _, u₀, _, s, hs_ne, hs_norm, hμ, hfin, _⟩ :=
    twoPointSymmMeasure_not_exact_counterexample
  let μ := twoPointSymmMeasure s
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hcompl : ∃ F : Finset (HilbertStateSpace u₀), μ (F : Set (HilbertStateSpace u₀))ᶜ = 0 := by
    refine ⟨{s, s.symmOpp}, ?_⟩
    change twoPointSymmMeasure s (({s, s.symmOpp} : Finset _) : Set _)ᶜ = 0
    rw [twoPointSymmMeasure_def, add_apply, smul_apply, smul_apply,
      dirac_compl_zero_pair s s.symmOpp s (Or.inl rfl),
      dirac_compl_zero_pair s s.symmOpp s.symmOpp (Or.inr rfl)]
    simp
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let H : Type := Lp ℂ 2 ν
  let vf : C(Bool, ℂ) := ⟨fun x ↦ if x then (1 : ℂ) else -1, continuous_of_discreteTopology⟩
  let v : H := ContinuousMap.toLp 2 ν ℂ vf
  have hv_ae : (v : Bool → ℂ) =ᵐ[ν] vf := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν vf
  have hv_st : star v = v := by
    rw [star_toLp_continuousMap]; congr 1; ext x; cases x <;> simp [vf]
  have hv_perp : ⟪l2Unit ν, v⟫_ℂ = 0 := by
    have hdir (x : Bool) : Integrable vf ((2⁻¹ : ℝ≥0∞) • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)
    rw [inner_l2Unit_eq_integral, integral_congr_ae hv_ae,
      integral_add_measure (hdir false) (hdir true),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [vf, ENNReal.toReal_inv, Complex.real_smul]
  have hv_norm : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    have hae : (fun x : Bool ↦ ⟪(v : Bool → ℂ) x, (v : Bool → ℂ) x⟫_ℂ) =ᵐ[ν] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hv_ae] with x hx; rw [hx]; cases x <;> simp [vf]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]; norm_num
  let bvec : Bool → H := fun x ↦ if x then v else l2Unit ν
  have hb_ortho : Orthonormal ℂ bvec := by
    refine orthonormal_iff_ite.mpr fun x y ↦ ?_
    cases x <;> cases y <;> simp only [bvec]
    · simp [norm_l2Unit_of_prob (ν := ν)]
    · simp [hv_perp]
    · simp [show ⟪v, l2Unit ν⟫_ℂ = 0 by rw [← inner_conj_symm, hv_perp, map_zero]]
    · simp [hv_norm]
  let b : HilbertBasis Bool ℂ H := HilbertBasis.mk hb_ortho <| by
    rw [top_le_iff]; refine eq_top_iff.mpr ?_; intro x _
    refine Submodule.le_topologicalClosure _ ?_
    rw [Submodule.mem_span_range_iff_exists_fun]
    let d₀ : ℂ := ((x : Bool → ℂ) false + (x : Bool → ℂ) true) / 2
    let d₁ : ℂ := ((x : Bool → ℂ) true - (x : Bool → ℂ) false) / 2
    refine ⟨fun y ↦ if y then d₁ else d₀, ?_⟩
    rw [Fintype.sum_bool]; dsimp only [bvec]
    simp only [ite_true]
    change d₁ • v + d₀ • l2Unit ν = x
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (d₁ • v) (d₀ • l2Unit ν), Lp.coeFn_smul d₁ v,
      Lp.coeFn_smul d₀ (l2Unit ν), hv_ae, coeFn_l2Unit ν] with z hadd h1 h2 hv hu
    rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hv, hu, smul_eq_mul,
      smul_eq_mul, Function.const_apply, mul_one]
    cases z <;> simp [vf, d₀, d₁] <;> ring
  have hb_app : ∀ i : Bool, b i = bvec i := fun i ↦ by simp [b]
  have hb_st : ∀ i : Bool, star (b i) = b i := fun i ↦ by
    rw [hb_app]; cases i
    · simp only [bvec, Bool.false_eq_true, ↓reduceIte]; exact star_l2Unit ν
    · simp only [bvec, ↓reduceIte]; exact hv_st
  let k : Bool → K := fun i ↦ if i then (2 : ℂ) • s.perpPart else u₀
  have hk_st : ∀ i : Bool, star (k i) = k i := fun i ↦ by
    cases i
    · exact isHilbertUnit_star u₀
    · simp [k, star_smul, s.star_perpPart]
  have hk_bdd : BddAbove (Set.range fun i ↦ ‖k i‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hk_perp : ∀ i : Bool, i ≠ false → ⟪u₀, k i⟫_ℂ = 0 := fun i hi ↦ by
    cases i
    · exact absurd rfl hi
    · simp [k, inner_smul_right, s.inner_unit_perpPart]
  have hk_unital : IsUnitalHSupportIn u₀ false k := by
    refine (remUHS_of_eq_unit (isHilbertUnit_star u₀) (isHilbertUnit_norm u₀) hk_st hk_bdd rfl
      hk_perp).mpr fun ζ₀ hζ₀ ↦ ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    have hsum1 : (∑ f : {f : Bool // f ≠ false}, (⟪k f.1, ζ₀⟫_ℂ).re ^ 2) =
        (⟪(2 : ℂ) • s.perpPart, ζ₀⟫_ℂ).re ^ 2 := by
      refine Finset.sum_eq_single (⟨true, by decide⟩ : {f : Bool // f ≠ false})
        (fun x _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      exfalso
      rcases x with ⟨b0, hb0⟩
      cases b0
      · exact absurd rfl hb0
      · exact hx rfl
    rw [hsum1]
    have hcs : |(⟪(2 : ℂ) • s.perpPart, ζ₀⟫_ℂ).re| ≤ ‖ζ₀‖ := by
      calc |(⟪(2 : ℂ) • s.perpPart, ζ₀⟫_ℂ).re|
          ≤ ‖⟪(2 : ℂ) • s.perpPart, ζ₀⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(2 : ℂ) • s.perpPart‖ * ‖ζ₀‖ := norm_inner_le_norm _ _
        _ = 1 * ‖ζ₀‖ := by
            rw [norm_smul, Complex.norm_ofNat, hs_norm]; norm_num
        _ = ‖ζ₀‖ := one_mul _
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hcs
  have hfs_inv : (twoPointUnitary hs_ne).symm fin2PerpVec =
      (4 : ℂ) • stateSpaceToL2 u₀ μ s.perpPart := by
    apply (twoPointUnitary hs_ne).injective
    rw [(twoPointUnitary hs_ne).apply_symm_apply, map_smul,
      twoPointUnitary_stateSpaceToL2_perpPart hs_ne, hs_norm]
    norm_num; rw [smul_smul]; norm_num
  have hfin2_orth : ⟪fin2PerpVec, fin2UnitVec⟫_ℂ = 0 := by
    have h0 : twoPointUnitary hs_ne (stateSpaceToL2 u₀ μ s.perpPart) =
        ((‖s.perpPart‖ ^ 2 : ℝ) : ℂ) • fin2PerpVec :=
      twoPointUnitary_stateSpaceToL2_perpPart hs_ne
    have hne : ((‖s.perpPart‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [hs_norm]; norm_num
    have horth : ⟪stateSpaceToL2 u₀ μ s.perpPart, l2Unit μ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
        adjoint_stateSpaceToL2_l2Unit hμ, s.inner_unit_perpPart, map_zero]
    have hmap : ⟪((‖s.perpPart‖ ^ 2 : ℝ) : ℂ) • fin2PerpVec, fin2UnitVec⟫_ℂ = 0 := by
      rw [← h0, ← twoPointUnitary_l2Unit hs_ne, (twoPointUnitary hs_ne).inner_map_map, horth]
    rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] at hmap
    exact (mul_eq_zero.mp hmap).resolve_left hne
  have hfin2_norm : ‖fin2PerpVec‖ = 1 := by
    have heq : massProjPerpL2 u₀ μ s = (twoPointUnitary hs_ne).symm fin2PerpVec := by
      apply (twoPointUnitary hs_ne).injective
      rw [(twoPointUnitary hs_ne).apply_symm_apply]
      exact (twoPointUnitary_massProjPerpL2 (e := u₀) hs_ne).2.1
    rw [← (twoPointUnitary hs_ne).symm.norm_map, ← heq]
    exact (twoPointUnitary_massProjPerpL2 (e := u₀) hs_ne).2.2
  have hk_sub : ∀ i : Bool, k i ∈ l2FactorSubspace u₀ μ := fun i ↦ by
    cases i
    · refine mem_l2FactorSubspace_iff.mpr
        ⟨l2Unit μ, l2Unit_mem_rangeClosure, star_l2Unit μ, adjoint_stateSpaceToL2_l2Unit hμ⟩
    · let θ₁ : Lp ℂ 2 μ := (twoPointUnitary hs_ne).symm ((2 : ℂ) • fin2PerpVec)
      have hθ₁_st : star θ₁ = θ₁ := by
        have hθ₁_eq : θ₁ = (8 : ℂ) • stateSpaceToL2 u₀ μ s.perpPart := by
          dsimp only [θ₁]; rw [map_smul, hfs_inv, smul_smul]; norm_num
        rw [hθ₁_eq, star_smul, Complex.star_def, Complex.conj_ofNat, ← stateSpaceToL2_star,
          s.star_perpPart]
      have hθ₁_cl : θ₁ ∈ stateSpaceL2RangeClosure u₀ μ := by
        rw [(stateSpaceL2RangeClosure_twoPointSymmMeasure hs_ne).1]; exact Submodule.mem_top
      have hθ₁_adj : (stateSpaceToL2 u₀ μ).adjoint θ₁ = k true := ext_inner_right ℂ fun ζ ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ← (twoPointUnitary hs_ne).inner_map_map,
          (twoPointUnitary hs_ne).apply_symm_apply]
        let ζ₀ := projPerp u₀ ζ
        have hζ_split : ζ = ζ₀ + ⟪u₀, ζ⟫_ℂ • u₀ := by simp [ζ₀, projPerp_apply]
        have hζ₀_perp : ζ₀ ∈ hilbertPerp u₀ :=
          mem_hilbertPerp_iff.mpr (inner_projPerp_eq_zero (isHilbertUnit_norm u₀) ζ)
        conv_rhs => rw [hζ_split]
        rw [show stateSpaceToL2 u₀ μ ζ = stateSpaceToL2 u₀ μ (ζ₀ + ⟪u₀, ζ⟫_ℂ • u₀) by
            rw [← hζ_split],
          map_add, map_smul, stateSpaceToL2_unit, map_add, map_smul, twoPointUnitary_l2Unit,
          twoPointUnitary_stateSpaceToL2_of_mem_hilbertPerp hs_ne hζ₀_perp,
          inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left,
          hfin2_orth, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hfin2_norm]
        simp [k, inner_add_right, inner_smul_left, inner_smul_right, s.inner_perpPart_unit]; ring
      exact mem_l2FactorSubspace_iff.mpr ⟨θ₁, hθ₁_cl, hθ₁_st, hθ₁_adj⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, u₀, inferInstance, μ, hμ, H, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfin, hcompl, Bool, b, false, k, hb_st,
    hk_unital, hk_sub, ?_⟩
  rintro ⟨S, hS, hST⟩
  have hθ_cone : l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec ∈ l2UnitalCone μ := by
    rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob]
    have hstar : star (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec) =
        l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec := by
      rw [star_add, star_l2Unit, hfs_inv, star_smul, Complex.star_def, Complex.conj_ofNat,
        ← stateSpaceToL2_star, s.star_perpPart]
    have horth : ⟪l2Unit μ, (twoPointUnitary hs_ne).symm fin2PerpVec⟫_ℂ = 0 := by
      rw [← (twoPointUnitary hs_ne).inner_map_map, twoPointUnitary_l2Unit,
        (twoPointUnitary hs_ne).apply_symm_apply, ← inner_conj_symm, hfin2_orth, map_zero]
    have hproj : projPerp (l2Unit μ) (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec) =
        (twoPointUnitary hs_ne).symm fin2PerpVec := by
      rw [projPerp_apply, inner_add_right, horth, add_zero,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob]; simp
    refine ⟨hstar, ?_⟩
    rw [hproj, inner_add_right, horth, add_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      norm_l2Unit_of_prob, ← (twoPointUnitary hs_ne).norm_map,
      (twoPointUnitary hs_ne).apply_symm_apply, hfin2_norm]; norm_num
  have hS_cone := (mem_hilbertCone_iff.mp (hS.1 _ hθ_cone)).2
  have hS_unit : S (l2Unit μ) = b false := hS.2
  have hS_e : ⟪b false, S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)⟫_ℂ = 1 := by
    rw [map_add, inner_add_right, hS_unit, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      b.orthonormal.1 false, hfs_inv, map_smul, ← ContinuousLinearMap.comp_apply, ← hST,
      inner_smul_right, inner_basis_supportOp]
    simp [k, s.inner_unit_perpPart]
  have hS_f : ⟪b true, S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)⟫_ℂ = 2 := by
    rw [map_add, inner_add_right, hS_unit, b.orthonormal.2 (by decide), zero_add, hfs_inv,
      map_smul, ← ContinuousLinearMap.comp_apply, ← hST, inner_smul_right, inner_basis_supportOp]
    simp only [k, ite_true, inner_smul_left,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hs_norm, Complex.conj_ofNat]
    norm_num
  have hnorm_ge : (5 : ℝ) ≤ ‖S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)‖ ^ 2 := by
    have hparseval := (b.tsum_norm_sq_inner
      (S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec))).symm
    rw [tsum_fintype, Fintype.sum_bool, hS_e, hS_f] at hparseval
    linarith [show (‖(2 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 : ℝ) = 5 by norm_num]
  have hS_sq : ‖S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)‖ ^ 2 ≤ 2 := by
    have hre_eq : (⟪b false, S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)⟫_ℂ).re = 1 :=
      by rw [hS_e, Complex.one_re]
    change ‖S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)‖ ≤
      Real.sqrt 2 * (⟪b false, S (l2Unit μ + (twoPointUnitary hs_ne).symm fin2PerpVec)⟫_ℂ).re
      at hS_cone
    rw [hre_eq, mul_one] at hS_cone
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hS_cone 2
    rwa [Real.sq_sqrt zero_le_two] at hsq
  linarith

end NonExactAtomicCounterexample

end

end Papers.arxiv_1811_01170

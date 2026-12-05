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

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_1811_01170.HilbertUnitalCone
public import Papers.arxiv_1811_01170.RadonMeasures

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Canonical `*`-Representation `H → C(S(c))` and Measured State Space (Section 5.1)

Formalization of Section 5.1 (`\label{subsecHCS}`, `\label{Atom11}`, `\label{lemDL11}`,
`\label{exmpUM32}`, `\label{corDL1}`) from Anar Dosi's paper *Separable morphisms of operator
Hilbert systems, Pietsch factorizations and entanglement breaking maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».IsHilbertUnit`, `HilbertStateSpace`, `hilbertStateSpaceToWeakDual`:
  Hermitian unit-vector mixin `(e ∈ H_h, ‖e‖ = 1)` and weak*-compact Hausdorff state space
  `X = S(c)` equipped with `σ(\overline{H}, H)`.
* `Papers.«arxiv-1811.01170».stateSpaceRep`, `norm_stateSpaceRep_eq_orderNorm`,
  `mem_minQuantization_iff_stateSpaceRep_posSemidef`, `isClosed_range_stateSpaceRep`:
  canonical unital `*`-representation `κ : H →L[ℂ] C(X, ℂ)`, complete order isomorphism
  `M(H) ∩ M(C(X))_+ = min c`, order-norm identity `‖κ(ζ)‖_∞ = ‖ζ‖_e`, and norm-closedness of
  `κ(H)` in `C(X, ℂ)`.
* `Papers.«arxiv-1811.01170».stateSpaceRepDual`, `hilbertPolar`, `atom11`:
  dual quotient map `κ* : ℳ(X) →L[ℂ] \overline{H}` with `ker(κ*) = H^⊥`, exactness with respect to
  the dual order norm, `*`-linearity, positivity, and atomic series identity `\eqref{Atom11}`.
* `Papers.«arxiv-1811.01170».lemDL11`, `IsUnitalMeasure`, `unitalRadonCharges`, `exmpUM32`,
  `measuredStateSpace`, `corDL1`: decomposition Lemma `\label{lemDL11}`, unital Radon measures,
  finite convex-hull Example `\label{exmpUM32}`, measured state space `\widetilde{S}(c)`, and
  disjoint coset Corollary `\label{corDL1}`.

## Source correspondence

* `main.tex`, Section 5.1 (`\label{subsecHCS}`, lines 4412–4629):
  `\label{Atom11}`, `\label{lemDL11}`, `\label{exmpUM32}`, `\label{corDL1}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ComplexOrder ENNReal NNReal InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Weak*-Compact State Space `X = S(c)` -/

/-- Mixin recording that `e` is a Hermitian unit vector (`star e = e` and `‖e‖ = 1`) in a
Hilbert `*`-space `H`. -/
class IsHilbertUnit {H : Type*} [Norm H] [Star H] (e : H) : Prop where
  /-- The unit vector `e` is self-adjoint (`e^* = e`). -/
  star_eq : star e = e
  /-- The unit vector `e` has unit norm (`‖e‖ = 1`). -/
  norm_eq : ‖e‖ = 1

theorem isHilbertUnit_star {H : Type*} [Norm H] [Star H] (e : H) [IsHilbertUnit e] :
    star e = e := IsHilbertUnit.star_eq

theorem isHilbertUnit_norm {H : Type*} [Norm H] [Star H] (e : H) [IsHilbertUnit e] :
    ‖e‖ = 1 := IsHilbertUnit.norm_eq

/-- `1 : ℂ` is a Hermitian unit vector in `ℂ`. -/
instance instIsHilbertUnitComplexOne : IsHilbertUnit (1 : ℂ) where
  star_eq := star_one ℂ
  norm_eq := norm_one

/-- `ℂ` is a Hilbert `*`-space under complex conjugation. -/
instance instIsHilbertStarSpaceComplex : IsHilbertStarSpace ℂ where
  inner_star_star ζ η := by
    simp only [RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply, map_mul, mul_comm]

section StateSpaceCarrier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [StarAddMonoid H]

/-- The state space `X = S(c)` of the unital cone `hilbertCone e`, equipped with the weak* topology
`σ(\overline{H}, H)`. -/
@[ext]
structure HilbertStateSpace (e : H) where
  /-- Underlying conjugate-space state `\overline{t} ∈ \overline{H}`. -/
  toConjHilbert : ConjHilbert H
  /-- Proof that `\overline{t}` belongs to `S(c)`. -/
  mem_pairedStateSpace : toConjHilbert ∈ pairedStateSpace hilbertPairing e (hilbertCone e)

/-- Weak* topology `σ(\overline{H}, H)` on `HilbertStateSpace e`. -/
instance instTopologicalSpaceHilbertStateSpace (e : H) :
    TopologicalSpace (HilbertStateSpace e) :=
  TopologicalSpace.induced
    (fun (s : HilbertStateSpace e) (ζ : H) ↦ hilbertPairing ζ s.toConjHilbert)
    Pi.topologicalSpace

theorem isEmbedding_hilbertStateSpace_eval (e : H) :
    Topology.IsEmbedding
      (fun (s : HilbertStateSpace e) (ζ : H) ↦ hilbertPairing ζ s.toConjHilbert) :=
  Function.Injective.isEmbedding_induced fun s₁ s₂ h ↦ HilbertStateSpace.ext <|
    sub_eq_zero.mp <| isDualPair_hilbertPairing.2 _ fun ζ ↦ by
      simpa [map_sub, sub_eq_zero] using congrFun h ζ

/-- `HilbertStateSpace e` is Hausdorff in the weak* topology `σ(\overline{H}, H)`. -/
instance instT2SpaceHilbertStateSpace (e : H) : T2Space (HilbertStateSpace e) :=
  (isEmbedding_hilbertStateSpace_eval e).t2Space

/-- Borel measurable space on `HilbertStateSpace e`. -/
instance instMeasurableSpaceHilbertStateSpace (e : H) :
    MeasurableSpace (HilbertStateSpace e) :=
  borel (HilbertStateSpace e)

/-- `HilbertStateSpace e` carries the Borel `σ`-algebra of its weak* topology. -/
instance instBorelSpaceHilbertStateSpace (e : H) : BorelSpace (HilbertStateSpace e) := ⟨rfl⟩

theorem hilbertStateSpace_eval_unit {e : H} (s : HilbertStateSpace e) :
    hilbertPairing e s.toConjHilbert = 1 := s.mem_pairedStateSpace.1

@[simp] theorem hilbertStateSpace_inner_unit {e : H} (s : HilbertStateSpace e) :
    ⟪s.toConjHilbert.ofConj, e⟫_ℂ = 1 := s.mem_pairedStateSpace.1

theorem hilbertStateSpace_eval_nonneg {e : H} (s : HilbertStateSpace e) {ζ : H}
    (hζ : ζ ∈ hilbertCone e) : 0 ≤ hilbertPairing ζ s.toConjHilbert :=
  s.mem_pairedStateSpace.2 ζ hζ

theorem continuous_hilbertPairing_on_stateSpace {e : H} (ζ : H) :
    Continuous fun s : HilbertStateSpace e ↦ hilbertPairing ζ s.toConjHilbert :=
  (continuous_apply ζ).comp continuous_induced_dom

/-- Canonical weak* embedding of `X = S(c)` into `WeakDual ℂ H`. -/
def hilbertStateSpaceToWeakDual [CompleteSpace H] (e : H) (s : HilbertStateSpace e) :
    WeakDual ℂ H := StrongDual.toWeakDual (conjHilbertToStrongDual s.toConjHilbert)

@[simp] theorem hilbertStateSpaceToWeakDual_apply [CompleteSpace H] {e : H}
    (s : HilbertStateSpace e) (ζ : H) :
    hilbertStateSpaceToWeakDual e s ζ = hilbertPairing ζ s.toConjHilbert := by
  change (InnerProductSpace.toDual ℂ H s.toConjHilbert.ofConj) ζ = _
  simp [InnerProductSpace.toDual_apply_apply]

theorem isEmbedding_hilbertStateSpaceToWeakDual [CompleteSpace H] (e : H) :
    Topology.IsEmbedding (hilbertStateSpaceToWeakDual e) where
  injective s₁ s₂ h := HilbertStateSpace.ext <|
    conjHilbertToStrongDual.injective (StrongDual.toWeakDual.injective h)
  eq_induced := by
    refine le_antisymm
      (WeakDual.continuous_of_continuous_eval fun ζ ↦ by
        simpa using continuous_hilbertPairing_on_stateSpace (e := e) ζ).le_induced ?_
    let coeWeak : WeakDual ℂ H → (H → ℂ) := fun φ ζ ↦ φ ζ
    calc TopologicalSpace.induced (hilbertStateSpaceToWeakDual e) inferInstance
        ≤ TopologicalSpace.induced (hilbertStateSpaceToWeakDual e)
            (TopologicalSpace.induced coeWeak Pi.topologicalSpace) :=
          induced_mono WeakDual.coeFn_continuous.le_induced
      _ = TopologicalSpace.induced (coeWeak ∘ hilbertStateSpaceToWeakDual e) Pi.topologicalSpace :=
          induced_compose
      _ = instTopologicalSpaceHilbertStateSpace e := by congr 1

theorem range_hilbertStateSpaceToWeakDual [CompleteSpace H] (e : H) :
    Set.range (hilbertStateSpaceToWeakDual e) =
      {φ : WeakDual ℂ H | φ e = 1 ∧ ∀ ζ ∈ hilbertCone e, 0 ≤ φ ζ} := by
  ext φ
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨s, rfl⟩; exact ⟨s.mem_pairedStateSpace.1, s.mem_pairedStateSpace.2⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  let w : ConjHilbert H := conjHilbertToStrongDual.symm (WeakDual.toStrongDual φ)
  have hw_eval : ∀ ζ : H, hilbertPairing ζ w = φ ζ := fun ζ ↦ by
    change ⟪(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual φ), ζ⟫_ℂ = φ ζ
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
    rfl
  refine ⟨⟨w, by rwa [hw_eval], fun ζ hζ ↦ by rw [hw_eval]; exact h2 ζ hζ⟩, ?_⟩
  exact StrongDual.toWeakDual.symm.injective (by simp [hilbertStateSpaceToWeakDual, w])

theorem isClosed_range_hilbertStateSpaceToWeakDual [CompleteSpace H] (e : H) :
    IsClosed (Set.range (hilbertStateSpaceToWeakDual e)) := by
  have hnonneg_closed : IsClosed {z : ℂ | 0 ≤ z} := by
    have heq : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z; simp [Complex.nonneg_iff, eq_comm]
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hset : {φ : WeakDual ℂ H | φ e = 1 ∧ ∀ ζ ∈ hilbertCone e, 0 ≤ φ ζ} =
      {φ : WeakDual ℂ H | φ e = 1} ∩
        ⋂ ζ ∈ hilbertCone e, {φ : WeakDual ℂ H | 0 ≤ φ ζ} := by ext φ; simp
  rw [range_hilbertStateSpaceToWeakDual, hset]
  exact (isClosed_eq (WeakDual.eval_continuous e) continuous_const).inter
    (isClosed_biInter fun ζ _ ↦ hnonneg_closed.preimage (WeakDual.eval_continuous ζ))

/-- Orthogonal component `s₀ ∈ ball(H_h^e)` of `s = \overline{s₀ + e} ∈ X` (lines 4474–4476). -/
def HilbertStateSpace.perpPart {e : H} (s : HilbertStateSpace e) : H :=
  s.toConjHilbert.ofConj - e

theorem HilbertStateSpace.perpPart_def {e : H} (s : HilbertStateSpace e) :
    s.perpPart = s.toConjHilbert.ofConj - e := rfl

theorem HilbertStateSpace.ofConj_eq_perpPart_add_unit {e : H} (s : HilbertStateSpace e) :
    s.toConjHilbert.ofConj = s.perpPart + e := by simp [HilbertStateSpace.perpPart]

theorem HilbertStateSpace.toConjHilbert_eq_perpPart_add_unit {e : H} (s : HilbertStateSpace e) :
    s.toConjHilbert = toConj (s.perpPart + e) :=
  ConjHilbert.ext (by simp [HilbertStateSpace.perpPart])

/-- Uniqueness of `s₀ ∈ H^e` in `s = \overline{s₀ + e}` (lines 4474–4476). -/
theorem HilbertStateSpace.eq_perpPart_of_toConjHilbert_eq {e : H} (s : HilbertStateSpace e)
    {s₀ : H} (h : s.toConjHilbert = toConj (s₀ + e)) : s₀ = s.perpPart := by
  have h1 := congrArg ConjHilbert.ofConj h; simp [HilbertStateSpace.perpPart, h1]

section WithHilbertStar

variable [StarModule ℂ H] [IsHilbertStarSpace H]

/-- The distinguished unit state `\overline{e} ∈ X = S(c)`. -/
def HilbertStateSpace.unitState (e : H) [IsHilbertUnit e] : HilbertStateSpace e where
  toConjHilbert := toConj e
  mem_pairedStateSpace := by
    rw [hilbertCone_pairedStateSpace_eq (isHilbertUnit_star e) (isHilbertUnit_norm e)]
    exact ⟨0, ⟨star_zero H, inner_zero_right e, by simp⟩, by simp⟩

variable {e : H} [IsHilbertUnit e]

@[simp]
theorem HilbertStateSpace.unitState_toConjHilbert :
    (HilbertStateSpace.unitState e).toConjHilbert = toConj e := rfl

instance instNonemptyHilbertStateSpace : Nonempty (HilbertStateSpace e) :=
  ⟨HilbertStateSpace.unitState e⟩

@[simp]
theorem HilbertStateSpace.star_toConjHilbert (s : HilbertStateSpace e) :
    star s.toConjHilbert = s.toConjHilbert :=
  pairedStateSpace_star_eq isDualStarPair_hilbertPairing isDualPair_hilbertPairing.2
    (isUnitalCone_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)) s.mem_pairedStateSpace

@[simp]
theorem HilbertStateSpace.star_ofConj (s : HilbertStateSpace e) :
    star s.toConjHilbert.ofConj = s.toConjHilbert.ofConj :=
  congrArg ConjHilbert.ofConj s.star_toConjHilbert

theorem HilbertStateSpace.perpPart_mem_closedUnitBallHermPerp (s : HilbertStateSpace e) :
    s.perpPart ∈ closedUnitBallHermPerp e := by
  have hmem := s.mem_pairedStateSpace
  rw [hilbertCone_pairedStateSpace_eq (isHilbertUnit_star e) (isHilbertUnit_norm e)] at hmem
  obtain ⟨η₀, hη₀, heq⟩ := hmem
  have h1 := congrArg ConjHilbert.ofConj heq
  dsimp only [ofConj_toConj] at h1
  rwa [show s.perpPart = η₀ by simp [HilbertStateSpace.perpPart, ← h1]]

@[simp]
theorem HilbertStateSpace.star_perpPart (s : HilbertStateSpace e) :
    star s.perpPart = s.perpPart :=
  s.perpPart_mem_closedUnitBallHermPerp.1

@[simp]
theorem HilbertStateSpace.inner_unit_perpPart (s : HilbertStateSpace e) :
    ⟪e, s.perpPart⟫_ℂ = 0 :=
  s.perpPart_mem_closedUnitBallHermPerp.2.1

@[simp]
theorem HilbertStateSpace.inner_perpPart_unit (s : HilbertStateSpace e) :
    ⟪s.perpPart, e⟫_ℂ = 0 := by
  rw [← inner_conj_symm, s.inner_unit_perpPart, map_zero]

theorem HilbertStateSpace.norm_perpPart_le_one (s : HilbertStateSpace e) :
    ‖s.perpPart‖ ≤ 1 :=
  s.perpPart_mem_closedUnitBallHermPerp.2.2

@[simp]
theorem HilbertStateSpace.perpPart_unitState :
    (HilbertStateSpace.unitState e).perpPart = 0 := by
  simp [HilbertStateSpace.perpPart, HilbertStateSpace.unitState]

/-- Construct a state `s = \overline{s₀ + e} ∈ X` from any `s₀ ∈ ball(H_h^e)`. -/
def HilbertStateSpace.ofPerpPart {s₀ : H} (hs₀ : s₀ ∈ closedUnitBallHermPerp e) :
    HilbertStateSpace e where
  toConjHilbert := toConj (s₀ + e)
  mem_pairedStateSpace := by
    rw [hilbertCone_pairedStateSpace_eq (isHilbertUnit_star e) (isHilbertUnit_norm e)]
    exact ⟨s₀, hs₀, rfl⟩

@[simp]
theorem HilbertStateSpace.ofPerpPart_toConjHilbert {s₀ : H}
    (hs₀ : s₀ ∈ closedUnitBallHermPerp e) :
    (HilbertStateSpace.ofPerpPart hs₀).toConjHilbert = toConj (s₀ + e) := rfl

@[simp]
theorem HilbertStateSpace.perpPart_ofPerpPart {s₀ : H}
    (hs₀ : s₀ ∈ closedUnitBallHermPerp e) :
    (HilbertStateSpace.ofPerpPart hs₀).perpPart = s₀ := by
  simp [HilbertStateSpace.perpPart]

/-- Symmetric opposite state `s- = \overline{-s₀ + e} ∈ X` of `s = \overline{s₀ + e} ∈ X`. -/
def HilbertStateSpace.symmOpp (s : HilbertStateSpace e) : HilbertStateSpace e :=
  HilbertStateSpace.ofPerpPart (s₀ := -s.perpPart)
    ⟨by rw [star_neg, s.star_perpPart],
      by rw [inner_neg_right, s.inner_unit_perpPart, neg_zero],
      by rw [norm_neg]; exact s.norm_perpPart_le_one⟩

@[simp]
theorem HilbertStateSpace.symmOpp_toConjHilbert (s : HilbertStateSpace e) :
    s.symmOpp.toConjHilbert = toConj (-s.perpPart + e) := rfl

@[simp]
theorem HilbertStateSpace.perpPart_symmOpp (s : HilbertStateSpace e) :
    s.symmOpp.perpPart = -s.perpPart :=
  HilbertStateSpace.perpPart_ofPerpPart _

theorem HilbertStateSpace.norm_sq_toConjHilbert (s : HilbertStateSpace e) :
    ‖s.toConjHilbert‖ ^ 2 = ‖s.perpPart‖ ^ 2 + 1 := by
  change ‖s.toConjHilbert.ofConj‖ ^ 2 = _
  rw [s.ofConj_eq_perpPart_add_unit, @norm_add_sq ℂ, RCLike.re_to_complex,
    s.inner_perpPart_unit, Complex.zero_re, mul_zero, add_zero, isHilbertUnit_norm e, one_pow]

theorem HilbertStateSpace.norm_toConjHilbert_le_sqrt_two (s : HilbertStateSpace e) :
    ‖s.toConjHilbert‖ ≤ Real.sqrt 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
  rw [Real.sq_sqrt zero_le_two, s.norm_sq_toConjHilbert]
  nlinarith [s.norm_perpPart_le_one, norm_nonneg s.perpPart]

/-- `X = S(c)` is a compact Hausdorff space in `σ(\overline{H}, H)` by Banach–Alaoglu
(lines 4415–4417). -/
instance instCompactSpaceHilbertStateSpace [CompleteSpace H] :
    CompactSpace (HilbertStateSpace e) := by
  refine isCompact_univ_iff.mp ((isEmbedding_hilbertStateSpaceToWeakDual e).isCompact_iff.mpr ?_)
  rw [Set.image_univ]
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) (Real.sqrt 2)).of_isClosed_subset
    (isClosed_range_hilbertStateSpaceToWeakDual e) ?_
  rintro _ ⟨s, rfl⟩
  change conjHilbertToStrongDual s.toConjHilbert ∈ Metric.closedBall 0 (Real.sqrt 2)
  rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  exact s.norm_toConjHilbert_le_sqrt_two

end WithHilbertStar

end StateSpaceCarrier

/-! ### 2. Canonical `*`-Representation `κ : H → C(X)` (`\label{subsecHCS}`) -/

section CanonicalStarRep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- The canonical bounded unital `*`-representation `κ : H →L[ℂ] C(S(c), ℂ)` sending `ζ ∈ H` to
`t ↦ ⟨ζ, t⟩ = ⟪t, ζ⟫_ℂ` (lines 4417–4420). -/
def stateSpaceRep (e : H) [IsHilbertUnit e] : H →L[ℂ] C(HilbertStateSpace e, ℂ) :=
  LinearMap.mkContinuous
    { toFun ζ := ⟨fun t ↦ hilbertPairing ζ t.toConjHilbert,
        continuous_hilbertPairing_on_stateSpace ζ⟩
      map_add' ζ₁ ζ₂ := by ext t; simp
      map_smul' c ζ := by ext t; simp }
    (Real.sqrt 2) fun ζ ↦
      (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg ζ))).mpr fun t ↦
        (norm_inner_le_norm t.toConjHilbert.ofConj ζ).trans
          (mul_le_mul_of_nonneg_right t.norm_toConjHilbert_le_sqrt_two (norm_nonneg ζ))

section RepProperties

variable {e : H} [IsHilbertUnit e]

@[simp]
theorem stateSpaceRep_apply (ζ : H) (t : HilbertStateSpace e) :
    stateSpaceRep e ζ t = hilbertPairing ζ t.toConjHilbert := rfl

theorem norm_stateSpaceRep_le : ‖stateSpaceRep e‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _

@[simp]
theorem stateSpaceRep_unit : stateSpaceRep e e = 1 := by ext t; simp

@[simp]
theorem stateSpaceRep_star (ζ : H) : stateSpaceRep e (star ζ) = star (stateSpaceRep e ζ) := by
  ext t
  simp only [stateSpaceRep_apply, ContinuousMap.star_apply]
  rw [hilbertPairing_star, t.star_toConjHilbert]

/-- Order-norm isometry `‖κ(ζ)‖_∞ = ‖ζ‖_e` for all `ζ ∈ H` (lines 4437–4441). -/
theorem norm_stateSpaceRep_eq_orderNorm (ζ : H) :
    ‖stateSpaceRep e ζ‖ = orderNorm e (hilbertCone e) ζ := by
  have hnonneg : 0 ≤ orderNorm e (hilbertCone e) ζ := orderNorm_nonneg e (hilbertCone e) ζ
  rw [orderNorm_hilbertCone_eq_pairedOrderNorm (isHilbertUnit_star e) (isHilbertUnit_norm e)]
    at hnonneg ⊢
  rw [pairedOrderNorm_def] at hnonneg ⊢
  refine le_antisymm ((ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_)
      (Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact (stateSpaceRep e ζ).norm_coe_le_norm ⟨y, hy⟩)
        (norm_nonneg _))
  refine le_csSup ⟨Real.sqrt 2 * ‖ζ‖, ?_⟩ ⟨t.toConjHilbert, t.mem_pairedStateSpace, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (norm_inner_le_norm y.ofConj ζ).trans <|
    mul_le_mul_of_nonneg_right (HilbertStateSpace.mk y hy).norm_toConjHilbert_le_sqrt_two
      (norm_nonneg ζ)

/-- Injectivity of `κ : H → C(X, ℂ)` (lines 4420–4429). -/
theorem stateSpaceRep_injective : Function.Injective (stateSpaceRep e) := fun ζ₁ ζ₂ h ↦ by
  have hnorm0 : orderNorm e (hilbertCone e) (ζ₁ - ζ₂) = 0 := by
    rw [← norm_stateSpaceRep_eq_orderNorm (e := e), map_sub, h, sub_self, norm_zero]
  have hle := norm_le_five_mul_orderNorm_hilbertCone
    (e := e) (isHilbertUnit_star e) (isHilbertUnit_norm e) (ζ₁ - ζ₂)
  rw [hnorm0, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Order-isomorphism property `ζ ∈ c ↔ κ(ζ) ∈ C(X)_+` (lines 4429–4434). -/
theorem mem_hilbertCone_iff_stateSpaceRep_nonneg {ζ : H} :
    ζ ∈ hilbertCone e ↔ ∀ t : HilbertStateSpace e, 0 ≤ stateSpaceRep e ζ t := by
  refine ⟨fun hζ t ↦ t.mem_pairedStateSpace.2 ζ hζ, fun hpos ↦ ?_⟩
  have hstar : star ζ = ζ := stateSpaceRep_injective (e := e) <| by
    ext t
    rw [stateSpaceRep_star, ContinuousMap.star_apply, Complex.star_def, Complex.conj_eq_iff_im]
    exact (Complex.nonneg_iff.mp (hpos t)).2.symm
  exact (Set.ext_iff.mp (remDPC (e := e) (isHilbertUnit_star e) (isHilbertUnit_norm e)) ζ).mpr
    ⟨hstar, fun w hw ↦ hpos ⟨w, hw⟩⟩

/-- Complete order-isomorphism identity `M_n(H) ∩ M_n(C(X))_+ = min c` (lines 4434–4437). -/
theorem mem_minQuantization_iff_stateSpaceRep_posSemidef {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ minQuantization hilbertPairing e (hilbertCone e) n ↔
      ∀ t : HilbertStateSpace e,
        (Matrix.of fun i j : Fin n ↦ stateSpaceRep e (ζ i j) t).PosSemidef := by
  rw [mem_minQuantization_iff]
  refine ⟨fun ⟨_, hpsd⟩ t ↦ hpsd t.toConjHilbert t.mem_pairedStateSpace, fun hpsd ↦ ?_⟩
  refine ⟨?_, fun y hy ↦ hpsd ⟨y, hy⟩⟩
  ext i j
  refine stateSpaceRep_injective (e := e) ?_
  ext t
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) (hpsd t).isHermitian
  simpa [Matrix.conjTranspose_apply, stateSpaceRep_star] using hij

/-- `κ` satisfies `‖ζ‖ ≤ 5 ‖κ(ζ)‖_∞`, hence is a uniform embedding (lines 4441–4443). -/
theorem antilipschitzWith_stateSpaceRep : AntilipschitzWith 5 (stateSpaceRep e) :=
  AddMonoidHomClass.antilipschitz_of_bound (stateSpaceRep e) fun ζ ↦ by
    rw [NNReal.coe_ofNat, norm_stateSpaceRep_eq_orderNorm]
    exact norm_le_five_mul_orderNorm_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e) ζ

/-- Norm-closedness of `κ(H)` in `C(X, ℂ)` (lines 4441–4443). -/
theorem isClosed_range_stateSpaceRep : IsClosed (Set.range (stateSpaceRep e)) :=
  ((antilipschitzWith_stateSpaceRep (e := e)).isUniformInducing
    (stateSpaceRep e).uniformContinuous).isComplete_range.isClosed

end RepProperties

end CanonicalStarRep

/-! ### 3. Dual Quotient `κ* : ℳ(X) → \overline{H}`, Polar `H^⊥`, and `\eqref{Atom11}` -/

section RadonChargeBasic

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Point mass `δ_t ∈ ℳ(X)` as a complex Radon charge. -/
def diracRadon (t : X) : RadonCharge X := VectorMeasure.regularSubmodule.dirac t

@[simp] theorem norm_diracRadon (t : X) : ‖diracRadon t‖ = 1 :=
  VectorMeasure.regularSubmodule.norm_dirac t

theorem hermitianToRadon_diracHermitian (t : X) :
    hermitianToRadon (diracHermitian t) = diracRadon t := by
  ext s hs
  rw [coe_hermitianToRadon, coe_diracHermitian, diracRadon,
    VectorMeasure.regularSubmodule.coe_dirac]
  by_cases ht : t ∈ s
  · simp [VectorMeasure.dirac_apply_of_mem hs ht]
  · simp [VectorMeasure.dirac_apply_of_notMem ht]

@[simp] theorem radonStar_diracRadon (t : X) : radonStar (diracRadon t) = diracRadon t := by
  rw [← hermitianToRadon_diracHermitian, radonStar_hermitianToRadon]

theorem radonStar_smul (c : ℂ) (μ : RadonCharge X) :
    radonStar (c • μ) = star c • radonStar μ :=
  (radonStar : RadonCharge X →ₗᵢ⋆[ℂ] RadonCharge X).map_smulₛₗ c μ

theorem radonStar_real_smul (r : ℝ) (μ : RadonCharge X) :
    radonStar (r • μ) = r • radonStar μ := by
  rw [← Complex.coe_smul, radonStar_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]

/-- Real part `Re μ = 2⁻¹ (μ + μ*)` of a complex Radon charge `μ ∈ ℳ(X)`. -/
def radonRe (μ : RadonCharge X) : RadonCharge X := (2 : ℝ)⁻¹ • (μ + radonStar μ)

/-- Imaginary part `Im μ = 2⁻¹ (-i (μ - μ*))` of a complex Radon charge `μ ∈ ℳ(X)`. -/
def radonIm (μ : RadonCharge X) : RadonCharge X :=
  (2 : ℝ)⁻¹ • ((-Complex.I) • (μ - radonStar μ))

theorem radonRe_def (μ : RadonCharge X) : radonRe μ = (2 : ℝ)⁻¹ • (μ + radonStar μ) := rfl

theorem radonIm_def (μ : RadonCharge X) :
    radonIm μ = (2 : ℝ)⁻¹ • ((-Complex.I) • (μ - radonStar μ)) := rfl

@[simp] theorem radonStar_radonRe (μ : RadonCharge X) : radonStar (radonRe μ) = radonRe μ := by
  rw [radonRe, radonStar_real_smul, map_add, radonStar_radonStar, add_comm]

@[simp] theorem radonStar_radonIm (μ : RadonCharge X) : radonStar (radonIm μ) = radonIm μ := by
  rw [radonIm, radonStar_real_smul, radonStar_smul, Complex.star_def, map_neg, Complex.conj_I,
    neg_neg, map_sub, radonStar_radonStar, ← neg_sub μ (radonStar μ), smul_neg, neg_smul]

theorem radonRe_add_I_smul_radonIm (μ : RadonCharge X) :
    radonRe μ + Complex.I • radonIm μ = μ := by
  rw [radonRe, radonIm, smul_comm Complex.I (2 : ℝ)⁻¹, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul, ← smul_add, add_add_sub_cancel, ← two_smul ℝ μ, smul_smul]
  norm_num

@[simp] theorem radonRe_of_radonStar_eq {μ : RadonCharge X} (hμ : radonStar μ = μ) :
    radonRe μ = μ := by rw [radonRe, hμ, ← two_smul ℝ μ, smul_smul]; norm_num

@[simp] theorem radonIm_of_radonStar_eq {μ : RadonCharge X} (hμ : radonStar μ = μ) :
    radonIm μ = 0 := by rw [radonIm, hμ, sub_self, smul_zero, smul_zero]

/-- Dirac measure `Measure.dirac t` on a `T2Space` is regular. -/
theorem regular_dirac (t : X) : (Measure.dirac t).Regular := by
  have houter : (Measure.dirac t).OuterRegular := ⟨fun A hA r hr ↦ by
    by_cases ht : t ∈ A
    · refine ⟨Set.univ, subset_univ A, isOpen_univ, ?_⟩
      simpa [Measure.dirac_apply' t hA, Set.indicator_of_mem ht] using hr
    · refine ⟨{t}ᶜ, fun x hx hxt ↦ ht (Set.mem_singleton_iff.mp hxt ▸ hx),
        isClosed_singleton.isOpen_compl, ?_⟩
      have h0 : Measure.dirac t A = 0 := by
        simp [Measure.dirac_apply' t hA, Set.indicator_of_notMem ht]
      rw [h0] at hr
      simpa [Measure.dirac_apply' t isClosed_singleton.isOpen_compl.measurableSet] using hr⟩
  have hfin : IsFiniteMeasureOnCompacts (Measure.dirac t) := inferInstance
  refine @Measure.Regular.mk _ _ _ _ hfin houter fun U hU r hr ↦ ?_
  have hUpos : 0 < Measure.dirac t U := bot_le.trans_lt hr
  have ht : t ∈ U := by
    by_contra hnot
    simp [Measure.dirac_apply' t hU.measurableSet, hnot] at hUpos
  refine ⟨{t}, singleton_subset_iff.mpr ht, isCompact_singleton, ?_⟩
  simpa [Measure.dirac_apply' t hU.measurableSet, Set.indicator_of_mem ht] using hr

end RadonChargeBasic

/-- Closed subspace `ℓ¹(X) ⊆ ℳ(X)` of atomic Radon charges on `X` (line 4478). -/
def atomicRadonSubspace (X : Type*) [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : Submodule ℂ (RadonCharge X) :=
  (Submodule.span ℂ (Set.range (diracRadon (X := X)))).topologicalClosure

theorem diracRadon_mem_atomicRadonSubspace {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (t : X) :
    diracRadon t ∈ atomicRadonSubspace X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, rfl⟩)

/-- The cone `ℳ(X)_+ ⊆ ℳ(X)` of positive Radon charges on `X`. -/
def positiveRadonCharges (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : Set (RadonCharge X) :=
  {μ : RadonCharge X | radonStar μ = μ ∧
    ∀ f : C(X, ℂ), (∀ x : X, 0 ≤ f x) → 0 ≤ toDualRadonEquiv μ f}

/-- The set `𝒫(X) ⊆ ℳ(X)` of Radon probability measures viewed inside `ℳ(X)`. -/
def probRadonCharges (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : Set (RadonCharge X) :=
  {μ : RadonCharge X | μ ∈ positiveRadonCharges X ∧ toDualRadonEquiv μ 1 = 1}

section RadonChargeCompact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

theorem toDualRadonEquiv_diracRadon_apply (t : X) (f : C(X, ℂ)) :
    toDualRadonEquiv (diracRadon t) f = f t := by
  rw [toDualRadonEquiv_apply, diracRadon, VectorMeasure.regularSubmodule.toDual_dirac_apply]

/-- `ℳ(X)` is a complete Banach space via the Riesz–Markov–Kakutani isometry `toDualRadonEquiv`. -/
instance instCompleteSpaceRadonCharge : CompleteSpace (RadonCharge X) :=
  ((toDualRadonEquiv (X := X)).isometry.isUniformInducing.completeSpace_congr
    (toDualRadonEquiv (X := X)).surjective).mpr inferInstance

/-- Linear equivalence identifying `ℳ(X)` with `WeakDual ℂ C(X, ℂ)` for `(ℳ(X), w*)`. -/
def radonToWeakDual : RadonCharge X ≃ₗ[ℂ] WeakDual ℂ C(X, ℂ) :=
  (toDualRadonEquiv (X := X)).toLinearEquiv.trans StrongDual.toWeakDual

@[simp]
theorem radonToWeakDual_apply (μ : RadonCharge X) (f : C(X, ℂ)) :
    radonToWeakDual μ f = toDualRadonEquiv μ f := rfl

theorem toDualRadonEquiv_measureToRadon_apply (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular]
    (f : C(X, ℂ)) :
    toDualRadonEquiv (measureToRadon ν) f = ∫ x, f x ∂ν := by
  rw [toDualRadonEquiv_apply, VectorMeasure.regularSubmodule.toDual_apply, coe_measureToRadon,
    VectorMeasure.integral_mul_withDensityᵥ (integrable_const (1 : ℂ))]
  simp

private theorem eq_of_forall_realToRCLike_eq {μ₁ μ₂ : RadonCharge X}
    (h : ∀ g : C(X, ℝ),
      toDualRadonEquiv μ₁ (g.realToRCLike ℂ) = toDualRadonEquiv μ₂ (g.realToRCLike ℂ)) :
    μ₁ = μ₂ := by
  refine (toDualRadonEquiv (X := X)).injective ?_
  ext f
  let u : C(X, ℝ) := ⟨fun x ↦ (f x).re, by fun_prop⟩
  let v : C(X, ℝ) := ⟨fun x ↦ (f x).im, by fun_prop⟩
  have hf : f = u.realToRCLike ℂ + Complex.I • v.realToRCLike ℂ := by
    ext x; simp [u, v, mul_comm Complex.I, Complex.re_add_im]
  rw [hf, map_add, map_smul, map_add, map_smul, h u, h v]

theorem hermitianToRadon_measureToHermitian (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] :
    hermitianToRadon (measureToHermitian ν) = measureToRadon ν := by
  refine eq_of_forall_realToRCLike_eq fun g ↦ ?_
  rw [toDualRadonEquiv_apply, VectorMeasure.regularSubmodule.toDual_apply, coe_hermitianToRadon,
    coe_measureToHermitian, toDualRadonEquiv_measureToRadon_apply]
  have h1 := VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ)
    (σ := ν.toSignedMeasure) (f := g)
  have h2 : ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] = ∫ x, g x ∂ν := by
    simp [VectorMeasure.integral_mul_toSignedMeasure]
  have h1' : ∫ᵛ x, (g.realToRCLike ℂ) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] =
      ((∫ x, g x ∂ν : ℝ) : ℂ) := by
    simpa [ContinuousMap.realToRCLike, RCLike.ofReal_real_eq_id, h2] using h1
  have h3 : ∫ x, (g.realToRCLike ℂ) x ∂ν = ((∫ x, g x ∂ν : ℝ) : ℂ) := by
    simpa [ContinuousMap.realToRCLike] using integral_complex_ofReal (f := g) (μ := ν)
  exact h1'.trans h3.symm

@[simp] theorem radonStar_measureToRadon (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] :
    radonStar (measureToRadon ν) = measureToRadon ν := by
  rw [← hermitianToRadon_measureToHermitian, radonStar_hermitianToRadon]

@[simp] theorem mem_positiveRadonCharges_iff {μ : RadonCharge X} :
    μ ∈ positiveRadonCharges X ↔
      radonStar μ = μ ∧ ∀ f : C(X, ℂ), (∀ x : X, 0 ≤ f x) → 0 ≤ toDualRadonEquiv μ f := Iff.rfl

@[simp] theorem mem_probRadonCharges_iff {μ : RadonCharge X} :
    μ ∈ probRadonCharges X ↔ μ ∈ positiveRadonCharges X ∧ toDualRadonEquiv μ 1 = 1 := Iff.rfl

theorem measureToRadon_mem_positiveRadonCharges (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] :
    measureToRadon ν ∈ positiveRadonCharges X := by
  refine ⟨radonStar_measureToRadon ν, fun f hf ↦ ?_⟩
  rw [toDualRadonEquiv_measureToRadon_apply]
  have hf_eq : (fun x : X ↦ f x) = fun x : X ↦ ((f x).re : ℂ) := by
    ext x; exact Complex.ext rfl (Complex.nonneg_iff.mp (hf x)).2.symm
  rw [hf_eq, integral_complex_ofReal, Complex.nonneg_iff]
  exact ⟨integral_nonneg fun x ↦ (Complex.nonneg_iff.mp (hf x)).1, rfl⟩

theorem measureToRadon_mem_probRadonCharges (ν : Measure X) [IsProbabilityMeasure ν] [ν.Regular] :
    measureToRadon ν ∈ probRadonCharges X :=
  ⟨measureToRadon_mem_positiveRadonCharges ν, by simp⟩

/-- Riesz–Markov–Kakutani characterization of `positiveRadonCharges X`. -/
theorem exists_measure_of_mem_positiveRadonCharges {μ : RadonCharge X}
    (hμ : μ ∈ positiveRadonCharges X) :
    ∃ (ν : Measure X) (_ : IsFiniteMeasure ν) (_ : ν.Regular), measureToRadon ν = μ := by
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun g := (toDualRadonEquiv μ (g.realToRCLike ℂ)).re
      map_add' g₁ g₂ := by
        have h : (g₁ + g₂).realToRCLike ℂ = g₁.realToRCLike ℂ + g₂.realToRCLike ℂ := by
          ext x; simp [ContinuousMap.realToRCLike]
        rw [h, map_add, Complex.add_re]
      map_smul' c g := by
        have h : (c • g).realToRCLike ℂ = (c : ℂ) • g.realToRCLike ℂ := by
          ext x; simp [ContinuousMap.realToRCLike]
        rw [h, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl }
  have hL_pos : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ L g := fun g hg ↦
    (Complex.nonneg_iff.mp (hμ.2 (g.realToRCLike ℂ) fun x ↦
      Complex.nonneg_iff.mpr ⟨hg x, by simp [ContinuousMap.realToRCLike]⟩)).1
  obtain ⟨ν, hν_reg, hν_int⟩ := LinearMap.exists_regular_integral_eq L hL_pos
  have hfin : IsFiniteMeasure ν := ⟨by simp [isCompact_univ.measure_lt_top]⟩
  refine ⟨ν, hfin, hν_reg, eq_of_forall_realToRCLike_eq fun g ↦ ?_⟩
  have hst := toDual_radonStar_apply μ (g.realToRCLike ℂ)
  have hg_star : (⟨fun x ↦ star ((g.realToRCLike ℂ) x), by fun_prop⟩ : C(X, ℂ)) =
      g.realToRCLike ℂ := by ext x; simp [ContinuousMap.realToRCLike]
  rw [hμ.1, hg_star, ← toDualRadonEquiv_apply] at hst
  have him : (toDualRadonEquiv μ (g.realToRCLike ℂ)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hst.symm)
  rw [toDualRadonEquiv_measureToRadon_apply]
  have hint : ∫ x, (g.realToRCLike ℂ) x ∂ν = ((∫ x, g x ∂ν : ℝ) : ℂ) := by
    simpa [ContinuousMap.realToRCLike] using integral_complex_ofReal (f := g) (μ := ν)
  rw [hint, hν_int g]
  exact Complex.ext rfl him.symm

theorem exists_probMeasure_of_mem_probRadonCharges {μ : RadonCharge X}
    (hμ : μ ∈ probRadonCharges X) :
    ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ν.Regular), measureToRadon ν = μ := by
  obtain ⟨ν, hfin, hreg, rfl⟩ := exists_measure_of_mem_positiveRadonCharges hμ.1
  have huniv : ν.real Set.univ = 1 := by
    have h1 := hμ.2; rw [toDualRadonEquiv_measureToRadon_apply] at h1
    simpa [RCLike.real_smul_eq_coe_mul] using congrArg Complex.re h1
  rw [measureReal_def] at huniv
  exact ⟨ν, ⟨(ENNReal.toReal_eq_one_iff (ν Set.univ)).mp huniv⟩, hreg, rfl⟩

theorem diracRadon_eq_measureToRadon (t : X) :
    have _ : (Measure.dirac t).Regular := regular_dirac t
    diracRadon t = measureToRadon (Measure.dirac t) := by
  have _ : (Measure.dirac t).Regular := regular_dirac t
  refine (toDualRadonEquiv (X := X)).injective ?_
  ext f
  rw [toDualRadonEquiv_diracRadon_apply, toDualRadonEquiv_measureToRadon_apply, integral_dirac]

theorem diracRadon_mem_probRadonCharges (t : X) : diracRadon t ∈ probRadonCharges X := by
  have _ : (Measure.dirac t).Regular := regular_dirac t
  rw [diracRadon_eq_measureToRadon t]; exact measureToRadon_mem_probRadonCharges (Measure.dirac t)

end RadonChargeCompact

section DualQuotientAndAtom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- Dual mapping `κ* : ℳ(X) →L[ℂ] \overline{H}` sending `μ ∈ ℳ(X)` to `μ ∘ κ`
(lines 4444–4450). -/
def stateSpaceRepDual (e : H) [IsHilbertUnit e] :
    RadonCharge (HilbertStateSpace e) →L[ℂ] ConjHilbert H :=
  LinearMap.mkContinuous
    { toFun μ := conjHilbertToStrongDual.symm ((toDualRadonEquiv μ).comp (stateSpaceRep e))
      map_add' μ₁ μ₂ := by rw [map_add, ContinuousLinearMap.add_comp, map_add]
      map_smul' c μ := by rw [map_smul, ContinuousLinearMap.smul_comp, map_smul, RingHom.id_apply] }
    (Real.sqrt 2) fun μ ↦ by
      change ‖conjHilbertToStrongDual.symm ((toDualRadonEquiv μ).comp (stateSpaceRep e))‖ ≤
        Real.sqrt 2 * ‖μ‖
      rw [LinearIsometryEquiv.norm_map, mul_comm (Real.sqrt 2)]
      exact (opNorm_comp_le _ _).trans <| by
        rw [(toDualRadonEquiv (X := HilbertStateSpace e)).norm_map]
        exact mul_le_mul_of_nonneg_left (norm_stateSpaceRep_le (e := e)) (norm_nonneg μ)

/-- Polar / annihilator subspace `H^⊥ = {μ ∈ ℳ(X) | ∀ ζ ∈ H, ⟨κ(ζ), μ⟩ = 0}` in `ℳ(X)`
(line 4450). -/
def hilbertPolar (e : H) [IsHilbertUnit e] :
    Submodule ℂ (RadonCharge (HilbertStateSpace e)) where
  carrier := {μ | ∀ ζ : H, toDualRadonEquiv μ (stateSpaceRep e ζ) = 0}
  zero_mem' _ := by simp
  add_mem' h₁ h₂ ζ := by rw [map_add, add_apply, h₁ ζ, h₂ ζ, add_zero]
  smul_mem' c _ h ζ := by rw [map_smul, smul_apply, h ζ, smul_zero]

section DualAPI

variable {e : H} [IsHilbertUnit e]

@[simp] theorem mem_hilbertPolar_iff {μ : RadonCharge (HilbertStateSpace e)} :
    μ ∈ hilbertPolar e ↔ ∀ ζ : H, toDualRadonEquiv μ (stateSpaceRep e ζ) = 0 := Iff.rfl

theorem hilbertPairing_stateSpaceRepDual (ζ : H) (μ : RadonCharge (HilbertStateSpace e)) :
    hilbertPairing ζ (stateSpaceRepDual e μ) = toDualRadonEquiv μ (stateSpaceRep e ζ) := by
  change ⟪(InnerProductSpace.toDual ℂ H).symm
    ((toDualRadonEquiv μ).comp (stateSpaceRep e)), ζ⟫_ℂ = _
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
  rfl

@[simp]
theorem stateSpaceRepDual_eq_zero_iff {μ : RadonCharge (HilbertStateSpace e)} :
    stateSpaceRepDual e μ = 0 ↔ μ ∈ hilbertPolar e := by
  refine ⟨fun h ζ ↦ by rw [← hilbertPairing_stateSpaceRepDual, h, map_zero],
    fun h ↦ isDualPair_hilbertPairing.2 _ fun ζ ↦ ?_⟩
  rw [hilbertPairing_stateSpaceRepDual, h ζ]

/-- `ker(κ*) = H^⊥` (line 4449). -/
theorem ker_stateSpaceRepDual :
    LinearMap.ker (stateSpaceRepDual e).toLinearMap = hilbertPolar e := by
  ext μ; exact stateSpaceRepDual_eq_zero_iff

@[simp]
theorem stateSpaceRepDual_diracRadon (t : HilbertStateSpace e) :
    stateSpaceRepDual e (diracRadon t) = t.toConjHilbert :=
  sub_eq_zero.mp <| isDualPair_hilbertPairing.2 _ fun ζ ↦ by
    rw [map_sub, hilbertPairing_stateSpaceRepDual, toDualRadonEquiv_diracRadon_apply,
      stateSpaceRep_apply, sub_self]

theorem norm_stateSpaceRepDual_apply_le (μ : RadonCharge (HilbertStateSpace e)) :
    ‖stateSpaceRepDual e μ‖ ≤ Real.sqrt 2 * ‖μ‖ :=
  ((stateSpaceRepDual e).le_opNorm μ).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _) (norm_nonneg μ))

/-- Exactness of `κ*` with respect to the dual order norm `‖·‖_e*` on `\overline{H}`:
`κ*(ball ℳ(X)) = {w ∈ \overline{H} | ∀ ζ ∈ H, ‖ζ‖_e ≤ 1 → ‖⟨ζ, w⟩‖ ≤ 1}` (lines 4444–4449). -/
theorem stateSpaceRepDual_image_closedBall_eq_dualOrderBall :
    stateSpaceRepDual e '' Metric.closedBall 0 1 =
      {w : ConjHilbert H | ∀ ζ : H,
        orderNorm e (hilbertCone e) ζ ≤ 1 → ‖hilbertPairing ζ w‖ ≤ 1} := by
  ext w
  constructor
  · rintro ⟨μ, hμ, rfl⟩ ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hμ
    rw [hilbertPairing_stateSpaceRepDual]
    calc ‖toDualRadonEquiv μ (stateSpaceRep e ζ)‖
        ≤ ‖toDualRadonEquiv μ‖ * ‖stateSpaceRep e ζ‖ := (toDualRadonEquiv μ).le_opNorm _
      _ = ‖μ‖ * orderNorm e (hilbertCone e) ζ := by
          rw [(toDualRadonEquiv (X := HilbertStateSpace e)).norm_map,
            norm_stateSpaceRep_eq_orderNorm]
      _ ≤ 1 * 1 := mul_le_mul hμ hζ (orderNorm_nonneg _ _ _) zero_le_one
      _ = 1 := mul_one 1
  · intro hw
    let Y : Submodule ℂ C(HilbertStateSpace e, ℂ) := LinearMap.range (stateSpaceRep e).toLinearMap
    let eY : H ≃ₗ[ℂ] Y := LinearEquiv.ofInjective (stateSpaceRep e).toLinearMap
      (stateSpaceRep_injective (e := e))
    have hbound : ∀ y : Y, ‖hilbertPairing (eY.symm y) w‖ ≤ ‖(y : C(HilbertStateSpace e, ℂ))‖ := by
      intro y
      let ζ := eY.symm y
      have hy_eq : stateSpaceRep e ζ = (y : C(HilbertStateSpace e, ℂ)) :=
        congrArg Subtype.val (eY.apply_symm_apply y)
      rw [← hy_eq, norm_stateSpaceRep_eq_orderNorm]
      by_cases h0 : orderNorm e (hilbertCone e) ζ = 0
      · have hle := norm_le_five_mul_orderNorm_hilbertCone
          (e := e) (isHilbertUnit_star e) (isHilbertUnit_norm e) ζ
        rw [h0, mul_zero] at hle
        change ‖hilbertPairing ζ w‖ ≤ _
        rw [norm_le_zero_iff.mp hle]; simp [orderNorm_zero]
      · have hpos : 0 < orderNorm e (hilbertCone e) ζ :=
          lt_of_le_of_ne (orderNorm_nonneg _ _ _) (Ne.symm h0)
        have hc := isUnitalCone_hilbertCone (e := e) (isHilbertUnit_star e) (isHilbertUnit_norm e)
        let r : ℝ := orderNorm e (hilbertCone e) ζ
        have hr_norm : ‖(r⁻¹ : ℂ)‖ = r⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        have hunit : orderNorm e (hilbertCone e) ((r⁻¹ : ℂ) • ζ) ≤ 1 := by
          rw [orderNorm_smul hc, hr_norm, inv_mul_cancel₀ hpos.ne']
        have hle1 := hw ((r⁻¹ : ℂ) • ζ) hunit
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, hr_norm,
          inv_mul_le_iff₀ hpos, mul_one] at hle1
        exact hle1
    let fY : StrongDual ℂ Y := LinearMap.mkContinuous
      { toFun y := hilbertPairing (eY.symm y) w
        map_add' y₁ y₂ := by simp
        map_smul' c y := by simp }
      1 fun y ↦ by simpa using hbound y
    obtain ⟨g, hgf, hg_norm⟩ := exists_extension_norm_eq Y fY
    refine ⟨(toDualRadonEquiv (X := HilbertStateSpace e)).symm g, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, hg_norm]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · refine sub_eq_zero.mp (isDualPair_hilbertPairing.2 _ fun ζ ↦ ?_)
      rw [map_sub, hilbertPairing_stateSpaceRepDual, LinearIsometryEquiv.apply_symm_apply]
      let yζ : Y := eY ζ
      have hg_eq : g (yζ : C(HilbertStateSpace e, ℂ)) = fY yζ := hgf yζ
      have hyζ : (yζ : C(HilbertStateSpace e, ℂ)) = stateSpaceRep e ζ := rfl
      rw [← hyζ, hg_eq]
      change hilbertPairing (eY.symm (eY ζ)) w - hilbertPairing ζ w = 0
      rw [eY.symm_apply_apply, sub_self]

/-- Surjectivity of `κ* : ℳ(X) → \overline{H}` (line 4446). -/
theorem stateSpaceRepDual_surjective : Function.Surjective (stateSpaceRepDual e) := fun w ↦ by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · let c : ℝ := 5 * ‖w‖
    have hc_pos : 0 < c := mul_pos (by norm_num) (norm_pos_iff.mpr hw)
    have hmem : ((c⁻¹ : ℂ) • w) ∈ stateSpaceRepDual e '' Metric.closedBall 0 1 := by
      rw [stateSpaceRepDual_image_closedBall_eq_dualOrderBall]
      intro ζ hζ
      have hζ_norm : ‖ζ‖ ≤ 5 :=
        (norm_le_five_mul_orderNorm_hilbertCone
          (isHilbertUnit_star e) (isHilbertUnit_norm e) ζ).trans (by linarith)
      have hc_inv : ‖(c⁻¹ : ℂ)‖ = c⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      rw [map_smul, norm_smul, hc_inv, inv_mul_le_iff₀ hc_pos, mul_one]
      exact (norm_inner_le_norm w.ofConj ζ).trans <|
        (mul_le_mul_of_nonneg_left hζ_norm (norm_nonneg w)).trans_eq (by ring)
    obtain ⟨μ, _, hμ⟩ := hmem
    refine ⟨(c : ℂ) • μ, ?_⟩
    rw [map_smul, hμ, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]

/-- `κ* : ℳ(X) → \overline{H}` is a Banach quotient mapping (line 4444). -/
theorem isQuotientMap_stateSpaceRepDual : Topology.IsQuotientMap (stateSpaceRepDual e) :=
  (stateSpaceRepDual e).isQuotientMap stateSpaceRepDual_surjective

/-- `*`-linearity of `κ*`: `κ*(μ*) = κ*(μ)*` for every `μ ∈ ℳ(X)` (lines 4453–4463). -/
@[simp]
theorem stateSpaceRepDual_radonStar (μ : RadonCharge (HilbertStateSpace e)) :
    stateSpaceRepDual e (radonStar μ) = star (stateSpaceRepDual e μ) :=
  sub_eq_zero.mp <| isDualPair_hilbertPairing.2 _ fun ζ ↦ by
    have hst : (⟨fun x ↦ star ((stateSpaceRep e ζ) x), by fun_prop⟩ :
        C(HilbertStateSpace e, ℂ)) = stateSpaceRep e (star ζ) := by
      ext t; simp [stateSpaceRep_star]
    have hpair : star (hilbertPairing (star ζ) (stateSpaceRepDual e μ)) =
        hilbertPairing ζ (star (stateSpaceRepDual e μ)) := by
      conv_lhs => rw [← star_star (stateSpaceRepDual e μ)]
      rw [hilbertPairing_star, star_star, star_star]
    rw [map_sub, hilbertPairing_stateSpaceRepDual, toDualRadonEquiv_apply, toDual_radonStar_apply,
      hst, ← toDualRadonEquiv_apply, ← hilbertPairing_stateSpaceRepDual, hpair, sub_self]

/-- `H^⊥` is a `*`-subspace of `ℳ(X)`: `μ ∈ H^⊥ ↔ μ* ∈ H^⊥` (line 4615). -/
theorem radonStar_mem_hilbertPolar_iff {μ : RadonCharge (HilbertStateSpace e)} :
    radonStar μ ∈ hilbertPolar e ↔ μ ∈ hilbertPolar e := by
  rw [← stateSpaceRepDual_eq_zero_iff, stateSpaceRepDual_radonStar, star_eq_zero,
    stateSpaceRepDual_eq_zero_iff]

/-- Positivity of `κ*`: `κ*(ℳ(X)_+) ⊆ \overline{c}` (lines 4463–4470). -/
theorem stateSpaceRepDual_mem_hilbertCone_of_mem_positiveRadonCharges
    {μ : RadonCharge (HilbertStateSpace e)} (hμ : μ ∈ positiveRadonCharges (HilbertStateSpace e)) :
    stateSpaceRepDual e μ ∈ hilbertCone (toConj e) := by
  let w := stateSpaceRepDual e μ
  have hw_star : star w = w := by rw [← stateSpaceRepDual_radonStar, hμ.1]
  have hη_star : star w.ofConj = w.ofConj := congrArg ConjHilbert.ofConj hw_star
  rw [mem_hilbertCone_toConj_iff,
    mem_hilbertCone_iff_projPerp (isHilbertUnit_star e) (isHilbertUnit_norm e)]
  refine ⟨hη_star, ?_⟩
  have hpos : ∀ ζ ∈ hilbertCone e, 0 ≤ hilbertPairing ζ w := fun ζ hζ ↦ by
    rw [hilbertPairing_stateSpaceRepDual]
    exact hμ.2 _ ((mem_hilbertCone_iff_stateSpaceRep_nonneg (e := e)).mp hζ)
  have he_mem : e ∈ hilbertCone e :=
    (isUnitalCone_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)).unit_mem
  have hre_nonneg : 0 ≤ (⟪e, w.ofConj⟫_ℂ).re := by
    have h1 := (Complex.nonneg_iff.mp (hpos e he_mem)).1
    have hsymm : (⟪w.ofConj, e⟫_ℂ).re = (⟪e, w.ofConj⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) w.ofConj e
    simpa [hilbertPairing_apply, hsymm] using h1
  let ζ₀ : H := projPerp e w.ofConj
  by_cases h0 : ‖ζ₀‖ = 0
  · linarith
  · have hpos_norm : 0 < ‖ζ₀‖ := lt_of_le_of_ne (norm_nonneg ζ₀) (Ne.symm h0)
    have hζ₀_mem : ζ₀ ∈ hilbertHermPerp e :=
      projPerp_mem_hilbertHermPerp (isHilbertUnit_star e) (isHilbertUnit_norm e) hη_star
    have htest_mem : (-ζ₀) + (‖ζ₀‖ : ℂ) • e ∈ hilbertCone e :=
      add_smul_unit_mem_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)
        ((hilbertHermPerp e).neg_mem hζ₀_mem) (by rw [norm_neg])
    have hge := (Complex.nonneg_iff.mp (hpos _ htest_mem)).1
    have hsplit : w.ofConj = ζ₀ + ⟪e, w.ofConj⟫_ℂ • e := by simp [ζ₀, projPerp_apply]
    have hval : (hilbertPairing ((-ζ₀) + (‖ζ₀‖ : ℂ) • e) w).re =
        -‖ζ₀‖ ^ 2 + ‖ζ₀‖ * (⟪e, w.ofConj⟫_ℂ).re := by
      have hsymm : (⟪w.ofConj, e⟫_ℂ).re = (⟪e, w.ofConj⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) w.ofConj e
      simp only [hilbertPairing_apply, inner_add_right, inner_neg_right, inner_smul_right]
      have hwζ : ⟪w.ofConj, ζ₀⟫_ℂ = ⟪ζ₀, ζ₀⟫_ℂ := by
        conv_lhs => rw [hsplit]
        rw [inner_add_left, inner_smul_left, hζ₀_mem.2, mul_zero, add_zero]
      rw [hwζ, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ζ₀]
      simp [hsymm, ← Complex.ofReal_pow]
    rw [hval] at hge
    nlinarith

/-- `κ*` sends Radon probability measures `𝒫(X)` into `S(c)` (lines 4470–4473). -/
theorem stateSpaceRepDual_mem_pairedStateSpace_of_mem_probRadonCharges
    {μ : RadonCharge (HilbertStateSpace e)} (hμ : μ ∈ probRadonCharges (HilbertStateSpace e)) :
    stateSpaceRepDual e μ ∈ pairedStateSpace hilbertPairing e (hilbertCone e) :=
  ⟨by rw [hilbertPairing_stateSpaceRepDual, stateSpaceRep_unit, hμ.2], fun ζ hζ ↦ by
    rw [hilbertPairing_stateSpaceRepDual]
    exact hμ.1.2 _ ((mem_hilbertCone_iff_stateSpaceRep_nonneg (e := e)).mp hζ)⟩

/-- Finite atomic formula `κ*(∑_{t ∈ F} c_t δ_t) = ∑_{t ∈ F} c_t t` (`\eqref{Atom11}`). -/
theorem atom11_finset {ι : Type*} (F : Finset ι) (c : ι → ℂ) (t : ι → HilbertStateSpace e) :
    stateSpaceRepDual e (∑ i ∈ F, c i • diracRadon (t i)) =
      ∑ i ∈ F, c i • (t i).toConjHilbert := by simp [map_sum, map_smul]

/-- **Equation `\eqref{Atom11}`** (lines 4479–4498): for any subset `S ⊆ X` and absolutely
summable coefficients `c : S → ℂ` (`Summable fun t ↦ ‖c t‖`), both `∑' t, c t • δ_t` in `ℓ¹(X)`
and `∑' t, c t • t` in `\overline{H}` converge absolutely, with
`‖∑' t, c t • t‖ ≤ √2 * ∑' t, ‖c t‖` and `κ*(∑' t, c t • δ_t) = ∑' t, c t • t`. -/
theorem atom11 (S : Set (HilbertStateSpace e)) (c : S → ℂ) (hc : Summable fun t : S ↦ ‖c t‖) :
    Summable (fun t : S ↦ c t • diracRadon (t : HilbertStateSpace e)) ∧
    (∑' t : S, c t • diracRadon (t : HilbertStateSpace e)) ∈
      atomicRadonSubspace (HilbertStateSpace e) ∧
    Summable (fun t : S ↦ c t • (t : HilbertStateSpace e).toConjHilbert) ∧
    ‖∑' t : S, c t • (t : HilbertStateSpace e).toConjHilbert‖ ≤
      Real.sqrt 2 * ∑' t : S, ‖c t‖ ∧
    stateSpaceRepDual e (∑' t : S, c t • diracRadon (t : HilbertStateSpace e)) =
      ∑' t : S, c t • (t : HilbertStateSpace e).toConjHilbert := by
  have hsum_radon : Summable fun t : S ↦ c t • diracRadon (t : HilbertStateSpace e) :=
    Summable.of_norm_bounded hc fun t ↦ by rw [norm_smul, norm_diracRadon, mul_one]
  have hmem_atom : (∑' t : S, c t • diracRadon (t : HilbertStateSpace e)) ∈
      atomicRadonSubspace (HilbertStateSpace e) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum_radon.hasSum
      (Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun t _ ↦
        Submodule.smul_mem _ (c t) (diracRadon_mem_atomicRadonSubspace (t : HilbertStateSpace e)))
  have hbd_conj : ∀ t : S,
      ‖c t • (t : HilbertStateSpace e).toConjHilbert‖ ≤ Real.sqrt 2 * ‖c t‖ := fun t ↦ by
    rw [norm_smul, mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left (t : HilbertStateSpace e).norm_toConjHilbert_le_sqrt_two
      (norm_nonneg (c t))
  have hsum_norm_conj : Summable fun t : S ↦ ‖c t • (t : HilbertStateSpace e).toConjHilbert‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_conj (hc.mul_left (Real.sqrt 2))
  have hsum_conj : Summable fun t : S ↦ c t • (t : HilbertStateSpace e).toConjHilbert :=
    hsum_norm_conj.of_norm
  have hnorm_le : ‖∑' t : S, c t • (t : HilbertStateSpace e).toConjHilbert‖ ≤
      Real.sqrt 2 * ∑' t : S, ‖c t‖ :=
    (norm_tsum_le_tsum_norm hsum_norm_conj).trans <|
      (hsum_norm_conj.tsum_le_tsum hbd_conj (hc.mul_left (Real.sqrt 2))).trans_eq tsum_mul_left
  have hmap := hsum_radon.hasSum.mapL (stateSpaceRepDual e)
  have hcongr : (fun t : S ↦ stateSpaceRepDual e (c t • diracRadon (t : HilbertStateSpace e))) =
      fun t : S ↦ c t • (t : HilbertStateSpace e).toConjHilbert := by
    ext t; rw [map_smul, stateSpaceRepDual_diracRadon]
  rw [hcongr] at hmap
  exact ⟨hsum_radon, hmem_atom, hsum_conj, hnorm_le, tendsto_nhds_unique hmap hsum_conj.hasSum⟩

end DualAPI

end DualQuotientAndAtom

/-! ### 4. Lemma `lemDL11`, Unital Measures, Example `exmpUM32`, `\widetilde{S}(c)`, `corDL1` -/

section DecompositionAndMeasuredStateSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- A Borel measure `μ` on `X = S(c)` is a *unital measure* (`μ ∈ U(X)`) if `μ` is a regular
probability measure satisfying `κ*(μ) = \overline{e}` (lines 4544–4546). -/
def IsUnitalMeasure (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.Regular ∧
    ∀ ζ : H, ∫ t : HilbertStateSpace e, stateSpaceRep e ζ t ∂μ = ⟪e, ζ⟫_ℂ

/-- The set `U(X) ⊆ ℳ(X)` of unital Radon measures viewed as elements of `ℳ(X)`
(lines 4544–4546, 4621–4623). -/
def unitalRadonCharges (e : H) [IsHilbertUnit e] : Set (RadonCharge (HilbertStateSpace e)) :=
  {μ : RadonCharge (HilbertStateSpace e) |
    μ ∈ probRadonCharges (HilbertStateSpace e) ∧ stateSpaceRepDual e μ = toConj e}

/-- The *measured state space* `\widetilde{X} = \widetilde{S}(c) = (κ*)⁻¹(X) ⊆ ℳ(X)` of the unital
cone `c` (lines 4576–4581). -/
def measuredStateSpace (e : H) [IsHilbertUnit e] : Set (RadonCharge (HilbertStateSpace e)) :=
  {μ : RadonCharge (HilbertStateSpace e) |
    stateSpaceRepDual e μ ∈ pairedStateSpace hilbertPairing e (hilbertCone e)}

variable {e : H} [IsHilbertUnit e]

private theorem exists_two_dirac_of_hermitian {w : ConjHilbert H} (hw : star w = w) :
    ∃ (s : HilbertStateSpace e) (c_s c_e : ℝ),
      stateSpaceRepDual e ((c_s : ℂ) • diracRadon s +
        (c_e : ℂ) • diracRadon (HilbertStateSpace.unitState e)) = w := by
  have hη_star : star w.ofConj = w.ofConj := congrArg ConjHilbert.ofConj hw
  let η₀ : H := projPerp e w.ofConj
  let r : ℝ := (⟪e, w.ofConj⟫_ℂ).re
  have hsplit : w.ofConj = η₀ + (r : ℂ) • e := by
    rw [inner_eq_re_of_hermitian hη_star (isHilbertUnit_star e)]
    simp [η₀, projPerp_apply]
  by_cases h0 : ‖η₀‖ = 0
  · refine ⟨HilbertStateSpace.unitState e, 0, r, ?_⟩
    rw [Complex.ofReal_zero, zero_smul, zero_add, map_smul, stateSpaceRepDual_diracRadon,
      HilbertStateSpace.unitState_toConjHilbert]
    apply ConjHilbert.ext
    rw [ofConj_smul, Complex.star_def, Complex.conj_ofReal, ofConj_toConj, hsplit,
      norm_eq_zero.mp h0, zero_add]
  · have hpos : 0 < ‖η₀‖ := lt_of_le_of_ne (norm_nonneg η₀) (Ne.symm h0)
    have hη₀_mem : η₀ ∈ hilbertHermPerp e :=
      projPerp_mem_hilbertHermPerp (isHilbertUnit_star e) (isHilbertUnit_norm e) hη_star
    let s₀ : H := (‖η₀‖⁻¹ : ℂ) • η₀
    have hs₀ : s₀ ∈ closedUnitBallHermPerp e :=
      ⟨by dsimp only [s₀]; rw [star_smul, Complex.star_def, ← Complex.ofReal_inv,
          Complex.conj_ofReal, hη₀_mem.1],
       by dsimp only [s₀]; rw [inner_smul_right, hη₀_mem.2, mul_zero],
       by dsimp only [s₀]; rw [norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']⟩
    let s : HilbertStateSpace e := HilbertStateSpace.ofPerpPart hs₀
    refine ⟨s, ‖η₀‖, r - ‖η₀‖, ?_⟩
    rw [map_add, map_smul, map_smul, stateSpaceRepDual_diracRadon, stateSpaceRepDual_diracRadon,
      HilbertStateSpace.ofPerpPart_toConjHilbert, HilbertStateSpace.unitState_toConjHilbert]
    apply ConjHilbert.ext
    rw [ofConj_add, ofConj_smul, ofConj_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ofConj_toConj, ofConj_toConj]
    dsimp only [s₀]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul,
      hsplit, Complex.ofReal_sub, sub_smul]
    abel

/-- Surjectivity of `κ*` restricted to atomic measures: `κ*(ℓ¹(X)) = \overline{H}` (line 4499). -/
theorem stateSpaceRepDual_image_atomicRadonSubspace :
    stateSpaceRepDual e ''
        (atomicRadonSubspace (HilbertStateSpace e) : Set (RadonCharge (HilbertStateSpace e))) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  obtain ⟨s, a_s, a_e, hre⟩ := exists_two_dirac_of_hermitian (e := e)
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace w))
  obtain ⟨t, b_t, b_e, him⟩ := exists_two_dirac_of_hermitian (e := e)
    (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace w))
  let μ : RadonCharge (HilbertStateSpace e) :=
    (a_s : ℂ) • diracRadon s + (Complex.I * (b_t : ℂ)) • diracRadon t +
      ((a_e : ℂ) + Complex.I * (b_e : ℂ)) • diracRadon (HilbertStateSpace.unitState e)
  refine ⟨μ, Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (diracRadon_mem_atomicRadonSubspace s))
    (Submodule.smul_mem _ _ (diracRadon_mem_atomicRadonSubspace t)))
    (Submodule.smul_mem _ _ (diracRadon_mem_atomicRadonSubspace _)), ?_⟩
  have hμ_eq : μ = ((a_s : ℂ) • diracRadon s +
      (a_e : ℂ) • diracRadon (HilbertStateSpace.unitState e)) +
      Complex.I • ((b_t : ℂ) • diracRadon t +
        (b_e : ℂ) • diracRadon (HilbertStateSpace.unitState e)) := by
    dsimp only [μ]; rw [smul_add, smul_smul, smul_smul, add_smul]; abel
  rw [hμ_eq, map_add, map_smul, hre, him, realPart_add_I_smul_imaginaryPart]

/-- **Lemma `\label{lemDL11}` (part 1, general charge)** (lines 4502–4506). -/
theorem lemDL11_general (μ : RadonCharge (HilbertStateSpace e)) :
    ∃ (s t : HilbertStateSpace e) (c_s c_t c_e : ℂ) (ν : RadonCharge (HilbertStateSpace e)),
      ν ∈ hilbertPolar e ∧
      μ = c_s • diracRadon s + c_t • diracRadon t +
        c_e • diracRadon (HilbertStateSpace.unitState e) + ν := by
  let w := stateSpaceRepDual e μ
  obtain ⟨s, a_s, a_e, hre⟩ := exists_two_dirac_of_hermitian (e := e)
    (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace w))
  obtain ⟨t, b_t, b_e, him⟩ := exists_two_dirac_of_hermitian (e := e)
    (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace w))
  let c_s : ℂ := a_s
  let c_t : ℂ := Complex.I * b_t
  let c_e : ℂ := (a_e : ℂ) + Complex.I * (b_e : ℂ)
  let μ₀ := c_s • diracRadon s + c_t • diracRadon t +
    c_e • diracRadon (HilbertStateSpace.unitState e)
  have hμ₀ : stateSpaceRepDual e μ₀ = w := by
    have hsplit : μ₀ = ((a_s : ℂ) • diracRadon s +
        (a_e : ℂ) • diracRadon (HilbertStateSpace.unitState e)) +
        Complex.I • ((b_t : ℂ) • diracRadon t +
          (b_e : ℂ) • diracRadon (HilbertStateSpace.unitState e)) := by
      dsimp only [μ₀, c_s, c_t, c_e]; rw [smul_add, smul_smul, smul_smul, add_smul]; abel
    rw [hsplit, map_add, map_smul, hre, him, realPart_add_I_smul_imaginaryPart]
  refine ⟨s, t, c_s, c_t, c_e, μ - μ₀, ?_, by dsimp only [μ₀]; abel⟩
  rw [← stateSpaceRepDual_eq_zero_iff, map_sub, hμ₀, sub_self]

/-- **Lemma `\label{lemDL11}` (part 2, Hermitian charge)** (lines 4507–4509). -/
theorem lemDL11_hermitian {μ : RadonCharge (HilbertStateSpace e)} (hμ : radonStar μ = μ) :
    ∃ (s : HilbertStateSpace e) (c_s c_e : ℝ) (ν : RadonCharge (HilbertStateSpace e)),
      ν ∈ hilbertPolar e ∧ radonStar ν = ν ∧
      μ = (c_s : ℂ) • diracRadon s +
        (c_e : ℂ) • diracRadon (HilbertStateSpace.unitState e) + ν := by
  have hw : star (stateSpaceRepDual e μ) = stateSpaceRepDual e μ := by
    rw [← stateSpaceRepDual_radonStar, hμ]
  obtain ⟨s, c_s, c_e, hrep⟩ := exists_two_dirac_of_hermitian (e := e) hw
  let μ₀ := (c_s : ℂ) • diracRadon s + (c_e : ℂ) • diracRadon (HilbertStateSpace.unitState e)
  have hμ₀_star : radonStar μ₀ = μ₀ := by
    dsimp only [μ₀]
    rw [map_add, radonStar_smul, radonStar_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, radonStar_diracRadon, radonStar_diracRadon]
  refine ⟨s, c_s, c_e, μ - μ₀, ?_, ?_, by dsimp only [μ₀]; abel⟩
  · rw [← stateSpaceRepDual_eq_zero_iff, map_sub, hrep, sub_self]
  · rw [map_sub, hμ, hμ₀_star]

/-- **Lemma `\label{lemDL11}` (part 3, probability measure)** (lines 4509–4511). -/
theorem lemDL11_prob {μ : RadonCharge (HilbertStateSpace e)}
    (hμ : μ ∈ probRadonCharges (HilbertStateSpace e)) :
    ∃ (s : HilbertStateSpace e) (ν : RadonCharge (HilbertStateSpace e)),
      ν ∈ hilbertPolar e ∧ radonStar ν = ν ∧ μ = diracRadon s + ν := by
  let s : HilbertStateSpace e :=
    ⟨stateSpaceRepDual e μ, stateSpaceRepDual_mem_pairedStateSpace_of_mem_probRadonCharges hμ⟩
  refine ⟨s, μ - diracRadon s, ?_, ?_, by abel⟩
  · rw [← stateSpaceRepDual_eq_zero_iff, map_sub, stateSpaceRepDual_diracRadon, sub_self]
  · rw [map_sub, hμ.1.1, radonStar_diracRadon]

/-- **Lemma `\label{lemDL11}`** (combined statement, lines 4501–4512). -/
theorem lemDL11 :
    (∀ μ : RadonCharge (HilbertStateSpace e),
      ∃ (s t : HilbertStateSpace e) (c_s c_t c_e : ℂ) (ν : RadonCharge (HilbertStateSpace e)),
        ν ∈ hilbertPolar e ∧
        μ = c_s • diracRadon s + c_t • diracRadon t +
          c_e • diracRadon (HilbertStateSpace.unitState e) + ν) ∧
    (∀ μ : RadonCharge (HilbertStateSpace e), radonStar μ = μ →
      ∃ (s : HilbertStateSpace e) (c_s c_e : ℝ) (ν : RadonCharge (HilbertStateSpace e)),
        ν ∈ hilbertPolar e ∧ radonStar ν = ν ∧
        μ = (c_s : ℂ) • diracRadon s +
          (c_e : ℂ) • diracRadon (HilbertStateSpace.unitState e) + ν) ∧
    (∀ μ ∈ probRadonCharges (HilbertStateSpace e),
      ∃ (s : HilbertStateSpace e) (ν : RadonCharge (HilbertStateSpace e)),
        ν ∈ hilbertPolar e ∧ radonStar ν = ν ∧ μ = diracRadon s + ν) :=
  ⟨lemDL11_general, fun _ ↦ lemDL11_hermitian, fun _ ↦ lemDL11_prob⟩

theorem isUnitalMeasure_iff {μ : Measure (HilbertStateSpace e)} :
    IsUnitalMeasure e μ ↔
      IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ ζ : H, ∫ t : HilbertStateSpace e, stateSpaceRep e ζ t ∂μ = ⟪e, ζ⟫_ℂ := Iff.rfl

@[simp] theorem mem_unitalRadonCharges_iff {μ : RadonCharge (HilbertStateSpace e)} :
    μ ∈ unitalRadonCharges e ↔
      μ ∈ probRadonCharges (HilbertStateSpace e) ∧ stateSpaceRepDual e μ = toConj e := Iff.rfl

/-- Bridge between `IsUnitalMeasure e μ` on `Measure X` and `unitalRadonCharges e` in `ℳ(X)`. -/
theorem measureToRadon_mem_unitalRadonCharges_iff (μ : Measure (HilbertStateSpace e))
    [IsProbabilityMeasure μ] [μ.Regular] :
    measureToRadon μ ∈ unitalRadonCharges e ↔ IsUnitalMeasure e μ := by
  rw [mem_unitalRadonCharges_iff, isUnitalMeasure_iff]
  refine ⟨fun ⟨_, hdual⟩ ↦ ⟨‹_›, ‹_›, fun ζ ↦ ?_⟩,
    fun ⟨_, _, hint⟩ ↦ ⟨measureToRadon_mem_probRadonCharges μ, ?_⟩⟩
  · rw [← toDualRadonEquiv_measureToRadon_apply, ← hilbertPairing_stateSpaceRepDual, hdual,
      hilbertPairing_apply, ofConj_toConj]
  · refine sub_eq_zero.mp (isDualPair_hilbertPairing.2 _ fun ζ ↦ ?_)
    rw [map_sub, hilbertPairing_stateSpaceRepDual, toDualRadonEquiv_measureToRadon_apply,
      hint ζ, hilbertPairing_apply, ofConj_toConj, sub_self]

/-- `δ_e` is a unital measure on `X` (line 4548). -/
theorem isUnitalMeasure_dirac_unitState :
    IsUnitalMeasure e (Measure.dirac (HilbertStateSpace.unitState e)) :=
  ⟨inferInstance, regular_dirac _, fun ζ ↦ by simp [integral_dirac]⟩

theorem diracRadon_unitState_mem_unitalRadonCharges :
    diracRadon (HilbertStateSpace.unitState e) ∈ unitalRadonCharges e :=
  ⟨diracRadon_mem_probRadonCharges _, by simp⟩

private theorem finset_sum_dirac_props {ι : Type*} (F : Finset ι) (w : ι → ℝ≥0)
    (t : ι → HilbertStateSpace e) :
    IsFiniteMeasure (∑ i ∈ F, (w i : ℝ≥0∞) • Measure.dirac (t i)) ∧
    (∑ i ∈ F, (w i : ℝ≥0∞) • Measure.dirac (t i)).Regular ∧
    (∑ i ∈ F, (w i : ℝ≥0∞) • Measure.dirac (t i)) Set.univ = ∑ i ∈ F, (w i : ℝ≥0∞) ∧
    ∀ f : C(HilbertStateSpace e, ℂ),
      ∫ x, f x ∂(∑ i ∈ F, (w i : ℝ≥0∞) • Measure.dirac (t i)) =
        ∑ i ∈ F, ((w i : ℝ) : ℂ) * f (t i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨inferInstance, inferInstance, by simp, fun _ ↦ by simp⟩
  | insert a s ha ih =>
    rcases ih with ⟨hfin₂, hreg₂, huniv₂, hint₂⟩
    let μ₁ : Measure (HilbertStateSpace e) := (w a : ℝ≥0∞) • Measure.dirac (t a)
    let μ₂ : Measure (HilbertStateSpace e) := ∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (t i)
    have hfin₁ : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
    have hreg₁ : μ₁.Regular :=
      have _ : (Measure.dirac (t a)).Regular := regular_dirac (t a)
      Measure.Regular.smul ENNReal.coe_ne_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfin : IsFiniteMeasure (μ₁ + μ₂) := inferInstance
    have hreg : (μ₁ + μ₂).Regular :=
      @Measure.Regular.mk _ _ _ _ inferInstance inferInstance
        (Measure.InnerRegularWRT.add (fun _ _ hK₁ hK₂ ↦ hK₁.union hK₂)
          hreg₁.innerRegular hreg₂.innerRegular)
    refine ⟨hfin, hreg, ?_, fun f ↦ ?_⟩
    · change (μ₁ + μ₂) Set.univ = _
      rw [add_apply, huniv₂]
      simp [μ₁, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    · change ∫ x, f x ∂(μ₁ + μ₂) = _
      rw [Finset.sum_insert ha, integral_add_measure
        (f.continuous.integrable_of_compactSpace) (f.continuous.integrable_of_compactSpace),
        hint₂ f]
      congr 1
      rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, RCLike.real_smul_eq_coe_mul]
      rfl

/-- Regularity of finite linear combinations of Dirac measures. -/
theorem regular_finset_sum_dirac {ι : Type*} (F : Finset ι) (w : ι → ℝ≥0)
    (t : ι → HilbertStateSpace e) :
    (∑ i ∈ F, (w i : ℝ≥0∞) • Measure.dirac (t i)).Regular :=
  (finset_sum_dirac_props F w t).2.1

/-- Atomic probability measure characterization of unitality: for `c_t ≥ 0` with `∑ c_t = 1`,
`μ = ∑_{t ∈ S} c_t δ_t` is unital iff `∑_{t ∈ S} c_t t₀ = 0` in `H_h^e` (lines 4548–4552). -/
theorem isUnitalMeasure_sum_dirac_iff {ι : Type*} (F : Finset ι) (c : ι → ℝ)
    (hc_nn : ∀ i ∈ F, 0 ≤ c i) (hc_sum : ∑ i ∈ F, c i = 1) (t : ι → HilbertStateSpace e) :
    IsUnitalMeasure e (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)) ↔
      ∑ i ∈ F, c i • (t i).perpPart = 0 := by
  let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (c i)
  have hw_eq : (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)) =
      ∑ i ∈ F, (w i : ℝ≥0∞) • Measure.dirac (t i) := Finset.sum_congr rfl fun _ _ ↦ rfl
  rcases finset_sum_dirac_props F w t with ⟨_, hreg', huniv', hint'⟩
  have hprob : IsProbabilityMeasure (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)) := by
    refine ⟨?_⟩; rw [hw_eq, huniv']
    have hsum_w : ∑ i ∈ F, (w i : ℝ≥0∞) = ∑ i ∈ F, ENNReal.ofReal (c i) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_w, ← ENNReal.ofReal_sum_of_nonneg hc_nn, hc_sum, ENNReal.ofReal_one]
  have hreg : (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)).Regular := hw_eq ▸ hreg'
  have hint : ∀ ζ : H, ∫ x, stateSpaceRep e ζ x ∂(∑ i ∈ F, ENNReal.ofReal (c i) •
        Measure.dirac (t i)) =
      ⟪∑ i ∈ F, c i • (t i).perpPart, ζ⟫_ℂ + ⟪e, ζ⟫_ℂ := fun ζ ↦ by
    rw [hw_eq, hint' (stateSpaceRep e ζ)]
    have hcoe : ∑ i ∈ F, ((w i : ℝ) : ℂ) * stateSpaceRep e ζ (t i) =
        ∑ i ∈ F, (c i : ℂ) * stateSpaceRep e ζ (t i) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [w, Real.coe_toNNReal (c i) (hc_nn i hi)]
    rw [hcoe]
    have hsplit_sum : ∑ i ∈ F, (c i : ℂ) * stateSpaceRep e ζ (t i) =
        (∑ i ∈ F, ⟪c i • (t i).perpPart, ζ⟫_ℂ) + (∑ i ∈ F, (c i : ℂ)) * ⟪e, ζ⟫_ℂ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stateSpaceRep_apply, hilbertPairing_apply, (t i).ofConj_eq_perpPart_add_unit,
        inner_add_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
      ring
    rw [hsplit_sum, ← sum_inner, ← Complex.ofReal_sum, hc_sum, Complex.ofReal_one, one_mul]
  rw [isUnitalMeasure_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_,
    fun h0 ↦ ⟨hprob, hreg, fun ζ ↦ by rw [hint ζ, h0, inner_zero_left, zero_add]⟩⟩
  have hζ := h (∑ i ∈ F, c i • (t i).perpPart); rw [hint] at hζ
  exact inner_self_eq_zero.mp (by linear_combination hζ)

/-- **Example `\label{exmpUM32}`** (lines 4554–4560): if `F₀ ⊆ ball(H_h^e)` is a finite subset
whose real convex hull contains `0`, then there exist nonnegative weights `c : F₀ → ℝ` summing to
`1` with `∑_{t₀ ∈ F₀} c(t₀) t₀ = 0` such that `μ = ∑_{t₀ ∈ F₀} c(t₀) δ_{t₀ + e}` is a
finite-support unital measure on `X` concentrated on `S = F₀ + e ⊆ X`. -/
theorem exmpUM32 (F₀ : Finset H) (hF₀ : (F₀ : Set H) ⊆ closedUnitBallHermPerp e)
    (h0 : (0 : H) ∈ convexHull ℝ (F₀ : Set H)) :
    ∃ (c : H → ℝ),
      (∀ t₀ ∈ F₀, 0 ≤ c t₀) ∧
      ∑ t₀ ∈ F₀, c t₀ = 1 ∧
      ∑ t₀ ∈ F₀, c t₀ • t₀ = 0 ∧
      let s : F₀ → HilbertStateSpace e := fun t₀ ↦ HilbertStateSpace.ofPerpPart (hF₀ t₀.2)
      IsUnitalMeasure e (∑ t₀ : F₀, ENNReal.ofReal (c t₀.1) • Measure.dirac (s t₀)) ∧
      (∑ t₀ : F₀, (c t₀.1 : ℂ) • diracRadon (s t₀)) ∈ unitalRadonCharges e := by
  obtain ⟨c, hc_nn, hc_sum, hc_comb⟩ := Finset.mem_convexHull'.mp h0
  refine ⟨c, hc_nn, hc_sum, hc_comb, ?_⟩
  intro s
  have hc_nn' : ∀ t₀ ∈ (Finset.univ : Finset F₀), 0 ≤ c t₀.1 := fun t₀ _ ↦ hc_nn t₀.1 t₀.2
  have hc_sum' : ∑ t₀ : F₀, c t₀.1 = 1 := by rw [Finset.sum_coe_sort F₀ c]; exact hc_sum
  have hc_perp : ∑ t₀ : F₀, c t₀.1 • (s t₀).perpPart = 0 := by
    have h1 : (fun t₀ : F₀ ↦ c t₀.1 • (s t₀).perpPart) = fun t₀ : F₀ ↦ c t₀.1 • t₀.1 := by
      ext t₀; simp [s]
    rw [h1, Finset.sum_coe_sort F₀ fun x ↦ c x • x]; exact hc_comb
  have hunital : IsUnitalMeasure e (∑ t₀ : F₀, ENNReal.ofReal (c t₀.1) • Measure.dirac (s t₀)) :=
    (isUnitalMeasure_sum_dirac_iff Finset.univ (fun t₀ : F₀ ↦ c t₀.1) hc_nn' hc_sum' s).mpr hc_perp
  refine ⟨hunital, ?_⟩
  let μ := ∑ t₀ : F₀, ENNReal.ofReal (c t₀.1) • Measure.dirac (s t₀)
  have _ : IsProbabilityMeasure μ := hunital.1
  have _ : μ.Regular := hunital.2.1
  have hradon_eq : (∑ t₀ : F₀, (c t₀.1 : ℂ) • diracRadon (s t₀)) = measureToRadon μ := by
    refine (toDualRadonEquiv (X := HilbertStateSpace e)).injective ?_; ext f
    rw [toDualRadonEquiv_measureToRadon_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    let w : F₀ → ℝ≥0 := fun t₀ ↦ Real.toNNReal (c t₀.1)
    have hw_eq : μ = ∑ t₀ : F₀, (w t₀ : ℝ≥0∞) • Measure.dirac (s t₀) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hw_eq, (finset_sum_dirac_props Finset.univ w s).2.2.2 f]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    rw [map_smul, smul_apply, toDualRadonEquiv_diracRadon_apply, smul_eq_mul,
      Real.coe_toNNReal (c t₀.1) (hc_nn t₀.1 t₀.2)]
  rw [hradon_eq]; exact (measureToRadon_mem_unitalRadonCharges_iff μ).mpr hunital

/-- Weak* continuity and closed-embedding homeomorphism `X ↪ (ℳ(X), w*)` via `t ↦ δ_t`
(lines 4562–4576). -/
theorem isClosedEmbedding_diracRadon_weakStar :
    Topology.IsClosedEmbedding
      (fun t : HilbertStateSpace e ↦ radonToWeakDual (diracRadon t)) := by
  have hcont : Continuous (fun t : HilbertStateSpace e ↦ radonToWeakDual (diracRadon t)) :=
    WeakDual.continuous_of_continuous_eval fun f ↦ by
      have heq : (fun t : HilbertStateSpace e ↦ radonToWeakDual (diracRadon t) f) = f :=
        funext fun t ↦ toDualRadonEquiv_diracRadon_apply t f
      rw [heq]; exact f.continuous
  refine hcont.isClosedEmbedding fun s t h ↦ ?_
  have h1 := congrArg (stateSpaceRepDual e) (radonToWeakDual.injective h)
  rw [stateSpaceRepDual_diracRadon, stateSpaceRepDual_diracRadon] at h1
  exact HilbertStateSpace.ext h1

/-- If `δ_s - δ_t ∈ H^⊥` for `s, t ∈ X`, then `s = t` (lines 4568–4570, 4598–4599). -/
theorem eq_of_diracRadon_sub_mem_hilbertPolar {s t : HilbertStateSpace e}
    (h : diracRadon s - diracRadon t ∈ hilbertPolar e) : s = t := by
  rw [← stateSpaceRepDual_eq_zero_iff, map_sub, stateSpaceRepDual_diracRadon,
    stateSpaceRepDual_diracRadon, sub_eq_zero] at h
  exact HilbertStateSpace.ext h

@[simp] theorem mem_measuredStateSpace_iff {μ : RadonCharge (HilbertStateSpace e)} :
    μ ∈ measuredStateSpace e ↔
      stateSpaceRepDual e μ ∈ pairedStateSpace hilbertPairing e (hilbertCone e) := Iff.rfl

theorem mem_measuredStateSpace_iff_exists_state {μ : RadonCharge (HilbertStateSpace e)} :
    μ ∈ measuredStateSpace e ↔
      ∃ s : HilbertStateSpace e, stateSpaceRepDual e μ = s.toConjHilbert :=
  ⟨fun h ↦ ⟨⟨stateSpaceRepDual e μ, h⟩, rfl⟩,
   fun ⟨s, hs⟩ ↦ by rw [mem_measuredStateSpace_iff, hs]; exact s.mem_pairedStateSpace⟩

theorem diracRadon_mem_measuredStateSpace (t : HilbertStateSpace e) :
    diracRadon t ∈ measuredStateSpace e := by
  rw [mem_measuredStateSpace_iff, stateSpaceRepDual_diracRadon]; exact t.mem_pairedStateSpace

/-- Weak*-closedness of `\widetilde{S}(c)` in `(ℳ(X), w*)` (line 4577). -/
theorem isClosed_measuredStateSpace_weakStar :
    IsClosed (radonToWeakDual '' measuredStateSpace e) := by
  have hnonneg_closed : IsClosed {z : ℂ | 0 ≤ z} := by
    have heq : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z; simp [Complex.nonneg_iff, eq_comm]
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hset : radonToWeakDual '' measuredStateSpace e =
      {φ : WeakDual ℂ C(HilbertStateSpace e, ℂ) | φ 1 = 1} ∩
        ⋂ ζ ∈ hilbertCone e,
          {φ : WeakDual ℂ C(HilbertStateSpace e, ℂ) | 0 ≤ φ (stateSpaceRep e ζ)} := by
    ext φ
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨?_, fun ζ hζ ↦ ?_⟩
      · rw [radonToWeakDual_apply, ← stateSpaceRep_unit (e := e),
          ← hilbertPairing_stateSpaceRepDual]
        exact hμ.1
      · rw [radonToWeakDual_apply, ← hilbertPairing_stateSpaceRepDual]
        exact hμ.2 ζ hζ
    · have hφ : toDualRadonEquiv (radonToWeakDual.symm φ) = WeakDual.toStrongDual φ :=
        congrArg WeakDual.toStrongDual (radonToWeakDual.apply_symm_apply φ)
      refine ⟨radonToWeakDual.symm φ, ⟨?_, fun ζ hζ ↦ ?_⟩, radonToWeakDual.apply_symm_apply φ⟩
      · rw [hilbertPairing_stateSpaceRepDual, stateSpaceRep_unit, hφ]; exact h1
      · rw [hilbertPairing_stateSpaceRepDual, hφ]; exact h2 ζ hζ
  rw [hset]
  exact (isClosed_eq (WeakDual.eval_continuous 1) continuous_const).inter
    (isClosed_biInter fun ζ _ ↦ hnonneg_closed.preimage
      (WeakDual.eval_continuous (stateSpaceRep e ζ)))

/-- Convexity of `\widetilde{S}(c)` (line 4585). -/
theorem convex_measuredStateSpace : Convex ℝ (measuredStateSpace e) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  rw [mem_measuredStateSpace_iff, mem_pairedStateSpace_iff] at h₁ h₂ ⊢
  have hmap : stateSpaceRepDual e (a • μ₁ + b • μ₂) =
      (a : ℂ) • stateSpaceRepDual e μ₁ + (b : ℂ) • stateSpaceRepDual e μ₂ := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]
  rw [hmap]
  refine ⟨?_, fun ζ hζ ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, h₁.1, h₂.1, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.nonneg_iff]
    have hp₁ := Complex.nonneg_iff.mp (h₁.2 ζ hζ)
    have hp₂ := Complex.nonneg_iff.mp (h₂.2 ζ hζ)
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul,
      ← hp₁.2, ← hp₂.2, mul_zero, add_zero, and_true]
    exact add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1)

/-- Self-adjointness `\widetilde{X}^* = \widetilde{X}` of `\widetilde{S}(c)` (lines 4582–4584). -/
theorem radonStar_mem_measuredStateSpace_iff {μ : RadonCharge (HilbertStateSpace e)} :
    radonStar μ ∈ measuredStateSpace e ↔ μ ∈ measuredStateSpace e := by
  simp only [mem_measuredStateSpace_iff_exists_state, stateSpaceRepDual_radonStar]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [← star_star (stateSpaceRepDual e μ), hs, s.star_toConjHilbert]⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, by rw [hs, s.star_toConjHilbert]⟩⟩

theorem image_radonStar_measuredStateSpace :
    radonStar '' measuredStateSpace e = measuredStateSpace e := by
  ext μ; simp only [Set.mem_image]
  exact ⟨fun ⟨ν, hν, heq⟩ ↦ heq ▸ radonStar_mem_measuredStateSpace_iff.mpr hν,
    fun hμ ↦ ⟨radonStar μ, radonStar_mem_measuredStateSpace_iff.mpr hμ, radonStar_radonStar μ⟩⟩

/-- Disjointness `\widetilde{X} ∩ H^⊥ = ∅` (lines 4584–4586). -/
theorem disjoint_measuredStateSpace_hilbertPolar :
    Disjoint (measuredStateSpace e) (hilbertPolar e : Set (RadonCharge (HilbertStateSpace e))) := by
  rw [Set.disjoint_left]; intro μ hX hpol
  have h1 : hilbertPairing e (stateSpaceRepDual e μ) = 1 := hX.1
  rw [stateSpaceRepDual_eq_zero_iff.mpr hpol, map_zero] at h1; exact zero_ne_one h1

/-- **Corollary `\label{corDL1}`** (lines 4588–4610):
1. `\widetilde{S}(c) = ⨆ s ∈ S(c), (δ_s + H^⊥)` as a pairwise disjoint union of cosets.
2. `𝒫(X) = \widetilde{X} ∩ ℳ(X)_+`. -/
theorem corDL1 :
    measuredStateSpace e =
      (⋃ s : HilbertStateSpace e,
        (fun ν ↦ diracRadon s + ν) '' (hilbertPolar e : Set _)) ∧
    Pairwise (fun s t : HilbertStateSpace e ↦
      Disjoint ((fun ν ↦ diracRadon s + ν) '' (hilbertPolar e : Set _))
        ((fun ν ↦ diracRadon t + ν) '' (hilbertPolar e : Set _))) ∧
    probRadonCharges (HilbertStateSpace e) =
      measuredStateSpace e ∩ positiveRadonCharges (HilbertStateSpace e) := by
  refine ⟨?_, ?_, ?_⟩
  · ext μ
    simp only [mem_measuredStateSpace_iff_exists_state, Set.mem_iUnion, Set.mem_image,
      SetLike.mem_coe]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, μ - diracRadon s, ?_, by abel⟩, fun ⟨s, ν, hν, hμ⟩ ↦ ⟨s, ?_⟩⟩
    · rw [← stateSpaceRepDual_eq_zero_iff, map_sub, hs, stateSpaceRepDual_diracRadon, sub_self]
    · rw [← hμ, map_add, stateSpaceRepDual_diracRadon,
        stateSpaceRepDual_eq_zero_iff.mpr hν, add_zero]
  · intro s t hne
    rw [Set.disjoint_left]
    rintro _ ⟨ν₁, hν₁, rfl⟩ ⟨ν₂, hν₂, h_eq⟩
    dsimp only at h_eq
    apply hne
    refine eq_of_diracRadon_sub_mem_hilbertPolar ?_
    have hdiff : diracRadon s - diracRadon t = ν₂ - ν₁ := by
      calc diracRadon s - diracRadon t = (diracRadon s + ν₁) - (diracRadon t + ν₂) + (ν₂ - ν₁) := by
            abel
        _ = ν₂ - ν₁ := by rw [← h_eq, sub_self, zero_add]
    rw [hdiff]; exact (hilbertPolar e).sub_mem hν₂ hν₁
  · ext μ
    simp only [mem_probRadonCharges_iff, Set.mem_inter_iff]
    refine ⟨fun hμ ↦ ⟨stateSpaceRepDual_mem_pairedStateSpace_of_mem_probRadonCharges hμ, hμ.1⟩,
      fun ⟨hX, hpos⟩ ↦ ⟨hpos, ?_⟩⟩
    obtain ⟨s, hs⟩ := mem_measuredStateSpace_iff_exists_state.mp hX
    have hν : μ - diracRadon s ∈ hilbertPolar e := by
      rw [← stateSpaceRepDual_eq_zero_iff, map_sub, hs, stateSpaceRepDual_diracRadon, sub_self]
    have h0 : toDualRadonEquiv (μ - diracRadon s) 1 = 0 := by
      rw [← stateSpaceRep_unit (e := e)]; exact hν e
    rw [map_sub, sub_apply, toDualRadonEquiv_diracRadon_apply, ContinuousMap.one_apply,
      sub_eq_zero] at h0
    exact h0

/-- Real and imaginary parts of `μ ∈ \widetilde{X}` (lines 4612–4619):
`Re μ ∈ \widetilde{X}` and `Im μ ∈ H^⊥` (hence `Im μ ∉ \widetilde{X}`). -/
theorem radonRe_mem_measuredStateSpace_and_radonIm_mem_hilbertPolar
    {μ : RadonCharge (HilbertStateSpace e)} (hμ : μ ∈ measuredStateSpace e) :
    radonRe μ ∈ measuredStateSpace e ∧ radonIm μ ∈ hilbertPolar e ∧
      radonIm μ ∉ measuredStateSpace e := by
  obtain ⟨s, hs⟩ := mem_measuredStateSpace_iff_exists_state.mp hμ
  have hν : μ - diracRadon s ∈ hilbertPolar e := by
    rw [← stateSpaceRepDual_eq_zero_iff, map_sub, hs, stateSpaceRepDual_diracRadon, sub_self]
  let ν := μ - diracRadon s
  have hμ_eq : μ = diracRadon s + ν := by dsimp [ν]; abel
  have hν_star : radonStar ν ∈ hilbertPolar e := radonStar_mem_hilbertPolar_iff.mpr hν
  have hRe_pol : radonRe ν ∈ hilbertPolar e := by
    rw [radonRe_def, ← Complex.coe_smul]
    exact (hilbertPolar e).smul_mem _ ((hilbertPolar e).add_mem hν hν_star)
  have hIm_pol : radonIm ν ∈ hilbertPolar e := by
    rw [radonIm_def, ← Complex.coe_smul]
    exact (hilbertPolar e).smul_mem _
      ((hilbertPolar e).smul_mem _ ((hilbertPolar e).sub_mem hν hν_star))
  have hRe_eq : radonRe μ = diracRadon s + radonRe ν := by
    rw [hμ_eq, radonRe_def, radonRe_def, map_add, radonStar_diracRadon]
    rw [show diracRadon s + ν + (diracRadon s + radonStar ν) =
        (2 : ℝ) • diracRadon s + (ν + radonStar ν) by rw [two_smul]; abel,
      smul_add, smul_smul]
    norm_num
  have hIm_eq : radonIm μ = radonIm ν := by
    rw [hμ_eq, radonIm_def, radonIm_def, map_add, radonStar_diracRadon]
    congr 2; abel
  refine ⟨?_, hIm_eq ▸ hIm_pol, fun hmem ↦
    Set.disjoint_left.mp disjoint_measuredStateSpace_hilbertPolar hmem (hIm_eq ▸ hIm_pol)⟩
  rw [hRe_eq, mem_measuredStateSpace_iff_exists_state]
  exact ⟨s, by rw [map_add, stateSpaceRepDual_diracRadon,
    stateSpaceRepDual_eq_zero_iff.mpr hRe_pol, add_zero]⟩

end DecompositionAndMeasuredStateSpace

end

end Papers.arxiv_1811_01170

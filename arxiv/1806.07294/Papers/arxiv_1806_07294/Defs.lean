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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import Mathlib.Analysis.Convex.Intrinsic

import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Definitions for Variance-Reduced Three-Operator Splitting (VR-TOS)

Definitions and structural lemmas for Pedregosa–Fatras–Casotto variance-reduced three-operator
splitting on `EuclideanSpace ℝ ι`: scaled proximal operators, smooth finite-sum and primal/dual
objectives, Lagrangian, generalized TOS, regularity/qualification, block projections and
reweighting, and smooth/extended-real block separability.

## Main declarations

* `scaledProx`, `scaledProx_def`, `scaledProx_one`, `scaledProx_one_eq_proximalMap`,
  `scaledProx_one_smul_eq_proximalMap`, `eq_scaledProx_iff_mem_subdifferential`,
  `smul_toEuclideanLin_sub_scaledProx_mem_subdifferential`, `apply_scaledProx_ne_top`,
  `apply_scaledProx_ne_bot`, `smoothObj`, `smoothObj_def`, `smoothGrad`, `smoothGrad_def`,
  `smoothComp`, `smoothComp_def`, `smoothCompGrad`, `smoothCompGrad_def`,
  `avg_smoothComp_eq_smoothObj`, `convexOn_smoothComp`, `convexOn_smoothObj`,
  `strongConvexOn_smoothComp`, `strongConvexOn_smoothObj`, `hasLipschitzGrad_smoothComp`,
  `hasLipschitzGrad_smoothObj`, `primalObj`, `primalObj_def`, `primalSolSet`, `primalSolSet_def`,
  `mem_primalSolSet_iff`, `IsProperConvexLSC`, `isProperConvexLSC_def`, `isProperConvexLSC_iff`,
  `dualObj`, `dualObj_def`, `dualSolSet`, `dualSolSet_def`, `mem_dualSolSet_iff`,
  `splittingLagrangian`, `splittingLagrangian_def`, `convexOn_splittingLagrangian_left`,
  `convexOn_neg_splittingLagrangian_right`, `IsProperConvexLSC.fenchelConjugate`,
  `HasRelintQualification`, `hasRelintQualification_def`, `hasRelintQualification_iff`, `tosMap`,
  `tosMap_def`, `tosMap_one`, `tosResidual`, `tosResidual_def`, `tosResidual_eq_zero_iff`,
  `blockProj`, `blockProj_def`, `blockProj_apply`, `blockProj_toEuclideanLin_apply`,
  `isSymm_blockProj`, `isHermitian_blockProj`, `posSemidef_blockProj`, `blockProj_empty`,
  `blockProj_univ`, `blockProj_mul_eq_inter`, `blockProj_mul_self`, `sum_blockProj_singleton`,
  `norm_blockProj_toEuclideanLin_sq`, `extendedSupport`, `extendedSupport_def`,
  `mem_extendedSupport_iff`, `IsBlockSupportCover`, `isBlockSupportCover_def`,
  `isBlockSupportCover_iff`, `isBlockSupportCover_extendedSupport`, `isBlockSupportCover_univ`,
  `blockInvFreq`, `blockInvFreq_def`, `blockInvFreq_univ`, `one_le_blockInvFreq`,
  `blockInvFreq_pos`, `reweightMatrix`, `reweightMatrix_def`, `reweightMatrix_univ`,
  `posDef_reweightMatrix`, `reweightMatrix_inv`, `posDef_reweightMatrix_inv`,
  `avg_blockProj_eq_reweightMatrix_inv`, `maxReweight`, `maxReweight_def`, `maxReweight_univ`,
  `blockInvFreq_le_maxReweight`, `one_le_maxReweight`, `IsBlockSeparableSmooth`,
  `isBlockSeparableSmooth_def`, `isBlockSeparableSmooth_iff`, `auxSmoothComp`, `auxSmoothComp_def`,
  `auxSmoothCompGrad`, `auxSmoothCompGrad_def`, `hasFDerivAt_of_isBlockSeparableSmooth`,
  `avg_auxSmoothComp_eq_smoothObj`, `hasFDerivAt_auxSmoothComp`, `hasLipschitzGrad_auxSmoothComp`,
  `IsBlockSeparableEReal`, `isBlockSeparableEReal_def`, `isBlockSeparableEReal_iff`,
  `isProperConvexLSC_of_isBlockSeparableEReal`, `blockProj_scaledProx_reweightMatrix_eq`.

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`):
Appendix A (`scaledProx`), Section 1 (`smoothObj`, `primalObj`),
Eq. (4) and Section 4 (`dualObj`, `splittingLagrangian`,
`IsProperConvexLSC`, `HasRelintQualification`), Section 4 (`tosMap`, `tosResidual`),
and Section 2.1 / Appendix C (`blockProj`, `extendedSupport`, `reweightMatrix`,
`auxSmoothComp`, `IsBlockSeparableSmooth`, `IsBlockSeparableEReal`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Section 1: Scaled Proximal Operator -/
section ScaledProx
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (γ : ℝ)
  (φ : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι)

/-- Scaled proximal operator `prox^H_{γ φ}(x) = argmin_z { φ z + (2 γ)⁻¹ ‖x - z‖_H ^ 2 }`. -/
def scaledProx : EuclideanSpace ℝ ι := TauCeti.variableMetricProx (γ⁻¹ • H) φ x
/-- Defining formula for `scaledProx`. -/
theorem scaledProx_def : scaledProx H γ φ x = TauCeti.variableMetricProx (γ⁻¹ • H) φ x := rfl
/-- At `H = 1` and `γ = 1`, `scaledProx` reduces to `TauCeti.variableMetricProx 1`. -/
@[simp, grind =] theorem scaledProx_one :
    scaledProx (1 : Matrix ι ι ℝ) 1 φ x = TauCeti.variableMetricProx 1 φ x := by
  simp [scaledProx_def]
/-- At `H = 1` and `γ = 1`, `scaledProx` coincides with `TauCeti.proximalMap φ 1`. -/
theorem scaledProx_one_eq_proximalMap {φ : EuclideanSpace ℝ ι → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) (x : EuclideanSpace ℝ ι) :
    scaledProx (1 : Matrix ι ι ℝ) 1 φ x = TauCeti.proximalMap φ 1 x := by
  rw [scaledProx_one]; exact TauCeti.variableMetricProx_one_eq_proximalMap hφ hconv x
/-- Subdifferential characterization of `scaledProx` for `H.PosDef` and `γ > 0`. -/
theorem eq_scaledProx_iff_mem_subdifferential {H : Matrix ι ι ℝ} (hH : H.PosDef) {γ : ℝ}
    (hγ : 0 < γ) {φ : EuclideanSpace ℝ ι → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x z : EuclideanSpace ℝ ι} : z = scaledProx H γ φ x ↔ γ⁻¹ • H.toEuclideanLin (x - z) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ z := by
  rw [scaledProx_def, TauCeti.eq_variableMetricProx_iff_mem_subdifferential
    (hH.smul (inv_pos.2 hγ)) hφ hconv hlsc, map_smul, LinearMap.smul_apply]
/-- Subdifferential inclusion `γ⁻¹ • H (x - scaledProx H γ φ x) ∈ ∂φ(scaledProx H γ φ x)`. -/
theorem smul_toEuclideanLin_sub_scaledProx_mem_subdifferential {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {γ : ℝ} (hγ : 0 < γ) {φ : EuclideanSpace ℝ ι → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (x : EuclideanSpace ℝ ι) : γ⁻¹ • H.toEuclideanLin (x - scaledProx H γ φ x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ (scaledProx H γ φ x) :=
  (eq_scaledProx_iff_mem_subdifferential hH hγ hφ hconv hlsc).mp rfl
/-- At `H = 1` and `γ > 0`, `scaledProx 1 γ φ x` equals `TauCeti.proximalMap φ ⟨γ, hγ.le⟩ x`. -/
theorem scaledProx_one_smul_eq_proximalMap {γ : ℝ} (hγ : 0 < γ) {φ : EuclideanSpace ℝ ι → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (x : EuclideanSpace ℝ ι) :
    scaledProx (1 : Matrix ι ι ℝ) γ φ x = TauCeti.proximalMap φ ⟨γ, hγ.le⟩ x := by
  symm; rw [eq_scaledProx_iff_mem_subdifferential Matrix.PosDef.one hγ hφ hconv hlsc,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  exact TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hγ x
/-- Finiteness `φ (scaledProx H γ φ x) ≠ ⊤` for `H.PosDef`, `γ > 0`, proper convex l.s.c. `φ`. -/
theorem apply_scaledProx_ne_top {H : Matrix ι ι ℝ} (hH : H.PosDef) {γ : ℝ} (hγ : 0 < γ)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (x : EuclideanSpace ℝ ι) : φ (scaledProx H γ φ x) ≠ ⊤ :=
  TauCeti.apply_variableMetricProx_ne_top (hH.smul (inv_pos.2 hγ)) hφ hconv hlsc x
/-- Properness prevents `φ (scaledProx H γ φ x) = ⊥`. -/
theorem apply_scaledProx_ne_bot {φ : EuclideanSpace ℝ ι → EReal} (hφ : TauCeti.IsProper φ) :
    φ (scaledProx H γ φ x) ≠ ⊥ := TauCeti.apply_variableMetricProx_ne_bot (γ⁻¹ • H) hφ x

end ScaledProx

/-! ### Section 2: Problem (OPT), Primal/Dual/Lagrangian, and Generalized TOS -/

section SmoothAndProblem
variable {ι : Type*} {n : ℕ} (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
  (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ)
  (g h : EuclideanSpace ℝ ι → EReal)

/-- Smooth finite-sum objective `f(x) = n⁻¹ ∑ i, ψ i x + ω x`. -/
def smoothObj (x : EuclideanSpace ℝ ι) : ℝ := TauCeti.finiteSumObj ψ x + ω x
/-- Defining formula for `smoothObj`. -/
theorem smoothObj_def (x : EuclideanSpace ℝ ι) :
    smoothObj ψ ω x = TauCeti.finiteSumObj ψ x + ω x := rfl
/-- Gradient `∇f(x) = n⁻¹ ∑ i, dψ i x + dω x` of `smoothObj`. -/
def smoothGrad (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := TauCeti.finiteSumGrad dψ x + dω x
/-- Defining formula for `smoothGrad`. -/
theorem smoothGrad_def (x : EuclideanSpace ℝ ι) :
    smoothGrad dψ dω x = TauCeti.finiteSumGrad dψ x + dω x := rfl
/-- Individual smooth component `f_i(x) = ψ i x + ω x`. -/
def smoothComp (i : Fin n) (x : EuclideanSpace ℝ ι) : ℝ := ψ i x + ω x
/-- Defining formula for `smoothComp`. -/
theorem smoothComp_def (i : Fin n) (x : EuclideanSpace ℝ ι) :
    smoothComp ψ ω i x = ψ i x + ω x := rfl
/-- Individual component gradient `∇f_i(x) = dψ i x + dω x`. -/
def smoothCompGrad (i : Fin n) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := dψ i x + dω x
/-- Defining formula for `smoothCompGrad`. -/
theorem smoothCompGrad_def (i : Fin n) (x : EuclideanSpace ℝ ι) :
    smoothCompGrad dψ dω i x = dψ i x + dω x := rfl
/-- For `0 < n`, the uniform average of `smoothComp ψ ω i x` equals `smoothObj ψ ω x`. -/
theorem avg_smoothComp_eq_smoothObj (hn : 0 < n) (x : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, smoothComp ψ ω i x = smoothObj ψ ω x := by
  simp only [smoothComp_def, smoothObj_def, TauCeti.finiteSumObj_def, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul]
/-- Sum of globally convex `ψ i` and `ω` is globally convex. -/
theorem convexOn_smoothComp {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    (i : Fin n) (hψ : ConvexOn ℝ univ (ψ i)) (hω : ConvexOn ℝ univ ω) :
    ConvexOn ℝ univ (smoothComp ψ ω i) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  have h1 := hψ.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hω.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smoothComp_def, smul_eq_mul] at h1 h2 ⊢; linarith⟩
/-- Global convexity of `smoothObj ψ ω` when each `ψ i` and `ω` are globally convex. -/
theorem convexOn_smoothObj {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    (hψ : ∀ i : Fin n, ConvexOn ℝ univ (ψ i)) (hω : ConvexOn ℝ univ ω) :
    ConvexOn ℝ univ (smoothObj ψ ω) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (hψ i).2 (mem_univ x) (mem_univ y) ha hb hab
  have hω2 := hω.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs hω2
  have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg n))
  simp only [smoothObj_def, TauCeti.finiteSumObj_def, smul_eq_mul]; linarith⟩
/-- Composite primal objective `P(x) = (f x : EReal) + g x + h x`. -/
def primalObj (x : EuclideanSpace ℝ ι) : EReal := ((f x : EReal) + g x) + h x
/-- Defining formula for `primalObj`. -/
theorem primalObj_def (x : EuclideanSpace ℝ ι) : primalObj f g h x = ((f x : EReal) + g x) + h x :=
  rfl
/-- Set of global minimizers of `primalObj f g h`. -/
def primalSolSet : Set (EuclideanSpace ℝ ι) := {x | IsMinOn (primalObj f g h) Set.univ x}
/-- Defining formula for `primalSolSet`. -/
theorem primalSolSet_def : primalSolSet f g h = {x | IsMinOn (primalObj f g h) Set.univ x} := rfl
/-- Membership characterization for `primalSolSet`. -/
@[simp, grind =] theorem mem_primalSolSet_iff {f : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι → EReal} {x : EuclideanSpace ℝ ι} :
    x ∈ primalSolSet f g h ↔ IsMinOn (primalObj f g h) Set.univ x := Iff.rfl
/-- Standing regularity predicate: proper, convex real epigraph, and lower semicontinuous. -/
def IsProperConvexLSC (φ : EuclideanSpace ℝ ι → EReal) : Prop := TauCeti.IsProper φ ∧
  Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ
/-- Defining formula for `IsProperConvexLSC`. -/
theorem isProperConvexLSC_def (φ : EuclideanSpace ℝ ι → EReal) : IsProperConvexLSC φ =
    (TauCeti.IsProper φ ∧ Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ) := rfl
/-- Equivalence characterization for `IsProperConvexLSC`. -/
@[simp, grind =] theorem isProperConvexLSC_iff {φ : EuclideanSpace ℝ ι → EReal} :
    IsProperConvexLSC φ ↔ TauCeti.IsProper φ ∧
      Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ := Iff.rfl

end SmoothAndProblem

section SmoothStrongAndDual
variable {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ) (g h : EuclideanSpace ℝ ι → EReal)

/-- `(μψ + μω)`-strong convexity of `smoothComp ψ ω i`. -/
theorem strongConvexOn_smoothComp {n : ℕ} {μψ μω : ℝ} {ψ : Fin n → EuclideanSpace ℝ ι → ℝ}
    {ω : EuclideanSpace ℝ ι → ℝ} (i : Fin n) (hψ : StrongConvexOn univ μψ (ψ i))
    (hω : StrongConvexOn univ μω ω) : StrongConvexOn univ (μψ + μω) (smoothComp ψ ω i) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hψ.2 (mem_univ x) (mem_univ y) ha hb hab
    have h2 := hω.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smoothComp_def, smul_eq_mul] at h1 h2 ⊢; linarith⟩
/-- For `0 < n`, `(μψ + μω)`-strong convexity of `smoothObj ψ ω`. -/
theorem strongConvexOn_smoothObj {n : ℕ} (hn : 0 < n) {μψ μω : ℝ}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    (hψ : ∀ i : Fin n, StrongConvexOn univ μψ (ψ i)) (hω : StrongConvexOn univ μω ω) :
    StrongConvexOn univ (μψ + μω) (smoothObj ψ ω) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (hψ i).2 (mem_univ x) (mem_univ y) ha hb hab
  have hω2 := hω.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs hω2
  have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg n))
  have hc : (n : ℝ)⁻¹ * (n * (a * b * (μψ / 2 * ‖x - y‖ ^ 2))) = a * b * (μψ / 2 * ‖x - y‖ ^ 2) :=
    by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul]
  simp only [smoothObj_def, TauCeti.finiteSumObj_def, smul_eq_mul]; linarith⟩
/-- `(Lψ + Lω)`-smoothness of `smoothComp ψ ω i` with gradient `smoothCompGrad dψ dω i`. -/
theorem hasLipschitzGrad_smoothComp {n : ℕ} {Lψ Lω : ℝ} {ψ : Fin n → EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ω : EuclideanSpace ℝ ι → ℝ}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (i : Fin n)
    (hψ : TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) (hω : TauCeti.HasLipschitzGrad Lω ω dω) :
    TauCeti.HasLipschitzGrad (Lψ + Lω) (smoothComp ψ ω i) (smoothCompGrad dψ dω i) :=
  ⟨add_nonneg hψ.nonneg hω.nonneg, fun x ↦ ((hψ.hasFDerivAt x).add (hω.hasFDerivAt x)).congr_fderiv
    (by ext v; simp [smoothCompGrad_def]), fun x y ↦ by
    simp only [smoothCompGrad_def, add_sub_add_comm]; exact (norm_add_le _ _).trans
      ((add_le_add (hψ.lipschitz x y) (hω.lipschitz x y)).trans_eq (add_mul Lψ Lω ‖x - y‖).symm)⟩
/-- For `0 < n`, `(Lψ + Lω)`-smoothness of `smoothObj ψ ω` with gradient `smoothGrad dψ dω`. -/
theorem hasLipschitzGrad_smoothObj {n : ℕ} (hn : 0 < n) {Lψ Lω : ℝ}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ω : EuclideanSpace ℝ ι → ℝ} {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω : TauCeti.HasLipschitzGrad Lω ω dω) :
    TauCeti.HasLipschitzGrad (Lψ + Lω) (smoothObj ψ ω) (smoothGrad dψ dω) := by
  have hsum := TauCeti.hasLipschitzGrad_finiteSumObj hn hψ
  refine ⟨add_nonneg hsum.nonneg hω.nonneg, fun x ↦ ((hsum.hasFDerivAt x).add
    (hω.hasFDerivAt x)).congr_fderiv (by ext v; simp [smoothGrad_def]), fun x y ↦ ?_⟩
  simp only [smoothGrad_def, add_sub_add_comm]; exact (norm_add_le _ _).trans
    ((add_le_add (hsum.lipschitz x y) (hω.lipschitz x y)).trans_eq (add_mul Lψ Lω ‖x - y‖).symm)
/-- Fenchel dual objective `D(u) = (f + g)^*(-u) + h^*(u)`. -/
def dualObj (u : EuclideanSpace ℝ ι) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (fun x ↦ (f x : EReal) + g x) (-u) +
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u
/-- Defining formula for `dualObj`. -/
theorem dualObj_def (u : EuclideanSpace ℝ ι) : dualObj f g h u =
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (fun x ↦ (f x : EReal) + g x) (-u) +
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u := rfl
/-- Set of global minimizers of `dualObj f g h`. -/
def dualSolSet : Set (EuclideanSpace ℝ ι) := {u | IsMinOn (dualObj f g h) Set.univ u}
/-- Defining formula for `dualSolSet`. -/
theorem dualSolSet_def : dualSolSet f g h = {u | IsMinOn (dualObj f g h) Set.univ u} := rfl
/-- Membership characterization for `dualSolSet`. -/
@[simp, grind =] theorem mem_dualSolSet_iff {f : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι → EReal} {u : EuclideanSpace ℝ ι} :
    u ∈ dualSolSet f g h ↔ IsMinOn (dualObj f g h) Set.univ u := Iff.rfl
/-- Splitting Lagrangian `L(x, u) = f x + (g x).toReal + ⟪x, u⟫ - (h^* u).toReal`. -/
def splittingLagrangian (x u : EuclideanSpace ℝ ι) : ℝ := f x + (g x).toReal + ⟪x, u⟫_ℝ -
  (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u).toReal
/-- Defining formula for `splittingLagrangian`. -/
theorem splittingLagrangian_def (x u : EuclideanSpace ℝ ι) :
    splittingLagrangian f g h x u = f x + (g x).toReal + ⟪x, u⟫_ℝ -
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u).toReal := rfl
/-- Convexity of `x ↦ splittingLagrangian f g h x u` on `{x | g x ≠ ⊤}`. -/
theorem convexOn_splittingLagrangian_left {f : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι → EReal} (hf : ConvexOn ℝ univ f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2}) (u : EuclideanSpace ℝ ι) :
    ConvexOn ℝ {x | g x ≠ ⊤} (fun x ↦ splittingLagrangian f g h x u) := by
  have hcomp := TauCeti.convexOn_compositeObj hf hg_conv hg.ne_bot
  refine ⟨hcomp.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hc := hcomp.2 hx hy ha hb hab; simp only [TauCeti.compositeObj_def, smul_eq_mul] at hc
  have hconst : (a + b) * (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u).toReal =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u).toReal := by rw [hab, one_mul]
  simp only [splittingLagrangian_def, smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith
/-- Convexity of `u ↦ -splittingLagrangian f g h x u` on `{u | h^* u ≠ ⊤}`. -/
theorem convexOn_neg_splittingLagrangian_right {h : EuclideanSpace ℝ ι → EReal}
    (hh : TauCeti.IsProper h) (x : EuclideanSpace ℝ ι) :
    ConvexOn ℝ {u | TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊤}
      (fun u ↦ -splittingLagrangian f g h x u) := by
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  have hconj := TauCeti.convexOn_toReal
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h)
    (fun u ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ ι)) hx₀ u)
  refine ⟨hconj.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hc := hconj.2 hu hv ha hb hab; simp only [smul_eq_mul] at hc
  have hconst : (a + b) * (f x + (g x).toReal) = f x + (g x).toReal := by rw [hab, one_mul]
  simp only [splittingLagrangian_def, smul_eq_mul, inner_add_right, real_inner_smul_right]; linarith
/-- Fenchel conjugate preserves `IsProperConvexLSC`. -/
theorem IsProperConvexLSC.fenchelConjugate {φ : EuclideanSpace ℝ ι → EReal}
    (h : IsProperConvexLSC φ) :
    IsProperConvexLSC (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ) :=
  ⟨TauCeti.isProper_fenchelConjugate_innerₗ h.1 h.2.1 h.2.2,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ⟩
/-- Relative-interior qualification condition for `g` and `h`. -/
def HasRelintQualification : Prop :=
  (intrinsicInterior ℝ {x | g x ≠ ⊤} ∩ intrinsicInterior ℝ {x | h x ≠ ⊤}).Nonempty
/-- Defining formula for `HasRelintQualification`. -/
theorem hasRelintQualification_def : HasRelintQualification g h =
    (intrinsicInterior ℝ {x | g x ≠ ⊤} ∩ intrinsicInterior ℝ {x | h x ≠ ⊤}).Nonempty := rfl
/-- Equivalence characterization for `HasRelintQualification`. -/
@[simp, grind =] theorem hasRelintQualification_iff {g h : EuclideanSpace ℝ ι → EReal} :
    HasRelintQualification g h ↔
      (intrinsicInterior ℝ {x | g x ≠ ⊤} ∩ intrinsicInterior ℝ {x | h x ≠ ⊤}).Nonempty := Iff.rfl

end SmoothStrongAndDual

section TOS
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ) (γ : ℝ)
  (df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)

/-- Generalized three-operator splitting operator `G_γ(y)` under metric `D⁻¹`. -/
def tosMap (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := let z := scaledProx D⁻¹ γ h y
  y - z + scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z))
/-- Defining formula for `tosMap`. -/
theorem tosMap_def (y : EuclideanSpace ℝ ι) : tosMap D γ df g h y =
    let z := scaledProx D⁻¹ γ h y
    y - z + scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) := rfl
/-- Specialization of `tosMap` at `D = 1`. -/
@[simp, grind =] theorem tosMap_one (y : EuclideanSpace ℝ ι) :
    tosMap (1 : Matrix ι ι ℝ) γ df g h y =
      let z := scaledProx 1 γ h y; y - z + scaledProx 1 γ g ((2 : ℝ) • z - y - γ • df z) := by
  simp [tosMap_def, Matrix.toEuclideanLin, Matrix.toLpLin_one]
/-- Fixed-point residual `R(y) = G_γ(y) - y`. -/
def tosResidual (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := tosMap D γ df g h y - y
/-- Defining formula for `tosResidual`. -/
theorem tosResidual_def (y : EuclideanSpace ℝ ι) :
    tosResidual D γ df g h y = tosMap D γ df g h y - y := rfl
/-- `tosResidual` vanishes at `y` iff `y` is a fixed point of `tosMap`. -/
@[simp, grind =] theorem tosResidual_eq_zero_iff {D : Matrix ι ι ℝ} {γ : ℝ}
    {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g h : EuclideanSpace ℝ ι → EReal}
    {y : EuclideanSpace ℝ ι} : tosResidual D γ df g h y = 0 ↔ tosMap D γ df g h y = y := by
  rw [tosResidual_def, sub_eq_zero]

end TOS

/-! ### Section 3: Block Partitions, Extended Support, Reweighting, and Block Separability -/

section BlockProj
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] (blockOf : ι → β)

/-- Orthogonal coordinate projection matrix onto the union of blocks in `S : Finset β`. -/
def blockProj (S : Finset β) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun c ↦ if blockOf c ∈ S then 1 else 0)
/-- Defining formula for `blockProj`. -/
theorem blockProj_def (S : Finset β) :
    blockProj blockOf S = Matrix.diagonal (fun c ↦ if blockOf c ∈ S then 1 else 0) := rfl
/-- Entrywise evaluation of `blockProj`. -/
@[simp, grind =] theorem blockProj_apply (S : Finset β) (c₁ c₂ : ι) :
    blockProj blockOf S c₁ c₂ = if c₁ = c₂ then (if blockOf c₁ ∈ S then 1 else 0) else 0 := by
  simp [blockProj_def, Matrix.diagonal_apply]
/-- `blockProj blockOf S` is symmetric. -/
theorem isSymm_blockProj (S : Finset β) : (blockProj blockOf S).IsSymm :=
  by rw [blockProj_def]; exact Matrix.diagonal_transpose _
/-- `blockProj blockOf S` is Hermitian. -/
theorem isHermitian_blockProj (S : Finset β) : (blockProj blockOf S).IsHermitian :=
  (isSymm_blockProj blockOf S).eq
/-- `blockProj blockOf S` is positive semidefinite. -/
theorem posSemidef_blockProj (S : Finset β) : (blockProj blockOf S).PosSemidef :=
  Matrix.PosSemidef.diagonal fun c ↦ by split_ifs <;> norm_num
/-- Projection onto `∅` is `0`. -/
@[simp, grind =] theorem blockProj_empty : blockProj blockOf (∅ : Finset β) = 0 := by
  ext c₁ c₂; simp
/-- Projection onto `Finset.univ` is `1`. -/
@[simp, grind =] theorem blockProj_univ [Fintype β] :
    blockProj blockOf (Finset.univ : Finset β) = 1 := by ext c₁ c₂; simp [Matrix.one_apply]
/-- Summing singleton block projections over `β` yields `1`. -/
theorem sum_blockProj_singleton [Fintype β] : ∑ b : β, blockProj blockOf {b} = 1 := by
  ext c₁ c₂; simp only [Matrix.sum_apply, blockProj_apply, Matrix.one_apply]
  by_cases h : c₁ = c₂
  · subst h; simp [Finset.mem_singleton]
  · simp [h]

variable [Fintype ι]
private lemma diagonal_toEuclideanLin_apply (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (c : ι) :
    (Matrix.diagonal d).toEuclideanLin x c = d c * x c := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp]
/-- Coordinatewise action of `(blockProj blockOf S).toEuclideanLin`. -/
@[simp, grind =] theorem blockProj_toEuclideanLin_apply (S : Finset β) (x : EuclideanSpace ℝ ι)
    (c : ι) : (blockProj blockOf S).toEuclideanLin x c = if blockOf c ∈ S then x c else 0 := by
  rw [blockProj_def, diagonal_toEuclideanLin_apply]; split_ifs <;> simp
/-- Product of two block projections is the projection onto their intersection. -/
theorem blockProj_mul_eq_inter (S T : Finset β) :
    blockProj blockOf S * blockProj blockOf T = blockProj blockOf (S ∩ T) := by
  ext c₁ c₂; simp only [blockProj_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Finset.mem_inter]
  by_cases h1 : c₁ = c₂
  · subst h1; by_cases h2 : blockOf c₁ ∈ S <;> by_cases h3 : blockOf c₁ ∈ T <;> simp [h2, h3]
  · simp [h1]
/-- Idempotency of `blockProj`. -/
@[simp, grind =] theorem blockProj_mul_self (S : Finset β) : blockProj blockOf S *
    blockProj blockOf S = blockProj blockOf S := by rw [blockProj_mul_eq_inter, Finset.inter_self]
/-- Squared norm of a block-projected vector equals `⟪x, (blockProj blockOf S) x⟫`. -/
theorem norm_blockProj_toEuclideanLin_sq (S : Finset β) (x : EuclideanSpace ℝ ι) :
    ‖(blockProj blockOf S).toEuclideanLin x‖ ^ 2 = ⟪x, (blockProj blockOf S).toEuclideanLin x⟫_ℝ :=
  by rw [← real_inner_self_eq_norm_sq, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    (isSymm_blockProj blockOf S).eq, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self,
    real_inner_comm]
end BlockProj

section SupportAndReweight
variable {ι β : Type*}

/-- Extended block support `T_i` of `dψ i`. -/
def extendedSupport {n : ℕ} [Fintype β] (blockOf : ι → β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n) : Finset β := by
  classical exact Finset.univ.filter fun b : β ↦ ∃ x c, blockOf c = b ∧ dψ i x c ≠ 0
/-- Defining formula for `extendedSupport`. -/
theorem extendedSupport_def {n : ℕ} [Fintype β] (blockOf : ι → β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n) :
    extendedSupport blockOf dψ i = @Finset.filter β
      (fun b ↦ ∃ x c, blockOf c = b ∧ dψ i x c ≠ 0) (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `extendedSupport`. -/
@[simp, grind =] theorem mem_extendedSupport_iff {n : ℕ} [Fintype β] {blockOf : ι → β}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {i : Fin n} {b : β} : b ∈
      extendedSupport blockOf dψ i ↔ ∃ x c, blockOf c = b ∧ dψ i x c ≠ 0 := by
  classical simp [extendedSupport_def]

section CoverDefs
variable {n : ℕ} [DecidableEq β]

/-- Support-cover predicate for `T : Fin n → Finset β`. -/
def IsBlockSupportCover [Fintype ι] [DecidableEq ι] (blockOf : ι → β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : Fin n → Finset β) : Prop :=
  (∀ i x, (blockProj blockOf (T i)).toEuclideanLin (dψ i x) = dψ i x) ∧
    (∀ b : β, ∃ i : Fin n, b ∈ T i)
/-- Defining formula for `IsBlockSupportCover`. -/
theorem isBlockSupportCover_def [Fintype ι] [DecidableEq ι] (blockOf : ι → β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : Fin n → Finset β) :
    IsBlockSupportCover blockOf dψ T = ((∀ i x, (blockProj blockOf (T i)).toEuclideanLin
      (dψ i x) = dψ i x) ∧ (∀ b : β, ∃ i : Fin n, b ∈ T i)) := rfl
/-- Equivalence characterization for `IsBlockSupportCover`. -/
@[simp, grind =] theorem isBlockSupportCover_iff [Fintype ι] [DecidableEq ι] {blockOf : ι → β}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : Fin n → Finset β} :
    IsBlockSupportCover blockOf dψ T ↔ ((∀ i x, (blockProj blockOf (T i)).toEuclideanLin
      (dψ i x) = dψ i x) ∧ (∀ b : β, ∃ i : Fin n, b ∈ T i)) := Iff.rfl
/-- `extendedSupport` satisfies `IsBlockSupportCover` when every block meets some `dψ i` support. -/
theorem isBlockSupportCover_extendedSupport [Fintype ι] [DecidableEq ι] [Fintype β]
    (blockOf : ι → β) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcov : ∀ b : β, ∃ i x c, blockOf c = b ∧ dψ i x c ≠ 0) :
    IsBlockSupportCover blockOf dψ (extendedSupport blockOf dψ) := by
  refine ⟨fun i x ↦ ?_, fun b ↦ ?_⟩
  · ext c; rw [blockProj_toEuclideanLin_apply]; split_ifs with hc
    · rfl
    · by_contra hne; exact hc (mem_extendedSupport_iff.2 ⟨x, c, rfl, Ne.symm hne⟩)
  · obtain ⟨i, x, c, hbc, hne⟩ := hcov b; exact ⟨i, mem_extendedSupport_iff.2 ⟨x, c, hbc, hne⟩⟩
/-- For `0 < n`, the full cover `fun _ ↦ Finset.univ` satisfies `IsBlockSupportCover`. -/
theorem isBlockSupportCover_univ [Fintype ι] [DecidableEq ι] [Fintype β] (hn : 0 < n)
    (blockOf : ι → β) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsBlockSupportCover blockOf dψ (fun _ ↦ Finset.univ) :=
  ⟨fun i x ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one], fun _ ↦ ⟨⟨0, hn⟩, by simp⟩⟩

/-- Inverse block frequency `d_B = n / #{i | B ∈ T i}`. -/
def blockInvFreq (T : Fin n → Finset β) (b : β) : ℝ :=
  (n : ℝ) / ((Finset.univ.filter (fun i : Fin n ↦ b ∈ T i)).card : ℝ)
/-- Defining formula for `blockInvFreq`. -/
theorem blockInvFreq_def (T : Fin n → Finset β) (b : β) : blockInvFreq T b =
    (n : ℝ) / ((Finset.univ.filter (fun i : Fin n ↦ b ∈ T i)).card : ℝ) := rfl
/-- For `0 < n` and the full cover, `blockInvFreq` equals `1`. -/
@[simp, grind =] theorem blockInvFreq_univ [Fintype β] (hn : 0 < n) (b : β) :
    blockInvFreq (fun _ : Fin n ↦ Finset.univ) b = 1 := by
  simp [blockInvFreq_def, (Nat.cast_pos.2 hn).ne']
private lemma card_filter_mem_pos {T : Fin n → Finset β} {b : β} (hb : ∃ i : Fin n, b ∈ T i) :
    0 < (Finset.univ.filter (fun i : Fin n ↦ b ∈ T i)).card :=
  let ⟨i, hi⟩ := hb; Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
/-- Under block coverage, `1 ≤ blockInvFreq T b`. -/
theorem one_le_blockInvFreq {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    (b : β) : 1 ≤ blockInvFreq T b := by
  rw [blockInvFreq_def, one_le_div (Nat.cast_pos.2 (card_filter_mem_pos (hcov b)))]
  exact_mod_cast (by simpa using Finset.card_filter_le Finset.univ (fun i : Fin n ↦ b ∈ T i))
/-- Under block coverage, `0 < blockInvFreq T b`. -/
theorem blockInvFreq_pos {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) (b : β) :
    0 < blockInvFreq T b := zero_lt_one.trans_le (one_le_blockInvFreq hcov b)
/-- Diagonal reweighting matrix `D` with diagonal entries `blockInvFreq T (blockOf c)`. -/
def reweightMatrix [DecidableEq ι] (blockOf : ι → β) (T : Fin n → Finset β) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun c ↦ blockInvFreq T (blockOf c))
/-- Defining formula for `reweightMatrix`. -/
theorem reweightMatrix_def [DecidableEq ι] (blockOf : ι → β) (T : Fin n → Finset β) :
    reweightMatrix blockOf T = Matrix.diagonal (fun c ↦ blockInvFreq T (blockOf c)) := rfl
/-- For `0 < n` and the full cover, `reweightMatrix` equals `1`. -/
@[simp, grind =] theorem reweightMatrix_univ [DecidableEq ι] [Fintype β] (hn : 0 < n)
    (blockOf : ι → β) : reweightMatrix blockOf (fun _ : Fin n ↦ Finset.univ) = 1 := by
  ext c₁ c₂; simp [reweightMatrix_def, hn, Matrix.diagonal_apply, Matrix.one_apply]
/-- Under block coverage, `reweightMatrix blockOf T` is positive definite. -/
theorem posDef_reweightMatrix [DecidableEq ι] (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) : (reweightMatrix blockOf T).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ blockInvFreq_pos hcov _
/-- Explicit diagonal inverse of `reweightMatrix blockOf T`. -/
theorem reweightMatrix_inv [Fintype ι] [DecidableEq ι] (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) : (reweightMatrix blockOf T)⁻¹ =
      Matrix.diagonal (fun c ↦ (blockInvFreq T (blockOf c))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [reweightMatrix_def, Matrix.diagonal_mul_diagonal]
  ext c₁ c₂; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs; exacts [mul_inv_cancel₀ (blockInvFreq_pos hcov (blockOf c₁)).ne', rfl]
/-- Under block coverage, `(reweightMatrix blockOf T)⁻¹` is positive definite. -/
theorem posDef_reweightMatrix_inv [Fintype ι] [DecidableEq ι] (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) :
    (reweightMatrix blockOf T)⁻¹.PosDef := by
  rw [reweightMatrix_inv blockOf hcov]
  exact Matrix.PosDef.diagonal fun c ↦ inv_pos.2 (blockInvFreq_pos hcov (blockOf c))
/-- Fundamental expectation identity `n⁻¹ • ∑ i, P_i = D⁻¹`. -/
theorem avg_blockProj_eq_reweightMatrix_inv [Fintype ι] [DecidableEq ι] (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, blockProj blockOf (T i) = (reweightMatrix blockOf T)⁻¹ := by
  rw [reweightMatrix_inv blockOf hcov]; ext c₁ c₂
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, blockProj_apply,
    Matrix.diagonal_apply]
  by_cases h : c₁ = c₂
  · subst h; simp only [↓reduceIte, blockInvFreq_def, inv_div]
    rw [show ∑ i : Fin n, (if blockOf c₁ ∈ T i then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun i : Fin n ↦ blockOf c₁ ∈ T i)).card : ℝ) by
        simp [Finset.sum_boole], div_eq_inv_mul, mul_comm]
  · simp [h]
/-- Maximum diagonal entry `d_max` of `reweightMatrix` (defaulting to `1` when `β` is empty). -/
def maxReweight [Fintype β] (T : Fin n → Finset β) : ℝ :=
  if h : (Finset.univ : Finset β).Nonempty then Finset.univ.sup' h (blockInvFreq T) else 1
/-- Defining formula for `maxReweight`. -/
theorem maxReweight_def [Fintype β] (T : Fin n → Finset β) : maxReweight T =
    if h : (Finset.univ : Finset β).Nonempty then Finset.univ.sup' h (blockInvFreq T) else 1 := rfl
/-- For `0 < n` and the full cover, `maxReweight` equals `1`. -/
@[simp, grind =] theorem maxReweight_univ [Fintype β] (hn : 0 < n) :
    maxReweight (fun _ : Fin n ↦ (Finset.univ : Finset β)) = 1 := by
  rw [maxReweight_def]; split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [blockInvFreq_univ hn b]) ?_
    obtain ⟨b, hb⟩ := h; exact (blockInvFreq_univ hn b).ge.trans (Finset.le_sup' _ hb)
  · rfl
/-- Every block inverse frequency is bounded above by `maxReweight T`. -/
theorem blockInvFreq_le_maxReweight [Fintype β] (T : Fin n → Finset β) (b : β) :
    blockInvFreq T b ≤ maxReweight T := by
  have hne : (Finset.univ : Finset β).Nonempty := ⟨b, Finset.mem_univ b⟩
  rw [maxReweight_def, dite_eq_left hne]; exact Finset.le_sup' (blockInvFreq T) (Finset.mem_univ b)
/-- Under block coverage, `1 ≤ maxReweight T`. -/
theorem one_le_maxReweight [Fintype β] {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) : 1 ≤ maxReweight T := by
  rw [maxReweight_def]; split_ifs with h
  · obtain ⟨b, hb⟩ := h; exact (one_le_blockInvFreq hcov b).trans (Finset.le_sup' _ hb)
  · exact le_rfl

end CoverDefs
end SupportAndReweight

section BlockSeparability
variable {ι β : Type*}

/-- Auxiliary reweighted component `ξ_i(x) = ψ_i(x) + ∑ b ∈ T i, d_b * ωB b x`. -/
def auxSmoothComp {n : ℕ} [DecidableEq β] (T : Fin n → Finset β)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ωB : β → EuclideanSpace ℝ ι → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ ι) : ℝ := ψ i x + ∑ b ∈ T i, blockInvFreq T b * ωB b x
/-- Defining formula for `auxSmoothComp`. -/
theorem auxSmoothComp_def {n : ℕ} [DecidableEq β] (T : Fin n → Finset β)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ωB : β → EuclideanSpace ℝ ι → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ ι) :
    auxSmoothComp T ψ ωB i x = ψ i x + ∑ b ∈ T i, blockInvFreq T b * ωB b x := rfl
/-- Under `0 < n`, `[Fintype β]`, and block coverage, the average of `auxSmoothComp` equals
`smoothObj`. -/
theorem avg_auxSmoothComp_eq_smoothObj {n : ℕ} [Fintype β] [DecidableEq β] (hn : 0 < n)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) {ω : EuclideanSpace ℝ ι → ℝ}
    {ωB : β → EuclideanSpace ℝ ι → ℝ} (hsum : ∀ x, ω x = ∑ b : β, ωB b x)
    (x : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, auxSmoothComp T ψ ωB i x = smoothObj ψ ω x := by
  have hswap : ∑ i : Fin n, ∑ b ∈ T i, blockInvFreq T b * ωB b x = (n : ℝ) * ω x := by
    calc ∑ i : Fin n, ∑ b ∈ T i, blockInvFreq T b * ωB b x
        = ∑ i : Fin n, ∑ b : β, if b ∈ T i then blockInvFreq T b * ωB b x else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]; simp
      _ = ∑ b : β, ∑ i : Fin n, if b ∈ T i then blockInvFreq T b * ωB b x else 0 := Finset.sum_comm
      _ = ∑ b : β, (n : ℝ) * ωB b x := Finset.sum_congr rfl fun b _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, blockInvFreq_def, ← mul_assoc,
            mul_div_cancel₀ _ (Nat.cast_pos.2 (card_filter_mem_pos (hcov b))).ne']
      _ = (n : ℝ) * ω x := by rw [← Finset.mul_sum, hsum x]
  simp only [auxSmoothComp_def, Finset.sum_add_distrib, hswap, mul_add, smoothObj_def,
    TauCeti.finiteSumObj_def]; rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul]
/-- Gradient `∇ξ_i(x) = dψ i x + (P_i * D)(dω x)` of `auxSmoothComp`. -/
def auxSmoothCompGrad {n : ℕ} [Fintype ι] [DecidableEq ι] [DecidableEq β] (blockOf : ι → β)
    (T : Fin n → Finset β) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  dψ i x + (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin (dω x)
/-- Defining formula for `auxSmoothCompGrad`. -/
theorem auxSmoothCompGrad_def {n : ℕ} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blockOf : ι → β) (T : Fin n → Finset β) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n) (x : EuclideanSpace ℝ ι) :
    auxSmoothCompGrad blockOf T dψ dω i x =
      dψ i x + (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin (dω x) := rfl

variable [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Block separability of differentiable `ω` with gradient `dω`. -/
def IsBlockSeparableSmooth (blockOf : ι → β) (ω : EuclideanSpace ℝ ι → ℝ)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  (∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x) ∧ ∃ ωB : β → EuclideanSpace ℝ ι → ℝ,
    (∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x) ∧ (∀ x, ω x = ∑ b : β, ωB b x)
/-- Defining formula for `IsBlockSeparableSmooth`. -/
theorem isBlockSeparableSmooth_def (blockOf : ι → β) (ω : EuclideanSpace ℝ ι → ℝ)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsBlockSeparableSmooth blockOf ω dω = ((∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x) ∧
      ∃ ωB : β → EuclideanSpace ℝ ι → ℝ, (∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) =
        ωB b x) ∧ (∀ x, ω x = ∑ b : β, ωB b x)) := rfl
/-- Equivalence characterization for `IsBlockSeparableSmooth`. -/
@[simp, grind =] theorem isBlockSeparableSmooth_iff {blockOf : ι → β} {ω : EuclideanSpace ℝ ι → ℝ}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsBlockSeparableSmooth blockOf ω dω ↔ ((∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x) ∧
      ∃ ωB : β → EuclideanSpace ℝ ι → ℝ, (∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) =
        ωB b x) ∧ (∀ x, ω x = ∑ b : β, ωB b x)) := Iff.rfl
/-- Each block summand `ωB b` has Fréchet derivative `innerSL ℝ ((blockProj blockOf {b}) (dω x))`.
-/
theorem hasFDerivAt_of_isBlockSeparableSmooth {blockOf : ι → β} {ω : EuclideanSpace ℝ ι → ℝ}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hω : ∀ x, HasFDerivAt ω (innerSL ℝ (dω x)) x)
    {ωB : β → EuclideanSpace ℝ ι → ℝ}
    (hblk : ∀ b x, ωB b ((blockProj blockOf {b}).toEuclideanLin x) = ωB b x)
    (hsum : ∀ x, ω x = ∑ b : β, ωB b x) (b : β) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (ωB b) (innerSL ℝ ((blockProj blockOf {b}).toEuclideanLin (dω x))) x := by
  let Pb := Matrix.toEuclideanCLM (𝕜 := ℝ) (blockProj blockOf {b})
  have hval (v : EuclideanSpace ℝ ι) : ωB b v = ω (x + Pb (v - x)) - ω x + ωB b x := by
    have hproj (b' : β) : (blockProj blockOf {b'}).toEuclideanLin (x + Pb (v - x)) =
        if b' = b then (blockProj blockOf {b}).toEuclideanLin v
        else (blockProj blockOf {b'}).toEuclideanLin x := by
      ext c; simp only [map_add, blockProj_toEuclideanLin_apply, Finset.mem_singleton,
        PiLp.add_apply, Pb, Matrix.toEuclideanCLM_apply, map_sub, PiLp.sub_apply]
      by_cases h1 : blockOf c = b' <;> by_cases h2 : b' = b <;> simp_all
    have hsy : ω (x + Pb (v - x)) = ωB b v + ∑ b' ∈ Finset.univ.erase b, ωB b' x := by
      rw [hsum, ← Finset.add_sum_erase Finset.univ (fun b' ↦ ωB b' (x + Pb (v - x)))
        (Finset.mem_univ b)]; congr 1
      · rw [← hblk b (x + Pb (v - x)), hproj b, ite_eq_left rfl, hblk]
      · exact Finset.sum_congr rfl fun b' hb' ↦ by
          rw [← hblk b' (x + Pb (v - x)), hproj b', ite_eq_right (Finset.mem_erase.1 hb').1, hblk]
    linarith [show ω x = ωB b x + ∑ b' ∈ Finset.univ.erase b, ωB b' x from
      by rw [hsum, ← Finset.add_sum_erase Finset.univ (fun b' ↦ ωB b' x) (Finset.mem_univ b)]]
  have hdp : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ x + Pb (v - x)) Pb x := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using
      (Pb.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add x
  have hdw := (((by simpa [sub_self, map_zero, add_zero] using hω x :
    HasFDerivAt ω (innerSL ℝ (dω x)) (x + Pb (x - x))).comp x hdp).sub_const (ω x)).add_const
    (ωB b x)
  refine (hdw.congr_of_eventuallyEq (Filter.Eventually.of_forall hval)).congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Matrix.toEuclideanCLM_apply, Pb]
  rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf {b}).eq,
    real_inner_comm]
/-- Fréchet differentiability of `auxSmoothComp` with gradient `auxSmoothCompGrad`. -/
theorem hasFDerivAt_auxSmoothComp {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ω : EuclideanSpace ℝ ι → ℝ} {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ωB : β → EuclideanSpace ℝ ι → ℝ} (i : Fin n) (x : EuclideanSpace ℝ ι)
    (hdψ : HasFDerivAt (ψ i) (innerSL ℝ (dψ i x)) x)
    (hdω : ∀ y, HasFDerivAt ω (innerSL ℝ (dω y)) y)
    (hblk : ∀ b y, ωB b ((blockProj blockOf {b}).toEuclideanLin y) = ωB b y)
    (hsum : ∀ y, ω y = ∑ b : β, ωB b y) : HasFDerivAt (auxSmoothComp T ψ ωB i)
      (innerSL ℝ (auxSmoothCompGrad blockOf T dψ dω i x)) x := by
  have hds := HasFDerivAt.fun_sum fun b (_ : b ∈ T i) ↦
    (hasFDerivAt_of_isBlockSeparableSmooth hdω hblk hsum b x).const_mul (blockInvFreq T b)
  refine (hdψ.add hds).congr_fderiv ?_; ext v
  simp only [auxSmoothCompGrad_def, add_apply, sum_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_add_left]; congr 1
  have hL : (blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin (dω x) =
      ∑ b ∈ T i, blockInvFreq T b • (blockProj blockOf {b}).toEuclideanLin (dω x) := by
    apply PiLp.ext; intro c; rw [Matrix.mul_toEuclideanLin_apply, blockProj_toEuclideanLin_apply,
      reweightMatrix_def, diagonal_toEuclideanLin_apply, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, blockProj_toEuclideanLin_apply,
      Finset.mem_singleton]
    by_cases hc : blockOf c ∈ T i
    · rw [ite_eq_left hc, Finset.sum_eq_single (blockOf c) (fun b _ hb ↦ by simp [Ne.symm hb])
        (fun h ↦ (h hc).elim)]; simp
    · rw [ite_eq_right hc]; exact (Finset.sum_eq_zero fun b hb ↦ by
        have hne : blockOf c ≠ b := fun h ↦ hc (h ▸ hb); simp [hne]).symm
  rw [hL, sum_inner]; exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_smul_left]
/-- Under block coverage, `auxSmoothComp` is `(Lψ + maxReweight T * Lω)`-smooth. -/
theorem hasLipschitzGrad_auxSmoothComp {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) {Lψ Lω : ℝ}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ω : EuclideanSpace ℝ ι → ℝ} {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ωB : β → EuclideanSpace ℝ ι → ℝ} (i : Fin n)
    (hψ : TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) (hω : TauCeti.HasLipschitzGrad Lω ω dω)
    (hblk : ∀ b y, ωB b ((blockProj blockOf {b}).toEuclideanLin y) = ωB b y)
    (hsum : ∀ y, ω y = ∑ b : β, ωB b y) : TauCeti.HasLipschitzGrad (Lψ + maxReweight T * Lω)
      (auxSmoothComp T ψ ωB i) (auxSmoothCompGrad blockOf T dψ dω i) := by
  have hmax : 0 ≤ maxReweight T := zero_le_one.trans (one_le_maxReweight hcov)
  refine ⟨add_nonneg hψ.nonneg (mul_nonneg hmax hω.nonneg),
    fun x ↦ hasFDerivAt_auxSmoothComp blockOf T i x (hψ.hasFDerivAt x) hω.hasFDerivAt hblk hsum,
    fun x y ↦ ?_⟩
  have hPD (v : EuclideanSpace ℝ ι) :
      ‖(blockProj blockOf (T i) * reweightMatrix blockOf T).toEuclideanLin v‖ ≤
        maxReweight T * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hmax (norm_nonneg v))
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Matrix.mul_toEuclideanLin_apply, blockProj_toEuclideanLin_apply, reweightMatrix_def,
      diagonal_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
    split_ifs
    · rw [mul_pow, Real.norm_eq_abs, sq_abs]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (blockInvFreq_pos hcov _).le (blockInvFreq_le_maxReweight T _) 2)
        (sq_nonneg _)
    · rw [zero_pow two_ne_zero]; positivity
  simp only [auxSmoothCompGrad_def, add_sub_add_comm, ← map_sub]
  exact (norm_add_le _ _).trans ((add_le_add (hψ.lipschitz x y)
    ((hPD (dω x - dω y)).trans (mul_le_mul_of_nonneg_left (hω.lipschitz x y) hmax))).trans_eq
    (by ring))
/-- Block separability of an extended-real penalty `g` over blocks indexed by `β`. -/
def IsBlockSeparableEReal (blockOf : ι → β) (g : EuclideanSpace ℝ ι → EReal) : Prop :=
  ∃ gB : β → EuclideanSpace ℝ ι → EReal, (∀ b, IsProperConvexLSC (gB b)) ∧
    (∀ b x, gB b ((blockProj blockOf {b}).toEuclideanLin x) = gB b x) ∧ (∀ x, g x = ∑ b : β, gB b x)
/-- Defining formula for `IsBlockSeparableEReal`. -/
theorem isBlockSeparableEReal_def (blockOf : ι → β) (g : EuclideanSpace ℝ ι → EReal) :
    IsBlockSeparableEReal blockOf g = (∃ gB : β → EuclideanSpace ℝ ι → EReal,
      (∀ b, IsProperConvexLSC (gB b)) ∧ (∀ b x, gB b ((blockProj blockOf {b}).toEuclideanLin x) =
        gB b x) ∧ (∀ x, g x = ∑ b : β, gB b x)) := rfl
/-- Equivalence characterization for `IsBlockSeparableEReal`. -/
@[simp, grind =] theorem isBlockSeparableEReal_iff {blockOf : ι → β}
    {g : EuclideanSpace ℝ ι → EReal} : IsBlockSeparableEReal blockOf g ↔
      ∃ gB : β → EuclideanSpace ℝ ι → EReal, (∀ b, IsProperConvexLSC (gB b)) ∧
        (∀ b x, gB b ((blockProj blockOf {b}).toEuclideanLin x) = gB b x) ∧
        (∀ x, g x = ∑ b : β, gB b x) := Iff.rfl
private lemma ereal_sum_ne_bot {X β' : Type*} {gB : β' → X → EReal}
    (hbot : ∀ b x, gB b x ≠ ⊥) (s : Finset β') (x : X) : ∑ b ∈ s, gB b x ≠ ⊥ := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert b s hb ih =>
    rw [Finset.sum_insert hb]; exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim (hbot b x) ih
private lemma ereal_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
private lemma ereal_lsc_add {X : Type*} [TopologicalSpace X] {f₁ f₂ : X → EReal}
    (h₁ : LowerSemicontinuous f₁) (h₂ : LowerSemicontinuous f₂) :
    LowerSemicontinuous fun x ↦ f₁ x + f₂ x := by
  intro x y hy; dsimp only at hy
  have hb₁ : f₁ x ≠ ⊥ := fun h ↦ by rw [h, EReal.bot_add] at hy; exact not_lt_bot hy
  have hb₂ : f₂ x ≠ ⊥ := fun h ↦ by rw [h, EReal.add_bot] at hy; exact not_lt_bot hy
  have hlt : ∃ r₁ r₂ : ℝ, (r₁ : EReal) < f₁ x ∧ (r₂ : EReal) < f₂ x ∧ y < (r₁ : EReal) + r₂ := by
    induction y with
    | top => exact absurd hy not_top_lt
    | bot =>
      obtain ⟨r₁, hr₁⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hb₁)
      obtain ⟨r₂, hr₂⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hb₂)
      exact ⟨r₁, r₂, hr₁.2, hr₂.2, by rw [← EReal.coe_add]; exact EReal.bot_lt_coe _⟩
    | coe y₀ =>
      cases hfx₁ : f₁ x with
      | bot => exact absurd hfx₁ hb₁
      | top => obtain ⟨r₂, hr₂⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hb₂)
               exact ⟨y₀ + 1 - r₂, r₂, EReal.coe_lt_top _, hr₂.2, by
                 rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith⟩
      | coe a₀ =>
        cases hfx₂ : f₂ x with
        | bot => exact absurd hfx₂ hb₂
        | top => obtain ⟨r₁, hr₁⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hb₁)
                 exact ⟨r₁, y₀ + 1 - r₁, hfx₁ ▸ hr₁.2, EReal.coe_lt_top _, by
                   rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith⟩
        | coe b₀ =>
          rw [hfx₁, hfx₂, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
          refine ⟨a₀ - (a₀ + b₀ - y₀) / 3, b₀ - (a₀ + b₀ - y₀) / 3, ?_, ?_, ?_⟩ <;>
            simp only [← EReal.coe_add, EReal.coe_lt_coe_iff] <;> linarith
  obtain ⟨r₁, r₂, hr₁, hr₂, hry⟩ := hlt
  filter_upwards [h₁ x r₁ hr₁, h₂ x r₂ hr₂] with z hz₁ hz₂
  exact hry.trans_le (add_le_add hz₁.le hz₂.le)

/-- Every block-separable extended-real penalty built from proper convex lower semicontinuous
block components is itself proper, convex, and lower semicontinuous. -/
theorem isProperConvexLSC_of_isBlockSeparableEReal {blockOf : ι → β}
    {g : EuclideanSpace ℝ ι → EReal} (hg : IsBlockSeparableEReal blockOf g) :
    IsProperConvexLSC g := by
  obtain ⟨gB, hgB, hblk, hsum⟩ := hg
  have hbot (b : β) (x : EuclideanSpace ℝ ι) : gB b x ≠ ⊥ := (hgB b).1.ne_bot x
  rw [show g = fun x ↦ ∑ b : β, gB b x from funext hsum]
  refine ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ereal_sum_ne_bot hbot Finset.univ x, ?_⟩, ?_, ?_⟩
  · choose x₀ hx₀ using fun b ↦ (hgB b).1.exists_ne_top
    let xS : EuclideanSpace ℝ ι := ∑ b : β, (blockProj blockOf {b}).toEuclideanLin (x₀ b)
    have hnt (b : β) : gB b xS ≠ ⊤ := by
      have hproj : (blockProj blockOf {b}).toEuclideanLin xS =
          (blockProj blockOf {b}).toEuclideanLin (x₀ b) := by
        dsimp only [xS]; rw [map_sum]; refine (Finset.sum_eq_single b (fun c _ hne ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ b)).elim)).trans
          (by rw [← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self])
        rw [← Matrix.mul_toEuclideanLin_apply, blockProj_mul_eq_inter,
          show ({b} ∩ {c} : Finset β) = ∅ by ext z; simp [hne.symm], blockProj_empty]; simp
      rw [← hblk b, hproj, hblk b]; exact hx₀ b
    exact ⟨xS, by induction (Finset.univ : Finset β) using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => rw [Finset.sum_insert hb]; exact EReal.add_ne_top (hnt b) ih⟩
  · have hconv_s (s : Finset β) :
        Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | ∑ c ∈ s, gB c p.1 ≤ (p.2 : EReal)} := by
      induction s using Finset.induction_on with
      | empty => simpa using convex_halfSpace_ge (LinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ).isLinear 0
      | insert b s hb ih =>
        intro p hp q hq a b' ha hb' hab
        simp only [mem_ofPred_eq, Finset.sum_insert hb, Prod.fst_add, Prod.smul_fst,
          Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
        have hbt (x : EuclideanSpace ℝ ι) := ereal_sum_ne_bot hbot s x
        have htop {u : EuclideanSpace ℝ ι} {r : ℝ} (h : gB b u + ∑ c ∈ s, gB c u ≤ (r : EReal)) :
            gB b u ≠ ⊤ ∧ ∑ c ∈ s, gB c u ≠ ⊤ :=
          ⟨fun h1 ↦ by rw [h1, EReal.top_add_of_ne_bot (hbt u)] at h; exact absurd h (by simp),
           fun h2 ↦ by rw [h2, EReal.add_top_of_ne_bot (hbot b u)] at h; exact absurd h (by simp)⟩
        obtain ⟨hpb, hps⟩ := htop hp; obtain ⟨hqb, hqs⟩ := htop hq
        refine (add_le_add (TauCeti.le_coe_of_convex_epigraph (hgB b).2.1 hpb hqb ha hb' hab)
          (TauCeti.le_coe_of_convex_epigraph (f := fun x ↦ ∑ c ∈ s, gB c x) ih hps hqs
            ha hb' hab)).trans ?_
        have hreal {v : EuclideanSpace ℝ ι} {r : ℝ} (hv₁ : gB b v ≠ ⊤)
            (hv₂ : ∑ c ∈ s, gB c v ≠ ⊤) (hv : gB b v + ∑ c ∈ s, gB c v ≤ (r : EReal)) :
            (gB b v).toReal + (∑ c ∈ s, gB c v).toReal ≤ r := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hv₁ (hbot b v),
            EReal.coe_toReal hv₂ (hbt v)]; exact hv
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith [hreal hpb hps hp, hreal hqb hqs hq]
    exact hconv_s Finset.univ
  · exact (Finset.univ : Finset β).induction (by simp [lowerSemicontinuous_const])
      fun b s hb ih ↦ by simpa only [Finset.sum_insert hb] using ereal_lsc_add (hgB b).2.2 ih

private lemma weightedNorm_smul_one_sq {s : ℝ} (hs : 0 < s) (v : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (s • (1 : Matrix ι ι ℝ)) v ^ 2 = s * ‖v‖ ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (Matrix.PosDef.one.smul hs).posSemidef, map_smul,
    LinearMap.smul_apply, real_inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]

section BlockProxDecomp
variable {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
  (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) {γ : ℝ} (hγ : 0 < γ)
  {gB : β → EuclideanSpace ℝ ι → EReal} (hgB : ∀ b, IsProperConvexLSC (gB b))
  (hblk : ∀ b y, gB b ((blockProj blockOf {b}).toEuclideanLin y) = gB b y)
include hcov hγ hgB hblk

omit [Fintype β] in
private lemma blockProj_scaledProx_one_var (x w : EuclideanSpace ℝ ι) (b' : β)
    (z : EuclideanSpace ℝ ι) (hw_proj : (blockProj blockOf {b'}).toEuclideanLin w =
      (blockProj blockOf {b'}).toEuclideanLin (scaledProx 1 (blockInvFreq T b' * γ) (gB b') x)) :
    gB b' w + (((1 / 2 : ℝ) * γ⁻¹ * (blockInvFreq T b')⁻¹ *
        ‖(blockProj blockOf {b'}).toEuclideanLin (w - x)‖ ^ 2 : ℝ) : EReal) ≤
      gB b' z + (((1 / 2 : ℝ) * γ⁻¹ * (blockInvFreq T b')⁻¹ *
        ‖(blockProj blockOf {b'}).toEuclideanLin (z - x)‖ ^ 2 : ℝ) : EReal) := by
  have hpos : 0 < blockInvFreq T b' * γ := mul_pos (blockInvFreq_pos hcov b') hγ
  let zb := scaledProx 1 (blockInvFreq T b' * γ) (gB b') x
  have hmem := TauCeti.variableMetricProx_mem_variableMetricProxSet
    (Matrix.PosDef.one.smul (inv_pos.2 hpos)) (hgB b').1 (hgB b').2.1 (hgB b').2.2 x
  rw [TauCeti.mem_variableMetricProxSet_iff] at hmem
  let Pb := (blockProj blockOf {b'}).toEuclideanLin
  have hPb (u : EuclideanSpace ℝ ι) : Pb (Pb u + (x - Pb x)) = Pb u := by
    simp only [Pb, map_add, map_sub, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self,
      sub_self, add_zero]
  have hzb_compl : zb - Pb zb = x - Pb x := by
    have hmin := hmem (Pb zb + (x - Pb x))
    rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_def, ← scaledProx_def]
      at hmin
    have hgt :=
      apply_scaledProx_ne_top Matrix.PosDef.one hpos (hgB b').1 (hgB b').2.1 (hgB b').2.2 x
    change gB b' zb + _ ≤ gB b' (Pb zb + (x - Pb x)) + _ at hmin
    rw [show gB b' (Pb zb + (x - Pb x)) = gB b' zb by rw [← hblk b', hPb, hblk b'],
      (EReal.coe_toReal hgt ((hgB b').1.ne_bot _)).symm, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, weightedNorm_smul_one_sq (inv_pos.2 hpos),
      weightedNorm_smul_one_sq (inv_pos.2 hpos),
      show Pb zb + (x - Pb x) - x = Pb (zb - x) by rw [map_sub]; abel] at hmin
    have hsplit : ‖zb - x‖ ^ 2 = ‖Pb (zb - x)‖ ^ 2 + ‖(zb - x) - Pb (zb - x)‖ ^ 2 := by
      have ho : ⟪Pb (zb - x), (zb - x) - Pb (zb - x)⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm,
          ← norm_blockProj_toEuclideanLin_sq, sub_self]
      have hnsq := norm_add_sq_real (Pb (zb - x)) ((zb - x) - Pb (zb - x))
      rw [show Pb (zb - x) + ((zb - x) - Pb (zb - x)) = zb - x by abel, ho] at hnsq; linarith
    have hmul : (1 / 2 : ℝ) * (blockInvFreq T b' * γ)⁻¹ * ‖(zb - x) - Pb (zb - x)‖ ^ 2 ≤ 0 := by
      have h1 : (1 / 2 : ℝ) * ((blockInvFreq T b' * γ)⁻¹ * ‖zb - x‖ ^ 2) ≤
          (1 / 2 : ℝ) * ((blockInvFreq T b' * γ)⁻¹ * ‖Pb (zb - x)‖ ^ 2) := by linarith
      rw [← mul_assoc, ← mul_assoc] at h1; rw [hsplit, mul_add] at h1; linarith
    have heq0 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (nonpos_of_mul_nonpos_right hmul (by positivity)) (sq_nonneg _))))
    rw [map_sub] at heq0; exact sub_eq_zero.1
      (by rw [show zb - Pb zb - (x - Pb x) = (zb - x) - (Pb zb - Pb x) by abel, heq0, sub_self])
  have hmin_z := hmem (Pb z + (x - Pb x))
  rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_def, ← scaledProx_def,
    weightedNorm_smul_one_sq (inv_pos.2 hpos), weightedNorm_smul_one_sq (inv_pos.2 hpos)]
    at hmin_z
  change gB b' zb + _ ≤ gB b' (Pb z + (x - Pb x)) + _ at hmin_z
  have hzb_eq : zb - x = Pb (w - x) := by
    rw [map_sub, hw_proj, ← map_sub]
    exact eq_of_sub_eq_zero (by rw [map_sub, ← sub_eq_zero.2 hzb_compl]; abel)
  have hrw (v : EuclideanSpace ℝ ι) : (1 / 2 : ℝ) * ((blockInvFreq T b' * γ)⁻¹ * ‖v‖ ^ 2) =
      1 / 2 * γ⁻¹ * (blockInvFreq T b')⁻¹ * ‖v‖ ^ 2 := by rw [mul_inv]; ring
  rw [show gB b' zb = gB b' w by rw [← hblk b' w, hw_proj, hblk b'],
    show gB b' (Pb z + (x - Pb x)) = gB b' z by rw [← hblk b', hPb, hblk b'], hzb_eq,
    show Pb z + (x - Pb x) - x = Pb (z - x) by rw [map_sub]; abel, hrw (Pb (w - x)),
    hrw (Pb (z - x))] at hmin_z; exact hmin_z
/-- Blockwise scaled-proximal decomposition: `[prox^{D⁻¹}_{γg}(x)]_b = [prox_{(d_b γ) g_b}(x)]_b`.
-/
theorem blockProj_scaledProx_reweightMatrix_eq {g : EuclideanSpace ℝ ι → EReal}
    (hsum : ∀ y, g y = ∑ b : β, gB b y) (x : EuclideanSpace ℝ ι) (b : β) :
    (blockProj blockOf {b}).toEuclideanLin (scaledProx (reweightMatrix blockOf T)⁻¹ γ g x) =
      (blockProj blockOf {b}).toEuclideanLin (scaledProx 1 (blockInvFreq T b * γ) (gB b) x) := by
  let w := ∑ b' : β, (blockProj blockOf {b'}).toEuclideanLin
    (scaledProx 1 (blockInvFreq T b' * γ) (gB b') x)
  have hw_proj (b' : β) : (blockProj blockOf {b'}).toEuclideanLin w =
      (blockProj blockOf {b'}).toEuclideanLin (scaledProx 1 (blockInvFreq T b' * γ) (gB b') x) := by
    dsimp only [w]; rw [map_sum]; refine (Finset.sum_eq_single b' (fun b'' _ hne ↦ ?_)
      (fun hm ↦ (hm (Finset.mem_univ b')).elim)).trans
      (by rw [← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self])
    rw [← Matrix.mul_toEuclideanLin_apply, blockProj_mul_eq_inter,
      show ({b'} ∩ {b''} : Finset β) = ∅ by ext z; simp [hne.symm], blockProj_empty]; simp
  have hw_prox : w = scaledProx (reweightMatrix blockOf T)⁻¹ γ g x := by
    have hg_reg := isProperConvexLSC_of_isBlockSeparableEReal ⟨gB, hgB, hblk, hsum⟩
    rw [scaledProx_def]; refine TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet
      ((posDef_reweightMatrix_inv blockOf hcov).smul (inv_pos.2 hγ)) hg_reg.1 hg_reg.2.1
      hg_reg.2.2 (TauCeti.mem_variableMetricProxSet_iff.2 fun z ↦ ?_)
    rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_def]
    have hsum_norm (u : EuclideanSpace ℝ ι) :
        (((1 / 2 : ℝ) * Matrix.weightedNorm (γ⁻¹ • (reweightMatrix blockOf T)⁻¹) (u - x) ^ 2 :
            ℝ) : EReal) = ∑ b' : β, (((1 / 2 : ℝ) * γ⁻¹ * (blockInvFreq T b')⁻¹ *
            ‖(blockProj blockOf {b'}).toEuclideanLin (u - x)‖ ^ 2 : ℝ) : EReal) := by
      rw [Matrix.weightedNorm_sq_of_posSemidef
        ((posDef_reweightMatrix_inv blockOf hcov).smul (inv_pos.2 hγ)).posSemidef, map_smul,
        LinearMap.smul_apply, real_inner_smul_right, reweightMatrix_inv blockOf hcov]
      have hcoord : ⟪u - x, (Matrix.diagonal fun c ↦ (blockInvFreq T (blockOf c))⁻¹).toEuclideanLin
          (u - x)⟫_ℝ = ∑ b' : β, (blockInvFreq T b')⁻¹ *
            ‖(blockProj blockOf {b'}).toEuclideanLin (u - x)‖ ^ 2 := by
        simp_rw [norm_blockProj_toEuclideanLin_sq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, blockProj_toEuclideanLin_apply, Finset.mem_singleton,
          diagonal_toEuclideanLin_apply, Finset.mul_sum, star_trivial]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single (blockOf c) (fun b' _ hb' ↦ by simp [Ne.symm hb'])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp; ring
      rw [hcoord, Finset.mul_sum, Finset.mul_sum, ereal_coe_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by congr 1; ring
    rw [hsum w, hsum z, hsum_norm w, hsum_norm z, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b' _ ↦
      blockProj_scaledProx_one_var blockOf hcov hγ hgB hblk x w b' z (hw_proj b')
  rw [← hw_prox, hw_proj b]
end BlockProxDecomp
end BlockSeparability
end Papers.arxiv_1806_07294
end
end

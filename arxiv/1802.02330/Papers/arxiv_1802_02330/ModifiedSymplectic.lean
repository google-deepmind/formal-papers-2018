module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Faudzi Umar, Nurisya Mohd Shah,
   Hishamuddin Zainuddin, "Two Dimensional Plane, Modified Symplectic Structure and
   Quantization", arXiv:1802.02330 (v1), https://arxiv.org/abs/1802.02330. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_02330.Defs
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket

import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.NormedSpace

/-!
# Modified Symplectic Structure, Poisson Brackets, and Bopp Shift

This module formalizes the modified symplectic geometry on `PhaseSpace := ConfigPlane × ConfigPlane`
(`T*ℝ² ≃ ℝ² × ℝ²`) from `arXiv:1802.02330v1`:

- Modified symplectic form `modifiedSymplecticForm θ` (`Ω_θ`), smoothness/symplecticity on
  `PhaseSpace`, and `θ = 0` recovery of `TauCeti.stdSymplecticForm`.
- Exactness of Diagram (2) on `(PhaseSpace, Ω_θ)`, constant-function kernel of `negHamiltonianₗ`,
  and surjectivity onto symplectic vector fields via `H¹_dR(PhaseSpace) = 0`.
- Phase-space translation `phaseTranslation`, infinitesimal generator `translationDir`, exact
  contraction observable `contractionObservable` (`= μ_θ`), and Eq. (9) counterexample/repair.
- Explicit formulas for `hamiltonianVectorField` and `poissonBracket`, skew-symmetry, Leibniz
  product rules, and the Jacobi identity.
- Classical Bopp shift `boppShift θ`, Darboux pullback of `TauCeti.stdSymplecticForm` to
  `modifiedSymplecticForm θ`, Eq. (13) counterexamples, and both sharp repairs.

## Main declarations

- `Papers.«arxiv-1802.02330».modifiedSymplecticForm`,
  `Papers.«arxiv-1802.02330».isSymplectic_modifiedSymplecticForm`: modified symplectic form `Ω_θ`.
- `Papers.«arxiv-1802.02330».phaseTranslation`, `Papers.«arxiv-1802.02330».translationDir`,
  `Papers.«arxiv-1802.02330».translationInfinitesimalAction`: symplectic translation action.
- `Papers.«arxiv-1802.02330».contractionObservable`,
  `Papers.«arxiv-1802.02330».paperObservableEq9`: exact contraction and Eq. (9) observables.
- `Papers.«arxiv-1802.02330».hamiltonianVectorField_modifiedSymplecticForm`,
  `Papers.«arxiv-1802.02330».poissonBracket_modifiedSymplecticForm`,
  `Papers.«arxiv-1802.02330».paperPoissonBracketEq10`: explicit Hamiltonian/Poisson formulas.
- `Papers.«arxiv-1802.02330».boppShift`: Darboux linear symplectomorphism.

## Source correspondence

- Diagram (2) exact sequence:
  `Two_Dimensional_Plane,_Modified_Symplectic_Structure_and_Quantization_v2.tex`, Eq. (2),
  lines 70–74.
- Infinitesimal flow Eq. (3), contraction Eq. (4), `Ω` (Eq. (6)), translation action,
  Eq. (7), Eqs. (8)–(9): lines 79–110.
- Poisson bracket Eq. (10), Bopp shift Eqs. (11)–(12), Eq. (13): lines 111–128.

## Formalization Notes

- In Eq. (9) (line 110), `f^{(A,B)}` carries factor `1/2` and fails `ξ^{(A,B)} ⌟ Ω_θ = df`
  (counterexample at `θ = skewMatrix2D 1`), instead contracting with `Ω_{(1/2)θ}`.
- In Eq. (13) (line 126), `{q'^i, q'^j} = θ^{ij}` holds for `boppPos θ` under
  `TauCeti.stdSymplecticForm.poissonBracket`, or for `shiftedPos θ` under
  `(modifiedSymplecticForm θ).poissonBracket`, whereas `paperPoissonBracketEq10` and
  `(modifiedSymplecticForm θ).poissonBracket` both fail on `boppPos θ`.
-/

public section

namespace Papers.arxiv_1802_02330

open scoped InnerProductSpace Matrix Manifold
open TauCeti

/-! ### Modified symplectic structure `Ω_θ` (Eq. (6)) -/

private noncomputable def modifiedSymplecticBilin (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.BilinForm ℝ PhaseSpace :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ + skewThetaPairing θ u.2 v.2)
    (fun u₁ u₂ v ↦ by
      change ⟪u₁.1 + u₂.1, v.2⟫_ℝ - ⟪u₁.2 + u₂.2, v.1⟫_ℝ +
          skewThetaPairing θ (u₁.2 + u₂.2) v.2 = _
      simp only [inner_add_left, skewThetaPairing_add_left]; ring)
    (fun r u v ↦ by
      change ⟪r • u.1, v.2⟫_ℝ - ⟪r • u.2, v.1⟫_ℝ + skewThetaPairing θ (r • u.2) v.2 = _
      simp only [real_inner_smul_left, skewThetaPairing_smul_left]; ring)
    (fun u v₁ v₂ ↦ by
      change ⟪u.1, v₁.2 + v₂.2⟫_ℝ - ⟪u.2, v₁.1 + v₂.1⟫_ℝ +
          skewThetaPairing θ u.2 (v₁.2 + v₂.2) = _
      simp only [inner_add_right, skewThetaPairing_add_right]; ring)
    (fun r u v ↦ by
      change ⟪u.1, r • v.2⟫_ℝ - ⟪u.2, r • v.1⟫_ℝ + skewThetaPairing θ u.2 (r • v.2) = _
      simp only [real_inner_smul_right, skewThetaPairing_smul_right]; ring)

/-- Modified symplectic form `Ω_θ = dq^i ∧ dp_i + (1/2) θ^{ij} dp_i ∧ dp_j` (Eq. (6)). -/
noncomputable def modifiedSymplecticForm (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    SymplecticForm PhaseSpace where
  toBilinForm := modifiedSymplecticBilin θ
  isAlt u := by
    change ⟪u.1, u.2⟫_ℝ - ⟪u.2, u.1⟫_ℝ + skewThetaPairing θ u.2 u.2 = 0
    rw [real_inner_comm u.2 u.1, skewThetaPairing_self]; ring
  nondegenerate := by
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hu₂ : u.2 = 0 := inner_self_eq_zero.mp <| by
        have h := hu (u.2, 0)
        change ⟪u.1, (0 : ConfigPlane)⟫_ℝ - ⟪u.2, u.2⟫_ℝ + skewThetaPairing θ u.2 0 = 0 at h
        rw [inner_zero_right, skewThetaPairing_zero_right] at h
        simpa only [zero_sub, add_zero, neg_eq_zero] using h
      have hu₁ : u.1 = 0 := inner_self_eq_zero.mp <| by
        have h := hu (0, u.1)
        change ⟪u.1, u.1⟫_ℝ - ⟪u.2, (0 : ConfigPlane)⟫_ℝ + skewThetaPairing θ u.2 u.1 = 0 at h
        rw [hu₂, inner_zero_right, skewThetaPairing_zero_left] at h
        simpa only [sub_zero, add_zero] using h
      exact Prod.ext hu₁ hu₂
    · have hv₂ : v.2 = 0 := inner_self_eq_zero.mp <| by
        have h := hv (v.2, 0)
        change ⟪v.2, v.2⟫_ℝ - ⟪(0 : ConfigPlane), v.1⟫_ℝ + skewThetaPairing θ 0 v.2 = 0 at h
        rw [inner_zero_left, skewThetaPairing_zero_left] at h
        simpa only [sub_zero, add_zero] using h
      have hv₁ : v.1 = 0 := inner_self_eq_zero.mp <| by
        have h := hv (0, v.1)
        change ⟪(0 : ConfigPlane), v.2⟫_ℝ - ⟪v.1, v.1⟫_ℝ + skewThetaPairing θ v.1 v.2 = 0 at h
        rw [hv₂, inner_zero_left, skewThetaPairing_zero_right] at h
        simpa only [zero_sub, add_zero, neg_eq_zero] using h
      exact Prod.ext hv₁ hv₂

/-- Unfolded formula for `modifiedSymplecticForm`. -/
theorem modifiedSymplecticForm_def (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : PhaseSpace) :
    modifiedSymplecticForm θ u v =
      ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ + skewThetaPairing θ u.2 v.2 := by rfl

@[simp] theorem modifiedSymplecticForm_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : PhaseSpace) :
    modifiedSymplecticForm θ u v =
      ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ + skewThetaPairing θ u.2 v.2 := by rfl

/-- When `θᵀ = -θ`, `modifiedSymplecticForm θ u v` equals
`⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ + ⟪u.2, thetaShift θ v.2⟫_ℝ`. -/
theorem modifiedSymplecticForm_apply_inner_thetaShift {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (u v : PhaseSpace) :
    modifiedSymplecticForm θ u v =
      ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ + ⟪u.2, thetaShift θ v.2⟫_ℝ := by
  rw [modifiedSymplecticForm_apply, skewThetaPairing_eq_inner hθ]

/-- When `θᵀ = -θ`, `modifiedSymplecticForm θ u v` expands to the double-sum coordinate formula
(`dq^i ∧ dp_i + (1/2) θ^{ij} dp_i ∧ dp_j`, Eq. (6)). -/
theorem modifiedSymplecticForm_apply_of_transpose_eq_neg {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (u v : PhaseSpace) :
    modifiedSymplecticForm θ u v =
      ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ +
        ∑ i : Fin 2, ∑ j : Fin 2, θ i j * u.2.ofLp i * v.2.ofLp j := by
  rw [modifiedSymplecticForm_apply_inner_thetaShift hθ, inner_thetaShift_eq_sum]

/-- `(modifiedSymplecticForm θ).constSmooth` is symplectic on `PhaseSpace`. -/
theorem isSymplectic_modifiedSymplecticForm (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (modifiedSymplecticForm θ).constSmooth.IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth (modifiedSymplecticForm θ)

/-- Setting `θ = 0` recovers `TauCeti.stdSymplecticForm`. -/
@[simp] theorem modifiedSymplecticForm_zero : modifiedSymplecticForm 0 = stdSymplecticForm := by
  apply SymplecticForm.toBilinForm_injective
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  change modifiedSymplecticForm 0 u v = stdSymplecticForm u v
  rw [modifiedSymplecticForm_apply, stdSymplecticForm_apply, skewThetaPairing_def]; simp

/-- Limit `ϑ → 0` recovers `TauCeti.stdSymplecticForm` continuously (line 101). -/
theorem tendsto_modifiedSymplecticForm_zero (u v : PhaseSpace) :
    Filter.Tendsto (fun ϑ : ℝ ↦ modifiedSymplecticForm (skewMatrix2D ϑ) u v)
      (nhds 0) (nhds (stdSymplecticForm u v)) := by
  have hfun : (fun ϑ : ℝ ↦ modifiedSymplecticForm (skewMatrix2D ϑ) u v) =
      fun ϑ : ℝ ↦ stdSymplecticForm u v +
        ϑ * (u.2.ofLp 0 * v.2.ofLp 1 - v.2.ofLp 0 * u.2.ofLp 1) := by
    funext ϑ
    rw [modifiedSymplecticForm_apply, stdSymplecticForm_apply, skewThetaPairing_skewMatrix2D]
  rw [hfun]
  have hc : Continuous (fun ϑ : ℝ ↦ stdSymplecticForm u v +
      ϑ * (u.2.ofLp 0 * v.2.ofLp 1 - v.2.ofLp 0 * u.2.ofLp 1)) := by fun_prop
  simpa using hc.tendsto (0 : ℝ)

/-! ### Canonical group quantization exact sequence (Eq. (2)) -/

/-- Exactness of `0 → closedForms 0 → C^∞(PhaseSpace, ℝ) → symplecticVectorFields` (Eq. (2)). -/
theorem exact_phaseSpace_negHamiltonianₗ (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Function.Exact (closedForms 𝓘(ℝ, PhaseSpace) PhaseSpace 0).subtype
      (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)).negHamiltonianₗ :=
  (SymplecticForm.isNondegenerate_constSmooth
    (modifiedSymplecticForm θ)).exact_subtype_negHamiltonianₗ

/-- On connected `PhaseSpace`, the kernel of `negHamiltonianₗ` consists precisely of globally
constant `0`-forms (Eq. (2)). -/
theorem mem_ker_negHamiltonianₗ_iff_exists_const (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : SmoothForm 𝓘(ℝ, PhaseSpace) PhaseSpace ℝ 0) :
    φ ∈ LinearMap.ker
      (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)).negHamiltonianₗ ↔
      ∃ c : ℝ, ∀ x : PhaseSpace, φ.1 x 0 = c := by
  rw [SmoothTwoForm.IsNondegenerate.ker_negHamiltonianₗ, mem_closedForms_zero_iff,
    IsLocallyConstant.iff_is_const]
  exact ⟨fun h ↦ ⟨φ.1 0 0, fun x ↦ h x 0⟩, fun ⟨c, hc⟩ x y ↦ (hc x).trans (hc y).symm⟩

/-- Exactness of `C^∞(PhaseSpace, ℝ) → symplecticVectorFields → H¹_dR(PhaseSpace)` (Eq. (2)). -/
theorem exact_negHamiltonianₗ_interiorClass (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Function.Exact
      (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)).negHamiltonianₗ
      (modifiedSymplecticForm θ).constSmooth.interiorClass :=
  (SymplecticForm.isNondegenerate_constSmooth
    (modifiedSymplecticForm θ)).exact_negHamiltonianₗ_interiorClass

/-- Surjectivity of `interiorClass : symplecticVectorFields → H¹_dR(PhaseSpace)` (Eq. (2)). -/
theorem interiorClass_surjective_modifiedSymplecticForm (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Function.Surjective (modifiedSymplecticForm θ).constSmooth.interiorClass :=
  (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)).interiorClass_surjective

/-- Since `H¹_dR(PhaseSpace) = 0`, `negHamiltonianₗ` is surjective on `PhaseSpace`. -/
theorem negHamiltonianₗ_surjective_phaseSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Function.Surjective
      (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)).negHamiltonianₗ := by
  intro X
  have hzero : (modifiedSymplecticForm θ).constSmooth.interiorClass X = 0 :=
    (subsingleton_deRhamCohomology_normedSpace (E := PhaseSpace) 0).elim _ _
  exact (exact_negHamiltonianₗ_interiorClass θ X).mp hzero

/-! ### Phase-space translation action and infinitesimal generator (Eqs. (3), (7)) -/

/-- Phase-space translation `l_{(a, b)}(q, p) = (q + a, p - b)` on `PhaseSpace`. -/
def phaseTranslation (ab qp : PhaseSpace) : PhaseSpace := (qp.1 + ab.1, qp.2 - ab.2)

/-- Unfolded formula for `phaseTranslation`. -/
theorem phaseTranslation_def (ab qp : PhaseSpace) :
    phaseTranslation ab qp = (qp.1 + ab.1, qp.2 - ab.2) := by rfl

@[simp] theorem phaseTranslation_apply (ab qp : PhaseSpace) :
    phaseTranslation ab qp = (qp.1 + ab.1, qp.2 - ab.2) := by rfl

/-- Zero translation acts as the identity on `PhaseSpace`. -/
theorem phaseTranslation_zero (qp : PhaseSpace) : phaseTranslation 0 qp = qp := by
  simp [phaseTranslation]

/-- Composition law for phase-space translations. -/
theorem phaseTranslation_add (ab ab' qp : PhaseSpace) :
    phaseTranslation (ab + ab') qp = phaseTranslation ab (phaseTranslation ab' qp) := by
  refine Prod.ext ?_ ?_ <;> simp only [phaseTranslation_apply, Prod.fst_add, Prod.snd_add] <;> abel

/-- Effectiveness (faithfulness) of the translation action on `PhaseSpace`. -/
theorem phaseTranslation_eq_self_iff (ab : PhaseSpace) :
    (∀ qp : PhaseSpace, phaseTranslation ab qp = qp) ↔ ab = 0 := by
  refine ⟨fun h ↦ ?_, fun h qp ↦ h ▸ phaseTranslation_zero qp⟩
  have h0 : phaseTranslation ab 0 = 0 := h 0
  exact Prod.ext (by simpa [phaseTranslation] using congrArg Prod.fst h0)
    (neg_eq_zero.mp (by simpa [phaseTranslation] using congrArg Prod.snd h0))

/-- Smoothness of each phase-space translation `phaseTranslation ab`. -/
theorem contDiff_phaseTranslation (ab : PhaseSpace) : ContDiff ℝ ⊤ (phaseTranslation ab) := by
  have heq : phaseTranslation ab = fun qp : PhaseSpace ↦ qp + (ab.1, -ab.2) := by
    funext qp; exact Prod.ext rfl (sub_eq_add_neg qp.2 ab.2)
  rw [heq]; exact contDiff_id.add contDiff_const

/-- The Fréchet derivative of `phaseTranslation ab` at any point is the identity map. -/
@[simp] theorem fderiv_phaseTranslation (ab x : PhaseSpace) :
    fderiv ℝ (phaseTranslation ab) x = ContinuousLinearMap.id ℝ PhaseSpace := by
  have heq : phaseTranslation ab = fun qp : PhaseSpace ↦ qp + (ab.1, -ab.2) := by
    funext qp; exact Prod.ext rfl (sub_eq_add_neg qp.2 ab.2)
  rw [heq]
  exact (((ContinuousLinearMap.id ℝ PhaseSpace).hasFDerivAt (x := x)).add_const
    (ab.1, -ab.2)).fderiv

/-- `phaseTranslation ab` preserves `modifiedSymplecticForm θ` for every `θ` and `ab`. -/
theorem modifiedSymplecticForm_fderiv_phaseTranslation (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (ab x u v : PhaseSpace) :
    modifiedSymplecticForm θ (fderiv ℝ (phaseTranslation ab) x u)
        (fderiv ℝ (phaseTranslation ab) x v) = modifiedSymplecticForm θ u v := by
  simp [fderiv_phaseTranslation]

/-- Linear embedding sending `(A, B)` to `(A, -B)` (Eq. (7)). -/
def translationDir : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun ab := (ab.1, -ab.2)
  map_add' x y := Prod.ext rfl (neg_add x.2 y.2)
  map_smul' r x := Prod.ext rfl (by simp)

/-- Unfolded formula for `translationDir`. -/
theorem translationDir_def (ab : PhaseSpace) : translationDir ab = (ab.1, -ab.2) := by rfl

@[simp] theorem translationDir_apply (ab : PhaseSpace) :
    translationDir ab = (ab.1, -ab.2) := by rfl

/-- `translationDir` is injective. -/
theorem translationDir_injective : Function.Injective translationDir := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
  simp only [translationDir_apply, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.1 h.2

/-- Differentiating `t ↦ phaseTranslation (t • ab) s` at `t = 0` yields `translationDir ab`. -/
theorem hasDerivAt_phaseTranslation_smul (ab s : PhaseSpace) :
    HasDerivAt (fun t : ℝ ↦ phaseTranslation (t • ab) s) (translationDir ab) 0 := by
  let ψ : ℝ →L[ℝ] PhaseSpace := (ContinuousLinearMap.id ℝ ℝ).smulRight (translationDir ab)
  have heq : (fun t : ℝ ↦ phaseTranslation (t • ab) s) = fun t : ℝ ↦ ψ t + s := by
    funext t; refine Prod.ext (add_comm _ _) ?_
    change s.2 - t • ab.2 = t • (-ab.2) + s.2; rw [smul_neg, sub_eq_add_neg, add_comm]
  rw [heq]
  have hψ : HasDerivAt ψ (translationDir ab) 0 := by
    simpa [ψ] using (ψ.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  exact hψ.add_const s

/-- Differentiating `t ↦ phaseTranslation ((-t) • (-ab)) s` at `t = 0` yields `translationDir ab`
(Eqs. (3), (7)). -/
theorem hasDerivAt_phaseTranslation_neg_smul_neg (ab s : PhaseSpace) :
    HasDerivAt (fun t : ℝ ↦ phaseTranslation ((-t) • (-ab)) s) (translationDir ab) 0 := by
  simpa [neg_smul, smul_neg, neg_neg] using hasDerivAt_phaseTranslation_smul ab s

/-- Scoped trivial Lie bracket on `PhaseSpace` as an abelian Lie algebra. -/
scoped instance instBracketPhaseSpace : Bracket PhaseSpace PhaseSpace := ⟨fun _ _ ↦ 0⟩

/-- Scoped abelian `LieRing` structure on `PhaseSpace`. -/
scoped instance instLieRingPhaseSpace : LieRing PhaseSpace where
  add_lie _ _ _ := by simp [Bracket.bracket]
  lie_add _ _ _ := by simp [Bracket.bracket]
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp [Bracket.bracket]

/-- Scoped abelian `LieAlgebra ℝ` structure on `PhaseSpace`. -/
scoped instance instLieAlgebraPhaseSpace : LieAlgebra ℝ PhaseSpace where
  lie_smul _ _ _ := by simp [Bracket.bracket]

/-- Scoped `IsLieAbelian` instance on `PhaseSpace`. -/
scoped instance instIsLieAbelianPhaseSpace : IsLieAbelian PhaseSpace := ⟨fun _ _ ↦ rfl⟩

@[simp] theorem phaseSpace_bracket_eq_zero (x y : PhaseSpace) : ⁅x, y⁆ = 0 := by rfl

/-- Infinitesimal translation action of `PhaseSpace` on itself (Eq. (7)). -/
noncomputable def translationInfinitesimalAction :
    InfinitesimalAction PhaseSpace 𝓘(ℝ, PhaseSpace) PhaseSpace :=
  InfinitesimalAction.translation translationDir

@[simp] theorem translationInfinitesimalAction_apply (ab qp : PhaseSpace) :
    translationInfinitesimalAction ab qp = translationDir ab := by
  rw [translationInfinitesimalAction, InfinitesimalAction.translation_apply]

/-! ### Contraction observable and Discrepancy E1 (Eqs. (4), (8), (9)) -/

/-- Exact contraction observable `P_θ^{(A,B)}(q, p) = ⟨A, p⟩ + ⟨B, q⟩ - skewThetaPairing θ B p`
satisfying `ξ^{(A,B)} ⌟ Ω_θ = d P_θ^{(A,B)}` (Eq. (8)). -/
noncomputable def contractionObservable (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (AB qp : PhaseSpace) : ℝ :=
  ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1⟫_ℝ - skewThetaPairing θ AB.2 qp.2

/-- Unfolded formula for `contractionObservable`. -/
theorem contractionObservable_def (θ : Matrix (Fin 2) (Fin 2) ℝ) (AB qp : PhaseSpace) :
    contractionObservable θ AB qp =
      ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1⟫_ℝ - skewThetaPairing θ AB.2 qp.2 := by rfl

/-- When `θᵀ = -θ`, `contractionObservable θ AB qp = ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1 - θ qp.2⟫_ℝ`. -/
theorem contractionObservable_eq_of_transpose_eq_neg {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (AB qp : PhaseSpace) :
    contractionObservable θ AB qp = ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1 - thetaShift θ qp.2⟫_ℝ := by
  rw [contractionObservable_def, skewThetaPairing_eq_inner hθ, inner_sub_right]; ring

/-- `contractionObservable θ AB qp` equals `(modifiedSymplecticForm θ).translationMomentMap`. -/
theorem contractionObservable_eq_translationMomentMap (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (AB qp : PhaseSpace) :
    contractionObservable θ AB qp =
      (modifiedSymplecticForm θ).translationMomentMap translationDir qp AB := by
  rw [SymplecticForm.translationMomentMap_apply, modifiedSymplecticForm_apply, translationDir_apply]
  change ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1⟫_ℝ - skewThetaPairing θ AB.2 qp.2 =
    ⟪AB.1, qp.2⟫_ℝ - ⟪-AB.2, qp.1⟫_ℝ + skewThetaPairing θ (-AB.2) qp.2
  have hskew : skewThetaPairing θ (-AB.2) qp.2 = -skewThetaPairing θ AB.2 qp.2 := by
    simpa [neg_one_smul] using skewThetaPairing_smul_left θ (-1) AB.2 qp.2
  rw [inner_neg_left, hskew]; ring

/-- `(modifiedSymplecticForm θ).translationMomentMap translationDir` is a moment map for
`translationInfinitesimalAction`. -/
theorem isMomentMap_contractionObservable (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (modifiedSymplecticForm θ).constSmooth.IsMomentMap translationInfinitesimalAction
      (fun qp ↦ (modifiedSymplecticForm θ).translationMomentMap translationDir qp) :=
  (modifiedSymplecticForm θ).isMomentMap_translationMomentMap translationDir

private theorem fderiv_eq_clm {f : PhaseSpace → ℝ} (φ : PhaseSpace →L[ℝ] ℝ)
    (hf : ∀ x, f x = φ x) (qp v : PhaseSpace) : fderiv ℝ f qp v = φ v := by
  have heq : f = φ := funext hf; rw [heq, ContinuousLinearMap.fderiv]

/-- Exact contraction identity `Ω_θ(ξ^{(A,B)}, v) = d(contractionObservable θ (A,B))_qp(v)`
(Eqs. (4), (8)). -/
theorem modifiedSymplecticForm_translationDir_eq_fderiv (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (AB qp v : PhaseSpace) :
    modifiedSymplecticForm θ (translationDir AB) v =
      fderiv ℝ (contractionObservable θ AB) qp v := by
  let φ : PhaseSpace →L[ℝ] ℝ :=
    (modifiedSymplecticForm θ).toBilinForm.toContinuousBilinearMap (translationDir AB)
  symm; refine fderiv_eq_clm φ (fun x ↦ ?_) qp v
  rw [contractionObservable_eq_translationMomentMap θ AB x,
    SymplecticForm.translationMomentMap_apply]; rfl

/-- The literal observable `f^{(A,B)} = A·p + B·(q - (1/2) θ p)` written in Eq. (9). -/
noncomputable def paperObservableEq9 (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (AB qp : PhaseSpace) : ℝ :=
  ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1 - (1 / 2 : ℝ) • thetaShift θ qp.2⟫_ℝ

/-- Unfolded formula for `paperObservableEq9`. -/
theorem paperObservableEq9_def (θ : Matrix (Fin 2) (Fin 2) ℝ) (AB qp : PhaseSpace) :
    paperObservableEq9 θ AB qp =
      ⟪AB.1, qp.2⟫_ℝ + ⟪AB.2, qp.1 - (1 / 2 : ℝ) • thetaShift θ qp.2⟫_ℝ := by rfl

private theorem fderiv_paperObservableEq9 (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (AB qp v : PhaseSpace) :
    fderiv ℝ (paperObservableEq9 θ AB) qp v =
      ⟪AB.1, v.2⟫_ℝ + ⟪AB.2, v.1 - (1 / 2 : ℝ) • thetaShift θ v.2⟫_ℝ := by
  let φ : PhaseSpace →L[ℝ] ℝ :=
    ((innerSL ℝ AB.1).comp (ContinuousLinearMap.snd ℝ ConfigPlane ConfigPlane)) +
      ((innerSL ℝ AB.2).comp ((ContinuousLinearMap.fst ℝ ConfigPlane ConfigPlane) -
        ((1 / 2 : ℝ) • (thetaShift θ).comp (ContinuousLinearMap.snd ℝ ConfigPlane ConfigPlane))))
  rw [fderiv_eq_clm φ (fun x ↦ by
    simp [φ, paperObservableEq9, innerSL_apply_apply, inner_sub_right, real_inner_smul_right])]
  simp [φ, innerSL_apply_apply, inner_sub_right, real_inner_smul_right]

/-- Discrepancy E1 counterexample: at `θ = skewMatrix2D 1`, `AB = (0, e₀)`, `v = (0, e₁)`, the
literal Eq. (9) observable fails `Ω_θ(ξ^{(A,B)}, v) = df^{(A,B)}(v)` (`-1 ≠ -1/2`). -/
theorem paperObservableEq9_contraction_counterexample :
    modifiedSymplecticForm (skewMatrix2D 1) (translationDir (0, stdBasisVec 0))
        (0, stdBasisVec 1) ≠
      fderiv ℝ (paperObservableEq9 (skewMatrix2D 1) (0, stdBasisVec 0)) 0
        (0, stdBasisVec 1) := by
  rw [fderiv_paperObservableEq9,
    modifiedSymplecticForm_apply_inner_thetaShift (transpose_skewMatrix2D 1)]
  simp only [translationDir_apply, inner_zero_left, zero_sub, inner_neg_left,
    inner_stdBasisVec_left, inner_thetaShift_eq_sum, Fin.sum_univ_two, stdBasisVec_apply,
    skewMatrix2D_zero_zero, skewMatrix2D_zero_one, skewMatrix2D_one_zero,
    skewMatrix2D_one_one, one_div]
  norm_num

/-- Scaled repair of Discrepancy E1: when `θᵀ = -θ`, `paperObservableEq9 θ` contracts with
`modifiedSymplecticForm ((1/2) • θ)`. -/
theorem modifiedSymplecticForm_half_translationDir_eq_fderiv_paperObservableEq9
    {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (AB qp v : PhaseSpace) :
    modifiedSymplecticForm ((1 / 2 : ℝ) • θ) (translationDir AB) v =
      fderiv ℝ (paperObservableEq9 θ AB) qp v := by
  have hθ' : ((1 / 2 : ℝ) • θ)ᵀ = -((1 / 2 : ℝ) • θ) := by
    rw [Matrix.transpose_smul, hθ, smul_neg]
  rw [modifiedSymplecticForm_apply_inner_thetaShift hθ', fderiv_paperObservableEq9]
  simp only [translationDir_apply, inner_neg_left, thetaShift_smul_matrix,
    FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right, inner_sub_right]
  ring

/-! ### Modified Poisson brackets and Bopp shift (Eqs. (10)–(13)) -/

/-- `q`-gradient vector in `ConfigPlane` with `i`-th coordinate `∂_{q^i} F(qp)`. -/
noncomputable def qGrad (F : PhaseSpace → ℝ) (qp : PhaseSpace) : ConfigPlane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ fderiv ℝ F qp (stdBasisVec i, 0)

/-- `p`-gradient vector in `ConfigPlane` with `i`-th coordinate `∂_{p_i} F(qp)`. -/
noncomputable def pGrad (F : PhaseSpace → ℝ) (qp : PhaseSpace) : ConfigPlane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ fderiv ℝ F qp (0, stdBasisVec i)

@[simp] theorem qGrad_apply (F : PhaseSpace → ℝ) (qp : PhaseSpace) (i : Fin 2) :
    (qGrad F qp).ofLp i = fderiv ℝ F qp (stdBasisVec i, 0) := by rfl

@[simp] theorem pGrad_apply (F : PhaseSpace → ℝ) (qp : PhaseSpace) (i : Fin 2) :
    (pGrad F qp).ofLp i = fderiv ℝ F qp (0, stdBasisVec i) := by rfl

private theorem fderiv_phaseSpace_eq_inner (F : PhaseSpace → ℝ) (qp v : PhaseSpace) :
    fderiv ℝ F qp v = ⟪qGrad F qp, v.1⟫_ℝ + ⟪pGrad F qp, v.2⟫_ℝ := by
  have hv : v =
      (v.1.ofLp 0 • (stdBasisVec 0, (0 : ConfigPlane)) +
        v.1.ofLp 1 • (stdBasisVec 1, (0 : ConfigPlane))) +
      (v.2.ofLp 0 • ((0 : ConfigPlane), stdBasisVec 0) +
        v.2.ofLp 1 • ((0 : ConfigPlane), stdBasisVec 1)) := by
    ext i <;> fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [inner_configPlane_eq, inner_configPlane_eq]; simp only [qGrad_apply, pGrad_apply]; ring

/-- Explicit coordinate formula for `(modifiedSymplecticForm θ).hamiltonianVectorField F qp`
when `θᵀ = -θ`: `X_F = (∇_p F - θ(∇_q F), -∇_q F)`. -/
theorem hamiltonianVectorField_modifiedSymplecticForm {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (F : PhaseSpace → ℝ) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).hamiltonianVectorField F qp =
      (pGrad F qp - thetaShift θ (qGrad F qp), -qGrad F qp) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  rw [modifiedSymplecticForm_apply_inner_thetaShift hθ, fderiv_phaseSpace_eq_inner]
  have hskew : ⟪thetaShift θ (qGrad F qp), v.2⟫_ℝ = -⟪qGrad F qp, thetaShift θ v.2⟫_ℝ := by
    rw [real_inner_comm, inner_thetaShift_skew hθ]
  simp only [inner_sub_left, inner_neg_left, hskew]; ring

/-- Explicit coordinate formula for `(modifiedSymplecticForm θ).poissonBracket F G qp` when
`θᵀ = -θ`. -/
theorem poissonBracket_modifiedSymplecticForm {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (F G : PhaseSpace → ℝ) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).poissonBracket F G qp =
      ∑ i : Fin 2, (fderiv ℝ F qp (stdBasisVec i, 0) * fderiv ℝ G qp (0, stdBasisVec i) -
          fderiv ℝ F qp (0, stdBasisVec i) * fderiv ℝ G qp (stdBasisVec i, 0)) -
        ∑ i : Fin 2, ∑ j : Fin 2,
          θ i j * fderiv ℝ F qp (stdBasisVec i, 0) * fderiv ℝ G qp (stdBasisVec j, 0) := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_modifiedSymplecticForm hθ,
    fderiv_phaseSpace_eq_inner]
  simp only [inner_sub_right, inner_neg_right, inner_configPlane_eq, thetaShift_apply,
    Fin.sum_univ_two, qGrad_apply, pGrad_apply]
  ring

/-- The modified Poisson bracket written in Eq. (10), corresponding to `Ω_{-(1/2)θ}`. -/
noncomputable def paperPoissonBracketEq10 (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (F G : PhaseSpace → ℝ) (qp : PhaseSpace) : ℝ :=
  (modifiedSymplecticForm (-(1 / 2 : ℝ) • θ)).poissonBracket F G qp

/-- Unfolded definition of `paperPoissonBracketEq10`. -/
theorem paperPoissonBracketEq10_def (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (F G : PhaseSpace → ℝ) (qp : PhaseSpace) :
    paperPoissonBracketEq10 θ F G qp =
      (modifiedSymplecticForm (-(1 / 2 : ℝ) • θ)).poissonBracket F G qp := by rfl

/-- Coordinate formula for `paperPoissonBracketEq10` matching Eq. (10) when `θᵀ = -θ`. -/
theorem paperPoissonBracketEq10_eq {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (F G : PhaseSpace → ℝ) (qp : PhaseSpace) :
    paperPoissonBracketEq10 θ F G qp =
      ∑ i : Fin 2, (fderiv ℝ F qp (stdBasisVec i, 0) * fderiv ℝ G qp (0, stdBasisVec i) -
          fderiv ℝ F qp (0, stdBasisVec i) * fderiv ℝ G qp (stdBasisVec i, 0)) +
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          θ i j * fderiv ℝ F qp (stdBasisVec i, 0) * fderiv ℝ G qp (stdBasisVec j, 0) := by
  have hθ' : (-(1 / 2 : ℝ) • θ)ᵀ = -(-(1 / 2 : ℝ) • θ) := by
    rw [Matrix.transpose_smul, hθ, smul_neg]
  rw [paperPoissonBracketEq10_def, poissonBracket_modifiedSymplecticForm hθ']
  simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring

/-- Skew-symmetry of `(modifiedSymplecticForm η).poissonBracket` for every `η`. -/
theorem poissonBracket_modifiedSymplecticForm_skew (η : Matrix (Fin 2) (Fin 2) ℝ)
    (F G : PhaseSpace → ℝ) (qp : PhaseSpace) :
    (modifiedSymplecticForm η).poissonBracket F G qp =
      -(modifiedSymplecticForm η).poissonBracket G F qp :=
  (SymplecticForm.neg_poissonBracket (modifiedSymplecticForm η) F G qp).symm

/-- Left Leibniz product rule for `(modifiedSymplecticForm η).poissonBracket` (line 128). -/
theorem poissonBracket_modifiedSymplecticForm_mul_left (η : Matrix (Fin 2) (Fin 2) ℝ)
    {F G H : PhaseSpace → ℝ} {qp : PhaseSpace}
    (hF : DifferentiableAt ℝ F qp) (hG : DifferentiableAt ℝ G qp) :
    (modifiedSymplecticForm η).poissonBracket (F * G) H qp =
      F qp * (modifiedSymplecticForm η).poissonBracket G H qp +
        G qp * (modifiedSymplecticForm η).poissonBracket F H qp := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_eq_fderiv,
    SymplecticForm.poissonBracket_eq_fderiv, fderiv_mul hF hG, add_apply, smul_apply, smul_apply]
  simp only [smul_eq_mul]

/-- Right Leibniz product rule for `(modifiedSymplecticForm η).poissonBracket` (line 128). -/
theorem poissonBracket_modifiedSymplecticForm_mul_right (η : Matrix (Fin 2) (Fin 2) ℝ)
    {F G H : PhaseSpace → ℝ} {qp : PhaseSpace}
    (hG : DifferentiableAt ℝ G qp) (hH : DifferentiableAt ℝ H qp) :
    (modifiedSymplecticForm η).poissonBracket F (G * H) qp =
      G qp * (modifiedSymplecticForm η).poissonBracket F H qp +
        H qp * (modifiedSymplecticForm η).poissonBracket F G qp := by
  rw [poissonBracket_modifiedSymplecticForm_skew,
    poissonBracket_modifiedSymplecticForm_mul_left η hG hH,
    poissonBracket_modifiedSymplecticForm_skew η H F,
    poissonBracket_modifiedSymplecticForm_skew η G F]; ring

/-- Jacobi identity for `(modifiedSymplecticForm η).poissonBracket` on `C²` observables
(line 128). -/
theorem poissonBracket_modifiedSymplecticForm_jacobi (η : Matrix (Fin 2) (Fin 2) ℝ)
    {F G H : PhaseSpace → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H) (qp : PhaseSpace) :
    (modifiedSymplecticForm η).poissonBracket F
        ((modifiedSymplecticForm η).poissonBracket G H) qp +
      (modifiedSymplecticForm η).poissonBracket G
        ((modifiedSymplecticForm η).poissonBracket H F) qp +
      (modifiedSymplecticForm η).poissonBracket H
        ((modifiedSymplecticForm η).poissonBracket F G) qp = 0 := by
  have hnd := SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm η)
  have hcl := SymplecticForm.isClosed_constSmooth (modifiedSymplecticForm η)
  simpa only [SymplecticForm.poissonBracket_constSmooth] using
    hnd.poissonBracket_jacobi hcl hF.contMDiff hG.contMDiff hH.contMDiff qp

/-- Classical Bopp shift `(q, p) ↦ (q - (1/2) θ p, p)` (Eqs. (11)–(12)). -/
noncomputable def boppShift (θ : Matrix (Fin 2) (Fin 2) ℝ) : PhaseSpace ≃L[ℝ] PhaseSpace where
  toFun qp := (qp.1 - (1 / 2 : ℝ) • thetaShift θ qp.2, qp.2)
  invFun qp' := (qp'.1 + (1 / 2 : ℝ) • thetaShift θ qp'.2, qp'.2)
  left_inv qp := by ext <;> simp
  right_inv qp' := by ext <;> simp
  map_add' x y := Prod.ext (by simp [sub_eq_add_neg]; abel) rfl
  map_smul' r x := Prod.ext (by
    change (r • x.1 - (1 / 2 : ℝ) • thetaShift θ (r • x.2)) =
      r • (x.1 - (1 / 2 : ℝ) • thetaShift θ x.2)
    rw [map_smul, smul_sub, smul_comm (1 / 2 : ℝ) r]) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Unfolded formula for `boppShift`. -/
theorem boppShift_def (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp : PhaseSpace) :
    boppShift θ qp = (qp.1 - (1 / 2 : ℝ) • thetaShift θ qp.2, qp.2) := by rfl

@[simp] theorem boppShift_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp : PhaseSpace) :
    boppShift θ qp = (qp.1 - (1 / 2 : ℝ) • thetaShift θ qp.2, qp.2) := by rfl

@[simp] theorem boppShift_symm_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp' : PhaseSpace) :
    (boppShift θ).symm qp' = (qp'.1 + (1 / 2 : ℝ) • thetaShift θ qp'.2, qp'.2) := by rfl

/-- Darboux pullback property: `boppShift θ` pulls `TauCeti.stdSymplecticForm` back to
`modifiedSymplecticForm θ`. -/
theorem stdSymplecticForm_boppShift (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : PhaseSpace) :
    stdSymplecticForm (boppShift θ u) (boppShift θ v) = modifiedSymplecticForm θ u v := by
  rw [stdSymplecticForm_apply, modifiedSymplecticForm_apply, skewThetaPairing_def,
    boppShift_apply, boppShift_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (thetaShift θ u.2) v.2]; ring

/-- `boppShift θ` is a linear symplectomorphism from `(PhaseSpace, modifiedSymplecticForm θ)` to
`(PhaseSpace, TauCeti.stdSymplecticForm)`. -/
theorem isSymplectomorphism_boppShift (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    SymplecticForm.IsSymplectomorphism (modifiedSymplecticForm θ) stdSymplecticForm
      (boppShift θ).toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff.mpr (stdSymplecticForm_boppShift θ)

/-- `boppShift θ` conjugates Hamiltonian vector fields of `G ∘ boppShift θ` under
`modifiedSymplecticForm θ` to Hamiltonian vector fields of `G` under `stdSymplecticForm`. -/
theorem boppShift_hamiltonianVectorField (θ : Matrix (Fin 2) (Fin 2) ℝ) {G : PhaseSpace → ℝ}
    {qp : PhaseSpace} (hG : DifferentiableAt ℝ G (boppShift θ qp)) :
    boppShift θ ((modifiedSymplecticForm θ).hamiltonianVectorField
        (fun x ↦ G (boppShift θ x)) qp) =
      stdSymplecticForm.hamiltonianVectorField G (boppShift θ qp) := by
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  obtain ⟨u, rfl⟩ := (boppShift θ).surjective v
  rw [stdSymplecticForm_boppShift, SymplecticForm.apply_hamiltonianVectorField]
  have hcomp : HasFDerivAt (fun x : PhaseSpace ↦ G (boppShift θ x))
      ((fderiv ℝ G (boppShift θ qp)).comp (boppShift θ : PhaseSpace →L[ℝ] PhaseSpace)) qp :=
    hG.hasFDerivAt.comp qp (boppShift θ).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- The `i`-th Bopp-shifted position coordinate `q'^i = q^i - (1/2) (θ p)^i` (Eq. (11)). -/
noncomputable def boppPos (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (qp : PhaseSpace) : ℝ :=
  (boppShift θ qp).1.ofLp i

/-- The `i`-th momentum coordinate `p'_i = p_i` (Eq. (12)). -/
noncomputable def boppMom (i : Fin 2) (qp : PhaseSpace) : ℝ := qp.2.ofLp i

/-- The `i`-th full-contraction position coordinate `q^i - (θ p)^i` associated to `Ω_θ`. -/
noncomputable def shiftedPos (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (qp : PhaseSpace) : ℝ :=
  (qp.1 - thetaShift θ qp.2).ofLp i

@[simp] theorem boppPos_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (qp : PhaseSpace) :
    boppPos θ i qp = qp.1.ofLp i - (1 / 2 : ℝ) * ∑ j : Fin 2, θ i j * qp.2.ofLp j := by
  simp [boppPos]

@[simp] theorem boppMom_apply (i : Fin 2) (qp : PhaseSpace) :
    boppMom i qp = qp.2.ofLp i := by rfl

@[simp] theorem shiftedPos_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (qp : PhaseSpace) :
    shiftedPos θ i qp = qp.1.ofLp i - ∑ j : Fin 2, θ i j * qp.2.ofLp j := by
  simp [shiftedPos]

private theorem fderiv_boppPos (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (qp v : PhaseSpace) :
    fderiv ℝ (boppPos θ i) qp v =
      v.1.ofLp i - (1 / 2 : ℝ) * ∑ j : Fin 2, θ i j * v.2.ofLp j := by
  let φ : PhaseSpace →L[ℝ] ℝ := (innerSL ℝ (stdBasisVec i)).comp
    ((ContinuousLinearMap.fst ℝ ConfigPlane ConfigPlane) -
      ((1 / 2 : ℝ) • (thetaShift θ).comp (ContinuousLinearMap.snd ℝ ConfigPlane ConfigPlane)))
  rw [fderiv_eq_clm φ (fun x ↦ by simp [φ, boppPos, innerSL_apply_apply])]
  simp [φ, innerSL_apply_apply]

private theorem fderiv_boppMom (i : Fin 2) (qp v : PhaseSpace) :
    fderiv ℝ (boppMom i) qp v = v.2.ofLp i := by
  let φ : PhaseSpace →L[ℝ] ℝ :=
    (innerSL ℝ (stdBasisVec i)).comp (ContinuousLinearMap.snd ℝ ConfigPlane ConfigPlane)
  rw [fderiv_eq_clm φ (fun x ↦ by simp [φ, boppMom, innerSL_apply_apply])]
  simp [φ, innerSL_apply_apply]

private theorem fderiv_shiftedPos (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (qp v : PhaseSpace) :
    fderiv ℝ (shiftedPos θ i) qp v = v.1.ofLp i - ∑ j : Fin 2, θ i j * v.2.ofLp j := by
  let φ : PhaseSpace →L[ℝ] ℝ := (innerSL ℝ (stdBasisVec i)).comp
    ((ContinuousLinearMap.fst ℝ ConfigPlane ConfigPlane) -
      ((thetaShift θ).comp (ContinuousLinearMap.snd ℝ ConfigPlane ConfigPlane)))
  rw [fderiv_eq_clm φ (fun x ↦ by simp [φ, shiftedPos, innerSL_apply_apply])]
  simp [φ, innerSL_apply_apply]

private theorem fderiv_boppPos_q (θ : Matrix (Fin 2) (Fin 2) ℝ) (i a : Fin 2) (qp : PhaseSpace) :
    fderiv ℝ (boppPos θ i) qp (stdBasisVec a, 0) = if i = a then 1 else 0 := by
  rw [fderiv_boppPos]; simp [stdBasisVec_apply]

private theorem fderiv_boppPos_p (θ : Matrix (Fin 2) (Fin 2) ℝ) (i a : Fin 2) (qp : PhaseSpace) :
    fderiv ℝ (boppPos θ i) qp (0, stdBasisVec a) = -(1 / 2 : ℝ) * θ i a := by
  rw [fderiv_boppPos]; fin_cases a <;> simp [stdBasisVec_apply]

private theorem fderiv_boppMom_q (i a : Fin 2) (qp : PhaseSpace) :
    fderiv ℝ (boppMom i) qp (stdBasisVec a, 0) = 0 := by rw [fderiv_boppMom]; rfl

private theorem fderiv_boppMom_p (i a : Fin 2) (qp : PhaseSpace) :
    fderiv ℝ (boppMom i) qp (0, stdBasisVec a) = if i = a then 1 else 0 := by
  rw [fderiv_boppMom]; simp [stdBasisVec_apply]

private theorem fderiv_shiftedPos_q (θ : Matrix (Fin 2) (Fin 2) ℝ) (i a : Fin 2) (qp : PhaseSpace) :
    fderiv ℝ (shiftedPos θ i) qp (stdBasisVec a, 0) = if i = a then 1 else 0 := by
  rw [fderiv_shiftedPos]; simp [stdBasisVec_apply]

private theorem fderiv_shiftedPos_p (θ : Matrix (Fin 2) (Fin 2) ℝ) (i a : Fin 2) (qp : PhaseSpace) :
    fderiv ℝ (shiftedPos θ i) qp (0, stdBasisVec a) = -θ i a := by
  rw [fderiv_shiftedPos]; fin_cases a <;> simp [stdBasisVec_apply]

/-- Discrepancy E2 counterexample 1: `paperPoissonBracketEq10` on `boppPos θ 0` and
`boppPos θ 1` at `θ = skewMatrix2D 1` equals `3/2 ≠ θ 0 1` (`= 1`). -/
theorem paperPoissonBracketEq10_boppPos_counterexample :
    paperPoissonBracketEq10 (skewMatrix2D 1) (boppPos (skewMatrix2D 1) 0)
        (boppPos (skewMatrix2D 1) 1) 0 = 3 / 2 ∧
      paperPoissonBracketEq10 (skewMatrix2D 1) (boppPos (skewMatrix2D 1) 0)
          (boppPos (skewMatrix2D 1) 1) 0 ≠ (skewMatrix2D 1) 0 1 := by
  rw [paperPoissonBracketEq10_eq (transpose_skewMatrix2D 1)]
  simp only [Fin.sum_univ_two, fderiv_boppPos_q, fderiv_boppPos_p, skewMatrix2D_zero_zero,
    skewMatrix2D_zero_one, skewMatrix2D_one_zero, skewMatrix2D_one_one]; norm_num

/-- Discrepancy E2 counterexample 2: `(modifiedSymplecticForm θ).poissonBracket` on `boppPos θ 0`
and `boppPos θ 1` at `θ = skewMatrix2D 1` equals `0 ≠ θ 0 1` (`= 1`). -/
theorem modifiedSymplecticForm_boppPos_counterexample :
    (modifiedSymplecticForm (skewMatrix2D 1)).poissonBracket (boppPos (skewMatrix2D 1) 0)
        (boppPos (skewMatrix2D 1) 1) 0 = 0 ∧
      (modifiedSymplecticForm (skewMatrix2D 1)).poissonBracket (boppPos (skewMatrix2D 1) 0)
          (boppPos (skewMatrix2D 1) 1) 0 ≠ (skewMatrix2D 1) 0 1 := by
  rw [poissonBracket_modifiedSymplecticForm (transpose_skewMatrix2D 1)]
  simp only [Fin.sum_univ_two, fderiv_boppPos_q, fderiv_boppPos_p, skewMatrix2D_zero_zero,
    skewMatrix2D_zero_one, skewMatrix2D_one_zero, skewMatrix2D_one_one]; norm_num

/-- Sharp Repair A of Eq. (13) (`Ω_θ` bracket on `shiftedPos θ`):
`{q^i - (θ p)^i, q^j - (θ p)^j}_{Ω_θ} = θ^{ij}`. -/
theorem poissonBracket_modifiedSymplecticForm_shiftedPos_shiftedPos
    {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (i j : Fin 2) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).poissonBracket (shiftedPos θ i) (shiftedPos θ j) qp = θ i j := by
  rw [poissonBracket_modifiedSymplecticForm hθ]
  simp only [Fin.sum_univ_two, fderiv_shiftedPos_q, fderiv_shiftedPos_p]
  rw [eq_skewMatrix2D_of_transpose_eq_neg hθ]; fin_cases i <;> fin_cases j <;> simp

/-- Sharp Repair A of Eq. (13) (`Ω_θ` bracket on `boppMom`): `{p_i, p_j}_{Ω_θ} = 0`. -/
theorem poissonBracket_modifiedSymplecticForm_boppMom_boppMom
    {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (i j : Fin 2) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).poissonBracket (boppMom i) (boppMom j) qp = 0 := by
  rw [poissonBracket_modifiedSymplecticForm hθ]; simp [fderiv_boppMom_q]

/-- Sharp Repair A of Eq. (13) (`Ω_θ` bracket between `shiftedPos θ` and `boppMom`):
`{q^i - (θ p)^i, p_j}_{Ω_θ} = δ^i_j`. -/
theorem poissonBracket_modifiedSymplecticForm_shiftedPos_boppMom
    {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (i j : Fin 2) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).poissonBracket (shiftedPos θ i) (boppMom j) qp =
      if i = j then 1 else 0 := by
  rw [poissonBracket_modifiedSymplecticForm hθ]
  simp only [Fin.sum_univ_two, fderiv_shiftedPos_q, fderiv_shiftedPos_p,
    fderiv_boppMom_q, fderiv_boppMom_p]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Sharp Repair B of Eq. (13) (standard symplectic bracket on Bopp-shifted coordinates):
`{q'^i, q'^j}_{ω₀} = θ^{ij}`. -/
theorem poissonBracket_stdSymplecticForm_boppPos_boppPos
    {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (i j : Fin 2) (qp : PhaseSpace) :
    stdSymplecticForm.poissonBracket (boppPos θ i) (boppPos θ j) qp = θ i j := by
  rw [← modifiedSymplecticForm_zero, poissonBracket_modifiedSymplecticForm (by simp)]
  simp only [Fin.sum_univ_two, fderiv_boppPos_q, fderiv_boppPos_p]
  rw [eq_skewMatrix2D_of_transpose_eq_neg hθ]
  fin_cases i <;> fin_cases j
  · simp
  · simp; ring
  · simp; ring
  · simp

/-- Sharp Repair B of Eq. (13) (standard symplectic bracket on `boppMom`):
`{p'_i, p'_j}_{ω₀} = 0`. -/
theorem poissonBracket_stdSymplecticForm_boppMom_boppMom (i j : Fin 2) (qp : PhaseSpace) :
    stdSymplecticForm.poissonBracket (boppMom i) (boppMom j) qp = 0 := by
  rw [← modifiedSymplecticForm_zero, poissonBracket_modifiedSymplecticForm (by simp)]
  simp [fderiv_boppMom_q]

/-- Sharp Repair B of Eq. (13) (standard symplectic bracket between `boppPos` and `boppMom`):
`{q'^i, p'_j}_{ω₀} = δ^i_j`. -/
theorem poissonBracket_stdSymplecticForm_boppPos_boppMom (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) (qp : PhaseSpace) :
    stdSymplecticForm.poissonBracket (boppPos θ i) (boppMom j) qp =
      if i = j then 1 else 0 := by
  rw [← modifiedSymplecticForm_zero, poissonBracket_modifiedSymplecticForm (by simp)]
  simp only [Fin.sum_univ_two, fderiv_boppPos_q, fderiv_boppPos_p,
    fderiv_boppMom_q, fderiv_boppMom_p]
  fin_cases i <;> fin_cases j <;> norm_num

end Papers.arxiv_1802_02330

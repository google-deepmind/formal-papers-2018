module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Hubert Rams, Markus Schöberl,
   "Application of Symmetry Groups to the Observability Analysis of Partial Differential
   Equations", arXiv:1804.01717 (v1), https://arxiv.org/abs/1804.01717. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_01717.Observability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Linear PDE Systems and Superposition Symmetry Groups

Specialization of the geometric symmetry-group observability framework to linear time-invariant
second-order PDE systems on `[0, 1] × T` with linear boundary conditions, linear point output,
linearity of solutions and output trajectories, and Remark 2 (superposition symmetry group),
under standard Lean axioms.

## Main declarations

- Systems & regularity: `LinearPDESystem`, `LinearPDESystem.toNonlinearOutputPDESystem`,
  `LinearPDESystem.IsSmooth`, `LinearPDESystem.IsRegularBC`,
  `LinearPDESystem.toNonlinearOutputPDESystem_isSmooth`,
  `LinearPDESystem.toNonlinearOutputPDESystem_isRegularBC`.
- Homogeneous solutions & linearity: `LinearPDESystem.IsHomogeneousPDESolution`,
  `LinearPDESystem.isHomogeneousPDESolution_iff_isPDESolution`, `LinearPDESystem.linearOutput`,
  `LinearPDESystem.isPDEOnlySolution_linear_comb`, `LinearPDESystem.isPDESolution_linear_comb`,
  `LinearPDESystem.outputTraj_linear_comb`, `LinearPDESystem.hasInitialAndInput_linear_comb`,
  `LinearPDESystem.isHomogeneousPDESolution_sub_of_same_input`,
  `LinearPDESystem.isHomogeneousPDESolution_linear_comb`,
  `LinearPDESystem.linearOutput_linear_comb`.
- Superposition symmetry (Remark 2): `superpositionFlow`, `superpositionVF`, `baseLiftOpen`,
  `LinearPDESystem.toNonlinearPDESystemOn`, `LinearPDESystem.isPDESolution_superposition`,
  `LinearPDESystem.isPDESolution_superpositionFlow`, `bundleFlow_baseDep_eq`,
  `LinearPDESystem.isVerticalPDEOnlySymmetryGroup_superpositionVF`,
  `LinearPDESystem.isLocalSymmetryGroup_superpositionVF`,
  `LinearPDESystem.isVerticalSymmetryGroup_superpositionVF`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section V (linear
  time-invariant PDE systems and Remark 2).

-/

public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Linear time-invariant PDE systems and superposition principle -/

section LinearSystemDefs

/-- A linear time-invariant second-order PDE system on `[0, 1] × T` with `nx` state components,
`nA` boundary conditions at `z = 0`, `nB` boundary conditions at `z = 1`, and a linear point
output at `z₀ ∈ [0, 1]` (Section V).
-/
@[ext]
structure LinearPDESystem (nx nA nB : ℕ) where
  /-- Zero-order state coefficient matrix `A(z)`. -/
  A : ℝ → Matrix (Fin nx) (Fin nx) ℝ
  /-- First-order spatial derivative coefficient matrix `A_z(z)`. -/
  Az : ℝ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Second-order spatial derivative coefficient matrix `A_{zz}(z)`. -/
  Azz : ℝ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Input distribution vector `B(z)`. -/
  B : ℝ → (Fin nx → ℝ)
  /-- Boundary matrix `G` multiplying `x(0, t)` at `z = 0`. -/
  G : Matrix (Fin nA) (Fin nx) ℝ
  /-- Boundary matrix `G_z` multiplying `∂_z x(0, t)` at `z = 0`. -/
  Gz : Matrix (Fin nA) (Fin nx) ℝ
  /-- Boundary matrix `H` multiplying `x(1, t)` at `z = 1`. -/
  H : Matrix (Fin nB) (Fin nx) ℝ
  /-- Boundary matrix `H_z` multiplying `∂_z x(1, t)` at `z = 1`. -/
  Hz : Matrix (Fin nB) (Fin nx) ℝ
  /-- Spatial measurement location `z₀ ∈ [0, 1]`. -/
  z₀ : ℝ
  /-- Membership of `z₀` in `[0, 1]`. -/
  hz₀ : z₀ ∈ closedSpatialDom
  /-- Output row vector `C` multiplying `x(z₀, t)`. -/
  C : Fin nx → ℝ
  /-- Output row vector `C_z` multiplying `∂_z x(z₀, t)`. -/
  Cz : Fin nx → ℝ

variable {nx nA nB : ℕ} (lsys : LinearPDESystem nx nA nB)

/-- Embed a `LinearPDESystem` as a `NonlinearOutputPDESystem` on `Edom = ⊤`. -/
def LinearPDESystem.toNonlinearOutputPDESystem : NonlinearOutputPDESystem nx nA nB where
  Edom := ⊤; f := fun ⟨(z, _, x, u), xz, xzz⟩ ↦
    lsys.A z *ᵥ x + lsys.Az z *ᵥ xz + lsys.Azz z *ᵥ xzz + u • lsys.B z
  g := fun ⟨_, x, xz⟩ ↦ lsys.G *ᵥ x + lsys.Gz *ᵥ xz
  h := fun ⟨_, x, xz⟩ ↦ lsys.H *ᵥ x + lsys.Hz *ᵥ xz
  z₀ := lsys.z₀; hz₀ := lsys.hz₀
  c := fun ⟨_, x, xz⟩ ↦ dotProduct lsys.C x + dotProduct lsys.Cz xz
theorem LinearPDESystem.toNonlinearOutputPDESystem_def : lsys.toNonlinearOutputPDESystem =
    { Edom := ⊤, f := fun ⟨(z, _, x, u), xz, xzz⟩ ↦
        lsys.A z *ᵥ x + lsys.Az z *ᵥ xz + lsys.Azz z *ᵥ xzz + u • lsys.B z,
      g := fun ⟨_, x, xz⟩ ↦ lsys.G *ᵥ x + lsys.Gz *ᵥ xz,
      h := fun ⟨_, x, xz⟩ ↦ lsys.H *ᵥ x + lsys.Hz *ᵥ xz, z₀ := lsys.z₀, hz₀ := lsys.hz₀,
      c := fun ⟨_, x, xz⟩ ↦ dotProduct lsys.C x + dotProduct lsys.Cz xz } := by rfl
@[simp] theorem LinearPDESystem.toNonlinearOutputPDESystem_Edom :
    lsys.toNonlinearOutputPDESystem.Edom = ⊤ := by rfl
@[simp] theorem LinearPDESystem.toNonlinearOutputPDESystem_z₀ :
    lsys.toNonlinearOutputPDESystem.z₀ = lsys.z₀ := by rfl
@[simp] theorem LinearPDESystem.toNonlinearOutputPDESystem_f
    (w : BundleCoord nx × (Fin nx → ℝ) × (Fin nx → ℝ)) :
    lsys.toNonlinearOutputPDESystem.f w = lsys.A w.1.z *ᵥ w.1.x +
      lsys.Az w.1.z *ᵥ w.2.1 + lsys.Azz w.1.z *ᵥ w.2.2 + w.1.u • lsys.B w.1.z := by
  rcases w with ⟨⟨_, _, _, _⟩, _, _⟩; rfl
@[simp] theorem LinearPDESystem.toNonlinearOutputPDESystem_g
    (w : ℝ × (Fin nx → ℝ) × (Fin nx → ℝ)) :
    lsys.toNonlinearOutputPDESystem.g w = lsys.G *ᵥ w.2.1 + lsys.Gz *ᵥ w.2.2 := by
  rcases w with ⟨_, _, _⟩; rfl
@[simp] theorem LinearPDESystem.toNonlinearOutputPDESystem_h
    (w : ℝ × (Fin nx → ℝ) × (Fin nx → ℝ)) :
    lsys.toNonlinearOutputPDESystem.h w = lsys.H *ᵥ w.2.1 + lsys.Hz *ᵥ w.2.2 := by
  rcases w with ⟨_, _, _⟩; rfl
@[simp] theorem LinearPDESystem.toNonlinearOutputPDESystem_c
    (w : ℝ × (Fin nx → ℝ) × (Fin nx → ℝ)) : lsys.toNonlinearOutputPDESystem.c w =
    dotProduct lsys.C w.2.1 + dotProduct lsys.Cz w.2.2 := by rcases w with ⟨_, _, _⟩; rfl

/-- Smoothness (`C^∞`) of the spatially varying coefficient maps `A`, `A_z`, `A_{zz}`, and `B`. -/
def LinearPDESystem.IsSmooth : Prop :=
  ContDiff ℝ ∞ lsys.A ∧ ContDiff ℝ ∞ lsys.Az ∧ ContDiff ℝ ∞ lsys.Azz ∧ ContDiff ℝ ∞ lsys.B
theorem LinearPDESystem.isSmooth_iff : lsys.IsSmooth ↔ ContDiff ℝ ∞ lsys.A ∧
    ContDiff ℝ ∞ lsys.Az ∧ ContDiff ℝ ∞ lsys.Azz ∧ ContDiff ℝ ∞ lsys.B := by exact Iff.rfl
theorem LinearPDESystem.isSmooth_iff_entrywise :
    lsys.IsSmooth ↔ (∀ i j, ContDiff ℝ ∞ (fun z ↦ lsys.A z i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun z ↦ lsys.Az z i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun z ↦ lsys.Azz z i j)) ∧ ContDiff ℝ ∞ lsys.B := by
  have hm {m k : ℕ} (M : ℝ → Matrix (Fin m) (Fin k) ℝ) : ContDiff ℝ ∞ M ↔ ∀ i j,
      ContDiff ℝ ∞ (fun z ↦ M z i j) := ⟨fun h i j ↦ contDiff_pi.mp (contDiff_pi.mp h i) j,
    fun h ↦ contDiff_pi.mpr fun i ↦ contDiff_pi.mpr (h i)⟩
  simp only [lsys.isSmooth_iff, hm]

private theorem contDiff_mulVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} {M : E → Matrix (Fin m) (Fin k) ℝ} {v : E → (Fin k → ℝ)}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun r ↦ M r i j)) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun r ↦ M r *ᵥ v r) := contDiff_pi.mpr fun i ↦
  ContDiff.sum (s := (Finset.univ : Finset (Fin k))) fun j _ ↦ (hM i j).mul (contDiff_pi.mp hv j)
private theorem contDiff_const_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) {v : E → (Fin k → ℝ)} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun r ↦ M *ᵥ v r) := contDiff_mulVec_apply (fun _ _ ↦ contDiff_const) hv
private theorem contDiff_const_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : Fin k → ℝ) {v : E → (Fin k → ℝ)} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun r ↦ dotProduct c (v r)) := ContDiff.sum
  (s := (Finset.univ : Finset (Fin k))) fun j _ ↦ contDiff_const.mul (contDiff_pi.mp hv j)

/-- Smoothness of `lsys` implies `NonlinearOutputPDESystem.IsSmooth` for the embedded system. -/
theorem LinearPDESystem.toNonlinearOutputPDESystem_isSmooth (hs : lsys.IsSmooth) :
    lsys.toNonlinearOutputPDESystem.IsSmooth := by
  rcases lsys.isSmooth_iff_entrywise.mp hs with ⟨hA, hAz, hAzz, hB⟩
  rw [NonlinearOutputPDESystem.isSmooth_iff, NonlinearPDESystem.isSmooth_iff]
  have hz : ContDiff ℝ ∞ (fun w : BundleCoord nx × (Fin nx → ℝ) × (Fin nx → ℝ) ↦ w.1.z) :=
    BundleCoord.contDiff_z.comp contDiff_fst
  have hbdy {m : ℕ} (M Mz : Matrix (Fin m) (Fin nx) ℝ) : ContDiff ℝ ∞ (fun w :
      ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) ↦ M *ᵥ w.2.1 + Mz *ᵥ w.2.2) :=
    (contDiff_const_mulVec M (contDiff_fst.comp contDiff_snd)).add
      (contDiff_const_mulVec Mz (contDiff_snd.comp contDiff_snd))
  refine ⟨⟨fun _ ↦ ((funext lsys.toNonlinearOutputPDESystem_f).symm ▸ ((((contDiff_mulVec_apply
      (fun i j ↦ (hA i j).comp hz) (BundleCoord.contDiff_x.comp contDiff_fst)).add
      (contDiff_mulVec_apply (fun i j ↦ (hAz i j).comp hz) (contDiff_fst.comp contDiff_snd))).add
      (contDiff_mulVec_apply (fun i j ↦ (hAzz i j).comp hz) (contDiff_snd.comp
        contDiff_snd))).add ((BundleCoord.contDiff_u.comp contDiff_fst).smul
      (hB.comp hz)))).contDiffAt, fun _ ↦ ((funext lsys.toNonlinearOutputPDESystem_g).symm ▸
      hbdy lsys.G lsys.Gz).contDiffAt, fun _ ↦ ((funext lsys.toNonlinearOutputPDESystem_h).symm ▸
      hbdy lsys.H lsys.Hz).contDiffAt⟩, fun _ ↦ ((funext lsys.toNonlinearOutputPDESystem_c).symm ▸
      ((contDiff_const_dotProduct lsys.C (contDiff_fst.comp contDiff_snd)).add
      (contDiff_const_dotProduct lsys.Cz (contDiff_snd.comp contDiff_snd)))).contDiffAt⟩

/-- Full-rank boundary condition regularity for `(G, G_z)` and `(H, H_z)`. -/
def LinearPDESystem.IsRegularBC : Prop :=
  Function.Surjective (fun w : (Fin nx → ℝ) × (Fin nx → ℝ) ↦ lsys.G *ᵥ w.1 + lsys.Gz *ᵥ w.2) ∧
  Function.Surjective (fun w : (Fin nx → ℝ) × (Fin nx → ℝ) ↦ lsys.H *ᵥ w.1 + lsys.Hz *ᵥ w.2)
theorem LinearPDESystem.isRegularBC_iff : lsys.IsRegularBC ↔
    Function.Surjective (fun w : (Fin nx → ℝ) × (Fin nx → ℝ) ↦ lsys.G *ᵥ w.1 + lsys.Gz *ᵥ w.2) ∧
    Function.Surjective (fun w : (Fin nx → ℝ) × (Fin nx → ℝ) ↦ lsys.H *ᵥ w.1 + lsys.Hz *ᵥ w.2) :=
  by exact Iff.rfl

private def linearBdyCLM {nx m : ℕ} (M Mz : Matrix (Fin m) (Fin nx) ℝ) :
    BdyJetCoord nx →L[ℝ] (Fin m → ℝ) where
  toFun r := M *ᵥ r.x + Mz *ᵥ r.xz
  map_add' r₁ r₂ := by
    change M *ᵥ (r₁.x + r₂.x) + Mz *ᵥ (r₁.xz + r₂.xz) = _; simp [Matrix.mulVec_add]; abel
  map_smul' c r := by
    change M *ᵥ (c • r.x) + Mz *ᵥ (c • r.xz) = _; simp [Matrix.mulVec_smul, smul_add]
  cont := ((contDiff_const_mulVec M BdyJetCoord.contDiff_x).add
    (contDiff_const_mulVec Mz BdyJetCoord.contDiff_xz)).continuous

private lemma bdyMapA_eq_clm (lsys : LinearPDESystem nx nA nB) :
    (lsys.toNonlinearOutputPDESystem.bdyMapA : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 0 →
      _) = fun r ↦ linearBdyCLM lsys.G lsys.Gz r.1 :=
  funext fun _ ↦ by rw [NonlinearPDESystem.bdyMapA_def, lsys.toNonlinearOutputPDESystem_g]; rfl
private lemma bdyMapB_eq_clm (lsys : LinearPDESystem nx nA nB) :
    (lsys.toNonlinearOutputPDESystem.bdyMapB : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 1 →
      _) = fun r ↦ linearBdyCLM lsys.H lsys.Hz r.1 :=
  funext fun _ ↦ by rw [NonlinearPDESystem.bdyMapB_def, lsys.toNonlinearOutputPDESystem_h]; rfl

private theorem isRegularValue_linearBdy {Edom : Opens (BundleCoord nx)} {m : ℕ} (z₁ : ℝ)
    (M Mz : Matrix (Fin m) (Fin nx) ℝ) (Φ : bdySpaceAt Edom z₁ → (Fin m → ℝ))
    (hΦ : Φ = fun r ↦ linearBdyCLM M Mz r.1)
    (hsurj : Function.Surjective (fun w : (Fin nx → ℝ) × (Fin nx → ℝ) ↦ M *ᵥ w.1 + Mz *ᵥ w.2)) :
    TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin m → ℝ) Φ 0 := by
  rw [TauCeti.isRegularValue_iff]; intro q _; rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
  intro y; obtain ⟨⟨w₁, w₂⟩, hw⟩ := hsurj y; refine ⟨(0, w₁, 0, w₂, 0, 0, 0), ?_⟩
  have hmv := TauCeti.mvfderiv_comp_apply_of_differentiableAt ((linearBdyCLM M Mz).differentiableAt
    (x := q.1)) (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) (0, w₁, 0, w₂, 0, 0, 0)
  rw [TauCeti.Manifold.mvfderiv_subtype_val_apply (𝕜 := ℝ) (U := bdySpaceAt Edom z₁) (x := q)
    (v := (0, w₁, 0, w₂, 0, 0, 0)), (linearBdyCLM M Mz).hasFDerivAt.fderiv] at hmv
  exact hΦ ▸ hmv.trans hw

/-- Linear full-rank BC implies `NonlinearPDESystem.IsRegularBC`. -/
theorem LinearPDESystem.toNonlinearOutputPDESystem_isRegularBC (hreg : lsys.IsRegularBC) :
    lsys.toNonlinearOutputPDESystem.IsRegularBC := by
  rw [NonlinearPDESystem.isRegularBC_iff]
  exact ⟨isRegularValue_linearBdy 0 lsys.G lsys.Gz _ (bdyMapA_eq_clm lsys) hreg.1,
    isRegularValue_linearBdy 1 lsys.H lsys.Hz _ (bdyMapB_eq_clm lsys) hreg.2⟩

/-- Smooth homogeneous solution (`u = 0`) of `lsys` on `[0, 1] × T` (Section V). -/
def LinearPDESystem.IsHomogeneousPDESolution (T : Set ℝ) (w : ℝ × ℝ → (Fin nx → ℝ)) : Prop :=
  ContDiffOn ℝ ∞ w (closedSpatialDom ×ˢ T) ∧
  (∀ p ∈ spatialDom ×ˢ T, partialT w (closedSpatialDom ×ˢ T) p =
    lsys.A p.1 *ᵥ w p + lsys.Az p.1 *ᵥ partialZ w (closedSpatialDom ×ˢ T) p +
    lsys.Azz p.1 *ᵥ partialZ (partialZ w (closedSpatialDom ×ˢ T)) (closedSpatialDom ×ˢ T) p) ∧
  (∀ t ∈ T, lsys.G *ᵥ w (0, t) + lsys.Gz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (0, t) = 0) ∧
  (∀ t ∈ T, lsys.H *ᵥ w (1, t) + lsys.Hz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (1, t) = 0)
theorem LinearPDESystem.isHomogeneousPDESolution_iff (T : Set ℝ) (w : ℝ × ℝ → (Fin nx → ℝ)) :
    lsys.IsHomogeneousPDESolution T w ↔ ContDiffOn ℝ ∞ w (closedSpatialDom ×ˢ T) ∧
      (∀ p ∈ spatialDom ×ˢ T, partialT w (closedSpatialDom ×ˢ T) p = lsys.A p.1 *ᵥ w p +
        lsys.Az p.1 *ᵥ partialZ w (closedSpatialDom ×ˢ T) p + lsys.Azz p.1 *ᵥ
          partialZ (partialZ w (closedSpatialDom ×ˢ T)) (closedSpatialDom ×ˢ T) p) ∧
      (∀ t ∈ T, lsys.G *ᵥ w (0, t) + lsys.Gz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (0, t) = 0) ∧
      (∀ t ∈ T, lsys.H *ᵥ w (1, t) + lsys.Hz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (1, t) = 0) :=
  by exact Iff.rfl

/-- Homogeneous PDE solutions coincide with `IsPDESolution` at zero input `u = 0`. -/
theorem LinearPDESystem.isHomogeneousPDESolution_iff_isPDESolution (T : Set ℝ)
    (w : ℝ × ℝ → (Fin nx → ℝ)) : lsys.IsHomogeneousPDESolution T w ↔
    lsys.toNonlinearOutputPDESystem.IsPDESolution T (fun p ↦ (w p, 0)) := by
  rw [lsys.isHomogeneousPDESolution_iff, NonlinearPDESystem.isPDESolution_def,
    NonlinearPDESystem.isPDEOnlySolution_def, NonlinearPDESystem.satisfiesBoundaryConds_def]
  simp only [lsys.toNonlinearOutputPDESystem_f, lsys.toNonlinearOutputPDESystem_g,
    lsys.toNonlinearOutputPDESystem_h, bundleSection_z, bundleSection_x, bundleSection_u,
    j2Section_xzz, j2Section_uzz, j2Section_uzt, ← Jet2Coord.jet1_def, j2Section_jet1,
    j1Section_xt, j1Section_xz, j1Section_uz, j1SectionAt_xz, funext (partialZ_const (0 : ℝ)
      (closedSpatialDom ×ˢ T)), zero_smul, add_zero, partialZ_const, partialT_const, and_true,
    lsys.toNonlinearOutputPDESystem_Edom, Opens.mem_top]
  exact ⟨fun ⟨hw, hpde, hA, hB⟩ ↦ ⟨⟨hw.prodMk contDiffOn_const, fun _ _ ↦ trivial, hpde⟩, hA, hB⟩,
    fun ⟨⟨hγ, _, hpde⟩, hA, hB⟩ ↦ ⟨contDiff_fst.comp_contDiffOn hγ, hpde, hA, hB⟩⟩

/-- Linear homogeneous output trajectory generated by `w` (`u = 0`). -/
def LinearPDESystem.linearOutput (T : Set ℝ) (w : ℝ × ℝ → (Fin nx → ℝ)) (t : ℝ) : ℝ :=
  lsys.toNonlinearOutputPDESystem.outputTraj T (fun p ↦ (w p, 0)) t
theorem LinearPDESystem.linearOutput_def (T : Set ℝ) (w : ℝ × ℝ → (Fin nx → ℝ)) (t : ℝ) :
    lsys.linearOutput T w t =
      lsys.toNonlinearOutputPDESystem.outputTraj T (fun p ↦ (w p, 0)) t := by rfl
theorem LinearPDESystem.linearOutput_eq (T : Set ℝ) (w : ℝ × ℝ → (Fin nx → ℝ)) (t : ℝ) :
    lsys.linearOutput T w t = dotProduct lsys.C (w (lsys.z₀, t)) +
      dotProduct lsys.Cz (partialZ w (closedSpatialDom ×ˢ T) (lsys.z₀, t)) := by
  rw [lsys.linearOutput_def, NonlinearOutputPDESystem.outputTraj_def,
    lsys.toNonlinearOutputPDESystem_c, lsys.toNonlinearOutputPDESystem_z₀, j1SectionAt_xz]

/-- Equality on `S` preserves `partialZ`. -/
theorem partialZ_eqOn_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hFG : Set.EqOn F G S) (hp : p ∈ S) :
    partialZ F S p = partialZ G S p :=
  partialZ_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hFG) hp

/-- Equality on `S` preserves `partialT`. -/
theorem partialT_eqOn_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hFG : Set.EqOn F G S) (hp : p ∈ S) :
    partialT F S p = partialT G S p :=
  partialT_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hFG) hp

private lemma partialZ_linear_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (a b : ℝ)
    (h₁ : DifferentiableWithinAt ℝ F₁ S p) (h₂ : DifferentiableWithinAt ℝ F₂ S p)
    (hS : UniqueDiffWithinAt ℝ S p) :
    partialZ (fun r ↦ a • F₁ r + b • F₂ r) S p = a • partialZ F₁ S p + b • partialZ F₂ S p :=
  (partialZ_add (h₁.const_smul a) (h₂.const_smul b) hS).trans
    (congrArg₂ (· + ·) (partialZ_smul a h₁ hS) (partialZ_smul b h₂ hS))
private lemma partial_linear_comb_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (a b : ℝ) (h₁ : ContDiffOn ℝ ∞ F₁ S)
    (h₂ : ContDiffOn ℝ ∞ F₂ S) (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) :
    partialZ (fun r ↦ a • F₁ r + b • F₂ r) S p = a • partialZ F₁ S p + b • partialZ F₂ S p ∧
    partialT (fun r ↦ a • F₁ r + b • F₂ r) S p = a • partialT F₁ S p + b • partialT F₂ S p ∧
    partialZ (partialZ (fun r ↦ a • F₁ r + b • F₂ r) S) S p =
      a • partialZ (partialZ F₁ S) S p + b • partialZ (partialZ F₂ S) S p ∧
    partialT (partialZ (fun r ↦ a • F₁ r + b • F₂ r) S) S p =
      a • partialT (partialZ F₁ S) S p + b • partialT (partialZ F₂ S) S p :=
  let d {F} (hF : ContDiffOn ℝ ∞ F S) {r} (hr : r ∈ S) := (hF r hr).differentiableWithinAt
    (by simp)
  let dz {F} (hF : ContDiffOn ℝ ∞ F S) := (contDiffOn_partialZ hF hS (m := 1) (by simp) p
    hp).differentiableWithinAt one_ne_zero
  let heq : Set.EqOn (partialZ (fun r ↦ a • F₁ r + b • F₂ r) S) (fun r ↦ a • partialZ F₁ S r +
      b • partialZ F₂ S r) S := fun r hr ↦ partialZ_linear_comb a b (d h₁ hr) (d h₂ hr) (hS r hr)
  let tlin {G₁ G₂ : ℝ × ℝ → E} (g₁ : DifferentiableWithinAt ℝ G₁ S p)
      (g₂ : DifferentiableWithinAt ℝ G₂ S p) := (partialT_add (g₁.const_smul a)
    (g₂.const_smul b) (hS p hp)).trans (congrArg₂ (· + ·) (partialT_smul a g₁ (hS p hp))
    (partialT_smul b g₂ (hS p hp)))
  ⟨heq hp, tlin (d h₁ hp) (d h₂ hp), by rw [partialZ_eqOn_congr heq hp, partialZ_linear_comb a b
    (dz h₁) (dz h₂) (hS p hp)], by rw [partialT_eqOn_congr heq hp]; exact tlin (dz h₁) (dz h₂)⟩
private lemma partialZ_fst_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (a b : ℝ) (h₁ : ContDiffOn ℝ 1 γ₁ (closedSpatialDom ×ˢ T))
    (h₂ : ContDiffOn ℝ 1 γ₂ (closedSpatialDom ×ˢ T)) (p : ℝ × ℝ)
    (hp : p ∈ closedSpatialDom ×ˢ T) :
    partialZ (fun q ↦ a • (γ₁ q).1 + b • (γ₂ q).1) (closedSpatialDom ×ˢ T) p =
      a • partialZ (fun q ↦ (γ₁ q).1) (closedSpatialDom ×ˢ T) p +
        b • partialZ (fun q ↦ (γ₂ q).1) (closedSpatialDom ×ˢ T) p :=
  partialZ_linear_comb a b ((contDiff_fst.comp_contDiffOn h₁ p hp).differentiableWithinAt
    one_ne_zero) ((contDiff_fst.comp_contDiffOn h₂ p hp).differentiableWithinAt one_ne_zero)
    (uniqueDiffOn_closedSpatial_prod hT p hp)

/-- **Superposition principle (PDE only)**: any linear combination `a • γ₁ + b • γ₂` of smooth
PDE solutions of `lsys` is again a smooth PDE solution. -/
theorem LinearPDESystem.isPDEOnlySolution_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (a b : ℝ)
    (h₁ : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ₁)
    (h₂ : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ₂) :
    lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T (a • γ₁ + b • γ₂) := by
  rw [NonlinearPDESystem.isPDEOnlySolution_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨h₁cd, _, h₁pde⟩; rcases h₂ with ⟨h₂cd, _, h₂pde⟩
  have hS := uniqueDiffOn_closedSpatial_prod hT
  refine ⟨(h₁cd.const_smul a).add (h₂cd.const_smul b),
    fun _ _ ↦ lsys.toNonlinearOutputPDESystem_Edom ▸ trivial, fun p hp ↦ ?_⟩
  have hc : p ∈ closedSpatialDom ×ˢ T := ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
  obtain ⟨hxz, hxt, hxzz, _⟩ := partial_linear_comb_all (F₁ := fun q ↦ (γ₁ q).1) (F₂ := fun q ↦
    (γ₂ q).1) a b (contDiff_fst.comp_contDiffOn h₁cd) (contDiff_fst.comp_contDiffOn h₂cd) hS hc
  obtain ⟨huz, _, huzz, huzt⟩ := partial_linear_comb_all (F₁ := fun q ↦ (γ₁ q).2) (F₂ := fun q ↦
    (γ₂ q).2) a b (contDiff_snd.comp_contDiffOn h₁cd) (contDiff_snd.comp_contDiffOn h₂cd) hS hc
  obtain ⟨hpde₁, huz₁, huzz₁, huzt₁⟩ := h₁pde p hp
  obtain ⟨hpde₂, huz₂, huzz₂, huzt₂⟩ := h₂pde p hp
  simp only [lsys.toNonlinearOutputPDESystem_f, bundleSection_z, bundleSection_x,
    bundleSection_u, j2Section_xzz, j2Section_uzz, j2Section_uzt, ← Jet2Coord.jet1_def,
    j2Section_jet1, j1Section_xt, j1Section_xz, j1Section_uz] at *
  refine ⟨?_, huz.trans (by rw [huz₁, huz₂]; simp), huzz.trans (by rw [huzz₁, huzz₂]; simp),
    huzt.trans (by rw [huzt₁, huzt₂]; simp)⟩
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, hxt, hxz, hxzz, hpde₁, hpde₂, Matrix.mulVec_add,
    Matrix.mulVec_smul, smul_add, add_smul, smul_smul]; abel

private lemma bdyCond_linear_comb {m : ℕ} (M Mz : Matrix (Fin m) (Fin nx) ℝ)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {z₁ : ℝ} (hz₁ : z₁ ∈ closedSpatialDom)
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (a b : ℝ)
    (h₁cd : ContDiffOn ℝ 1 γ₁ (closedSpatialDom ×ˢ T))
    (h₂cd : ContDiffOn ℝ 1 γ₂ (closedSpatialDom ×ˢ T)) {t : ℝ} (ht : t ∈ T)
    (h₁ : M *ᵥ (γ₁ (z₁, t)).1 + Mz *ᵥ partialZ (fun q ↦ (γ₁ q).1) (closedSpatialDom ×ˢ T)
      (z₁, t) = 0) (h₂ : M *ᵥ (γ₂ (z₁, t)).1 + Mz *ᵥ partialZ (fun q ↦ (γ₂ q).1)
      (closedSpatialDom ×ˢ T) (z₁, t) = 0) :
    M *ᵥ ((a • γ₁ + b • γ₂) (z₁, t)).1 + Mz *ᵥ partialZ (fun q ↦ ((a • γ₁ + b • γ₂) q).1)
      (closedSpatialDom ×ˢ T) (z₁, t) = 0 := by
  have hxz := partialZ_fst_linear_comb hT a b h₁cd h₂cd (z₁, t) ⟨hz₁, ht⟩
  have h0 := congrArg₂ (a • · + b • ·) h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, hxz, Matrix.mulVec_add,
    Matrix.mulVec_smul, smul_add, smul_zero, add_zero] at h0 ⊢; rw [← h0]; abel

/-- **Superposition principle (boundary conditions)**: any linear combination `a • γ₁ + b • γ₂`
of `C¹` sections satisfying the boundary conditions also satisfies the boundary conditions. -/
theorem LinearPDESystem.satisfiesBoundaryConds_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (a b : ℝ)
    (h₁cd : ContDiffOn ℝ 1 γ₁ (closedSpatialDom ×ˢ T))
    (h₂cd : ContDiffOn ℝ 1 γ₂ (closedSpatialDom ×ˢ T))
    (h₁ : lsys.toNonlinearOutputPDESystem.SatisfiesBoundaryConds T γ₁)
    (h₂ : lsys.toNonlinearOutputPDESystem.SatisfiesBoundaryConds T γ₂) :
    lsys.toNonlinearOutputPDESystem.SatisfiesBoundaryConds T (a • γ₁ + b • γ₂) := by
  rw [NonlinearPDESystem.satisfiesBoundaryConds_def] at h₁ h₂ ⊢
  simp only [lsys.toNonlinearOutputPDESystem_g, lsys.toNonlinearOutputPDESystem_h,
    j1SectionAt_xz] at h₁ h₂ ⊢
  exact ⟨fun t ht ↦ bdyCond_linear_comb lsys.G lsys.Gz hT zero_mem_closedSpatialDom a b h₁cd
      h₂cd ht (h₁.1 t ht) (h₂.1 t ht), fun t ht ↦ bdyCond_linear_comb lsys.H lsys.Hz hT
      one_mem_closedSpatialDom a b h₁cd h₂cd ht (h₁.2 t ht) (h₂.2 t ht)⟩

private lemma isPDESolution_contDiffOn {sys : NonlinearOutputPDESystem nx nA nB} {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : sys.IsPDESolution T γ) :
    ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) := (NonlinearPDESystem.isPDEOnlySolution_def _ T γ
      ▸ (NonlinearPDESystem.isPDESolution_def _ T γ ▸ hγ).1).1

/-- **Superposition principle (full PDE + BC)**: any linear combination `a • γ₁ + b • γ₂` of
full solutions is again a full solution. -/
theorem LinearPDESystem.isPDESolution_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (a b : ℝ)
    (h₁ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ₁)
    (h₂ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ₂) :
    lsys.toNonlinearOutputPDESystem.IsPDESolution T (a • γ₁ + b • γ₂) := by
  have hc₁ : ContDiffOn ℝ 1 γ₁ _ := (isPDESolution_contDiffOn h₁).of_le (by simp)
  have hc₂ : ContDiffOn ℝ 1 γ₂ _ := (isPDESolution_contDiffOn h₂).of_le (by simp)
  rw [NonlinearPDESystem.isPDESolution_def] at h₁ h₂ ⊢
  exact ⟨lsys.isPDEOnlySolution_linear_comb hT a b h₁.1 h₂.1,
    lsys.satisfiesBoundaryConds_linear_comb hT a b hc₁ hc₂ h₁.2 h₂.2⟩

/-- **Linearity of output trajectory**: `outputTraj` is linear in `C¹` sections on `[0, 1] × T`.
-/
theorem LinearPDESystem.outputTraj_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (a b : ℝ) (h₁ : ContDiffOn ℝ 1 γ₁ (closedSpatialDom ×ˢ T))
    (h₂ : ContDiffOn ℝ 1 γ₂ (closedSpatialDom ×ˢ T)) {t : ℝ} (ht : t ∈ T) :
    lsys.toNonlinearOutputPDESystem.outputTraj T (a • γ₁ + b • γ₂) t =
      a * lsys.toNonlinearOutputPDESystem.outputTraj T γ₁ t +
        b * lsys.toNonlinearOutputPDESystem.outputTraj T γ₂ t := by
  have hxz := partialZ_fst_linear_comb hT a b h₁ h₂ (lsys.z₀, t) ⟨lsys.hz₀, ht⟩
  simp only [NonlinearOutputPDESystem.outputTraj_def, lsys.toNonlinearOutputPDESystem_c,
    lsys.toNonlinearOutputPDESystem_z₀, j1SectionAt_xz, Pi.add_apply, Pi.smul_apply,
    Prod.fst_add, Prod.smul_fst, hxz, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Linearity of `HasInitialAndInput` under linear combinations of sections. -/
theorem LinearPDESystem.hasInitialAndInput_linear_comb {T : Set ℝ}
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {x₁ x₂ : ℝ → (Fin nx → ℝ)} {u₁ u₂ : ℝ → ℝ} (a b : ℝ)
    (h₁ : lsys.toNonlinearOutputPDESystem.HasInitialAndInput T γ₁ x₁ u₁)
    (h₂ : lsys.toNonlinearOutputPDESystem.HasInitialAndInput T γ₂ x₂ u₂) :
    lsys.toNonlinearOutputPDESystem.HasInitialAndInput T (a • γ₁ + b • γ₂)
      (a • x₁ + b • x₂) (a • u₁ + b • u₂) := by
  rw [NonlinearOutputPDESystem.hasInitialAndInput_def] at h₁ h₂ ⊢
  exact ⟨fun z hz ↦ by simp [h₁.1 z hz, h₂.1 z hz],
    fun z hz t ht ↦ by simp [h₁.2 z hz t ht, h₂.2 z hz t ht]⟩

/-- Equality of sections on `[0, 1] × T` preserves `IsPDEOnlySolution`. -/
theorem NonlinearPDESystem.isPDEOnlySolution_congr {sys : NonlinearPDESystem nx nA nB} {T : Set ℝ}
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hEq : Set.EqOn γ₁ γ₂ (closedSpatialDom ×ˢ T))
    (h₁ : sys.IsPDEOnlySolution T γ₁) : sys.IsPDEOnlySolution T γ₂ := by
  rw [NonlinearPDESystem.isPDEOnlySolution_def] at h₁ ⊢; rcases h₁ with ⟨h₁cd, h₁E, h₁pde⟩
  have hx : Set.EqOn (fun q ↦ (γ₁ q).1) (fun q ↦ (γ₂ q).1) (closedSpatialDom ×ˢ T) :=
    fun _ h ↦ congrArg (·.1) (hEq h)
  have hu : Set.EqOn (fun q ↦ (γ₁ q).2) (fun q ↦ (γ₂ q).2) (closedSpatialDom ×ˢ T) :=
    fun _ h ↦ congrArg (·.2) (hEq h)
  refine ⟨h₁cd.congr (fun _ h ↦ (hEq h).symm),
    fun p hp ↦ by rw [bundleSection_def, ← hEq hp]; exact h₁E p hp, fun p hp ↦ ?_⟩
  have hc : p ∈ closedSpatialDom ×ˢ T := ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
  obtain ⟨hpde, huz, huzz, huzt⟩ := h₁pde p hp
  simp only [j2Section_xzz, ← Jet2Coord.jet1_def, j2Section_jet1, j1Section_xt, j1Section_xz]
    at hpde ⊢
  refine ⟨?_, (partialZ_eqOn_congr hu hc).symm.trans huz,
    (partialZ_eqOn_congr (fun _ hr ↦ partialZ_eqOn_congr hu hr) hc).symm.trans huzz,
    (partialT_eqOn_congr (fun _ hr ↦ partialZ_eqOn_congr hu hr) hc).symm.trans huzt⟩
  rw [← partialT_eqOn_congr hx hc, show bundleSection γ₂ p = bundleSection γ₁ p from by
      simp only [bundleSection_def, hEq hc], ← partialZ_eqOn_congr (fun _ hr ↦
      partialZ_eqOn_congr hx hr) hc, ← partialZ_eqOn_congr hx hc]; exact hpde

/-- Equality of sections on `[0, 1] × T` preserves `IsPDESolution`. -/
theorem NonlinearPDESystem.isPDESolution_congr {sys : NonlinearPDESystem nx nA nB} {T : Set ℝ}
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hEq : Set.EqOn γ₁ γ₂ (closedSpatialDom ×ˢ T))
    (h₁ : sys.IsPDESolution T γ₁) : sys.IsPDESolution T γ₂ := by
  rw [NonlinearPDESystem.isPDESolution_def,
    NonlinearPDESystem.satisfiesBoundaryConds_def] at h₁ ⊢
  have hx : Set.EqOn (fun q ↦ (γ₁ q).1) (fun q ↦ (γ₂ q).1) (closedSpatialDom ×ˢ T) :=
    fun _ h ↦ congrArg (·.1) (hEq h)
  have h0 {t : ℝ} (ht : t ∈ T) : (0, t) ∈ closedSpatialDom ×ˢ T := ⟨zero_mem_closedSpatialDom, ht⟩
  have h1 {t : ℝ} (ht : t ∈ T) : (1, t) ∈ closedSpatialDom ×ˢ T := ⟨one_mem_closedSpatialDom, ht⟩
  refine ⟨NonlinearPDESystem.isPDEOnlySolution_congr hEq h₁.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [j1SectionAt_xz, (hx (h0 ht)).symm, ← partialZ_eqOn_congr hx (h0 ht)] using
      h₁.2.1 t ht
  · simpa only [j1SectionAt_xz, (hx (h1 ht)).symm, ← partialZ_eqOn_congr hx (h1 ht)] using
      h₁.2.2 t ht

/-- Equality of sections on `[0, 1] × T` preserves `outputTraj`. -/
theorem NonlinearOutputPDESystem.outputTraj_congr {osys : NonlinearOutputPDESystem nx nA nB}
    {T : Set ℝ} {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hEq : Set.EqOn γ₁ γ₂ (closedSpatialDom ×ˢ T)) {t : ℝ} (ht : t ∈ T) :
    osys.outputTraj T γ₁ t = osys.outputTraj T γ₂ t := by
  have hz₀t : (osys.z₀, t) ∈ closedSpatialDom ×ˢ T := ⟨osys.hz₀, ht⟩
  simp only [NonlinearOutputPDESystem.outputTraj_def, j1SectionAt_xz]
  rw [congrArg Prod.fst (hEq hz₀t), partialZ_eqOn_congr (fun _ hq ↦ congrArg Prod.fst (hEq hq))
    hz₀t]

private lemma sub_zero_eqOn_linear_comb {S : Set (ℝ × ℝ)} {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hu : ∀ p ∈ S, (γ₁ p).2 = (γ₂ p).2) :
    Set.EqOn ((1 : ℝ) • γ₂ + (-1 : ℝ) • γ₁) (fun p ↦ ((γ₂ p).1 - (γ₁ p).1, (0 : ℝ))) S :=
  fun p hp ↦ by ext <;> simp [sub_eq_add_neg, hu p hp]

/-- The difference of two full solutions sharing the same input on `[0, 1] × T` is a smooth
homogeneous solution. -/
theorem LinearPDESystem.isHomogeneousPDESolution_sub_of_same_input {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (h₁ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ₁)
    (h₂ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ₂)
    (hu : ∀ p ∈ closedSpatialDom ×ˢ T, (γ₁ p).2 = (γ₂ p).2) :
    lsys.IsHomogeneousPDESolution T (fun p ↦ (γ₂ p).1 - (γ₁ p).1) :=
  (lsys.isHomogeneousPDESolution_iff_isPDESolution T _).mpr
    (NonlinearPDESystem.isPDESolution_congr (sub_zero_eqOn_linear_comb hu)
      (lsys.isPDESolution_linear_comb hT 1 (-1) h₂ h₁))

/-- Linearity of `IsHomogeneousPDESolution`. -/
theorem LinearPDESystem.isHomogeneousPDESolution_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w₁ w₂ : ℝ × ℝ → (Fin nx → ℝ)} (a b : ℝ)
    (h₁ : lsys.IsHomogeneousPDESolution T w₁) (h₂ : lsys.IsHomogeneousPDESolution T w₂) :
    lsys.IsHomogeneousPDESolution T (a • w₁ + b • w₂) := by
  rw [lsys.isHomogeneousPDESolution_iff_isPDESolution] at h₁ h₂ ⊢
  exact NonlinearPDESystem.isPDESolution_congr (fun _ _ ↦ by ext <;> simp)
    (lsys.isPDESolution_linear_comb hT a b h₁ h₂)

/-- Linearity of `linearOutput`. -/
theorem LinearPDESystem.linearOutput_linear_comb {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w₁ w₂ : ℝ × ℝ → (Fin nx → ℝ)} (a b : ℝ) (h₁ : ContDiffOn ℝ 1 w₁ (closedSpatialDom ×ˢ T))
    (h₂ : ContDiffOn ℝ 1 w₂ (closedSpatialDom ×ˢ T)) {t : ℝ} (ht : t ∈ T) :
    lsys.linearOutput T (a • w₁ + b • w₂) t =
      a * lsys.linearOutput T w₁ t + b * lsys.linearOutput T w₂ t := by
  simp only [lsys.linearOutput_def]
  have hout := lsys.outputTraj_linear_comb hT a b (h₁.prodMk (contDiffOn_const (c := (0 : ℝ))))
    (h₂.prodMk (contDiffOn_const (c := (0 : ℝ)))) ht
  rwa [show a • (fun p ↦ (w₁ p, (0 : ℝ))) + b • (fun p ↦ (w₂ p, (0 : ℝ))) =
    fun p ↦ ((a • w₁ + b • w₂) p, (0 : ℝ)) from funext fun p ↦ by ext <;> simp] at hout

end LinearSystemDefs

/-! ### 2. Superposition symmetry group and Remark 2 -/

section SuperpositionSymmetry

variable {nx nA nB : ℕ}

/-- Superposition 1-parameter family deforming `γ` at `ε = 0` into `γ_bar` at `ε = 1`
(Section V). -/
def superpositionFlow (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    (Fin nx → ℝ) × ℝ :=
  ((γ p).1 + ε • ((γ_bar p).1 - (γ p).1), (γ p).2 + ε * ((γ_bar p).2 - (γ p).2))
theorem superpositionFlow_def (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    superpositionFlow γ γ_bar ε p =
      ((γ p).1 + ε • ((γ_bar p).1 - (γ p).1), (γ p).2 + ε * ((γ_bar p).2 - (γ p).2)) := by rfl
@[simp] theorem superpositionFlow_zero (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) :
    superpositionFlow γ γ_bar 0 = γ := by funext p; simp [superpositionFlow_def]
@[simp] theorem superpositionFlow_one (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) :
    superpositionFlow γ γ_bar 1 = γ_bar := by funext p; simp [superpositionFlow_def]

/-- Infinitesimal generator of the superposition symmetry group
(Section V). -/
def superpositionVF (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) : VerticalVF nx where
  vx := fun p ↦ (γ_bar (p.z, p.t)).1 - (γ (p.z, p.t)).1
  vu := fun p ↦ (γ_bar (p.z, p.t)).2 - (γ (p.z, p.t)).2
theorem superpositionVF_def (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) :
    superpositionVF γ γ_bar = ⟨fun p ↦ (γ_bar (p.z, p.t)).1 - (γ (p.z, p.t)).1,
      fun p ↦ (γ_bar (p.z, p.t)).2 - (γ (p.z, p.t)).2⟩ := by rfl
@[simp] theorem superpositionVF_vx (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (p : BundleCoord nx) :
    (superpositionVF γ γ_bar).vx p = (γ_bar (p.z, p.t)).1 - (γ (p.z, p.t)).1 := by rfl
@[simp] theorem superpositionVF_vu (γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (p : BundleCoord nx) :
    (superpositionVF γ γ_bar).vu p = (γ_bar (p.z, p.t)).2 - (γ (p.z, p.t)).2 := by rfl

private lemma superposition_comb_eq (γ γ_bar γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (ε : ℝ) :
    (1 : ℝ) • γ' + ε • ((1 : ℝ) • γ_bar + (-1 : ℝ) • γ) = fun p ↦
      ((γ' p).1 + ε • ((γ_bar p).1 - (γ p).1), (γ' p).2 + ε * ((γ_bar p).2 - (γ p).2)) := by
  funext p; ext <;> simp [sub_eq_add_neg]; ring

/-- **Remark 2 (PDE only, Section V)**: the superposition group built from
two PDE solutions `γ, γ_bar` transforms **every** third PDE solution `γ'` into another PDE
solution for all `ε : ℝ`. -/
theorem LinearPDESystem.isPDEOnlySolution_superposition (lsys : LinearPDESystem nx nA nB)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {γ γ_bar γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ)
    (hγ_bar : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ_bar)
    (hγ' : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ') (ε : ℝ) :
    lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T (fun p ↦
      ((γ' p).1 + ε • ((γ_bar p).1 - (γ p).1), (γ' p).2 + ε * ((γ_bar p).2 - (γ p).2))) :=
  superposition_comb_eq γ γ_bar γ' ε ▸ lsys.isPDEOnlySolution_linear_comb hT 1 ε hγ'
    (lsys.isPDEOnlySolution_linear_comb hT 1 (-1) hγ_bar hγ)

/-- **Remark 2 (full PDE + BC, Section V)**: the superposition group built
from two full solutions `γ, γ_bar` transforms **every** third full solution `γ'` into another
full solution for all `ε : ℝ`, and deforms `γ` into `γ_bar` at `ε = 1`. -/
theorem LinearPDESystem.isPDESolution_superposition (lsys : LinearPDESystem nx nA nB)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {γ γ_bar γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ)
    (hγ_bar : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ_bar)
    (hγ' : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ') (ε : ℝ) :
    lsys.toNonlinearOutputPDESystem.IsPDESolution T (fun p ↦
      ((γ' p).1 + ε • ((γ_bar p).1 - (γ p).1), (γ' p).2 + ε * ((γ_bar p).2 - (γ p).2))) :=
  superposition_comb_eq γ γ_bar γ' ε ▸ lsys.isPDESolution_linear_comb hT 1 ε hγ'
    (lsys.isPDESolution_linear_comb hT 1 (-1) hγ_bar hγ)
theorem LinearPDESystem.isPDESolution_superpositionFlow (lsys : LinearPDESystem nx nA nB)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ)
    (hγ_bar : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ_bar) (ε : ℝ) :
    lsys.toNonlinearOutputPDESystem.IsPDESolution T (superpositionFlow γ γ_bar ε) :=
  lsys.isPDESolution_superposition hT hγ hγ_bar hγ ε

private def projZTCLM (nx : ℕ) : BundleCoord nx →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- Open bundle preimage `{p : BundleCoord nx | (p.z, p.t) ∈ U_zt}` over `U_zt`. -/
def baseLiftOpen (nx : ℕ) (U_zt : Opens (ℝ × ℝ)) : Opens (BundleCoord nx) :=
  ⟨projZTCLM nx ⁻¹' (U_zt : Set (ℝ × ℝ)), U_zt.isOpen.preimage (projZTCLM nx).continuous⟩
@[simp] theorem mem_baseLiftOpen {U_zt : Opens (ℝ × ℝ)} {p : BundleCoord nx} :
    p ∈ baseLiftOpen nx U_zt ↔ (p.z, p.t) ∈ U_zt := by exact Iff.rfl
@[simp] theorem baseLiftOpen_top : baseLiftOpen nx (⊤ : Opens (ℝ × ℝ)) = ⊤ := by ext p; simp

/-- Restrict the PDE + BC system of `lsys` to `baseLiftOpen nx U_zt`. -/
def LinearPDESystem.toNonlinearPDESystemOn (lsys : LinearPDESystem nx nA nB)
    (U_zt : Opens (ℝ × ℝ)) : NonlinearPDESystem nx nA nB where
  Edom := baseLiftOpen nx U_zt; f := lsys.toNonlinearOutputPDESystem.f
  g := lsys.toNonlinearOutputPDESystem.g; h := lsys.toNonlinearOutputPDESystem.h
theorem LinearPDESystem.toNonlinearPDESystemOn_def (lsys : LinearPDESystem nx nA nB)
    (U_zt : Opens (ℝ × ℝ)) : lsys.toNonlinearPDESystemOn U_zt =
      { Edom := baseLiftOpen nx U_zt, f := lsys.toNonlinearOutputPDESystem.f,
        g := lsys.toNonlinearOutputPDESystem.g, h := lsys.toNonlinearOutputPDESystem.h } := by rfl
@[simp] theorem LinearPDESystem.toNonlinearPDESystemOn_Edom (lsys : LinearPDESystem nx nA nB)
    (U_zt : Opens (ℝ × ℝ)) : (lsys.toNonlinearPDESystemOn U_zt).Edom = baseLiftOpen nx U_zt :=
  by rfl
theorem LinearPDESystem.toNonlinearPDESystemOn_top (lsys : LinearPDESystem nx nA nB) :
    lsys.toNonlinearPDESystemOn ⊤ = lsys.toNonlinearOutputPDESystem.toNonlinearPDESystem :=
  NonlinearPDESystem.ext (by rw [lsys.toNonlinearPDESystemOn_Edom, baseLiftOpen_top,
    lsys.toNonlinearOutputPDESystem_Edom]) rfl rfl rfl

/-- Lifting a smooth base-dependent function `(z, t) ↦ g (z, t)` to `baseLiftOpen nx U_zt` is
smooth. -/
theorem contDiffOn_comp_projZT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U_zt : Opens (ℝ × ℝ)} {g : ℝ × ℝ → E} (hg : ContDiffOn ℝ ∞ g U_zt) :
    ContDiffOn ℝ ∞ (fun p : BundleCoord nx ↦ g (p.z, p.t)) (baseLiftOpen nx U_zt) :=
  hg.comp (projZTCLM nx).contDiff.contDiffOn fun _ hp ↦ hp

private theorem isMIntegralCurve_opens_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} {V : (q : U) → TangentSpace 𝓘(ℝ, E) q} {δ : ℝ → U}
    (hδ : ∀ s : ℝ, HasDerivAt (fun τ ↦ (δ τ : E)) (V (δ s)) s) : IsMIntegralCurve δ V := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]; intro s _
  have hcoe : (extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm = fun τ ↦
      (δ τ : E) := funext fun τ ↦ by
    change (chartAt E (δ s)) (δ τ) = (δ τ : E); rw [Opens.chartAt_eq]; rfl
  have hfd : HasFDerivWithinAt ((extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (δ s))) ((extChartAt 𝓘(ℝ, ℝ) s).symm ⁻¹' Set.univ ∩
      Set.range (𝓘(ℝ, ℝ))) (extChartAt 𝓘(ℝ, ℝ) s s) := by
    rw [hcoe, extChartAt_model_space_eq_id]; exact (hδ s).hasFDerivAt.hasFDerivWithinAt
  exact ⟨U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.continuousWithinAt_iff.mpr
    (hδ s).continuousAt.continuousWithinAt, hfd⟩

/-- Exact global flow formula for any base-dependent vertical vector field
`v_x(z, t, x, u) = vx(z, t)`, `v_u(z, t, x, u) = vu(z, t)` on `baseLiftOpen nx U_zt`. -/
theorem bundleFlow_baseDep_eq {Edom : Opens (BundleCoord nx)} {U_zt : Opens (ℝ × ℝ)}
    (hE : Edom = baseLiftOpen nx U_zt) (v : VerticalVF nx)
    {vx : ℝ × ℝ → (Fin nx → ℝ)} {vu : ℝ × ℝ → ℝ}
    (hvx_eq : v.vx = fun p ↦ vx (p.z, p.t)) (hvu_eq : v.vu = fun p ↦ vu (p.z, p.t))
    (hvx_zt : ContDiffOn ℝ ∞ vx U_zt) (hvu_zt : ContDiffOn ℝ ∞ vu U_zt) :
    (∀ (ε : ℝ) (p : Edom), (ε, p) ∈ TauCeti.flowDomain (v.toBundleVF Edom)) ∧
      (∀ (ε : ℝ) (p : Edom), (bundleFlow Edom v ε p : BundleCoord nx) =
        (p.1.z, p.1.t, p.1.x + ε • vx (p.1.z, p.1.t), p.1.u + ε * vu (p.1.z, p.1.t))) := by
  subst hE; let curve (p : baseLiftOpen nx U_zt) (s : ℝ) : baseLiftOpen nx U_zt :=
    ⟨(p.1.z, p.1.t, p.1.x + s • vx (p.1.z, p.1.t), p.1.u + s * vu (p.1.z, p.1.t)), p.2⟩
  have h0 (p : baseLiftOpen nx U_zt) : curve p 0 = p :=
    Subtype.ext <| by change (p.1.z, p.1.t, p.1.x + (0 : ℝ) • _, _) = p.1; simp
  have hcurve (p : baseLiftOpen nx U_zt) : IsMIntegralCurve (curve p)
      (v.toBundleVF (baseLiftOpen nx U_zt)) := isMIntegralCurve_opens_of_hasDerivAt fun s ↦ by
    rw [VerticalVF.toBundleVF_apply, VerticalVF.bundleVec_def, hvx_eq, hvu_eq]
    exact (hasDerivAt_const s p.1.z).prodMk ((hasDerivAt_const s p.1.t).prodMk
      (((((hasDerivAt_id s).smul_const (vx (p.1.z, p.1.t))).const_add p.1.x).congr_deriv
        (one_smul _ _)).prodMk ((((hasDerivAt_id s).mul_const (vu (p.1.z, p.1.t))).const_add
        p.1.u).congr_deriv (one_mul _))))
  refine ⟨fun ε p ↦ TauCeti.mem_flowDomain.mpr (((hcurve p).maximalIntegralCurveInterval_eq_univ
    (h0 p)).symm ▸ Set.mem_univ ε), fun ε p ↦ ?_⟩
  have hflow := TauCeti.flowOf_eq_of_isMIntegralCurve ((cmdiff_toBundleVF (hvx_eq ▸
    contDiffOn_comp_projZT hvx_zt) (hvu_eq ▸ contDiffOn_comp_projZT hvu_zt)).of_le (by simp))
    (hcurve p) ε; rw [h0 p] at hflow; rw [bundleFlow_def, hflow]

theorem contDiffOn_superpositionVF {U_zt : Opens (ℝ × ℝ)} {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar : ContDiffOn ℝ ∞ γ_bar U_zt) :
    ContDiffOn ℝ ∞ (superpositionVF γ γ_bar).vx (baseLiftOpen nx U_zt) ∧
    ContDiffOn ℝ ∞ (superpositionVF γ γ_bar).vu (baseLiftOpen nx U_zt) :=
  ⟨contDiffOn_comp_projZT ((contDiff_fst.comp_contDiffOn hγ_bar).sub
      (contDiff_fst.comp_contDiffOn hγ)),
    contDiffOn_comp_projZT ((contDiff_snd.comp_contDiffOn hγ_bar).sub
      (contDiff_snd.comp_contDiffOn hγ))⟩
theorem mem_flowDomain_superpositionVF {U_zt : Opens (ℝ × ℝ)} {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar : ContDiffOn ℝ ∞ γ_bar U_zt)
    (ε : ℝ) (p : baseLiftOpen nx U_zt) : (ε, p) ∈ TauCeti.flowDomain
      ((superpositionVF γ γ_bar).toBundleVF (baseLiftOpen nx U_zt)) :=
  (bundleFlow_baseDep_eq rfl (superpositionVF γ γ_bar) rfl rfl
    ((contDiff_fst.comp_contDiffOn hγ_bar).sub (contDiff_fst.comp_contDiffOn hγ))
    ((contDiff_snd.comp_contDiffOn hγ_bar).sub (contDiff_snd.comp_contDiffOn hγ))).1 ε p
theorem bundleFlow_superpositionVF {U_zt : Opens (ℝ × ℝ)} {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar : ContDiffOn ℝ ∞ γ_bar U_zt)
    (ε : ℝ) (p : baseLiftOpen nx U_zt) :
    (bundleFlow (baseLiftOpen nx U_zt) (superpositionVF γ γ_bar) ε p : BundleCoord nx) =
      (p.1.z, p.1.t, p.1.x + ε • ((γ_bar (p.1.z, p.1.t)).1 - (γ (p.1.z, p.1.t)).1),
        p.1.u + ε * ((γ_bar (p.1.z, p.1.t)).2 - (γ (p.1.z, p.1.t)).2)) :=
  (bundleFlow_baseDep_eq rfl (superpositionVF γ γ_bar) rfl rfl
    ((contDiff_fst.comp_contDiffOn hγ_bar).sub (contDiff_fst.comp_contDiffOn hγ))
    ((contDiff_snd.comp_contDiffOn hγ_bar).sub (contDiff_snd.comp_contDiffOn hγ))).2 ε p
theorem flowSection_superpositionVF {U_zt : Opens (ℝ × ℝ)} {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar : ContDiffOn ℝ ∞ γ_bar U_zt)
    (ε : ℝ) (γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ) {p : ℝ × ℝ} (hp : p ∈ U_zt) :
    flowSection (baseLiftOpen nx U_zt) (superpositionVF γ γ_bar) ε γ' p =
      ((γ' p).1 + ε • ((γ_bar p).1 - (γ p).1), (γ' p).2 + ε * ((γ_bar p).2 - (γ p).2)) := by
  rw [flowSection_apply_mem (baseLiftOpen nx U_zt) (superpositionVF γ γ_bar) hp,
    bundleFlow_superpositionVF hγ hγ_bar ε ⟨bundleSection γ' p, hp⟩]; rfl
theorem flowSection_superpositionVF_self {U_zt : Opens (ℝ × ℝ)}
    {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : ContDiffOn ℝ ∞ γ U_zt)
    (hγ_bar : ContDiffOn ℝ ∞ γ_bar U_zt) (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ U_zt) :
    flowSection (baseLiftOpen nx U_zt) (superpositionVF γ γ_bar) ε γ p =
      superpositionFlow γ γ_bar ε p := flowSection_superpositionVF hγ hγ_bar ε γ hp

private lemma isPDEOnlySolution_toOutput {lsys : LinearPDESystem nx nA nB}
    {U_zt : Opens (ℝ × ℝ)} {T : Set ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (h : (lsys.toNonlinearPDESystemOn U_zt).IsPDEOnlySolution T γ) :
    lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ := by
  rw [NonlinearPDESystem.isPDEOnlySolution_def] at h ⊢
  exact ⟨h.1, fun _ _ ↦ lsys.toNonlinearOutputPDESystem_Edom ▸ trivial, h.2.2⟩
private lemma isPDEOnlySolution_fromOutput {lsys : LinearPDESystem nx nA nB}
    {U_zt : Opens (ℝ × ℝ)} {T : Set ℝ} (hsub : closedSpatialDom ×ˢ T ⊆ (U_zt : Set (ℝ × ℝ)))
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (h : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ) :
    (lsys.toNonlinearPDESystemOn U_zt).IsPDEOnlySolution T γ := by
  rw [NonlinearPDESystem.isPDEOnlySolution_def] at h ⊢
  exact ⟨h.1, fun _ hp ↦ (lsys.toNonlinearPDESystemOn_Edom U_zt).symm ▸
    (mem_baseLiftOpen (nx := nx)).mpr (hsub hp), h.2.2⟩

/-- **Remark 2 (vertical PDE symmetry group)**: `superpositionVF γ γ_bar` generates a vertical
symmetry group of the PDE on `baseLiftOpen nx U_zt` transforming **every** solution `γ'`. -/
theorem LinearPDESystem.isVerticalPDEOnlySymmetryGroup_superpositionVF
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {U_zt : Opens (ℝ × ℝ)} (hsub : closedSpatialDom ×ˢ T ⊆ (U_zt : Set (ℝ × ℝ)))
    {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ)
    (hγ_bar : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ_bar)
    (hγ_U : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar_U : ContDiffOn ℝ ∞ γ_bar U_zt) :
    (lsys.toNonlinearPDESystemOn U_zt).IsVerticalPDEOnlySymmetryGroup T
      (superpositionVF γ γ_bar) := by
  rw [NonlinearPDESystem.isVerticalPDEOnlySymmetryGroup_def]; intro ε γ' hγ' _
  exact isPDEOnlySolution_fromOutput hsub (NonlinearPDESystem.isPDEOnlySolution_congr
    (fun p hp ↦ (flowSection_superpositionVF hγ_U hγ_bar_U ε γ' (hsub hp)).symm)
    (lsys.isPDEOnlySolution_superposition hT hγ hγ_bar (isPDEOnlySolution_toOutput hγ') ε))

/-- **Remark 2 (Definition 1 local symmetry group)**: the flow of `superpositionVF γ γ_bar` on
`baseLiftOpen nx U_zt` is a local symmetry group in the sense of Definition 1. -/
theorem LinearPDESystem.isLocalSymmetryGroup_superpositionVF
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {U_zt : Opens (ℝ × ℝ)} (hsub : closedSpatialDom ×ˢ T ⊆ (U_zt : Set (ℝ × ℝ)))
    {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ)
    (hγ_bar : lsys.toNonlinearOutputPDESystem.IsPDEOnlySolution T γ_bar)
    (hγ_U : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar_U : ContDiffOn ℝ ∞ γ_bar U_zt) :
    (lsys.toNonlinearPDESystemOn U_zt).IsLocalSymmetryGroup T (TauCeti.flowDomain
        ((superpositionVF γ γ_bar).toBundleVF (lsys.toNonlinearPDESystemOn U_zt).Edom))
      (bundleFlow (lsys.toNonlinearPDESystemOn U_zt).Edom (superpositionVF γ γ_bar)) := by
  rw [NonlinearPDESystem.isLocalSymmetryGroup_def]
  have hvf := contDiffOn_superpositionVF hγ_U hγ_bar_U
  obtain ⟨hopen, hsm, hord, h0, hinv, hadd⟩ :=
    bundleFlow_localGroup_laws (lsys.toNonlinearPDESystemOn U_zt) hvf.1 hvf.2
  have hsymm := (NonlinearPDESystem.isVerticalPDEOnlySymmetryGroup_def _ T _).mp
    (lsys.isVerticalPDEOnlySymmetryGroup_superpositionVF hT hsub hγ hγ_bar hγ_U hγ_bar_U)
  refine ⟨hopen, hsm, hord, h0, hinv, hadd, fun ε γ' hγ' hdom ↦
    NonlinearPDESystem.isPDEOnlySolution_congr (fun p hp ↦ by
      classical
      rw [flowSection_apply_mem _ _ (hdom p hp).1, applyVerticalTransform_def]
      split_ifs with hmem <;> [rfl; exact absurd (hdom p hp).1 hmem]) (hsymm ε γ' hγ' hdom)⟩

/-- **Remark 2 (full PDE + BC vertical symmetry group)**: `superpositionVF γ γ_bar` transforms
**every** full solution `γ'` into another full solution for all `ε : ℝ`. -/
theorem LinearPDESystem.isVerticalSymmetryGroup_superpositionVF
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {U_zt : Opens (ℝ × ℝ)} (hsub : closedSpatialDom ×ˢ T ⊆ (U_zt : Set (ℝ × ℝ)))
    {γ γ_bar : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ)
    (hγ_bar : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ_bar)
    (hγ_U : ContDiffOn ℝ ∞ γ U_zt) (hγ_bar_U : ContDiffOn ℝ ∞ γ_bar U_zt) :
    (lsys.toNonlinearPDESystemOn U_zt).IsVerticalSymmetryGroup T (superpositionVF γ γ_bar) := by
  rw [NonlinearPDESystem.isVerticalSymmetryGroup_def]; intro ε γ' hγ' _
  rw [NonlinearPDESystem.isPDESolution_def] at hγ'
  have hsup := (NonlinearPDESystem.isPDESolution_def _ T _).mp (lsys.isPDESolution_superposition
    hT hγ hγ_bar ((NonlinearPDESystem.isPDESolution_def _ T γ').mpr ⟨isPDEOnlySolution_toOutput
      hγ'.1, by simpa only [NonlinearPDESystem.satisfiesBoundaryConds_def,
        lsys.toNonlinearPDESystemOn_def] using hγ'.2⟩) ε)
  exact NonlinearPDESystem.isPDESolution_congr (fun p hp ↦ (flowSection_superpositionVF hγ_U
    hγ_bar_U ε γ' (hsub hp)).symm) ((NonlinearPDESystem.isPDESolution_def _ T _).mpr
    ⟨isPDEOnlySolution_fromOutput hsub hsup.1, by simpa only
      [NonlinearPDESystem.satisfiesBoundaryConds_def, lsys.toNonlinearPDESystemOn_def] using
      hsup.2⟩)

end SuperpositionSymmetry

end Papers.arxiv_1804_01717

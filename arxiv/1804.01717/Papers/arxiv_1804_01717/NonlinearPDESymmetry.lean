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

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.FlowInvariance
public import Papers.arxiv_1804_01717.ProlongedFlowEquivalence

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Nonlinear PDE Jet Representation and Vertical Symmetry Groups

Geometric formulation of nonlinear second-order PDEs with boundary conditions on `[0, 1] × T` as
regular zero-level sets `pdeVariety`, `bdyVarietyA`, and `bdyVarietyB` in `jet2Space`,
`bdySpaceAt Edom 0`, and `bdySpaceAt Edom 1`, together with smooth section solutions, local
symmetry groups, the infinitesimal Lie-derivative symmetry criterion (Theorem 1), and a
counterexample showing that the Lie-derivative conditions are sufficient but not necessary without
local solvability (Remark 1).

## Main declarations

- System & varieties: `NonlinearPDESystem`, `NonlinearPDESystem.pdeMap`,
  `NonlinearPDESystem.pdeVariety`, `NonlinearPDESystem.bdyMapA`, `NonlinearPDESystem.bdyVarietyA`,
  `NonlinearPDESystem.bdyMapB`, `NonlinearPDESystem.bdyVarietyB`, `NonlinearPDESystem.IsSmooth`,
  `NonlinearPDESystem.IsRegularBC`, `NonlinearPDESystem.isRegularValue_pdeMap`.
- Solutions & input `z`-independence: `NonlinearPDESystem.IsPDEOnlySolution`,
  `NonlinearPDESystem.SatisfiesBoundaryConds`, `NonlinearPDESystem.IsPDESolution`,
  `NonlinearPDESystem.IsPDEOnlySolution.input_indep_of_z`.
- Symmetry groups & Theorem 1: `NonlinearPDESystem.IsLocalSymmetryGroup`,
  `NonlinearPDESystem.IsVerticalPDEOnlySymmetryGroup`, `NonlinearPDESystem.IsVerticalSymmetryGroup`,
  `NonlinearPDESystem.prolong2Flow_mem_pdeVariety`,
  `NonlinearPDESystem.isVerticalSymmetryGroup_of_lieDeriv`,
  `NonlinearPDESystem.exists_pos_isPDESolution_flowSection_of_isCompact`.
- Remark 1 counterexample: `not_necessary_symmetryGroup_cond`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018):
  - Section II (geometric representation of PDEs)
  - Section III (Definition 1, Theorem 1, Remark 1;
    `arXiv:1804.01717v1`).

-/

public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### 1. Nonlinear PDE systems, jet maps, and regular submanifolds -/

section SystemDefs

/-- A second-order nonlinear PDE system on `[0, 1] × T` with `nx` state components, `nA` boundary
conditions at `z = 0`, and `nB` boundary conditions at `z = 1`. -/
@[ext]
structure NonlinearPDESystem (nx nA nB : ℕ) where
  /-- Open bundle domain `Edom ⊆ BundleCoord nx` on which the system is defined. -/
  Edom : Opens (BundleCoord nx)
  /-- Evolution right-hand side `f(z, t, x, u, x_z, x_{zz})` in `∂_t x = f(...)`. -/
  f : BundleCoord nx × (Fin nx → ℝ) × (Fin nx → ℝ) → (Fin nx → ℝ)
  /-- Boundary condition map `g(t, x, x_z)` at `z = 0`. -/
  g : ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) → (Fin nA → ℝ)
  /-- Boundary condition map `h(t, x, x_z)` at `z = 1`. -/
  h : ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) → (Fin nB → ℝ)

variable {nx nA nB : ℕ} (sys : NonlinearPDESystem nx nA nB)

private def pdeCoordMap (r : Jet2Coord nx) : (Fin nx → ℝ) × ℝ × ℝ × ℝ :=
  (r.1.xt - sys.f (r.1.1, r.1.xz, r.xzz), r.1.uz, r.uzz, r.uzt)

/-- Defining residual map for `S² ⊂ J²(Edom)` (Section II). -/
def NonlinearPDESystem.pdeMap (q : jet2Space sys.Edom) : (Fin nx → ℝ) × ℝ × ℝ × ℝ :=
  pdeCoordMap sys q.1

/-- PDE subvariety `S² := pdeMap⁻¹({0}) ⊆ jet2Space sys.Edom`. -/
def NonlinearPDESystem.pdeVariety : Set (jet2Space sys.Edom) :=
  sys.pdeMap ⁻¹' {0}

/-- Boundary residual map for `S_A¹ ⊂ B_A` at `z = 0`. -/
def NonlinearPDESystem.bdyMapA (q : bdySpaceAt sys.Edom 0) : Fin nA → ℝ :=
  sys.g (q.1.t, q.1.x, q.1.xz)

/-- Boundary subvariety `S_A¹ := bdyMapA⁻¹({0}) ⊆ bdySpaceAt sys.Edom 0`. -/
def NonlinearPDESystem.bdyVarietyA : Set (bdySpaceAt sys.Edom 0) :=
  sys.bdyMapA ⁻¹' {0}

/-- Boundary residual map for `S_B¹ ⊂ B_B` at `z = 1`. -/
def NonlinearPDESystem.bdyMapB (q : bdySpaceAt sys.Edom 1) : Fin nB → ℝ :=
  sys.h (q.1.t, q.1.x, q.1.xz)

/-- Boundary subvariety `S_B¹ := bdyMapB⁻¹({0}) ⊆ bdySpaceAt sys.Edom 1`. -/
def NonlinearPDESystem.bdyVarietyB : Set (bdySpaceAt sys.Edom 1) :=
  sys.bdyMapB ⁻¹' {0}

theorem NonlinearPDESystem.pdeMap_def (q : jet2Space sys.Edom) :
    sys.pdeMap q = (q.1.1.xt - sys.f (q.1.1.1, q.1.1.xz, q.1.xzz),
      q.1.1.uz, q.1.uzz, q.1.uzt) := by rfl

@[simp]
theorem NonlinearPDESystem.mem_pdeVariety_iff {q : jet2Space sys.Edom} :
    q ∈ sys.pdeVariety ↔ sys.pdeMap q = 0 := by exact Iff.rfl

theorem NonlinearPDESystem.bdyMapA_def (q : bdySpaceAt sys.Edom 0) :
    sys.bdyMapA q = sys.g (q.1.t, q.1.x, q.1.xz) := by rfl

@[simp]
theorem NonlinearPDESystem.mem_bdyVarietyA_iff {q : bdySpaceAt sys.Edom 0} :
    q ∈ sys.bdyVarietyA ↔ sys.bdyMapA q = 0 := by exact Iff.rfl

theorem NonlinearPDESystem.bdyMapB_def (q : bdySpaceAt sys.Edom 1) :
    sys.bdyMapB q = sys.h (q.1.t, q.1.x, q.1.xz) := by rfl

@[simp]
theorem NonlinearPDESystem.mem_bdyVarietyB_iff {q : bdySpaceAt sys.Edom 1} :
    q ∈ sys.bdyVarietyB ↔ sys.bdyMapB q = 0 := by exact Iff.rfl

/-- Smoothness (`C^∞`) of the defining maps `f`, `g`, `h` on their open jet domains. -/
def NonlinearPDESystem.IsSmooth : Prop :=
  (∀ q : jet2Space sys.Edom, ContDiffAt ℝ ∞ sys.f (q.1.1.1, q.1.1.xz, q.1.xzz)) ∧
  (∀ q : bdySpaceAt sys.Edom 0, ContDiffAt ℝ ∞ sys.g (q.1.t, q.1.x, q.1.xz)) ∧
  (∀ q : bdySpaceAt sys.Edom 1, ContDiffAt ℝ ∞ sys.h (q.1.t, q.1.x, q.1.xz))

theorem NonlinearPDESystem.isSmooth_iff :
    sys.IsSmooth ↔
      (∀ q : jet2Space sys.Edom, ContDiffAt ℝ ∞ sys.f (q.1.1.1, q.1.1.xz, q.1.xzz)) ∧
      (∀ q : bdySpaceAt sys.Edom 0, ContDiffAt ℝ ∞ sys.g (q.1.t, q.1.x, q.1.xz)) ∧
      (∀ q : bdySpaceAt sys.Edom 1, ContDiffAt ℝ ∞ sys.h (q.1.t, q.1.x, q.1.xz)) := by
  exact Iff.rfl

/-- Maximal-rank boundary condition hypothesis (`0` is a regular value of `bdyMapA` and
`bdyMapB`). -/
def NonlinearPDESystem.IsRegularBC : Prop :=
  TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nA → ℝ) sys.bdyMapA 0 ∧
  TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nB → ℝ) sys.bdyMapB 0

theorem NonlinearPDESystem.isRegularBC_iff :
    sys.IsRegularBC ↔
      TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nA → ℝ) sys.bdyMapA 0 ∧
      TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nB → ℝ) sys.bdyMapB 0 := by
  exact Iff.rfl

private theorem contDiffAt_pdeCoordMap {q : jet2Space sys.Edom}
    (hf : ContDiffAt ℝ ∞ sys.f (q.1.1.1, q.1.1.xz, q.1.xzz)) :
    ContDiffAt ℝ ∞ (pdeCoordMap sys) q.1 := by
  have harg : ContDiff ℝ ∞ (fun r : Jet2Coord nx ↦ (r.1.1, r.1.xz, r.xzz)) :=
    Jet2Coord.contDiff_base.prodMk
      ((Jet1Coord.contDiff_xz.comp Jet2Coord.contDiff_jet1).prodMk Jet2Coord.contDiff_xzz)
  have hfcomp : ContDiffAt ℝ ∞ (fun r : Jet2Coord nx ↦ sys.f (r.1.1, r.1.xz, r.xzz)) q.1 :=
    hf.comp q.1 harg.contDiffAt
  have hxt : ContDiff ℝ ∞ (fun r : Jet2Coord nx ↦ r.1.xt) :=
    Jet1Coord.contDiff_xt.comp Jet2Coord.contDiff_jet1
  have huz : ContDiff ℝ ∞ (fun r : Jet2Coord nx ↦ r.1.uz) :=
    Jet1Coord.contDiff_uz.comp Jet2Coord.contDiff_jet1
  exact (hxt.contDiffAt.sub hfcomp).prodMk
    (huz.contDiffAt.prodMk (Jet2Coord.contDiff_uzz.contDiffAt.prodMk
      Jet2Coord.contDiff_uzt.contDiffAt))

/-- Smoothness (`C^∞`) of `sys.pdeMap` on `jet2Space sys.Edom`. -/
theorem NonlinearPDESystem.contMDiff_pdeMap (hs : sys.IsSmooth) :
    ContMDiff 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, (Fin nx → ℝ) × ℝ × ℝ × ℝ) ∞ sys.pdeMap := fun q ↦
  (contDiffAt_pdeCoordMap sys (hs.1 q)).contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt

/-- Smoothness (`C^∞`) of `sys.bdyMapA` on `bdySpaceAt sys.Edom 0`. -/
theorem NonlinearPDESystem.contMDiff_bdyMapA (hs : sys.IsSmooth) :
    ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nA → ℝ) ∞ sys.bdyMapA := fun q ↦ by
  have harg : ContDiff ℝ ∞ (fun r : BdyJetCoord nx ↦ (r.t, r.x, r.xz)) :=
    BdyJetCoord.contDiff_t.prodMk (BdyJetCoord.contDiff_x.prodMk BdyJetCoord.contDiff_xz)
  have hg : ContDiffAt ℝ ∞ (fun r : BdyJetCoord nx ↦ sys.g (r.t, r.x, r.xz)) q.1 :=
    (hs.2.1 q).comp q.1 harg.contDiffAt
  exact hg.contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt

/-- Smoothness (`C^∞`) of `sys.bdyMapB` on `bdySpaceAt sys.Edom 1`. -/
theorem NonlinearPDESystem.contMDiff_bdyMapB (hs : sys.IsSmooth) :
    ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nB → ℝ) ∞ sys.bdyMapB := fun q ↦ by
  have harg : ContDiff ℝ ∞ (fun r : BdyJetCoord nx ↦ (r.t, r.x, r.xz)) :=
    BdyJetCoord.contDiff_t.prodMk (BdyJetCoord.contDiff_x.prodMk BdyJetCoord.contDiff_xz)
  have hh : ContDiffAt ℝ ∞ (fun r : BdyJetCoord nx ↦ sys.h (r.t, r.x, r.xz)) q.1 :=
    (hs.2.2 q).comp q.1 harg.contDiffAt
  exact hh.contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt

/-- The PDE map `sys.pdeMap` automatically has maximal rank (`0` is a regular value) because the
evolution variables `(x_t, u_z, u_{zz}, u_{zt})` do not enter `sys.f`. -/
theorem NonlinearPDESystem.isRegularValue_pdeMap (hs : sys.IsSmooth) :
    TauCeti.IsRegularValue 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, (Fin nx → ℝ) × ℝ × ℝ × ℝ) sys.pdeMap 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro q _
  rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
  rintro ⟨a, b₁, b₂, b₃⟩
  let w : Jet2Coord nx := (((0, 0, 0, 0), 0, a, b₁, 0), 0, 0, 0, b₂, b₃, 0)
  refine ⟨w, ?_⟩
  have hdiff : DifferentiableAt ℝ (pdeCoordMap sys) q.1 :=
    (contDiffAt_pdeCoordMap sys (hs.1 q)).differentiableAt (by simp)
  have hmv := TauCeti.mvfderiv_comp_apply_of_differentiableAt hdiff
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) w
  have hsub := TauCeti.Manifold.mvfderiv_subtype_val_apply (𝕜 := ℝ) (U := jet2Space sys.Edom)
    (x := q) (v := w)
  rw [hsub] at hmv
  have hL : HasDerivAt (fun s : ℝ ↦ q.1 + s • w) w 0 := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa only [one_smul] using hsm.const_add q.1
  have hcomp : HasDerivAt (fun s : ℝ ↦ pdeCoordMap sys (q.1 + s • w))
      (fderiv ℝ (pdeCoordMap sys) q.1 w) 0 := by
    have hfd : HasFDerivAt (pdeCoordMap sys) (fderiv ℝ (pdeCoordMap sys) q.1)
        (q.1 + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hL
  have hline : (fun s : ℝ ↦ pdeCoordMap sys (q.1 + s • w)) =
      fun s : ℝ ↦ pdeCoordMap sys q.1 + s • (a, b₁, b₂, b₃) := by
    funext s
    have h1 : (q.1 + s • w).1.1 = q.1.1.1 := by ext <;> simp [w]
    have hxz : (q.1 + s • w).1.xz = q.1.1.xz := by
      simp [Jet1Coord.xz_def, w]
    have hxzz : (q.1 + s • w).xzz = q.1.xzz := by
      simp [Jet2Coord.xzz_def, w]
    have hxt : (q.1 + s • w).1.xt = q.1.1.xt + s • a := by
      simp [Jet1Coord.xt_def, w]
    have huz : (q.1 + s • w).1.uz = q.1.1.uz + s * b₁ := by
      simp [Jet1Coord.uz_def, w, smul_eq_mul]
    have huzz : (q.1 + s • w).uzz = q.1.uzz + s * b₂ := by
      simp [Jet2Coord.uzz_def, w, smul_eq_mul]
    have huzt : (q.1 + s • w).uzt = q.1.uzt + s * b₃ := by
      simp [Jet2Coord.uzt_def, w, smul_eq_mul]
    dsimp only [pdeCoordMap]
    rw [h1, hxz, hxzz, hxt, huz, huzz, huzt]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp [sub_add_eq_add_sub, smul_eq_mul]
  have hderiv2 : HasDerivAt (fun s : ℝ ↦ pdeCoordMap sys (q.1 + s • w)) (a, b₁, b₂, b₃) 0 := by
    rw [hline]
    have hsm : HasDerivAt (fun s : ℝ ↦ s • (a, b₁, b₂, b₃)) ((1 : ℝ) • (a, b₁, b₂, b₃)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (a, b₁, b₂, b₃)
    simpa only [one_smul] using hsm.const_add (pdeCoordMap sys q.1)
  change (mvfderiv 𝓘(ℝ, Jet2Coord nx) (pdeCoordMap sys ∘ Subtype.val) q) w = (a, b₁, b₂, b₃)
  rw [hmv]
  exact hcomp.unique hderiv2

/-- `sys.pdeVariety` is a `C^∞` embedded submanifold of `jet2Space sys.Edom`. -/
theorem NonlinearPDESystem.isEmbeddedSubmanifold_pdeVariety (hs : sys.IsSmooth) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Jet2Coord nx) ∞
      (Module.finrank ℝ (Jet2Coord nx) - Module.finrank ℝ ((Fin nx → ℝ) × ℝ × ℝ × ℝ))
      sys.pdeVariety := by
  refine Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp)
    (sys.contMDiff_pdeMap hs) BoundarylessManifold.isInteriorPoint
    (sys.isRegularValue_pdeMap hs) ?_
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
  omega

/-- `sys.bdyVarietyA` is a `C^∞` embedded submanifold of `bdySpaceAt sys.Edom 0` when
`sys.IsRegularBC` holds and `nA ≤ Module.finrank ℝ (BdyJetCoord nx)`. -/
theorem NonlinearPDESystem.isEmbeddedSubmanifold_bdyVarietyA (hs : sys.IsSmooth)
    (hreg : sys.IsRegularBC)
    (hdim : Module.finrank ℝ (Fin nA → ℝ) ≤ Module.finrank ℝ (BdyJetCoord nx)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, BdyJetCoord nx) ∞
      (Module.finrank ℝ (BdyJetCoord nx) - Module.finrank ℝ (Fin nA → ℝ))
      sys.bdyVarietyA :=
  Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp)
    (sys.contMDiff_bdyMapA hs) BoundarylessManifold.isInteriorPoint hreg.1 hdim

/-- `sys.bdyVarietyB` is a `C^∞` embedded submanifold of `bdySpaceAt sys.Edom 1` when
`sys.IsRegularBC` holds and `nB ≤ Module.finrank ℝ (BdyJetCoord nx)`. -/
theorem NonlinearPDESystem.isEmbeddedSubmanifold_bdyVarietyB (hs : sys.IsSmooth)
    (hreg : sys.IsRegularBC)
    (hdim : Module.finrank ℝ (Fin nB → ℝ) ≤ Module.finrank ℝ (BdyJetCoord nx)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, BdyJetCoord nx) ∞
      (Module.finrank ℝ (BdyJetCoord nx) - Module.finrank ℝ (Fin nB → ℝ))
      sys.bdyVarietyB :=
  Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp)
    (sys.contMDiff_bdyMapB hs) BoundarylessManifold.isInteriorPoint hreg.2 hdim

end SystemDefs

/-! ### 2. Smooth sections, PDE solutions, and `z`-independence of `γ_u` -/

section Solutions

variable {nx nA nB : ℕ} (sys : NonlinearPDESystem nx nA nB)

/-- Smooth section solution of the PDE (Section II) on `[0, 1] × T`
without boundary conditions. -/
def NonlinearPDESystem.IsPDEOnlySolution (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) ∧
  (∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ sys.Edom) ∧
  (∀ p ∈ spatialDom ×ˢ T,
    let q := j2Section γ (closedSpatialDom ×ˢ T) p
    q.1.xt = sys.f (bundleSection γ p, q.1.xz, q.xzz) ∧
      q.1.uz = 0 ∧ q.uzz = 0 ∧ q.uzt = 0)

theorem NonlinearPDESystem.isPDEOnlySolution_def (T : Set ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) :
    sys.IsPDEOnlySolution T γ =
      (ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) ∧
      (∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ sys.Edom) ∧
      (∀ p ∈ spatialDom ×ˢ T,
        let q := j2Section γ (closedSpatialDom ×ˢ T) p
        q.1.xt = sys.f (bundleSection γ p, q.1.xz, q.xzz) ∧
          q.1.uz = 0 ∧ q.uzz = 0 ∧ q.uzt = 0)) := by rfl

/-- Geometric submanifold characterization of `IsPDEOnlySolution` (Section II):
`j²(γ)(Ω × T) ⊆ S²`. -/
theorem NonlinearPDESystem.isPDEOnlySolution_iff_mem_pdeVariety {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} :
    sys.IsPDEOnlySolution T γ ↔
      ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) ∧
      (∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ sys.Edom) ∧
      (∀ p ∈ spatialDom ×ˢ T, ∀ hp : bundleSection γ p ∈ sys.Edom,
        (⟨j2Section γ (closedSpatialDom ×ˢ T) p, hp⟩ : jet2Space sys.Edom) ∈
          sys.pdeVariety) := by
  constructor
  · rintro ⟨hγ, hE, hpde⟩
    refine ⟨hγ, hE, fun p hp hpE ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hpde p hp
    rw [NonlinearPDESystem.mem_pdeVariety_iff, NonlinearPDESystem.pdeMap_def]
    have hb : (j2Section γ (closedSpatialDom ×ˢ T) p).1.1 = bundleSection γ p := rfl
    rw [hb]
    exact Prod.ext (sub_eq_zero.mpr h1) (Prod.ext h2 (Prod.ext h3 h4))
  · rintro ⟨hγ, hE, hpde⟩
    refine ⟨hγ, hE, fun p hp ↦ ?_⟩
    have hpE := hE p ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
    have hmem := hpde p hp hpE
    rw [NonlinearPDESystem.mem_pdeVariety_iff, NonlinearPDESystem.pdeMap_def] at hmem
    have h1 : (j2Section γ (closedSpatialDom ×ˢ T) p).1.xt -
        sys.f ((j2Section γ (closedSpatialDom ×ˢ T) p).1.1,
          (j2Section γ (closedSpatialDom ×ˢ T) p).1.xz,
          (j2Section γ (closedSpatialDom ×ˢ T) p).xzz) = 0 := congrArg Prod.fst hmem
    have h2 : (j2Section γ (closedSpatialDom ×ˢ T) p).1.uz = 0 :=
      congrArg (fun x ↦ x.2.1) hmem
    have h3 : (j2Section γ (closedSpatialDom ×ˢ T) p).uzz = 0 :=
      congrArg (fun x ↦ x.2.2.1) hmem
    have h4 : (j2Section γ (closedSpatialDom ×ˢ T) p).uzt = 0 :=
      congrArg (fun x ↦ x.2.2.2) hmem
    exact ⟨sub_eq_zero.mp h1, h2, h3, h4⟩

/-- Boundary conditions (Section II) for a section `γ` on
`[0, 1] × T`. -/
def NonlinearPDESystem.SatisfiesBoundaryConds (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) : Prop :=
  (∀ t ∈ T, sys.g (t, (γ (0, t)).1, (j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t).xz) = 0) ∧
  (∀ t ∈ T, sys.h (t, (γ (1, t)).1, (j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t).xz) = 0)

theorem NonlinearPDESystem.satisfiesBoundaryConds_def (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) :
    sys.SatisfiesBoundaryConds T γ =
      ((∀ t ∈ T, sys.g (t, (γ (0, t)).1, (j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t).xz) = 0) ∧
      (∀ t ∈ T, sys.h (t, (γ (1, t)).1, (j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t).xz) = 0)) := by
  rfl

/-- Geometric submanifold characterization of `SatisfiesBoundaryConds`: under `bundleSection γ p ∈
sys.Edom`, `j¹(γ)|_{z=0}(t) ∈ S_A¹` and `j¹(γ)|_{z=1}(t) ∈ S_B¹`. -/
theorem NonlinearPDESystem.satisfiesBoundaryConds_iff_mem_bdyVariety {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hE : ∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ sys.Edom) :
    sys.SatisfiesBoundaryConds T γ ↔
      (∀ t ∈ T, ∀ hp : bundleSection γ (0, t) ∈ sys.Edom,
        (⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t, hp⟩ : bdySpaceAt sys.Edom 0) ∈
          sys.bdyVarietyA) ∧
      (∀ t ∈ T, ∀ hp : bundleSection γ (1, t) ∈ sys.Edom,
        (⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t, hp⟩ : bdySpaceAt sys.Edom 1) ∈
          sys.bdyVarietyB) := by
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨fun t ht _ ↦ hA t ht, fun t ht _ ↦ hB t ht⟩
  · rintro ⟨hA, hB⟩
    exact ⟨fun t ht ↦ hA t ht (hE (0, t) ⟨zero_mem_closedSpatialDom, ht⟩),
      fun t ht ↦ hB t ht (hE (1, t) ⟨one_mem_closedSpatialDom, ht⟩)⟩

/-- Full smooth solution of `sys` (both PDE and boundary conditions) on `[0, 1] × T`. -/
def NonlinearPDESystem.IsPDESolution (T : Set ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) : Prop :=
  sys.IsPDEOnlySolution T γ ∧ sys.SatisfiesBoundaryConds T γ

theorem NonlinearPDESystem.isPDESolution_def (T : Set ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) :
    sys.IsPDESolution T γ = (sys.IsPDEOnlySolution T γ ∧ sys.SatisfiesBoundaryConds T γ) := by
  rfl

/-- Full geometric submanifold characterization of `IsPDESolution`:
`j²(γ)(Ω × T) ⊆ S²`, `j¹(γ)|_{z=0}({0} × T) ⊆ S_A¹`, and `j¹(γ)|_{z=1}({1} × T) ⊆ S_B¹`. -/
theorem NonlinearPDESystem.isPDESolution_iff_mem_varieties {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} :
    sys.IsPDESolution T γ ↔
      ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) ∧
      (∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ sys.Edom) ∧
      (∀ p ∈ spatialDom ×ˢ T, ∀ hp : bundleSection γ p ∈ sys.Edom,
        (⟨j2Section γ (closedSpatialDom ×ˢ T) p, hp⟩ : jet2Space sys.Edom) ∈
          sys.pdeVariety) ∧
      (∀ t ∈ T, ∀ hp : bundleSection γ (0, t) ∈ sys.Edom,
        (⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t, hp⟩ : bdySpaceAt sys.Edom 0) ∈
          sys.bdyVarietyA) ∧
      (∀ t ∈ T, ∀ hp : bundleSection γ (1, t) ∈ sys.Edom,
        (⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t, hp⟩ : bdySpaceAt sys.Edom 1) ∈
          sys.bdyVarietyB) := by
  constructor
  · rintro ⟨hpde, hbc⟩
    rcases (sys.isPDEOnlySolution_iff_mem_pdeVariety).mp hpde with ⟨hγ, hE, hS2⟩
    rcases (sys.satisfiesBoundaryConds_iff_mem_bdyVariety hE).mp hbc with ⟨hA, hB⟩
    exact ⟨hγ, hE, hS2, hA, hB⟩
  · rintro ⟨hγ, hE, hS2, hA, hB⟩
    exact ⟨(sys.isPDEOnlySolution_iff_mem_pdeVariety).mpr ⟨hγ, hE, hS2⟩,
      (sys.satisfiesBoundaryConds_iff_mem_bdyVariety hE).mpr ⟨hA, hB⟩⟩

/-- Slice derivative lemma: for `γ` smooth on `[0, 1] × T`, `z ↦ F (z, t)` has derivative
`partialZ F ([0, 1] × T) (z, t)` at every interior point `z ∈ (0, 1)`. -/
theorem hasDerivAt_sliceZ_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {T : Set ℝ} {t z : ℝ} (ht : t ∈ T) (hz : z ∈ spatialDom)
    (hF : ContDiffOn ℝ 1 F (closedSpatialDom ×ˢ T)) :
    HasDerivAt (fun z' ↦ F (z', t)) (partialZ F (closedSpatialDom ×ˢ T) (z, t)) z := by
  have hz_mem : (z, t) ∈ closedSpatialDom ×ˢ T := ⟨spatialDom_subset_closedSpatialDom hz, ht⟩
  have hFd : DifferentiableWithinAt ℝ F (closedSpatialDom ×ˢ T) (z, t) :=
    (hF (z, t) hz_mem).differentiableWithinAt one_ne_zero
  have hι : HasDerivWithinAt (fun z' : ℝ ↦ (z', t)) ((1 : ℝ), (0 : ℝ)) closedSpatialDom z :=
    (hasDerivAt_id z).hasDerivWithinAt.prodMk (hasDerivAt_const z t).hasDerivWithinAt
  have hmap : MapsTo (fun z' : ℝ ↦ (z', t)) closedSpatialDom (closedSpatialDom ×ˢ T) :=
    fun z' hz' ↦ ⟨hz', ht⟩
  have hcomp : HasDerivWithinAt (fun z' ↦ F (z', t))
      (partialZ F (closedSpatialDom ×ˢ T) (z, t)) closedSpatialDom z :=
    hFd.hasFDerivWithinAt.comp_hasDerivWithinAt z hι hmap
  exact hcomp.hasDerivAt
    (Filter.mem_of_superset (isOpen_spatialDom.mem_nhds hz) spatialDom_subset_closedSpatialDom)

/-- Slice derivative lemma: for `γ` smooth on `[0, 1] × T` and `t₀ ∈ interior T`, `t ↦ F (z, t)`
has derivative `partialT F ([0, 1] × T) (z, t₀)` at `t₀` whenever `T` has unique derivatives, or
on `[0, ∞)` / `[0, τ]` at `t₀ ∈ T` as a within-derivative. -/
theorem hasDerivWithinAt_sliceT_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {T : Set ℝ} {z t : ℝ} (hz : z ∈ closedSpatialDom) (ht : t ∈ T)
    (hF : ContDiffOn ℝ 1 F (closedSpatialDom ×ˢ T)) :
    HasDerivWithinAt (fun t' ↦ F (z, t')) (partialT F (closedSpatialDom ×ˢ T) (z, t)) T t := by
  have hz_mem : (z, t) ∈ closedSpatialDom ×ˢ T := ⟨hz, ht⟩
  have hFd : DifferentiableWithinAt ℝ F (closedSpatialDom ×ˢ T) (z, t) :=
    (hF (z, t) hz_mem).differentiableWithinAt one_ne_zero
  have hι : HasDerivWithinAt (fun t' : ℝ ↦ (z, t')) ((0 : ℝ), (1 : ℝ)) T t :=
    (hasDerivAt_const t z).hasDerivWithinAt.prodMk (hasDerivAt_id t).hasDerivWithinAt
  have hmap : MapsTo (fun t' : ℝ ↦ (z, t')) T (closedSpatialDom ×ˢ T) := fun t' ht' ↦ ⟨hz, ht'⟩
  exact hFd.hasFDerivWithinAt.comp_hasDerivWithinAt t hι hmap

/-- Any smooth PDE solution `γ` has input component `γ_u(z, t)` independent of the spatial
coordinate `z ∈ [0, 1]` (Section II). -/
theorem NonlinearPDESystem.IsPDEOnlySolution.input_indep_of_z {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hsol : sys.IsPDEOnlySolution T γ)
    {t z₁ z₂ : ℝ} (ht : t ∈ T) (hz₁ : z₁ ∈ closedSpatialDom) (hz₂ : z₂ ∈ closedSpatialDom) :
    (γ (z₁, t)).2 = (γ (z₂, t)).2 := by
  have hγu : ContDiffOn ℝ 1 (fun q ↦ (γ q).2) (closedSpatialDom ×ˢ T) :=
    (contDiff_snd.comp_contDiffOn hsol.1).of_le (by simp)
  have hcont : ContinuousOn (fun z ↦ (γ (z, t)).2) closedSpatialDom :=
    hγu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz ↦ ⟨hz, ht⟩
  have hdiff_int : DifferentiableOn ℝ (fun z ↦ (γ (z, t)).2) spatialDom :=
    fun z hz ↦ (hasDerivAt_sliceZ_of_contDiffOn ht hz hγu).differentiableAt.differentiableWithinAt
  have hderiv : spatialDom.EqOn (deriv (fun z' ↦ (γ (z', t)).2)) 0 := by
    intro z hz
    have hd := hasDerivAt_sliceZ_of_contDiffOn ht hz hγu
    rw [hd.deriv]
    exact (hsol.2.2 (z, t) ⟨hz, ht⟩).2.1
  obtain ⟨c, hc⟩ := isOpen_spatialDom.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    hdiff_int hderiv
  have hconst_closed : ∀ z ∈ closedSpatialDom, (γ (z, t)).2 = c := by
    intro z hz
    have hzcl : z ∈ closure spatialDom := by rwa [closure_spatialDom]
    have : NeBot (𝓝[spatialDom] z) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
    have ht1 : Tendsto (fun z' ↦ (γ (z', t)).2) (𝓝[spatialDom] z) (𝓝 (γ (z, t)).2) :=
      (hcont z hz).mono_left (nhdsWithin_mono z spatialDom_subset_closedSpatialDom)
    have ht2 : Tendsto (fun z' ↦ (γ (z', t)).2) (𝓝[spatialDom] z) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z' hz' ↦ (hc z' hz').symm)
    exact tendsto_nhds_unique ht1 ht2
  exact (hconst_closed z₁ hz₁).trans (hconst_closed z₂ hz₂).symm

/-- By continuity of `j²(γ)` and `sys.f`, the PDE equations of a smooth solution `γ` extend from
`Ω × T` to `Ω̄ × T = [0, 1] × T` whenever `sys.IsSmooth` and `closure (interior T) = T`. -/
theorem NonlinearPDESystem.IsPDEOnlySolution.pde_at_closedSpatial {T : Set ℝ}
    (hs : sys.IsSmooth) (hT : UniqueDiffOn ℝ T) (hTcl : closure (interior T) = T)
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hsol : sys.IsPDEOnlySolution T γ)
    {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ T) :
    let q := j2Section γ (closedSpatialDom ×ˢ T) p
    q.1.xt = sys.f (bundleSection γ p, q.1.xz, q.xzz) ∧
      q.1.uz = 0 ∧ q.uzz = 0 ∧ q.uzt = 0 := by
  have hj2_cont : ContinuousWithinAt (j2Section γ (closedSpatialDom ×ˢ T))
      (closedSpatialDom ×ˢ T) p :=
    (contDiffOn_j2Section hsol.1 (uniqueDiffOn_closedSpatial_prod hT) (m := 0)
      (by simp)).continuousOn p hp
  have hpE : bundleSection γ p ∈ sys.Edom := hsol.2.1 p hp
  let qp : jet2Space sys.Edom := ⟨j2Section γ (closedSpatialDom ×ˢ T) p, hpE⟩
  have hf_cont : ContinuousAt (fun r : Jet2Coord nx ↦ pdeCoordMap sys r)
      (j2Section γ (closedSpatialDom ×ˢ T) p) :=
    (contDiffAt_pdeCoordMap sys (hs.1 qp)).continuousAt
  have hcomp_cwa : ContinuousWithinAt
      (fun r ↦ pdeCoordMap sys (j2Section γ (closedSpatialDom ×ˢ T) r))
      (closedSpatialDom ×ˢ T) p := hf_cont.comp_continuousWithinAt hj2_cont
  have hsub : interior (closedSpatialDom ×ˢ T) ⊆ spatialDom ×ˢ T := by
    rw [interior_prod_eq, interior_closedSpatialDom]
    exact Set.prod_mono Subset.rfl interior_subset
  have hzero_int : ∀ r ∈ interior (closedSpatialDom ×ˢ T),
      pdeCoordMap sys (j2Section γ (closedSpatialDom ×ˢ T) r) = 0 := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hsol.2.2 r (hsub hr)
    have hb : (j2Section γ (closedSpatialDom ×ˢ T) r).1.1 = bundleSection γ r := rfl
    change ((j2Section γ (closedSpatialDom ×ˢ T) r).1.xt -
        sys.f ((j2Section γ (closedSpatialDom ×ˢ T) r).1.1,
          (j2Section γ (closedSpatialDom ×ˢ T) r).1.xz,
          (j2Section γ (closedSpatialDom ×ˢ T) r).xzz),
      (j2Section γ (closedSpatialDom ×ˢ T) r).1.uz,
      (j2Section γ (closedSpatialDom ×ˢ T) r).uzz,
      (j2Section γ (closedSpatialDom ×ˢ T) r).uzt) = 0
    rw [hb]
    exact Prod.ext (sub_eq_zero.mpr h1) (Prod.ext h2 (Prod.ext h3 h4))
  have hcl : p ∈ closure (interior (closedSpatialDom ×ˢ T)) := by
    rwa [closure_interior_closedSpatial_prod hTcl]
  have : NeBot (𝓝[interior (closedSpatialDom ×ˢ T)] p) :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  have ht1 : Tendsto (fun r ↦ pdeCoordMap sys (j2Section γ (closedSpatialDom ×ˢ T) r))
      (𝓝[interior (closedSpatialDom ×ˢ T)] p)
      (𝓝 (pdeCoordMap sys (j2Section γ (closedSpatialDom ×ˢ T) p))) :=
    hcomp_cwa.mono_left (nhdsWithin_mono p interior_subset)
  have ht2 : Tendsto (fun r ↦ pdeCoordMap sys (j2Section γ (closedSpatialDom ×ˢ T) r))
      (𝓝[interior (closedSpatialDom ×ˢ T)] p) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ (hzero_int r hr).symm)
  have hzero_p : pdeCoordMap sys (j2Section γ (closedSpatialDom ×ˢ T) p) = 0 :=
    tendsto_nhds_unique ht1 ht2
  have h1 : (j2Section γ (closedSpatialDom ×ˢ T) p).1.xt -
      sys.f ((j2Section γ (closedSpatialDom ×ˢ T) p).1.1,
        (j2Section γ (closedSpatialDom ×ˢ T) p).1.xz,
        (j2Section γ (closedSpatialDom ×ˢ T) p).xzz) = 0 := congrArg Prod.fst hzero_p
  have h2 : (j2Section γ (closedSpatialDom ×ˢ T) p).1.uz = 0 :=
    congrArg (fun x ↦ x.2.1) hzero_p
  have h3 : (j2Section γ (closedSpatialDom ×ˢ T) p).uzz = 0 :=
    congrArg (fun x ↦ x.2.2.1) hzero_p
  have h4 : (j2Section γ (closedSpatialDom ×ˢ T) p).uzt = 0 :=
    congrArg (fun x ↦ x.2.2.2) hzero_p
  exact ⟨sub_eq_zero.mp h1, h2, h3, h4⟩

end Solutions

/-! ### 3. Symmetry groups and Theorem 1 -/

section SymmetryGroups

variable {nx nA nB : ℕ} (sys : NonlinearPDESystem nx nA nB)

/-- Action of a general bundle map `Φ : sys.Edom → sys.Edom` on a section `γ` when `Φ` preserves
the base coordinates `(z, t)` (vertical transformation). -/
def applyVerticalTransform (Φ : sys.Edom → sys.Edom)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (r : ℝ × ℝ) : (Fin nx → ℝ) × ℝ := by
  classical
  exact if h : bundleSection γ r ∈ sys.Edom then
    let p := (Φ ⟨bundleSection γ r, h⟩).1
    (p.x, p.u)
  else γ r

theorem applyVerticalTransform_def (Φ : sys.Edom → sys.Edom)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (r : ℝ × ℝ) :
    applyVerticalTransform sys Φ γ r =
      (by classical
        exact if h : bundleSection γ r ∈ sys.Edom then
          let p := (Φ ⟨bundleSection γ r, h⟩).1
          (p.x, p.u)
        else γ r) := by rfl

/-- Definition 1 (Section III): a local 1-parameter vertical transformation group
`Φ_ε` acting on an open domain `D ⊆ ℝ × sys.Edom` is a symmetry group of the PDE
(Section II) if `D` is open with `OrdConnected` parameter slices around `0`,
`(ε, p) ↦ Φ_ε(p)` is smooth on `D`, `Φ_0 = id`, `Φ_{-ε} ∘ Φ_ε = id`, the local 1-parameter
group composition law holds on `D`, `Φ_ε` preserves `(z, t)`, and whenever `γ` is a PDE solution
and `Φ_ε ∘ γ` is defined on `[0, 1] × T`, `Φ_ε ∘ γ` is again a PDE solution. -/
def NonlinearPDESystem.IsLocalSymmetryGroup (T : Set ℝ)
    (D : Set (ℝ × sys.Edom)) (Φ : ℝ → sys.Edom → sys.Edom) : Prop :=
  IsOpen D ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, BundleCoord nx)) 𝓘(ℝ, BundleCoord nx) ∞
    (fun q : ℝ × sys.Edom ↦ Φ q.1 q.2) D ∧
  (∀ p : sys.Edom, Set.OrdConnected {ε : ℝ | (ε, p) ∈ D}) ∧
  (∀ p : sys.Edom, (0, p) ∈ D ∧ Φ 0 p = p) ∧
  (∀ ε : ℝ, ∀ p : sys.Edom, (ε, p) ∈ D →
    (-ε, Φ ε p) ∈ D ∧ Φ (-ε) (Φ ε p) = p ∧ (Φ ε p).1.z = p.1.z ∧ (Φ ε p).1.t = p.1.t) ∧
  (∀ ε₁ ε₂ : ℝ, ∀ p : sys.Edom, (ε₁, p) ∈ D → (ε₂, Φ ε₁ p) ∈ D → (ε₁ + ε₂, p) ∈ D →
    Φ ε₂ (Φ ε₁ p) = Φ (ε₁ + ε₂) p) ∧
  (∀ ε : ℝ, ∀ γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ, sys.IsPDEOnlySolution T γ →
    (∀ p ∈ closedSpatialDom ×ˢ T,
      ∃ h : bundleSection γ p ∈ sys.Edom, (ε, ⟨bundleSection γ p, h⟩) ∈ D) →
    sys.IsPDEOnlySolution T (applyVerticalTransform sys (Φ ε) γ))

theorem NonlinearPDESystem.isLocalSymmetryGroup_def (T : Set ℝ)
    (D : Set (ℝ × sys.Edom)) (Φ : ℝ → sys.Edom → sys.Edom) :
    sys.IsLocalSymmetryGroup T D Φ =
      (IsOpen D ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, BundleCoord nx)) 𝓘(ℝ, BundleCoord nx) ∞
        (fun q : ℝ × sys.Edom ↦ Φ q.1 q.2) D ∧
      (∀ p : sys.Edom, Set.OrdConnected {ε : ℝ | (ε, p) ∈ D}) ∧
      (∀ p : sys.Edom, (0, p) ∈ D ∧ Φ 0 p = p) ∧
      (∀ ε : ℝ, ∀ p : sys.Edom, (ε, p) ∈ D →
        (-ε, Φ ε p) ∈ D ∧ Φ (-ε) (Φ ε p) = p ∧ (Φ ε p).1.z = p.1.z ∧ (Φ ε p).1.t = p.1.t) ∧
      (∀ ε₁ ε₂ : ℝ, ∀ p : sys.Edom, (ε₁, p) ∈ D → (ε₂, Φ ε₁ p) ∈ D → (ε₁ + ε₂, p) ∈ D →
        Φ ε₂ (Φ ε₁ p) = Φ (ε₁ + ε₂) p) ∧
      (∀ ε : ℝ, ∀ γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ, sys.IsPDEOnlySolution T γ →
        (∀ p ∈ closedSpatialDom ×ˢ T,
          ∃ h : bundleSection γ p ∈ sys.Edom, (ε, ⟨bundleSection γ p, h⟩) ∈ D) →
        sys.IsPDEOnlySolution T (applyVerticalTransform sys (Φ ε) γ))) := by rfl

/-- Vertical 1-parameter symmetry group property for the PDE alone (Section II),
generated by the local flow `bundleFlow sys.Edom v` of a vertical vector field `v`. -/
def NonlinearPDESystem.IsVerticalPDEOnlySymmetryGroup (T : Set ℝ) (v : VerticalVF nx) : Prop :=
  ∀ (ε : ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ), sys.IsPDEOnlySolution T γ →
    (∀ p ∈ closedSpatialDom ×ˢ T, ∃ h : bundleSection γ p ∈ sys.Edom,
      (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) →
    sys.IsPDEOnlySolution T (flowSection sys.Edom v ε γ)

theorem NonlinearPDESystem.isVerticalPDEOnlySymmetryGroup_def (T : Set ℝ) (v : VerticalVF nx) :
    sys.IsVerticalPDEOnlySymmetryGroup T v =
      (∀ (ε : ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ), sys.IsPDEOnlySolution T γ →
        (∀ p ∈ closedSpatialDom ×ˢ T, ∃ h : bundleSection γ p ∈ sys.Edom,
          (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) →
        sys.IsPDEOnlySolution T (flowSection sys.Edom v ε γ)) := by rfl

/-- Vertical 1-parameter symmetry group property for the full PDE + BC system
(Section III): whenever `γ` is a solution of PDE + BC and the
vertical flow of `v` is defined on `γ([0, 1] × T)` at parameter `ε`, `flowSection sys.Edom v ε γ`
is again a solution of PDE + BC. -/
def NonlinearPDESystem.IsVerticalSymmetryGroup (T : Set ℝ) (v : VerticalVF nx) : Prop :=
  ∀ (ε : ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ), sys.IsPDESolution T γ →
    (∀ p ∈ closedSpatialDom ×ˢ T, ∃ h : bundleSection γ p ∈ sys.Edom,
      (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) →
    sys.IsPDESolution T (flowSection sys.Edom v ε γ)

theorem NonlinearPDESystem.isVerticalSymmetryGroup_def (T : Set ℝ) (v : VerticalVF nx) :
    sys.IsVerticalSymmetryGroup T v =
      (∀ (ε : ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ), sys.IsPDESolution T γ →
        (∀ p ∈ closedSpatialDom ×ˢ T, ∃ h : bundleSection γ p ∈ sys.Edom,
          (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) →
        sys.IsPDESolution T (flowSection sys.Edom v ε γ)) := by rfl

/-- Vertical flow `bundleFlow sys.Edom v` satisfies the local vertical transformation group laws
(open flow domain, smoothness on `flowDomain`, `OrdConnected` time slices, `Φ_0 = id`,
`Φ_{-ε} ∘ Φ_ε = id`, base-coordinate invariance, and `Φ_{ε₂} ∘ Φ_{ε₁} = Φ_{ε₁+ε₂}`). -/
theorem bundleFlow_localGroup_laws {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom) :
    IsOpen (TauCeti.flowDomain (v.toBundleVF sys.Edom)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, BundleCoord nx)) 𝓘(ℝ, BundleCoord nx) ∞
      (fun q : ℝ × sys.Edom ↦ bundleFlow sys.Edom v q.1 q.2)
      (TauCeti.flowDomain (v.toBundleVF sys.Edom)) ∧
    (∀ p : sys.Edom,
      Set.OrdConnected {ε : ℝ | (ε, p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)}) ∧
    (∀ p : sys.Edom, ((0 : ℝ), p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom) ∧
      bundleFlow sys.Edom v 0 p = p) ∧
    (∀ ε : ℝ, ∀ p : sys.Edom, (ε, p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom) →
      (-ε, bundleFlow sys.Edom v ε p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom) ∧
      bundleFlow sys.Edom v (-ε) (bundleFlow sys.Edom v ε p) = p ∧
      (bundleFlow sys.Edom v ε p : BundleCoord nx).z = p.1.z ∧
      (bundleFlow sys.Edom v ε p : BundleCoord nx).t = p.1.t) ∧
    (∀ ε₁ ε₂ : ℝ, ∀ p : sys.Edom,
      (ε₁, p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom) →
      (ε₂, bundleFlow sys.Edom v ε₁ p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom) →
      (ε₁ + ε₂, p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom) →
      bundleFlow sys.Edom v ε₂ (bundleFlow sys.Edom v ε₁ p) =
        bundleFlow sys.Edom v (ε₁ + ε₂) p) := by
  have hcmd : ContMDiff 𝓘(ℝ, BundleCoord nx) 𝓘(ℝ, BundleCoord nx).tangent 1
      (fun y : sys.Edom ↦ (⟨y, v.toBundleVF sys.Edom y⟩ :
        TangentBundle 𝓘(ℝ, BundleCoord nx) sys.Edom)) :=
    (cmdiff_toBundleVF hvx hvu).of_le (by simp)
  refine ⟨isOpen_flowDomain_bundleFlow hvx hvu, contMDiffOn_bundleFlow hvx hvu, fun p ↦ ?_,
    fun p ↦ ⟨mem_flowDomain_bundleFlow_zero hvx hvu p, bundleFlow_zero sys.Edom v p⟩,
    fun ε p hε ↦ ⟨TauCeti.neg_mem_flowDomain_flowOf hcmd hε,
      TauCeti.flowOf_neg_flowOf hcmd hε, bundleFlow_z hvx hvu hε, bundleFlow_t hvx hvu hε⟩,
    fun ε₁ ε₂ p h1 h2 _ ↦ (TauCeti.flowOf_add hcmd h1 h2).2⟩
  have hslice : {ε : ℝ | (ε, p) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)} =
      maximalIntegralCurveInterval (v.toBundleVF sys.Edom) p :=
    Set.ext fun _ ↦ TauCeti.mem_flowDomain
  rw [hslice]
  exact ordConnected_maximalIntegralCurveInterval

/-- Key invariance lemma (Section III): if `L_{j²(v)} Φ_PDE = 0`
on `sys.pdeVariety`, then `prolong2Flow sys.Edom v ε` maps `sys.pdeVariety` into itself whenever
the base flow is defined. -/
theorem NonlinearPDESystem.prolong2Flow_mem_pdeVariety (hs : sys.IsSmooth) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hpde : ∀ q ∈ sys.pdeVariety, lieDerivJ2 sys.Edom v sys.pdeMap q = 0)
    {ε : ℝ} {q : jet2Space sys.Edom} (hq : q ∈ sys.pdeVariety)
    (hε : (ε, jet2ProjBase sys.Edom q) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) :
    ∃ hp' : (prolong2Flow sys.Edom v ε q.1).1.1 ∈ sys.Edom,
      (⟨prolong2Flow sys.Edom v ε q.1, hp'⟩ : jet2Space sys.Edom) ∈ sys.pdeVariety := by
  obtain ⟨hmem2, heq2⟩ := prolong2Flow_eq_flowOf sys.Edom v hvx hvu hε
  have hinv : sys.pdeMap (TauCeti.flowOf (j2VF sys.Edom v) ε q) = 0 :=
    Manifold.isRegularValue_flowOf_eq_normed (le_refl (2 : ℕ∞ω))
      ((sys.contMDiff_pdeMap hs).of_le (by simp)) (sys.isRegularValue_pdeMap hs)
      ((cmdiff_j2VF hvx hvu).of_le (by simp)) (fun z hz ↦ hpde z hz) hq hmem2
  have hp' : (prolong2Flow sys.Edom v ε q.1).1.1 ∈ sys.Edom := by
    rw [heq2]; exact (TauCeti.flowOf (j2VF sys.Edom v) ε q).2
  refine ⟨hp', ?_⟩
  rw [NonlinearPDESystem.mem_pdeVariety_iff]
  have hsub : (⟨prolong2Flow sys.Edom v ε q.1, hp'⟩ : jet2Space sys.Edom) =
      TauCeti.flowOf (j2VF sys.Edom v) ε q := Subtype.ext heq2
  rwa [hsub]

/-- Boundary invariance at `z = 0`: if `L_{j¹(v)|_{z=0}} g = 0` on `sys.bdyVarietyA`, then
`prolong1BdyFlow sys.Edom v 0 ε` preserves `sys.bdyVarietyA`. -/
theorem NonlinearPDESystem.prolong1BdyFlow_mem_bdyVarietyA (hs : sys.IsSmooth)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nA → ℝ) sys.bdyMapA 0)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hbcA : ∀ q ∈ sys.bdyVarietyA, lieDerivBdy sys.Edom v 0 sys.bdyMapA q = 0)
    {ε : ℝ} {q : bdySpaceAt sys.Edom 0} (hq : q ∈ sys.bdyVarietyA)
    (hε : (ε, bdyProjBase sys.Edom 0 q) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) :
    ∃ hp' : prolong1BdyFlow sys.Edom v 0 ε q.1 ∈ bdySpaceAt sys.Edom 0,
      (⟨prolong1BdyFlow sys.Edom v 0 ε q.1, hp'⟩ : bdySpaceAt sys.Edom 0) ∈ sys.bdyVarietyA := by
  obtain ⟨hmemA, heqA⟩ := prolong1BdyFlow_eq_flowOf sys.Edom v hvx hvu hε
  have hinv : sys.bdyMapA (TauCeti.flowOf (j1BdyVF sys.Edom v 0) ε q) = 0 :=
    Manifold.isRegularValue_flowOf_eq_normed (le_refl (2 : ℕ∞ω))
      ((sys.contMDiff_bdyMapA hs).of_le (by simp)) hreg
      ((cmdiff_j1BdyVF 0 hvx hvu).of_le (by simp)) (fun z hz ↦ hbcA z hz) hq hmemA
  have hp' : prolong1BdyFlow sys.Edom v 0 ε q.1 ∈ bdySpaceAt sys.Edom 0 := by
    rw [heqA]; exact (TauCeti.flowOf (j1BdyVF sys.Edom v 0) ε q).2
  refine ⟨hp', ?_⟩
  rw [NonlinearPDESystem.mem_bdyVarietyA_iff]
  have hsub : (⟨prolong1BdyFlow sys.Edom v 0 ε q.1, hp'⟩ : bdySpaceAt sys.Edom 0) =
      TauCeti.flowOf (j1BdyVF sys.Edom v 0) ε q := Subtype.ext heqA
  rwa [hsub]

/-- Boundary invariance at `z = 1`: if `L_{j¹(v)|_{z=1}} h = 0` on `sys.bdyVarietyB`, then
`prolong1BdyFlow sys.Edom v 1 ε` preserves `sys.bdyVarietyB`. -/
theorem NonlinearPDESystem.prolong1BdyFlow_mem_bdyVarietyB (hs : sys.IsSmooth)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Fin nB → ℝ) sys.bdyMapB 0)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hbcB : ∀ q ∈ sys.bdyVarietyB, lieDerivBdy sys.Edom v 1 sys.bdyMapB q = 0)
    {ε : ℝ} {q : bdySpaceAt sys.Edom 1} (hq : q ∈ sys.bdyVarietyB)
    (hε : (ε, bdyProjBase sys.Edom 1 q) ∈ TauCeti.flowDomain (v.toBundleVF sys.Edom)) :
    ∃ hp' : prolong1BdyFlow sys.Edom v 1 ε q.1 ∈ bdySpaceAt sys.Edom 1,
      (⟨prolong1BdyFlow sys.Edom v 1 ε q.1, hp'⟩ : bdySpaceAt sys.Edom 1) ∈ sys.bdyVarietyB := by
  obtain ⟨hmemB, heqB⟩ := prolong1BdyFlow_eq_flowOf sys.Edom v hvx hvu hε
  have hinv : sys.bdyMapB (TauCeti.flowOf (j1BdyVF sys.Edom v 1) ε q) = 0 :=
    Manifold.isRegularValue_flowOf_eq_normed (le_refl (2 : ℕ∞ω))
      ((sys.contMDiff_bdyMapB hs).of_le (by simp)) hreg
      ((cmdiff_j1BdyVF 1 hvx hvu).of_le (by simp)) (fun z hz ↦ hbcB z hz) hq hmemB
  have hp' : prolong1BdyFlow sys.Edom v 1 ε q.1 ∈ bdySpaceAt sys.Edom 1 := by
    rw [heqB]; exact (TauCeti.flowOf (j1BdyVF sys.Edom v 1) ε q).2
  refine ⟨hp', ?_⟩
  rw [NonlinearPDESystem.mem_bdyVarietyB_iff]
  have hsub : (⟨prolong1BdyFlow sys.Edom v 1 ε q.1, hp'⟩ : bdySpaceAt sys.Edom 1) =
      TauCeti.flowOf (j1BdyVF sys.Edom v 1) ε q := Subtype.ext heqB
  rwa [hsub]

/-- **Theorem 1 (PDE part, Section III)**: if `L_{j²(v)} Φ_PDE = 0`
on `S²`, then `v` generates a vertical 1-parameter symmetry group of the PDE
the PDE (Section II). -/
theorem NonlinearPDESystem.isVerticalPDEOnlySymmetryGroup_of_lieDeriv (hs : sys.IsSmooth)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hpde : ∀ q ∈ sys.pdeVariety, lieDerivJ2 sys.Edom v sys.pdeMap q = 0) :
    sys.IsVerticalPDEOnlySymmetryGroup T v := by
  intro ε γ hγ hdom
  rcases (sys.isPDEOnlySolution_iff_mem_pdeVariety).mp hγ with ⟨hγ_cd, hγE, hγS2⟩
  refine (sys.isPDEOnlySolution_iff_mem_pdeVariety).mpr ⟨?_, ?_, ?_⟩
  · exact contDiffOn_flowSection sys.Edom v hvx hvu hγ_cd hγE fun p hp hpE ↦
      (hdom p hp).2
  · intro p hp
    obtain ⟨hpE, hεp⟩ := hdom p hp
    rw [bundleSection_flowSection_mem sys.Edom v hvx hvu hpE hεp]
    exact (bundleFlow sys.Edom v ε ⟨bundleSection γ p, hpE⟩).2
  · intro p hp hpE'
    have hp_closed : p ∈ closedSpatialDom ×ˢ T :=
      ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
    obtain ⟨hpE, hεp⟩ := hdom p hp_closed
    have hq_mem : (⟨j2Section γ (closedSpatialDom ×ˢ T) p, hpE⟩ : jet2Space sys.Edom) ∈
        sys.pdeVariety := hγS2 p hp hpE
    have hproj : jet2ProjBase sys.Edom ⟨j2Section γ (closedSpatialDom ×ˢ T) p, hpE⟩ =
        ⟨bundleSection γ p, hpE⟩ := Subtype.ext rfl
    have hε' : (ε, jet2ProjBase sys.Edom ⟨j2Section γ (closedSpatialDom ×ˢ T) p, hpE⟩) ∈
        TauCeti.flowDomain (v.toBundleVF sys.Edom) := by rwa [hproj]
    obtain ⟨hp_prol, hmem_prol⟩ := sys.prolong2Flow_mem_pdeVariety hs hvx hvu hpde hq_mem hε'
    have heq_sec := j2Section_flowSection sys.Edom v hvx hvu hT hγ_cd hp_closed hpE hεp
    rw [NonlinearPDESystem.mem_pdeVariety_iff] at hmem_prol ⊢
    have hsub : (⟨j2Section (flowSection sys.Edom v ε γ) (closedSpatialDom ×ˢ T) p, hpE'⟩ :
        jet2Space sys.Edom) =
        ⟨prolong2Flow sys.Edom v ε (j2Section γ (closedSpatialDom ×ˢ T) p), hp_prol⟩ :=
      Subtype.ext heq_sec
    rwa [hsub]

/-- **Theorem 1 (Section III)**: if `j²(v)` annihilates the PDE
equations on `S²` (Section III) and `j¹(v)|_{z=0}`, `j¹(v)|_{z=1}`
annihilate the boundary equations on `S_A¹`, `S_B¹` (Section III), then `v`
generates a vertical 1-parameter symmetry group of the PDE + BC system. -/
theorem NonlinearPDESystem.isVerticalSymmetryGroup_of_lieDeriv (hs : sys.IsSmooth)
    (hreg : sys.IsRegularBC) {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hpde : ∀ q ∈ sys.pdeVariety, lieDerivJ2 sys.Edom v sys.pdeMap q = 0)
    (hbcA : ∀ q ∈ sys.bdyVarietyA, lieDerivBdy sys.Edom v 0 sys.bdyMapA q = 0)
    (hbcB : ∀ q ∈ sys.bdyVarietyB, lieDerivBdy sys.Edom v 1 sys.bdyMapB q = 0) :
    sys.IsVerticalSymmetryGroup T v := by
  intro ε γ ⟨hγ_pde, hγ_bc⟩ hdom
  have hpde_flow := sys.isVerticalPDEOnlySymmetryGroup_of_lieDeriv hs hT hvx hvu hpde ε γ hγ_pde
    hdom
  refine ⟨hpde_flow, ?_⟩
  rcases hγ_pde with ⟨hγ_cd, hγE, _⟩
  rcases (sys.satisfiesBoundaryConds_iff_mem_bdyVariety hγE).mp hγ_bc with ⟨hA, hB⟩
  refine (sys.satisfiesBoundaryConds_iff_mem_bdyVariety hpde_flow.2.1).mpr ⟨?_, ?_⟩
  · intro t ht hpE'
    have h0t : ((0 : ℝ), t) ∈ closedSpatialDom ×ˢ T := ⟨zero_mem_closedSpatialDom, ht⟩
    obtain ⟨hpE, hεp⟩ := hdom (0, t) h0t
    have hq_mem : (⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t, hpE⟩ : bdySpaceAt sys.Edom 0) ∈
        sys.bdyVarietyA := hA t ht hpE
    have hproj : bdyProjBase sys.Edom 0 ⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t, hpE⟩ =
        ⟨bundleSection γ (0, t), hpE⟩ := Subtype.ext rfl
    have hε' : (ε, bdyProjBase sys.Edom 0 ⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t, hpE⟩) ∈
        TauCeti.flowDomain (v.toBundleVF sys.Edom) := by rwa [hproj]
    obtain ⟨hp_prol, hmem_prol⟩ :=
      sys.prolong1BdyFlow_mem_bdyVarietyA hs hreg.1 hvx hvu hbcA hq_mem hε'
    have heq_sec := j1SectionAt_flowSection sys.Edom v hvx hvu hT zero_mem_closedSpatialDom ht
      hγ_cd hpE hεp
    rw [NonlinearPDESystem.mem_bdyVarietyA_iff] at hmem_prol ⊢
    have hsub : (⟨j1SectionAt (flowSection sys.Edom v ε γ) (closedSpatialDom ×ˢ T) 0 t, hpE'⟩ :
        bdySpaceAt sys.Edom 0) =
        ⟨prolong1BdyFlow sys.Edom v 0 ε (j1SectionAt γ (closedSpatialDom ×ˢ T) 0 t), hp_prol⟩ :=
      Subtype.ext heq_sec
    rwa [hsub]
  · intro t ht hpE'
    have h1t : ((1 : ℝ), t) ∈ closedSpatialDom ×ˢ T := ⟨one_mem_closedSpatialDom, ht⟩
    obtain ⟨hpE, hεp⟩ := hdom (1, t) h1t
    have hq_mem : (⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t, hpE⟩ : bdySpaceAt sys.Edom 1) ∈
        sys.bdyVarietyB := hB t ht hpE
    have hproj : bdyProjBase sys.Edom 1 ⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t, hpE⟩ =
        ⟨bundleSection γ (1, t), hpE⟩ := Subtype.ext rfl
    have hε' : (ε, bdyProjBase sys.Edom 1 ⟨j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t, hpE⟩) ∈
        TauCeti.flowDomain (v.toBundleVF sys.Edom) := by rwa [hproj]
    obtain ⟨hp_prol, hmem_prol⟩ :=
      sys.prolong1BdyFlow_mem_bdyVarietyB hs hreg.2 hvx hvu hbcB hq_mem hε'
    have heq_sec := j1SectionAt_flowSection sys.Edom v hvx hvu hT one_mem_closedSpatialDom ht
      hγ_cd hpE hεp
    rw [NonlinearPDESystem.mem_bdyVarietyB_iff] at hmem_prol ⊢
    have hsub : (⟨j1SectionAt (flowSection sys.Edom v ε γ) (closedSpatialDom ×ˢ T) 1 t, hpE'⟩ :
        bdySpaceAt sys.Edom 1) =
        ⟨prolong1BdyFlow sys.Edom v 1 ε (j1SectionAt γ (closedSpatialDom ×ˢ T) 1 t), hp_prol⟩ :=
      Subtype.ext heq_sec
    rwa [hsub]

/-- Local group version of Theorem 1 on a compact time domain `T` (such as `finiteTimeDom τ`):
every smooth solution `γ` of `sys` admits an open interval `(-δ, δ)` around `0` such that
`flowSection sys.Edom v ε γ` is a smooth solution of `sys` for every `ε ∈ (-δ, δ)`. -/
theorem NonlinearPDESystem.exists_pos_isPDESolution_flowSection_of_isCompact
    (hs : sys.IsSmooth) (hreg : sys.IsRegularBC) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTc : IsCompact T) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hpde : ∀ q ∈ sys.pdeVariety, lieDerivJ2 sys.Edom v sys.pdeMap q = 0)
    (hbcA : ∀ q ∈ sys.bdyVarietyA, lieDerivBdy sys.Edom v 0 sys.bdyMapA q = 0)
    (hbcB : ∀ q ∈ sys.bdyVarietyB, lieDerivBdy sys.Edom v 1 sys.bdyMapB q = 0)
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : sys.IsPDESolution T γ) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo (-δ) δ, sys.IsPDESolution T (flowSection sys.Edom v ε γ) := by
  have hsymm := sys.isVerticalSymmetryGroup_of_lieDeriv hs hreg hT hvx hvu hpde hbcA hbcB
  have hcont_b : ContinuousOn (fun p ↦ bundleSection γ p) (closedSpatialDom ×ˢ T) :=
    (contDiffOn_bundleSection hγ.1.1).continuousOn
  let Kset : Set sys.Edom :=
    {x : sys.Edom | ∃ p ∈ closedSpatialDom ×ˢ T, x.1 = bundleSection γ p}
  have hK : IsCompact Kset := by
    have hKc : IsCompact (closedSpatialDom ×ˢ T) := isCompact_closedSpatialDom.prod hTc
    let φ : (closedSpatialDom ×ˢ T) → sys.Edom := fun p ↦ ⟨bundleSection γ p.1, hγ.1.2.1 p.1 p.2⟩
    have hφ_cont : Continuous φ :=
      Continuous.subtype_mk (hcont_b.domRestrict) _
    have hK_eq : Kset = Set.range φ := by
      ext x
      constructor
      · rintro ⟨p, hp, hpx⟩
        exact ⟨⟨p, hp⟩, Subtype.ext hpx.symm⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [hK_eq]
    have : CompactSpace (closedSpatialDom ×ˢ T) := isCompact_iff_compactSpace.mp hKc
    exact isCompact_range hφ_cont
  obtain ⟨δ, hδ, hflow⟩ := exists_pos_forall_mem_flowDomain_of_isCompact hvx hvu hK
  refine ⟨δ, hδ, fun ε hε ↦ hsymm ε γ hγ fun p hp ↦ ?_⟩
  refine ⟨hγ.1.2.1 p hp, hflow ε hε ⟨bundleSection γ p, hγ.1.2.1 p hp⟩ ⟨p, hp, rfl⟩⟩

/-- The local vertical flow `bundleFlow sys.Edom v` realizes `IsLocalSymmetryGroup` on the open
flow domain `TauCeti.flowDomain (v.toBundleVF sys.Edom)`. -/
theorem NonlinearPDESystem.isLocalSymmetryGroup_bundleFlow (hs : sys.IsSmooth) {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx sys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu sys.Edom)
    (hpde : ∀ q ∈ sys.pdeVariety, lieDerivJ2 sys.Edom v sys.pdeMap q = 0) :
    sys.IsLocalSymmetryGroup T (TauCeti.flowDomain (v.toBundleVF sys.Edom))
      (bundleFlow sys.Edom v) := by
  obtain ⟨hopen, hsm, hord, h0, hinv, hadd⟩ := bundleFlow_localGroup_laws sys hvx hvu
  have hsymm := sys.isVerticalPDEOnlySymmetryGroup_of_lieDeriv hs hT hvx hvu hpde
  refine ⟨hopen, hsm, hord, h0, hinv, hadd, fun ε γ hγ hdom ↦ ?_⟩
  have hflow := hsymm ε γ hγ hdom
  have heq : applyVerticalTransform sys (bundleFlow sys.Edom v ε) γ =
      flowSection sys.Edom v ε γ := rfl
  rwa [heq]

end SymmetryGroups

/-! ### 4. Non-necessity without local solvability (Remark 1) -/

section Remark1Counterexample

private def remark1Sys : NonlinearPDESystem 2 1 0 where
  Edom := ⊤
  f := fun (p, _, _) ↦ ![p.x 1, 0]
  g := fun (_, x, _) ↦ ![x 0]
  h := fun _ ↦ ![]

private def remark1VF : VerticalVF 2 where
  vx := fun p ↦ ![p.x 1, 0]
  vu := fun _ ↦ 0

private lemma contDiff_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun y ↦ (![f₀ y, f₁ y] : Fin 2 → ℝ)) :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact h₀
    · exact h₁

private lemma contDiff_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) :
    ContDiff ℝ ∞ (fun y ↦ (![f₀ y] : Fin 1 → ℝ)) :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    exact h₀

private lemma isMIntegralCurve_opens_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} {V : (q : U) → TangentSpace 𝓘(ℝ, E) q}
    {δ : ℝ → U} (hδ : ∀ s : ℝ, HasDerivAt (fun τ ↦ (δ τ : E)) (V (δ s)) s) :
    IsMIntegralCurve δ V := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  intro s _
  have hval := hδ s
  have hcont : ContinuousWithinAt δ Set.univ s :=
    (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.continuousWithinAt_iff).mpr
      hval.continuousAt.continuousWithinAt
  have hfd : HasFDerivWithinAt ((extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (δ s)))
      ((extChartAt 𝓘(ℝ, ℝ) s).symm ⁻¹' Set.univ ∩ Set.range (𝓘(ℝ, ℝ)))
      (extChartAt 𝓘(ℝ, ℝ) s s) := by
    have hcoe : (extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm =
        fun τ ↦ (δ τ : E) := by
      funext τ; change (chartAt E (δ s)) (δ τ) = (δ τ : E); rw [Opens.chartAt_eq]; rfl
    rw [hcoe, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Set.preimage_id, modelWithCornersSelf_coe, Set.range_id,
      Set.inter_univ, id]
    exact hval.hasFDerivAt.hasFDerivWithinAt
  exact ⟨hcont, hfd⟩

private lemma remark1_bundleFlow_eq (ε : ℝ) (p : (⊤ : Opens (BundleCoord 2))) :
    (bundleFlow (⊤ : Opens (BundleCoord 2)) remark1VF ε p : BundleCoord 2) =
      (p.1.z, p.1.t, ![p.1.x 0 + ε * p.1.x 1, p.1.x 1], p.1.u) := by
  let γ : ℝ → (⊤ : Opens (BundleCoord 2)) :=
    fun s ↦ ⟨(p.1.z, p.1.t, ![p.1.x 0 + s * p.1.x 1, p.1.x 1], p.1.u), trivial⟩
  have hcurve : IsMIntegralCurve γ (remark1VF.toBundleVF ⊤) := by
    refine isMIntegralCurve_opens_of_hasDerivAt fun s ↦ ?_
    have h0 : HasDerivAt (fun τ : ℝ ↦ p.1.x 0 + τ * p.1.x 1) (p.1.x 1) s :=
      (((hasDerivAt_const s (p.1.x 0)).add ((hasDerivAt_id s).mul_const (p.1.x 1))).congr_deriv
        (by simp))
    have hx : HasDerivAt (fun τ : ℝ ↦ (![p.1.x 0 + τ * p.1.x 1, p.1.x 1] : Fin 2 → ℝ))
        (![p.1.x 1, 0] : Fin 2 → ℝ) s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact h0
      · exact hasDerivAt_const s (p.1.x 1)
    have hp_deriv : HasDerivAt (fun τ : ℝ ↦
        ((p.1.z, p.1.t, ![p.1.x 0 + τ * p.1.x 1, p.1.x 1], p.1.u) : BundleCoord 2))
        ((0, 0, ![p.1.x 1, 0], 0) : BundleCoord 2) s :=
      (hasDerivAt_const s p.1.z).prodMk
        ((hasDerivAt_const s p.1.t).prodMk (hx.prodMk (hasDerivAt_const s p.1.u)))
    rw [VerticalVF.toBundleVF_apply]
    refine hp_deriv.congr_deriv ?_
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl))
  have hvx : ContDiffOn ℝ ∞ remark1VF.vx (⊤ : Opens (BundleCoord 2)) :=
    (contDiff_pair (by fun_prop : ContDiff ℝ ∞ fun q : BundleCoord 2 ↦ q.x 1)
      contDiff_const).contDiffOn
  have hvu : ContDiffOn ℝ ∞ remark1VF.vu (⊤ : Opens (BundleCoord 2)) :=
    contDiffOn_const
  have hcmd : ContMDiff 𝓘(ℝ, BundleCoord 2) 𝓘(ℝ, BundleCoord 2).tangent 1
      (fun y : (⊤ : Opens (BundleCoord 2)) ↦
        (⟨y, remark1VF.toBundleVF ⊤ y⟩ : TangentBundle 𝓘(ℝ, BundleCoord 2) _)) :=
    (cmdiff_toBundleVF hvx hvu).of_le (by simp)
  have h0 : γ 0 = p := Subtype.ext <| Prod.ext rfl <| Prod.ext rfl <|
    Prod.ext (funext fun i ↦ by fin_cases i <;> simp [γ, BundleCoord.x_def]) rfl
  have hflow := TauCeti.flowOf_eq_of_isMIntegralCurve hcmd hcurve ε
  rw [h0] at hflow
  exact congrArg Subtype.val hflow

private lemma remark1_isSmooth : remark1Sys.IsSmooth := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · exact (contDiff_pair
      (by fun_prop : ContDiff ℝ ∞ fun w : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ w.1.x 1)
      contDiff_const).contDiffAt
  · exact (contDiff_single
      (by fun_prop : ContDiff ℝ ∞ fun w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ w.2.1 0)).contDiffAt
  · exact (contDiff_pi.mpr fun i ↦ Fin.elim0 i).contDiffAt

private def remark1GCLM : BdyJetCoord 2 →L[ℝ] (Fin 1 → ℝ) where
  toFun r := ![r.x 0]
  map_add' r₁ r₂ := by ext i; fin_cases i; simp [BdyJetCoord.x_def]
  map_smul' c r := by ext i; fin_cases i; simp [BdyJetCoord.x_def]
  cont := (contDiff_single (by fun_prop : ContDiff ℝ ∞ fun r : BdyJetCoord 2 ↦ r.x 0)).continuous

private lemma remark1_isRegularBC : remark1Sys.IsRegularBC := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.isRegularValue_iff]
    intro q _
    rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
    intro a
    let w : BdyJetCoord 2 := (0, ![1, 0], 0, 0, 0, 0, 0)
    refine ⟨a 0 • w, ?_⟩
    have hmv := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (remark1GCLM.differentiableAt (x := q.1))
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) (a 0 • w)
    have hsub := TauCeti.Manifold.mvfderiv_subtype_val_apply (𝕜 := ℝ)
      (U := bdySpaceAt remark1Sys.Edom 0) (x := q) (v := a 0 • w)
    rw [hsub, remark1GCLM.hasFDerivAt.fderiv] at hmv
    have hmap : (remark1Sys.bdyMapA : bdySpaceAt remark1Sys.Edom 0 → Fin 1 → ℝ) =
        remark1GCLM ∘ Subtype.val := rfl
    rw [hmap, hmv]
    ext i; fin_cases i
    simp [remark1GCLM, BdyJetCoord.x_def, w]
  · rw [TauCeti.isRegularValue_iff]
    intro q _
    rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
    intro a
    refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i

/-- **Remark 1 (Section III)**: without local solvability, the Lie-derivative
conditions of Theorem 1 (Section III) are sufficient but **not** necessary. For the
regular system `∂_t x¹ = x², ∂_t x² = 0` with boundary condition `x¹(0, t) = 0`, the vertical
vector field `v = x² ∂_{x¹}` generates a global vertical symmetry group on `[0, ∞)` (since every
solution automatically satisfies `x²(0, t) = ∂_t x¹(0, t) = 0`), yet `L_{j¹(v)|_{z=0}} g ≠ 0` on
`S_A¹`. -/
theorem not_necessary_symmetryGroup_cond :
    ∃ (sys : NonlinearPDESystem 2 1 0) (v : VerticalVF 2),
      sys.IsSmooth ∧
      sys.IsRegularBC ∧
      ContDiffOn ℝ ∞ v.vx sys.Edom ∧
      ContDiffOn ℝ ∞ v.vu sys.Edom ∧
      sys.IsVerticalSymmetryGroup nonnegTimeDom v ∧
      (∃ q ∈ sys.bdyVarietyA, lieDerivBdy sys.Edom v 0 sys.bdyMapA q ≠ 0) := by
  refine ⟨remark1Sys, remark1VF, remark1_isSmooth, remark1_isRegularBC, ?_, contDiffOn_const,
    ?_, ?_⟩
  · exact (contDiff_pair (by fun_prop : ContDiff ℝ ∞ fun q : BundleCoord 2 ↦ q.x 1)
      contDiff_const).contDiffOn
  · intro ε γ ⟨hγ_pde, hγ_bc⟩ _
    have hflow_eq : flowSection (⊤ : Opens (BundleCoord 2)) remark1VF ε γ =
        fun r ↦ (![(γ r).1 0 + ε * (γ r).1 1, (γ r).1 1], (γ r).2) := by
      funext r
      rw [flowSection_apply_mem (h := trivial)]
      have hbf := remark1_bundleFlow_eq ε ⟨bundleSection γ r, trivial⟩
      simp only [BundleCoord.x_def, BundleCoord.u_def] at hbf ⊢
      exact Prod.ext (congrArg (fun p : BundleCoord 2 ↦ p.x) hbf)
        (congrArg (fun p : BundleCoord 2 ↦ p.u) hbf)
    have hγ_cd := hγ_pde.1
    have hγ1_cd : ContDiffOn ℝ ∞ (fun q ↦ (γ q).1) (closedSpatialDom ×ˢ nonnegTimeDom) :=
      contDiff_fst.comp_contDiffOn hγ_cd
    have hγ2_cd : ContDiffOn ℝ ∞ (fun q ↦ (γ q).2) (closedSpatialDom ×ˢ nonnegTimeDom) :=
      contDiff_snd.comp_contDiffOn hγ_cd
    have hdt_eq : ∀ p ∈ closedSpatialDom ×ˢ nonnegTimeDom,
        partialT (fun q ↦ (γ q).1) (closedSpatialDom ×ˢ nonnegTimeDom) p = ![(γ p).1 1, 0] :=
      fun p hp ↦ (hγ_pde.pde_at_closedSpatial remark1Sys remark1_isSmooth
        uniqueDiffOn_nonnegTimeDom closure_interior_nonnegTimeDom hp).1
    have hx2_zero : ∀ t ∈ nonnegTimeDom, (γ (0, t)).1 1 = 0 := by
      intro t ht
      have hconst0 : Set.EqOn (fun t' : ℝ ↦ (γ (0, t')).1 0) (fun _ ↦ (0 : ℝ)) nonnegTimeDom :=
        fun t' ht' ↦ congrFun (hγ_bc.1 t' ht') 0
      have hd_slice := hasDerivWithinAt_sliceT_of_contDiffOn zero_mem_closedSpatialDom ht
        (hγ1_cd.of_le (by simp))
      have hcoord0 : HasDerivWithinAt (fun t' ↦ (γ (0, t')).1 0)
          (partialT (fun q ↦ (γ q).1) (closedSpatialDom ×ˢ nonnegTimeDom) (0, t) 0)
          nonnegTimeDom t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
          |>.comp_hasDerivWithinAt t hd_slice)
      have h1' : derivWithin (fun t' ↦ (γ (0, t')).1 0) nonnegTimeDom t =
          partialT (fun q ↦ (γ q).1) (closedSpatialDom ×ˢ nonnegTimeDom) (0, t) 0 :=
        hcoord0.derivWithin (uniqueDiffOn_nonnegTimeDom t ht)
      have h2' : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) nonnegTimeDom t = 0 :=
        (hasDerivWithinAt_const t nonnegTimeDom 0).derivWithin (uniqueDiffOn_nonnegTimeDom t ht)
      have heq0 : partialT (fun q ↦ (γ q).1) (closedSpatialDom ×ˢ nonnegTimeDom) (0, t) 0 = 0 := by
        rw [← h1', derivWithin_congr hconst0 (hconst0 ht), h2']
      have h1 := congrFun (hdt_eq (0, t) ⟨zero_mem_closedSpatialDom, ht⟩) 0
      simp only [Matrix.cons_val_zero] at h1 heq0
      exact h1.symm.trans heq0
    rw [show remark1Sys.Edom = ⊤ from rfl, hflow_eq]
    refine ⟨⟨?_, fun _ _ ↦ trivial, ?_⟩, ?_⟩
    · refine ContDiffOn.prodMk ?_ hγ2_cd
      refine contDiffOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
          |>.comp_contDiffOn hγ1_cd).add
          (contDiffOn_const.mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
              |>.comp_contDiffOn hγ1_cd))
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
          |>.comp_contDiffOn hγ1_cd
    · intro p hp
      have hp_cl : p ∈ closedSpatialDom ×ˢ nonnegTimeDom :=
        ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
      have hS := uniqueDiffOn_closedSpatial_nonnegTime p hp_cl
      have hd1 : DifferentiableWithinAt ℝ (fun q ↦ (γ q).1)
          (closedSpatialDom ×ˢ nonnegTimeDom) p :=
        (hγ1_cd p hp_cl).differentiableWithinAt (by simp)
      let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun x ↦ ![x 0 + ε * x 1, x 1]
          map_add' := fun x y ↦ by
            ext i; fin_cases i
            · simp; ring
            · simp
          map_smul' := fun c x ↦ by
            ext i; fin_cases i
            · simp; ring
            · simp
          cont := (contDiff_pair
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.add
              (contDiff_const.mul
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff))
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).continuous }
      have hdt1 : partialT (fun q ↦ (![(γ q).1 0 + ε * (γ q).1 1, (γ q).1 1] : Fin 2 → ℝ))
          (closedSpatialDom ×ˢ nonnegTimeDom) p = ![(γ p).1 1, 0] := by
        have hlin : (fun q ↦ (![(γ q).1 0 + ε * (γ q).1 1, (γ q).1 1] : Fin 2 → ℝ)) =
            L ∘ (fun q ↦ (γ q).1) := funext fun _ ↦ rfl
        rw [hlin, partialT_comp L.differentiableAt hd1 hS, L.hasFDerivAt.fderiv, hdt_eq p hp_cl]
        ext i; fin_cases i
        · change ![(γ p).1 1 + ε * 0, 0] 0 = (γ p).1 1; simp
        · change ![(γ p).1 1 + ε * 0, 0] 1 = 0; simp
      refine ⟨?_, (hγ_pde.2.2 p hp).2.1, (hγ_pde.2.2 p hp).2.2.1, (hγ_pde.2.2 p hp).2.2.2⟩
      change partialT (fun q ↦ (![(γ q).1 0 + ε * (γ q).1 1, (γ q).1 1] : Fin 2 → ℝ))
          (closedSpatialDom ×ˢ nonnegTimeDom) p = ![(γ p).1 1, 0]
      exact hdt1
    · refine ⟨fun t ht ↦ ?_, fun t _ ↦ by ext i; exact Fin.elim0 i⟩
      ext i
      fin_cases i
      have h0 : (γ (0, t)).1 0 = 0 := congrFun (hγ_bc.1 t ht) 0
      simp [remark1Sys, h0, hx2_zero t ht]
  · let q₀ : bdySpaceAt remark1Sys.Edom 0 :=
      ⟨(0, ![0, 1], 0, 0, 0, 0, 0), trivial⟩
    refine ⟨q₀, ?_, ?_⟩
    · rw [NonlinearPDESystem.mem_bdyVarietyA_iff, NonlinearPDESystem.bdyMapA_def]
      simp [remark1Sys, q₀, BdyJetCoord.x_def]
    · have hlie := lieDerivBdy_eq_fderiv (Edom := remark1Sys.Edom) (v := remark1VF)
        (z₀ := 0) (q := q₀) (remark1GCLM.differentiableAt (x := q₀.1))
      have hmap_eq : (remark1Sys.bdyMapA : bdySpaceAt remark1Sys.Edom 0 → Fin 1 → ℝ) =
          fun r ↦ remark1GCLM r.1 := rfl
      rw [hmap_eq, hlie, remark1GCLM.hasFDerivAt.fderiv]
      intro h0
      have h1 : (remark1GCLM (prolong1BdyVec remark1VF 0 q₀.1)) 0 = 0 := congrFun h0 0
      have hval : (remark1GCLM (prolong1BdyVec remark1VF 0 q₀.1)) 0 = 1 := by
        simp [remark1GCLM, remark1VF, BdyJetCoord.x_def, q₀, BundleCoord.x_def,
          prolong1BdyVec_def, bdyInc_def]
      exact one_ne_zero (hval.symm.trans h1)

end Remark1Counterexample

end Papers.arxiv_1804_01717

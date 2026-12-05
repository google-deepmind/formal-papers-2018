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

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Jet Coordinate Spaces, Open Jet Submanifolds, and Section Prolongations

Spatial and temporal domains, coordinate carrier spaces for the bundle $\mathcal{E}$, first and
second jet manifolds $J^1(\mathcal{E})$ and $J^2(\mathcal{E})$, boundary jet manifolds
$\mathcal{B}_{z_0}$, within-domain partial derivatives, Schwarz mixed-partial commutation, and
first and second prolongations of sections over $[0, 1] \times T$.

## Main declarations

- Domains: `spatialDom`, `closedSpatialDom`, `nonnegTimeDom`, `finiteTimeDom`,
  `uniqueDiffOn_closedSpatial_prod`, `closure_interior_closedSpatial_prod`.
- Coordinates & open submanifolds: `BundleCoord`, `Jet1Coord`, `Jet2Coord`, `BdyJetCoord`,
  `bdyInc`, `bdyProj`, `jet1Space`, `jet2Space`, `bdySpaceAt`, `bdyToJet1`, `jet1Proj`,
  `jet2Proj1`, `jet2ProjBase`, `bdyProjBase`.
- Partials & prolongations: `partialZ`, `partialT`, `partialT_partialZ`, `bundleSection`,
  `j1Section`, `j2Section`, `j1SectionAt`, `bdyInc_j1SectionAt`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section II (geometric
  representation of PDEs).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Bundle Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### 1. Spatial and temporal domains -/

section Domains

/-- The open spatial domain `(0, 1) ⊂ ℝ`. -/
def spatialDom : Set ℝ := Set.Ioo 0 1
/-- The closed spatial domain `[0, 1] ⊂ ℝ`. -/
def closedSpatialDom : Set ℝ := Set.Icc 0 1
/-- The nonnegative time domain `[0, ∞) ⊂ ℝ`. -/
def nonnegTimeDom : Set ℝ := Set.Ici 0
/-- The finite time domain `[0, τ] ⊂ ℝ`. -/
def finiteTimeDom (τ : ℝ) : Set ℝ := Set.Icc 0 τ

@[simp] theorem mem_spatialDom {z : ℝ} : z ∈ spatialDom ↔ 0 < z ∧ z < 1 := Iff.rfl
@[simp] theorem mem_closedSpatialDom {z : ℝ} : z ∈ closedSpatialDom ↔ 0 ≤ z ∧ z ≤ 1 := Iff.rfl
@[simp] theorem mem_nonnegTimeDom {t : ℝ} : t ∈ nonnegTimeDom ↔ 0 ≤ t := Iff.rfl
@[simp] theorem mem_finiteTimeDom {τ t : ℝ} : t ∈ finiteTimeDom τ ↔ 0 ≤ t ∧ t ≤ τ := Iff.rfl

theorem isOpen_spatialDom : IsOpen spatialDom := isOpen_Ioo
theorem isClosed_closedSpatialDom : IsClosed closedSpatialDom := isClosed_Icc
theorem isCompact_closedSpatialDom : IsCompact closedSpatialDom := isCompact_Icc
theorem isCompact_finiteTimeDom (τ : ℝ) : IsCompact (finiteTimeDom τ) := isCompact_Icc
theorem spatialDom_subset_closedSpatialDom : spatialDom ⊆ closedSpatialDom :=
  Set.Ioo_subset_Icc_self
theorem zero_mem_closedSpatialDom : (0 : ℝ) ∈ closedSpatialDom := ⟨le_rfl, zero_le_one⟩
theorem one_mem_closedSpatialDom : (1 : ℝ) ∈ closedSpatialDom := ⟨zero_le_one, le_rfl⟩
theorem zero_mem_nonnegTimeDom : (0 : ℝ) ∈ nonnegTimeDom := le_rfl
theorem zero_mem_finiteTimeDom {τ : ℝ} (hτ : 0 ≤ τ) : (0 : ℝ) ∈ finiteTimeDom τ := ⟨le_rfl, hτ⟩
theorem self_mem_finiteTimeDom {τ : ℝ} (hτ : 0 ≤ τ) : τ ∈ finiteTimeDom τ := ⟨hτ, le_rfl⟩
theorem uniqueDiffOn_spatialDom : UniqueDiffOn ℝ spatialDom := isOpen_spatialDom.uniqueDiffOn
theorem uniqueDiffOn_closedSpatialDom : UniqueDiffOn ℝ closedSpatialDom :=
  uniqueDiffOn_Icc zero_lt_one
theorem uniqueDiffOn_nonnegTimeDom : UniqueDiffOn ℝ nonnegTimeDom := uniqueDiffOn_Ici 0
theorem uniqueDiffOn_finiteTimeDom {τ : ℝ} (hτ : 0 < τ) : UniqueDiffOn ℝ (finiteTimeDom τ) :=
  uniqueDiffOn_Icc hτ

/-- The product `[0, 1] × T` has unique derivatives whenever `T` does. -/
theorem uniqueDiffOn_closedSpatial_prod {T : Set ℝ} (hT : UniqueDiffOn ℝ T) :
    UniqueDiffOn ℝ (closedSpatialDom ×ˢ T) := uniqueDiffOn_closedSpatialDom.prod hT

theorem uniqueDiffOn_closedSpatial_nonnegTime :
    UniqueDiffOn ℝ (closedSpatialDom ×ˢ nonnegTimeDom) :=
  uniqueDiffOn_closedSpatial_prod uniqueDiffOn_nonnegTimeDom

theorem uniqueDiffOn_closedSpatial_finiteTime {τ : ℝ} (hτ : 0 < τ) :
    UniqueDiffOn ℝ (closedSpatialDom ×ˢ finiteTimeDom τ) :=
  uniqueDiffOn_closedSpatial_prod (uniqueDiffOn_finiteTimeDom hτ)

theorem interior_closedSpatialDom : interior closedSpatialDom = spatialDom := interior_Icc
theorem closure_spatialDom : closure spatialDom = closedSpatialDom := closure_Ioo zero_ne_one

theorem closure_interior_closedSpatialDom :
    closure (interior closedSpatialDom) = closedSpatialDom := by
  rw [interior_closedSpatialDom, closure_spatialDom]

theorem interior_nonnegTimeDom : interior nonnegTimeDom = Set.Ioi 0 := interior_Ici

theorem closure_interior_nonnegTimeDom : closure (interior nonnegTimeDom) = nonnegTimeDom := by
  rw [interior_nonnegTimeDom]; exact closure_Ioi (a := (0 : ℝ))

theorem interior_finiteTimeDom (τ : ℝ) : interior (finiteTimeDom τ) = Set.Ioo 0 τ := interior_Icc

theorem closure_interior_finiteTimeDom {τ : ℝ} (hτ : 0 < τ) :
    closure (interior (finiteTimeDom τ)) = finiteTimeDom τ := by
  rw [interior_finiteTimeDom]; exact closure_Ioo hτ.ne

/-- If `T` equals the closure of its interior, so does `[0, 1] × T`. -/
theorem closure_interior_closedSpatial_prod {T : Set ℝ} (hT : closure (interior T) = T) :
    closure (interior (closedSpatialDom ×ˢ T)) = closedSpatialDom ×ˢ T := by
  rw [interior_prod_eq, closure_prod_eq, closure_interior_closedSpatialDom, hT]

theorem closure_interior_closedSpatial_nonnegTime :
    closure (interior (closedSpatialDom ×ˢ nonnegTimeDom)) = closedSpatialDom ×ˢ nonnegTimeDom :=
  closure_interior_closedSpatial_prod closure_interior_nonnegTimeDom

theorem closure_interior_closedSpatial_finiteTime {τ : ℝ} (hτ : 0 < τ) :
    closure (interior (closedSpatialDom ×ˢ finiteTimeDom τ)) =
      closedSpatialDom ×ˢ finiteTimeDom τ :=
  closure_interior_closedSpatial_prod (closure_interior_finiteTimeDom hτ)

end Domains

/-! ### 2. Coordinate carrier spaces -/

section Coordinates

/-- Coordinate space `ℝ × ℝ × (Fin nx → ℝ) × ℝ` with coordinates `(z, t, x, u)`. -/
abbrev BundleCoord (nx : ℕ) : Type := ℝ × ℝ × (Fin nx → ℝ) × ℝ
/-- First jet coordinate space with coordinates `(p, x_z, x_t, u_z, u_t)`. -/
abbrev Jet1Coord (nx : ℕ) : Type := BundleCoord nx × (Fin nx → ℝ) × (Fin nx → ℝ) × ℝ × ℝ
/-- Second jet coordinate space with coordinates `(q1, x_zz, x_zt, x_tt, u_zz, u_zt, u_tt)`. -/
abbrev Jet2Coord (nx : ℕ) : Type :=
  Jet1Coord nx × (Fin nx → ℝ) × (Fin nx → ℝ) × (Fin nx → ℝ) × ℝ × ℝ × ℝ
/-- Boundary jet coordinate space with coordinates `(t, x, u, x_z, x_t, u_z, u_t)`. -/
abbrev BdyJetCoord (nx : ℕ) : Type :=
  ℝ × (Fin nx → ℝ) × ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) × ℝ × ℝ

variable {nx : ℕ}

namespace BundleCoord
/-- Spatial coordinate `z` of a bundle point. -/
def z (p : BundleCoord nx) : ℝ := p.1
/-- Time coordinate `t` of a bundle point. -/
def t (p : BundleCoord nx) : ℝ := p.2.1
/-- State coordinate `x` of a bundle point. -/
def x (p : BundleCoord nx) : Fin nx → ℝ := p.2.2.1
/-- Input coordinate `u` of a bundle point. -/
def u (p : BundleCoord nx) : ℝ := p.2.2.2
theorem z_def (p : BundleCoord nx) : p.z = p.1 := rfl
theorem t_def (p : BundleCoord nx) : p.t = p.2.1 := rfl
theorem x_def (p : BundleCoord nx) : p.x = p.2.2.1 := rfl
theorem u_def (p : BundleCoord nx) : p.u = p.2.2.2 := rfl
@[simp] theorem eta (p : BundleCoord nx) : (p.z, p.t, p.x, p.u) = p := rfl
@[fun_prop] theorem contDiff_z {n : ℕ∞ω} : ContDiff ℝ n (z (nx := nx)) := contDiff_fst
@[fun_prop] theorem contDiff_t {n : ℕ∞ω} : ContDiff ℝ n (t (nx := nx)) :=
  contDiff_fst.comp contDiff_snd
@[fun_prop] theorem contDiff_x {n : ℕ∞ω} : ContDiff ℝ n (x (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
@[fun_prop] theorem contDiff_u {n : ℕ∞ω} : ContDiff ℝ n (u (nx := nx)) :=
  contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
end BundleCoord

namespace Jet1Coord
/-- Base bundle projection of a 1-jet point. -/
def base (q : Jet1Coord nx) : BundleCoord nx := q.1
/-- First spatial derivative `x_z` of a 1-jet point. -/
def xz (q : Jet1Coord nx) : Fin nx → ℝ := q.2.1
/-- First time derivative `x_t` of a 1-jet point. -/
def xt (q : Jet1Coord nx) : Fin nx → ℝ := q.2.2.1
/-- First spatial derivative `u_z` of a 1-jet point. -/
def uz (q : Jet1Coord nx) : ℝ := q.2.2.2.1
/-- First time derivative `u_t` of a 1-jet point. -/
def ut (q : Jet1Coord nx) : ℝ := q.2.2.2.2
theorem base_def (q : Jet1Coord nx) : q.base = q.1 := rfl
theorem xz_def (q : Jet1Coord nx) : q.xz = q.2.1 := rfl
theorem xt_def (q : Jet1Coord nx) : q.xt = q.2.2.1 := rfl
theorem uz_def (q : Jet1Coord nx) : q.uz = q.2.2.2.1 := rfl
theorem ut_def (q : Jet1Coord nx) : q.ut = q.2.2.2.2 := rfl
@[simp] theorem eta (q : Jet1Coord nx) : (q.base, q.xz, q.xt, q.uz, q.ut) = q := rfl
@[fun_prop] theorem contDiff_base {n : ℕ∞ω} : ContDiff ℝ n (base (nx := nx)) := contDiff_fst
@[fun_prop] theorem contDiff_xz {n : ℕ∞ω} : ContDiff ℝ n (xz (nx := nx)) :=
  contDiff_fst.comp contDiff_snd
@[fun_prop] theorem contDiff_xt {n : ℕ∞ω} : ContDiff ℝ n (xt (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
@[fun_prop] theorem contDiff_uz {n : ℕ∞ω} : ContDiff ℝ n (uz (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
@[fun_prop] theorem contDiff_ut {n : ℕ∞ω} : ContDiff ℝ n (ut (nx := nx)) :=
  contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
end Jet1Coord

namespace Jet2Coord
/-- Underlying 1-jet projection of a 2-jet point. -/
def jet1 (q : Jet2Coord nx) : Jet1Coord nx := q.1
/-- Underlying bundle projection of a 2-jet point. -/
def base (q : Jet2Coord nx) : BundleCoord nx := q.1.1
/-- Second spatial derivative `x_{zz}` of a 2-jet point. -/
def xzz (q : Jet2Coord nx) : Fin nx → ℝ := q.2.1
/-- Mixed second derivative `x_{zt}` of a 2-jet point. -/
def xzt (q : Jet2Coord nx) : Fin nx → ℝ := q.2.2.1
/-- Second time derivative `x_{tt}` of a 2-jet point. -/
def xtt (q : Jet2Coord nx) : Fin nx → ℝ := q.2.2.2.1
/-- Second spatial derivative `u_{zz}` of a 2-jet point. -/
def uzz (q : Jet2Coord nx) : ℝ := q.2.2.2.2.1
/-- Mixed second derivative `u_{zt}` of a 2-jet point. -/
def uzt (q : Jet2Coord nx) : ℝ := q.2.2.2.2.2.1
/-- Second time derivative `u_{tt}` of a 2-jet point. -/
def utt (q : Jet2Coord nx) : ℝ := q.2.2.2.2.2.2
theorem jet1_def (q : Jet2Coord nx) : q.jet1 = q.1 := rfl
theorem base_def (q : Jet2Coord nx) : q.base = q.1.1 := rfl
theorem xzz_def (q : Jet2Coord nx) : q.xzz = q.2.1 := rfl
theorem xzt_def (q : Jet2Coord nx) : q.xzt = q.2.2.1 := rfl
theorem xtt_def (q : Jet2Coord nx) : q.xtt = q.2.2.2.1 := rfl
theorem uzz_def (q : Jet2Coord nx) : q.uzz = q.2.2.2.2.1 := rfl
theorem uzt_def (q : Jet2Coord nx) : q.uzt = q.2.2.2.2.2.1 := rfl
theorem utt_def (q : Jet2Coord nx) : q.utt = q.2.2.2.2.2.2 := rfl
@[simp] theorem eta (q : Jet2Coord nx) :
    (q.jet1, q.xzz, q.xzt, q.xtt, q.uzz, q.uzt, q.utt) = q := rfl
@[fun_prop] theorem contDiff_jet1 {n : ℕ∞ω} : ContDiff ℝ n (jet1 (nx := nx)) := contDiff_fst
@[fun_prop] theorem contDiff_base {n : ℕ∞ω} : ContDiff ℝ n (base (nx := nx)) :=
  contDiff_fst.comp contDiff_fst
@[fun_prop] theorem contDiff_xzz {n : ℕ∞ω} : ContDiff ℝ n (xzz (nx := nx)) :=
  contDiff_fst.comp contDiff_snd
@[fun_prop] theorem contDiff_xzt {n : ℕ∞ω} : ContDiff ℝ n (xzt (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
@[fun_prop] theorem contDiff_xtt {n : ℕ∞ω} : ContDiff ℝ n (xtt (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
@[fun_prop] theorem contDiff_uzz {n : ℕ∞ω} : ContDiff ℝ n (uzz (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
@[fun_prop] theorem contDiff_uzt {n : ℕ∞ω} : ContDiff ℝ n (uzt (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
    (contDiff_snd.comp contDiff_snd))))
@[fun_prop] theorem contDiff_utt {n : ℕ∞ω} : ContDiff ℝ n (utt (nx := nx)) :=
  contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
    (contDiff_snd.comp contDiff_snd))))
end Jet2Coord

namespace BdyJetCoord
/-- Time coordinate `t` of a boundary jet point. -/
def t (q : BdyJetCoord nx) : ℝ := q.1
/-- State coordinate `x` of a boundary jet point. -/
def x (q : BdyJetCoord nx) : Fin nx → ℝ := q.2.1
/-- Input coordinate `u` of a boundary jet point. -/
def u (q : BdyJetCoord nx) : ℝ := q.2.2.1
/-- Spatial derivative coordinate `x_z` of a boundary jet point. -/
def xz (q : BdyJetCoord nx) : Fin nx → ℝ := q.2.2.2.1
/-- Time derivative coordinate `x_t` of a boundary jet point. -/
def xt (q : BdyJetCoord nx) : Fin nx → ℝ := q.2.2.2.2.1
/-- Spatial derivative coordinate `u_z` of a boundary jet point. -/
def uz (q : BdyJetCoord nx) : ℝ := q.2.2.2.2.2.1
/-- Time derivative coordinate `u_t` of a boundary jet point. -/
def ut (q : BdyJetCoord nx) : ℝ := q.2.2.2.2.2.2
/-- Base bundle point `(z₀, t, x, u)` associated to a boundary jet point at `z = z₀`. -/
def base (z₀ : ℝ) (q : BdyJetCoord nx) : BundleCoord nx := (z₀, q.t, q.x, q.u)
theorem t_def (q : BdyJetCoord nx) : q.t = q.1 := rfl
theorem x_def (q : BdyJetCoord nx) : q.x = q.2.1 := rfl
theorem u_def (q : BdyJetCoord nx) : q.u = q.2.2.1 := rfl
theorem xz_def (q : BdyJetCoord nx) : q.xz = q.2.2.2.1 := rfl
theorem xt_def (q : BdyJetCoord nx) : q.xt = q.2.2.2.2.1 := rfl
theorem uz_def (q : BdyJetCoord nx) : q.uz = q.2.2.2.2.2.1 := rfl
theorem ut_def (q : BdyJetCoord nx) : q.ut = q.2.2.2.2.2.2 := rfl
@[simp] theorem eta (q : BdyJetCoord nx) : (q.t, q.x, q.u, q.xz, q.xt, q.uz, q.ut) = q := rfl
@[fun_prop] theorem contDiff_t {n : ℕ∞ω} : ContDiff ℝ n (t (nx := nx)) := contDiff_fst
@[fun_prop] theorem contDiff_x {n : ℕ∞ω} : ContDiff ℝ n (x (nx := nx)) :=
  contDiff_fst.comp contDiff_snd
@[fun_prop] theorem contDiff_u {n : ℕ∞ω} : ContDiff ℝ n (u (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
@[fun_prop] theorem contDiff_xz {n : ℕ∞ω} : ContDiff ℝ n (xz (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
@[fun_prop] theorem contDiff_xt {n : ℕ∞ω} : ContDiff ℝ n (xt (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
@[fun_prop] theorem contDiff_uz {n : ℕ∞ω} : ContDiff ℝ n (uz (nx := nx)) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
    (contDiff_snd.comp contDiff_snd))))
@[fun_prop] theorem contDiff_ut {n : ℕ∞ω} : ContDiff ℝ n (ut (nx := nx)) :=
  contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
    (contDiff_snd.comp contDiff_snd))))
end BdyJetCoord

/-- Boundary inclusion `BdyJetCoord nx → Jet1Coord nx` at fixed spatial position `z = z₀`. -/
def bdyInc {nx : ℕ} (z₀ : ℝ) (q : BdyJetCoord nx) : Jet1Coord nx :=
  ((z₀, q.t, q.x, q.u), q.xz, q.xt, q.uz, q.ut)
/-- Boundary projection `Jet1Coord nx → BdyJetCoord nx` forgetting `z`. -/
def bdyProj {nx : ℕ} (q : Jet1Coord nx) : BdyJetCoord nx :=
  (q.base.t, q.base.x, q.base.u, q.xz, q.xt, q.uz, q.ut)
theorem bdyInc_def (z₀ : ℝ) (q : BdyJetCoord nx) :
    bdyInc z₀ q = ((z₀, q.t, q.x, q.u), q.xz, q.xt, q.uz, q.ut) := rfl
@[simp] theorem bdyInc_base (z₀ : ℝ) (q : BdyJetCoord nx) :
    (bdyInc z₀ q).base = (z₀, q.t, q.x, q.u) := rfl
@[simp] theorem bdyInc_xz (z₀ : ℝ) (q : BdyJetCoord nx) : (bdyInc z₀ q).xz = q.xz := rfl
@[simp] theorem bdyInc_xt (z₀ : ℝ) (q : BdyJetCoord nx) : (bdyInc z₀ q).xt = q.xt := rfl
@[simp] theorem bdyInc_uz (z₀ : ℝ) (q : BdyJetCoord nx) : (bdyInc z₀ q).uz = q.uz := rfl
@[simp] theorem bdyInc_ut (z₀ : ℝ) (q : BdyJetCoord nx) : (bdyInc z₀ q).ut = q.ut := rfl
@[simp] theorem bdyProj_bdyInc (z₀ : ℝ) (q : BdyJetCoord nx) : bdyProj (bdyInc z₀ q) = q := rfl

/-- Injectivity of the boundary inclusion `bdyInc z₀`. -/
theorem bdyInc_injective (z₀ : ℝ) : Function.Injective (bdyInc (nx := nx) z₀) := fun q₁ q₂ h ↦
  calc q₁ = bdyProj (bdyInc z₀ q₁) := rfl
    _ = bdyProj (bdyInc z₀ q₂) := congrArg bdyProj h
    _ = q₂ := rfl

theorem contDiff_bdyInc {n : ℕ∞ω} (z₀ : ℝ) : ContDiff ℝ n (bdyInc (nx := nx) z₀) := by
  unfold bdyInc BdyJetCoord.t BdyJetCoord.x BdyJetCoord.u BdyJetCoord.xz BdyJetCoord.xt
    BdyJetCoord.uz BdyJetCoord.ut; fun_prop

theorem contDiff_bdyProj {n : ℕ∞ω} : ContDiff ℝ n (bdyProj (nx := nx)) := by
  unfold bdyProj Jet1Coord.base BundleCoord.t BundleCoord.x BundleCoord.u Jet1Coord.xz
    Jet1Coord.xt Jet1Coord.uz Jet1Coord.ut; fun_prop

end Coordinates

/-! ### 3. Open submanifolds `jet1Space`, `jet2Space`, and `bdySpaceAt` -/

section OpenSubmanifolds

variable {nx : ℕ} (Edom : Opens (BundleCoord nx)) (z₀ : ℝ)

/-- First jet open submanifold `J¹(Edom) ⊆ Jet1Coord nx`. -/
def jet1Space : Opens (Jet1Coord nx) :=
  ⟨Prod.fst ⁻¹' (Edom : Set (BundleCoord nx)), Edom.isOpen.preimage continuous_fst⟩
/-- Second jet open submanifold `J²(Edom) ⊆ Jet2Coord nx`. -/
def jet2Space : Opens (Jet2Coord nx) :=
  ⟨(fun q : Jet2Coord nx ↦ q.1.1) ⁻¹' (Edom : Set (BundleCoord nx)),
    Edom.isOpen.preimage (continuous_fst.comp continuous_fst)⟩
/-- Boundary jet open submanifold at `z = z₀`, `B(z₀) ⊆ BdyJetCoord nx`. -/
def bdySpaceAt : Opens (BdyJetCoord nx) :=
  ⟨bdyInc z₀ ⁻¹' (jet1Space Edom : Set (Jet1Coord nx)),
    (jet1Space Edom).isOpen.preimage (contDiff_bdyInc (n := 1) z₀).continuous⟩

variable {Edom z₀}
@[simp] theorem mem_jet1Space {q : Jet1Coord nx} : q ∈ jet1Space Edom ↔ q.1 ∈ Edom := Iff.rfl
@[simp] theorem mem_jet2Space {q : Jet2Coord nx} : q ∈ jet2Space Edom ↔ q.1.1 ∈ Edom := Iff.rfl
@[simp] theorem mem_bdySpaceAt {q : BdyJetCoord nx} :
    q ∈ bdySpaceAt Edom z₀ ↔ bdyInc z₀ q ∈ jet1Space Edom := Iff.rfl

variable (Edom z₀)
/-- Inclusion `bdySpaceAt Edom z₀ → jet1Space Edom` at `z = z₀`. -/
def bdyToJet1 (q : bdySpaceAt Edom z₀) : jet1Space Edom := ⟨bdyInc z₀ q.1, q.2⟩
/-- Projection `jet1Space Edom → Edom` onto the base bundle point. -/
def jet1Proj (q : jet1Space Edom) : Edom := ⟨q.1.1, q.2⟩
/-- Projection `jet2Space Edom → jet1Space Edom` onto the underlying 1-jet point. -/
def jet2Proj1 (q : jet2Space Edom) : jet1Space Edom := ⟨q.1.1, q.2⟩
/-- Projection `jet2Space Edom → Edom` onto the base bundle point. -/
def jet2ProjBase (q : jet2Space Edom) : Edom := ⟨q.1.1.1, q.2⟩
/-- Projection `bdySpaceAt Edom z₀ → Edom` onto the base bundle point at `z = z₀`. -/
def bdyProjBase (q : bdySpaceAt Edom z₀) : Edom := ⟨(bdyInc z₀ q.1).1, q.2⟩

@[simp] theorem bdyToJet1_coe (q : bdySpaceAt Edom z₀) :
    ((bdyToJet1 Edom z₀ q : jet1Space Edom) : Jet1Coord nx) = bdyInc z₀ q.1 := rfl
@[simp] theorem jet1Proj_coe (q : jet1Space Edom) :
    ((jet1Proj Edom q : Edom) : BundleCoord nx) = q.1.1 := rfl
@[simp] theorem jet2Proj1_coe (q : jet2Space Edom) :
    ((jet2Proj1 Edom q : jet1Space Edom) : Jet1Coord nx) = q.1.1 := rfl
@[simp] theorem jet2ProjBase_coe (q : jet2Space Edom) :
    ((jet2ProjBase Edom q : Edom) : BundleCoord nx) = q.1.1.1 := rfl
@[simp] theorem bdyProjBase_coe (q : bdySpaceAt Edom z₀) :
    ((bdyProjBase Edom z₀ q : Edom) : BundleCoord nx) = (bdyInc z₀ q.1).1 := rfl

theorem contMDiff_bdyToJet1 :
    ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Jet1Coord nx) ∞ (bdyToJet1 Edom z₀) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp ((contDiff_bdyInc z₀).contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_jet1Proj :
    ContMDiff 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, BundleCoord nx) ∞ (jet1Proj Edom) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp (contDiff_fst.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_jet2Proj1 :
    ContMDiff 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, Jet1Coord nx) ∞ (jet2Proj1 Edom) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp (contDiff_fst.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_jet2ProjBase :
    ContMDiff 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, BundleCoord nx) ∞ (jet2ProjBase Edom) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contDiff_fst.comp contDiff_fst).contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_bdyProjBase :
    ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, BundleCoord nx) ∞ (bdyProjBase Edom z₀) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp
    (contDiff_fst.contMDiff.comp ((contDiff_bdyInc z₀).contMDiff.comp contMDiff_subtype_val))

theorem mdifferentiable_bdyToJet1 :
    MDifferentiable 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Jet1Coord nx) (bdyToJet1 Edom z₀) :=
  (contMDiff_bdyToJet1 Edom z₀).mdifferentiable (by simp)
theorem mdifferentiable_jet1Proj :
    MDifferentiable 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, BundleCoord nx) (jet1Proj Edom) :=
  (contMDiff_jet1Proj Edom).mdifferentiable (by simp)
theorem mdifferentiable_jet2Proj1 :
    MDifferentiable 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, Jet1Coord nx) (jet2Proj1 Edom) :=
  (contMDiff_jet2Proj1 Edom).mdifferentiable (by simp)
theorem mdifferentiable_jet2ProjBase :
    MDifferentiable 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, BundleCoord nx) (jet2ProjBase Edom) :=
  (contMDiff_jet2ProjBase Edom).mdifferentiable (by simp)
theorem mdifferentiable_bdyProjBase :
    MDifferentiable 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, BundleCoord nx) (bdyProjBase Edom z₀) :=
  (contMDiff_bdyProjBase Edom z₀).mdifferentiable (by simp)

end OpenSubmanifolds

/-! ### 4. Within-domain partial derivatives and Schwarz commutation -/

section PartialDerivs

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Within-domain partial derivative `∂_z F` along `(1, 0)` on `S ⊆ ℝ × ℝ`. -/
def partialZ (F : ℝ × ℝ → E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : E :=
  fderivWithin ℝ F S p (1, 0)
/-- Within-domain partial derivative `∂_t F` along `(0, 1)` on `S ⊆ ℝ × ℝ`. -/
def partialT (F : ℝ × ℝ → E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : E :=
  fderivWithin ℝ F S p (0, 1)

private theorem partialDir_prodMk {w : ℝ × ℝ} {F₁ : ℝ × ℝ → E} {F₂ : ℝ × ℝ → E'}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h₁ : DifferentiableWithinAt ℝ F₁ S p)
    (h₂ : DifferentiableWithinAt ℝ F₂ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    fderivWithin ℝ (fun r ↦ (F₁ r, F₂ r)) S p w =
      (fderivWithin ℝ F₁ S p w, fderivWithin ℝ F₂ S p w) := by
  rw [(h₁.hasFDerivWithinAt.prodMk h₂.hasFDerivWithinAt).fderivWithin hS]; rfl

section PartialAPI
variable {F G : ℝ × ℝ → E} {F₁ : ℝ × ℝ → E} {F₂ : ℝ × ℝ → E'} {φ : E → E'}
  {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {n m : ℕ∞ω}
theorem partialZ_def (F : ℝ × ℝ → E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialZ F S p = fderivWithin ℝ F S p (1, 0) := rfl
theorem partialT_def (F : ℝ × ℝ → E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialT F S p = fderivWithin ℝ F S p (0, 1) := rfl
@[simp] theorem partialZ_const (c : E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialZ (fun _ ↦ c) S p = 0 := by simp [partialZ_def]
@[simp] theorem partialT_const (c : E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialT (fun _ ↦ c) S p = 0 := by simp [partialT_def]
@[simp] theorem partialZ_univ (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialZ F Set.univ p = fderiv ℝ F p (1, 0) := by simp [partialZ_def]
@[simp] theorem partialT_univ (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialT F Set.univ p = fderiv ℝ F p (0, 1) := by simp [partialT_def]
theorem partialZ_eq_fderiv (hF : DifferentiableAt ℝ F p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialZ F S p = fderiv ℝ F p (1, 0) := by rw [partialZ_def, hF.fderivWithin hS]
theorem partialT_eq_fderiv (hF : DifferentiableAt ℝ F p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialT F S p = fderiv ℝ F p (0, 1) := by rw [partialT_def, hF.fderivWithin hS]
theorem partialZ_of_mem_nhds (hS : S ∈ 𝓝 p) : partialZ F S p = fderiv ℝ F p (1, 0) := by
  rw [partialZ_def, fderivWithin_of_mem_nhds hS]
theorem partialT_of_mem_nhds (hS : S ∈ 𝓝 p) : partialT F S p = fderiv ℝ F p (0, 1) := by
  rw [partialT_def, fderivWithin_of_mem_nhds hS]
theorem partialZ_congr (hFG : F =ᶠ[𝓝[S] p] G) (hp : p ∈ S) : partialZ F S p = partialZ G S p := by
  rw [partialZ_def, partialZ_def, hFG.fderivWithin_eq (hFG.self_of_nhdsWithin hp)]
theorem partialT_congr (hFG : F =ᶠ[𝓝[S] p] G) (hp : p ∈ S) : partialT F S p = partialT G S p := by
  rw [partialT_def, partialT_def, hFG.fderivWithin_eq (hFG.self_of_nhdsWithin hp)]
theorem partialZ_add (hF : DifferentiableWithinAt ℝ F S p) (hG : DifferentiableWithinAt ℝ G S p)
    (hS : UniqueDiffWithinAt ℝ S p) :
    partialZ (fun r ↦ F r + G r) S p = partialZ F S p + partialZ G S p := by
  rw [partialZ_def, partialZ_def, partialZ_def, fderivWithin_fun_add hS hF hG, add_apply]
theorem partialT_add (hF : DifferentiableWithinAt ℝ F S p) (hG : DifferentiableWithinAt ℝ G S p)
    (hS : UniqueDiffWithinAt ℝ S p) :
    partialT (fun r ↦ F r + G r) S p = partialT F S p + partialT G S p := by
  rw [partialT_def, partialT_def, partialT_def, fderivWithin_fun_add hS hF hG, add_apply]
theorem partialZ_smul (c : ℝ) (hF : DifferentiableWithinAt ℝ F S p)
    (hS : UniqueDiffWithinAt ℝ S p) : partialZ (fun r ↦ c • F r) S p = c • partialZ F S p :=
  (congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (1, 0))
    ((hF.hasFDerivWithinAt.const_smul c).fderivWithin hS)).trans (smul_apply _ _ _)
theorem partialT_smul (c : ℝ) (hF : DifferentiableWithinAt ℝ F S p)
    (hS : UniqueDiffWithinAt ℝ S p) : partialT (fun r ↦ c • F r) S p = c • partialT F S p :=
  (congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (0, 1))
    ((hF.hasFDerivWithinAt.const_smul c).fderivWithin hS)).trans (smul_apply _ _ _)
theorem partialZ_prodMk (h₁ : DifferentiableWithinAt ℝ F₁ S p)
    (h₂ : DifferentiableWithinAt ℝ F₂ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialZ (fun r ↦ (F₁ r, F₂ r)) S p = (partialZ F₁ S p, partialZ F₂ S p) :=
  partialDir_prodMk h₁ h₂ hS
theorem partialT_prodMk (h₁ : DifferentiableWithinAt ℝ F₁ S p)
    (h₂ : DifferentiableWithinAt ℝ F₂ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialT (fun r ↦ (F₁ r, F₂ r)) S p = (partialT F₁ S p, partialT F₂ S p) :=
  partialDir_prodMk h₁ h₂ hS
theorem partialZ_comp (hφ : DifferentiableAt ℝ φ (F p)) (hF : DifferentiableWithinAt ℝ F S p)
    (hS : UniqueDiffWithinAt ℝ S p) : partialZ (φ ∘ F) S p = fderiv ℝ φ (F p) (partialZ F S p) := by
  rw [partialZ_def, partialZ_def, fderivWithin_comp p hφ.differentiableWithinAt hF
    (fun _ _ ↦ Set.mem_univ _) hS, fderivWithin_univ, ContinuousLinearMap.comp_apply]
theorem partialT_comp (hφ : DifferentiableAt ℝ φ (F p)) (hF : DifferentiableWithinAt ℝ F S p)
    (hS : UniqueDiffWithinAt ℝ S p) : partialT (φ ∘ F) S p = fderiv ℝ φ (F p) (partialT F S p) := by
  rw [partialT_def, partialT_def, fderivWithin_comp p hφ.differentiableWithinAt hF
    (fun _ _ ↦ Set.mem_univ _) hS, fderivWithin_univ, ContinuousLinearMap.comp_apply]
theorem contDiffWithinAt_partialZ (hF : ContDiffWithinAt ℝ n F S p)
    (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) (hmn : m + 1 ≤ n) :
    ContDiffWithinAt ℝ m (partialZ F S) S p :=
  (hF.fderivWithin_right hS hmn hp).clm_apply contDiffWithinAt_const
theorem contDiffWithinAt_partialT (hF : ContDiffWithinAt ℝ n F S p)
    (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) (hmn : m + 1 ≤ n) :
    ContDiffWithinAt ℝ m (partialT F S) S p :=
  (hF.fderivWithin_right hS hmn hp).clm_apply contDiffWithinAt_const
theorem contDiffOn_partialZ (hF : ContDiffOn ℝ n F S) (hS : UniqueDiffOn ℝ S)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (partialZ F S) S :=
  fun p hp ↦ contDiffWithinAt_partialZ (hF p hp) hS hp hmn
theorem contDiffOn_partialT (hF : ContDiffOn ℝ n F S) (hS : UniqueDiffOn ℝ S)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (partialT F S) S :=
  fun p hp ↦ contDiffWithinAt_partialT (hF p hp) hS hp hmn
end PartialAPI

/-- Within-domain Schwarz mixed-partial commutation `∂_t ∂_z F = ∂_z ∂_t F` for `C²` maps on a
unique-differentiability set `S` at points in `closure (interior S) ∩ S`. -/
theorem partialT_partialZ {F : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hF : ContDiffOn ℝ 2 F S) (hS : UniqueDiffOn ℝ S)
    (hcl : p ∈ closure (interior S)) (hp : p ∈ S) :
    partialT (partialZ F S) S p = partialZ (partialT F S) S p := by
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ F S) S p :=
    ((hF.fderivWithin hS (m := 1) (by norm_num)) p hp).differentiableWithinAt one_ne_zero
  have hsymm := (hF p hp).isSymmSndFDerivWithinAt (by simp) hS hcl hp
  have heval (v w : ℝ × ℝ) :
      fderivWithin ℝ (fun q ↦ fderivWithin ℝ F S q v) S p w =
        fderivWithin ℝ (fderivWithin ℝ F S) S p w v :=
    congrArg (· w) (((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasFDerivWithinAt p
      hdiff.hasFDerivWithinAt).fderivWithin (hS p hp))
  calc partialT (partialZ F S) S p
      = fderivWithin ℝ (fderivWithin ℝ F S) S p (0, 1) (1, 0) := heval (1, 0) (0, 1)
    _ = fderivWithin ℝ (fderivWithin ℝ F S) S p (1, 0) (0, 1) := hsymm (0, 1) (1, 0)
    _ = partialZ (partialT F S) S p := (heval (0, 1) (1, 0)).symm

/-- Schwarz mixed-partial commutation on `[0, 1] × T` when `closure (interior T) = T`. -/
theorem partialT_partialZ_closedSpatial_prod {F : ℝ × ℝ → E} {T : Set ℝ} {p : ℝ × ℝ}
    (hF : ContDiffOn ℝ 2 F (closedSpatialDom ×ˢ T)) (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (hp : p ∈ closedSpatialDom ×ˢ T) :
    partialT (partialZ F (closedSpatialDom ×ˢ T)) (closedSpatialDom ×ˢ T) p =
      partialZ (partialT F (closedSpatialDom ×ˢ T)) (closedSpatialDom ×ˢ T) p :=
  partialT_partialZ hF (uniqueDiffOn_closedSpatial_prod hT)
    (by rwa [closure_interior_closedSpatial_prod hTcl]) hp

end PartialDerivs

/-! ### 5. Jet prolongations of sections -/

section Sections

variable {nx : ℕ}

/-- Bundle section `(z, t) ↦ (z, t, γ_x(z, t), γ_u(z, t))`. -/
def bundleSection (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (p : ℝ × ℝ) : BundleCoord nx :=
  (p.1, p.2, (γ p).1, (γ p).2)
/-- First jet prolongation `j¹(γ)(p)` within `S`. -/
def j1Section (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Jet1Coord nx :=
  (bundleSection γ p, partialZ (fun q ↦ (γ q).1) S p, partialT (fun q ↦ (γ q).1) S p,
    partialZ (fun q ↦ (γ q).2) S p, partialT (fun q ↦ (γ q).2) S p)
/-- Second jet prolongation `j²(γ)(p)` within `S`. -/
def j2Section (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Jet2Coord nx :=
  (j1Section γ S p, partialZ (partialZ (fun q ↦ (γ q).1) S) S p,
    partialT (partialZ (fun q ↦ (γ q).1) S) S p, partialT (partialT (fun q ↦ (γ q).1) S) S p,
    partialZ (partialZ (fun q ↦ (γ q).2) S) S p, partialT (partialZ (fun q ↦ (γ q).2) S) S p,
    partialT (partialT (fun q ↦ (γ q).2) S) S p)
/-- Restricted first jet prolongation `j¹(γ)|_{z = z₀}(t)` on `BdyJetCoord nx`. -/
def j1SectionAt (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (S : Set (ℝ × ℝ)) (z₀ t : ℝ) : BdyJetCoord nx :=
  (t, (γ (z₀, t)).1, (γ (z₀, t)).2, partialZ (fun q ↦ (γ q).1) S (z₀, t),
    partialT (fun q ↦ (γ q).1) S (z₀, t), partialZ (fun q ↦ (γ q).2) S (z₀, t),
    partialT (fun q ↦ (γ q).2) S (z₀, t))

section Simp
variable (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (z₀ t : ℝ)
theorem bundleSection_def : bundleSection γ p = (p.1, p.2, (γ p).1, (γ p).2) := rfl
@[simp] theorem bundleSection_z : (bundleSection γ p).z = p.1 := rfl
@[simp] theorem bundleSection_t : (bundleSection γ p).t = p.2 := rfl
@[simp] theorem bundleSection_x : (bundleSection γ p).x = (γ p).1 := rfl
@[simp] theorem bundleSection_u : (bundleSection γ p).u = (γ p).2 := rfl
@[simp] theorem j1Section_base : (j1Section γ S p).base = bundleSection γ p := rfl
@[simp] theorem j1Section_xz : (j1Section γ S p).xz = partialZ (fun q ↦ (γ q).1) S p := rfl
@[simp] theorem j1Section_xt : (j1Section γ S p).xt = partialT (fun q ↦ (γ q).1) S p := rfl
@[simp] theorem j1Section_uz : (j1Section γ S p).uz = partialZ (fun q ↦ (γ q).2) S p := rfl
@[simp] theorem j1Section_ut : (j1Section γ S p).ut = partialT (fun q ↦ (γ q).2) S p := rfl
@[simp] theorem j2Section_jet1 : (j2Section γ S p).jet1 = j1Section γ S p := rfl
@[simp] theorem j2Section_base : (j2Section γ S p).base = bundleSection γ p := rfl
@[simp] theorem j2Section_xzz :
    (j2Section γ S p).xzz = partialZ (partialZ (fun q ↦ (γ q).1) S) S p := rfl
@[simp] theorem j2Section_xzt :
    (j2Section γ S p).xzt = partialT (partialZ (fun q ↦ (γ q).1) S) S p := rfl
@[simp] theorem j2Section_xtt :
    (j2Section γ S p).xtt = partialT (partialT (fun q ↦ (γ q).1) S) S p := rfl
@[simp] theorem j2Section_uzz :
    (j2Section γ S p).uzz = partialZ (partialZ (fun q ↦ (γ q).2) S) S p := rfl
@[simp] theorem j2Section_uzt :
    (j2Section γ S p).uzt = partialT (partialZ (fun q ↦ (γ q).2) S) S p := rfl
@[simp] theorem j2Section_utt :
    (j2Section γ S p).utt = partialT (partialT (fun q ↦ (γ q).2) S) S p := rfl
@[simp] theorem j1SectionAt_t : (j1SectionAt γ S z₀ t).t = t := rfl
@[simp] theorem j1SectionAt_x : (j1SectionAt γ S z₀ t).x = (γ (z₀, t)).1 := rfl
@[simp] theorem j1SectionAt_u : (j1SectionAt γ S z₀ t).u = (γ (z₀, t)).2 := rfl
@[simp] theorem j1SectionAt_xz :
    (j1SectionAt γ S z₀ t).xz = partialZ (fun q ↦ (γ q).1) S (z₀, t) := rfl
@[simp] theorem j1SectionAt_xt :
    (j1SectionAt γ S z₀ t).xt = partialT (fun q ↦ (γ q).1) S (z₀, t) := rfl
@[simp] theorem j1SectionAt_uz :
    (j1SectionAt γ S z₀ t).uz = partialZ (fun q ↦ (γ q).2) S (z₀, t) := rfl
@[simp] theorem j1SectionAt_ut :
    (j1SectionAt γ S z₀ t).ut = partialT (fun q ↦ (γ q).2) S (z₀, t) := rfl
/-- Boundary inclusion intertwines `j1SectionAt` with `j1Section` along `z = z₀`. -/
@[simp] theorem bdyInc_j1SectionAt : bdyInc z₀ (j1SectionAt γ S z₀ t) = j1Section γ S (z₀, t) := rfl
end Simp

theorem contDiffOn_bundleSection {n : ℕ∞ω} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} (hγ : ContDiffOn ℝ n γ S) : ContDiffOn ℝ n (bundleSection γ) S :=
  contDiffOn_fst.prodMk (contDiffOn_snd.prodMk ((contDiff_fst.comp_contDiffOn hγ).prodMk
    (contDiff_snd.comp_contDiffOn hγ)))

theorem contDiffOn_j1Section {n m : ℕ∞ω} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {S : Set (ℝ × ℝ)}
    (hγ : ContDiffOn ℝ n γ S) (hS : UniqueDiffOn ℝ S) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (j1Section γ S) S :=
  ((contDiffOn_bundleSection hγ).of_le (le_self_add.trans hmn)).prodMk
    ((contDiffOn_partialZ (contDiff_fst.comp_contDiffOn hγ) hS hmn).prodMk
      ((contDiffOn_partialT (contDiff_fst.comp_contDiffOn hγ) hS hmn).prodMk
        ((contDiffOn_partialZ (contDiff_snd.comp_contDiffOn hγ) hS hmn).prodMk
          (contDiffOn_partialT (contDiff_snd.comp_contDiffOn hγ) hS hmn))))

theorem contDiffOn_j2Section {n m : ℕ∞ω} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {S : Set (ℝ × ℝ)}
    (hγ : ContDiffOn ℝ n γ S) (hS : UniqueDiffOn ℝ S) (hmn : m + 2 ≤ n) :
    ContDiffOn ℝ m (j2Section γ S) S := by
  have hγx : ContDiffOn ℝ n (fun q ↦ (γ q).1) S := contDiff_fst.comp_contDiffOn hγ
  have hγu : ContDiffOn ℝ n (fun q ↦ (γ q).2) S := contDiff_snd.comp_contDiffOn hγ
  have hm1n : (m + 1) + 1 ≤ n := by simpa only [add_assoc, one_add_one_eq_two] using hmn
  have hj1 := contDiffOn_j1Section hγ hS
    ((add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) m).trans hmn)
  exact hj1.prodMk ((contDiffOn_partialZ (contDiffOn_partialZ hγx hS hm1n) hS le_rfl).prodMk
    ((contDiffOn_partialT (contDiffOn_partialZ hγx hS hm1n) hS le_rfl).prodMk
      ((contDiffOn_partialT (contDiffOn_partialT hγx hS hm1n) hS le_rfl).prodMk
        ((contDiffOn_partialZ (contDiffOn_partialZ hγu hS hm1n) hS le_rfl).prodMk
          ((contDiffOn_partialT (contDiffOn_partialZ hγu hS hm1n) hS le_rfl).prodMk
            (contDiffOn_partialT (contDiffOn_partialT hγu hS hm1n) hS le_rfl))))))

theorem contDiffOn_j1SectionAt {n m : ℕ∞ω} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {T : Set ℝ}
    {z₀ : ℝ} (hz₀ : z₀ ∈ closedSpatialDom) (hγ : ContDiffOn ℝ n γ (closedSpatialDom ×ˢ T))
    (hT : UniqueDiffOn ℝ T) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (j1SectionAt γ (closedSpatialDom ×ˢ T) z₀) T :=
  (contDiff_bdyProj.comp_contDiffOn
    ((contDiffOn_j1Section hγ (uniqueDiffOn_closedSpatial_prod hT) hmn).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨hz₀, ht⟩))).congr fun _ _ ↦ rfl

theorem j1Section_mem_jet1Space {Edom : Opens (BundleCoord nx)} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : bundleSection γ p ∈ Edom) :
    j1Section γ S p ∈ jet1Space Edom := hp
theorem j2Section_mem_jet2Space {Edom : Opens (BundleCoord nx)} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : bundleSection γ p ∈ Edom) :
    j2Section γ S p ∈ jet2Space Edom := hp
theorem j1SectionAt_mem_bdySpaceAt {Edom : Opens (BundleCoord nx)} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {z₀ t : ℝ} (hp : bundleSection γ (z₀, t) ∈ Edom) :
    j1SectionAt γ S z₀ t ∈ bdySpaceAt Edom z₀ := hp

end Sections

end Papers.arxiv_1804_01717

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

public import Papers.arxiv_1804_01717.JetCoordinates
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Total Derivatives, Vertical Vector Fields, Prolongations, and Lie Derivatives

First- and second-order total derivative operators $d_z, d_t$, mixed total-derivative Schwarz
commutation $d_t(d_z \psi) = d_z(d_t \psi)$, section chain rules, vertical vector fields
$v = v_x^\alpha \partial_{x^\alpha} + v_u \partial_u$, their first and second prolongations
$j^1(v)$, $j^2(v)$, and boundary restrictions $j^1(v)|_{z = z_0}$, projection intertwining, and Lie
derivatives along prolonged vector fields.

## Main declarations

- Total derivatives & chain rules: `totalDerivZBase`, `totalDerivTBase`, `totalDerivZ`,
  `totalDerivT`, `totalDerivT_totalDerivZBase`, `partialZ_comp_bundleSection`,
  `partialT_comp_bundleSection`, `partialZ_comp_j1Section`, `partialT_comp_j1Section`.
- Vertical vector fields & Lie derivatives: `VerticalVF`, `prolong1Vec`, `prolong2Vec`,
  `prolong1BdyVec`, `VerticalVF.toBundleVF`, `j1VF`, `j2VF`, `j1BdyVF`, `lieDerivJ2`,
  `lieDerivJ1`, `lieDerivBdy`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section III (symmetry groups,
  infinitesimal generators and total derivative formulas for
  $j^1(v), j^2(v), d_z, d_t$; `arXiv:1804.01717v1`).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Bundle Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### 1. Total derivatives, Schwarz symmetry, and section chain rules -/

section TotalDerivs

variable {nx : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Base tangent vector `(1, 0, x_z, u_z)` for the first-order spatial total derivative. -/
def totalZBaseVec (q : Jet1Coord nx) : BundleCoord nx := (1, 0, q.xz, q.uz)
/-- Base tangent vector `(0, 1, x_t, u_t)` for the first-order time total derivative. -/
def totalTBaseVec (q : Jet1Coord nx) : BundleCoord nx := (0, 1, q.xt, q.ut)
/-- First-jet tangent vector for `d_z`. -/
def totalZVec (q : Jet2Coord nx) : Jet1Coord nx :=
  (totalZBaseVec q.1, q.xzz, q.xzt, q.uzz, q.uzt)
/-- First-jet tangent vector for `d_t`. -/
def totalTVec (q : Jet2Coord nx) : Jet1Coord nx :=
  (totalTBaseVec q.1, q.xzt, q.xtt, q.uzt, q.utt)
/-- First-order spatial total derivative `d_z ψ` of a bundle function `ψ : BundleCoord nx → E`. -/
def totalDerivZBase (ψ : BundleCoord nx → E) (q : Jet1Coord nx) : E :=
  fderiv ℝ ψ q.1 (totalZBaseVec q)
/-- First-order time total derivative `d_t ψ` of a bundle function `ψ : BundleCoord nx → E`. -/
def totalDerivTBase (ψ : BundleCoord nx → E) (q : Jet1Coord nx) : E :=
  fderiv ℝ ψ q.1 (totalTBaseVec q)
/-- Spatial total derivative `d_z φ` of a 1-jet function `φ : Jet1Coord nx → E`. -/
def totalDerivZ (φ : Jet1Coord nx → E) (q : Jet2Coord nx) : E :=
  fderiv ℝ φ q.1 (totalZVec q)
/-- Time total derivative `d_t φ` of a 1-jet function `φ : Jet1Coord nx → E`. -/
def totalDerivT (φ : Jet1Coord nx → E) (q : Jet2Coord nx) : E :=
  fderiv ℝ φ q.1 (totalTVec q)

theorem totalZBaseVec_def (q : Jet1Coord nx) : totalZBaseVec q = (1, 0, q.xz, q.uz) := rfl
theorem totalTBaseVec_def (q : Jet1Coord nx) : totalTBaseVec q = (0, 1, q.xt, q.ut) := rfl
theorem totalZVec_def (q : Jet2Coord nx) :
    totalZVec q = (totalZBaseVec q.1, q.xzz, q.xzt, q.uzz, q.uzt) := rfl
theorem totalTVec_def (q : Jet2Coord nx) :
    totalTVec q = (totalTBaseVec q.1, q.xzt, q.xtt, q.uzt, q.utt) := rfl
theorem totalDerivZBase_def (ψ : BundleCoord nx → E) (q : Jet1Coord nx) :
    totalDerivZBase ψ q = fderiv ℝ ψ q.1 (totalZBaseVec q) := rfl
theorem totalDerivTBase_def (ψ : BundleCoord nx → E) (q : Jet1Coord nx) :
    totalDerivTBase ψ q = fderiv ℝ ψ q.1 (totalTBaseVec q) := rfl
theorem totalDerivZ_def (φ : Jet1Coord nx → E) (q : Jet2Coord nx) :
    totalDerivZ φ q = fderiv ℝ φ q.1 (totalZVec q) := rfl
theorem totalDerivT_def (φ : Jet1Coord nx → E) (q : Jet2Coord nx) :
    totalDerivT φ q = fderiv ℝ φ q.1 (totalTVec q) := rfl

@[simp] theorem totalDerivZBase_const (c : E) (q : Jet1Coord nx) :
    totalDerivZBase (fun _ ↦ c) q = 0 := by simp [totalDerivZBase_def]
@[simp] theorem totalDerivTBase_const (c : E) (q : Jet1Coord nx) :
    totalDerivTBase (fun _ ↦ c) q = 0 := by simp [totalDerivTBase_def]
@[simp] theorem totalDerivZ_const (c : E) (q : Jet2Coord nx) :
    totalDerivZ (fun _ ↦ c) q = 0 := by simp [totalDerivZ_def]
@[simp] theorem totalDerivT_const (c : E) (q : Jet2Coord nx) :
    totalDerivT (fun _ ↦ c) q = 0 := by simp [totalDerivT_def]

theorem contDiff_totalZBaseVec {n : ℕ∞ω} : ContDiff ℝ n (totalZBaseVec (nx := nx)) := by
  unfold totalZBaseVec; fun_prop
theorem contDiff_totalTBaseVec {n : ℕ∞ω} : ContDiff ℝ n (totalTBaseVec (nx := nx)) := by
  unfold totalTBaseVec; fun_prop
theorem contDiff_totalZVec {n : ℕ∞ω} : ContDiff ℝ n (totalZVec (nx := nx)) := by
  unfold totalZVec
  exact (contDiff_totalZBaseVec.comp contDiff_fst).prodMk (by fun_prop)
theorem contDiff_totalTVec {n : ℕ∞ω} : ContDiff ℝ n (totalTVec (nx := nx)) := by
  unfold totalTVec
  exact (contDiff_totalTBaseVec.comp contDiff_fst).prodMk (by fun_prop)

section TotalReg
variable {n m : ℕ∞ω} {ψ : BundleCoord nx → E} {φ : Jet1Coord nx → E}
  {Edom : Opens (BundleCoord nx)}
theorem contDiffOn_totalDerivZBase (hψ : ContDiffOn ℝ n ψ Edom) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (totalDerivZBase ψ) (jet1Space Edom) :=
  ((hψ.fderiv_of_isOpen Edom.isOpen hmn).comp contDiff_fst.contDiffOn (fun _ h ↦ h)).clm_apply
    contDiff_totalZBaseVec.contDiffOn
theorem contDiffOn_totalDerivTBase (hψ : ContDiffOn ℝ n ψ Edom) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (totalDerivTBase ψ) (jet1Space Edom) :=
  ((hψ.fderiv_of_isOpen Edom.isOpen hmn).comp contDiff_fst.contDiffOn (fun _ h ↦ h)).clm_apply
    contDiff_totalTBaseVec.contDiffOn
theorem contDiffOn_totalDerivZ (hφ : ContDiffOn ℝ n φ (jet1Space Edom)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (totalDerivZ φ) (jet2Space Edom) :=
  ((hφ.fderiv_of_isOpen (jet1Space Edom).isOpen hmn).comp contDiff_fst.contDiffOn
    (fun _ h ↦ h)).clm_apply contDiff_totalZVec.contDiffOn
theorem contDiffOn_totalDerivT (hφ : ContDiffOn ℝ n φ (jet1Space Edom)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (totalDerivT φ) (jet2Space Edom) :=
  ((hφ.fderiv_of_isOpen (jet1Space Edom).isOpen hmn).comp contDiff_fst.contDiffOn
    (fun _ h ↦ h)).clm_apply contDiff_totalTVec.contDiffOn
end TotalReg

private def totalZBaseCLM (nx : ℕ) : Jet1Coord nx →L[ℝ] BundleCoord nx where
  toFun q := (0, 0, q.2.1, q.2.2.2.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Prod.smul_mk]
  cont := by fun_prop
private def totalTBaseCLM (nx : ℕ) : Jet1Coord nx →L[ℝ] BundleCoord nx where
  toFun q := (0, 0, q.2.2.1, q.2.2.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Prod.smul_mk]
  cont := by fun_prop
private theorem hasFDerivAt_totalZBaseVec (q : Jet1Coord nx) :
    HasFDerivAt (totalZBaseVec (nx := nx)) (totalZBaseCLM nx) q := by
  have heq : totalZBaseVec (nx := nx) = fun y ↦ (1, 0, 0, 0) + totalZBaseCLM nx y :=
    funext fun y ↦ by
      ext <;> simp [totalZBaseVec, totalZBaseCLM, Jet1Coord.xz_def, Jet1Coord.uz_def]
  rw [heq]; exact (totalZBaseCLM nx).hasFDerivAt.const_add _
private theorem hasFDerivAt_totalTBaseVec (q : Jet1Coord nx) :
    HasFDerivAt (totalTBaseVec (nx := nx)) (totalTBaseCLM nx) q := by
  have heq : totalTBaseVec (nx := nx) = fun y ↦ (0, 1, 0, 0) + totalTBaseCLM nx y :=
    funext fun y ↦ by
      ext <;> simp [totalTBaseVec, totalTBaseCLM, Jet1Coord.xt_def, Jet1Coord.ut_def]
  rw [heq]; exact (totalTBaseCLM nx).hasFDerivAt.const_add _

private theorem totalDeriv_totalDerivBase_eq {ψ : BundleCoord nx → E} {q : Jet2Coord nx}
    (hψ : ContDiffAt ℝ 2 ψ q.1.1) (vec : Jet1Coord nx → BundleCoord nx)
    (L : Jet1Coord nx →L[ℝ] BundleCoord nx) (hvec : HasFDerivAt vec L q.1)
    (v : Jet1Coord nx) :
    fderiv ℝ (fun r : Jet1Coord nx ↦ fderiv ℝ ψ r.1 (vec r)) q.1 v =
      fderiv ℝ (fderiv ℝ ψ) q.1.1 v.1 (vec q.1) + fderiv ℝ ψ q.1.1 (L v) := by
  have h1 : HasFDerivAt (fun r : Jet1Coord nx ↦ fderiv ℝ ψ r.1)
      ((fderiv ℝ (fderiv ℝ ψ) q.1.1).comp (ContinuousLinearMap.fst ℝ (BundleCoord nx) _)) q.1 :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp q.1
      hasFDerivAt_fst
  rw [(h1.clm_apply hvec).fderiv]
  simp [add_comm]

theorem totalDerivT_totalDerivZBase_eq {ψ : BundleCoord nx → E} {q : Jet2Coord nx}
    (hψ : ContDiffAt ℝ 2 ψ q.1.1) :
    totalDerivT (totalDerivZBase ψ) q =
      fderiv ℝ (fderiv ℝ ψ) q.1.1 (totalTBaseVec q.1) (totalZBaseVec q.1) +
        fderiv ℝ ψ q.1.1 (0, 0, q.xzt, q.uzt) :=
  totalDeriv_totalDerivBase_eq hψ totalZBaseVec (totalZBaseCLM nx)
    (hasFDerivAt_totalZBaseVec q.1) (totalTVec q)
theorem totalDerivZ_totalDerivTBase_eq {ψ : BundleCoord nx → E} {q : Jet2Coord nx}
    (hψ : ContDiffAt ℝ 2 ψ q.1.1) :
    totalDerivZ (totalDerivTBase ψ) q =
      fderiv ℝ (fderiv ℝ ψ) q.1.1 (totalZBaseVec q.1) (totalTBaseVec q.1) +
        fderiv ℝ ψ q.1.1 (0, 0, q.xzt, q.uzt) :=
  totalDeriv_totalDerivBase_eq hψ totalTBaseVec (totalTBaseCLM nx)
    (hasFDerivAt_totalTBaseVec q.1) (totalZVec q)

/-- Symmetry of mixed second total derivatives `d_t(d_z ψ) = d_z(d_t ψ)` for `C²` bundle
functions. -/
theorem totalDerivT_totalDerivZBase {ψ : BundleCoord nx → E} {q : Jet2Coord nx}
    (hψ : ContDiffAt ℝ 2 ψ q.1.1) :
    totalDerivT (totalDerivZBase ψ) q = totalDerivZ (totalDerivTBase ψ) q := by
  rw [totalDerivT_totalDerivZBase_eq hψ, totalDerivZ_totalDerivTBase_eq hψ,
    (hψ.isSymmSndFDerivAt (by simp)) (totalTBaseVec q.1) (totalZBaseVec q.1)]

private theorem partialDir_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {w : ℝ × ℝ} {F₁ : ℝ × ℝ → E₁} {F₂ : ℝ × ℝ → E₂}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h₁ : DifferentiableWithinAt ℝ F₁ S p)
    (h₂ : DifferentiableWithinAt ℝ F₂ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    fderivWithin ℝ (fun r ↦ (F₁ r, F₂ r)) S p w =
      (fderivWithin ℝ F₁ S p w, fderivWithin ℝ F₂ S p w) := by
  rw [(h₁.hasFDerivWithinAt.prodMk h₂.hasFDerivWithinAt).fderivWithin hS]; rfl

private theorem differentiableWithinAt_bundleSection {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hγ : DifferentiableWithinAt ℝ γ S p) :
    DifferentiableWithinAt ℝ (bundleSection γ) S p :=
  differentiableWithinAt_fst.prodMk (differentiableWithinAt_snd.prodMk
    ((differentiableAt_fst.comp_differentiableWithinAt p hγ).prodMk
      (differentiableAt_snd.comp_differentiableWithinAt p hγ)))

private theorem partialDir_bundleSection_eq {w : ℝ × ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hγ : DifferentiableWithinAt ℝ γ S p)
    (hS : UniqueDiffWithinAt ℝ S p) :
    fderivWithin ℝ (bundleSection γ) S p w =
      (w.1, w.2, fderivWithin ℝ (fun q ↦ (γ q).1) S p w,
        fderivWithin ℝ (fun q ↦ (γ q).2) S p w) := by
  have h3 : DifferentiableWithinAt ℝ (fun q ↦ (γ q).1) S p :=
    differentiableAt_fst.comp_differentiableWithinAt p hγ
  have h4 : DifferentiableWithinAt ℝ (fun q ↦ (γ q).2) S p :=
    differentiableAt_snd.comp_differentiableWithinAt p hγ
  change fderivWithin ℝ (fun r ↦ (r.1, r.2, (γ r).1, (γ r).2)) S p w = _
  rw [partialDir_prodMk differentiableWithinAt_fst (differentiableWithinAt_snd.prodMk
      (h3.prodMk h4)) hS,
    partialDir_prodMk differentiableWithinAt_snd (h3.prodMk h4) hS, partialDir_prodMk h3 h4 hS,
    differentiableAt_fst.fderivWithin hS, differentiableAt_snd.fderivWithin hS, fderiv_fst,
    fderiv_snd]
  rfl

theorem partialZ_bundleSection_eq {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {S : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hγ : DifferentiableWithinAt ℝ γ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialZ (bundleSection γ) S p = totalZBaseVec (j1Section γ S p) :=
  partialDir_bundleSection_eq hγ hS
theorem partialT_bundleSection_eq {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {S : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hγ : DifferentiableWithinAt ℝ γ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialT (bundleSection γ) S p = totalTBaseVec (j1Section γ S p) :=
  partialDir_bundleSection_eq hγ hS

/-- Chain rule for `∂_z (ψ ∘ bundleSection γ) = d_z(ψ) ∘ j¹(γ)`. -/
theorem partialZ_comp_bundleSection {ψ : BundleCoord nx → E} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ (bundleSection γ p))
    (hγ : DifferentiableWithinAt ℝ γ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialZ (fun r ↦ ψ (bundleSection γ r)) S p = totalDerivZBase ψ (j1Section γ S p) :=
  (partialZ_comp hψ (differentiableWithinAt_bundleSection hγ) hS).trans
    (congrArg (fderiv ℝ ψ (bundleSection γ p)) (partialZ_bundleSection_eq hγ hS))

/-- Chain rule for `∂_t (ψ ∘ bundleSection γ) = d_t(ψ) ∘ j¹(γ)`. -/
theorem partialT_comp_bundleSection {ψ : BundleCoord nx → E} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ (bundleSection γ p))
    (hγ : DifferentiableWithinAt ℝ γ S p) (hS : UniqueDiffWithinAt ℝ S p) :
    partialT (fun r ↦ ψ (bundleSection γ r)) S p = totalDerivTBase ψ (j1Section γ S p) :=
  (partialT_comp hψ (differentiableWithinAt_bundleSection hγ) hS).trans
    (congrArg (fderiv ℝ ψ (bundleSection γ p)) (partialT_bundleSection_eq hγ hS))

private theorem partialDir_j1Section_eq {w : ℝ × ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hγ : ContDiffOn ℝ 2 γ S) (hS : UniqueDiffOn ℝ S)
    (hp : p ∈ S) :
    fderivWithin ℝ (j1Section γ S) S p w =
      (fderivWithin ℝ (bundleSection γ) S p w,
        fderivWithin ℝ (partialZ (fun q ↦ (γ q).1) S) S p w,
        fderivWithin ℝ (partialT (fun q ↦ (γ q).1) S) S p w,
        fderivWithin ℝ (partialZ (fun q ↦ (γ q).2) S) S p w,
        fderivWithin ℝ (partialT (fun q ↦ (γ q).2) S) S p w) := by
  have hγx : ContDiffOn ℝ 2 (fun q ↦ (γ q).1) S := contDiff_fst.comp_contDiffOn hγ
  have hγu : ContDiffOn ℝ 2 (fun q ↦ (γ q).2) S := contDiff_snd.comp_contDiffOn hγ
  have hb := (contDiffOn_bundleSection hγ p hp).differentiableWithinAt two_ne_zero
  have hxz :=
    (contDiffOn_partialZ hγx hS (m := 1) (by norm_num) p hp).differentiableWithinAt one_ne_zero
  have hxt :=
    (contDiffOn_partialT hγx hS (m := 1) (by norm_num) p hp).differentiableWithinAt one_ne_zero
  have huz :=
    (contDiffOn_partialZ hγu hS (m := 1) (by norm_num) p hp).differentiableWithinAt one_ne_zero
  have hut :=
    (contDiffOn_partialT hγu hS (m := 1) (by norm_num) p hp).differentiableWithinAt one_ne_zero
  change fderivWithin ℝ (fun r ↦ (bundleSection γ r, partialZ (fun q ↦ (γ q).1) S r,
    partialT (fun q ↦ (γ q).1) S r, partialZ (fun q ↦ (γ q).2) S r,
    partialT (fun q ↦ (γ q).2) S r)) S p w = _
  rw [partialDir_prodMk hb (hxz.prodMk (hxt.prodMk (huz.prodMk hut))) (hS p hp),
    partialDir_prodMk hxz (hxt.prodMk (huz.prodMk hut)) (hS p hp),
    partialDir_prodMk hxt (huz.prodMk hut) (hS p hp), partialDir_prodMk huz hut (hS p hp)]

/-- Chain rule for `∂_z (φ ∘ j¹(γ)) = d_z(φ) ∘ j²(γ)`. -/
theorem partialZ_comp_j1Section {φ : Jet1Coord nx → E} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ (j1Section γ S p))
    (hγ : ContDiffOn ℝ 2 γ S) (hS : UniqueDiffOn ℝ S)
    (hcl : p ∈ closure (interior S)) (hp : p ∈ S) :
    partialZ (fun r ↦ φ (j1Section γ S r)) S p = totalDerivZ φ (j2Section γ S p) := by
  have hj1 :=
    (contDiffOn_j1Section hγ hS (m := 1) (by norm_num) p hp).differentiableWithinAt one_ne_zero
  have hγx : ContDiffOn ℝ 2 (fun q ↦ (γ q).1) S := contDiff_fst.comp_contDiffOn hγ
  have hγu : ContDiffOn ℝ 2 (fun q ↦ (γ q).2) S := contDiff_snd.comp_contDiffOn hγ
  have hjz : partialZ (j1Section γ S) S p = totalZVec (j2Section γ S p) := by
    rw [partialZ_def, partialDir_j1Section_eq hγ hS hp]
    change (partialZ (bundleSection γ) S p, partialZ (partialZ (fun q ↦ (γ q).1) S) S p,
      partialZ (partialT (fun q ↦ (γ q).1) S) S p, partialZ (partialZ (fun q ↦ (γ q).2) S) S p,
      partialZ (partialT (fun q ↦ (γ q).2) S) S p) = _
    rw [partialZ_bundleSection_eq ((hγ p hp).differentiableWithinAt two_ne_zero) (hS p hp),
      ← partialT_partialZ hγx hS hcl hp, ← partialT_partialZ hγu hS hcl hp]
    rfl
  exact (partialZ_comp hφ hj1 (hS p hp)).trans (congrArg (fderiv ℝ φ (j1Section γ S p)) hjz)

/-- Chain rule for `∂_t (φ ∘ j¹(γ)) = d_t(φ) ∘ j²(γ)`. -/
theorem partialT_comp_j1Section {φ : Jet1Coord nx → E} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ (j1Section γ S p))
    (hγ : ContDiffOn ℝ 2 γ S) (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) :
    partialT (fun r ↦ φ (j1Section γ S r)) S p = totalDerivT φ (j2Section γ S p) := by
  have hj1 :=
    (contDiffOn_j1Section hγ hS (m := 1) (by norm_num) p hp).differentiableWithinAt one_ne_zero
  have hjt : partialT (j1Section γ S) S p = totalTVec (j2Section γ S p) := by
    rw [partialT_def, partialDir_j1Section_eq hγ hS hp]
    change (partialT (bundleSection γ) S p, _, _, _, _) = _
    rw [partialT_bundleSection_eq ((hγ p hp).differentiableWithinAt two_ne_zero) (hS p hp)]
    rfl
  exact (partialT_comp hφ hj1 (hS p hp)).trans (congrArg (fderiv ℝ φ (j1Section γ S p)) hjt)

end TotalDerivs

/-! ### 2. Vertical vector fields, prolongations, and Lie derivatives -/

section VerticalVectorFields

/-- A vertical vector field `v = v_x^α ∂_{x^α} + v_u ∂_u` on `BundleCoord nx`. -/
@[ext]
structure VerticalVF (nx : ℕ) where
  /-- Component `v_x(z, t, x, u)` along the state coordinates `x`. -/
  vx : BundleCoord nx → (Fin nx → ℝ)
  /-- Component `v_u(z, t, x, u)` along the input coordinate `u`. -/
  vu : BundleCoord nx → ℝ

variable {nx : ℕ}

/-- Coordinate vector `(0, 0, v_x(p), v_u(p))` of a vertical vector field on `BundleCoord nx`. -/
def VerticalVF.bundleVec (v : VerticalVF nx) (p : BundleCoord nx) : BundleCoord nx :=
  (0, 0, v.vx p, v.vu p)
/-- First prolongation `j¹(v)` coordinate vector on `Jet1Coord nx`. -/
def prolong1Vec (v : VerticalVF nx) (q : Jet1Coord nx) : Jet1Coord nx :=
  (v.bundleVec q.1, totalDerivZBase v.vx q, totalDerivTBase v.vx q,
    totalDerivZBase v.vu q, totalDerivTBase v.vu q)
/-- Second prolongation `j²(v)` coordinate vector on `Jet2Coord nx`. -/
def prolong2Vec (v : VerticalVF nx) (q : Jet2Coord nx) : Jet2Coord nx :=
  (prolong1Vec v q.1, totalDerivZ (totalDerivZBase v.vx) q, totalDerivT (totalDerivZBase v.vx) q,
    totalDerivT (totalDerivTBase v.vx) q, totalDerivZ (totalDerivZBase v.vu) q,
    totalDerivT (totalDerivZBase v.vu) q, totalDerivT (totalDerivTBase v.vu) q)
/-- Restricted first prolongation `j¹(v)|_{z = z₀}` coordinate vector on `BdyJetCoord nx`. -/
def prolong1BdyVec (v : VerticalVF nx) (z₀ : ℝ) (q : BdyJetCoord nx) : BdyJetCoord nx :=
  let q1 := bdyInc z₀ q
  (0, v.vx q1.1, v.vu q1.1, totalDerivZBase v.vx q1, totalDerivTBase v.vx q1,
    totalDerivZBase v.vu q1, totalDerivTBase v.vu q1)

section VecSimp
variable (v : VerticalVF nx) (p : BundleCoord nx)
theorem VerticalVF.bundleVec_def : v.bundleVec p = (0, 0, v.vx p, v.vu p) := rfl
@[simp] theorem VerticalVF.bundleVec_z : (v.bundleVec p).z = 0 := rfl
@[simp] theorem VerticalVF.bundleVec_t : (v.bundleVec p).t = 0 := rfl
@[simp] theorem VerticalVF.bundleVec_x : (v.bundleVec p).x = v.vx p := rfl
@[simp] theorem VerticalVF.bundleVec_u : (v.bundleVec p).u = v.vu p := rfl
theorem bdyProj_prolong1Vec (z₀ : ℝ) (q : BdyJetCoord nx) :
    bdyProj (prolong1Vec v (bdyInc z₀ q)) = prolong1BdyVec v z₀ q := rfl
theorem prolong1Vec_def (q : Jet1Coord nx) :
    prolong1Vec v q = (v.bundleVec q.1, totalDerivZBase v.vx q, totalDerivTBase v.vx q,
      totalDerivZBase v.vu q, totalDerivTBase v.vu q) := rfl
theorem prolong2Vec_def (q : Jet2Coord nx) :
    prolong2Vec v q = (prolong1Vec v q.1, totalDerivZ (totalDerivZBase v.vx) q,
      totalDerivT (totalDerivZBase v.vx) q, totalDerivT (totalDerivTBase v.vx) q,
      totalDerivZ (totalDerivZBase v.vu) q, totalDerivT (totalDerivZBase v.vu) q,
      totalDerivT (totalDerivTBase v.vu) q) := rfl
theorem prolong1BdyVec_def (z₀ : ℝ) (q : BdyJetCoord nx) :
    prolong1BdyVec v z₀ q =
      let q1 := bdyInc z₀ q
      (0, v.vx q1.1, v.vu q1.1, totalDerivZBase v.vx q1, totalDerivTBase v.vx q1,
        totalDerivZBase v.vu q1, totalDerivTBase v.vu q1) := rfl
@[simp] theorem prolong1Vec_base (q : Jet1Coord nx) :
    (prolong1Vec v q).base = v.bundleVec q.1 := rfl
@[simp] theorem prolong1Vec_xz (q : Jet1Coord nx) :
    (prolong1Vec v q).xz = totalDerivZBase v.vx q := rfl
@[simp] theorem prolong1Vec_xt (q : Jet1Coord nx) :
    (prolong1Vec v q).xt = totalDerivTBase v.vx q := rfl
@[simp] theorem prolong1Vec_uz (q : Jet1Coord nx) :
    (prolong1Vec v q).uz = totalDerivZBase v.vu q := rfl
@[simp] theorem prolong1Vec_ut (q : Jet1Coord nx) :
    (prolong1Vec v q).ut = totalDerivTBase v.vu q := rfl
@[simp] theorem prolong2Vec_jet1 (q : Jet2Coord nx) :
    (prolong2Vec v q).jet1 = prolong1Vec v q.1 := rfl
@[simp] theorem prolong2Vec_xzz (q : Jet2Coord nx) :
    (prolong2Vec v q).xzz = totalDerivZ (totalDerivZBase v.vx) q := rfl
@[simp] theorem prolong2Vec_xzt (q : Jet2Coord nx) :
    (prolong2Vec v q).xzt = totalDerivT (totalDerivZBase v.vx) q := rfl
@[simp] theorem prolong2Vec_xtt (q : Jet2Coord nx) :
    (prolong2Vec v q).xtt = totalDerivT (totalDerivTBase v.vx) q := rfl
@[simp] theorem prolong2Vec_uzz (q : Jet2Coord nx) :
    (prolong2Vec v q).uzz = totalDerivZ (totalDerivZBase v.vu) q := rfl
@[simp] theorem prolong2Vec_uzt (q : Jet2Coord nx) :
    (prolong2Vec v q).uzt = totalDerivT (totalDerivZBase v.vu) q := rfl
@[simp] theorem prolong2Vec_utt (q : Jet2Coord nx) :
    (prolong2Vec v q).utt = totalDerivT (totalDerivTBase v.vu) q := rfl
@[simp] theorem prolong1BdyVec_t (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).t = 0 := rfl
@[simp] theorem prolong1BdyVec_x (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).x = v.vx (bdyInc z₀ q).1 := rfl
@[simp] theorem prolong1BdyVec_u (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).u = v.vu (bdyInc z₀ q).1 := rfl
@[simp] theorem prolong1BdyVec_xz (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).xz = totalDerivZBase v.vx (bdyInc z₀ q) := rfl
@[simp] theorem prolong1BdyVec_xt (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).xt = totalDerivTBase v.vx (bdyInc z₀ q) := rfl
@[simp] theorem prolong1BdyVec_uz (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).uz = totalDerivZBase v.vu (bdyInc z₀ q) := rfl
@[simp] theorem prolong1BdyVec_ut (z₀ : ℝ) (q : BdyJetCoord nx) :
    (prolong1BdyVec v z₀ q).ut = totalDerivTBase v.vu (bdyInc z₀ q) := rfl
end VecSimp

section Reg
variable {Edom : Opens (BundleCoord nx)} {v : VerticalVF nx} {m n : ℕ∞ω}
theorem contDiffOn_bundleVec (hvx : ContDiffOn ℝ n v.vx Edom) (hvu : ContDiffOn ℝ n v.vu Edom) :
    ContDiffOn ℝ n v.bundleVec Edom :=
  contDiffOn_const.prodMk (contDiffOn_const.prodMk (hvx.prodMk hvu))
theorem contDiffOn_prolong1Vec (hvx : ContDiffOn ℝ n v.vx Edom) (hvu : ContDiffOn ℝ n v.vu Edom)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (prolong1Vec v) (jet1Space Edom) :=
  ((contDiffOn_bundleVec hvx hvu).of_le (le_self_add.trans hmn) |>.comp
    contDiff_fst.contDiffOn (fun _ h ↦ h)).prodMk
    ((contDiffOn_totalDerivZBase hvx hmn).prodMk ((contDiffOn_totalDerivTBase hvx hmn).prodMk
      ((contDiffOn_totalDerivZBase hvu hmn).prodMk (contDiffOn_totalDerivTBase hvu hmn))))
theorem contDiffOn_prolong2Vec (hvx : ContDiffOn ℝ n v.vx Edom) (hvu : ContDiffOn ℝ n v.vu Edom)
    (hmn : m + 2 ≤ n) : ContDiffOn ℝ m (prolong2Vec v) (jet2Space Edom) := by
  have hm1n : (m + 1) + 1 ≤ n := by simpa only [add_assoc, one_add_one_eq_two] using hmn
  have hm2 : m + 1 ≤ n := (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) m).trans hmn
  exact ((contDiffOn_prolong1Vec hvx hvu hm2).comp contDiff_fst.contDiffOn (fun _ h ↦ h)).prodMk
    ((contDiffOn_totalDerivZ (contDiffOn_totalDerivZBase hvx hm1n) le_rfl).prodMk
      ((contDiffOn_totalDerivT (contDiffOn_totalDerivZBase hvx hm1n) le_rfl).prodMk
        ((contDiffOn_totalDerivT (contDiffOn_totalDerivTBase hvx hm1n) le_rfl).prodMk
          ((contDiffOn_totalDerivZ (contDiffOn_totalDerivZBase hvu hm1n) le_rfl).prodMk
            ((contDiffOn_totalDerivT (contDiffOn_totalDerivZBase hvu hm1n) le_rfl).prodMk
              (contDiffOn_totalDerivT (contDiffOn_totalDerivTBase hvu hm1n) le_rfl))))))
theorem contDiffOn_prolong1BdyVec (z₀ : ℝ) (hvx : ContDiffOn ℝ n v.vx Edom)
    (hvu : ContDiffOn ℝ n v.vu Edom) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (prolong1BdyVec v z₀) (bdySpaceAt Edom z₀) := by
  have h1 : ContDiffOn ℝ m (prolong1Vec v ∘ bdyInc z₀) (bdySpaceAt Edom z₀) :=
    (contDiffOn_prolong1Vec hvx hvu hmn).comp (contDiff_bdyInc z₀).contDiffOn fun _ h ↦ h
  exact (contDiff_bdyProj.comp_contDiffOn h1).congr fun q _ ↦ (bdyProj_prolong1Vec v z₀ q).symm
end Reg

/-- Lift of a vertical vector field `v` to a vector field on the open submanifold `Edom`. -/
def VerticalVF.toBundleVF (v : VerticalVF nx) (Edom : Opens (BundleCoord nx))
    (p : Edom) : TangentSpace 𝓘(ℝ, BundleCoord nx) p := v.bundleVec p.1
/-- First prolongation `j¹(v)` lifted to a vector field on `jet1Space Edom`. -/
def j1VF (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx)
    (q : jet1Space Edom) : TangentSpace 𝓘(ℝ, Jet1Coord nx) q := prolong1Vec v q.1
/-- Second prolongation `j²(v)` lifted to a vector field on `jet2Space Edom`. -/
def j2VF (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx)
    (q : jet2Space Edom) : TangentSpace 𝓘(ℝ, Jet2Coord nx) q := prolong2Vec v q.1
/-- Restricted first prolongation `j¹(v)|_{z = z₀}` lifted to `bdySpaceAt Edom z₀`. -/
def j1BdyVF (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx) (z₀ : ℝ)
    (q : bdySpaceAt Edom z₀) : TangentSpace 𝓘(ℝ, BdyJetCoord nx) q := prolong1BdyVec v z₀ q.1

theorem VerticalVF.toBundleVF_apply (v : VerticalVF nx) (Edom : Opens (BundleCoord nx))
    (p : Edom) : v.toBundleVF Edom p = v.bundleVec p.1 := rfl
theorem j1VF_apply (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx) (q : jet1Space Edom) :
    j1VF Edom v q = prolong1Vec v q.1 := rfl
theorem j2VF_apply (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx) (q : jet2Space Edom) :
    j2VF Edom v q = prolong2Vec v q.1 := rfl
theorem j1BdyVF_apply (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx) (z₀ : ℝ)
    (q : bdySpaceAt Edom z₀) : j1BdyVF Edom v z₀ q = prolong1BdyVec v z₀ q.1 := rfl

private theorem tangentCoordChange_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (x y : U) (v : E) : tangentCoordChange 𝓘(ℝ, E) y x y v = v := by
  rw [tangentCoordChange_def]
  have hcomp : extChartAt 𝓘(ℝ, E) x ∘ (extChartAt 𝓘(ℝ, E) y).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) y y)]
      id := by
    filter_upwards [(isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)] with z hz
    have hri := (extChartAt 𝓘(ℝ, E) y).right_inv hz
    have h1 : ∀ q₁ q₂ : U, (extChartAt 𝓘(ℝ, E) q₁) q₂ = (q₂ : E) := fun q₁ q₂ ↦ by
      change (chartAt E q₁) q₂ = (q₂ : E); rw [Opens.chartAt_eq]; rfl
    rw [Function.comp_apply, h1]; rwa [h1] at hri
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hcomp.fderiv_eq, fderiv_id]; rfl

private theorem cmdiff_opens_vectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (V : (p : U) → TangentSpace 𝓘(ℝ, E) p) {V₀ : E → E} {n : ℕ∞ω}
    (hVV₀ : ∀ p : U, (V p : E) = V₀ p.1) (hV₀ : ContDiffOn ℝ n V₀ U) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n (fun p : U ↦ (⟨p, V p⟩ : TangentBundle 𝓘(ℝ, E) U)) := by
  intro x
  rw [contMDiffAt_section_iff]
  have hev : (fun y : U ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨y, V y⟩).2) =
      fun y : U ↦ V₀ y.1 := by
    funext y
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
    exact (tangentCoordChange_opens x y (V y : E)).trans (hVV₀ y)
  rw [hev]
  exact contMDiffAt_subtype_iff.mpr (hV₀.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt

section CMDiffFields
variable {Edom : Opens (BundleCoord nx)} {v : VerticalVF nx}
/-- Smoothness (`C^∞`) of `v.toBundleVF Edom` when `v.vx` and `v.vu` are `C^∞` on `Edom`. -/
theorem cmdiff_toBundleVF (hvx : ContDiffOn ℝ ∞ v.vx Edom) (hvu : ContDiffOn ℝ ∞ v.vu Edom) :
    ContMDiff 𝓘(ℝ, BundleCoord nx) 𝓘(ℝ, BundleCoord nx).tangent ∞
      (fun p : Edom ↦ (⟨p, v.toBundleVF Edom p⟩ : TangentBundle 𝓘(ℝ, BundleCoord nx) Edom)) :=
  cmdiff_opens_vectorField (v.toBundleVF Edom) (fun _ ↦ rfl) (contDiffOn_bundleVec hvx hvu)
/-- Smoothness (`C^∞`) of `j1VF Edom v` when `v.vx` and `v.vu` are `C^∞` on `Edom`. -/
theorem cmdiff_j1VF (hvx : ContDiffOn ℝ ∞ v.vx Edom) (hvu : ContDiffOn ℝ ∞ v.vu Edom) :
    ContMDiff 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, Jet1Coord nx).tangent ∞
      (fun q : jet1Space Edom ↦ (⟨q, j1VF Edom v q⟩ :
        TangentBundle 𝓘(ℝ, Jet1Coord nx) (jet1Space Edom))) :=
  cmdiff_opens_vectorField (j1VF Edom v) (fun _ ↦ rfl)
    (contDiffOn_prolong1Vec (m := ∞) hvx hvu (by simp))
/-- Smoothness (`C^∞`) of `j2VF Edom v` when `v.vx` and `v.vu` are `C^∞` on `Edom`. -/
theorem cmdiff_j2VF (hvx : ContDiffOn ℝ ∞ v.vx Edom) (hvu : ContDiffOn ℝ ∞ v.vu Edom) :
    ContMDiff 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, Jet2Coord nx).tangent ∞
      (fun q : jet2Space Edom ↦ (⟨q, j2VF Edom v q⟩ :
        TangentBundle 𝓘(ℝ, Jet2Coord nx) (jet2Space Edom))) :=
  cmdiff_opens_vectorField (j2VF Edom v) (fun _ ↦ rfl)
    (contDiffOn_prolong2Vec (m := ∞) hvx hvu (by simp))
/-- Smoothness (`C^∞`) of `j1BdyVF Edom v z₀` when `v.vx` and `v.vu` are `C^∞` on `Edom`. -/
theorem cmdiff_j1BdyVF (z₀ : ℝ) (hvx : ContDiffOn ℝ ∞ v.vx Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu Edom) :
    ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, BdyJetCoord nx).tangent ∞
      (fun q : bdySpaceAt Edom z₀ ↦ (⟨q, j1BdyVF Edom v z₀ q⟩ :
        TangentBundle 𝓘(ℝ, BdyJetCoord nx) (bdySpaceAt Edom z₀))) :=
  cmdiff_opens_vectorField (j1BdyVF Edom v z₀) (fun _ ↦ rfl)
    (contDiffOn_prolong1BdyVec (m := ∞) z₀ hvx hvu (by simp))
end CMDiffFields

private def bdyIncCLM (nx : ℕ) : BdyJetCoord nx →L[ℝ] Jet1Coord nx where
  toFun r := ((0, r.1, r.2.1, r.2.2.1), r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2)
  map_add' _ _ := by simp only [Prod.mk_add_mk, add_zero]; rfl
  map_smul' c r := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_zero, RingHom.id_apply]
  cont := by fun_prop

section Intertwining
variable (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx)

private theorem mfderiv_opens_linear {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Opens E} {V : Opens E'} (f : U → V)
    {A : E → E'} {L : E →L[ℝ] E'}
    (hcoe : ∀ x : U, (f x : E') = A x.1) (hA : ∀ x : E, HasFDerivAt A L x) (q : U)
    (w : TangentSpace 𝓘(ℝ, E) q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f q w = L w := by
  have h := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
    (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')) (U := U) (V := V) (f := f) (A := A) (funext hcoe) w
  rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    mfderiv_eq_fderiv, (hA q.1).fderiv] at h

theorem mfderiv_jet1Proj_j1VF (q : jet1Space Edom) :
    mfderiv 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, BundleCoord nx) (jet1Proj Edom) q (j1VF Edom v q) =
      v.toBundleVF Edom (jet1Proj Edom q) :=
  mfderiv_opens_linear (jet1Proj Edom) (fun _ ↦ rfl) (fun _ ↦ hasFDerivAt_fst) q _
theorem mfderiv_jet2Proj1_j2VF (q : jet2Space Edom) :
    mfderiv 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, Jet1Coord nx) (jet2Proj1 Edom) q (j2VF Edom v q) =
      j1VF Edom v (jet2Proj1 Edom q) :=
  mfderiv_opens_linear (jet2Proj1 Edom) (fun _ ↦ rfl) (fun _ ↦ hasFDerivAt_fst) q _
theorem mfderiv_jet2ProjBase_j2VF (q : jet2Space Edom) :
    mfderiv 𝓘(ℝ, Jet2Coord nx) 𝓘(ℝ, BundleCoord nx) (jet2ProjBase Edom) q (j2VF Edom v q) =
      v.toBundleVF Edom (jet2ProjBase Edom q) :=
  mfderiv_opens_linear (jet2ProjBase Edom) (fun _ ↦ rfl)
    (fun x ↦ hasFDerivAt_fst.comp x hasFDerivAt_fst) q _
theorem mfderiv_bdyToJet1_j1BdyVF (z₀ : ℝ) (q : bdySpaceAt Edom z₀) :
    mfderiv 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, Jet1Coord nx) (bdyToJet1 Edom z₀) q (j1BdyVF Edom v z₀ q) =
      j1VF Edom v (bdyToJet1 Edom z₀ q) := by
  have hdf : ∀ x : BdyJetCoord nx, HasFDerivAt (bdyInc (nx := nx) z₀) (bdyIncCLM nx) x := fun _ ↦ by
    have heq : bdyInc (nx := nx) z₀ = fun r ↦ ((z₀, 0, 0, 0), 0, 0, 0, 0) + bdyIncCLM nx r :=
      funext fun r ↦ by simp only [bdyInc_def, bdyIncCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero, zero_add]; rfl
    rw [heq]; exact (bdyIncCLM nx).hasFDerivAt.const_add _
  exact (mfderiv_opens_linear (bdyToJet1 Edom z₀) (fun _ ↦ rfl) hdf q _).trans rfl
theorem mfderiv_bdyProjBase_j1BdyVF (z₀ : ℝ) (q : bdySpaceAt Edom z₀) :
    mfderiv 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, BundleCoord nx) (bdyProjBase Edom z₀) q
        (j1BdyVF Edom v z₀ q) =
      v.toBundleVF Edom (bdyProjBase Edom z₀ q) := by
  have hcomp : bdyProjBase Edom z₀ = jet1Proj Edom ∘ bdyToJet1 Edom z₀ := rfl
  rw [hcomp, mfderiv_comp_apply q ((mdifferentiable_jet1Proj Edom) _)
    ((mdifferentiable_bdyToJet1 Edom z₀) q), mfderiv_bdyToJet1_j1BdyVF, mfderiv_jet1Proj_j1VF]
  rfl
end Intertwining

section LieDeriv
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Edom : Opens (BundleCoord nx)) (v : VerticalVF nx)

/-- Lie derivative `L_{j²(v)} Φ` of a map `Φ : jet2Space Edom → F` along `j²(v)`. -/
def lieDerivJ2 (Φ : jet2Space Edom → F) (q : jet2Space Edom) : F :=
  mvfderiv 𝓘(ℝ, Jet2Coord nx) Φ q (j2VF Edom v q)
/-- Lie derivative `L_{j¹(v)} Φ` of a map `Φ : jet1Space Edom → F` along `j¹(v)`. -/
def lieDerivJ1 (Φ : jet1Space Edom → F) (q : jet1Space Edom) : F :=
  mvfderiv 𝓘(ℝ, Jet1Coord nx) Φ q (j1VF Edom v q)
/-- Lie derivative `L_{j¹(v)|_{z = z₀}} Φ` of a map `Φ : bdySpaceAt Edom z₀ → F`. -/
def lieDerivBdy (z₀ : ℝ) (Φ : bdySpaceAt Edom z₀ → F) (q : bdySpaceAt Edom z₀) : F :=
  mvfderiv 𝓘(ℝ, BdyJetCoord nx) Φ q (j1BdyVF Edom v z₀ q)

theorem lieDerivJ2_def (Φ : jet2Space Edom → F) (q : jet2Space Edom) :
    lieDerivJ2 Edom v Φ q = mvfderiv 𝓘(ℝ, Jet2Coord nx) Φ q (j2VF Edom v q) := rfl
theorem lieDerivJ1_def (Φ : jet1Space Edom → F) (q : jet1Space Edom) :
    lieDerivJ1 Edom v Φ q = mvfderiv 𝓘(ℝ, Jet1Coord nx) Φ q (j1VF Edom v q) := rfl
theorem lieDerivBdy_def (z₀ : ℝ) (Φ : bdySpaceAt Edom z₀ → F) (q : bdySpaceAt Edom z₀) :
    lieDerivBdy Edom v z₀ Φ q = mvfderiv 𝓘(ℝ, BdyJetCoord nx) Φ q (j1BdyVF Edom v z₀ q) := rfl

private theorem lieDeriv_opens_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {Ψ : E → F} {q : U} (w : TangentSpace 𝓘(ℝ, E) q)
    (hΨ : DifferentiableAt ℝ Ψ q.1) :
    mvfderiv 𝓘(ℝ, E) (fun r : U ↦ Ψ r.1) q w = fderiv ℝ Ψ q.1 w := by
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt hΨ
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) w
  rwa [TauCeti.Manifold.mvfderiv_subtype_val_apply] at h

variable {Edom v}
theorem lieDerivJ2_eq_fderiv {Ψ : Jet2Coord nx → F} {q : jet2Space Edom}
    (hΨ : DifferentiableAt ℝ Ψ q.1) :
    lieDerivJ2 Edom v (fun r ↦ Ψ r.1) q = fderiv ℝ Ψ q.1 (prolong2Vec v q.1) :=
  lieDeriv_opens_eq_fderiv (j2VF Edom v q) hΨ
theorem lieDerivJ1_eq_fderiv {Ψ : Jet1Coord nx → F} {q : jet1Space Edom}
    (hΨ : DifferentiableAt ℝ Ψ q.1) :
    lieDerivJ1 Edom v (fun r ↦ Ψ r.1) q = fderiv ℝ Ψ q.1 (prolong1Vec v q.1) :=
  lieDeriv_opens_eq_fderiv (j1VF Edom v q) hΨ
theorem lieDerivBdy_eq_fderiv {z₀ : ℝ} {Ψ : BdyJetCoord nx → F} {q : bdySpaceAt Edom z₀}
    (hΨ : DifferentiableAt ℝ Ψ q.1) :
    lieDerivBdy Edom v z₀ (fun r ↦ Ψ r.1) q = fderiv ℝ Ψ q.1 (prolong1BdyVec v z₀ q.1) :=
  lieDeriv_opens_eq_fderiv (j1BdyVF Edom v z₀ q) hΨ
theorem lieDerivBdy_comp_bdyToJet1 {z₀ : ℝ} {Φ : jet1Space Edom → F} {q : bdySpaceAt Edom z₀}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, F) Φ (bdyToJet1 Edom z₀ q)) :
    lieDerivBdy Edom v z₀ (Φ ∘ bdyToJet1 Edom z₀) q =
      lieDerivJ1 Edom v Φ (bdyToJet1 Edom z₀ q) := by
  rw [lieDerivBdy_def, lieDerivJ1_def,
    mvfderiv_comp_apply q hΦ ((mdifferentiable_bdyToJet1 Edom z₀) q), mfderiv_bdyToJet1_j1BdyVF]
end LieDeriv

end VerticalVectorFields

end Papers.arxiv_1804_01717

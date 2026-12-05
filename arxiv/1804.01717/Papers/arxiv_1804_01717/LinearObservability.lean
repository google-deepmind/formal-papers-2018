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

public import Papers.arxiv_1804_01717.LinearSystems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Linear Lie-Derivative Degeneration and Non-Observable Subspace

Degeneration of the Lie-derivative conditions of Theorem 2 for linear
time-invariant PDE systems, distributed-output embedding, the non-observable subspace, and the
necessity/sufficiency equivalence for linear non-observability, under standard Lean axioms.

## Main declarations

- Lie-derivative degeneration: `linearVerticalVF`,
  `LinearPDESystem.lieDerivJ2_linearVerticalVF_pdeMap`,
  `LinearPDESystem.lieDerivJ2_pdeVariety_iff_jet2Space`,
  `LinearPDESystem.toNonlinearDistributedOutputPDESystem`,
  `LinearPDESystem.lieDerivJ1_linearVerticalVF_distributedOutputMap`,
  `LinearPDESystem.isHomogeneousPDESolution_and_linearOutput_eq_zero_iff_lieDeriv`,
  `LinearPDESystem.globalHomogeneous_iff_lieDeriv`.
- Non-observable subspace & equivalence: `LinearPDESystem.nonObservableSet`,
  `LinearPDESystem.nonObservableSubspace`,
  `LinearPDESystem.flowSection_initial_diff_mem_nonObservableSubspace`,
  `LinearPDESystem.not_observableOn_iff_exists_nonObservableSubspace`,
  `LinearPDESystem.not_observableOn_of_linearVerticalVF`,
  `LinearPDESystem.not_observableOn_of_linearVerticalVF_theorem2`,
  `LinearPDESystem.not_observableOn_iff_exists_linearSymmetryGroup`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section V (linear infinitesimal
  generators, non-observable
  subspace equivalence, and distributed-output remarks, lines 1323–1477; `arXiv:1804.01717v1`).

-/

public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

section SharedPrivateHelpers

private def projZTCLM (nx : ℕ) : BundleCoord nx →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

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

private def linearBdyCLM {nx m : ℕ} (M Mz : Matrix (Fin m) (Fin nx) ℝ) :
    BdyJetCoord nx →L[ℝ] (Fin m → ℝ) where
  toFun r := M *ᵥ r.x + Mz *ᵥ r.xz
  map_add' r₁ r₂ := by
    change M *ᵥ (r₁.x + r₂.x) + Mz *ᵥ (r₁.xz + r₂.xz) = _; simp [Matrix.mulVec_add]; abel
  map_smul' c r := by
    change M *ᵥ (c • r.x) + Mz *ᵥ (c • r.xz) = _; simp [Matrix.mulVec_smul, smul_add]
  cont := ((contDiff_const_mulVec M BdyJetCoord.contDiff_x).add
    (contDiff_const_mulVec Mz BdyJetCoord.contDiff_xz)).continuous

private lemma bdyMapA_eq_clm {nx nA nB : ℕ} (lsys : LinearPDESystem nx nA nB) :
    (lsys.toNonlinearOutputPDESystem.bdyMapA : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 0 →
      _) = fun r ↦ linearBdyCLM lsys.G lsys.Gz r.1 :=
  funext fun _ ↦ by rw [NonlinearPDESystem.bdyMapA_def, lsys.toNonlinearOutputPDESystem_g]; rfl

private lemma bdyMapB_eq_clm {nx nA nB : ℕ} (lsys : LinearPDESystem nx nA nB) :
    (lsys.toNonlinearOutputPDESystem.bdyMapB : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 1 →
      _) = fun r ↦ linearBdyCLM lsys.H lsys.Hz r.1 :=
  funext fun _ ↦ by rw [NonlinearPDESystem.bdyMapB_def, lsys.toNonlinearOutputPDESystem_h]; rfl

private lemma isPDESolution_contDiffOn {nx nA nB : ℕ} {sys : NonlinearOutputPDESystem nx nA nB}
    {T : Set ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : sys.IsPDESolution T γ) :
    ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) := (NonlinearPDESystem.isPDEOnlySolution_def _ T γ
      ▸ (NonlinearPDESystem.isPDESolution_def _ T γ ▸ hγ).1).1

private lemma sub_zero_eqOn_linear_comb {nx : ℕ} {S : Set (ℝ × ℝ)}
    {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hu : ∀ p ∈ S, (γ₁ p).2 = (γ₂ p).2) :
    Set.EqOn ((1 : ℝ) • γ₂ + (-1 : ℝ) • γ₁) (fun p ↦ ((γ₂ p).1 - (γ₁ p).1, (0 : ℝ))) S :=
  fun p hp ↦ by ext <;> simp [sub_eq_add_neg, hu p hp]

end SharedPrivateHelpers

/-! ### 1. Degeneration of Lie-derivative conditions for linear systems -/

section LieDerivDegeneration

variable {nx nA nB : ℕ}

/-- Linear vertical vector field `v = w^α(z, t) ∂_{x^α}` (Section V): `v_u = 0` and `v_x`
depends only on `(z, t)`. -/
def linearVerticalVF (w : ℝ × ℝ → (Fin nx → ℝ)) : VerticalVF nx where
  vx := fun p ↦ w (p.z, p.t); vu := fun _ ↦ 0
theorem linearVerticalVF_def (w : ℝ × ℝ → (Fin nx → ℝ)) :
    linearVerticalVF w = ⟨fun p ↦ w (p.z, p.t), fun _ ↦ 0⟩ := by rfl
@[simp] theorem linearVerticalVF_vx (w : ℝ × ℝ → (Fin nx → ℝ)) (p : BundleCoord nx) :
    (linearVerticalVF w).vx p = w (p.z, p.t) := by rfl
@[simp] theorem linearVerticalVF_vu (w : ℝ × ℝ → (Fin nx → ℝ)) (p : BundleCoord nx) :
    (linearVerticalVF w).vu p = 0 := by rfl

theorem contDiffOn_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (linearVerticalVF w).vx (⊤ : Opens (BundleCoord nx)) ∧
    ContDiffOn ℝ ∞ (linearVerticalVF w).vu (⊤ : Opens (BundleCoord nx)) :=
  ⟨baseLiftOpen_top (nx := nx) ▸ contDiffOn_comp_projZT hw.contDiffOn, contDiffOn_const⟩
theorem mem_flowDomain_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w)
    (ε : ℝ) (p : (⊤ : Opens (BundleCoord nx))) :
    (ε, p) ∈ TauCeti.flowDomain ((linearVerticalVF w).toBundleVF ⊤) :=
  (bundleFlow_baseDep_eq baseLiftOpen_top.symm (linearVerticalVF w) rfl rfl hw.contDiffOn
    (contDiffOn_const (c := (0 : ℝ)))).1 ε p
theorem mem_flowDomain_linearVerticalVF_on {Edom : Opens (BundleCoord nx)} (hE : Edom = ⊤)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) (ε : ℝ) (p : Edom) :
    (ε, p) ∈ TauCeti.flowDomain ((linearVerticalVF w).toBundleVF Edom) :=
  (bundleFlow_baseDep_eq (hE.trans baseLiftOpen_top.symm) (linearVerticalVF w) rfl rfl
    hw.contDiffOn (contDiffOn_const (c := (0 : ℝ)))).1 ε p
theorem bundleFlow_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w)
    (ε : ℝ) (p : (⊤ : Opens (BundleCoord nx))) :
    (bundleFlow (⊤ : Opens (BundleCoord nx)) (linearVerticalVF w) ε p : BundleCoord nx) =
      (p.1.z, p.1.t, p.1.x + ε • w (p.1.z, p.1.t), p.1.u) := by
  simpa only [mul_zero, add_zero] using (bundleFlow_baseDep_eq baseLiftOpen_top.symm
    (linearVerticalVF w) rfl rfl hw.contDiffOn (contDiffOn_const (c := (0 : ℝ)))).2 ε p
theorem flowSection_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w)
    (ε : ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (p : ℝ × ℝ) :
    flowSection (⊤ : Opens (BundleCoord nx)) (linearVerticalVF w) ε γ p =
      ((γ p).1 + ε • w p, (γ p).2) := by
  rw [flowSection_apply_mem (⊤ : Opens (BundleCoord nx)) (linearVerticalVF w) trivial,
    bundleFlow_linearVerticalVF hw ε ⟨bundleSection γ p, trivial⟩]; rfl
theorem linearVerticalVF_du_at_zero (w : ℝ × ℝ → (Fin nx → ℝ)) (p : BundleCoord nx) :
    deriv (fun u' : ℝ ↦ (linearVerticalVF w).vx (p.z, 0, p.x, u')) p.u = 0 :=
  deriv_const p.u (w (p.z, 0))

theorem totalDerivZBase_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)} {q : Jet1Coord nx}
    (hw : DifferentiableAt ℝ w (q.1.z, q.1.t)) :
    totalDerivZBase (linearVerticalVF w).vx q = fderiv ℝ w (q.1.z, q.1.t) (1, 0) := by
  rw [totalDerivZBase_def, show (linearVerticalVF w).vx = w ∘ projZTCLM nx from rfl,
    (hw.hasFDerivAt.comp q.1 (projZTCLM nx).hasFDerivAt).fderiv]; rfl
theorem totalDerivTBase_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)} {q : Jet1Coord nx}
    (hw : DifferentiableAt ℝ w (q.1.z, q.1.t)) :
    totalDerivTBase (linearVerticalVF w).vx q = fderiv ℝ w (q.1.z, q.1.t) (0, 1) := by
  rw [totalDerivTBase_def, show (linearVerticalVF w).vx = w ∘ projZTCLM nx from rfl,
    (hw.hasFDerivAt.comp q.1 (projZTCLM nx).hasFDerivAt).fderiv]; rfl
theorem totalDerivZ_totalDerivZBase_linearVerticalVF {w : ℝ × ℝ → (Fin nx → ℝ)}
    {q : Jet2Coord nx} (hw : ContDiffAt ℝ 2 w (q.1.1.z, q.1.1.t)) :
    totalDerivZ (totalDerivZBase (linearVerticalVF w).vx) q =
      fderiv ℝ (fun y ↦ fderiv ℝ w y (1, 0)) (q.1.1.z, q.1.1.t) (1, 0) := by
  rw [totalDerivZ_def]
  let L₁ : Jet1Coord nx →L[ℝ] ℝ × ℝ := (projZTCLM nx).comp (ContinuousLinearMap.fst ℝ _ _)
  have hev : totalDerivZBase (linearVerticalVF w).vx =ᶠ[𝓝 q.1]
      (fun y : ℝ × ℝ ↦ fderiv ℝ w y (1, 0)) ∘ L₁ := by
    filter_upwards [L₁.continuous.continuousAt.eventually (hw.eventually (by norm_num))]
      with r hr; exact totalDerivZBase_linearVerticalVF (hr.differentiableAt two_ne_zero)
  rw [hev.fderiv_eq, ((((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const (1, 0))).hasFDerivAt.comp q.1
    L₁.hasFDerivAt).fderiv]; rfl
theorem totalDerivZBase_linearVerticalVF_j1Section {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ)
    {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ T) (hw : DifferentiableAt ℝ w p) :
    totalDerivZBase (linearVerticalVF w).vx (j1Section γ (closedSpatialDom ×ˢ T) p) =
      partialZ w (closedSpatialDom ×ˢ T) p := (totalDerivZBase_linearVerticalVF hw).trans
  (partialZ_eq_fderiv hw (uniqueDiffOn_closedSpatial_prod hT p hp)).symm
theorem totalDerivTBase_linearVerticalVF_j1Section {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ)
    {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ T) (hw : DifferentiableAt ℝ w p) :
    totalDerivTBase (linearVerticalVF w).vx (j1Section γ (closedSpatialDom ×ˢ T) p) =
      partialT w (closedSpatialDom ×ˢ T) p := (totalDerivTBase_linearVerticalVF hw).trans
  (partialT_eq_fderiv hw (uniqueDiffOn_closedSpatial_prod hT p hp)).symm

private lemma partial_eq_fderiv_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hw : ∀ r ∈ S, ContDiffAt ℝ 2 w r) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialT w S p = fderiv ℝ w p (0, 1) ∧ partialZ w S p = fderiv ℝ w p (1, 0) ∧
    partialZ (partialZ w S) S p = fderiv ℝ (fun y ↦ fderiv ℝ w y (1, 0)) p (1, 0) :=
  ⟨partialT_eq_fderiv ((hw p hp).differentiableAt two_ne_zero) (hS p hp),
   partialZ_eq_fderiv ((hw p hp).differentiableAt two_ne_zero) (hS p hp),
   (partialZ_eqOn_congr (fun r hr ↦ partialZ_eq_fderiv
      ((hw r hr).differentiableAt two_ne_zero) (hS r hr)) hp).trans
    (partialZ_eq_fderiv (((hw p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero |>.clm_apply (differentiableAt_const (1, 0))) (hS p hp))⟩

theorem totalDerivZ_totalDerivZBase_linearVerticalVF_j2Section {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) {w : ℝ × ℝ → (Fin nx → ℝ)} (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ)
    {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ T)
    (hw : ∀ r ∈ closedSpatialDom ×ˢ T, ContDiffAt ℝ 2 w r) :
    totalDerivZ (totalDerivZBase (linearVerticalVF w).vx)
        (j2Section γ (closedSpatialDom ×ˢ T) p) =
      partialZ (partialZ w (closedSpatialDom ×ˢ T)) (closedSpatialDom ×ˢ T) p :=
  (totalDerivZ_totalDerivZBase_linearVerticalVF (hw p hp)).trans
    (partial_eq_fderiv_on (uniqueDiffOn_closedSpatial_prod hT) hw hp).2.2.symm

private lemma fderiv_apply_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F} {q ξ : E} (v₀ : F)
    (hΨ : DifferentiableAt ℝ Ψ q) (hline : ∀ s : ℝ, Ψ (q + s • ξ) = Ψ q + s • v₀) :
    fderiv ℝ Ψ q ξ = v₀ :=
  ((by simpa using hΨ.hasFDerivAt : HasFDerivAt Ψ (fderiv ℝ Ψ q)
      (q + (0 : ℝ) • ξ)).comp_hasDerivAt 0 ((((hasDerivAt_id 0).smul_const ξ).const_add
    q).congr_deriv (one_smul _ _))).unique (((((hasDerivAt_id 0).smul_const v₀).const_add
    (Ψ q)).congr_deriv (one_smul _ _)).congr_of_eventuallyEq (Eventually.of_forall hline))

/-- Degeneration of `L_{j²(v)} Φ_PDE` (Section V) along
`v = w^α(z, t) ∂_{x^α}`. -/
theorem LinearPDESystem.lieDerivJ2_linearVerticalVF_pdeMap
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth) {w : ℝ × ℝ → (Fin nx → ℝ)}
    {q : jet2Space lsys.toNonlinearOutputPDESystem.Edom}
    (hw : ContDiffAt ℝ 2 w (q.1.1.1.z, q.1.1.1.t)) :
    lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
        lsys.toNonlinearOutputPDESystem.pdeMap q = (fderiv ℝ w (q.1.1.1.z, q.1.1.1.t) (0, 1) -
        (lsys.A q.1.1.1.z *ᵥ w (q.1.1.1.z, q.1.1.1.t) +
         lsys.Az q.1.1.1.z *ᵥ fderiv ℝ w (q.1.1.1.z, q.1.1.1.t) (1, 0) + lsys.Azz q.1.1.1.z *ᵥ
           fderiv ℝ (fun y ↦ fderiv ℝ w y (1, 0)) (q.1.1.1.z, q.1.1.1.t) (1, 0)), 0, 0, 0) := by
  let z := q.1.1.1.z; let t := q.1.1.1.t
  let Ψ : Jet2Coord nx → (Fin nx → ℝ) × ℝ × ℝ × ℝ := fun r ↦
    (r.1.xt - (lsys.A r.1.1.z *ᵥ r.1.1.x + lsys.Az r.1.1.z *ᵥ r.1.xz +
      lsys.Azz r.1.1.z *ᵥ r.xzz + r.1.1.u • lsys.B r.1.1.z), r.1.uz, r.uzz, r.uzt)
  rcases lsys.isSmooth_iff_entrywise.mp hs with ⟨hA, hAz, hAzz, hB⟩
  have hrz : ContDiff ℝ ∞ (fun r : Jet2Coord nx ↦ r.1.1.z) :=
    BundleCoord.contDiff_z.comp Jet2Coord.contDiff_base
  have hΨ_diff : DifferentiableAt ℝ Ψ q.1 := (((Jet1Coord.contDiff_xt.comp
    Jet2Coord.contDiff_jet1).sub ((((contDiff_mulVec_apply (fun i j ↦ (hA i j).comp hrz)
    (BundleCoord.contDiff_x.comp Jet2Coord.contDiff_base)).add (contDiff_mulVec_apply
    (fun i j ↦ (hAz i j).comp hrz) (Jet1Coord.contDiff_xz.comp Jet2Coord.contDiff_jet1))).add
    (contDiff_mulVec_apply (fun i j ↦ (hAzz i j).comp hrz) Jet2Coord.contDiff_xzz)).add
    ((BundleCoord.contDiff_u.comp Jet2Coord.contDiff_base).smul (hB.comp hrz)))).prodMk
    ((Jet1Coord.contDiff_uz.comp Jet2Coord.contDiff_jet1).prodMk
    (Jet2Coord.contDiff_uzz.prodMk Jet2Coord.contDiff_uzt))).differentiable (by simp) q.1
  rw [show (lsys.toNonlinearOutputPDESystem.pdeMap : jet2Space _ → _) = fun r ↦ Ψ r.1 from
    funext fun _ ↦ by rw [NonlinearPDESystem.pdeMap_def, lsys.toNonlinearOutputPDESystem_f],
    lieDerivJ2_eq_fderiv hΨ_diff]
  let ξ := prolong2Vec (linearVerticalVF w) q.1
  have hdb0 : totalDerivZBase (fun _ : BundleCoord nx ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) :=
    funext (totalDerivZBase_const (0 : ℝ))
  let dw := hw.differentiableAt two_ne_zero
  have hξ_x : ξ.1.1.x = w (z, t) := rfl
  have hξ_xz : ξ.1.xz = fderiv ℝ w (z, t) (1, 0) := totalDerivZBase_linearVerticalVF dw
  have hξ_xt : ξ.1.xt = fderiv ℝ w (z, t) (0, 1) := totalDerivTBase_linearVerticalVF dw
  have hξ_xzz : ξ.xzz = _ := totalDerivZ_totalDerivZBase_linearVerticalVF hw
  have hξ_uz : ξ.1.uz = 0 := totalDerivZBase_const (0 : ℝ) q.1.1
  have hξ_uzz : ξ.uzz = 0 := by
    change totalDerivZ (totalDerivZBase (fun _ : BundleCoord nx ↦ (0 : ℝ))) q.1 = 0
    rw [hdb0]; exact totalDerivZ_const (0 : ℝ) q.1
  have hξ_uzt : ξ.uzt = 0 := by
    change totalDerivT (totalDerivZBase (fun _ : BundleCoord nx ↦ (0 : ℝ))) q.1 = 0
    rw [hdb0]; exact totalDerivT_const (0 : ℝ) q.1
  rw [← hξ_xt, ← hξ_xz, ← hξ_xzz]
  refine fderiv_apply_of_line _ hΨ_diff fun s ↦ Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have hz' : (q.1 + s • ξ).1.1.z = z := by change q.1.1.1.z + s * 0 = z; simp [z]
    have hu' : (q.1 + s • ξ).1.1.u = q.1.1.1.u := by change q.1.1.1.u + s * 0 = _; simp
    change (q.1.1.xt + s • ξ.1.xt) - (lsys.A (q.1 + s • ξ).1.1.z *ᵥ (q.1.1.1.x + s • ξ.1.1.x) +
      lsys.Az (q.1 + s • ξ).1.1.z *ᵥ (q.1.1.xz + s • ξ.1.xz) + lsys.Azz (q.1 + s • ξ).1.1.z *ᵥ
      (q.1.xzz + s • ξ.xzz) + (q.1 + s • ξ).1.1.u • lsys.B (q.1 + s • ξ).1.1.z) =
      (Ψ q.1).1 + s • _
    rw [hz', hu', hξ_x]; simp only [Ψ, z, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_smul,
      smul_add, smul_neg]; abel
  · change q.1.1.uz + s * ξ.1.uz = _; rw [hξ_uz]; dsimp only [Ψ]; simp
  · change q.1.uzz + s * ξ.uzz = _; rw [hξ_uzz]; dsimp only [Ψ]; simp
  · change q.1.uzt + s * ξ.uzt = _; rw [hξ_uzt]; dsimp only [Ψ]; simp

private lemma lieDerivBdy_linearBdyCLM {Edom : Opens (BundleCoord nx)} {m : ℕ} (z₁ : ℝ)
    (M Mz : Matrix (Fin m) (Fin nx) ℝ) (Φ : bdySpaceAt Edom z₁ → (Fin m → ℝ))
    (hΦ : Φ = fun r ↦ linearBdyCLM M Mz r.1) {w : ℝ × ℝ → (Fin nx → ℝ)}
    {q : bdySpaceAt Edom z₁} (hw : DifferentiableAt ℝ w (z₁, q.1.t)) :
    lieDerivBdy Edom (linearVerticalVF w) z₁ Φ q =
      M *ᵥ w (z₁, q.1.t) + Mz *ᵥ fderiv ℝ w (z₁, q.1.t) (1, 0) := by
  let L := linearBdyCLM M Mz
  rw [hΦ, lieDerivBdy_eq_fderiv (L.differentiableAt (x := q.1)), L.hasFDerivAt.fderiv]
  change M *ᵥ ((linearVerticalVF w).vx (bdyInc z₁ q.1).1) +
    Mz *ᵥ totalDerivZBase (linearVerticalVF w).vx (bdyInc z₁ q.1) = _
  rw [linearVerticalVF_vx, totalDerivZBase_linearVerticalVF hw]; rfl

theorem LinearPDESystem.lieDerivBdy_linearVerticalVF_bdyMapA (lsys : LinearPDESystem nx nA nB)
    {w : ℝ × ℝ → (Fin nx → ℝ)} {q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 0}
    (hw : DifferentiableAt ℝ w (0, q.1.t)) :
    lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
        lsys.toNonlinearOutputPDESystem.bdyMapA q =
      lsys.G *ᵥ w (0, q.1.t) + lsys.Gz *ᵥ fderiv ℝ w (0, q.1.t) (1, 0) :=
  lieDerivBdy_linearBdyCLM 0 lsys.G lsys.Gz _ (bdyMapA_eq_clm lsys) hw
theorem LinearPDESystem.lieDerivBdy_linearVerticalVF_bdyMapB (lsys : LinearPDESystem nx nA nB)
    {w : ℝ × ℝ → (Fin nx → ℝ)} {q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 1}
    (hw : DifferentiableAt ℝ w (1, q.1.t)) :
    lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
        lsys.toNonlinearOutputPDESystem.bdyMapB q =
      lsys.H *ᵥ w (1, q.1.t) + lsys.Hz *ᵥ fderiv ℝ w (1, q.1.t) (1, 0) :=
  lieDerivBdy_linearBdyCLM 1 lsys.H lsys.Hz _ (bdyMapB_eq_clm lsys) hw

theorem LinearPDESystem.lieDerivBdy_linearVerticalVF_outputMap (lsys : LinearPDESystem nx nA nB)
    {w : ℝ × ℝ → (Fin nx → ℝ)}
    {q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom lsys.toNonlinearOutputPDESystem.z₀}
    (hw : DifferentiableAt ℝ w (lsys.z₀, q.1.t)) :
    lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
        lsys.toNonlinearOutputPDESystem.z₀ lsys.toNonlinearOutputPDESystem.outputMap q =
      dotProduct lsys.C (w (lsys.z₀, q.1.t)) +
        dotProduct lsys.Cz (fderiv ℝ w (lsys.z₀, q.1.t) (1, 0)) := by
  have hL : DifferentiableAt ℝ (fun r : BdyJetCoord nx ↦
      dotProduct lsys.C r.x + dotProduct lsys.Cz r.xz) q.1 :=
    ((contDiff_const_dotProduct lsys.C BdyJetCoord.contDiff_x).add
      (contDiff_const_dotProduct lsys.Cz BdyJetCoord.contDiff_xz)).differentiable (by simp) q.1
  rw [show (lsys.toNonlinearOutputPDESystem.outputMap : bdySpaceAt _ _ → ℝ) =
      fun r ↦ dotProduct lsys.C r.1.x + dotProduct lsys.Cz r.1.xz from funext fun _ ↦ by
        rw [NonlinearOutputPDESystem.outputMap_def, lsys.toNonlinearOutputPDESystem_c],
    lieDerivBdy_eq_fderiv hL]; refine fderiv_apply_of_line _ hL fun s ↦ ?_
  change dotProduct lsys.C (q.1.x + s • (linearVerticalVF w).vx (bdyInc _ q.1).1) +
    dotProduct lsys.Cz (q.1.xz + s • totalDerivZBase (linearVerticalVF w).vx (bdyInc _ q.1)) = _
  have hp : ((bdyInc lsys.toNonlinearOutputPDESystem.z₀ q.1).1.z,
      (bdyInc lsys.toNonlinearOutputPDESystem.z₀ q.1).1.t) = (lsys.z₀, q.1.t) :=
    Prod.ext lsys.toNonlinearOutputPDESystem_z₀ rfl
  rw [linearVerticalVF_vx, totalDerivZBase_linearVerticalVF (hp ▸ hw), hp, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp [smul_eq_mul]; ring

/-- Embed a linear PDE system with spatially varying distributed output `y(t)(z) = C(z) x(z, t) +
C_z(z) ∂_z x(z, t)` (Section V) as a
`NonlinearDistributedOutputPDESystem`. -/
def LinearPDESystem.toNonlinearDistributedOutputPDESystem (lsys : LinearPDESystem nx nA nB)
    (C_dist Cz_dist : ℝ → (Fin nx → ℝ)) : NonlinearDistributedOutputPDESystem nx nA nB where
  toNonlinearPDESystem := lsys.toNonlinearOutputPDESystem.toNonlinearPDESystem
  c := fun ⟨z, _, x, xz⟩ ↦ dotProduct (C_dist z) x + dotProduct (Cz_dist z) xz
theorem LinearPDESystem.toNonlinearDistributedOutputPDESystem_def
    (lsys : LinearPDESystem nx nA nB) (C_dist Cz_dist : ℝ → (Fin nx → ℝ)) :
    lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist =
      { toNonlinearPDESystem := lsys.toNonlinearOutputPDESystem.toNonlinearPDESystem
        c := fun ⟨z, _, x, xz⟩ ↦ dotProduct (C_dist z) x + dotProduct (Cz_dist z) xz } := by rfl
@[simp] theorem LinearPDESystem.toNonlinearDistributedOutputPDESystem_Edom
    (lsys : LinearPDESystem nx nA nB) (C_dist Cz_dist : ℝ → (Fin nx → ℝ)) :
    (lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist).Edom = ⊤ :=
  lsys.toNonlinearOutputPDESystem_Edom
theorem LinearPDESystem.toNonlinearDistributedOutputPDESystem_c (lsys : LinearPDESystem nx nA nB)
    (C_dist Cz_dist : ℝ → (Fin nx → ℝ)) (w : ℝ × ℝ × (Fin nx → ℝ) × (Fin nx → ℝ)) :
    (lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist).c w =
      dotProduct (C_dist w.1) w.2.2.1 + dotProduct (Cz_dist w.1) w.2.2.2 := by
  rcases w with ⟨_, _, _, _⟩; rfl

theorem LinearPDESystem.lieDerivJ1_linearVerticalVF_distributedOutputMap
    (lsys : LinearPDESystem nx nA nB) {C_dist Cz_dist : ℝ → (Fin nx → ℝ)}
    {w : ℝ × ℝ → (Fin nx → ℝ)}
    {q : jet1Space (lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist).Edom}
    (hCd : ContDiff ℝ ∞ C_dist) (hCzd : ContDiff ℝ ∞ Cz_dist)
    (hw : DifferentiableAt ℝ w (q.1.1.z, q.1.1.t)) :
    lieDerivJ1 (lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist).Edom
        (linearVerticalVF w)
        (lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist).outputMap q =
      dotProduct (C_dist q.1.1.z) (w (q.1.1.z, q.1.1.t)) +
        dotProduct (Cz_dist q.1.1.z) (fderiv ℝ w (q.1.1.z, q.1.1.t) (1, 0)) := by
  let Ψ : Jet1Coord nx → ℝ := fun r ↦
    dotProduct (C_dist r.base.z) r.base.x + dotProduct (Cz_dist r.base.z) r.xz
  have hrz : ContDiff ℝ ∞ (fun r : Jet1Coord nx ↦ r.base.z) :=
    BundleCoord.contDiff_z.comp Jet1Coord.contDiff_base
  have hΨ_diff : DifferentiableAt ℝ Ψ q.1 := ((ContDiff.sum fun i _ ↦ ((contDiff_pi.mp hCd
    i).comp hrz).mul (contDiff_pi.mp (BundleCoord.contDiff_x.comp Jet1Coord.contDiff_base)
    i)).add (ContDiff.sum fun i _ ↦ ((contDiff_pi.mp hCzd i).comp hrz).mul (contDiff_pi.mp
      Jet1Coord.contDiff_xz i))).differentiable (by simp) q.1
  rw [show ((lsys.toNonlinearDistributedOutputPDESystem C_dist Cz_dist).outputMap :
      jet1Space _ → ℝ) = fun r ↦ Ψ r.1 from funext fun _ ↦ by
        rw [NonlinearDistributedOutputPDESystem.outputMap_def,
          lsys.toNonlinearDistributedOutputPDESystem_c], lieDerivJ1_eq_fderiv hΨ_diff]
  refine fderiv_apply_of_line _ hΨ_diff fun s ↦ ?_
  let ξ := prolong1Vec (linearVerticalVF w) q.1
  have hz' : (q.1 + s • ξ).base.z = q.1.1.z := by change q.1.1.z + s * 0 = _; simp
  have hxz' : (q.1 + s • ξ).xz = q.1.xz + s • fderiv ℝ w (q.1.1.z, q.1.1.t) (1, 0) := by
    change q.1.xz + s • ξ.xz = _; rw [prolong1Vec_xz, totalDerivZBase_linearVerticalVF hw]
  change dotProduct (C_dist (q.1 + s • ξ).base.z) (q.1.1.x + s • w (q.1.1.z, q.1.1.t)) +
    dotProduct (Cz_dist (q.1 + s • ξ).base.z) (q.1 + s • ξ).xz = Ψ q.1 + s • _
  rw [hz', hxz', dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp [Ψ, Jet1Coord.base_def, smul_eq_mul]; ring

private lemma lieDerivJ2_pdeVariety_iff_fderiv (lsys : LinearPDESystem nx nA nB)
    (hs : lsys.IsSmooth) {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) (P : ℝ × ℝ → Prop) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety, P (q.1.1.1.z, q.1.1.1.t) →
        lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.pdeMap q = 0) ↔
      (∀ p : ℝ × ℝ, P p → fderiv ℝ w p (0, 1) = lsys.A p.1 *ᵥ w p +
        lsys.Az p.1 *ᵥ fderiv ℝ w p (1, 0) +
        lsys.Azz p.1 *ᵥ fderiv ℝ (fun y ↦ fderiv ℝ w y (1, 0)) p (1, 0)) := ⟨fun h p hp ↦ by
    have hq := h ⟨((((p.1, p.2, 0, 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0) : Jet2Coord nx),
        lsys.toNonlinearOutputPDESystem_Edom.symm ▸ trivial⟩ (by
      rw [NonlinearPDESystem.mem_pdeVariety_iff, NonlinearPDESystem.pdeMap_def,
        lsys.toNonlinearOutputPDESystem_f]
      change ((0 : Fin nx → ℝ) - (lsys.A p.1 *ᵥ 0 + lsys.Az p.1 *ᵥ 0 + lsys.Azz p.1 *ᵥ 0 +
        (0 : ℝ) • lsys.B p.1), 0, 0, 0) = 0; simp) hp
    rw [lsys.lieDerivJ2_linearVerticalVF_pdeMap hs ((hw.of_le (by simp)).contDiffAt)] at hq
    exact sub_eq_zero.mp (congrArg Prod.fst hq),
  fun h q _ hq ↦ by
    rw [lsys.lieDerivJ2_linearVerticalVF_pdeMap hs ((hw.of_le (by simp)).contDiffAt),
      sub_eq_zero.mpr (h _ hq)]; rfl⟩
private lemma lieDerivBdy_bdyVariety_iff_fderiv {m : ℕ} {Edom : Opens (BundleCoord nx)}
    (hE : Edom = ⊤) (z₁ : ℝ) (M Mz : Matrix (Fin m) (Fin nx) ℝ)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) (P : ℝ → Prop) :
    (∀ q : bdySpaceAt Edom z₁, linearBdyCLM M Mz q.1 = 0 → P q.1.t →
        lieDerivBdy Edom (linearVerticalVF w) z₁ (fun r ↦ linearBdyCLM M Mz r.1) q = 0) ↔
      (∀ t : ℝ, P t → M *ᵥ w (z₁, t) + Mz *ᵥ fderiv ℝ w (z₁, t) (1, 0) = 0) := ⟨fun h t ht ↦ by
    have hq := h ⟨(t, 0, 0, 0, 0, 0, 0), hE.symm ▸ trivial⟩
      (by change M *ᵥ 0 + Mz *ᵥ 0 = 0; simp) ht
    rwa [lieDerivBdy_linearBdyCLM z₁ M Mz _ rfl (hw.differentiable (by simp) _)] at hq,
  fun h q _ hqt ↦ (lieDerivBdy_linearBdyCLM z₁ M Mz _ rfl (hw.differentiable (by simp) _)).trans
    (h q.1.t hqt)⟩
private lemma lieDerivBdy_output_iff_fderiv (lsys : LinearPDESystem nx nA nB)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) (P : ℝ → Prop) :
    (∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom lsys.toNonlinearOutputPDESystem.z₀,
        P q.1.t → lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.z₀ lsys.toNonlinearOutputPDESystem.outputMap q = 0) ↔
      (∀ t : ℝ, P t → dotProduct lsys.C (w (lsys.z₀, t)) +
        dotProduct lsys.Cz (fderiv ℝ w (lsys.z₀, t) (1, 0)) = 0) := ⟨fun h t ht ↦ by
    have hq := h ⟨(t, 0, 0, 0, 0, 0, 0), lsys.toNonlinearOutputPDESystem_Edom.symm ▸ trivial⟩ ht
    rwa [lsys.lieDerivBdy_linearVerticalVF_outputMap (hw.differentiable (by simp) _)] at hq,
  fun h q hqt ↦ (lsys.lieDerivBdy_linearVerticalVF_outputMap
    (hw.differentiable (by simp) _)).trans (h q.1.t hqt)⟩

/-- Evaluating `L_{j²(v)} Φ_PDE = 0` on `S²` is equivalent to evaluating it on all of `J²(E)`
(Section V) because `x_t^α` does not appear in
Section V. -/
theorem LinearPDESystem.lieDerivJ2_pdeVariety_iff_jet2Space
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety,
        lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.pdeMap q = 0) ↔
      (∀ q : jet2Space lsys.toNonlinearOutputPDESystem.Edom,
        lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.pdeMap q = 0) := ⟨fun h q ↦ by
    rw [lsys.lieDerivJ2_linearVerticalVF_pdeMap hs ((hw.of_le (by simp)).contDiffAt),
      sub_eq_zero.mpr ((lieDerivJ2_pdeVariety_iff_fderiv lsys hs hw (fun _ ↦ True)).mp
        (fun r hr _ ↦ h r hr) _ trivial)]; rfl, fun h q _ ↦ h q⟩

theorem LinearPDESystem.lieDerivJ2_pdeVariety_on_iff_homogPDE
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety, (q.1.1.1.z, q.1.1.1.t) ∈ spatialDom ×ˢ T →
        lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.pdeMap q = 0) ↔
      (∀ p ∈ spatialDom ×ˢ T, partialT w (closedSpatialDom ×ˢ T) p =
        lsys.A p.1 *ᵥ w p + lsys.Az p.1 *ᵥ partialZ w (closedSpatialDom ×ˢ T) p +
        lsys.Azz p.1 *ᵥ
          partialZ (partialZ w (closedSpatialDom ×ˢ T)) (closedSpatialDom ×ˢ T) p) := by
  rw [lieDerivJ2_pdeVariety_iff_fderiv lsys hs hw (fun p ↦ p ∈ spatialDom ×ˢ T)]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩ <;>
    obtain ⟨hpt, hpz, hpzz⟩ := partial_eq_fderiv_on (uniqueDiffOn_closedSpatial_prod hT)
      (fun _ _ ↦ (hw.of_le (by simp)).contDiffAt) ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
  exacts [by rw [hpt, hpz, hpzz]; exact h p hp, by rw [← hpt, ← hpz, ← hpzz]; exact h p hp]

private lemma lieDerivBdy_bdyVariety_on_iff_partial {m : ℕ} {Edom : Opens (BundleCoord nx)}
    (hE : Edom = ⊤) (z₁ : ℝ) (hz₁ : z₁ ∈ closedSpatialDom) (M Mz : Matrix (Fin m) (Fin nx) ℝ)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q : bdySpaceAt Edom z₁, linearBdyCLM M Mz q.1 = 0 → q.1.t ∈ T →
        lieDerivBdy Edom (linearVerticalVF w) z₁ (fun r ↦ linearBdyCLM M Mz r.1) q = 0) ↔
      (∀ t ∈ T, M *ᵥ w (z₁, t) + Mz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (z₁, t) = 0) := by
  rw [lieDerivBdy_bdyVariety_iff_fderiv hE z₁ M Mz hw (fun t ↦ t ∈ T)]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩ <;> have hp := partialZ_eq_fderiv
    (hw.differentiable (by simp) (z₁, t)) (uniqueDiffOn_closedSpatial_prod hT _ ⟨hz₁, ht⟩)
  exacts [by rw [hp]; exact h t ht, by rw [← hp]; exact h t ht]
private lemma lieDerivBdy_bdyVariety_iff_bdySpaceAt {m : ℕ} {Edom : Opens (BundleCoord nx)}
    (hE : Edom = ⊤) (z₁ : ℝ) (M Mz : Matrix (Fin m) (Fin nx) ℝ)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q : bdySpaceAt Edom z₁, linearBdyCLM M Mz q.1 = 0 →
        lieDerivBdy Edom (linearVerticalVF w) z₁ (fun r ↦ linearBdyCLM M Mz r.1) q = 0) ↔
      (∀ q : bdySpaceAt Edom z₁,
        lieDerivBdy Edom (linearVerticalVF w) z₁ (fun r ↦ linearBdyCLM M Mz r.1) q = 0) :=
  ⟨fun h q ↦ (lieDerivBdy_linearBdyCLM z₁ M Mz _ rfl (hw.differentiable (by simp) _)).trans
    ((lieDerivBdy_bdyVariety_iff_fderiv hE z₁ M Mz hw (fun _ ↦ True)).mp
      (fun r hr _ ↦ h r hr) q.1.t trivial), fun h q _ ↦ h q⟩

theorem LinearPDESystem.lieDerivBdy_bdyVarietyA_iff_bdySpaceAt
    (lsys : LinearPDESystem nx nA nB) {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyA,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
          lsys.toNonlinearOutputPDESystem.bdyMapA q = 0) ↔
      (∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 0,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
          lsys.toNonlinearOutputPDESystem.bdyMapA q = 0) := by
  simpa only [NonlinearPDESystem.mem_bdyVarietyA_iff, bdyMapA_eq_clm lsys] using
    lieDerivBdy_bdyVariety_iff_bdySpaceAt lsys.toNonlinearOutputPDESystem_Edom 0 lsys.G lsys.Gz hw
theorem LinearPDESystem.lieDerivBdy_bdyVarietyB_iff_bdySpaceAt
    (lsys : LinearPDESystem nx nA nB) {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyB,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
          lsys.toNonlinearOutputPDESystem.bdyMapB q = 0) ↔
      (∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom 1,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
          lsys.toNonlinearOutputPDESystem.bdyMapB q = 0) := by
  simpa only [NonlinearPDESystem.mem_bdyVarietyB_iff, bdyMapB_eq_clm lsys] using
    lieDerivBdy_bdyVariety_iff_bdySpaceAt lsys.toNonlinearOutputPDESystem_Edom 1 lsys.H lsys.Hz hw
theorem LinearPDESystem.lieDerivBdy_bdyVarietyA_on_iff_homogBC
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyA, q.1.t ∈ T →
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
          lsys.toNonlinearOutputPDESystem.bdyMapA q = 0) ↔
      (∀ t ∈ T, lsys.G *ᵥ w (0, t) + lsys.Gz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (0, t) = 0) :=
  by simpa only [NonlinearPDESystem.mem_bdyVarietyA_iff, bdyMapA_eq_clm lsys] using
    lieDerivBdy_bdyVariety_on_iff_partial lsys.toNonlinearOutputPDESystem_Edom 0
      zero_mem_closedSpatialDom lsys.G lsys.Gz hT hw
theorem LinearPDESystem.lieDerivBdy_bdyVarietyB_on_iff_homogBC
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyB, q.1.t ∈ T →
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
          lsys.toNonlinearOutputPDESystem.bdyMapB q = 0) ↔
      (∀ t ∈ T, lsys.H *ᵥ w (1, t) + lsys.Hz *ᵥ partialZ w (closedSpatialDom ×ˢ T) (1, t) = 0) :=
  by simpa only [NonlinearPDESystem.mem_bdyVarietyB_iff, bdyMapB_eq_clm lsys] using
    lieDerivBdy_bdyVariety_on_iff_partial lsys.toNonlinearOutputPDESystem_Edom 1
      one_mem_closedSpatialDom lsys.H lsys.Hz hT hw

theorem LinearPDESystem.lieDerivBdy_outputMap_on_iff_linearOutput_zero
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom lsys.toNonlinearOutputPDESystem.z₀,
        q.1.t ∈ T → lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.z₀ lsys.toNonlinearOutputPDESystem.outputMap q = 0) ↔
      (∀ t ∈ T, lsys.linearOutput T w t = 0) := by
  rw [lieDerivBdy_output_iff_fderiv lsys hw (fun t ↦ t ∈ T)]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩ <;> have hp := partialZ_eq_fderiv
    (hw.differentiable (by simp) (lsys.z₀, t))
    (uniqueDiffOn_closedSpatial_prod hT _ ⟨lsys.hz₀, ht⟩)
  exacts [by rw [lsys.linearOutput_eq, hp]; exact h t ht,
    by rw [← hp, ← lsys.linearOutput_eq]; exact h t ht]

/-- Complete characterization of the Lie-derivative conditions of Theorem 2 on `[0, 1] × T` for a
linear vertical vector field `v = w^α(z, t) ∂_{x^α}` (Section V). -/
theorem LinearPDESystem.isHomogeneousPDESolution_and_linearOutput_eq_zero_iff_lieDeriv
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    (lsys.IsHomogeneousPDESolution T w ∧ ∀ t ∈ T, lsys.linearOutput T w t = 0) ↔
      (∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety,
        (q.1.1.1.z, q.1.1.1.t) ∈ spatialDom ×ˢ T →
        lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.pdeMap q = 0) ∧
      (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyA, q.1.t ∈ T →
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
          lsys.toNonlinearOutputPDESystem.bdyMapA q = 0) ∧
      (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyB, q.1.t ∈ T →
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
          lsys.toNonlinearOutputPDESystem.bdyMapB q = 0) ∧
      (∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom lsys.toNonlinearOutputPDESystem.z₀,
        q.1.t ∈ T → lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.z₀ lsys.toNonlinearOutputPDESystem.outputMap q = 0) := by
  rw [lsys.isHomogeneousPDESolution_iff, lsys.lieDerivJ2_pdeVariety_on_iff_homogPDE hs hT hw,
    lsys.lieDerivBdy_bdyVarietyA_on_iff_homogBC hT hw,
    lsys.lieDerivBdy_bdyVarietyB_on_iff_homogBC hT hw,
    lsys.lieDerivBdy_outputMap_on_iff_linearOutput_zero hT hw]
  exact ⟨fun ⟨⟨_, h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨hw.contDiffOn, h1, h2, h3⟩, h4⟩⟩

/-- Global (`ℝ × ℝ`) equivalence between the unrestricted Lie-derivative conditions of Theorem 2
on `Edom = ⊤` and `w` solving the homogeneous PDE on all of `ℝ × ℝ`, homogeneous BCs for all
`t : ℝ`, and zero linear output for all `t : ℝ`. -/
theorem LinearPDESystem.globalHomogeneous_iff_lieDeriv
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w) :
    ((∀ p : ℝ × ℝ, partialT w Set.univ p = lsys.A p.1 *ᵥ w p +
          lsys.Az p.1 *ᵥ partialZ w Set.univ p +
          lsys.Azz p.1 *ᵥ partialZ (partialZ w Set.univ) Set.univ p) ∧
        (∀ t : ℝ, lsys.G *ᵥ w (0, t) + lsys.Gz *ᵥ partialZ w Set.univ (0, t) = 0) ∧
        (∀ t : ℝ, lsys.H *ᵥ w (1, t) + lsys.Hz *ᵥ partialZ w Set.univ (1, t) = 0) ∧
        (∀ t : ℝ, dotProduct lsys.C (w (lsys.z₀, t)) +
          dotProduct lsys.Cz (partialZ w Set.univ (lsys.z₀, t)) = 0)) ↔
      (∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety,
        lieDerivJ2 lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.pdeMap q = 0) ∧
      (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyA,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
          lsys.toNonlinearOutputPDESystem.bdyMapA q = 0) ∧
      (∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyB,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
          lsys.toNonlinearOutputPDESystem.bdyMapB q = 0) ∧
      (∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom lsys.toNonlinearOutputPDESystem.z₀,
        lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
          lsys.toNonlinearOutputPDESystem.z₀ lsys.toNonlinearOutputPDESystem.outputMap q = 0) := by
  simpa only [partialT_univ, funext (partialZ_univ w), partialZ_univ, bdyMapA_eq_clm lsys,
    bdyMapB_eq_clm lsys, NonlinearPDESystem.mem_bdyVarietyA_iff,
    NonlinearPDESystem.mem_bdyVarietyB_iff, true_implies] using
    (lieDerivJ2_pdeVariety_iff_fderiv lsys hs hw (fun _ ↦ True)).symm.and
      ((lieDerivBdy_bdyVariety_iff_fderiv lsys.toNonlinearOutputPDESystem_Edom 0 lsys.G lsys.Gz hw
        (fun _ ↦ True)).symm.and ((lieDerivBdy_bdyVariety_iff_fderiv
        lsys.toNonlinearOutputPDESystem_Edom 1 lsys.H lsys.Hz hw (fun _ ↦ True)).symm.and
        (lieDerivBdy_output_iff_fderiv lsys hw (fun _ ↦ True)).symm))

end LieDerivDegeneration

/-! ### 2. Non-observable subspace and necessity/sufficiency equivalence -/

section NonObservableSubspace

variable {nx nA nB : ℕ}

/-- Set of initial conditions `w₀ ∈ X₀` admitting (when `0 ∈ T`) a smooth homogeneous solution
`w` on `[0, 1] × T` with identically zero linear output on `T` (Section V). -/
def LinearPDESystem.nonObservableSet (lsys : LinearPDESystem nx nA nB) (T : Set ℝ)
    (X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))) : Set (ℝ → (Fin nx → ℝ)) :=
  {w₀ : ℝ → (Fin nx → ℝ) | w₀ ∈ X₀ ∧ (0 : ℝ) ∈ T ∧ ∃ w : ℝ × ℝ → (Fin nx → ℝ),
    lsys.IsHomogeneousPDESolution T w ∧
      (∀ z ∈ closedSpatialDom, w (z, 0) = w₀ z) ∧ (∀ t ∈ T, lsys.linearOutput T w t = 0)}
theorem LinearPDESystem.mem_nonObservableSet_iff (lsys : LinearPDESystem nx nA nB) (T : Set ℝ)
    (X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))) (w₀ : ℝ → (Fin nx → ℝ)) :
    w₀ ∈ lsys.nonObservableSet T X₀ ↔ w₀ ∈ X₀ ∧ (0 : ℝ) ∈ T ∧ ∃ w : ℝ × ℝ → (Fin nx → ℝ),
      lsys.IsHomogeneousPDESolution T w ∧
        (∀ z ∈ closedSpatialDom, w (z, 0) = w₀ z) ∧ (∀ t ∈ T, lsys.linearOutput T w t = 0) :=
  by exact Iff.rfl

/-- Non-observable subspace (Section V) as a `Submodule ℝ` of initial
conditions generating identically zero homogeneous output on `T` (with `0 ∈ T`). -/
def LinearPDESystem.nonObservableSubspace (lsys : LinearPDESystem nx nA nB) (T : Set ℝ)
    (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T) (X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))) :
    Submodule ℝ (ℝ → (Fin nx → ℝ)) where
  carrier := lsys.nonObservableSet T X₀
  zero_mem' := ⟨X₀.zero_mem, h0T, fun _ ↦ 0, (lsys.isHomogeneousPDESolution_iff T _).mpr
    ⟨contDiffOn_const, fun _ _ ↦ by
      simp [funext (partialZ_const (0 : Fin nx → ℝ) _), partialT_const],
      fun _ _ ↦ by simp [partialZ_const], fun _ _ ↦ by simp [partialZ_const]⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ by simp [lsys.linearOutput_eq]⟩
  add_mem' := fun ⟨hw₁X, h0T', f₁, hf₁, hi₁, ho₁⟩ ⟨hw₂X, _, f₂, hf₂, hi₂, ho₂⟩ ↦
    ⟨X₀.add_mem hw₁X hw₂X, h0T', (1 : ℝ) • f₁ + (1 : ℝ) • f₂,
      lsys.isHomogeneousPDESolution_linear_comb hT 1 1 hf₁ hf₂,
      fun z hz ↦ by simp [hi₁ z hz, hi₂ z hz], fun t ht ↦ by
        rw [lsys.linearOutput_linear_comb hT 1 1
          (((lsys.isHomogeneousPDESolution_iff T _).mp hf₁).1.of_le (by simp))
          (((lsys.isHomogeneousPDESolution_iff T _).mp hf₂).1.of_le (by simp)) ht,
          ho₁ t ht, ho₂ t ht]; ring⟩
  smul_mem' := fun c _ ⟨hw₁X, h0T', f₁, hf₁, hi₁, ho₁⟩ ↦
    ⟨X₀.smul_mem c hw₁X, h0T', c • f₁ + (0 : ℝ) • f₁,
      lsys.isHomogeneousPDESolution_linear_comb hT c 0 hf₁ hf₁, fun z hz ↦ by simp [hi₁ z hz],
      fun t ht ↦ by
        rw [lsys.linearOutput_linear_comb hT c 0
          (((lsys.isHomogeneousPDESolution_iff T _).mp hf₁).1.of_le (by simp))
          (((lsys.isHomogeneousPDESolution_iff T _).mp hf₁).1.of_le (by simp)) ht,
          ho₁ t ht]; ring⟩
theorem LinearPDESystem.mem_nonObservableSubspace_iff (lsys : LinearPDESystem nx nA nB)
    (T : Set ℝ) (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    (X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))) (w₀ : ℝ → (Fin nx → ℝ)) :
    w₀ ∈ lsys.nonObservableSubspace T hT h0T X₀ ↔ w₀ ∈ lsys.nonObservableSet T X₀ := by
  exact Iff.rfl

/-- Symmetry-group initial-state difference property (Section V): for any
vertical symmetry generator `v` preserving `S²`, `S_A¹`, `S_B¹`, and `outputMap` with `v_u = 0`,
the initial-condition shift `(flowSection osys.Edom v ε γ (z, 0)).1 - (γ (z, 0)).1` lies in
`lsys.nonObservableSubspace T hT h0T X₀`. -/
theorem LinearPDESystem.flowSection_initial_diff_mem_nonObservableSubspace
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth) (hreg : lsys.IsRegularBC)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))}
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx lsys.toNonlinearOutputPDESystem.Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu lsys.toNonlinearOutputPDESystem.Edom)
    (hvu0 : ∀ y ∈ lsys.toNonlinearOutputPDESystem.Edom, v.vu y = 0)
    (hpde : ∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety, lieDerivJ2
      lsys.toNonlinearOutputPDESystem.Edom v lsys.toNonlinearOutputPDESystem.pdeMap q = 0)
    (hbcA : ∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyA, lieDerivBdy
      lsys.toNonlinearOutputPDESystem.Edom v 0 lsys.toNonlinearOutputPDESystem.bdyMapA q = 0)
    (hbcB : ∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyB, lieDerivBdy
      lsys.toNonlinearOutputPDESystem.Edom v 1 lsys.toNonlinearOutputPDESystem.bdyMapB q = 0)
    (hout : ∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom
        lsys.toNonlinearOutputPDESystem.z₀, lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom v
        lsys.toNonlinearOutputPDESystem.z₀ lsys.toNonlinearOutputPDESystem.outputMap q = 0)
    {ε : ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγ : lsys.toNonlinearOutputPDESystem.IsPDESolution T γ)
    (hdom : ∀ p ∈ closedSpatialDom ×ˢ T,
      ∃ h : bundleSection γ p ∈ lsys.toNonlinearOutputPDESystem.Edom, (ε, ⟨bundleSection γ p, h⟩)
        ∈ TauCeti.flowDomain (v.toBundleVF lsys.toNonlinearOutputPDESystem.Edom))
    (hX₀ : (fun z ↦ (flowSection lsys.toNonlinearOutputPDESystem.Edom v ε γ (z, 0)).1 -
      (γ (z, 0)).1) ∈ X₀) :
    (fun z ↦ (flowSection lsys.toNonlinearOutputPDESystem.Edom v ε γ (z, 0)).1 -
      (γ (z, 0)).1) ∈ lsys.nonObservableSubspace T hT h0T X₀ := by
  let osys := lsys.toNonlinearOutputPDESystem
  have hγ' := (NonlinearPDESystem.isVerticalSymmetryGroup_def _ T v).mp
    (osys.isVerticalSymmetryGroup_of_lieDeriv ((NonlinearOutputPDESystem.isSmooth_iff _).mp
      (lsys.toNonlinearOutputPDESystem_isSmooth hs)).1
      (lsys.toNonlinearOutputPDESystem_isRegularBC hreg) hT hvx hvu hpde hbcA hbcB) ε γ hγ hdom
  have hu : ∀ p ∈ closedSpatialDom ×ˢ T, (γ p).2 = (flowSection osys.Edom v ε γ p).2 :=
    fun p hp ↦ (flowSection_snd_eq_of_vu_eq_zero hvx hvu hvu0 (fun q hq ↦ (hdom q hq).1)
      (fun q hq _ ↦ (hdom q hq).2) hp).symm
  refine ⟨hX₀, h0T, fun p ↦ (flowSection osys.Edom v ε γ p).1 - (γ p).1,
    lsys.isHomogeneousPDESolution_sub_of_same_input hT hγ hγ' hu, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
  rw [lsys.linearOutput_def, osys.outputTraj_congr (sub_zero_eqOn_linear_comb hu).symm ht,
    lsys.outputTraj_linear_comb hT 1 (-1) ((isPDESolution_contDiffOn hγ').of_le (by simp))
      ((isPDESolution_contDiffOn hγ).of_le (by simp)) ht, osys.outputTraj_flowSection_eq
      (lsys.toNonlinearOutputPDESystem_isSmooth hs) hT hvx hvu hout (isPDESolution_contDiffOn hγ)
      ht (hdom (osys.z₀, t) ⟨osys.hz₀, ht⟩).1 (hdom (osys.z₀, t) ⟨osys.hz₀, ht⟩).2]; ring

private lemma not_observableOn_of_mem_nonObservableSubspace
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} {X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))}
    (hwp : lsys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _))
    {w₀ : ℝ → (Fin nx → ℝ)} (hw₀ : w₀ ∈ lsys.nonObservableSubspace T hT h0T X₀)
    (hw₀_ne : ¬ Set.EqOn w₀ 0 closedSpatialDom) :
    ¬ lsys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) := by
  rcases hw₀ with ⟨hw₀X, _, w, hw_sol, hw_init, hw_out⟩
  rw [NonlinearOutputPDESystem.isWellPosedOn_def] at hwp; intro hobs
  rw [NonlinearOutputPDESystem.isObservableOn_def] at hobs
  refine hw₀_ne fun z hz ↦ (hobs 0 X₀.zero_mem w₀ hw₀X ?_ hz).symm
  rw [NonlinearOutputPDESystem.indistinguishableOn_def]; intro u hu
  obtain ⟨⟨γ₀, hγ₀⟩, _⟩ := hwp 0 X₀.zero_mem u hu; obtain ⟨⟨γ₁, hγ₁⟩, huniq⟩ := hwp w₀ hw₀X u hu
  refine ⟨⟨γ₀, hγ₀⟩, ⟨γ₁, hγ₁⟩, fun γa γb ha_sol ha_init hb_sol hb_init t ht ↦ ?_⟩
  have hw_i : lsys.toNonlinearOutputPDESystem.HasInitialAndInput T (fun p ↦ (w p, (0 : ℝ))) w₀ 0 :=
    (NonlinearOutputPDESystem.hasInitialAndInput_iff _ T _ w₀ 0).mpr ⟨hw_init, fun _ _ _ _ ↦ rfl⟩
  have hEq := huniq γb ((1 : ℝ) • γa + (1 : ℝ) • fun p ↦ (w p, (0 : ℝ))) hb_sol hb_init
    (lsys.isPDESolution_linear_comb hT 1 1 ha_sol
      ((lsys.isHomogeneousPDESolution_iff_isPDESolution T w).mp hw_sol)) <| by
    simpa [one_smul] using lsys.hasInitialAndInput_linear_comb 1 1 ha_init hw_i
  have hw_cd := ((lsys.isHomogeneousPDESolution_iff T w).mp hw_sol).1
  rw [lsys.toNonlinearOutputPDESystem.outputTraj_congr hEq ht, lsys.outputTraj_linear_comb hT 1 1
    ((isPDESolution_contDiffOn ha_sol).of_le (by simp)) ((hw_cd.of_le (by simp)).prodMk
    contDiffOn_const) ht, ← lsys.linearOutput_def, hw_out t ht]; ring

/-- **Non-observability equivalence via the non-observable subspace (Section V)**: a well-posed
linear system on `(T, U, X₀)` with `0 ∈ T` and `U.Nonempty` is not observable if and only if
`lsys.nonObservableSubspace T hT h0T X₀` contains a function not identically zero on `[0, 1]`. -/
theorem LinearPDESystem.not_observableOn_iff_exists_nonObservableSubspace
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty) {X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))}
    (hwp : lsys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _)) :
    ¬ lsys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) ↔
      ∃ w₀ ∈ lsys.nonObservableSubspace T hT h0T X₀, ¬ Set.EqOn w₀ 0 closedSpatialDom := by
  refine ⟨fun hnot_obs ↦ ?_, fun ⟨w₀, hw₀, hw₀_ne⟩ ↦
    not_observableOn_of_mem_nonObservableSubspace lsys hT h0T hwp hw₀ hw₀_ne⟩
  rw [NonlinearOutputPDESystem.isObservableOn_def] at hnot_obs; push Not at hnot_obs
  obtain ⟨x₀, hx₀, x₁, hx₁, hind, hneq⟩ := hnot_obs; obtain ⟨u₀, hu₀⟩ := hU_ne
  rw [NonlinearOutputPDESystem.indistinguishableOn_def] at hind
  obtain ⟨⟨γ₀, hγ₀_sol, hγ₀_init⟩, ⟨γ₁, hγ₁_sol, hγ₁_init⟩, hout_eq⟩ := hind u₀ hu₀
  have hγ₀_i := (NonlinearOutputPDESystem.hasInitialAndInput_iff _ T γ₀ x₀ u₀).mp hγ₀_init
  have hγ₁_i := (NonlinearOutputPDESystem.hasInitialAndInput_iff _ T γ₁ x₁ u₀).mp hγ₁_init
  have hu : ∀ p ∈ closedSpatialDom ×ˢ T, (γ₀ p).2 = (γ₁ p).2 := fun p hp ↦
    (hγ₀_i.2 p.1 hp.1 p.2 hp.2).trans (hγ₁_i.2 p.1 hp.1 p.2 hp.2).symm
  refine ⟨x₁ - x₀, ⟨X₀.sub_mem hx₁ hx₀, h0T, fun p ↦ (γ₁ p).1 - (γ₀ p).1,
      lsys.isHomogeneousPDESolution_sub_of_same_input hT hγ₀_sol hγ₁_sol hu,
      fun z hz ↦ by simp [hγ₁_i.1 z hz, hγ₀_i.1 z hz], fun t ht ↦ ?_⟩,
    fun heq ↦ hneq fun z hz ↦ (sub_eq_zero.mp (heq hz)).symm⟩
  rw [lsys.linearOutput_def,
    lsys.toNonlinearOutputPDESystem.outputTraj_congr (sub_zero_eqOn_linear_comb hu).symm ht,
    lsys.outputTraj_linear_comb hT 1 (-1) ((isPDESolution_contDiffOn hγ₁_sol).of_le (by simp))
      ((isPDESolution_contDiffOn hγ₀_sol).of_le (by simp)) ht,
    hout_eq γ₀ γ₁ hγ₀_sol hγ₀_init hγ₁_sol hγ₁_init t ht]; ring

/-- Sufficiency of a non-trivial homogeneous solution `w` with zero output on `T` for
non-observability via the non-observable subspace (with `0 ∈ T` and `U.Nonempty`). -/
theorem LinearPDESystem.not_observableOn_of_linearVerticalVF
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty) {X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))}
    (hwp : lsys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _))
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw_sol : lsys.IsHomogeneousPDESolution T w)
    (hw_out : ∀ t ∈ T, lsys.linearOutput T w t = 0) (hw_X₀ : (fun z ↦ w (z, 0)) ∈ X₀)
    {z_star : ℝ} (hz_star : z_star ∈ closedSpatialDom) (hne : w (z_star, 0) ≠ 0) :
    ¬ lsys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) :=
  (lsys.not_observableOn_iff_exists_nonObservableSubspace hT h0T hU_ne hwp).mpr
    ⟨fun z ↦ w (z, 0), ⟨hw_X₀, h0T, w, hw_sol, fun _ _ ↦ rfl, hw_out⟩,
      fun heq ↦ hne (heq hz_star)⟩

/-- Sufficiency of a linear vertical symmetry generator `v = linearVerticalVF w` via **Theorem 2**
(`Observability.not_observableOn_of_lieDeriv`). -/
theorem LinearPDESystem.not_observableOn_of_linearVerticalVF_theorem2
    (lsys : LinearPDESystem nx nA nB) (hs : lsys.IsSmooth) (hreg : lsys.IsRegularBC)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T) {U : Set (ℝ → ℝ)}
    (hU_ne : U.Nonempty) {X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))}
    (hwp : lsys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _))
    (hX₀_congr : ∀ {f g : ℝ → (Fin nx → ℝ)}, Set.EqOn f g closedSpatialDom → f ∈ X₀ → g ∈ X₀)
    {w : ℝ × ℝ → (Fin nx → ℝ)} (hw : ContDiff ℝ ∞ w)
    (hpde : ∀ q ∈ lsys.toNonlinearOutputPDESystem.pdeVariety, lieDerivJ2
      lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w)
      lsys.toNonlinearOutputPDESystem.pdeMap q = 0)
    (hbcA : ∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyA, lieDerivBdy
      lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 0
      lsys.toNonlinearOutputPDESystem.bdyMapA q = 0)
    (hbcB : ∀ q ∈ lsys.toNonlinearOutputPDESystem.bdyVarietyB, lieDerivBdy
      lsys.toNonlinearOutputPDESystem.Edom (linearVerticalVF w) 1
      lsys.toNonlinearOutputPDESystem.bdyMapB q = 0)
    (hout : ∀ q : bdySpaceAt lsys.toNonlinearOutputPDESystem.Edom
        lsys.toNonlinearOutputPDESystem.z₀, lieDerivBdy lsys.toNonlinearOutputPDESystem.Edom
        (linearVerticalVF w) lsys.toNonlinearOutputPDESystem.z₀
        lsys.toNonlinearOutputPDESystem.outputMap q = 0)
    (hw_X₀ : (fun z ↦ w (z, 0)) ∈ X₀) {z_star : ℝ} (hz_star : z_star ∈ closedSpatialDom)
    (hne : w (z_star, 0) ≠ 0) :
    ¬ lsys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) := by
  have hvf := contDiffOn_linearVerticalVF hw
  refine lsys.toNonlinearOutputPDESystem.not_observableOn_of_lieDeriv
    (lsys.toNonlinearOutputPDESystem_isSmooth hs)
    (lsys.toNonlinearOutputPDESystem_isRegularBC hreg) hT h0T hU_ne hwp
    (lsys.toNonlinearOutputPDESystem_Edom ▸ hasPreconnectedInitialInputSlices_top)
    (lsys.toNonlinearOutputPDESystem_Edom ▸ hvf.1) (lsys.toNonlinearOutputPDESystem_Edom ▸ hvf.2)
    (fun ε _ p ↦ mem_flowDomain_linearVerticalVF_on lsys.toNonlinearOutputPDESystem_Edom hw ε p)
    (fun _ _ ↦ rfl) (fun p _ _ ↦ linearVerticalVF_du_at_zero w p) hpde hbcA hbcB hout
    X₀.zero_mem (fun ε _ γ _ hinit ↦ hX₀_congr (fun z hz ↦ by
      change ε • w (z, 0) = (flowSection lsys.toNonlinearOutputPDESystem.Edom
        (linearVerticalVF w) ε γ (z, 0)).1
      rw [lsys.toNonlinearOutputPDESystem_Edom, flowSection_linearVerticalVF hw, hinit z hz]
      dsimp only; rw [Pi.zero_apply, zero_add]) (X₀.smul_mem ε hw_X₀)) (u_star := (0 : ℝ)) hz_star
    (lsys.toNonlinearOutputPDESystem_Edom ▸ trivial) hne

/-- **Necessity and sufficiency for linear systems (Section V)**:
a well-posed linear PDE system on `(T, U, X₀)` with `0 ∈ T` and `U.Nonempty` fails to be observable
if and only if there exists a smooth vertical symmetry group `(z, t, x, u) ↦ (z, t, x + ε •
w(z, t), u)` with `w|_{t=0} ∈ X₀` non-vanishing on `[0, 1]` that maps every solution on
`[0, 1] × T` to a solution with the same input and output trajectories. -/
theorem LinearPDESystem.not_observableOn_iff_exists_linearSymmetryGroup
    (lsys : LinearPDESystem nx nA nB) {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty) {X₀ : Submodule ℝ (ℝ → (Fin nx → ℝ))}
    (hwp : lsys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _))
    (hX₀_congr : ∀ {f g : ℝ → (Fin nx → ℝ)}, Set.EqOn f g closedSpatialDom → f ∈ X₀ → g ∈ X₀) :
    ¬ lsys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) ↔
      ∃ w : ℝ × ℝ → (Fin nx → ℝ), ContDiffOn ℝ ∞ w (closedSpatialDom ×ˢ T) ∧
        (fun z ↦ w (z, 0)) ∈ X₀ ∧ (∃ z_star ∈ closedSpatialDom, w (z_star, 0) ≠ 0) ∧
        (∀ (ε : ℝ) (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ),
          lsys.toNonlinearOutputPDESystem.IsPDESolution T γ →
          lsys.toNonlinearOutputPDESystem.IsPDESolution T
            (fun p ↦ ((γ p).1 + ε • w p, (γ p).2)) ∧
          (∀ t ∈ T, lsys.toNonlinearOutputPDESystem.outputTraj T
            (fun p ↦ ((γ p).1 + ε • w p, (γ p).2)) t =
            lsys.toNonlinearOutputPDESystem.outputTraj T γ t)) := by
  refine ⟨fun hnot_obs ↦ ?_, fun ⟨w, _, hw_X₀, ⟨z_star, hz_star, hne⟩, hsymm⟩ ↦ ?_⟩
  · obtain ⟨w₀, ⟨hw₀X, _, w, hw_sol, hw_init, hw_out⟩, hw₀_ne⟩ :=
      (lsys.not_observableOn_iff_exists_nonObservableSubspace hT h0T hU_ne hwp).mp hnot_obs
    have ⟨z_star, hz_star, hne⟩ : ∃ z_star ∈ closedSpatialDom, w (z_star, 0) ≠ 0 := by
      by_contra h; push Not at h; exact hw₀_ne fun z hz ↦ (hw_init z hz).symm.trans (h z hz)
    have hw_p : lsys.toNonlinearOutputPDESystem.IsPDESolution T (fun p ↦ (w p, (0 : ℝ))) :=
      (lsys.isHomogeneousPDESolution_iff_isPDESolution T w).mp hw_sol
    have hw_cd := ((lsys.isHomogeneousPDESolution_iff T w).mp hw_sol).1
    refine ⟨w, hw_cd, hX₀_congr (fun z hz ↦ (hw_init z hz).symm) hw₀X, ⟨z_star, hz_star, hne⟩,
      fun ε γ hγ ↦ ?_⟩
    have heq : Set.EqOn ((1 : ℝ) • γ + ε • fun p ↦ (w p, (0 : ℝ)))
        (fun p ↦ ((γ p).1 + ε • w p, (γ p).2)) (closedSpatialDom ×ˢ T) := fun _ _ ↦ by
      ext <;> simp
    refine ⟨NonlinearPDESystem.isPDESolution_congr heq
        (lsys.isPDESolution_linear_comb hT 1 ε hγ hw_p), fun t ht ↦ ?_⟩
    rw [lsys.toNonlinearOutputPDESystem.outputTraj_congr heq.symm ht,
      lsys.outputTraj_linear_comb hT 1 ε ((isPDESolution_contDiffOn hγ).of_le (by simp))
      ((hw_cd.of_le (by simp)).prodMk contDiffOn_const) ht,
      ← lsys.linearOutput_def, hw_out t ht]; ring
  · obtain ⟨u₀, hu₀⟩ := hU_ne
    obtain ⟨⟨γ₀, hγ₀_sol, _⟩, _⟩ := (NonlinearOutputPDESystem.isWellPosedOn_def _ T U _).mp
      hwp 0 X₀.zero_mem u₀ hu₀
    let γ₁ : ℝ × ℝ → (Fin nx → ℝ) × ℝ := fun p ↦ ((γ₀ p).1 + (1 : ℝ) • w p, (γ₀ p).2)
    obtain ⟨hγ₁_sol, hγ₁_out⟩ := hsymm 1 γ₀ hγ₀_sol
    have hu_eq : ∀ p ∈ closedSpatialDom ×ˢ T, (γ₀ p).2 = (γ₁ p).2 := fun _ _ ↦ rfl
    have hw_hom : lsys.IsHomogeneousPDESolution T w := by
      rw [lsys.isHomogeneousPDESolution_iff_isPDESolution]
      exact NonlinearPDESystem.isPDESolution_congr (fun p _ ↦ by ext <;> simp)
        ((lsys.isHomogeneousPDESolution_iff_isPDESolution T _).mp
          (lsys.isHomogeneousPDESolution_sub_of_same_input hT hγ₀_sol hγ₁_sol hu_eq))
    have hw_out : ∀ t ∈ T, lsys.linearOutput T w t = 0 := fun t ht ↦ by
      have hsub : Set.EqOn ((1 : ℝ) • γ₁ + (-1 : ℝ) • γ₀) (fun p ↦ (w p, (0 : ℝ)))
          (closedSpatialDom ×ˢ T) := fun p _ ↦ by ext <;> simp [γ₁]
      rw [lsys.linearOutput_def, lsys.toNonlinearOutputPDESystem.outputTraj_congr hsub.symm ht,
        lsys.outputTraj_linear_comb hT 1 (-1) ((isPDESolution_contDiffOn hγ₁_sol).of_le (by simp))
          ((isPDESolution_contDiffOn hγ₀_sol).of_le (by simp)) ht, hγ₁_out t ht]; ring
    exact not_observableOn_of_mem_nonObservableSubspace lsys hT h0T hwp
      ⟨hw_X₀, h0T, w, hw_hom, fun _ _ ↦ rfl, hw_out⟩ fun heq ↦ hne (heq hz_star)

end NonObservableSubspace

end Papers.arxiv_1804_01717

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

public import Papers.arxiv_1804_01717.NonlinearPDESymmetry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen

/-!
# Observability Analysis of Nonlinear PDEs via Vertical Symmetry Groups

Nonlinear second-order PDE systems on `[0, 1] × T` with boundary conditions and point or
distributed outputs, input-output indistinguishability, observability, and Theorem 2
(Theorem 2): infinitesimal Lie-derivative conditions ensuring that a vertical vector
field `v = v_x^α(z, t, x, u) ∂_{x^α}` generates a 1-parameter symmetry group preserving inputs
and outputs while producing infinitely many distinct indistinguishable initial conditions.

## Main declarations

- Output systems & trajectories: `NonlinearOutputPDESystem`, `NonlinearOutputPDESystem.outputMap`,
  `NonlinearOutputPDESystem.IsSmooth`, `NonlinearOutputPDESystem.outputTraj`,
  `NonlinearDistributedOutputPDESystem`,
  `NonlinearDistributedOutputPDESystem.distributedOutputTraj`.
- Flow invariance of input, output, and initial conditions: `flowSection_snd_eq_of_vu_eq_zero`,
  `NonlinearOutputPDESystem.prolong1BdyFlow_outputMap_eq`,
  `NonlinearOutputPDESystem.outputTraj_flowSection_eq`, `HasPreconnectedInitialInputSlices`,
  `bundleFlow_x_at_zero_indep_u`, `flowSection_initial_state_indep_u`,
  `exists_pos_bundleFlow_x_injOn`.
- Indistinguishability, observability & Theorem 2: `NonlinearOutputPDESystem.HasInitialAndInput`,
  `NonlinearOutputPDESystem.IsWellPosedOn`, `NonlinearOutputPDESystem.IndistinguishableOn`,
  `NonlinearOutputPDESystem.IsObservableOn`,
  `NonlinearOutputPDESystem.exists_indistinguishable_flowFamily_of_lieDeriv`,
  `NonlinearOutputPDESystem.exists_indistinguishable_flowFamily_of_lieDeriv_complete`,
  `NonlinearOutputPDESystem.not_observableOn_of_lieDeriv`,
  `NonlinearDistributedOutputPDESystem.exists_indistinguishable_flowFamily_of_lieDeriv`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018):
  - Section I & Section II (indistinguishability, observability, well-posedness,
    output equation)
  - Section IV (Theorem 2, non-observability Lie-derivative conditions)
  - Section V (distributed output and finite time interval `[0, τ]` remarks).

-/

public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### 1. Nonlinear PDE systems with point output and output invariance -/

section PointOutputSystem

/-- A second-order nonlinear PDE system on `[0, 1] × T` equipped with a point output
`y(t) = c(t, x(z₀, t), ∂_z x(z₀, t))` at `z₀ ∈ [0, 1]` (Section II). -/
@[ext]
structure NonlinearOutputPDESystem (nx nA nB : ℕ) extends NonlinearPDESystem nx nA nB where
  /-- Spatial measurement location `z₀ ∈ [0, 1]`. -/
  z₀ : ℝ
  /-- Membership of `z₀` in `[0, 1]`. -/
  hz₀ : z₀ ∈ closedSpatialDom
  /-- Output function `c(t, x, x_z)`. -/
  c : ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) → ℝ

variable {nx nA nB : ℕ} (osys : NonlinearOutputPDESystem nx nA nB)

/-- Output map `c(t, x, x_z)` on the boundary/measurement jet manifold `bdySpaceAt osys.Edom
osys.z₀`. -/
def NonlinearOutputPDESystem.outputMap (q : bdySpaceAt osys.Edom osys.z₀) : ℝ :=
  osys.c (q.1.t, q.1.x, q.1.xz)

theorem NonlinearOutputPDESystem.outputMap_def (q : bdySpaceAt osys.Edom osys.z₀) :
    osys.outputMap q = osys.c (q.1.t, q.1.x, q.1.xz) := by rfl

/-- Smoothness (`C^∞`) of the PDE, boundary conditions, and output function `c`. -/
def NonlinearOutputPDESystem.IsSmooth : Prop :=
  osys.toNonlinearPDESystem.IsSmooth ∧
  ∀ q : bdySpaceAt osys.Edom osys.z₀, ContDiffAt ℝ ∞ osys.c (q.1.t, q.1.x, q.1.xz)

theorem NonlinearOutputPDESystem.isSmooth_iff :
    osys.IsSmooth ↔
      osys.toNonlinearPDESystem.IsSmooth ∧
      ∀ q : bdySpaceAt osys.Edom osys.z₀, ContDiffAt ℝ ∞ osys.c (q.1.t, q.1.x, q.1.xz) := by
  exact Iff.rfl

/-- Smoothness (`C^∞`) of `osys.outputMap` on `bdySpaceAt osys.Edom osys.z₀`. -/
theorem NonlinearOutputPDESystem.contMDiff_outputMap (hs : osys.IsSmooth) :
    ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, ℝ) ∞ osys.outputMap := fun q ↦ by
  have harg : ContDiff ℝ ∞ (fun r : BdyJetCoord nx ↦ (r.t, r.x, r.xz)) :=
    BdyJetCoord.contDiff_t.prodMk (BdyJetCoord.contDiff_x.prodMk BdyJetCoord.contDiff_xz)
  have hc : ContDiffAt ℝ ∞ (fun r : BdyJetCoord nx ↦ osys.c (r.t, r.x, r.xz)) q.1 :=
    (hs.2 q).comp q.1 harg.contDiffAt
  exact hc.contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt

/-- Output trajectory `t ↦ c(t, γ_x(z₀, t), ∂_z γ_x(z₀, t))` generated by a section `γ` on
`[0, 1] × T`. -/
def NonlinearOutputPDESystem.outputTraj (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (t : ℝ) : ℝ :=
  osys.c (t, (γ (osys.z₀, t)).1, (j1SectionAt γ (closedSpatialDom ×ˢ T) osys.z₀ t).xz)

theorem NonlinearOutputPDESystem.outputTraj_def (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (t : ℝ) :
    osys.outputTraj T γ t =
      osys.c (t, (γ (osys.z₀, t)).1, (j1SectionAt γ (closedSpatialDom ×ˢ T) osys.z₀ t).xz) := by
  rfl

theorem NonlinearOutputPDESystem.outputTraj_eq_outputMap {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} {t : ℝ}
    (hp : bundleSection γ (osys.z₀, t) ∈ osys.Edom) :
    osys.outputTraj T γ t =
      osys.outputMap ⟨j1SectionAt γ (closedSpatialDom ×ˢ T) osys.z₀ t, hp⟩ := by rfl

/-- If `L_{j¹(v)|_{z=z₀}} c = 0` on `bdySpaceAt osys.Edom osys.z₀`
(Theorem 2), then `prolong1BdyFlow` leaves
`osys.outputMap` invariant. -/
theorem NonlinearOutputPDESystem.prolong1BdyFlow_outputMap_eq (hs : osys.IsSmooth)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx osys.Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu osys.Edom)
    (hout : ∀ q : bdySpaceAt osys.Edom osys.z₀,
      lieDerivBdy osys.Edom v osys.z₀ osys.outputMap q = 0)
    {ε : ℝ} {q : bdySpaceAt osys.Edom osys.z₀}
    (hε : (ε, bdyProjBase osys.Edom osys.z₀ q) ∈ TauCeti.flowDomain (v.toBundleVF osys.Edom)) :
    ∃ hp' : prolong1BdyFlow osys.Edom v osys.z₀ ε q.1 ∈ bdySpaceAt osys.Edom osys.z₀,
      osys.outputMap ⟨prolong1BdyFlow osys.Edom v osys.z₀ ε q.1, hp'⟩ = osys.outputMap q := by
  obtain ⟨hmemB, heqB⟩ := prolong1BdyFlow_eq_flowOf osys.Edom v hvx hvu hε
  have hp' : prolong1BdyFlow osys.Edom v osys.z₀ ε q.1 ∈ bdySpaceAt osys.Edom osys.z₀ := by
    rw [heqB]
    exact (TauCeti.flowOf (j1BdyVF osys.Edom v osys.z₀) ε q).2
  refine ⟨hp', ?_⟩
  let V := j1BdyVF osys.Edom v osys.z₀
  let J := maximalIntegralCurveInterval V q
  have hcmdV : ContMDiff 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, BdyJetCoord nx).tangent 1
      (fun y : bdySpaceAt osys.Edom osys.z₀ ↦ (⟨y, V y⟩ :
        TangentBundle 𝓘(ℝ, BdyJetCoord nx) (bdySpaceAt osys.Edom osys.z₀))) :=
    (cmdiff_j1BdyVF osys.z₀ hvx hvu).of_le (by simp)
  have hmd : MDifferentiable 𝓘(ℝ, BdyJetCoord nx) 𝓘(ℝ, ℝ) osys.outputMap :=
    (osys.contMDiff_outputMap hs).mdifferentiable (by simp)
  have hdiff : ∀ s ∈ J, HasDerivAt (fun r ↦ osys.outputMap (TauCeti.flowOf V r q)) 0 s :=
    fun s hsJ ↦ by
      have hd := TauCeti.hasDerivAt_comp_flowOf hcmdV (TauCeti.mem_flowDomain.mpr hsJ) (hmd _)
      have hzero : mvfderiv 𝓘(ℝ, BdyJetCoord nx) osys.outputMap (TauCeti.flowOf V s q)
          (V (TauCeti.flowOf V s q)) = 0 := hout (TauCeti.flowOf V s q)
      rwa [hzero] at hd
  have h0J : (0 : ℝ) ∈ J :=
    TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero hcmdV q)
  have hconst := isOpen_maximalIntegralCurveInterval.is_const_of_fderiv_eq_zero
    isPreconnected_maximalIntegralCurveInterval
    (fun s hsJ ↦ (hdiff s hsJ).differentiableAt.differentiableWithinAt)
    (fun s hsJ ↦ by rw [(hdiff s hsJ).hasFDerivAt.fderiv]; ext; simp)
    (TauCeti.mem_flowDomain.mp hmemB) h0J
  have hsub : (⟨prolong1BdyFlow osys.Edom v osys.z₀ ε q.1, hp'⟩ :
      bdySpaceAt osys.Edom osys.z₀) = TauCeti.flowOf V ε q := Subtype.ext heqB
  rw [hsub]
  simpa only [TauCeti.flowOf_zero] using hconst

/-- Output trajectory invariance (Section IV): under
Theorem 2, flowing a smooth section `γ` by `v` leaves
`osys.outputTraj T` unchanged. -/
theorem NonlinearOutputPDESystem.outputTraj_flowSection_eq (hs : osys.IsSmooth)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx osys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu osys.Edom)
    (hout : ∀ q : bdySpaceAt osys.Edom osys.z₀,
      lieDerivBdy osys.Edom v osys.z₀ osys.outputMap q = 0)
    {ε : ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T))
    {t : ℝ} (ht : t ∈ T) (hpE : bundleSection γ (osys.z₀, t) ∈ osys.Edom)
    (hε : (ε, ⟨bundleSection γ (osys.z₀, t), hpE⟩) ∈
      TauCeti.flowDomain (v.toBundleVF osys.Edom)) :
    osys.outputTraj T (flowSection osys.Edom v ε γ) t = osys.outputTraj T γ t := by
  let q₀ : bdySpaceAt osys.Edom osys.z₀ :=
    ⟨j1SectionAt γ (closedSpatialDom ×ˢ T) osys.z₀ t, hpE⟩
  have hproj : bdyProjBase osys.Edom osys.z₀ q₀ = ⟨bundleSection γ (osys.z₀, t), hpE⟩ :=
    Subtype.ext rfl
  have hε' : (ε, bdyProjBase osys.Edom osys.z₀ q₀) ∈
      TauCeti.flowDomain (v.toBundleVF osys.Edom) := by rwa [hproj]
  obtain ⟨hp_prol, hmap_eq⟩ := osys.prolong1BdyFlow_outputMap_eq hs hvx hvu hout hε'
  have heq_sec := j1SectionAt_flowSection osys.Edom v hvx hvu hT osys.hz₀ ht hγ hpE hε
  have hpE' : bundleSection (flowSection osys.Edom v ε γ) (osys.z₀, t) ∈ osys.Edom := by
    rw [bundleSection_flowSection_mem osys.Edom v hvx hvu hpE hε]
    exact (bundleFlow osys.Edom v ε ⟨bundleSection γ (osys.z₀, t), hpE⟩).2
  rw [osys.outputTraj_eq_outputMap hpE', osys.outputTraj_eq_outputMap hpE]
  have hsub : (⟨j1SectionAt (flowSection osys.Edom v ε γ) (closedSpatialDom ×ˢ T) osys.z₀ t,
      hpE'⟩ : bdySpaceAt osys.Edom osys.z₀) =
      ⟨prolong1BdyFlow osys.Edom v osys.z₀ ε q₀.1, hp_prol⟩ := Subtype.ext heq_sec
  rw [hsub, hmap_eq]

end PointOutputSystem

/-! ### 2. Input invariance, `t = 0` input-independence, and non-trivial flow variation -/

section InitialConditionAndInput

variable {nx : ℕ} {Edom : Opens (BundleCoord nx)} {v : VerticalVF nx}

/-- When `v_u = 0` on `Edom`, `flowSection Edom v ε γ` preserves the input component `(γ p).2`
everywhere on `closedSpatialDom ×ˢ T`. -/
theorem flowSection_snd_eq_of_vu_eq_zero (hvx : ContDiffOn ℝ ∞ v.vx Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu Edom) (hvu0 : ∀ y ∈ Edom, v.vu y = 0)
    {T : Set ℝ} {ε : ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hγE : ∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ Edom)
    (hε : ∀ p ∈ closedSpatialDom ×ˢ T, (h : bundleSection γ p ∈ Edom) →
      (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF Edom))
    {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ T) :
    (flowSection Edom v ε γ p).2 = (γ p).2 := by
  have hpE := hγE p hp
  rw [flowSection_apply_mem Edom v hpE]
  exact bundleFlow_u_of_vu_eq_zero hvx hvu hvu0 (hε p hp hpE)

/-- Connectedness of `t = 0` input fibers `{u : ℝ | (z, 0, x, u) ∈ Edom}`. -/
def HasPreconnectedInitialInputSlices (Edom : Opens (BundleCoord nx)) : Prop :=
  ∀ (z : ℝ) (x : Fin nx → ℝ), IsPreconnected {u : ℝ | (z, 0, x, u) ∈ Edom}

theorem hasPreconnectedInitialInputSlices_iff (Edom : Opens (BundleCoord nx)) :
    HasPreconnectedInitialInputSlices Edom ↔
      ∀ (z : ℝ) (x : Fin nx → ℝ), IsPreconnected {u : ℝ | (z, 0, x, u) ∈ Edom} := by
  exact Iff.rfl

theorem hasPreconnectedInitialInputSlices_top :
    HasPreconnectedInitialInputSlices (⊤ : Opens (BundleCoord nx)) :=
  fun _ _ ↦ isPreconnected_univ

private theorem vx_at_zero_eq_of_mem_Edom (hvx : ContDiffOn ℝ ∞ v.vx Edom)
    (hdu0 : ∀ p ∈ Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hconn : HasPreconnectedInitialInputSlices Edom)
    {z : ℝ} {x : Fin nx → ℝ} {u₁ u₂ : ℝ}
    (h₁ : (z, 0, x, u₁) ∈ Edom) (h₂ : (z, 0, x, u₂) ∈ Edom) :
    v.vx (z, 0, x, u₁) = v.vx (z, 0, x, u₂) := by
  let U : Set ℝ := {u : ℝ | (z, 0, x, u) ∈ Edom}
  have hline_cont : Continuous (fun u : ℝ ↦ ((z, 0, x, u) : BundleCoord nx)) := by fun_prop
  have hU_open : IsOpen U := Edom.isOpen.preimage hline_cont
  have hU_conn : IsPreconnected U := hconn z x
  have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ v.vx (z, 0, x, u)) U := fun u hu ↦ by
    have hcd : ContDiffAt ℝ ∞ v.vx (z, 0, x, u) :=
      hvx.contDiffAt (Edom.isOpen.mem_nhds hu)
    have hline_cd : ContDiffAt ℝ ∞ (fun u' : ℝ ↦ ((z, 0, x, u') : BundleCoord nx)) u :=
      (by fun_prop : ContDiff ℝ ∞ (fun u' : ℝ ↦ ((z, 0, x, u') : BundleCoord nx))).contDiffAt
    exact ((hcd.comp u hline_cd).differentiableAt (by simp)).differentiableWithinAt
  have hderiv : U.EqOn (deriv (fun u : ℝ ↦ v.vx (z, 0, x, u))) 0 := fun u hu ↦
    hdu0 (z, 0, x, u) hu rfl
  obtain ⟨c, hc⟩ := hU_open.exists_is_const_of_deriv_eq_zero hU_conn hdiff hderiv
  exact (hc u₁ h₁).trans (hc u₂ h₂).symm

/-- When `v_u = 0` and `(∂_u v_x)|_{t=0} = 0` (Theorem 2) on an open domain with preconnected
`t = 0`
input fibers, the `x`-component of `bundleFlow` at `t = 0` is independent of `u`. -/
theorem bundleFlow_x_at_zero_indep_u (hvx : ContDiffOn ℝ ∞ v.vx Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu Edom) (hvu0 : ∀ y ∈ Edom, v.vu y = 0)
    (hdu0 : ∀ p ∈ Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hconn : HasPreconnectedInitialInputSlices Edom)
    {z : ℝ} {x : Fin nx → ℝ} {u₁ u₂ ε : ℝ}
    (h₁ : (z, 0, x, u₁) ∈ Edom) (h₂ : (z, 0, x, u₂) ∈ Edom)
    (hdom₁ : (ε, ⟨(z, 0, x, u₁), h₁⟩) ∈ TauCeti.flowDomain (v.toBundleVF Edom))
    (hdom₂ : (ε, ⟨(z, 0, x, u₂), h₂⟩) ∈ TauCeti.flowDomain (v.toBundleVF Edom)) :
    (bundleFlow Edom v ε ⟨(z, 0, x, u₁), h₁⟩).1.x =
      (bundleFlow Edom v ε ⟨(z, 0, x, u₂), h₂⟩).1.x := by
  let p₁ : Edom := ⟨(z, 0, x, u₁), h₁⟩
  let p₂ : Edom := ⟨(z, 0, x, u₂), h₂⟩
  let ξ₁ : ℝ → (Fin nx → ℝ) := fun s ↦ (bundleFlow Edom v s p₁).1.x
  let ξ₂ : ℝ → (Fin nx → ℝ) := fun s ↦ (bundleFlow Edom v s p₂).1.x
  let S : Set ℝ := Set.uIcc 0 ε
  let A : Set S := {s : S | ξ₁ s.1 = ξ₂ s.1}
  have hcmd : ContMDiff 𝓘(ℝ, BundleCoord nx) 𝓘(ℝ, BundleCoord nx).tangent 1
      (fun y : Edom ↦ (⟨y, v.toBundleVF Edom y⟩ :
        TangentBundle 𝓘(ℝ, BundleCoord nx) Edom)) :=
    (cmdiff_toBundleVF hvx hvu).of_le (by simp)
  have h0J₁ := TauCeti.mem_flowDomain.mp (mem_flowDomain_bundleFlow_zero hvx hvu p₁)
  have hεJ₁ := TauCeti.mem_flowDomain.mp hdom₁
  have hs_dom₁ : ∀ s ∈ S, (s, p₁) ∈ TauCeti.flowDomain (v.toBundleVF Edom) := fun s hs ↦ by
    rcases le_total 0 ε with hle | hle
    · exact TauCeti.mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out
        h0J₁ hεJ₁ (Set.uIcc_of_le hle ▸ hs))
    · exact TauCeti.mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out
        hεJ₁ h0J₁ (Set.uIcc_of_ge hle ▸ hs))
  have h0J₂ := TauCeti.mem_flowDomain.mp (mem_flowDomain_bundleFlow_zero hvx hvu p₂)
  have hεJ₂ := TauCeti.mem_flowDomain.mp hdom₂
  have hs_dom₂ : ∀ s ∈ S, (s, p₂) ∈ TauCeti.flowDomain (v.toBundleVF Edom) := fun s hs ↦ by
    rcases le_total 0 ε with hle | hle
    · exact TauCeti.mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out
        h0J₂ hεJ₂ (Set.uIcc_of_le hle ▸ hs))
    · exact TauCeti.mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.out
        hεJ₂ h0J₂ (Set.uIcc_of_ge hle ▸ hs))
  have hcoord₁ : ∀ {s : ℝ}, (s, p₁) ∈ TauCeti.flowDomain (v.toBundleVF Edom) →
      (bundleFlow Edom v s p₁).1 = (z, 0, ξ₁ s, u₁) := fun {s} hs ↦ by
    have hz := bundleFlow_z hvx hvu hs
    have ht := bundleFlow_t hvx hvu hs
    have hu := bundleFlow_u_of_vu_eq_zero hvx hvu hvu0 hs
    rw [← BundleCoord.eta (bundleFlow Edom v s p₁).1, hz, ht, hu]; rfl
  have hcoord₂ : ∀ {s : ℝ}, (s, p₂) ∈ TauCeti.flowDomain (v.toBundleVF Edom) →
      (bundleFlow Edom v s p₂).1 = (z, 0, ξ₂ s, u₂) := fun {s} hs ↦ by
    have hz := bundleFlow_z hvx hvu hs
    have ht := bundleFlow_t hvx hvu hs
    have hu := bundleFlow_u_of_vu_eq_zero hvx hvu hvu0 hs
    rw [← BundleCoord.eta (bundleFlow Edom v s p₂).1, hz, ht, hu]; rfl
  have hcont₁ : Continuous (fun s : S ↦ ξ₁ s.1) := by
    have hc := ((TauCeti.isMIntegralCurveOn_flowOf hcmd p₁).mono
      (fun s hs ↦ hs_dom₁ s hs)).continuousOn
    exact ((BundleCoord.contDiff_x (n := 1)).continuous.comp continuous_subtype_val).comp
      hc.domRestrict
  have hcont₂ : Continuous (fun s : S ↦ ξ₂ s.1) := by
    have hc := ((TauCeti.isMIntegralCurveOn_flowOf hcmd p₂).mono
      (fun s hs ↦ hs_dom₂ s hs)).continuousOn
    exact ((BundleCoord.contDiff_x (n := 1)).continuous.comp continuous_subtype_val).comp
      hc.domRestrict
  have hA_closed : IsClosed A := isClosed_eq hcont₁ hcont₂
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    let y₀ := ξ₁ s₀.1
    have hy₀ : ξ₂ s₀.1 = y₀ := hs₀.symm
    have hdom_s1 := hs_dom₁ s₀.1 s₀.2
    have hdom_s2 := hs_dom₂ s₀.1 s₀.2
    have hm1 : ((z, 0, y₀, u₁) : BundleCoord nx) ∈ Edom := by
      rw [← hcoord₁ hdom_s1]; exact (bundleFlow Edom v s₀.1 p₁).2
    have hm2 : ((z, 0, y₀, u₂) : BundleCoord nx) ∈ Edom := by
      rw [← hy₀, ← hcoord₂ hdom_s2]; exact (bundleFlow Edom v s₀.1 p₂).2
    have hemb1 : Continuous (fun y : Fin nx → ℝ ↦ ((z, 0, y, u₁) : BundleCoord nx)) := by
      fun_prop
    have hemb2 : Continuous (fun y : Fin nx → ℝ ↦ ((z, 0, y, u₂) : BundleCoord nx)) := by
      fun_prop
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      ((Edom.isOpen.preimage hemb1).inter (Edom.isOpen.preimage hemb2)) y₀ ⟨hm1, hm2⟩
    let w : (Fin nx → ℝ) → (Fin nx → ℝ) := fun y ↦ v.vx (z, 0, y, u₁)
    have hw_cd : ContDiffAt ℝ 1 w y₀ := by
      have hvx_at := (hvx.contDiffAt (Edom.isOpen.mem_nhds hm1)).of_le (m := 1) (by simp)
      have hemb_cd : ContDiffAt ℝ 1 (fun y : Fin nx → ℝ ↦ ((z, 0, y, u₁) : BundleCoord nx))
          y₀ := (by fun_prop : ContDiff ℝ 1 (fun y : Fin nx → ℝ ↦
            ((z, 0, y, u₁) : BundleCoord nx))).contDiffAt
      exact hvx_at.comp y₀ hemb_cd
    obtain ⟨K, U_lip, hU_lip, hlip⟩ := hw_cd.exists_lipschitzOnWith
    let V := U_lip ∩ Metric.ball y₀ r
    have hV_nhd : V ∈ 𝓝 y₀ := Filter.inter_mem hU_lip (Metric.ball_mem_nhds y₀ hr)
    have hlipV : LipschitzOnWith K w V := hlip.mono Set.inter_subset_left
    have hJ1_nhd : {s : ℝ | (s, p₁) ∈ TauCeti.flowDomain (v.toBundleVF Edom)} ∈ 𝓝 s₀.1 := by
      have hset : {s : ℝ | (s, p₁) ∈ TauCeti.flowDomain (v.toBundleVF Edom)} =
          maximalIntegralCurveInterval (v.toBundleVF Edom) p₁ := by
        ext s; exact TauCeti.mem_flowDomain
      rw [hset]
      exact isOpen_maximalIntegralCurveInterval.mem_nhds (TauCeti.mem_flowDomain.mp hdom_s1)
    have hJ2_nhd : {s : ℝ | (s, p₂) ∈ TauCeti.flowDomain (v.toBundleVF Edom)} ∈ 𝓝 s₀.1 := by
      have hset : {s : ℝ | (s, p₂) ∈ TauCeti.flowDomain (v.toBundleVF Edom)} =
          maximalIntegralCurveInterval (v.toBundleVF Edom) p₂ := by
        ext s; exact TauCeti.mem_flowDomain
      rw [hset]
      exact isOpen_maximalIntegralCurveInterval.mem_nhds (TauCeti.mem_flowDomain.mp hdom_s2)
    have hd1_at : HasDerivAt ξ₁ (w y₀) s₀.1 := by
      have hd : HasDerivAt ξ₁ (v.vx (bundleFlow Edom v s₀.1 p₁).1) s₀.1 :=
        (coordXCLM nx).hasFDerivAt.comp_hasDerivAt s₀.1 (hasDerivAt_bundleFlow hvx hvu hdom_s1)
      have heq_w : v.vx (bundleFlow Edom v s₀.1 p₁).1 = w y₀ := by
        rw [hcoord₁ hdom_s1]
      rwa [heq_w] at hd
    have hd2_at : HasDerivAt ξ₂ (w y₀) s₀.1 := by
      have hd : HasDerivAt ξ₂ (v.vx (bundleFlow Edom v s₀.1 p₂).1) s₀.1 :=
        (coordXCLM nx).hasFDerivAt.comp_hasDerivAt s₀.1 (hasDerivAt_bundleFlow hvx hvu hdom_s2)
      have heq_w : v.vx (bundleFlow Edom v s₀.1 p₂).1 = w y₀ := by
        rw [hcoord₂ hdom_s2, hy₀]
        exact (vx_at_zero_eq_of_mem_Edom hvx hdu0 hconn hm1 hm2).symm
      rwa [heq_w] at hd
    have hξ1_V : ∀ᶠ s in 𝓝 s₀.1, ξ₁ s ∈ V := hd1_at.continuousAt.preimage_mem_nhds hV_nhd
    have hξ2_V : ∀ᶠ s in 𝓝 s₀.1, ξ₂ s ∈ V :=
      hd2_at.continuousAt.preimage_mem_nhds (hy₀.symm ▸ hV_nhd)
    have hξ1_ode : ∀ᶠ s in 𝓝 s₀.1, HasDerivAt ξ₁ (w (ξ₁ s)) s ∧ ξ₁ s ∈ V := by
      filter_upwards [hJ1_nhd, hξ1_V] with s hs hsV
      refine ⟨?_, hsV⟩
      have hd : HasDerivAt ξ₁ (v.vx (bundleFlow Edom v s p₁).1) s :=
        (coordXCLM nx).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_bundleFlow hvx hvu hs)
      have heq_w : v.vx (bundleFlow Edom v s p₁).1 = w (ξ₁ s) := by rw [hcoord₁ hs]
      rwa [heq_w] at hd
    have hξ2_ode : ∀ᶠ s in 𝓝 s₀.1, HasDerivAt ξ₂ (w (ξ₂ s)) s ∧ ξ₂ s ∈ V := by
      filter_upwards [hJ2_nhd, hξ2_V] with s hs hsV
      refine ⟨?_, hsV⟩
      have hd : HasDerivAt ξ₂ (v.vx (bundleFlow Edom v s p₂).1) s :=
        (coordXCLM nx).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_bundleFlow hvx hvu hs)
      have heq_w : v.vx (bundleFlow Edom v s p₂).1 = w (ξ₂ s) := by
        rw [hcoord₂ hs]
        exact (vx_at_zero_eq_of_mem_Edom hvx hdu0 hconn
          (hball hsV.2).1 (hball hsV.2).2).symm
      rwa [heq_w] at hd
    have hev_eq : ξ₁ =ᶠ[𝓝 s₀.1] ξ₂ :=
      ODE_solution_unique_of_eventually (.of_forall fun _ ↦ hlipV) hξ1_ode hξ2_ode hs₀
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.preimage_mem_comap (nhdsWithin_le_nhds hev_eq)
  have hA_nonempty : A.Nonempty := ⟨⟨0, Set.left_mem_uIcc⟩, by
    change (bundleFlow Edom v (0 : ℝ) p₁).1.x = (bundleFlow Edom v (0 : ℝ) p₂).1.x
    rw [bundleFlow_zero, bundleFlow_zero]; rfl⟩
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_nonempty
  exact Set.eq_univ_iff_forall.mp hA_univ ⟨ε, Set.right_mem_uIcc⟩

/-- Section-level corollary (Section IV): for any two sections `γ₁, γ₂` with
the same initial condition `(γ₁ (z, 0)).1 = (γ₂ (z, 0)).1`, the transformed initial state
`(flowSection Edom v ε γᵢ (z, 0)).1` is identical for both sections regardless of
`(γᵢ (z, 0)).2`. -/
theorem flowSection_initial_state_indep_u (hvx : ContDiffOn ℝ ∞ v.vx Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu Edom) (hvu0 : ∀ y ∈ Edom, v.vu y = 0)
    (hdu0 : ∀ p ∈ Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hconn : HasPreconnectedInitialInputSlices Edom)
    {z ε : ℝ} {γ₁ γ₂ : ℝ × ℝ → (Fin nx → ℝ) × ℝ}
    (hx_eq : (γ₁ (z, 0)).1 = (γ₂ (z, 0)).1)
    (h₁ : bundleSection γ₁ (z, 0) ∈ Edom) (h₂ : bundleSection γ₂ (z, 0) ∈ Edom)
    (hdom₁ : (ε, ⟨bundleSection γ₁ (z, 0), h₁⟩) ∈ TauCeti.flowDomain (v.toBundleVF Edom))
    (hdom₂ : (ε, ⟨bundleSection γ₂ (z, 0), h₂⟩) ∈ TauCeti.flowDomain (v.toBundleVF Edom)) :
    (flowSection Edom v ε γ₁ (z, 0)).1 = (flowSection Edom v ε γ₂ (z, 0)).1 := by
  rw [flowSection_apply_mem Edom v h₁, flowSection_apply_mem Edom v h₂]
  have hb₁ : bundleSection γ₁ (z, 0) = (z, 0, (γ₁ (z, 0)).1, (γ₁ (z, 0)).2) := by
    rw [bundleSection_def]
  have hb₂ : bundleSection γ₂ (z, 0) = (z, 0, (γ₁ (z, 0)).1, (γ₂ (z, 0)).2) := by
    rw [bundleSection_def, ← hx_eq]
  have h₁' : ((z, 0, (γ₁ (z, 0)).1, (γ₁ (z, 0)).2) : BundleCoord nx) ∈ Edom := by rwa [← hb₁]
  have h₂' : ((z, 0, (γ₁ (z, 0)).1, (γ₂ (z, 0)).2) : BundleCoord nx) ∈ Edom := by rwa [← hb₂]
  have hsub₁ : (⟨bundleSection γ₁ (z, 0), h₁⟩ : Edom) =
      ⟨(z, 0, (γ₁ (z, 0)).1, (γ₁ (z, 0)).2), h₁'⟩ := Subtype.ext hb₁
  have hsub₂ : (⟨bundleSection γ₂ (z, 0), h₂⟩ : Edom) =
      ⟨(z, 0, (γ₁ (z, 0)).1, (γ₂ (z, 0)).2), h₂'⟩ := Subtype.ext hb₂
  have hdom₁' : (ε, ⟨(z, 0, (γ₁ (z, 0)).1, (γ₁ (z, 0)).2), h₁'⟩) ∈
      TauCeti.flowDomain (v.toBundleVF Edom) := hsub₁ ▸ hdom₁
  have hdom₂' : (ε, ⟨(z, 0, (γ₁ (z, 0)).1, (γ₂ (z, 0)).2), h₂'⟩) ∈
      TauCeti.flowDomain (v.toBundleVF Edom) := hsub₂ ▸ hdom₂
  have hind := bundleFlow_x_at_zero_indep_u hvx hvu hvu0 hdu0 hconn h₁' h₂' hdom₁' hdom₂'
  simpa only [hsub₁, hsub₂] using hind

/-- Non-vanishing infinitesimal generator implies local injectivity of the flow orbit
(Theorem 2): if
`v.vx p₀.1 ≠ 0`, there exists `δ > 0` such that `ε ↦ (bundleFlow Edom v ε p₀).1.x` is injective on
`Set.Ioo (-δ) δ`. -/
theorem exists_pos_bundleFlow_x_injOn (hvx : ContDiffOn ℝ ∞ v.vx Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu Edom) {p₀ : Edom} (hne : v.vx p₀.1 ≠ 0) :
    ∃ δ > 0, (∀ ε ∈ Set.Ioo (-δ) δ, (ε, p₀) ∈ TauCeti.flowDomain (v.toBundleVF Edom)) ∧
      Set.InjOn (fun ε ↦ (bundleFlow Edom v ε p₀).1.x) (Set.Ioo (-δ) δ) := by
  obtain ⟨α, hα⟩ := Function.ne_iff.mp hne
  let g : ℝ → ℝ := fun ε ↦ (bundleFlow Edom v ε p₀).1.x α
  let g' : ℝ → ℝ := fun ε ↦ v.vx (bundleFlow Edom v ε p₀).1 α
  have hJ_open : IsOpen (maximalIntegralCurveInterval (v.toBundleVF Edom) p₀) :=
    isOpen_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ maximalIntegralCurveInterval (v.toBundleVF Edom) p₀ :=
    TauCeti.mem_flowDomain.mp (mem_flowDomain_bundleFlow_zero hvx hvu p₀)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  have hdom₀ : ∀ ε ∈ Set.Ioo (-δ₀) δ₀, (ε, p₀) ∈ TauCeti.flowDomain (v.toBundleVF Edom) :=
    fun ε hε ↦ TauCeti.mem_flowDomain.mpr (hball₀ (by simpa [Metric.mem_ball, Real.dist_eq,
      abs_lt] using hε))
  have hg_deriv : ∀ ε ∈ Set.Ioo (-δ₀) δ₀, HasDerivAt g (g' ε) ε := fun ε hε ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) α).hasFDerivAt.comp_hasDerivAt
      ε ((coordXCLM nx).hasFDerivAt.comp_hasDerivAt ε
        (hasDerivAt_bundleFlow hvx hvu (hdom₀ ε hε)))
  have hg'_cont : ContinuousAt g' 0 := by
    have hflow0 :=
      (hasDerivAt_bundleFlow hvx hvu (hdom₀ 0 ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩)).continuousAt
    have hvx_cont : ContinuousAt (fun y : BundleCoord nx ↦ v.vx y α)
        (bundleFlow Edom v 0 p₀).1 := by
      rw [bundleFlow_zero]
      exact (continuous_apply α).continuousAt.comp
        ((hvx p₀.1 p₀.2).continuousWithinAt.continuousAt (Edom.isOpen.mem_nhds p₀.2))
    exact ContinuousAt.comp (f := fun s ↦ (bundleFlow Edom v s p₀).1) hvx_cont hflow0
  have hg'0 : g' 0 = v.vx p₀.1 α := by simp [g']
  rcases lt_trichotomy (v.vx p₀.1 α) 0 with hneg | heq | hpos
  · have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), g' ε < 0 :=
      hg'_cont.eventually (Iio_mem_nhds (hg'0 ▸ hneg))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let δ := min δ₀ δ₁
    have hδ : 0 < δ := lt_min hδ₀ hδ₁
    refine ⟨δ, hδ, fun ε hε ↦ hdom₀ ε ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_left _ _)⟩, ?_⟩
    have hanti : StrictAntiOn g (Set.Ioo (-δ) δ) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo (-δ) δ) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
      · exact (hg_deriv ε ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
          lt_of_lt_of_le hε.2 (min_le_left _ _)⟩).continuousAt.continuousWithinAt
      · rw [interior_Ioo] at hε
        rw [(hg_deriv ε ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
          lt_of_lt_of_le hε.2 (min_le_left _ _)⟩).deriv]
        exact hball₁ ε (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1,
            lt_of_lt_of_le hε.2 (min_le_right _ _)⟩)
    intro ε₁ hε₁ ε₂ hε₂ h_eq
    exact hanti.injOn hε₁ hε₂ (congrFun h_eq α)
  · exact absurd heq hα
  · have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < g' ε :=
      hg'_cont.eventually (Ioi_mem_nhds (hg'0 ▸ hpos))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let δ := min δ₀ δ₁
    have hδ : 0 < δ := lt_min hδ₀ hδ₁
    refine ⟨δ, hδ, fun ε hε ↦ hdom₀ ε ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_left _ _)⟩, ?_⟩
    have hmono : StrictMonoOn g (Set.Ioo (-δ) δ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
      · exact (hg_deriv ε ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
          lt_of_lt_of_le hε.2 (min_le_left _ _)⟩).continuousAt.continuousWithinAt
      · rw [interior_Ioo] at hε
        rw [(hg_deriv ε ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
          lt_of_lt_of_le hε.2 (min_le_left _ _)⟩).deriv]
        exact hball₁ ε (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1,
            lt_of_lt_of_le hε.2 (min_le_right _ _)⟩)
    intro ε₁ hε₁ ε₂ hε₂ h_eq
    exact hmono.injOn hε₁ hε₂ (congrFun h_eq α)

end InitialConditionAndInput

/-! ### 3. Indistinguishability, observability, and Theorem 2 -/

section NonObservabilityTheorem

variable {nx nA nB : ℕ} (osys : NonlinearOutputPDESystem nx nA nB)

private theorem isPDESolution_contDiffOn {sys : NonlinearPDESystem nx nA nB} {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (h : sys.IsPDESolution T γ) :
    ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T) :=
  (NonlinearPDESystem.isPDEOnlySolution_def sys T γ ▸
    (NonlinearPDESystem.isPDESolution_def sys T γ ▸ h).1).1

private theorem isPDESolution_mem_edom {sys : NonlinearPDESystem nx nA nB} {T : Set ℝ}
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (h : sys.IsPDESolution T γ) :
    ∀ p ∈ closedSpatialDom ×ˢ T, bundleSection γ p ∈ sys.Edom :=
  (NonlinearPDESystem.isPDEOnlySolution_def sys T γ ▸
    (NonlinearPDESystem.isPDESolution_def sys T γ ▸ h).1).2.1

/-- Predicate stating that a section `γ` on `[0, 1] × T` has initial state `x₀ : ℝ → (Fin nx → ℝ)`
at `t = 0` and input trajectory `u : ℝ → ℝ`. -/
def NonlinearOutputPDESystem.HasInitialAndInput
    (_osys : NonlinearOutputPDESystem nx nA nB) (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (x₀ : ℝ → (Fin nx → ℝ)) (u : ℝ → ℝ) : Prop :=
  (∀ z ∈ closedSpatialDom, (γ (z, 0)).1 = x₀ z) ∧
  (∀ z ∈ closedSpatialDom, ∀ t ∈ T, (γ (z, t)).2 = u t)

theorem NonlinearOutputPDESystem.hasInitialAndInput_def (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (x₀ : ℝ → (Fin nx → ℝ)) (u : ℝ → ℝ) :
    osys.HasInitialAndInput T γ x₀ u =
      ((∀ z ∈ closedSpatialDom, (γ (z, 0)).1 = x₀ z) ∧
      (∀ z ∈ closedSpatialDom, ∀ t ∈ T, (γ (z, t)).2 = u t)) := by rfl

theorem NonlinearOutputPDESystem.hasInitialAndInput_iff (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (x₀ : ℝ → (Fin nx → ℝ)) (u : ℝ → ℝ) :
    osys.HasInitialAndInput T γ x₀ u ↔
      ((∀ z ∈ closedSpatialDom, (γ (z, 0)).1 = x₀ z) ∧
      (∀ z ∈ closedSpatialDom, ∀ t ∈ T, (γ (z, t)).2 = u t)) := by exact Iff.rfl

/-- Well-posedness (Section II): for every admissible initial condition
`x₀ ∈ X₀` and admissible input `u ∈ U`, there exists a smooth solution of `osys` on `[0, 1] × T`
with initial state `x₀` and input `u`, uniquely determined on `[0, 1] × T`. -/
def NonlinearOutputPDESystem.IsWellPosedOn (T : Set ℝ)
    (U : Set (ℝ → ℝ)) (X₀ : Set (ℝ → (Fin nx → ℝ))) : Prop :=
  ∀ x₀ ∈ X₀, ∀ u ∈ U,
    (∃ γ, osys.IsPDESolution T γ ∧ osys.HasInitialAndInput T γ x₀ u) ∧
    (∀ γ₁ γ₂, osys.IsPDESolution T γ₁ → osys.HasInitialAndInput T γ₁ x₀ u →
      osys.IsPDESolution T γ₂ → osys.HasInitialAndInput T γ₂ x₀ u →
      ∀ p ∈ closedSpatialDom ×ˢ T, γ₁ p = γ₂ p)

theorem NonlinearOutputPDESystem.isWellPosedOn_def (T : Set ℝ)
    (U : Set (ℝ → ℝ)) (X₀ : Set (ℝ → (Fin nx → ℝ))) :
    osys.IsWellPosedOn T U X₀ =
      (∀ x₀ ∈ X₀, ∀ u ∈ U,
        (∃ γ, osys.IsPDESolution T γ ∧ osys.HasInitialAndInput T γ x₀ u) ∧
        (∀ γ₁ γ₂, osys.IsPDESolution T γ₁ → osys.HasInitialAndInput T γ₁ x₀ u →
          osys.IsPDESolution T γ₂ → osys.HasInitialAndInput T γ₂ x₀ u →
          ∀ p ∈ closedSpatialDom ×ˢ T, γ₁ p = γ₂ p)) := by rfl

/-- Indistinguishability of two initial conditions `x₀, x₁` (Section I):
for every admissible input `u ∈ U`, solutions exist from both `x₀` and `x₁` and produce the exact
same output trajectory on `T`. -/
def NonlinearOutputPDESystem.IndistinguishableOn (T : Set ℝ)
    (U : Set (ℝ → ℝ)) (x₀ x₁ : ℝ → (Fin nx → ℝ)) : Prop :=
  ∀ u ∈ U,
    (∃ γ₀, osys.IsPDESolution T γ₀ ∧ osys.HasInitialAndInput T γ₀ x₀ u) ∧
    (∃ γ₁, osys.IsPDESolution T γ₁ ∧ osys.HasInitialAndInput T γ₁ x₁ u) ∧
    (∀ γ₀ γ₁, osys.IsPDESolution T γ₀ → osys.HasInitialAndInput T γ₀ x₀ u →
      osys.IsPDESolution T γ₁ → osys.HasInitialAndInput T γ₁ x₁ u →
      ∀ t ∈ T, osys.outputTraj T γ₀ t = osys.outputTraj T γ₁ t)

theorem NonlinearOutputPDESystem.indistinguishableOn_def (T : Set ℝ)
    (U : Set (ℝ → ℝ)) (x₀ x₁ : ℝ → (Fin nx → ℝ)) :
    osys.IndistinguishableOn T U x₀ x₁ =
      (∀ u ∈ U,
        (∃ γ₀, osys.IsPDESolution T γ₀ ∧ osys.HasInitialAndInput T γ₀ x₀ u) ∧
        (∃ γ₁, osys.IsPDESolution T γ₁ ∧ osys.HasInitialAndInput T γ₁ x₁ u) ∧
        (∀ γ₀ γ₁, osys.IsPDESolution T γ₀ → osys.HasInitialAndInput T γ₀ x₀ u →
          osys.IsPDESolution T γ₁ → osys.HasInitialAndInput T γ₁ x₁ u →
          ∀ t ∈ T, osys.outputTraj T γ₀ t = osys.outputTraj T γ₁ t)) := by rfl

/-- Observability on `X₀` (Section I): any two indistinguishable initial
conditions in `X₀` must coincide on `[0, 1]`. -/
def NonlinearOutputPDESystem.IsObservableOn (T : Set ℝ)
    (U : Set (ℝ → ℝ)) (X₀ : Set (ℝ → (Fin nx → ℝ))) : Prop :=
  ∀ x₀ ∈ X₀, ∀ x₁ ∈ X₀, osys.IndistinguishableOn T U x₀ x₁ → Set.EqOn x₀ x₁ closedSpatialDom

theorem NonlinearOutputPDESystem.isObservableOn_def (T : Set ℝ)
    (U : Set (ℝ → ℝ)) (X₀ : Set (ℝ → (Fin nx → ℝ))) :
    osys.IsObservableOn T U X₀ =
      (∀ x₀ ∈ X₀, ∀ x₁ ∈ X₀,
        osys.IndistinguishableOn T U x₀ x₁ → Set.EqOn x₀ x₁ closedSpatialDom) := by rfl

/-- **Theorem 2 (Section IV, solution-orbit version on compact
time domain `T`)**: if a smooth vertical vector field `v` with `v_u = 0`
(Section IV) satisfies `(∂_u v_x)|_{t=0} = 0`
(Theorem 2), annihilates the PDE residual on `S²`
(Section IV), the boundary residuals on `S_A¹`, `S_B¹`
(Section IV), and the output map at `z₀`
(Theorem 2), and does not vanish at `t = 0` along a smooth solution
`γ`, then there is an open interval `(-δ, δ)` around `0` such that `flowSection osys.Edom v ε γ`
(`ε ∈ (-δ, δ)`) forms an infinite family of smooth solutions with the exact same input and output
trajectories and pairwise distinct initial conditions on `[0, 1]`. -/
theorem NonlinearOutputPDESystem.exists_indistinguishable_flowFamily_of_lieDeriv
    (hs : osys.IsSmooth) (hreg : osys.IsRegularBC)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (hTc : IsCompact T) (h0T : (0 : ℝ) ∈ T)
    (hconn : HasPreconnectedInitialInputSlices osys.Edom)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx osys.Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu osys.Edom)
    (hvu0 : ∀ y ∈ osys.Edom, v.vu y = 0)
    (hdu0 : ∀ p ∈ osys.Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hpde : ∀ q ∈ osys.pdeVariety, lieDerivJ2 osys.Edom v osys.pdeMap q = 0)
    (hbcA : ∀ q ∈ osys.bdyVarietyA, lieDerivBdy osys.Edom v 0 osys.bdyMapA q = 0)
    (hbcB : ∀ q ∈ osys.bdyVarietyB, lieDerivBdy osys.Edom v 1 osys.bdyMapB q = 0)
    (hout : ∀ q : bdySpaceAt osys.Edom osys.z₀,
      lieDerivBdy osys.Edom v osys.z₀ osys.outputMap q = 0)
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : osys.IsPDESolution T γ)
    {z_star : ℝ} (hz_star : z_star ∈ closedSpatialDom)
    (hne : v.vx (bundleSection γ (z_star, 0)) ≠ 0) :
    ∃ δ > 0,
      (∀ ε ∈ Set.Ioo (-δ) δ, osys.IsPDESolution T (flowSection osys.Edom v ε γ)) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ p ∈ closedSpatialDom ×ˢ T,
        (flowSection osys.Edom v ε γ p).2 = (γ p).2) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ T,
        osys.outputTraj T (flowSection osys.Edom v ε γ) t = osys.outputTraj T γ t) ∧
      (∀ ε₁ ∈ Set.Ioo (-δ) δ, ∀ ε₂ ∈ Set.Ioo (-δ) δ, ε₁ ≠ ε₂ →
        ¬ Set.EqOn (fun z ↦ (flowSection osys.Edom v ε₁ γ (z, 0)).1)
          (fun z ↦ (flowSection osys.Edom v ε₂ γ (z, 0)).1) closedSpatialDom) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ,
        (∀ z ∈ closedSpatialDom, (γ' (z, 0)).1 = (γ (z, 0)).1) →
        (∀ z ∈ closedSpatialDom, ∃ h : bundleSection γ' (z, 0) ∈ osys.Edom,
          (ε, ⟨bundleSection γ' (z, 0), h⟩) ∈ TauCeti.flowDomain (v.toBundleVF osys.Edom)) →
        ∀ z ∈ closedSpatialDom,
          (flowSection osys.Edom v ε γ' (z, 0)).1 = (flowSection osys.Edom v ε γ (z, 0)).1) := by
  have hsymm := osys.isVerticalSymmetryGroup_of_lieDeriv hs.1 hreg hT hvx hvu hpde hbcA hbcB
  rw [NonlinearPDESystem.isVerticalSymmetryGroup_def] at hsymm
  have hγ_cd := isPDESolution_contDiffOn hγ
  have hγE := isPDESolution_mem_edom hγ
  have hcont_b : ContinuousOn (fun p ↦ bundleSection γ p) (closedSpatialDom ×ˢ T) :=
    (contDiffOn_bundleSection hγ_cd).continuousOn
  let Kset : Set osys.Edom :=
    {x : osys.Edom | ∃ p ∈ closedSpatialDom ×ˢ T, x.1 = bundleSection γ p}
  have hK : IsCompact Kset := by
    have hKc : IsCompact (closedSpatialDom ×ˢ T) := isCompact_closedSpatialDom.prod hTc
    let φ : (closedSpatialDom ×ˢ T) → osys.Edom := fun p ↦ ⟨bundleSection γ p.1, hγE p.1 p.2⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk (hcont_b.domRestrict) _
    have hK_eq : Kset = Set.range φ := by
      ext x
      constructor
      · rintro ⟨p, hp, hpx⟩; exact ⟨⟨p, hp⟩, Subtype.ext hpx.symm⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    rw [hK_eq]
    have : CompactSpace (closedSpatialDom ×ˢ T) := isCompact_iff_compactSpace.mp hKc
    exact isCompact_range hφ_cont
  obtain ⟨δ₁, hδ₁, hflow⟩ := exists_pos_forall_mem_flowDomain_of_isCompact hvx hvu hK
  have hstar_mem : bundleSection γ (z_star, 0) ∈ osys.Edom :=
    hγE (z_star, 0) ⟨hz_star, h0T⟩
  let p₀ : osys.Edom := ⟨bundleSection γ (z_star, 0), hstar_mem⟩
  obtain ⟨δ₂, hδ₂, _, hinj⟩ := exists_pos_bundleFlow_x_injOn hvx hvu (p₀ := p₀) hne
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₁) δ₁ := fun ε hε ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hsub₂ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₂) δ₂ := fun ε hε ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  have hdom_all : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ p ∈ closedSpatialDom ×ˢ T,
      ∃ h : bundleSection γ p ∈ osys.Edom,
        (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF osys.Edom) :=
    fun ε hε p hp ↦ ⟨hγE p hp, hflow ε (hsub₁ hε) ⟨bundleSection γ p, hγE p hp⟩
      ⟨p, hp, rfl⟩⟩
  refine ⟨δ, hδ, fun ε hε ↦ hsymm ε γ hγ (hdom_all ε hε), ?_, ?_, ?_, ?_⟩
  · intro ε hε p hp
    exact flowSection_snd_eq_of_vu_eq_zero hvx hvu hvu0 hγE
      (fun q hq hqE ↦ (hdom_all ε hε q hq).2) hp
  · intro ε hε t ht
    have hpE : bundleSection γ (osys.z₀, t) ∈ osys.Edom := hγE (osys.z₀, t) ⟨osys.hz₀, ht⟩
    exact osys.outputTraj_flowSection_eq hs hT hvx hvu hout hγ_cd ht hpE
      (hdom_all ε hε (osys.z₀, t) ⟨osys.hz₀, ht⟩).2
  · intro ε₁ hε₁ ε₂ hε₂ hne_ε heq_on
    have h1 := flowSection_apply_mem osys.Edom v hstar_mem (ε := ε₁)
    have h2 := flowSection_apply_mem osys.Edom v hstar_mem (ε := ε₂)
    have heq_star := heq_on hz_star
    dsimp only at heq_star
    rw [h1, h2] at heq_star
    exact hne_ε (hinj (hsub₂ hε₁) (hsub₂ hε₂) heq_star)
  · intro ε hε γ' hinit hdom' z hz
    have hγE0 : bundleSection γ (z, 0) ∈ osys.Edom := hγE (z, 0) ⟨hz, h0T⟩
    obtain ⟨hγ'E, hdom'z⟩ := hdom' z hz
    exact flowSection_initial_state_indep_u hvx hvu hvu0 hdu0 hconn (hinit z hz) hγ'E hγE0
      hdom'z (hdom_all ε hε (z, 0) ⟨hz, h0T⟩).2

/-- **Theorem 2 (Section IV, complete-flow version on arbitrary
time domain `T` such as `[0, ∞)`)**: when the vertical flow `bundleFlow osys.Edom v` is globally
defined in `ε` on `osys.Edom`, the same conclusions hold on any `UniqueDiffOn ℝ T` with `0 ∈ T`
without compactness of `T`. -/
theorem NonlinearOutputPDESystem.exists_indistinguishable_flowFamily_of_lieDeriv_complete
    (hs : osys.IsSmooth) (hreg : osys.IsRegularBC)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    (hconn : HasPreconnectedInitialInputSlices osys.Edom)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx osys.Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu osys.Edom)
    (hcomp : ∀ (ε : ℝ) (p : osys.Edom),
      (ε, p) ∈ TauCeti.flowDomain (v.toBundleVF osys.Edom))
    (hvu0 : ∀ y ∈ osys.Edom, v.vu y = 0)
    (hdu0 : ∀ p ∈ osys.Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hpde : ∀ q ∈ osys.pdeVariety, lieDerivJ2 osys.Edom v osys.pdeMap q = 0)
    (hbcA : ∀ q ∈ osys.bdyVarietyA, lieDerivBdy osys.Edom v 0 osys.bdyMapA q = 0)
    (hbcB : ∀ q ∈ osys.bdyVarietyB, lieDerivBdy osys.Edom v 1 osys.bdyMapB q = 0)
    (hout : ∀ q : bdySpaceAt osys.Edom osys.z₀,
      lieDerivBdy osys.Edom v osys.z₀ osys.outputMap q = 0)
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : osys.IsPDESolution T γ)
    {z_star : ℝ} (hz_star : z_star ∈ closedSpatialDom)
    (hne : v.vx (bundleSection γ (z_star, 0)) ≠ 0) :
    ∃ δ > 0,
      (∀ ε : ℝ, osys.IsPDESolution T (flowSection osys.Edom v ε γ)) ∧
      (∀ ε : ℝ, ∀ p ∈ closedSpatialDom ×ˢ T,
        (flowSection osys.Edom v ε γ p).2 = (γ p).2) ∧
      (∀ ε : ℝ, ∀ t ∈ T,
        osys.outputTraj T (flowSection osys.Edom v ε γ) t = osys.outputTraj T γ t) ∧
      (∀ ε₁ ∈ Set.Ioo (-δ) δ, ∀ ε₂ ∈ Set.Ioo (-δ) δ, ε₁ ≠ ε₂ →
        ¬ Set.EqOn (fun z ↦ (flowSection osys.Edom v ε₁ γ (z, 0)).1)
          (fun z ↦ (flowSection osys.Edom v ε₂ γ (z, 0)).1) closedSpatialDom) ∧
      (∀ ε : ℝ, ∀ γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ,
        (∀ z ∈ closedSpatialDom, (γ' (z, 0)).1 = (γ (z, 0)).1) →
        (∀ z ∈ closedSpatialDom, bundleSection γ' (z, 0) ∈ osys.Edom) →
        ∀ z ∈ closedSpatialDom,
          (flowSection osys.Edom v ε γ' (z, 0)).1 = (flowSection osys.Edom v ε γ (z, 0)).1) := by
  have hsymm := osys.isVerticalSymmetryGroup_of_lieDeriv hs.1 hreg hT hvx hvu hpde hbcA hbcB
  rw [NonlinearPDESystem.isVerticalSymmetryGroup_def] at hsymm
  have hγ_cd := isPDESolution_contDiffOn hγ
  have hγE := isPDESolution_mem_edom hγ
  have hstar_mem : bundleSection γ (z_star, 0) ∈ osys.Edom :=
    hγE (z_star, 0) ⟨hz_star, h0T⟩
  let p₀ : osys.Edom := ⟨bundleSection γ (z_star, 0), hstar_mem⟩
  obtain ⟨δ, hδ, _, hinj⟩ := exists_pos_bundleFlow_x_injOn hvx hvu (p₀ := p₀) hne
  have hdom_all : ∀ ε : ℝ, ∀ p ∈ closedSpatialDom ×ˢ T,
      ∃ h : bundleSection γ p ∈ osys.Edom,
        (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF osys.Edom) :=
    fun ε p hp ↦ ⟨hγE p hp, hcomp ε ⟨bundleSection γ p, hγE p hp⟩⟩
  refine ⟨δ, hδ, fun ε ↦ hsymm ε γ hγ (hdom_all ε), ?_, ?_, ?_, ?_⟩
  · intro ε p hp
    exact flowSection_snd_eq_of_vu_eq_zero hvx hvu hvu0 hγE
      (fun q _ hqE ↦ hcomp ε ⟨bundleSection γ q, hqE⟩) hp
  · intro ε t ht
    have hpE : bundleSection γ (osys.z₀, t) ∈ osys.Edom := hγE (osys.z₀, t) ⟨osys.hz₀, ht⟩
    exact osys.outputTraj_flowSection_eq hs hT hvx hvu hout hγ_cd ht hpE
      (hcomp ε ⟨bundleSection γ (osys.z₀, t), hpE⟩)
  · intro ε₁ hε₁ ε₂ hε₂ hne_ε heq_on
    have h1 := flowSection_apply_mem osys.Edom v hstar_mem (ε := ε₁)
    have h2 := flowSection_apply_mem osys.Edom v hstar_mem (ε := ε₂)
    have heq_star := heq_on hz_star
    dsimp only at heq_star
    rw [h1, h2] at heq_star
    exact hne_ε (hinj hε₁ hε₂ heq_star)
  · intro ε γ' hinit hγ'E z hz
    have hγE0 : bundleSection γ (z, 0) ∈ osys.Edom := hγE (z, 0) ⟨hz, h0T⟩
    exact flowSection_initial_state_indep_u hvx hvu hvu0 hdu0 hconn (hinit z hz) (hγ'E z hz) hγE0
      (hcomp ε ⟨bundleSection γ' (z, 0), hγ'E z hz⟩)
      (hcomp ε ⟨bundleSection γ (z, 0), hγE0⟩)

/-- **Theorem 2 (Section IV, system-level non-observability)**:
under well-posedness on `(T, U, X₀)` and a forward-complete (`0 ≤ ε`) vertical symmetry generator
`v` preserving `X₀` and satisfying the infinitesimal conditions of Theorem 2, if some
admissible initial condition `x₀ ∈ X₀` passes
through a point where `v_x|_{t=0} ≠ 0`, then `osys` is **not** observable
(`¬ osys.IsObservableOn T U X₀`). -/
theorem NonlinearOutputPDESystem.not_observableOn_of_lieDeriv
    (hs : osys.IsSmooth) (hreg : osys.IsRegularBC)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty)
    {X₀ : Set (ℝ → (Fin nx → ℝ))} (hwp : osys.IsWellPosedOn T U X₀)
    (hconn : HasPreconnectedInitialInputSlices osys.Edom)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx osys.Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu osys.Edom)
    (hcomp : ∀ (ε : ℝ), 0 ≤ ε → ∀ (p : osys.Edom),
      (ε, p) ∈ TauCeti.flowDomain (v.toBundleVF osys.Edom))
    (hvu0 : ∀ y ∈ osys.Edom, v.vu y = 0)
    (hdu0 : ∀ p ∈ osys.Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hpde : ∀ q ∈ osys.pdeVariety, lieDerivJ2 osys.Edom v osys.pdeMap q = 0)
    (hbcA : ∀ q ∈ osys.bdyVarietyA, lieDerivBdy osys.Edom v 0 osys.bdyMapA q = 0)
    (hbcB : ∀ q ∈ osys.bdyVarietyB, lieDerivBdy osys.Edom v 1 osys.bdyMapB q = 0)
    (hout : ∀ q : bdySpaceAt osys.Edom osys.z₀,
      lieDerivBdy osys.Edom v osys.z₀ osys.outputMap q = 0)
    {x₀ : ℝ → (Fin nx → ℝ)} (hx₀ : x₀ ∈ X₀)
    (hX₀_inv : ∀ ε : ℝ, 0 ≤ ε → ∀ γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ,
      osys.IsPDESolution T γ → (∀ z ∈ closedSpatialDom, (γ (z, 0)).1 = x₀ z) →
      (fun z ↦ (flowSection osys.Edom v ε γ (z, 0)).1) ∈ X₀)
    {z_star u_star : ℝ} (hz_star : z_star ∈ closedSpatialDom)
    (hstar_mem : ((z_star, 0, x₀ z_star, u_star) : BundleCoord nx) ∈ osys.Edom)
    (hne : v.vx (z_star, 0, x₀ z_star, u_star) ≠ 0) :
    ¬ osys.IsObservableOn T U X₀ := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨⟨γ₀, hγ₀_sol, hγ₀_init⟩, _⟩ := hwp x₀ hx₀ u₀ hu₀
  have hγ₀_star_mem : bundleSection γ₀ (z_star, 0) ∈ osys.Edom :=
    isPDESolution_mem_edom hγ₀_sol (z_star, 0) ⟨hz_star, h0T⟩
  have hγ₀_star_eq : bundleSection γ₀ (z_star, 0) =
      (z_star, 0, x₀ z_star, (γ₀ (z_star, 0)).2) := by
    rw [bundleSection_def, hγ₀_init.1 z_star hz_star]
  have hne_γ₀ : v.vx (bundleSection γ₀ (z_star, 0)) ≠ 0 := by
    rw [hγ₀_star_eq]
    have hstar_mem' :
        ((z_star, 0, x₀ z_star, (γ₀ (z_star, 0)).2) : BundleCoord nx) ∈ osys.Edom := by
      rwa [← hγ₀_star_eq]
    rwa [vx_at_zero_eq_of_mem_Edom hvx hdu0 hconn hstar_mem' hstar_mem]
  let p₀ : osys.Edom := ⟨bundleSection γ₀ (z_star, 0), hγ₀_star_mem⟩
  obtain ⟨δ, hδ, _, hinj⟩ := exists_pos_bundleFlow_x_injOn hvx hvu (p₀ := p₀) hne_γ₀
  let ε₁ := δ / 2
  have hε₁_pos : 0 < ε₁ := half_pos hδ
  have hε₁_nonneg : 0 ≤ ε₁ := hε₁_pos.le
  have hε₁_mem : ε₁ ∈ Set.Ioo (-δ) δ := ⟨(neg_lt_zero.mpr hδ).trans hε₁_pos, half_lt_self hδ⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let x₁ : ℝ → (Fin nx → ℝ) := fun z ↦ (flowSection osys.Edom v ε₁ γ₀ (z, 0)).1
  have hx₁ : x₁ ∈ X₀ := hX₀_inv ε₁ hε₁_nonneg γ₀ hγ₀_sol hγ₀_init.1
  intro hobs
  have hind : osys.IndistinguishableOn T U x₀ x₁ := by
    intro u hu
    obtain ⟨⟨γu, hγu_sol, hγu_init⟩, _⟩ := hwp x₀ hx₀ u hu
    obtain ⟨⟨γ₁u, hγ₁u_sol, hγ₁u_init⟩, _⟩ := hwp x₁ hx₁ u hu
    refine ⟨⟨γu, hγu_sol, hγu_init⟩, ⟨γ₁u, hγ₁u_sol, hγ₁u_init⟩, ?_⟩
    intro γa γb ha_sol ha_init hb_sol hb_init t ht
    let γflow := flowSection osys.Edom v ε₁ γa
    have hsymm := osys.isVerticalSymmetryGroup_of_lieDeriv hs.1 hreg hT hvx hvu hpde hbcA hbcB
    rw [NonlinearPDESystem.isVerticalSymmetryGroup_def] at hsymm
    have haE := isPDESolution_mem_edom ha_sol
    have hflow_sol : osys.IsPDESolution T γflow := hsymm ε₁ γa ha_sol
      (fun p hp ↦ ⟨haE p hp, hcomp ε₁ hε₁_nonneg ⟨bundleSection γa p, haE p hp⟩⟩)
    have hflow_init : osys.HasInitialAndInput T γflow x₁ u := by
      refine ⟨fun z hz ↦ ?_, fun z hz s hsT ↦ ?_⟩
      · exact flowSection_initial_state_indep_u hvx hvu hvu0 hdu0 hconn
          ((ha_init.1 z hz).trans (hγ₀_init.1 z hz).symm)
          (haE (z, 0) ⟨hz, h0T⟩) (isPDESolution_mem_edom hγ₀_sol (z, 0) ⟨hz, h0T⟩)
          (hcomp ε₁ hε₁_nonneg ⟨bundleSection γa (z, 0), haE (z, 0) ⟨hz, h0T⟩⟩)
          (hcomp ε₁ hε₁_nonneg
            ⟨bundleSection γ₀ (z, 0), isPDESolution_mem_edom hγ₀_sol (z, 0) ⟨hz, h0T⟩⟩)
      · exact (flowSection_snd_eq_of_vu_eq_zero hvx hvu hvu0 haE
          (fun q _ hqE ↦ hcomp ε₁ hε₁_nonneg ⟨bundleSection γa q, hqE⟩) ⟨hz, hsT⟩).trans
          (ha_init.2 z hz s hsT)
    have hb_eq_flow : γb (osys.z₀, t) = γflow (osys.z₀, t) :=
      (hwp x₁ hx₁ u hu).2 γb γflow hb_sol hb_init hflow_sol hflow_init
        (osys.z₀, t) ⟨osys.hz₀, ht⟩
    have hout_eq : osys.outputTraj T γb t = osys.outputTraj T γflow t := by
      have heq_on : Set.EqOn γb γflow (closedSpatialDom ×ˢ T) := fun p hp ↦
        (hwp x₁ hx₁ u hu).2 γb γflow hb_sol hb_init hflow_sol hflow_init p hp
      have hfst_eq : fderivWithin ℝ (fun q ↦ (γb q).1) (closedSpatialDom ×ˢ T) (osys.z₀, t) =
          fderivWithin ℝ (fun q ↦ (γflow q).1) (closedSpatialDom ×ˢ T) (osys.z₀, t) :=
        fderivWithin_congr (fun p hp ↦ congrArg Prod.fst (heq_on hp))
          (congrArg Prod.fst hb_eq_flow)
      simp only [NonlinearOutputPDESystem.outputTraj_def, hb_eq_flow, j1SectionAt_xz,
        partialZ_def, hfst_eq]
    rw [hout_eq]
    exact (osys.outputTraj_flowSection_eq hs hT hvx hvu hout (isPDESolution_contDiffOn ha_sol) ht
      (haE (osys.z₀, t) ⟨osys.hz₀, ht⟩)
      (hcomp ε₁ hε₁_nonneg ⟨bundleSection γa (osys.z₀, t),
        haE (osys.z₀, t) ⟨osys.hz₀, ht⟩⟩)).symm
  have heq01 := hobs x₀ hx₀ x₁ hx₁ hind
  have h0_star : (bundleFlow osys.Edom v (0 : ℝ) p₀).1.x = x₀ z_star := by
    rw [bundleFlow_zero]; exact hγ₀_init.1 z_star hz_star
  have h1_star : (bundleFlow osys.Edom v ε₁ p₀).1.x = x₁ z_star :=
    (congrArg Prod.fst (flowSection_apply_mem osys.Edom v hγ₀_star_mem (ε := ε₁))).symm
  exact hε₁_pos.ne (hinj h0_mem hε₁_mem (h0_star.trans ((heq01 hz_star).trans h1_star.symm)))

end NonObservabilityTheorem

/-! ### 4. Distributed-output systems (Section V) -/

section DistributedOutput

/-- Second-order nonlinear PDE system with a distributed output `y(t)(z) = c(z, t, x(z, t),
∂_z x(z, t))` over `z ∈ [0, 1]` (Section V). -/
@[ext]
structure NonlinearDistributedOutputPDESystem (nx nA nB : ℕ) extends
    NonlinearPDESystem nx nA nB where
  /-- Distributed output map `c(z, t, x, x_z)`. -/
  c : ℝ × ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) → ℝ

variable {nx nA nB : ℕ} (dsys : NonlinearDistributedOutputPDESystem nx nA nB)

/-- Distributed output map on `jet1Space dsys.Edom`. -/
def NonlinearDistributedOutputPDESystem.outputMap (q : jet1Space dsys.Edom) : ℝ :=
  dsys.c (q.1.base.z, q.1.base.t, q.1.base.x, q.1.xz)

theorem NonlinearDistributedOutputPDESystem.outputMap_def (q : jet1Space dsys.Edom) :
    dsys.outputMap q = dsys.c (q.1.base.z, q.1.base.t, q.1.base.x, q.1.xz) := by rfl

/-- Smoothness (`C^∞`) of PDE, BCs, and distributed output `c`. -/
def NonlinearDistributedOutputPDESystem.IsSmooth : Prop :=
  dsys.toNonlinearPDESystem.IsSmooth ∧
  ∀ q : jet1Space dsys.Edom, ContDiffAt ℝ ∞ dsys.c (q.1.base.z, q.1.base.t, q.1.base.x, q.1.xz)

theorem NonlinearDistributedOutputPDESystem.isSmooth_iff :
    dsys.IsSmooth ↔
      dsys.toNonlinearPDESystem.IsSmooth ∧
      ∀ q : jet1Space dsys.Edom,
        ContDiffAt ℝ ∞ dsys.c (q.1.base.z, q.1.base.t, q.1.base.x, q.1.xz) := by exact Iff.rfl

/-- Distributed output trajectory `(z, t) ↦ c(z, t, γ_x(z, t), ∂_z γ_x(z, t))` on `[0, 1] × T`. -/
def NonlinearDistributedOutputPDESystem.distributedOutputTraj (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (z t : ℝ) : ℝ :=
  dsys.c (z, t, (γ (z, t)).1, (j1Section γ (closedSpatialDom ×ˢ T) (z, t)).xz)

theorem NonlinearDistributedOutputPDESystem.distributedOutputTraj_def (T : Set ℝ)
    (γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ) (z t : ℝ) :
    dsys.distributedOutputTraj T γ z t =
      dsys.c (z, t, (γ (z, t)).1, (j1Section γ (closedSpatialDom ×ˢ T) (z, t)).xz) := by rfl

/-- Distributed-output non-observability (Section V): if
`L_{j¹(v)} c = 0` on `jet1Space dsys.Edom` (so at every `z ∈ [0, 1]`), then `flowSection`
preserves the distributed output trajectory for all `z ∈ [0, 1]` and `t ∈ T`. -/
theorem NonlinearDistributedOutputPDESystem.distributedOutputTraj_flowSection_eq
    (hs : dsys.IsSmooth) {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {v : VerticalVF nx}
    (hvx : ContDiffOn ℝ ∞ v.vx dsys.Edom) (hvu : ContDiffOn ℝ ∞ v.vu dsys.Edom)
    (hout : ∀ q : jet1Space dsys.Edom, lieDerivJ1 dsys.Edom v dsys.outputMap q = 0)
    {ε : ℝ} {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : ContDiffOn ℝ ∞ γ (closedSpatialDom ×ˢ T))
    {z t : ℝ} (hz : z ∈ closedSpatialDom) (ht : t ∈ T)
    (hpE : bundleSection γ (z, t) ∈ dsys.Edom)
    (hε : (ε, ⟨bundleSection γ (z, t), hpE⟩) ∈
      TauCeti.flowDomain (v.toBundleVF dsys.Edom)) :
    dsys.distributedOutputTraj T (flowSection dsys.Edom v ε γ) z t =
      dsys.distributedOutputTraj T γ z t := by
  let q₁ : jet1Space dsys.Edom := ⟨j1Section γ (closedSpatialDom ×ˢ T) (z, t), hpE⟩
  have hproj : jet1Proj dsys.Edom q₁ = ⟨bundleSection γ (z, t), hpE⟩ := Subtype.ext rfl
  have hε' : (ε, jet1Proj dsys.Edom q₁) ∈ TauCeti.flowDomain (v.toBundleVF dsys.Edom) := by
    rwa [hproj]
  obtain ⟨hmem1, heq1⟩ := prolong1Flow_eq_flowOf dsys.Edom v hvx hvu hε'
  let V := j1VF dsys.Edom v
  let J := maximalIntegralCurveInterval V q₁
  have hcmdV : ContMDiff 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, Jet1Coord nx).tangent 1
      (fun y : jet1Space dsys.Edom ↦ (⟨y, V y⟩ :
        TangentBundle 𝓘(ℝ, Jet1Coord nx) (jet1Space dsys.Edom))) :=
    (cmdiff_j1VF hvx hvu).of_le (by simp)
  have hmd_out : MDifferentiable 𝓘(ℝ, Jet1Coord nx) 𝓘(ℝ, ℝ) dsys.outputMap := fun q ↦ by
    have harg : ContDiff ℝ ∞ (fun r : Jet1Coord nx ↦ (r.base.z, r.base.t, r.base.x, r.xz)) :=
      (BundleCoord.contDiff_z.comp Jet1Coord.contDiff_base).prodMk
        ((BundleCoord.contDiff_t.comp Jet1Coord.contDiff_base).prodMk
          ((BundleCoord.contDiff_x.comp Jet1Coord.contDiff_base).prodMk Jet1Coord.contDiff_xz))
    exact ((hs.2 q).comp q.1 harg.contDiffAt).contMDiffAt.comp q
      contMDiff_subtype_val.contMDiffAt |>.mdifferentiableAt (by simp)
  have hdiff : ∀ s ∈ J, HasDerivAt (fun r ↦ dsys.outputMap (TauCeti.flowOf V r q₁)) 0 s :=
    fun s hsJ ↦ by
      have hd := TauCeti.hasDerivAt_comp_flowOf hcmdV (TauCeti.mem_flowDomain.mpr hsJ) (hmd_out _)
      have hzero : mvfderiv 𝓘(ℝ, Jet1Coord nx) dsys.outputMap (TauCeti.flowOf V s q₁)
          (V (TauCeti.flowOf V s q₁)) = 0 := hout (TauCeti.flowOf V s q₁)
      rwa [hzero] at hd
  have h0J : (0 : ℝ) ∈ J :=
    TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero hcmdV q₁)
  have hconst := isOpen_maximalIntegralCurveInterval.is_const_of_fderiv_eq_zero
    isPreconnected_maximalIntegralCurveInterval
    (fun s hsJ ↦ (hdiff s hsJ).differentiableAt.differentiableWithinAt)
    (fun s hsJ ↦ by rw [(hdiff s hsJ).hasFDerivAt.fderiv]; ext; simp)
    (TauCeti.mem_flowDomain.mp hmem1) h0J
  have heq_sec := j1Section_flowSection dsys.Edom v hvx hvu hT hγ ⟨hz, ht⟩ hpE hε
  have hpE' : bundleSection (flowSection dsys.Edom v ε γ) (z, t) ∈ dsys.Edom := by
    rw [bundleSection_flowSection_mem dsys.Edom v hvx hvu hpE hε]
    exact (bundleFlow dsys.Edom v ε ⟨bundleSection γ (z, t), hpE⟩).2
  have hsub : (⟨j1Section (flowSection dsys.Edom v ε γ) (closedSpatialDom ×ˢ T) (z, t),
      hpE'⟩ : jet1Space dsys.Edom) = TauCeti.flowOf V ε q₁ := Subtype.ext (heq_sec.trans heq1)
  change dsys.outputMap ⟨j1Section (flowSection dsys.Edom v ε γ) (closedSpatialDom ×ˢ T) (z, t),
    hpE'⟩ = dsys.outputMap q₁
  rw [hsub]
  simpa only [TauCeti.flowOf_zero] using hconst

/-- Distributed-output version of Theorem 2 (Section V):
when `L_{j¹(v)} c = 0` on `jet1Space dsys.Edom` (all `z ∈ [0, 1]`), `flowSection dsys.Edom v ε γ`
preserves both the input trajectory and the entire distributed output trajectory on `[0, 1] × T`
while deforming the initial state. -/
theorem NonlinearDistributedOutputPDESystem.exists_indistinguishable_flowFamily_of_lieDeriv
    (hs : dsys.IsSmooth) (hreg : dsys.IsRegularBC)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (hTc : IsCompact T) (h0T : (0 : ℝ) ∈ T)
    (hconn : HasPreconnectedInitialInputSlices dsys.Edom)
    {v : VerticalVF nx} (hvx : ContDiffOn ℝ ∞ v.vx dsys.Edom)
    (hvu : ContDiffOn ℝ ∞ v.vu dsys.Edom)
    (hvu0 : ∀ y ∈ dsys.Edom, v.vu y = 0)
    (hdu0 : ∀ p ∈ dsys.Edom, p.t = 0 → deriv (fun u' : ℝ ↦ v.vx (p.z, 0, p.x, u')) p.u = 0)
    (hpde : ∀ q ∈ dsys.pdeVariety, lieDerivJ2 dsys.Edom v dsys.pdeMap q = 0)
    (hbcA : ∀ q ∈ dsys.bdyVarietyA, lieDerivBdy dsys.Edom v 0 dsys.bdyMapA q = 0)
    (hbcB : ∀ q ∈ dsys.bdyVarietyB, lieDerivBdy dsys.Edom v 1 dsys.bdyMapB q = 0)
    (hout : ∀ q : jet1Space dsys.Edom, lieDerivJ1 dsys.Edom v dsys.outputMap q = 0)
    {γ : ℝ × ℝ → (Fin nx → ℝ) × ℝ} (hγ : dsys.IsPDESolution T γ)
    {z_star : ℝ} (hz_star : z_star ∈ closedSpatialDom)
    (hne : v.vx (bundleSection γ (z_star, 0)) ≠ 0) :
    ∃ δ > 0,
      (∀ ε ∈ Set.Ioo (-δ) δ, dsys.IsPDESolution T (flowSection dsys.Edom v ε γ)) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ p ∈ closedSpatialDom ×ˢ T,
        (flowSection dsys.Edom v ε γ p).2 = (γ p).2) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ z ∈ closedSpatialDom, ∀ t ∈ T,
        dsys.distributedOutputTraj T (flowSection dsys.Edom v ε γ) z t =
          dsys.distributedOutputTraj T γ z t) ∧
      (∀ ε₁ ∈ Set.Ioo (-δ) δ, ∀ ε₂ ∈ Set.Ioo (-δ) δ, ε₁ ≠ ε₂ →
        ¬ Set.EqOn (fun z ↦ (flowSection dsys.Edom v ε₁ γ (z, 0)).1)
          (fun z ↦ (flowSection dsys.Edom v ε₂ γ (z, 0)).1) closedSpatialDom) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ γ' : ℝ × ℝ → (Fin nx → ℝ) × ℝ,
        (∀ z ∈ closedSpatialDom, (γ' (z, 0)).1 = (γ (z, 0)).1) →
        (∀ z ∈ closedSpatialDom, ∃ h : bundleSection γ' (z, 0) ∈ dsys.Edom,
          (ε, ⟨bundleSection γ' (z, 0), h⟩) ∈ TauCeti.flowDomain (v.toBundleVF dsys.Edom)) →
        ∀ z ∈ closedSpatialDom,
          (flowSection dsys.Edom v ε γ' (z, 0)).1 = (flowSection dsys.Edom v ε γ (z, 0)).1) := by
  have hsymm := dsys.isVerticalSymmetryGroup_of_lieDeriv hs.1 hreg hT hvx hvu hpde hbcA hbcB
  rw [NonlinearPDESystem.isVerticalSymmetryGroup_def] at hsymm
  have hγ_cd := isPDESolution_contDiffOn hγ
  have hγE := isPDESolution_mem_edom hγ
  have hcont_b : ContinuousOn (fun p ↦ bundleSection γ p) (closedSpatialDom ×ˢ T) :=
    (contDiffOn_bundleSection hγ_cd).continuousOn
  let Kset : Set dsys.Edom :=
    {x : dsys.Edom | ∃ p ∈ closedSpatialDom ×ˢ T, x.1 = bundleSection γ p}
  have hK : IsCompact Kset := by
    have hKc : IsCompact (closedSpatialDom ×ˢ T) := isCompact_closedSpatialDom.prod hTc
    let φ : (closedSpatialDom ×ˢ T) → dsys.Edom := fun p ↦ ⟨bundleSection γ p.1, hγE p.1 p.2⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk (hcont_b.domRestrict) _
    have hK_eq : Kset = Set.range φ := by
      ext x
      constructor
      · rintro ⟨p, hp, hpx⟩; exact ⟨⟨p, hp⟩, Subtype.ext hpx.symm⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    rw [hK_eq]
    have : CompactSpace (closedSpatialDom ×ˢ T) := isCompact_iff_compactSpace.mp hKc
    exact isCompact_range hφ_cont
  obtain ⟨δ₁, hδ₁, hflow⟩ := exists_pos_forall_mem_flowDomain_of_isCompact hvx hvu hK
  have hstar_mem : bundleSection γ (z_star, 0) ∈ dsys.Edom :=
    hγE (z_star, 0) ⟨hz_star, h0T⟩
  let p₀ : dsys.Edom := ⟨bundleSection γ (z_star, 0), hstar_mem⟩
  obtain ⟨δ₂, hδ₂, _, hinj⟩ := exists_pos_bundleFlow_x_injOn hvx hvu (p₀ := p₀) hne
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₁) δ₁ := fun ε hε ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hsub₂ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₂) δ₂ := fun ε hε ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  have hdom_all : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ p ∈ closedSpatialDom ×ˢ T,
      ∃ h : bundleSection γ p ∈ dsys.Edom,
        (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain (v.toBundleVF dsys.Edom) :=
    fun ε hε p hp ↦ ⟨hγE p hp, hflow ε (hsub₁ hε) ⟨bundleSection γ p, hγE p hp⟩
      ⟨p, hp, rfl⟩⟩
  refine ⟨δ, hδ, fun ε hε ↦ hsymm ε γ hγ (hdom_all ε hε), ?_, ?_, ?_, ?_⟩
  · intro ε hε p hp
    exact flowSection_snd_eq_of_vu_eq_zero hvx hvu hvu0 hγE
      (fun q hq hqE ↦ (hdom_all ε hε q hq).2) hp
  · intro ε hε z hz t ht
    have hpE : bundleSection γ (z, t) ∈ dsys.Edom := hγE (z, t) ⟨hz, ht⟩
    exact dsys.distributedOutputTraj_flowSection_eq hs hT hvx hvu hout hγ_cd hz ht hpE
      (hdom_all ε hε (z, t) ⟨hz, ht⟩).2
  · intro ε₁ hε₁ ε₂ hε₂ hne_ε heq_on
    have h1 := flowSection_apply_mem dsys.Edom v hstar_mem (ε := ε₁)
    have h2 := flowSection_apply_mem dsys.Edom v hstar_mem (ε := ε₂)
    have heq_star := heq_on hz_star
    dsimp only at heq_star
    rw [h1, h2] at heq_star
    exact hne_ε (hinj (hsub₂ hε₁) (hsub₂ hε₂) heq_star)
  · intro ε hε γ' hinit hdom' z hz
    have hγE0 : bundleSection γ (z, 0) ∈ dsys.Edom := hγE (z, 0) ⟨hz, h0T⟩
    obtain ⟨hγ'E, hdom'z⟩ := hdom' z hz
    exact flowSection_initial_state_indep_u hvx hvu hvu0 hdu0 hconn (hinit z hz) hγ'E hγE0
      hdom'z (hdom_all ε hε (z, 0) ⟨hz, h0T⟩).2

end DistributedOutput

end Papers.arxiv_1804_01717

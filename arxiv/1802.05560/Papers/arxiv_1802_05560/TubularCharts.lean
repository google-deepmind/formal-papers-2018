module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1802_05560.Hypersurface

import PaperLib.Geometry.Euclidean.SignedDistance.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Interval.Set.Basic

/-!
# Local Tubular Diffeomorphisms and Signed-Distance Coordinates

Construction of local tubular diffeomorphisms $(p, t) \mapsto \Theta_0(p) + t\nu(\Theta_0(p))$
around any point $x_0$ of a $C^k$ ($k \ge 2$, $n \ge 1$) implicit hypersurface, together with
$C^k$ regularity and gradient identities for the local signed-distance coordinate $\Phi_0$,
supporting the global and local existence proofs in `Existence.lean`.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.local_tubular_chart_of_implicit`: local tubular diffeomorphism and
  $C^k$ eikonal coordinate around any point of a $C^k$ ($k \ge 2$) implicit hypersurface.

## Source correspondence

- Theorem 1, eqs. (18), (19) (local inverse-function-theorem construction in Section 3):
  `Papers.arxiv_1802_05560.local_tubular_chart_of_implicit`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Local tubular diffeomorphisms and $C^k$ eikonal coordinates -/

section LocalTubularCharts

private lemma contDiffOn_implicitNormal_sub {n : ℕ} {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) :
    ContDiffOn ℝ (k - 1) (implicitNormal Ψ) Ω := by
  refine contDiffOn_implicitNormal hΩ hΨ ?_ hgrad
  induction k using WithTop.recTopCoe with
  | top =>
    change ⊤ - ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ⊤
    exact le_top
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      change ((⊤ : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ _
      rw [← WithTop.coe_sub, ← WithTop.coe_add]
      simp
    | coe m =>
      have hm : 2 ≤ m := by
        have hk' : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((m : ℕ∞) : WithTop ℕ∞) := hk
        rw [WithTop.coe_le_coe] at hk'
        exact_mod_cast hk'
      change ((m : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ _
      rw [← WithTop.coe_sub, ← WithTop.coe_add, WithTop.coe_le_coe]
      norm_cast
      omega

private lemma one_le_sub_one_of_two_le {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k) :
    (1 : WithTop ℕ∞) ≤ k - 1 := by
  induction k using WithTop.recTopCoe with
  | top =>
    change ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞)
    rw [WithTop.top_sub_coe]
    exact le_top
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞)
      rw [← WithTop.coe_sub]
      simp
    | coe m =>
      have hm : 2 ≤ m := by
        have hk' : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((m : ℕ∞) : WithTop ℕ∞) := hk
        rw [WithTop.coe_le_coe] at hk'
        exact_mod_cast hk'
      change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((m : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞)
      rw [← WithTop.coe_sub, WithTop.coe_le_coe]
      have hsub : (m : ℕ∞) - 1 = ((m - 1 : ℕ) : ℕ∞) := by norm_cast
      rw [hsub]
      exact_mod_cast (by omega : 1 ≤ m - 1)

private lemma contDiffAt_normalTubeMap_and_bij {n : ℕ} {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    {ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hω : IsOpen ω₀)
    {Θ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)} (hΘ : ContDiffOn ℝ k Θ ω₀)
    (hinj : ∀ p ∈ ω₀, Function.Injective (fderiv ℝ Θ p))
    (hsub : Θ '' ω₀ ⊆ {t ∈ Ω | Ψ t = 0})
    (hn : 1 ≤ n) (p₀ : EuclideanSpace ℝ (Fin (n - 1))) (hp₀ : p₀ ∈ ω₀) :
    let G : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ Θ z.1 + z.2 • implicitNormal Ψ (Θ z.1)
    ContDiffAt ℝ (k - 1) G (p₀, 0) ∧
    ∃ DG_eq : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt G (DG_eq : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) (p₀, 0) := by
  intro G
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have hk_sub : (1 : WithTop ℕ∞) ≤ k - 1 := one_le_sub_one_of_two_le hk
  have hν_cd : ContDiffOn ℝ (k - 1) (implicitNormal Ψ) Ω :=
    contDiffOn_implicitNormal_sub hk hΩ hΨ hgrad
  have hΘ_sub : ContDiffOn ℝ (k - 1) Θ ω₀ := hΘ.of_le tsub_le_self
  have hG_cdOn : ContDiffOn ℝ (k - 1) G (ω₀ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ (k - 1) (fun z : E' × ℝ ↦ Θ z.1) (ω₀ ×ˢ univ) :=
      hΘ_sub.comp contDiff_fst.contDiffOn (fun z hz ↦ hz.1)
    have hνΘ : ContDiffOn ℝ (k - 1) (fun z : E' × ℝ ↦ implicitNormal Ψ (Θ z.1)) (ω₀ ×ˢ univ) :=
      hν_cd.comp h1 (fun z hz ↦ (hsub ⟨z.1, hz.1, rfl⟩).1)
    exact h1.add (contDiff_snd.contDiffOn.smul hνΘ)
  have hG_cdAt : ContDiffAt ℝ (k - 1) G (p₀, 0) :=
    hG_cdOn.contDiffAt ((hω.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ 0⟩)
  let D : E' →L[ℝ] E := fderiv ℝ Θ p₀
  let n₀ : E := implicitNormal Ψ (Θ p₀)
  have hp₀_S : Θ p₀ ∈ {t ∈ Ω | Ψ t = 0} := hsub ⟨p₀, hp₀, rfl⟩
  have hn₀_norm : ‖n₀‖ = 1 := norm_implicitNormal_eq_one (hgrad _ hp₀_S.1)
  have hn₀_inner : ⟪n₀, n₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_norm, one_pow]
  have hΘ_mem : ∀ᶠ q in 𝓝 p₀, Θ q ∈ {t ∈ Ω | Ψ t = 0} :=
    Filter.Eventually.mono (hω.mem_nhds hp₀) fun q hq ↦ hsub ⟨q, hq, rfl⟩
  have hΘ_cd1 : ContDiffAt ℝ 1 Θ p₀ :=
    ((hΘ p₀ hp₀).contDiffAt (hω.mem_nhds hp₀)).of_le (le_trans (by norm_num) hk)
  have hΘ_diff : DifferentiableAt ℝ Θ p₀ := hΘ_cd1.differentiableAt one_ne_zero
  have hΨ_cd1 : ContDiffAt ℝ 1 Ψ (Θ p₀) :=
    ((hΨ (Θ p₀) hp₀_S.1).contDiffAt (hΩ.mem_nhds hp₀_S.1)).of_le (le_trans (by norm_num) hk)
  have hD_orth : ∀ u : E', ⟪D u, n₀⟫ = 0 := fun u ↦ by
    rw [real_inner_comm]
    exact implicitNormal_orthogonal_chart hΘ_mem hΨ_cd1 hΘ_diff u
  let DG : (E' × ℝ) →L[ℝ] E :=
    D.comp (ContinuousLinearMap.fst ℝ E' ℝ) +
      (ContinuousLinearMap.snd ℝ E' ℝ).smulRight n₀
  have hDG_inj : Function.Injective DG := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, s⟩ hus
    have h1 : ⟪D u + s • n₀, n₀⟫ = 0 := by
      have : DG (u, s) = D u + s • n₀ := rfl
      rw [← this, hus, inner_zero_left]
    rw [inner_add_left, hD_orth u, zero_add, real_inner_smul_left, hn₀_inner, mul_one] at h1
    subst h1
    have hDu : D u = 0 := by
      have : DG (u, 0) = D u := by simp [DG]
      rw [← this, hus]
    exact Prod.ext (hinj p₀ hp₀ (by simpa using hDu)) rfl
  have hDG_bij : Function.Bijective DG.toLinearMap := by
    refine ⟨hDG_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hDG_inj⟩
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  let DG_eq : (E' × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective DG.toLinearMap hDG_bij).toContinuousLinearEquiv
  have h1 : HasFDerivAt (fun z : E' × ℝ ↦ Θ z.1)
      (D.comp (ContinuousLinearMap.fst ℝ E' ℝ)) (p₀, 0) :=
    hΘ_diff.hasFDerivAt.comp (p₀, 0) (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt
  have hν_cd1 : ContDiffOn ℝ 1 (implicitNormal Ψ) Ω :=
    contDiffOn_one_implicitNormal hΩ hΨ hk hgrad
  have hν_diff : DifferentiableAt ℝ (implicitNormal Ψ) (Θ p₀) :=
    ((hν_cd1 (Θ p₀) hp₀_S.1).contDiffAt (hΩ.mem_nhds hp₀_S.1)).differentiableAt one_ne_zero
  let νΘ : E' → E := fun q ↦ implicitNormal Ψ (Θ q)
  have hνΘ_diff : DifferentiableAt ℝ νΘ p₀ := hν_diff.comp p₀ hΘ_diff
  have hν_comp : HasFDerivAt (fun z : E' × ℝ ↦ νΘ z.1)
      ((fderiv ℝ νΘ p₀).comp (ContinuousLinearMap.fst ℝ E' ℝ)) (p₀, 0) :=
    HasFDerivAt.comp (x := (p₀, 0)) (g := νΘ) (f := ContinuousLinearMap.fst ℝ E' ℝ)
      hνΘ_diff.hasFDerivAt (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun z : E' × ℝ ↦ z.2 • implicitNormal Ψ (Θ z.1))
      ((ContinuousLinearMap.snd ℝ E' ℝ).smulRight n₀) (p₀, 0) := by
    have hsm := (ContinuousLinearMap.snd ℝ E' ℝ).hasFDerivAt (x := (p₀, (0 : ℝ))).smul hν_comp
    refine hsm.congr_fderiv ?_
    change (0 : ℝ) • _ + (ContinuousLinearMap.snd ℝ E' ℝ).smulRight n₀ = _
    rw [zero_smul, zero_add]
  exact ⟨hG_cdAt, DG_eq, h1.add h2⟩

private lemma gradient_of_tubular_coord {n : ℕ} {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    {ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hω : IsOpen ω₀)
    {Θ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)} (hΘ : ContDiffOn ℝ k Θ ω₀)
    (hsub : Θ '' ω₀ ⊆ {t ∈ Ω | Ψ t = 0})
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiffOn ℝ 1 φ V)
    {ε : ℝ} (hV_sub : ∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε) ε,
      Θ p + t • implicitNormal Ψ (Θ p) ∈ V ∧ φ (Θ p + t • implicitNormal Ψ (Θ p)) = t)
    (hG_bij : ∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε) ε,
      Function.Surjective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        Θ z.1 + z.2 • implicitNormal Ψ (Θ z.1)) (p, t)))
    {p : EuclideanSpace ℝ (Fin (n - 1))} (hp : p ∈ ω₀) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    gradient φ (Θ p + t • implicitNormal Ψ (Θ p)) = implicitNormal Ψ (Θ p) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let z := Θ p + t • implicitNormal Ψ (Θ p)
  have hzV : z ∈ V := (hV_sub p hp t ht).1
  have hpS : Θ p ∈ {t ∈ Ω | Ψ t = 0} := hsub ⟨p, hp, rfl⟩
  have hν_norm : ‖implicitNormal Ψ (Θ p)‖ = 1 := norm_implicitNormal_eq_one (hgrad _ hpS.1)
  have hφ_diff : DifferentiableAt ℝ φ z :=
    ((hφ_cd z hzV).contDiffAt (hV.mem_nhds hzV)).differentiableAt one_ne_zero
  have hφ_grad := hφ_diff.hasGradientAt
  have hν_cd1 : ContDiffOn ℝ 1 (implicitNormal Ψ) Ω :=
    contDiffOn_one_implicitNormal hΩ (hΨ.of_le hk) le_rfl hgrad
  have hΘ_cd1 : ContDiffAt ℝ 1 Θ p :=
    ((hΘ p hp).contDiffAt (hω.mem_nhds hp)).of_le (le_trans (by norm_num) hk)
  have hΘ_diff : DifferentiableAt ℝ Θ p := hΘ_cd1.differentiableAt one_ne_zero
  have hνΘ_diff : DifferentiableAt ℝ (fun q ↦ implicitNormal Ψ (Θ q)) p :=
    ((hν_cd1 _ hpS.1).contDiffAt (hΩ.mem_nhds hpS.1)).differentiableAt one_ne_zero |>.comp p
      hΘ_diff
  have hslice_diff : DifferentiableAt ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p :=
    hΘ_diff.add (hνΘ_diff.const_smul t)
  have hslice_const : (fun q ↦ φ (Θ q + t • implicitNormal Ψ (Θ q))) =ᶠ[𝓝 p] fun _ ↦ t := by
    filter_upwards [hω.mem_nhds hp] with q hq
    exact (hV_sub q hq t ht).2
  have hslice_fd : fderiv ℝ (fun q ↦ φ (Θ q + t • implicitNormal Ψ (Θ q))) p = 0 := by
    rw [hslice_const.fderiv_eq, fderiv_const_apply]
  have hgrad_orth_slice (u : E') :
      ⟪gradient φ z, fderiv ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p u⟫ = 0 := by
    have hcomp := (hφ_diff.hasFDerivAt.comp p hslice_diff.hasFDerivAt).fderiv
    have h1 := DFunLike.congr_fun hcomp u
    change fderiv ℝ (fun q ↦ φ (Θ q + t • implicitNormal Ψ (Θ q))) p u =
      fderiv ℝ φ z (fderiv ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p u) at h1
    rw [hslice_fd, zero_apply] at h1
    rw [← InnerProductSpace.toDual_apply_apply (E := E), toDual_gradient]
    exact h1.symm
  have hν_orth_slice (u : E') :
      ⟪implicitNormal Ψ (Θ p), fderiv ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p u⟫ = 0 := by
    have hfd_add : fderiv ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p =
        fderiv ℝ Θ p + t • fderiv ℝ (fun q ↦ implicitNormal Ψ (Θ q)) p :=
      (hΘ_diff.hasFDerivAt.add (hνΘ_diff.hasFDerivAt.const_smul t)).fderiv
    rw [hfd_add, add_apply, smul_apply, inner_add_right, real_inner_smul_right]
    have h1 : ⟪implicitNormal Ψ (Θ p), fderiv ℝ Θ p u⟫ = 0 :=
      implicitNormal_orthogonal_chart
        (Filter.Eventually.mono (hω.mem_nhds hp) fun q hq ↦ hsub ⟨q, hq, rfl⟩)
        (((hΨ (Θ p) hpS.1).contDiffAt (hΩ.mem_nhds hpS.1)).of_le (le_trans (by norm_num) hk))
        hΘ_diff u
    have h2 : ⟪implicitNormal Ψ (Θ p), fderiv ℝ (fun q ↦ implicitNormal Ψ (Θ q)) p u⟫ = 0 := by
      have hunit : (fun q ↦ ‖implicitNormal Ψ (Θ q)‖ ^ 2) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hω.mem_nhds hp] with q hq
        rw [norm_implicitNormal_eq_one (hgrad _ (hsub ⟨q, hq, rfl⟩).1), one_pow]
      have hfd0 : fderiv ℝ (fun q ↦ ‖implicitNormal Ψ (Θ q)‖ ^ 2) p = 0 := by
        rw [hunit.fderiv_eq, fderiv_const_apply]
      have h0 := DFunLike.congr_fun hfd0 u
      rw [(DifferentiableAt.hasFDerivAt hνΘ_diff).norm_sq.fderiv, zero_apply] at h0
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat] at h0
      linarith
    rw [h1, h2, mul_zero, add_zero]
  have hray : HasDerivAt (fun s : ℝ ↦ φ (Θ p + s • implicitNormal Ψ (Θ p))) 1 t := by
    have hev : (fun s : ℝ ↦ φ (Θ p + s • implicitNormal Ψ (Θ p))) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hV_sub p hp s hs).2
    exact (hasDerivAt_id' t).congr_of_eventuallyEq hev
  have hgrad_inner_ν : ⟪gradient φ z, implicitNormal Ψ (Θ p)⟫ = 1 := by
    have hline : HasDerivAt (fun s : ℝ ↦ Θ p + s • implicitNormal Ψ (Θ p))
        (implicitNormal Ψ (Θ p)) t := by
      simpa using ((hasDerivAt_id' t).smul_const (implicitNormal Ψ (Θ p))).const_add (Θ p)
    have hc := hφ_grad.hasFDerivAt.comp_hasDerivAt t hline
    have h_eq := hc.unique hray
    simpa [InnerProductSpace.toDual_apply_apply] using h_eq
  let G : E' × ℝ → E := fun y ↦ Θ y.1 + y.2 • implicitNormal Ψ (Θ y.1)
  have hG1 : HasFDerivAt (fun y : E' × ℝ ↦ Θ y.1)
      ((fderiv ℝ Θ p).comp (ContinuousLinearMap.fst ℝ E' ℝ)) (p, t) :=
    hΘ_diff.hasFDerivAt.comp (p, t) (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt
  let νΘ : E' → E := fun q ↦ implicitNormal Ψ (Θ q)
  have hν_comp : HasFDerivAt (fun y : E' × ℝ ↦ νΘ y.1)
      ((fderiv ℝ νΘ p).comp (ContinuousLinearMap.fst ℝ E' ℝ)) (p, t) :=
    HasFDerivAt.comp (x := (p, t)) (g := νΘ) (f := ContinuousLinearMap.fst ℝ E' ℝ)
      hνΘ_diff.hasFDerivAt (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt
  have hG2 : HasFDerivAt (fun y : E' × ℝ ↦ y.2 • νΘ y.1)
      ((ContinuousLinearMap.snd ℝ E' ℝ).smulRight (νΘ p) +
        t • ((fderiv ℝ νΘ p).comp (ContinuousLinearMap.fst ℝ E' ℝ))) (p, t) := by
    have hsm := (ContinuousLinearMap.snd ℝ E' ℝ).hasFDerivAt (x := (p, t)).smul hν_comp
    refine hsm.congr_fderiv ?_
    change t • ((fderiv ℝ νΘ p).comp (ContinuousLinearMap.fst ℝ E' ℝ)) +
        (ContinuousLinearMap.snd ℝ E' ℝ).smulRight (νΘ p) = _
    rw [add_comm]
  have hG_fd : fderiv ℝ G (p, t) =
      ((fderiv ℝ Θ p + t • fderiv ℝ νΘ p).comp (ContinuousLinearMap.fst ℝ E' ℝ)) +
      (ContinuousLinearMap.snd ℝ E' ℝ).smulRight (νΘ p) := by
    have hadd : HasFDerivAt G
        (((fderiv ℝ Θ p).comp (ContinuousLinearMap.fst ℝ E' ℝ)) +
          ((ContinuousLinearMap.snd ℝ E' ℝ).smulRight (νΘ p) +
            t • ((fderiv ℝ νΘ p).comp (ContinuousLinearMap.fst ℝ E' ℝ)))) (p, t) :=
      hG1.add hG2
    rw [hadd.fderiv]
    apply ContinuousLinearMap.ext
    rintro ⟨u, s⟩
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply]
    change (fderiv ℝ Θ p) u + (s • νΘ p + t • (fderiv ℝ νΘ p) u) =
      ((fderiv ℝ Θ p) u + t • (fderiv ℝ νΘ p) u) + s • νΘ p
    abel
  apply ext_inner_left ℝ
  intro v
  obtain ⟨⟨u, s⟩, hus⟩ := hG_bij p hp t ht v
  rw [← hus, hG_fd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  have hfd_add : (fderiv ℝ Θ p) u + t • (fderiv ℝ νΘ p) u =
      fderiv ℝ (fun q ↦ Θ q + t • νΘ q) p u := by
    have hadd_slice : HasFDerivAt (fun q ↦ Θ q + t • νΘ q)
        (fderiv ℝ Θ p + t • fderiv ℝ νΘ p) p :=
      hΘ_diff.hasFDerivAt.add (hνΘ_diff.hasFDerivAt.const_smul t)
    rw [hadd_slice.fderiv]
    rfl
  change ⟪(fderiv ℝ Θ p u + t • fderiv ℝ νΘ p u) + s • νΘ p, gradient φ z⟫ =
    ⟪(fderiv ℝ Θ p u + t • fderiv ℝ νΘ p u) + s • νΘ p, νΘ p⟫
  rw [hfd_add, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  dsimp only [νΘ]
  have hg_left : ⟪fderiv ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p u, gradient φ z⟫ = 0 :=
    (real_inner_comm _ _).trans (hgrad_orth_slice u)
  have hν_left :
      ⟪fderiv ℝ (fun q ↦ Θ q + t • implicitNormal Ψ (Θ q)) p u, implicitNormal Ψ (Θ p)⟫ = 0 :=
    (real_inner_comm _ _).trans (hν_orth_slice u)
  have h_inner_grad : ⟪implicitNormal Ψ (Θ p), gradient φ z⟫ = 1 :=
    (real_inner_comm _ _).trans hgrad_inner_ν
  have h_inner_self : ⟪implicitNormal Ψ (Θ p), implicitNormal Ψ (Θ p)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  rw [hg_left, hν_left, h_inner_grad, h_inner_self]

private lemma contDiffOn_from_fderiv_eq {n : ℕ} {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    (hkt : k ≠ ⊤) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ1 : ContDiffOn ℝ 1 φ U)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_cd : ContDiffOn ℝ (k - 1) G U) (hG_grad : ∀ z ∈ U, gradient φ z = G z) :
    ContDiffOn ℝ k φ U := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry.toContinuousLinearMap
  have hfd_eq : ∀ z ∈ U, fderiv ℝ φ z = (L ∘ G) z := by
    intro z hz
    rw [Function.comp_apply, ← hG_grad z hz]
    ext v
    change fderiv ℝ φ z v = InnerProductSpace.toDual ℝ _ (gradient φ z) v
    rw [toDual_gradient]
  have hfd_cd : ContDiffOn ℝ (k - 1) (fderiv ℝ φ) U :=
    (L.contDiff.comp_contDiffOn hG_cd).congr hfd_eq
  have hφ_diff : DifferentiableOn ℝ φ U := fun z hz ↦
    ((hφ1 z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero |>.differentiableWithinAt
  induction k using WithTop.recTopCoe with
  | top => exact absurd rfl hkt
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have hsub_eq : (((⊤ : ℕ∞) : WithTop ℕ∞) - 1) = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        change ((⊤ : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) = _
        rw [← WithTop.coe_sub]
        simp
      rw [hsub_eq] at hfd_cd
      exact (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr ⟨hφ_diff, hfd_cd⟩
    | coe m =>
      have hm : 2 ≤ m := by
        have hk' : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((m : ℕ∞) : WithTop ℕ∞) := hk
        rw [WithTop.coe_le_coe] at hk'
        exact_mod_cast hk'
      have hm_eq : (((m : ℕ∞) : WithTop ℕ∞)) = (((m - 1 : ℕ∞) : WithTop ℕ∞)) + 1 := by
        have : (m : ℕ∞) = ((m - 1 : ℕ) : ℕ∞) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
        rw [this, WithTop.coe_add]
        rfl
      have hsub_eq : (((m : ℕ∞) : WithTop ℕ∞) - 1) = ((m - 1 : ℕ) : WithTop ℕ∞) := by
        change ((m : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) = _
        rw [← WithTop.coe_sub]
        norm_cast
      rw [hsub_eq] at hfd_cd
      change ContDiffOn ℝ (((m : ℕ∞) : WithTop ℕ∞)) φ U
      rw [hm_eq, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hφ_diff, ?_, hfd_cd⟩
      intro hbot
      exfalso
      exact WithTop.coe_ne_top hbot

private lemma preimage_ball_open_of_embedding {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {ω_full ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {Θ₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hω₀_open : IsOpen ω₀) (hω₀_sub : ω₀ ⊆ ω_full)
    (hpre_open : IsOpen ((Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω_full)))
    (hemb : Topology.IsEmbedding (Set.domRestrict ω_full Θ₀)) :
    IsOpen ((Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω₀)) := by
  have hemb_dom : IsOpen ((Subtype.val : ↥ω_full → EuclideanSpace ℝ (Fin (n - 1))) ⁻¹' ω₀) :=
    hω₀_open.preimage continuous_subtype_val
  obtain ⟨U₀, hU₀_open, hU₀_pre⟩ := hemb.isOpen_iff.mp hemb_dom
  have hpre_eq : (Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω₀) =
      ((Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω_full)) ∩
      ((Subtype.val : ↥S → EuclideanSpace ℝ (Fin n)) ⁻¹' U₀) := by
    ext s
    simp only [mem_preimage, mem_inter_iff, mem_image]
    constructor
    · rintro ⟨p, hp, hps⟩
      have hp_full : p ∈ ω_full := hω₀_sub hp
      refine ⟨⟨p, hp_full, hps⟩, ?_⟩
      have hmem : (⟨p, hp_full⟩ : ω_full) ∈ (Set.domRestrict ω_full Θ₀) ⁻¹' U₀ := by
        rw [hU₀_pre]
        exact hp
      simpa only [mem_preimage, Set.domRestrict_apply, hps] using hmem
    · rintro ⟨⟨p, hp_full, hps⟩, hsU⟩
      have hmem : (⟨p, hp_full⟩ : ω_full) ∈ (Set.domRestrict ω_full Θ₀) ⁻¹' U₀ := by
        simpa only [mem_preimage, Set.domRestrict_apply, hps] using hsU
      rw [hU₀_pre] at hmem
      exact ⟨p, hmem, hps⟩
  rw [hpre_eq]
  exact hpre_open.inter (hU₀_open.preimage continuous_subtype_val)

private lemma local_tubular_box_from_homeo {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {k : WithTop ℕ∞} (hk_sub_ne : k - 1 ≠ 0)
    {ω_full : Set E'} (hω_open : IsOpen ω_full)
    (G : E' × ℝ → E)
    (p₀ : E') (hp₀ : p₀ ∈ ω_full)
    (DG_eq : (E' × ℝ) ≃L[ℝ] E)
    (hG_fd : HasFDerivAt G (DG_eq : (E' × ℝ) →L[ℝ] E) (p₀, 0))
    (hG_cd1 : ContDiffOn ℝ 1 G (ω_full ×ˢ univ))
    (hG_cdAt : ContDiffAt ℝ (k - 1) G (p₀, 0)) :
    let Φ := hG_cdAt.toOpenPartialHomeomorph G hG_fd hk_sub_ne
    ∃ (ω₀ : Set E') (ε₀ : ℝ),
      IsOpen ω₀ ∧ ω₀ ⊆ ω_full ∧ p₀ ∈ ω₀ ∧ 0 < ε₀ ∧
      (∀ z ∈ ω₀ ×ˢ Ioo (-ε₀) ε₀, z ∈ ω_full ×ˢ univ ∧ (fderiv ℝ G z).IsInvertible) ∧
      (ω₀ ×ˢ Ioo (-ε₀) ε₀) ⊆ Φ.source := by
  intro Φ
  have hG_fderiv_cont : ContinuousOn (fderiv ℝ G) (ω_full ×ˢ univ) :=
    (hG_cd1.continuousOn_fderivWithin (hω_open.prod isOpen_univ).uniqueDiffOn le_rfl).congr
      fun z hz ↦ (fderivWithin_of_isOpen (hω_open.prod isOpen_univ) hz).symm
  let Z : Set (E' × ℝ) := {z ∈ ω_full ×ˢ univ | (fderiv ℝ G z).IsInvertible}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hmem : ω_full ×ˢ univ ∈ 𝓝 z := (hω_open.prod isOpen_univ).mem_nhds hz.1
    have hcontAt : ContinuousAt (fderiv ℝ G) z := hG_fderiv_cont.continuousAt hmem
    have hev : ∀ᶠ w in 𝓝 z, (fderiv ℝ G w).IsInvertible :=
      hcontAt.eventually (hz.2.eventually_nhds)
    exact Filter.inter_mem hmem hev
  have hz₀_Z : (p₀, 0) ∈ Z := ⟨⟨hp₀, mem_univ 0⟩, ⟨DG_eq, hG_fd.fderiv.symm⟩⟩
  have hΦ_src : (p₀, (0 : ℝ)) ∈ Φ.source :=
    hG_cdAt.mem_toOpenPartialHomeomorph_source hG_fd hk_sub_ne
  let U_box : Set (E' × ℝ) := Φ.source ∩ Z
  have hU_box_open : IsOpen U_box := Φ.open_source.inter hZ_open
  rw [Metric.isOpen_iff] at hU_box_open
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hU_box_open (p₀, (0 : ℝ)) ⟨hΦ_src, hz₀_Z⟩
  have hr₀_pos : 0 < ρ / 2 := half_pos hρ_pos
  have hr₀_lt : ρ / 2 < ρ := half_lt_self hρ_pos
  let ω₀ : Set E' := Metric.ball p₀ (ρ / 2)
  let ε₀ : ℝ := ρ / 2
  have hbox_sub : ω₀ ×ˢ Ioo (-ε₀) ε₀ ⊆ U_box := by
    intro z hz
    refine hρ_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    have hp_lt : dist z.1 p₀ < ρ / 2 := Metric.mem_ball.mp hz.1
    have ht_lt : dist z.2 0 < ρ / 2 := by
      have h2 := hz.2
      rw [mem_Ioo] at h2
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact h2
    change max (dist z.1 p₀) (dist z.2 0) < ρ
    exact max_lt (hp_lt.trans hr₀_lt) (ht_lt.trans hr₀_lt)
  have hω₀_sub_full : ω₀ ⊆ ω_full := fun p hp ↦
    (hbox_sub (a := (p, (0 : ℝ))) ⟨hp, ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩⟩).2.1.1
  exact ⟨ω₀, ε₀, Metric.isOpen_ball, hω₀_sub_full, Metric.mem_ball_self hr₀_pos, hr₀_pos,
    fun z hz ↦ (hbox_sub hz).2, fun z hz ↦ (hbox_sub hz).1⟩

private lemma local_tubular_chart_open_and_smooth {n : ℕ} {k : WithTop ℕ∞}
    (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    {ω_full : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hω_open : IsOpen ω_full)
    {Θ₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hΘ_cd : ContDiffOn ℝ k Θ₀ ω_full)
    (hsub_S : Θ₀ '' ω_full ⊆ {t ∈ Ω | Ψ t = 0})
    (p₀ : EuclideanSpace ℝ (Fin (n - 1))) (hp₀ : p₀ ∈ ω_full)
    (DG_eq : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hG_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      Θ₀ z.1 + z.2 • implicitNormal Ψ (Θ₀ z.1)) (DG_eq : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) (p₀, 0)) :
    ∃ (ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1)))) (ε₀ : ℝ)
      (V₀ : Set (EuclideanSpace ℝ (Fin n))) (φ₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen ω₀ ∧ ω₀ ⊆ ω_full ∧ p₀ ∈ ω₀ ∧ 0 < ε₀ ∧ IsOpen V₀ ∧
      V₀ = {z | ∃ p ∈ ω₀, ∃ t ∈ Ioo (-ε₀) ε₀, z = Θ₀ p + t • implicitNormal Ψ (Θ₀ p)} ∧
      ContDiffOn ℝ k φ₀ V₀ ∧
      (∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε₀) ε₀,
        φ₀ (Θ₀ p + t • implicitNormal Ψ (Θ₀ p)) = t ∧
        gradient φ₀ (Θ₀ p + t • implicitNormal Ψ (Θ₀ p)) = implicitNormal Ψ (Θ₀ p)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let G : E' × ℝ → E := fun z ↦ Θ₀ z.1 + z.2 • implicitNormal Ψ (Θ₀ z.1)
  have hk_sub : (1 : WithTop ℕ∞) ≤ k - 1 := one_le_sub_one_of_two_le hk
  have hk_sub_ne : k - 1 ≠ 0 := (one_pos.trans_le hk_sub).ne'
  have hν_cd : ContDiffOn ℝ (k - 1) (implicitNormal Ψ) Ω :=
    contDiffOn_implicitNormal_sub hk hΩ hΨ hgrad
  have hG_cdOn : ContDiffOn ℝ (k - 1) G (ω_full ×ˢ univ) := by
    have h1 : ContDiffOn ℝ (k - 1) (fun z : E' × ℝ ↦ Θ₀ z.1) (ω_full ×ˢ univ) :=
      (hΘ_cd.of_le tsub_le_self).comp contDiff_fst.contDiffOn (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ (k - 1) (fun z : E' × ℝ ↦ implicitNormal Ψ (Θ₀ z.1)) (ω_full ×ˢ univ) :=
      hν_cd.comp h1 (fun z hz ↦ (hsub_S ⟨z.1, hz.1, rfl⟩).1)
    exact h1.add (contDiff_snd.contDiffOn.smul h2)
  have hG_cdAt : ContDiffAt ℝ (k - 1) G (p₀, 0) :=
    hG_cdOn.contDiffAt ((hω_open.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ 0⟩)
  let Φ : OpenPartialHomeomorph (E' × ℝ) E := hG_cdAt.toOpenPartialHomeomorph G hG_fd hk_sub_ne
  obtain ⟨ω₀, ε₀, hω₀_open, hω₀_sub_full, hp₀_ω₀, hε₀_pos, hB_Z, hB_sub_src⟩ :=
    local_tubular_box_from_homeo hk_sub_ne hω_open G p₀ hp₀ DG_eq hG_fd (hG_cdOn.of_le hk_sub)
      hG_cdAt
  let B : Set (E' × ℝ) := ω₀ ×ˢ Ioo (-ε₀) ε₀
  have hB_open : IsOpen B := hω₀_open.prod isOpen_Ioo
  let V₀ : Set E := Φ.symm ⁻¹' B ∩ Φ.target
  have hV₀_open : IsOpen V₀ := by
    have h1 : IsOpen (Φ.target ∩ Φ.symm ⁻¹' B) :=
      Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target hB_open
    change IsOpen (Φ.symm ⁻¹' B ∩ Φ.target)
    rwa [Set.inter_comm]
  have hV₀_eq_im : V₀ = Φ '' B := by
    ext y
    constructor
    · rintro ⟨hyB, hy_tgt⟩
      exact ⟨Φ.symm y, hyB, Φ.right_inv hy_tgt⟩
    · rintro ⟨z, hzB, rfl⟩
      have hz_src : z ∈ Φ.source := hB_sub_src hzB
      refine ⟨?_, Φ.map_source hz_src⟩
      change Φ.symm (Φ z) ∈ B
      rw [Φ.left_inv hz_src]
      exact hzB
  have hV₀_eq_set : V₀ = {z | ∃ p ∈ ω₀, ∃ t ∈ Ioo (-ε₀) ε₀,
      z = Θ₀ p + t • implicitNormal Ψ (Θ₀ p)} := by
    rw [hV₀_eq_im]
    ext y
    simp only [mem_image, B, mem_prod, mem_Ioo, Prod.exists]
    constructor
    · rintro ⟨p, t, ⟨hp, ht⟩, rfl⟩
      exact ⟨p, hp, t, ht, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact ⟨p, t, ⟨hp, ht⟩, rfl⟩
  let φ₀ : E → ℝ := fun y ↦ (Φ.symm y).2
  have hΦ_symm_cd_sub : ContDiffOn ℝ (k - 1) Φ.symm V₀ := by
    rw [hV₀_open.contDiffOn_iff]
    intro y hy
    have hy_tgt : y ∈ Φ.target := hy.2
    have hsymm_Z := hB_Z (Φ.symm y) hy.1
    obtain ⟨e_y, he_y⟩ := hsymm_Z.2
    have hGy_cd : ContDiffAt ℝ (k - 1) G (Φ.symm y) :=
      hG_cdOn.contDiffAt ((hω_open.prod isOpen_univ).mem_nhds hsymm_Z.1)
    have hGy_fd : HasFDerivAt G (e_y : (E' × ℝ) →L[ℝ] E) (Φ.symm y) := by
      have hdiff := hGy_cd.differentiableAt hk_sub_ne
      rw [he_y]
      exact hdiff.hasFDerivAt
    exact Φ.contDiffAt_symm hy_tgt hGy_fd hGy_cd
  have hφ₀_cd_sub : ContDiffOn ℝ (k - 1) φ₀ V₀ :=
    contDiff_snd.contDiffOn.comp hΦ_symm_cd_sub (fun _ _ ↦ mem_univ _)
  have hV₀_prop : ∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε₀) ε₀,
      Θ₀ p + t • implicitNormal Ψ (Θ₀ p) ∈ V₀ ∧
      φ₀ (Θ₀ p + t • implicitNormal Ψ (Θ₀ p)) = t := by
    intro p hp t ht
    have hpt_src : (p, t) ∈ Φ.source := hB_sub_src ⟨hp, ht⟩
    have hpt_V₀ : Θ₀ p + t • implicitNormal Ψ (Θ₀ p) ∈ V₀ := by
      rw [hV₀_eq_im]
      exact ⟨(p, t), ⟨hp, ht⟩, rfl⟩
    refine ⟨hpt_V₀, ?_⟩
    have hG_eq : Φ (p, t) = Θ₀ p + t • implicitNormal Ψ (Θ₀ p) := rfl
    dsimp only [φ₀]
    rw [← hG_eq, Φ.left_inv hpt_src]
  have hG_bij : ∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε₀) ε₀,
      Function.Surjective (fderiv ℝ G (p, t)) := by
    intro p hp t ht
    obtain ⟨e_pt, he_pt⟩ := (hB_Z (p, t) ⟨hp, ht⟩).2
    rw [← he_pt]
    exact e_pt.surjective
  have hφ₀_grad : ∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε₀) ε₀,
      gradient φ₀ (Θ₀ p + t • implicitNormal Ψ (Θ₀ p)) = implicitNormal Ψ (Θ₀ p) := by
    intro p hp t ht
    exact gradient_of_tubular_coord hk hΩ hΨ hgrad hω₀_open (hΘ_cd.mono hω₀_sub_full)
      (Subset.trans (image_mono hω₀_sub_full) hsub_S) hV₀_open (hφ₀_cd_sub.of_le hk_sub)
      hV₀_prop hG_bij hp ht
  have hφ₀_cd : ContDiffOn ℝ k φ₀ V₀ := by
    rcases eq_or_ne k ⊤ with rfl | hkt
    · exact hφ₀_cd_sub
    · let ν_ext : E → E := fun y ↦ implicitNormal Ψ (Θ₀ (Φ.symm y).1)
      have hν_ext_cd : ContDiffOn ℝ (k - 1) ν_ext V₀ := by
        have hΘΦ : ContDiffOn ℝ (k - 1) (fun y : E ↦ Θ₀ (Φ.symm y).1) V₀ :=
          (hΘ_cd.of_le tsub_le_self).comp (contDiff_fst.contDiffOn.comp hΦ_symm_cd_sub
            (fun _ _ ↦ mem_univ _)) fun y hy ↦ hω₀_sub_full hy.1.1
        exact hν_cd.comp hΘΦ fun y hy ↦ (hsub_S ⟨(Φ.symm y).1, hω₀_sub_full hy.1.1, rfl⟩).1
      have hν_ext_grad : ∀ y ∈ V₀, gradient φ₀ y = ν_ext y := by
        intro y hy
        rw [hV₀_eq_im] at hy
        obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := hy
        have hpt_src : (p, t) ∈ Φ.source := hB_sub_src ⟨hp, ht⟩
        have hy_grad := hφ₀_grad p hp t ht
        change gradient φ₀ (Φ (p, t)) = ν_ext (Φ (p, t))
        dsimp only [ν_ext]
        rw [Φ.left_inv hpt_src]
        exact hy_grad
      exact contDiffOn_from_fderiv_eq hk hkt hV₀_open (hφ₀_cd_sub.of_le hk_sub)
        hν_ext_cd hν_ext_grad
  refine ⟨ω₀, ε₀, V₀, φ₀, hω₀_open, hω₀_sub_full, hp₀_ω₀, hε₀_pos, hV₀_open, hV₀_eq_set,
    hφ₀_cd, fun p hp t ht ↦ ⟨(hV₀_prop p hp t ht).2, hφ₀_grad p hp t ht⟩⟩

/-- Around any point $x_0$ of an implicit $C^k$-hypersurface $S$ ($k \ge 2$, $n \ge 1$), there is
a $C^k$ chart $\Theta_0$ and a tubular diffeomorphism $G_0(p, t) = \Theta_0(p) +
t\nu(\Theta_0(p))$ onto an open neighborhood $V_0$ of $x_0$, whose second coordinate $\Phi_0$ is
$C^k$ on $V_0$ and satisfies $\nabla\Phi_0(\Theta_0(p) + t\nu(\Theta_0(p))) = \nu(\Theta_0(p))$. -/
theorem local_tubular_chart_of_implicit {n : ℕ} (hn : 1 ≤ n) {k : WithTop ℕ∞}
    (hk : (2 : WithTop ℕ∞) ≤ k) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ {t ∈ Ω | Ψ t = 0}) :
    ∃ (ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Θ₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
      (ε₀ : ℝ) (V₀ : Set (EuclideanSpace ℝ (Fin n))) (φ₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen ω₀ ∧ ContDiffOn ℝ k Θ₀ ω₀ ∧ Θ₀ '' ω₀ ⊆ {t ∈ Ω | Ψ t = 0} ∧ x₀ ∈ Θ₀ '' ω₀ ∧
      IsOpen ((Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω₀)) ∧
      Set.InjOn Θ₀ ω₀ ∧ 0 < ε₀ ∧ IsOpen V₀ ∧
      V₀ = {z | ∃ p ∈ ω₀, ∃ t ∈ Ioo (-ε₀) ε₀, z = Θ₀ p + t • implicitNormal Ψ (Θ₀ p)} ∧
      ContDiffOn ℝ k φ₀ V₀ ∧
      (∀ p ∈ ω₀, ∀ t ∈ Ioo (-ε₀) ε₀,
        φ₀ (Θ₀ p + t • implicitNormal Ψ (Θ₀ p)) = t ∧
        gradient φ₀ (Θ₀ p + t • implicitNormal Ψ (Θ₀ p)) = implicitNormal Ψ (Θ₀ p)) := by
  obtain ⟨ω_full, Θ₀, ⟨hω_open, _⟩, hΘ_cd, hΘ_inj, hx₀_mem, hsub_S, hpre_open, hemb⟩ :=
    exists_local_chart_on_implicit_level hn (le_trans (by norm_num) hk) hΩ hΨ hgrad hx₀
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := hx₀_mem
  obtain ⟨_, ⟨DG_eq, hG_fd⟩⟩ :=
    contDiffAt_normalTubeMap_and_bij hk hΩ hΨ hgrad hω_open hΘ_cd hΘ_inj hsub_S hn p₀ hp₀
  obtain ⟨ω₀, ε₀, V₀, φ₀, hω₀_open, hω₀_sub_full, hp₀_ω₀, hε₀_pos, hV₀_open, hV₀_eq, hφ₀_cd,
      hφ₀_prop⟩ :=
    local_tubular_chart_open_and_smooth hk hΩ hΨ hgrad hω_open hΘ_cd hsub_S p₀ hp₀ DG_eq hG_fd
  have hpre₀_open := preimage_ball_open_of_embedding hω₀_open hω₀_sub_full hpre_open hemb
  have hΘ₀_inj : Set.InjOn Θ₀ ω₀ := fun p hp q hq hpq ↦ by
    have h1 : Set.domRestrict ω_full Θ₀ ⟨p, hω₀_sub_full hp⟩ =
        Set.domRestrict ω_full Θ₀ ⟨q, hω₀_sub_full hq⟩ := hpq
    exact congrArg Subtype.val (hemb.injective h1)
  exact ⟨ω₀, Θ₀, ε₀, V₀, φ₀, hω₀_open, hΘ_cd.mono hω₀_sub_full,
    Subset.trans (image_mono hω₀_sub_full) hsub_S, ⟨p₀, hp₀_ω₀, hp₀_eq⟩,
    hpre₀_open, hΘ₀_inj, hε₀_pos, hV₀_open, hV₀_eq, hφ₀_cd, hφ₀_prop⟩

end LocalTubularCharts

end Papers.arxiv_1802_05560

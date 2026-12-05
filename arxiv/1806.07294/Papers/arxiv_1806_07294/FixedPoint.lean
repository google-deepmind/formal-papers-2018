module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v1),
   https://arxiv.org/abs/1806.07294v1 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.Algorithm

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Fixed-Point Characterization for Generalized Three-Operator Splitting

This module formalizes Appendix B of Fabian
Pedregosa, Kilian Fatras, and Mattia Casotto, *Proximal Splitting Meets Variance Reduction*
(`arXiv:1806.07294v1`).

Under the standing regularity assumptions (`IsProperConvexLSC g`, `IsProperConvexLSC h`, convex
differentiable `f` with gradient `df`, `D.PosDef`, `0 < γ`) and the relative-interior qualification
condition `HasRelintQualification g h`, it proves:

1. Finite-dimensional relative-interior Fenchel–Rockafellar strong duality and Moreau–Rockafellar
   subdifferential sum calculus (`fenchel_rockafellar_duality_innerₗ_relint`,
   `subdifferential_innerₗ_add_eq_relint`);
2. Subdifferential characterization of fixed points of `tosMap D γ df g h`
   (`tosMap_eq_self_iff_mem_subdifferential`);
3. Theorem 4 (Eq. (51)):
   `{y | tosMap D γ df g h y = y} =`
   `primalSolSet f g h + (fun u ↦ γ • D.toEuclideanLin u) '' dualSolSet f g h`
   (`tosMap_fixedPoints_eq`);
4. Repaired Corollary 1 (`primalSolSet_and_dualSolSet_of_tosMap_eq_self`)
   together with a 1-dimensional counterexample (`exists_counterexample_cor_fixed_point`) to the
   printed `prox^{D⁻¹}_{γ h}` formula in `index.tex:1264`.

## Main declarations

* `fenchel_rockafellar_duality_innerₗ_relint`: finite-dimensional strong
  Fenchel–Rockafellar duality under `intrinsicInterior` qualification.
* `subdifferential_innerₗ_add_eq_relint`: finite-dimensional Moreau–Rockafellar
  subdifferential sum rule under `intrinsicInterior` qualification.
* `tosMap_eq_self_iff_mem_subdifferential`: fixed-point subdifferential equivalence
  `y = G_γ(y) ↔ -u ∈ ∂(f + g)(z) ∧ u ∈ ∂h(z)`.
* `tosMap_fixedPoints_eq`: Minkowski sum decomposition
  `Fix(G_γ) = primalSolSet f g h + γ • D (dualSolSet f g h)`.
* `primalSolSet_and_dualSolSet_of_tosMap_eq_self`: repaired Corollary 1.
* `exists_counterexample_cor_fixed_point`: concrete counterexample on
  `EuclideanSpace ℝ (Fin 1)` to `prox^{D⁻¹}_{γ h}(y) = prox^{D⁻¹}_{γ h}(2z - y - γ D ∇f(z))`.

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v1`, Appendix B):

* Theorem 4, Eq. (51) (`index.tex:1163–1260`):
  `tosMap_eq_self_iff_mem_subdifferential`, `tosMap_fixedPoints_eq`.
* Corollary 1 (`index.tex:1262–1270`):
  `primalSolSet_and_dualSolSet_of_tosMap_eq_self`,
  `exists_counterexample_cor_fixed_point`.

## Formalization notes

* **Proximal term in Corollary 1 (`index.tex:1264`)**: Line 1264 states
  `prox^{D⁻¹}_{γ h}(y) = prox^{D⁻¹}_{γ h}(2z - y - γ D ∇f(z))`, writing `h` instead of `g` on the
  right-hand side. `exists_counterexample_cor_fixed_point` gives an explicit
  1-dimensional counterexample (`D = 1`, `γ = 1`, `f = 0`, `g = ι_{0}`, `h(x) = x`, `y = 1`), while
  `primalSolSet_and_dualSolSet_of_tosMap_eq_self` proves the repaired `g`-identity.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

/-! ### Finite-Dimensional Relative-Interior Fenchel–Rockafellar & Moreau–Rockafellar -/

section FiniteDimRelint

private lemma exists_local_upper_bound_of_nhds_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {φ : V → EReal}
    (hconv : Convex ℝ {p : V × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hnhds : {v : V | φ v ≠ ⊤} ∈ 𝓝 (0 : V)) :
    ∃ δ > 0, ∃ M : ℝ, ∀ v : V, ‖v‖ ≤ δ → φ v ≤ (M : EReal) := by
  set m := Module.finrank ℝ V
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hsub : Subsingleton V := Module.finrank_zero_iff.1 hm0
    have h0 : φ 0 ≠ ⊤ := mem_of_mem_nhds hnhds
    refine ⟨1, one_pos, (φ 0).toReal, fun v _ ↦ ?_⟩
    rw [Subsingleton.elim v 0]; exact EReal.le_coe_toReal h0
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hnhds
    set r₀ := r / 2
    have hr₀_pos : 0 < r₀ := half_pos hr_pos
    have hball_sub : Metric.closedBall (0 : V) r₀ ⊆ {v : V | φ v ≠ ⊤} := fun v hv ↦
      hr_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hv).trans_lt (half_lt_self hr_pos)))
    let b := stdOrthonormalBasis ℝ V
    have hpos_mem (i : Fin m) : r₀ • b i ∈ Metric.closedBall (0 : V) r₀ := by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₀_pos.le,
        b.orthonormal.1 i]
    have hneg_mem (i : Fin m) : -(r₀ • b i) ∈ Metric.closedBall (0 : V) r₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using
        Metric.mem_closedBall.1 (hpos_mem i)
    let M0 : ℝ := (φ 0).toReal
    let Mi : Fin m → ℝ := fun i ↦ max (φ (r₀ • b i)).toReal (φ (-(r₀ • b i))).toReal
    let M : ℝ := max M0 (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ Mi)
    have hM0 : φ 0 ≤ (M : EReal) :=
      (EReal.le_coe_toReal (hball_sub (Metric.mem_closedBall_self hr₀_pos.le))).trans
        (EReal.coe_le_coe_iff.2 (le_max_left _ _))
    have hMpos (i : Fin m) : φ (r₀ • b i) ≤ (M : EReal) :=
      (EReal.le_coe_toReal (hball_sub (hpos_mem i))).trans (EReal.coe_le_coe_iff.2
        ((le_max_left _ _).trans
          ((Finset.le_sup' Mi (Finset.mem_univ i)).trans (le_max_right _ _))))
    have hMneg (i : Fin m) : φ (-(r₀ • b i)) ≤ (M : EReal) :=
      (EReal.le_coe_toReal (hball_sub (hneg_mem i))).trans (EReal.coe_le_coe_iff.2
        ((le_max_right _ _).trans
          ((Finset.le_sup' Mi (Finset.mem_univ i)).trans (le_max_right _ _))))
    refine ⟨r₀ / (m : ℝ), by positivity, M, fun v hv ↦ ?_⟩
    let c : Fin m → ℝ := fun i ↦ ⟪b i, v⟫_ℝ / r₀
    let a : Fin m → ℝ := fun i ↦ |c i|
    let u : Fin m → V := fun i ↦ if 0 ≤ c i then r₀ • b i else -(r₀ • b i)
    have hau (i : Fin m) : a i • u i = ⟪b i, v⟫_ℝ • b i := by
      dsimp only [a, u, c]
      split_ifs with hc
      · rw [abs_of_nonneg hc, smul_smul, div_mul_cancel₀ _ hr₀_pos.ne']
      · rw [abs_of_neg (not_le.1 hc), neg_smul, smul_neg, neg_neg, smul_smul,
          div_mul_cancel₀ _ hr₀_pos.ne']
    have ha_le (i : Fin m) : a i ≤ (m : ℝ)⁻¹ := by
      have hcs : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by
        simpa [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) v
      have h1 : |⟪b i, v⟫_ℝ| ≤ r₀ / (m : ℝ) := hcs.trans hv
      dsimp only [a, c]
      rw [abs_div, abs_of_pos hr₀_pos, div_le_iff₀ hr₀_pos]
      calc |⟪b i, v⟫_ℝ| ≤ r₀ / (m : ℝ) := h1
        _ = (m : ℝ)⁻¹ * r₀ := by ring
    have ha_sum : ∑ i : Fin m, a i ≤ 1 := by
      calc ∑ i : Fin m, a i ≤ ∑ _i : Fin m, (m : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ ha_le i
        _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm_pos.ne')
    let w : Option (Fin m) → ℝ
      | none => 1 - ∑ i : Fin m, a i
      | some i => a i
    let pts : Option (Fin m) → V × ℝ
      | none => (0, M)
      | some i => (u i, M)
    have hw_nonneg (k : Option (Fin m)) (_ : k ∈ (Finset.univ : Finset (Option (Fin m)))) :
        0 ≤ w k := by
      cases k with
      | none => exact sub_nonneg.2 ha_sum
      | some i => exact abs_nonneg _
    have hw_sum : ∑ k ∈ (Finset.univ : Finset (Option (Fin m))), w k = 1 := by
      rw [Fintype.sum_option]; simp [w]
    have hpts_mem (k : Option (Fin m)) (_ : k ∈ (Finset.univ : Finset (Option (Fin m)))) :
        pts k ∈ {p : V × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
      cases k with
      | none => exact hM0
      | some i =>
        dsimp only [pts, u, mem_ofPred_eq]
        split_ifs
        · exact hMpos i
        · exact hMneg i
    have hcombo := hconv.sum_mem hw_nonneg hw_sum hpts_mem
    have hsum_pts : ∑ k ∈ (Finset.univ : Finset (Option (Fin m))), w k • pts k = (v, M) := by
      rw [Fintype.sum_option]
      refine Prod.ext ?_ ?_
      · simp only [w, pts, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, zero_add]
        simp_rw [hau]; exact b.sum_repr' v
      · simp only [w, pts, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
          ← Finset.sum_mul]
        ring
    rwa [hsum_pts] at hcombo

/-- **Finite-dimensional strong Fenchel–Rockafellar duality** under relative-interior
qualification: if `p, q : H → EReal` on a finite-dimensional real inner product space have convex
real epigraphs, never take `⊥`, satisfy
`(intrinsicInterior ℝ {x | p x ≠ ⊤} ∩ intrinsicInterior ℝ {x | q x ≠ ⊤}).Nonempty`, and have
`(⨅ x : H, (p x + q x)) ≠ ⊥`, then some `y : H` attains zero Fenchel duality gap. -/
theorem fenchel_rockafellar_duality_innerₗ_relint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {p q : H → EReal}
    (hp : Convex ℝ {z : H × ℝ | p z.1 ≤ (z.2 : EReal)})
    (hq : Convex ℝ {z : H × ℝ | q z.1 ≤ (z.2 : EReal)})
    (hp_bot : ∀ x, p x ≠ ⊥) (hq_bot : ∀ w, q w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : H | p x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : H | q x ≠ ⊤}).Nonempty)
    (hμ_bot : (⨅ x : H, (p x + q x)) ≠ ⊥) :
    ∃ y : H, TauCeti.fenchelConjugate (innerₗ H) p y ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) q (-y) ≠ ⊤ ∧
      (⨅ x : H, (p x + q x)) =
        -TauCeti.fenchelConjugate (innerₗ H) p y -
          TauCeti.fenchelConjugate (innerₗ H) q (-y) := by
  obtain ⟨x₀, hx₀p, hx₀q⟩ := hqual
  have hpx₀ : p x₀ ≠ ⊤ := intrinsicInterior_subset hx₀p
  have hqx₀ : q x₀ ≠ ⊤ := intrinsicInterior_subset hx₀q
  set μE := ⨅ x : H, (p x + q x)
  have hμ_top : μE ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hpx₀ hqx₀) (iInf_le (fun x ↦ p x + q x) x₀)
  set μ := μE.toReal
  have hμ_coe : (μ : EReal) = μE := EReal.coe_toReal hμ_top hμ_bot
  let Dp : Set H := {x : H | p x ≠ ⊤}
  let Dq : Set H := {x : H | q x ≠ ⊤}
  let Vp : Submodule ℝ H := (affineSpan ℝ Dp).direction
  let Vq : Submodule ℝ H := (affineSpan ℝ Dq).direction
  let L : Submodule ℝ H := Vp ⊔ Vq
  let p₀ : H → EReal := fun v ↦ p (x₀ + v)
  let q₀ : H → EReal := fun w ↦ q (x₀ + w)
  have hp₀_conv : Convex ℝ {z : H × ℝ | p₀ z.1 ≤ (z.2 : EReal)} := by
    intro ⟨v₁, t₁⟩ h₁ ⟨v₂, t₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, p₀] at h₁ h₂ ⊢
    have hc := hp (x := (x₀ + v₁, t₁)) (y := (x₀ + v₂, t₂)) h₁ h₂ ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
    rwa [show a • (x₀ + v₁) + b • (x₀ + v₂) = x₀ + (a • v₁ + b • v₂) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]] at hc
  have hq₀_conv : Convex ℝ {z : H × ℝ | q₀ z.1 ≤ (z.2 : EReal)} := by
    intro ⟨w₁, r₁⟩ h₁ ⟨w₂, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, q₀] at h₁ h₂ ⊢
    have hc := hq (x := (x₀ + w₁, r₁)) (y := (x₀ + w₂, r₂)) h₁ h₂ ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
    rwa [show a • (x₀ + w₁) + b • (x₀ + w₂) = x₀ + (a • w₁ + b • w₂) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]] at hc
  have hp_sub_conv : Convex ℝ {z : Vp × ℝ | p₀ (z.1 : H) ≤ (z.2 : EReal)} :=
    hp₀_conv.linear_preimage (Vp.subtype.prodMap LinearMap.id)
  have hq_sub_conv : Convex ℝ {z : Vq × ℝ | q₀ (z.1 : H) ≤ (z.2 : EReal)} :=
    hq₀_conv.linear_preimage (Vq.subtype.prodMap LinearMap.id)
  have hp_nhds : {v : Vp | p₀ (v : H) ≠ ⊤} ∈ 𝓝 (0 : Vp) :=
    TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀p
  have hq_nhds : {w : Vq | q₀ (w : H) ≠ ⊤} ∈ 𝓝 (0 : Vq) :=
    TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀q
  obtain ⟨δp, hδp_pos, Mp, hMp⟩ := exists_local_upper_bound_of_nhds_zero hp_sub_conv hp_nhds
  obtain ⟨δq, hδq_pos, Mq, hMq⟩ := exists_local_upper_bound_of_nhds_zero hq_sub_conv hq_nhds
  let Φadd : Vq × Vp →L[ℝ] L :=
    { toFun := fun qv ↦
        ⟨(qv.1 : H) - (qv.2 : H),
          sub_mem (Submodule.mem_sup_right qv.1.2) (Submodule.mem_sup_left qv.2.2)⟩
      map_add' := fun a b ↦ Subtype.ext (by simp; abel)
      map_smul' := fun r a ↦ Subtype.ext (by simp [smul_sub])
      cont := ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have hΦadd_surj : Function.Surjective Φadd := by
    intro z
    obtain ⟨vp, hvp, vq, hvq, hv_eq⟩ := Submodule.mem_sup.1 z.2
    refine ⟨(⟨vq, hvq⟩, ⟨-vp, neg_mem hvp⟩), Subtype.ext ?_⟩
    change (vq : H) - (-vp : H) = (z : H)
    rw [sub_neg_eq_add, add_comm, hv_eq]
  have hopen_img : IsOpen (Φadd '' (Metric.ball (0 : Vq) δq ×ˢ Metric.ball (0 : Vp) δp)) :=
    Φadd.isOpenMap hΦadd_surj _ (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have h0_img : (0 : L) ∈ Φadd '' (Metric.ball (0 : Vq) δq ×ˢ Metric.ball (0 : Vp) δp) :=
    ⟨(0, 0), ⟨Metric.mem_ball_self hδq_pos, Metric.mem_ball_self hδp_pos⟩, by simp [Φadd]⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hopen_img 0 h0_img
  let U : Set (L × ℝ) := {zr | q₀ (zr.1 : H) < (zr.2 : EReal)}
  let V : Set (L × ℝ) := {xs | p₀ (xs.1 : H) ≤ ((μ - xs.2 : ℝ) : EReal)}
  have hU_conv : Convex ℝ U := by
    intro ⟨w₁, r₁⟩ hw₁ ⟨w₂, r₂⟩ hw₂ a b ha hb hab
    dsimp only [U, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Submodule.coe_add,
      Submodule.coe_smul_of_tower] at hw₁ hw₂ ⊢
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_add] at hab; subst hab; simpa using hw₂
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [add_zero] at hab; subst hab; simpa using hw₁
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hw₁_top : q₀ (w₁ : H) ≠ ⊤ := ne_top_of_lt hw₁
    have hw₂_top : q₀ (w₂ : H) ≠ ⊤ := ne_top_of_lt hw₂
    have hw₁_lt : (q₀ (w₁ : H)).toReal < r₁ := by
      rwa [← EReal.coe_toReal hw₁_top (hq_bot _), EReal.coe_lt_coe_iff] at hw₁
    have hw₂_lt : (q₀ (w₂ : H)).toReal < r₂ := by
      rwa [← EReal.coe_toReal hw₂_top (hq_bot _), EReal.coe_lt_coe_iff] at hw₂
    refine (TauCeti.le_coe_of_convex_epigraph hq₀_conv hw₁_top hw₂_top ha hb hab).trans_lt ?_
    rw [EReal.coe_lt_coe_iff]; nlinarith
  have hV_conv : Convex ℝ V := by
    intro ⟨v₁, t₁⟩ hv₁ ⟨v₂, t₂⟩ hv₂ a b ha hb hab
    dsimp only [V, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Submodule.coe_add,
      Submodule.coe_smul_of_tower] at hv₁ hv₂ ⊢
    have hc := hp₀_conv (x := ((v₁ : H), μ - t₁)) (y := ((v₂ : H), μ - t₂)) hv₁ hv₂ ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
    rwa [show a * (μ - t₁) + b * (μ - t₂) = μ - (a * t₁ + b * t₂) by
      calc a * (μ - t₁) + b * (μ - t₂) = (a + b) * μ - (a * t₁ + b * t₂) := by ring
        _ = μ - (a * t₁ + b * t₂) := by rw [hab, one_mul]] at hc
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]; rintro ⟨z, r⟩ hU hV
    dsimp only [U, V, mem_ofPred_eq] at hU hV
    have hq_top : q₀ (z : H) ≠ ⊤ := ne_top_of_lt hU
    have hp_top : p₀ (z : H) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hV
    have hq_lt : (q₀ (z : H)).toReal < r := by
      rwa [← EReal.coe_toReal hq_top (hq_bot _), EReal.coe_lt_coe_iff] at hU
    have hp_le : (p₀ (z : H)).toReal ≤ μ - r := by
      simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal hV (hp_bot _) (EReal.coe_ne_top _)
    have hsum : p (x₀ + (z : H)) + q (x₀ + (z : H)) < (μ : EReal) := by
      change p₀ (z : H) + q₀ (z : H) < (μ : EReal)
      rw [← EReal.coe_toReal hp_top (hp_bot _), ← EReal.coe_toReal hq_top (hq_bot _),
        ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    have hle : (μ : EReal) ≤ p (x₀ + (z : H)) + q (x₀ + (z : H)) := by
      rw [hμ_coe]; exact iInf_le (fun x ↦ p x + q x) (x₀ + (z : H))
    exact (hle.trans_lt hsum).false
  let W : Set (L × ℝ) := U - V
  have hW_conv : Convex ℝ W := hU_conv.sub hV_conv
  have h0_not_W : (0 : L × ℝ) ∉ W := by
    rintro ⟨u, hu, v, hv, huv⟩
    rw [sub_eq_zero] at huv; subst huv
    exact Set.disjoint_left.1 hdisj hu hv
  have hball_sub_W : Metric.ball (0 : L) r₀ ×ˢ Ioi (Mq + Mp - μ) ⊆ W := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain ⟨⟨w, v⟩, ⟨hw_ball, hv_ball⟩, hwv⟩ := hr₀_sub hz
    have hw_le : ‖w‖ ≤ δq := (mem_ball_zero_iff.1 hw_ball).le
    have hv_le : ‖v‖ ≤ δp := (mem_ball_zero_iff.1 hv_ball).le
    let wL : L := ⟨(w : H), Submodule.mem_sup_right w.2⟩
    let vL : L := ⟨(v : H), Submodule.mem_sup_left v.2⟩
    have hwU : (wL, t + μ - Mp) ∈ U := by
      dsimp only [U, mem_ofPred_eq, wL]
      exact (hMq w hw_le).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith [mem_Ioi.1 ht]))
    have hvV : (vL, μ - Mp) ∈ V := by
      dsimp only [V, mem_ofPred_eq, vL]
      have hsub : μ - (μ - Mp) = Mp := by ring
      rw [hsub]; exact hMp v hv_le
    refine ⟨(wL, t + μ - Mp), hwU, (vL, μ - Mp), hvV, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      simpa [Φadd, wL, vL] using congrArg Subtype.val hwv
    · dsimp only [Prod.snd_sub]; ring
  let t₀ : ℝ := Mq + Mp - μ + 1
  have hz₀_int : ((0 : L), t₀) ∈ interior W :=
    mem_interior.2 ⟨Metric.ball (0 : L) r₀ ×ˢ Ioi (Mq + Mp - μ), hball_sub_W,
      Metric.isOpen_ball.prod isOpen_Ioi, Metric.mem_ball_self hr₀_pos, by simp [t₀]⟩
  have h0_not_int : (0 : L × ℝ) ∉ interior W := fun h ↦ h0_not_W (interior_subset h)
  obtain ⟨Φ₀, hΦ₀⟩ := geometric_hahn_banach_open_point hW_conv.interior isOpen_interior h0_not_int
  let Φ : StrongDual ℝ (L × ℝ) := -Φ₀
  have hΦ : ∀ a ∈ interior W, 0 < Φ a := fun a ha ↦ by
    have hlt : Φ₀ a < Φ₀ 0 := hΦ₀ a ha
    rw [map_zero] at hlt
    change 0 < -Φ₀ a; linarith
  have hΦ_nonneg : ∀ z ∈ W, 0 ≤ Φ z := by
    intro z hz
    have hlim (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : 0 < Φ ((1 - ε) • z + ε • ((0 : L), t₀)) := by
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hz₀_int
      have hsub_ball : Metric.ball ((1 - ε) • z + ε • ((0 : L), t₀)) (ε * r₁) ⊆ W := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        set d : L × ℝ := y - ((1 - ε) • z + ε • ((0 : L), t₀))
        have hy_eq : y = (1 - ε) • z + ε • (((0 : L), t₀) + ε⁻¹ • d) := by
          simp only [d, smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]; abel
        have hd_ball : ((0 : L), t₀) + ε⁻¹ • d ∈ Metric.ball ((0 : L), t₀) r₁ := by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (inv_pos.2 hε).le,
            inv_mul_lt_iff₀ hε]
          exact hy
        rw [hy_eq]
        exact hW_conv hz (interior_subset (hr₁_sub hd_ball)) (sub_nonneg.2 hε1.le) hε.le
          (by ring)
      have hmem_int : (1 - ε) • z + ε • ((0 : L), t₀) ∈ interior W :=
        mem_interior.2 ⟨Metric.ball _ (ε * r₁), hsub_ball, Metric.isOpen_ball,
          Metric.mem_ball_self (mul_pos hε hr₁_pos)⟩
      exact hΦ _ hmem_int
    have hcomb : ∀ ε ∈ Ioo (0 : ℝ) 1, 0 < (1 - ε) * Φ z + ε * Φ ((0 : L), t₀) := fun ε hε ↦ by
      have h1 := hlim ε hε.1 hε.2
      rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    by_contra hneg; push Not at hneg
    have hΦ0 : 0 < Φ ((0 : L), t₀) := hΦ _ hz₀_int
    have hden : 0 < 2 * (Φ ((0 : L), t₀) - Φ z + 1) := by linarith
    set ε := min (1 / 2) ((-Φ z) / (2 * (Φ ((0 : L), t₀) - Φ z + 1)))
    have hval := hcomb ε ⟨lt_min (by norm_num) (div_pos (neg_pos.2 hneg) hden),
      (min_le_left _ _).trans_lt (by norm_num)⟩
    have hε_le : ε ≤ (-Φ z) / (2 * (Φ ((0 : L), t₀) - Φ z + 1)) := min_le_right _ _
    have hmul : ε * (Φ ((0 : L), t₀) - Φ z + 1) ≤ (-Φ z) / 2 := by
      rw [le_div_iff₀ hden] at hε_le; linarith
    have hcontra : (1 - ε) * Φ z + ε * Φ ((0 : L), t₀) ≤ Φ z / 2 := by nlinarith
    linarith
  set η : StrongDual ℝ L := Φ.comp (ContinuousLinearMap.inl ℝ L ℝ)
  set α : ℝ := Φ ((0 : L), 1)
  have hΦ_decomp (z : L) (t : ℝ) : Φ (z, t) = η z + α * t := by
    conv_lhs => rw [show ((z, t) : L × ℝ) = (z, 0) + t • ((0 : L), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have hα_pos : 0 < α := by
    have hα_nonneg : 0 ≤ α := by
      by_contra hα_neg; push Not at hα_neg
      set R := max (Mq + Mp - μ + 1) (1 / (-α))
      have hR_mem : ((0 : L), R) ∈ W :=
        hball_sub_W ⟨Metric.mem_ball_self hr₀_pos, mem_Ioi.2 (lt_of_lt_of_le (by linarith)
          (le_max_left _ _))⟩
      have hΦ_R := hΦ_nonneg _ hR_mem
      rw [hΦ_decomp, map_zero, zero_add] at hΦ_R
      have hR_pos : 0 < R := lt_of_lt_of_le (div_pos one_pos (neg_pos.2 hα_neg)) (le_max_right _ _)
      have h1 : α * R < 0 := mul_neg_of_neg_of_pos hα_neg hR_pos
      linarith
    rcases hα_nonneg.eq_or_lt with hα0 | hα_lt
    · exfalso
      have hΦ0 : 0 < Φ ((0 : L), t₀) := hΦ _ hz₀_int
      rw [hΦ_decomp, map_zero, ← hα0, zero_mul, add_zero] at hΦ0
      exact lt_irrefl 0 hΦ0
    · exact hα_lt
  let ψL : StrongDual ℝ L := α⁻¹ • η
  let yL : L := (InnerProductSpace.toDual ℝ L).symm ψL
  let y : H := (yL : H)
  have hy_eval (z : L) : ⟪(z : H), y⟫_ℝ = ψL z := by
    change ⟪(z : H), (yL : H)⟫_ℝ = ψL z
    rw [show ⟪(z : H), (yL : H)⟫_ℝ = ⟪z, yL⟫_ℝ from rfl, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hpair_bound {x w : H} (hx : p x ≠ ⊤) (hw : q w ≠ ⊤) :
      (⟪x, y⟫_ℝ - (p x).toReal) + (⟪w, -y⟫_ℝ - (q w).toReal) ≤ -μ := by
    have hvL : x - x₀ ∈ L := Submodule.mem_sup_left
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Dp hx)
        (subset_affineSpan ℝ Dp hpx₀))
    have hwL : w - x₀ ∈ L := Submodule.mem_sup_right
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Dq hw)
        (subset_affineSpan ℝ Dq hqx₀))
    let v : L := ⟨x - x₀, hvL⟩
    let u : L := ⟨w - x₀, hwL⟩
    have hv_eq : x = x₀ + (v : H) := by simp [v]
    have hu_eq : w = x₀ + (u : H) := by simp [u]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have huU : (u, (q w).toReal + ε) ∈ U := by
      dsimp only [U, mem_ofPred_eq, q₀]
      rw [← hu_eq]
      calc q w = ((q w).toReal : EReal) := (EReal.coe_toReal hw (hq_bot w)).symm
        _ < (((q w).toReal + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    have hvV : (v, μ - (p x).toReal) ∈ V := by
      dsimp only [V, mem_ofPred_eq, p₀]
      rw [← hv_eq, show μ - (μ - (p x).toReal) = (p x).toReal by ring]
      exact EReal.le_coe_toReal hx
    have hΦ_uv := hΦ_nonneg _ (sub_mem_sub huU hvV)
    change 0 ≤ Φ (u - v, ((q w).toReal + ε) - (μ - (p x).toReal)) at hΦ_uv
    rw [hΦ_decomp, map_sub] at hΦ_uv
    have hdiv := mul_le_mul_of_nonneg_left hΦ_uv (inv_pos.2 hα_pos).le
    have hψ_v : ψL v = α⁻¹ * η v := by simp [ψL]
    have hψ_u : ψL u = α⁻¹ * η u := by simp [ψL]
    have h1 : ⟪x, y⟫_ℝ = ⟪x₀, y⟫_ℝ + ψL v := by
      rw [hv_eq, inner_add_left, hy_eval v]
    have h2 : ⟪w, -y⟫_ℝ = -⟪x₀, y⟫_ℝ - ψL u := by
      rw [hu_eq, inner_neg_right, inner_add_left, hy_eval u]; ring
    rw [h1, h2, hψ_v, hψ_u]
    have hα_mul : α⁻¹ * (η u - η v + α * ((q w).toReal + ε - (μ - (p x).toReal))) =
        α⁻¹ * η u - α⁻¹ * η v + (q w).toReal + ε - μ + (p x).toReal := by
      field_simp [hα_pos.ne']; ring
    rw [mul_zero] at hdiv
    linarith [hdiv, hα_mul]
  have hp_conj_top : TauCeti.fenchelConjugate (innerₗ H) p y ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (-μ + ⟪x₀, y⟫_ℝ + (q x₀).toReal))
      (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_)
    rcases eq_or_ne (p x) ⊤ with hpx | hpx
    · rw [hpx, EReal.sub_top]; exact bot_le
    · rw [← EReal.coe_toReal hpx (hp_bot x), innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hb := hpair_bound hpx hqx₀
      rw [inner_neg_right] at hb; linarith
  have hq_conj_top : TauCeti.fenchelConjugate (innerₗ H) q (-y) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (-μ - ⟪x₀, y⟫_ℝ + (p x₀).toReal))
      (TauCeti.fenchelConjugate_le (innerₗ H) fun w ↦ ?_)
    rcases eq_or_ne (q w) ⊤ with hqw | hqw
    · rw [hqw, EReal.sub_top]; exact bot_le
    · rw [← EReal.coe_toReal hqw (hq_bot w), innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hb := hpair_bound hpx₀ hqw
      linarith
  have hp_conj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hpx₀ y
  have hq_conj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hqx₀ (-y)
  have hweak : -TauCeti.fenchelConjugate (innerₗ H) p y -
      TauCeti.fenchelConjugate (innerₗ H) q (-y) ≤ μE := by
    refine le_iInf fun x ↦ ?_
    have hadj (z w : H) : innerₗ H z ((LinearMap.id : H →ₗ[ℝ] H) w) =
        innerₗ H ((LinearMap.id : H →ₗ[ℝ] H) z) w := rfl
    exact TauCeti.weak_fenchel_duality_pointwise (innerₗ H) (innerₗ H) LinearMap.id LinearMap.id
      hadj hp_bot hq_bot x hp_conj_top hq_conj_top
  have hstrong : (TauCeti.fenchelConjugate (innerₗ H) p y).toReal +
      (TauCeti.fenchelConjugate (innerₗ H) q (-y)).toReal ≤ -μ := by
    have hpx_le : ∀ x : H, p x ≠ ⊤ →
        ⟪x, y⟫_ℝ - (p x).toReal ≤ -μ - (TauCeti.fenchelConjugate (innerₗ H) q (-y)).toReal := by
      intro x hx
      have hq_le : TauCeti.fenchelConjugate (innerₗ H) q (-y) ≤
          ((-μ - (⟪x, y⟫_ℝ - (p x).toReal) : ℝ) : EReal) := by
        refine TauCeti.fenchelConjugate_le (innerₗ H) fun w ↦ ?_
        rcases eq_or_ne (q w) ⊤ with hqw | hqw
        · rw [hqw, EReal.sub_top]; exact bot_le
        · rw [← EReal.coe_toReal hqw (hq_bot w), innerₗ_apply_apply, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith [hpair_bound hx hqw]
      have hr := EReal.toReal_le_toReal hq_le hq_conj_bot (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at hr; linarith
    have hp_le : TauCeti.fenchelConjugate (innerₗ H) p y ≤
        ((-μ - (TauCeti.fenchelConjugate (innerₗ H) q (-y)).toReal : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
      rcases eq_or_ne (p x) ⊤ with hpx | hpx
      · rw [hpx, EReal.sub_top]; exact bot_le
      · rw [← EReal.coe_toReal hpx (hp_bot x), innerₗ_apply_apply, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        exact hpx_le x hpx
    have hr := EReal.toReal_le_toReal hp_le hp_conj_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hr; linarith
  refine ⟨y, hp_conj_top, hq_conj_top, le_antisymm ?_ hweak⟩
  rw [← hμ_coe, ← EReal.coe_toReal hp_conj_top hp_conj_bot,
    ← EReal.coe_toReal hq_conj_top hq_conj_bot, ← EReal.coe_neg, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]; linarith

/-- **Finite-dimensional Moreau–Rockafellar subdifferential sum rule** under relative-interior
qualification: when `p, q : H → EReal` have convex real epigraphs, never take `⊥`, and satisfy
`(intrinsicInterior ℝ {x | p x ≠ ⊤} ∩ intrinsicInterior ℝ {x | q x ≠ ⊤}).Nonempty`,
`∂(p + q)(x) = ∂p(x) + ∂q(x)` at every `x : H`. -/
theorem subdifferential_innerₗ_add_eq_relint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {p q : H → EReal}
    (hp : Convex ℝ {z : H × ℝ | p z.1 ≤ (z.2 : EReal)})
    (hq : Convex ℝ {z : H × ℝ | q z.1 ≤ (z.2 : EReal)})
    (hp_bot : ∀ z, p z ≠ ⊥) (hq_bot : ∀ w, q w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : H | p x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : H | q x ≠ ⊤}).Nonempty) (x : H) :
    TauCeti.subdifferential (innerₗ H) (p + q) x =
      TauCeti.subdifferential (innerₗ H) p x + TauCeti.subdifferential (innerₗ H) q x := by
  refine Subset.antisymm (fun ℓ hℓ ↦ ?_) (TauCeti.subdifferential_add_subset (innerₗ H) p q x)
  have hsum_top : p x + q x ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (f := p + q) hℓ
  have hpx_top : p x ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.top_add_of_ne_bot (hq_bot x))
  have hqx_top : q x ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.add_top_of_ne_bot (hp_bot x))
  let pt : H → EReal := fun z ↦ p z - (⟪z, ℓ⟫_ℝ : EReal)
  have hpt_bot (z : H) : pt z ≠ ⊥ := by
    dsimp only [pt]; rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨hp_bot z, EReal.coe_ne_bot _⟩
  have hpt_top (z : H) : pt z ≠ ⊤ ↔ p z ≠ ⊤ := by
    dsimp only [pt]; rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact ⟨fun h ht ↦ h (ht ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)),
      fun hz ↦ EReal.add_ne_top hz (EReal.coe_ne_top _)⟩
  have hpt_conv : Convex ℝ {z : H × ℝ | pt z.1 ≤ (z.2 : EReal)} := by
    have heq : {z : H × ℝ | pt z.1 ≤ (z.2 : EReal)} =
        {z : H × ℝ | p z.1 + ((innerₗ H z.1 (-ℓ) + (0 : ℝ) : ℝ) : EReal) ≤ (z.2 : EReal)} := by
      ext z; simp [pt, innerₗ_apply_apply, sub_eq_add_neg]
    exact heq ▸ (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) (-ℓ) 0).2 hp
  have hpt_dom : {z : H | pt z ≠ ⊤} = {z : H | p z ≠ ⊤} := Set.ext hpt_top
  have hmin (z : H) : pt x + q x ≤ pt z + q z := by
    rcases eq_or_ne (p z) ⊤ with hpz | hpz
    · simp [pt, hpz, EReal.top_add_of_ne_bot (hq_bot z)]
    rcases eq_or_ne (q z) ⊤ with hqz | hqz
    · simp [hqz, EReal.add_top_of_ne_bot (hpt_bot z)]
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) (f := p + q) hℓ z
    simp only [Pi.add_apply, innerₗ_apply_apply, inner_sub_left] at hsub
    change (p x - (⟪x, ℓ⟫_ℝ : EReal)) + q x ≤ (p z - (⟪z, ℓ⟫_ℝ : EReal)) + q z
    rw [← EReal.coe_toReal hpx_top (hp_bot x), ← EReal.coe_toReal hqx_top (hq_bot x),
      ← EReal.coe_toReal hpz (hp_bot z), ← EReal.coe_toReal hqz (hq_bot z)] at hsub ⊢
    norm_cast at hsub ⊢; linarith
  have hinf_eq : (⨅ z : H, (pt z + q z)) = pt x + q x :=
    le_antisymm (iInf_le (fun z ↦ pt z + q z) x) (le_iInf hmin)
  have hμ_bot : (⨅ z : H, (pt z + q z)) ≠ ⊥ := by
    rw [hinf_eq, ne_eq, EReal.add_eq_bot_iff]; push Not; exact ⟨hpt_bot x, hq_bot x⟩
  obtain ⟨y, hy_pt, hy_q, hgap⟩ :=
    fenchel_rockafellar_duality_innerₗ_relint hpt_conv hq hpt_bot hq_bot
      (hpt_dom.symm ▸ hqual) hμ_bot
  rw [hinf_eq] at hgap
  have hadj (z w : H) : innerₗ H z ((LinearMap.id : H →ₗ[ℝ] H) w) =
      innerₗ H ((LinearMap.id : H →ₗ[ℝ] H) z) w := rfl
  obtain ⟨hsub_pt, hsub_q⟩ :=
    (TauCeti.kuhn_tucker_fenchel_iff (innerₗ H) (innerₗ H) LinearMap.id LinearMap.id hadj
      hpt_bot hq_bot x y).1 ⟨(hpt_top x).2 hpx_top, hqx_top, hy_pt, hy_q, hgap⟩
  have hsub_p : y + ℓ ∈ TauCeti.subdifferential (innerₗ H) p x := by
    have heq : pt = fun z ↦ p z + ((innerₗ H z (-ℓ) + (0 : ℝ) : ℝ) : EReal) := by
      ext z; simp [pt, innerₗ_apply_apply, sub_eq_add_neg]
    rw [heq, TauCeti.mem_subdifferential_add_affine_iff, sub_neg_eq_add] at hsub_pt
    exact hsub_pt
  exact ⟨y + ℓ, hsub_p, -y, hsub_q, by abel_nf⟩

end FiniteDimRelint

/-! ### Fixed-Point Characterization (Theorem 4 and Corollary 1) -/

section FixedPointCharacterization

variable {ι : Type*} [Fintype ι]

private lemma mem_subdifferential_add_coe_iff {f : EuclideanSpace ℝ ι → ℝ}
    {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ x, HasFDerivAt f (innerSL ℝ (df x)) x) {g : EuclideanSpace ℝ ι → EReal}
    (hg : IsProperConvexLSC g) (x u : EuclideanSpace ℝ ι) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun z ↦ (f z : EReal) + g z) x ↔
      u - df x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g x := by
  obtain ⟨z₀, hz₀⟩ := hg.1.exists_ne_top
  have hf_epi : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hf_conv
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf_grad z).continuousAt
  have hqual : ∃ z₁, g z₁ ≠ ⊤ ∧ (f z₁ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₁, (f w : EReal) ≤ M :=
    ⟨z₀, hz₀, EReal.coe_ne_top _, f z₀ + 1,
      (hf_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (f z₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hsum_eq := TauCeti.subdifferential_innerₗ_add_eq hg.2.1 hf_epi hg.1.ne_bot
    (fun z ↦ EReal.coe_ne_bot (f z)) hqual x
  have hcomm : (fun z ↦ (f z : EReal) + g z) = g + fun z ↦ (f z : EReal) := by
    ext z; simp [add_comm]
  rw [hcomm, hsum_eq, Set.mem_add]
  constructor
  · rintro ⟨w, hw, v, hv, rfl⟩
    have hv_eq : v = df x :=
      (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv (hf_grad x)).1 hv
    subst hv_eq; simpa using hw
  · intro hsub
    refine ⟨u - df x, hsub, df x, ?_, by abel⟩
    exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv (hf_grad x)).2 rfl

private lemma mem_primalSolSet_iff_zero_mem_subdifferential {f : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι → EReal} (hg_bot : ∀ z, g z ≠ ⊥) (hh_bot : ∀ z, h z ≠ ⊥)
    (hdom : ∃ x₀, g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤) {z : EuclideanSpace ℝ ι} :
    z ∈ primalSolSet f g h ↔
      (0 : EuclideanSpace ℝ ι) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (primalObj f g h) z := by
  rw [mem_primalSolSet_iff, TauCeti.mem_subdifferential_iff]
  have hne_bot (w : EuclideanSpace ℝ ι) : primalObj f g h w ≠ ⊥ := by
    rw [primalObj_def, EReal.add_ne_bot_iff]
    exact ⟨(EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_bot w⟩), hh_bot w⟩
  simp only [map_zero, EReal.coe_zero, add_zero]
  constructor
  · intro hmin
    obtain ⟨x₀, hgx₀, hhx₀⟩ := hdom
    have hx₀_top : primalObj f g h x₀ ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hgx₀) hhx₀
    have hz_top : primalObj f g h z ≠ ⊤ := fun ht ↦ hx₀_top <| top_le_iff.1 <| by
      rw [← ht]; exact hmin (mem_univ x₀)
    exact ⟨hne_bot z, hz_top, fun x' ↦ hmin (mem_univ x')⟩
  · rintro ⟨_, _, hle⟩ x' _; exact hle x'

private lemma mem_dualSolSet_of_subdifferential_inter {f : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι → EReal} {z u : EuclideanSpace ℝ ι}
    (hz₁ : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h) u)
    (hz₂ : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x ↦ (f x : EReal) + g x)) (-u)) :
    u ∈ dualSolSet f g h := by
  rw [mem_dualSolSet_iff]; intro u' _
  have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hz₁ u'
  have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hz₂ (-u')
  have hin : (innerₗ (EuclideanSpace ℝ ι) (-u' - -u) z : ℝ) =
      -(innerₗ (EuclideanSpace ℝ ι) (u' - u) z : ℝ) := by
    simp only [innerₗ_apply_apply]; rw [show -u' - -u = -(u' - u) by abel, inner_neg_left]
  rw [hin, EReal.coe_neg] at h2
  have hsum := add_le_add h2 h1
  have hb1 := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hz₁
  have ht1 := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hz₁
  have hb2 := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hz₂
  have ht2 := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hz₂
  set a := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
    (fun x ↦ (f x : EReal) + g x) (-u)
  set b := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u
  set r : ℝ := innerₗ (EuclideanSpace ℝ ι) (u' - u) z
  change (a + (-r : EReal)) + (b + (r : EReal)) ≤ _ at hsum
  have hcancel : (a + (-r : EReal)) + (b + (r : EReal)) = a + b := by
    rw [← EReal.coe_toReal ht2 hb2, ← EReal.coe_toReal ht1 hb1]
    norm_cast; ring
  rw [hcancel] at hsum
  exact hsum

omit [Fintype ι] in
private lemma isProperConvexLSC_coe_add {f : EuclideanSpace ℝ ι → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {g : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g) :
    IsProperConvexLSC (fun x ↦ (f x : EReal) + g x) := by
  have hbot (x : EuclideanSpace ℝ ι) : (f x : EReal) + g x ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg.1.ne_bot x⟩
  obtain ⟨x₀, hx₀⟩ := hg.1.exists_ne_top
  refine ⟨TauCeti.isProper_iff.2 ⟨hbot, ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩⟩,
    ?_, ?_⟩
  · intro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
    have hgx₁ : g x₁ ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hx₁; exact absurd hx₁ (by simp)
    have hgx₂ : g x₂ ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hx₂; exact absurd hx₂ (by simp)
    have hle := TauCeti.le_coe_of_convex_epigraph hg.2.1 hgx₁ hgx₂ ha hb hab
    have hf_le : f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ :=
      hf_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    have h1 : f x₁ + (g x₁).toReal ≤ t₁ := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hgx₁ (hg.1.ne_bot x₁)]
      exact hx₁
    have h2 : f x₂ + (g x₂).toReal ≤ t₂ := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hgx₂ (hg.1.ne_bot x₂)]
      exact hx₂
    calc (f (a • x₁ + b • x₂) : EReal) + g (a • x₁ + b • x₂)
        ≤ ((a * f x₁ + b * f x₂ : ℝ) : EReal) +
            ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) :=
          add_le_add (EReal.coe_le_coe_iff.2 hf_le) hle
      _ ≤ ((a * t₁ + b * t₂ : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
  · intro x y hy; dsimp only at hy
    have hcont_f : LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
      (EReal.continuous_coe_iff.2 hf_cont).lowerSemicontinuous
    have hlt : ∃ r₁ r₂ : ℝ, (r₁ : EReal) < (f x : EReal) ∧ (r₂ : EReal) < g x ∧
        y < (r₁ : EReal) + r₂ := by
      induction y with
      | top => exact absurd hy not_top_lt
      | bot =>
        obtain ⟨r₂, hr₂⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hg.1.ne_bot x))
        exact ⟨f x - 1, r₂, EReal.coe_lt_coe_iff.2 (by linarith), hr₂.2,
          by rw [← EReal.coe_add]; exact EReal.bot_lt_coe _⟩
      | coe y₀ =>
        cases hgx : g x with
        | bot => exact absurd hgx (hg.1.ne_bot x)
        | top =>
          exact ⟨f x - 1, y₀ - f x + 2, EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_top _,
            by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith⟩
        | coe b₀ =>
          rw [hgx, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
          exact ⟨f x - (f x + b₀ - y₀) / 3, b₀ - (f x + b₀ - y₀) / 3,
            EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_coe_iff.2 (by linarith),
            by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith⟩
    obtain ⟨r₁, r₂, hr₁, hr₂, hry⟩ := hlt
    filter_upwards [hcont_f x r₁ hr₁, hg.2.2 x r₂ hr₂] with z hz₁ hz₂
    exact hry.trans_le (add_le_add hz₁.le hz₂.le)

variable [DecidableEq ι]

/-- **Subdifferential characterization of fixed points of `tosMap`.** For `D.PosDef`, `0 < γ`,
convex differentiable `f` with gradient `df`, and `g, h` satisfying `IsProperConvexLSC`, `y` is a
fixed point of `tosMap D γ df g h` iff `-u ∈ ∂(f + g)(z)` and `u ∈ ∂h(z)` where
`z = scaledProx D⁻¹ γ h y` and `u = dualIterate D γ y z`. -/
theorem tosMap_eq_self_iff_mem_subdifferential {D : Matrix ι ι ℝ} (hD : D.PosDef) {γ : ℝ}
    (hγ : 0 < γ) {f : EuclideanSpace ℝ ι → ℝ} {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ x, HasFDerivAt f (innerSL ℝ (df x)) x)
    {g h : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (y : EuclideanSpace ℝ ι) :
    tosMap D γ df g h y = y ↔
      let z := scaledProx D⁻¹ γ h y;
      let u := dualIterate D γ y z;
      (-u) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun x ↦ (f x : EReal) + g x) z ∧
        u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z := by
  dsimp only
  set z := scaledProx D⁻¹ γ h y
  set u := dualIterate D γ y z
  have hu_mem : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z := by
    simpa only [u, dualIterate_def] using
      smul_toEuclideanLin_sub_scaledProx_mem_subdifferential hD.inv hγ hh.1 hh.2.1 hh.2.2 y
  have htos : tosMap D γ df g h y = y ↔
      z = scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) := by
    rw [tosMap_def]
    change y - z + scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) = y ↔ _
    constructor
    · intro heq
      exact eq_of_sub_eq_zero
        (by rw [show z - scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) =
          -((y - z + scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z))) - y) by
          abel, sub_eq_zero.2 heq, neg_zero])
    · intro heq; rw [← heq]; abel
  rw [htos, eq_scaledProx_iff_mem_subdifferential hD.inv hγ hg.1 hg.2.1 hg.2.2,
    mem_subdifferential_add_coe_iff hf_conv hf_grad hg]
  have hlin : γ⁻¹ • D⁻¹.toEuclideanLin (((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) - z) =
      -u - df z := by
    have hDinv_mul : D⁻¹.toEuclideanLin (D.toEuclideanLin (df z)) = df z := by
      rw [← Matrix.mul_toEuclideanLin_apply,
        Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.2 hD.det_pos.ne'),
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [show (2 : ℝ) • z - y - γ • D.toEuclideanLin (df z) - z =
        -(y - z) - γ • D.toEuclideanLin (df z) by module,
      map_sub, map_neg, map_smul, hDinv_mul, smul_sub, smul_neg, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul]
    rfl
  rw [hlin]
  exact ⟨fun hg_mem ↦ ⟨hg_mem, hu_mem⟩, fun ⟨hg_mem, _⟩ ↦ hg_mem⟩

/-- **Fixed-point decomposition (Theorem 4, Eq. (51)).**
Under `D.PosDef`, `0 < γ`, convex differentiable `f` with gradient `df`, `IsProperConvexLSC g`,
`IsProperConvexLSC h`, and `HasRelintQualification g h`,
`{y | tosMap D γ df g h y = y} =`
`primalSolSet f g h + (fun u ↦ γ • D.toEuclideanLin u) '' dualSolSet f g h`. -/
theorem tosMap_fixedPoints_eq {D : Matrix ι ι ℝ} (hD : D.PosDef) {γ : ℝ} (hγ : 0 < γ)
    {f : EuclideanSpace ℝ ι → ℝ} {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ x, HasFDerivAt f (innerSL ℝ (df x)) x)
    {g h : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hqual : HasRelintQualification g h) :
    {y | tosMap D γ df g h y = y} =
      primalSolSet f g h + (fun u ↦ γ • D.toEuclideanLin u) '' dualSolSet f g h := by
  have hD_inv : ∀ v, D.toEuclideanLin (D⁻¹.toEuclideanLin v) = v := fun v ↦ by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.2 hD.det_pos.ne'),
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hD_inv' : ∀ v, D⁻¹.toEuclideanLin (D.toEuclideanLin v) = v := fun v ↦ by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.2 hD.det_pos.ne'),
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf_grad z).continuousAt
  have hfg_reg : IsProperConvexLSC (fun x ↦ (f x : EReal) + g x) :=
    isProperConvexLSC_coe_add hf_conv hf_cont hg
  have hfg_conv := hfg_reg.2.1
  have hfg_bot := hfg_reg.1.ne_bot
  have hfg_dom : {x : EuclideanSpace ℝ ι | (f x : EReal) + g x ≠ ⊤} = {x | g x ≠ ⊤} := by
    ext x; simp [EReal.add_eq_top_iff]
  obtain ⟨x₀, hx₀g, hx₀h⟩ := hqual
  have hx₀g_dom : g x₀ ≠ ⊤ := intrinsicInterior_subset hx₀g
  have hx₀h_dom : h x₀ ≠ ⊤ := intrinsicInterior_subset hx₀h
  have hx₀fg_dom : (f x₀ : EReal) + g x₀ ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top _) hx₀g_dom
  have hdom_inter : ∃ x₀, g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤ := ⟨x₀, hx₀g_dom, hx₀h_dom⟩
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · rw [mem_ofPred_eq, tosMap_eq_self_iff_mem_subdifferential hD hγ hf_conv hf_grad hg hh] at hy
    obtain ⟨hfg_mem, hh_mem⟩ := hy
    set z := scaledProx D⁻¹ γ h y
    set u := dualIterate D γ y z
    have hprimal : z ∈ primalSolSet f g h := by
      rw [mem_primalSolSet_iff_zero_mem_subdifferential hg.1.ne_bot hh.1.ne_bot hdom_inter,
        show primalObj f g h = (fun x ↦ (f x : EReal) + g x) + h from rfl]
      exact TauCeti.subdifferential_add_subset (innerₗ _) _ _ z
        ⟨-u, hfg_mem, u, hh_mem, neg_add_cancel u⟩
    have hdual : u ∈ dualSolSet f g h := mem_dualSolSet_of_subdifferential_inter
      ((TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hh.1 hh.2.1
        hh.2.2).1 hh_mem)
      ((TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hfg_reg.1 hfg_reg.2.1
        hfg_reg.2.2).1 hfg_mem)
    refine ⟨z, hprimal, γ • D.toEuclideanLin u, ⟨u, hdual, rfl⟩, ?_⟩
    change z + γ • D.toEuclideanLin u = y
    rw [show u = dualIterate D γ y z from rfl, dualIterate_def, map_smul, smul_smul,
      mul_inv_cancel₀ hγ.ne', one_smul, hD_inv]; abel
  · rintro _ ⟨z, hz, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, tosMap_eq_self_iff_mem_subdifferential hD hγ hf_conv hf_grad hg hh]
    rw [mem_primalSolSet_iff_zero_mem_subdifferential hg.1.ne_bot hh.1.ne_bot hdom_inter] at hz
    have hsum_eq := subdifferential_innerₗ_add_eq_relint hfg_conv hh.2.1 hfg_bot hh.1.ne_bot
      (by rw [hfg_dom]; exact ⟨x₀, hx₀g, hx₀h⟩) z
    have hz_mem : (0 : EuclideanSpace ℝ ι) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun x ↦ (f x : EReal) + g x) z +
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z := by
      rw [← hsum_eq]; exact hz
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_zero⟩ := Set.mem_add.1 hz_mem
    have hw₁_eq : w₁ = -w₂ := eq_neg_of_add_eq_zero_left hw_zero
    rw [hw₁_eq] at hw₁
    have hadj (a b : EuclideanSpace ℝ ι) :
        innerₗ (EuclideanSpace ℝ ι) a ((LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] _) b) =
          innerₗ (EuclideanSpace ℝ ι) ((LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] _) a) b := rfl
    have hkt_w₂ := (TauCeti.kuhn_tucker_fenchel_iff (innerₗ (EuclideanSpace ℝ ι))
      (innerₗ (EuclideanSpace ℝ ι)) LinearMap.id LinearMap.id hadj hfg_bot hh.1.ne_bot z
      (-w₂)).2 (by simpa only [LinearMap.id_apply, neg_neg] using And.intro hw₁ hw₂)
    simp only [LinearMap.id_apply, neg_neg] at hkt_w₂
    obtain ⟨hz_fg_top, hz_h_top, hfg_w₂_top, hh_w₂_top, hgap_w₂⟩ := hkt_w₂
    have hfg_u_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x ↦ (f x : EReal) + g x) (-u) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := x₀) hx₀fg_dom (-u)
    have hh_u_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := x₀) hx₀h_dom u
    have hfg_w₂_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x ↦ (f x : EReal) + g x) (-w₂) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := x₀) hx₀fg_dom (-w₂)
    have hh_w₂_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h w₂ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := x₀) hx₀h_dom w₂
    have hdual_le : dualObj f g h u ≤ dualObj f g h w₂ := hu (mem_univ w₂)
    have hdual_w₂_top : dualObj f g h w₂ ≠ ⊤ := EReal.add_ne_top hfg_w₂_top hh_w₂_top
    have hdual_u_top : dualObj f g h u ≠ ⊤ :=
      fun ht ↦ hdual_w₂_top (top_le_iff.1 (ht ▸ hdual_le))
    have hfg_u_top : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x ↦ (f x : EReal) + g x) (-u) ≠ ⊤ :=
      fun ht ↦ hdual_u_top (by rw [dualObj_def, ht, EReal.top_add_of_ne_bot hh_u_bot])
    have hh_u_top : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊤ :=
      fun ht ↦ hdual_u_top (by rw [dualObj_def, ht, EReal.add_top_of_ne_bot hfg_u_bot])
    have hweak := TauCeti.weak_fenchel_duality_pointwise (innerₗ (EuclideanSpace ℝ ι))
      (innerₗ (EuclideanSpace ℝ ι)) LinearMap.id LinearMap.id hadj hfg_bot hh.1.ne_bot z
      (y := -u) (by simpa only [LinearMap.id_apply] using hfg_u_top)
      (by simpa only [neg_neg] using hh_u_top)
    simp only [LinearMap.id_apply, neg_neg] at hweak
    have hgap_u : ((f z : EReal) + g z) + h z =
        -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (fun x ↦ (f x : EReal) + g x) (-u) -
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u := by
      have h1 : (dualObj f g h u).toReal ≤ (dualObj f g h w₂).toReal :=
        EReal.toReal_le_toReal hdual_le (EReal.add_ne_bot_iff.2 ⟨hfg_u_bot, hh_u_bot⟩) hdual_w₂_top
      have hsub_bot : -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
          (fun x ↦ (f x : EReal) + g x) (-u) -
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊥ := by
        rw [← EReal.coe_toReal hfg_u_top hfg_u_bot, ← EReal.coe_toReal hh_u_top hh_u_bot,
          ← EReal.coe_neg, ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
      have h2 := EReal.toReal_le_toReal hweak hsub_bot (EReal.add_ne_top hz_fg_top hz_h_top)
      simp only [dualObj_def] at h1
      rw [← EReal.coe_toReal hfg_w₂_top hfg_w₂_bot, ← EReal.coe_toReal hh_w₂_top hh_w₂_bot,
        ← EReal.coe_toReal hfg_u_top hfg_u_bot, ← EReal.coe_toReal hh_u_top hh_u_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe] at h1
      rw [← EReal.coe_toReal hz_fg_top (hfg_bot z), ← EReal.coe_toReal hz_h_top (hh.1.ne_bot z),
        ← EReal.coe_toReal hfg_w₂_top hfg_w₂_bot, ← EReal.coe_toReal hh_w₂_top hh_w₂_bot]
        at hgap_w₂
      rw [← EReal.coe_toReal hz_fg_top (hfg_bot z), ← EReal.coe_toReal hz_h_top (hh.1.ne_bot z),
        ← EReal.coe_toReal hfg_u_top hfg_u_bot, ← EReal.coe_toReal hh_u_top hh_u_bot]
        at h2 ⊢
      simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_eq_coe_iff] at hgap_w₂ ⊢
      simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.toReal_coe] at h2
      linarith
    have hkt_u := (TauCeti.kuhn_tucker_fenchel_iff (innerₗ (EuclideanSpace ℝ ι))
      (innerₗ (EuclideanSpace ℝ ι)) LinearMap.id LinearMap.id hadj hfg_bot hh.1.ne_bot z
      (-u)).1 (by simpa only [LinearMap.id_apply, neg_neg] using
        ⟨hz_fg_top, hz_h_top, hfg_u_top, hh_u_top, hgap_u⟩)
    simp only [LinearMap.id_apply, neg_neg] at hkt_u
    obtain ⟨hfg_u, hh_u⟩ := hkt_u
    have hz_prox : z = scaledProx D⁻¹ γ h (z + γ • D.toEuclideanLin u) := by
      rw [eq_scaledProx_iff_mem_subdifferential hD.inv hγ hh.1 hh.2.1 hh.2.2]
      simpa only [add_sub_cancel_left, map_smul, hD_inv', smul_smul, inv_mul_cancel₀ hγ.ne',
        one_smul] using hh_u
    have hu_iter : dualIterate D γ (z + γ • D.toEuclideanLin u)
        (scaledProx D⁻¹ γ h (z + γ • D.toEuclideanLin u)) = u := by
      rw [← hz_prox, dualIterate_def, add_sub_cancel_left, map_smul, hD_inv', smul_smul,
        inv_mul_cancel₀ hγ.ne', one_smul]
    dsimp only; rw [hu_iter, ← hz_prox]; exact ⟨hfg_u, hh_u⟩

/-- **Repaired Corollary 1.** If `y` is a fixed point of
`tosMap D γ df g h`, then `z = scaledProx D⁻¹ γ h y` belongs to `primalSolSet f g h`,
`scaledProx D⁻¹ γ h y = scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z))`, and
`u = dualIterate D γ y z` belongs to `dualSolSet f g h`. -/
theorem primalSolSet_and_dualSolSet_of_tosMap_eq_self {D : Matrix ι ι ℝ} (hD : D.PosDef) {γ : ℝ}
    (hγ : 0 < γ) {f : EuclideanSpace ℝ ι → ℝ} {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ x, HasFDerivAt f (innerSL ℝ (df x)) x)
    {g h : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    {y : EuclideanSpace ℝ ι} (hy : tosMap D γ df g h y = y) :
    let z := scaledProx D⁻¹ γ h y
    z ∈ primalSolSet f g h ∧
      scaledProx D⁻¹ γ h y =
        scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) ∧
      dualIterate D γ y z ∈ dualSolSet f g h := by
  dsimp only
  set z := scaledProx D⁻¹ γ h y
  set u := dualIterate D γ y z
  obtain ⟨hfg_mem, hh_mem⟩ :=
    (tosMap_eq_self_iff_mem_subdifferential hD hγ hf_conv hf_grad hg hh y).1 hy
  have hz_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hh_mem
  have hfg_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hfg_mem
  have hg_top : g z ≠ ⊤ := fun ht ↦ hfg_top (by
    change (f z : EReal) + g z = ⊤; rw [ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun w ↦ (hf_grad w).continuousAt
  have hfg_reg : IsProperConvexLSC (fun x ↦ (f x : EReal) + g x) :=
    isProperConvexLSC_coe_add hf_conv hf_cont hg
  have hprimal : z ∈ primalSolSet f g h := by
    rw [mem_primalSolSet_iff_zero_mem_subdifferential hg.1.ne_bot hh.1.ne_bot ⟨z, hg_top, hz_top⟩,
      show primalObj f g h = (fun x ↦ (f x : EReal) + g x) + h from rfl]
    exact TauCeti.subdifferential_add_subset (innerₗ _) _ _ z
      ⟨-u, hfg_mem, u, hh_mem, neg_add_cancel u⟩
  have hprox_eq : z = scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) := by
    have h1 := hy
    rw [tosMap_def] at h1
    change y - z + scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) = y at h1
    exact eq_of_sub_eq_zero
      (by rw [show z - scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) =
        -((y - z + scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z))) - y) by
        abel, sub_eq_zero.2 h1, neg_zero])
  have hdual : u ∈ dualSolSet f g h := mem_dualSolSet_of_subdifferential_inter
    ((TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hh.1 hh.2.1
      hh.2.2).1 hh_mem)
    ((TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hfg_reg.1 hfg_reg.2.1
      hfg_reg.2.2).1 hfg_mem)
  exact ⟨hprimal, hprox_eq, hdual⟩

/-- **Counterexample to the printed `prox^{D⁻¹}_{γ h}` formula in `index.tex:1264`.** On
`EuclideanSpace ℝ (Fin 1)` with `D = 1`, `γ = 1`, `f = 0`, `g = ι_{0}`, `h(x) = x 0`, and `y = 1`,
all standing regularity and relative-interior qualification assumptions hold and
`tosMap D γ df g h y = y`, yet
`scaledProx D⁻¹ γ h y ≠ scaledProx D⁻¹ γ h ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z))`. -/
theorem exists_counterexample_cor_fixed_point :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let df : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun x ↦ @ite EReal (x = 0) (Classical.propDecidable _) (0 : EReal) ⊤
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (x 0 : EReal)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let z := scaledProx D⁻¹ γ h y
    D.PosDef ∧ 0 < γ ∧ ConvexOn ℝ Set.univ f ∧ (∀ x, HasFDerivAt f (innerSL ℝ (df x)) x) ∧
      IsProperConvexLSC g ∧ IsProperConvexLSC h ∧ HasRelintQualification g h ∧
      tosMap D γ df g h y = y ∧
      scaledProx D⁻¹ γ h y ≠
        scaledProx D⁻¹ γ h ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) := by
  classical
  intro D γ f df g h y z
  have hf_grad (x : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt f (innerSL ℝ (df x)) x := by
    simpa [f, df] using hasFDerivAt_const (0 : ℝ) x
  have hg_eq : g = fun x : EuclideanSpace ℝ (Fin 1) ↦ if x = 0 then (0 : EReal) else ⊤ := by
    ext x; simp [g]
  have hg_prop : TauCeti.IsProper g := by
    rw [hg_eq]; exact TauCeti.isProper_ite (s := {(0 : EuclideanSpace ℝ (Fin 1))})
      ⟨0, rfl⟩ (fun _ ↦ 0)
  have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | g p.1 ≤ p.2} := by
    rw [hg_eq]
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1
      (convexOn_const (0 : ℝ) (convex_singleton (0 : EuclideanSpace ℝ (Fin 1))))
  have hg_lsc : LowerSemicontinuous g := by
    have heq : g = TauCeti.erealIndicator {(0 : EuclideanSpace ℝ (Fin 1))} := by
      ext x; simp [g, TauCeti.erealIndicator_def]
    rw [heq, TauCeti.lowerSemicontinuous_erealIndicator_iff]; exact isClosed_singleton
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_coe (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
  have hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} := by
    have hcv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ le_of_eq (by simp [smul_eq_mul])⟩
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hcv
  have hh_lsc : LowerSemicontinuous h :=
    (EReal.continuous_coe_iff.2 (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).lowerSemicontinuous
  have hqual : HasRelintQualification g h := by
    rw [hasRelintQualification_iff]
    refine ⟨0, ?_, ?_⟩
    · have hdom_g : {x : EuclideanSpace ℝ (Fin 1) | g x ≠ ⊤} = {0} := by
        ext x; simp [g]
      rw [hdom_g, intrinsicInterior_singleton]; rfl
    · have hdom_h : {x : EuclideanSpace ℝ (Fin 1) | h x ≠ ⊤} = Set.univ := by
        ext x; simp [h]
      rw [hdom_h]; simp
  have hD1 : (D⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [D]
  have hD1_pos : (D⁻¹ : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [hD1]; exact Matrix.PosDef.one
  have hprox_h (w : EuclideanSpace ℝ (Fin 1)) :
      scaledProx D⁻¹ 1 h w = w - WithLp.toLp 2 ![1] := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential hD1_pos zero_lt_one hh_prop hh_conv hh_lsc]
    rw [hD1, inv_one, one_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      show w - (w - WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![1] by abel]
    rw [TauCeti.mem_subdifferential_coe_iff]; intro x'
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero]
    linarith
  have hprox_g (w : EuclideanSpace ℝ (Fin 1)) : scaledProx D⁻¹ 1 g w = 0 := by
    symm; rw [eq_scaledProx_iff_mem_subdifferential hD1_pos zero_lt_one hg_prop hg_conv hg_lsc]
    rw [TauCeti.mem_subdifferential_iff]; refine ⟨hg_prop.ne_bot 0, by simp [g], fun x' ↦ ?_⟩
    by_cases hx : x' = 0
    · subst hx; simp [g]
    · simp [g, hx]
  have hz_eq : z = 0 := by
    dsimp only [z]; rw [hprox_h]; ext i; fin_cases i; simp [y]
  have htos : tosMap D 1 df g h y = y := by
    rw [tosMap_def]; dsimp only; rw [show scaledProx D⁻¹ 1 h y = z from rfl, hz_eq, hprox_g]; abel
  have hdiff : scaledProx D⁻¹ γ h y ≠
      scaledProx D⁻¹ γ h ((2 : ℝ) • z - y - γ • D.toEuclideanLin (df z)) := by
    dsimp only [γ]; rw [show scaledProx D⁻¹ 1 h y = z from rfl, hz_eq, hprox_h]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [y, df] at h0; linarith
  exact ⟨Matrix.PosDef.one, zero_lt_one, convexOn_const 0 convex_univ, hf_grad,
    ⟨hg_prop, hg_conv, hg_lsc⟩, ⟨hh_prop, hh_conv, hh_lsc⟩, hqual, htos, hdiff⟩

end FixedPointCharacterization

end Papers.arxiv_1806_07294

end

end

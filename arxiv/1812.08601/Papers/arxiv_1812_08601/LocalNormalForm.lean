module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Criterion of reality
   of zeros in a polynomial sequence satisfying a three-term recurrence relation",
   arXiv:1812.08601, https://arxiv.org/abs/1812.08601. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Papers.arxiv_1812_08601.RationalMap
public import Papers.arxiv_1812_08601.Recurrence

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Half-Planes on $\mathbb{C}P^1$ and Local Holomorphic $m$-th Power Normal Forms

This module defines the real preimage locus $\widetilde{\Gamma_Q} = f^{-1}(\mathbb{R}P^1)$,
the open half-planes `HPlus`/`HMinus`, embedded real intervals `IccCP1`/`IooCP1` on
$\mathbb{C}P^1$, and proves complex and real-symmetric local $m$-th power normal forms for
holomorphic functions near zeros and real critical points.

## Main declarations

* `Papers.arxiv_1812_08601.tildeGammaQ`, `Papers.arxiv_1812_08601.HPlus`,
  `Papers.arxiv_1812_08601.HMinus`, `Papers.arxiv_1812_08601.IccCP1`,
  `Papers.arxiv_1812_08601.IooCP1`
* `Papers.arxiv_1812_08601.exists_local_pow_normalForm`,
  `Papers.arxiv_1812_08601.exists_real_local_pow_normalForm_of_factor`,
  `Papers.arxiv_1812_08601.exists_real_local_pow_normalForm`,
  `Papers.arxiv_1812_08601.exists_nonreal_realVal_of_normalForm`
-/

namespace Papers.arxiv_1812_08601

open Complex Filter Function OnePoint Polynomial Set Topology

public section

section CurveAndHalfPlanes

/-- The real preimage curve $\widetilde{\Gamma_Q} = f^{-1}(\mathbb{R}P^1) \subset \mathbb{C}P^1$
for the rational map $f = Q_1^2 / Q_2$. -/
noncomputable def tildeGammaQ (Q₁ Q₂ : ℝ[X]) : Set CP1 :=
  ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' RP1

/-- Definitional unfolding of `tildeGammaQ`. -/
theorem tildeGammaQ_def (Q₁ Q₂ : ℝ[X]) :
    tildeGammaQ Q₁ Q₂ = ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' RP1 := by
  rfl

@[simp]
theorem mem_tildeGammaQ_iff (Q₁ Q₂ : ℝ[X]) (p : CP1) :
    p ∈ tildeGammaQ Q₁ Q₂ ↔ ratMapReal (Q₁ ^ 2) Q₂ p ∈ RP1 := by
  rfl

/-- The open upper half-plane embedded in $\mathbb{C}P^1$. -/
def HPlus : Set CP1 :=
  ((↑) : ℂ → CP1) '' {z : ℂ | 0 < z.im}

/-- The open lower half-plane embedded in $\mathbb{C}P^1$. -/
def HMinus : Set CP1 :=
  ((↑) : ℂ → CP1) '' {z : ℂ | z.im < 0}

/-- The closed real interval $[a, b]$ embedded in $\mathbb{C}P^1$. -/
def IccCP1 (a b : ℝ) : Set CP1 :=
  ((↑) : ℂ → CP1) '' {z : ℂ | z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b}

/-- The open real interval $(a, b)$ embedded in $\mathbb{C}P^1$. -/
def IooCP1 (a b : ℝ) : Set CP1 :=
  ((↑) : ℂ → CP1) '' {z : ℂ | z.im = 0 ∧ a < z.re ∧ z.re < b}

@[simp]
theorem coe_mem_HPlus_iff (z : ℂ) : (z : CP1) ∈ HPlus ↔ 0 < z.im := by
  simp [HPlus]

@[simp]
theorem infty_notMem_HPlus : (∞ : CP1) ∉ HPlus := by
  rintro ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

@[simp]
theorem coe_mem_HMinus_iff (z : ℂ) : (z : CP1) ∈ HMinus ↔ z.im < 0 := by
  simp [HMinus]

@[simp]
theorem infty_notMem_HMinus : (∞ : CP1) ∉ HMinus := by
  rintro ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

@[simp]
theorem coe_mem_IccCP1_iff (a b : ℝ) (z : ℂ) :
    (z : CP1) ∈ IccCP1 a b ↔ z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b := by
  simp [IccCP1]

@[simp]
theorem infty_notMem_IccCP1 (a b : ℝ) : (∞ : CP1) ∉ IccCP1 a b := by
  rintro ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

@[simp]
theorem coe_mem_IooCP1_iff (a b : ℝ) (z : ℂ) :
    (z : CP1) ∈ IooCP1 a b ↔ z.im = 0 ∧ a < z.re ∧ z.re < b := by
  simp [IooCP1]

@[simp]
theorem infty_notMem_IooCP1 (a b : ℝ) : (∞ : CP1) ∉ IooCP1 a b := by
  rintro ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem IooCP1_subset_IccCP1 (a b : ℝ) : IooCP1 a b ⊆ IccCP1 a b := by
  rintro p ⟨z, ⟨him, ha, hb⟩, rfl⟩
  exact ⟨z, ⟨him, ha.le, hb.le⟩, rfl⟩

theorem IccCP1_subset_RP1 (a b : ℝ) : IccCP1 a b ⊆ RP1 := by
  rintro p ⟨z, ⟨him, _, _⟩, rfl⟩
  exact (coe_mem_RP1_iff z).mpr him

theorem isOpen_HPlus : IsOpen HPlus :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const Complex.continuous_im)

theorem isOpen_HMinus : IsOpen HMinus :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt Complex.continuous_im continuous_const)

theorem disjoint_HPlus_HMinus : Disjoint HPlus HMinus := by
  rw [Set.disjoint_left]
  rintro p ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  have heq : w = z := OnePoint.coe_injective hzw
  subst heq
  have hz' : 0 < w.im := hz
  have hw' : w.im < 0 := hw
  linarith

theorem HPlus_union_HMinus_eq_compl_RP1 : HPlus ∪ HMinus = RP1ᶜ := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp only [Set.mem_union, coe_mem_HPlus_iff, coe_mem_HMinus_iff, Set.mem_compl_iff,
      coe_mem_RP1_iff]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h |>.symm⟩

theorem isConnected_HPlus : IsConnected HPlus := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · nlinarith
  have hne : ({z : ℂ | 0 < z.im}).Nonempty := ⟨Complex.I, by simp⟩
  exact (hconv.isConnected hne).image _ OnePoint.continuous_coe.continuousOn

theorem isConnected_HMinus : IsConnected HMinus := by
  have hconv : Convex ℝ {z : ℂ | z.im < 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · nlinarith
  have hne : ({z : ℂ | z.im < 0}).Nonempty := ⟨-Complex.I, by simp⟩
  exact (hconv.isConnected hne).image _ OnePoint.continuous_coe.continuousOn

theorem conjCP1_image_HPlus : conjCP1 '' HPlus = HMinus := by
  ext p
  induction p using OnePoint.rec with
  | infty =>
    simp only [Set.mem_image, infty_notMem_HMinus, iff_false, not_exists, not_and]
    rintro x ⟨z, _, rfl⟩ h
    simp at h
  | coe z =>
    constructor
    · rintro ⟨q, ⟨w, hw, rfl⟩, hq⟩
      rw [conjCP1_coe, OnePoint.coe_eq_coe] at hq
      rw [coe_mem_HMinus_iff, ← hq, Complex.conj_im]
      have hw' : 0 < w.im := hw
      linarith
    · intro hz
      rw [coe_mem_HMinus_iff] at hz
      refine ⟨((starRingEnd ℂ z : ℂ) : CP1), ?_, ?_⟩
      · rw [coe_mem_HPlus_iff, Complex.conj_im]
        linarith
      · simp

theorem conjCP1_image_HMinus : conjCP1 '' HMinus = HPlus := by
  rw [← conjCP1_image_HPlus, ← Set.image_comp]
  simp

theorem isClosed_IccCP1 (a b : ℝ) : IsClosed (IccCP1 a b) := by
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have heq : IccCP1 a b = ((fun t : ℝ ↦ ((t : ℂ) : CP1)) '' Set.Icc a b) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe z =>
      simp only [coe_mem_IccCP1_iff, Set.mem_image, Set.mem_Icc, OnePoint.coe_eq_coe]
      constructor
      · rintro ⟨him, ha, hb⟩
        exact ⟨z.re, ⟨ha, hb⟩, Complex.ext rfl him.symm⟩
      · rintro ⟨t, ⟨ha, hb⟩, rfl⟩
        exact ⟨Complex.ofReal_im t, ha, hb⟩
  rw [heq]
  exact (hcomp.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem closure_HPlus_eq : closure HPlus = HPlus ∪ RP1 := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (HPlus ∪ RP1) := by
      have hcompl : (HPlus ∪ RP1)ᶜ = HMinus := by
        ext p
        induction p using OnePoint.rec with
        | infty => simp
        | coe z =>
          simp only [Set.mem_compl_iff, Set.mem_union, coe_mem_HPlus_iff, coe_mem_RP1_iff,
            coe_mem_HMinus_iff, not_or, not_lt]
          exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2, fun h ↦ ⟨h.le, ne_of_lt h⟩⟩
      rw [← isOpen_compl_iff, hcompl]
      exact isOpen_HMinus
    exact closure_minimal Set.subset_union_left hclosed
  · refine Set.union_subset subset_closure ?_
    intro p hp
    rw [mem_RP1_iff] at hp
    rcases hp with rfl | ⟨x, rfl⟩
    · rw [mem_closure_iff]
      intro U hUo hUinf
      have hco : ∀ᶠ z : ℂ in cocompact ℂ, (z : CP1) ∈ U := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty.eventually (hUo.mem_nhds hUinf)
      obtain ⟨K, hKc, hKU⟩ := Filter.mem_cocompact.mp hco
      obtain ⟨r, hr⟩ := hKc.isBounded.subset_ball (0 : ℂ)
      let z : ℂ := ((max r 0 + 1 : ℝ) : ℂ) * Complex.I
      have hzK : z ∉ K := by
        intro hzK
        have hlt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hzK
        have hnorm : ‖z‖ = max r 0 + 1 := by
          simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_of_pos (by positivity : 0 < max r 0 + 1)]
        linarith [le_max_left r 0]
      refine ⟨(z : CP1), hKU hzK, ?_⟩
      rw [coe_mem_HPlus_iff]
      simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [le_max_right r 0]
    · rw [mem_closure_iff]
      intro U hUo hUx
      have hpre : IsOpen (((↑) : ℂ → CP1) ⁻¹' U) := hUo.preimage OnePoint.continuous_coe
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre (x : ℂ) hUx
      let z : ℂ := (x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
      refine ⟨(z : CP1), hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, abs_of_pos (by positivity)]
        linarith
      · rw [coe_mem_HPlus_iff]
        simp [z]
        linarith

theorem closure_HMinus_eq : closure HMinus = HMinus ∪ RP1 := by
  have h := congrArg (fun S : Set CP1 ↦ conjCP1 '' S) closure_HPlus_eq
  rw [Homeomorph.image_closure, conjCP1_image_HPlus, Set.image_union, conjCP1_image_HPlus] at h
  have hRP1 : conjCP1 '' RP1 = RP1 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [(mem_RP1_iff_conjCP1_eq q).mp hq]
    · intro hp
      exact ⟨p, hp, (mem_RP1_iff_conjCP1_eq p).mp hp⟩
  rwa [hRP1] at h

/-- For coprime `Q₁, Q₂ : ℝ[X]`, a finite point `z : ℂ` lies in `gammaQReal Q₁ Q₂`
if and only if `ratMapReal (Q₁ ^ 2) Q₂ z ∈ IccCP1 0 4`. -/
theorem mem_gammaQReal_iff_ratMapReal_mem_IccCP1 {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (z : ℂ) :
    z ∈ gammaQReal Q₁ Q₂ ↔ ratMapReal (Q₁ ^ 2) Q₂ (z : CP1) ∈ IccCP1 0 4 := by
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  by_cases hz : (Q₂.map (algebraMap ℝ ℂ)).eval z = 0
  · constructor
    · intro h
      exact (h.1 hz).elim
    · intro h
      rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hz] at h
      exact (infty_notMem_IccCP1 0 4 h).elim
  · rw [mem_gammaQReal_iff, mem_gammaQ_iff, ratMapReal_def,
      ratMap_coe_of_eval_ne_zero _ _ hz, coe_mem_IccCP1_iff, Polynomial.map_pow,
      Polynomial.eval_pow, and_iff_right hz]

end CurveAndHalfPlanes

section LocalNormalForm

private noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  { toFun := fun z ↦ c * z
    invFun := fun z ↦ c⁻¹ * z
    map_add' := fun x y ↦ mul_add c x y
    map_smul' := fun a x ↦ by simp [mul_left_comm]
    left_inv := fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ hc]
    right_inv := fun z ↦ by simp [← mul_assoc, mul_inv_cancel₀ hc]
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

private theorem hasStrictFDerivAt_mul_self_sub (z₀ c : ℂ) (q : ℂ → ℂ)
    (hq : AnalyticAt ℂ q z₀) (hq0 : q z₀ = c) :
    HasStrictFDerivAt (fun z ↦ (z - z₀) * q z)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z₀ := by
  have hsub : HasStrictDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasStrictDerivAt_id z₀).sub_const z₀
  have hq' : HasStrictDerivAt q (deriv q z₀) z₀ := hq.hasStrictDerivAt
  have hmul : HasStrictDerivAt (fun z : ℂ ↦ (z - z₀) * q z) (1 * q z₀ + (z₀ - z₀) * deriv q z₀)
      z₀ := hsub.mul hq'
  simp only [one_mul, sub_self, zero_mul, add_zero, hq0] at hmul
  exact hmul.hasStrictFDerivAt

private theorem cpow_nat_exp_log {w : ℂ} (hw : w ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (Complex.exp (Complex.log w / (m : ℂ))) ^ m = w := by
  rw [← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hm0, Complex.exp_log hw]

/-- Complex local $m$-th power normal form: if `g : ℂ → ℂ` is analytic at `z₀` with
`g z₀ = 0`, `¬ EventuallyConst g (𝓝 z₀)`, and `m = analyticOrderNatAt g z₀`, then there exist
an open neighborhood `U` of `z₀`, `r > 0`, and `e : OpenPartialHomeomorph ℂ ℂ` with
`e.source = U`, `e.target = Metric.ball 0 r`, `e z₀ = 0`, and `∀ z ∈ U, g z = (e z) ^ m`. -/
theorem exists_local_pow_normalForm {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hg0 : g z₀ = 0) (hnc : ¬ EventuallyConst g (𝓝 z₀)) :
    ∃ (U : Set ℂ) (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      IsOpen U ∧ z₀ ∈ U ∧ 0 < r ∧ e.source = U ∧ e.target = Metric.ball (0 : ℂ) r ∧
      e z₀ = 0 ∧ ∀ z ∈ U, g z = (e z) ^ (analyticOrderNatAt g z₀) := by
  set m := analyticOrderNatAt g z₀
  have hne_top : analyticOrderAt g z₀ ≠ ⊤ := fun htop ↦
    hnc (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨0, analyticOrderAt_eq_top.mp htop⟩)
  have hord : analyticOrderAt g z₀ = m := by
    simp only [m, analyticOrderNatAt]
    exact (ENat.natCast_toNat hne_top).symm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', Nat.cast_zero] at hord
    exact (hg.analyticOrderAt_eq_zero.mp hord) hg0
  obtain ⟨h, hh_ana, hh0, hfact⟩ := hg.analyticOrderAt_eq_natCast.mp hord
  have hfact' : ∀ᶠ z in 𝓝 z₀, g z = (z - z₀) ^ m * h z := by
    simpa only [smul_eq_mul] using hfact
  let c₀ : ℂ := Complex.exp (Complex.log (h z₀) / (m : ℂ))
  have hc₀ : c₀ ≠ 0 := Complex.exp_ne_zero _
  have hc₀_pow : c₀ ^ m = h z₀ := cpow_nat_exp_log hh0 hm_pos
  let q : ℂ → ℂ := fun z ↦ h z / h z₀
  have hq_ana : AnalyticAt ℂ q z₀ := hh_ana.div analyticAt_const hh0
  have hq0 : q z₀ = 1 := div_self hh0
  have hq_slit : q z₀ ∈ Complex.slitPlane := by
    rw [hq0]
    exact Complex.one_mem_slitPlane
  let u : ℂ → ℂ := fun z ↦ c₀ * Complex.exp (Complex.log (q z) / (m : ℂ))
  have hu_ana : AnalyticAt ℂ u z₀ := by
    have hlog_ana : AnalyticAt ℂ Complex.log (q z₀) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hq_slit)
          fun _ hz ↦ Complex.differentiableAt_log hz)
    have hlog : AnalyticAt ℂ (fun z ↦ Complex.log (q z)) z₀ := hlog_ana.comp hq_ana
    have hdiv : AnalyticAt ℂ (fun z ↦ Complex.log (q z) / (m : ℂ)) z₀ :=
      hlog.div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))
    have hexp_ana : AnalyticAt ℂ Complex.exp (Complex.log (q z₀) / (m : ℂ)) :=
      Complex.differentiable_exp.analyticAt _
    exact analyticAt_const.mul
      (AnalyticAt.comp (g := Complex.exp) (f := fun z ↦ Complex.log (q z) / (m : ℂ))
        hexp_ana hdiv)
  have hu0 : u z₀ = c₀ := by
    simp [u, hq0]
  let ψ : ℂ → ℂ := fun z ↦ (z - z₀) * u z
  have hψ_fderiv : HasStrictFDerivAt ψ ((mulCLE c₀ hc₀ : ℂ →L[ℂ] ℂ)) z₀ := by
    have h1 := hasStrictFDerivAt_mul_self_sub z₀ c₀ u hu_ana hu0
    have heq : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c₀ = (mulCLE c₀ hc₀ : ℂ →L[ℂ] ℂ) := by
      ext
      simp [mulCLE]
    rwa [heq] at h1
  let e₀ : OpenPartialHomeomorph ℂ ℂ := hψ_fderiv.toOpenPartialHomeomorph ψ
  have he₀_src : z₀ ∈ e₀.source := hψ_fderiv.mem_toOpenPartialHomeomorph_source
  have he₀_fun : ∀ z, e₀ z = ψ z := fun _ ↦ rfl
  have he₀_z0 : e₀ z₀ = 0 := by simp [he₀_fun, ψ]
  have hq_ev_ne : ∀ᶠ z in 𝓝 z₀, q z ≠ 0 :=
    hq_ana.continuousAt.eventually_ne (by rw [hq0]; exact one_ne_zero)
  have hdom : e₀.source ∩ {z | g z = (z - z₀) ^ m * h z} ∩ {z | q z ≠ 0} ∈ 𝓝 z₀ :=
    Filter.inter_mem (Filter.inter_mem (e₀.open_source.mem_nhds he₀_src) hfact') hq_ev_ne
  have htgt : e₀ '' (e₀.source ∩ {z | g z = (z - z₀) ^ m * h z} ∩ {z | q z ≠ 0}) ∈ 𝓝 (0 : ℂ) := by
    have hmem := e₀.image_mem_nhds he₀_src hdom
    rwa [he₀_z0] at hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp htgt
  let e : OpenPartialHomeomorph ℂ ℂ := e₀.restr (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r)
  have hr_sub_tgt : Metric.ball (0 : ℂ) r ⊆ e₀.target :=
    hr_sub.trans (by
      rintro y ⟨z, ⟨⟨hz, _⟩, _⟩, rfl⟩
      exact e₀.map_source hz)
  have hopen_s : IsOpen (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) :=
    e₀.isOpen_inter_preimage Metric.isOpen_ball
  have he_src : e.source = e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r := by
    change e₀.source ∩ interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) = _
    rw [hopen_s.interior_eq]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have he_tgt : e.target = Metric.ball (0 : ℂ) r := by
    ext y
    change y ∈ e₀.target ∩ e₀.symm ⁻¹' interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) ↔ _
    rw [hopen_s.interior_eq]
    constructor
    · rintro ⟨hy_tgt, _, hy_ball⟩
      simpa only [Set.mem_preimage, e₀.right_inv hy_tgt] using hy_ball
    · intro hy
      have hy_tgt : y ∈ e₀.target := hr_sub_tgt hy
      exact ⟨hy_tgt, e₀.map_target hy_tgt,
        by simpa only [Set.mem_preimage, e₀.right_inv hy_tgt] using hy⟩
  refine ⟨e.source, r, e, e.open_source, ?_, hr_pos, rfl, he_tgt, he₀_z0, ?_⟩
  · rw [he_src]
    exact ⟨he₀_src, by simp [he₀_z0, hr_pos]⟩
  · intro z hz
    have hball : e₀ z ∈ Metric.ball 0 r := by
      rw [he_src] at hz
      exact hz.2
    obtain ⟨w, ⟨⟨hw_src, hw_eq⟩, hw_q⟩, hw_e⟩ := hr_sub hball
    have hz_src : z ∈ e₀.source := (he_src ▸ hz).1
    have hzw : z = w := e₀.injOn hz_src hw_src hw_e.symm
    subst hzw
    rw [hw_eq]
    change (z - z₀) ^ m * h z = (ψ z) ^ m
    simp only [ψ, u, mul_pow]
    rw [hc₀_pow, cpow_nat_exp_log hw_q hm_pos]
    simp only [q]
    field_simp [hh0]

/-- Real-symmetric local $m$-th power normal form when the leading factor `(z - x₀)^m * h z` is
explicitly given with `h x₀ = (a : ℂ)` (`a : ℝ`, `a ≠ 0`). -/
theorem exists_real_local_pow_normalForm_of_factor {g h : ℂ → ℂ} {x₀ a : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (ha : a ≠ 0) (hh : AnalyticAt ℂ h (x₀ : ℂ)) (hh0 : h (x₀ : ℂ) = (a : ℂ))
    (hfact : ∀ᶠ z in 𝓝 (x₀ : ℂ), g z = (z - (x₀ : ℂ)) ^ m * h z)
    (hconj : ∀ᶠ z in 𝓝 (x₀ : ℂ), g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) :
    ∃ (U : Set ℂ) (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      IsOpen U ∧ (x₀ : ℂ) ∈ U ∧ 0 < r ∧
      (∀ z ∈ U, starRingEnd ℂ z ∈ U) ∧
      e.source = U ∧ e.target = Metric.ball (0 : ℂ) r ∧
      e (x₀ : ℂ) = 0 ∧
      (∀ z ∈ U, e (starRingEnd ℂ z) = starRingEnd ℂ (e z)) ∧
      (∀ z ∈ U, (e z).im = 0 ↔ z.im = 0) ∧
      ∀ z ∈ U, g z = ((if 0 < a then (1 : ℝ) else -1 : ℝ) : ℂ) * (e z) ^ m := by
  let s : ℝ := if 0 < a then 1 else -1
  have hs_abs : s * a = |a| := by
    simp only [s]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) ha)]
  have hs_sq : s * s = 1 := by
    simp only [s]
    split_ifs <;> norm_num
  have h_abs_pos : 0 < |a| := abs_pos.mpr ha
  let c₀ : ℝ := |a| ^ ((1 : ℝ) / (m : ℝ))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos h_abs_pos _
  have hc₀_pow : (c₀ : ℂ) ^ m = (s : ℂ) * (a : ℂ) := by
    have hr : c₀ ^ m = |a| := by
      simp only [c₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_abs_pos.le]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hm0, Real.rpow_one]
    have hc : ((c₀ ^ m : ℝ) : ℂ) = ((s * a : ℝ) : ℂ) := by rw [hr, hs_abs]
    simpa [Complex.ofReal_pow, Complex.ofReal_mul] using hc
  let q : ℂ → ℂ := fun z ↦ h z / (a : ℂ)
  have haℂ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hq_ana : AnalyticAt ℂ q (x₀ : ℂ) := hh.div analyticAt_const haℂ
  have hq0 : q (x₀ : ℂ) = 1 := by simp [q, hh0, haℂ]
  have hq_slit : q (x₀ : ℂ) ∈ Complex.slitPlane := by
    rw [hq0]
    exact Complex.one_mem_slitPlane
  have hconj_nhds : ∀ᶠ z in 𝓝 (x₀ : ℂ), q (starRingEnd ℂ z) = starRingEnd ℂ (q z) := by
    have hfact_conj : ∀ᶠ z in 𝓝 (x₀ : ℂ),
        g (starRingEnd ℂ z) = (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * h (starRingEnd ℂ z) := by
      have htend : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝 (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) := by
        simpa [Complex.conj_ofReal] using
          (Complex.continuous_conj.continuousAt (x := (x₀ : ℂ))).tendsto
      exact htend.eventually hfact
    filter_upwards [hfact, hfact_conj, hconj] with z hfz hfz_c hgc
    by_cases hzx : z = (x₀ : ℂ)
    · subst hzx
      simp [q, hh0, Complex.conj_ofReal]
    · have hsub_ne : (starRingEnd ℂ z - (x₀ : ℂ)) ^ m ≠ 0 := by
        refine pow_ne_zero m (sub_ne_zero.mpr fun heq ↦ hzx ?_)
        have := congrArg (starRingEnd ℂ) heq
        simpa [Complex.conj_ofReal] using this
      have hmul : (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * h (starRingEnd ℂ z) =
          (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * starRingEnd ℂ (h z) := by
        calc (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * h (starRingEnd ℂ z)
            = g (starRingEnd ℂ z) := hfz_c.symm
          _ = starRingEnd ℂ (g z) := hgc
          _ = starRingEnd ℂ ((z - (x₀ : ℂ)) ^ m * h z) := by rw [hfz]
          _ = (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * starRingEnd ℂ (h z) := by
              simp [Complex.conj_ofReal]
      have hh_c : h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := mul_left_cancel₀ hsub_ne hmul
      simp only [q, hh_c, map_div₀, Complex.conj_ofReal]
  let u : ℂ → ℂ := fun z ↦ (c₀ : ℂ) * Complex.exp (Complex.log (q z) / (m : ℂ))
  have hu_ana : AnalyticAt ℂ u (x₀ : ℂ) := by
    have hlog_ana : AnalyticAt ℂ Complex.log (q (x₀ : ℂ)) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hq_slit)
          fun _ hz ↦ Complex.differentiableAt_log hz)
    have hlog : AnalyticAt ℂ (fun z ↦ Complex.log (q z)) (x₀ : ℂ) := hlog_ana.comp hq_ana
    have hdiv : AnalyticAt ℂ (fun z ↦ Complex.log (q z) / (m : ℂ)) (x₀ : ℂ) :=
      hlog.div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))
    have hexp_ana : AnalyticAt ℂ Complex.exp (Complex.log (q (x₀ : ℂ)) / (m : ℂ)) :=
      Complex.differentiable_exp.analyticAt _
    exact analyticAt_const.mul
      (AnalyticAt.comp (g := Complex.exp) (f := fun z ↦ Complex.log (q z) / (m : ℂ))
        hexp_ana hdiv)
  have hu0 : u (x₀ : ℂ) = (c₀ : ℂ) := by simp [u, hq0]
  let ψ : ℂ → ℂ := fun z ↦ (z - (x₀ : ℂ)) * u z
  have hc₀ℂ : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
  have hψ_fderiv : HasStrictFDerivAt ψ ((mulCLE (c₀ : ℂ) hc₀ℂ : ℂ →L[ℂ] ℂ)) (x₀ : ℂ) := by
    have h1 := hasStrictFDerivAt_mul_self_sub (x₀ : ℂ) (c₀ : ℂ) u hu_ana hu0
    have heq : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (c₀ : ℂ) =
        (mulCLE (c₀ : ℂ) hc₀ℂ : ℂ →L[ℂ] ℂ) := by
      ext
      simp [mulCLE]
    rwa [heq] at h1
  let e₀ : OpenPartialHomeomorph ℂ ℂ := hψ_fderiv.toOpenPartialHomeomorph ψ
  have he₀_src : (x₀ : ℂ) ∈ e₀.source := hψ_fderiv.mem_toOpenPartialHomeomorph_source
  have he₀_fun : ∀ z, e₀ z = ψ z := fun _ ↦ rfl
  have he₀_x0 : e₀ (x₀ : ℂ) = 0 := by simp [he₀_fun, ψ]
  have hq_re_pos : ∀ᶠ z in 𝓝 (x₀ : ℂ), 0 < (q z).re :=
    (Complex.continuous_re.continuousAt.comp hq_ana.continuousAt).eventually
      (isOpen_Ioi.mem_nhds (by simp [hq0] : (0 : ℝ) < (q (x₀ : ℂ)).re))
  have hψ_conj_ev : ∀ᶠ z in 𝓝 (x₀ : ℂ), ψ (starRingEnd ℂ z) = starRingEnd ℂ (ψ z) := by
    filter_upwards [hconj_nhds, hq_re_pos] with z hqc hre
    have harg : (q z).arg ≠ Real.pi := by
      intro hpi
      have hneg := (Complex.arg_eq_pi_iff.mp hpi).1
      linarith
    simp only [ψ, u, hqc, Complex.log_conj (q z) harg, map_mul, map_sub, Complex.conj_ofReal]
    rw [← Complex.exp_conj, map_div₀, map_natCast]
  have hsymm_src : e₀.source ∩ (starRingEnd ℂ ⁻¹' e₀.source) ∈ 𝓝 (x₀ : ℂ) := by
    refine Filter.inter_mem (e₀.open_source.mem_nhds he₀_src) ?_
    have hopen : IsOpen (starRingEnd ℂ ⁻¹' e₀.source) :=
      e₀.open_source.preimage Complex.continuous_conj
    exact hopen.mem_nhds (by simpa [Complex.conj_ofReal] using he₀_src)
  have hgood : e₀.source ∩ (starRingEnd ℂ ⁻¹' e₀.source) ∩
      {z | g z = (z - (x₀ : ℂ)) ^ m * h z} ∩ {z | 0 < (q z).re} ∩
      {z | ψ (starRingEnd ℂ z) = starRingEnd ℂ (ψ z)} ∈ 𝓝 (x₀ : ℂ) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hsymm_src hfact) hq_re_pos) hψ_conj_ev
  have htgt : e₀ '' (e₀.source ∩ (starRingEnd ℂ ⁻¹' e₀.source) ∩
      {z | g z = (z - (x₀ : ℂ)) ^ m * h z} ∩ {z | 0 < (q z).re} ∩
      {z | ψ (starRingEnd ℂ z) = starRingEnd ℂ (ψ z)}) ∈ 𝓝 (0 : ℂ) := by
    have hmem := e₀.image_mem_nhds he₀_src hgood
    rwa [he₀_x0] at hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp htgt
  let e : OpenPartialHomeomorph ℂ ℂ := e₀.restr (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r)
  have hr_sub_tgt : Metric.ball (0 : ℂ) r ⊆ e₀.target :=
    hr_sub.trans (by
      rintro y ⟨z, ⟨⟨⟨⟨hz, _⟩, _⟩, _⟩, _⟩, rfl⟩
      exact e₀.map_source hz)
  have hopen_s : IsOpen (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) :=
    e₀.isOpen_inter_preimage Metric.isOpen_ball
  have he_src : e.source = e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r := by
    change e₀.source ∩ interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) = _
    rw [hopen_s.interior_eq]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have he_tgt : e.target = Metric.ball (0 : ℂ) r := by
    ext y
    change y ∈ e₀.target ∩ e₀.symm ⁻¹' interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) ↔ _
    rw [hopen_s.interior_eq]
    constructor
    · rintro ⟨hy_tgt, _, hy_ball⟩
      simpa only [Set.mem_preimage, e₀.right_inv hy_tgt] using hy_ball
    · intro hy
      have hy_tgt : y ∈ e₀.target := hr_sub_tgt hy
      exact ⟨hy_tgt, e₀.map_target hy_tgt,
        by simpa only [Set.mem_preimage, e₀.right_inv hy_tgt] using hy⟩
  have hz_props : ∀ z ∈ e.source,
      starRingEnd ℂ z ∈ e₀.source ∧ g z = (z - (x₀ : ℂ)) ^ m * h z ∧
      0 < (q z).re ∧ ψ (starRingEnd ℂ z) = starRingEnd ℂ (ψ z) := by
    intro z hz
    rw [he_src] at hz
    obtain ⟨w, ⟨⟨⟨⟨hw_src, hw_c⟩, hw_g⟩, hw_q⟩, hw_ψ⟩, hw_e⟩ := hr_sub hz.2
    have hzw : z = w := e₀.injOn hz.1 hw_src hw_e.symm
    subst hzw
    exact ⟨hw_c, hw_g, hw_q, hw_ψ⟩
  have hU_conj : ∀ z ∈ e.source, starRingEnd ℂ z ∈ e.source := by
    intro z hz
    obtain ⟨hzc, _, _, hψc⟩ := hz_props z hz
    rw [he_src] at hz ⊢
    refine ⟨hzc, ?_⟩
    simp only [Set.mem_preimage, he₀_fun, hψc, Metric.mem_ball, dist_zero_right,
      Complex.norm_conj]
    simpa [he₀_fun] using hz.2
  have he_conj : ∀ z ∈ e.source, e (starRingEnd ℂ z) = starRingEnd ℂ (e z) := by
    intro z hz
    exact (hz_props z hz).2.2.2
  refine ⟨e.source, r, e, e.open_source, ?_, hr_pos, hU_conj, rfl, he_tgt, he₀_x0, he_conj, ?_,
    ?_⟩
  · rw [he_src]
    exact ⟨he₀_src, by simp [he₀_x0, hr_pos]⟩
  · intro z hz
    rw [← Complex.conj_eq_iff_im, ← Complex.conj_eq_iff_im, ← he_conj z hz]
    exact ⟨fun heq ↦ e.injOn (hU_conj z hz) hz heq, fun heq ↦ congrArg e heq⟩
  · intro z hz
    obtain ⟨_, hgz, hqre, _⟩ := hz_props z hz
    have hqne : q z ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hqre
      exact lt_irrefl 0 hqre
    rw [hgz]
    change (z - (x₀ : ℂ)) ^ m * h z = (s : ℂ) * (ψ z) ^ m
    simp only [ψ, u, mul_pow]
    rw [hc₀_pow, cpow_nat_exp_log hqne hm]
    have hs_sqℂ : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs_sq
    simp only [q]
    field_simp [haℂ]
    have hsq : (s : ℂ) ^ 2 = 1 := by rw [sq, hs_sqℂ]
    simp [hsq]

/-- Real-symmetric local $m$-th power normal form for a general conjugation-equivariant analytic
function `g : ℂ → ℂ` vanishing at `x₀ : ℝ`. -/
theorem exists_real_local_pow_normalForm {g : ℂ → ℂ} {x₀ : ℝ} (hg : AnalyticAt ℂ g (x₀ : ℂ))
    (hg0 : g (x₀ : ℂ) = 0) (hnc : ¬ EventuallyConst g (𝓝 (x₀ : ℂ)))
    (hconj : ∀ᶠ z in 𝓝 (x₀ : ℂ), g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) :
    ∃ (s : ℝ) (U : Set ℂ) (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      (s = 1 ∨ s = -1) ∧ IsOpen U ∧ (x₀ : ℂ) ∈ U ∧ 0 < r ∧
      (∀ z ∈ U, starRingEnd ℂ z ∈ U) ∧
      e.source = U ∧ e.target = Metric.ball (0 : ℂ) r ∧
      e (x₀ : ℂ) = 0 ∧
      (∀ z ∈ U, e (starRingEnd ℂ z) = starRingEnd ℂ (e z)) ∧
      (∀ z ∈ U, (e z).im = 0 ↔ z.im = 0) ∧
      ∀ z ∈ U, g z = (s : ℂ) * (e z) ^ (analyticOrderNatAt g (x₀ : ℂ)) := by
  set m := analyticOrderNatAt g (x₀ : ℂ)
  have hne_top : analyticOrderAt g (x₀ : ℂ) ≠ ⊤ := fun htop ↦
    hnc (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨0, analyticOrderAt_eq_top.mp htop⟩)
  have hord : analyticOrderAt g (x₀ : ℂ) = m := by
    simp only [m, analyticOrderNatAt]
    exact (ENat.natCast_toNat hne_top).symm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', Nat.cast_zero] at hord
    exact (hg.analyticOrderAt_eq_zero.mp hord) hg0
  obtain ⟨h, hh_ana, hh0, hfact⟩ := hg.analyticOrderAt_eq_natCast.mp hord
  have hfact' : ∀ᶠ z in 𝓝 (x₀ : ℂ), g z = (z - (x₀ : ℂ)) ^ m * h z := by
    simpa only [smul_eq_mul] using hfact
  have hconj_h : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := by
    have hfact_c : ∀ᶠ z in 𝓝 (x₀ : ℂ),
        g (starRingEnd ℂ z) = (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * h (starRingEnd ℂ z) := by
      have htend : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝 (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) := by
        simpa [Complex.conj_ofReal] using
          (Complex.continuous_conj.continuousAt (x := (x₀ : ℂ))).tendsto
      exact htend.eventually hfact'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfact', nhdsWithin_le_nhds hfact_c,
      nhdsWithin_le_nhds hconj] with z hzne hfz hfzc hgc
    have hsub_ne : (starRingEnd ℂ z - (x₀ : ℂ)) ^ m ≠ 0 := by
      refine pow_ne_zero m (sub_ne_zero.mpr fun heq ↦ hzne ?_)
      have := congrArg (starRingEnd ℂ) heq
      simpa [Complex.conj_ofReal] using this
    have hmul : (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * h (starRingEnd ℂ z) =
        (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * starRingEnd ℂ (h z) := by
      calc (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * h (starRingEnd ℂ z)
          = g (starRingEnd ℂ z) := hfzc.symm
        _ = starRingEnd ℂ (g z) := hgc
        _ = starRingEnd ℂ ((z - (x₀ : ℂ)) ^ m * h z) := by rw [hfz]
        _ = (starRingEnd ℂ z - (x₀ : ℂ)) ^ m * starRingEnd ℂ (h z) := by
            simp [Complex.conj_ofReal]
    exact mul_left_cancel₀ hsub_ne hmul
  have hh0_conj : h (x₀ : ℂ) = starRingEnd ℂ (h (x₀ : ℂ)) := by
    have ht1 : Tendsto (fun z : ℂ ↦ h (starRingEnd ℂ z)) (𝓝[≠] (x₀ : ℂ)) (𝓝 (h (x₀ : ℂ))) := by
      have hc : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝 (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) := by
        simpa [Complex.conj_ofReal] using
          (Complex.continuous_conj.continuousAt (x := (x₀ : ℂ))).tendsto
      exact (hh_ana.continuousAt.tendsto.comp hc).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun z : ℂ ↦ starRingEnd ℂ (h z)) (𝓝[≠] (x₀ : ℂ))
        (𝓝 (starRingEnd ℂ (h (x₀ : ℂ)))) :=
      (Complex.continuous_conj.continuousAt.tendsto.comp hh_ana.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht1 (ht2.congr' (hconj_h.mono fun _ h ↦ h.symm))
  have hh0_im : (h (x₀ : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hh0_conj.symm
  have hh0_eq : h (x₀ : ℂ) = ((h (x₀ : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hh0_im])
  have ha_ne : (h (x₀ : ℂ)).re ≠ 0 := by
    intro hre
    exact hh0 (by rw [hh0_eq, hre, Complex.ofReal_zero])
  obtain ⟨U, r, e, hUo, hx₀U, hr, hUc, hsrc, htgt, hex0, hec, heim, hgeq⟩ :=
    exists_real_local_pow_normalForm_of_factor hm_pos ha_ne hh_ana hh0_eq hfact' hconj
  refine ⟨if 0 < (h (x₀ : ℂ)).re then 1 else -1, U, r, e, ?_, hUo, hx₀U, hr, hUc, hsrc, htgt,
    hex0, hec, heim, hgeq⟩
  split_ifs <;> simp

/-- At a real critical point of order `m - 1 ≥ 1` of a real-preserving analytic map `g`, non-real
points with real values lie in `U` (in fact hitting `-s * t` for small `t > 0`,
and hitting `+s * t` as well whenever `m ≥ 3`). -/
theorem exists_nonreal_realVal_of_normalForm {g : ℂ → ℂ} {s r : ℝ} {m : ℕ} {U : Set ℂ}
    {e : OpenPartialHomeomorph ℂ ℂ} (hm : 2 ≤ m)
    (hsrc : e.source = U) (htgt : e.target = Metric.ball (0 : ℂ) r)
    (heim : ∀ z ∈ U, (e z).im = 0 ↔ z.im = 0)
    (hgeq : ∀ z ∈ U, g z = (s : ℂ) * (e z) ^ m) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ < r) :
    ∃ z ∈ U, z.im ≠ 0 ∧ g z = (((-1 : ℝ) ^ k * s * ρ ^ m : ℝ) : ℂ) := by
  let u : ℂ := (ρ : ℂ) * Complex.exp (((k : ℝ) * Real.pi / (m : ℝ) : ℝ) * Complex.I)
  have hu_ball : u ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρr
  have hu_tgt : u ∈ e.target := htgt ▸ hu_ball
  let z : ℂ := e.symm u
  have hzU : z ∈ U := hsrc ▸ e.map_target hu_tgt
  have hez : e z = u := e.right_inv hu_tgt
  have hθ_pos : 0 < (k : ℝ) * Real.pi / (m : ℝ) := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ_lt : (k : ℝ) * Real.pi / (m : ℝ) < Real.pi := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hm']
    have hkm' : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
    nlinarith [Real.pi_pos]
  have hu_im : u.im ≠ 0 := by
    simp only [u, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_ne_zero hρ0.ne' (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hz_im : z.im ≠ 0 := by
    intro h0
    exact hu_im (hez ▸ (heim z hzU).mpr h0)
  have hu_pow : u ^ m = (((-1 : ℝ) ^ k * ρ ^ m : ℝ) : ℂ) := by
    simp only [u, mul_pow, ← Complex.exp_nat_mul]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (m : ℂ) * ((((k : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (k : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      field_simp [hm0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast
    ring
  refine ⟨z, hzU, hz_im, ?_⟩
  rw [hgeq z hzU, hez, hu_pow]
  push_cast
  ring

end LocalNormalForm

end

end Papers.arxiv_1812_08601

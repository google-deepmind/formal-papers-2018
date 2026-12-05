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

public import PaperLib.Analysis.Complex.RationalCritical
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.Topology.Compactification.OnePoint.Map
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.Wronskian
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Rational Maps on $\mathbb{C}P^1$, Degree, Critical Points, and Wronskians

This module formalizes the Riemann sphere setup and Definitions 1–3 (plus their accompanying
remarks) from Sections 1–2 of Innocent Ndikubwayo, "Criterion of reality of zeros in a polynomial
sequence satisfying a three-term recurrence relation" (`arXiv:1812.08601`):

1. **Riemann sphere $\mathbb{C}P^1$, $\mathbb{R}P^1$, and complex conjugation**:
   `CP1 := OnePoint ℂ`, `RP1`, and the homeomorphism `conjCP1` extending `starRingEnd ℂ`.
2. **Rational maps on $\mathbb{C}P^1$ (`ratMap`, `ratMapReal`)**:
   Realized via `TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv` so that non-constant
   coprime pairs `(P, Q)` induce genuine `FiniteHolomorphicMap CP1 CP1` branched covers.
3. **Degree, critical points, and Wronskians (Definitions 1–3)**:
   `ratDegree` (`max P.natDegree Q.natDegree`), equivalence with the generic fiber count on `CP1`,
   `IsCriticalPoint`, `criticalOrder`, `IsCriticalValue`, the Wronskian characterization
   `Polynomial.wronskian P Q`, the interlacing-real-roots remark (via Hermite–Biehler /
   logarithmic derivative), multiple-root Wronskian multiplicity, and total critical multiplicity
   `2 * ratDegree P Q - 2`.

## Main declarations

* `Papers.arxiv_1812_08601.CP1`, `Papers.arxiv_1812_08601.RP1`,
  `Papers.arxiv_1812_08601.conjCP1`
* `Papers.arxiv_1812_08601.ratMap`, `Papers.arxiv_1812_08601.ratMapReal`,
  `Papers.arxiv_1812_08601.ratFiniteMap`
* `Papers.arxiv_1812_08601.ratDegree`, `Papers.arxiv_1812_08601.degree_ratFiniteMap`,
  `Papers.arxiv_1812_08601.ncard_fiber_ratMap_eq_ratDegree`
* `Papers.arxiv_1812_08601.IsCriticalPoint`, `Papers.arxiv_1812_08601.criticalOrder`,
  `Papers.arxiv_1812_08601.IsCriticalValue`,
  `Papers.arxiv_1812_08601.isCriticalPoint_coe_iff_isRoot_wronskian`,
  `Papers.arxiv_1812_08601.sum_criticalOrder_eq`,
  `Papers.arxiv_1812_08601.rootMultiplicity_wronskian_of_rootMultiplicity_ge_two`,
  `Papers.arxiv_1812_08601.wronskian_eval_ne_zero_of_interlacing`,
  `Papers.arxiv_1812_08601.localMultiplicity_ratMero_infty_of_natDegree_lt`,
  `Papers.arxiv_1812_08601.localMultiplicity_ratMero_infty_of_natDegree_gt`,
  `Papers.arxiv_1812_08601.criticalOrder_infty_of_natDegree_ne`
-/

namespace Papers.arxiv_1812_08601

open Complex Filter Function OnePoint Polynomial Set Topology
open scoped BigOperators Manifold

@[expose] public section

section SphereSetup

/-- The complex projective line $\mathbb{C}P^1 = \mathbb{C} \cup \{\infty\}$. -/
abbrev CP1 : Type := OnePoint ℂ

/-- The real projective line $\mathbb{R}P^1 = \mathbb{R} \cup \{\infty\} \subset \mathbb{C}P^1$. -/
def RP1 : Set CP1 :=
  insert ∞ ((↑) '' Set.range ((↑) : ℝ → ℂ))

theorem RP1_def : RP1 = insert ∞ ((↑) '' Set.range ((↑) : ℝ → ℂ)) := rfl

@[simp]
theorem infty_mem_RP1 : (∞ : CP1) ∈ RP1 :=
  Set.mem_insert _ _

theorem coe_real_mem_RP1 (x : ℝ) : ((x : ℂ) : CP1) ∈ RP1 :=
  Set.mem_insert_of_mem _ ⟨(x : ℂ), ⟨x, rfl⟩, rfl⟩

@[simp]
theorem coe_mem_RP1_iff (z : ℂ) : (z : CP1) ∈ RP1 ↔ z.im = 0 := by
  simp only [RP1, Set.mem_insert_iff, OnePoint.coe_ne_infty, Set.mem_image, Set.mem_range,
    OnePoint.coe_eq_coe, exists_exists_eq_and, false_or]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Complex.ofReal_im x,
    fun him ↦ ⟨z.re, Complex.ext rfl (by simp [him])⟩⟩

theorem mem_RP1_iff (p : CP1) : p ∈ RP1 ↔ p = ∞ ∨ ∃ x : ℝ, p = ((x : ℂ) : CP1) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp only [coe_mem_RP1_iff, OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, false_or]
    exact ⟨fun him ↦ ⟨z.re, Complex.ext rfl (by simp [him])⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ Complex.ofReal_im x⟩

/-- Complex conjugation extended to $\mathbb{C}P^1$, fixing $\infty$. -/
noncomputable def conjCP1 : CP1 ≃ₜ CP1 :=
  have hc : IsProperMap (starRingEnd ℂ : ℂ → ℂ) :=
    Complex.conjCLE.toHomeomorph.isClosedEmbedding.isProperMap
  { toFun := OnePoint.map (starRingEnd ℂ)
    invFun := OnePoint.map (starRingEnd ℂ)
    left_inv := TauCeti.onePointMap_involutive star_involutive
    right_inv := TauCeti.onePointMap_involutive star_involutive
    continuous_toFun := TauCeti.continuous_onePointMap_of_isProperMap hc
    continuous_invFun := TauCeti.continuous_onePointMap_of_isProperMap hc }

@[simp]
theorem conjCP1_infty : conjCP1 ∞ = ∞ := rfl

@[simp]
theorem conjCP1_coe (z : ℂ) : conjCP1 (z : CP1) = ((starRingEnd ℂ z : ℂ) : CP1) := rfl

@[simp]
theorem conjCP1_conjCP1 (p : CP1) : conjCP1 (conjCP1 p) = p :=
  conjCP1.left_inv p

theorem mem_RP1_iff_conjCP1_eq (p : CP1) : p ∈ RP1 ↔ conjCP1 p = p := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z => simp [Complex.conj_eq_iff_im]

theorem isJordanCurve_RP1 : TauCeti.IsJordanCurve RP1 := by
  have hproper : IsProperMap ((↑) : ℝ → ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.isProperMap
  simpa [RP1] using TauCeti.isJordanCurve_insert_infty_range_of_isProperMap
    hproper Complex.ofReal_injective

theorem isClosed_RP1 : IsClosed RP1 :=
  isJordanCurve_RP1.isClosed

end SphereSetup

section RationalMapDefinition

open TauCeti.RiemannSurface

/-- The meromorphic function `P / Q` on `CP1` (`OnePoint ℂ`). -/
noncomputable def ratMero (P Q : ℂ[X]) : MeromorphicFunction CP1 :=
  Polynomial.aeval MeromorphicFunction.coordinate P /
    Polynomial.aeval MeromorphicFunction.coordinate Q

/-- The rational map `P / Q : CP1 → CP1` (`∞` everywhere if `Q = 0`). -/
noncomputable def ratMap (P Q : ℂ[X]) : CP1 → CP1 :=
  if Q = 0 then fun _ ↦ ∞ else ⇑(ratMero P Q)

/-- Rational map on `CP1` associated to real polynomials `P, Q : ℝ[X]`. -/
noncomputable def ratMapReal (P Q : ℝ[X]) : CP1 → CP1 :=
  ratMap (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))

theorem ratMap_eq_ratMero (P : ℂ[X]) {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ratMap P Q = ⇑(ratMero P Q) := by
  simp only [ratMap, hQ, ↓reduceIte]

theorem ratMapReal_def (P Q : ℝ[X]) :
    ratMapReal P Q = ratMap (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) :=
  rfl

private theorem aeval_coordinate_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    Polynomial.aeval MeromorphicFunction.coordinate Q ≠ 0 := by
  intro h
  apply hQ
  refine Polynomial.funext fun z ↦ ?_
  have h1 := congrArg (fun g : MeromorphicFunction CP1 ↦ g (z : CP1)) h
  rw [MeromorphicFunction.aeval_coordinate_apply_coe, MeromorphicFunction.coe_zero,
    OnePoint.coe_eq_coe] at h1
  simp [h1]

@[simp]
theorem ratMero_inv (P Q : ℂ[X]) : (ratMero P Q)⁻¹ = ratMero Q P := by
  simp [ratMero, inv_div]

/-- At any finite point `z : ℂ` with `Q(z) ≠ 0`, `ratMap P Q z = ↑(P(z) / Q(z))`. -/
theorem ratMap_coe_of_eval_ne_zero (P Q : ℂ[X]) {z : ℂ} (hz : Q.eval z ≠ 0) :
    ratMap P Q (z : CP1) = ((P.eval z / Q.eval z : ℂ) : CP1) := by
  have hQ0 : Q ≠ 0 := fun h ↦ hz (by simp [h])
  rw [ratMap_eq_ratMero P hQ0, ratMero, div_eq_mul_inv,
    MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.aeval_coordinate_apply_coe P z)
      (MeromorphicFunction.inv_apply_of_eq_coe
        (MeromorphicFunction.aeval_coordinate_apply_coe Q z) hz),
    div_eq_mul_inv]

private theorem eq_infty_of_inv_eq_zero {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {x : CP1}
    (hinv0 : (ratMero P Q)⁻¹ x = ((0 : ℂ) : CP1)) : ratMero P Q x = ∞ := by
  rcases eq_or_ne (ratMero P Q x) ∞ with hx | hx
  · exact hx
  · exfalso
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hx
    have hP_mero : Polynomial.aeval MeromorphicFunction.coordinate P ≠ 0 :=
      aeval_coordinate_ne_zero hP
    have hQ_mero : Polynomial.aeval MeromorphicFunction.coordinate Q ≠ 0 :=
      aeval_coordinate_ne_zero hQ
    have hne : ratMero P Q ≠ 0 := div_ne_zero hP_mero hQ_mero
    have h1 : (ratMero P Q * (ratMero P Q)⁻¹) x = ((1 : ℂ) : CP1) := by
      rw [mul_inv_cancel₀ hne]
      simp only [MeromorphicFunction.coe_one]
    rw [MeromorphicFunction.mul_apply_of_eq_coe hc.symm hinv0, mul_zero,
      OnePoint.coe_eq_coe] at h1
    exact zero_ne_one h1

/-- At a pole `z : ℂ` where `Q(z) = 0` and `IsCoprime P Q`, `ratMap P Q z = ∞`. -/
theorem ratMap_coe_of_isCoprime_of_eval_eq_zero {P Q : ℂ[X]} (hcop : IsCoprime P Q)
    {z : ℂ} (hz : Q.eval z = 0) : ratMap P Q (z : CP1) = ∞ := by
  by_cases hQ0 : Q = 0
  · simp [ratMap, hQ0]
  have hPz : P.eval z ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    intro hP
    have h1 := congrArg (Polynomial.eval z) hab
    simp only [eval_add, eval_mul, hP, hz, mul_zero, add_zero, eval_one] at h1
    exact zero_ne_one h1
  have hP0 : P ≠ 0 := fun h ↦ hPz (by simp [h])
  rw [ratMap_eq_ratMero P hQ0]
  refine eq_infty_of_inv_eq_zero hP0 hQ0 ?_
  rw [ratMero_inv, ← ratMap_eq_ratMero Q hP0, ratMap_coe_of_eval_ne_zero Q P hPz, hz, zero_div]

/-- Near `∞`, `w ↦ ratMero P Q (invChart.symm w)` agrees with `(reflect d P / reflect d Q)` at
all punctured points where `w ≠ 0` and `(reflect d Q).eval w ≠ 0`. -/
private theorem ratMero_invChart_symm_eq (P : ℂ[X]) {Q : ℂ[X]} (hQ : Q ≠ 0) {w : ℂ}
    (hw : w ≠ 0) (hQw : (Polynomial.reflect (max P.natDegree Q.natDegree) Q).eval w ≠ 0) :
    ratMero P Q (invChart.symm w) =
      (((Polynomial.reflect (max P.natDegree Q.natDegree) P).eval w /
        (Polynomial.reflect (max P.natDegree Q.natDegree) Q).eval w : ℂ) : CP1) := by
  set d := max P.natDegree Q.natDegree
  have hP_ref := Polynomial.eval₂_inv_reflect_mul_pow P (RingHom.id ℂ) (inv_ne_zero hw)
    (le_max_left P.natDegree Q.natDegree)
  have hQ_ref := Polynomial.eval₂_inv_reflect_mul_pow Q (RingHom.id ℂ) (inv_ne_zero hw)
    (le_max_right P.natDegree Q.natDegree)
  change (Polynomial.reflect d P).eval w⁻¹⁻¹ * (w⁻¹) ^ d = P.eval w⁻¹ at hP_ref
  change (Polynomial.reflect d Q).eval w⁻¹⁻¹ * (w⁻¹) ^ d = Q.eval w⁻¹ at hQ_ref
  rw [inv_inv] at hP_ref hQ_ref
  have hQz : Q.eval w⁻¹ ≠ 0 := by
    intro h0
    rw [h0] at hQ_ref
    rcases mul_eq_zero.mp hQ_ref with hQ0' | hpow0
    · exact hQw hQ0'
    · exact pow_ne_zero d (inv_ne_zero hw) hpow0
  rw [OnePoint.invChart_symm_of_ne_zero hw, ← ratMap_eq_ratMero P hQ,
    ratMap_coe_of_eval_ne_zero P Q hQz]
  congr 1
  rw [← hP_ref, ← hQ_ref]
  have hpow : (w⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hw)
  field_simp [hpow]

/-- Value of `ratMap P Q` at `∞` when `P.natDegree ≤ Q.natDegree` and `Q ≠ 0`. -/
theorem ratMap_infty_of_natDegree_le {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hdeg : P.natDegree ≤ Q.natDegree) :
    ratMap P Q ∞ = if P.natDegree = Q.natDegree then
      ((P.leadingCoeff / Q.leadingCoeff : ℂ) : CP1) else ((0 : ℂ) : CP1) := by
  set d := max P.natDegree Q.natDegree
  have hd : d = Q.natDegree := max_eq_right hdeg
  have hQ0_eval : (Polynomial.reflect d Q).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero, hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hcont_num : ContinuousAt (fun w : ℂ ↦
      (((Polynomial.reflect d P).eval w / (Polynomial.reflect d Q).eval w : ℂ) : CP1)) 0 := by
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    exact (Polynomial.continuousAt _).div (Polynomial.continuousAt _) hQ0_eval
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      (((Polynomial.reflect d P).eval w / (Polynomial.reflect d Q).eval w : ℂ) : CP1) =
        ratMero P Q (invChart.symm w) := by
    have hopen : IsOpen {w : ℂ | (Polynomial.reflect d Q).eval w ≠ 0} :=
      (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hQ0_eval)]
      with w hw hQw
    exact (ratMero_invChart_symm_eq P hQ hw hQw).symm
  have htend1 : Tendsto (fun w : ℂ ↦ ratMero P Q (invChart.symm w)) (𝓝[≠] 0)
      (𝓝 (ratMero P Q ∞)) := by
    have hsymm : Tendsto (invChart.symm : ℂ → CP1) (𝓝 0) (𝓝 ∞) := by
      simpa only [OnePoint.invChart_symm_zero] using
        (OnePoint.invChart.continuousAt_symm (by simp : (0 : ℂ) ∈ OnePoint.invChart.target)).tendsto
    exact ((ratMero P Q).continuous.continuousAt.tendsto.comp hsymm).mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun w : ℂ ↦ ratMero P Q (invChart.symm w)) (𝓝[≠] 0)
      (𝓝 ((((Polynomial.reflect d P).eval 0 /
        (Polynomial.reflect d Q).eval 0 : ℂ) : CP1))) :=
    (hcont_num.tendsto.mono_left nhdsWithin_le_nhds).congr' hev
  have heq : ratMero P Q ∞ =
      (((Polynomial.reflect d P).eval 0 / (Polynomial.reflect d Q).eval 0 : ℂ) : CP1) :=
    tendsto_nhds_unique htend1 htend2
  rw [ratMap_eq_ratMero P hQ, heq, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.coeff_reflect,
    Polynomial.revAt_zero, hd]
  split_ifs with h
  · simp only [h, Polynomial.leadingCoeff]
  · have hlt : P.natDegree < Q.natDegree := lt_of_le_of_ne hdeg h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_div]

/-- Value of `ratMap P Q` at `∞` when `Q.natDegree < P.natDegree` and `Q ≠ 0`. -/
theorem ratMap_infty_of_natDegree_lt {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree < P.natDegree) : ratMap P Q ∞ = ∞ := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hQP := ratMap_infty_of_natDegree_le hP0 hdeg.le
  rw [ite_eq_right hdeg.ne] at hQP
  rw [ratMap_eq_ratMero P hQ]
  refine eq_infty_of_inv_eq_zero hP0 hQ ?_
  rwa [ratMero_inv, ← ratMap_eq_ratMero Q hP0]

private theorem dense_compl_finite_CP1 {F : Set CP1} (hF : F.Finite) : Dense Fᶜ := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hcoe_open : IsOpen (((↑) : ℂ → CP1) ⁻¹' U) := hUo.preimage OnePoint.continuous_coe
  have hcoe_ne : (((↑) : ℂ → CP1) ⁻¹' U).Nonempty := by
    obtain ⟨p, hp⟩ := hUne
    induction p using OnePoint.rec with
    | infty =>
      have hne : U ≠ {∞} := by
        intro heq
        rw [heq] at hUo
        have hinf : (∞ : CP1) ∈ ({∞} : Set CP1) := rfl
        have hco : ∀ᶠ z : ℂ in cocompact ℂ, (z : CP1) ∈ ({∞} : Set CP1) := by
          rw [← coclosedCompact_eq_cocompact]
          exact OnePoint.tendsto_coe_infty.eventually (hUo.mem_nhds hinf)
        obtain ⟨z, hz⟩ := hco.exists
        exact OnePoint.coe_ne_infty z hz
      obtain ⟨q, hqU, hqne⟩ : ∃ q ∈ U, q ≠ ∞ := by
        by_contra! hall
        apply hne
        ext x
        exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ hp⟩
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hqne
      exact ⟨z, hqU⟩
    | coe z => exact ⟨z, hp⟩
  obtain ⟨z₀, hz₀⟩ := hcoe_ne
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hcoe_open z₀ hz₀
  let seq : ℕ → ℂ := fun n ↦ z₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have hre : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := by
      simpa [seq, ← Complex.ofReal_div] using congrArg Complex.re hmn
    have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hm0 hn0] at hre
    have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := (mul_left_cancel₀ hr0.ne' hre).symm
    exact Nat.cast_injective (add_right_cancel heq)
  have hpre_fin : (((↑) : ℂ → CP1) ⁻¹' F).Finite :=
    hF.preimage OnePoint.coe_injective.injOn
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (hpre_fin.toFinset.preimage seq hseq_inj.injOn)
  refine ⟨(seq n : CP1), hrU ?_, fun hmem ↦ hn ?_⟩
  · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact div_lt_self hr0 (by linarith)
  · rw [Finset.mem_preimage, Set.Finite.mem_toFinset]
    exact hmem

/-- Complex conjugation equivariance of `ratMapReal` on `CP1`. -/
theorem ratMapReal_conjCP1 (P Q : ℝ[X]) (p : CP1) :
    ratMapReal P Q (conjCP1 p) = conjCP1 (ratMapReal P Q p) := by
  classical
  by_cases hQ0 : Q = 0
  · simp [ratMapReal, ratMap, hQ0]
  have hQℂ0 : Q.map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero hQ0
  rw [ratMapReal_def, ratMap_eq_ratMero _ hQℂ0]
  let F : Set CP1 := insert ∞
    (((Q.map (algebraMap ℝ ℂ)).roots.toFinset.image ((↑) : ℂ → CP1) : Finset CP1) : Set CP1)
  have hfin : F.Finite := Set.Finite.insert ∞ (Finset.finite_toSet _)
  have heq : ⇑(ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))) ∘ conjCP1 =
      conjCP1 ∘ ⇑(ratMero (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))) := by
    refine Continuous.ext_on (dense_compl_finite_CP1 hfin)
      ((ratMero _ _).continuous.comp conjCP1.continuous)
      (conjCP1.continuous.comp (ratMero _ _).continuous) ?_
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact (hx (Set.mem_insert ∞ _)).elim
    | coe z =>
      have hQz : (Q.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
        intro h0
        exact hx (Set.mem_insert_of_mem ∞ (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hQℂ0).mpr h0)))))
      have hconj (R : ℝ[X]) (w : ℂ) :
          (R.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) =
            starRingEnd ℂ ((R.map (algebraMap ℝ ℂ)).eval w) := by
        rw [Polynomial.eval_map, Polynomial.eval_map]
        have hhom := Polynomial.hom_eval₂ R (algebraMap ℝ ℂ) (starRingEnd ℂ) w
        have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
          ext x
          exact Complex.conj_ofReal x
        rw [hcomp] at hhom
        exact hhom.symm
      have hQconj : (Q.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) ≠ 0 := by
        rw [hconj, _root_.map_ne_zero]
        exact hQz
      simp only [Function.comp_apply, conjCP1_coe]
      rw [← ratMap_eq_ratMero _ hQℂ0, ratMap_coe_of_eval_ne_zero _ _ hQconj,
        ratMap_coe_of_eval_ne_zero _ _ hQz, conjCP1_coe, OnePoint.coe_eq_coe, map_div₀]
      congr 1 <;> exact hconj _ z
  exact congrFun heq p

theorem ratMapReal_mem_RP1_of_mem_RP1 (P Q : ℝ[X]) {p : CP1} (hp : p ∈ RP1) :
    ratMapReal P Q p ∈ RP1 := by
  rw [mem_RP1_iff_conjCP1_eq] at hp ⊢
  rw [← ratMapReal_conjCP1, hp]

end RationalMapDefinition

section DegreeAndCriticalPoints

open TauCeti.RiemannSurface

/-- Algebraic degree `max(deg P, deg Q)` of a rational map `P / Q`. -/
def ratDegree (P Q : ℂ[X]) : ℕ :=
  max P.natDegree Q.natDegree

theorem ratDegree_def (P Q : ℂ[X]) : ratDegree P Q = max P.natDegree Q.natDegree :=
  rfl

private theorem sub_C_mul_ne_zero {P Q : ℂ[X]} (hnc : ∀ c : ℂ, P ≠ C c * Q) {z : ℂ}
    (hz : Q.eval z ≠ 0) : P * C (Q.eval z) - C (P.eval z) * Q ≠ 0 := by
  intro h0
  apply hnc (P.eval z / Q.eval z)
  have hmul := congrArg (· * C (Q.eval z)⁻¹) h0
  simp only [sub_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, mul_one,
    zero_mul, sub_eq_zero] at hmul
  conv_lhs => rw [hmul]
  rw [div_eq_mul_inv, map_mul]
  ring

private theorem rootMultiplicity_neg {K : Type*} [CommRing K] [IsDomain K]
    (p : K[X]) (a : K) : (-p).rootMultiplicity a = p.rootMultiplicity a := by
  rw [neg_eq_neg_one_mul, ← C_1, ← C_neg]
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) hp),
      Polynomial.rootMultiplicity_C, zero_add]

private theorem exists_sq_mul_of_isRoot_of_derivative {K : Type*} [CommRing K]
    {R : K[X]} {x : K} (hx : R.eval x = 0) (hx' : (Polynomial.derivative R).eval x = 0) :
    ∃ Q₀ : K[X], R = (X - C x) ^ 2 * Q₀ := by
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hx
  have hderiv : Polynomial.derivative R = Q₁ + (X - C x) * Polynomial.derivative Q₁ := by
    rw [hQ₁, derivative_mul, derivative_X_sub_C, one_mul, add_comm]
  have hQ₁x : Q₁.eval x = 0 := by
    have h1 := congrArg (Polynomial.eval x) hderiv
    simp only [hx', eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero] at h1
    exact h1.symm
  obtain ⟨Q₀, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁x
  exact ⟨Q₀, by rw [hQ₁]; ring⟩

/-- Local multiplicity at a finite point `z` where `Q(z) ≠ 0`. -/
theorem localMultiplicity_ratMero_coe_of_eval_ne_zero {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P ≠ C c * Q) {z : ℂ} (hz : Q.eval z ≠ 0) :
    localMultiplicity (ratMero P Q) (z : CP1) =
      (P * C (Q.eval z) - C (P.eval z) * Q).rootMultiplicity z := by
  have hfz : ratMero P Q (z : CP1) = ((P.eval z / Q.eval z : ℂ) : CP1) := by
    rw [← ratMap_eq_ratMero P hQ]
    exact ratMap_coe_of_eval_ne_zero P Q hz
  have hchart := localMultiplicity_eq_analyticOrderNatAt (f := ratMero P Q) (x := (z : CP1))
    (e := OnePoint.affineChart) (e' := OnePoint.affineChart)
    (IsManifold.subset_maximalAtlas (Or.inl rfl))
    (IsManifold.subset_maximalAtlas (Or.inl rfl))
    (by simp) (by simp [hfz])
    (Filter.Eventually.of_forall fun y ↦ (ratMero P Q).mdifferentiable y)
  rw [hchart]
  simp only [OnePoint.affineChart_coe, hfz]
  let R : ℂ[X] := P * C (Q.eval z) - C (P.eval z) * Q
  have hR0 : R ≠ 0 := sub_C_mul_ne_zero hnc hz
  have hopen : IsOpen {w : ℂ | Q.eval w ≠ 0} :=
    (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
  have hev : (fun w : ℂ ↦
      (OnePoint.affineChart (ratMero P Q (OnePoint.affineChart.symm w)) - P.eval z / Q.eval z) *
        (Q.eval w * Q.eval z)) =ᶠ[𝓝 z] fun w : ℂ ↦ R.eval w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [OnePoint.affineChart_symm_apply, ← ratMap_eq_ratMero P hQ,
      ratMap_coe_of_eval_ne_zero P Q hw, OnePoint.affineChart_coe]
    simp only [R, eval_sub, eval_mul, eval_C]
    field_simp [hw, hz]
  have hana_q : AnalyticAt ℂ (fun w : ℂ ↦
      OnePoint.affineChart (ratMero P Q (OnePoint.affineChart.symm w)) -
        P.eval z / Q.eval z) z := by
    have hmd : ∀ᶠ y in 𝓝 (OnePoint.affineChart.symm z),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ ratMero P Q) y := by
      rw [OnePoint.affineChart_symm_apply]
      have hne_inf : ∀ᶠ y in 𝓝 (z : CP1), ratMero P Q y ≠ ∞ :=
        (ratMero P Q).continuous.continuousAt.eventually_ne (by simp [hfz])
      filter_upwards [hne_inf] with y hy
      exact (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := OnePoint.affineChart) (Or.inl rfl)
        (by simpa using hy)).comp y ((ratMero P Q).mdifferentiable y)
    have hcomp : ∀ᶠ w in 𝓝 z,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ ratMero P Q)
          (OnePoint.affineChart.symm w) :=
      (OnePoint.affineChart.continuousAt_symm (by simp)).tendsto.eventually hmd
    have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ
        (fun u : ℂ ↦ OnePoint.affineChart (ratMero P Q (OnePoint.affineChart.symm u))) w := by
      filter_upwards [hcomp] with w hw
      have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart.symm w :=
        mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e := OnePoint.affineChart) (Or.inl rfl) (by simp)
      exact mdifferentiableAt_iff_differentiableAt.mp (hw.comp w hsymm)
    exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff).sub analyticAt_const
  have hana_den : AnalyticAt ℂ (fun w : ℂ ↦ Q.eval w * Q.eval z) z :=
    ((AnalyticOnNhd.eval_polynomial Q) z (Set.mem_univ _)).mul analyticAt_const
  have hord := (analyticOrderAt_mul hana_q hana_den).symm.trans (analyticOrderAt_congr hev)
  have hden0 : analyticOrderAt (fun w : ℂ ↦ Q.eval w * Q.eval z) z = 0 :=
    hana_den.analyticOrderAt_eq_zero.mpr (mul_ne_zero hz hz)
  rw [hden0, add_zero, Polynomial.analyticOrderAt_eval hR0 z] at hord
  change analyticOrderNatAt (fun w : ℂ ↦
    OnePoint.affineChart (ratMero P Q (OnePoint.affineChart.symm w)) - P.eval z / Q.eval z) z =
    R.rootMultiplicity z
  rw [analyticOrderNatAt, hord, ENat.toNat_natCast]

/-- Local multiplicity at a pole `z` where `Q(z) = 0` and `IsCoprime P Q`. -/
theorem localMultiplicity_ratMero_coe_of_eval_eq_zero {P Q : ℂ[X]} (hcop : IsCoprime P Q)
    (hQ : Q ≠ 0) {z : ℂ} (hz : Q.eval z = 0) :
    localMultiplicity (ratMero P Q) (z : CP1) = Q.rootMultiplicity z := by
  have hPz : P.eval z ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    intro hP
    have h1 := congrArg (Polynomial.eval z) hab
    simp only [eval_add, eval_mul, hP, hz, mul_zero, add_zero, eval_one] at h1
    exact zero_ne_one h1
  have hfz : ratMero P Q (z : CP1) = ∞ := by
    rw [← ratMap_eq_ratMero P hQ]
    exact ratMap_coe_of_isCoprime_of_eval_eq_zero hcop hz
  have hchart := localMultiplicity_eq_analyticOrderNatAt (f := ratMero P Q) (x := (z : CP1))
    (e := OnePoint.affineChart) (e' := OnePoint.invChart)
    (IsManifold.subset_maximalAtlas (Or.inl rfl))
    (IsManifold.subset_maximalAtlas (Or.inr rfl))
    (by simp) (by simp [hfz])
    (Filter.Eventually.of_forall fun y ↦ (ratMero P Q).mdifferentiable y)
  rw [hchart]
  simp only [OnePoint.affineChart_coe, hfz, OnePoint.invChart_infty, sub_zero]
  have hopenP : IsOpen {w : ℂ | P.eval w ≠ 0} :=
    (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
  have hev : (fun w : ℂ ↦
      OnePoint.invChart (ratMero P Q (OnePoint.affineChart.symm w)) * P.eval w) =ᶠ[𝓝 z]
        fun w : ℂ ↦ Q.eval w := by
    filter_upwards [hopenP.mem_nhds hPz] with w hwP
    rw [OnePoint.affineChart_symm_apply, ← ratMap_eq_ratMero P hQ]
    by_cases hwQ : Q.eval w = 0
    · rw [ratMap_coe_of_isCoprime_of_eval_eq_zero hcop hwQ, OnePoint.invChart_infty, zero_mul, hwQ]
    · rw [ratMap_coe_of_eval_ne_zero P Q hwQ, OnePoint.invChart_coe, inv_div]
      field_simp [hwP]
  have hana_q : AnalyticAt ℂ (fun w : ℂ ↦
      OnePoint.invChart (ratMero P Q (OnePoint.affineChart.symm w))) z := by
    have hmd : ∀ᶠ y in 𝓝 (OnePoint.affineChart.symm z),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart ∘ ratMero P Q) y := by
      rw [OnePoint.affineChart_symm_apply]
      have hne0 : ∀ᶠ y in 𝓝 (z : CP1), ratMero P Q y ≠ ((0 : ℂ) : CP1) :=
        (ratMero P Q).continuous.continuousAt.eventually_ne (by simp [hfz])
      filter_upwards [hne0] with y hy
      exact (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := OnePoint.invChart) (Or.inr rfl)
        (by simpa using hy)).comp y ((ratMero P Q).mdifferentiable y)
    have hcomp : ∀ᶠ w in 𝓝 z,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart ∘ ratMero P Q)
          (OnePoint.affineChart.symm w) :=
      (OnePoint.affineChart.continuousAt_symm (by simp)).tendsto.eventually hmd
    have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ
        (fun u : ℂ ↦ OnePoint.invChart (ratMero P Q (OnePoint.affineChart.symm u))) w := by
      filter_upwards [hcomp] with w hw
      have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart.symm w :=
        mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e := OnePoint.affineChart) (Or.inl rfl) (by simp)
      exact mdifferentiableAt_iff_differentiableAt.mp (hw.comp w hsymm)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff
  have hana_P : AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) z :=
    (AnalyticOnNhd.eval_polynomial P) z (Set.mem_univ _)
  have hord := (analyticOrderAt_mul hana_q hana_P).symm.trans (analyticOrderAt_congr hev)
  have hP0 : analyticOrderAt (fun w : ℂ ↦ P.eval w) z = 0 :=
    hana_P.analyticOrderAt_eq_zero.mpr hPz
  rw [hP0, add_zero, Polynomial.analyticOrderAt_eval hQ z] at hord
  change analyticOrderNatAt (fun w : ℂ ↦
    OnePoint.invChart (ratMero P Q (OnePoint.affineChart.symm w))) z = Q.rootMultiplicity z
  rw [analyticOrderNatAt, hord, ENat.toNat_natCast]

/-- When `IsCoprime P Q`, `Q ≠ 0`, and `P / Q` is non-constant, `ratMero P Q` takes two
distinct values and defines a `FiniteHolomorphicMap CP1 CP1`. -/
noncomputable def ratFiniteMap (P Q : ℂ[X]) (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P ≠ C c * Q) : FiniteHolomorphicMap CP1 CP1 :=
  FiniteHolomorphicMap.ofMDifferentiable (ratMero P Q).mdifferentiable <| by
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, Q.eval z₀ ≠ 0 := by
      by_contra! hall
      exact hQ (Polynomial.funext fun z ↦ by simp [hall z])
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ,
        (P * C (Q.eval z₀) - C (P.eval z₀) * Q).eval z₁ ≠ 0 := by
      by_contra! hall
      exact sub_C_mul_ne_zero hnc hz₀ (Polynomial.funext fun z ↦ by simp [hall z])
    refine ⟨(z₀ : CP1), (z₁ : CP1), fun heq ↦ ?_⟩
    rw [← ratMap_eq_ratMero P hQ, ratMap_coe_of_eval_ne_zero P Q hz₀] at heq
    by_cases hz₁Q : Q.eval z₁ = 0
    · rw [ratMap_coe_of_isCoprime_of_eval_eq_zero hcop hz₁Q] at heq
      exact OnePoint.coe_ne_infty _ heq
    · rw [ratMap_coe_of_eval_ne_zero P Q hz₁Q, OnePoint.coe_eq_coe] at heq
      apply hz₁
      simp only [eval_sub, eval_mul, eval_C]
      have hcross : P.eval z₁ / Q.eval z₁ = P.eval z₀ / Q.eval z₀ := heq.symm
      field_simp [hz₁Q, hz₀] at hcross
      linear_combination hcross

@[simp]
theorem coe_ratFiniteMap (P Q : ℂ[X]) (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P ≠ C c * Q) :
    ⇑(ratFiniteMap P Q hcop hQ hnc) = ratMap P Q := by
  rw [ratMap_eq_ratMero P hQ]
  exact FiniteHolomorphicMap.coe_ofMDifferentiable _ _

/-- Algebraic and analytic degrees agree for a coprime non-constant rational function `P / Q`. -/
theorem degree_ratFiniteMap (P Q : ℂ[X]) (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P ≠ C c * Q) :
    TauCeti.RiemannSurface.degree (ratFiniteMap P Q hcop hQ hnc) = ratDegree P Q := by
  classical
  let F := ratFiniteMap P Q hcop hQ hnc
  have hfin_bv : (((↑) : ℂ → CP1) ⁻¹' F.branchValues).Finite :=
    F.finite_branchValues.preimage OnePoint.coe_injective.injOn
  let S : Finset ℂ :=
    insert 0 (insert (P.leadingCoeff / Q.leadingCoeff) hfin_bv.toFinset)
  obtain ⟨w, hwS⟩ := Infinite.exists_notMem_finset S
  have hw0 : w ≠ 0 := fun h ↦ hwS (by simp [S, h])
  have hw_lead : w ≠ P.leadingCoeff / Q.leadingCoeff := fun h ↦ hwS (by simp [S, h])
  have hw_bv : (w : CP1) ∉ F.branchValues := fun h ↦
    hwS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin_bv.mem_toFinset.mpr h)))
  have hcard : (F.finite_fiber (w : CP1)).toFinset.card = TauCeti.RiemannSurface.degree F :=
    (F.card_fiber_eq_degree_iff (w : CP1)).mpr hw_bv
  have hinf_not : (∞ : CP1) ∉ F ⁻¹' {(w : CP1)} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, coe_ratFiniteMap]
    rcases le_or_gt P.natDegree Q.natDegree with hdeg | hdeg
    · rw [ratMap_infty_of_natDegree_le hQ hdeg]
      split_ifs with heq
      · simpa [OnePoint.coe_eq_coe] using hw_lead.symm
      · simpa [OnePoint.coe_eq_coe] using hw0.symm
    · rw [ratMap_infty_of_natDegree_lt hQ hdeg]
      exact OnePoint.infty_ne_coe w
  let R : ℂ[X] := P - C w * Q
  have hR_deg : R.natDegree = ratDegree P Q := by
    rw [ratDegree_def]
    rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
    · have hCQ : (C w * Q).natDegree = Q.natDegree := Polynomial.natDegree_C_mul hw0
      rw [max_eq_right hlt.le, Polynomial.natDegree_sub_eq_right_of_natDegree_lt (hCQ ▸ hlt), hCQ]
    · rw [heq, max_self]
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le heq.le (Polynomial.natDegree_C_mul_le w Q))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hPcoeff : P.coeff Q.natDegree = P.leadingCoeff := by
          rw [← heq, Polynomial.leadingCoeff]
        rw [hPcoeff, ← Polynomial.leadingCoeff]
        intro h0
        apply hw_lead
        have hQl : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
        field_simp [hQl]
        exact (sub_eq_zero.mp h0).symm
    · have hCQ_le : (C w * Q).natDegree ≤ Q.natDegree := Polynomial.natDegree_C_mul_le w Q
      rw [max_eq_left hgt.le,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt hCQ_le hgt)]
  have hR0 : R ≠ 0 := fun h0 ↦ hnc w (sub_eq_zero.mp h0)
  have hfiber_eq : (F.finite_fiber (w : CP1)).toFinset =
      R.roots.toFinset.image ((↑) : ℂ → CP1) := by
    ext x
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_image]
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h ↦ (hinf_not h).elim, ?_⟩
      rintro ⟨z, _, hz⟩
      exact (OnePoint.coe_ne_infty z hz).elim
    | coe z =>
      rw [coe_ratFiniteMap]
      simp only [OnePoint.coe_eq_coe, exists_eq_right, Multiset.mem_toFinset,
        Polynomial.mem_roots hR0, Polynomial.IsRoot.def, R, eval_sub, eval_mul, eval_C]
      constructor
      · intro hz
        by_cases hQz : Q.eval z = 0
        · rw [ratMap_coe_of_isCoprime_of_eval_eq_zero hcop hQz] at hz
          exact (OnePoint.infty_ne_coe w hz).elim
        · rw [ratMap_coe_of_eval_ne_zero P Q hQz, OnePoint.coe_eq_coe] at hz
          rw [← hz]
          field_simp [hQz]
          ring
      · intro hsub
        have hQz : Q.eval z ≠ 0 := by
          intro hQz0
          rw [hQz0, mul_zero, sub_zero] at hsub
          obtain ⟨a, b, hab⟩ := hcop
          have h1 := congrArg (Polynomial.eval z) hab
          simp only [eval_add, eval_mul, hsub, hQz0, mul_zero, add_zero, eval_one] at h1
          exact zero_ne_one h1
        rw [ratMap_coe_of_eval_ne_zero P Q hQz, OnePoint.coe_eq_coe]
        field_simp [hQz]
        linear_combination hsub
  rw [← hcard, hfiber_eq, Finset.card_image_of_injective _ OnePoint.coe_injective]
  have hnodup : R.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra! hmult2
    have hRz : R.IsRoot z := (Polynomial.rootMultiplicity_pos hR0).mp (by omega)
    have hQz : Q.eval z ≠ 0 := by
      intro hQz0
      simp only [R, IsRoot.def, eval_sub, eval_mul, eval_C, hQz0, mul_zero, sub_zero] at hRz
      obtain ⟨a, b, hab⟩ := hcop
      have h1 := congrArg (Polynomial.eval z) hab
      simp only [eval_add, eval_mul, hRz, hQz0, mul_zero, add_zero, eval_one] at h1
      exact zero_ne_one h1
    have hfz : F (z : CP1) = (w : CP1) := by
      rw [coe_ratFiniteMap, ratMap_coe_of_eval_ne_zero P Q hQz, OnePoint.coe_eq_coe]
      simp only [R, IsRoot.def, eval_sub, eval_mul, eval_C] at hRz
      field_simp [hQz]
      linear_combination hRz
    have hloc1 : localMultiplicity F (z : CP1) = 1 :=
      (F.notMem_branchValues_iff (w : CP1)).mp hw_bv (z : CP1) hfz
    have hloc_eq : localMultiplicity (ratMero P Q) (z : CP1) =
        (P * C (Q.eval z) - C (P.eval z) * Q).rootMultiplicity z :=
      localMultiplicity_ratMero_coe_of_eval_ne_zero hQ hnc hQz
    have hR_eq : P * C (Q.eval z) - C (P.eval z) * Q = R * C (Q.eval z) := by
      simp only [R, IsRoot.def, eval_sub, eval_mul, eval_C] at hRz
      have hPz_eq : P.eval z = w * Q.eval z := sub_eq_zero.mp hRz
      rw [hPz_eq, map_mul]
      ring
    rw [hR_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hR0 (Polynomial.C_ne_zero.mpr hQz)),
      Polynomial.rootMultiplicity_C, add_zero] at hloc_eq
    have hF_loc : localMultiplicity F (z : CP1) = localMultiplicity (ratMero P Q) (z : CP1) :=
      localMultiplicity_congr (Filter.Eventually.of_forall fun y ↦ by
        rw [coe_ratFiniteMap, ratMap_eq_ratMero P hQ])
    omega
  rw [Multiset.toFinset_card_of_nodup hnodup, ← (IsAlgClosed.splits R).natDegree_eq_card_roots,
    hR_deg]

/-- Generic fiber cardinality of `ratMap P Q` equals `ratDegree P Q`. -/
theorem ncard_fiber_ratMap_eq_ratDegree (P Q : ℂ[X]) (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P ≠ C c * Q) {w : CP1}
    (hw : w ∉ (ratFiniteMap P Q hcop hQ hnc).branchValues) :
    (ratMap P Q ⁻¹' {w}).ncard = ratDegree P Q := by
  let F := ratFiniteMap P Q hcop hQ hnc
  have hpre : ratMap P Q ⁻¹' {w} = F ⁻¹' {w} := by
    ext x
    simp [F]
  rw [hpre, Set.ncard_eq_toFinset_card _ (F.finite_fiber w),
    (F.card_fiber_eq_degree_iff w).mpr hw, degree_ratFiniteMap]

/-- Critical point of `P / Q` on `CP1`: a point where `P / Q` is not locally injective,
i.e., has local multiplicity `> 1`. -/
def IsCriticalPoint (P Q : ℂ[X]) (x : CP1) : Prop :=
  Q ≠ 0 ∧ 1 < localMultiplicity (ratMero P Q) x

/-- Critical order (ramification index minus one) of `P / Q` at `x ∈ CP1`. -/
noncomputable def criticalOrder (P Q : ℂ[X]) (x : CP1) : ℕ :=
  localMultiplicity (ratMero P Q) x - 1

/-- Critical value of `P / Q` in `CP1`. -/
def IsCriticalValue (P Q : ℂ[X]) (y : CP1) : Prop :=
  ∃ x : CP1, IsCriticalPoint P Q x ∧ ratMap P Q x = y

theorem isCriticalPoint_iff_one_lt_localMultiplicity (P : ℂ[X]) {Q : ℂ[X]} (hQ : Q ≠ 0)
    (x : CP1) :
    IsCriticalPoint P Q x ↔ 1 < localMultiplicity (ratMero P Q) x :=
  and_iff_right hQ

theorem isCriticalPoint_iff_criticalOrder_pos (P : ℂ[X]) {Q : ℂ[X]} (hQ : Q ≠ 0) (x : CP1) :
    IsCriticalPoint P Q x ↔ 0 < criticalOrder P Q x := by
  simp only [IsCriticalPoint, criticalOrder, and_iff_right hQ]
  omega

/-- For coprime non-constant `P, Q`, the finite critical points `z : ℂ` are precisely the roots
of the Wronskian `Polynomial.wronskian P Q`, and `criticalOrder P Q z` equals
`(Polynomial.wronskian P Q).rootMultiplicity z`. -/
theorem criticalOrder_coe_eq_rootMultiplicity_wronskian (P Q : ℂ[X]) (hcop : IsCoprime P Q)
    (hQ : Q ≠ 0) (hnc : ∀ c : ℂ, P ≠ C c * Q) (z : ℂ) :
    criticalOrder P Q (z : CP1) = (Polynomial.wronskian P Q).rootMultiplicity z := by
  rw [criticalOrder]
  by_cases hQz : Q.eval z = 0
  · rw [localMultiplicity_ratMero_coe_of_eval_eq_zero hcop hQ hQz,
      ← Complex.RationalCritical.rootMultiplicity_wronskian_of_isCoprime hcop hQ
        (Polynomial.IsRoot.def.mpr hQz)]
    have hneg : Polynomial.wronskian P Q = - Polynomial.wronskian Q P := by
      rw [Polynomial.wronskian, Polynomial.wronskian]
      ring
    rw [hneg, rootMultiplicity_neg]
  · rw [localMultiplicity_ratMero_coe_of_eval_ne_zero hQ hnc hQz]
    let R : ℂ[X] := P * C (Q.eval z) - C (P.eval z) * Q
    have hR0 : R ≠ 0 := sub_C_mul_ne_zero hnc hQz
    have hRz : R.IsRoot z := by
      simp [R, Polynomial.IsRoot.def, mul_comm]
    have hm_pos : 0 < R.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hR0).mpr hRz
    have hW_eq : C (Q.eval z) * Polynomial.wronskian P Q =
        Polynomial.derivative Q * R - Polynomial.derivative R * Q := by
      rw [Polynomial.wronskian]
      simp only [R, derivative_sub, derivative_mul, derivative_C, mul_zero, add_zero, zero_mul]
      ring
    obtain ⟨S, hR_fact, hSz⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR0 z
    set m := R.rootMultiplicity z
    have hpow : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
    have hR' : Polynomial.derivative R =
        (X - C z) ^ (m - 1) * (C (m : ℂ) * S + (X - C z) * Polynomial.derivative S) := by
      conv_lhs => rw [hR_fact]
      rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, hpow]
      ring
    let T : ℂ[X] :=
      Polynomial.derivative Q * (X - C z) * S -
        (C (m : ℂ) * S + (X - C z) * Polynomial.derivative S) * Q
    have hCW : C (Q.eval z) * Polynomial.wronskian P Q = (X - C z) ^ (m - 1) * T := by
      rw [hW_eq, hR', hR_fact, hpow]
      simp only [T]
      ring
    have hTz : T.eval z ≠ 0 := by
      simp only [T, eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, mul_zero, zero_mul,
        add_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')
        fun h0 ↦ hSz (Polynomial.dvd_iff_isRoot.mpr h0)) hQz
    have hCW0 : C (Q.eval z) * Polynomial.wronskian P Q ≠ 0 := by
      rw [hCW]
      exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z))
        fun h0 ↦ hTz (by simp [h0])
    have hmult_CW : (C (Q.eval z) * Polynomial.wronskian P Q).rootMultiplicity z = m - 1 := by
      rw [hCW, Polynomial.rootMultiplicity_mul (by
        rw [← hCW]
        exact hCW0), Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero hTz, add_zero]
    rw [Polynomial.rootMultiplicity_mul hCW0, Polynomial.rootMultiplicity_C, zero_add] at hmult_CW
    exact hmult_CW.symm

theorem isCriticalPoint_coe_iff_isRoot_wronskian (P Q : ℂ[X]) (hcop : IsCoprime P Q)
    (hQ : Q ≠ 0) (hnc : ∀ c : ℂ, P ≠ C c * Q) (z : ℂ) :
    IsCriticalPoint P Q (z : CP1) ↔ (Polynomial.wronskian P Q).IsRoot z := by
  have hW0 : Polynomial.wronskian P Q ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos Q.natDegree with hQdeg | hQdeg
    · have hQ_eq := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
      have hQ'0 : Polynomial.derivative Q = 0 := by
        rw [hQ_eq, derivative_C]
      rw [Polynomial.wronskian, hQ'0, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
      have hP'0 : Polynomial.derivative P = 0 := h0.resolve_right hQ
      have hPdeg := Polynomial.derivative_eq_zero.mp hP'0
      have hP_eq := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
      have hQc0 : Q.coeff 0 ≠ 0 := fun hc ↦ hQ (by rw [hQ_eq, hc, map_zero])
      exact hnc (P.coeff 0 / Q.coeff 0) (by
        conv_lhs => rw [hP_eq]
        rw [hQ_eq, ← map_mul]
        congr 1
        field_simp [hQc0]
        simp)
    · have hdegQ : 0 < Q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hQdeg
      obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root Q hdegQ.ne'
      have hneg : Polynomial.wronskian Q P = - Polynomial.wronskian P Q := by
        rw [Polynomial.wronskian, Polynomial.wronskian]
        ring
      exact Complex.RationalCritical.wronskian_ne_zero_of_isCoprime_of_isRoot
        hcop hQ hζ (by rw [hneg, h0, neg_zero])
  rw [isCriticalPoint_iff_criticalOrder_pos P hQ,
    criticalOrder_coe_eq_rootMultiplicity_wronskian P Q hcop hQ hnc z,
    Polynomial.rootMultiplicity_pos hW0]

/-- Total number of critical points in `CP1` counted with multiplicity is
`2 * ratDegree P Q - 2`. -/
theorem sum_criticalOrder_eq (P Q : ℂ[X]) (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hnc : ∀ c : ℂ, P ≠ C c * Q) :
    (∑ᶠ x : CP1, (criticalOrder P Q x : ℤ)) = 2 * (ratDegree P Q : ℤ) - 2 := by
  classical
  let F := ratFiniteMap P Q hcop hQ hnc
  have hrh := FiniteHolomorphicMap.ramificationDegree_eq_two_mul_degree_sub_two F
  rw [degree_ratFiniteMap, TauCeti.RiemannSurface.ramificationDegree_def] at hrh
  have hfin : {x : CP1 | localMultiplicity F x - 1 ≠ 0}.Finite :=
    F.finite_setOf_one_lt_localMultiplicity.subset fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      omega
  have hsupp₁ : Function.support (fun x : CP1 ↦ localMultiplicity F x - 1) ⊆ hfin.toFinset := by
    intro x hx
    exact hfin.mem_toFinset.mpr hx
  have hsupp₂ : Function.support (fun x : CP1 ↦ (criticalOrder P Q x : ℤ)) ⊆ hfin.toFinset := by
    intro x hx
    rw [Function.mem_support, ne_eq, Int.natCast_eq_zero, criticalOrder] at hx
    refine hfin.mem_toFinset.mpr ?_
    have hloc : localMultiplicity F x = localMultiplicity (ratMero P Q) x :=
      localMultiplicity_congr (Filter.Eventually.of_forall fun y ↦ by
        rw [coe_ratFiniteMap, ratMap_eq_ratMero P hQ])
    simp only [Set.mem_ofPred_eq, hloc]
    exact hx
  rw [finsum_eq_sum_of_support_subset _ hsupp₁, Nat.cast_sum] at hrh
  rw [finsum_eq_sum_of_support_subset _ hsupp₂, ← hrh]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [criticalOrder]
  congr 2
  exact localMultiplicity_congr (Filter.Eventually.of_forall fun y ↦ by
    rw [coe_ratFiniteMap, ratMap_eq_ratMero P hQ])

/-- If `α` is a zero of `P` of multiplicity `m ≥ 2` and `P, Q` are coprime, then `α` is a zero of
`W(P, Q)` of multiplicity `m - 1`. -/
theorem rootMultiplicity_wronskian_of_rootMultiplicity_ge_two {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {P Q : K[X]} (hcop : IsCoprime P Q) (hP : P ≠ 0) {α : K}
    (hα : P.IsRoot α) :
    (Polynomial.wronskian P Q).rootMultiplicity α = P.rootMultiplicity α - 1 :=
  Complex.RationalCritical.rootMultiplicity_wronskian_of_isCoprime hcop.symm hP hα

/-- Interlacing real roots criterion: if real polynomials `P` and `Q` have simple strictly
interlacing real roots `a₀ < b₀ < a₁ < ... < a_{n-1} < b_{n-1}`, then `W(P, Q)` has no real
roots. -/
theorem wronskian_eval_ne_zero_of_interlacing {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (hab : ∀ i : Fin n, a i < b i)
    (hba : ∀ i j : Fin n, i.1 + 1 = j.1 → b i < a j)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (P Q : ℝ[X])
    (hP : P = C c₁ * ∏ i : Fin n, (X - C (a i)))
    (hQ : Q = C c₂ * ∏ i : Fin n, (X - C (b i))) (x : ℝ) :
    (Polynomial.wronskian P Q).eval x ≠ 0 := by
  classical
  have ha_step : ∀ k : ℕ, ∀ i j : Fin n, j.1 = i.1 + k → a i ≤ a j := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      have : j = i := Fin.ext hij
      rw [this]
    | succ k ih =>
      intro i j hij
      let prev : Fin n := ⟨i.1 + k, by omega⟩
      have h1 : i.1 + k + 1 = i.1 + (k + 1) := by omega
      exact (ih i prev rfl).trans
        ((hab prev).trans (hba prev j (by simp only [prev, hij, h1]))).le
  have ha_mono : StrictMono a := by
    intro i j hij
    let j0 : Fin n := ⟨i.1 + 1, by omega⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j0.1 ≤ j.1 by simp [j0]; omega)
    exact lt_of_lt_of_le ((hab i).trans (hba i j0 rfl))
      (ha_step d j0 j (by simp only [j0] at hd ⊢; omega))
  have hb_step : ∀ k : ℕ, ∀ i j : Fin n, j.1 = i.1 + k → b i ≤ b j := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      have : j = i := Fin.ext hij
      rw [this]
    | succ k ih =>
      intro i j hij
      let prev : Fin n := ⟨i.1 + k, by omega⟩
      have h1 : i.1 + k + 1 = i.1 + (k + 1) := by omega
      exact (ih i prev rfl).trans
        ((hba prev j (by simp only [prev, hij, h1])).trans (hab j)).le
  have hb_mono : StrictMono b := by
    intro i j hij
    let j0 : Fin n := ⟨i.1 + 1, by omega⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j0.1 ≤ j.1 by simp [j0]; omega)
    exact lt_of_lt_of_le ((hba i j0 rfl).trans (hab j0))
      (hb_step d j0 j (by simp only [j0] at hd ⊢; omega))
  have hPa_ne : ∀ i j : Fin n, b i ≠ a j := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · let j0 : Fin n := ⟨i.1 + 1, by omega⟩
      have h1 : b i < a j0 := hba i j0 rfl
      have h2 : a j0 ≤ a j := ha_mono.monotone (Fin.mk_le_mk.mpr h)
      linarith
    · have : i = j := Fin.ext h
      subst this
      linarith [hab i]
    · have h1 : a j < a i := ha_mono h
      have h2 : a i < b i := hab i
      linarith
  have hQ_ne : ∀ i : Fin n, Q.eval (b i) = 0 := by
    intro i
    rw [hQ, eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have hQ'_ne : ∀ i : Fin n, (Polynomial.derivative Q).eval (b i) ≠ 0 := by
    intro i
    rw [hQ, derivative_C_mul, Polynomial.derivative_prod_finset, eval_mul, eval_C]
    have heval_sum :
        (∑ j ∈ Finset.univ,
          (∏ k ∈ Finset.univ.erase j, (X - C (b k))) * Polynomial.derivative (X - C (b j))).eval
          (b i) =
        ∑ j ∈ Finset.univ,
          ((∏ k ∈ Finset.univ.erase j, (X - C (b k))) *
            Polynomial.derivative (X - C (b j))).eval (b i) := by
      exact map_sum (Polynomial.evalRingHom (b i))
        (fun j ↦ (∏ k ∈ Finset.univ.erase j, (X - C (b k))) *
          Polynomial.derivative (X - C (b j))) Finset.univ
    rw [heval_sum]
    have hsingle : (∑ j ∈ Finset.univ,
        ((∏ k ∈ Finset.univ.erase j, (X - C (b k))) *
          Polynomial.derivative (X - C (b j))).eval (b i)) =
          ∏ k ∈ Finset.univ.erase i, (b i - b k) := by
      rw [Finset.sum_eq_single i]
      · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod,
          eval_sub, eval_X, eval_C]
      · intro j _ hji
        rw [eval_mul, eval_prod]
        refine mul_eq_zero_of_left
          (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)) _
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsingle]
    refine mul_ne_zero hc₂ (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    exact sub_ne_zero.mpr (hb_mono.injective.ne (Finset.mem_erase.mp hk).1.symm)
  have hP_b_ne : ∀ i : Fin n, P.eval (b i) ≠ 0 := by
    intro i
    rw [hP, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hc₁ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hPa_ne i j)
  by_cases hxQ : Q.eval x = 0
  · rw [hQ, eval_mul, eval_C, eval_prod, mul_eq_zero] at hxQ
    rcases hxQ.resolve_left hc₂ |> fun h ↦ Finset.prod_eq_zero_iff.mp h with ⟨i, _, hi⟩
    have hxi : x = b i := sub_eq_zero.mp (by simpa using hi)
    subst hxi
    rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul, hQ_ne i, mul_zero, sub_zero]
    exact mul_ne_zero (hP_b_ne i) (hQ'_ne i)
  · intro hW
    let c : ℝ := P.eval x / Q.eval x
    let R : ℝ[X] := P - C c * Q
    have hRx : R.eval x = 0 := by
      simp only [R, eval_sub, eval_mul, eval_C, c]
      field_simp [hxQ]
      ring
    have hR'x : (Polynomial.derivative R).eval x = 0 := by
      simp only [R, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, c]
      rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul] at hW
      field_simp [hxQ]
      linear_combination -hW
    have hP_deg : P.natDegree = n := by
      rw [hP, Polynomial.natDegree_C_mul hc₁,
        Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_fin]
    have hQ_deg : Q.natDegree = n := by
      rw [hQ, Polynomial.natDegree_C_mul hc₂,
        Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_fin]
    have hR_deg : R.natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hP_deg.le ((Polynomial.natDegree_C_mul_le c Q).trans hQ_deg.le))
    have hR0 : R ≠ 0 := by
      intro h0
      have hRb : R.eval (b ⟨0, hn⟩) = 0 := by simp [h0]
      simp only [R, eval_sub, eval_mul, hQ_ne ⟨0, hn⟩, mul_zero, sub_zero] at hRb
      exact hP_b_ne ⟨0, hn⟩ hRb
    obtain ⟨Q₀, hR_fact⟩ := exists_sq_mul_of_isRoot_of_derivative hRx hR'x
    have hQ₀0 : Q₀ ≠ 0 := fun h0 ↦ hR0 (by rw [hR_fact, h0, mul_zero])
    have hQ₀_deg : Q₀.natDegree + 2 = R.natDegree := by
      have hmon : ((X - C x) ^ 2).Monic := (Polynomial.monic_X_sub_C x).pow 2
      rw [hR_fact, hmon.natDegree_mul' hQ₀0, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C]
      omega
    have hQ₀_le : Q₀.natDegree + 2 ≤ n := hQ₀_deg ▸ hR_deg
    -- Compute the sign of `R(b i) = P(b i)`: `(-1)^(n - 1 - i) * c₁⁻¹ * R(b i) > 0`.
    have hR_sign : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - i.1) * (c₁⁻¹ * R.eval (b i)) := by
      intro i
      have hRb : R.eval (b i) = P.eval (b i) := by
        simp only [R, eval_sub, eval_mul, hQ_ne i, mul_zero, sub_zero]
      rw [hRb, hP, eval_mul, eval_C, eval_prod]
      have hcancel :
          (-1 : ℝ) ^ (n - 1 - i.1) *
            (c₁⁻¹ * (c₁ * ∏ j : Fin n, (X - C (a j)).eval (b i))) =
          (-1 : ℝ) ^ (n - 1 - i.1) * ∏ j : Fin n, (b i - a j) := by
        rw [← mul_assoc c₁⁻¹ c₁, inv_mul_cancel₀ hc₁, one_mul]
        simp only [eval_sub, eval_X, eval_C]
      rw [hcancel]
      have hsplit : (∏ j : Fin n, (b i - a j)) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), (b i - a j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (b i - a j)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.1 ≤ i.1)]
        congr 1
        refine Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl
      rw [hsplit]
      have hpos1 : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), (b i - a j) := by
        refine Finset.prod_pos fun j hj ↦ ?_
        have hji := (Finset.mem_filter.mp hj).2
        exact sub_pos.mpr (lt_of_le_of_lt (ha_mono.monotone hji) (hab i))
      have hneg2 : (-1 : ℝ) ^ (n - 1 - i.1) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (b i - a j)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (a j - b i) := by
        have hcard : (Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1)).card = n - 1 - i.1 := by
          have hbij : Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1) =
              (Finset.Ioo i.1 n).attach.map
                ⟨fun m ↦ ⟨m.1, (Finset.mem_Ioo.mp m.2).2⟩, fun m₁ m₂ h ↦ by
                  ext
                  exact Fin.mk.inj h⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
            exact ⟨fun hij ↦ ⟨j.1, ⟨hij, j.2⟩, rfl⟩, fun ⟨m, ⟨hm1, hm2⟩, hm⟩ ↦ hm ▸ hm1⟩
          rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
          omega
        rw [← hcard, ← Finset.prod_neg]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring
      have hpos2 : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (a j - b i) := by
        refine Finset.prod_pos fun j hj ↦ ?_
        have hij := (Finset.mem_filter.mp hj).2
        let j0 : Fin n := ⟨i.1 + 1, by omega⟩
        have h1 : b i < a j0 := hba i j0 rfl
        have h2 : a j0 ≤ a j := ha_mono.monotone (Fin.mk_le_mk.mpr hij)
        exact sub_pos.mpr (lt_of_lt_of_le h1 h2)
      calc (-1 : ℝ) ^ (n - 1 - i.1) *
            ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), (b i - a j)) *
             (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (b i - a j)))
          = (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), (b i - a j)) *
            ((-1 : ℝ) ^ (n - 1 - i.1) *
             (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (b i - a j))) := by ring
        _ = (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), (b i - a j)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), (a j - b i)) := by rw [hneg2]
        _ > 0 := mul_pos hpos1 hpos2
    have hQ₀_sign : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - i.1) * (c₁⁻¹ * Q₀.eval (b i)) := by
      intro i
      have hbi_ne : b i - x ≠ 0 := by
        intro h0
        have hbx : b i = x := sub_eq_zero.mp h0
        have hRb : R.eval (b i) = 0 := hbx ▸ hRx
        have hpos := hR_sign i
        rw [hRb, mul_zero, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hsq : 0 < (b i - x) ^ 2 := sq_pos_of_ne_zero hbi_ne
      have hfactor : R.eval (b i) = (b i - x) ^ 2 * Q₀.eval (b i) := by
        conv_lhs => rw [hR_fact]
        simp [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hpos := hR_sign i
      rw [hfactor] at hpos
      have hrel : (-1 : ℝ) ^ (n - 1 - i.1) * (c₁⁻¹ * ((b i - x) ^ 2 * Q₀.eval (b i))) =
          (b i - x) ^ 2 * ((-1 : ℝ) ^ (n - 1 - i.1) * (c₁⁻¹ * Q₀.eval (b i))) := by ring
      rw [hrel] at hpos
      exact pos_of_mul_pos_right hpos hsq.le
    -- For each `k < n - 1`, IVT gives a root of `Q₀` in `Ioo (b k) (b (k + 1))`.
    have hex_root : ∀ k : Fin (n - 1),
        ∃ r ∈ Set.Ioo (b ⟨k.1, by omega⟩) (b ⟨k.1 + 1, by omega⟩), Q₀.IsRoot r := by
      intro k
      let i0 : Fin n := ⟨k.1, by omega⟩
      let i1 : Fin n := ⟨k.1 + 1, by omega⟩
      have hi_lt : b i0 < b i1 := hb_mono (Fin.mk_lt_mk.mpr (by omega))
      have hs0 := hQ₀_sign i0
      have hs1 := hQ₀_sign i1
      have hpow_rel : (-1 : ℝ) ^ (n - 1 - i0.1) = - ((-1 : ℝ) ^ (n - 1 - i1.1)) := by
        have hexp : n - 1 - i0.1 = (n - 1 - i1.1) + 1 := by simp [i0, i1]; omega
        rw [hexp, pow_succ]
        ring
      rw [hpow_rel] at hs0
      set s : ℝ := (-1 : ℝ) ^ (n - 1 - i1.1) * c₁⁻¹
      have h0_neg : s * Q₀.eval (b i0) < 0 := by
        have : s * Q₀.eval (b i0) =
            - ((- (-1 : ℝ) ^ (n - 1 - i1.1)) * (c₁⁻¹ * Q₀.eval (b i0))) := by
          simp only [s]
          ring
        linarith
      have h1_pos : 0 < s * Q₀.eval (b i1) := by
        have : s * Q₀.eval (b i1) = (-1 : ℝ) ^ (n - 1 - i1.1) * (c₁⁻¹ * Q₀.eval (b i1)) := by
          simp only [s]
          ring
        linarith
      have hcont : ContinuousOn (fun t : ℝ ↦ s * Q₀.eval t) (Set.Icc (b i0) (b i1)) :=
        (continuous_const.mul Q₀.continuous).continuousOn
      have hmem : (0 : ℝ) ∈ Set.Ioo (s * Q₀.eval (b i0)) (s * Q₀.eval (b i1)) := ⟨h0_neg, h1_pos⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hi_lt.le hcont hmem
      have hs_ne : s ≠ 0 := by
        simp only [s]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hc₁)
      exact ⟨r, hr_mem, (mul_eq_zero.mp hr_eq).resolve_left hs_ne⟩
    choose r hr_int hr_root using hex_root
    have hr_inj : Function.Injective r := by
      intro k₁ k₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 : r k₁ < b ⟨k₁.1 + 1, by omega⟩ := (hr_int k₁).2
        have h2 : b ⟨k₁.1 + 1, by omega⟩ ≤ b ⟨k₂.1, by omega⟩ :=
          hb_mono.monotone (Fin.mk_le_mk.mpr hlt)
        have h3 : b ⟨k₂.1, by omega⟩ < r k₂ := (hr_int k₂).1
        linarith
      · have h1 : r k₂ < b ⟨k₂.1 + 1, by omega⟩ := (hr_int k₂).2
        have h2 : b ⟨k₂.1 + 1, by omega⟩ ≤ b ⟨k₁.1, by omega⟩ :=
          hb_mono.monotone (Fin.mk_le_mk.mpr hlt)
        have h3 : b ⟨k₁.1, by omega⟩ < r k₁ := (hr_int k₁).1
        linarith
    have hcard_le : n - 1 ≤ Q₀.roots.card := by
      have hsub : (Finset.univ.image r) ⊆ Q₀.roots.toFinset := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀0).mpr (hr_root k))
      have hcard_img : (Finset.univ.image r).card = n - 1 := by
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
      exact hcard_img ▸ (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hdeg_ge : n - 1 ≤ Q₀.natDegree := hcard_le.trans (Polynomial.card_roots' Q₀)
    omega

private theorem rootMultiplicity_zero_reflect {P : ℂ[X]} {d : ℕ} (hP : P ≠ 0)
    (hd : P.natDegree ≤ d) :
    (Polynomial.reflect d P).rootMultiplicity 0 = d - P.natDegree := by
  have hcoeff_ne : (Polynomial.reflect d P).coeff (d - P.natDegree) ≠ 0 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le d P.natDegree),
      Nat.sub_sub_self hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have href0 : Polynomial.reflect d P ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  apply le_antisymm
  · by_contra! hgt
    have hdvd : (X - C (0 : ℂ)) ^ (d - P.natDegree + 1) ∣ Polynomial.reflect d P :=
      (Polynomial.le_rootMultiplicity_iff href0).mp hgt
    rw [map_zero, sub_zero, Polynomial.X_pow_dvd_iff] at hdvd
    exact hcoeff_ne (hdvd (d - P.natDegree) (Nat.lt_succ_self _))
  · rw [Polynomial.le_rootMultiplicity_iff href0, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Local multiplicity at `∞` when `P.natDegree < Q.natDegree` and `P, Q ≠ 0`. -/
theorem localMultiplicity_ratMero_infty_of_natDegree_lt {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree < Q.natDegree) :
    localMultiplicity (ratMero P Q) ∞ = Q.natDegree - P.natDegree := by
  set d := Q.natDegree
  have hmax : max P.natDegree Q.natDegree = d := max_eq_right hdeg.le
  have hfinf : ratMero P Q ∞ = ((0 : ℂ) : CP1) := by
    have h := ratMap_infty_of_natDegree_le hQ hdeg.le
    rw [ratMap_eq_ratMero P hQ, ite_eq_right hdeg.ne] at h
    exact h
  have hchart := localMultiplicity_eq_analyticOrderNatAt (f := ratMero P Q) (x := (∞ : CP1))
    (e := OnePoint.invChart) (e' := OnePoint.affineChart)
    (IsManifold.subset_maximalAtlas (Or.inr rfl))
    (IsManifold.subset_maximalAtlas (Or.inl rfl))
    (by simp) (by simp [hfinf])
    (Filter.Eventually.of_forall fun y ↦ (ratMero P Q).mdifferentiable y)
  rw [hchart]
  simp only [OnePoint.invChart_infty, hfinf, OnePoint.affineChart_coe, sub_zero]
  have hQ0_eval : (Polynomial.reflect d Q).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hP0_eval : (Polynomial.reflect d P).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  have hopen : IsOpen {w : ℂ | (Polynomial.reflect d Q).eval w ≠ 0} :=
    (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
  have hev : (fun w : ℂ ↦
      OnePoint.affineChart (ratMero P Q (OnePoint.invChart.symm w)) *
        (Polynomial.reflect d Q).eval w) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (Polynomial.reflect d P).eval w := by
    filter_upwards [hopen.mem_nhds hQ0_eval] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      rw [OnePoint.invChart_symm_zero, hfinf, OnePoint.affineChart_coe, zero_mul, hP0_eval]
    · have hw' : (Polynomial.reflect (max P.natDegree Q.natDegree) Q).eval w ≠ 0 := by
        rwa [hmax]
      rw [ratMero_invChart_symm_eq P hQ hw0 hw', OnePoint.affineChart_coe, hmax]
      field_simp [hw]
  have hana_q : AnalyticAt ℂ (fun w : ℂ ↦
      OnePoint.affineChart (ratMero P Q (OnePoint.invChart.symm w))) 0 := by
    have hmd : ∀ᶠ y in 𝓝 (OnePoint.invChart.symm (0 : ℂ)),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ ratMero P Q) y := by
      rw [OnePoint.invChart_symm_zero]
      have hne_inf : ∀ᶠ y in 𝓝 (∞ : CP1), ratMero P Q y ≠ ∞ :=
        (ratMero P Q).continuous.continuousAt.eventually_ne (by simp [hfinf])
      filter_upwards [hne_inf] with y hy
      exact (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := OnePoint.affineChart) (Or.inl rfl)
        (by simpa using hy)).comp y ((ratMero P Q).mdifferentiable y)
    have hcomp : ∀ᶠ w in 𝓝 (0 : ℂ),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ ratMero P Q)
          (OnePoint.invChart.symm w) :=
      (OnePoint.invChart.continuousAt_symm (by simp)).tendsto.eventually hmd
    have hdiff : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ
        (fun u : ℂ ↦ OnePoint.affineChart (ratMero P Q (OnePoint.invChart.symm u))) w := by
      filter_upwards [hcomp] with w hw
      have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart.symm w :=
        mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e := OnePoint.invChart) (Or.inr rfl) (by simp)
      exact mdifferentiableAt_iff_differentiableAt.mp (hw.comp w hsymm)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff
  have hana_den : AnalyticAt ℂ (fun w : ℂ ↦ (Polynomial.reflect d Q).eval w) 0 :=
    (AnalyticOnNhd.eval_polynomial (Polynomial.reflect d Q)) 0 (Set.mem_univ _)
  have hrefP0 : Polynomial.reflect d P ≠ 0 := by
    intro h0
    have hc : (Polynomial.reflect d P).coeff (d - P.natDegree) = 0 := by simp [h0]
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le d P.natDegree),
      Nat.sub_sub_self hdeg.le] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hP hc
  have hord := (analyticOrderAt_mul hana_q hana_den).symm.trans (analyticOrderAt_congr hev)
  have hden0 : analyticOrderAt (fun w : ℂ ↦ (Polynomial.reflect d Q).eval w) 0 = 0 :=
    hana_den.analyticOrderAt_eq_zero.mpr hQ0_eval
  rw [hden0, add_zero, Polynomial.analyticOrderAt_eval hrefP0 0] at hord
  change analyticOrderNatAt (fun w : ℂ ↦
    OnePoint.affineChart (ratMero P Q (OnePoint.invChart.symm w))) 0 = Q.natDegree - P.natDegree
  rw [analyticOrderNatAt, hord, ENat.toNat_natCast, rootMultiplicity_zero_reflect hP hdeg.le]

/-- Local multiplicity at `∞` when `Q.natDegree < P.natDegree` and `P, Q ≠ 0`. -/
theorem localMultiplicity_ratMero_infty_of_natDegree_gt {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : Q.natDegree < P.natDegree) :
    localMultiplicity (ratMero P Q) ∞ = P.natDegree - Q.natDegree := by
  set d := P.natDegree
  have hmax : max P.natDegree Q.natDegree = d := max_eq_left hdeg.le
  have hfinf : ratMero P Q ∞ = ∞ := by
    have h := ratMap_infty_of_natDegree_lt hQ hdeg
    rwa [ratMap_eq_ratMero P hQ] at h
  have hchart := localMultiplicity_eq_analyticOrderNatAt (f := ratMero P Q) (x := (∞ : CP1))
    (e := OnePoint.invChart) (e' := OnePoint.invChart)
    (IsManifold.subset_maximalAtlas (Or.inr rfl))
    (IsManifold.subset_maximalAtlas (Or.inr rfl))
    (by simp) (by simp [hfinf])
    (Filter.Eventually.of_forall fun y ↦ (ratMero P Q).mdifferentiable y)
  rw [hchart]
  simp only [OnePoint.invChart_infty, hfinf, sub_zero]
  have hP0_eval : (Polynomial.reflect d P).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hQ0_eval : (Polynomial.reflect d Q).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  have hopenP : IsOpen {w : ℂ | (Polynomial.reflect d P).eval w ≠ 0} :=
    (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
  have hev : (fun w : ℂ ↦
      OnePoint.invChart (ratMero P Q (OnePoint.invChart.symm w)) *
        (Polynomial.reflect d P).eval w) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (Polynomial.reflect d Q).eval w := by
    filter_upwards [hopenP.mem_nhds hP0_eval] with w hwP
    by_cases hw0 : w = 0
    · subst hw0
      rw [OnePoint.invChart_symm_zero, hfinf, OnePoint.invChart_infty, zero_mul, hQ0_eval]
    · by_cases hwQ : (Polynomial.reflect d Q).eval w = 0
      · have hQz : Q.eval w⁻¹ = 0 := by
          have hQref := Polynomial.eval₂_inv_reflect_mul_pow Q (RingHom.id ℂ) (inv_ne_zero hw0)
            hdeg.le
          change (Polynomial.reflect d Q).eval w⁻¹⁻¹ * (w⁻¹) ^ d = Q.eval w⁻¹ at hQref
          rw [inv_inv, hwQ, zero_mul] at hQref
          exact hQref.symm
        have hPz : P.eval w⁻¹ ≠ 0 := by
          have hPref := Polynomial.eval₂_inv_reflect_mul_pow P (RingHom.id ℂ) (inv_ne_zero hw0)
            le_rfl
          change (Polynomial.reflect d P).eval w⁻¹⁻¹ * (w⁻¹) ^ d = P.eval w⁻¹ at hPref
          rw [inv_inv] at hPref
          rw [← hPref]
          exact mul_ne_zero hwP (pow_ne_zero d (inv_ne_zero hw0))
        have hval : ratMero P Q (OnePoint.invChart.symm w) = ∞ := by
          rw [OnePoint.invChart_symm_of_ne_zero hw0]
          refine eq_infty_of_inv_eq_zero hP hQ ?_
          rw [ratMero_inv, ← ratMap_eq_ratMero Q hP, ratMap_coe_of_eval_ne_zero Q P hPz, hQz,
            zero_div]
        rw [hval, OnePoint.invChart_infty, zero_mul, hwQ]
      · have hwQ' : (Polynomial.reflect (max P.natDegree Q.natDegree) Q).eval w ≠ 0 := by
          rwa [hmax]
        rw [ratMero_invChart_symm_eq P hQ hw0 hwQ', OnePoint.invChart_coe, hmax, inv_div]
        field_simp [hwP]
  have hana_q : AnalyticAt ℂ (fun w : ℂ ↦
      OnePoint.invChart (ratMero P Q (OnePoint.invChart.symm w))) 0 := by
    have hmd : ∀ᶠ y in 𝓝 (OnePoint.invChart.symm (0 : ℂ)),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart ∘ ratMero P Q) y := by
      rw [OnePoint.invChart_symm_zero]
      have hne0 : ∀ᶠ y in 𝓝 (∞ : CP1), ratMero P Q y ≠ ((0 : ℂ) : CP1) :=
        (ratMero P Q).continuous.continuousAt.eventually_ne (by simp [hfinf])
      filter_upwards [hne0] with y hy
      exact (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := OnePoint.invChart) (Or.inr rfl)
        (by simpa using hy)).comp y ((ratMero P Q).mdifferentiable y)
    have hcomp : ∀ᶠ w in 𝓝 (0 : ℂ),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart ∘ ratMero P Q)
          (OnePoint.invChart.symm w) :=
      (OnePoint.invChart.continuousAt_symm (by simp)).tendsto.eventually hmd
    have hdiff : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ
        (fun u : ℂ ↦ OnePoint.invChart (ratMero P Q (OnePoint.invChart.symm u))) w := by
      filter_upwards [hcomp] with w hw
      have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart.symm w :=
        mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e := OnePoint.invChart) (Or.inr rfl) (by simp)
      exact mdifferentiableAt_iff_differentiableAt.mp (hw.comp w hsymm)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff
  have hana_den : AnalyticAt ℂ (fun w : ℂ ↦ (Polynomial.reflect d P).eval w) 0 :=
    (AnalyticOnNhd.eval_polynomial (Polynomial.reflect d P)) 0 (Set.mem_univ _)
  have hrefQ0 : Polynomial.reflect d Q ≠ 0 := by
    intro h0
    have hc : (Polynomial.reflect d Q).coeff (d - Q.natDegree) = 0 := by simp [h0]
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le d Q.natDegree),
      Nat.sub_sub_self hdeg.le] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ hc
  have hord := (analyticOrderAt_mul hana_q hana_den).symm.trans (analyticOrderAt_congr hev)
  have hden0 : analyticOrderAt (fun w : ℂ ↦ (Polynomial.reflect d P).eval w) 0 = 0 :=
    hana_den.analyticOrderAt_eq_zero.mpr hP0_eval
  rw [hden0, add_zero, Polynomial.analyticOrderAt_eval hrefQ0 0] at hord
  change analyticOrderNatAt (fun w : ℂ ↦
    OnePoint.invChart (ratMero P Q (OnePoint.invChart.symm w))) 0 = P.natDegree - Q.natDegree
  rw [analyticOrderNatAt, hord, ENat.toNat_natCast, rootMultiplicity_zero_reflect hQ hdeg.le]

/-- Critical order at `∞` when `P.natDegree ≠ Q.natDegree`:
`criticalOrder P Q ∞ = |deg P - deg Q| - 1`. -/
theorem criticalOrder_infty_of_natDegree_ne {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hne : P.natDegree ≠ Q.natDegree) :
    criticalOrder P Q ∞ = ((P.natDegree : ℤ) - Q.natDegree).natAbs - 1 := by
  rw [criticalOrder]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [localMultiplicity_ratMero_infty_of_natDegree_lt hP hQ hlt]
    omega
  · rw [localMultiplicity_ratMero_infty_of_natDegree_gt hP hQ hgt]
    omega

end DegreeAndCriticalPoints

end

end Papers.arxiv_1812_08601

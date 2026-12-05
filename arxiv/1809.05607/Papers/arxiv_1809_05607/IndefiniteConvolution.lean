module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import Papers.arxiv_1809_05607.HalfLineFourier
public import Papers.arxiv_1809_05607.IndefiniteOperators

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Indefinite Convolutions, Reflection Isometry, and Regularized Operational Calculus

This module formalizes the pointwise and $L^2((0, b); \mathbb{C})$ indefinite convolution
operators (Equation (2.9)), unitary reflection conjugation, right-translation semigroup actions, and
regularized resolvents / Riesz–Dunford operational calculus operators of Frank Stenger,
*Indefinite Integration Operators Identities and their Approximations* (`arXiv:1809.05607v2`),
Section 2.4, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1809_05607.indefConvPosFun`, `Papers.arxiv_1809_05607.indefConvNegFun`,
  `Papers.arxiv_1809_05607.indefConvNegPosArgFun`: pointwise indefinite convolutions (Eq. 2.9).
- `Papers.arxiv_1809_05607.reflectL2`, `Papers.arxiv_1809_05607.shiftPosCLM`,
  `Papers.arxiv_1809_05607.indefConvPosCLM`, `Papers.arxiv_1809_05607.indefConvNegCLM`:
  unitary reflection, nilpotent shift family, and bounded $L^2(0, b)$ convolution operators with
  Young's norm inequality.
- `Papers.arxiv_1809_05607.regInvPosCLM`, `Papers.arxiv_1809_05607.regInvNegCLM`,
  `Papers.arxiv_1809_05607.regFourierOpPos`, `Papers.arxiv_1809_05607.regFourierOpNeg`:
  regularized resolvents $(\mathcal{J}^\mp + \delta I)^{-1}$ and Riesz–Dunford operational
  calculus operators $\widehat{f^\mp}(\mp i / (\mathcal{J}^\mp + \delta I))$.

## Source correspondence

- Subsection 2.4, Equation (2.9): `indefConvPosFun`, `indefConvNegFun`,
  `indefConvNegPosArgFun`, `indefConvPosCLM`, `indefConvNegCLM`.
- Subsection 2.4, Equations (2.10) & (2.12): `regInvPosCLM`, `regInvNegCLM`, `regFourierOpPos`,
  `regFourierOpNeg`, `reflectL2_conj_regInvPosCLM`, `reflectL2_conj_regFourierOpPos`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace Papers.arxiv_1809_05607

/-! ### 1. Pointwise and $L^2(0, b)$ Indefinite Convolutions (Eq. 2.9) -/

/-- Forward pointwise indefinite convolution $q^+(x) = \int_0^x f(x - t)\,g(t)\,dt$. -/
def indefConvPosFun (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, f (x - t) * g t

theorem indefConvPosFun_def (f g : ℝ → ℂ) :
    indefConvPosFun f g = fun x ↦ ∫ t in (0 : ℝ)..x, f (x - t) * g t := rfl

@[simp, grind =]
theorem indefConvPosFun_apply (f g : ℝ → ℂ) (x : ℝ) :
    indefConvPosFun f g x = ∫ t in (0 : ℝ)..x, f (x - t) * g t := rfl

/-- Backward pointwise indefinite convolution $q^-(x) = \int_x^b f^-(x - t)\,g(t)\,dt$ for a
kernel $f^-$ supported on $(-\infty, 0)$ as in Equation (2.9). -/
def indefConvNegFun (b : ℝ) (fNeg g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in x..b, fNeg (x - t) * g t

theorem indefConvNegFun_def (b : ℝ) (fNeg g : ℝ → ℂ) :
    indefConvNegFun b fNeg g = fun x ↦ ∫ t in x..b, fNeg (x - t) * g t := rfl

@[simp, grind =]
theorem indefConvNegFun_apply (b : ℝ) (fNeg g : ℝ → ℂ) (x : ℝ) :
    indefConvNegFun b fNeg g x = ∫ t in x..b, fNeg (x - t) * g t := rfl

/-- Backward pointwise indefinite convolution with positive-argument kernel $f \colon (0, \infty)
\to \mathbb{C}$, $q^-_{\mathrm{pos}}(x) = \int_x^b f(t - x)\,g(t)\,dt$. -/
def indefConvNegPosArgFun (b : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in x..b, f (t - x) * g t

theorem indefConvNegPosArgFun_def (b : ℝ) (f g : ℝ → ℂ) :
    indefConvNegPosArgFun b f g = fun x ↦ ∫ t in x..b, f (t - x) * g t := rfl

@[simp, grind =]
theorem indefConvNegPosArgFun_apply (b : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    indefConvNegPosArgFun b f g x = ∫ t in x..b, f (t - x) * g t := rfl

/-- Identification of the negative-half-line kernel convolution `indefConvNegFun` with the
reflected positive-argument kernel `indefConvNegPosArgFun b (fun u ↦ fNeg (-u))`. -/
theorem indefConvNegFun_eq_indefConvNegPosArgFun (b : ℝ) (fNeg g : ℝ → ℂ) (x : ℝ) :
    indefConvNegFun b fNeg g x = indefConvNegPosArgFun b (fun u ↦ fNeg (-u)) g x := by
  simp [indefConvNegFun_apply, indefConvNegPosArgFun_apply, neg_sub]

/-- Evaluation of `indefConvPosFun` on the constant function `1` reduces to `indefIntPosFun 0 f`. -/
theorem indefConvPosFun_one (f : ℝ → ℂ) (x : ℝ) :
    indefConvPosFun f (fun _ ↦ 1) x = indefIntPosFun 0 f x := by
  simp [indefConvPosFun_apply, indefIntPosFun_apply, intervalIntegral.integral_comp_sub_left f x]

/-- Evaluation of `indefConvNegPosArgFun b f` on the constant function `1` reduces to
`indefIntPosFun 0 f (b - x)`. -/
theorem indefConvNegPosArgFun_one (b : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    indefConvNegPosArgFun b f (fun _ ↦ 1) x = indefIntPosFun 0 f (b - x) := by
  simp [indefConvNegPosArgFun_apply, indefIntPosFun_apply,
    intervalIntegral.integral_comp_sub_right f x]

/-- Almost-everywhere membership of points in `Ioo 0 b` with respect to `intervalMeasure 0 b`. -/
theorem ae_mem_interval0 (b : ℝ) : ∀ᵐ x ∂intervalMeasure 0 b, x ∈ Ioo 0 b :=
  ae_restrict_mem measurableSet_Ioo

private lemma integrable_coeFn_L2 (b : ℝ) (g : intervalL2 0 b) :
    Integrable (g : ℝ → ℂ) (intervalMeasure 0 b) := by
  rw [← integrableOn_univ]
  refine integrableOn_Lp_of_measure_ne_top g (by norm_num) ?_
  change intervalMeasure 0 b univ ≠ ∞
  rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- Every element of `intervalL2 0 b` (`0 ≤ b`) is interval integrable on `[0, b]`. -/
theorem intervalIntegrable_coeFn_L2 {b : ℝ} (hb : 0 ≤ b) (g : intervalL2 0 b) :
    IntervalIntegrable (g : ℝ → ℂ) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact (integrable_coeFn_L2 b g).mono_measure
    (by rw [intervalMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc])

/-- Transfer of an `intervalMeasure 0 b`-almost-everywhere property to `Ioc c d ⊆ [0, b]`. -/
theorem ae_Ioc_of_ae_interval0 {b c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ b) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂intervalMeasure 0 b, P t) : ∀ᵐ t ∂volume, t ∈ Ioc c d → P t := by
  rw [← ae_restrict_iff' measurableSet_Ioc]
  have hle : volume.restrict (Ioc c d) ≤ intervalMeasure 0 b := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, intervalMeasure_def]
    exact Measure.restrict_mono (Ioo_subset_Ioo hc hd) le_rfl
  exact hle.absolutelyContinuous.ae_le h

private lemma measurePreserving_sub_right_vol (y : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x - y) volume volume := by
  simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-y)

lemma reflectL2_measurePreserving (b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ b - x) (intervalMeasure 0 b) (intervalMeasure 0 b) where
  measurable := measurable_const.sub measurable_id
  map_eq := by
    ext s hs
    have hmap : Measure.map (fun x : ℝ ↦ b - x) (intervalMeasure 0 b) s =
        intervalMeasure 0 b ((fun x : ℝ ↦ b - x) ⁻¹' s) :=
      Measure.map_apply (measurable_const.sub measurable_id) hs
    rw [hmap]; simp only [intervalMeasure_def]
    have hpre : (fun x : ℝ ↦ b - x) ⁻¹' s ∩ Ioo 0 b = (fun x : ℝ ↦ b - x) ⁻¹' (s ∩ Ioo 0 b) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [Measure.restrict_apply' (s := Ioo 0 b) measurableSet_Ioo,
      Measure.restrict_apply' (s := Ioo 0 b) measurableSet_Ioo, hpre]
    have hmp : MeasurePreserving (fun x : ℝ ↦ b - x) volume volume := by
      simpa [Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left volume b).comp (Measure.measurePreserving_neg volume)
    exact hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet

lemma reflectL2_left_inv (b : ℝ) (g : intervalL2 0 b) :
    Lp.compMeasurePreserving (fun x : ℝ ↦ b - x) (reflectL2_measurePreserving b)
      (Lp.compMeasurePreserving (fun x : ℝ ↦ b - x) (reflectL2_measurePreserving b) g) = g := by
  refine Lp.ext (E := ℂ) (p := 2) (μ := intervalMeasure 0 b) ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : ℝ ↦ b - x) (reflectL2_measurePreserving b) g)
      (reflectL2_measurePreserving b),
    (reflectL2_measurePreserving b).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving g (reflectL2_measurePreserving b))] with x h1 h2
  simpa [sub_sub_cancel] using h1.trans h2

/-- Involutive unitary reflection `g ↦ (x ↦ g (b - x))` on `intervalL2 0 b`. -/
def reflectL2 (b : ℝ) : intervalL2 0 b ≃ₗᵢ[ℂ] intervalL2 0 b where
  toLinearEquiv :=
    { toFun g := Lp.compMeasurePreserving (fun x : ℝ ↦ b - x) (reflectL2_measurePreserving b) g
      invFun g := Lp.compMeasurePreserving (fun x : ℝ ↦ b - x) (reflectL2_measurePreserving b) g
      left_inv := reflectL2_left_inv b
      right_inv := reflectL2_left_inv b
      map_add' f g := by
        refine Lp.ext (E := ℂ) (p := 2) (μ := intervalMeasure 0 b) ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (f + g) (reflectL2_measurePreserving b),
          Lp.coeFn_add (Lp.compMeasurePreserving (fun x : ℝ ↦ b - x)
            (reflectL2_measurePreserving b) f)
            (Lp.compMeasurePreserving (fun x : ℝ ↦ b - x) (reflectL2_measurePreserving b) g),
          Lp.coeFn_compMeasurePreserving f (reflectL2_measurePreserving b),
          Lp.coeFn_compMeasurePreserving g (reflectL2_measurePreserving b),
          (reflectL2_measurePreserving b).quasiMeasurePreserving.ae (Lp.coeFn_add f g)]
          with x hfg hadd hf hg hsum
        rw [hfg, hadd, Pi.add_apply, hf, hg]; exact hsum
      map_smul' c g := by
        refine Lp.ext (E := ℂ) (p := 2) (μ := intervalMeasure 0 b) ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) (reflectL2_measurePreserving b),
          Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x : ℝ ↦ b - x)
            (reflectL2_measurePreserving b) g),
          Lp.coeFn_compMeasurePreserving g (reflectL2_measurePreserving b),
          (reflectL2_measurePreserving b).quasiMeasurePreserving.ae (Lp.coeFn_smul c g)]
          with x hcg hsm hf hpt
        rw [RingHom.id_apply, hcg, hsm, Pi.smul_apply, hf]; exact hpt }
  norm_map' g := Lp.norm_compMeasurePreserving g (reflectL2_measurePreserving b)

theorem coeFn_reflectL2 (b : ℝ) (g : intervalL2 0 b) :
    (reflectL2 b g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b] fun x ↦ g (b - x) :=
  Lp.coeFn_compMeasurePreserving g (reflectL2_measurePreserving b)

@[simp, grind =]
theorem reflectL2_symm (b : ℝ) : (reflectL2 b).symm = reflectL2 b := rfl

@[simp, grind =]
theorem reflectL2_reflectL2 (b : ℝ) (g : intervalL2 0 b) :
    reflectL2 b (reflectL2 b g) = g :=
  (reflectL2 b).left_inv g

/-- Conjugating $\mathcal{J}^+$ by `reflectL2 b` produces $\mathcal{J}^-$. -/
theorem reflectL2_conj_indefIntPosCLM (b : ℝ) :
    (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L indefIntPosCLM 0 b ∘L
      (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap = indefIntNegCLM 0 b := by
  ext g
  filter_upwards [coeFn_reflectL2 b (indefIntPosCLM 0 b (reflectL2 b g)),
    (reflectL2_measurePreserving b).quasiMeasurePreserving.ae
      (coeFn_indefIntPosCLM 0 b (reflectL2 b g)),
    coeFn_indefIntNegCLM 0 b g, ae_mem_interval0 b] with x hR hJ hNeg hx
  change (reflectL2 b (indefIntPosCLM 0 b (reflectL2 b g))) x = indefIntNegCLM 0 b g x
  rw [hR, hJ, hNeg, indefIntPosFun_apply, indefIntNegFun_apply]
  have hae := ae_Ioc_of_ae_interval0 le_rfl (sub_le_self b hx.1.le) (coeFn_reflectL2 b g)
  rw [intervalIntegral.integral_of_le (by linarith [hx.2]),
    intervalIntegral.integral_of_le hx.2.le, setIntegral_congr_ae measurableSet_Ioc hae,
    ← intervalIntegral.integral_of_le (by linarith [hx.2]),
    ← intervalIntegral.integral_of_le hx.2.le]
  simpa only [sub_sub_cancel, sub_self] using
    (intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ g (b - t)) b (a := x) (b := b)).symm

/-- Conjugating $\mathcal{J}^-$ by `reflectL2 b` produces $\mathcal{J}^+$. -/
theorem reflectL2_conj_indefIntNegCLM (b : ℝ) :
    (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L indefIntNegCLM 0 b ∘L
      (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap = indefIntPosCLM 0 b := by
  rw [← reflectL2_conj_indefIntPosCLM b]; ext g; simp

private lemma measurePreserving_shiftSub (b y : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x - y) (volume.restrict (Ioo y b))
      (volume.restrict (Ioo 0 (b - y))) where
  measurable := measurable_id.sub measurable_const
  map_eq := by
    ext s hs
    have hmap : Measure.map (fun x : ℝ ↦ x - y) (volume.restrict (Ioo y b)) s =
        (volume.restrict (Ioo y b)) ((fun x : ℝ ↦ x - y) ⁻¹' s) :=
      Measure.map_apply (measurable_id.sub measurable_const) hs
    rw [hmap, Measure.restrict_apply' (s := Ioo y b) measurableSet_Ioo,
      Measure.restrict_apply' (s := Ioo 0 (b - y)) measurableSet_Ioo]
    have hpre : (fun x : ℝ ↦ x - y) ⁻¹' s ∩ Ioo y b =
        (fun x : ℝ ↦ x - y) ⁻¹' (s ∩ Ioo 0 (b - y)) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [hpre]
    exact (measurePreserving_sub_right_vol y).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet

private lemma Ioi_inter_Ioo_eq {b y : ℝ} (hy : 0 ≤ y) : Ioi y ∩ Ioo 0 b = Ioo y b := by
  ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.trans_lt h1, h2⟩⟩

/-- Transfer of an `intervalMeasure 0 b`-a.e. equality under right translation by `0 ≤ y`. -/
theorem ae_shiftSub_of_ae {b y : ℝ} (hy : 0 ≤ y) {f₁ f₂ : ℝ → ℂ}
    (h : f₁ =ᵐ[intervalMeasure 0 b] f₂) :
    ∀ᵐ x ∂intervalMeasure 0 b, y < x → f₁ (x - y) = f₂ (x - y) := by
  have hle : volume.restrict (Ioo 0 (b - y)) ≤ intervalMeasure 0 b :=
    Measure.restrict_mono (s := Ioo 0 (b - y)) (s' := Ioo 0 b)
      (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) le_rfl
  have hsub := (measurePreserving_shiftSub b y).quasiMeasurePreserving.ae
    (hle.absolutelyContinuous.ae_le h)
  refine (ae_restrict_iff' (μ := intervalMeasure 0 b) measurableSet_Ioi).mp ?_
  rwa [intervalMeasure_def, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioo_eq hy]

lemma shiftPosFun_memLp (b y : ℝ) (g : intervalL2 0 b) :
    MemLp (fun x : ℝ ↦ if 0 ≤ y ∧ y < x then g (x - y) else 0) 2 (intervalMeasure 0 b) := by
  by_cases hy : 0 ≤ y
  · have hle : volume.restrict (Ioo 0 (b - y)) ≤ intervalMeasure 0 b :=
      Measure.restrict_mono (s := Ioo 0 (b - y)) (s' := Ioo 0 b)
        (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) le_rfl
    have hind : MemLp ((Ioi y).indicator (fun x : ℝ ↦ g (x - y))) 2 (intervalMeasure 0 b) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet,
        intervalMeasure_def, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioo_eq hy]
      exact ((Lp.memLp g).mono_measure hle).comp_measurePreserving (measurePreserving_shiftSub b y)
    exact hind.ae_eq (.of_forall fun x ↦ by by_cases hx : y < x <;> simp [Set.indicator, hy, hx])
  · simp [hy]

private lemma shiftPosFun_eLpNorm_le (b y : ℝ) (g : intervalL2 0 b) :
    eLpNorm (fun x : ℝ ↦ if 0 ≤ y ∧ y < x then g (x - y) else 0) 2 (intervalMeasure 0 b) ≤
      eLpNorm g 2 (intervalMeasure 0 b) := by
  by_cases hy : 0 ≤ y
  · have heq : (fun x : ℝ ↦ if 0 ≤ y ∧ y < x then g (x - y) else 0) =
        (Ioi y).indicator (fun x : ℝ ↦ g (x - y)) := by
      ext x; by_cases hx : y < x <;> simp [Set.indicator, mem_Ioi, hy, hx]
    have hle : volume.restrict (Ioo 0 (b - y)) ≤ intervalMeasure 0 b :=
      Measure.restrict_mono (s := Ioo 0 (b - y)) (s' := Ioo 0 b)
        (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) le_rfl
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet,
      intervalMeasure_def, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioo_eq hy,
      show (fun x : ℝ ↦ g (x - y)) = g ∘ (fun x : ℝ ↦ x - y) from rfl,
      eLpNorm_comp_measurePreserving ((Lp.aestronglyMeasurable g).mono_measure hle)
        (measurePreserving_shiftSub b y)]
    exact eLpNorm_mono_measure _ hle
  · simp [hy]

/-- Nilpotent right-translation family $S^+_y$ on $L^2((0, b); \mathbb{C})$ sending $g$ to
$x \mapsto \mathbf{1}_{\{0 \le y < x\}}\,g(x - y)$. -/
def shiftPosCLM (b y : ℝ) : intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  LinearMap.mkContinuous
    { toFun g := (shiftPosFun_memLp b y g).toLp _
      map_add' g₁ g₂ := Lp.ext <| by
        by_cases hy : 0 ≤ y
        · filter_upwards [(shiftPosFun_memLp b y (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add ((shiftPosFun_memLp b y g₁).toLp _) ((shiftPosFun_memLp b y g₂).toLp _),
            (shiftPosFun_memLp b y g₁).coeFn_toLp, (shiftPosFun_memLp b y g₂).coeFn_toLp,
            ae_shiftSub_of_ae hy (Lp.coeFn_add g₁ g₂)] with x h1 h2 h3 h4 hsum
          rw [h1, h2, Pi.add_apply, h3, h4]
          split_ifs with hx
          · exact hsum hx.2
          · simp
        · filter_upwards [(shiftPosFun_memLp b y (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add ((shiftPosFun_memLp b y g₁).toLp _) ((shiftPosFun_memLp b y g₂).toLp _),
            (shiftPosFun_memLp b y g₁).coeFn_toLp, (shiftPosFun_memLp b y g₂).coeFn_toLp]
            with x h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]; simp [hy]
      map_smul' c g := Lp.ext <| by
        by_cases hy : 0 ≤ y
        · filter_upwards [(shiftPosFun_memLp b y (c • g)).coeFn_toLp,
            Lp.coeFn_smul c ((shiftPosFun_memLp b y g).toLp _),
            (shiftPosFun_memLp b y g).coeFn_toLp, ae_shiftSub_of_ae hy (Lp.coeFn_smul c g)]
            with x h1 h2 h3 hsm
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
          split_ifs with hx
          · exact hsm hx.2
          · simp
        · filter_upwards [(shiftPosFun_memLp b y (c • g)).coeFn_toLp,
            Lp.coeFn_smul c ((shiftPosFun_memLp b y g).toLp _),
            (shiftPosFun_memLp b y g).coeFn_toLp] with x h1 h2 h3
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; simp [hy] }
    1 fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne
        ((eLpNorm_congr_ae (shiftPosFun_memLp b y g).coeFn_toLp).trans_le
          (shiftPosFun_eLpNorm_le b y g))

theorem coeFn_shiftPosCLM (b y : ℝ) (g : intervalL2 0 b) :
    (shiftPosCLM b y g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b]
      fun x : ℝ ↦ if 0 ≤ y ∧ y < x then g (x - y) else 0 :=
  (shiftPosFun_memLp b y g).coeFn_toLp

theorem norm_shiftPosCLM_le (b y : ℝ) : ‖shiftPosCLM b y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem shiftPosCLM_zero (b : ℝ) : shiftPosCLM b 0 = 1 := by
  ext g
  filter_upwards [coeFn_shiftPosCLM b 0 g, ae_mem_interval0 b] with x hx hmem
  change (shiftPosCLM b 0 g : ℝ → ℂ) x = (g : ℝ → ℂ) x
  rw [hx]; simp [hmem.1]

/-- For `b ≤ y`, the right-shifted function vanishes almost everywhere on `(0, b)`. -/
theorem shiftPosCLM_eq_zero_of_le {b y : ℝ} (hby : b ≤ y) : shiftPosCLM b y = 0 := by
  ext g
  filter_upwards [coeFn_shiftPosCLM b y g, Lp.coeFn_zero ℂ 2 (intervalMeasure 0 b),
    ae_mem_interval0 b] with x hx hz hmem
  change (shiftPosCLM b y g : ℝ → ℂ) x = (0 : intervalL2 0 b) x
  rw [hx, hz]
  simp [not_lt.mpr (hmem.2.le.trans hby)]

/-- Strong continuity of `y ↦ shiftPosCLM b y g` on $[0, \infty)$. -/
theorem continuousOn_shiftPosCLM_apply (b : ℝ) (g : intervalL2 0 b) :
    ContinuousOn (fun y : ℝ ↦ shiftPosCLM b y g) (Ici 0) := by
  have hG_mem : MemLp ((Ioo 0 b).indicator g) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp g)
  let G : Lp ℂ 2 volume := hG_mem.toLp ((Ioo 0 b).indicator g)
  let T : ℝ → Lp ℂ 2 volume := fun y ↦
    Lp.compMeasurePreserving (· + (-y)) (measurePreserving_add_right volume (-y)) G
  have hG_cont : Continuous T :=
    (Lp.continuous_compMeasurePreserving_add_right (p := (2 : ℝ≥0∞)) (by norm_num) G).comp
      continuous_neg
  have hshift_eq : ∀ y ∈ Ici (0 : ℝ), ∀ᵐ x ∂intervalMeasure 0 b,
      (shiftPosCLM b y g) x = (T y : ℝ → ℂ) x := fun y hy ↦ by
    filter_upwards [coeFn_shiftPosCLM b y g,
      ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving G
        (measurePreserving_add_right volume (-y))),
      ae_restrict_of_ae ((measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae
        hG_mem.coeFn_toLp), ae_mem_interval0 b] with x hx1 hx2 hx3 hxb
    have hx2' : (T y : ℝ → ℂ) x = G (x + (-y)) := hx2
    rw [hx1, hx2', hx3]
    change (if 0 ≤ y ∧ y < x then g (x - y) else 0) = (Ioo 0 b).indicator g (x + (-y))
    rw [← sub_eq_add_neg]
    have hy0 : 0 ≤ y := hy
    by_cases hlt : y < x
    · have hxmem : x - y ∈ Ioo 0 b := ⟨sub_pos.mpr hlt, by linarith [hxb.2]⟩
      simp [hy0, hlt, Set.indicator_of_mem hxmem]
    · simp [hy0, hlt, show x - y ∉ Ioo 0 b from fun h ↦ hlt (by linarith [h.1])]
  rw [Metric.continuousOn_iff]; intro y hy ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun z hz hzy ↦ ?_⟩
  have hdiff : (shiftPosCLM b z g - shiftPosCLM b y g : intervalL2 0 b) =ᵐ[intervalMeasure 0 b]
      fun x ↦ (T z - T y : Lp ℂ 2 volume) x := by
    filter_upwards [Lp.coeFn_sub (shiftPosCLM b z g) (shiftPosCLM b y g), hshift_eq z hz,
      hshift_eq y hy, ae_restrict_of_ae (Lp.coeFn_sub (T z) (T y))] with x hx hzx hyx hGsub
    rw [hx, Pi.sub_apply, hzx, hyx, ← Pi.sub_apply, ← hGsub]
  rw [dist_eq_norm]
  refine (show ‖shiftPosCLM b z g - shiftPosCLM b y g‖ ≤ ‖T z - T y‖ by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
      ((eLpNorm_congr_ae hdiff).trans_le (eLpNorm_restrict_le _ _ _ _))).trans_lt
    (by simpa [dist_eq_norm] using hδ_ball hzy)

private lemma integrableOn_smul_shiftPosCLM {b : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) (g : intervalL2 0 b) :
    IntegrableOn (fun y : ℝ ↦ f y • shiftPosCLM b y g) (Ioi 0) volume := by
  have hcont := (continuousOn_shiftPosCLM_apply b g).mono fun _ hy ↦ (mem_Ioi.mp hy).le
  refine Integrable.mono' (hf.norm.mul_const ‖g‖)
    (hf.aestronglyMeasurable.smul (hcont.aestronglyMeasurable measurableSet_Ioi))
    (.of_forall fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_shiftPosCLM_le b y))) (norm_nonneg _)

/-- Forward bounded indefinite convolution operator $f *^+ g$ on $L^2((0, b); \mathbb{C})$ for
$f \in L^1((0, \infty); \mathbb{C})$, defined via Bochner integration of `shiftPosCLM`. -/
def indefConvPosCLM_of_integrableOn (b : ℝ) (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi 0) volume) :
    intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  LinearMap.mkContinuous
    { toFun g := ∫ y in Ioi (0 : ℝ), f y • shiftPosCLM b y g
      map_add' g₁ g₂ := by
        rw [← integral_add (integrableOn_smul_shiftPosCLM hf g₁)
          (integrableOn_smul_shiftPosCLM hf g₂)]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [map_add, smul_add])
      map_smul' c g := by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [map_smul, smul_comm]) }
    (∫ y in Ioi (0 : ℝ), ‖f y‖) fun g ↦
      (norm_integral_le_of_norm_le (hf.norm.mul_const ‖g‖) (.of_forall fun y ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_shiftPosCLM_le b y)))
          (norm_nonneg _))).trans_eq (integral_mul_const _ _)

theorem indefConvPosCLM_of_integrableOn_apply (b : ℝ) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Ioi 0) volume) (g : intervalL2 0 b) :
    indefConvPosCLM_of_integrableOn b f hf g = ∫ y in Ioi (0 : ℝ), f y • shiftPosCLM b y g := rfl

/-- Young's operator-norm inequality $\|Q^+_f\|_{L^2(0,b)} \le \|f\|_{L^1(0,\infty)}$. -/
theorem norm_indefConvPosCLM_of_integrableOn_le (b : ℝ) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Ioi 0) volume) :
    ‖indefConvPosCLM_of_integrableOn b f hf‖ ≤ ∫ y in Ioi (0 : ℝ), ‖f y‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- Almost-everywhere pointwise representation of `indefConvPosCLM_of_integrableOn b f hf g` as
$\int_0^x f(x - t)\,g(t)\,dt$. -/
theorem coeFn_indefConvPosCLM_of_integrableOn (b : ℝ) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Ioi 0) volume) (g : intervalL2 0 b) :
    (indefConvPosCLM_of_integrableOn b f hf g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b]
      indefConvPosFun f g := by
  let μ := intervalMeasure 0 b
  let ν := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℂ := fun p ↦ f p.2 * (if 0 ≤ p.2 ∧ p.2 < p.1 then g (p.1 - p.2) else 0)
  have hG_int : Integrable ((Ioo 0 b).indicator (g : ℝ → ℂ)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrable_coeFn_L2 b g)
  have hconv_prod : Integrable (fun p : ℝ × ℝ ↦
      ((Ioi (0 : ℝ)).indicator f p.2) * (Ioo 0 b).indicator (g : ℝ → ℂ) (p.1 - p.2)) (μ.prod ν) :=
    (show Integrable _ (volume.prod volume) by
      simpa using ((integrable_indicator_iff measurableSet_Ioi).2 hf).convolution_integrand
        ((ContinuousLinearMap.mul ℝ ℂ).restrictScalars ℝ) hG_int).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hK_int : Integrable K (μ.prod ν) := by
    refine hconv_prod.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae.eventually
      (ae_mem_interval0 b),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae.eventually
        (ae_restrict_mem measurableSet_Ioi)] with p hp1 hp2
    dsimp [K]; rw [Set.indicator_of_mem hp2]
    have h2pos : 0 ≤ p.2 := (mem_Ioi.mp hp2).le
    by_cases hlt : p.2 < p.1
    · have hpmem : p.1 - p.2 ∈ Ioo 0 b := ⟨sub_pos.mpr hlt, by linarith [hp1.2]⟩
      simp [h2pos, hlt, Set.indicator_of_mem hpmem]
    · simp [h2pos, hlt, show p.1 - p.2 ∉ Ioo 0 b from fun h ↦ hlt (by linarith [h.1])]
  have hK_slice : (fun x : ℝ ↦ ∫ y, K (x, y) ∂ν) =ᵐ[μ] indefConvPosFun f g := by
    filter_upwards [ae_mem_interval0 b] with x hx
    have hfun_ae : (fun y : ℝ ↦ K (x, y)) =ᵐ[ν]
        (Ioo 0 x).indicator (fun y ↦ f y * g (x - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      by_cases hyx : y < x
      · have hymem : y ∈ Ioo 0 x := ⟨hy, hyx⟩
        simp [K, (mem_Ioi.mp hy).le, hyx, Set.indicator_of_mem hymem]
      · simp [K, hyx]
    rw [integral_congr_ae hfun_ae, setIntegral_indicator measurableSet_Ioo,
      show Ioi (0 : ℝ) ∩ Ioo 0 x = Ioo 0 x from inter_eq_right.2 fun _ h ↦ h.1]
    change ∫ y in Ioo 0 x, f y * g (x - y) = indefConvPosFun f g x
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le,
      indefConvPosFun_apply]
    simpa using (intervalIntegral.integral_comp_sub_left (fun t ↦ f t * g (x - t)) x
      (a := 0) (b := x)).symm
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_coeFn_L2 b _)
    (hK_int.integral_prod_left.congr hK_slice) fun s hs hμs ↦ ?_
  let φ : intervalL2 0 b := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
  rw [← L2.inner_indicatorConstLp_one hs hμs.ne (indefConvPosCLM_of_integrableOn b f hf g),
    indefConvPosCLM_of_integrableOn_apply]
  have hcomm := ((innerSL ℂ φ).integral_comp_comm (integrableOn_smul_shiftPosCLM hf g)).symm
  rw [show ⟪φ, ∫ y in Ioi (0 : ℝ), f y • shiftPosCLM b y g⟫_ℂ =
      ∫ y in Ioi (0 : ℝ), f y * ⟪φ, shiftPosCLM b y g⟫_ℂ by
    simpa [innerSL_apply_apply, smul_eq_mul] using hcomm]
  have hRHS_swap : ∫ y in Ioi (0 : ℝ), f y * ⟪φ, shiftPosCLM b y g⟫_ℂ =
      ∫ y, ∫ x in s, K (x, y) ∂μ ∂ν := by
    refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
    rw [L2.inner_indicatorConstLp_one hs hμs.ne (shiftPosCLM b y g),
      setIntegral_congr_ae hs ((coeFn_shiftPosCLM b y g).mono fun _ hx _ ↦ hx),
      ← integral_const_mul]
  rw [hRHS_swap, ← integral_integral_swap
    (hK_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  exact setIntegral_congr_ae hs (hK_slice.mono fun _ hx _ ↦ hx)

/-- Restriction of an $L^2((0, \infty); \mathbb{C})$ function to $(0, B)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_indicator_Ioo_of_memLp (B : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    IntegrableOn ((Ioo 0 B).indicator f) (Ioi 0) volume := by
  by_cases hB : 0 < B
  · have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 B)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    have hf_Ioo : IntegrableOn f (Ioo 0 B) volume :=
      (MemLp.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hf).integrable
        one_le_two
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact hf_Ioo
  · simp [Ioo_eq_empty hB]

/-- Forward bounded indefinite convolution operator $f *^+ g$ on $L^2((0, b); \mathbb{C})$ for any
$f \in L^2((0, \infty); \mathbb{C})$. -/
def indefConvPosCLM (b : ℝ) (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  indefConvPosCLM_of_integrableOn b ((Ioo 0 (max 1 b)).indicator f)
    (integrableOn_indicator_Ioo_of_memLp (max 1 b) hf)

theorem indefConvPosCLM_apply (b : ℝ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    indefConvPosCLM b f hf g = ∫ y in Ioi (0 : ℝ), f y • shiftPosCLM b y g := by
  dsimp only [indefConvPosCLM]
  rw [indefConvPosCLM_of_integrableOn_apply]
  refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y hy ↦ ?_)
  by_cases hylt : y < max 1 b
  · rw [Set.indicator_of_mem (show y ∈ Ioo 0 (max 1 b) from ⟨hy, hylt⟩)]
  · have hby : b ≤ y := (le_max_right 1 b).trans (not_lt.mp hylt)
    rw [shiftPosCLM_eq_zero_of_le hby]
    simp

/-- Almost-everywhere pointwise representation of `indefConvPosCLM b f hf g` for
$f \in L^2((0, \infty); \mathbb{C})$ as $\int_0^x f(x - t)\,g(t)\,dt$. -/
theorem coeFn_indefConvPosCLM (b : ℝ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    (indefConvPosCLM b f hf g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b] indefConvPosFun f g := by
  filter_upwards [coeFn_indefConvPosCLM_of_integrableOn b ((Ioo 0 (max 1 b)).indicator f)
      (integrableOn_indicator_Ioo_of_memLp (max 1 b) hf) g,
    ae_mem_interval0 b] with x hx hmem
  change (indefConvPosCLM_of_integrableOn b ((Ioo 0 (max 1 b)).indicator f)
      (integrableOn_indicator_Ioo_of_memLp (max 1 b) hf) g : ℝ → ℂ) x = indefConvPosFun f g x
  rw [hx, indefConvPosFun_apply, indefConvPosFun_apply,
    intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
  have hxt : x - t ∈ Ioo 0 (max 1 b) :=
    ⟨sub_pos.mpr ht.2, (sub_lt_self x ht.1).trans_le (hmem.2.le.trans (le_max_right 1 b))⟩
  rw [Set.indicator_of_mem hxt]

/-- Backward bounded indefinite convolution operator on $L^2((0, b); \mathbb{C})$ with
positive-argument kernel $f \in L^1((0, \infty); \mathbb{C})$. -/
def indefConvNegCLM_of_integrableOn (b : ℝ) (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi 0) volume) :
    intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    indefConvPosCLM_of_integrableOn b f hf ∘L
    (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Backward bounded indefinite convolution operator on $L^2((0, b); \mathbb{C})$ with
positive-argument kernel $f \in L^2((0, \infty); \mathbb{C})$. -/
def indefConvNegCLM (b : ℝ) (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L indefConvPosCLM b f hf ∘L
    (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem indefConvNegCLM_def (b : ℝ) (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    indefConvNegCLM b f hf =
      (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L indefConvPosCLM b f hf ∘L
        (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

/-- Young's operator-norm inequality $\|Q^-_f\|_{L^2(0,b)} \le \|f\|_{L^1(0,\infty)}$. -/
theorem norm_indefConvNegCLM_of_integrableOn_le (b : ℝ) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Ioi 0) volume) :
    ‖indefConvNegCLM_of_integrableOn b f hf‖ ≤ ∫ y in Ioi (0 : ℝ), ‖f y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun g ↦ ?_
  change ‖reflectL2 b (indefConvPosCLM_of_integrableOn b f hf (reflectL2 b g))‖ ≤ _
  rw [(reflectL2 b).norm_map]
  exact ((indefConvPosCLM_of_integrableOn b f hf).le_opNorm _).trans <| by
    rw [(reflectL2 b).norm_map]
    exact mul_le_mul_of_nonneg_right
      (norm_indefConvPosCLM_of_integrableOn_le b f hf) (norm_nonneg g)

/-- Almost-everywhere pointwise representation of `indefConvNegCLM b f hf g` for
$f \in L^2((0, \infty); \mathbb{C})$ as $\int_x^b f(t - x)\,g(t)\,dt$. -/
theorem coeFn_indefConvNegCLM (b : ℝ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    (indefConvNegCLM b f hf g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b]
      indefConvNegPosArgFun b f g := by
  filter_upwards [coeFn_reflectL2 b (indefConvPosCLM b f hf (reflectL2 b g)),
    (reflectL2_measurePreserving b).quasiMeasurePreserving.ae
      (coeFn_indefConvPosCLM b f hf (reflectL2 b g)),
    ae_mem_interval0 b] with x hR hC hx
  change (reflectL2 b (indefConvPosCLM b f hf (reflectL2 b g))) x = indefConvNegPosArgFun b f g x
  rw [hR, hC, indefConvPosFun_apply, indefConvNegPosArgFun_apply]
  have hae : ∀ᵐ t ∂volume, t ∈ Ioc 0 (b - x) →
      f (b - x - t) * (reflectL2 b g : ℝ → ℂ) t = f (b - x - t) * g (b - t) :=
    (ae_Ioc_of_ae_interval0 le_rfl (sub_le_self b hx.1.le) (coeFn_reflectL2 b g)).mono
      fun t ht hmem ↦ by rw [ht hmem]
  rw [intervalIntegral.integral_of_le (by linarith [hx.2]),
    intervalIntegral.integral_of_le hx.2.le, setIntegral_congr_ae measurableSet_Ioc hae,
    ← intervalIntegral.integral_of_le (by linarith [hx.2]),
    ← intervalIntegral.integral_of_le hx.2.le,
    show (fun t : ℝ ↦ f (b - x - t) * g (b - t)) = fun t : ℝ ↦ f (b - t - x) * g (b - t) by
      ext t; ring_nf]
  simpa only [sub_self, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ f (b - t - x) * g (b - t)) b (a := x) (b := b)).symm

/-- Almost-everywhere pointwise representation of `indefConvNegCLM b (fun u ↦ fNeg (-u)) hf g` as
$\int_x^b f^-(x - t)\,g(t)\,dt$ (Equation (2.9)). -/
theorem coeFn_indefConvNegCLM_negArg (b : ℝ) (fNeg : ℝ → ℂ)
    (hfNeg : MemLp (fun u ↦ fNeg (-u)) 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    (indefConvNegCLM b (fun u ↦ fNeg (-u)) hfNeg g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b]
      indefConvNegFun b fNeg g :=
  (coeFn_indefConvNegCLM b (fun u ↦ fNeg (-u)) hfNeg g).mono fun x hx ↦ by
    rw [hx, ← indefConvNegFun_eq_indefConvNegPosArgFun]

/-! ### 2. Regularized Resolvents $(\mathcal{J}^\mp + \delta I)^{-1}$ and Riesz–Dunford Operational
Calculus -/

/-- Regularized inverse operator $(\mathcal{J}^+ + \delta I)^{-1}$ on $L^2((0, b); \mathbb{C})$. -/
def regInvPosCLM (b δ : ℝ) : intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  Ring.inverse (indefIntPosCLM 0 b + (δ : ℂ) • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b))

/-- Regularized inverse operator $(\mathcal{J}^- + \delta I)^{-1}$ on $L^2((0, b); \mathbb{C})$. -/
def regInvNegCLM (b δ : ℝ) : intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  Ring.inverse (indefIntNegCLM 0 b + (δ : ℂ) • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b))

theorem regInvPosCLM_mul_add {b δ : ℝ} (hδ : δ ≠ 0) :
    regInvPosCLM b δ * (indefIntPosCLM 0 b + (δ : ℂ) • 1) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_indefIntPosCLM_add_smul_one 0 b (Complex.ofReal_ne_zero.mpr hδ))

theorem add_mul_regInvPosCLM {b δ : ℝ} (hδ : δ ≠ 0) :
    (indefIntPosCLM 0 b + (δ : ℂ) • 1) * regInvPosCLM b δ = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_indefIntPosCLM_add_smul_one 0 b (Complex.ofReal_ne_zero.mpr hδ))

theorem regInvNegCLM_mul_add {b δ : ℝ} (hδ : δ ≠ 0) :
    regInvNegCLM b δ * (indefIntNegCLM 0 b + (δ : ℂ) • 1) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_indefIntNegCLM_add_smul_one 0 b (Complex.ofReal_ne_zero.mpr hδ))

theorem add_mul_regInvNegCLM {b δ : ℝ} (hδ : δ ≠ 0) :
    (indefIntNegCLM 0 b + (δ : ℂ) • 1) * regInvNegCLM b δ = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_indefIntNegCLM_add_smul_one 0 b (Complex.ofReal_ne_zero.mpr hδ))

/-- Conjugating `regInvPosCLM b δ` by `reflectL2 b` yields `regInvNegCLM b δ`. -/
theorem reflectL2_conj_regInvPosCLM (b δ : ℝ) :
    (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L regInvPosCLM b δ ∘L
      (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap = regInvNegCLM b δ := by
  let e := (reflectL2 b).toContinuousLinearEquiv.conjContinuousAlgEquiv
  have hconj : e (indefIntPosCLM 0 b + (δ : ℂ) • 1) = indefIntNegCLM 0 b + (δ : ℂ) • 1 := by
    rw [map_add, map_smul, map_one, show e (indefIntPosCLM 0 b) = indefIntNegCLM 0 b from
      reflectL2_conj_indefIntPosCLM b]
  change e (Ring.inverse (indefIntPosCLM 0 b + (δ : ℂ) • 1)) =
    Ring.inverse (indefIntNegCLM 0 b + (δ : ℂ) • 1)
  by_cases hδ : δ = 0
  · subst hδ; simp only [Complex.ofReal_zero, zero_smul, add_zero] at hconj ⊢
    rcases le_or_gt b 0 with hb | hb
    · have : Subsingleton (intervalL2 0 b) := ⟨fun f g ↦ Lp.ext <| by
        have hz : intervalMeasure 0 b = 0 := by
          rw [intervalMeasure_def, Ioo_eq_empty (not_lt.mpr hb), Measure.restrict_empty]
        change (f : ℝ → ℂ) =ᵐ[intervalMeasure 0 b] g
        rw [Filter.EventuallyEq, hz, ae_zero]
        exact Filter.eventually_bot⟩
      exact Subsingleton.elim _ _
    · have h0_pos : ¬IsUnit (indefIntPosCLM 0 b) := fun hu ↦ by
        have hmem : (0 : ℂ) ∈ spectrum ℂ (indefIntPosCLM 0 b) := by
          rw [spectrum_indefIntPosCLM hb]; exact mem_singleton 0
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub] at hmem
        exact hmem hu.neg
      have h0_neg : ¬IsUnit (indefIntNegCLM 0 b) := by
        rw [← hconj]; exact fun hu ↦ h0_pos ((isUnit_map_iff e (indefIntPosCLM 0 b)).mp hu)
      rw [Ring.inverse_non_unit _ h0_pos, Ring.inverse_non_unit _ h0_neg, map_zero]
  · rw [← hconj, ← (isUnit_indefIntPosCLM_add_smul_one 0 b
      (Complex.ofReal_ne_zero.mpr hδ)).map_ringInverse e]

/-- Spectrum of $(\mathcal{J}^+ + \delta I)^{-1}$ for $0 < b$ and $0 < \delta$. -/
@[simp, grind =]
theorem spectrum_regInvPosCLM {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    spectrum ℂ (regInvPosCLM b δ) = {(δ⁻¹ : ℂ)} := by
  have hTU : spectrum ℂ (indefIntPosCLM 0 b + (δ : ℂ) • 1) ⊆ {z : ℂ | z ≠ 0} := by
    rw [spectrum_indefIntPosCLM_add_smul_one hb, singleton_subset_iff, Set.mem_ofPred_eq]
    exact Complex.ofReal_ne_zero.mpr hδ.ne'
  have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  rw [regInvPosCLM, ← (ContinuousLinearMap.holoCalc_inv hopen hTU (by simp)).2,
    ContinuousLinearMap.spectrum_holoCalc hopen hTU differentiableOn_inv,
    spectrum_indefIntPosCLM_add_smul_one hb, Set.image_singleton]

/-- Spectrum of $(\mathcal{J}^- + \delta I)^{-1}$ for $0 < b$ and $0 < \delta$. -/
@[simp, grind =]
theorem spectrum_regInvNegCLM {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    spectrum ℂ (regInvNegCLM b δ) = {(δ⁻¹ : ℂ)} := by
  let R := (reflectL2 b).toContinuousLinearEquiv
  have heq : R.conjContinuousAlgEquiv (regInvPosCLM b δ) = regInvNegCLM b δ :=
    reflectL2_conj_regInvPosCLM b δ
  rw [← heq]
  exact (AlgEquiv.spectrum_eq R.conjContinuousAlgEquiv.toAlgEquiv (regInvPosCLM b δ)).trans
    (spectrum_regInvPosCLM hb hδ)

/-- Operator norm bound $\|(\mathcal{J}^+ + \delta I)^{-1}\| \le \delta^{-1}$ for $0 \le b$,
$0 < \delta$. -/
theorem norm_regInvPosCLM_le {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) :
    ‖regInvPosCLM b δ‖ ≤ δ⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun g ↦ ?_
  have hmul := mul_norm_le_norm_indefIntPosCLM_add_smul_one hb δ (regInvPosCLM b δ g)
  have heq : (indefIntPosCLM 0 b + (δ : ℂ) • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b))
      (regInvPosCLM b δ g) = g := by
    change ((indefIntPosCLM 0 b + (δ : ℂ) • 1) * regInvPosCLM b δ) g = g
    rw [add_mul_regInvPosCLM hδ.ne']; rfl
  rw [heq] at hmul; rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]; exact hmul

/-- Operator norm bound $\|(\mathcal{J}^- + \delta I)^{-1}\| \le \delta^{-1}$ for $0 \le b$,
$0 < \delta$. -/
theorem norm_regInvNegCLM_le {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) :
    ‖regInvNegCLM b δ‖ ≤ δ⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun g ↦ ?_
  rw [← reflectL2_conj_regInvPosCLM b δ]
  change ‖reflectL2 b (regInvPosCLM b δ (reflectL2 b g))‖ ≤ δ⁻¹ * ‖g‖
  rw [(reflectL2 b).norm_map]
  exact ((regInvPosCLM b δ).le_opNorm _).trans <| by
    rw [(reflectL2 b).norm_map]
    exact mul_le_mul_of_nonneg_right (norm_regInvPosCLM_le hb hδ) (norm_nonneg g)

/-- Accretivity of $(\mathcal{J}^+ + \delta I)^{-1}$: $\mathrm{Re}\langle g, (\mathcal{J}^+ +
\delta I)^{-1} g\rangle_{\mathbb{C}} \ge 0$. -/
theorem re_inner_regInvPosCLM_nonneg {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (g : intervalL2 0 b) :
    0 ≤ Complex.re ⟪g, regInvPosCLM b δ g⟫_ℂ := by
  let u := regInvPosCLM b δ g
  have heq : (indefIntPosCLM 0 b + (δ : ℂ) • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b)) u = g := by
    change ((indefIntPosCLM 0 b + (δ : ℂ) • 1) * regInvPosCLM b δ) g = g
    rw [add_mul_regInvPosCLM hδ.ne']; rfl
  change 0 ≤ Complex.re ⟪g, u⟫_ℂ
  rw [← heq, ← inner_conj_symm, Complex.conj_re]
  exact le_trans (by positivity) (re_inner_indefIntPosCLM_add_smul_id_ge hb δ u)

/-- Accretivity of $(\mathcal{J}^- + \delta I)^{-1}$: $\mathrm{Re}\langle g, (\mathcal{J}^- +
\delta I)^{-1} g\rangle_{\mathbb{C}} \ge 0$. -/
theorem re_inner_regInvNegCLM_nonneg {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (g : intervalL2 0 b) :
    0 ≤ Complex.re ⟪g, regInvNegCLM b δ g⟫_ℂ := by
  rw [← reflectL2_conj_regInvPosCLM b δ]
  change 0 ≤ Complex.re ⟪g, reflectL2 b (regInvPosCLM b δ (reflectL2 b g))⟫_ℂ
  have hg : g = reflectL2 b (reflectL2 b g) := (reflectL2_reflectL2 b g).symm
  nth_rw 1 [hg]
  rw [(reflectL2 b).inner_map_map]
  exact re_inner_regInvPosCLM_nonneg hb hδ (reflectL2 b g)

/-- Riesz–Dunford operational calculus evaluation $\widehat{f^+}(i / (\mathcal{J}^+ + \delta I))$
on the open upper half-plane $\{\mathrm{Im}\,z > 0\}$. -/
def regFourierOpPos (b δ : ℝ) (f : ℝ → ℂ) : intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.im} (halfLineFourierPos f)
    (Complex.I • regInvPosCLM b δ)

/-- Riesz–Dunford operational calculus evaluation $\widehat{f^-}(-i / (\mathcal{J}^- + \delta I))$
on the open lower half-plane $\{\mathrm{Im}\,z < 0\}$. -/
def regFourierOpNeg (b δ : ℝ) (f : ℝ → ℂ) : intervalL2 0 b →L[ℂ] intervalL2 0 b :=
  ContinuousLinearMap.holoCalc {z : ℂ | z.im < 0} (halfLineFourierNeg f)
    ((-Complex.I) • regInvNegCLM b δ)

theorem regFourierOpPos_def (b δ : ℝ) (f : ℝ → ℂ) :
    regFourierOpPos b δ f = ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.im}
      (halfLineFourierPos f) (Complex.I • regInvPosCLM b δ) := rfl

theorem regFourierOpNeg_def (b δ : ℝ) (f : ℝ → ℂ) :
    regFourierOpNeg b δ f = ContinuousLinearMap.holoCalc {z : ℂ | z.im < 0}
      (halfLineFourierNeg f) ((-Complex.I) • regInvNegCLM b δ) := rfl

private lemma spectrum_smul_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c z₀ : ℂ) (T : E →L[ℂ] E) (hT : spectrum ℂ T = {z₀}) :
    spectrum ℂ (c • T) = {c * z₀} := by
  have hs := ContinuousLinearMap.holoCalc_smul (univ : Set ℂ) c id T
  rw [ContinuousLinearMap.holoCalc_id isOpen_univ (subset_univ _)] at hs
  rw [← hs, ContinuousLinearMap.spectrum_holoCalc isOpen_univ (subset_univ _)
    (φ := fun z : ℂ ↦ c * id z)
    ((differentiable_const c).mul differentiable_id).differentiableOn, hT, Set.image_singleton]
  rfl

/-- Conjugating `regFourierOpPos b δ f` by `reflectL2 b` yields `regFourierOpNeg b δ f`. -/
theorem reflectL2_conj_regFourierOpPos (b δ : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    (reflectL2 b).toContinuousLinearEquiv.toContinuousLinearMap ∘L regFourierOpPos b δ f ∘L
      (reflectL2 b).symm.toContinuousLinearEquiv.toContinuousLinearMap =
        regFourierOpNeg b δ f := by
  let R := (reflectL2 b).toContinuousLinearEquiv
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let V : Set ℂ := {z : ℂ | z.im < 0}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hV : IsOpen V := isOpen_lt Complex.continuous_im continuous_const
  have hTU : spectrum ℂ (Complex.I • regInvPosCLM b δ) ⊆ U := by
    rw [spectrum_smul_singleton Complex.I _ _ (spectrum_regInvPosCLM hb hδ),
      singleton_subset_iff, Set.mem_ofPred_eq]
    simp [inv_pos.mpr hδ]
  have hTV : spectrum ℂ ((-Complex.I) • regInvNegCLM b δ) ⊆ V := by
    rw [spectrum_smul_singleton (-Complex.I) _ _ (spectrum_regInvNegCLM hb hδ),
      singleton_subset_iff, Set.mem_ofPred_eq]
    simp [inv_pos.mpr hδ]
  have hconj_op : R.toContinuousLinearMap ∘L (Complex.I • regInvPosCLM b δ) ∘L
      R.symm.toContinuousLinearMap = Complex.I • regInvNegCLM b δ := by
    ext1 g; simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]; congr 1
    exact DFunLike.congr_fun (reflectL2_conj_regInvPosCLM b δ) g
  have hF_pos := differentiableOn_halfLineFourierPos_of_memLp hf
  change R.toContinuousLinearMap ∘L
      ContinuousLinearMap.holoCalc U (halfLineFourierPos f) (Complex.I • regInvPosCLM b δ) ∘L
      R.symm.toContinuousLinearMap = regFourierOpNeg b δ f
  rw [← ContinuousLinearMap.holoCalc_conj R hU hTU hF_pos, hconj_op]
  have hcomp := ContinuousLinearMap.holoCalc_comp (T := (-Complex.I) • regInvNegCLM b δ)
    hV hU hTV differentiable_neg.differentiableOn
    (fun z hz ↦ by rw [Set.mem_ofPred_eq] at hz ⊢; simpa using hz) hF_pos
  have hhol_neg : ContinuousLinearMap.holoCalc V (fun z : ℂ ↦ -z)
      ((-Complex.I) • regInvNegCLM b δ) = Complex.I • regInvNegCLM b δ := by
    have hs := ContinuousLinearMap.holoCalc_smul V (-1 : ℂ) id ((-Complex.I) • regInvNegCLM b δ)
    rw [ContinuousLinearMap.holoCalc_id hV hTV] at hs
    simpa [smul_smul] using hs
  rw [← hhol_neg, ← hcomp.2, regFourierOpNeg_def]
  exact ContinuousLinearMap.holoCalc_congr hV hTV fun z _ ↦
    (halfLineFourierNeg_eq_halfLineFourierPos_neg f z).symm

end Papers.arxiv_1809_05607

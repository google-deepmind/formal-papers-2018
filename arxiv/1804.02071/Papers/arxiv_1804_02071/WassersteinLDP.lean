module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Liming Wu, "Large deviations for
   empirical measures of mean-field Gibbs measures", arXiv:1804.02071,
   https://arxiv.org/abs/1804.02071, DOI: https://doi.org/10.1016/j.spa.2019.01.008. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.LargeDeviations.SanovWasserstein
public import Papers.arxiv_1804_02071.Defs
public import Papers.arxiv_1804_02071.Examples
public import Papers.arxiv_1804_02071.MainTheorem
import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# $L^p$-Wasserstein Large Deviation Principle for Mean-Field Gibbs Empirical Measures

Formalization of Proposition 3.8, Theorem 2.8 (Eqs. (2.16)–(2.17)), Section 3.5
(Eqs. (3.31)–(3.34)), and non-vacuous joint instantiations for the 3D Coulomb and 2D Dyson
logarithmic gases under Gaussian confinement (`1 ≤ p < 2`) from Wei Liu and Liming Wu,
*Large deviations for empirical measures of mean-field Gibbs measures*
(`arXiv:1804.02071v2`, `main.tex:366–378`, `735–768`).

## Main declarations

- `wassersteinPiEmpiricalLaw`, `wassersteinGibbsEmpiricalLaw`, `wassersteinGibbsRateFunction`:
  empirical-measure laws in `TauCeti.WassersteinSpace p S` under `α^{⊗ n}` and `P_n`, and the
  restricted rate functional `I_W ∘ WassersteinSpace.toProbabilityMeasure`.
- `smulInteraction`, `interactionHypothesisA1_smul`: scaling `(W^{(k)})` by `b > 0` preserves
  Assumption `(A1)`.
- `hasLDP_wassersteinEmpiricalMeasure_sanov_of_iIndepFun_iff`,
  `hasLDP_wassersteinEmpiricalMeasure_sanov_of_iIndepFun_iff_forall`,
  `hasLDP_wassersteinPiEmpiricalLaw_sanov_iff`: Proposition 3.8.
- `gibbsEmpiricalLaw_wasserstein_compl_le`, `isExponentiallyTight_wassersteinGibbsEmpiricalLaw`:
  Hölder inequality (Eq. (3.31)) and exponential tightness in `W_p`.
- `hasLDP_wassersteinGibbsEmpiricalLaw`, `hasLDP_wassersteinGibbsEmpiricalLaw_natInvSpeed`,
  `hasLDP_rawWassersteinGibbsEmpiricalLaw_natInvSpeed`: **Theorem 2.8** via
  inverse contraction from the weak-topology LDP.
- `hasLDP_wassersteinGibbsEmpiricalLaw_coulomb3D`,
  `hasLDP_wassersteinGibbsEmpiricalLaw_dysonLog2D`: joint non-vacuous instantiations on `ℝ^3` and
  `ℝ^2` for `1 ≤ p < 2`.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Sections 2.2 & 3.5):
- Proposition 3.8 (`main.tex:737–740`):
  `hasLDP_wassersteinEmpiricalMeasure_sanov_of_iIndepFun_iff`,
  `hasLDP_wassersteinPiEmpiricalLaw_sanov_iff`.
- Theorem 2.8 (Eqs. (2.16)–(2.17), `main.tex:366–378`) and Section 3.5 (Eqs. (3.31)–(3.34),
  `main.tex:742–768`): `gibbsEmpiricalLaw_wasserstein_compl_le`,
  `isExponentiallyTight_wassersteinGibbsEmpiricalLaw`, `hasLDP_wassersteinGibbsEmpiricalLaw`,
  `hasLDP_wassersteinGibbsEmpiricalLaw_natInvSpeed`,
  `hasLDP_rawWassersteinGibbsEmpiricalLaw_natInvSpeed`.
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory.WassersteinSanov

/-! ### 1. Wasserstein Empirical Laws, Restricted Rate Functional, and Scaling of `(A1)` -/

section DefinitionsAndScaling

/-- Law of the `n`-particle empirical measure in `TauCeti.WassersteinSpace p S` under `α^{⊗ n}`,
indexed on `{n : ℕ // N ≤ n}`. -/
def wassersteinPiEmpiricalLaw {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (n : {n : ℕ // N ≤ n}) : Measure (WassersteinSpace p S) :=
  if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
    (Measure.pi fun _ : Fin n.1 ↦ α).map (wassersteinEmpiricalMeasureOfFintype (p := p))
  else 0

/-- Definitional formula for `wassersteinPiEmpiricalLaw`. -/
theorem wassersteinPiEmpiricalLaw_def {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (n : {n : ℕ // N ≤ n}) :
    wassersteinPiEmpiricalLaw p N α n =
      if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
        (Measure.pi fun _ : Fin n.1 ↦ α).map (wassersteinEmpiricalMeasureOfFintype (p := p))
      else 0 := by rfl

/-- Unfolding `wassersteinPiEmpiricalLaw` when `n.1` is nonzero. -/
@[simp] theorem wassersteinPiEmpiricalLaw_eq_map {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (n : {n : ℕ // N ≤ n}) [NeZero n.1] :
    wassersteinPiEmpiricalLaw p N α n =
      (Measure.pi fun _ : Fin n.1 ↦ α).map (wassersteinEmpiricalMeasureOfFintype (p := p)) := by
  simp [wassersteinPiEmpiricalLaw, Nat.pos_of_ne_zero (NeZero.ne n.1)]

/-- Law of the `n`-particle empirical measure in `TauCeti.WassersteinSpace p S` under `P_n`,
indexed on `{n : ℕ // N ≤ n}`. -/
def wassersteinGibbsEmpiricalLaw {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (W : InteractionFamily S N) (n : {n : ℕ // N ≤ n}) : Measure (WassersteinSpace p S) :=
  if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
    (gibbsMeasure α W n.1).map (wassersteinEmpiricalMeasureOfFintype (p := p))
  else 0

/-- Definitional formula for `wassersteinGibbsEmpiricalLaw`. -/
theorem wassersteinGibbsEmpiricalLaw_def {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (W : InteractionFamily S N) (n : {n : ℕ // N ≤ n}) :
    wassersteinGibbsEmpiricalLaw p N α W n =
      if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
        (gibbsMeasure α W n.1).map (wassersteinEmpiricalMeasureOfFintype (p := p))
      else 0 := by rfl

/-- Unfolding `wassersteinGibbsEmpiricalLaw` when `n.1` is nonzero. -/
@[simp] theorem wassersteinGibbsEmpiricalLaw_eq_map {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (W : InteractionFamily S N) (n : {n : ℕ // N ≤ n}) [NeZero n.1] :
    wassersteinGibbsEmpiricalLaw p N α W n =
      (gibbsMeasure α W n.1).map (wassersteinEmpiricalMeasureOfFintype (p := p)) := by
  simp [wassersteinGibbsEmpiricalLaw, Nat.pos_of_ne_zero (NeZero.ne n.1)]

/-- Pushing `wassersteinGibbsEmpiricalLaw` forward along `WassersteinSpace.toProbabilityMeasure`
recovers `gibbsEmpiricalLaw`. -/
theorem map_toProbabilityMeasure_wassersteinGibbsEmpiricalLaw {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (p : ℝ≥0∞) (N : ℕ) (α : Measure S)
    (W : InteractionFamily S N) (n : {n : ℕ // N ≤ n}) :
    (wassersteinGibbsEmpiricalLaw p N α W n).map WassersteinSpace.toProbabilityMeasure =
      gibbsEmpiricalLaw α W n := by
  by_cases hn : 0 < n.1
  · let : NeZero n.1 := ⟨hn.ne'⟩
    rw [wassersteinGibbsEmpiricalLaw_eq_map, gibbsEmpiricalLaw_eq_map,
      map_toProbabilityMeasure_wassersteinEmpiricalMeasureOfFintype]
  · simp [wassersteinGibbsEmpiricalLaw, gibbsEmpiricalLaw_def, hn]

/-- Restricted Gibbs rate functional `I_W` on `TauCeti.WassersteinSpace p S` (Eq. (2.12) in
Theorem 2.8, `main.tex:377`). -/
def wassersteinGibbsRateFunction {S : Type*} [MeasurableSpace S] [PseudoEMetricSpace S]
    (p : ℝ≥0∞) {N : ℕ} (α : ProbabilityMeasure S) (W : InteractionFamily S N)
    (ν : WassersteinSpace p S) : ℝ≥0∞ :=
  gibbsRateFunction α W (ν : ProbabilityMeasure S)

/-- Definitional formula for `wassersteinGibbsRateFunction`. -/
theorem wassersteinGibbsRateFunction_def {S : Type*} [MeasurableSpace S] [PseudoEMetricSpace S]
    (p : ℝ≥0∞) {N : ℕ} (α : ProbabilityMeasure S) (W : InteractionFamily S N) :
    wassersteinGibbsRateFunction p α W =
      gibbsRateFunction α W ∘ WassersteinSpace.toProbabilityMeasure := by rfl

/-- Pointwise evaluation of `wassersteinGibbsRateFunction`. -/
@[simp] theorem wassersteinGibbsRateFunction_apply {S : Type*} [MeasurableSpace S]
    [PseudoEMetricSpace S] (p : ℝ≥0∞) {N : ℕ} (α : ProbabilityMeasure S)
    (W : InteractionFamily S N) (ν : WassersteinSpace p S) :
    wassersteinGibbsRateFunction p α W ν = gibbsRateFunction α W (ν : ProbabilityMeasure S) := by
  rfl

/-- Scalar multiple `b * W` of an interaction family (`main.tex:746–756`). -/
def smulInteraction (b : ℝ) {S : Type*} {N : ℕ} (W : InteractionFamily S N) :
    InteractionFamily S N :=
  fun k y ↦ (b : EReal) * W k y

/-- Definitional formula for `smulInteraction`. -/
theorem smulInteraction_def (b : ℝ) {S : Type*} {N : ℕ} (W : InteractionFamily S N) :
    smulInteraction b W = fun k y ↦ (b : EReal) * W k y := by rfl

/-- Pointwise evaluation of `smulInteraction`. -/
@[simp] theorem smulInteraction_apply (b : ℝ) {S : Type*} {N : ℕ} (W : InteractionFamily S N)
    (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    smulInteraction b W k y = (b : EReal) * W k y := by rfl

private lemma ereal_coe_pos_mul_ne_bot {b : ℝ} (hb : 0 < b) {z : EReal} (hz : z ≠ ⊥) :
    (b : EReal) * z ≠ ⊥ := by
  cases z with
  | bot => exact (hz rfl).elim
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hb]; simp

private lemma ereal_coe_pos_mul_add {b : ℝ} (hb : 0 < b) {u v : EReal}
    (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    (b : EReal) * (u + v) = (b : EReal) * u + (b : EReal) * v := by
  cases u with
  | bot => exact (hu rfl).elim
  | coe r =>
    cases v with
    | bot => exact (hv rfl).elim
    | coe s => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, mul_add]
    | top => rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hb, ← EReal.coe_mul,
        EReal.coe_add_top]
  | top =>
    cases v with
    | bot => exact (hv rfl).elim
    | coe s => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hb, ← EReal.coe_mul,
        EReal.top_add_coe]
    | top => rw [EReal.top_add_top, EReal.coe_mul_top_of_pos hb, EReal.top_add_top]

private lemma finset_sum_ne_bot' {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma ereal_coe_pos_mul_finset_sum {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 0 < b)
    {f : ι → EReal} (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (b : EReal) * ∑ i ∈ s, f i = ∑ i ∈ s, (b : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf_t : ∀ i ∈ t, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ereal_coe_pos_mul_add hb (hf a (Finset.mem_insert_self a t)) (finset_sum_ne_bot' t hf_t),
      ih hf_t]

private lemma potPos_smulInteraction {S : Type*} {N : ℕ} {W : InteractionFamily S N}
    (hW_bot : ∀ k y, W k y ≠ ⊥) {b : ℝ} (hb : 0 < b) (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    potPos (smulInteraction b W k) y = ENNReal.ofReal b * potPos (W k) y := by
  cases hval : W k y with
  | bot => exact (hW_bot k y hval).elim
  | coe r =>
    have hm : smulInteraction b W k y = ((b * r : ℝ) : EReal) := by
      rw [smulInteraction_apply, hval, ← EReal.coe_mul]
    rw [potPos_of_eq_coe hm, potPos_of_eq_coe hval, ← ENNReal.ofReal_mul hb.le,
      mul_max_of_nonneg _ _ hb.le, mul_zero]
  | top =>
    simp [potPos_def, hval, EReal.coe_mul_top_of_pos hb, EReal.toENNReal_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hb).ne']

private lemma potNeg_smulInteraction {S : Type*} {N : ℕ} {W : InteractionFamily S N}
    {b : ℝ} (hb : 0 < b) (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    potNeg (smulInteraction b W k) y = b * potNeg (W k) y := by
  cases hval : W k y with
  | bot =>
    simp [potNeg_def, hval, EReal.coe_mul_bot_of_pos hb]
  | coe r =>
    have hm : smulInteraction b W k y = ((b * r : ℝ) : EReal) := by
      rw [smulInteraction_apply, hval, ← EReal.coe_mul]
    rw [potNeg_of_eq_coe hm, potNeg_of_eq_coe hval, show -(b * r) = b * (-r) by ring,
      mul_max_of_nonneg _ _ hb.le, mul_zero]
  | top =>
    simp [potNeg_def, hval, EReal.coe_mul_top_of_pos hb]

/-- Scaling an interaction family by any positive constant `b > 0` preserves `(A1)`. -/
theorem interactionHypothesisA1_smul {S : Type*} [MeasurableSpace S] {N : ℕ}
    {α : ProbabilityMeasure S} {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    {b : ℝ} (hb : 0 < b) : InteractionHypothesisA1 α (smulInteraction b W) where
  ne_bot k y := ereal_coe_pos_mul_ne_bot hb (hA1.ne_bot k y)
  symmetric k := isSymmetricKernel_iff.2 fun σ y ↦ by
    simp only [smulInteraction_apply]
    rw [isSymmetricKernel_iff.1 (hA1.symmetric k) σ y]
  measurable k := measurable_const.mul (hA1.measurable k)
  exists_finite_pos_entropy := by
    obtain ⟨ν, hkl, hpos⟩ := hA1.exists_finite_pos_entropy
    refine ⟨ν, hkl, fun k ↦ ?_⟩
    simp_rw [potPos_smulInteraction hA1.ne_bot hb k]
    rw [lintegral_const_mul _ (measurable_potPos (hA1.measurable k))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hpos k)
  exp_integrable_neg k lam hlam := by
    simp_rw [potNeg_smulInteraction hb k, ← mul_assoc]
    exact hA1.exp_integrable_neg k (lam * b) (mul_pos hlam hb)

private lemma interactionUStatSum_smulInteraction {S : Type*} {N : ℕ}
    (W : InteractionFamily S N) (hW_bot : ∀ k y, W k y ≠ ⊥) {b : ℝ} (hb : 0 < b)
    {n : ℕ} (x : Fin n → S) :
    interactionUStatSum (smulInteraction b W) x = (b : EReal) * interactionUStatSum W x := by
  rw [interactionUStatSum_def, interactionUStatSum_def,
    ereal_coe_pos_mul_finset_sum _ hb fun k _ ↦ erealUStat_ne_bot (hW_bot k) x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [erealUStat_def, erealUStat_def]
  simp_rw [smulInteraction_apply]
  rw [← ereal_coe_pos_mul_finset_sum Finset.univ hb
      (f := fun e : Fin k.1 ↪ Fin n ↦ W k (x ∘ e)) (fun e _ ↦ hW_bot k (x ∘ e)),
    mul_left_comm]

private lemma ereal_exp_neg_mul_rpow {S : Type*} {N n : ℕ} (hn_pos : 0 < n)
    {W : InteractionFamily S N} (hW_bot : ∀ k y, W k y ≠ ⊥) {b : ℝ} (hb : 0 < b)
    (x : Fin n → S) :
    EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) ^ b =
      EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum (smulInteraction b W) x) := by
  rw [interactionUStatSum_smulInteraction W hW_bot hb x]
  cases hval : interactionUStatSum W x with
  | bot => exact (interactionUStatSum_ne_bot hW_bot x hval).elim
  | coe u =>
    have h1 : -((n : ℝ) : EReal) * (u : EReal) = ((-(n : ℝ) * u : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_mul]
    have h2 : -((n : ℝ) : EReal) * ((b : EReal) * (u : EReal)) =
        ((-(n : ℝ) * (b * u) : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul]
    rw [h1, h2, EReal.exp_coe, EReal.exp_coe, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul]
    congr 2
    ring
  | top =>
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    rw [neg_mul, neg_mul, EReal.coe_mul_top_of_pos hb, EReal.coe_mul_top_of_pos hn_r,
      EReal.neg_top, EReal.exp_bot, ENNReal.zero_rpow_of_pos hb]

end DefinitionsAndScaling

/-! ### 2. Proposition 3.8: Sanov's Theorem in the $L^p$-Wasserstein Topology -/

section WassersteinSanov

private lemma map_wassersteinEmpiricalMeasure_eq_map_pi_real {S Ω : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace Ω]
    {p : ℝ} {P : Measure Ω} {X : ℕ → Ω → S} {α : ProbabilityMeasure S}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (α : Measure S) P) (n : ℕ) :
    P.map (fun ω ↦ wassersteinEmpiricalMeasure (p := ENNReal.ofReal p) (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (α : Measure S)).map
        (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p)) := by
  have h_eq : (fun ω ↦ wassersteinEmpiricalMeasure (p := ENNReal.ofReal p) (fun k ↦ X k ω) n) =
      wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p) ∘
        fun ω (i : Fin (n + 1)) ↦ X i ω :=
    funext fun ω ↦ wassersteinEmpiricalMeasure_def (fun k ↦ X k ω) n
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    measurable_wassersteinEmpiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]

/-- **Proposition 3.8 (`main.tex:737–740`)** for i.i.d. random variables
(`∃ x₀` exponential-moment form): Sanov's LDP holds in `(WassersteinSpace (ENNReal.ofReal p) S)`
with good rate `H(· | α)` if and only if Eq. (2.17) holds for some basepoint `x₀ ∈ S`. -/
theorem hasLDP_wassersteinEmpiricalMeasure_sanov_of_iIndepFun_iff {S Ω : Type*}
    [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (p : ℝ) [Fact (1 ≤ p)] {P : Measure Ω}
    {X : ℕ → Ω → S} {α : ProbabilityMeasure S} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (α : Measure S) P) :
    (IsGoodRateFunction (wassersteinSanovRate (p := ENNReal.ofReal p) α) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦
          wassersteinEmpiricalMeasure (p := ENNReal.ofReal p) (fun k ↦ X k ω) n))
        (wassersteinSanovRate (p := ENNReal.ofReal p) α)) ↔
      ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
        ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞ := by
  have hp0 : 0 ≤ p := zero_le_one.trans (Fact.out : 1 ≤ p)
  have hfun : (fun n : ℕ ↦ P.map (fun ω ↦
        wassersteinEmpiricalMeasure (p := ENNReal.ofReal p) (fun k ↦ X k ω) n)) =
      fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (α : Measure S)).map
        (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p)) :=
    funext fun n ↦ map_wassersteinEmpiricalMeasure_eq_map_pi_real hind hX n
  rw [hfun, hasLDP_wassersteinEmpiricalMeasure_ofReal_iff p α,
    ← exists_exp_dist_rpow_lintegral_lt_top_iff_forall α hp0]

/-- **Proposition 3.8 (`main.tex:737–740`)**, basepoint-universal (`∀ x₀`) form. -/
theorem hasLDP_wassersteinEmpiricalMeasure_sanov_of_iIndepFun_iff_forall {S Ω : Type*}
    [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (p : ℝ) [Fact (1 ≤ p)] {P : Measure Ω}
    {X : ℕ → Ω → S} {α : ProbabilityMeasure S} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (α : Measure S) P) :
    (IsGoodRateFunction (wassersteinSanovRate (p := ENNReal.ofReal p) α) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦
          wassersteinEmpiricalMeasure (p := ENNReal.ofReal p) (fun k ↦ X k ω) n))
        (wassersteinSanovRate (p := ENNReal.ofReal p) α)) ↔
      ∀ (x₀ : S) (lam : ℝ), 0 < lam →
        ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞ := by
  have hp0 : 0 ≤ p := zero_le_one.trans (Fact.out : 1 ≤ p)
  rw [hasLDP_wassersteinEmpiricalMeasure_sanov_of_iIndepFun_iff p hind hX,
    exists_exp_dist_rpow_lintegral_lt_top_iff_forall α hp0]

/-- Reindexing of `wassersteinPiEmpiricalLaw` from `{n : ℕ // N ≤ n}` at `gibbsSpeed N` to
`ℕ`-indexed `n + 1` at `(n + 1)⁻¹`. -/
private lemma map_wassersteinPiEmpiricalLaw_eq_succ {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (p : ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N)
    (α : Measure S) [IsProbabilityMeasure α] (A : Set (WassersteinSpace p S)) :
    map (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
        ENNReal.log (wassersteinPiEmpiricalLaw p N α n A)) atTop =
      map (fun m : ℕ ↦ (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (m + 1) ↦ α).map
          (wassersteinEmpiricalMeasureOfFintype (p := p))) A)) atTop := by
  have hsub : map (fun n : {n : ℕ // N ≤ n} ↦ n.1 - 1) atTop = atTop := by
    have : Nonempty {n : ℕ // N ≤ n} := ⟨⟨N, le_rfl⟩⟩
    ext s
    simp only [mem_map, mem_atTop_sets]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, fun m hm ↦ by
        simpa using ha ⟨m + 1, a.2.trans (by omega)⟩ (show a.1 ≤ m + 1 by omega)⟩,
      fun ⟨M, hM⟩ ↦ ⟨⟨max N (M + 1), le_max_left _ _⟩, fun b hb ↦
        hM (b.1 - 1) (by have := (le_max_right N (M + 1)).trans hb; omega)⟩⟩
  rw [← hsub, map_map]
  congr 1
  ext n
  let : NeZero n.1 := ⟨by have := n.2; omega⟩
  let e : Fin ((n.1 - 1) + 1) ≃ Fin n.1 := finCongr (by have := n.2; omega)
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n.1 ↦ α) e
  have hcomp : wassersteinEmpiricalMeasureOfFintype (p := p) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n.1 ↦ S) e) =
      wassersteinEmpiricalMeasureOfFintype (p := p) := by
    ext x : 1
    apply WassersteinSpace.ext
    rw [Function.comp_apply, coe_wassersteinEmpiricalMeasureOfFintype,
      coe_wassersteinEmpiricalMeasureOfFintype]
    exact empiricalMeasureOfFintype_comp_equiv e.symm x
  have hlaw : wassersteinPiEmpiricalLaw p N α n =
      (Measure.pi fun _ : Fin ((n.1 - 1) + 1) ↦ α).map
        (wassersteinEmpiricalMeasureOfFintype (p := p)) := by
    rw [wassersteinPiEmpiricalLaw_eq_map, ← hmp.map_eq,
      Measure.map_map measurable_wassersteinEmpiricalMeasureOfFintype hmp.measurable]
    exact congrArg (Measure.map · _) hcomp
  simp only [comp_apply, hlaw, gibbsSpeed_apply]
  rw [show (((n.1 - 1 : ℕ) : ℝ≥0) + 1) = (n.1 : ℝ≥0) by exact_mod_cast (by have := n.2; omega)]

/-- **Proposition 3.8** on `{n : ℕ // N ≤ n}` at speed `gibbsSpeed N`. -/
theorem hasLDP_wassersteinPiEmpiricalLaw_sanov_iff {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (p : ℝ) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 1 ≤ N) (α : ProbabilityMeasure S) :
    (IsGoodRateFunction (wassersteinSanovRate (p := ENNReal.ofReal p) α) ∧
      HasLDP atTop (gibbsSpeed N) (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S))
        (wassersteinSanovRate (p := ENNReal.ofReal p) α)) ↔
      ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
        ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞ := by
  have hp0 : 0 ≤ p := zero_le_one.trans (Fact.out : 1 ≤ p)
  have hldp_eq :
      HasLDP atTop (gibbsSpeed N) (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S))
          (wassersteinSanovRate (p := ENNReal.ofReal p) α) ↔
        HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
          (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (α : Measure S)).map
            (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p)))
          (wassersteinSanovRate (p := ENNReal.ofReal p) α) := by
    simp only [hasLDP_iff_sInf_image, liminf, limsup,
      map_wassersteinPiEmpiricalLaw_eq_succ (ENNReal.ofReal p) hN (α : Measure S)]
  rw [hldp_eq, hasLDP_wassersteinEmpiricalMeasure_ofReal_iff p α,
    ← exists_exp_dist_rpow_lintegral_lt_top_iff_forall α hp0]

/-- Exponential tightness of `wassersteinPiEmpiricalLaw` at speed `gibbsSpeed N` under
Eq. (2.17). -/
theorem isExponentiallyTight_wassersteinPiEmpiricalLaw {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (p : ℝ) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 1 ≤ N) (α : ProbabilityMeasure S)
    (hexp : ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞) :
    IsExponentiallyTight atTop (gibbsSpeed N)
      (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S)) := by
  have ht := isExponentiallyTight_wassersteinEmpiricalMeasure_ofReal p hexp
  rw [isExponentiallyTight_def] at ht ⊢
  intro M
  obtain ⟨K, hK_comp, hK_lim⟩ := ht M
  refine ⟨K, hK_comp, ?_⟩
  simpa only [limsup,
    map_wassersteinPiEmpiricalLaw_eq_succ (ENNReal.ofReal p) hN (α : Measure S) Kᶜ] using hK_lim

end WassersteinSanov

/-! ### 3. Theorem 2.8: Wasserstein LDP for Mean-Field Gibbs Measures -/

section WassersteinGibbsLDP

/-- **Hölder bound Eq. (3.31) (`main.tex:744–748`)** for the complement of a compact set `K` in
`TauCeti.WassersteinSpace (ENNReal.ofReal p) S` with conjugate exponents `a, b ∈ (1, ∞)`. -/
theorem gibbsEmpiricalLaw_wasserstein_compl_le {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (p : ℝ) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W) {a b : ℝ} (hab : a.HolderConjugate b)
    {K : Set (WassersteinSpace (ENNReal.ofReal p) S)} (hK : IsCompact K)
    (n : {n : ℕ // N ≤ n}) :
    wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W n Kᶜ ≤
      (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ *
        (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) n Kᶜ) ^ a⁻¹ *
        (gibbsPartitionFun (α : Measure S) (smulInteraction b W) n.1) ^ b⁻¹ := by
  have hn_pos : 0 < n.1 := (by omega : 0 < N).trans_le n.2
  let : NeZero n.1 := ⟨hn_pos.ne'⟩
  have hZ0 := gibbsPartitionFun_ne_zero hA1 n.1
  have hZtop := gibbsPartitionFun_ne_top_of_le hN hA1 n.2
  have : BorelSpace (WassersteinSpace (ENNReal.ofReal p) S) :=
    WassersteinSpace.borelSpace ENNReal.ofReal_ne_top
  have hK_meas : MeasurableSet Kᶜ := hK.isClosed.isOpen_compl.measurableSet
  let E : Set (Fin n.1 → S) :=
    (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p)) ⁻¹' Kᶜ
  have hE_meas : MeasurableSet E := measurable_wassersteinEmpiricalMeasureOfFintype hK_meas
  let μ_α : Measure (Fin n.1 → S) := Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)
  let f : (Fin n.1 → S) → ℝ≥0∞ := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let g : (Fin n.1 → S) → ℝ≥0∞ :=
    fun x ↦ EReal.exp (-((n.1 : ℝ) : EReal) * interactionUStatSum W x)
  have hf_meas : Measurable f := measurable_const.indicator hE_meas
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_interactionUStatSum hA1.measurable)).ereal_exp
  have hlaw_G : wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W n Kᶜ =
      (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ * ∫⁻ x, (f * g) x ∂μ_α := by
    rw [wassersteinGibbsEmpiricalLaw_eq_map,
      Measure.map_apply measurable_wassersteinEmpiricalMeasureOfFintype hK_meas,
      gibbsMeasure_eq_inv_smul hZ0 hZtop, smul_apply, smul_eq_mul, gibbsUnnormalizedMeasure_def,
      withDensity_apply _ hE_meas, ← lintegral_indicator hE_meas]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [f, g, hx]
  have hf_pow : (∫⁻ x, f x ^ a ∂μ_α) ^ (1 / a) =
      (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) n Kᶜ) ^ a⁻¹ := by
    have hf_eq : (fun x ↦ f x ^ a) = f := by
      ext x
      by_cases hx : x ∈ E
      · simp [f, hx]
      · simp [f, hx, ENNReal.zero_rpow_of_pos hab.pos]
    rw [hf_eq, one_div, wassersteinPiEmpiricalLaw_eq_map,
      Measure.map_apply measurable_wassersteinEmpiricalMeasureOfFintype hK_meas]
    congr 1
    rw [lintegral_indicator hE_meas, setLIntegral_const, one_mul]
  have hg_pow : (∫⁻ x, g x ^ b ∂μ_α) ^ (1 / b) =
      (gibbsPartitionFun (α : Measure S) (smulInteraction b W) n.1) ^ b⁻¹ := by
    have hg_eq : (fun x ↦ g x ^ b) =
        fun x ↦ EReal.exp (-((n.1 : ℝ) : EReal) *
          interactionUStatSum (smulInteraction b W) x) :=
      funext fun x ↦ ereal_exp_neg_mul_rpow hn_pos hA1.ne_bot hab.symm.pos x
    rw [hg_eq, one_div, ← gibbsPartitionFun_eq_lintegral]
  calc wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W n Kᶜ
      = (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ * ∫⁻ x, (f * g) x ∂μ_α := hlaw_G
    _ ≤ (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ *
          ((∫⁻ x, f x ^ a ∂μ_α) ^ (1 / a) * (∫⁻ x, g x ^ b ∂μ_α) ^ (1 / b)) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.lintegral_mul_le_Lp_mul_Lq μ_α hab hf_meas.aemeasurable hg_meas.aemeasurable)
          bot_le
    _ = (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ *
          (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) n Kᶜ) ^ a⁻¹ *
          (gibbsPartitionFun (α : Measure S) (smulInteraction b W) n.1) ^ b⁻¹ := by
        rw [hf_pow, hg_pow, mul_assoc]

/-- **Exponential tightness in `W_p`** (`main.tex:742–766`): under Assumption `(A1)` and
Eq. (2.17), `wassersteinGibbsEmpiricalLaw` is exponentially tight on
`WassersteinSpace (ENNReal.ofReal p) S` at speed `gibbsSpeed N`. -/
theorem isExponentiallyTight_wassersteinGibbsEmpiricalLaw {S : Type*} [MetricSpace S]
    [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (p : ℝ) [Fact (1 ≤ p)] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    (hexp : ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞) :
    IsExponentiallyTight atTop (gibbsSpeed N)
      (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  have hA1_2 : InteractionHypothesisA1 α (smulInteraction 2 W) :=
    interactionHypothesisA1_smul hA1 (by norm_num)
  obtain ⟨hbot1, htop1⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1
  obtain ⟨hbot2, htop2⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1_2
  let c₁ : ℝ := (sInf (Set.range (freeEnergy α W))).toReal
  let c₂ : ℝ := (sInf (Set.range (freeEnergy α (smulInteraction 2 W)))).toReal
  let v₁ : {n : ℕ // N ≤ n} → ℝ := fun n ↦
    -((n.1 : ℝ)⁻¹ * Real.log (gibbsPartitionFun (α : Measure S) W n.1).toReal)
  let v₂ : {n : ℕ // N ≤ n} → ℝ := fun n ↦
    (2 : ℝ)⁻¹ * ((n.1 : ℝ)⁻¹ *
      Real.log (gibbsPartitionFun (α : Measure S) (smulInteraction 2 W) n.1).toReal)
  let v : {n : ℕ // N ≤ n} → ℝ := fun n ↦ v₁ n + v₂ n
  let c_lim : ℝ := c₁ - (2 : ℝ)⁻¹ * c₂
  have hv₁ : Tendsto v₁ atTop (𝓝 c₁) := by
    have h1 := ((tendsto_inv_mul_log_toReal_gibbsPartitionFun hN α hA1).comp
      (map_val_atTop_subtype N).le).neg
    simpa [v₁, c₁, Function.comp_def] using h1
  have hv₂ : Tendsto v₂ atTop (𝓝 ((2 : ℝ)⁻¹ * (-c₂))) :=
    ((tendsto_inv_mul_log_toReal_gibbsPartitionFun hN α hA1_2).comp
      (map_val_atTop_subtype N).le).const_mul _
  have hv : Tendsto v atTop (𝓝 c_lim) := by
    have hadd := hv₁.add hv₂
    simpa only [c_lim, sub_eq_add_neg, mul_neg] using hadd
  have ht_pi := isExponentiallyTight_wassersteinPiEmpiricalLaw p (by omega : 1 ≤ N) α hexp
  rw [isExponentiallyTight_def] at ht_pi ⊢
  intro M
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * ((M : ℝ) + c_lim + 2))
  obtain ⟨K, hK_comp, hK_lim⟩ := ht_pi (M₀ : ℝ≥0)
  refine ⟨K, hK_comp, ?_⟩
  have hpi_ev : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop,
      ((gibbsSpeed N n : ℝ) : EReal) *
        ENNReal.log (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) n Kᶜ) <
      (-(((M₀ : ℝ≥0) : ℝ) : EReal)) := eventually_lt_of_limsup_lt hK_lim
  have hv_ev : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop, v n < c_lim + 1 :=
    hv.eventually (gt_mem_nhds (by linarith))
  have hev_bd : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop,
      ((gibbsSpeed N n : ℝ) : EReal) *
        ENNReal.log (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W n Kᶜ) ≤
      ((-(2 : ℝ)⁻¹ * (M₀ : ℝ) + (c_lim + 1) : ℝ) : EReal) := by
    filter_upwards [hpi_ev, hv_ev] with n hn_pi hn_v
    have hholder := gibbsEmpiricalLaw_wasserstein_compl_le p hN α hA1 h22 hK_comp n
    have hZ0 := gibbsPartitionFun_ne_zero hA1 n.1
    have hZtop := gibbsPartitionFun_ne_top_of_le hN hA1 n.2
    have hZ20 := gibbsPartitionFun_ne_zero hA1_2 n.1
    have hZ2top := gibbsPartitionFun_ne_top_of_le hN hA1_2 n.2
    have hmono := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hholder)
      (EReal.coe_nonneg.2 (gibbsSpeed N n).coe_nonneg)
    let A : ℝ≥0∞ := wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) n Kᶜ
    have hA_ne_top : A ≠ ∞ := by
      let : NeZero n.1 := ⟨(by omega : 0 < N).trans_le n.2 |>.ne'⟩
      have hprob : IsProbabilityMeasure
          (wassersteinPiEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) n) := by
        rw [wassersteinPiEmpiricalLaw_eq_map]
        exact (Measure.isProbabilityMeasure_map_iff
          measurable_wassersteinEmpiricalMeasureOfFintype.aemeasurable).2 inferInstance
      exact measure_ne_top _ _
    have hdecomp :
        ((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log
          ((gibbsPartitionFun (α : Measure S) W n.1)⁻¹ * A ^ (2 : ℝ)⁻¹ *
            (gibbsPartitionFun (α : Measure S) (smulInteraction 2 W) n.1) ^ (2 : ℝ)⁻¹) =
          (((2 : ℝ)⁻¹ : ℝ) : EReal) * (((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log A) +
            (v n : EReal) := by
      by_cases hA0 : A = 0
      · have hzero : (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ * A ^ (2 : ℝ)⁻¹ *
            (gibbsPartitionFun (α : Measure S) (smulInteraction 2 W) n.1) ^ (2 : ℝ)⁻¹ = 0 := by
          simp [hA0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        have hs_pos : (0 : EReal) < ((gibbsSpeed N n : ℝ) : EReal) :=
          EReal.coe_pos.2 (gibbsSpeed_pos (by omega : 1 ≤ N) n)
        have hhalf_pos : (0 : EReal) < (((2 : ℝ)⁻¹ : ℝ) : EReal) := by
          rw [EReal.coe_pos]
          norm_num
        rw [hzero, hA0, ENNReal.log_zero, EReal.mul_bot_of_pos hs_pos,
          EReal.mul_bot_of_pos hhalf_pos, EReal.bot_add]
      · have hlog_prod :
            ENNReal.log ((gibbsPartitionFun (α : Measure S) W n.1)⁻¹ * A ^ (2 : ℝ)⁻¹ *
              (gibbsPartitionFun (α : Measure S) (smulInteraction 2 W) n.1) ^ (2 : ℝ)⁻¹) =
            (((-Real.log (gibbsPartitionFun (α : Measure S) W n.1).toReal +
              (2 : ℝ)⁻¹ * Real.log A.toReal +
              (2 : ℝ)⁻¹ *
                Real.log (gibbsPartitionFun (α : Measure S) (smulInteraction 2 W) n.1).toReal :
                ℝ)) : EReal) := by
          rw [ENNReal.log_mul_add, ENNReal.log_mul_add, ENNReal.log_inv, ENNReal.log_rpow,
            ENNReal.log_rpow, ENNReal.log_pos_real hZ0 hZtop, ENNReal.log_pos_real hA0 hA_ne_top,
            ENNReal.log_pos_real hZ20 hZ2top, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul,
            ← EReal.coe_add, ← EReal.coe_add]
        rw [hlog_prod, ENNReal.log_pos_real hA0 hA_ne_top, gibbsSpeed_apply, NNReal.coe_inv,
          NNReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_eq_coe_iff]
        dsimp only [v, v₁, v₂]
        ring
    have hrhs_le :
        (((2 : ℝ)⁻¹ : ℝ) : EReal) * (((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log A) +
          (v n : EReal) ≤
        ((-(2 : ℝ)⁻¹ * (M₀ : ℝ) + (c_lim + 1) : ℝ) : EReal) := by
      have hm1 := mul_le_mul_of_nonneg_left hn_pi.le
        (EReal.coe_nonneg.2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))
      have hm2 := EReal.coe_le_coe_iff.2 hn_v.le
      have hsum := add_le_add hm1 hm2
      refine hsum.trans_eq ?_
      rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      norm_cast
      ring
    exact hmono.trans (hdecomp ▸ hrhs_le)
  refine ((limsup_le_limsup hev_bd).trans_eq (limsup_const _)).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
  linarith

/-- **Theorem 2.8 (`main.tex:374–378`, `{n : ℕ // N ≤ n}`-indexed form)**:
under Assumption `(A1)` and the all-scale `p`-exponential moment condition Eq. (2.17),
`wassersteinGibbsEmpiricalLaw` satisfies the LDP on `TauCeti.WassersteinSpace (ENNReal.ofReal p) S`
at speed `gibbsSpeed N` with good rate function `wassersteinGibbsRateFunction`. -/
theorem hasLDP_wassersteinGibbsEmpiricalLaw {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (p : ℝ) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W)
    (hexp : ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞) :
    HasLDP atTop (gibbsSpeed N)
        (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W)
        (wassersteinGibbsRateFunction (ENNReal.ofReal p) α W) ∧
      IsGoodRateFunction (wassersteinGibbsRateFunction (ENNReal.ofReal p) α W) := by
  have ht := isExponentiallyTight_wassersteinGibbsEmpiricalLaw p hN α hA1 hexp
  have hw := (hasLDP_gibbsEmpiricalLaw hN α hA1).1
  have hmap : HasLDP atTop (gibbsSpeed N)
      (fun n ↦ (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W n).map
        WassersteinSpace.toProbabilityMeasure)
      (gibbsRateFunction α W) := by
    simpa only [map_toProbabilityMeasure_wassersteinGibbsEmpiricalLaw] using hw
  rw [wassersteinGibbsRateFunction_def]
  have : BorelSpace (WassersteinSpace (ENNReal.ofReal p) S) :=
    WassersteinSpace.borelSpace ENNReal.ofReal_ne_top
  exact ⟨hasLDP_of_continuous_injective_map (tendsto_gibbsSpeed_zero N)
      WassersteinSpace.continuous_toProbabilityMeasure
      WassersteinSpace.toProbabilityMeasure_injective ht hmap,
    isGoodRateFunction_comp_of_continuous_injective_map (tendsto_gibbsSpeed_zero N)
      WassersteinSpace.continuous_toProbabilityMeasure
      WassersteinSpace.toProbabilityMeasure_injective ht hmap⟩

/-- **Theorem 2.8 (`ℕ`-indexed form)** at speed `natInvSpeed`. -/
theorem hasLDP_wassersteinGibbsEmpiricalLaw_natInvSpeed {S : Type*} [MetricSpace S]
    [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (p : ℝ) [Fact (1 ≤ p)] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    (hexp : ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞) :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
        if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
          (gibbsMeasure (α : Measure S) W n).map
            (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p))
        else 0)
        (wassersteinGibbsRateFunction (ENNReal.ofReal p) α W) ∧
      IsGoodRateFunction (wassersteinGibbsRateFunction (ENNReal.ofReal p) α W) := by
  obtain ⟨hldp, hgood⟩ := hasLDP_wassersteinGibbsEmpiricalLaw p hN α hA1 hexp
  refine ⟨?_, hgood⟩
  rw [← hasLDP_gibbsSpeed_iff_natInvSpeed]
  · exact hldp
  · intro n hn
    have hpos : 0 < n := (by omega : 0 < N).trans_le hn
    let : NeZero n := ⟨hpos.ne'⟩
    simp [hpos]

private lemma hasLDP_congr_measure_w {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ₁ μ₂ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : ∀ᶠ i in l, μ₁ i = μ₂ i) (hLDP : HasLDP l ε μ₁ I) : HasLDP l ε μ₂ I := by
  rw [hasLDP_iff_sInf_image] at hLDP ⊢
  refine ⟨hLDP.1, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₁ i G)) =ᶠ[l]
        fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₂ i G) :=
      h.mono fun i hi ↦ by dsimp only; rw [hi]
    exact (hLDP.2.1 G hG).trans_eq (liminf_congr hEq)
  · have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₁ i F)) =ᶠ[l]
        fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₂ i F) :=
      h.mono fun i hi ↦ by dsimp only; rw [hi]
    exact (limsup_congr hEq).symm.trans_le (hLDP.2.2 F hF)

/-- **Theorem 2.8** for the raw confining Gibbs measure Eq. (1.3). -/
theorem hasLDP_rawWassersteinGibbsEmpiricalLaw_natInvSpeed {S : Type*} [MetricSpace S]
    [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (p : ℝ) [Fact (1 ≤ p)] (m : Measure S) [SigmaFinite m] {V : S → EReal}
    (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞)
    {N : ℕ} (hN : 2 ≤ N) {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 (confiningProbMeasure m V hC0 hCtop) W)
    (hexp : ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p))
        ∂(confiningProbMeasure m V hC0 hCtop : Measure S) < ∞) :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
        if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
          (rawGibbsMeasure m V W n).map
            (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p))
        else 0)
        (wassersteinGibbsRateFunction (ENNReal.ofReal p) (confiningProbMeasure m V hC0 hCtop) W) ∧
      IsGoodRateFunction (wassersteinGibbsRateFunction (ENNReal.ofReal p)
        (confiningProbMeasure m V hC0 hCtop) W) := by
  let α := confiningProbMeasure m V hC0 hCtop
  obtain ⟨hldp, hgood⟩ := hasLDP_wassersteinGibbsEmpiricalLaw_natInvSpeed p hN α hA1 hexp
  refine ⟨hasLDP_congr_measure_w ((eventually_ge_atTop N).mono fun n hn ↦ ?_) hldp, hgood⟩
  have hpos : 0 < n := (by omega : 0 < N).trans_le hn
  let : NeZero n := ⟨hpos.ne'⟩
  simp only [hpos, ↓reduceDIte]
  rw [rawGibbsMeasure_eq_gibbsMeasure m hV_bot hV_meas hA1.ne_bot hA1.measurable hC0 hCtop
    (gibbsPartitionFun_ne_zero hA1 n) (gibbsPartitionFun_ne_top_of_le hN hA1 hn)]

end WassersteinGibbsLDP

/-! ### 4. Minimizer Moment Attainment and Non-Vacuous `ℝ^3` Coulomb / `ℝ^2` Dyson Witnesses -/

section ConcreteWitnesses

/-- Under Assumption `(A1)` and Eq. (2.17), the rate functional `wassersteinGibbsRateFunction`
attains `0` at a probability measure `ν_* ∈ WassersteinSpace (ENNReal.ofReal p) S`. -/
theorem exists_eq_zero_wassersteinGibbsRateFunction {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (p : ℝ) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W)
    (hexp : ∃ x₀ : S, ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂(α : Measure S) < ∞) :
    ∃ ν_star : WassersteinSpace (ENNReal.ofReal p) S,
      wassersteinGibbsRateFunction (ENNReal.ofReal p) α W ν_star = 0 := by
  obtain ⟨hldp, hgood⟩ := hasLDP_wassersteinGibbsEmpiricalLaw p hN α hA1 hexp
  have (n : {n : ℕ // N ≤ n}) : IsProbabilityMeasure
      (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) N (α : Measure S) W n) := by
    have hn_pos : 0 < n.1 := (by omega : 0 < N).trans_le n.2
    let : NeZero n.1 := ⟨hn_pos.ne'⟩
    rw [wassersteinGibbsEmpiricalLaw_eq_map]
    exact (Measure.isProbabilityMeasure_map_iff
      measurable_wassersteinEmpiricalMeasureOfFintype.aemeasurable).2 inferInstance
  exact hldp.exists_eq_zero hgood

/-- **3D Coulomb Gas in `W_p` (`1 ≤ p < 2`)**: joint non-vacuous instantiation of Theorem 2.8
for `d = 3`, `W(x, y) = |x - y|⁻¹`, and Gaussian confinement `V(x) = ‖x‖^2 / 2`. -/
theorem hasLDP_wassersteinGibbsEmpiricalLaw_coulomb3D (p : ℝ) [Fact (1 ≤ p)] (hp2 : p < 2) :
    HasLDP atTop (gibbsSpeed 2)
        (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) 2
          (gaussianConfiningProb 3 : Measure (EuclideanSpace ℝ (Fin 3)))
          (rieszPairPotential 1 1))
        (wassersteinGibbsRateFunction (ENNReal.ofReal p)
          (gaussianConfiningProb 3) (rieszPairPotential 1 1)) ∧
      IsGoodRateFunction
        (wassersteinGibbsRateFunction (ENNReal.ofReal p)
          (gaussianConfiningProb 3) (rieszPairPotential 1 1)) :=
  hasLDP_wassersteinGibbsEmpiricalLaw p le_rfl (gaussianConfiningProb 3)
    interactionHypothesisA1_coulomb3D
    ⟨0, fun _ hlam ↦ lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top
      (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)) hp2 0 hlam⟩

/-- **2D Dyson Log Gas in `W_p` (`1 ≤ p < 2`)**: joint non-vacuous instantiation of Theorem 2.8
for `d = 2`, `W(x, y) = -log |x - y|`, and Gaussian confinement `V(x) = ‖x‖^2 / 2`. -/
theorem hasLDP_wassersteinGibbsEmpiricalLaw_dysonLog2D (p : ℝ) [Fact (1 ≤ p)] (hp2 : p < 2) :
    HasLDP atTop (gibbsSpeed 2)
        (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) 2
          (gaussianConfiningProb 2 : Measure (EuclideanSpace ℝ (Fin 2)))
          (logPairPotential 1))
        (wassersteinGibbsRateFunction (ENNReal.ofReal p)
          (gaussianConfiningProb 2) (logPairPotential 1)) ∧
      IsGoodRateFunction
        (wassersteinGibbsRateFunction (ENNReal.ofReal p)
          (gaussianConfiningProb 2) (logPairPotential 1)) :=
  hasLDP_wassersteinGibbsEmpiricalLaw p le_rfl (gaussianConfiningProb 2)
    interactionHypothesisA1_dysonLog2D
    ⟨0, fun _ hlam ↦ lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top
      (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)) hp2 0 hlam⟩

end ConcreteWitnesses

end Papers.arxiv_1804_02071

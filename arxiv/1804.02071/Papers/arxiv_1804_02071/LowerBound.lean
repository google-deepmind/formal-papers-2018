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

public import PaperLib.Statistics.Asymptotic.UStatisticLaw
public import Papers.arxiv_1804_02071.Defs
import Mathlib.Data.EReal.Inv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.StrongLaw

/-!
# Strong Law of Large Numbers for `U`-Statistics and Gibbs Large-Deviation Lower Bound

Formalization of Section 3.1 of Wei Liu and Liming Wu, *Large deviations for empirical measures of
mean-field Gibbs measures* (`arXiv:1804.02071v2`, `main.tex:391–454`):

1. **Strong law of large numbers for `U`-statistics**: reverse-martingale conditional-expectation
   representation for symmetric kernels, almost-sure convergence of real ordered `U`-statistics for
   independent and identically distributed sequences under `L^1(\alpha^{\otimes k})`, and extension
   to `(-∞, +∞]`-valued kernels `erealUStat` converging almost surely to `macroscopicInteraction`.
2. **Integrable interaction potentials and free-energy domain**: the `L^1(\nu^{\otimes k})`
   integrability predicate `HasIntegrablePotentials`, its equivalences with `EReal.abs`
   integrability and almost-everywhere finiteness plus `toReal` integrability, and unconditional
   equality between `HasIntegrablePotentials`-restricted and unrestricted `freeEnergy` infima.
3. **Unnormalized Gibbs large-deviation lower bound**: Radon–Nikodym change of measure to
   `\nu^{\otimes n}` without any integrability assumption on `(W^{(k)})_{2 \le k \le N}`, yielding
   the open-set lower bound for `gibbsUnnormalizedEmpiricalLaw` and the partition-function lower
   bound for `gibbsPartitionFun`.

## Main declarations

- `orderedUStatistic_ae_eq_condExp_of_isSymmetricKernel`, `ae_tendsto_uStatistic_infinitePi`,
  `ae_tendsto_uStatistic_of_integrable`, `ae_tendsto_erealUStat_infinitePi`: reverse-martingale
  representation and almost-sure strong laws of large numbers for real and `EReal` `U`-statistics.
- `HasIntegrablePotentials`, `hasIntegrablePotentials_iff_ae_ne_top_and_integrable_toReal`,
  `hasIntegrablePotentials_iff_lintegral_abs_lt_top`,
  `hasIntegrablePotentials_of_freeEnergy_lt_top`, `biInf_freeEnergy_hasIntegrablePotentials_eq`,
  `biInf_univ_freeEnergy_hasIntegrablePotentials_eq_sInf_range`: `L^1(\nu^{\otimes k})` potential
  integrability and free-energy infimum identities.
- `le_liminf_gibbsUnnormalizedEmpiricalLaw_sub_two_mul`,
  `liminf_gibbsUnnormalizedEmpiricalLaw_open_ge`,
  `liminf_gibbsUnnormalizedEmpiricalLaw_open_ge_biInf`, `liminf_gibbsPartitionFun_ge`,
  `liminf_gibbsPartitionFun_ge_sInf_range`, `liminf_gibbsPartitionFun_natInvSpeed_ge`,
  `liminf_gibbsPartitionFun_natInvSpeed_ge_sInf_range`: unnormalized Gibbs empirical-measure
  open-set lower bounds and partition-function logarithmic lower bounds.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Section 3.1):
- Lemma 3.1 (Eqs. (3.2)–(3.3), `main.tex:394–413`):
  `orderedUStatistic_ae_eq_condExp_of_isSymmetricKernel`, `ae_tendsto_uStatistic_infinitePi`,
  `ae_tendsto_uStatistic_of_integrable`, `ae_tendsto_erealUStat_infinitePi`.
- Proposition 3.2 (Eqs. (3.4)–(3.7), `main.tex:416–453`): `HasIntegrablePotentials`,
  `hasIntegrablePotentials_iff_lintegral_abs_lt_top`,
  `le_liminf_gibbsUnnormalizedEmpiricalLaw_sub_two_mul`,
  `liminf_gibbsUnnormalizedEmpiricalLaw_open_ge`, `liminf_gibbsPartitionFun_ge`,
  `liminf_gibbsPartitionFun_natInvSpeed_ge`.
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction

private lemma coe_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical induction s using Finset.induction_on <;> simp_all [EReal.coe_add]

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {l : Filter α} {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### 1. Strong Law of Large Numbers for Real and `EReal` `U`-Statistics -/

section UStatisticSLLN

private lemma measurePreserving_infinitePi_prefix {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → S) (i : Fin n) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ α) (Measure.pi fun _ : Fin n ↦ α) := by
  have hlaw : HasLaw (fun (ω : ℕ → S) (i : Fin n) ↦ ω i)
      (Measure.pi fun _ : Fin n ↦ α) (Measure.infinitePi fun _ : ℕ ↦ α) :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ α) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ α) i).hasLaw
  exact ⟨measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ), hlaw.map_eq⟩

private lemma measurePreserving_infinitePi_emb {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {k n : ℕ} (e : Fin k ↪ Fin n) :
    MeasurePreserving (fun ω : ℕ → S ↦ (fun i : Fin n ↦ ω i) ∘ e)
      (Measure.infinitePi fun _ : ℕ ↦ α) (Measure.pi fun _ : Fin k ↦ α) :=
  (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ α) e).comp
    (measurePreserving_infinitePi_prefix α n)

/-- Reverse-martingale conditional-expectation representation of `orderedUStatistic` for a
symmetric integrable kernel `Φ ∈ L^1(α^{⊗ k})` given `prefixPermSigma S n` when `k ≤ n`. -/
theorem orderedUStatistic_ae_eq_condExp_of_isSymmetricKernel {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {k n : ℕ} (hkn : k ≤ n) {Φ : (Fin k → S) → ℝ}
    (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    (fun ω : ℕ → S ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i))
      =ᵐ[Measure.infinitePi fun _ : ℕ ↦ α]
      (Measure.infinitePi fun _ : ℕ ↦ α)[
        fun ω ↦ Φ (fun i : Fin k ↦ ω i) | prefixPermSigma S n] := by
  simpa only [symmetrizeKernel_eq_self hΦ_sym] using
    orderedUStatistic_ae_eq_condExp_prefixPermSigma α hkn hΦ_meas hΦ_int

/-- Strong law of large numbers for `orderedUStatistic` on canonical path space `α^{⊗ ℕ}` for a
measurable integrable kernel `Φ ∈ L^1(α^{⊗ k})`. -/
theorem ae_tendsto_uStatistic_infinitePi {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {k : ℕ} {Φ : (Fin k → S) → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ α),
      Tendsto (fun n : ℕ ↦ orderedUStatistic Φ (fun i : Fin n ↦ ω i))
        atTop (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α))) :=
  ae_tendsto_orderedUStatistic_infinitePi α hΦ_meas hΦ_int

/-- Strong law of large numbers for `orderedUStatistic` of an independent sequence `X : ℕ → Ω → S`
with common marginal law `α` and measurable integrable kernel `Φ ∈ L^1(α^{⊗ k})`. -/
theorem ae_tendsto_uStatistic_of_integrable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {α : Measure S} {X : ℕ → Ω → S} (hind : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) α P) {k : ℕ} {Φ : (Fin k → S) → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ orderedUStatistic Φ (fun i : Fin n ↦ X i ω))
        atTop (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : Fin k ↦ α))) :=
  ae_tendsto_orderedUStatistic_of_iIndepFun hind hX hΦ_meas hΦ_int

private lemma erealUStat_eq_coe_orderedUStatistic_of_forall_fin {S : Type*} {k n : ℕ}
    {W_k : (Fin k → S) → EReal} {x : Fin n → S}
    (hx : ∀ e : Fin k ↪ Fin n, W_k (x ∘ e) ≠ ⊥ ∧ W_k (x ∘ e) ≠ ⊤) :
    erealUStat W_k x = ((orderedUStatistic (fun y ↦ (W_k y).toReal) x : ℝ) : EReal) := by
  have hsum : (∑ e : Fin k ↪ Fin n, W_k (x ∘ e)) =
      ((∑ e : Fin k ↪ Fin n, (W_k (x ∘ e)).toReal : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl fun e _ ↦ (EReal.coe_toReal (hx e).2 (hx e).1).symm,
      coe_finset_sum_real]
  rw [erealUStat_def, orderedUStatistic_def, smul_eq_mul, EReal.coe_mul, hsum]

/-- Strong law of large numbers for `erealUStat` on canonical path space `ν^{⊗ ℕ}`: when `W_k` is
measurable, `ν^{⊗ k}`-almost everywhere finite, and `(W_k ·).toReal ∈ L^1(ν^{⊗ k})`, almost surely
`erealUStat W_k` agrees for all `n` with `orderedUStatistic (fun y ↦ (W_k y).toReal)` and converges
in `EReal` to `macroscopicInteraction W_k ν`. -/
theorem ae_tendsto_erealUStat_infinitePi {S : Type*} [MeasurableSpace S]
    (ν : ProbabilityMeasure S) {k : ℕ} {W_k : (Fin k → S) → EReal} (hW_meas : Measurable W_k)
    (hfin : ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)), W_k y ≠ ⊥ ∧ W_k y ≠ ⊤)
    (hint : Integrable (fun y ↦ (W_k y).toReal) (Measure.pi fun _ : Fin k ↦ (ν : Measure S))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure S)),
      (∀ n : ℕ, erealUStat W_k (fun i : Fin n ↦ ω i) =
        ((orderedUStatistic (fun y ↦ (W_k y).toReal) (fun i : Fin n ↦ ω i) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ ↦ erealUStat W_k (fun i : Fin n ↦ ω i))
        atTop (𝓝 (macroscopicInteraction W_k ν)) := by
  have hae_fin : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure S)),
      ∀ (n : ℕ) (e : Fin k ↪ Fin n),
        W_k ((fun i : Fin n ↦ ω i) ∘ e) ≠ ⊥ ∧ W_k ((fun i : Fin n ↦ ω i) ∘ e) ≠ ⊤ :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun e ↦
      (measurePreserving_infinitePi_emb (ν : Measure S) e).quasiMeasurePreserving.ae hfin
  filter_upwards [hae_fin,
    ae_tendsto_uStatistic_infinitePi (ν : Measure S) hW_meas.ereal_toReal hint] with ω hω_fin hω_lim
  have heq : ∀ n : ℕ, erealUStat W_k (fun i : Fin n ↦ ω i) =
      ((orderedUStatistic (fun y ↦ (W_k y).toReal) (fun i : Fin n ↦ ω i) : ℝ) : EReal) :=
    fun n ↦ erealUStat_eq_coe_orderedUStatistic_of_forall_fin (hω_fin n)
  refine ⟨heq, ?_⟩
  rw [macroscopicInteraction_eq_coe_integral_toReal hfin hint]
  simpa only [heq] using EReal.tendsto_coe.2 hω_lim

end UStatisticSLLN

/-! ### 2. `L^1(ν^{⊗ k})` Interaction Integrability and Free-Energy Infima -/

section IntegrablePotentials
variable {S : Type*} [MeasurableSpace S] {N : ℕ}

/-- Full `L^1(ν^{⊗ k})` integrability of `(W^{(k)})_{2 ≤ k ≤ N}`, requiring finite `lintegral` of
each positive part `potPos (W k)` and `Bochner` integrability of each negative part `potNeg (W k)`
under `ν^{⊗ k}`. -/
def HasIntegrablePotentials (W : InteractionFamily S N) (ν : ProbabilityMeasure S) : Prop :=
  ∀ k : Finset.Icc 2 N,
    (∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) < ∞) ∧
      Integrable (potNeg (W k)) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))

/-- Definitional formula for `HasIntegrablePotentials`. -/
theorem hasIntegrablePotentials_def (W : InteractionFamily S N) (ν : ProbabilityMeasure S) :
    HasIntegrablePotentials W ν = ∀ k : Finset.Icc 2 N,
      (∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) < ∞) ∧
        Integrable (potNeg (W k)) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) := by rfl

/-- Unfolding characterization of `HasIntegrablePotentials`. -/
@[simp] theorem hasIntegrablePotentials_iff {W : InteractionFamily S N}
    {ν : ProbabilityMeasure S} :
    HasIntegrablePotentials W ν ↔ ∀ k : Finset.Icc 2 N,
      (∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) < ∞) ∧
        Integrable (potNeg (W k)) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) := Iff.rfl

/-- Projection from `HasIntegrablePotentials W ν` to `HasIntegrableNegPart W ν`. -/
theorem HasIntegrablePotentials.hasIntegrableNegPart {W : InteractionFamily S N}
    {ν : ProbabilityMeasure S} (h : HasIntegrablePotentials W ν) : HasIntegrableNegPart W ν :=
  hasIntegrableNegPart_iff.2 fun k ↦ (h k).2

private lemma potPos_add_ofReal_potNeg_eq_abs {α : Type*} {f : α → EReal} {y : α} (hy : f y ≠ ⊥) :
    potPos f y + ENNReal.ofReal (potNeg f y) = (f y).abs := by
  rcases eq_or_ne (f y) ⊤ with htop | htop
  · rw [potPos_eq_toENNReal, potNeg_def, htop]; simp
  · lift f y to ℝ using ⟨htop, hy⟩ with r hr
    rw [potPos_of_eq_coe hr.symm, potNeg_of_eq_coe hr.symm, EReal.abs_def,
      ← ENNReal.ofReal_add (le_max_right r 0) (le_max_right (-r) 0)]
    exact congrArg ENNReal.ofReal ((le_total 0 r).elim
      (fun h ↦ by simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h)])
      (fun h ↦ by simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h)]))

/-- Equivalence of `HasIntegrablePotentials W ν` with `ν^{⊗ k}`-almost-everywhere finiteness and
integrability of `(W k ·).toReal` when each `W k` is measurable and avoids `⊥`. -/
theorem hasIntegrablePotentials_iff_ae_ne_top_and_integrable_toReal {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k)) (ν : ProbabilityMeasure S) :
    HasIntegrablePotentials W ν ↔ ∀ k : Finset.Icc 2 N,
      (∀ᵐ y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)), W k y ≠ ⊤) ∧
        Integrable (fun y ↦ (W k y).toReal) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) := by
  rw [hasIntegrablePotentials_iff]
  refine forall_congr' fun k ↦ ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun ⟨htop, hint⟩ ↦ ?_⟩
  · let μ := Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)
    have htop : ∀ᵐ y ∂μ, W k y ≠ ⊤ := by
      filter_upwards [ae_lt_top (measurable_potPos (hW_meas k)) hpos.ne] with y hy hEq
      rw [potPos_eq_toENNReal, hEq] at hy; exact not_top_lt hy
    have hgm : Measurable (fun y : Fin k.1 → S ↦ max (W k y).toReal 0) :=
      (hW_meas k).ereal_toReal.max measurable_const
    have hp : Integrable (fun y ↦ max (W k y).toReal 0) μ := by
      refine ⟨hgm.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦
          show (0 : ℝ) ≤ max (W k y).toReal 0 from le_max_right _ _)).2 ?_⟩
      rwa [lintegral_congr_ae (htop.mono fun y ht ↦
        (potPos_of_eq_coe (EReal.coe_toReal ht (hW_bot k y)).symm).symm)]
    have hn : Integrable (fun y ↦ max (-(W k y).toReal) 0) μ :=
      hneg.congr (htop.mono fun y ht ↦ potNeg_of_eq_coe (EReal.coe_toReal ht (hW_bot k y)).symm)
    refine ⟨htop, (hp.sub hn).congr (ae_of_all _ fun y ↦ ?_)⟩
    exact (le_total 0 ((W k y).toReal)).elim
      (fun h ↦ by simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)])
      (fun h ↦ by simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)])
  · let μ := Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)
    have hp : Integrable (fun y ↦ max (W k y).toReal 0) μ := hint.sup (integrable_const 0)
    have hn : Integrable (fun y ↦ max (-(W k y).toReal) 0) μ := hint.neg.sup (integrable_const 0)
    have hpos : ∫⁻ y, potPos (W k) y ∂μ < ∞ := by
      rw [lintegral_congr_ae (htop.mono fun y ht ↦
        potPos_of_eq_coe (EReal.coe_toReal ht (hW_bot k y)).symm)]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).1
        hp.hasFiniteIntegral
    exact ⟨hpos, hn.congr (htop.mono fun y ht ↦
      (potNeg_of_eq_coe (EReal.coe_toReal ht (hW_bot k y)).symm).symm)⟩

/-- Equivalence of `HasIntegrablePotentials W ν` with `∫⁻ (W k y).abs dν^{⊗ k} < ∞` for all
`2 ≤ k ≤ N` when each `W k` is measurable and avoids `⊥`. -/
theorem hasIntegrablePotentials_iff_lintegral_abs_lt_top {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k)) (ν : ProbabilityMeasure S) :
    HasIntegrablePotentials W ν ↔ ∀ k : Finset.Icc 2 N,
      ∫⁻ y, (W k y).abs ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) < ∞ := by
  rw [hasIntegrablePotentials_iff]; refine forall_congr' fun k ↦ ?_
  let μ := Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)
  have hsum : ∫⁻ y, (W k y).abs ∂μ =
      (∫⁻ y, potPos (W k) y ∂μ) + ∫⁻ y, ENNReal.ofReal (potNeg (W k) y) ∂μ := by
    simp_rw [← potPos_add_ofReal_potNeg_eq_abs (hW_bot k _)]
    exact lintegral_add_left (measurable_potPos (hW_meas k)) _
  have hint_iff : Integrable (potNeg (W k)) μ ↔ ∫⁻ y, ENNReal.ofReal (potNeg (W k) y) ∂μ < ∞ :=
    ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal (ae_of_all _ (potNeg_nonneg (W k)))).1
      h.hasFiniteIntegral, fun h ↦ ⟨(measurable_potNeg (hW_meas k)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ (potNeg_nonneg (W k)))).2 h⟩⟩
  rw [hsum, ENNReal.add_lt_top, hint_iff]

private lemma finset_sum_ne_bot_local {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical induction s using Finset.induction_on <;> simp_all

private lemma finset_sum_eq_top_of_mem {ι : Type*} {s : Finset ι} {f : ι → EReal} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) (hbot : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ne_bot_local _ fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

/-- Any probability measure `ν` with finite free energy `freeEnergy α W ν < ⊤` automatically
satisfies `HasIntegrablePotentials W ν`. -/
theorem hasIntegrablePotentials_of_freeEnergy_lt_top {α : ProbabilityMeasure S}
    {W : InteractionFamily S N} {ν : ProbabilityMeasure S} (hfe : freeEnergy α W ν < ⊤) :
    HasIntegrablePotentials W ν := by
  have hdom : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν := by
    by_contra hnot; rw [freeEnergy_of_not hnot] at hfe; exact lt_irrefl ⊤ hfe
  rw [freeEnergy_of_lt_top hdom.1 hdom.2] at hfe
  refine hasIntegrablePotentials_iff.2 fun k ↦ ⟨?_, hasIntegrableNegPart_iff.1 hdom.2 k⟩
  by_contra hpos_top
  have hpos_eq : ∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) = ∞ :=
    top_unique (not_lt.1 hpos_top)
  have hmac_top : macroscopicInteraction (W k) ν = ⊤ := by
    rw [macroscopicInteraction_def, hpos_eq]; rfl
  have hsum_top : (∑ j : Finset.Icc 2 N, macroscopicInteraction (W j) ν) = ⊤ :=
    finset_sum_eq_top_of_mem (Finset.mem_univ k) hmac_top
      (fun j _ ↦ macroscopicInteraction_ne_bot (W j) ν)
  rw [hsum_top, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at hfe
  exact lt_irrefl ⊤ hfe

/-- Restricting the infimum of `freeEnergy α W` over any subset `G` to states satisfying
`HasIntegrablePotentials W ν` leaves the infimum unchanged. -/
theorem biInf_freeEnergy_hasIntegrablePotentials_eq (α : ProbabilityMeasure S)
    (W : InteractionFamily S N) (G : Set (ProbabilityMeasure S)) :
    (⨅ ν ∈ {ν : ProbabilityMeasure S | ν ∈ G ∧ HasIntegrablePotentials W ν},
        freeEnergy α W ν) = ⨅ ν ∈ G, freeEnergy α W ν := by
  refine le_antisymm (le_iInf₂ fun ν hνG ↦ ?_) (le_iInf₂ fun ν hν ↦ iInf₂_le ν hν.1)
  rcases eq_top_or_lt_top (freeEnergy α W ν) with htop | hlt
  · simp [htop]
  · exact iInf₂_le ν ⟨hνG, hasIntegrablePotentials_of_freeEnergy_lt_top hlt⟩

/-- Restricting the global infimum of `freeEnergy α W` to states satisfying
`HasIntegrablePotentials W ν` equals `sInf (Set.range (freeEnergy α W))`. -/
theorem biInf_univ_freeEnergy_hasIntegrablePotentials_eq_sInf_range (α : ProbabilityMeasure S)
    (W : InteractionFamily S N) :
    (⨅ ν ∈ {ν : ProbabilityMeasure S | HasIntegrablePotentials W ν}, freeEnergy α W ν) =
      sInf (Set.range (freeEnergy α W)) := by
  simpa [sInf_range] using
    biInf_freeEnergy_hasIntegrablePotentials_eq α W (Set.univ : Set (ProbabilityMeasure S))

end IntegrablePotentials

/-! ### 3. Unnormalized Gibbs Large-Deviation Lower Bound -/

section GibbsLowerBound

private lemma prod_ofReal_exp_eq {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∏ i : ι, ENNReal.ofReal (Real.exp (g i))) = ENNReal.ofReal (Real.exp (∑ i : ι, g i)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]

private lemma ofReal_exp_neg_mul_cancel (x : ℝ) :
    ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp x) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one]

private lemma ae_rnDeriv_ne_zero_and_ne_top {S : Type*} [MeasurableSpace S]
    {α ν : ProbabilityMeasure S} (hac : (ν : Measure S) ≪ (α : Measure S)) :
    ∀ᵐ y ∂(ν : Measure S),
      (ν : Measure S).rnDeriv (α : Measure S) y ≠ 0 ∧
      (ν : Measure S).rnDeriv (α : Measure S) y ≠ ∞ := by
  let f : S → ℝ≥0∞ := (ν : Measure S).rnDeriv (α : Measure S)
  have hne0 : ∀ᵐ y ∂(ν : Measure S), f y ≠ 0 := by
    rw [ae_iff]; push Not
    have h0 : MeasurableSet {y : S | f y = 0} :=
      (Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ h0,
      setLIntegral_congr_fun h0 fun _ hy ↦ hy]; simp
  filter_upwards [hac (Measure.rnDeriv_lt_top (ν : Measure S) (α : Measure S)), hne0]
    with _ h1 h2 using ⟨h2, h1.ne⟩

private lemma coe_toWeakDualBCNN_eq_integral {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (τ : ProbabilityMeasure S) (g : S →ᵇ ℝ≥0) :
    ((τ.toWeakDualBCNN g : ℝ≥0) : ℝ) = ∫ y, (g y : ℝ) ∂(τ : Measure S) := by
  have hmeas : Measurable fun y : S ↦ (g y : ℝ) :=
    NNReal.continuous_coe.measurable.comp g.continuous.measurable
  rw [ProbabilityMeasure.toWeakDualBCNN_apply, ← ENNReal.coe_toReal,
    ENNReal.coe_toNNReal (g.lintegral_lt_top_of_nnreal (τ : Measure S)).ne,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hmeas.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm)

private def prefixEmpirical {S : Type*} [MeasurableSpace S] {N : ℕ} (hN : 2 ≤ N)
    (ω : ℕ → S) (n : {n : ℕ // N ≤ n}) : ProbabilityMeasure S :=
  let : NeZero n.1 := ⟨by have := n.2; omega⟩
  empiricalMeasureOfFintype (fun i : Fin n.1 ↦ ω i)

private lemma ae_eventually_mem_open_prefixEmpirical {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {N : ℕ} (hN : 2 ≤ N) (ν : ProbabilityMeasure S)
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) (hνG : ν ∈ G) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure S)),
      ∀ᶠ n : {n : ℕ // N ≤ n} in atTop, prefixEmpirical hN ω n ∈ G := by
  let Φ : ProbabilityMeasure S → (S →ᵇ ℝ≥0) → ℝ≥0 := fun τ ↦ τ.toWeakDualBCNN
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (S →ᵇ ℝ≥0) ↦
        (φ : (S →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := S)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding S).isInducing
  obtain ⟨U, hU, hGU⟩ := hΦ.isOpen_iff.1 hG
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hU (Φ ν) (by rwa [← Set.mem_preimage, hGU])
  have hg_ae : ∀ g ∈ I, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure S)),
      ∀ᶠ n : {n : ℕ // N ≤ n} in atTop, Φ (prefixEmpirical hN ω n) g ∈ u g := fun g hgI ↦ by
    have hgm : Measurable fun y : S ↦ (g y : ℝ) :=
      NNReal.continuous_coe.measurable.comp g.continuous.measurable
    have hgi : Integrable (fun y : S ↦ (g y : ℝ)) (ν : Measure S) :=
      ⟨hgm.aestronglyMeasurable, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal] using g.lintegral_lt_top_of_nnreal (ν : Measure S)⟩
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (ν : Measure S) hgi] with ω hω
    have htend : Tendsto (fun n : {n : ℕ // N ≤ n} ↦ Φ (prefixEmpirical hN ω n) g)
        atTop (𝓝 (Φ ν g)) := by
      rw [← NNReal.tendsto_coe, coe_toWeakDualBCNN_eq_integral ν g]
      refine (hω.comp (map_val_atTop_subtype N).le).congr fun n ↦ ?_
      let : NeZero n.1 := ⟨by have := n.2; omega⟩
      rw [Function.comp_apply, prefixEmpirical, coe_toWeakDualBCNN_eq_integral,
        integral_empiricalMeasureOfFintype (f := fun y : S ↦ (g y : ℝ))
          (NNReal.continuous_coe.comp g.continuous).stronglyMeasurable,
        Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ (g (ω i) : ℝ)) n.1]
    exact htend.eventually ((hu g hgI).1.mem_nhds (hu g hgI).2)
  filter_upwards [(ae_ball_iff I.countable_toSet).2 hg_ae] with ω hω
  exact (I.eventually_all.2 hω).mono fun n hn ↦ by rw [← hGU]; exact hIu hn

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  {N : ℕ}

private def gibbsGoodEvent (α ν : ProbabilityMeasure S) (W : InteractionFamily S N)
    (G : Set (ProbabilityMeasure S)) (c_kl c_int : ℝ) (n : ℕ) [NeZero n] : Set (Fin n → S) :=
  {x | empiricalMeasureOfFintype x ∈ G ∧
    (∀ i : Fin n, (ν : Measure S).rnDeriv (α : Measure S) (x i) ≠ 0 ∧
      (ν : Measure S).rnDeriv (α : Measure S) (x i) ≠ ∞) ∧
    (∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i)) ≤ (n : ℝ) * c_kl ∧
    interactionUStatSum W x ≤ (c_int : EReal)}

private lemma measurableSet_gibbsGoodEvent (α ν : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) (c_kl c_int : ℝ) (n : ℕ) [NeZero n] :
    MeasurableSet (gibbsGoodEvent α ν W G c_kl c_int n) := by
  have h2 : MeasurableSet {x : Fin n → S |
      ∀ i : Fin n, (ν : Measure S).rnDeriv (α : Measure S) (x i) ≠ 0 ∧
        (ν : Measure S).rnDeriv (α : Measure S) (x i) ≠ ∞} := by
    convert MeasurableSet.iInter fun i : Fin n ↦
      ((Measure.measurable_rnDeriv (ν : Measure S) (α : Measure S)).comp
        (measurable_pi_apply i)) ((measurableSet_singleton 0).compl.inter
          (measurableSet_singleton ∞).compl) using 1
    ext; simp
  exact (measurable_empiricalMeasureOfFintype hG.measurableSet).inter <| h2.inter <|
    (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_llr (ν : Measure S) (α : Measure S)).comp (measurable_pi_apply i))
      measurable_const).inter <|
    measurableSet_le (measurable_interactionUStatSum hW_meas) measurable_const

private lemma gibbsUnnormalizedMeasure_ge_of_goodEvent {α ν : ProbabilityMeasure S}
    (hac : (ν : Measure S) ≪ (α : Measure S)) {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) (c_kl c_int : ℝ) (n : ℕ) [NeZero n] :
    Measure.pi (fun _ : Fin n ↦ (ν : Measure S)) (gibbsGoodEvent α ν W G c_kl c_int n) *
        ENNReal.ofReal (Real.exp (-((n : ℝ) * (c_kl + c_int)))) ≤
      ((gibbsUnnormalizedMeasure (α : Measure S) W n).map empiricalMeasureOfFintype) G := by
  set E_n := gibbsGoodEvent α ν W G c_kl c_int n
  have hE_meas : MeasurableSet E_n :=
    measurableSet_gibbsGoodEvent α ν hW_meas hG c_kl c_int n
  let f : S → ℝ≥0∞ := (ν : Measure S).rnDeriv (α : Measure S)
  let mα : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ (α : Measure S)
  let mν : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ (ν : Measure S)
  have hpi_dens : mν = mα.withDensity (fun x : Fin n → S ↦ ∏ i, f (x i)) := by
    have : ∀ _ : Fin n, SigmaFinite ((α : Measure S).withDensity f) := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hac]; infer_instance
    have hfactor : (fun _ : Fin n ↦ (α : Measure S).withDensity f) =
        fun _ ↦ (ν : Measure S) := funext fun _ ↦ Measure.withDensity_rnDeriv_eq _ _ hac
    simpa [hfactor, mα, mν] using
      TauCeti.pi_withDensity (fun _ : Fin n ↦ (α : Measure S)) (f := fun _ ↦ f)
        (fun _ ↦ Measure.measurable_rnDeriv _ _)
  have hν_le : mν E_n ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * c_kl)) * mα E_n := by
    rw [hpi_dens, withDensity_apply _ hE_meas]
    refine (setLIntegral_mono' hE_meas fun x hx ↦ ?_).trans_eq (setLIntegral_const _ _)
    rw [show (∏ i : Fin n, f (x i)) = ENNReal.ofReal (Real.exp
        (∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i))) by
      rw [← prod_ofReal_exp_eq]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [llr_def, Real.exp_log (ENNReal.toReal_pos (hx.2.1 i).1 (hx.2.1 i).2),
          ENNReal.ofReal_toReal (hx.2.1 i).2]]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx.2.2.1)
  have hkl_step : ENNReal.ofReal (Real.exp (-((n : ℝ) * c_kl))) * mν E_n ≤ mα E_n := by
    have hmul := mul_le_mul_of_nonneg_left hν_le
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * c_kl))))
    rwa [← mul_assoc, ofReal_exp_neg_mul_cancel, one_mul] at hmul
  have hint_step : ENNReal.ofReal (Real.exp (-((n : ℝ) * c_int))) * mα E_n ≤
      gibbsUnnormalizedMeasure (α : Measure S) W n E_n := by
    rw [gibbsUnnormalizedMeasure_def, withDensity_apply _ hE_meas, ← setLIntegral_const]
    refine setLIntegral_mono' hE_meas fun x hx ↦ ?_
    have htop : interactionUStatSum W x ≠ ⊤ :=
      (hx.2.2.2.trans_lt (EReal.coe_lt_top c_int)).ne
    lift interactionUStatSum W x to ℝ using ⟨htop, interactionUStatSum_ne_bot hW_bot x⟩ with u hu
    have hu_le : u ≤ c_int := EReal.coe_le_coe_iff.1 (hu ▸ hx.2.2.2)
    rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 <| by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hexp_split : ENNReal.ofReal (Real.exp (-((n : ℝ) * (c_kl + c_int)))) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) * c_int))) *
        ENNReal.ofReal (Real.exp (-((n : ℝ) * c_kl))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  calc mν E_n * ENNReal.ofReal (Real.exp (-((n : ℝ) * (c_kl + c_int))))
      = ENNReal.ofReal (Real.exp (-((n : ℝ) * c_int))) *
          (ENNReal.ofReal (Real.exp (-((n : ℝ) * c_kl))) * mν E_n) := by
        rw [mul_comm (mν E_n), hexp_split, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * c_int))) * mα E_n :=
        mul_le_mul_of_nonneg_left hkl_step bot_le
    _ ≤ gibbsUnnormalizedMeasure (α : Measure S) W n E_n := hint_step
    _ ≤ ((gibbsUnnormalizedMeasure (α : Measure S) W n).map empiricalMeasureOfFintype) G := by
        rw [Measure.map_apply measurable_empiricalMeasureOfFintype hG.measurableSet]
        exact measure_mono fun _ hx ↦ hx.1

/-- Pointwise `ε`-slack asymptotic lower bound on `gibbsUnnormalizedEmpiricalLaw` at any `ν ∈ G`
satisfying `HasIntegrablePotentials W ν`: for every `ε > 0`,
`-freeEnergy α W ν - 2 * ε ≤ liminf ((gibbsSpeed N n) * log (P_n^*(L_n ∈ G)))`. -/
theorem le_liminf_gibbsUnnormalizedEmpiricalLaw_sub_two_mul (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) {ν : ProbabilityMeasure S} (hνG : ν ∈ G)
    (hν_int : HasIntegrablePotentials W ν) {ε : ℝ} (hε : 0 < ε) :
    -freeEnergy α W ν - ((2 * ε : ℝ) : EReal) ≤
      liminf (fun n : {n : ℕ // N ≤ n} ↦
        ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n G)) atTop := by
  rcases eq_top_or_lt_top (freeEnergy α W ν) with htop | hfe
  · simp [htop]
  have hdom : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν := by
    by_contra hnot; rw [freeEnergy_of_not hnot] at hfe; exact lt_irrefl ⊤ hfe
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.1 hdom.1.ne
  have hW_toReal :=
    (hasIntegrablePotentials_iff_ae_ne_top_and_integrable_toReal hW_bot hW_meas ν).1 hν_int
  set D : ℝ := (klDiv (ν : Measure S) (α : Measure S)).toReal
  set M : ℝ := ∑ k : Finset.Icc 2 N,
    ∫ y, (W k y).toReal ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))
  have hD_eq : D = ∫ y, llr (ν : Measure S) (α : Measure S) y ∂(ν : Measure S) := by
    have hnn := integral_llr_add_sub_measure_univ_nonneg hac hllr_int
    simp only [probReal_univ, add_sub_cancel_right] at hnn
    dsimp only [D]; rw [klDiv_of_ac_of_integrable hac hllr_int]
    simpa only [probReal_univ, add_sub_cancel_right] using ENNReal.toReal_ofReal hnn
  have hfe_eq : freeEnergy α W ν = ((D + M : ℝ) : EReal) := by
    rw [freeEnergy_of_lt_top hdom.1 hdom.2, ← EReal.coe_ennreal_toReal hdom.1.ne, EReal.coe_add,
      coe_finset_sum_real]
    exact congrArg ((D : EReal) + ·) (Finset.sum_congr rfl fun k _ ↦
      macroscopicInteraction_eq_coe_integral_toReal
        ((hW_toReal k).1.mono fun y ht ↦ ⟨hW_bot k y, ht⟩) (hW_toReal k).2)
  let Pν : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ ↦ (ν : Measure S)
  let B : (n : {n : ℕ // N ≤ n}) → Set (ℕ → S) := fun n ↦
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    (fun (ω : ℕ → S) (i : Fin n.1) ↦ ω i) ⁻¹' gibbsGoodEvent α ν W G (D + ε) (M + ε) n.1
  have hB_meas : ∀ n : {n : ℕ // N ≤ n}, MeasurableSet (B n) := fun n ↦ by
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    exact (measurable_pi_iff.2 fun i : Fin n.1 ↦ measurable_pi_apply (i : ℕ))
      (measurableSet_gibbsGoodEvent α ν hW_meas hG (D + ε) (M + ε) n.1)
  have hB_ae : ∀ᵐ ω ∂Pν, ∀ᶠ n : {n : ℕ // N ≤ n} in atTop, ω ∈ B n := by
    have hgood := ae_all_iff.2 fun m : ℕ ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (ν : Measure S)) m).quasiMeasurePreserving.ae
        (ae_rnDeriv_ne_zero_and_ne_top hac)
    have hu_ae : ∀ᵐ ω ∂Pν, ∀ k : Finset.Icc 2 N,
        (∀ m : ℕ, erealUStat (W k) (fun i : Fin m ↦ ω i) =
          ((orderedUStatistic (fun y ↦ (W k y).toReal) (fun i : Fin m ↦ ω i) : ℝ) : EReal)) ∧
        Tendsto (fun m : ℕ ↦ orderedUStatistic (fun y ↦ (W k y).toReal) (fun i : Fin m ↦ ω i))
          atTop (𝓝 (∫ y, (W k y).toReal ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)))) :=
      ae_all_iff.2 fun k ↦ by
        filter_upwards [ae_tendsto_erealUStat_infinitePi ν (hW_meas k)
            ((hW_toReal k).1.mono fun y ht ↦ ⟨hW_bot k y, ht⟩) (hW_toReal k).2,
          ae_tendsto_uStatistic_infinitePi (ν : Measure S) (hW_meas k).ereal_toReal
            (hW_toReal k).2] with ω h1 h2 using ⟨h1.1, h2⟩
    filter_upwards [ae_eventually_mem_open_prefixEmpirical hN ν hG hνG, hgood,
      TauCeti.Probability.strong_law_ae_infinitePi (ν : Measure S) hllr_int, hu_ae]
      with ω ho hg hl hu
    rw [← hD_eq] at hl
    have hl_sub := (hl.comp (map_val_atTop_subtype N).le).eventually
      (Iio_mem_nhds (lt_add_of_pos_right D hε))
    have hu_sum : Tendsto (fun m : ℕ ↦ ∑ k : Finset.Icc 2 N,
        orderedUStatistic (fun y ↦ (W k y).toReal) (fun i : Fin m ↦ ω i)) atTop (𝓝 M) :=
      tendsto_sum_finset _ fun k _ ↦ (hu k).2
    have hu_sub := (hu_sum.comp (map_val_atTop_subtype N).le).eventually
      (Iio_mem_nhds (lt_add_of_pos_right M hε))
    filter_upwards [ho, hl_sub, hu_sub] with n hno hnl hnu
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.2 (by have := n.2; omega)
    have hllr_le : (∑ i : Fin n.1, llr (ν : Measure S) (α : Measure S) (ω i)) ≤
        (n.1 : ℝ) * (D + ε) := by
      simp only [Function.comp_apply, smul_eq_mul] at hnl
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ llr (ν : Measure S) (α : Measure S) (ω i)) n.1,
        inv_mul_lt_iff₀ hn_pos] at hnl
      exact hnl.le
    have hU_le : interactionUStatSum W (fun i : Fin n.1 ↦ ω i) ≤ ((M + ε : ℝ) : EReal) := by
      rw [interactionUStatSum_def, show (∑ k : Finset.Icc 2 N,
          erealUStat (W k) (fun i : Fin n.1 ↦ ω i)) =
          ((∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal)
            (fun i : Fin n.1 ↦ ω i) : ℝ) : EReal) by
        rw [coe_finset_sum_real]; exact Finset.sum_congr rfl fun k _ ↦ (hu k).1 n.1]
      exact EReal.coe_le_coe_iff.2 hnu.le
    exact ⟨hno, fun i ↦ hg i, hllr_le, hU_le⟩
  have : Nonempty {n : ℕ // N ≤ n} := ⟨⟨N, le_rfl⟩⟩
  have hfatou : (1 : ℝ≥0∞) ≤ liminf (fun n ↦ Pν (B n)) atTop := by
    have hae : ∀ᵐ ω ∂Pν,
        (1 : ℝ≥0∞) = liminf (fun n ↦ (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) atTop := by
      filter_upwards [hB_ae] with ω hω
      have hev : (fun n ↦ (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =ᶠ[atTop] fun _ ↦ 1 :=
        hω.mono fun n hn ↦ by simp [hn]
      rw [liminf_congr hev, liminf_const]
    calc (1 : ℝ≥0∞) = ∫⁻ _ : ℕ → S, 1 ∂Pν := by simp
      _ = ∫⁻ ω, liminf (fun n ↦ (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) atTop ∂Pν :=
          lintegral_congr_ae hae
      _ ≤ liminf (fun n ↦ ∫⁻ ω, (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂Pν) atTop :=
          lintegral_liminf_le fun n ↦ measurable_const.indicator (hB_meas n)
      _ = liminf (fun n ↦ Pν (B n)) atTop := by
          simp_rw [lintegral_indicator (hB_meas _), setLIntegral_const, one_mul]
  have hhalf : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop, (2 : ℝ≥0∞)⁻¹ < Pν (B n) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (by norm_num) hfatou)
  rw [show -freeEnergy α W ν - ((2 * ε : ℝ) : EReal) = ((-(D + M + 2 * ε) : ℝ) : EReal) by
    rw [hfe_eq, ← EReal.coe_neg, ← EReal.coe_sub]; congr 1; ring]
  have hlim_lower : Tendsto (fun n : {n : ℕ // N ≤ n} ↦
      ((((n.1 : ℝ)⁻¹ * Real.log (2⁻¹) - (D + M + 2 * ε) : ℝ) : EReal)))
      atTop (𝓝 ((-(D + M + 2 * ε) : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have hinv : Tendsto (fun n : {n : ℕ // N ≤ n} ↦ (n.1 : ℝ)⁻¹ * Real.log (2⁻¹))
        atTop (𝓝 0) := by
      simpa using ((NNReal.tendsto_coe.2 (tendsto_gibbsSpeed_zero N)).mul_const (Real.log (2⁻¹)))
    simpa using hinv.sub_const (D + M + 2 * ε)
  rw [← hlim_lower.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hhalf] with n hn_half
  let : NeZero n.1 := ⟨by have := n.2; omega⟩
  have hPB : Pν (B n) = Measure.pi (fun _ : Fin n.1 ↦ (ν : Measure S))
      (gibbsGoodEvent α ν W G (D + ε) (M + ε) n.1) := by
    have hmp := measurePreserving_infinitePi_prefix (ν : Measure S) n.1
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable
      (measurableSet_gibbsGoodEvent α ν hW_meas hG (D + ε) (M + ε) n.1)]
  have hbound : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-((n.1 : ℝ) * (D + M + 2 * ε)))) ≤
      gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n G := by
    rw [gibbsUnnormalizedEmpiricalLaw_eq_map, show D + M + 2 * ε = (D + ε) + (M + ε) by ring]
    exact (mul_le_mul_of_nonneg_right (hPB ▸ hn_half.le) bot_le).trans
      (gibbsUnnormalizedMeasure_ge_of_goodEvent hac hW_bot hW_meas hG (D + ε) (M + ε) n.1)
  have hspeed_nn : (0 : EReal) ≤ ((gibbsSpeed N n : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (gibbsSpeed N n).coe_nonneg
  have hmono := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hbound) hspeed_nn
  nth_rw 1 [gibbsSpeed_apply] at hmono
  rw [ENNReal.log_mul_add, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
    ENNReal.log_ofReal_of_pos (by norm_num), ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, ← EReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast, ← EReal.coe_mul] at hmono
  refine (EReal.coe_le_coe_iff.2 ?_).trans hmono
  have hn0 : (n.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := n.2; omega)
  exact le_of_eq (by field_simp; ring)

/-- Unnormalized Gibbs large-deviation open-set lower bound without any integrability assumption on
`W`: for every open set `G ⊆ ProbabilityMeasure S`, the scaled logarithmic `liminf` of
`gibbsUnnormalizedEmpiricalLaw` on `G` is at least `-inf {freeEnergy α W ν | ν ∈ G,
HasIntegrablePotentials W ν}`. -/
theorem liminf_gibbsUnnormalizedEmpiricalLaw_open_ge (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) :
    -(⨅ ν ∈ {ν : ProbabilityMeasure S | ν ∈ G ∧ HasIntegrablePotentials W ν},
        freeEnergy α W ν) ≤
      liminf (fun n : {n : ℕ // N ≤ n} ↦
        ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n G)) atTop := by
  rw [EReal.neg_le]
  refine le_iInf₂ fun ν ⟨hνG, hν_int⟩ ↦ EReal.neg_le.1 ?_
  rcases eq_top_or_lt_top (freeEnergy α W ν) with htop | hfe
  · simp [htop]
  lift freeEnergy α W ν to ℝ using ⟨hfe.ne, freeEnergy_ne_bot α W ν⟩ with F hF
  refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
  have hr_lt : r < -F := by rw [← EReal.coe_neg] at hr; exact EReal.coe_lt_coe_iff.1 hr
  set ε : ℝ := (-F - r) / 4
  have hstep := le_liminf_gibbsUnnormalizedEmpiricalLaw_sub_two_mul hN α hW_bot hW_meas hG hνG
    hν_int (show 0 < ε by dsimp only [ε]; linarith)
  rw [← hF, ← EReal.coe_neg, ← EReal.coe_sub] at hstep
  exact (EReal.coe_le_coe_iff.2 (by dsimp only [ε]; linarith)).trans hstep

/-- Unrestricted-infimum form of `liminf_gibbsUnnormalizedEmpiricalLaw_open_ge`: for every open
`G ⊆ ProbabilityMeasure S`, `-⨅ ν ∈ G, freeEnergy α W ν` bounds the scaled logarithmic `liminf` of
`gibbsUnnormalizedEmpiricalLaw` from below. -/
theorem liminf_gibbsUnnormalizedEmpiricalLaw_open_ge_biInf (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) :
    -(⨅ ν ∈ G, freeEnergy α W ν) ≤
      liminf (fun n : {n : ℕ // N ≤ n} ↦
        ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n G)) atTop := by
  rw [← biInf_freeEnergy_hasIntegrablePotentials_eq α W G]
  exact liminf_gibbsUnnormalizedEmpiricalLaw_open_ge hN α hW_bot hW_meas hG

/-- Partition-function logarithmic lower bound without any integrability assumption on `W`:
`-inf {freeEnergy α W ν | HasIntegrablePotentials W ν}` bounds the scaled logarithmic `liminf` of
`gibbsPartitionFun (α : Measure S) W n.1` from below. -/
theorem liminf_gibbsPartitionFun_ge (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k)) :
    -(⨅ ν ∈ {ν : ProbabilityMeasure S | HasIntegrablePotentials W ν},
        freeEnergy α W ν) ≤
      liminf (fun n : {n : ℕ // N ≤ n} ↦
        ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop := by
  have hlaw : ∀ n : {n : ℕ // N ≤ n},
      gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n Set.univ =
        gibbsPartitionFun (α : Measure S) W n.1 := fun n ↦ by
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    rw [gibbsUnnormalizedEmpiricalLaw_eq_map,
      Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ,
      Set.preimage_univ, gibbsPartitionFun_def]
  simpa only [Set.mem_univ, true_and, hlaw] using
    liminf_gibbsUnnormalizedEmpiricalLaw_open_ge hN α hW_bot hW_meas isOpen_univ

/-- Global-range infimum form of `liminf_gibbsPartitionFun_ge`:
`-sInf (Set.range (freeEnergy α W))` bounds the scaled logarithmic `liminf` of
`gibbsPartitionFun (α : Measure S) W n.1` from below. -/
theorem liminf_gibbsPartitionFun_ge_sInf_range (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k)) :
    -sInf (Set.range (freeEnergy α W)) ≤
      liminf (fun n : {n : ℕ // N ≤ n} ↦
        ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop := by
  rw [← biInf_univ_freeEnergy_hasIntegrablePotentials_eq_sInf_range α W]
  exact liminf_gibbsPartitionFun_ge hN α hW_bot hW_meas

/-- `ℕ`-indexed form of `liminf_gibbsPartitionFun_ge` at speed `natInvSpeed` (Eq. (3.5)). -/
theorem liminf_gibbsPartitionFun_natInvSpeed_ge (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k)) :
    -(⨅ ν ∈ {ν : ProbabilityMeasure S | HasIntegrablePotentials W ν},
        freeEnergy α W ν) ≤
      liminf (fun n : ℕ ↦
        ((natInvSpeed n : ℝ) : EReal) *
          ENNReal.log (gibbsPartitionFun (α : Measure S) W n)) atTop := by
  have hmap :
      Filter.map (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
        ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop =
      Filter.map (fun n : ℕ ↦ ((natInvSpeed n : ℝ) : EReal) *
        ENNReal.log (gibbsPartitionFun (α : Measure S) W n)) atTop := by
    rw [← map_val_atTop_subtype N, Filter.map_map]
    congr 1; funext n; simp [gibbsSpeed_apply, natInvSpeed_apply]
  simpa only [liminf, hmap] using liminf_gibbsPartitionFun_ge hN α hW_bot hW_meas

/-- `ℕ`-indexed global-range infimum form of `liminf_gibbsPartitionFun_ge_sInf_range` at speed
`natInvSpeed`. -/
theorem liminf_gibbsPartitionFun_natInvSpeed_ge_sInf_range (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hW_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k)) :
    -sInf (Set.range (freeEnergy α W)) ≤
      liminf (fun n : ℕ ↦
        ((natInvSpeed n : ℝ) : EReal) *
          ENNReal.log (gibbsPartitionFun (α : Measure S) W n)) atTop := by
  rw [← biInf_univ_freeEnergy_hasIntegrablePotentials_eq_sInf_range α W]
  exact liminf_gibbsPartitionFun_natInvSpeed_ge hN α hW_bot hW_meas

end GibbsLowerBound

end Papers.arxiv_1804_02071

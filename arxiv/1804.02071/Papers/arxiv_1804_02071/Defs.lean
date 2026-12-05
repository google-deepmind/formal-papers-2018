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

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.SanovPolish
public import PaperLib.Statistics.Asymptotic.UStatistic
import PaperLib.Data.EReal.ENNReal
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Mean-Field Gibbs Measures, Free Energy, Rate Functionals, and Assumption `(A1)`

Foundational definitions, large-deviation bridges, mean-field Gibbs measures, macroscopic
interaction functionals, free energy, rate functionals, and Remark 2.3(2) for Wei Liu and Liming Wu,
*Large deviations for empirical measures of mean-field Gibbs measures* (`arXiv:1804.02071v2`).

## Main declarations

- `natInvSpeed`, `gibbsSpeed`, `map_val_atTop_subtype`, `hasLDP_empiricalMeasure_gibbsSpeed`:
  inverse speeds on `ℕ` and `{n : ℕ // N ≤ n}`, `atTop` reindexing, and Sanov's theorem.
- `IsRateFunction`, `HasLDPLowerBound`, `HasLDPUpperBound`, `exists_isMinOn_of_isGoodRateFunction`:
  Definitions 2.1 and 2.2(a)–(c) and infimum attainment on nonempty closed sets.
- `InteractionFamily`, `potPos`, `potNeg`, `erealUStat`, `interactionUStatSum`, `gibbsHamiltonian`:
  `EReal`-valued `k`-body interaction potentials, `U`-statistics, and `n`-particle Hamiltonian.
- `confiningNorm`, `confiningProbMeasure`, `rawPartitionFun`, `rawGibbsMeasure`,
  `gibbsUnnormalizedMeasure`, `gibbsPartitionFun`, `gibbsMeasure`, `gibbsEmpiricalLaw`,
  `gibbsUnnormalizedEmpiricalLaw`: raw and reduced Gibbs measures and empirical laws.
- `HasIntegrableNegPart`, `macroscopicInteraction`, `freeEnergy`, `gibbsRateFunction`: macroscopic
  interaction `\mathcal{W}^{(k)}(ν)`, free energy `H_W(ν)`, and rate functional `I_W(ν)`.
- `InteractionHypothesisA1`, `InteractionHypothesisA1PerOrder`,
  `integrable_potNeg_of_klDiv_lt_top`, `sInf_freeEnergy_lt_top`, `gibbsPartitionFun_ne_zero`:
  Assumption `(A1)`, Remark 2.3(2), finiteness of `inf H_W < +∞`, and `\widetilde{Z}_n ≠ 0`.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Sections 1–2.2):
- Eqs. (1.1), (1.3), (1.4) (`main.tex:157–177`): `erealUStat`,
  `interactionUStatSum`, `gibbsHamiltonian`, `rawPartitionFun`, `rawGibbsMeasure`.
- Definition 2.1 (`main.tex:211–216`): `IsRateFunction`,
  `isRateFunction_iff_forall_isClosed_sublevel`, `exists_isMinOn_of_isGoodRateFunction`.
- Definition 2.2 (Eqs. (2.1)–(2.2), `main.tex:219–235`):
  `HasLDPLowerBound`, `HasLDPUpperBound`, `hasLDP_and_isGoodRateFunction_iff`.
- Eqs. (2.3)–(2.5), (3.1) (`main.tex:246–254`, `389`):
  `confiningNorm`, `confiningProbMeasure`, `gibbsUnnormalizedMeasure`, `gibbsPartitionFun`,
  `gibbsMeasure`, `rawPartitionFun_eq_pow_mul_gibbsPartitionFun`, `rawGibbsMeasure_eq_gibbsMeasure`,
  `gibbsMeasure_zero_interaction`.
- Eqs. (2.6)–(2.8), (2.12) (`main.tex:257–276`, `327`):
  `HasIntegrableNegPart`, `macroscopicInteraction`, `freeEnergy`, `gibbsRateFunction`.
- Assumption `(A1)` (Eqs. (2.9)–(2.10), `main.tex:282–288`) and Remark 2.3(2)
  (`main.tex:297–302`): `InteractionHypothesisA1`, `InteractionHypothesisA1PerOrder`,
  `lintegral_potNeg_le_klDiv_add_log`, `integrable_potNeg_of_klDiv_lt_top`,
  `integral_potNeg_le_klDiv_add_log`, `sInf_freeEnergy_lt_top`, `gibbsPartitionFun_ne_zero`.

## Formalization Notes

In Assumption `(A1)` (Eq. (2.9), `main.tex:282–285`), the clause "For each `2 ≤ k ≤ N` ...
`H(ν|α) + ∫ W^{(k),+} dν^{⊗ k} < +∞` for some `ν ∈ M_1(S)`" requires a single common state `ν`
shared across all `2 ≤ k ≤ N` (`InteractionHypothesisA1`) when `N ≥ 3` (the two quantifier orders
coincide for `N = 2`; see `Papers.arxiv_1804_02071.Examples` and
`Papers/arxiv-1804.02071/README.md` under `## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Section 2.1 Preliminaries: Speeds, Rate Functions, and Sanov Reindexing -/
/-- Inverse natural-number speed `n ↦ (n : ℝ≥0)⁻¹` (equal to `0` at `n = 0`). -/
def natInvSpeed (n : ℕ) : ℝ≥0 := ((n : ℝ≥0))⁻¹
/-- Definitional formula for `natInvSpeed`. -/
theorem natInvSpeed_def : natInvSpeed = fun n : ℕ ↦ ((n : ℝ≥0))⁻¹ := by rfl
/-- Evaluation of `natInvSpeed`. -/
@[simp] theorem natInvSpeed_apply (n : ℕ) : natInvSpeed n = ((n : ℝ≥0))⁻¹ := by rfl
/-- Speed `n ↦ (n.1 : ℝ≥0)⁻¹` indexed on `{n : ℕ // N ≤ n}`. -/
def gibbsSpeed (N : ℕ) (n : {n : ℕ // N ≤ n}) : ℝ≥0 := ((n.1 : ℝ≥0))⁻¹
/-- Definitional formula for `gibbsSpeed`. -/
theorem gibbsSpeed_def (N : ℕ) : gibbsSpeed N = fun n : {n : ℕ // N ≤ n} ↦ ((n.1 : ℝ≥0))⁻¹ := by
  rfl
/-- Evaluation of `gibbsSpeed`. -/
@[simp] theorem gibbsSpeed_apply (N : ℕ) (n : {n : ℕ // N ≤ n}) :
    gibbsSpeed N n = ((n.1 : ℝ≥0))⁻¹ := by rfl
/-- Positivity of `gibbsSpeed N` whenever `1 ≤ N` (in particular when `2 ≤ N`). -/
theorem gibbsSpeed_pos {N : ℕ} (hN : 1 ≤ N) (n : {n : ℕ // N ≤ n}) : 0 < gibbsSpeed N n := by
  rw [gibbsSpeed_apply]; exact inv_pos.2 (Nat.cast_pos.2 (hN.trans n.2))

private lemma map_sub_atTop_subtype (N d : ℕ) :
    map (fun n : {n : ℕ // N ≤ n} ↦ n.1 - d) atTop = atTop := by
  have : Nonempty {n : ℕ // N ≤ n} := ⟨⟨N, le_rfl⟩⟩; ext s; simp only [mem_map, mem_atTop_sets]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, fun m hm ↦ by
      simpa using ha ⟨m + d, a.2.trans (by omega)⟩ (show a.1 ≤ m + d by omega)⟩,
    fun ⟨M, hM⟩ ↦ ⟨⟨max N (M + d), le_max_left _ _⟩, fun b hb ↦
      hM (b.1 - d) (by have := (le_max_right N (M + d)).trans hb; omega)⟩⟩
/-- Map of `Subtype.val` along `atTop` on `{n : ℕ // N ≤ n}` equals `atTop` on `ℕ`. -/
theorem map_val_atTop_subtype (N : ℕ) :
    map (fun n : {n : ℕ // N ≤ n} ↦ n.1) atTop = atTop := by
  simpa using map_sub_atTop_subtype N 0
/-- `gibbsSpeed N` tends to `0` along `atTop` on `{n : ℕ // N ≤ n}`. -/
theorem tendsto_gibbsSpeed_zero (N : ℕ) : Tendsto (gibbsSpeed N) atTop (𝓝 0) := by
  have h0 : Tendsto natInvSpeed atTop (𝓝 0) :=
    NNReal.tendsto_coe.1 (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact h0.comp (map_val_atTop_subtype N).le

section RateAndLDP
variable {ι X : Type*} [TopologicalSpace X]
/-- Definition 2.1: lower semicontinuous rate function. -/
abbrev IsRateFunction (I : X → ℝ≥0∞) : Prop := LowerSemicontinuous I
/-- Sublevel-set characterization of Definition 2.1. -/
theorem isRateFunction_iff_forall_isClosed_sublevel {I : X → ℝ≥0∞} :
    IsRateFunction I ↔ ∀ L : ℝ≥0, IsClosed {x | I x ≤ (L : ℝ≥0∞)} := by
  rw [IsRateFunction, lowerSemicontinuous_iff_isClosed_preimage]
  exact ⟨fun h L ↦ h L, fun h y ↦ (eq_or_ne y ∞).elim (fun hy ↦ by
    subst hy; convert isClosed_univ; ext; simp) (fun hy ↦ by lift y to ℝ≥0 using hy; exact h y)⟩
/-- Every good rate function attains its infimum on every nonempty closed set (`main.tex:216`). -/
theorem exists_isMinOn_of_isGoodRateFunction {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) : ∃ x ∈ F, IsMinOn I F x := by
  by_cases htop : ∀ x ∈ F, I x = ∞
  · obtain ⟨x₀, hx₀⟩ := hne; exact ⟨x₀, hx₀, fun y hy ↦ by simp [htop x₀ hx₀, htop y hy]⟩
  · push Not at htop; obtain ⟨x₁, hx₁F, hx₁top⟩ := htop
    have hne' : ({x | I x ≤ I x₁} ∩ F).Nonempty := ⟨x₁, show I x₁ ≤ I x₁ from le_rfl, hx₁F⟩
    obtain ⟨x₀, ⟨hx₀_le, hx₀F⟩, hx₀_min⟩ := (hI.lowerSemicontinuous.lowerSemicontinuousOn _
      ).exists_isMinOn hne' ((hI.isCompact_sublevel (I x₁) hx₁top).inter_right hF)
    exact ⟨x₀, hx₀F, fun y hyF ↦ if hy : I y ≤ I x₁ then hx₀_min ⟨hy, hyF⟩
      else hx₀_le.trans (le_of_not_ge hy)⟩
/-- Definition 2.2(a) (Eq. (2.1)): large-deviation open-set lower bound at speed `ε`. -/
def HasLDPLowerBound [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X)
    (I : X → ℝ≥0∞) : Prop := ∀ G : Set X, IsOpen G →
  -(↑(sInf (I '' G)) : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l
/-- Definitional unfolding of `HasLDPLowerBound`. -/
theorem hasLDPLowerBound_def [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X)
    (I : X → ℝ≥0∞) : HasLDPLowerBound l ε μ I ↔ ∀ G : Set X, IsOpen G →
      -(↑(sInf (I '' G)) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := Iff.rfl
/-- Definition 2.2(b) (Eq. (2.2)): large-deviation closed-set upper bound at speed `ε`. -/
def HasLDPUpperBound [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X)
    (I : X → ℝ≥0∞) : Prop := ∀ F : Set X, IsClosed F →
  limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤ -(↑(sInf (I '' F)) : EReal)
/-- Definitional unfolding of `HasLDPUpperBound`. -/
theorem hasLDPUpperBound_def [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X)
    (I : X → ℝ≥0∞) : HasLDPUpperBound l ε μ I ↔ ∀ F : Set X, IsClosed F →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
        -(↑(sInf (I '' F)) : EReal) := Iff.rfl
/-- Definition 2.2(c): `HasLDP ∧ IsGoodRateFunction` via open/closed bounds. -/
theorem hasLDP_and_isGoodRateFunction_iff [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} : HasLDP l ε μ I ∧ IsGoodRateFunction I ↔
      HasLDPLowerBound l ε μ I ∧ HasLDPUpperBound l ε μ I ∧ IsGoodRateFunction I := by
  rw [hasLDP_iff_sInf_image, hasLDPLowerBound_def, hasLDPUpperBound_def]
  exact ⟨fun ⟨⟨_, hlow, hup⟩, hgood⟩ ↦ ⟨hlow, hup, hgood⟩,
    fun ⟨hlow, hup, hgood⟩ ↦ ⟨⟨hgood.lowerSemicontinuous, hlow, hup⟩, hgood⟩⟩
/-- Reindexing equivalence between `HasLDP` on `{n : ℕ // N ≤ n}` and `HasLDP` on `ℕ`. -/
theorem hasLDP_gibbsSpeed_iff_natInvSpeed [MeasurableSpace X] {N : ℕ}
    {μ : {n : ℕ // N ≤ n} → Measure X} {μ' : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hμ : ∀ n (hn : N ≤ n), μ ⟨n, hn⟩ = μ' n) :
    HasLDP atTop (gibbsSpeed N) μ I ↔ HasLDP atTop natInvSpeed μ' I := by
  have h (A : Set X) : map (fun n ↦ ((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log (μ n A)) atTop =
      map (fun n ↦ ((natInvSpeed n : ℝ) : EReal) * ENNReal.log (μ' n A)) atTop := by
    rw [← map_val_atTop_subtype N, map_map]; congr 1; ext ⟨n, hn⟩; simp [hμ n hn]
  simp only [hasLDP_iff_sInf_image, liminf, limsup, h]
end RateAndLDP
/-- Law of the `n`-particle empirical measure under `α^{⊗ n}`, indexed on `{n : ℕ // N ≤ n}`. -/
def piEmpiricalLaw {S : Type*} [MeasurableSpace S] (N : ℕ) (α : Measure S)
    (n : {n : ℕ // N ≤ n}) : Measure (ProbabilityMeasure S) :=
  if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
    (Measure.pi fun _ : Fin n.1 ↦ α).map empiricalMeasureOfFintype else 0
/-- Definitional formula for `piEmpiricalLaw`. -/
theorem piEmpiricalLaw_def {S : Type*} [MeasurableSpace S] (N : ℕ) (α : Measure S)
    (n : {n : ℕ // N ≤ n}) : piEmpiricalLaw N α n =
      if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
        (Measure.pi fun _ : Fin n.1 ↦ α).map empiricalMeasureOfFintype else 0 := by rfl
/-- Unfolding `piEmpiricalLaw` when `n.1` is nonzero. -/
@[simp] theorem piEmpiricalLaw_eq_map {S : Type*} [MeasurableSpace S] (N : ℕ) (α : Measure S)
    (n : {n : ℕ // N ≤ n}) [NeZero n.1] : piEmpiricalLaw N α n =
      (Measure.pi fun _ : Fin n.1 ↦ α).map empiricalMeasureOfFintype := by
  simp [piEmpiricalLaw, Nat.pos_of_ne_zero (NeZero.ne n.1)]
/-- Pullback of Polish-space Sanov's theorem to `{n : ℕ // N ≤ n}` at speed `gibbsSpeed N`. -/
theorem hasLDP_empiricalMeasure_gibbsSpeed {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S) :
    HasLDP atTop (gibbsSpeed N) (piEmpiricalLaw N (α : Measure S)) (sanovRate α) := by
  have hsanov := hasLDP_empiricalMeasure_polish α; rw [hasLDP_iff_sInf_image] at hsanov ⊢
  have h (A : Set (ProbabilityMeasure S)) : map (fun n ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (piEmpiricalLaw N (α : Measure S) n A)) atTop = map (fun m : ℕ ↦
        (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (((Measure.pi
          fun _ : Fin (m + 1) ↦ (α : Measure S)).map empiricalMeasureOfFintype) A)) atTop := by
    rw [← map_sub_atTop_subtype N 1, map_map]; congr 1; ext n
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    let e : Fin ((n.1 - 1) + 1) ≃ Fin n.1 := finCongr (by have := n.2; omega)
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n.1 ↦ (α : Measure S)) e
    have hlaw : piEmpiricalLaw N (α : Measure S) n = (Measure.pi fun _ : Fin ((n.1 - 1) + 1) ↦
        (α : Measure S)).map empiricalMeasureOfFintype := by
      rw [piEmpiricalLaw_eq_map, ← hmp.map_eq,
        Measure.map_map measurable_empiricalMeasureOfFintype hmp.measurable]
      exact congrArg (Measure.map · _) (funext (empiricalMeasureOfFintype_comp_equiv e.symm))
    simp only [comp_apply, hlaw, gibbsSpeed_apply]
    rw [show (((n.1 - 1 : ℕ) : ℝ≥0) + 1) = (n.1 : ℝ≥0) by exact_mod_cast (by have := n.2; omega)]
  simpa only [liminf, limsup, h] using hsanov

/-! ### 2. Confining Potential, `EReal` Potentials, Hamiltonian, and Gibbs Measures -/
/-- Family of `k`-body extended-real interaction potentials `(W^{(k)})_{2 ≤ k ≤ N}`. -/
abbrev InteractionFamily (S : Type*) (N : ℕ) := (k : Finset.Icc 2 N) → (Fin k.1 → S) → EReal

section PotParts
variable {α : Type*}
/-- Extended-real positive part `f⁺(y) := max(f(y), 0)` in `ℝ≥0∞`. -/
def potPos (f : α → EReal) (y : α) : ℝ≥0∞ := (max (f y) 0).toENNReal
/-- Definitional formula for `potPos`. -/
theorem potPos_def (f : α → EReal) (y : α) : potPos f y = (max (f y) 0).toENNReal := by rfl
/-- Real negative part `f⁻(y) := max(-f(y), 0)` in `ℝ` (vanishing at `⊤`). -/
def potNeg (f : α → EReal) (y : α) : ℝ := (max (-f y) 0).toReal
/-- Definitional formula for `potNeg`. -/
theorem potNeg_def (f : α → EReal) (y : α) : potNeg f y = (max (-f y) 0).toReal := by rfl
/-- Equivalence `potPos f y = (f y).toENNReal`. -/
theorem potPos_eq_toENNReal (f : α → EReal) (y : α) : potPos f y = (f y).toENNReal :=
  (le_total 0 (f y)).elim (fun h ↦ by simp [potPos, max_eq_left h])
    (fun h ↦ by simp [potPos, max_eq_right h, EReal.toENNReal_of_nonpos h])
/-- Nonnegativity of `potNeg`. -/
theorem potNeg_nonneg (f : α → EReal) (y : α) : 0 ≤ potNeg f y :=
  EReal.toReal_nonneg (le_max_right _ _)
/-- On finite real values `f y = r`, `potPos f y = ENNReal.ofReal (max r 0)`. -/
theorem potPos_of_eq_coe {f : α → EReal} {y : α} {r : ℝ} (h : f y = r) :
    potPos f y = ENNReal.ofReal (max r 0) := by
  rw [potPos_eq_toENNReal, h, EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]
  exact (le_total 0 r).elim (fun hr ↦ by rw [max_eq_left hr])
    (fun hr ↦ by rw [max_eq_right hr, ENNReal.ofReal_of_nonpos hr, ENNReal.ofReal_zero])
/-- On finite real values `f y = r`, `potNeg f y = max (-r) 0`. -/
theorem potNeg_of_eq_coe {f : α → EReal} {y : α} {r : ℝ} (h : f y = r) :
    potNeg f y = max (-r) 0 := by
  rw [potNeg, h, ← EReal.coe_neg]; exact (le_total 0 (-r)).elim
    (fun hr ↦ by rw [max_eq_left (EReal.coe_nonneg.2 hr), max_eq_left hr, EReal.toReal_coe])
    (fun hr ↦ by rw [max_eq_right (EReal.coe_nonpos.2 hr), max_eq_right hr, EReal.toReal_zero])
/-- Decomposition `f y = potPos f y - potNeg f y` whenever `f y ≠ ⊥`. -/
theorem eq_potPos_sub_potNeg {f : α → EReal} {y : α} (hy : f y ≠ ⊥) :
    f y = (potPos f y : EReal) - (potNeg f y : EReal) := by
  rcases eq_or_ne (f y) ⊤ with htop | htop; · simp [potPos, potNeg, htop]
  lift f y to ℝ using ⟨htop, hy⟩ with r hr
  rw [potPos_of_eq_coe hr.symm, potNeg_of_eq_coe hr.symm, EReal.coe_ennreal_ofReal,
    max_eq_left (le_max_right r 0), ← EReal.coe_sub]; congr 1
  exact (le_total 0 r).elim (fun h ↦ by simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)])
    (fun h ↦ by simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)])
/-- Measurability of `potPos f` from `Measurable f`. -/
theorem measurable_potPos [MeasurableSpace α] {f : α → EReal} (hf : Measurable f) :
    Measurable (potPos f) := (hf.max measurable_const).ereal_toENNReal
/-- Measurability of `potNeg f` from `Measurable f`. -/
theorem measurable_potNeg [MeasurableSpace α] {f : α → EReal} (hf : Measurable f) :
    Measurable (potNeg f) := (hf.neg.max measurable_const).ereal_toReal
end PotParts

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical induction s using Finset.induction_on <;> simp_all
private lemma finset_sum_ne_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  classical induction s using Finset.induction_on <;> simp_all [EReal.add_ne_top]
private lemma coe_nonneg_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) * z ≠ ⊥ := by
  induction z with
  | bot => exact (hz rfl).elim
  | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rcases hc.eq_or_lt with rfl | hpos <;> simp [EReal.coe_mul_top_of_pos, *]

section UStatHamiltonian
variable {S : Type*}
/-- `EReal`-valued complete ordered `U`-statistic of order `k` (`main.tex:162`). -/
def erealUStat {k n : ℕ} (Φ : (Fin k → S) → EReal) (x : Fin n → S) : EReal :=
  ((((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ∑ e : Fin k ↪ Fin n, Φ (x ∘ e)
/-- Definitional formula for `erealUStat`. -/
theorem erealUStat_def {k n : ℕ} (Φ : (Fin k → S) → EReal) (x : Fin n → S) :
    erealUStat Φ x = ((((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ∑ e : Fin k ↪ Fin n, Φ (x ∘ e) := by rfl
/-- If `Φ` never takes the value `⊥`, neither does `erealUStat Φ`. -/
theorem erealUStat_ne_bot {k n : ℕ} {Φ : (Fin k → S) → EReal} (hΦ : ∀ y, Φ y ≠ ⊥)
    (x : Fin n → S) : erealUStat Φ x ≠ ⊥ :=
  coe_nonneg_mul_ne_bot (by positivity) (finset_sum_ne_bot _ fun e _ ↦ hΦ (x ∘ e))
/-- Agreement of `erealUStat Φ` with `orderedUStatistic φ` on real-valued kernels. -/
theorem erealUStat_eq_orderedUStatistic {k n : ℕ} {Φ : (Fin k → S) → EReal} {φ : (Fin k → S) → ℝ}
    (hΦ : ∀ y, Φ y = (φ y : EReal)) (x : Fin n → S) :
    erealUStat Φ x = ((orderedUStatistic φ x : ℝ) : EReal) := by
  have hs (s : Finset (Fin k ↪ Fin n)) :
      (∑ e ∈ s, (φ (x ∘ e) : EReal)) = ((∑ e ∈ s, φ (x ∘ e) : ℝ) : EReal) := by
    classical induction s using Finset.induction_on <;> simp_all [EReal.coe_add]
  rw [erealUStat, orderedUStatistic_def, smul_eq_mul, EReal.coe_mul]; simp_rw [hΦ, hs]
/-- Total mean-field interaction `U`-statistic sum `∑_{k=2}^N U_n(W^{(k)})(x)` (Eq. (1.1)). -/
def interactionUStatSum {N : ℕ} (W : InteractionFamily S N) {n : ℕ} (x : Fin n → S) : EReal :=
  ∑ k : Finset.Icc 2 N, erealUStat (W k) x
/-- Definitional formula for `interactionUStatSum`. -/
theorem interactionUStatSum_def {N : ℕ} (W : InteractionFamily S N) {n : ℕ} (x : Fin n → S) :
    interactionUStatSum W x = ∑ k : Finset.Icc 2 N, erealUStat (W k) x := by rfl
/-- When all interaction potentials avoid `⊥`, `interactionUStatSum W x ≠ ⊥`. -/
theorem interactionUStatSum_ne_bot {N : ℕ} {W : InteractionFamily S N} (hW : ∀ k y, W k y ≠ ⊥)
    {n : ℕ} (x : Fin n → S) : interactionUStatSum W x ≠ ⊥ :=
  finset_sum_ne_bot _ fun k _ ↦ erealUStat_ne_bot (hW k) x
/-- Mean-field `n`-particle Hamiltonian `H_n(x)` (Eq. (1.1)). -/
def gibbsHamiltonian {N : ℕ} (V : S → EReal) (W : InteractionFamily S N) {n : ℕ}
    (x : Fin n → S) : EReal :=
  (∑ i : Fin n, V (x i)) + ((n : ℝ) : EReal) * interactionUStatSum W x
/-- Definitional formula for `gibbsHamiltonian`. -/
theorem gibbsHamiltonian_def {N : ℕ} (V : S → EReal) (W : InteractionFamily S N) {n : ℕ}
    (x : Fin n → S) : gibbsHamiltonian V W x =
      (∑ i : Fin n, V (x i)) + ((n : ℝ) : EReal) * interactionUStatSum W x := by rfl
end UStatHamiltonian

section MeasurableGibbs
variable {S : Type*} [MeasurableSpace S] {N : ℕ}
/-- Normalization constant `C := ∫_S exp(-V(x)) m(dx)` (Eq. (2.3)). -/
def confiningNorm (m : Measure S) (V : S → EReal) : ℝ≥0∞ := ∫⁻ x, EReal.exp (-V x) ∂m
/-- Definitional formula for `confiningNorm`. -/
theorem confiningNorm_def (m : Measure S) (V : S → EReal) :
    confiningNorm m V = ∫⁻ x, EReal.exp (-V x) ∂m := by rfl
/-- Reference probability measure `α(dx) := C⁻¹ exp(-V(x)) m(dx)` (Eq. (2.4)). -/
def confiningProbMeasure (m : Measure S) (V : S → EReal)
    (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞) : ProbabilityMeasure S :=
  let μ : Measure S := (confiningNorm m V)⁻¹ • m.withDensity (fun x ↦ EReal.exp (-V x))
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, withDensity_apply _ .univ, Measure.restrict_univ,
      confiningNorm]; exact ENNReal.inv_mul_cancel hC0 hCtop⟩
  μ.toProbabilityMeasure
/-- Underlying `Measure S` of `confiningProbMeasure`. -/
@[simp] theorem confiningProbMeasure_toMeasure (m : Measure S) (V : S → EReal)
    (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞) :
    (confiningProbMeasure m V hC0 hCtop : Measure S) =
      (confiningNorm m V)⁻¹ • m.withDensity (fun x ↦ EReal.exp (-V x)) := by
  simp [confiningProbMeasure]
/-- Measurability of `erealUStat Φ` from `Measurable Φ`. -/
theorem measurable_erealUStat {k n : ℕ} {Φ : (Fin k → S) → EReal} (hΦ_meas : Measurable Φ) :
    Measurable (erealUStat Φ : (Fin n → S) → EReal) := measurable_const.mul <|
  Finset.measurable_sum _ fun _ _ ↦
    hΦ_meas.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
/-- Measurability of `interactionUStatSum W` when each `W k` is measurable. -/
theorem measurable_interactionUStatSum {n : ℕ} {W : InteractionFamily S N}
    (hW_meas : ∀ k, Measurable (W k)) :
    Measurable (interactionUStatSum W : (Fin n → S) → EReal) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_erealUStat (hW_meas k)
/-- Raw partition function `Z_n := ∫_{S^n} exp(-H_n(x)) m^{⊗ n}(dx)` (Eq. (1.4)). -/
def rawPartitionFun (m : Measure S) (V : S → EReal) (W : InteractionFamily S N) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → S, EReal.exp (-gibbsHamiltonian V W x) ∂(Measure.pi fun _ : Fin n ↦ m)
/-- Definitional formula for `rawPartitionFun`. -/
theorem rawPartitionFun_def (m : Measure S) (V : S → EReal) (W : InteractionFamily S N) (n : ℕ) :
    rawPartitionFun m V W n = ∫⁻ x : Fin n → S,
      EReal.exp (-gibbsHamiltonian V W x) ∂(Measure.pi fun _ : Fin n ↦ m) := by rfl
/-- Raw `n`-particle Gibbs measure `Z_n⁻¹ exp(-H_n(x)) m^{⊗ n}(dx)` (Eq. (1.3)). -/
def rawGibbsMeasure (m : Measure S) (V : S → EReal) (W : InteractionFamily S N)
    (n : ℕ) : Measure (Fin n → S) :=
  if rawPartitionFun m V W n ≠ 0 ∧ rawPartitionFun m V W n ≠ ∞ then (rawPartitionFun m V W n)⁻¹ •
    (Measure.pi fun _ : Fin n ↦ m).withDensity (fun x ↦ EReal.exp (-gibbsHamiltonian V W x))
  else Measure.pi fun _ : Fin n ↦ m
/-- Definitional formula for `rawGibbsMeasure`. -/
theorem rawGibbsMeasure_def (m : Measure S) (V : S → EReal) (W : InteractionFamily S N) (n : ℕ) :
    rawGibbsMeasure m V W n =
      if rawPartitionFun m V W n ≠ 0 ∧ rawPartitionFun m V W n ≠ ∞ then
        (rawPartitionFun m V W n)⁻¹ • (Measure.pi fun _ : Fin n ↦ m).withDensity
          (fun x ↦ EReal.exp (-gibbsHamiltonian V W x))
      else Measure.pi fun _ : Fin n ↦ m := by rfl
/-- Unnormalized reduced Gibbs measure `P_n^*` (Eq. (3.1)). -/
def gibbsUnnormalizedMeasure (α : Measure S) (W : InteractionFamily S N)
    (n : ℕ) : Measure (Fin n → S) := (Measure.pi fun _ : Fin n ↦ α).withDensity
  (fun x ↦ EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x))
/-- Definitional formula for `gibbsUnnormalizedMeasure`. -/
theorem gibbsUnnormalizedMeasure_def (α : Measure S) (W : InteractionFamily S N) (n : ℕ) :
    gibbsUnnormalizedMeasure α W n = (Measure.pi fun _ : Fin n ↦ α).withDensity
      (fun x ↦ EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x)) := by rfl
/-- Reduced partition function `\widetilde{Z}_n := P_n^*(S^n)` (Eq. (2.5)). -/
def gibbsPartitionFun (α : Measure S) (W : InteractionFamily S N) (n : ℕ) : ℝ≥0∞ :=
  gibbsUnnormalizedMeasure α W n Set.univ
/-- Definitional formula for `gibbsPartitionFun`. -/
theorem gibbsPartitionFun_def (α : Measure S) (W : InteractionFamily S N) (n : ℕ) :
    gibbsPartitionFun α W n = gibbsUnnormalizedMeasure α W n Set.univ := by rfl
/-- Lebesgue-integral representation of `gibbsPartitionFun`. -/
theorem gibbsPartitionFun_eq_lintegral (α : Measure S) (W : InteractionFamily S N) (n : ℕ) :
    gibbsPartitionFun α W n = ∫⁻ x : Fin n → S,
      EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) ∂(Measure.pi fun _ ↦ α) := by
  simp [gibbsPartitionFun, gibbsUnnormalizedMeasure, withDensity_apply _ .univ]
/-- Normalized mean-field Gibbs measure `P_n := \widetilde{Z}_n⁻¹ P_n^*` (Eq. (2.5)). -/
def gibbsMeasure (α : Measure S) (W : InteractionFamily S N) (n : ℕ) : Measure (Fin n → S) :=
  if gibbsPartitionFun α W n ≠ 0 ∧ gibbsPartitionFun α W n ≠ ∞ then
    (gibbsPartitionFun α W n)⁻¹ • gibbsUnnormalizedMeasure α W n else Measure.pi fun _ : Fin n ↦ α
/-- Definitional formula for `gibbsMeasure`. -/
theorem gibbsMeasure_def (α : Measure S) (W : InteractionFamily S N) (n : ℕ) :
    gibbsMeasure α W n = if gibbsPartitionFun α W n ≠ 0 ∧ gibbsPartitionFun α W n ≠ ∞ then
      (gibbsPartitionFun α W n)⁻¹ • gibbsUnnormalizedMeasure α W n
    else Measure.pi fun _ : Fin n ↦ α := by rfl
/-- Explicit normalization formula for `gibbsMeasure` when `0 < \widetilde{Z}_n < ∞`. -/
theorem gibbsMeasure_eq_inv_smul {α : Measure S} {W : InteractionFamily S N} {n : ℕ}
    (hZ0 : gibbsPartitionFun α W n ≠ 0) (hZtop : gibbsPartitionFun α W n ≠ ∞) :
    gibbsMeasure α W n = (gibbsPartitionFun α W n)⁻¹ • gibbsUnnormalizedMeasure α W n := by
  simp [gibbsMeasure, hZ0, hZtop]
/-- `gibbsMeasure α W n` is a probability measure whenever `0 < \widetilde{Z}_n < ∞`. -/
theorem isProbabilityMeasure_gibbsMeasure {α : Measure S} {W : InteractionFamily S N} {n : ℕ}
    (hZ0 : gibbsPartitionFun α W n ≠ 0) (hZtop : gibbsPartitionFun α W n ≠ ∞) :
    IsProbabilityMeasure (gibbsMeasure α W n) := ⟨by
  rw [gibbsMeasure_eq_inv_smul hZ0 hZtop, smul_apply, gibbsPartitionFun_def]
  exact ENNReal.inv_mul_cancel hZ0 hZtop⟩
/-- Unconditional `IsProbabilityMeasure` instance on `gibbsMeasure`. -/
instance instIsProbabilityMeasureGibbsMeasure (α : Measure S) [IsProbabilityMeasure α]
    (W : InteractionFamily S N) (n : ℕ) : IsProbabilityMeasure (gibbsMeasure α W n) := by
  by_cases hZ : gibbsPartitionFun α W n ≠ 0 ∧ gibbsPartitionFun α W n ≠ ∞
  · exact isProbabilityMeasure_gibbsMeasure hZ.1 hZ.2
  · rw [show gibbsMeasure α W n = Measure.pi fun _ ↦ α by simp [gibbsMeasure, hZ]]; infer_instance

private lemma neg_finset_sum_of_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : -(∑ i ∈ s, f i) = ∑ i ∈ s, -f i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.neg_add (.inl (hf a (by simp)))
      (.inr (finset_sum_ne_bot s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      sub_eq_add_neg, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma ereal_exp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    EReal.exp (∑ i ∈ s, f i) = ∏ i ∈ s, EReal.exp (f i) := by
  classical induction s using Finset.induction_on <;> simp_all [EReal.exp_add]
private lemma smul_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ≥0∞)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    c • μ.withDensity f = μ.withDensity (fun x ↦ c * f x) := by
  ext s hs; simp [smul_apply, withDensity_apply _ hs, lintegral_const_mul c hf]

section RawFactorization
variable (m : Measure S) [SigmaFinite m] {V : S → EReal} {W : InteractionFamily S N}
  (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V) (hW_bot : ∀ k y, W k y ≠ ⊥)
  (hW_meas : ∀ k, Measurable (W k)) (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞)
include hV_bot hV_meas hW_bot hW_meas

private lemma rawGibbs_withDensity_eq_pow_smul (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ m).withDensity (fun x ↦ EReal.exp (-gibbsHamiltonian V W x)) =
      (confiningNorm m V) ^ n •
        gibbsUnnormalizedMeasure (confiningProbMeasure m V hC0 hCtop : Measure S) W n := by
  set C := confiningNorm m V; let f : S → ℝ≥0∞ := fun x ↦ C⁻¹ * EReal.exp (-V x)
  have heV : Measurable (fun x ↦ EReal.exp (-V x)) := (measurable_neg.comp hV_meas).ereal_exp
  have hα : (confiningProbMeasure m V hC0 hCtop : Measure S) = m.withDensity f := by
    rw [confiningProbMeasure_toMeasure, smul_withDensity_eq m C⁻¹ heV]
  have : SigmaFinite (m.withDensity f) := hα ▸ inferInstance
  have hg : Measurable (fun x : Fin n → S ↦
      EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x)) :=
    (measurable_const.mul (measurable_interactionUStatSum hW_meas)).ereal_exp
  have hp : Measurable (fun x : Fin n → S ↦ ∏ i, f (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (heV.const_mul C⁻¹).comp (measurable_pi_apply i)
  rw [gibbsUnnormalizedMeasure, show Measure.pi (fun _ : Fin n ↦
      (confiningProbMeasure m V hC0 hCtop : Measure S)) = (Measure.pi fun _ ↦ m).withDensity
        (fun x ↦ ∏ i, f (x i)) from hα ▸ TauCeti.pi_withDensity _ fun _ ↦ heV.const_mul C⁻¹,
    ← withDensity_mul _ hp hg, smul_withDensity_eq _ (C ^ n) (hp.mul hg)]; congr 1; ext x
  rw [Pi.mul_apply, show (∏ i : Fin n, f (x i)) = (C ^ n)⁻¹ * EReal.exp (∑ i : Fin n, -V (x i)) by
      simp [f, Finset.prod_mul_distrib, ENNReal.inv_pow, ereal_exp_finset_sum], ← mul_assoc,
    ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero n hC0) (ENNReal.pow_ne_top hCtop), one_mul,
    ← EReal.exp_add, gibbsHamiltonian, EReal.neg_add (.inl (finset_sum_ne_bot _ fun i _ ↦
      hV_bot (x i))) (.inr (coe_nonneg_mul_ne_bot (Nat.cast_nonneg n)
        (interactionUStatSum_ne_bot hW_bot x))),
    neg_finset_sum_of_ne_bot _ fun i _ ↦ hV_bot (x i), neg_mul, sub_eq_add_neg]
/-- Partition-function identity `Z_n = C^n * \widetilde{Z}_n` (`main.tex:253`). -/
theorem rawPartitionFun_eq_pow_mul_gibbsPartitionFun (n : ℕ) :
    rawPartitionFun m V W n = (confiningNorm m V) ^ n *
      gibbsPartitionFun (confiningProbMeasure m V hC0 hCtop : Measure S) W n := by
  simpa [rawPartitionFun, gibbsPartitionFun, withDensity_apply _ .univ] using
    congrArg (· Set.univ)
      (rawGibbs_withDensity_eq_pow_smul m hV_bot hV_meas hW_bot hW_meas hC0 hCtop n)
/-- Equivalence between raw Gibbs measure Eq. (1.3) and rewritten Eq. (2.5). -/
theorem rawGibbsMeasure_eq_gibbsMeasure {n : ℕ}
    (hZ0 : gibbsPartitionFun (confiningProbMeasure m V hC0 hCtop : Measure S) W n ≠ 0)
    (hZtop : gibbsPartitionFun (confiningProbMeasure m V hC0 hCtop : Measure S) W n ≠ ∞) :
    rawGibbsMeasure m V W n =
      gibbsMeasure (confiningProbMeasure m V hC0 hCtop : Measure S) W n := by
  have hCn0 := pow_ne_zero n hC0; have hCntop := ENNReal.pow_ne_top (n := n) hCtop
  have hZeq := rawPartitionFun_eq_pow_mul_gibbsPartitionFun m hV_bot hV_meas hW_bot hW_meas
    hC0 hCtop n
  rw [rawGibbsMeasure, ite_eq_left ⟨hZeq ▸ mul_ne_zero hCn0 hZ0,
      hZeq ▸ ENNReal.mul_ne_top hCntop hZtop⟩, gibbsMeasure_eq_inv_smul hZ0 hZtop, hZeq,
    rawGibbs_withDensity_eq_pow_smul m hV_bot hV_meas hW_bot hW_meas hC0 hCtop n, smul_smul,
    ENNReal.mul_inv (.inl hCn0) (.inl hCntop), mul_comm (confiningNorm m V ^ n)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hCn0 hCntop, mul_one]
end RawFactorization
/-- Free-particle identity (`main.tex:253`) when `W = 0`. -/
theorem gibbsMeasure_zero_interaction (α : Measure S) [IsProbabilityMeasure α]
    {W : InteractionFamily S N} (hW : ∀ k y, W k y = 0) (n : ℕ) :
    gibbsPartitionFun α W n = 1 ∧ gibbsMeasure α W n = Measure.pi fun _ : Fin n ↦ α := by
  have hun : gibbsUnnormalizedMeasure α W n = Measure.pi fun _ ↦ α := by
    simp [gibbsUnnormalizedMeasure, interactionUStatSum, erealUStat, hW]
  have hZ : gibbsPartitionFun α W n = 1 := by rw [gibbsPartitionFun, hun, measure_univ]
  exact ⟨hZ, by rw [gibbsMeasure_eq_inv_smul (by simp [hZ]) (by simp [hZ]), hZ, inv_one, one_smul,
    hun]⟩
/-- Law of the empirical measure `L_n` under `P_n` (Eq. (2.5)). -/
def gibbsEmpiricalLaw (α : Measure S) (W : InteractionFamily S N)
    (n : {n : ℕ // N ≤ n}) : Measure (ProbabilityMeasure S) :=
  if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
    (gibbsMeasure α W n.1).map empiricalMeasureOfFintype else 0
/-- Definitional formula for `gibbsEmpiricalLaw`. -/
theorem gibbsEmpiricalLaw_def (α : Measure S) (W : InteractionFamily S N)
    (n : {n : ℕ // N ≤ n}) : gibbsEmpiricalLaw α W n =
      if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
        (gibbsMeasure α W n.1).map empiricalMeasureOfFintype else 0 := by rfl
/-- Law of the empirical measure `L_n` under `P_n^*` (Eq. (3.1)). -/
def gibbsUnnormalizedEmpiricalLaw (α : Measure S) (W : InteractionFamily S N)
    (n : {n : ℕ // N ≤ n}) : Measure (ProbabilityMeasure S) :=
  if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
    (gibbsUnnormalizedMeasure α W n.1).map empiricalMeasureOfFintype else 0
/-- Definitional formula for `gibbsUnnormalizedEmpiricalLaw`. -/
theorem gibbsUnnormalizedEmpiricalLaw_def (α : Measure S) (W : InteractionFamily S N)
    (n : {n : ℕ // N ≤ n}) : gibbsUnnormalizedEmpiricalLaw α W n =
      if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
        (gibbsUnnormalizedMeasure α W n.1).map empiricalMeasureOfFintype else 0 := by rfl
/-- Unfolding `gibbsEmpiricalLaw` when `n.1` is nonzero. -/
@[simp] theorem gibbsEmpiricalLaw_eq_map (α : Measure S) (W : InteractionFamily S N)
    (n : {n : ℕ // N ≤ n}) [NeZero n.1] :
    gibbsEmpiricalLaw α W n = (gibbsMeasure α W n.1).map empiricalMeasureOfFintype := by
  simp [gibbsEmpiricalLaw, Nat.pos_of_ne_zero (NeZero.ne n.1)]
/-- Unfolding `gibbsUnnormalizedEmpiricalLaw` when `n.1` is nonzero. -/
@[simp] theorem gibbsUnnormalizedEmpiricalLaw_eq_map (α : Measure S) (W : InteractionFamily S N)
    (n : {n : ℕ // N ≤ n}) [NeZero n.1] : gibbsUnnormalizedEmpiricalLaw α W n =
      (gibbsUnnormalizedMeasure α W n.1).map empiricalMeasureOfFintype := by
  simp [gibbsUnnormalizedEmpiricalLaw, Nat.pos_of_ne_zero (NeZero.ne n.1)]
/-- `gibbsEmpiricalLaw α W n` is a probability measure when `1 ≤ N`. -/
theorem isProbabilityMeasure_gibbsEmpiricalLaw (hN : 1 ≤ N) (α : Measure S)
    [IsProbabilityMeasure α] (W : InteractionFamily S N) (n : {n : ℕ // N ≤ n}) :
    IsProbabilityMeasure (gibbsEmpiricalLaw α W n) := by
  let : NeZero n.1 := ⟨by have := n.2; omega⟩; rw [gibbsEmpiricalLaw_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_empiricalMeasureOfFintype.aemeasurable).2 inferInstance

/-! ### 3. Macroscopic Interaction, Free Energy, and Rate Functional -/
/-- Integrability condition `W^{(k),-} ∈ L^1(ν^{⊗ k})` for all `2 ≤ k ≤ N` (`main.tex:266`). -/
def HasIntegrableNegPart (W : InteractionFamily S N) (ν : ProbabilityMeasure S) : Prop :=
  ∀ k : Finset.Icc 2 N, Integrable (potNeg (W k)) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))
/-- Definitional unfolding of `HasIntegrableNegPart`. -/
theorem hasIntegrableNegPart_iff {W : InteractionFamily S N} {ν : ProbabilityMeasure S} :
    HasIntegrableNegPart W ν ↔ ∀ k : Finset.Icc 2 N,
      Integrable (potNeg (W k)) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) := Iff.rfl
/-- Macroscopic `k`-body interaction functional `\mathcal{W}^{(k)}(ν)` (Eq. (2.7)). -/
def macroscopicInteraction {k : ℕ} (W_k : (Fin k → S) → EReal) (ν : ProbabilityMeasure S) :
    EReal := (∫⁻ y, potPos W_k y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) : EReal) -
  ((∫ y, potNeg W_k y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) : ℝ) : EReal)
/-- Definitional formula for `macroscopicInteraction`. -/
theorem macroscopicInteraction_def {k : ℕ} (W_k : (Fin k → S) → EReal)
    (ν : ProbabilityMeasure S) : macroscopicInteraction W_k ν =
      (∫⁻ y, potPos W_k y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) : EReal) -
        ((∫ y, potNeg W_k y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) : ℝ) : EReal) := by rfl
/-- `macroscopicInteraction W_k ν` never takes the value `⊥`. -/
theorem macroscopicInteraction_ne_bot {k : ℕ} (W_k : (Fin k → S) → EReal)
    (ν : ProbabilityMeasure S) : macroscopicInteraction W_k ν ≠ ⊥ := by
  simp [macroscopicInteraction, sub_eq_add_neg, EReal.coe_ennreal_ne_bot]
/-- Agreement of `macroscopicInteraction W_k ν` with `∫ (W_k y).toReal dν^{⊗ k}`. -/
theorem macroscopicInteraction_eq_coe_integral_toReal {k : ℕ} {W_k : (Fin k → S) → EReal}
    {ν : ProbabilityMeasure S}
    (hfin : ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)), W_k y ≠ ⊥ ∧ W_k y ≠ ⊤)
    (hint : Integrable (fun y ↦ (W_k y).toReal) (Measure.pi fun _ : Fin k ↦ (ν : Measure S))) :
    macroscopicInteraction W_k ν =
      ((∫ y, (W_k y).toReal ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) : ℝ) : EReal) := by
  have hp : Integrable (fun y ↦ max (W_k y).toReal 0) _ := hint.sup (integrable_const 0)
  have hn : Integrable (fun y ↦ max (-(W_k y).toReal) 0) _ := hint.neg.sup (integrable_const 0)
  rw [macroscopicInteraction, lintegral_congr_ae (hfin.mono fun y ⟨hb, ht⟩ ↦
      potPos_of_eq_coe (EReal.coe_toReal ht hb).symm),
    ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ ↦ le_max_right _ _),
    integral_congr_ae (hfin.mono fun y ⟨hb, ht⟩ ↦ potNeg_of_eq_coe (EReal.coe_toReal ht hb).symm),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun y ↦ le_max_right _ (0 : ℝ)),
    ← EReal.coe_sub, ← integral_sub hp hn]; congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ (le_total 0 ((W_k y).toReal)).elim
    (fun hr ↦ by simp [max_eq_left hr, max_eq_right (neg_nonpos.2 hr)])
    (fun hr ↦ by simp [max_eq_right hr, max_eq_left (neg_nonneg.2 hr)]))
/-- Mean-field free energy functional `H_W(ν)` (Eq. (2.8)). -/
def freeEnergy (α : ProbabilityMeasure S) (W : InteractionFamily S N)
    (ν : ProbabilityMeasure S) : EReal := by
  classical exact if klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν then
    (klDiv (ν : Measure S) (α : Measure S) : EReal) +
      ∑ k : Finset.Icc 2 N, macroscopicInteraction (W k) ν else ⊤
/-- Evaluation of `freeEnergy` on its effective domain. -/
theorem freeEnergy_of_lt_top {α : ProbabilityMeasure S} {W : InteractionFamily S N}
    {ν : ProbabilityMeasure S} (hkl : klDiv (ν : Measure S) (α : Measure S) < ∞)
    (hneg : HasIntegrableNegPart W ν) : freeEnergy α W ν =
      (klDiv (ν : Measure S) (α : Measure S) : EReal) +
        ∑ k : Finset.Icc 2 N, macroscopicInteraction (W k) ν := by
  classical simp [freeEnergy, hkl, hneg]
/-- Outside its effective domain, `freeEnergy` equals `⊤`. -/
theorem freeEnergy_of_not {α : ProbabilityMeasure S} {W : InteractionFamily S N}
    {ν : ProbabilityMeasure S}
    (h : ¬(klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν)) :
    freeEnergy α W ν = ⊤ := by
  classical exact ite_eq_right h
/-- `freeEnergy α W ν` never takes the value `⊥`. -/
theorem freeEnergy_ne_bot (α : ProbabilityMeasure S) (W : InteractionFamily S N)
    (ν : ProbabilityMeasure S) : freeEnergy α W ν ≠ ⊥ := by
  classical rw [freeEnergy]; split_ifs <;> simp [EReal.coe_ennreal_ne_bot,
    finset_sum_ne_bot _ fun k _ ↦ macroscopicInteraction_ne_bot (W k) ν]
/-- Mean-field Gibbs LDP rate functional `I_W(ν) := H_W(ν) - inf_{μ} H_W(μ)` (Eq. (2.12)). -/
def gibbsRateFunction (α : ProbabilityMeasure S) (W : InteractionFamily S N)
    (ν : ProbabilityMeasure S) : ℝ≥0∞ :=
  (freeEnergy α W ν - sInf (Set.range (freeEnergy α W))).toENNReal
/-- Definitional formula for `gibbsRateFunction`. -/
theorem gibbsRateFunction_def (α : ProbabilityMeasure S) (W : InteractionFamily S N)
    (ν : ProbabilityMeasure S) : gibbsRateFunction α W ν =
      (freeEnergy α W ν - sInf (Set.range (freeEnergy α W))).toENNReal := by rfl
/-- Coercion of `gibbsRateFunction` to `EReal` when `sInf (range (freeEnergy α W))` is finite. -/
theorem coe_gibbsRateFunction {α : ProbabilityMeasure S} {W : InteractionFamily S N}
    (hbot : sInf (Set.range (freeEnergy α W)) ≠ ⊥)
    (htop : sInf (Set.range (freeEnergy α W)) ≠ ⊤) (ν : ProbabilityMeasure S) :
    (gibbsRateFunction α W ν : EReal) = freeEnergy α W ν - sInf (Set.range (freeEnergy α W)) := by
  set c := sInf (Set.range (freeEnergy α W)); have hle : c ≤ freeEnergy α W ν := sInf_le ⟨ν, rfl⟩
  have hc : c = ((c.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  have h0 : ((c.toReal : ℝ) : EReal) - ((c.toReal : ℝ) : EReal) = 0 := by
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  refine EReal.coe_toENNReal (show 0 ≤ freeEnergy α W ν - c by
    rw [hc] at hle ⊢; exact h0.symm.trans_le (EReal.sub_le_sub hle le_rfl))
/-- Infimum of `gibbsRateFunction α W` vanishes when `sInf (range (freeEnergy α W))` is finite. -/
theorem sInf_range_gibbsRateFunction {α : ProbabilityMeasure S} {W : InteractionFamily S N}
    (hbot : sInf (Set.range (freeEnergy α W)) ≠ ⊥)
    (htop : sInf (Set.range (freeEnergy α W)) ≠ ⊤) :
    sInf (Set.range (gibbsRateFunction α W)) = 0 := by
  set c := sInf (Set.range (freeEnergy α W)); apply EReal.coe_ennreal_injective
  have hc : c = ((c.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  have hcongr : (⨅ ν, (gibbsRateFunction α W ν : EReal)) =
      ⨅ ν, (freeEnergy α W ν - ((c.toReal : ℝ) : EReal)) :=
    iInf_congr fun ν ↦ (coe_gibbsRateFunction hbot htop ν).trans (by rw [← hc])
  rw [sInf_range, EReal.coe_ennreal_iInf, hcongr, EReal.iInf_sub_coe, ← sInf_range,
    show sInf (Set.range (freeEnergy α W)) = c from rfl]
  nth_rw 1 [hc]; rw [← EReal.coe_sub, sub_self]; simp

/-! ### 4. Assumption `(A1)` and Remark 2.3(2) -/
/-- **Assumption `(A1)`** (Eqs. (2.9)–(2.10), `main.tex:282–288`), with common `ν`. -/
structure InteractionHypothesisA1 (α : ProbabilityMeasure S) (W : InteractionFamily S N) :
    Prop where
  /-- Each `W^{(k)}` takes values in `(-∞, +∞]`. -/
  ne_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥
  /-- Each `W^{(k)}` is permutation-symmetric (`ProbabilityTheory.IsSymmetricKernel`). -/
  symmetric : ∀ k : Finset.Icc 2 N, IsSymmetricKernel (W k)
  /-- Each `W^{(k)}` is Borel-measurable. -/
  measurable : ∀ k : Finset.Icc 2 N, Measurable (W k)
  /-- Common finite-entropy state with integrable positive interaction parts (Eq. (2.9)). -/
  exists_finite_pos_entropy : ∃ ν : ProbabilityMeasure S,
    klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
      ∀ k : Finset.Icc 2 N, ∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ ↦ (ν : Measure S)) < ∞
  /-- Exponential integrability of negative interaction parts under `α^{⊗ k}` (Eq. (2.10)). -/
  exp_integrable_neg : ∀ (k : Finset.Icc 2 N) (lam : ℝ), 0 < lam → ∫⁻ y,
    ENNReal.ofReal (Real.exp (lam * potNeg (W k) y)) ∂(Measure.pi fun _ ↦ (α : Measure S)) < ∞
/-- Per-order quantifier variant of `(A1)` placing `∀ k` outside `∃ ν` in Eq. (2.9). -/
structure InteractionHypothesisA1PerOrder (α : ProbabilityMeasure S)
    (W : InteractionFamily S N) : Prop where
  /-- Each `W^{(k)}` takes values in `(-∞, +∞]`. -/
  ne_bot : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≠ ⊥
  /-- Each `W^{(k)}` is permutation-symmetric. -/
  symmetric : ∀ k : Finset.Icc 2 N, IsSymmetricKernel (W k)
  /-- Each `W^{(k)}` is Borel-measurable. -/
  measurable : ∀ k : Finset.Icc 2 N, Measurable (W k)
  /-- Per-order witness `ν_k` for Eq. (2.9). -/
  forall_exists_finite_pos_entropy : ∀ k : Finset.Icc 2 N, ∃ ν : ProbabilityMeasure S,
    klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
      ∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) < ∞
  /-- Exponential integrability of negative interaction parts under `α^{⊗ k}` (Eq. (2.10)). -/
  exp_integrable_neg : ∀ (k : Finset.Icc 2 N) (lam : ℝ), 0 < lam → ∫⁻ y,
    ENNReal.ofReal (Real.exp (lam * potNeg (W k) y)) ∂(Measure.pi fun _ ↦ (α : Measure S)) < ∞

section Remark232
variable {k : ℕ} (α ν : ProbabilityMeasure S) {W_k : (Fin k → S) → EReal}
  (hW_meas : Measurable W_k) {lam : ℝ} (hlam : 0 < lam)
  (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * potNeg W_k y))
    ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) < ∞)
  (hkl : klDiv (ν : Measure S) (α : Measure S) < ∞)

include hW_meas hexp in
private lemma expIntegrable_potNeg :
    Integrable (fun y ↦ Real.exp (lam * potNeg W_k y))
      (Measure.pi fun _ : Fin k ↦ (α : Measure S)) :=
  ⟨(Real.continuous_exp.measurable.comp
    ((measurable_potNeg hW_meas).const_mul lam)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2 hexp⟩

include hW_meas hlam hexp hkl
/-- **Remark 2.3(2)** (`main.tex:297–302`, `lintegral` form). -/
theorem lintegral_potNeg_le_klDiv_add_log :
    ∫⁻ y, ENNReal.ofReal (lam * potNeg W_k y) ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) ≤
      ENNReal.ofReal ((k : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
        Real.log (∫ y, Real.exp (lam * potNeg W_k y)
          ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)))) := by
  let μ_ν := Measure.pi fun _ : Fin k ↦ (ν : Measure S)
  let μ_α := Measure.pi fun _ : Fin k ↦ (α : Measure S)
  have hexp_int := expIntegrable_potNeg α hW_meas hexp
  have hkl_pi : klDiv μ_ν μ_α = (k : ℝ≥0∞) * klDiv (ν : Measure S) (α : Measure S) := by
    simpa [μ_ν, μ_α] using klDiv_pi_const (ι := Fin k) (ν : Measure S) (α : Measure S)
  have hkl_ne : klDiv μ_ν μ_α ≠ ∞ := hkl_pi ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hkl.ne
  let f (m : ℕ) (y : Fin k → S) : ℝ := min (lam * potNeg W_k y) (m : ℝ)
  have hf_meas (m : ℕ) : Measurable (f m) :=
    ((measurable_potNeg hW_meas).const_mul lam).min measurable_const
  have hf_le (m : ℕ) : ∫⁻ y, ENNReal.ofReal (f m y) ∂μ_ν ≤ ENNReal.ofReal
      ((k : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
        Real.log (∫ y, Real.exp (lam * potNeg W_k y) ∂μ_α)) := by
    have hf_nn (y) : 0 ≤ f m y := le_min (mul_nonneg hlam.le (potNeg_nonneg W_k y)) m.cast_nonneg
    have hf_int : Integrable (f m) μ_ν := Integrable.of_bound (hf_meas m).aestronglyMeasurable m
      (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (hf_nn y)).trans_le (min_le_right _ _))
    have hef_int : Integrable (fun y ↦ Real.exp (f m y)) μ_α :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp (hf_meas m)).aestronglyMeasurable
        (Real.exp m) (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
          (Real.exp_le_exp.2 (min_le_right _ _)))
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hkl_ne).1
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int)
    have hlog := Real.log_le_log (integral_exp_pos hef_int)
      (integral_mono hef_int hexp_int fun y ↦ Real.exp_le_exp.2 (min_le_left _ _))
    rw [hkl_pi, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup : (fun y ↦ ENNReal.ofReal (lam * potNeg W_k y)) =
      fun y ↦ ⨆ m : ℕ, ENNReal.ofReal (f m y) := funext fun y ↦
    le_antisymm (let ⟨m, hm⟩ := exists_nat_ge (lam * potNeg W_k y)
      (by simp [f, min_eq_left hm] : _ ≤ ENNReal.ofReal (f m y)).trans
        (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (f m y)) m))
      (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  rw [hsup, lintegral_iSup (fun m ↦ (hf_meas m).ennreal_ofReal)
    (fun _ _ hm _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hm)))]
  exact iSup_le hf_le
/-- **Remark 2.3(2)** (`main.tex:297`): `Integrable (potNeg W_k) ν^{⊗ k}`. -/
theorem integrable_potNeg_of_klDiv_lt_top :
    Integrable (potNeg W_k) (Measure.pi fun _ : Fin k ↦ (ν : Measure S)) := by
  have hb := (lintegral_potNeg_le_klDiv_add_log α ν hW_meas hlam hexp hkl).trans_lt
    ENNReal.ofReal_lt_top
  simp_rw [ENNReal.ofReal_mul hlam.le] at hb
  rw [lintegral_const_mul _ (measurable_potNeg hW_meas).ennreal_ofReal] at hb
  refine ⟨(measurable_potNeg hW_meas).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (potNeg_nonneg W_k))).2 (lt_top_iff_ne_top.2 fun htop ↦ ?_)⟩
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hlam).ne'] at hb; exact lt_irrefl ∞ hb
/-- **Remark 2.3(2)** (`main.tex:299–301`, Bochner-integral form). -/
theorem integral_potNeg_le_klDiv_add_log :
    lam * ∫ y, potNeg W_k y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) ≤
      (k : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
        Real.log (∫ y, Real.exp (lam * potNeg W_k y)
          ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S))) := by
  have hint := integrable_potNeg_of_klDiv_lt_top α ν hW_meas hlam hexp hkl
  have hle := lintegral_potNeg_le_klDiv_add_log α ν hW_meas hlam hexp hkl
  have hZ1 : 1 ≤ ∫ y, Real.exp (lam * potNeg W_k y) ∂(Measure.pi fun _ ↦ (α : Measure S)) :=
    (by simp : (1 : ℝ) = ∫ _ : Fin k → S, (1 : ℝ) ∂(Measure.pi fun _ ↦ (α : Measure S))).trans_le
      (integral_mono (integrable_const 1) (expIntegrable_potNeg α hW_meas hexp) fun y ↦
        Real.one_le_exp (mul_nonneg hlam.le (potNeg_nonneg W_k y)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul lam)
    (ae_of_all _ fun y ↦ mul_nonneg hlam.le (potNeg_nonneg W_k y)), integral_const_mul] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg k.cast_nonneg ENNReal.toReal_nonneg) (Real.log_nonneg hZ1))).1 hle
end Remark232
/-- Under `InteractionHypothesisA1 α W`, `klDiv ν α < ∞` implies `HasIntegrableNegPart W ν`. -/
theorem InteractionHypothesisA1.hasIntegrableNegPart_of_klDiv_lt_top
    {α ν : ProbabilityMeasure S} {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W) (hkl : klDiv (ν : Measure S) (α : Measure S) < ∞) :
    HasIntegrableNegPart W ν := fun k ↦ integrable_potNeg_of_klDiv_lt_top α ν
  (hA1.measurable k) zero_lt_one (hA1.exp_integrable_neg k 1 zero_lt_one) hkl
/-- Under `InteractionHypothesisA1 α W`, `inf_{μ} H_W(μ) < +∞` (Eq. (2.11) upper bound). -/
theorem sInf_freeEnergy_lt_top {α : ProbabilityMeasure S} {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W) : sInf (Set.range (freeEnergy α W)) < ⊤ := by
  obtain ⟨ν, hkl, hpos⟩ := hA1.exists_finite_pos_entropy
  refine (sInf_le (Set.mem_range_self ν)).trans_lt ?_
  rw [freeEnergy_of_lt_top hkl (hA1.hasIntegrableNegPart_of_klDiv_lt_top hkl)]
  exact (EReal.add_ne_top (by simp [hkl.ne]) (finset_sum_ne_top _ fun k _ ↦ by
    rw [macroscopicInteraction_def, sub_eq_add_neg]
    exact EReal.add_ne_top (by simp [(hpos k).ne]) (EReal.coe_ne_top _))).lt_top
/-- Under `InteractionHypothesisA1 α W`, `\widetilde{Z}_n ≠ 0` for every `n : ℕ`. -/
theorem gibbsPartitionFun_ne_zero {α : ProbabilityMeasure S} {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W) (n : ℕ) : gibbsPartitionFun (α : Measure S) W n ≠ 0 := by
  obtain ⟨ν, hkl, hpos⟩ := hA1.exists_finite_pos_entropy
  have hac_pi : (Measure.pi fun _ : Fin n ↦ (ν : Measure S)) ≪
      Measure.pi fun _ : Fin n ↦ (α : Measure S) :=
    Measure.AbsolutelyContinuous.pi fun _ ↦ (klDiv_ne_top_iff.1 hkl.ne).1
  have hae_fin : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ (ν : Measure S)),
      ∀ (k : Finset.Icc 2 N) (e : Fin k.1 ↪ Fin n), W k (x ∘ e) < ⊤ := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro e
    have hW_ae : ∀ᵐ y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)), W k y < ⊤ := by
      filter_upwards [ae_lt_top (measurable_potPos (hA1.measurable k)) (hpos k).ne] with y hy
      exact eq_potPos_sub_potNeg (hA1.ne_bot k y) ▸
        (EReal.add_ne_top (by simp [hy.ne]) (EReal.coe_ne_top _)).lt_top
    exact (TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin n ↦ (ν : Measure S)) e).quasiMeasurePreserving.ae hW_ae
  have hae_pos : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ (ν : Measure S)),
      EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) ≠ 0 := by
    filter_upwards [hae_fin] with x hx; rw [Ne, EReal.exp_eq_zero_iff]
    have htop : interactionUStatSum W x ≠ ⊤ := finset_sum_ne_top _ fun k _ ↦ by
      lift (∑ e : Fin k.1 ↪ Fin n, W k (x ∘ e)) to ℝ using ⟨finset_sum_ne_top _ fun e _ ↦
        (hx k e).ne, finset_sum_ne_bot .univ fun (e : Fin k.1 ↪ Fin n) _ ↦ hA1.ne_bot k (x ∘ e)⟩
        with r hr
      rw [erealUStat, ← hr, ← EReal.coe_mul]; exact EReal.coe_ne_top _
    lift interactionUStatSum W x to ℝ using ⟨htop, interactionUStatSum_ne_bot hA1.ne_bot x⟩ with r
    rw [← EReal.coe_neg, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hf_meas : Measurable (fun x : Fin n → S ↦
      EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x)) :=
    (measurable_const.mul (measurable_interactionUStatSum hA1.measurable)).ereal_exp
  intro h0; rw [gibbsPartitionFun_eq_lintegral, lintegral_eq_zero_iff hf_meas] at h0
  have hf : ∀ᵐ _ ∂(Measure.pi fun _ : Fin n ↦ (ν : Measure S)), False := by
    filter_upwards [hae_pos, hac_pi h0] with _ h1 h2 using h1 h2
  exact absurd (ae_iff.1 hf) (by simp)
end MeasurableGibbs

end Papers.arxiv_1804_02071

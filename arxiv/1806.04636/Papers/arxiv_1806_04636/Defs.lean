module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.MultifractalDimension
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Multifractal Dimensions of Measures, Theorem 3.1, and Local Multifractal Indices

Formalization of Section 3 definitions (Definitions 3.1–3.3), Theorem 3.1 (parts (1)
and (2) for both multifractal Hausdorff and packing dimensions), unidimensionality predicates, the
local multifractal ratio $\alpha_{\mu,\nu}^q(x, r)$ and lower/upper local multifractal
dimensions $\underline{\alpha}_{\mu,\nu}^q(x)$ and $\overline{\alpha}_{\mu,\nu}^q(x)$, threshold
equivalences, and Borel measurability from Bilel Selmi, *Multifractal dimensions for projections of
measures* (`arXiv:1806.04636v2`, `main.tex`, lines 387–535 and
759–765), proved under standard Lean axioms.

## Source correspondence

- `main.tex:391-422`, `759-765`: `lowerMultifractalHausdorffDim`,
  `upperMultifractalHausdorffDim`, `lowerMultifractalPackingDim`, `upperMultifractalPackingDim`,
  `IsMultifractalUnidimensional`, `IsExactMultifractalPackingDim`.
- `main.tex:424-435`: `absolutelyContinuous_iff_forall_null`, `mutuallySingular_iff_exists_set`.
- `main.tex:442-498` (Theorem 3.1): `lowerMultifractalHausdorffDim_eq_iSup_ac`,
  `upperMultifractalHausdorffDim_eq_iInf_mutuallySingular`,
  `lowerMultifractalPackingDim_eq_iSup_ac`,
  `upperMultifractalPackingDim_eq_iInf_mutuallySingular`.
- `main.tex:513-529`: `localMultifractalRatio`, `lowerLocalMultifractalDim`,
  `upperLocalMultifractalDim`, threshold equivalences, and Borel measurability.

## Formalization notes

None.
-/

public section

open MeasureTheory PaperLib.MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1806_04636

/-! ### 1. Measure Multifractal Dimensions and Unidimensionality -/

section MeasureDimensions

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Definition 3.1** (`main.tex:391-406`): lower $q$-multifractal Hausdorff dimension
$\underline{\dim}_\mu^q(\nu)$. -/
noncomputable def lowerMultifractalHausdorffDim (μ ν : Measure X) (q : ℝ) : EReal :=
  ⨅ (E : Set X) (_ : 0 < ν E), multifractalHausdorffDim μ q E

/-- Definitional unfolding of `lowerMultifractalHausdorffDim`. -/
theorem lowerMultifractalHausdorffDim_def (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalHausdorffDim μ ν q =
      ⨅ (E : Set X) (_ : 0 < ν E), multifractalHausdorffDim μ q E := by rfl

/-- **Definition 3.1** (`main.tex:391-406`): upper $q$-multifractal Hausdorff dimension
$\overline{\dim}_\mu^q(\nu)$. -/
noncomputable def upperMultifractalHausdorffDim (μ ν : Measure X) (q : ℝ) : EReal :=
  ⨅ (E : Set X) (_ : ν E = 1), multifractalHausdorffDim μ q E

/-- Definitional unfolding of `upperMultifractalHausdorffDim`. -/
theorem upperMultifractalHausdorffDim_def (μ ν : Measure X) (q : ℝ) :
    upperMultifractalHausdorffDim μ ν q =
      ⨅ (E : Set X) (_ : ν E = 1), multifractalHausdorffDim μ q E := by rfl

/-- **Definition 3.2** (`main.tex:408-422`): lower $q$-multifractal packing dimension
$\underline{\mathrm{Dim}}_\mu^q(\nu)$. -/
noncomputable def lowerMultifractalPackingDim (μ ν : Measure X) (q : ℝ) : EReal :=
  ⨅ (E : Set X) (_ : 0 < ν E), multifractalPackingDim μ q E

/-- Definitional unfolding of `lowerMultifractalPackingDim`. -/
theorem lowerMultifractalPackingDim_def (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalPackingDim μ ν q =
      ⨅ (E : Set X) (_ : 0 < ν E), multifractalPackingDim μ q E := by rfl

/-- **Definition 3.2** (`main.tex:408-422`): upper $q$-multifractal packing dimension
$\overline{\mathrm{Dim}}_\mu^q(\nu)$. -/
noncomputable def upperMultifractalPackingDim (μ ν : Measure X) (q : ℝ) : EReal :=
  ⨅ (E : Set X) (_ : ν E = 1), multifractalPackingDim μ q E

/-- Definitional unfolding of `upperMultifractalPackingDim`. -/
theorem upperMultifractalPackingDim_def (μ ν : Measure X) (q : ℝ) :
    upperMultifractalPackingDim μ ν q =
      ⨅ (E : Set X) (_ : ν E = 1), multifractalPackingDim μ q E := by rfl

/-- Upper bound on `lowerMultifractalHausdorffDim` from a set of positive $\nu$-measure. -/
theorem lowerMultifractalHausdorffDim_le_of_pos {μ ν : Measure X} {q : ℝ} {E : Set X}
    (hE : 0 < ν E) : lowerMultifractalHausdorffDim μ ν q ≤ multifractalHausdorffDim μ q E :=
  iInf₂_le E hE

/-- Upper bound on `upperMultifractalHausdorffDim` from a set of $\nu$-measure $1$. -/
theorem upperMultifractalHausdorffDim_le_of_eq_one {μ ν : Measure X} {q : ℝ} {E : Set X}
    (hE : ν E = 1) : upperMultifractalHausdorffDim μ ν q ≤ multifractalHausdorffDim μ q E :=
  iInf₂_le E hE

/-- Upper bound on `lowerMultifractalPackingDim` from a set of positive $\nu$-measure. -/
theorem lowerMultifractalPackingDim_le_of_pos {μ ν : Measure X} {q : ℝ} {E : Set X}
    (hE : 0 < ν E) : lowerMultifractalPackingDim μ ν q ≤ multifractalPackingDim μ q E :=
  iInf₂_le E hE

/-- Upper bound on `upperMultifractalPackingDim` from a set of $\nu$-measure $1$. -/
theorem upperMultifractalPackingDim_le_of_eq_one {μ ν : Measure X} {q : ℝ} {E : Set X}
    (hE : ν E = 1) : upperMultifractalPackingDim μ ν q ≤ multifractalPackingDim μ q E :=
  iInf₂_le E hE

/-- $\underline{\dim}_\mu^q(\nu) \le \overline{\dim}_\mu^q(\nu)$. -/
theorem lowerMultifractalHausdorffDim_le_upper (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalHausdorffDim μ ν q ≤ upperMultifractalHausdorffDim μ ν q :=
  le_iInf₂ fun _ hE ↦ lowerMultifractalHausdorffDim_le_of_pos (hE ▸ zero_lt_one)

/-- $\underline{\mathrm{Dim}}_\mu^q(\nu) \le \overline{\mathrm{Dim}}_\mu^q(\nu)$. -/
theorem lowerMultifractalPackingDim_le_upper (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalPackingDim μ ν q ≤ upperMultifractalPackingDim μ ν q :=
  le_iInf₂ fun _ hE ↦ lowerMultifractalPackingDim_le_of_pos (hE ▸ zero_lt_one)

/-- Besicovitch comparison: $\underline{\dim}_\mu^q(\nu) \le \underline{\mathrm{Dim}}_\mu^q(\nu)$.
-/
theorem lowerMultifractalHausdorffDim_le_lowerMultifractalPackingDim
    [SecondCountableTopology X] [HasBesicovitchCovering X] (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalHausdorffDim μ ν q ≤ lowerMultifractalPackingDim μ ν q :=
  le_iInf₂ fun E hE ↦
    (lowerMultifractalHausdorffDim_le_of_pos hE).trans
      (multifractalHausdorffDim_le_packingDim μ q E)

/-- Besicovitch comparison: $\overline{\dim}_\mu^q(\nu) \le \overline{\mathrm{Dim}}_\mu^q(\nu)$.
-/
theorem upperMultifractalHausdorffDim_le_upperMultifractalPackingDim
    [SecondCountableTopology X] [HasBesicovitchCovering X] (μ ν : Measure X) (q : ℝ) :
    upperMultifractalHausdorffDim μ ν q ≤ upperMultifractalPackingDim μ ν q :=
  le_iInf₂ fun E hE ↦
    (upperMultifractalHausdorffDim_le_of_eq_one hE).trans
      (multifractalHausdorffDim_le_packingDim μ q E)

/-- $\nu$ is $(q, \mu)$-unidimensional when
$\overline{\dim}_\mu^q(\nu) = \underline{\dim}_\mu^q(\nu)$. -/
def IsMultifractalUnidimensional (μ ν : Measure X) (q : ℝ) : Prop :=
  upperMultifractalHausdorffDim μ ν q = lowerMultifractalHausdorffDim μ ν q

/-- Definitional unfolding of `IsMultifractalUnidimensional`. -/
theorem isMultifractalUnidimensional_def (μ ν : Measure X) (q : ℝ) :
    IsMultifractalUnidimensional μ ν q =
      (upperMultifractalHausdorffDim μ ν q = lowerMultifractalHausdorffDim μ ν q) := by rfl

/-- Characterization of `IsMultifractalUnidimensional`. -/
@[simp, grind =]
theorem isMultifractalUnidimensional_iff (μ ν : Measure X) (q : ℝ) :
    IsMultifractalUnidimensional μ ν q ↔
      upperMultifractalHausdorffDim μ ν q = lowerMultifractalHausdorffDim μ ν q := Iff.rfl

/-- $\nu$ has an exact multifractal packing dimension when
$\overline{\mathrm{Dim}}_\mu^q(\nu) = \underline{\mathrm{Dim}}_\mu^q(\nu)$. -/
def IsExactMultifractalPackingDim (μ ν : Measure X) (q : ℝ) : Prop :=
  upperMultifractalPackingDim μ ν q = lowerMultifractalPackingDim μ ν q

/-- Definitional unfolding of `IsExactMultifractalPackingDim`. -/
theorem isExactMultifractalPackingDim_def (μ ν : Measure X) (q : ℝ) :
    IsExactMultifractalPackingDim μ ν q =
      (upperMultifractalPackingDim μ ν q = lowerMultifractalPackingDim μ ν q) := by rfl

/-- Characterization of `IsExactMultifractalPackingDim`. -/
@[simp, grind =]
theorem isExactMultifractalPackingDim_iff (μ ν : Measure X) (q : ℝ) :
    IsExactMultifractalPackingDim μ ν q ↔
      upperMultifractalPackingDim μ ν q = lowerMultifractalPackingDim μ ν q := Iff.rfl

end MeasureDimensions

/-! ### 2. Absolute Continuity, Mutual Singularity, and Theorem 3.1 -/

section SingularityAndTheorem31

/-- **Definition 3.3 (1)** (`main.tex:427-429`): equivalence between
`Measure.AbsolutelyContinuous` and vanishing on arbitrary null sets. -/
theorem absolutelyContinuous_iff_forall_null {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : μ ≪ ν ↔ ∀ A : Set X, ν A = 0 → μ A = 0 := Iff.rfl

/-- **Definition 3.3 (2)** (`main.tex:431-433`): equivalence between `μ ⟂ₘ ν` and
`∃ A : Set X, μ A = 0 ∧ ν Aᶜ = 0`. -/
theorem mutuallySingular_iff_exists_set {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    μ ⟂ₘ ν ↔ ∃ A : Set X, μ A = 0 ∧ ν Aᶜ = 0 :=
  ⟨fun ⟨A, _, hμA, hνAc⟩ ↦ ⟨A, hμA, hνAc⟩,
    fun ⟨A, hμA, hνAc⟩ ↦ Measure.MutuallySingular.mk hμA hνAc (Set.union_compl_self A).superset⟩

private lemma iInf_dim_pos_eq_iSup_ac {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (D : Set X → EReal) (M : ℝ → Measure X)
    (h_le : ∀ {t : ℝ} {E : Set X}, M t E = 0 → D E ≤ (t : EReal))
    (h_ge : ∀ {t : ℝ} {E : Set X}, M t E ≠ 0 → (t : EReal) ≤ D E) :
    (⨅ (E : Set X) (_ : 0 < ν E), D E) = ⨆ (t : ℝ) (_ : ν ≪ M t), (t : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ le_iInf₂ fun E hE ↦ h_ge fun hME ↦ hE.ne' (ht hME))
  refine le_of_not_gt fun hgt ↦ ?_
  obtain ⟨t, hsup_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
  have hnot_ac : ¬ ν ≪ M t := fun hac ↦ hsup_lt.not_ge (le_iSup₂_of_le t hac le_rfl)
  obtain ⟨E, hME, hνE⟩ := by simpa [Measure.AbsolutelyContinuous] using hnot_ac
  exact ht_lt.not_ge ((iInf₂_le E (pos_iff_ne_zero (α := ℝ≥0∞).mpr hνE)).trans (h_le hME))

private lemma iInf_dim_eq_one_eq_iInf_mutuallySingular {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (D : Set X → EReal) (M : ℝ → Measure X)
    (h_le : ∀ {t : ℝ} {E : Set X}, M t E = 0 → D E ≤ (t : EReal))
    (h_lt : ∀ {t : ℝ} {E : Set X}, D E < (t : EReal) → M t E = 0) :
    (⨅ (E : Set X) (_ : ν E = 1), D E) = ⨅ (t : ℝ) (_ : ν ⟂ₘ M t), (t : EReal) := by
  refine le_antisymm (le_iInf₂ fun t ⟨A, hAm, hνA, hMAc⟩ ↦
      (iInf₂_le Aᶜ ((prob_compl_eq_one_iff hAm).mpr hνA)).trans (h_le hMAc)) ?_
  refine le_of_not_gt fun hgt ↦ ?_
  obtain ⟨t, hU_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
  simp only [iInf_lt_iff, exists_prop] at hU_lt
  obtain ⟨E, hνE, hDE⟩ := hU_lt
  obtain ⟨B, hEB, hBm, hMB⟩ := exists_measurable_superset_of_null (h_lt hDE)
  have hνB : ν B = 1 := le_antisymm prob_le_one (hνE ▸ measure_mono hEB)
  exact ht_lt.not_ge (iInf₂_le t ⟨Bᶜ, hBm.compl, (prob_compl_eq_zero_iff hBm).mpr hνB, by simpa⟩)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Theorem 3.1 (1)** (`main.tex:446-447`):
$\underline{\dim}_\mu^q(\nu) = \sup\{t \in \mathbb{R} : \nu \ll \mathcal{H}_\mu^{q,t}\}$. -/
theorem lowerMultifractalHausdorffDim_eq_iSup_ac (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalHausdorffDim μ ν q =
      ⨆ (t : ℝ) (_ : ν ≪ multifractalHausdorffMeasure μ q t), (t : EReal) :=
  (lowerMultifractalHausdorffDim_def μ ν q).trans <| iInf_dim_pos_eq_iSup_ac ν
    (multifractalHausdorffDim μ q) (multifractalHausdorffMeasure μ q)
    multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero
    le_multifractalHausdorffDim_of_multifractalHausdorffMeasure_ne_zero

/-- **Theorem 3.1 (1)** (`main.tex:448-449`):
$\overline{\dim}_\mu^q(\nu) = \inf\{t \in \mathbb{R} : \nu \perp \mathcal{H}_\mu^{q,t}\}$. -/
theorem upperMultifractalHausdorffDim_eq_iInf_mutuallySingular (μ ν : Measure X)
    [IsProbabilityMeasure ν] (q : ℝ) :
    upperMultifractalHausdorffDim μ ν q =
      ⨅ (t : ℝ) (_ : ν ⟂ₘ multifractalHausdorffMeasure μ q t), (t : EReal) :=
  (upperMultifractalHausdorffDim_def μ ν q).trans <| iInf_dim_eq_one_eq_iInf_mutuallySingular ν
    (multifractalHausdorffDim μ q) (multifractalHausdorffMeasure μ q)
    multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero
    multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt

/-- **Theorem 3.1 (2)** (`main.tex:452-453`):
$\underline{\mathrm{Dim}}_\mu^q(\nu) = \sup\{t \in \mathbb{R} : \nu \ll \mathcal{P}_\mu^{q,t}\}$. -/
theorem lowerMultifractalPackingDim_eq_iSup_ac (μ ν : Measure X) (q : ℝ) :
    lowerMultifractalPackingDim μ ν q =
      ⨆ (t : ℝ) (_ : ν ≪ multifractalPackingMeasure μ q t), (t : EReal) :=
  (lowerMultifractalPackingDim_def μ ν q).trans <| iInf_dim_pos_eq_iSup_ac ν
    (multifractalPackingDim μ q) (multifractalPackingMeasure μ q)
    multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
    le_multifractalPackingDim_of_multifractalPackingMeasure_ne_zero

/-- **Theorem 3.1 (2)** (`main.tex:454-455`):
$\overline{\mathrm{Dim}}_\mu^q(\nu) =
\inf\{t \in \mathbb{R} : \nu \perp \mathcal{P}_\mu^{q,t}\}$. -/
theorem upperMultifractalPackingDim_eq_iInf_mutuallySingular (μ ν : Measure X)
    [IsProbabilityMeasure ν] (q : ℝ) :
    upperMultifractalPackingDim μ ν q =
      ⨅ (t : ℝ) (_ : ν ⟂ₘ multifractalPackingMeasure μ q t), (t : EReal) :=
  (upperMultifractalPackingDim_def μ ν q).trans <| iInf_dim_eq_one_eq_iInf_mutuallySingular ν
    (multifractalPackingDim μ q) (multifractalPackingMeasure μ q)
    multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
    multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt

end SingularityAndTheorem31

/-! ### 3. Local Multifractal Ratio, Indices, and Threshold Equivalences -/

section LocalMultifractalIndices

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Local multifractal ratio
$(\log \nu(\overline{B}(x, r)) - q \log \mu(\overline{B}(x, r))) / \log r \in [-\infty, \infty]$.
-/
noncomputable def localMultifractalRatio (μ ν : Measure X) (q : ℝ) (x : X) (r : ℝ) : EReal :=
  if ν (Metric.closedBall x r) = 0 then ⊤
  else if ν (Metric.closedBall x r) = ⊤ then ⊥
  else if q = 0 then
    ((Real.log (ν.real (Metric.closedBall x r)) / Real.log r : ℝ) : EReal)
  else if μ (Metric.closedBall x r) = 0 then if 0 < q then ⊥ else ⊤
  else if μ (Metric.closedBall x r) = ⊤ then if 0 < q then ⊤ else ⊥
  else
    (((Real.log (ν.real (Metric.closedBall x r)) -
        q * Real.log (μ.real (Metric.closedBall x r))) / Real.log r : ℝ) : EReal)

/-- Definitional unfolding of `localMultifractalRatio`. -/
theorem localMultifractalRatio_def (μ ν : Measure X) (q : ℝ) (x : X) (r : ℝ) :
    localMultifractalRatio μ ν q x r =
      if ν (Metric.closedBall x r) = 0 then ⊤
      else if ν (Metric.closedBall x r) = ⊤ then ⊥
      else if q = 0 then
        ((Real.log (ν.real (Metric.closedBall x r)) / Real.log r : ℝ) : EReal)
      else if μ (Metric.closedBall x r) = 0 then if 0 < q then ⊥ else ⊤
      else if μ (Metric.closedBall x r) = ⊤ then if 0 < q then ⊤ else ⊥
      else
        (((Real.log (ν.real (Metric.closedBall x r)) -
            q * Real.log (μ.real (Metric.closedBall x r))) / Real.log r : ℝ) : EReal) := by
  rfl

/-- Evaluation of `localMultifractalRatio` when $\nu(\overline{B}(x, r)) = 0$. -/
theorem localMultifractalRatio_of_measure_nu_eq_zero (μ : Measure X) {ν : Measure X} (q : ℝ)
    {x : X} {r : ℝ} (hν : ν (Metric.closedBall x r) = 0) :
    localMultifractalRatio μ ν q x r = ⊤ := by simp [localMultifractalRatio_def, hν]

/-- Evaluation of `localMultifractalRatio` when $\nu(\overline{B}(x, r)) = \infty$. -/
theorem localMultifractalRatio_of_measure_nu_eq_top (μ : Measure X) {ν : Measure X} (q : ℝ)
    {x : X} {r : ℝ} (hν : ν (Metric.closedBall x r) = ⊤) :
    localMultifractalRatio μ ν q x r = ⊥ := by simp [localMultifractalRatio_def, hν]

/-- Evaluation of `localMultifractalRatio` at $q = 0$ when $0 < \nu(\overline{B}(x, r)) < \infty$.
-/
theorem localMultifractalRatio_zero_of_pos_ne_top (μ : Measure X) {ν : Measure X} {x : X}
    {r : ℝ} (hν0 : 0 < ν (Metric.closedBall x r)) (hνtop : ν (Metric.closedBall x r) ≠ ⊤) :
    localMultifractalRatio μ ν 0 x r =
      ((Real.log (ν.real (Metric.closedBall x r)) / Real.log r : ℝ) : EReal) := by
  simp [localMultifractalRatio_def, hν0.ne', hνtop]

/-- Evaluation of `localMultifractalRatio` when $q \ne 0$, $0 < \nu(\overline{B}(x, r)) < \infty$,
and $\mu(\overline{B}(x, r)) = 0$. -/
theorem localMultifractalRatio_of_measure_mu_eq_zero {μ ν : Measure X} {q : ℝ} (hq : q ≠ 0)
    {x : X} {r : ℝ} (hν0 : 0 < ν (Metric.closedBall x r)) (hνtop : ν (Metric.closedBall x r) ≠ ⊤)
    (hμ : μ (Metric.closedBall x r) = 0) :
    localMultifractalRatio μ ν q x r = if 0 < q then ⊥ else ⊤ := by
  simp [localMultifractalRatio_def, hν0.ne', hνtop, hq, hμ]

/-- Evaluation of `localMultifractalRatio` when $q \ne 0$, $0 < \nu(\overline{B}(x, r)) < \infty$,
and $\mu(\overline{B}(x, r)) = \infty$. -/
theorem localMultifractalRatio_of_measure_mu_eq_top {μ ν : Measure X} {q : ℝ} (hq : q ≠ 0)
    {x : X} {r : ℝ} (hν0 : 0 < ν (Metric.closedBall x r)) (hνtop : ν (Metric.closedBall x r) ≠ ⊤)
    (hμ : μ (Metric.closedBall x r) = ⊤) :
    localMultifractalRatio μ ν q x r = if 0 < q then ⊤ else ⊥ := by
  simp [localMultifractalRatio_def, hν0.ne', hνtop, hq, hμ]

/-- Evaluation of `localMultifractalRatio` when both ball measures are positive and finite. -/
theorem localMultifractalRatio_eq_real_of_pos_ne_top {μ ν : Measure X} (q : ℝ) {x : X} {r : ℝ}
    (hν0 : 0 < ν (Metric.closedBall x r)) (hνtop : ν (Metric.closedBall x r) ≠ ⊤)
    (hμ0 : 0 < μ (Metric.closedBall x r)) (hμtop : μ (Metric.closedBall x r) ≠ ⊤) :
    localMultifractalRatio μ ν q x r =
      (((Real.log (ν.real (Metric.closedBall x r)) -
          q * Real.log (μ.real (Metric.closedBall x r))) / Real.log r : ℝ) : EReal) := by
  by_cases hq : q = 0
  · subst hq; simp [localMultifractalRatio_zero_of_pos_ne_top μ hν0 hνtop]
  · simp [localMultifractalRatio_def, hν0.ne', hνtop, hq, hμ0.ne', hμtop]

/-- Lower local multifractal dimension $\underline{\alpha}_{\mu,\nu}^q(x)$. -/
noncomputable def lowerLocalMultifractalDim (μ ν : Measure X) (q : ℝ) (x : X) : EReal :=
  Filter.liminf (localMultifractalRatio μ ν q x) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `lowerLocalMultifractalDim`. -/
theorem lowerLocalMultifractalDim_def (μ ν : Measure X) (q : ℝ) (x : X) :
    lowerLocalMultifractalDim μ ν q x =
      Filter.liminf (localMultifractalRatio μ ν q x) (𝓝[>] (0 : ℝ)) := by rfl

/-- Upper local multifractal dimension $\overline{\alpha}_{\mu,\nu}^q(x)$. -/
noncomputable def upperLocalMultifractalDim (μ ν : Measure X) (q : ℝ) (x : X) : EReal :=
  Filter.limsup (localMultifractalRatio μ ν q x) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `upperLocalMultifractalDim`. -/
theorem upperLocalMultifractalDim_def (μ ν : Measure X) (q : ℝ) (x : X) :
    upperLocalMultifractalDim μ ν q x =
      Filter.limsup (localMultifractalRatio μ ν q x) (𝓝[>] (0 : ℝ)) := by rfl

/-- $\underline{\alpha}_{\mu,\nu}^q(x) \le \overline{\alpha}_{\mu,\nu}^q(x)$ everywhere. -/
theorem lowerLocalMultifractalDim_le_upper (μ ν : Measure X) (q : ℝ) (x : X) :
    lowerLocalMultifractalDim μ ν q x ≤ upperLocalMultifractalDim μ ν q x :=
  Filter.liminf_le_limsup

private lemma lt_div_log_iff {a b q t r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr0 : 0 < r)
    (hr1 : r < 1) :
    t < (Real.log a - q * Real.log b) / Real.log r ↔ a < b ^ q * r ^ t := by
  have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have hrt : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  rw [lt_div_iff_of_neg (Real.log_neg hr0 hr1), ← Real.log_lt_log_iff ha (mul_pos hbq hrt),
    Real.log_mul hbq.ne' hrt.ne', Real.log_rpow hb, Real.log_rpow hr0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma div_log_lt_iff {a b q t r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr0 : 0 < r)
    (hr1 : r < 1) :
    (Real.log a - q * Real.log b) / Real.log r < t ↔ b ^ q * r ^ t < a := by
  have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have hrt : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  rw [div_lt_iff_of_neg (Real.log_neg hr0 hr1), ← Real.log_lt_log_iff (mul_pos hbq hrt) ha,
    Real.log_mul hbq.ne' hrt.ne', Real.log_rpow hb, Real.log_rpow hr0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mul_ofReal_rpow_eq {μ : Measure X} {q t r : ℝ} {x : X}
    (hμ0 : μ (Metric.closedBall x r) ≠ 0) (hμtop : μ (Metric.closedBall x r) ≠ ⊤) :
    μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) =
      ENNReal.ofReal (μ.real (Metric.closedBall x r) ^ q * r ^ t) := by
  have hb_pos : 0 < μ.real (Metric.closedBall x r) := ENNReal.toReal_pos hμ0 hμtop
  have h1 : μ (Metric.closedBall x r) = ENNReal.ofReal (μ.real (Metric.closedBall x r)) :=
    (ENNReal.ofReal_toReal hμtop).symm
  rw [h1, ENNReal.ofReal_rpow_of_pos hb_pos,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hb_pos q).le]

/-- Fixed-scale upper threshold equivalence: for $0 < r < 1$ and $0 < \nu(\overline{B}(x, r)) <
\infty$, $t < \alpha_{\mu,\nu}^q(x, r) \leftrightarrow \nu(\overline{B}(x, r)) <
\mu(\overline{B}(x, r))^q r^t$. -/
theorem lt_localMultifractalRatio_iff {μ ν : Measure X} {q t : ℝ} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hν0 : 0 < ν (Metric.closedBall x r))
    (hνtop : ν (Metric.closedBall x r) ≠ ⊤) :
    (t : EReal) < localMultifractalRatio μ ν q x r ↔
      ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) := by
  have hrt_pos : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  have hrt_ne0 : ENNReal.ofReal (r ^ t) ≠ 0 := (ENNReal.ofReal_pos.mpr hrt_pos).ne'
  have ha_pos : 0 < ν.real (Metric.closedBall x r) := ENNReal.toReal_pos hν0.ne' hνtop
  have ha_ofReal : ENNReal.ofReal (ν.real (Metric.closedBall x r)) = ν (Metric.closedBall x r) :=
    ENNReal.ofReal_toReal hνtop
  by_cases hq : q = 0
  · subst hq
    rw [localMultifractalRatio_zero_of_pos_ne_top μ hν0 hνtop, ENNReal.rpow_zero, one_mul,
      EReal.coe_lt_coe_iff, ← ha_ofReal, ENNReal.ofReal_lt_ofReal_iff hrt_pos]
    simpa using lt_div_log_iff ha_pos zero_lt_one hr0 hr1 (q := 0) (t := t)
  · rcases eq_or_ne (μ (Metric.closedBall x r)) 0 with hμ0 | hμ0
    · rw [localMultifractalRatio_of_measure_mu_eq_zero hq hν0 hνtop hμ0, hμ0]
      rcases lt_or_gt_of_ne hq with hqn | hqp
      · simp [hqn.not_gt, ENNReal.zero_rpow_of_neg hqn, ENNReal.top_mul hrt_ne0, hνtop.lt_top]
      · simp [hqp, ENNReal.zero_rpow_of_pos hqp]
    · rcases eq_or_ne (μ (Metric.closedBall x r)) ⊤ with hμtop | hμtop
      · rw [localMultifractalRatio_of_measure_mu_eq_top hq hν0 hνtop hμtop, hμtop]
        rcases lt_or_gt_of_ne hq with hqn | hqp
        · simp [hqn.not_gt, ENNReal.top_rpow_of_neg hqn]
        · simp [hqp, ENNReal.top_rpow_of_pos hqp, ENNReal.top_mul hrt_ne0, hνtop.lt_top]
      · have hb_pos : 0 < μ.real (Metric.closedBall x r) := ENNReal.toReal_pos hμ0 hμtop
        rw [localMultifractalRatio_eq_real_of_pos_ne_top q hν0 hνtop (pos_iff_ne_zero.mpr hμ0)
            hμtop, mul_ofReal_rpow_eq hμ0 hμtop, ← ha_ofReal,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.rpow_pos_of_pos hb_pos q) hrt_pos),
          EReal.coe_lt_coe_iff]
        exact lt_div_log_iff ha_pos hb_pos hr0 hr1

/-- Fixed-scale lower threshold equivalence: for $0 < r < 1$ and $0 < \nu(\overline{B}(x, r)) <
\infty$, $\alpha_{\mu,\nu}^q(x, r) < t \leftrightarrow \mu(\overline{B}(x, r))^q r^t <
\nu(\overline{B}(x, r))$. -/
theorem localMultifractalRatio_lt_iff {μ ν : Measure X} {q t : ℝ} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hν0 : 0 < ν (Metric.closedBall x r))
    (hνtop : ν (Metric.closedBall x r) ≠ ⊤) :
    localMultifractalRatio μ ν q x r < (t : EReal) ↔
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) < ν (Metric.closedBall x r) := by
  have hrt_pos : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  have hrt_ne0 : ENNReal.ofReal (r ^ t) ≠ 0 := (ENNReal.ofReal_pos.mpr hrt_pos).ne'
  have ha_pos : 0 < ν.real (Metric.closedBall x r) := ENNReal.toReal_pos hν0.ne' hνtop
  have ha_ofReal : ENNReal.ofReal (ν.real (Metric.closedBall x r)) = ν (Metric.closedBall x r) :=
    ENNReal.ofReal_toReal hνtop
  by_cases hq : q = 0
  · subst hq
    rw [localMultifractalRatio_zero_of_pos_ne_top μ hν0 hνtop, ENNReal.rpow_zero, one_mul,
      EReal.coe_lt_coe_iff, ← ha_ofReal, ENNReal.ofReal_lt_ofReal_iff ha_pos]
    simpa using div_log_lt_iff ha_pos zero_lt_one hr0 hr1 (q := 0) (t := t)
  · rcases eq_or_ne (μ (Metric.closedBall x r)) 0 with hμ0 | hμ0
    · rw [localMultifractalRatio_of_measure_mu_eq_zero hq hν0 hνtop hμ0, hμ0]
      rcases lt_or_gt_of_ne hq with hqn | hqp
      · simp [hqn.not_gt, ENNReal.zero_rpow_of_neg hqn, ENNReal.top_mul hrt_ne0]
      · simp [hqp, ENNReal.zero_rpow_of_pos hqp, hν0]
    · rcases eq_or_ne (μ (Metric.closedBall x r)) ⊤ with hμtop | hμtop
      · rw [localMultifractalRatio_of_measure_mu_eq_top hq hν0 hνtop hμtop, hμtop]
        rcases lt_or_gt_of_ne hq with hqn | hqp
        · simp [hqn.not_gt, ENNReal.top_rpow_of_neg hqn, hν0]
        · simp [hqp, ENNReal.top_rpow_of_pos hqp, ENNReal.top_mul hrt_ne0]
      · have hb_pos : 0 < μ.real (Metric.closedBall x r) := ENNReal.toReal_pos hμ0 hμtop
        rw [localMultifractalRatio_eq_real_of_pos_ne_top q hν0 hνtop (pos_iff_ne_zero.mpr hμ0)
            hμtop, mul_ofReal_rpow_eq hμ0 hμtop, ← ha_ofReal, ENNReal.ofReal_lt_ofReal_iff ha_pos,
          EReal.coe_lt_coe_iff]
        exact div_log_lt_iff ha_pos hb_pos hr0 hr1

/-- Fixed-scale non-strict lower threshold equivalence for `localMultifractalRatio`. -/
theorem le_localMultifractalRatio_iff {μ ν : Measure X} {q t : ℝ} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hν0 : 0 < ν (Metric.closedBall x r))
    (hνtop : ν (Metric.closedBall x r) ≠ ⊤) :
    (t : EReal) ≤ localMultifractalRatio μ ν q x r ↔
      ν (Metric.closedBall x r) ≤ μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) := by
  rw [← not_lt, localMultifractalRatio_lt_iff hr0 hr1 hν0 hνtop, not_lt]

/-- Fixed-scale non-strict upper threshold equivalence for `localMultifractalRatio`. -/
theorem localMultifractalRatio_le_iff {μ ν : Measure X} {q t : ℝ} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hν0 : 0 < ν (Metric.closedBall x r))
    (hνtop : ν (Metric.closedBall x r) ≠ ⊤) :
    localMultifractalRatio μ ν q x r ≤ (t : EReal) ↔
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) ≤ ν (Metric.closedBall x r) := by
  rw [← not_lt, lt_localMultifractalRatio_iff hr0 hr1 hν0 hνtop, not_lt]

private lemma eventually_Ioo_support {ν : Measure X} [IsFiniteMeasure ν] {x : X}
    (hx : x ∈ ν.support) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r < 1 ∧ 0 < ν (Metric.closedBall x r) ∧ ν (Metric.closedBall x r) ≠ ⊤ := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hpos : 0 < ν (Metric.closedBall x r) :=
    ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x r)
      (Metric.ball_mem_nhds x hr.1)).trans_le (measure_mono Metric.ball_subset_closedBall)
  exact ⟨hr.1, hr.2, hpos, measure_ne_top ν _⟩

private lemma frequently_nhdsGT_iff {P : ℝ → Prop} :
    (∃ᶠ r in 𝓝[>] (0 : ℝ), P r) ↔ ∀ δ : ℝ, 0 < δ → ∃ r ∈ Set.Ioo (0 : ℝ) δ, P r := by
  rw [Filter.Frequently, Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
  simp [Set.not_subset]

/-- If $t < \underline{\alpha}_{\mu,\nu}^q(x)$, then $\nu(\overline{B}(x, r)) <
\mu(\overline{B}(x, r))^q r^t$ eventually as $r \to 0^+$. -/
theorem eventually_measure_closedBall_lt_of_lt_lowerLocalMultifractalDim {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (ht : (t : EReal) < lowerLocalMultifractalDim μ ν q x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) := by
  filter_upwards [Filter.eventually_lt_of_lt_liminf ht, eventually_Ioo_support hx] with r hr h
  exact (lt_localMultifractalRatio_iff h.1 h.2.1 h.2.2.1 h.2.2.2).mp hr

/-- If $\underline{\alpha}_{\mu,\nu}^q(x) < t$, then $\mu(\overline{B}(x, r))^q r^t <
\nu(\overline{B}(x, r))$ frequently as $r \to 0^+$. -/
theorem frequently_lt_measure_closedBall_of_lowerLocalMultifractalDim_lt {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (ht : lowerLocalMultifractalDim μ ν q x < (t : EReal)) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ),
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) < ν (Metric.closedBall x r) := by
  have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), localMultifractalRatio μ ν q x r < (t : EReal) := by
    by_contra h; rw [Filter.not_frequently] at h
    exact ht.not_ge (Filter.le_liminf_of_le (h := h.mono fun _ hr ↦ le_of_not_gt hr))
  refine (hfreq.and_eventually (eventually_Ioo_support hx)).mono fun r hr ↦
    (localMultifractalRatio_lt_iff hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2).mp hr.1

/-- Radius-interval form of `frequently_lt_measure_closedBall_of_lowerLocalMultifractalDim_lt`. -/
theorem exists_lt_measure_closedBall_of_lowerLocalMultifractalDim_lt {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (ht : lowerLocalMultifractalDim μ ν q x < (t : EReal)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) δ,
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) < ν (Metric.closedBall x r) :=
  frequently_nhdsGT_iff.mp
    (frequently_lt_measure_closedBall_of_lowerLocalMultifractalDim_lt hx ht) δ hδ

/-- If $t < \overline{\alpha}_{\mu,\nu}^q(x)$, then $\nu(\overline{B}(x, r)) <
\mu(\overline{B}(x, r))^q r^t$ frequently as $r \to 0^+$. -/
theorem frequently_measure_closedBall_lt_of_lt_upperLocalMultifractalDim {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (ht : (t : EReal) < upperLocalMultifractalDim μ ν q x) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ),
      ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) := by
  have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), (t : EReal) < localMultifractalRatio μ ν q x r := by
    by_contra h; rw [Filter.not_frequently] at h
    exact ht.not_ge (Filter.limsup_le_of_le (h := h.mono fun _ hr ↦ le_of_not_gt hr))
  refine (hfreq.and_eventually (eventually_Ioo_support hx)).mono fun r hr ↦
    (lt_localMultifractalRatio_iff hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2).mp hr.1

/-- Radius-interval form of `frequently_measure_closedBall_lt_of_lt_upperLocalMultifractalDim`. -/
theorem exists_measure_closedBall_lt_of_lt_upperLocalMultifractalDim {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (ht : (t : EReal) < upperLocalMultifractalDim μ ν q x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) δ,
      ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) :=
  frequently_nhdsGT_iff.mp
    (frequently_measure_closedBall_lt_of_lt_upperLocalMultifractalDim hx ht) δ hδ

/-- If $\overline{\alpha}_{\mu,\nu}^q(x) < t$, then $\mu(\overline{B}(x, r))^q r^t <
\nu(\overline{B}(x, r))$ eventually as $r \to 0^+$. -/
theorem eventually_lt_measure_closedBall_of_upperLocalMultifractalDim_lt {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (ht : upperLocalMultifractalDim μ ν q x < (t : EReal)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) < ν (Metric.closedBall x r) := by
  filter_upwards [Filter.eventually_lt_of_limsup_lt ht, eventually_Ioo_support hx] with r hr h
  exact (localMultifractalRatio_lt_iff h.1 h.2.1 h.2.2.1 h.2.2.2).mp hr

/-- If $\nu(\overline{B}(x, r)) \le \mu(\overline{B}(x, r))^q r^t$ eventually as $r \to 0^+$,
then $t \le \underline{\alpha}_{\mu,\nu}^q(x)$. -/
theorem le_lowerLocalMultifractalDim_of_eventually_measure_closedBall_le {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ν (Metric.closedBall x r) ≤ μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t)) :
    (t : EReal) ≤ lowerLocalMultifractalDim μ ν q x := by
  rw [lowerLocalMultifractalDim_def]; refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [h, eventually_Ioo_support hx] with r hr hs
  exact (le_localMultifractalRatio_iff hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).mpr hr

/-- If $\mu(\overline{B}(x, r))^q r^t \le \nu(\overline{B}(x, r))$ eventually as $r \to 0^+$,
then $\overline{\alpha}_{\mu,\nu}^q(x) \le t$. -/
theorem upperLocalMultifractalDim_le_of_eventually_le_measure_closedBall {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) ≤ ν (Metric.closedBall x r)) :
    upperLocalMultifractalDim μ ν q x ≤ (t : EReal) := by
  rw [upperLocalMultifractalDim_def]; refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [h, eventually_Ioo_support hx] with r hr hs
  exact (localMultifractalRatio_le_iff hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).mpr hr

/-- If $\mu(\overline{B}(x, r))^q r^t \le \nu(\overline{B}(x, r))$ frequently as $r \to 0^+$,
then $\underline{\alpha}_{\mu,\nu}^q(x) \le t$. -/
theorem lowerLocalMultifractalDim_le_of_frequently_le_measure_closedBall {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) ≤ ν (Metric.closedBall x r)) :
    lowerLocalMultifractalDim μ ν q x ≤ (t : EReal) := by
  rw [lowerLocalMultifractalDim_def]; refine Filter.liminf_le_of_frequently_le' ?_
  exact (h.and_eventually (eventually_Ioo_support hx)).mono fun r hr ↦
    (localMultifractalRatio_le_iff hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2).mpr hr.1

/-- If $\nu(\overline{B}(x, r)) \le \mu(\overline{B}(x, r))^q r^t$ frequently as $r \to 0^+$,
then $t \le \overline{\alpha}_{\mu,\nu}^q(x)$. -/
theorem le_upperLocalMultifractalDim_of_frequently_measure_closedBall_le {μ ν : Measure X}
    [IsFiniteMeasure ν] {q t : ℝ} {x : X} (hx : x ∈ ν.support)
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      ν (Metric.closedBall x r) ≤ μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t)) :
    (t : EReal) ≤ upperLocalMultifractalDim μ ν q x := by
  rw [upperLocalMultifractalDim_def]; refine Filter.le_limsup_of_frequently_le' ?_
  exact (h.and_eventually (eventually_Ioo_support hx)).mono fun r hr ↦
    (le_localMultifractalRatio_iff hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2).mpr hr.1

end LocalMultifractalIndices

/-! ### 4. Borel Measurability of Ball Measures, Ratios, and Local Dimensions -/

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

omit [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma iInter_closedBall_add_one_div (x : X) (r : ℝ) :
    (⋂ n : ℕ, Metric.closedBall x (r + 1 / (n + 1 : ℝ))) = Metric.closedBall x r := by
  ext z; simp only [Set.mem_iInter, Metric.mem_closedBall]
  refine ⟨fun h ↦ ?_, fun h n ↦ h.trans (le_add_of_nonneg_right (by positivity))⟩
  have htend : Tendsto (fun n : ℕ ↦ r + 1 / (n + 1 : ℝ)) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ h n

private lemma tendsto_measure_closedBall_seq (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (x : X) (r : ℝ) :
    Tendsto (fun n : ℕ ↦ μ (Metric.closedBall x (r + 1 / (n + 1 : ℝ)))) atTop
      (𝓝 (μ (Metric.closedBall x r))) := by
  rw [← iInter_closedBall_add_one_div x r]
  refine tendsto_measure_iInter_atTop (fun n ↦ measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (by gcongr))
    ⟨0, measure_closedBall_lt_top.ne⟩

/-- For fixed $r \in \mathbb{R}$, $x \mapsto \mu(\overline{B}(x, r))$ is upper semicontinuous
when $\mu$ is finite on compacts of a proper pseudometric space. -/
theorem upperSemicontinuous_measure_closedBall (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (r : ℝ) : UpperSemicontinuous (fun x : X ↦ μ (Metric.closedBall x r)) := by
  intro x y hy
  obtain ⟨n, hn⟩ := ((tendsto_measure_closedBall_seq μ x r).eventually (gt_mem_nhds hy)).exists
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds x (Nat.one_div_pos_of_nat (n := n))) fun x' hx' ↦ ?_
  have hsub : Metric.closedBall x' r ⊆ Metric.closedBall x (r + 1 / (n + 1 : ℝ)) := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢; rw [Metric.mem_ball] at hx'; linarith [dist_triangle z x' x]
  exact (measure_mono hsub).trans_lt hn

/-- Borel measurability of $x \mapsto \mu(\overline{B}(x, r))$ for fixed $r \in \mathbb{R}$. -/
theorem measurable_measure_closedBall (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (r : ℝ) :
    Measurable (fun x : X ↦ μ (Metric.closedBall x r)) :=
  (upperSemicontinuous_measure_closedBall μ r).measurable

/-- Borel measurability of $x \mapsto \alpha_{\mu,\nu}^q(x, r)$ for fixed $q, r \in \mathbb{R}$.
-/
theorem measurable_localMultifractalRatio (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] (q r : ℝ) :
    Measurable (fun x : X ↦ localMultifractalRatio μ ν q x r) := by
  have hν := measurable_measure_closedBall ν r
  have hμ := measurable_measure_closedBall μ r
  have hlogν := Real.measurable_log.comp hν.ennreal_toReal
  have hlogμ := Real.measurable_log.comp hμ.ennreal_toReal
  simp only [localMultifractalRatio]
  refine Measurable.ite (hν (measurableSet_singleton 0)) measurable_const ?_
  refine Measurable.ite (hν (measurableSet_singleton ⊤)) measurable_const ?_
  by_cases hqeq : q = 0
  · simp only [hqeq, ↓reduceIte]; exact (hlogν.div_const (Real.log r)).coe_real_ereal
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hqeq]
    refine Measurable.ite (hμ (measurableSet_singleton 0)) measurable_const ?_
    refine Measurable.ite (hμ (measurableSet_singleton ⊤)) measurable_const ?_
    exact ((hlogν.sub (hlogμ.const_mul q)).div_const (Real.log r)).coe_real_ereal

private lemma tendsto_measure_closedBall_nhdsGT (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (x : X) (r₀ : ℝ) :
    Tendsto (fun r : ℝ ↦ μ (Metric.closedBall x r)) (𝓝[>] r₀)
      (𝓝 (μ (Metric.closedBall x r₀))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (measure_mono (Metric.closedBall_subset_closedBall hr.le))
  · obtain ⟨n, hn⟩ := ((tendsto_measure_closedBall_seq μ x r₀).eventually (gt_mem_nhds hb)).exists
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r₀ Nat.one_div_pos_of_nat)] with r hr
    exact (measure_mono (Metric.closedBall_subset_closedBall hr.2.le)).trans_lt hn

private lemma tendsto_log_measure_closedBall_nhdsGT (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {x : X} {r₀ : ℝ} (hμ_pos : 0 < μ (Metric.closedBall x r₀)) :
    Tendsto (fun r ↦ Real.log (μ.real (Metric.closedBall x r))) (𝓝[>] r₀)
      (𝓝 (Real.log (μ.real (Metric.closedBall x r₀)))) :=
  (Real.continuousAt_log
    (ENNReal.toReal_pos hμ_pos.ne' measure_closedBall_lt_top.ne).ne').tendsto.comp
    ((ENNReal.continuousAt_toReal measure_closedBall_lt_top.ne).tendsto.comp
      (tendsto_measure_closedBall_nhdsGT μ x r₀))

private lemma tendsto_localMultifractalRatio_nhdsGT {μ ν : Measure X}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] {q : ℝ} {x : X}
    (hν_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.closedBall x r))
    (hμ_pos : q = 0 ∨ ∀ r : ℝ, 0 < r → 0 < μ (Metric.closedBall x r))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (localMultifractalRatio μ ν q x) (𝓝[>] r₀)
      (𝓝 (localMultifractalRatio μ ν q x r₀)) := by
  have hlog_r₀ : Real.log r₀ ≠ 0 := (Real.log_neg hr₀.1 hr₀.2).ne
  have hlogν := tendsto_log_measure_closedBall_nhdsGT ν (hν_pos r₀ hr₀.1)
  have hlogr : Tendsto Real.log (𝓝[>] r₀) (𝓝 (Real.log r₀)) :=
    (Real.continuousAt_log hr₀.1.ne').mono_left nhdsWithin_le_nhds
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] r₀ := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr₀)
  rcases hμ_pos with rfl | hμ_pos'
  · have hfg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, localMultifractalRatio μ ν 0 x r =
        ((Real.log (ν.real (Metric.closedBall x r)) / Real.log r : ℝ) : EReal) :=
      fun r hr ↦ localMultifractalRatio_zero_of_pos_ne_top μ (hν_pos r hr.1)
        measure_closedBall_lt_top.ne
    rw [hfg r₀ hr₀]
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hlogν.div hlogr hlog_r₀)).congr' (Filter.eventually_of_mem hIoo fun r hr ↦ (hfg r hr).symm)
  · have hlogμ := tendsto_log_measure_closedBall_nhdsGT μ (hμ_pos' r₀ hr₀.1)
    have hfg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, localMultifractalRatio μ ν q x r =
        (((Real.log (ν.real (Metric.closedBall x r)) -
            q * Real.log (μ.real (Metric.closedBall x r))) / Real.log r : ℝ) : EReal) :=
      fun r hr ↦ localMultifractalRatio_eq_real_of_pos_ne_top q (hν_pos r hr.1)
        measure_closedBall_lt_top.ne (hμ_pos' r hr.1) measure_closedBall_lt_top.ne
    rw [hfg r₀ hr₀]
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp
      ((hlogν.sub (tendsto_const_nhds.mul hlogμ)).div hlogr hlog_r₀)).congr'
      (Filter.eventually_of_mem hIoo fun r hr ↦ (hfg r hr).symm)

omit [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma iInf_Ioo_eq_iInf_rat {α : Type*} [CompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {g : ℝ → α} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hrc : ∀ r₀ ∈ Set.Ioo (0 : ℝ) 1, Tendsto g (𝓝[>] r₀) (𝓝 (g r₀))) :
    (⨅ (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) δ), g r) =
      ⨅ (s : ℚ) (_ : (s : ℝ) ∈ Set.Ioo (0 : ℝ) δ), g s := by
  refine le_antisymm (le_iInf₂ fun s hs ↦ iInf₂_le (s : ℝ) hs) (le_iInf₂ fun r hr ↦
    le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨b, hrb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hrc r ⟨hr.1, hr.2.trans_le hδ1⟩).eventually (gt_mem_nhds hlt))
  obtain ⟨s, hrs, hsb⟩ := exists_rat_btwn (lt_min hrb hr.2)
  have hs_mem : (s : ℝ) ∈ Set.Ioo (0 : ℝ) δ := ⟨hr.1.trans hrs, hsb.trans_le (min_le_right _ _)⟩
  have hle : (⨅ (t : ℚ) (_ : (t : ℝ) ∈ Set.Ioo (0 : ℝ) δ), g t) ≤ g s :=
    (iInf_le _ s).trans (iInf_le (fun _ ↦ g s) hs_mem)
  exact (hb ⟨hrs, hsb.trans_le (min_le_left _ _)⟩).not_ge hle

omit [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma liminf_nhdsGT_eq_iSup_iInf_rat {α : Type*} [CompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {g : ℝ → α}
    (hrc : ∀ r₀ ∈ Set.Ioo (0 : ℝ) 1, Tendsto g (𝓝[>] r₀) (𝓝 (g r₀))) :
    Filter.liminf g (𝓝[>] (0 : ℝ)) =
      ⨆ n : ℕ, ⨅ (s : ℚ) (_ : (s : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ))), g s := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · rw [Filter.liminf_eq]; refine sSup_le fun a ha ↦ ?_
    obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hle : (1 / (n + 2 : ℝ)) ≤ δ :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le
    exact le_iSup_of_le n (le_iInf₂ fun s hs ↦ hIoo ⟨hs.1, hs.2.trans_le hle⟩)
  · rw [← iInf_Ioo_eq_iInf_rat (by rw [div_le_one (by positivity)]; linarith) hrc]
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ))] with r hr
    exact iInf₂_le r hr

omit [ProperSpace X] [OpensMeasurableSpace X] in
private lemma mem_posBallSet_iff {μ : Measure X} {x : X} :
    (∀ n : ℕ, 0 < μ (Metric.closedBall x (1 / (n + 1 : ℝ)))) ↔
      ∀ r : ℝ, 0 < r → 0 < μ (Metric.closedBall x r) := by
  refine ⟨fun h r hr ↦ ?_, fun h n ↦ h _ Nat.one_div_pos_of_nat⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  exact (h n).trans_le (measure_mono (Metric.closedBall_subset_closedBall hn.le))

private lemma measurableSet_posBallSet (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    MeasurableSet {x : X | ∀ n : ℕ, 0 < μ (Metric.closedBall x (1 / (n + 1 : ℝ)))} := by
  have heq : {x : X | ∀ n : ℕ, 0 < μ (Metric.closedBall x (1 / (n + 1 : ℝ)))} =
      ⋂ n : ℕ, (fun x ↦ μ (Metric.closedBall x (1 / (n + 1 : ℝ)))) ⁻¹' Set.Ioi 0 := by
    ext x; simp
  rw [heq]; exact MeasurableSet.iInter fun n ↦ measurable_measure_closedBall μ _ measurableSet_Ioi

omit [ProperSpace X] [OpensMeasurableSpace X] in
private lemma eventually_ratio_eq_top_of_not_posBall {μ ν : Measure X} {q : ℝ} {x : X}
    (hx : ¬∀ n : ℕ, 0 < ν (Metric.closedBall x (1 / (n + 1 : ℝ)))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), localMultifractalRatio μ ν q x r = ⊤ := by
  simp only [not_forall, not_lt, nonpos_iff_eq_zero] at hx; obtain ⟨n, hn⟩ := hx
  filter_upwards [Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1 : ℝ))] with r hr
  exact localMultifractalRatio_of_measure_nu_eq_zero μ q
    (measure_mono_null (Metric.closedBall_subset_closedBall hr.2.le) hn)

omit [OpensMeasurableSpace X] in
private lemma eventually_ratio_eq_ite_of_not_posBall {μ ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {q : ℝ} (hq : q ≠ 0) {x : X}
    (hxν : ∀ n : ℕ, 0 < ν (Metric.closedBall x (1 / (n + 1 : ℝ))))
    (hxμ : ¬∀ n : ℕ, 0 < μ (Metric.closedBall x (1 / (n + 1 : ℝ)))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), localMultifractalRatio μ ν q x r = if 0 < q then ⊥ else ⊤ := by
  simp only [not_forall, not_lt, nonpos_iff_eq_zero] at hxμ; obtain ⟨n, hn⟩ := hxμ
  filter_upwards [Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1 : ℝ))] with r hr
  exact localMultifractalRatio_of_measure_mu_eq_zero hq (mem_posBallSet_iff.mp hxν r hr.1)
    measure_closedBall_lt_top.ne
    (measure_mono_null (Metric.closedBall_subset_closedBall hr.2.le) hn)

private lemma measurable_localDim_aux (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] (q : ℝ) {G : (ℝ → EReal) → EReal}
    (hc : ∀ c : EReal, G (fun _ ↦ c) = c)
    (hcongr : ∀ {g₁ g₂ : ℝ → EReal}, (∀ᶠ r in 𝓝[>] (0 : ℝ), g₁ r = g₂ r) → G g₁ = G g₂)
    {F : X → EReal} (hF : Measurable F)
    (hpos : ∀ x, (∀ n : ℕ, 0 < ν (Metric.closedBall x (1 / (n + 1 : ℝ)))) →
      (q = 0 ∨ ∀ n : ℕ, 0 < μ (Metric.closedBall x (1 / (n + 1 : ℝ)))) →
      G (localMultifractalRatio μ ν q x) = F x) :
    Measurable (fun x ↦ G (localMultifractalRatio μ ν q x)) := by
  classical
  let Sν : Set X := {x | ∀ n : ℕ, 0 < ν (Metric.closedBall x (1 / (n + 1 : ℝ)))}
  let Sμ : Set X := {x | ∀ n : ℕ, 0 < μ (Metric.closedBall x (1 / (n + 1 : ℝ)))}
  have hnot_nu : ∀ x ∉ Sν, G (localMultifractalRatio μ ν q x) = ⊤ := fun x hx ↦
    (hcongr (eventually_ratio_eq_top_of_not_posBall hx)).trans (hc ⊤)
  by_cases hq : q = 0
  · have heq : (fun x ↦ G (localMultifractalRatio μ ν q x)) = Sν.piecewise F (fun _ ↦ ⊤) := by
      ext x; by_cases hx : x ∈ Sν
      · simp [Set.piecewise_eq_of_mem, hx, hpos x hx (Or.inl hq)]
      · simp [Set.piecewise_eq_of_notMem, hx, hnot_nu x hx]
    rw [heq]; exact Measurable.piecewise (measurableSet_posBallSet ν) hF measurable_const
  · have hnot_mu : ∀ x ∈ Sν, x ∉ Sμ →
        G (localMultifractalRatio μ ν q x) = if 0 < q then ⊥ else ⊤ := fun x hxν hxμ ↦
      (hcongr (eventually_ratio_eq_ite_of_not_posBall hq hxν hxμ)).trans (hc _)
    have heq : (fun x ↦ G (localMultifractalRatio μ ν q x)) =
        Sν.piecewise (Sμ.piecewise F (fun _ ↦ if 0 < q then ⊥ else ⊤)) (fun _ ↦ ⊤) := by
      ext x; by_cases hxν : x ∈ Sν
      · by_cases hxμ : x ∈ Sμ
        · simp [Set.piecewise_eq_of_mem, hxν, hxμ, hpos x hxν (Or.inr hxμ)]
        · simp [Set.piecewise_eq_of_mem, Set.piecewise_eq_of_notMem, hxν, hxμ,
            hnot_mu x hxν hxμ]
      · simp [Set.piecewise_eq_of_notMem, hxν, hnot_nu x hxν]
    rw [heq]
    exact Measurable.piecewise (measurableSet_posBallSet ν)
      (Measurable.piecewise (measurableSet_posBallSet μ) hF measurable_const) measurable_const

/-- Borel measurability of $x \mapsto \underline{\alpha}_{\mu,\nu}^q(x)$. -/
theorem measurable_lowerLocalMultifractalDim (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] (q : ℝ) :
    Measurable (lowerLocalMultifractalDim μ ν q) := by
  rw [funext (lowerLocalMultifractalDim_def μ ν q)]
  refine measurable_localDim_aux μ ν q Filter.liminf_const Filter.liminf_congr
    (Measurable.iSup fun (n : ℕ) ↦ Measurable.iInf fun (s : ℚ) ↦
      Measurable.iInf_Prop ((s : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)))
        (measurable_localMultifractalRatio μ ν q s)) fun x hxν hxμ ↦ ?_
  exact liminf_nhdsGT_eq_iSup_iInf_rat fun r₀ hr₀ ↦
    tendsto_localMultifractalRatio_nhdsGT (mem_posBallSet_iff.mp hxν)
      (hxμ.imp id fun h ↦ mem_posBallSet_iff.mp h) hr₀

/-- Borel measurability of $x \mapsto \overline{\alpha}_{\mu,\nu}^q(x)$. -/
theorem measurable_upperLocalMultifractalDim (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] (q : ℝ) :
    Measurable (upperLocalMultifractalDim μ ν q) := by
  rw [funext (upperLocalMultifractalDim_def μ ν q)]
  refine measurable_localDim_aux μ ν q Filter.limsup_const Filter.limsup_congr
    (Measurable.iInf fun (n : ℕ) ↦ Measurable.iSup fun (s : ℚ) ↦
      Measurable.iSup_Prop ((s : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)))
        (measurable_localMultifractalRatio μ ν q s)) fun x hxν hxμ ↦ ?_
  exact liminf_nhdsGT_eq_iSup_iInf_rat (α := ERealᵒᵈ) (g := localMultifractalRatio μ ν q x)
    fun r₀ hr₀ ↦ tendsto_localMultifractalRatio_nhdsGT (mem_posBallSet_iff.mp hxν)
      (hxμ.imp id fun h ↦ mem_posBallSet_iff.mp h) hr₀

end Measurability

end Papers.arxiv_1806_04636

end

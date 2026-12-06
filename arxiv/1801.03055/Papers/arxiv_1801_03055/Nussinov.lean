module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_1801_03055.Ensemble

/-!
# Nussinov–Jacobson SHAPE-Directed Energy, Crossover Analysis, and TVD Bounds

Formalizes the Nussinov–Jacobson SHAPE-directed pseudoenergy model, crossover point and crossover
window bounds, and deterministic total variation distance lower bounds from Section 4 of Torin
Greenwood and Christine E. Heitsch, *Deconvolving RNA base pairing signals*
(`arXiv:1801.03055v2`).

## Main declarations

- `binaryAuxData`, `mixedAuxData`, `njEnergy`, `SecondaryStructure.njEnergy`: noiseless binary
  auxiliary data sequences, linearly interpolated mixture data `M(p)`, and the Nussinov–Jacobson
  SHAPE-directed energy `E_{NJ}(x | M) = -[#bp](x) + ∑ i, C |S_i - M_i|` (Section 4, Eq. (2)).
- `njEnergy_left_of_mixed`, `njEnergy_right_of_mixed`, `njEnergy_sub_njEnergy_of_mixed`:
  closed-form evaluation of `E_{NJ}(A | M(p))` and `E_{NJ}(B | M(p))` for `p ∈ [0, 1]`.
- `njCrossoverPoint`, `njEnergy_eq_iff_eq_njCrossoverPoint`, `boltzmannProb_njEnergy_eq_iff`,
  `boltzmannProb_at_njCrossoverPoint`, `njCrossoverPoint_mem_Icc_iff`: closed-form crossover
  conformational ratio `p*` (Lemma 2) and characterization of when `p* ∈ [0, 1]`.
- `counterexample_njCrossoverPoint_zero_symmDiff`, `counterexample_njCrossoverPoint_outside_Icc`:
  concrete `SecondaryStructure` examples demonstrating that Lemma 2 requires
  `0 < pairedSymmDiffCount A B` for uniqueness and `|[#bp](B) - [#bp](A)| ≤ C [#bp](A \Delta B)`
  for `p* ∈ [0, 1]`.
- `InNJCrossoverWindow`, `inNJCrossoverWindow_imp_energy_diff_le`, `njCrossoverWindow_dist_le`,
  `njCrossoverWindow_diam_le`: upper bound `RT log 9 / (C [#bp](A \Delta B))` on the diameter of
  the crossover window (Lemma 3).
- `twoModePredictedRatio`, `twoModePredictedRatio_eq_inv_one_add_exp`, `case1_tvd_lower_bound`,
  `case2_tvd_lower_bound`: partition-function-free two-mode probability ratio and deterministic
  `1 / 4` total variation distance lower bounds in the uncentered-crossover (`p* ≥ 3 / 4`) and
  narrow-window (`RT log 9 / (C [#bp](A \Delta B)) ≤ 3 / 10`) regimes.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 4:
  - Eq. (2) (lines 156–158): `binaryAuxData`, `mixedAuxData`, `njEnergy`,
    `SecondaryStructure.njEnergy`.
  - Lemma 2 (lines 184–204): `njCrossoverPoint`, `njEnergy_left_of_mixed`,
    `njEnergy_right_of_mixed`, `njEnergy_eq_iff_eq_njCrossoverPoint`,
    `boltzmannProb_njEnergy_eq_iff`, `njCrossoverPoint_mem_Icc_iff`.
  - Lemma 3 (lines 208–231, Eq. (3)): `InNJCrossoverWindow`,
    `inNJCrossoverWindow_imp_energy_diff_le`, `njCrossoverWindow_dist_le`,
    `njCrossoverWindow_diam_le`.
  - Theorem 1 proof Cases 1 and 2 (lines 180, 245, 306): `twoModePredictedRatio`,
    `twoModePredictedRatio_eq_inv_one_add_exp`, `case1_tvd_lower_bound`,
    `case2_tvd_lower_bound`.

## Formalization notes

- Lemma 2 (`arXiv:1801.03055v2`, lines 184–188) states the crossover formula
  `p* = 1/2 + 1/(2C) - [#bp](A - B) / (C [#bp](A \Delta B))` without explicitly noting two
  standing non-degeneracy and feasibility conditions:
  1. Distinct secondary structures `A ≠ B` with identical binary pairing profiles
     (`[#bp](A \Delta B) = 0`, realized on length `n = 4` by `{(0, 1), (2, 3)}` and
     `{(0, 3), (1, 2)}`) have equal Nussinov–Jacobson energy for all `p ∈ [0, 1]`, so the
     crossover point is non-unique and the denominator `C [#bp](A \Delta B)` vanishes
     (`counterexample_njCrossoverPoint_zero_symmDiff`).
  2. When `|[#bp](B) - [#bp](A)| > C [#bp](A \Delta B)` (for instance `n = 2`, `A = ∅`,
     `B = {(0, 1)}`, `C = 1/2`), the algebraic solution `p* = 3/2` lies outside `[0, 1]` and
     no crossover occurs on `[0, 1]` (`counterexample_njCrossoverPoint_outside_Icc`).
-/

public section

namespace Papers.arxiv_1801_03055

/-! ### Nussinov–Jacobson SHAPE-Directed Energy (Section 4, Eq. (2)) -/

/-- Noiseless binary auxiliary data sequence `{S_i}` associated with a pairing profile `x`,
assigning `0` to paired nucleotides (`x i = true`) and `1` to unpaired nucleotides (`x i = false`)
(Section 4, Eq. (2)). -/
def binaryAuxData {n : ℕ} (x : PairingProfile n) : Fin n → ℝ :=
  fun i ↦ if x i then 0 else 1

/-- Unfolding lemma for `binaryAuxData`. -/
theorem binaryAuxData_def {n : ℕ} (x : PairingProfile n) :
    binaryAuxData x = fun i ↦ if x i then 0 else 1 := by
  unfold binaryAuxData
  rfl

@[simp, grind =]
lemma binaryAuxData_apply {n : ℕ} (x : PairingProfile n) (i : Fin n) :
    binaryAuxData x i = if x i then 0 else 1 := by
  unfold binaryAuxData
  rfl

/-- Linearly interpolated auxiliary data sequence `M(p)_i = p * S_i + (1 - p) * T_i` representing
a mixture of ratio `p` of `S` and `1 - p` of `T` (Section 4). -/
def mixedAuxData {n : ℕ} (S T : Fin n → ℝ) (p : ℝ) : Fin n → ℝ :=
  fun i ↦ p * S i + (1 - p) * T i

/-- Unfolding lemma for `mixedAuxData`. -/
theorem mixedAuxData_def {n : ℕ} (S T : Fin n → ℝ) (p : ℝ) :
    mixedAuxData S T p = fun i ↦ p * S i + (1 - p) * T i := by
  unfold mixedAuxData
  rfl

@[simp, grind =]
lemma mixedAuxData_apply {n : ℕ} (S T : Fin n → ℝ) (p : ℝ) (i : Fin n) :
    mixedAuxData S T p i = p * S i + (1 - p) * T i := by
  unfold mixedAuxData
  rfl

/-- Nussinov–Jacobson SHAPE-directed energy
`E_{NJ}(x | M) = -[#bp](x) + ∑ i, C * |S(x)_i - M_i|` of a pairing profile `x` given auxiliary
data `M` and weighting parameter `C` (Section 4, Eq. (2)). -/
def njEnergy {n : ℕ} (C : ℝ) (M : Fin n → ℝ) (x : PairingProfile n) : ℝ :=
  -(pairedCount x : ℝ) + ∑ i : Fin n, C * |binaryAuxData x i - M i|

/-- Unfolding lemma for `njEnergy`. -/
theorem njEnergy_def {n : ℕ} (C : ℝ) (M : Fin n → ℝ) (x : PairingProfile n) :
    njEnergy C M x = -(pairedCount x : ℝ) + ∑ i : Fin n, C * |binaryAuxData x i - M i| := by
  unfold njEnergy
  rfl

/-- Nussinov–Jacobson SHAPE-directed energy `E_{NJ}(S | M)` of a secondary structure `S`. -/
def SecondaryStructure.njEnergy {n : ℕ} (C : ℝ) (M : Fin n → ℝ) (S : SecondaryStructure n) : ℝ :=
  Papers.arxiv_1801_03055.njEnergy C M S.pairingProfile

/-- Unfolding lemma for `SecondaryStructure.njEnergy`. -/
theorem SecondaryStructure.njEnergy_def {n : ℕ} (C : ℝ) (M : Fin n → ℝ)
    (S : SecondaryStructure n) :
    S.njEnergy C M = Papers.arxiv_1801_03055.njEnergy C M S.pairingProfile := by
  unfold SecondaryStructure.njEnergy
  rfl

private lemma abs_binaryAuxData_sub_mixed_left {n : ℕ} (A B : PairingProfile n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    |binaryAuxData A i - mixedAuxData (binaryAuxData A) (binaryAuxData B) p i| =
      if A i ≠ B i then 1 - p else 0 := by
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  simp only [mixedAuxData_apply, binaryAuxData_apply]
  cases A i <;> cases B i <;> norm_num
  · exact hp.2
  · rw [abs_sub_comm]
    exact abs_of_nonneg hp1

private lemma abs_binaryAuxData_sub_mixed_right {n : ℕ} (A B : PairingProfile n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    |binaryAuxData B i - mixedAuxData (binaryAuxData A) (binaryAuxData B) p i| =
      if A i ≠ B i then p else 0 := by
  simp only [mixedAuxData_apply, binaryAuxData_apply]
  cases A i <;> cases B i <;> norm_num
  · exact hp.1
  · exact hp.1

/-- Closed-form Nussinov–Jacobson energy of profile `A` under mixed noiseless auxiliary data
`M(p)` for `p ∈ [0, 1]`: `E_{NJ}(A | M(p)) = -[#bp](A) + C (1 - p) [#bp](A \Delta B)`. -/
theorem njEnergy_left_of_mixed {n : ℕ} (C : ℝ) (A B : PairingProfile n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A =
      -(pairedCount A : ℝ) + C * (1 - p) * (pairedSymmDiffCount A B : ℝ) := by
  rw [njEnergy_def]
  congr 1
  have hsum :
      (∑ i : Fin n,
          C * |binaryAuxData A i - mixedAuxData (binaryAuxData A) (binaryAuxData B) p i|) =
        ∑ i : Fin n, if A i ≠ B i then C * (1 - p) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_binaryAuxData_sub_mixed_left A B hp i]
    split_ifs <;> ring
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← pairedSymmDiffCount_eq_card_filter_ne]
  ring

/-- Closed-form Nussinov–Jacobson energy of profile `B` under mixed noiseless auxiliary data
`M(p)` for `p ∈ [0, 1]`: `E_{NJ}(B | M(p)) = -[#bp](B) + C p [#bp](A \Delta B)`. -/
theorem njEnergy_right_of_mixed {n : ℕ} (C : ℝ) (A B : PairingProfile n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B =
      -(pairedCount B : ℝ) + C * p * (pairedSymmDiffCount A B : ℝ) := by
  rw [njEnergy_def]
  congr 1
  have hsum :
      (∑ i : Fin n,
          C * |binaryAuxData B i - mixedAuxData (binaryAuxData A) (binaryAuxData B) p i|) =
        ∑ i : Fin n, if A i ≠ B i then C * p else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_binaryAuxData_sub_mixed_right A B hp i]
    split_ifs <;> ring
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← pairedSymmDiffCount_eq_card_filter_ne]
  ring

/-- Difference `E_{NJ}(A | M(p)) - E_{NJ}(B | M(p))` of Nussinov–Jacobson energies on
`p ∈ [0, 1]`. -/
theorem njEnergy_sub_njEnergy_of_mixed {n : ℕ} (C : ℝ) (A B : PairingProfile n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B =
      (pairedCount B : ℝ) - (pairedCount A : ℝ) +
        C * (1 - 2 * p) * (pairedSymmDiffCount A B : ℝ) := by
  rw [njEnergy_left_of_mixed C A B hp, njEnergy_right_of_mixed C A B hp]
  ring

/-! ### Crossover Point (Lemma 2) and Counterexamples -/

/-- Crossover conformational ratio
`p* = 1/2 + 1/(2C) - [#bp](A - B) / (C [#bp](A \Delta B))` at which profiles `A` and `B` attain
equal Nussinov–Jacobson energy and Boltzmann probability (Section 4, Lemma 2). -/
noncomputable def njCrossoverPoint {n : ℕ} (C : ℝ) (A B : PairingProfile n) : ℝ :=
  1 / 2 + 1 / (2 * C) - (pairedDiffCount A B : ℝ) / (C * (pairedSymmDiffCount A B : ℝ))

/-- Unfolding lemma for `njCrossoverPoint`. -/
theorem njCrossoverPoint_def {n : ℕ} (C : ℝ) (A B : PairingProfile n) :
    njCrossoverPoint C A B =
      1 / 2 + 1 / (2 * C) - (pairedDiffCount A B : ℝ) / (C * (pairedSymmDiffCount A B : ℝ)) := by
  unfold njCrossoverPoint
  rfl

/-- Equivalent form `p* = 1/2 + ([#bp](B) - [#bp](A)) / (2 C [#bp](A \Delta B))` of the crossover
point via the set-theoretic identity `[#bp](A) + [#bp](B - A) = [#bp](B) + [#bp](A - B)`. -/
theorem njCrossoverPoint_eq_pairedCount_diff {n : ℕ} {C : ℝ} (hC : 0 < C)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B) :
    njCrossoverPoint C A B =
      1 / 2 + ((pairedCount B : ℝ) - (pairedCount A : ℝ)) /
        (2 * C * (pairedSymmDiffCount A B : ℝ)) := by
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hcons : (pairedCount A : ℝ) + (pairedDiffCount B A : ℝ) =
      (pairedCount B : ℝ) + (pairedDiffCount A B : ℝ) := by
    exact_mod_cast pairedCount_add_pairedDiffCount A B
  have hsymm : (pairedSymmDiffCount A B : ℝ) =
      (pairedDiffCount A B : ℝ) + (pairedDiffCount B A : ℝ) := by
    exact_mod_cast pairedSymmDiffCount_def A B
  rw [njCrossoverPoint_def]
  have hC_ne : C ≠ 0 := hC.ne'
  have hΔ_ne : (pairedSymmDiffCount A B : ℝ) ≠ 0 := hΔ_pos.ne'
  field_simp [hC_ne, hΔ_ne]
  linarith

/-- For `0 < C`, `0 < [#bp](A \Delta B)`, and `p ∈ [0, 1]`, structures `A` and `B` have equal
Nussinov–Jacobson energy under `M(p)` if and only if `p = njCrossoverPoint C A B` (Lemma 2). -/
theorem njEnergy_eq_iff_eq_njCrossoverPoint {n : ℕ} {C : ℝ} (hC : 0 < C)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A =
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B ↔
      p = njCrossoverPoint C A B := by
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hw_pos : 0 < 2 * C * (pairedSymmDiffCount A B : ℝ) := by positivity
  rw [← sub_eq_zero, njEnergy_sub_njEnergy_of_mixed C A B hp,
    njCrossoverPoint_eq_pairedCount_diff hC hΔ]
  constructor
  · intro heq
    have hmul : 2 * C * (pairedSymmDiffCount A B : ℝ) * p =
        C * (pairedSymmDiffCount A B : ℝ) + ((pairedCount B : ℝ) - (pairedCount A : ℝ)) := by
      linarith
    rw [← sub_eq_iff_eq_add', eq_div_iff hw_pos.ne']
    linarith
  · intro hp_eq
    rw [hp_eq]
    field_simp [hC.ne', hΔ_pos.ne']
    ring

/-- For `0 < C`, `0 < RT`, `0 < [#bp](A \Delta B)`, and `p ∈ [0, 1]`, structures `A` and `B` have
equal Boltzmann probability under `M(p)` if and only if `p = njCrossoverPoint C A B`. -/
theorem boltzmannProb_njEnergy_eq_iff {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A =
        boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT B ↔
      p = njCrossoverPoint C A B :=
  (boltzmannProb_eq_iff_energy_eq _ hRT A B).trans (njEnergy_eq_iff_eq_njCrossoverPoint hC hΔ hp)

/-- When `njCrossoverPoint C A B ∈ [0, 1]`, evaluating the Boltzmann distribution at
`p = njCrossoverPoint C A B` assigns equal probability to `A` and `B`. -/
theorem boltzmannProb_at_njCrossoverPoint {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B)
    (hp : njCrossoverPoint C A B ∈ Set.Icc (0 : ℝ) 1) :
    boltzmannProb
        (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) (njCrossoverPoint C A B)))
        RT A =
      boltzmannProb
        (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) (njCrossoverPoint C A B)))
        RT B :=
  (boltzmannProb_njEnergy_eq_iff hC hRT hΔ hp).2 rfl

/-- For `0 < C` and `0 < [#bp](A \Delta B)`, the crossover point `njCrossoverPoint C A B` lies in
`[0, 1]` if and only if `|[#bp](B) - [#bp](A)| ≤ C [#bp](A \Delta B)`. -/
theorem njCrossoverPoint_mem_Icc_iff {n : ℕ} {C : ℝ} (hC : 0 < C)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B) :
    njCrossoverPoint C A B ∈ Set.Icc (0 : ℝ) 1 ↔
      |(pairedCount B : ℝ) - (pairedCount A : ℝ)| ≤ C * (pairedSymmDiffCount A B : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hw_pos : 0 < 2 * C * (pairedSymmDiffCount A B : ℝ) := by positivity
  rw [njCrossoverPoint_eq_pairedCount_diff hC hΔ, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : -(1 / 2 : ℝ) ≤
        ((pairedCount B : ℝ) - (pairedCount A : ℝ)) / (2 * C * (pairedSymmDiffCount A B : ℝ)) := by
      linarith
    have hhi' :
        ((pairedCount B : ℝ) - (pairedCount A : ℝ)) / (2 * C * (pairedSymmDiffCount A B : ℝ)) ≤
          1 / 2 := by
      linarith
    rw [le_div_iff₀ hw_pos] at hlo'
    rw [div_le_iff₀ hw_pos] at hhi'
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : -(1 / 2 : ℝ) ≤
        ((pairedCount B : ℝ) - (pairedCount A : ℝ)) / (2 * C * (pairedSymmDiffCount A B : ℝ)) := by
      rw [le_div_iff₀ hw_pos]
      linarith
    have hhi' :
        ((pairedCount B : ℝ) - (pairedCount A : ℝ)) / (2 * C * (pairedSymmDiffCount A B : ℝ)) ≤
          1 / 2 := by
      rw [div_le_iff₀ hw_pos]
      linarith
    constructor <;> linarith

private def tandemPairsStruct4 : SecondaryStructure 4 where
  pairs := {(0, 1), (2, 3)}
  lt_of_mem := by decide
  disjoint_endpoints := by decide
  noncrossing := by decide

private def nestedPairsStruct4 : SecondaryStructure 4 where
  pairs := {(0, 3), (1, 2)}
  lt_of_mem := by decide
  disjoint_endpoints := by decide
  noncrossing := by decide

private lemma tandemPairsStruct4_pairingProfile (i : Fin 4) :
    tandemPairsStruct4.pairingProfile i = true := by
  rw [SecondaryStructure.pairingProfile_apply, SecondaryStructure.isPaired_iff]
  fin_cases i
  · exact ⟨(0, 1), by decide, Or.inl rfl⟩
  · exact ⟨(0, 1), by decide, Or.inr rfl⟩
  · exact ⟨(2, 3), by decide, Or.inl rfl⟩
  · exact ⟨(2, 3), by decide, Or.inr rfl⟩

private lemma nestedPairsStruct4_pairingProfile (i : Fin 4) :
    nestedPairsStruct4.pairingProfile i = true := by
  rw [SecondaryStructure.pairingProfile_apply, SecondaryStructure.isPaired_iff]
  fin_cases i
  · exact ⟨(0, 3), by decide, Or.inl rfl⟩
  · exact ⟨(1, 2), by decide, Or.inl rfl⟩
  · exact ⟨(1, 2), by decide, Or.inr rfl⟩
  · exact ⟨(0, 3), by decide, Or.inr rfl⟩

/-- Counterexample showing Lemma 2 requires `0 < [#bp](A \Delta B)`: the two distinct length-4
pseudoknot-free secondary structures `{(0, 1), (2, 3)}` and `{(0, 3), (1, 2)}` have identical
binary pairing profiles (`[#bp](A \Delta B) = 0`) and equal Nussinov–Jacobson energy for every
`p ∈ [0, 1]`. -/
theorem counterexample_njCrossoverPoint_zero_symmDiff :
    ∃ A B : SecondaryStructure 4, A ≠ B ∧
      pairedSymmDiffCount A.pairingProfile B.pairingProfile = 0 ∧
      ∀ C : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1,
        A.njEnergy C (mixedAuxData (binaryAuxData A.pairingProfile)
          (binaryAuxData B.pairingProfile) p) =
        B.njEnergy C (mixedAuxData (binaryAuxData A.pairingProfile)
          (binaryAuxData B.pairingProfile) p) := by
  have hprof : tandemPairsStruct4.pairingProfile = nestedPairsStruct4.pairingProfile := by
    ext i
    rw [tandemPairsStruct4_pairingProfile, nestedPairsStruct4_pairingProfile]
  refine ⟨tandemPairsStruct4, nestedPairsStruct4, ?_, ?_, ?_⟩
  · intro h
    have hmem : ((0 : Fin 4), (1 : Fin 4)) ∈ tandemPairsStruct4.pairs := by decide
    rw [h] at hmem
    revert hmem
    decide
  · rw [hprof, pairedSymmDiffCount_eq_card_filter_ne]
    simp
  · intro C p _
    rw [SecondaryStructure.njEnergy_def, SecondaryStructure.njEnergy_def, hprof]

private def emptyStruct2 : SecondaryStructure 2 where
  pairs := ∅
  lt_of_mem := by simp
  disjoint_endpoints := by simp
  noncrossing := by simp

private def singlePairStruct2 : SecondaryStructure 2 where
  pairs := {(0, 1)}
  lt_of_mem := by decide
  disjoint_endpoints := by decide
  noncrossing := by decide

private lemma emptyStruct2_pairingProfile (i : Fin 2) :
    emptyStruct2.pairingProfile i = false := by
  rw [Bool.eq_false_iff, ne_eq, SecondaryStructure.pairingProfile_apply,
    SecondaryStructure.isPaired_iff]
  simp [emptyStruct2]

private lemma singlePairStruct2_pairingProfile (i : Fin 2) :
    singlePairStruct2.pairingProfile i = true := by
  rw [SecondaryStructure.pairingProfile_apply, SecondaryStructure.isPaired_iff]
  fin_cases i
  · exact ⟨(0, 1), by decide, Or.inl rfl⟩
  · exact ⟨(0, 1), by decide, Or.inr rfl⟩

/-- Counterexample showing `njCrossoverPoint C A B` can lie outside `[0, 1]` when
`|[#bp](B) - [#bp](A)| > C [#bp](A \Delta B)`: for `n = 2`, `A = ∅`, `B = {(0, 1)}`, and
`C = 1 / 2`, we have `p* = 3 / 2 ∉ [0, 1]` and `B` has strictly lower Nussinov–Jacobson energy
than `A` across the entire interval `[0, 1]`. -/
theorem counterexample_njCrossoverPoint_outside_Icc :
    ∃ A B : SecondaryStructure 2, A ≠ B ∧
      0 < pairedSymmDiffCount A.pairingProfile B.pairingProfile ∧
      njCrossoverPoint (1 / 2) A.pairingProfile B.pairingProfile = 3 / 2 ∧
      njCrossoverPoint (1 / 2) A.pairingProfile B.pairingProfile ∉ Set.Icc (0 : ℝ) 1 ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        B.njEnergy (1 / 2) (mixedAuxData (binaryAuxData A.pairingProfile)
          (binaryAuxData B.pairingProfile) p) <
        A.njEnergy (1 / 2) (mixedAuxData (binaryAuxData A.pairingProfile)
          (binaryAuxData B.pairingProfile) p) := by
  have hAB : emptyStruct2 ≠ singlePairStruct2 := by
    intro h
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ singlePairStruct2.pairs := by decide
    rw [← h] at hmem
    revert hmem
    decide
  have hcountA : pairedCount emptyStruct2.pairingProfile = 0 := by
    rw [pairedCount_def]
    simp_rw [emptyStruct2_pairingProfile]
    simp
  have hcountB : pairedCount singlePairStruct2.pairingProfile = 2 := by
    rw [pairedCount_def]
    simp_rw [singlePairStruct2_pairingProfile]
    simp
  have hdiffAB :
      pairedDiffCount emptyStruct2.pairingProfile singlePairStruct2.pairingProfile = 0 := by
    rw [pairedDiffCount_def]
    simp_rw [emptyStruct2_pairingProfile]
    simp
  have hsymm :
      pairedSymmDiffCount emptyStruct2.pairingProfile singlePairStruct2.pairingProfile = 2 := by
    rw [pairedSymmDiffCount_eq_card_filter_ne]
    simp_rw [emptyStruct2_pairingProfile, singlePairStruct2_pairingProfile]
    simp
  have hpstar :
      njCrossoverPoint (1 / 2) emptyStruct2.pairingProfile singlePairStruct2.pairingProfile =
        3 / 2 := by
    rw [njCrossoverPoint_def, hdiffAB, Nat.cast_zero, zero_div, sub_zero]
    norm_num
  refine ⟨emptyStruct2, singlePairStruct2, hAB, ?_, hpstar, ?_, ?_⟩
  · omega
  · rw [hpstar, Set.mem_Icc]
    norm_num
  · intro p hp
    rw [SecondaryStructure.njEnergy_def, SecondaryStructure.njEnergy_def,
      njEnergy_left_of_mixed _ _ _ hp, njEnergy_right_of_mixed _ _ _ hp,
      hcountA, hcountB, hsymm]
    norm_num
    linarith [hp.2]

/-! ### Crossover Window Diameter Bound (Lemma 3) -/

/-- Predicate expressing that `p ∈ [0, 1]` lies in the crossover window of pairing profiles `A` and
`B` under the Nussinov–Jacobson model with parameter `C` and thermal energy `RT`, meaning both
structures occur with Boltzmann probability at least `1 / 10` (Section 4, Lemma 3). -/
def InNJCrossoverWindow (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 / 10 : ℝ) ≤
      boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A ∧
    (1 / 10 : ℝ) ≤
      boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT B

@[grind =]
lemma inNJCrossoverWindow_iff (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) :
    InNJCrossoverWindow n C RT A B p ↔
      p ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 / 10 : ℝ) ≤
          boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A ∧
        (1 / 10 : ℝ) ≤
          boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT B := by
  unfold InNJCrossoverWindow
  rfl

private lemma energy_diff_le_log_nine_of_boltzmannProb_ge {α : Type*} [Fintype α]
    (E : α → ℝ) {RT : ℝ} (hRT : 0 < RT) {X Y : α} (hXY : X ≠ Y)
    (hX : (1 / 10 : ℝ) ≤ boltzmannProb E RT X) :
    E X - E Y ≤ RT * Real.log 9 := by
  classical
  have : Nonempty α := ⟨X⟩
  have hsum_le : boltzmannProb E RT X + boltzmannProb E RT Y ≤ 1 := by
    calc
      boltzmannProb E RT X + boltzmannProb E RT Y
          = ∑ S ∈ ({X, Y} : Finset α), boltzmannProb E RT S :=
        (Finset.sum_pair hXY).symm
      _ ≤ ∑ S : α, boltzmannProb E RT S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun S _ _ ↦ boltzmannProb_nonneg E RT S
      _ = 1 := sum_boltzmannProb_eq_one E RT
  have hY_le : boltzmannProb E RT Y ≤ 9 * boltzmannProb E RT X := by linarith
  have hZ_pos : 0 < partitionFunction E RT := partitionFunction_pos E RT
  rw [boltzmannProb_def, boltzmannProb_def, mul_div_assoc',
    div_le_div_iff_of_pos_right hZ_pos] at hY_le
  have hlog : Real.log (Real.exp (-E Y / RT)) ≤ Real.log (9 * Real.exp (-E X / RT)) :=
    Real.log_le_log (Real.exp_pos _) hY_le
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul : -E Y ≤ RT * Real.log 9 + -E X := by
    have := (div_le_iff₀ hRT).mp (by linarith : -E Y / RT ≤ Real.log 9 + -E X / RT)
    calc
      -E Y ≤ (Real.log 9 + -E X / RT) * RT := this
      _ = RT * Real.log 9 + -E X := by
        rw [add_mul, div_mul_cancel₀ _ hRT.ne', mul_comm]
  linarith

/-- Necessary energy-difference inequality for membership in the crossover window
(`|\#bp(B) - \#bp(A) - C (2 p - 1) \#bp(A \Delta B)| ≤ RT log 9`, Section 4, Lemma 3 proof). -/
theorem inNJCrossoverWindow_imp_energy_diff_le {n : ℕ} {C RT : ℝ} (hRT : 0 < RT)
    {A B : PairingProfile n} {p : ℝ} (hp : InNJCrossoverWindow n C RT A B p) :
    |(pairedCount B : ℝ) - (pairedCount A : ℝ) -
      C * (2 * p - 1) * (pairedSymmDiffCount A B : ℝ)| ≤ RT * Real.log 9 := by
  by_cases hAB : A = B
  · subst hAB
    have hsymm : pairedSymmDiffCount A A = 0 := by
      rw [pairedSymmDiffCount_eq_card_filter_ne]
      simp
    rw [hsymm, Nat.cast_zero, mul_zero, sub_self, sub_zero, abs_zero]
    have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    positivity
  · rcases hp with ⟨hpI, hPA, hPB⟩
    let E := njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)
    have h1 : E A - E B ≤ RT * Real.log 9 :=
      energy_diff_le_log_nine_of_boltzmannProb_ge E hRT hAB hPA
    have h2 : E B - E A ≤ RT * Real.log 9 :=
      energy_diff_le_log_nine_of_boltzmannProb_ge E hRT (Ne.symm hAB) hPB
    have habs : |E A - E B| ≤ RT * Real.log 9 := abs_le.mpr ⟨by linarith, h1⟩
    have hdiff :
        E A - E B =
          (pairedCount B : ℝ) - (pairedCount A : ℝ) -
            C * (2 * p - 1) * (pairedSymmDiffCount A B : ℝ) := by
      dsimp [E]
      rw [njEnergy_sub_njEnergy_of_mixed C A B hpI]
      ring
    rwa [← hdiff]

/-- Any two points `p₁, p₂` in the crossover window satisfy
`|p₁ - p₂| ≤ RT log 9 / (C [#bp](A \Delta B))` (Section 4, Lemma 3). -/
theorem njCrossoverWindow_dist_le {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B)
    {p₁ p₂ : ℝ} (hp₁ : InNJCrossoverWindow n C RT A B p₁)
    (hp₂ : InNJCrossoverWindow n C RT A B p₂) :
    |p₁ - p₂| ≤ RT * Real.log 9 / (C * (pairedSymmDiffCount A B : ℝ)) := by
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hw_pos : 0 < C * (pairedSymmDiffCount A B : ℝ) := mul_pos hC hΔ_pos
  have hb₁ := abs_le.mp (inNJCrossoverWindow_imp_energy_diff_le hRT hp₁)
  have hb₂ := abs_le.mp (inNJCrossoverWindow_imp_energy_diff_le hRT hp₂)
  have hprod :
      2 * (C * (pairedSymmDiffCount A B : ℝ)) * |p₁ - p₂| ≤ 2 * (RT * Real.log 9) := by
    rw [← abs_of_pos (by positivity : 0 < 2 * (C * (pairedSymmDiffCount A B : ℝ))),
      ← abs_mul, abs_le]
    constructor <;> linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
  rw [le_div_iff₀ hw_pos]
  linarith

/-- The metric diameter of the crossover window `{p | InNJCrossoverWindow n C RT A B p}` is at
most `RT log 9 / (C [#bp](A \Delta B))` (Section 4, Lemma 3). -/
theorem njCrossoverWindow_diam_le {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B) :
    Metric.diam {p | InNJCrossoverWindow n C RT A B p} ≤
      RT * Real.log 9 / (C * (pairedSymmDiffCount A B : ℝ)) := by
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hnonneg : 0 ≤ RT * Real.log 9 / (C * (pairedSymmDiffCount A B : ℝ)) := by positivity
  refine Metric.diam_le_of_forall_dist_le hnonneg fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Real.dist_eq]
  exact njCrossoverWindow_dist_le hC hRT hΔ hp₁ hp₂

/-! ### Two-Mode Conditional Ratio and Deterministic TVD Lower Bounds -/

/-- Conditional Boltzmann proportion `P(A | M(p)) / (P(A | M(p)) + P(B | M(p)))` of profile `A`
relative to `{A, B}` under the Nussinov–Jacobson model (Section 4, lines 180 and 218–221). -/
noncomputable def twoModePredictedRatio (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) : ℝ :=
  boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A /
    (boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A +
      boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT B)

/-- Unfolding lemma for `twoModePredictedRatio`. -/
theorem twoModePredictedRatio_def (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) :
    twoModePredictedRatio n C RT A B p =
      boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A /
        (boltzmannProb (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT A +
          boltzmannProb
            (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)) RT B) := by
  unfold twoModePredictedRatio
  rfl

/-- Cancellation of the partition function `Z` in `twoModePredictedRatio`, yielding the logistic
formula `(1 + exp((E_{NJ}(A | M(p)) - E_{NJ}(B | M(p))) / RT))⁻¹` (Section 4, line 180). -/
theorem twoModePredictedRatio_eq_inv_one_add_exp (n : ℕ) (C RT : ℝ)
    (A B : PairingProfile n) (p : ℝ) :
    twoModePredictedRatio n C RT A B p =
      (1 + Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT))⁻¹ := by
  set E := njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p)
  have hZ : partitionFunction E RT ≠ 0 := (partitionFunction_pos E RT).ne'
  have hEA : Real.exp (-E A / RT) ≠ 0 := (Real.exp_pos _).ne'
  have hexpB :
      Real.exp (-E B / RT) = Real.exp (-E A / RT) * Real.exp ((E A - E B) / RT) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [twoModePredictedRatio_def, boltzmannProb_def, boltzmannProb_def, ← add_div,
    div_div_div_cancel_right₀ hZ, hexpB, ← mul_one_add,
    div_mul_eq_div_div, div_self hEA, one_div]

/-- Nonnegativity of `twoModePredictedRatio`. -/
theorem twoModePredictedRatio_nonneg (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) :
    0 ≤ twoModePredictedRatio n C RT A B p := by
  rw [twoModePredictedRatio_eq_inv_one_add_exp]
  positivity

/-- Upper bound `twoModePredictedRatio n C RT A B p ≤ 1`. -/
theorem twoModePredictedRatio_le_one (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) :
    twoModePredictedRatio n C RT A B p ≤ 1 := by
  rw [twoModePredictedRatio_eq_inv_one_add_exp]
  have hexp : 0 ≤ Real.exp
      ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT) :=
    Real.exp_nonneg _
  exact inv_le_one_of_one_le₀ (by linarith)

private lemma twoModePredictedRatio_le_half_of_energy_diff_nonneg {n : ℕ} {C RT : ℝ} (hRT : 0 < RT)
    {A B : PairingProfile n} {p : ℝ}
    (hdiff : 0 ≤ njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) :
    twoModePredictedRatio n C RT A B p ≤ 1 / 2 := by
  rw [twoModePredictedRatio_eq_inv_one_add_exp, inv_eq_one_div]
  have hdiv : 0 ≤ (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT :=
    div_nonneg hdiff hRT.le
  have hexp : 1 ≤ Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT) :=
    Real.one_le_exp hdiv
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma twoModePredictedRatio_le_one_tenth_of_energy_diff_ge {n : ℕ} {C RT : ℝ}
    (hRT : 0 < RT) {A B : PairingProfile n} {p : ℝ}
    (hdiff : RT * Real.log 9 ≤ njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) :
    twoModePredictedRatio n C RT A B p ≤ 1 / 10 := by
  rw [twoModePredictedRatio_eq_inv_one_add_exp, inv_eq_one_div]
  have hdiv : Real.log 9 ≤ (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT := by
    rw [le_div_iff₀ hRT]
    linarith
  have hexp : 9 ≤ Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT) := by
    calc
      (9 : ℝ) = Real.exp (Real.log 9) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
          njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT) :=
        Real.exp_le_exp.mpr hdiv
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma nine_tenths_le_twoModePredictedRatio_of_energy_diff_le {n : ℕ} {C RT : ℝ}
    (hRT : 0 < RT) {A B : PairingProfile n} {p : ℝ}
    (hdiff : njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B ≤ -(RT * Real.log 9)) :
    (9 / 10 : ℝ) ≤ twoModePredictedRatio n C RT A B p := by
  rw [twoModePredictedRatio_eq_inv_one_add_exp, inv_eq_one_div]
  have hdiv : (njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT ≤ -Real.log 9 := by
    rw [div_le_iff₀ hRT]
    linarith
  have hexp : Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
      njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT) ≤ 1 / 9 := by
    calc
      Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
          njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT)
          ≤ Real.exp (-Real.log 9) := Real.exp_le_exp.mpr hdiv
      _ = (Real.exp (Real.log 9))⁻¹ := Real.exp_neg _
      _ = 1 / 9 := by rw [Real.exp_log (by norm_num), one_div]
  have hpos :
      0 < 1 + Real.exp ((njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) A -
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p) B) / RT) := by
    positivity
  rw [show (9 / 10 : ℝ) = 1 / (10 / 9 : ℝ) by norm_num]
  exact one_div_le_one_div_of_le hpos (by linarith)

/-- Deterministic Case 1 TVD lower bound (Section 4, line 245): when
`3 / 4 ≤ njCrossoverPoint C A B`, evaluating at `p₀ = min (njCrossoverPoint C A B) 1 ∈ [3 / 4, 1]`
yields `1 / 4 ≤ twoClassTVD p₀ (twoModePredictedRatio n C RT A B p₀)`. -/
theorem case1_tvd_lower_bound {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B)
    (hp_star : (3 / 4 : ℝ) ≤ njCrossoverPoint C A B) :
    let p₀ := min (njCrossoverPoint C A B) 1
    p₀ ∈ Set.Icc (3 / 4 : ℝ) 1 ∧
      (1 / 4 : ℝ) ≤ twoClassTVD p₀ (twoModePredictedRatio n C RT A B p₀) := by
  dsimp only
  set p₀ : ℝ := min (njCrossoverPoint C A B) 1
  have hp₀_ge : (3 / 4 : ℝ) ≤ p₀ := le_min hp_star (by norm_num)
  have hp₀_le1 : p₀ ≤ 1 := min_le_right _ _
  have hp₀_Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hp₀_le1⟩
  have hp₀_le_star : p₀ ≤ njCrossoverPoint C A B := min_le_left _ _
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hw_pos : 0 < 2 * C * (pairedSymmDiffCount A B : ℝ) := by positivity
  have hdiff_nonneg :
      0 ≤ njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p₀) A -
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) p₀) B := by
    rw [njCrossoverPoint_eq_pairedCount_diff hC hΔ] at hp₀_le_star
    rw [njEnergy_sub_njEnergy_of_mixed C A B hp₀_Icc]
    have hmul : (p₀ - 1 / 2) * (2 * C * (pairedSymmDiffCount A B : ℝ)) ≤
        (pairedCount B : ℝ) - (pairedCount A : ℝ) := by
      have hsub :
          p₀ - 1 / 2 ≤
            ((pairedCount B : ℝ) - (pairedCount A : ℝ)) /
              (2 * C * (pairedSymmDiffCount A B : ℝ)) := by
        linarith
      rwa [le_div_iff₀ hw_pos] at hsub
    linarith
  have hratio_le : twoModePredictedRatio n C RT A B p₀ ≤ 1 / 2 :=
    twoModePredictedRatio_le_half_of_energy_diff_nonneg hRT hdiff_nonneg
  refine ⟨⟨hp₀_ge, hp₀_le1⟩, ?_⟩
  rw [twoClassTVD_def, abs_of_nonneg (by linarith)]
  linarith

/-- Deterministic Case 2 TVD lower bound (Section 4, line 306): when the crossover window width
bound `RT log 9 / (C [#bp](A \Delta B))` is at most `3 / 10`, at least one of `p = 7 / 20` (`0.35`)
or `p = 13 / 20` (`0.65`) incurs two-class total variation distance at least `1 / 4`. -/
theorem case2_tvd_lower_bound {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    {A B : PairingProfile n} (hΔ : 0 < pairedSymmDiffCount A B)
    (hwidth : RT * Real.log 9 / (C * (pairedSymmDiffCount A B : ℝ)) ≤ 3 / 10) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ twoClassTVD p (twoModePredictedRatio n C RT A B p) := by
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hw_pos : 0 < C * (pairedSymmDiffCount A B : ℝ) := mul_pos hC hΔ_pos
  have hlog_bound : RT * Real.log 9 ≤ (3 / 10 : ℝ) * (C * (pairedSymmDiffCount A B : ℝ)) := by
    rw [div_le_iff₀ hw_pos] at hwidth
    linarith
  by_cases hd : (0 : ℝ) ≤ (pairedCount B : ℝ) - (pairedCount A : ℝ)
  · refine ⟨7 / 20, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hpI : (7 / 20 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hdiff_ge :
        RT * Real.log 9 ≤ njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) (7 / 20)) A -
          njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) (7 / 20)) B := by
      rw [njEnergy_sub_njEnergy_of_mixed C A B hpI]
      linarith
    have hratio_le : twoModePredictedRatio n C RT A B (7 / 20) ≤ 1 / 10 :=
      twoModePredictedRatio_le_one_tenth_of_energy_diff_ge hRT hdiff_ge
    rw [twoClassTVD_def, abs_of_nonneg (by linarith)]
    linarith
  · push Not at hd
    refine ⟨13 / 20, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hpI : (13 / 20 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hdiff_le :
        njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) (13 / 20)) A -
          njEnergy C (mixedAuxData (binaryAuxData A) (binaryAuxData B) (13 / 20)) B ≤
            -(RT * Real.log 9) := by
      rw [njEnergy_sub_njEnergy_of_mixed C A B hpI]
      linarith
    have hratio_ge : (9 / 10 : ℝ) ≤ twoModePredictedRatio n C RT A B (13 / 20) :=
      nine_tenths_le_twoModePredictedRatio_of_energy_diff_le hRT hdiff_le
    rw [twoClassTVD_def, abs_of_nonpos (by linarith)]
    linarith

private def singlePairStruct4 : SecondaryStructure 4 where
  pairs := {(0, 1)}
  lt_of_mem := by decide
  disjoint_endpoints := by decide
  noncrossing := by decide

private lemma singlePairStruct4_pairingProfile (i : Fin 4) :
    singlePairStruct4.pairingProfile i = decide (i.1 < 2) := by
  rw [SecondaryStructure.pairingProfile_apply, Bool.eq_iff_iff, SecondaryStructure.isPaired_iff]
  fin_cases i
  · exact iff_of_true ⟨(0, 1), by decide, Or.inl rfl⟩ (by decide)
  · exact iff_of_true ⟨(0, 1), by decide, Or.inr rfl⟩ (by decide)
  · refine iff_of_false ?_ (by decide)
    rintro ⟨p, hp, hpi⟩
    fin_cases hp
    simp at hpi
  · refine iff_of_false ?_ (by decide)
    rintro ⟨p, hp, hpi⟩
    fin_cases hp
    simp at hpi

/-- Non-vacuity witness for the positive Nussinov–Jacobson crossover point and crossover window
theorems (`njEnergy_eq_iff_eq_njCrossoverPoint`, `boltzmannProb_at_njCrossoverPoint`,
`njCrossoverPoint_mem_Icc_iff`, and `InNJCrossoverWindow`) on two distinct nonempty length-4
secondary structures. -/
theorem exists_njCrossoverWindow_witness :
    ∃ (A B : SecondaryStructure 4) (C RT p : ℝ),
      A.pairs.Nonempty ∧ B.pairs.Nonempty ∧ A ≠ B ∧ 0 < C ∧ 0 < RT ∧
      0 < pairedSymmDiffCount A.pairingProfile B.pairingProfile ∧
      p = njCrossoverPoint C A.pairingProfile B.pairingProfile ∧
      p ∈ Set.Icc (0 : ℝ) 1 ∧
      InNJCrossoverWindow 4 C RT A.pairingProfile B.pairingProfile p := by
  have hAB : singlePairStruct4 ≠ tandemPairsStruct4 := by
    intro h
    have hmem : ((2 : Fin 4), (3 : Fin 4)) ∈ tandemPairsStruct4.pairs := by decide
    rw [← h] at hmem
    revert hmem
    decide
  have hdiffAB :
      pairedDiffCount singlePairStruct4.pairingProfile tandemPairsStruct4.pairingProfile = 0 := by
    rw [pairedDiffCount_def]
    simp_rw [singlePairStruct4_pairingProfile, tandemPairsStruct4_pairingProfile]
    simp
  have hdiffBA :
      pairedDiffCount tandemPairsStruct4.pairingProfile singlePairStruct4.pairingProfile = 2 := by
    rw [pairedDiffCount_def]
    simp_rw [singlePairStruct4_pairingProfile, tandemPairsStruct4_pairingProfile]
    decide
  have hsymm :
      pairedSymmDiffCount singlePairStruct4.pairingProfile tandemPairsStruct4.pairingProfile =
        2 := by
    rw [pairedSymmDiffCount_def, hdiffAB, hdiffBA]
  have hpstar :
      njCrossoverPoint 2 singlePairStruct4.pairingProfile tandemPairsStruct4.pairingProfile =
        3 / 4 := by
    rw [njCrossoverPoint_def, hdiffAB, Nat.cast_zero, zero_div, sub_zero]
    norm_num
  let M : Fin 4 → ℝ :=
    mixedAuxData (binaryAuxData singlePairStruct4.pairingProfile)
      (binaryAuxData tandemPairsStruct4.pairingProfile) (3 / 4)
  have hM0 : M 0 = 0 := by
    simp only [M, mixedAuxData_apply, binaryAuxData_apply, singlePairStruct4_pairingProfile,
      tandemPairsStruct4_pairingProfile]
    norm_num
  have hM1 : M 1 = 0 := by
    simp only [M, mixedAuxData_apply, binaryAuxData_apply, singlePairStruct4_pairingProfile,
      tandemPairsStruct4_pairingProfile]
    norm_num
  have hM2 : M 2 = 3 / 4 := by
    simp only [M, mixedAuxData_apply, binaryAuxData_apply, singlePairStruct4_pairingProfile,
      tandemPairsStruct4_pairingProfile]
    norm_num
  have hM3 : M 3 = 3 / 4 := by
    simp only [M, mixedAuxData_apply, binaryAuxData_apply, singlePairStruct4_pairingProfile,
      tandemPairsStruct4_pairingProfile]
    norm_num
  have henergy_eq : ∀ x : PairingProfile 4,
      njEnergy 2 M x =
        (if x 0 then (-1 : ℝ) else 2) + (if x 1 then (-1 : ℝ) else 2) + 1 := by
    intro x
    have hcard : (pairedCount x : ℝ) = ∑ i : Fin 4, if x i = true then (1 : ℝ) else 0 := by
      rw [pairedCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    rw [njEnergy_def, hcard, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [binaryAuxData_apply, hM0, hM1, hM2, hM3]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num
  let S_good : Finset (PairingProfile 4) :=
    Finset.univ.filter fun x : PairingProfile 4 ↦ x 0 = true ∧ x 1 = true
  have hS_good_card : S_good.card = 4 := by decide
  have hS_bad_card : (Finset.univ \ S_good).card = 12 := by decide
  have hZ_le : partitionFunction (njEnergy 2 M) 1 ≤ 10 * Real.exp 1 := by
    rw [partitionFunction_def, ← Finset.sum_sdiff (Finset.subset_univ S_good)]
    have hsum_good : (∑ x ∈ S_good, Real.exp (-njEnergy 2 M x / 1)) = 4 * Real.exp 1 := by
      have hterm : ∀ x ∈ S_good, Real.exp (-njEnergy 2 M x / 1) = Real.exp 1 := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1⟩
        rw [henergy_eq x, hx0, hx1]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS_good_card, nsmul_eq_mul]
      norm_num
    have hsum_bad : (∑ x ∈ Finset.univ \ S_good, Real.exp (-njEnergy 2 M x / 1)) ≤ 12 := by
      have hterm : ∀ x ∈ Finset.univ \ S_good, Real.exp (-njEnergy 2 M x / 1) ≤ (1 : ℝ) := by
        intro x hx
        have hnot : ¬ (x 0 = true ∧ x 1 = true) := fun h' ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h'⟩)
        have he2 : (2 : ℝ) ≤ njEnergy 2 M x := by
          rw [henergy_eq x]
          cases hx0 : x 0 <;> cases hx1 : x 1
          · norm_num
          · norm_num
          · norm_num
          · exact False.elim (hnot ⟨hx0, hx1⟩)
        rw [Real.exp_le_one_iff, div_one, neg_nonpos]
        linarith
      calc
        (∑ x ∈ Finset.univ \ S_good, Real.exp (-njEnergy 2 M x / 1))
            ≤ ∑ _x ∈ Finset.univ \ S_good, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = 12 := by rw [Finset.sum_const, hS_bad_card, nsmul_eq_mul]; norm_num
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hZ_pos : 0 < partitionFunction (njEnergy 2 M) 1 :=
    partitionFunction_pos (njEnergy 2 M) 1
  have hEA : Real.exp (-njEnergy 2 M singlePairStruct4.pairingProfile / 1) = Real.exp 1 := by
    rw [henergy_eq, singlePairStruct4_pairingProfile 0, singlePairStruct4_pairingProfile 1]
    norm_num
  have hEB : Real.exp (-njEnergy 2 M tandemPairsStruct4.pairingProfile / 1) = Real.exp 1 := by
    rw [henergy_eq, tandemPairsStruct4_pairingProfile 0, tandemPairsStruct4_pairingProfile 1]
    norm_num
  have hprobA :
      (1 / 10 : ℝ) ≤ boltzmannProb (njEnergy 2 M) 1 singlePairStruct4.pairingProfile := by
    rw [boltzmannProb_def, hEA, show (1 / 10 : ℝ) = Real.exp 1 / (10 * Real.exp 1) by
      field_simp [(Real.exp_pos 1).ne']]
    exact div_le_div_of_nonneg_left (Real.exp_pos 1).le hZ_pos hZ_le
  have hprobB :
      (1 / 10 : ℝ) ≤ boltzmannProb (njEnergy 2 M) 1 tandemPairsStruct4.pairingProfile := by
    rw [boltzmannProb_def, hEB, show (1 / 10 : ℝ) = Real.exp 1 / (10 * Real.exp 1) by
      field_simp [(Real.exp_pos 1).ne']]
    exact div_le_div_of_nonneg_left (Real.exp_pos 1).le hZ_pos hZ_le
  refine ⟨singlePairStruct4, tandemPairsStruct4, 2, 1, 3 / 4, by decide, by decide, hAB,
    by norm_num, by norm_num, by omega, hpstar.symm, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [inNJCrossoverWindow_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, hprobA, hprobB⟩

end Papers.arxiv_1801_03055

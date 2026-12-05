module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_12808.Defs
public import Papers.arxiv_1810_12808.SparseCode
public import Papers.arxiv_1810_12808.SwapTest

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Hamming Distance and `ℓ₁` Vector Quantum Sketching Protocols (Protocol 1, Theorems 1 & 4)

Formalization of Section 2 (Protocol 1 `\label{prot:cube}`, Theorem 1 `\label{thm:main}`) and
Section 4 (Theorem 4 `\label{thm:l1vectors}`, plus probability-distribution total-variation
distance and `[-M, M]^n` rescaling corollaries) of João F. Doriguello and Ashley Montanaro,
*Quantum sketching protocols for Hamming distance and beyond* (`arXiv:1810.12808`).

## Main definitions

- `gridSteps`, `gridVal`, `decodeGrid`: geometric threshold grid `0, 1, 1 + ε, (1 + ε)², ...`
  and referee minimum-threshold decoder shared by Protocols 1 and 2.
- `ThresholdPred`: the promise decision predicate (`d(x, y) ≤ t` vs `d(x, y) ≥ (1 + ε) t`).
- `unaryEncode`, `unaryEncodeVec`: Linial–London–Rabinovich unary isometric embedding from
  `k`-bit signed binary fractions in `[-1, 1]^n` into `{0, 1}^{n * 2^k}`.

## Main results

- `decodeGrid_relApprox`, `gridProtocol_solves`: deterministic accuracy and probabilistic
  union-bound soundness for geometric-grid SMP protocols.
- `hammingThreshold_smp`: threshold subroutine (`Protocol 1`, part 1) using `Lemma 1` and
  repaired `Lemma 2`.
- `thm_main` (Theorem 1): quantum SMP protocol for `HAM_ε` communicating
  `O((log n)² (log log n) / ε⁵)` qubits for `ε = Ω(1 / log n)`.
- `l1VecDist_eq_hammingDist_div`: exact unary reduction `‖x - y‖₁ = d(s(x), s(y)) / 2^{k - 1}`.
- `thm_l1vectors` (Theorem 4): quantum SMP protocol for `ℓ₁` distance
  of `k`-bit vectors (`k = O(log n)`) communicating `O((log n)² (log log n) / ε⁵)` qubits.
-/

public section

namespace Papers.arxiv_1810_12808

open Cslib.Quantum Cslib.Probability.PMF Finset

/-! ### Geometric threshold grid (shared by Protocols 1 and 2) -/

/-- Number of geometric powers `1, 1 + ε, ..., (1 + ε)^L` needed to reach at least `M`. -/
noncomputable def gridSteps (M : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (M : ℝ) / Real.log (1 + ε))

/-- The `j`-th threshold value in the sequence `0, 1, 1 + ε, (1 + ε)², ..., (1 + ε)^L`. -/
def gridVal (ε : ℝ) {L : ℕ} (j : Fin (L + 2)) : ℝ :=
  if j.val = 0 then 0 else (1 + ε) ^ (j.val - 1)

/-- `gridVal ε j = 0` when `j.val = 0`. -/
theorem gridVal_zero (ε : ℝ) {L : ℕ} {j : Fin (L + 2)} (hj : j.val = 0) :
    gridVal ε j = 0 := by
  unfold gridVal; simp [hj]

/-- `gridVal ε j = (1 + ε) ^ (j.val - 1)` when `j.val ≠ 0`. -/
theorem gridVal_of_ne_zero (ε : ℝ) {L : ℕ} {j : Fin (L + 2)} (hj : j.val ≠ 0) :
    gridVal ε j = (1 + ε) ^ (j.val - 1) := by
  unfold gridVal; simp [hj]

/-- The last threshold `(1 + ε)^L` is at least `M` whenever `1 ≤ M` and `0 < ε`. -/
theorem gridVal_last_ge {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    (M : ℝ) ≤ gridVal ε (L := gridSteps M ε) ⟨gridSteps M ε + 1, by omega⟩ := by
  simp only [gridVal, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hL : Real.log (M : ℝ) / Real.log (1 + ε) ≤ (gridSteps M ε : ℝ) := Nat.le_ceil _
  have hmul : Real.log (M : ℝ) ≤ (gridSteps M ε : ℝ) * Real.log (1 + ε) :=
    (div_le_iff₀ hlog_pos).mp hL
  calc (M : ℝ) = Real.exp (Real.log (M : ℝ)) := (Real.exp_log hM_pos).symm
    _ ≤ Real.exp ((gridSteps M ε : ℝ) * Real.log (1 + ε)) := Real.exp_le_exp.mpr hmul
    _ = Real.exp (Real.log ((1 + ε) ^ gridSteps M ε)) := by rw [Real.log_pow]
    _ = (1 + ε) ^ gridSteps M ε := Real.exp_log (by positivity)

/-- Lower bound `ε / 2 ≤ log (1 + ε)` for `0 ≤ ε ≤ 1`. -/
theorem half_mul_le_log_one_add {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have h1 : ε / (1 + ε) ≤ Real.log (1 + ε) := by
    have : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    linarith
  have h2 : ε / 2 ≤ ε / (1 + ε) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

/-- Upper bound `gridSteps M ε + 2 ≤ 2 * log M / ε + 3` for `1 ≤ M` and `0 < ε ≤ 1`. -/
theorem gridSteps_add_two_le {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((gridSteps M ε + 2 : ℕ) : ℝ) ≤ 2 * Real.log (M : ℝ) / ε + 3 := by
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hlog_ge : ε / 2 ≤ Real.log (1 + ε) := half_mul_le_log_one_add hε0.le hε1
  have hdiv : Real.log (M : ℝ) / Real.log (1 + ε) ≤ 2 * Real.log (M : ℝ) / ε := by
    have h1 : Real.log (M : ℝ) / Real.log (1 + ε) ≤ Real.log (M : ℝ) / (ε / 2) :=
      div_le_div_of_nonneg_left hlogM (by positivity) hlog_ge
    have h2 : Real.log (M : ℝ) / (ε / 2) = 2 * Real.log (M : ℝ) / ε := by ring
    linarith
  have hceil : (gridSteps M ε : ℝ) < Real.log (M : ℝ) / Real.log (1 + ε) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogM (by linarith))
  push_cast
  linarith

/-- Referee decoder for Protocols 1 and 2: outputs the minimal `gridVal ε j` such that `ans j`
is `true`, defaulting to `M` if all subroutines returned `false`. -/
def decodeGrid (M : ℕ) (ε : ℝ) {L : ℕ} (ans : Fin (L + 2) → Bool) : ℝ :=
  let s := Finset.univ.filter fun j : Fin (L + 2) ↦ ans j = true
  if h : s.Nonempty then gridVal ε (s.min' h) else (M : ℝ)

/-- Promise threshold decision predicate at index `j` of the geometric grid. -/
def ThresholdPred {X Y : Type*} (d : X → Y → ℝ) (ε : ℝ) {L : ℕ}
    (j : Fin (L + 2)) (x : X) (y : Y) (b : Bool) : Prop :=
  if j.val = 0 then
    b = decide (d x y = 0)
  else
    (d x y ≤ gridVal ε j → b = true) ∧
    ((1 + ε) * gridVal ε j ≤ d x y → b = false)

/-- Characterization of `ThresholdPred` at `j.val = 0`. -/
theorem thresholdPred_zero {X Y : Type*} {d : X → Y → ℝ} {ε : ℝ} {L : ℕ}
    {j : Fin (L + 2)} (hj : j.val = 0) {x : X} {y : Y} {b : Bool} :
    ThresholdPred d ε j x y b ↔ b = decide (d x y = 0) := by
  unfold ThresholdPred; simp [hj]

/-- Characterization of `ThresholdPred` at `j.val ≠ 0`. -/
theorem thresholdPred_of_ne_zero {X Y : Type*} {d : X → Y → ℝ} {ε : ℝ} {L : ℕ}
    {j : Fin (L + 2)} (hj : j.val ≠ 0) {x : X} {y : Y} {b : Bool} :
    ThresholdPred d ε j x y b ↔
      (d x y ≤ gridVal ε j → b = true) ∧ ((1 + ε) * gridVal ε j ≤ d x y → b = false) := by
  unfold ThresholdPred; simp [hj]

/-- **Deterministic accuracy of the geometric-grid decoder (`main.tex:264-266`)**:
if every subroutine on the grid `0, 1, 1 + ε, ..., (1 + ε)^L` succeeds, then `decodeGrid`
outputs an estimate in `[(1 - ε) * D, (1 + ε) * D]`. -/
theorem decodeGrid_relApprox {M : ℕ} (hM : 1 ≤ M) {ε D : ℝ} (hε0 : 0 < ε)
    (hD : D = 0 ∨ (1 ≤ D ∧ D ≤ (M : ℝ)))
    {ans : Fin (gridSteps M ε + 2) → Bool}
    (h0 : ans 0 = decide (D = 0))
    (hstep : ∀ j : Fin (gridSteps M ε + 2), j.val ≠ 0 →
      (D ≤ gridVal ε j → ans j = true) ∧
      ((1 + ε) * gridVal ε j ≤ D → ans j = false)) :
    (1 - ε) * D ≤ decodeGrid M ε ans ∧ decodeGrid M ε ans ≤ (1 + ε) * D := by
  let L := gridSteps M ε
  let s := Finset.univ.filter fun j : Fin (L + 2) ↦ ans j = true
  rcases hD with rfl | ⟨hD1, hDM⟩
  · have hmem0 : (0 : Fin (L + 2)) ∈ s := by
      simp [s, h0]
    have hne : s.Nonempty := ⟨0, hmem0⟩
    have hmin : s.min' hne = 0 := by
      apply le_antisymm
      · exact Finset.min'_le s 0 hmem0
      · exact Fin.zero_le _
    have hdec : decodeGrid M ε ans = gridVal ε (s.min' hne) := by
      change (if h : s.Nonempty then gridVal ε (s.min' h) else (M : ℝ)) = _
      simp [hne]
    rw [hdec, hmin]
    simp [gridVal]
  · have hDne : D ≠ 0 := by linarith
    have hans0 : ans 0 = false := by simp [h0, hDne]
    have hlast_le : D ≤ gridVal ε (L := L) ⟨L + 1, by omega⟩ :=
      hDM.trans (gridVal_last_ge hM hε0)
    have hlast_true : ans ⟨L + 1, by omega⟩ = true :=
      (hstep ⟨L + 1, by omega⟩ (by simp)).1 hlast_le
    have hne : s.Nonempty := ⟨⟨L + 1, by omega⟩, by simp [s, hlast_true]⟩
    set jStar : Fin (L + 2) := s.min' hne
    have hjStar_true : ans jStar = true := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
    have hjStar_ne0 : jStar.val ≠ 0 := by
      intro hz
      have heq : jStar = 0 := Fin.ext hz
      rw [heq] at hjStar_true
      rw [hans0] at hjStar_true
      exact Bool.noConfusion hjStar_true
    have hdec : decodeGrid M ε ans = gridVal ε jStar := by
      change (if h : s.Nonempty then gridVal ε (s.min' h) else (M : ℝ)) = _
      simp [hne, jStar]
    rw [hdec]
    constructor
    · -- Lower bound: `(1 - ε) * D ≤ gridVal ε jStar`.
      have hlt : D < (1 + ε) * gridVal ε jStar := by
        by_contra hge
        push Not at hge
        have hfalse := (hstep jStar hjStar_ne0).2 hge
        rw [hjStar_true] at hfalse
        exact Bool.noConfusion hfalse
      have h1 : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith [sq_nonneg ε]
      have hgv_nonneg : 0 ≤ gridVal ε jStar := by
        simp only [gridVal, hjStar_ne0, ite_false]
        positivity
      nlinarith
    · -- Upper bound: `gridVal ε jStar ≤ (1 + ε) * D`.
      by_cases hj1 : jStar.val = 1
      · simp only [gridVal, hj1, one_ne_zero, ite_false, Nat.sub_self, pow_zero]
        nlinarith
      · have hj_ge2 : 2 ≤ jStar.val := by omega
        let jPrev : Fin (L + 2) := ⟨jStar.val - 1, by omega⟩
        have hjPrev_lt : jPrev < jStar := by
          change jStar.val - 1 < jStar.val; omega
        have hjPrev_not_mem : jPrev ∉ s := fun hm ↦
          not_le_of_gt hjPrev_lt (Finset.min'_le s jPrev hm)
        have hjPrev_false : ans jPrev = false := by
          have : ans jPrev ≠ true := fun ht ↦ hjPrev_not_mem (by simp [s, ht])
          cases h : ans jPrev <;> simp_all
        have hjPrev_ne0 : jPrev.val ≠ 0 := by dsimp only [jPrev]; omega
        have hgt : gridVal ε jPrev < D := by
          by_contra hle
          push Not at hle
          have htrue := (hstep jPrev hjPrev_ne0).1 hle
          rw [hjPrev_false] at htrue
          exact Bool.noConfusion htrue
        have hratio : gridVal ε jStar = (1 + ε) * gridVal ε jPrev := by
          simp only [gridVal, hjStar_ne0, hjPrev_ne0, ite_false, jPrev]
          have hexp : jStar.val - 1 = (jStar.val - 1 - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ']
        rw [hratio]
        nlinarith

/-- Finite union bound for `PMF.toOuterMeasure`. -/
private theorem pmf_toOuterMeasure_biUnion_le {α β : Type*}
    (μ : PMF β) (s : Finset α) (f : α → Set β) :
    μ.toOuterMeasure (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.toOuterMeasure (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by ext y; simp
    rw [hset]
    exact (MeasureTheory.measure_union_le (f a) _).trans (add_le_add_right ih _)

/-- **Soundness of a geometric-grid quantum SMP protocol**: combining `L + 2` threshold SMP
protocols via `QuantumSMPProtocol.finPi` and `decodeGrid` solves `RelApprox d ε` with failure
probability at most `(L + 2) * δ_each`. -/
theorem gridProtocol_solves {X Y : Type*} {d : X → Y → ℝ} {M : ℕ} (hM : 1 ≤ M)
    {ε δ_each : ℝ} (hε0 : 0 < ε)
    (hd_range : ∀ x y, d x y = 0 ∨ (1 ≤ d x y ∧ d x y ≤ (M : ℝ)))
    (Ps : Fin (gridSteps M ε + 2) → QuantumSMPProtocol X Y Bool)
    (hPs : ∀ j, (Ps j).Solves (ThresholdPred d ε j) δ_each) :
    ((QuantumSMPProtocol.finPi Ps).map (decodeGrid M ε)).Solves (RelApprox d ε)
      (((gridSteps M ε + 2 : ℕ) : ℝ) * δ_each) := by
  rw [QuantumSMPProtocol.solves_iff]
  intro x y
  rw [QuantumSMPProtocol.failProb_eq, QuantumSMPProtocol.outputDist_map,
    QuantumSMPProtocol.outputDist_finPi]
  let L := gridSteps M ε
  let μ : PMF (Fin (L + 2) → Bool) := Cslib.Probability.PMF.pi (fun j ↦ (Ps j).outputDist x y)
  have hmap : ((μ.map (decodeGrid M ε)).toOuterMeasure {z | ¬ RelApprox d ε x y z}).toReal =
      (μ.toOuterMeasure {ans | ¬ RelApprox d ε x y (decodeGrid M ε ans)}).toReal := by
    congr 1
    exact PMF.toOuterMeasure_map_apply _ _ _
  rw [hmap]
  have hsub : {ans : Fin (L + 2) → Bool | ¬ RelApprox d ε x y (decodeGrid M ε ans)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin (L + 2))),
        {ans | ¬ ThresholdPred d ε j x y (ans j)} := by
    intro ans hans
    simp only [Set.mem_ofPred_eq] at hans
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    have h0 : ans 0 = decide (d x y = 0) := by
      simpa [ThresholdPred] using hnot 0
    have hstep : ∀ j : Fin (L + 2), j.val ≠ 0 →
        (d x y ≤ gridVal ε j → ans j = true) ∧
        ((1 + ε) * gridVal ε j ≤ d x y → ans j = false) := by
      intro j hj
      simpa [ThresholdPred, hj] using hnot j
    exact hans (relApprox_iff.mpr (decodeGrid_relApprox hM hε0 (hd_range x y) h0 hstep))
  have hunion : μ.toOuterMeasure {ans | ¬ RelApprox d ε x y (decodeGrid M ε ans)} ≤
      ∑ j : Fin (L + 2), μ.toOuterMeasure {ans | ¬ ThresholdPred d ε j x y (ans j)} :=
    (μ.toOuterMeasure.mono hsub).trans (pmf_toOuterMeasure_biUnion_le μ Finset.univ _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun j _ ↦ toOuterMeasure_ne_top μ _) hunion
  rw [ENNReal.toReal_sum (fun j _ ↦ toOuterMeasure_ne_top μ _)] at hreal
  refine hreal.trans ?_
  have hterm : ∀ j : Fin (L + 2),
      (μ.toOuterMeasure {ans | ¬ ThresholdPred d ε j x y (ans j)}).toReal ≤ δ_each := by
    intro j
    have hmarg : μ.toOuterMeasure {ans | ¬ ThresholdPred d ε j x y (ans j)} =
        ((Ps j).outputDist x y).toOuterMeasure {b | ¬ ThresholdPred d ε j x y b} := by
      have h1 := PMF.toOuterMeasure_map_apply (f := fun ans : Fin (L + 2) → Bool ↦ ans j) μ
        {b | ¬ ThresholdPred d ε j x y b}
      rw [pi_map_eval] at h1
      exact h1.symm
    rw [hmarg, ← QuantumSMPProtocol.failProb_eq]
    exact (QuantumSMPProtocol.solves_iff _ _ _).mp (hPs j) x y
  calc ∑ j : Fin (L + 2), (μ.toOuterMeasure {ans | ¬ ThresholdPred d ε j x y (ans j)}).toReal
      ≤ ∑ _j : Fin (L + 2), δ_each := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((L + 2 : ℕ) : ℝ) * δ_each := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Protocol 1 threshold subroutine and Theorem 1 -/

/-- **Protocol 1 threshold subroutine (`main.tex:253-255`)**: given `n : ℕ`, threshold `d ≥ 1`,
accuracy `0 < ε ≤ 1`, and failure probability `δ > 0`, fixes a sparse matrix `A` from Lemma 2
and runs Yao's swap-test estimator (Lemma 1) on `|h_{Ax}⟩` and `|h_{Ay}⟩` to distinguish
`d(x, y) ≤ d` from `d(x, y) ≥ (1 + ε) * d` with failure probability at most `δ`. -/
theorem hammingThreshold_smp (n : ℕ) {d ε δ : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) :
    let N : ℕ := Nat.ceil ((((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2))
    let k : ℕ := max 1 (Nat.ceil (32 * Real.log (2 / δ) / (ε / 64) ^ 4))
    let q : ℕ := Nat.clog 2 (2 * N)
    ∃ P : QuantumSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      P.totalQubits = 2 * k * q ∧
      P.Solves (fun x y b ↦
        ((hammingDist x y : ℝ) ≤ d → b = true) ∧
        ((1 + ε) * d ≤ (hammingDist x y : ℝ) → b = false)) δ := by
  intro N k q
  obtain ⟨hN_pos, A, hA⟩ := exists_sparseF2Matrix n hd hε0
  obtain ⟨P_yao, hqA, hqB, hP_yao⟩ :=
    lemma1_yao_hamming_estimation hN_pos (ε := ε / 64) (by linarith) hδ
  let mid : ℝ := (N : ℝ) * (sparseDelta1 d + sparseDelta2 d ε) / 2
  let P : QuantumSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
    (P_yao.comap (f2MulVec A) (f2MulVec A)).map (fun dHat ↦ decide (dHat ≤ mid))
  refine ⟨P, ?_, ?_⟩
  · simp only [P, QuantumSMPProtocol.totalQubits_map, QuantumSMPProtocol.totalQubits_comap]
    rw [QuantumSMPProtocol.totalQubits_eq, hqA, hqB]
    ring
  · rw [QuantumSMPProtocol.solves_iff]
    intro x y
    rw [QuantumSMPProtocol.failProb_eq]
    simp only [P, QuantumSMPProtocol.outputDist_map, QuantumSMPProtocol.outputDist_comap]
    have hmap : (((P_yao.outputDist (f2MulVec A x) (f2MulVec A y)).map
        (fun dHat ↦ decide (dHat ≤ mid))).toOuterMeasure
        {b | ¬ (((hammingDist x y : ℝ) ≤ d → b = true) ∧
          ((1 + ε) * d ≤ (hammingDist x y : ℝ) → b = false))}).toReal =
        ((P_yao.outputDist (f2MulVec A x) (f2MulVec A y)).toOuterMeasure
          {dHat | ¬ (((hammingDist x y : ℝ) ≤ d → decide (dHat ≤ mid) = true) ∧
            ((1 + ε) * d ≤ (hammingDist x y : ℝ) → decide (dHat ≤ mid) = false))}).toReal := by
      congr 1
      exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    have hgap : ε / 16 ≤ sparseDelta2 d ε - sparseDelta1 d :=
      sparseDelta_gap_lower hd hε0 hε1
    have hsub : {dHat : ℝ | ¬ (((hammingDist x y : ℝ) ≤ d → decide (dHat ≤ mid) = true) ∧
          ((1 + ε) * d ≤ (hammingDist x y : ℝ) → decide (dHat ≤ mid) = false))} ⊆
        {dHat : ℝ | ¬ (|dHat - (hammingDist (f2MulVec A x) (f2MulVec A y) : ℝ)| <
          (N : ℝ) * (ε / 64))} := by
      intro dHat hdHat
      simp only [Set.mem_ofPred_eq] at hdHat ⊢
      intro hgood
      apply hdHat
      have hdist_eq : hammingDist (f2MulVec A x) (f2MulVec A y) =
          hammingWeight (f2MulVec A (bitXor x y)) := hammingDist_f2MulVec A x y
      have hwt_eq : hammingWeight (bitXor x y) = hammingDist x y := hammingWeight_bitXor x y
      have hAz := hA (bitXor x y)
      rw [hwt_eq] at hAz
      rw [hdist_eq] at hgood
      have habs := abs_lt.mp hgood
      have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      refine ⟨fun hlow ↦ ?_, fun hhigh ↦ ?_⟩
      · have h1 := hAz.1 hlow
        have hle : dHat ≤ mid := by
          have : (N : ℝ) * (sparseDelta1 d + ε / 64) + (N : ℝ) * (ε / 64) ≤ mid := by
            dsimp only [mid]; nlinarith
          linarith
        simp [hle]
      · have h2 := hAz.2 hhigh
        have hgt : mid < dHat := by
          have : mid ≤ (N : ℝ) * (sparseDelta2 d ε - ε / 64) - (N : ℝ) * (ε / 64) := by
            dsimp only [mid]; nlinarith
          linarith
        simp [not_le.mpr hgt]
    have hle := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((P_yao.outputDist (f2MulVec A x) (f2MulVec A y)).toOuterMeasure.mono hsub)
    have hyao := (QuantumSMPProtocol.solves_iff _ _ _).mp hP_yao (f2MulVec A x) (f2MulVec A y)
    rw [QuantumSMPProtocol.failProb_eq] at hyao
    exact hle.trans hyao

/-- Elementary bound `Nat.clog 2 m ≤ log m / log 2 + 2` for `m ≥ 1`. -/
theorem nat_clog_two_le {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 2 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra h
      push Not at h
      have hle : Nat.clog 2 m ≤ Nat.clog 2 m - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h
      omega
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow] at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.log (m : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2).mpr hlog
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 m), Nat.cast_one]
    linarith

/-- Elementary inequality `Real.log x ≤ x` for all `x > 0`. -/
theorem log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

/-- Lower bound `1 < Real.log 3`. -/
theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h

/-- Positivity of `Real.log (Real.log 3)`. -/
private theorem zero_lt_log_log_three : (0 : ℝ) < Real.log (Real.log 3) :=
  Real.log_pos one_lt_log_three

/-- **Theorem 1 (`\label{thm:main}`, `main.tex:86-89`, Protocol 1 `main.tex:251-286`)**:
For any lower-bound constant `c₀ > 0` (capturing `ε = Ω(1 / log n)`) and any target failure
probability `γ ∈ (0, 1)`, there exists a constant `C > 0` such that for all `n ≥ 3` and all
`ε ∈ (0, 1]` with `c₀ / log n ≤ ε`, there exists a quantum SMP protocol with private randomness
that computes the Hamming distance between `n`-bit strings up to relative error `ε` with failure
probability at most `γ` and total communication cost at most
`C * (log n)² * (log log n) / ε⁵` qubits. -/
theorem thm_main {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ0 : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → c₀ / Real.log (n : ℝ) ≤ ε →
        ∃ P : QuantumSMPProtocol (Fin n → Bool) (Fin n → Bool) ℝ,
          P.Solves (HamApprox n ε) γ ∧
          (P.totalQubits : ℝ) ≤
            C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) / ε ^ 5 := by
  set α : ℝ := Real.log (Real.log 3)
  have hα : 0 < α := zero_lt_log_log_three
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Explicit asymptotic constants independent of `n` and `ε`.
  set B₁ : ℝ := max 1 (Real.log (10 / (γ * c₀))) / α + 2
  set K₁ : ℝ := 1 / α + 32 * 64 ^ 4 * B₁ + 1 / α
  set Q₁ : ℝ := (Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) + 3) /
      Real.log 2 + 3
  set Q₀ : ℝ := (Real.log (24 * 256 * (Real.log 2 + 1) + 1) + 1) / Real.log 2 + 3
  set Qmax : ℝ := max Q₁ Q₀
  set C : ℝ := 10 * K₁ * Qmax
  have hB₁_pos : 0 < B₁ := by positivity
  have hK₁_pos : 0 < K₁ := by positivity
  have hQ₁_pos : 0 < Q₁ := by
    have : 0 ≤ Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) :=
      Real.log_nonneg (by
        have : 0 ≤ (2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 := by positivity
        linarith)
    positivity
  have hQmax_pos : 0 < Qmax := lt_of_lt_of_le hQ₁_pos (le_max_left _ _)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn ε hε0 hε1 hε_lb ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglogn_ge : α ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith [one_lt_log_three])
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := hα.trans_le hloglogn_ge
  let L : ℕ := gridSteps n ε
  have hL2_le : ((L + 2 : ℕ) : ℝ) ≤ 5 * Real.log (n : ℝ) / ε := by
    have h1 := gridSteps_add_two_le hn1 hε0 hε1
    have h3 : (3 : ℝ) ≤ 3 * Real.log (n : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    have h5 : 2 * Real.log (n : ℝ) / ε + 3 * Real.log (n : ℝ) / ε =
        5 * Real.log (n : ℝ) / ε := by ring
    dsimp only [L]
    linarith
  have hL2_pos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := by positivity
  let δ_each : ℝ := γ / ((L + 2 : ℕ) : ℝ)
  have hδ_pos : 0 < δ_each := div_pos hγ0 hL2_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  -- Build component protocols `Ps j` for each `j : Fin (L + 2)`.
  have hcomp : ∀ j : Fin (L + 2),
      ∃ Pj : QuantumSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool,
        Pj.Solves (ThresholdPred (fun x y ↦ (hammingDist x y : ℝ)) ε j) δ_each ∧
        (Pj.totalQubits : ℝ) ≤ 2 * K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 *
          (Qmax * Real.log (n : ℝ)) := by
    intro j
    -- Bound `Real.log (2 / δ_each) ≤ B₁ * Real.log (Real.log n)`.
    have hlog_inv_δ : Real.log (2 / δ_each) ≤ B₁ * Real.log (Real.log (n : ℝ)) := by
      have h2d : 2 / δ_each ≤ (10 / (γ * c₀)) * (Real.log (n : ℝ)) ^ 2 := by
        have h1 : 2 / δ_each = 2 * ((L + 2 : ℕ) : ℝ) / γ := by dsimp only [δ_each]; field_simp
        rw [h1]
        have h2 : 2 * ((L + 2 : ℕ) : ℝ) / γ ≤ 2 * (5 * Real.log (n : ℝ) / ε) / γ := by gcongr
        have hε_inv : 1 / ε ≤ Real.log (n : ℝ) / c₀ := by
          rw [div_le_div_iff₀ hε0 hc₀, one_mul]
          have := (div_le_iff₀ hlogn_pos).mp hε_lb
          linarith
        have h3 : 2 * (5 * Real.log (n : ℝ) / ε) / γ =
            (10 / γ) * Real.log (n : ℝ) * (1 / ε) := by ring
        rw [h3] at h2
        have h4 : (10 / γ) * Real.log (n : ℝ) * (1 / ε) ≤
            (10 / γ) * Real.log (n : ℝ) * (Real.log (n : ℝ) / c₀) := by gcongr
        have h5 : (10 / γ) * Real.log (n : ℝ) * (Real.log (n : ℝ) / c₀) =
            (10 / (γ * c₀)) * (Real.log (n : ℝ)) ^ 2 := by ring
        linarith
      calc Real.log (2 / δ_each)
          ≤ Real.log ((10 / (γ * c₀)) * (Real.log (n : ℝ)) ^ 2) :=
            Real.log_le_log (by positivity) h2d
        _ = Real.log (10 / (γ * c₀)) + 2 * Real.log (Real.log (n : ℝ)) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            ring
        _ ≤ max 1 (Real.log (10 / (γ * c₀))) / α * Real.log (Real.log (n : ℝ)) +
              2 * Real.log (Real.log (n : ℝ)) := by
            have hle1 : Real.log (10 / (γ * c₀)) ≤ max 1 (Real.log (10 / (γ * c₀))) :=
              le_max_right _ _
            have hle2 : max 1 (Real.log (10 / (γ * c₀))) ≤
                max 1 (Real.log (10 / (γ * c₀))) / α * Real.log (Real.log (n : ℝ)) := by
              have hdiv : 1 ≤ Real.log (Real.log (n : ℝ)) / α :=
                (one_le_div hα).mpr hloglogn_ge
              have hmax_nn : 0 ≤ max 1 (Real.log (10 / (γ * c₀))) := by positivity
              have := mul_le_mul_of_nonneg_left hdiv hmax_nn
              have hr : max 1 (Real.log (10 / (γ * c₀))) * (Real.log (Real.log (n : ℝ)) / α) =
                  max 1 (Real.log (10 / (γ * c₀))) / α * Real.log (Real.log (n : ℝ)) := by ring
              linarith
            linarith
        _ = B₁ * Real.log (Real.log (n : ℝ)) := by dsimp only [B₁]; ring
    by_cases hj0 : j.val = 0
    · -- `d = 0`: quantum equality fingerprinting on `Fin n → Bool`.
      obtain ⟨P₀, hqA₀, hqB₀, hP₀⟩ :=
        exists_equality_fingerprint_smp (V := Fin n → Bool) hδ_pos
      refine ⟨P₀, ?_, ?_⟩
      · have hpred : ThresholdPred (fun x y : Fin n → Bool ↦ (hammingDist x y : ℝ)) ε j =
            (fun u v b ↦ b = decide (u = v)) := by
          funext u v b
          simp only [ThresholdPred, hj0, ite_true, Nat.cast_eq_zero, hammingDist_eq_zero]
        rw [hpred]
        exact hP₀
      · set m₀ : ℕ := max 1 (Nat.ceil (24 * 256 * Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1)))
        set q₀ : ℕ := Nat.clog 2 m₀
        set k₀ : ℕ := max 1 (Nat.ceil (32 * 256 * Real.log (2 / δ_each)))
        have htot : (P₀.totalQubits : ℝ) = 2 * (k₀ : ℝ) * (q₀ : ℝ) := by
          simp only [QuantumSMPProtocol.totalQubits_eq, hqA₀, hqB₀]
          push_cast; ring
        rw [htot]
        have hk₀_le : (k₀ : ℝ) ≤ K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
          have h1 : (k₀ : ℝ) ≤ max 1 (32 * 256 * Real.log (2 / δ_each) + 1) := by
            have hm : (k₀ : ℝ) = max (1 : ℝ) (Nat.ceil (32 * 256 * Real.log (2 / δ_each)) : ℝ) := by
              dsimp only [k₀]; push_cast; rfl
            rw [hm]
            apply max_le (le_max_left _ _)
            by_cases hneg : 32 * 256 * Real.log (2 / δ_each) ≤ 0
            · rw [Nat.ceil_eq_zero.mpr hneg]; simp
            · push Not at hneg
              exact le_trans (Nat.ceil_lt_add_one hneg.le).le (le_max_right _ _)
          have h2 : max 1 (32 * 256 * Real.log (2 / δ_each) + 1) ≤
              K₁ * Real.log (Real.log (n : ℝ)) := by
            have h1_le : (1 : ℝ) ≤ (1 / α) * Real.log (Real.log (n : ℝ)) := by
              rw [div_mul_eq_mul_div, one_mul, one_le_div hα]; exact hloglogn_ge
            have hB : 32 * 256 * Real.log (2 / δ_each) ≤
                32 * 64 ^ 4 * B₁ * Real.log (Real.log (n : ℝ)) := by
              have hle1 : 32 * 256 * Real.log (2 / δ_each) ≤
                  32 * 256 * (B₁ * Real.log (Real.log (n : ℝ))) := by gcongr
              have hle2 : (32 * 256 : ℝ) * (B₁ * Real.log (Real.log (n : ℝ))) ≤
                  (32 * 64 ^ 4 : ℝ) * (B₁ * Real.log (Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              linarith
            have hKsplit : K₁ * Real.log (Real.log (n : ℝ)) =
                (1 / α) * Real.log (Real.log (n : ℝ)) +
                32 * 64 ^ 4 * B₁ * Real.log (Real.log (n : ℝ)) +
                (1 / α) * Real.log (Real.log (n : ℝ)) := by
              dsimp only [K₁]; ring
            have hposB : 0 ≤ 32 * 64 ^ 4 * B₁ * Real.log (Real.log (n : ℝ)) := by positivity
            have hposA : 0 ≤ (1 / α) * Real.log (Real.log (n : ℝ)) := by positivity
            apply max_le <;> linarith
          have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
          have hdiv : K₁ * Real.log (Real.log (n : ℝ)) ≤
              K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
            rw [le_div_iff₀ (by positivity)]
            exact mul_le_of_le_one_right (by positivity) hε4
          linarith
        have hq₀_le : (q₀ : ℝ) ≤ Qmax * Real.log (n : ℝ) := by
          have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
          have hclog := nat_clog_two_le hm₀_pos
          have hcard : (Fintype.card (Fin n → Bool) : ℝ) + 1 ≤ 2 ^ (n + 1) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            have h1 : (2 : ℝ) ^ n + 1 ≤ (2 : ℝ) ^ (n + 1) := by
              rw [pow_succ]
              have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
              linarith
            exact_mod_cast h1
          have hlog_card : Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1) ≤
              (Real.log 2 + 1) * (n : ℝ) := by
            have h1 := Real.log_le_log (by positivity) hcard
            rw [Real.log_pow] at h1
            have hlog2_le : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            have h2 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Real.log 2 + 1) * (n : ℝ) := by
              push_cast
              have hstep : Real.log 2 ≤ (n : ℝ) := hlog2_le.trans hn_ge1
              linarith
            linarith
          have hm₀_le : (m₀ : ℝ) ≤ (24 * 256 * (Real.log 2 + 1) + 1) * (n : ℝ) := by
            have hceil :
                (Nat.ceil (24 * 256 * Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1)) : ℝ) ≤
                24 * 256 * Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1) + 1 := by
              have hnn : 0 ≤ 24 * 256 * Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1) := by
                have : (1 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ) + 1 := by
                  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n → Bool))]
                exact mul_nonneg (by norm_num) (Real.log_nonneg this)
              exact (Nat.ceil_lt_add_one hnn).le
            have hm : (m₀ : ℝ) = max (1 : ℝ)
                (Nat.ceil (24 * 256 * Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1)) : ℝ) := by
              dsimp only [m₀]; push_cast; rfl
            rw [hm]
            have hA_ge1 : (1 : ℝ) ≤ 24 * 256 * (Real.log 2 + 1) + 1 := by
              linarith [hlog2_pos]
            apply max_le
            · exact le_trans hA_ge1
                (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ 24 * 256 * (Real.log 2 + 1) + 1)
                  hn_ge1)
            · have hscaled : 24 * 256 * Real.log ((Fintype.card (Fin n → Bool) : ℝ) + 1) ≤
                  24 * 256 * ((Real.log 2 + 1) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_card (by norm_num)
              linarith
          have hlogm₀ : Real.log (m₀ : ℝ) ≤
              Real.log (24 * 256 * (Real.log 2 + 1) + 1) + Real.log (n : ℝ) := by
            calc Real.log (m₀ : ℝ)
                ≤ Real.log ((24 * 256 * (Real.log 2 + 1) + 1) * (n : ℝ)) :=
                  Real.log_le_log (by exact_mod_cast hm₀_pos) hm₀_le
              _ = Real.log (24 * 256 * (Real.log 2 + 1) + 1) + Real.log (n : ℝ) :=
                  Real.log_mul (by positivity) hn_pos.ne'
          have hq₀_Q₀ : (q₀ : ℝ) ≤ Q₀ * Real.log (n : ℝ) := by
            have hdiv : Real.log (m₀ : ℝ) / Real.log 2 ≤
                Real.log (24 * 256 * (Real.log 2 + 1) + 1) / Real.log 2 +
                  Real.log (n : ℝ) / Real.log 2 := by
              rw [← add_div]; exact div_le_div_of_nonneg_right hlogm₀ hlog2_pos.le
            have hinv2 : (1 : ℝ) / Real.log 2 ≤ 2 := by
              rw [div_le_iff₀ hlog2_pos]
              have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
                have := half_mul_le_log_one_add (by norm_num : (0 : ℝ) ≤ 1) le_rfl
                norm_num at this; exact this
              linarith
            have hln_div : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
              have : Real.log (n : ℝ) / Real.log 2 = Real.log (n : ℝ) * (1 / Real.log 2) := by ring
              rw [this]
              have := mul_le_mul_of_nonneg_left hinv2 hlogn_pos.le
              linarith
            have hconst_nn : 0 ≤ Real.log (24 * 256 * (Real.log 2 + 1) + 1) :=
              Real.log_nonneg (by linarith)
            dsimp only [Q₀]
            have hstep1 : Real.log (24 * 256 * (Real.log 2 + 1) + 1) / Real.log 2 + 2 ≤
                (Real.log (24 * 256 * (Real.log 2 + 1) + 1) / Real.log 2 + 2) * Real.log (n : ℝ) :=
              le_mul_of_one_le_right (by positivity) hlogn_gt1.le
            have hinv_ge1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
              rw [one_le_div hlog2_pos]
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            have hstep2 : (Real.log (24 * 256 * (Real.log 2 + 1) + 1) / Real.log 2 + 2 + 2) *
                Real.log (n : ℝ) ≤
                ((Real.log (24 * 256 * (Real.log 2 + 1) + 1) + 1) / Real.log 2 + 3) *
                  Real.log (n : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hlogn_pos.le
              rw [add_div]
              linarith
            have hstep3 : (Real.log (24 * 256 * (Real.log 2 + 1) + 1) / Real.log 2 + 2) *
                Real.log (n : ℝ) + 2 * Real.log (n : ℝ) =
                (Real.log (24 * 256 * (Real.log 2 + 1) + 1) / Real.log 2 + 2 + 2) *
                  Real.log (n : ℝ) := by ring
            linarith
          exact hq₀_Q₀.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogn_pos.le)
        have hmul := mul_le_mul hk₀_le hq₀_le (Nat.cast_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        have hr1 : 2 * ((k₀ : ℝ) * (q₀ : ℝ)) = 2 * (k₀ : ℝ) * (q₀ : ℝ) := by ring
        have hr2 : 2 * (K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 * (Qmax * Real.log (n : ℝ))) =
            2 * K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 * (Qmax * Real.log (n : ℝ)) := by ring
        linarith
    · -- `d = gridVal ε j ≥ 1`: sparse linear code + Yao swap test.
      have hd_ge1 : 1 ≤ gridVal ε j := by
        simp only [gridVal, hj0, ite_false]
        exact one_le_pow₀ (by linarith)
      obtain ⟨Pj, htot_j, hPj⟩ := hammingThreshold_smp n hd_ge1 hε0 hε1 hδ_pos
      refine ⟨Pj, ?_, ?_⟩
      · have hpred : ThresholdPred (fun x y : Fin n → Bool ↦ (hammingDist x y : ℝ)) ε j =
            (fun x y b ↦ ((hammingDist x y : ℝ) ≤ gridVal ε j → b = true) ∧
              ((1 + ε) * gridVal ε j ≤ (hammingDist x y : ℝ) → b = false)) := by
          funext x y b; simp [ThresholdPred, hj0]
        rw [hpred]
        exact hPj
      · set N : ℕ := Nat.ceil ((((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2))
        set kj : ℕ := max 1 (Nat.ceil (32 * Real.log (2 / δ_each) / (ε / 64) ^ 4))
        set qj : ℕ := Nat.clog 2 (2 * N)
        have htotR : (Pj.totalQubits : ℝ) = 2 * (kj : ℝ) * (qj : ℝ) := by
          rw [htot_j]; push_cast; ring
        rw [htotR]
        have hkj_le : (kj : ℝ) ≤ K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
          have h1 : (kj : ℝ) ≤ max 1 (32 * Real.log (2 / δ_each) / (ε / 64) ^ 4 + 1) := by
            have hm : (kj : ℝ) = max (1 : ℝ)
                (Nat.ceil (32 * Real.log (2 / δ_each) / (ε / 64) ^ 4) : ℝ) := by
              dsimp only [kj]; push_cast; rfl
            rw [hm]
            apply max_le (le_max_left _ _)
            by_cases hneg : 32 * Real.log (2 / δ_each) / (ε / 64) ^ 4 ≤ 0
            · rw [Nat.ceil_eq_zero.mpr hneg]; simp
            · push Not at hneg
              exact le_trans (Nat.ceil_lt_add_one hneg.le).le (le_max_right _ _)
          have h2 : 32 * Real.log (2 / δ_each) / (ε / 64) ^ 4 ≤
              32 * 64 ^ 4 * B₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
            have heq : 32 * Real.log (2 / δ_each) / (ε / 64) ^ 4 =
                32 * 64 ^ 4 * Real.log (2 / δ_each) / ε ^ 4 := by ring
            rw [heq]
            have hmul := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_inv_δ (by positivity : (0 : ℝ) ≤ 32 * 64 ^ 4))
              (by positivity : (0 : ℝ) ≤ ε ^ 4)
            have hr : 32 * 64 ^ 4 * (B₁ * Real.log (Real.log (n : ℝ))) / ε ^ 4 =
                32 * 64 ^ 4 * B₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by ring
            linarith
          have h1_le : (1 : ℝ) ≤ (1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
            have h1a : (1 : ℝ) ≤ (1 / α) * Real.log (Real.log (n : ℝ)) := by
              rw [div_mul_eq_mul_div, one_mul, one_le_div hα]; exact hloglogn_ge
            have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
            rw [le_div_iff₀ (by positivity)]
            linarith
          have hsum_le : max 1 (32 * Real.log (2 / δ_each) / (ε / 64) ^ 4 + 1) ≤
              K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
            apply max_le
            · dsimp only [K₁]
              have : 0 ≤ (32 * 64 ^ 4 * B₁ + 1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by
                positivity
              have hsplit :
                  (1 / α + 32 * 64 ^ 4 * B₁ + 1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 =
                  (1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 +
                  (32 * 64 ^ 4 * B₁ + 1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by ring
              linarith
            · dsimp only [K₁]
              have hsplit :
                  (1 / α + 32 * 64 ^ 4 * B₁ + 1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 =
                  32 * 64 ^ 4 * B₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 +
                  (1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 +
                  (1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by ring
              have hnn : 0 ≤ (1 / α) * Real.log (Real.log (n : ℝ)) / ε ^ 4 := by positivity
              linarith
          exact h1.trans hsum_le
        have hqj_le : (qj : ℝ) ≤ Qmax * Real.log (n : ℝ) := by
          have hN_pos : 1 ≤ N := by
            have hnum : 0 < ((n : ℝ) + 1) * Real.log 2 + 1 := by positivity
            have hden : 0 < 2 * (ε / 64) ^ 2 := by positivity
            have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (div_pos hnum hden) (Nat.le_ceil _)
            exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
          have hclog := nat_clog_two_le (by omega : 1 ≤ 2 * N)
          have hN_le : (2 * N : ℝ) ≤
              2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1) *
                (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            have hceil : (N : ℝ) <
                (((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2) + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have hnum : ((n : ℝ) + 1) * Real.log 2 + 1 ≤ (2 * Real.log 2 + 1) * (n : ℝ) := by
              have hstep : Real.log 2 ≤ Real.log 2 * (n : ℝ) :=
                le_mul_of_one_le_right hlog2_pos.le hn_ge1
              linarith
            have hε2 : (c₀ / Real.log (n : ℝ)) ^ 2 ≤ ε ^ 2 :=
              pow_le_pow_left₀ (by positivity) hε_lb 2
            have hinv : 1 / (2 * (ε / 64) ^ 2) ≤
                64 ^ 2 * (Real.log (n : ℝ)) ^ 2 / c₀ ^ 2 := by
              have heq1 : 1 / (2 * (ε / 64) ^ 2) = 64 ^ 2 / (2 * ε ^ 2) := by ring
              rw [heq1, div_le_div_iff₀ (by positivity) (by positivity)]
              have hc : c₀ ^ 2 ≤ ε ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
                have := (div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2)).mp
                  (by simpa [div_pow] using hε2)
                linarith
              have hc2 : (64 ^ 2 : ℝ) * c₀ ^ 2 ≤ 64 ^ 2 * (ε ^ 2 * (Real.log (n : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left hc (by positivity)
              have hnn : 0 ≤ 64 ^ 2 * (ε ^ 2 * (Real.log (n : ℝ)) ^ 2) := by positivity
              linarith
            have hdiv : (((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2) ≤
                (2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
              calc (((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2)
                  = (((n : ℝ) + 1) * Real.log 2 + 1) * (1 / (2 * (ε / 64) ^ 2)) := by ring
                _ ≤ ((2 * Real.log 2 + 1) * (n : ℝ)) *
                      (64 ^ 2 * (Real.log (n : ℝ)) ^ 2 / c₀ ^ 2) :=
                    mul_le_mul hnum hinv (by positivity) (by positivity)
                _ = (2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
                    ring
            have h1_le : (1 : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
              have h1l : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlogn_gt1.le
              exact le_trans hn_ge1 (le_mul_of_one_le_right hn_pos.le h1l)
            linarith
          have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤
              Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) +
                3 * Real.log (n : ℝ) := by
            have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
            rw [hcast]
            have h1 := Real.log_le_log (by positivity) hN_le
            conv_rhs at h1 =>
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) hn_pos.ne', Real.log_pow]
            have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
              log_le_self_of_pos hlogn_pos
            linarith
          have hqj_Q₁ : (qj : ℝ) ≤ Q₁ * Real.log (n : ℝ) := by
            have hdiv : Real.log ((2 * N : ℕ) : ℝ) / Real.log 2 ≤
                (Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) +
                  3 * Real.log (n : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right hlog2N hlog2_pos.le
            have hconst_nn : 0 ≤ Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) :=
              Real.log_nonneg (by
                have : 0 ≤ (2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 := by positivity
                linarith)
            dsimp only [Q₁]
            have h1 : (Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) +
                3 * Real.log (n : ℝ)) / Real.log 2 + 2 ≤
                ((Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) + 3) / Real.log 2 +
                  3) * Real.log (n : ℝ) := by
              rw [add_div, add_div]
              have hA : Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) / Real.log 2 ≤
                  Real.log (2 * ((2 * Real.log 2 + 1) * 64 ^ 2 / c₀ ^ 2 + 1)) / Real.log 2 *
                    Real.log (n : ℝ) :=
                le_mul_of_one_le_right (by positivity) hlogn_gt1.le
              have hB : 3 * Real.log (n : ℝ) / Real.log 2 = 3 / Real.log 2 * Real.log (n : ℝ) := by
                ring
              have hC : (2 : ℝ) ≤ 3 * Real.log (n : ℝ) := by linarith
              linarith
            linarith
          exact hqj_Q₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogn_pos.le)
        have hmul := mul_le_mul hkj_le hqj_le (Nat.cast_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        have hr1 : 2 * ((kj : ℝ) * (qj : ℝ)) = 2 * (kj : ℝ) * (qj : ℝ) := by ring
        have hr2 : 2 * (K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 * (Qmax * Real.log (n : ℝ))) =
            2 * K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 * (Qmax * Real.log (n : ℝ)) := by ring
        linarith
  choose Ps hPs_solves hPs_cost using hcomp
  let P : QuantumSMPProtocol (Fin n → Bool) (Fin n → Bool) ℝ :=
    (QuantumSMPProtocol.finPi Ps).map (decodeGrid n ε)
  refine ⟨P, ?_, ?_⟩
  · have hsol := gridProtocol_solves (d := fun x y : Fin n → Bool ↦ (hammingDist x y : ℝ))
      hn1 hε0 (fun x y ↦ by
        rcases Nat.eq_zero_or_pos (hammingDist x y) with h | h
        · left; exact_mod_cast h
        · right
          refine ⟨by exact_mod_cast h, ?_⟩
          exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq
            (Fintype.card_fin n))
      Ps hPs_solves
    have hmul : ((L + 2 : ℕ) : ℝ) * δ_each = γ := by
      dsimp only [δ_each]; field_simp
    have heqR : RelApprox (fun x y : Fin n → Bool ↦ (hammingDist x y : ℝ)) ε = HamApprox n ε := by
      funext x y z
      exact propext (relApprox_iff.trans hamApprox_iff.symm)
    rwa [hmul, heqR] at hsol
  · have htot : (P.totalQubits : ℝ) = ∑ j : Fin (L + 2), ((Ps j).totalQubits : ℝ) := by
      simp only [P, QuantumSMPProtocol.totalQubits_map, QuantumSMPProtocol.totalQubits_finPi,
        Nat.cast_sum]
    rw [htot]
    calc ∑ j : Fin (L + 2), ((Ps j).totalQubits : ℝ)
        ≤ ∑ _j : Fin (L + 2), (2 * K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (n : ℝ))) := Finset.sum_le_sum fun j _ ↦ hPs_cost j
      _ = ((L + 2 : ℕ) : ℝ) * (2 * K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (5 * Real.log (n : ℝ) / ε) * (2 * K₁ * Real.log (Real.log (n : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (n : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hL2_le (by positivity)
      _ = C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) / ε ^ 5 := by
          dsimp only [C]; ring

/-! ### Section 4: Unary isometric embedding and Theorem 4 -/

/-- Nonnegative integer magnitude `∑_{j=0}^{k-2} b_{j+1} * 2^{k - 2 - j} < 2^{k - 1}`
associated with a `k`-bit signed binary fraction (`k ≥ 1`). -/
def signedFracMagNat (k : ℕ) (b : Fin k → Bool) : ℕ :=
  ∑ j : Fin (k - 1), if b ⟨j.val + 1, by omega⟩ then 2 ^ (k - 2 - j.val) else 0

/-- Strict upper bound `signedFracMagNat k b < 2 ^ (k - 1)` for `k ≥ 1`. -/
theorem signedFracMagNat_lt {k : ℕ} (hk : 1 ≤ k) (b : Fin k → Bool) :
    signedFracMagNat k b < 2 ^ (k - 1) := by
  have hle : signedFracMagNat k b ≤ ∑ j : Fin (k - 1), 2 ^ ((k - 1) - 1 - j.val) := by
    unfold signedFracMagNat
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_of_eq (congrArg (2 ^ ·) (by omega))
    · exact Nat.zero_le _
  have hgeom : ∀ m : ℕ, (∑ j : Fin m, 2 ^ (m - 1 - j.val)) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 : m + 1 - 1 - 0 = m := by omega
      simp only [Fin.val_zero, h0, Fin.val_succ]
      have htail : (∑ i : Fin m, 2 ^ (m + 1 - 1 - (i.val + 1))) =
          ∑ i : Fin m, 2 ^ (m - 1 - i.val) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; omega
      rw [htail, pow_succ]
      omega
  have hg := hgeom (k - 1)
  omega

/-- Exact value of `decodeSignedFrac k b` in terms of `signedFracMagNat k b`. -/
theorem decodeSignedFrac_eq {k : ℕ} (hk : 1 ≤ k) (b : Fin k → Bool) :
    decodeSignedFrac k b =
      (if b ⟨0, by omega⟩ then -(signedFracMagNat k b : ℝ) else (signedFracMagNat k b : ℝ)) /
        (2 : ℝ) ^ (k - 1) := by
  have hk0 : 0 < k := by omega
  rw [decodeSignedFrac_of_pos hk0]
  have hmag : (∑ j : Fin (k - 1),
      (if b ⟨j.val + 1, by omega⟩ then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))) =
      (signedFracMagNat k b : ℝ) / (2 : ℝ) ^ (k - 1) := by
    unfold signedFracMagNat
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [one_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (k - 2 - j.val) / (2 : ℝ) ^ (k - 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      exact hpow
    · simp
  rw [hmag]
  cases b ⟨0, hk0⟩ <;> simp [neg_div]

/-- `decodeSignedFrac k b` always lies in `[-1, 1]`. -/
theorem decodeSignedFrac_mem_Icc (k : ℕ) (b : Fin k → Bool) :
    decodeSignedFrac k b ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hk : 1 ≤ k
  · rw [decodeSignedFrac_eq hk]
    have hlt : (signedFracMagNat k b : ℝ) < (2 : ℝ) ^ (k - 1) := by
      exact_mod_cast signedFracMagNat_lt hk b
    have hnn : (0 : ℝ) ≤ signedFracMagNat k b := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    cases b ⟨0, by omega⟩
    · simp only [Bool.false_eq_true, ite_false, Set.mem_Icc]
      exact ⟨by linarith [div_nonneg hnn hpos.le], (div_le_one hpos).mpr hlt.le⟩
    · simp only [ite_true, Set.mem_Icc, neg_div]
      exact ⟨by linarith [(div_le_one hpos).mpr hlt.le], by linarith [div_nonneg hnn hpos.le]⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [decodeSignedFrac_zero]

/-- Shifted unary integer `2^{k - 1} * (decodeSignedFrac k b + 1) ∈ {0, ..., 2^k}`. -/
def signedFracNat (k : ℕ) (b : Fin k → Bool) : ℕ :=
  if h : 0 < k then
    if b ⟨0, h⟩ then 2 ^ (k - 1) - signedFracMagNat k b else 2 ^ (k - 1) + signedFracMagNat k b
  else 0

/-- `signedFracNat k b ≤ 2 ^ k`. -/
theorem signedFracNat_le {k : ℕ} (hk : 1 ≤ k) (b : Fin k → Bool) :
    signedFracNat k b ≤ 2 ^ k := by
  have hk0 : 0 < k := by omega
  have hlt := signedFracMagNat_lt hk b
  have h2k : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  unfold signedFracNat
  simp only [hk0, dite_true]
  cases b ⟨0, hk0⟩
  · simp only [Bool.false_eq_true, ite_false]; omega
  · simp only [ite_true]; omega

/-- Exact shift relation `decodeSignedFrac k b + 1 = signedFracNat k b / 2^{k - 1}`. -/
theorem decodeSignedFrac_add_one {k : ℕ} (hk : 1 ≤ k) (b : Fin k → Bool) :
    decodeSignedFrac k b + 1 = (signedFracNat k b : ℝ) / (2 : ℝ) ^ (k - 1) := by
  have hk0 : 0 < k := by omega
  have hlt := signedFracMagNat_lt hk b
  rw [decodeSignedFrac_eq hk]
  unfold signedFracNat
  simp only [hk0, dite_true]
  have hpos : ((2 : ℝ) ^ (k - 1)) ≠ 0 := by positivity
  cases b ⟨0, hk0⟩
  · simp only [Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  · simp only [ite_true]
    rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring

/-- **Unary encoding (`main.tex:455`)**: maps a `k`-bit signed binary fraction `b` to the
`2^k`-bit string with its first `signedFracNat k b` entries equal to `true` and the remaining
entries `false`. -/
def unaryEncode (k : ℕ) (b : Fin k → Bool) : Fin (2 ^ k) → Bool :=
  fun j ↦ decide (j.val < signedFracNat k b)

/-- The Hamming distance between two unary strings of weights `u, v ≤ M` is `|u - v|`. -/
private theorem hammingDist_unary {M u v : ℕ} (hu : u ≤ M) (hv : v ≤ M) :
    hammingDist (fun j : Fin M ↦ decide (j.val < u)) (fun j : Fin M ↦ decide (j.val < v)) =
      Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  wlog huv : u ≤ v generalizing u v
  · rw [hammingDist_comm, this hv hu (by omega)]
    rw [← Int.natAbs_neg]; congr 1; omega
  have hfilt : (Finset.univ.filter fun j : Fin M ↦
      decide (j.val < u) ≠ decide (j.val < v)) =
      Finset.univ.filter (fun j : Fin M ↦ u ≤ j.val ∧ j.val < v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : j.val < u <;> by_cases h2 : j.val < v <;> simp [h1, h2] <;> omega
  rw [hammingDist, hfilt]
  have hcard : (Finset.univ.filter (fun j : Fin M ↦ u ≤ j.val ∧ j.val < v)).card = v - u := by
    have hbij : (Finset.univ.filter (fun j : Fin M ↦ u ≤ j.val ∧ j.val < v)).card =
        (Finset.Ico u v).card := by
      refine Finset.card_nbij (fun j : Fin M ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        exact ⟨⟨m, by omega⟩, by simp [hm'.1, hm'.2], rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  omega

/-- **Exact scalar isometry (`main.tex:455`)**:
`|decodeSignedFrac k a - decodeSignedFrac k b| = d(unaryEncode k a, unaryEncode k b) / 2^{k-1}`. -/
theorem abs_decodeSignedFrac_sub {k : ℕ} (hk : 1 ≤ k) (a b : Fin k → Bool) :
    |decodeSignedFrac k a - decodeSignedFrac k b| =
      (hammingDist (unaryEncode k a) (unaryEncode k b) : ℝ) / (2 : ℝ) ^ (k - 1) := by
  have ha := decodeSignedFrac_add_one hk a
  have hb := decodeSignedFrac_add_one hk b
  have hdiff : decodeSignedFrac k a - decodeSignedFrac k b =
      ((signedFracNat k a : ℝ) - (signedFracNat k b : ℝ)) / (2 : ℝ) ^ (k - 1) := by
    linarith [sub_div (signedFracNat k a : ℝ) (signedFracNat k b : ℝ) ((2 : ℝ) ^ (k - 1))]
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1))]
  have hu : hammingDist (unaryEncode k a) (unaryEncode k b) =
      Int.natAbs ((signedFracNat k a : ℤ) - (signedFracNat k b : ℤ)) :=
    hammingDist_unary (signedFracNat_le hk a) (signedFracNat_le hk b)
  rw [hu]
  congr 1
  rcases le_total (signedFracNat k a) (signedFracNat k b) with h | h
  · have hnat : Int.natAbs ((signedFracNat k a : ℤ) - (signedFracNat k b : ℤ)) =
        signedFracNat k b - signedFracNat k a := by omega
    rw [hnat, Nat.cast_sub h, abs_of_nonpos (by
      have : (signedFracNat k a : ℝ) ≤ (signedFracNat k b : ℝ) := by exact_mod_cast h
      linarith)]
    ring
  · have hnat : Int.natAbs ((signedFracNat k a : ℤ) - (signedFracNat k b : ℤ)) =
        signedFracNat k a - signedFracNat k b := by omega
    rw [hnat, Nat.cast_sub h, abs_of_nonneg (by
      have : (signedFracNat k b : ℝ) ≤ (signedFracNat k a : ℝ) := by exact_mod_cast h
      linarith)]

/-- Concatenated unary encoding of an `n`-vector of `k`-bit signed binary fractions into a
`(n * 2^k)`-bit string (`main.tex:455`). -/
def unaryEncodeVec (n k : ℕ) (x : Fin n → Fin k → Bool) : Fin (n * 2 ^ k) → Bool :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    unaryEncode k (x p.1) p.2

/-- **Exact vector `ℓ₁`-to-Hamming isometry (`main.tex:455`)**:
`‖x - y‖₁ = d(unaryEncodeVec n k x, unaryEncodeVec n k y) / 2^{k - 1}`. -/
theorem l1VecDist_eq_hammingDist_div {n k : ℕ} (hk : 1 ≤ k)
    (x y : Fin n → Fin k → Bool) :
    l1VecDist n k x y =
      (hammingDist (unaryEncodeVec n k x) (unaryEncodeVec n k y) : ℝ) / (2 : ℝ) ^ (k - 1) := by
  rw [l1VecDist_eq]
  simp_rw [abs_decodeSignedFrac_sub hk]
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  unfold hammingDist unaryEncodeVec
  have hbij : (Finset.univ.filter fun idx : Fin (n * 2 ^ k) ↦
      unaryEncode k (x (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 ≠
      unaryEncode k (y (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2).card =
      (Finset.univ.filter fun p : Fin n × Fin (2 ^ k) ↦
        unaryEncode k (x p.1) p.2 ≠ unaryEncode k (y p.1) p.2).card := by
    refine Finset.card_nbij (fun idx ↦ finProdFinEquiv.symm idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx
    · intro _ _ _ _ h
      exact finProdFinEquiv.symm.injective h
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨finProdFinEquiv p, by
        simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply] using hp,
        Equiv.symm_apply_apply _ _⟩
  rw [hbij]
  have hprod : (Finset.univ.filter fun p : Fin n × Fin (2 ^ k) ↦
      unaryEncode k (x p.1) p.2 ≠ unaryEncode k (y p.1) p.2) =
      (Finset.univ.sigma (fun i : Fin n ↦
        Finset.univ.filter fun j : Fin (2 ^ k) ↦
          unaryEncode k (x i) j ≠ unaryEncode k (y i) j)).map
        ⟨fun s ↦ (s.1, s.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
    constructor
    · intro h; exact ⟨⟨i, j⟩, h, rfl⟩
    · rintro ⟨⟨a, b⟩, h, h2⟩
      cases h2; exact h
  rw [hprod, Finset.card_map, Finset.card_sigma]

/-- **Theorem 4 (`\label{thm:l1vectors}`, `main.tex:119-122`, Section 4 `main.tex:448-458`)**:
For any `c₀ > 0` (`ε = Ω(1 / log n)`), `C_k > 0` (`k = O(log n)`), and target failure
probability `γ > 0`, there exists `C > 0` such that for all `n ≥ 3`, `k ≥ 1` with
`k ≤ C_k * log n`, and `ε ∈ (0, 1]` with `c₀ / log n ≤ ε`, there is a quantum SMP protocol
communicating at most `C * (log n)² * (log log n) / ε⁵` qubits that computes `‖x - y‖₁` up to
relative error `ε` with failure probability at most `γ`. -/
theorem thm_l1vectors {c₀ Ck γ : ℝ} (hc₀ : 0 < c₀) (hCk : 0 < Ck) (hγ0 : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → (k : ℝ) ≤ Ck * Real.log (n : ℝ) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → c₀ / Real.log (n : ℝ) ≤ ε →
          ∃ P : QuantumSMPProtocol (Fin n → Fin k → Bool) (Fin n → Fin k → Bool) ℝ,
            P.Solves (L1VecApprox n k ε) γ ∧
            (P.totalQubits : ℝ) ≤
              C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) / ε ^ 5 := by
  obtain ⟨C₁, hC₁_pos, hmain⟩ := thm_main hc₀ hγ0
  set A : ℝ := 1 + Ck * Real.log 2
  have hA_gt1 : 1 < A := by
    have : 0 < Ck * Real.log 2 := mul_pos hCk (Real.log_pos (by norm_num))
    linarith
  set α : ℝ := Real.log (Real.log 3)
  have hα : 0 < α := zero_lt_log_log_three
  set B : ℝ := Real.log A / α + 1
  have hB_pos : 0 < B := by
    have : 0 < Real.log A := Real.log_pos hA_gt1
    positivity
  refine ⟨C₁ * A ^ 2 * B, by positivity, fun n k hn hk hk_ub ε hε0 hε1 hε_lb ↦ ?_⟩
  let m : ℕ := n * 2 ^ k
  have hm_ge_n : n ≤ m := Nat.le_mul_of_pos_right n (by positivity)
  have hm3 : 3 ≤ m := hn.trans hm_ge_n
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogm_ge : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm_ge_n)
  have hε_m : c₀ / Real.log (m : ℝ) ≤ ε :=
    (div_le_div_of_nonneg_left hc₀.le (by linarith) hlogm_ge).trans hε_lb
  obtain ⟨P₀, hP₀_solves, hP₀_cost⟩ := hmain m hm3 ε hε0 hε1 hε_m
  let scale : ℝ := (2 : ℝ) ^ (k - 1)
  have hscale_pos : 0 < scale := by positivity
  let P : QuantumSMPProtocol (Fin n → Fin k → Bool) (Fin n → Fin k → Bool) ℝ :=
    (P₀.comap (unaryEncodeVec n k) (unaryEncodeVec n k)).map (fun dHat ↦ dHat / scale)
  refine ⟨P, ?_, ?_⟩
  · rw [QuantumSMPProtocol.solves_iff]
    intro x y
    rw [QuantumSMPProtocol.failProb_eq]
    simp only [P, QuantumSMPProtocol.outputDist_map, QuantumSMPProtocol.outputDist_comap]
    have hmap : (((P₀.outputDist (unaryEncodeVec n k x) (unaryEncodeVec n k y)).map
        (fun dHat ↦ dHat / scale)).toOuterMeasure {z | ¬ L1VecApprox n k ε x y z}).toReal =
        ((P₀.outputDist (unaryEncodeVec n k x) (unaryEncodeVec n k y)).toOuterMeasure
          {dHat | ¬ L1VecApprox n k ε x y (dHat / scale)}).toReal := by
      congr 1
      exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    have heq_set : {dHat : ℝ | ¬ L1VecApprox n k ε x y (dHat / scale)} =
        {dHat : ℝ | ¬ HamApprox m ε (unaryEncodeVec n k x) (unaryEncodeVec n k y) dHat} := by
      ext dHat
      simp only [Set.mem_ofPred_eq, l1VecApprox_iff, hamApprox_iff,
        l1VecDist_eq_hammingDist_div hk]
      have hiff : ((1 - ε) * ((hammingDist (unaryEncodeVec n k x) (unaryEncodeVec n k y) : ℝ) /
            scale) ≤ dHat / scale ∧
          dHat / scale ≤ (1 + ε) *
            ((hammingDist (unaryEncodeVec n k x) (unaryEncodeVec n k y) : ℝ) / scale)) ↔
          ((1 - ε) * (hammingDist (unaryEncodeVec n k x) (unaryEncodeVec n k y) : ℝ) ≤ dHat ∧
            dHat ≤ (1 + ε) * (hammingDist (unaryEncodeVec n k x) (unaryEncodeVec n k y) : ℝ)) := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hscale_pos,
          div_le_div_iff_of_pos_right hscale_pos]
      exact not_congr hiff
    rw [heq_set, ← QuantumSMPProtocol.failProb_eq]
    exact (QuantumSMPProtocol.solves_iff _ _ _).mp hP₀_solves
      (unaryEncodeVec n k x) (unaryEncodeVec n k y)
  · have htot : (P.totalQubits : ℝ) = (P₀.totalQubits : ℝ) := by
      simp [P]
    rw [htot]
    have hlogm_le : Real.log (m : ℝ) ≤ A * Real.log (n : ℝ) := by
      have hm_cast : (m : ℝ) = (n : ℝ) * (2 : ℝ) ^ k := by dsimp only [m]; push_cast; rfl
      rw [hm_cast, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hmul : (k : ℝ) * Real.log 2 ≤ Ck * Real.log (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hk_ub (Real.log_pos (by norm_num)).le
      dsimp only [A]; linarith
    have hloglogn_ge : α ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by linarith [one_lt_log_three])
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hloglogm_le : Real.log (Real.log (m : ℝ)) ≤ B * Real.log (Real.log (n : ℝ)) := by
      calc Real.log (Real.log (m : ℝ))
          ≤ Real.log (A * Real.log (n : ℝ)) :=
            Real.log_le_log (by linarith) hlogm_le
        _ = Real.log A + Real.log (Real.log (n : ℝ)) :=
            Real.log_mul (by linarith) (by linarith)
        _ ≤ (Real.log A / α) * Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ)) := by
            have h1 : 1 ≤ Real.log (Real.log (n : ℝ)) / α := (one_le_div hα).mpr hloglogn_ge
            have h2 : 0 ≤ Real.log A := (Real.log_pos hA_gt1).le
            have := mul_le_mul_of_nonneg_left h1 h2
            have hr : Real.log A * (Real.log (Real.log (n : ℝ)) / α) =
                Real.log A / α * Real.log (Real.log (n : ℝ)) := by ring
            linarith
        _ = B * Real.log (Real.log (n : ℝ)) := by dsimp only [B]; ring
    have hsq : (Real.log (m : ℝ)) ^ 2 ≤ A ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hlogm_le 2
      simpa [mul_pow] using this
    have hloglogm_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := Real.log_nonneg (by linarith)
    calc (P₀.totalQubits : ℝ)
        ≤ C₁ * (Real.log (m : ℝ)) ^ 2 * Real.log (Real.log (m : ℝ)) / ε ^ 5 := hP₀_cost
      _ ≤ C₁ * (A ^ 2 * (Real.log (n : ℝ)) ^ 2) * (B * Real.log (Real.log (n : ℝ))) / ε ^ 5 := by
          gcongr
      _ = C₁ * A ^ 2 * B * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) / ε ^ 5 := by
          ring

/-- **Corollary (Total variation distance, `main.tex:124, 452`)**: For `k`-bit probability
distributions on `Fin n`, halving the output of Theorem 4 approximates the total variation
distance `(1 / 2) * ‖x - y‖₁` up to relative error `ε` with the same qubit complexity. -/
theorem cor_tv_distance {c₀ Ck γ : ℝ} (hc₀ : 0 < c₀) (hCk : 0 < Ck) (hγ0 : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → (k : ℝ) ≤ Ck * Real.log (n : ℝ) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → c₀ / Real.log (n : ℝ) ≤ ε →
          ∃ P : QuantumSMPProtocol (Fin n → Fin k → Bool) (Fin n → Fin k → Bool) ℝ,
            P.Solves (RelApprox (fun x y ↦ l1VecDist n k x y / 2) ε) γ ∧
            (P.totalQubits : ℝ) ≤
              C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) / ε ^ 5 := by
  obtain ⟨C, hC, hthm⟩ := thm_l1vectors hc₀ hCk hγ0
  refine ⟨C, hC, fun n k hn hk hk_ub ε hε0 hε1 hε_lb ↦ ?_⟩
  obtain ⟨P₀, hsol, hcost⟩ := hthm n k hn hk hk_ub ε hε0 hε1 hε_lb
  refine ⟨P₀.map (· / 2), ?_, by simpa using hcost⟩
  rw [QuantumSMPProtocol.solves_iff]
  intro x y
  rw [QuantumSMPProtocol.failProb_eq, QuantumSMPProtocol.outputDist_map]
  have hmap : (((P₀.outputDist x y).map (· / 2)).toOuterMeasure
      {z | ¬ RelApprox (fun x y ↦ l1VecDist n k x y / 2) ε x y z}).toReal =
      ((P₀.outputDist x y).toOuterMeasure
        {dHat | ¬ RelApprox (fun x y ↦ l1VecDist n k x y / 2) ε x y (dHat / 2)}).toReal := by
    congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
  rw [hmap]
  have heq : {dHat : ℝ | ¬ RelApprox (fun x y ↦ l1VecDist n k x y / 2) ε x y (dHat / 2)} =
      {dHat : ℝ | ¬ L1VecApprox n k ε x y dHat} := by
    ext dHat
    simp only [Set.mem_ofPred_eq, l1VecApprox_iff, relApprox_iff]
    have hiff : ((1 - ε) * (l1VecDist n k x y / 2) ≤ dHat / 2 ∧
        dHat / 2 ≤ (1 + ε) * (l1VecDist n k x y / 2)) ↔
        ((1 - ε) * l1VecDist n k x y ≤ dHat ∧ dHat ≤ (1 + ε) * l1VecDist n k x y) := by
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    exact not_congr hiff
  rw [heq, ← QuantumSMPProtocol.failProb_eq]
  exact (QuantumSMPProtocol.solves_iff _ _ _).mp hsol x y

/-- **Corollary (Rescaled `[-M, M]^n` vectors, `main.tex:457`)**: scaling outputs by `M ≥ 1`
extends Theorem 4 to `k`-bit vectors in `[-M, M]^n` with identical qubit complexity. -/
theorem cor_l1vectors_rescaled {c₀ Ck γ : ℝ} (hc₀ : 0 < c₀) (hCk : 0 < Ck) (hγ0 : 0 < γ)
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → (k : ℝ) ≤ Ck * Real.log (n : ℝ) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → c₀ / Real.log (n : ℝ) ≤ ε →
          ∃ P : QuantumSMPProtocol (Fin n → Fin k → Bool) (Fin n → Fin k → Bool) ℝ,
            P.Solves (RelApprox (fun x y ↦ M * l1VecDist n k x y) ε) γ ∧
            (P.totalQubits : ℝ) ≤
              C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) / ε ^ 5 := by
  obtain ⟨C, hC, hthm⟩ := thm_l1vectors hc₀ hCk hγ0
  refine ⟨C, hC, fun n k hn hk hk_ub ε hε0 hε1 hε_lb ↦ ?_⟩
  obtain ⟨P₀, hsol, hcost⟩ := hthm n k hn hk hk_ub ε hε0 hε1 hε_lb
  have hMpos : 0 < M := by linarith
  refine ⟨P₀.map (M * ·), ?_, by simpa using hcost⟩
  rw [QuantumSMPProtocol.solves_iff]
  intro x y
  rw [QuantumSMPProtocol.failProb_eq, QuantumSMPProtocol.outputDist_map]
  have hmap : (((P₀.outputDist x y).map (M * ·)).toOuterMeasure
      {z | ¬ RelApprox (fun x y ↦ M * l1VecDist n k x y) ε x y z}).toReal =
      ((P₀.outputDist x y).toOuterMeasure
        {dHat | ¬ RelApprox (fun x y ↦ M * l1VecDist n k x y) ε x y (M * dHat)}).toReal := by
    congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
  rw [hmap]
  have heq : {dHat : ℝ | ¬ RelApprox (fun x y ↦ M * l1VecDist n k x y) ε x y (M * dHat)} =
      {dHat : ℝ | ¬ L1VecApprox n k ε x y dHat} := by
    ext dHat
    simp only [Set.mem_ofPred_eq, l1VecApprox_iff, relApprox_iff]
    have hiff : ((1 - ε) * (M * l1VecDist n k x y) ≤ M * dHat ∧
        M * dHat ≤ (1 + ε) * (M * l1VecDist n k x y)) ↔
        ((1 - ε) * l1VecDist n k x y ≤ dHat ∧ dHat ≤ (1 + ε) * l1VecDist n k x y) := by
      have h1 : (1 - ε) * (M * l1VecDist n k x y) = M * ((1 - ε) * l1VecDist n k x y) := by ring
      have h2 : (1 + ε) * (M * l1VecDist n k x y) = M * ((1 + ε) * l1VecDist n k x y) := by ring
      rw [h1, h2, mul_le_mul_iff_right₀ hMpos, mul_le_mul_iff_right₀ hMpos]
    exact not_congr hiff
  rw [heq, ← QuantumSMPProtocol.failProb_eq]
  exact (QuantumSMPProtocol.solves_iff _ _ _).mp hsol x y

end Papers.arxiv_1810_12808

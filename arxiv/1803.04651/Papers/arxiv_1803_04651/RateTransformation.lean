module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Ming
   Chen, "Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding
   Power", arXiv:1803.04651 (v1), https://arxiv.org/abs/1803.04651, DOI:
   https://doi.org/10.1109/LSP.2018.2817181. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1803_04651.SystemModel

/-!
# Rate-Domain Problem Transformation and Matrix Inversion for Downlink NOMA

This module formalizes Section III-A and Appendix A of Zhaohui Yang, Cunhua Pan, Wei Xu, and
Ming Chen, *Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding
Power* (`arXiv:1803.04651v1`), proving the upper-triangular matrix inversion, closed-form
rate-to-power recovery, transmit-power expansion, subcarrier $\ell_0$-norm invariance, and
objective equivalence underlying Theorem 1.

## Main declarations

- **Rate-domain optimization Problem (11)**:
  `Papers.arxiv_1803_04651.invGainTail`, `Papers.arxiv_1803_04651.rateTxTerm`,
  `Papers.arxiv_1803_04651.rateDecodingPower`, `Papers.arxiv_1803_04651.rateObjective`,
  `Papers.arxiv_1803_04651.IsRateFeasible`, `Papers.arxiv_1803_04651.IsRateOptimal`, and
  `Papers.arxiv_1803_04651.baseNoisePowerOffset`.
- **Appendix A matrix inversion and closed-form power recovery**:
  `Papers.arxiv_1803_04651.cumPower`, `Papers.arxiv_1803_04651.sicRate_linear_relation`,
  `Papers.arxiv_1803_04651.cumPower_recurrence`, `Papers.arxiv_1803_04651.upperRateMatrix`,
  `Papers.arxiv_1803_04651.upperRateMatrix_pow_entry`,
  `Papers.arxiv_1803_04651.upperRateMatrix_pow_eq_zero`,
  `Papers.arxiv_1803_04651.one_sub_upperRateMatrix_mul_geomSum`,
  `Papers.arxiv_1803_04651.cumPower_eq_geomSum_mul_rhs`,
  `Papers.arxiv_1803_04651.cumPowerFromRates`, `Papers.arxiv_1803_04651.powerFromRates`,
  `Papers.arxiv_1803_04651.powerFromRates_nonneg`,
  `Papers.arxiv_1803_04651.sicRate_powerFromRates`,
  `Papers.arxiv_1803_04651.powerFromRates_sicRate`,
  `Papers.arxiv_1803_04651.txPower_eq_rateTxTerm_sub_const`, and
  `Papers.arxiv_1803_04651.subcarrierL0_sicRate_eq`.
- **Objective equivalence**:
  `Papers.arxiv_1803_04651.totalPower_eq_rateObjective_sub_const`.

## Source correspondence

Corresponds to `noma_multiple_carriers_20180311_black.tex`
(`arXiv:1803.04651v1`, Section III-A & Appendix A):
- Section III-A (Problem (11) and Theorem 1, lines 232–255): rate-domain reformulation Problem (11)
  and Theorem 1.
- Appendix A (Eqs. (20)–(31), lines 507–733): cumulative tail power recurrence,
  nilpotent superdiagonal rate matrix $\pmb W_n$, Neumann-series inverse $(\pmb I - \pmb W_n)^{-1}$,
  closed-form power recovery, transmit-power expansion, and subcarrier $\ell_0$-norm invariance.
-/

public section

namespace Papers.arxiv_1803_04651

/-! ### 1. Rate-Domain Optimization Problem (11) -/

section RateProblem

/-- Reciprocal next-user channel gain `1 / H_{(m+1)n}` on subcarrier `n`, set to `0` at the
strongest user `m = M - 1` (`1 / H_{(M+1)n} = 0` in Theorem 1). -/
noncomputable def invGainTail {M N : ℕ} (H : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  if h : m.val + 1 < M then (H ⟨m.val + 1, h⟩ n)⁻¹ else 0

/-- Definitional formula for `invGainTail`. -/
theorem invGainTail_def {M N : ℕ} (H : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    invGainTail H m n = if h : m.val + 1 < M then (H ⟨m.val + 1, h⟩ n)⁻¹ else 0 := by
  rw [invGainTail]

/-- Value of `invGainTail` for a non-final user index `m.val + 1 < M`. -/
theorem invGainTail_of_lt {M N : ℕ} (H : Fin M → Fin N → ℝ) {m : Fin M} (hm : m.val + 1 < M)
    (n : Fin N) : invGainTail H m n = (H ⟨m.val + 1, hm⟩ n)⁻¹ := by
  rw [invGainTail_def]; split_ifs; rfl

/-- Boundary value `invGainTail H m n = 0` when `¬ (m.val + 1 < M)`. -/
theorem invGainTail_of_not_lt {M N : ℕ} (H : Fin M → Fin N → ℝ) {m : Fin M}
    (hm : ¬ m.val + 1 < M) (n : Fin N) : invGainTail H m n = 0 := by
  rw [invGainTail_def]; split_ifs; rfl

/-- Rate-domain transmit-power objective term
`∑_n ∑_m (σ² / H_{mn} - σ² / H_{(m+1)n}) 2^{∑_{s=1}^m r_{sn} / B}` in Problem (11) (Eq. (11a)).
-/
noncomputable def rateTxTerm {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (r : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ m : Fin M,
    (σSq / H m n - σSq * invGainTail H m n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)

/-- Definitional formula for `rateTxTerm`. -/
theorem rateTxTerm_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ) (r : Fin M → Fin N → ℝ) :
    rateTxTerm B σSq H r = ∑ n : Fin N, ∑ m : Fin M,
      (σSq / H m n - σSq * invGainTail H m n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B) := by
  rw [rateTxTerm]

/-- Rate-domain total decoding power `∑_n ∑_u ∑_{s ≤ u_n} λ_u r_{sn} ‖r_{u_n, n}‖₀` in
Problem (11) (Eq. (11a)). -/
noncomputable def rateDecodingPower {M N : ℕ} (rankOn : Fin N → Equiv.Perm (Fin M))
    (lam : Fin M → ℝ) (r : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
    lam u * r s n * scalarL0 (r (rankOn n u) n)

/-- Definitional formula for `rateDecodingPower`. -/
theorem rateDecodingPower_def {M N : ℕ} (rankOn : Fin N → Equiv.Perm (Fin M))
    (lam : Fin M → ℝ) (r : Fin M → Fin N → ℝ) :
    rateDecodingPower rankOn lam r = ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
      lam u * r s n * scalarL0 (r (rankOn n u) n) := by rw [rateDecodingPower]

/-- Rate-domain total objective function of Problem (11) (Eq. (11a)). -/
noncomputable def rateObjective {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (r : Fin M → Fin N → ℝ) : ℝ :=
  rateTxTerm B σSq H r + rateDecodingPower rankOn lam r

/-- Definitional formula for `rateObjective`. -/
theorem rateObjective_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (r : Fin M → Fin N → ℝ) :
    rateObjective B σSq H rankOn lam r =
      rateTxTerm B σSq H r + rateDecodingPower rankOn lam r := by rw [rateObjective]

/-- Feasibility predicate for the rate-domain optimization Problem (11) (Eqs. (11b)–(11c)):
nonnegativity `r ≥ 0`, linear per-user rate constraints `∑_n r_{u_n, n} = R_u`, and
per-subcarrier sparsity bounds `‖r_n‖₀ ≤ L`. -/
def IsRateFeasible {M N : ℕ} (rankOn : Fin N → Equiv.Perm (Fin M)) (R : Fin M → ℝ) (L : ℕ)
    (r : Fin M → Fin N → ℝ) : Prop :=
  (∀ m n, 0 ≤ r m n) ∧
    (∀ u : Fin M, ∑ n : Fin N, r (rankOn n u) n = R u) ∧
    (∀ n : Fin N, subcarrierL0 r n ≤ L)

/-- Characterization of `IsRateFeasible`. -/
theorem isRateFeasible_iff {M N : ℕ} (rankOn : Fin N → Equiv.Perm (Fin M)) (R : Fin M → ℝ)
    (L : ℕ) (r : Fin M → Fin N → ℝ) :
    IsRateFeasible rankOn R L r ↔
      (∀ m n, 0 ≤ r m n) ∧ (∀ u : Fin M, ∑ n : Fin N, r (rankOn n u) n = R u) ∧
        (∀ n : Fin N, subcarrierL0 r n ≤ L) := by rw [IsRateFeasible]

/-- Global optimality predicate for the rate-domain optimization Problem (11) (Eq. (11)). -/
def IsRateOptimal {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam R : Fin M → ℝ) (L : ℕ)
    (rStar : Fin M → Fin N → ℝ) : Prop :=
  IsRateFeasible rankOn R L rStar ∧
    ∀ r, IsRateFeasible rankOn R L r →
      rateObjective B σSq H rankOn lam rStar ≤ rateObjective B σSq H rankOn lam r

/-- Characterization of `IsRateOptimal`. -/
theorem isRateOptimal_iff {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam R : Fin M → ℝ) (L : ℕ)
    (rStar : Fin M → Fin N → ℝ) :
    IsRateOptimal B σSq H rankOn lam R L rStar ↔
      IsRateFeasible rankOn R L rStar ∧
        ∀ r, IsRateFeasible rankOn R L r →
          rateObjective B σSq H rankOn lam rStar ≤ rateObjective B σSq H rankOn lam r := by
  rw [IsRateOptimal]

/-- Constant additive noise-power offset `∑_n σ² / H_{1n}` (or `0` when `M = 0`) relating
transmit power and `rateTxTerm` in Eq. (30). -/
noncomputable def baseNoisePowerOffset {M N : ℕ} (σSq : ℝ) (H : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, if h : 0 < M then σSq / H ⟨0, h⟩ n else 0

/-- Definitional formula for `baseNoisePowerOffset`. -/
theorem baseNoisePowerOffset_def {M N : ℕ} (σSq : ℝ) (H : Fin M → Fin N → ℝ) :
    baseNoisePowerOffset σSq H =
      ∑ n : Fin N, if h : 0 < M then σSq / H ⟨0, h⟩ n else 0 := by rw [baseNoisePowerOffset]

end RateProblem

/-! ### 2. Appendix A Matrix Inversion and Closed-Form Power Recovery -/

section MatrixInversion

/-- Cumulative tail power `a_{mn} = ∑_{l=m}^M p_{ln}` on subcarrier `n` (Eq. (21)). -/
def cumPower {M N : ℕ} (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  ∑ l ∈ Finset.Ici m, p l n

/-- Definitional formula for `cumPower`. -/
theorem cumPower_def {M N : ℕ} (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    cumPower p m n = ∑ l ∈ Finset.Ici m, p l n := by rw [cumPower]

private theorem cumPower_eq_self_add_Ioi {M N : ℕ} (p : Fin M → Fin N → ℝ) (m : Fin M)
    (n : Fin N) : cumPower p m n = p m n + ∑ l ∈ Finset.Ioi m, p l n := by
  rw [cumPower_def]
  have hIci : Finset.Ici m = insert m (Finset.Ioi m) := by
    ext l; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi, le_iff_eq_or_lt, eq_comm]
  rw [hIci, Finset.sum_insert Finset.notMem_Ioi_self]

private theorem sum_Ioi_eq_tail_cumPower {M N : ℕ} (p : Fin M → Fin N → ℝ) (m : Fin M)
    (n : Fin N) :
    ∑ l ∈ Finset.Ioi m, p l n =
      if h : m.val + 1 < M then cumPower p ⟨m.val + 1, h⟩ n else 0 := by
  split_ifs with hm
  · rw [cumPower_def]; congr 1; ext l
    simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def]; omega
  · have hemp : Finset.Ioi m = ∅ := by
      ext l; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]; omega
    rw [hemp, Finset.sum_empty]

private theorem rpow_sicRate_div {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 ≤ H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    (2 : ℝ) ^ (sicRate B σSq H p m n / B) =
      1 + (H m n * p m n) / (H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq) := by
  rw [sicRate_def, mul_div_cancel_left₀ _ hB.ne']
  refine Real.rpow_logb zero_lt_two (by norm_num) ?_
  have hnum : 0 ≤ H m n * p m n := mul_nonneg (hH m n) (hp m n)
  have hsum : 0 ≤ ∑ l ∈ Finset.Ioi m, p l n := Finset.sum_nonneg fun l _ ↦ hp l n
  have hden : 0 < H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq := by nlinarith [hH m n]
  linarith [div_nonneg hnum hden.le]

/-- Linearized SIC rate-power relation (Eq. (20)):
`2^{r_{mn}/B} H_{mn} ∑_{l > m} p_{ln} + σ² (2^{r_{mn}/B} - 1) = H_{mn} ∑_{l ≥ m} p_{ln}`. -/
theorem sicRate_linear_relation {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 ≤ H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    (2 : ℝ) ^ (sicRate B σSq H p m n / B) * H m n * (∑ l ∈ Finset.Ioi m, p l n) +
      σSq * ((2 : ℝ) ^ (sicRate B σSq H p m n / B) - 1) =
    H m n * (∑ l ∈ Finset.Ici m, p l n) := by
  have hsum : 0 ≤ ∑ l ∈ Finset.Ioi m, p l n := Finset.sum_nonneg fun l _ ↦ hp l n
  have hden : H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq ≠ 0 := by nlinarith [hH m n]
  rw [rpow_sicRate_div hB hσ hH hp m n, ← cumPower_def, cumPower_eq_self_add_Ioi]
  field_simp; ring

/-- Cumulative tail power recurrence (Eq. (22)):
`a_{mn} = 2^{r_{mn}/B} a_{(m+1)n} + (σ² / H_{mn})(2^{r_{mn}/B} - 1)` with boundary `a_{Mn} = 0`. -/
theorem cumPower_recurrence {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    cumPower p m n =
      (2 : ℝ) ^ (sicRate B σSq H p m n / B) *
        (if h : m.val + 1 < M then cumPower p ⟨m.val + 1, h⟩ n else 0) +
      (σSq / H m n) * ((2 : ℝ) ^ (sicRate B σSq H p m n / B) - 1) := by
  have hlin := sicRate_linear_relation hB hσ (fun i j ↦ (hH i j).le) hp m n
  rw [← cumPower_def, sum_Ioi_eq_tail_cumPower] at hlin
  rw [eq_comm, ← mul_right_inj' (hH m n).ne']
  calc
    H m n *
        ((2 : ℝ) ^ (sicRate B σSq H p m n / B) *
            (if h : m.val + 1 < M then cumPower p ⟨m.val + 1, h⟩ n else 0) +
          (σSq / H m n) * ((2 : ℝ) ^ (sicRate B σSq H p m n / B) - 1)) =
      (2 : ℝ) ^ (sicRate B σSq H p m n / B) * H m n *
          (if h : m.val + 1 < M then cumPower p ⟨m.val + 1, h⟩ n else 0) +
        σSq * ((2 : ℝ) ^ (sicRate B σSq H p m n / B) - 1) := by
      simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hH m n).ne']; ring
    _ = H m n * cumPower p m n := hlin

/-- Strict superdiagonal transition matrix `W_n` of size `M × M` on subcarrier `n` with
`(W_n)_{i, i+1} = 2^{r_{in}/B}` and `0` elsewhere (Eq. (24)). -/
noncomputable def upperRateMatrix {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ) (n : Fin N) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦ if i.val + 1 = j.val then (2 : ℝ) ^ (r i n / B) else 0

/-- Definitional formula for `upperRateMatrix`. -/
theorem upperRateMatrix_def {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ) (n : Fin N) :
    upperRateMatrix B r n =
      Matrix.of fun i j : Fin M ↦ if i.val + 1 = j.val then (2 : ℝ) ^ (r i n / B) else 0 := by
  rw [upperRateMatrix]

/-- Entry evaluation lemma for `upperRateMatrix`. -/
@[simp]
theorem upperRateMatrix_apply {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ) (n : Fin N)
    (i j : Fin M) :
    upperRateMatrix B r n i j = if i.val + 1 = j.val then (2 : ℝ) ^ (r i n / B) else 0 := by
  rw [upperRateMatrix_def, Matrix.of_apply]

private theorem sum_Ico_insert_right {M : ℕ} (f : Fin M → ℝ) {i k j : Fin M}
    (hik : i.val ≤ k.val) (hkj : k.val + 1 = j.val) :
    ∑ s ∈ Finset.Ico i j, f s = f k + ∑ s ∈ Finset.Ico i k, f s := by
  have hIco : Finset.Ico i j = insert k (Finset.Ico i k) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
    omega
  rw [hIco, Finset.sum_insert (by simp)]

/-- Closed-form entry formula for powers `W_n^l` of `upperRateMatrix` (Appendix A, line 573):
`(W_n^l)_{ij} = 2^{(∑_{s ∈ [i, j)} r_{sn})/B}` when `i + l = j`, and `0` otherwise. -/
theorem upperRateMatrix_pow_entry {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ) (n : Fin N)
    (l : ℕ) (i j : Fin M) :
    (upperRateMatrix B r n ^ l) i j =
      if i.val + l = j.val then (2 : ℝ) ^ ((∑ s ∈ Finset.Ico i j, r s n) / B) else 0 := by
  induction l generalizing i j with
  | zero =>
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.one_apply, hij, ↓reduceIte, add_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hij).symm
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, upperRateMatrix_apply]
    by_cases hij : i.val + (l + 1) = j.val
    · let k : Fin M := ⟨i.val + l, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, Finset.sum_eq_single k]
      · have hik : i.val + l = k.val := rfl
        have hkj : k.val + 1 = j.val := by dsimp [k]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h, ite_eq_left_iff.mpr fun h ↦ absurd hkj h,
          sum_Ico_insert_right (fun s ↦ r s n) (by omega) hkj, add_div,
          add_comm (r k n / B), Real.rpow_add zero_lt_two]
      · intro x _ hxk
        have hxne : i.val + l ≠ x.val := fun h ↦ hxk (Fin.ext h.symm)
        simp [hxne]
      · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hix : i.val + l = x.val
      · have hxj : x.val + 1 ≠ j.val := by omega
        simp [hxj]
      · simp [hix]

/-- Nilpotency of `upperRateMatrix`: `W_n^M = 0` (Appendix A, line 573). -/
theorem upperRateMatrix_pow_eq_zero {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ) (n : Fin N) :
    upperRateMatrix B r n ^ M = 0 := by
  ext i j; rw [upperRateMatrix_pow_entry, Matrix.zero_apply, ite_eq_right_iff]; intro h; omega

/-- Matrix Neumann-series inversion identity `(I - W_n)(∑_{l < M} W_n^l) = I` (Eq. (27)). -/
theorem one_sub_upperRateMatrix_mul_geomSum {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ)
    (n : Fin N) :
    (1 - upperRateMatrix B r n) * (∑ l ∈ Finset.range M, upperRateMatrix B r n ^ l) = 1 := by
  rw [mul_neg_geom_sum, upperRateMatrix_pow_eq_zero, sub_zero]

private theorem geomSum_mul_one_sub_upperRateMatrix {M N : ℕ} (B : ℝ) (r : Fin M → Fin N → ℝ)
    (n : Fin N) :
    (∑ l ∈ Finset.range M, upperRateMatrix B r n ^ l) * (1 - upperRateMatrix B r n) = 1 := by
  rw [geom_sum_mul_neg, upperRateMatrix_pow_eq_zero, sub_zero]

/-- Matrix solution `a_n = (∑_{l < M} W_n^l) b_n` of `(I - W_n) a_n = b_n`
(Eqs. (25)–(26) and (28)). -/
theorem cumPower_eq_geomSum_mul_rhs {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n)
    (n : Fin N) :
    (fun m : Fin M ↦ cumPower p m n) =
      (∑ l ∈ Finset.range M, upperRateMatrix B (sicRate B σSq H p) n ^ l).mulVec
        (fun m : Fin M ↦
          (σSq / H m n) * ((2 : ℝ) ^ (sicRate B σSq H p m n / B) - 1)) := by
  have hsys :
      (1 - upperRateMatrix B (sicRate B σSq H p) n).mulVec (fun m : Fin M ↦ cumPower p m n) =
        fun m : Fin M ↦ (σSq / H m n) * ((2 : ℝ) ^ (sicRate B σSq H p m n / B) - 1) := by
    ext m
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
    simp_rw [upperRateMatrix_apply]
    have hsum :
        (∑ j : Fin M,
            (if m.val + 1 = j.val then (2 : ℝ) ^ (sicRate B σSq H p m n / B) else 0) *
              cumPower p j n) =
          (2 : ℝ) ^ (sicRate B σSq H p m n / B) *
            (if h : m.val + 1 < M then cumPower p ⟨m.val + 1, h⟩ n else 0) := by
      split_ifs with hm
      · let k : Fin M := ⟨m.val + 1, hm⟩
        rw [Finset.sum_eq_single k]
        · simp [k]
        · intro j _ hjk
          simp [show m.val + 1 ≠ j.val from fun h ↦ hjk (Fin.ext h.symm)]
        · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
      · rw [mul_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show m.val + 1 ≠ j.val by omega]
    rw [hsum, cumPower_recurrence hB hσ hH hp m n]; ring
  rw [← hsys, Matrix.mulVec_mulVec, geomSum_mul_one_sub_upperRateMatrix, Matrix.one_mulVec]

/-- Closed-form cumulative tail power `a_{mn}` recovered from rate allocation `r` (Eq. (29)). -/
noncomputable def cumPowerFromRates {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (r : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  ∑ l ∈ Finset.Ici m,
    (σSq / H l n) * ((2 : ℝ) ^ (r l n / B) - 1) * (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m l, r s n) / B)

/-- Definitional formula for `cumPowerFromRates`. -/
theorem cumPowerFromRates_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (r : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    cumPowerFromRates B σSq H r m n =
      ∑ l ∈ Finset.Ici m,
        (σSq / H l n) * ((2 : ℝ) ^ (r l n / B) - 1) *
          (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m l, r s n) / B) := by
  rw [cumPowerFromRates]

private theorem geomSum_mulVec_eq_cumPowerFromRates {M N : ℕ} (B σSq : ℝ)
    (H r : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    ((∑ l ∈ Finset.range M, upperRateMatrix B r n ^ l).mulVec
        (fun k : Fin M ↦ (σSq / H k n) * ((2 : ℝ) ^ (r k n / B) - 1))) m =
      cumPowerFromRates B σSq H r m n := by
  rw [Matrix.mulVec, dotProduct, cumPowerFromRates_def]
  simp_rw [Matrix.sum_apply, upperRateMatrix_pow_entry]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ m ≤ k)]
  have hzero :
      (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ ¬ m ≤ k),
          (∑ l ∈ Finset.range M,
              if m.val + l = k.val then (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m k, r s n) / B) else 0) *
            ((σSq / H k n) * ((2 : ℝ) ^ (r k n / B) - 1))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def] at hk
    have hinner :
        (∑ l ∈ Finset.range M,
            if m.val + l = k.val then (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m k, r s n) / B) else 0) =
          0 := Finset.sum_eq_zero fun l _ ↦ by simp [show m.val + l ≠ k.val by omega]
    rw [hinner, zero_mul]
  rw [hzero, add_zero,
    show Finset.univ.filter (fun k : Fin M ↦ m ≤ k) = Finset.Ici m by ext k; simp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_Ici, Fin.le_def] at hk
  have hinner :
      (∑ l ∈ Finset.range M,
          if m.val + l = k.val then (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m k, r s n) / B) else 0) =
        (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m k, r s n) / B) := by
    rw [Finset.sum_eq_single (k.val - m.val)]
    · simp [show m.val + (k.val - m.val) = k.val by omega]
    · intro l _ hl; simp [show m.val + l ≠ k.val by omega]
    · intro hmem; simp only [Finset.mem_range, not_lt] at hmem; omega
  rw [hinner]; ring

private theorem cumPower_eq_cumPowerFromRates {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    cumPower p m n = cumPowerFromRates B σSq H (sicRate B σSq H p) m n :=
  (congr_fun (cumPower_eq_geomSum_mul_rhs hB hσ hH hp n) m).trans
    (geomSum_mulVec_eq_cumPowerFromRates B σSq H (sicRate B σSq H p) m n)

private theorem cumPowerFromRates_recurrence {M N : ℕ} (B σSq : ℝ) (H r : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    cumPowerFromRates B σSq H r m n =
      (2 : ℝ) ^ (r m n / B) *
        (if h : m.val + 1 < M then cumPowerFromRates B σSq H r ⟨m.val + 1, h⟩ n else 0) +
      (σSq / H m n) * ((2 : ℝ) ^ (r m n / B) - 1) := by
  rw [cumPowerFromRates_def]
  have hIci : Finset.Ici m = insert m (Finset.Ioi m) := by
    ext l; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi, le_iff_eq_or_lt, eq_comm]
  rw [hIci, Finset.sum_insert Finset.notMem_Ioi_self, Finset.Ico_self, Finset.sum_empty,
    zero_div, Real.rpow_zero, mul_one, add_comm]
  congr 1
  split_ifs with hm
  · rw [cumPowerFromRates_def, Finset.mul_sum]
    have hIoi : Finset.Ioi m = Finset.Ici ⟨m.val + 1, hm⟩ := by
      ext l; simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def]; omega
    rw [hIoi]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_Ici, Fin.le_def] at hl
    have hIco : Finset.Ico m l = insert m (Finset.Ico ⟨m.val + 1, hm⟩ l) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hIco, Finset.sum_insert (by simp [Finset.mem_Ico, Fin.le_def]), add_div,
      Real.rpow_add zero_lt_two]
    ring
  · have hemp : Finset.Ioi m = ∅ := by
      ext l; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]; omega
    rw [hemp, Finset.sum_empty, mul_zero]

/-- Closed-form transmit power `p_{mn} = a_{mn} - a_{(m+1)n}` recovered from rate allocation `r`
(from Eqs. (21) and (29)). -/
noncomputable def powerFromRates {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (r : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  cumPowerFromRates B σSq H r m n -
    if h : m.val + 1 < M then cumPowerFromRates B σSq H r ⟨m.val + 1, h⟩ n else 0

/-- Definitional formula for `powerFromRates`. -/
theorem powerFromRates_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (r : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    powerFromRates B σSq H r m n =
      cumPowerFromRates B σSq H r m n -
        if h : m.val + 1 < M then cumPowerFromRates B σSq H r ⟨m.val + 1, h⟩ n else 0 := by
  rw [powerFromRates]

private theorem powerFromRates_factor {M N : ℕ} (B σSq : ℝ) (H r : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    powerFromRates B σSq H r m n =
      ((2 : ℝ) ^ (r m n / B) - 1) *
        ((if h : m.val + 1 < M then cumPowerFromRates B σSq H r ⟨m.val + 1, h⟩ n else 0) +
          σSq / H m n) := by
  rw [powerFromRates_def, cumPowerFromRates_recurrence]; ring

private theorem cumPowerFromRates_nonneg {M N : ℕ} {B σSq : ℝ} {H r : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hr : ∀ m n, 0 ≤ r m n)
    (m : Fin M) (n : Fin N) :
    0 ≤ cumPowerFromRates B σSq H r m n := by
  rw [cumPowerFromRates_def]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have hpow : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ (r l n / B) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (div_nonneg (hr l n) hB.le)
  exact mul_nonneg (mul_nonneg (div_nonneg hσ.le (hH l n).le) (by simpa using hpow))
    (Real.rpow_nonneg zero_le_two _)

/-- Nonnegativity of `powerFromRates` for nonnegative rates `r ≥ 0` under positive bandwidth,
noise variance, and channel gains. -/
theorem powerFromRates_nonneg {M N : ℕ} {B σSq : ℝ} {H r : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hr : ∀ m n, 0 ≤ r m n)
    (m : Fin M) (n : Fin N) :
    0 ≤ powerFromRates B σSq H r m n := by
  rw [powerFromRates_factor]
  have hpow : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ (r m n / B) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (div_nonneg (hr m n) hB.le)
  have htail :
      0 ≤ if h : m.val + 1 < M then cumPowerFromRates B σSq H r ⟨m.val + 1, h⟩ n else 0 := by
    split_ifs with hm
    · exact cumPowerFromRates_nonneg hB hσ hH hr ⟨m.val + 1, hm⟩ n
    · exact le_rfl
  exact mul_nonneg (by simpa using hpow) (add_nonneg htail (div_nonneg hσ.le (hH m n).le))

private theorem cumPower_powerFromRates {M N : ℕ} (B σSq : ℝ) (H r : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    cumPower (powerFromRates B σSq H r) m n = cumPowerFromRates B σSq H r m n := by
  suffices h : ∀ k : ℕ, ∀ (m : Fin M), M - m.val ≤ k →
      cumPower (powerFromRates B σSq H r) m n = cumPowerFromRates B σSq H r m n from
    h M m (Nat.sub_le M m.val)
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m _
    rw [cumPower_eq_self_add_Ioi, sum_Ioi_eq_tail_cumPower, powerFromRates_def]
    split_ifs with hlt
    · rw [ih ⟨m.val + 1, hlt⟩ (by dsimp; omega)]; ring
    · ring

/-- Right-inverse property: applying `sicRate` to `powerFromRates B σSq H r` recovers `r` for
nonnegative rates `r ≥ 0` under positive bandwidth, noise, and channel gains. -/
theorem sicRate_powerFromRates {M N : ℕ} {B σSq : ℝ} {H r : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hr : ∀ m n, 0 ≤ r m n) :
    sicRate B σSq H (powerFromRates B σSq H r) = r := by
  funext m n
  set tail : ℝ := if h : m.val + 1 < M then cumPowerFromRates B σSq H r ⟨m.val + 1, h⟩ n else 0
  have htail : (∑ l ∈ Finset.Ioi m, powerFromRates B σSq H r l n) = tail := by
    rw [sum_Ioi_eq_tail_cumPower]
    dsimp [tail]
    split_ifs with hm
    · exact cumPower_powerFromRates B σSq H r ⟨m.val + 1, hm⟩ n
    · rfl
  have hden : 0 < H m n * (∑ l ∈ Finset.Ioi m, powerFromRates B σSq H r l n) + σSq := by
    have hsum : 0 ≤ ∑ l ∈ Finset.Ioi m, powerFromRates B σSq H r l n :=
      Finset.sum_nonneg fun l _ ↦ powerFromRates_nonneg hB hσ hH hr l n
    nlinarith [hH m n]
  have harg :
      1 + (H m n * powerFromRates B σSq H r m n) /
          (H m n * (∑ l ∈ Finset.Ioi m, powerFromRates B σSq H r l n) + σSq) =
        (2 : ℝ) ^ (r m n / B) := by
    rw [powerFromRates_factor, htail]
    have hden' : H m n * tail + σSq ≠ 0 := by simpa [htail] using hden.ne'
    field_simp [hden', (hH m n).ne']; ring
  rw [sicRate_def, harg, Real.logb_rpow zero_lt_two (by norm_num), mul_div_cancel₀ _ hB.ne']

/-- Left-inverse property: applying `powerFromRates` to `sicRate B σSq H p` recovers `p` for
nonnegative powers `p ≥ 0` under positive bandwidth, noise, and channel gains. -/
theorem powerFromRates_sicRate {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n) :
    powerFromRates B σSq H (sicRate B σSq H p) = p := by
  funext m n
  rw [powerFromRates_def, ← cumPower_eq_cumPowerFromRates hB hσ hH hp m n]
  have htail :
      (if h : m.val + 1 < M then cumPowerFromRates B σSq H (sicRate B σSq H p) ⟨m.val + 1, h⟩ n
        else 0) =
      if h : m.val + 1 < M then cumPower p ⟨m.val + 1, h⟩ n else 0 := by
    split_ifs with hm
    · exact (cumPower_eq_cumPowerFromRates hB hσ hH hp ⟨m.val + 1, hm⟩ n).symm
    · rfl
  rw [htail, ← sum_Ioi_eq_tail_cumPower, cumPower_eq_self_add_Ioi]; ring

private theorem sum_powerFromRates_eq {M N : ℕ} (B σSq : ℝ) (H r : Fin M → Fin N → ℝ)
    (n : Fin N) :
    ∑ m : Fin M, powerFromRates B σSq H r m n =
      (∑ m : Fin M,
          (σSq / H m n - σSq * invGainTail H m n) *
            (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)) -
        (if h : 0 < M then σSq / H ⟨0, h⟩ n else 0) := by
  by_cases hM : 0 < M
  · let m0 : Fin M := ⟨0, hM⟩
    let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    have hoffset : (if h : 0 < M then σSq / H ⟨0, h⟩ n else 0) = σSq / H m0 n := by split_ifs; rfl
    rw [hoffset]
    have hIci0 : Finset.Ici m0 = Finset.univ := by ext m; simp [Fin.le_def, m0]
    have htele :
        ∑ m : Fin M, powerFromRates B σSq H r m n = cumPowerFromRates B σSq H r m0 n := by
      rw [← hIci0, ← cumPower_def, cumPower_powerFromRates]
    rw [htele, cumPowerFromRates_def, hIci0]
    have hterm :
        ∀ m : Fin M,
          (σSq / H m n) * ((2 : ℝ) ^ (r m n / B) - 1) *
              (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m0 m, r s n) / B) =
            (σSq / H m n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B) -
              (σSq / H m n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m0 m, r s n) / B) := by
      intro m
      have hIic : Finset.Iic m = insert m (Finset.Ico m0 m) := by
        ext s; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ico, Fin.le_def,
          Fin.lt_def, Fin.ext_iff, m0]; omega
      rw [hIic, Finset.sum_insert (by simp), add_div, Real.rpow_add zero_lt_two]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    suffices hshift :
        (∑ m : Fin M, (σSq / H m n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Ico m0 m, r s n) / B)) =
          σSq / H m0 n +
            ∑ m : Fin M,
              (σSq * invGainTail H m n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B) by
      rw [hshift]; ring
    conv_lhs =>
      rw [← Finset.insert_erase (Finset.mem_univ m0), Finset.sum_insert (Finset.notMem_erase m0 _)]
    conv_rhs =>
      rw [← Finset.insert_erase (Finset.mem_univ mLast),
        Finset.sum_insert (Finset.notMem_erase mLast _)]
    simp only [Finset.Ico_self, Finset.sum_empty, zero_div, Real.rpow_zero, mul_one]
    have hlast_zero :
        (σSq * invGainTail H mLast n) * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic mLast, r s n) / B) = 0 := by
      rw [invGainTail_of_not_lt H (by dsimp [mLast]; omega)]; ring
    rw [hlast_zero, zero_add]
    congr 1
    refine Finset.sum_bij'
      (fun (m : Fin M) (hm : m ∈ Finset.univ.erase m0) ↦ (⟨m.val - 1, by omega⟩ : Fin M))
      (fun (k : Fin M) (hk : k ∈ Finset.univ.erase mLast) ↦
        (⟨k.val + 1, by
          have hne : k.val ≠ M - 1 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
          omega⟩ : Fin M))
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      have hne : m.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hm (Fin.ext h)
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have hv : m.val - 1 = M - 1 := congrArg Fin.val h
      omega
    · intro k hk
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have hv : k.val + 1 = 0 := congrArg Fin.val h
      omega
    · intro m hm
      have hne : m.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hm (Fin.ext h)
      ext; dsimp; omega
    · intro k _
      ext; simp
    · intro m hm
      have hne : m.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hm (Fin.ext h)
      have hinv : invGainTail H ⟨m.val - 1, by omega⟩ n = (H m n)⁻¹ :=
        (invGainTail_of_lt H (m := ⟨m.val - 1, by omega⟩) (by dsimp; omega) n).trans
          (by congr 2; ext; dsimp; omega)
      have hIco : Finset.Ico m0 m = Finset.Iic ⟨m.val - 1, by omega⟩ := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_Iic, Fin.le_def, Fin.lt_def, m0]; omega
      rw [hinv, hIco, ← div_eq_mul_inv]
  · have hemp : (Finset.univ : Finset (Fin M)) = ∅ := by
      ext m; exact absurd m.isLt (by omega)
    simp [hemp, hM]

/-- Transmit power identity in terms of achievable rates (Eq. (30)):
`txPower p = rateTxTerm B σSq H (sicRate B σSq H p) - baseNoisePowerOffset σSq H`. -/
theorem txPower_eq_rateTxTerm_sub_const {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n) :
    txPower p = rateTxTerm B σSq H (sicRate B σSq H p) - baseNoisePowerOffset σSq H := by
  have hp_eq : p = powerFromRates B σSq H (sicRate B σSq H p) :=
    (powerFromRates_sicRate hB hσ hH hp).symm
  conv_lhs => rw [hp_eq]
  rw [txPower_def, rateTxTerm_def, baseNoisePowerOffset_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ sum_powerFromRates_eq B σSq H (sicRate B σSq H p) n

/-- Invariance of per-subcarrier $\ell_0$-norm under the power-to-rate transformation (Eq. (31)):
`‖r_n‖₀ = ‖p_n‖₀`. -/
theorem subcarrierL0_sicRate_eq {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n)
    (n : Fin N) :
    subcarrierL0 (sicRate B σSq H p) n = subcarrierL0 p n := by
  apply Nat.cast_injective (R := ℝ)
  rw [natCast_subcarrierL0_eq_sum_scalarL0, natCast_subcarrierL0_eq_sum_scalarL0]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hp0 : p m n = 0
  · simp [hp0]
  · have hr0 : sicRate B σSq H p m n ≠ 0 :=
      fun h ↦ hp0 ((sicRate_eq_zero_iff hB hσ hH hp m n).1 h)
    simp [hp0, hr0]

end MatrixInversion

/-! ### 3. Objective Equivalence -/

section ObjectiveEquivalence

/-- Total system power identity in terms of achievable rates (Eq. (11a)):
`totalPower B σSq H rankOn lam p =
  rateObjective B σSq H rankOn lam (sicRate B σSq H p) - baseNoisePowerOffset σSq H`. -/
theorem totalPower_eq_rateObjective_sub_const {M N : ℕ} {B σSq : ℝ} {H : Fin M → Fin N → ℝ}
    {rankOn : Fin N → Equiv.Perm (Fin M)} {lam : Fin M → ℝ} {p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n) :
    totalPower B σSq H rankOn lam p =
      rateObjective B σSq H rankOn lam (sicRate B σSq H p) - baseNoisePowerOffset σSq H := by
  rw [totalPower_eq_sum, rateObjective_def, rateTxTerm_def, rateDecodingPower_def,
    ← txPower_def, txPower_eq_rateTxTerm_sub_const hB hσ hH hp, rateTxTerm_def]
  have hdec :
      (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
          lam u * sicRate B σSq H p s n * scalarL0 (p (rankOn n u) n)) =
        ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
          lam u * sicRate B σSq H p s n * scalarL0 (sicRate B σSq H p (rankOn n u) n) := by
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hl0 : scalarL0 (p (rankOn n u) n) = scalarL0 (sicRate B σSq H p (rankOn n u) n) := by
      by_cases hp0 : p (rankOn n u) n = 0
      · simp [hp0]
      · have hr0 : sicRate B σSq H p (rankOn n u) n ≠ 0 :=
          fun h ↦ hp0 ((sicRate_eq_zero_iff hB hσ hH hp (rankOn n u) n).1 h)
        simp [hp0, hr0]
    simp_rw [hl0]
  rw [hdec]; ring

/-- Feasibility equivalence for nonnegative power vectors: `p` is feasible for Problem (10) if
and only if `sicRate B σSq H p` is feasible for Problem (11). -/
theorem isPowerFeasible_iff_isRateFeasible {M N : ℕ} {B σSq : ℝ} {H : Fin M → Fin N → ℝ}
    {rankOn : Fin N → Equiv.Perm (Fin M)} {R : Fin M → ℝ} {L : ℕ}
    {p : Fin M → Fin N → ℝ} (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n)
    (hp : ∀ m n, 0 ≤ p m n) :
    IsPowerFeasible B σSq H rankOn R L p ↔
      IsRateFeasible rankOn R L (sicRate B σSq H p) := by
  rw [isPowerFeasible_iff, isRateFeasible_iff]
  refine ⟨fun ⟨_, hrate, hl0⟩ ↦ ⟨fun m n ↦ sicRate_nonneg hB.le hσ (fun i j ↦ (hH i j).le) hp m n,
      fun u ↦ by simpa [userRate_def] using hrate u,
      fun n ↦ by simpa [subcarrierL0_sicRate_eq hB hσ hH hp n] using hl0 n⟩,
    fun ⟨_, hrate, hl0⟩ ↦ ⟨hp, fun u ↦ by simpa [userRate_def] using hrate u,
      fun n ↦ by simpa [subcarrierL0_sicRate_eq hB hσ hH hp n] using hl0 n⟩⟩

/-- Feasibility equivalence in the rate domain: `r` is feasible for Problem (11) if and only if
`powerFromRates B σSq H r` is feasible for Problem (10). -/
theorem isRateFeasible_iff_isPowerFeasible {M N : ℕ} {B σSq : ℝ} {H : Fin M → Fin N → ℝ}
    {rankOn : Fin N → Equiv.Perm (Fin M)} {R : Fin M → ℝ} {L : ℕ}
    {r : Fin M → Fin N → ℝ} (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n)
    (hr : ∀ m n, 0 ≤ r m n) :
    IsRateFeasible rankOn R L r ↔
      IsPowerFeasible B σSq H rankOn R L (powerFromRates B σSq H r) := by
  have hp : ∀ m n, 0 ≤ powerFromRates B σSq H r m n := powerFromRates_nonneg hB hσ hH hr
  rw [isPowerFeasible_iff_isRateFeasible hB hσ hH hp, sicRate_powerFromRates hB hσ hH hr]

/-- **Theorem 1** (Problem (11), lines 232–255): The power-domain total power minimization
Problem (10) (over `p ≥ 0`) and the rate-domain minimization Problem (11) (over `r ≥ 0`) are
equivalent under the mutual inverse mappings `p ↦ sicRate B σSq H p` and
`r ↦ powerFromRates B σSq H r`. -/
theorem theorem1_problem_equivalence {M N : ℕ} {B σSq : ℝ} {H : Fin M → Fin N → ℝ}
    {rankOn : Fin N → Equiv.Perm (Fin M)} {lam R : Fin M → ℝ} {L : ℕ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) :
    (∀ pStar, (∀ m n, 0 ≤ pStar m n) →
      (IsPowerOptimal B σSq H rankOn lam R L pStar ↔
        IsRateOptimal B σSq H rankOn lam R L (sicRate B σSq H pStar))) ∧
    (∀ rStar, (∀ m n, 0 ≤ rStar m n) →
      (IsRateOptimal B σSq H rankOn lam R L rStar ↔
        IsPowerOptimal B σSq H rankOn lam R L (powerFromRates B σSq H rStar))) := by
  refine ⟨fun pStar hpStar_nn ↦ ?_, fun rStar hrStar_nn ↦ ?_⟩
  · rw [isPowerOptimal_iff, isRateOptimal_iff]
    constructor
    · rintro ⟨hpStar, hmin⟩
      refine ⟨(isPowerFeasible_iff_isRateFeasible hB hσ hH hpStar_nn).1 hpStar, fun r hr ↦ ?_⟩
      have hp : IsPowerFeasible B σSq H rankOn R L (powerFromRates B σSq H r) :=
        (isRateFeasible_iff_isPowerFeasible hB hσ hH hr.1).1 hr
      have hp_nn : ∀ m n, 0 ≤ powerFromRates B σSq H r m n := (isPowerFeasible_iff.1 hp).1
      have hle := hmin (powerFromRates B σSq H r) hp
      rw [totalPower_eq_rateObjective_sub_const hB hσ hH hpStar_nn,
        totalPower_eq_rateObjective_sub_const hB hσ hH hp_nn,
        sicRate_powerFromRates hB hσ hH hr.1] at hle
      linarith
    · rintro ⟨hrStar, hmin⟩
      refine ⟨(isPowerFeasible_iff_isRateFeasible hB hσ hH hpStar_nn).2 hrStar, fun p hp ↦ ?_⟩
      have hp_nn : ∀ m n, 0 ≤ p m n := (isPowerFeasible_iff.1 hp).1
      have hr : IsRateFeasible rankOn R L (sicRate B σSq H p) :=
        (isPowerFeasible_iff_isRateFeasible hB hσ hH hp_nn).1 hp
      have hle := hmin (sicRate B σSq H p) hr
      rw [totalPower_eq_rateObjective_sub_const hB hσ hH hpStar_nn,
        totalPower_eq_rateObjective_sub_const hB hσ hH hp_nn]
      linarith
  · rw [isRateOptimal_iff, isPowerOptimal_iff]
    constructor
    · rintro ⟨hrStar, hmin⟩
      have hpStar_nn : ∀ m n, 0 ≤ powerFromRates B σSq H rStar m n :=
        powerFromRates_nonneg hB hσ hH hrStar_nn
      refine ⟨(isRateFeasible_iff_isPowerFeasible hB hσ hH hrStar_nn).1 hrStar, fun p hp ↦ ?_⟩
      have hp_nn : ∀ m n, 0 ≤ p m n := (isPowerFeasible_iff.1 hp).1
      have hr : IsRateFeasible rankOn R L (sicRate B σSq H p) :=
        (isPowerFeasible_iff_isRateFeasible hB hσ hH hp_nn).1 hp
      have hle := hmin (sicRate B σSq H p) hr
      rw [totalPower_eq_rateObjective_sub_const hB hσ hH hpStar_nn,
        totalPower_eq_rateObjective_sub_const hB hσ hH hp_nn,
        sicRate_powerFromRates hB hσ hH hrStar_nn]
      linarith
    · rintro ⟨hpStar, hmin⟩
      have hpStar_nn : ∀ m n, 0 ≤ powerFromRates B σSq H rStar m n :=
        (isPowerFeasible_iff.1 hpStar).1
      have hrStar : IsRateFeasible rankOn R L rStar :=
        (isRateFeasible_iff_isPowerFeasible hB hσ hH hrStar_nn).2 hpStar
      refine ⟨hrStar, fun r hr ↦ ?_⟩
      have hp : IsPowerFeasible B σSq H rankOn R L (powerFromRates B σSq H r) :=
        (isRateFeasible_iff_isPowerFeasible hB hσ hH hr.1).1 hr
      have hp_nn : ∀ m n, 0 ≤ powerFromRates B σSq H r m n := (isPowerFeasible_iff.1 hp).1
      have hle := hmin (powerFromRates B σSq H r) hp
      rw [totalPower_eq_rateObjective_sub_const hB hσ hH hpStar_nn,
        totalPower_eq_rateObjective_sub_const hB hσ hH hp_nn,
        sicRate_powerFromRates hB hσ hH hrStar_nn,
        sicRate_powerFromRates hB hσ hH hr.1] at hle
      linarith

end ObjectiveEquivalence

end Papers.arxiv_1803_04651

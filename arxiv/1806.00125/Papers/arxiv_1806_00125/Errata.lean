module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wei Shi, Cesar A. Uribe,
   Angelia Nedich, Anna Scaglione, "Accelerating Incremental Gradient Optimization with
   Curvature Information", arXiv:1806.00125v2, https://arxiv.org/abs/1806.00125. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00125.NonlinearRecurrences

/-!
# Formalization Notes: Counterexamples and Repaired Identities

This module provides self-contained Lean 4 counterexamples under standard Lean axioms for three
compiled-source discrepancies in `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), together with
the exact weighted double-sum reordering identity and sharp upper bound that repair the third item
(the repaired statements for the first two items are proved in
`Papers.arxiv_1806_00125.NonlinearRecurrences`).

All sequence indices use 0-based `ℕ` indexing (`R n` corresponds to `R^{(n+1)}` in the 1-based
indexing of the paper).

## Main declarations

* `not_unshifted_bound_at_zero`, `prop_gen_ciag_unshifted_exponent_counterexample`:
  counterexample to the unshifted exponent `⌈k / M⌉` in the 1-based statement of the direct
  delayed superlinear recurrence decay bound.
* `app_prop3_exact_init_divisor_M_counterexample`:
  counterexample showing that the exact-initialization auxiliary sequence (`Rbar 0 = R 0`) cannot
  in general satisfy the divisor-`M` block decay bound in the convolved delayed recurrence.
* `app_step3_aciag_sum_reordering_counterexample`,
  `app_step3_aciag_sum_reordering_counterexample_half`,
  `weighted_delayed_sum_reordering_eq`, `weighted_delayed_sum_reordering_le`:
  counterexample for every `ρ ∈ (0, 1)` to factoring `ρ ^ (k - r)` outside the reversed delayed
  double sum without the missing inverse power `(ρ ^ (ℓ - r))⁻¹`, together with the exact
  weighted reordering identity and its `(ρ ^ (K - 1))⁻¹`-scaled upper bound.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`):

* **Proposition 5(a) (line 1110)**: The 1-based statement writes
  `R^{(k)} ≤ δ^{⌈k / M⌉} R^{(1)}` for all `k ≥ 1` (in 0-based `n = k - 1`, exponent
  `natCeilDiv (n + 1) M`), which fails at `n = 0` whenever `R 0 > 0` and `δ < 1` (and for `M = 1`
  fails at every `n : ℕ`). Appendix C (Eq. (68), line 1692) derives the intended exponent
  `⌈(k - 1) / M⌉` (`natCeilDiv n M`), formalized in `ciag_nonlinear_recurrence_bound`.
* **Appendix G (lines 2269, 2281, 2354)**: With exact initial matching `Rbar 0 = R 0`
  (`aciagAuxSeq`), the delayed window `[ℓ - M, ℓ]` spans up to `M + 1` indices, so at `k = M`
  (`n = M + 1`) index `0` remains inside the window and the divisor-`M` bound
  `Rbar (k + 1) ≤ δ^{natCeilDiv (k + 1) M} * (b * Rbar 0)` fails (e.g., `M = 1`, `p = s_0 = 1/4`,
  `η_0 = 2`, `b = R 0 = 1` gives `R 2 = 3/8 > 1/4`). The sharp divisor `M + 1` bound for exact
  initialization is proved in `aciagAuxSeq_ge_and_le`, while the exact divisor `M` bound of
  Proposition 6 (Eq. (56)) is recovered by allowing a scaled initial value `Rbar 0 ≥ R 0` in
  `aciag_nonlinear_recurrence_exact_divisor`.
* **Appendix F (unnumbered display, lines 2105–2121)**: Reversing the geometrically weighted
  delayed double sum factors `ρ ^ (k - r)` outside the inner sum over
  `ℓ ∈ [r, min k (r + K - 1)]` without the weight ratio `(ρ ^ (ℓ - r))⁻¹ > 1`, yielding a strictly
  smaller expression for every `ρ ∈ (0, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_00125

/-! ### 1. Unshifted ceiling exponent in the direct delayed recurrence bound -/

/-- Whenever `0 < M`, `δ < 1`, and `0 < R 0`, the unshifted ceiling exponent `natCeilDiv 1 M = 1`
yields `δ ^ natCeilDiv 1 M * R 0 < R 0`, so the unshifted bound fails already at index `0`. -/
theorem not_unshifted_bound_at_zero {M : ℕ} {δ : ℝ} {R : ℕ → ℝ}
    (hM : 0 < M) (hδ1 : δ < 1) (hR0 : 0 < R 0) :
    δ ^ natCeilDiv 1 M * R 0 < R 0 := by
  have hceil : natCeilDiv 1 M = 1 := by
    apply le_antisymm
    · exact (natCeilDiv_le_iff hM).2 (by omega)
    · exact Nat.succ_le_of_lt ((lt_natCeilDiv_iff hM).2 (by omega))
  rw [hceil, pow_one]
  nlinarith

/-- Explicit counterexample satisfying all hypotheses of the direct delayed superlinear recurrence
for which the unshifted bound `R n ≤ δ ^ natCeilDiv (n + 1) M * R 0` fails strictly at every index
`n : ℕ`, while the shifted bound `R n ≤ δ ^ natCeilDiv n M * R 0` holds with equality. -/
theorem prop_gen_ciag_unshifted_exponent_counterexample :
    ∃ (J M : ℕ) (hM : 0 < M) (p δ : ℝ) (q η : Fin J → ℝ) (R : ℕ → ℝ),
      0 ≤ p ∧ p ≤ δ ∧ δ < 1 ∧
      (∀ j : Fin J, 0 ≤ q j) ∧ (∀ j : Fin J, 1 < η j) ∧
      (∀ n : ℕ, 0 ≤ R n) ∧
      (∀ n : ℕ,
        R (n + 1) ≤
          p * R n + ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) (n + 1 - M) n) ∧
      p + ∑ j : Fin J, q j * R 0 ^ (η j - 1) ≤ δ ∧
      (∀ n : ℕ, R n = δ ^ natCeilDiv n M * R 0) ∧
      (∀ n : ℕ, δ ^ natCeilDiv (n + 1) M * R 0 < R n) ∧
      ¬ (∀ n : ℕ, R n ≤ δ ^ natCeilDiv (n + 1) M * R 0) := by
  refine ⟨1, 1, by omega, 1 / 2, 1 / 2, fun _ ↦ 0, fun _ ↦ 2, fun n ↦ (1 / 2 : ℝ) ^ n,
    by norm_num, le_rfl, by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num,
    fun n ↦ pow_nonneg (by norm_num) n, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [Fin.sum_univ_one, zero_mul, add_zero, pow_succ']
    exact le_rfl
  · simp
  · intro n
    simp [natCeilDiv_one]
  · intro n
    dsimp only
    rw [natCeilDiv_one, pow_zero, mul_one, pow_succ']
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
    linarith
  · intro h
    have h0 := h 0
    dsimp only at h0
    rw [natCeilDiv_one, pow_one, pow_zero, mul_one] at h0
    norm_num at h0

/-! ### 2. Exact-initialization divisor-`M` bound for the convolved delayed recurrence -/

private lemma aciagAuxSeq_nonneg_local {p b r₀ : ℝ} {J M : ℕ} {s η : Fin J → ℝ}
    (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hs : ∀ j : Fin J, 0 ≤ s j) (hr₀ : 0 ≤ r₀) :
    ∀ n : ℕ, 0 ≤ aciagAuxSeq p b s η M r₀ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simpa [aciagAuxSeq_zero] using hr₀
    · rw [aciagAuxSeq_one]
      refine add_nonneg (mul_nonneg hp0 (mul_nonneg hb0 hr₀)) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (hs j) (Real.rpow_nonneg hr₀ _)
    · rw [aciagAuxSeq_add_two]
      have hk1 : 0 ≤ aciagAuxSeq p b s η M r₀ (k + 1) := ih (k + 1) (Nat.lt_succ_self (k + 1))
      refine add_nonneg (mul_nonneg hp0 hk1) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) ?_)
      exact windowMax_nonneg _ (Real.rpow_nonneg hk1 _)

/-- Explicit counterexample satisfying all hypotheses of the convolved delayed superlinear
recurrence with `M = 1`, `p = 1/4`, `b = 1`, `s_0 = 1/4`, `η_0 = 2`, `R 0 = 1`, and `δ = 1/2`,
for which `R 2 = 3/8 > 1/4 = δ ^ natCeilDiv 2 M * (b * R 0)`. Consequently, no majorant sequence
`Rbar` with exact initial matching `Rbar 0 = R 0` can satisfy the divisor-`M` decay bound. -/
theorem app_prop3_exact_init_divisor_M_counterexample :
    ∃ (J M : ℕ) (p b fBar : ℝ) (s η : Fin J → ℝ) (f : ℝ → ℝ) (R D : ℕ → ℝ),
      0 < M ∧ 0 < p ∧ 1 ≤ b ∧ 0 ≤ fBar ∧
      (∀ j : Fin J, 0 ≤ s j) ∧ (∀ j : Fin J, 1 < η j) ∧
      Monotone f ∧ (∀ n : ℕ, 0 ≤ R n) ∧ (∀ ℓ : ℕ, 0 ≤ D ℓ) ∧
      (∀ k : ℕ,
        R (k + 1) ≤
          p ^ (k + 1) * (b * R 0) +
            ∑ ℓ ∈ Finset.Icc 0 k,
              p ^ (k - ℓ) *
                ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                  (windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ)) ∧
      f (b * R 0) ≤ fBar ∧
      let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
      δ = 1 / 2 ∧
      δ < 1 ∧
      R 2 = 3 / 8 ∧
      δ ^ natCeilDiv 2 M * (b * R 0) = 1 / 4 ∧
      ¬ (∀ k : ℕ, R (k + 1) ≤ δ ^ natCeilDiv (k + 1) M * (b * R 0)) ∧
      ¬ (∃ Rbar : ℕ → ℝ,
          Rbar 0 = R 0 ∧
            (∀ n : ℕ, R n ≤ Rbar n) ∧
              ∀ k : ℕ, Rbar (k + 1) ≤ δ ^ natCeilDiv (k + 1) M * (b * Rbar 0)) := by
  let s : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let η : Fin 1 → ℝ := fun _ ↦ 2
  let R : ℕ → ℝ := aciagAuxSeq (1 / 4) 1 s η 1 1
  have hR0_eq : R 0 = 1 := aciagAuxSeq_zero (1 / 4) 1 s η 1 1
  have hR1_eq : R 1 = 1 / 2 := by
    dsimp only [R]
    rw [aciagAuxSeq_one, Fin.sum_univ_one]
    simp only [s, η, Real.one_rpow]
    norm_num
  have hwm01 : windowMax (fun q ↦ R q ^ (2 : ℝ)) 0 1 = 1 := by
    apply le_antisymm
    · rw [windowMax_le_iff]
      intro q _ hq
      have hq_cases : q = 0 ∨ q = 1 := by omega
      rcases hq_cases with rfl | rfl
      · rw [hR0_eq, Real.one_rpow]
      · rw [hR1_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
    · have hle := le_windowMax (R := fun q ↦ R q ^ (2 : ℝ)) (by omega : 0 ≤ 1)
        ⟨le_rfl, by omega⟩
      simpa [hR0_eq, Real.one_rpow] using hle
  have hR2_eq : R 2 = 3 / 8 := by
    change aciagAuxSeq (1 / 4) 1 s η 1 1 (0 + 2) = 3 / 8
    rw [aciagAuxSeq_add_two, Fin.sum_univ_one]
    change (1 / 4 : ℝ) * R 1 + (1 / 4 : ℝ) * windowMax (fun q ↦ R q ^ (2 : ℝ)) 0 1 = 3 / 8
    rw [hR1_eq, hwm01]
    norm_num
  have hδ_eq : (1 / 4 : ℝ) + ∑ j : Fin 1, s j * (1 * R 0) ^ (η j - 1) = 1 / 2 := by
    rw [Fin.sum_univ_one, hR0_eq]
    simp only [s, η, mul_one, Real.one_rpow]
    norm_num
  refine ⟨1, 1, 1 / 4, 1, 0, s, η, fun _ ↦ 0, R, fun _ ↦ 0,
    by omega, by norm_num, le_rfl, le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ _ ↦ le_rfl,
    aciagAuxSeq_nonneg_local (by norm_num) zero_le_one (fun _ ↦ by norm_num) zero_le_one,
    fun _ ↦ le_rfl, ?_, le_rfl, hδ_eq, ?_, hR2_eq, ?_, ?_, ?_⟩
  · intro k
    have hsum := aciagAuxSeq_succ_eq_sum (1 / 4) 1 s η 1 1 k
    simpa [R, hR0_eq] using hsum.le
  · rw [hδ_eq]
    norm_num
  · rw [hδ_eq, natCeilDiv_one, hR0_eq]
    norm_num
  · intro h
    have h1 := h 1
    rw [hδ_eq, natCeilDiv_one, hR0_eq, hR2_eq] at h1
    norm_num at h1
  · rintro ⟨Rbar, hinit, hdom, hdec⟩
    have h1 := hdec 1
    rw [hδ_eq, natCeilDiv_one, hinit, hR0_eq] at h1
    have hle : (3 / 8 : ℝ) ≤ Rbar 2 := hR2_eq ▸ hdom 2
    linarith [show (1 / 2 : ℝ) ^ 2 * (1 * 1) = 1 / 4 by norm_num]

/-! ### 3. Geometrically weighted delayed double-sum reordering -/

/-- Exact reordering identity for a geometrically weighted delayed double sum when `1 ≤ K`,
`ρ ≠ 0`, and `D 0 = 0`: factoring `ρ ^ (k - r)` outside the inner sum over
`ℓ ∈ Finset.Icc r (min k (r + K - 1))` requires the compensating weight factor
`(ρ ^ (ℓ - r))⁻¹` inside the inner sum. -/
theorem weighted_delayed_sum_reordering_eq {K k : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : ρ ≠ 0)
    (A : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (hD0 : D 0 = 0) :
    ∑ ℓ ∈ Finset.Icc 0 k,
        ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, A ℓ (j + 1) * D (j + 1) =
      ∑ r ∈ Finset.Icc 0 k,
        ρ ^ (k - r) *
          (∑ ℓ ∈ Finset.Icc r (min k (r + K - 1)), (ρ ^ (ℓ - r))⁻¹ * A ℓ r) * D r := by
  have hlhs :
      ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, A ℓ (j + 1) * D (j + 1) =
        ∑ ℓ ∈ Finset.Icc 0 k, ∑ r ∈ Finset.Icc 0 k,
          if ℓ - K + 1 ≤ r ∧ r ≤ ℓ then ρ ^ (k - ℓ) * A ℓ r * D r else 0 := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
    rw [Finset.mul_sum]
    have hshift :
        ∑ j ∈ Finset.Ico (ℓ - K) ℓ, ρ ^ (k - ℓ) * (A ℓ (j + 1) * D (j + 1)) =
          ∑ r ∈ Finset.Icc (ℓ - K + 1) ℓ, ρ ^ (k - ℓ) * A ℓ r * D r := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        refine ⟨r - 1, Finset.mem_Ico.2 (by omega), by omega⟩
      · intro j _
        ring
    rw [hshift, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := (Finset.mem_Icc.1 hr).2
  rcases r with _ | r'
  · rw [hD0, mul_zero]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    simp
  · rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    have hset :
        (Finset.Icc 0 k).filter (fun ℓ ↦ ℓ - K + 1 ≤ r' + 1 ∧ r' + 1 ≤ ℓ) =
          Finset.Icc (r' + 1) (min k (r' + 1 + K - 1)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_lo : r' + 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    have hℓ_hi : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2.trans (min_le_left _ _)
    have hpow : ρ ^ (k - (r' + 1)) * (ρ ^ (ℓ - (r' + 1)))⁻¹ = ρ ^ (k - ℓ) := by
      have hexp : k - (r' + 1) = (k - ℓ) + (ℓ - (r' + 1)) := by omega
      rw [hexp, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ), mul_one]
    calc
      ρ ^ (k - ℓ) * A ℓ (r' + 1) * D (r' + 1)
          = (ρ ^ (k - (r' + 1)) * (ρ ^ (ℓ - (r' + 1)))⁻¹) * A ℓ (r' + 1) * D (r' + 1) := by
            rw [hpow]
      _ = ρ ^ (k - (r' + 1)) * ((ρ ^ (ℓ - (r' + 1)))⁻¹ * A ℓ (r' + 1)) * D (r' + 1) := by
            ring

/-- Sharp upper bound on the reordered geometrically weighted delayed double sum when `0 < ρ ≤ 1`,
`1 ≤ K`, `A ≥ 0`, `D ≥ 0`, and `D 0 = 0`, bounding each inverse power `(ρ ^ (ℓ - r))⁻¹` by
`(ρ ^ (K - 1))⁻¹`. -/
theorem weighted_delayed_sum_reordering_le {K k : ℕ} (hK : 1 ≤ K) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {A : ℕ → ℕ → ℝ} {D : ℕ → ℝ}
    (hA : ∀ ℓ r, 0 ≤ A ℓ r) (hD : ∀ r, 0 ≤ D r) (hD0 : D 0 = 0) :
    ∑ ℓ ∈ Finset.Icc 0 k,
        ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, A ℓ (j + 1) * D (j + 1) ≤
      ∑ r ∈ Finset.Icc 0 k,
        ρ ^ (k - r) *
          ((ρ ^ (K - 1))⁻¹ * ∑ ℓ ∈ Finset.Icc r (min k (r + K - 1)), A ℓ r) * D r := by
  rw [weighted_delayed_sum_reordering_eq hK hρ0.ne' A D hD0]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le _)) (hD r)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  have hℓ_bounds := Finset.mem_Icc.1 hℓ
  have hdiff_le : ℓ - r ≤ K - 1 := by
    have hhi : ℓ ≤ r + K - 1 := hℓ_bounds.2.trans (min_le_right _ _)
    omega
  have hpow_le : ρ ^ (K - 1) ≤ ρ ^ (ℓ - r) := pow_le_pow_of_le_one hρ0.le hρ1 hdiff_le
  have hinv_le : (ρ ^ (ℓ - r))⁻¹ ≤ (ρ ^ (K - 1))⁻¹ :=
    (inv_le_inv₀ (pow_pos hρ0 _) (pow_pos hρ0 _)).2 hpow_le
  exact mul_le_mul_of_nonneg_right hinv_le (hA ℓ r)

/-- Counterexample for every `ρ ∈ (0, 1)` showing that omitting the inverse weight ratio
`(ρ ^ (ℓ - r))⁻¹` in the reversed geometrically weighted delayed double sum produces a strictly
smaller quantity even when `1 ≤ K`, `0 ≤ A`, `0 ≤ D`, and `D 0 = 0`. -/
theorem app_step3_aciag_sum_reordering_counterexample {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (K k : ℕ) (A : ℕ → ℕ → ℝ) (D : ℕ → ℝ),
      1 ≤ K ∧ (∀ ℓ r, 0 ≤ A ℓ r) ∧ (∀ r, 0 ≤ D r) ∧ D 0 = 0 ∧
      0 < ∑ r ∈ Finset.Icc 0 k,
          ρ ^ (k - r) * (∑ ℓ ∈ Finset.Icc r (min k (r + K - 1)), A ℓ r) * D r ∧
      ∑ r ∈ Finset.Icc 0 k,
          ρ ^ (k - r) * (∑ ℓ ∈ Finset.Icc r (min k (r + K - 1)), A ℓ r) * D r <
        ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, A ℓ (j + 1) * D (j + 1) := by
  let A : ℕ → ℕ → ℝ := fun _ _ ↦ 1
  let D : ℕ → ℝ := fun r ↦ if r = 1 then 1 else 0
  have hIcc02 : Finset.Icc 0 2 = {0, 1, 2} := by decide
  have hlhs :
      ∑ ℓ ∈ Finset.Icc 0 2,
          ρ ^ (2 - ℓ) * ∑ j ∈ Finset.Ico (ℓ - 2) ℓ, A ℓ (j + 1) * D (j + 1) = ρ + 1 := by
    rw [hIcc02]
    simp [A, D]
  have hrhs :
      ∑ r ∈ Finset.Icc 0 2,
          ρ ^ (2 - r) * (∑ ℓ ∈ Finset.Icc r (min 2 (r + 2 - 1)), A ℓ r) * D r = 2 * ρ := by
    rw [hIcc02]
    simp [A, D]
    ring
  refine ⟨2, 2, A, D, by omega, fun _ _ ↦ zero_le_one, fun r ↦ ?_, by simp [D], ?_, ?_⟩
  · dsimp only [D]
    split_ifs <;> norm_num
  · rw [hrhs]
    linarith
  · rw [hlhs, hrhs]
    linarith

/-- Concrete numerical instance of `app_step3_aciag_sum_reordering_counterexample` at `ρ = 1/2`,
`K = 2`, `k = 2`, `A ≡ 1`, and `D = 1_{r=1}`, where the original sum equals `3/2` while the
unweighted reordered expression equals `1`. -/
theorem app_step3_aciag_sum_reordering_counterexample_half :
    let ρ : ℝ := 1 / 2
    let A : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let D : ℕ → ℝ := fun r ↦ if r = 1 then 1 else 0
    (∑ ℓ ∈ Finset.Icc 0 2,
        ρ ^ (2 - ℓ) * ∑ j ∈ Finset.Ico (ℓ - 2) ℓ, A ℓ (j + 1) * D (j + 1) = 3 / 2) ∧
      (∑ r ∈ Finset.Icc 0 2,
        ρ ^ (2 - r) * (∑ ℓ ∈ Finset.Icc r (min 2 (r + 2 - 1)), A ℓ r) * D r = 1) := by
  have hIcc02 : Finset.Icc 0 2 = {0, 1, 2} := by decide
  constructor
  · rw [hIcc02]
    simp
    norm_num
  · rw [hIcc02]
    simp

end Papers.arxiv_1806_00125

end

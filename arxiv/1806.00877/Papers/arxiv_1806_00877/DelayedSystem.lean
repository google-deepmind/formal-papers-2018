module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Zhuoran Yang, Zhaoran Wang,
   Mingyi Hong, "Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual
   Optimization", arXiv:1806.00877 (v4), https://arxiv.org/abs/1806.00877. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Delayed Vector Inequality Systems and the `3 × 3` Lyapunov Delay Matrix (`arXiv:1806.00877v4`)

Formalizes Appendix A.1 of `arXiv:1806.00877v4`, proved under
standard Lean axioms:

1. **Delayed vector inequality system (Lemma 2, Eq. (A.35))**: defines the
   componentwise sliding-window maximum `delayedWindowMax`, proves block-wise linear convergence
   with exponent `Nat.ceil (((t : ℝ) - 1) / M)` for primitive matrices with `perronRoot Q < 1`
   (`delayed_matrix_ineq_linear_convergence`), and derives geometric decay at rate
   `(perronRoot Q) ^ (1 / M)` (`delayed_matrix_ineq_rpow_decay`).
2. **Coupled `3 × 3` Lyapunov delay matrix (Lemma 3, Eq. (A.34))**: defines
   `lyapunovDelayMatrix` and its coefficient functions `delayCoeff1`–`delayCoeff6` with the
   repaired dual step-size scaling (`β` vs `1/β`), `UinvNorm` vs `Unorm` in entry `(0, 1)`, and
   `ρ * (1 + λ) / M` vs `2 * (1 + λ) / M` in entry `(2, 1)`. Proves unconditional positivity
   of `Q ^ 4` (for `γ * α < 1`) and `Q ^ 5` (for `γ * α ≤ 1`), primitivity and irreducibility,
   together with the counterexample `Q^2 1 2 = 0` at `λ = 0, ρ = 0`.
3. **Characteristic polynomial & spectral radius bounds**: proves the exact factorization
   `lyapunovDelayMatrix_charpoly_eval`, positivity of `(Q.charpoly).eval σ` above `sigmaStar`,
   the bound `perronRoot Q ≤ sigmaStar`, existence of `γ_max > 0` giving `perronRoot Q < 1`,
   and the geometric-graph asymptotic rate `perronRoot Q ≤ 1 - cσ / max(N^2, M^2)` when
   `γ = cγ / max(N^2, M^2)` and `λ ≤ 1 - c / N`.

## Main declarations

- `Papers.arxiv_1806_00877.delayedWindowMax`,
  `Papers.arxiv_1806_00877.delayed_matrix_ineq_linear_convergence`,
  `Papers.arxiv_1806_00877.delayed_matrix_ineq_rpow_decay`
- `Papers.arxiv_1806_00877.delayCoeff1`–`delayCoeff6`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_pow_four_pos`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_pow_five_pos`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_isPrimitive`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_isIrreducible`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_pow_two_not_pos_of_zero`
- `Papers.arxiv_1806_00877.sigmaBar`, `Papers.arxiv_1806_00877.sigmaStar`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_charpoly_eval`,
  `Papers.arxiv_1806_00877.lyapunovDelayMatrix_charpoly_eval_pos_of_lt`,
  `Papers.arxiv_1806_00877.perronRoot_lyapunovDelayMatrix_le_sigmaStar`,
  `Papers.arxiv_1806_00877.exists_stepsize_perronRoot_lt_one`,
  `Papers.arxiv_1806_00877.perronRoot_le_one_sub_of_geometric`

## Source correspondence

- `append_betterProof_typo.tex` (Appendix A.1): Lemma 2,
  Eq. (A.35), Lemma 3, Eq. (A.34), Eq. (A.43).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4`.
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix

/-! ### 1. Delayed Vector Inequality System (Lemma 2) -/

/-- Componentwise sliding-window maximum `max_{max(t + 1 - M, 1) ≤ q ≤ t} e q i` over a
delay window of length `M` (set to `0` unless `1 ≤ t` and `1 ≤ M`). -/
noncomputable def delayedWindowMax {n : ℕ} (e : ℕ → Fin n → ℝ) (M t : ℕ) (i : Fin n) : ℝ :=
  if h : 1 ≤ t ∧ 1 ≤ M then
    (Finset.Icc (max (t + 1 - M) 1) t).sup'
      ⟨t, Finset.mem_Icc.mpr ⟨max_le (by omega) h.1, le_rfl⟩⟩ (fun q ↦ e q i)
  else 0

theorem delayedWindowMax_def {n : ℕ} (e : ℕ → Fin n → ℝ) (M t : ℕ) (i : Fin n) :
    delayedWindowMax e M t i =
      if h : 1 ≤ t ∧ 1 ≤ M then
        (Finset.Icc (max (t + 1 - M) 1) t).sup'
          ⟨t, Finset.mem_Icc.mpr ⟨max_le (by omega) h.1, le_rfl⟩⟩ (fun q ↦ e q i)
      else 0 := by rfl

theorem delayedWindowMax_eq_sup' {n : ℕ} (e : ℕ → Fin n → ℝ) {M t : ℕ}
    (ht : 1 ≤ t) (hM : 1 ≤ M) (i : Fin n) :
    delayedWindowMax e M t i =
      (Finset.Icc (max (t + 1 - M) 1) t).sup'
        ⟨t, Finset.mem_Icc.mpr ⟨max_le (by omega) ht, le_rfl⟩⟩ (fun q ↦ e q i) := by
  simp only [delayedWindowMax_def, dite_eq_left (And.intro ht hM)]

theorem delayedWindowMax_of_not {n : ℕ} (e : ℕ → Fin n → ℝ) {M t : ℕ}
    (h : ¬ (1 ≤ t ∧ 1 ≤ M)) (i : Fin n) :
    delayedWindowMax e M t i = 0 := by
  simp only [delayedWindowMax_def, dite_eq_right h]

theorem le_delayedWindowMax {n : ℕ} (e : ℕ → Fin n → ℝ) {M t q : ℕ}
    (ht : 1 ≤ t) (hM : 1 ≤ M) (hq_lo : max (t + 1 - M) 1 ≤ q) (hq_hi : q ≤ t) (i : Fin n) :
    e q i ≤ delayedWindowMax e M t i := by
  rw [delayedWindowMax_eq_sup' e ht hM i]
  exact Finset.le_sup' (fun k ↦ e k i) (Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩)

theorem delayedWindowMax_le_of_forall {n : ℕ} (e : ℕ → Fin n → ℝ) {M t : ℕ}
    (ht : 1 ≤ t) (hM : 1 ≤ M) {i : Fin n} {b : ℝ}
    (hb : ∀ q, max (t + 1 - M) 1 ≤ q → q ≤ t → e q i ≤ b) :
    delayedWindowMax e M t i ≤ b := by
  rw [delayedWindowMax_eq_sup' e ht hM i]
  exact Finset.sup'_le _ _ fun q hq ↦ hb q (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2

theorem delayedWindowMax_nonneg {n : ℕ} (e : ℕ → Fin n → ℝ)
    (he : ∀ q, 1 ≤ q → ∀ i, 0 ≤ e q i) (M t : ℕ) (i : Fin n) :
    0 ≤ delayedWindowMax e M t i := by
  by_cases h : 1 ≤ t ∧ 1 ≤ M
  · exact (he t h.1 i).trans (le_delayedWindowMax e h.1 h.2 (max_le (by omega) h.1) le_rfl i)
  · rw [delayedWindowMax_of_not e h i]

theorem delayedWindowMax_two_mul_add_one_eq_sup' {n : ℕ} (e : ℕ → Fin n → ℝ) {M t : ℕ}
    (ht : 1 ≤ t) (i : Fin n) :
    delayedWindowMax e (2 * M + 1) t i =
      (Finset.Icc (max (t - 2 * M) 1) t).sup'
        ⟨t, Finset.mem_Icc.mpr ⟨max_le (Nat.sub_le t (2 * M)) ht, le_rfl⟩⟩ (fun q ↦ e q i) := by
  have hlo : max (t + 1 - (2 * M + 1)) 1 = max (t - 2 * M) 1 := by omega
  rw [delayedWindowMax_eq_sup' e ht (by omega) i]
  simp_rw [hlo]

/-- **Lemma 2 (Eq. (A.35))**: if `Q` is primitive with
`perronRoot Q < 1` and a nonnegative sequence `e : ℕ → Fin n → ℝ` satisfies
`e (t + 1) i ≤ ∑ j, Q i j * delayedWindowMax e M t j` for all `t ≥ 1`, then `e t i` converges
linearly at rate `perronRoot Q ^ Nat.ceil (((t : ℝ) - 1) / M)` along the positive right Perron
eigenvector `u` of `Q`. -/
theorem delayed_matrix_ineq_linear_convergence {n M : ℕ} [NeZero n] (hM : 1 ≤ M)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsPrimitive) (hρ : Matrix.perronRoot Q < 1)
    {e : ℕ → Fin n → ℝ} (he_nn : ∀ t, 1 ≤ t → ∀ i, 0 ≤ e t i)
    (hrec : ∀ t, 1 ≤ t → ∀ i, e (t + 1) i ≤ ∑ j, Q i j * delayedWindowMax e M t j) :
    ∃ (u : Fin n → ℝ) (C₁ : ℝ), (∀ i, 0 < u i) ∧
      Q *ᵥ u = Matrix.perronRoot Q • u ∧ 0 ≤ C₁ ∧
      ∀ t, 1 ≤ t → ∀ i,
        e t i ≤ Matrix.perronRoot Q ^ Nat.ceil (((t : ℝ) - 1) / (M : ℝ)) * C₁ * u i := by
  obtain ⟨u, _, hρ_pos, hu_pos, _, _, hQu, _, _⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hQ
  set ρ : ℝ := Matrix.perronRoot Q
  set C₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ e 1 i / u i)
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h0 : 0 ≤ e 1 0 / u 0 := div_nonneg (he_nn 1 le_rfl 0) (hu_pos 0).le
    exact h0.trans (Finset.le_sup' (fun i ↦ e 1 i / u i) (Finset.mem_univ (0 : Fin n)))
  have hbase : ∀ i, e 1 i ≤ C₁ * u i := fun i ↦
    (div_le_iff₀ (hu_pos i)).mp (Finset.le_sup' (fun j ↦ e 1 j / u j) (Finset.mem_univ i))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmain : ∀ t : ℕ, 1 ≤ t → ∀ i,
      e t i ≤ ρ ^ Nat.ceil (((t : ℝ) - 1) / (M : ℝ)) * C₁ * u i := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht i
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · simp only [Nat.cast_one, sub_self, zero_div, Nat.ceil_zero, pow_zero, one_mul]
        exact hbase i
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        have hs : 1 ≤ s := by omega
        set k : ℕ := Nat.ceil (((s : ℝ) + 1 - 1) / (M : ℝ))
        have hk_eq : k = Nat.ceil ((s : ℝ) / (M : ℝ)) := by simp [k]
        have hs_div_pos : (0 : ℝ) < (s : ℝ) / (M : ℝ) := div_pos (by positivity) hM_pos
        have hk_pos : 1 ≤ k := by rw [hk_eq, Nat.one_le_ceil_iff]; exact hs_div_pos
        set m : ℕ := k - 1
        have hk_succ : k = m + 1 := by omega
        have hm_lt : (m : ℝ) < (s : ℝ) / (M : ℝ) := by
          rw [← Nat.add_one_le_ceil_iff, ← hk_succ, ← hk_eq]
        have hmM_lt : m * M < s := by
          have hmul : (m : ℝ) * (M : ℝ) < (s : ℝ) := (lt_div_iff₀ hM_pos).mp hm_lt
          exact_mod_cast hmul
        have hwin_le : ∀ j, delayedWindowMax e M s j ≤ ρ ^ m * C₁ * u j := by
          intro j
          refine delayedWindowMax_le_of_forall e hs hM fun q hq_lo hq_hi ↦ ?_
          have hq_ge1 : 1 ≤ q := le_trans (le_max_right _ _) hq_lo
          have hq_lt : q < s + 1 := Nat.lt_succ_of_le hq_hi
          have hq_ih := ih q hq_lt hq_ge1 j
          have hm_le_ceil : m ≤ Nat.ceil (((q : ℝ) - 1) / (M : ℝ)) := by
            rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
            · rw [hm0]; exact Nat.zero_le _
            · set m' : ℕ := m - 1
              have hm_succ : m = m' + 1 := by omega
              rw [hm_succ, Nat.add_one_le_ceil_iff]
              have hs_ge : (m' + 1) * M + 1 ≤ s := by
                rw [← hm_succ]
                exact hmM_lt
              have hq_ge_lo : s + 1 - M ≤ q := le_trans (le_max_left _ _) hq_lo
              have hmul_eq : (m' + 1) * M = m' * M + M := by ring
              have hq_ge_m : m' * M + 2 ≤ q := by omega
              have hm'_mul : (m' : ℝ) * (M : ℝ) < (q : ℝ) - 1 := by
                have hnat : m' * M + 1 < q := by omega
                have hcast : ((m' * M + 1 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hnat
                push_cast at hcast
                linarith
              exact (lt_div_iff₀ hM_pos).mpr hm'_mul
          have hpow_le : ρ ^ Nat.ceil (((q : ℝ) - 1) / (M : ℝ)) ≤ ρ ^ m :=
            pow_le_pow_of_le_one hρ_pos.le hρ.le hm_le_ceil
          have hcoeff : 0 ≤ C₁ * u j := mul_nonneg hC₁_nonneg (hu_pos j).le
          calc e q j ≤ ρ ^ Nat.ceil (((q : ℝ) - 1) / (M : ℝ)) * C₁ * u j := hq_ih
            _ = ρ ^ Nat.ceil (((q : ℝ) - 1) / (M : ℝ)) * (C₁ * u j) := by ring
            _ ≤ ρ ^ m * (C₁ * u j) := mul_le_mul_of_nonneg_right hpow_le hcoeff
            _ = ρ ^ m * C₁ * u j := by ring
        calc e (s + 1) i ≤ ∑ j, Q i j * delayedWindowMax e M s j := hrec s hs i
          _ ≤ ∑ j, Q i j * (ρ ^ m * C₁ * u j) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hwin_le j) (hQ.nonneg i j)
          _ = ρ ^ m * C₁ * (∑ j, Q i j * u j) := by
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ρ ^ m * C₁ * (ρ * u i) := by
              have hrow : (Q *ᵥ u) i = ρ * u i := by rw [hQu]; rfl
              simpa [Matrix.mulVec, dotProduct] using congrArg (fun x ↦ ρ ^ m * C₁ * x) hrow
          _ = ρ ^ k * C₁ * u i := by rw [hk_succ, pow_succ]; ring
          _ = ρ ^ Nat.ceil ((((s + 1 : ℕ) : ℝ) - 1) / (M : ℝ)) * C₁ * u i := by
              push_cast; rfl
  exact ⟨u, C₁, hu_pos, hQu, hC₁_nonneg, hmain⟩

/-- Corollary of `delayed_matrix_ineq_linear_convergence`: geometric decay at rate
`perronRoot Q ^ ((1 : ℝ) / M) ∈ (0, 1)` for all `t ≥ 1`. -/
theorem delayed_matrix_ineq_rpow_decay {n M : ℕ} [NeZero n] (hM : 1 ≤ M)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsPrimitive) (hρ : Matrix.perronRoot Q < 1)
    {e : ℕ → Fin n → ℝ} (he_nn : ∀ t, 1 ≤ t → ∀ i, 0 ≤ e t i)
    (hrec : ∀ t, 1 ≤ t → ∀ i, e (t + 1) i ≤ ∑ j, Q i j * delayedWindowMax e M t j) :
    0 < Matrix.perronRoot Q ^ ((1 : ℝ) / (M : ℝ)) ∧
      Matrix.perronRoot Q ^ ((1 : ℝ) / (M : ℝ)) < 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ t, 1 ≤ t → ∀ i,
          e t i ≤ C * (Matrix.perronRoot Q ^ ((1 : ℝ) / (M : ℝ))) ^ t := by
  obtain ⟨u, C₁, hu_pos, _, hC₁_nonneg, hlin⟩ :=
    delayed_matrix_ineq_linear_convergence hM hQ hρ he_nn hrec
  set ρ : ℝ := Matrix.perronRoot Q
  have hρ_pos : 0 < ρ := Matrix.perronRoot_pos_of_isIrreducible hQ.isIrreducible
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_pos : 0 < ρ ^ ((1 : ℝ) / (M : ℝ)) := Real.rpow_pos_of_pos hρ_pos _
  have hr_lt : ρ ^ ((1 : ℝ) / (M : ℝ)) < 1 :=
    Real.rpow_lt_one hρ_pos.le hρ (div_pos one_pos hM_pos)
  set uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have huMax_nonneg : 0 ≤ uMax :=
    (hu_pos 0).le.trans (Finset.le_sup' u (Finset.mem_univ (0 : Fin n)))
  set C : ℝ := C₁ * uMax * ρ ^ (-((1 : ℝ) / (M : ℝ)))
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg hC₁_nonneg huMax_nonneg) (Real.rpow_pos_of_pos hρ_pos _).le
  refine ⟨hr_pos, hr_lt, C, hC_nonneg, fun t ht i ↦ ?_⟩
  have hceil_le : ρ ^ Nat.ceil (((t : ℝ) - 1) / (M : ℝ)) ≤ ρ ^ (((t : ℝ) - 1) / (M : ℝ)) := by
    rw [← Real.rpow_natCast ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ.le (Nat.le_ceil _)
  have hu_le : u i ≤ uMax := Finset.le_sup' u (Finset.mem_univ i)
  have hrpow_id : ρ ^ (((t : ℝ) - 1) / (M : ℝ)) =
      ρ ^ (-((1 : ℝ) / (M : ℝ))) * (ρ ^ ((1 : ℝ) / (M : ℝ))) ^ t := by
    rw [← Real.rpow_natCast (ρ ^ ((1 : ℝ) / (M : ℝ))) t, ← Real.rpow_mul hρ_pos.le,
      ← Real.rpow_add hρ_pos]
    congr 1
    ring
  calc e t i ≤ ρ ^ Nat.ceil (((t : ℝ) - 1) / (M : ℝ)) * C₁ * u i := hlin t ht i
    _ ≤ ρ ^ (((t : ℝ) - 1) / (M : ℝ)) * (C₁ * u i) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hceil_le (mul_nonneg hC₁_nonneg (hu_pos i).le)
    _ ≤ ρ ^ (((t : ℝ) - 1) / (M : ℝ)) * (C₁ * uMax) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le hC₁_nonneg)
          (Real.rpow_pos_of_pos hρ_pos _).le
    _ = C * (ρ ^ ((1 : ℝ) / (M : ℝ))) ^ t := by rw [hrpow_id]; simp only [C]; ring

/-! ### 2. Coupled `3 × 3` Lyapunov Delay Matrix (Lemma 3, Eq. (A.34)) -/

/-- Auxiliary coefficient `a₁ = ‖U‖ ‖U⁻¹‖ Ḡ M (G + 2 Ḡ M)` in `Q(γ) 0 0`. -/
noncomputable def delayCoeff1 (Gnorm Gbar Unorm UinvNorm : ℝ) (M : ℕ) : ℝ :=
  Unorm * UinvNorm * Gbar * (M : ℝ) * (Gnorm + 2 * Gbar * (M : ℝ))

theorem delayCoeff1_def (Gnorm Gbar Unorm UinvNorm : ℝ) (M : ℕ) :
    delayCoeff1 Gnorm Gbar Unorm UinvNorm M =
      Unorm * UinvNorm * Gbar * (M : ℝ) * (Gnorm + 2 * Gbar * (M : ℝ)) := by rfl

/-- Auxiliary coefficient `a₂ = ‖U⁻¹‖ √N (ρ + Ā √(β N))` in `Q(γ) 0 1`. -/
noncomputable def delayCoeff2 (Abar β UinvNorm ρ : ℝ) (N : ℕ) : ℝ :=
  UinvNorm * Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ)))

theorem delayCoeff2_def (Abar β UinvNorm ρ : ℝ) (N : ℕ) :
    delayCoeff2 Abar β UinvNorm ρ N =
      UinvNorm * Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) := by rfl

/-- Auxiliary coefficient `a₃ = ‖U⁻¹‖ Ḡ M √N (ρ + Ā √(β N))` in `Q(γ) 0 1`. -/
noncomputable def delayCoeff3 (Gbar Abar β UinvNorm ρ : ℝ) (N M : ℕ) : ℝ :=
  UinvNorm * Gbar * (M : ℝ) * Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ)))

theorem delayCoeff3_def (Gbar Abar β UinvNorm ρ : ℝ) (N M : ℕ) :
    delayCoeff3 Gbar Abar β UinvNorm ρ N M =
      UinvNorm * Gbar * (M : ℝ) * Real.sqrt (N : ℝ) *
        (ρ + Abar * Real.sqrt (β * (N : ℝ))) := by rfl

/-- Auxiliary coefficient `a₄ = (2 β Ā √(N + 1) (M + 1) / M) ‖U‖ max(Ā, √β C̄)` in
`Q(γ) 2 0`. -/
noncomputable def delayCoeff4 (Abar Cbar β Unorm : ℝ) (N M : ℕ) : ℝ :=
  (2 * β * Abar * Real.sqrt ((N : ℝ) + 1) * ((M : ℝ) + 1) / (M : ℝ)) *
    Unorm * max Abar (Real.sqrt β * Cbar)

theorem delayCoeff4_def (Abar Cbar β Unorm : ℝ) (N M : ℕ) :
    delayCoeff4 Abar Cbar β Unorm N M =
      (2 * β * Abar * Real.sqrt ((N : ℝ) + 1) * ((M : ℝ) + 1) / (M : ℝ)) *
        Unorm * max Abar (Real.sqrt β * Cbar) := by rfl

/-- Auxiliary coefficient `a₅ = 2 β Ā^2 (M + 1) √N / M` in `Q(γ) 2 1`. -/
noncomputable def delayCoeff5 (Abar β : ℝ) (N M : ℕ) : ℝ :=
  2 * β * Abar ^ 2 * ((M : ℝ) + 1) * Real.sqrt (N : ℝ) / (M : ℝ)

theorem delayCoeff5_def (Abar β : ℝ) (N M : ℕ) :
    delayCoeff5 Abar β N M =
      2 * β * Abar ^ 2 * ((M : ℝ) + 1) * Real.sqrt (N : ℝ) / (M : ℝ) := by rfl

/-- Auxiliary coefficient `a₆ = ρ (1 + λ) / M` in `Q(γ) 2 1`. -/
noncomputable def delayCoeff6 (lam ρ : ℝ) (M : ℕ) : ℝ :=
  ρ * (1 + lam) / (M : ℝ)

theorem delayCoeff6_def (lam ρ : ℝ) (M : ℕ) :
    delayCoeff6 lam ρ M = ρ * (1 + lam) / (M : ℝ) := by rfl

/-- Coupled `3 × 3` delay matrix `Q(γ)` from Eq. (A.34) (`append_betterProof_typo.tex`),
incorporating three exact algebraic corrections from the source derivation:
1. Dual step-size scaling `β` (from `γ₂ = β γ`) in place of `1 / β` in `a₄` and `a₅` (entries
   `Q(γ) 2 0` and `Q(γ) 2 1`).
2. `UinvNorm` (`‖U⁻¹‖`) in place of `Unorm` (`‖U‖`) in `a₂` and `a₃` (entry `Q(γ) 0 1`), matching
   the derivation bound `C₂(γ)`.
3. `ρ * (1 + λ) / M` in place of `2 * (1 + λ) / M` in `a₆` (entry `Q(γ) 2 1`), matching the
   preceding consensus-residual bound. -/
noncomputable def lyapunovDelayMatrix (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a₁ := delayCoeff1 Gnorm Gbar Unorm UinvNorm M
  let a₂ := delayCoeff2 Abar β UinvNorm ρ N
  let a₃ := delayCoeff3 Gbar Abar β UinvNorm ρ N M
  let a₄ := delayCoeff4 Abar Cbar β Unorm N M
  let a₅ := delayCoeff5 Abar β N M
  let a₆ := delayCoeff6 lam ρ M
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (1 - γ * α) + γ ^ 2 * a₁
    | 0, 1 => γ * a₂ + γ ^ 2 * a₃
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => lam
    | 1, 2 => γ
    | 2, 0 => γ * a₄
    | 2, 1 => γ * a₅ + a₆
    | 2, 2 => lam + γ * ρ / (M : ℝ)

theorem lyapunovDelayMatrix_def (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (1 - γ * α) + γ ^ 2 * delayCoeff1 Gnorm Gbar Unorm UinvNorm M
        | 0, 1 => γ * delayCoeff2 Abar β UinvNorm ρ N +
            γ ^ 2 * delayCoeff3 Gbar Abar β UinvNorm ρ N M
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => lam
        | 1, 2 => γ
        | 2, 0 => γ * delayCoeff4 Abar Cbar β Unorm N M
        | 2, 1 => γ * delayCoeff5 Abar β N M + delayCoeff6 lam ρ M
        | 2, 2 => lam + γ * ρ / (M : ℝ) := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_zero_zero (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 0 =
      (1 - γ * α) + γ ^ 2 * delayCoeff1 Gnorm Gbar Unorm UinvNorm M := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_zero_one (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 1 =
      γ * delayCoeff2 Abar β UinvNorm ρ N +
        γ ^ 2 * delayCoeff3 Gbar Abar β UinvNorm ρ N M := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_zero_two (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 2 = 0 := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_one_zero (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 1 0 = 0 := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_one_one (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 1 1 = lam := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_one_two (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 1 2 = γ := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_two_zero (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 2 0 =
      γ * delayCoeff4 Abar Cbar β Unorm N M := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_two_one (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 2 1 =
      γ * delayCoeff5 Abar β N M + delayCoeff6 lam ρ M := by rfl

@[simp, grind =]
theorem lyapunovDelayMatrix_two_two (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 2 2 =
      lam + γ * ρ / (M : ℝ) := by rfl

private lemma delayCoeff1_nonneg {Gnorm Gbar Unorm UinvNorm : ℝ}
    (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hU : 0 ≤ Unorm) (hUi : 0 ≤ UinvNorm) (M : ℕ) :
    0 ≤ delayCoeff1 Gnorm Gbar Unorm UinvNorm M := by
  rw [delayCoeff1_def]; positivity

private lemma delayCoeff2_pos {Abar β UinvNorm ρ : ℝ} {N : ℕ}
    (hA : 0 < Abar) (hβ : 0 < β) (hUi : 0 < UinvNorm) (hρ : 0 ≤ ρ) (hN : 1 ≤ N) :
    0 < delayCoeff2 Abar β UinvNorm ρ N := by
  rw [delayCoeff2_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hβN_pos : 0 < Real.sqrt (β * (N : ℝ)) := Real.sqrt_pos.mpr (mul_pos hβ hN_pos)
  positivity

private lemma delayCoeff3_nonneg {Gbar Abar : ℝ} (β : ℝ) {UinvNorm ρ : ℝ}
    (hGb : 0 ≤ Gbar) (hA : 0 ≤ Abar) (hUi : 0 ≤ UinvNorm) (hρ : 0 ≤ ρ) (N M : ℕ) :
    0 ≤ delayCoeff3 Gbar Abar β UinvNorm ρ N M := by
  rw [delayCoeff3_def]; positivity

private lemma delayCoeff4_pos {Abar Cbar β Unorm : ℝ} {N M : ℕ}
    (hA : 0 < Abar) (hβ : 0 < β) (hU : 0 < Unorm) (hM : 1 ≤ M) :
    0 < delayCoeff4 Abar Cbar β Unorm N M := by
  rw [delayCoeff4_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN1_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hmax_pos : 0 < max Abar (Real.sqrt β * Cbar) := lt_of_lt_of_le hA (le_max_left _ _)
  positivity

private lemma delayCoeff5_pos {Abar β : ℝ} {N M : ℕ}
    (hA : 0 < Abar) (hβ : 0 < β) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    0 < delayCoeff5 Abar β N M := by
  rw [delayCoeff5_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  positivity

private lemma delayCoeff6_nonneg {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (M : ℕ) :
    0 ≤ delayCoeff6 lam ρ M := by
  rw [delayCoeff6_def]; positivity

private lemma delayCoeff_pos_nonneg {Gbar Abar : ℝ} (Cbar : ℝ) {β Unorm UinvNorm lam ρ : ℝ}
    {N M : ℕ} (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) :
    0 < delayCoeff2 Abar β UinvNorm ρ N ∧
      0 ≤ delayCoeff3 Gbar Abar β UinvNorm ρ N M ∧
      0 < delayCoeff4 Abar Cbar β Unorm N M ∧
      0 < delayCoeff5 Abar β N M ∧
      0 ≤ delayCoeff6 lam ρ M :=
  ⟨delayCoeff2_pos hA hβ hUi hρ hN,
   delayCoeff3_nonneg β hGb hA.le hUi.le hρ N M,
   delayCoeff4_pos hA hβ hU hM,
   delayCoeff5_pos hA hβ hN hM,
   delayCoeff6_nonneg hlam hρ M⟩

private lemma lyapunovDelayMatrix_nonneg {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ}
    {N M : ℕ} {γ : ℝ} (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hγ : 0 ≤ γ) (hγα : γ * α ≤ 1) :
    ∀ i j : Fin 3,
      0 ≤ lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ i j := by
  have ha₁ : 0 ≤ delayCoeff1 Gnorm Gbar Unorm UinvNorm M :=
    delayCoeff1_nonneg hG hGb hU.le hUi.le M
  obtain ⟨ha₂, ha₃, ha₄, ha₅, ha₆⟩ :=
    delayCoeff_pos_nonneg Cbar hGb hA hβ hU hUi hlam hρ hN hM
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, lyapunovDelayMatrix_zero_zero, lyapunovDelayMatrix_zero_one,
    lyapunovDelayMatrix_zero_two, lyapunovDelayMatrix_one_zero, lyapunovDelayMatrix_one_one,
    lyapunovDelayMatrix_one_two, lyapunovDelayMatrix_two_zero, lyapunovDelayMatrix_two_one,
    lyapunovDelayMatrix_two_two]
  · linarith [mul_nonneg (sq_nonneg γ) ha₁]
  · positivity
  · exact le_rfl
  · exact le_rfl
  · exact hlam
  · exact hγ
  · exact mul_nonneg hγ ha₄.le
  · linarith [mul_nonneg hγ ha₅.le]
  · positivity

private lemma mul_apply_pos {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {i k j : Fin 3} (hik : 0 < A i k) (hkj : 0 < B k j) :
    0 < (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hA i m) (hB m j))
    ⟨k, Finset.mem_univ k, mul_pos hik hkj⟩

/-- Entrywise positivity of `Q(γ) ^ 4` whenever `0 < γ` and `γ * α < 1` (regardless of whether
`λ = 0` or `ρ = 0`). -/
theorem lyapunovDelayMatrix_pow_four_pos {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ}
    {N M : ℕ} {γ : ℝ} (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hγ : 0 < γ) (hγα : γ * α < 1) :
    ∀ i j : Fin 3,
      0 < (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ ^ 4) i j := by
  set Q := lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ
  have hnn : ∀ i j, 0 ≤ Q i j :=
    lyapunovDelayMatrix_nonneg hG hGb hA hβ hU hUi hlam hρ hN hM hγ.le hγα.le
  have hnn2 : ∀ i j, 0 ≤ (Q ^ 2) i j := fun i j ↦ pow_apply_nonneg hnn 2 i j
  have h00 : 0 < Q 0 0 := by
    have ha₁ := delayCoeff1_nonneg hG hGb hU.le hUi.le M
    simp only [Q, lyapunovDelayMatrix_zero_zero]
    linarith [mul_nonneg (sq_nonneg γ) ha₁]
  have h01 : 0 < Q 0 1 := by
    have ha₂ := delayCoeff2_pos hA hβ hUi hρ hN
    have ha₃ := delayCoeff3_nonneg β hGb hA.le hUi.le hρ N M
    simp only [Q, lyapunovDelayMatrix_zero_one]
    positivity
  have h12 : 0 < Q 1 2 := by simp [Q, hγ]
  have h20 : 0 < Q 2 0 := by
    have ha₄ : 0 < delayCoeff4 Abar Cbar β Unorm N M := delayCoeff4_pos hA hβ hU hM
    simp [Q, mul_pos hγ ha₄]
  have h21 : 0 < Q 2 1 := by
    have ha₅ := delayCoeff5_pos hA hβ hN hM
    have ha₆ := delayCoeff6_nonneg hlam hρ M
    simp [Q]; linarith [mul_pos hγ ha₅]
  have p2_00 : 0 < (Q ^ 2) 0 0 := by rw [sq]; exact mul_apply_pos hnn hnn h00 h00
  have p2_01 : 0 < (Q ^ 2) 0 1 := by rw [sq]; exact mul_apply_pos hnn hnn h00 h01
  have p2_02 : 0 < (Q ^ 2) 0 2 := by rw [sq]; exact mul_apply_pos hnn hnn h01 h12
  have p2_10 : 0 < (Q ^ 2) 1 0 := by rw [sq]; exact mul_apply_pos hnn hnn h12 h20
  have p2_11 : 0 < (Q ^ 2) 1 1 := by rw [sq]; exact mul_apply_pos hnn hnn h12 h21
  have p2_21 : 0 < (Q ^ 2) 2 1 := by rw [sq]; exact mul_apply_pos hnn hnn h20 h01
  have p2_22 : 0 < (Q ^ 2) 2 2 := by rw [sq]; exact mul_apply_pos hnn hnn h21 h12
  have h4 : Q ^ 4 = Q ^ 2 * Q ^ 2 := by norm_num [pow_succ, mul_assoc]
  intro i j
  rw [h4]
  fin_cases i <;> fin_cases j
  · exact mul_apply_pos hnn2 hnn2 p2_00 p2_00
  · exact mul_apply_pos hnn2 hnn2 p2_00 p2_01
  · exact mul_apply_pos hnn2 hnn2 p2_00 p2_02
  · exact mul_apply_pos hnn2 hnn2 p2_10 p2_00
  · exact mul_apply_pos hnn2 hnn2 p2_10 p2_01
  · exact mul_apply_pos hnn2 hnn2 p2_10 p2_02
  · exact mul_apply_pos hnn2 hnn2 p2_21 p2_10
  · exact mul_apply_pos hnn2 hnn2 p2_21 p2_11
  · exact mul_apply_pos hnn2 hnn2 p2_22 p2_22

/-- Entrywise positivity of `Q(γ) ^ 5` under the boundary condition `γ * α ≤ 1` (covering
`Q 0 0 = 0` when `γ * α = 1` and `Gbar = 0`). -/
theorem lyapunovDelayMatrix_pow_five_pos {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ}
    {N M : ℕ} {γ : ℝ} (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hγ : 0 < γ) (hγα : γ * α ≤ 1) :
    ∀ i j : Fin 3,
      0 < (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ ^ 5) i j := by
  set Q := lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ
  have hnn : ∀ i j, 0 ≤ Q i j :=
    lyapunovDelayMatrix_nonneg hG hGb hA hβ hU hUi hlam hρ hN hM hγ.le hγα
  have hnn2 : ∀ i j, 0 ≤ (Q ^ 2) i j := fun i j ↦ pow_apply_nonneg hnn 2 i j
  have hnn3 : ∀ i j, 0 ≤ (Q ^ 3) i j := fun i j ↦ pow_apply_nonneg hnn 3 i j
  have h01 : 0 < Q 0 1 := by
    have ha₂ := delayCoeff2_pos hA hβ hUi hρ hN
    have ha₃ := delayCoeff3_nonneg β hGb hA.le hUi.le hρ N M
    simp only [Q, lyapunovDelayMatrix_zero_one]
    positivity
  have h12 : 0 < Q 1 2 := by simp [Q, hγ]
  have h20 : 0 < Q 2 0 := by
    have ha₄ : 0 < delayCoeff4 Abar Cbar β Unorm N M := delayCoeff4_pos hA hβ hU hM
    simp [Q, mul_pos hγ ha₄]
  have h21 : 0 < Q 2 1 := by
    have ha₅ := delayCoeff5_pos hA hβ hN hM
    have ha₆ := delayCoeff6_nonneg hlam hρ M
    simp [Q]; linarith [mul_pos hγ ha₅]
  have p2_02 : 0 < (Q ^ 2) 0 2 := by rw [sq]; exact mul_apply_pos hnn hnn h01 h12
  have p2_10 : 0 < (Q ^ 2) 1 0 := by rw [sq]; exact mul_apply_pos hnn hnn h12 h20
  have p2_11 : 0 < (Q ^ 2) 1 1 := by rw [sq]; exact mul_apply_pos hnn hnn h12 h21
  have p2_21 : 0 < (Q ^ 2) 2 1 := by rw [sq]; exact mul_apply_pos hnn hnn h20 h01
  have p2_22 : 0 < (Q ^ 2) 2 2 := by rw [sq]; exact mul_apply_pos hnn hnn h21 h12
  have h3 : Q ^ 3 = Q ^ 2 * Q := by norm_num [pow_succ]
  have p3_00 : 0 < (Q ^ 3) 0 0 := by rw [h3]; exact mul_apply_pos hnn2 hnn p2_02 h20
  have p3_01 : 0 < (Q ^ 3) 0 1 := by rw [h3]; exact mul_apply_pos hnn2 hnn p2_02 h21
  have p3_12 : 0 < (Q ^ 3) 1 2 := by rw [h3]; exact mul_apply_pos hnn2 hnn p2_11 h12
  have p3_20 : 0 < (Q ^ 3) 2 0 := by rw [h3]; exact mul_apply_pos hnn2 hnn p2_22 h20
  have p3_21 : 0 < (Q ^ 3) 2 1 := by rw [h3]; exact mul_apply_pos hnn2 hnn p2_22 h21
  have p3_22 : 0 < (Q ^ 3) 2 2 := by rw [h3]; exact mul_apply_pos hnn2 hnn p2_21 h12
  have h5 : Q ^ 5 = Q ^ 2 * Q ^ 3 := by norm_num [pow_succ, mul_assoc]
  intro i j
  rw [h5]
  fin_cases i <;> fin_cases j
  · exact mul_apply_pos hnn2 hnn3 p2_02 p3_20
  · exact mul_apply_pos hnn2 hnn3 p2_02 p3_21
  · exact mul_apply_pos hnn2 hnn3 p2_02 p3_22
  · exact mul_apply_pos hnn2 hnn3 p2_10 p3_00
  · exact mul_apply_pos hnn2 hnn3 p2_10 p3_01
  · exact mul_apply_pos hnn2 hnn3 p2_11 p3_12
  · exact mul_apply_pos hnn2 hnn3 p2_22 p3_20
  · exact mul_apply_pos hnn2 hnn3 p2_22 p3_21
  · exact mul_apply_pos hnn2 hnn3 p2_21 p3_12

/-- Primitivity of `lyapunovDelayMatrix` (Lemma 3 Part (a)). -/
theorem lyapunovDelayMatrix_isPrimitive {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ}
    {N M : ℕ} {γ : ℝ} (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hγ : 0 < γ) (hγα : γ * α ≤ 1) :
    (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ).IsPrimitive :=
  ⟨lyapunovDelayMatrix_nonneg hG hGb hA hβ hU hUi hlam hρ hN hM hγ.le hγα,
    5, by omega, lyapunovDelayMatrix_pow_five_pos hG hGb hA hβ hU hUi hlam hρ hN hM hγ hγα⟩

/-- Irreducibility of `lyapunovDelayMatrix` (Lemma 3 Part (a)). -/
theorem lyapunovDelayMatrix_isIrreducible {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ}
    {N M : ℕ} {γ : ℝ} (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hγ : 0 < γ) (hγα : γ * α ≤ 1) :
    (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ).IsIrreducible :=
  (lyapunovDelayMatrix_isPrimitive hG hGb hA hβ hU hUi hlam hρ hN hM hγ hγα).isIrreducible

/-- At `λ = 0` and `ρ = 0`, entry `(1, 2)` of `Q(γ) ^ 2` vanishes, showing that `Q(γ) ^ 2`
need not be entrywise positive even under all standing assumptions (requiring `Q(γ) ^ 4 > 0`
or `Q(γ) ^ 5 > 0` instead). -/
theorem lyapunovDelayMatrix_pow_two_not_pos_of_zero
    (α Gnorm Gbar Abar Cbar β Unorm UinvNorm : ℝ) (N M : ℕ) (γ : ℝ) :
    (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm 0 0 N M γ ^ 2) 1 2 = 0 := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  simp

/-! ### 3. Characteristic Polynomial & `σ⋆` Bounds (Lemma 3 Parts (b)–(c)) -/

/-- Exact evaluation of the characteristic polynomial of `lyapunovDelayMatrix` at `σ`. -/
theorem lyapunovDelayMatrix_charpoly_eval
    (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ) (N M : ℕ) (γ σ : ℝ) :
    (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ).charpoly.eval σ =
      (σ - lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 0) *
          ((σ - lam) ^ 2 - (γ * ρ / (M : ℝ)) * (σ - lam) -
            γ * (γ * delayCoeff5 Abar β N M + delayCoeff6 lam ρ M)) -
        γ ^ 3 * (delayCoeff2 Abar β UinvNorm ρ N +
          γ * delayCoeff3 Gbar Abar β UinvNorm ρ N M) *
          delayCoeff4 Abar Cbar β Unorm N M := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Fin.isValue,
    lyapunovDelayMatrix_zero_zero, lyapunovDelayMatrix_zero_one, lyapunovDelayMatrix_zero_two,
    lyapunovDelayMatrix_one_zero, lyapunovDelayMatrix_one_one, lyapunovDelayMatrix_one_two,
    lyapunovDelayMatrix_two_zero, lyapunovDelayMatrix_two_one, lyapunovDelayMatrix_two_two]
  norm_num
  ring

/-- Upper bound `σ̄ = λ + γ ρ / M + √(γ (γ a₅ + a₆))` on the roots of the `2 × 2` consensus
minor in Eq. (A.43). -/
noncomputable def sigmaBar (Abar β lam ρ : ℝ) (N M : ℕ) (γ : ℝ) : ℝ :=
  lam + γ * ρ / (M : ℝ) +
    Real.sqrt (γ * (γ * delayCoeff5 Abar β N M + delayCoeff6 lam ρ M))

theorem sigmaBar_def (Abar β lam ρ : ℝ) (N M : ℕ) (γ : ℝ) :
    sigmaBar Abar β lam ρ N M γ =
      lam + γ * ρ / (M : ℝ) +
        Real.sqrt (γ * (γ * delayCoeff5 Abar β N M + delayCoeff6 lam ρ M)) := by rfl

/-- Upper bound `σ⋆` (Eq. (A.43)) on the Perron root of `lyapunovDelayMatrix`. -/
noncomputable def sigmaStar (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) : ℝ :=
  max
    (γ * α / 4 + lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 0)
    (sigmaBar Abar β lam ρ N M γ +
      γ * Real.sqrt (4 * (delayCoeff2 Abar β UinvNorm ρ N +
        γ * delayCoeff3 Gbar Abar β UinvNorm ρ N M) *
        delayCoeff4 Abar Cbar β Unorm N M / α))

theorem sigmaStar_def (α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ)
    (N M : ℕ) (γ : ℝ) :
    sigmaStar α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ =
      max
        (γ * α / 4 + lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 0)
        (sigmaBar Abar β lam ρ N M γ +
          γ * Real.sqrt (4 * (delayCoeff2 Abar β UinvNorm ρ N +
            γ * delayCoeff3 Gbar Abar β UinvNorm ρ N M) *
            delayCoeff4 Abar Cbar β Unorm N M / α)) := by rfl

private lemma charpoly_factor_pos_of_bounds {α lam d q00 a₂ a₃ a₄ a₅ a₆ γ σ : ℝ}
    (hα : 0 < α) (ha₂ : 0 < a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) (ha₆ : 0 ≤ a₆)
    (hd : 0 ≤ d) (hγ : 0 < γ)
    (hσ1 : γ * α / 4 + q00 < σ)
    (hσ2 : lam + d + Real.sqrt (γ * (γ * a₅ + a₆)) +
      γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) < σ) :
    0 < (σ - q00) * ((σ - lam) ^ 2 - d * (σ - lam) - γ * (γ * a₅ + a₆)) -
      γ ^ 3 * (a₂ + γ * a₃) * a₄ := by
  set c := γ * (γ * a₅ + a₆)
  set r := 4 * (a₂ + γ * a₃) * a₄ / α
  have hc_pos : 0 < c := by dsimp [c]; exact mul_pos hγ (by linarith [mul_pos hγ ha₅])
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hdiff1 : γ * α / 4 < σ - q00 := by linarith
  set t := σ - (lam + d + Real.sqrt c)
  have ht_gt : γ * Real.sqrt r < t := by dsimp [t, c, r]; linarith
  have hγr_pos : 0 < γ * Real.sqrt r := mul_pos hγ (Real.sqrt_pos.mpr hr_pos)
  have ht_pos : 0 < t := hγr_pos.trans ht_gt
  have ht_sq : γ ^ 2 * r < t ^ 2 := by
    have hsq := sq_lt_sq' (by linarith) ht_gt
    rwa [mul_pow, Real.sq_sqrt hr_pos.le] at hsq
  have hg₀ : t ^ 2 ≤ (σ - lam) ^ 2 - d * (σ - lam) - c := by
    have hσ_eq : σ - lam = t + d + Real.sqrt c := by dsimp [t]; ring
    rw [hσ_eq]
    have hsqrt_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hid : (t + d + Real.sqrt c) ^ 2 - d * (t + d + Real.sqrt c) - c =
        t ^ 2 + t * (d + 2 * Real.sqrt c) + d * Real.sqrt c + (Real.sqrt c ^ 2 - c) := by ring
    rw [hid, Real.sq_sqrt hc_pos.le, sub_self, add_zero]
    have h1 : 0 ≤ t * (d + 2 * Real.sqrt c) := mul_nonneg ht_pos.le (by positivity)
    have h2 : 0 ≤ d * Real.sqrt c := mul_nonneg hd hsqrt_nn
    linarith
  have hprod : γ ^ 3 * (a₂ + γ * a₃) * a₄ <
      (σ - q00) * ((σ - lam) ^ 2 - d * (σ - lam) - c) := by
    have hmul := mul_lt_mul'' hdiff1 (ht_sq.trans_le hg₀) (by positivity) (by positivity)
    have hleft : (γ * α / 4) * (γ ^ 2 * r) = γ ^ 3 * (a₂ + γ * a₃) * a₄ := by
      dsimp [r]; field_simp
    linarith
  linarith

/-- For every `σ > σ⋆`, `(Q(γ).charpoly).eval σ > 0`. -/
theorem lyapunovDelayMatrix_charpoly_eval_pos_of_lt
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ} {N M : ℕ} {γ σ : ℝ}
    (hα : 0 < α) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β) (hU : 0 < Unorm)
    (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hγ : 0 < γ)
    (hσ : sigmaStar α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ < σ) :
    0 < (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ).charpoly.eval
      σ := by
  rw [lyapunovDelayMatrix_charpoly_eval]
  rw [sigmaStar_def, sigmaBar_def, max_lt_iff] at hσ
  obtain ⟨ha₂, ha₃, ha₄, ha₅, ha₆⟩ :=
    delayCoeff_pos_nonneg Cbar hGb hA hβ hU hUi hlam hρ hN hM
  exact charpoly_factor_pos_of_bounds hα ha₂ ha₃ ha₄ ha₅ ha₆ (by positivity) hγ hσ.1 hσ.2

/-- Spectral radius bound `perronRoot (Q(γ)) ≤ σ⋆` for `0 < γ` and `γ * α ≤ 1`. -/
theorem perronRoot_lyapunovDelayMatrix_le_sigmaStar
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ} {N M : ℕ} {γ : ℝ}
    (hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hγ : 0 < γ) (hγα : γ * α ≤ 1) :
    Matrix.perronRoot
        (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ) ≤
      sigmaStar α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ := by
  set Q := lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ
  have hprim : Q.IsPrimitive :=
    lyapunovDelayMatrix_isPrimitive hG hGb hA hβ hU hUi hlam hρ hN hM hγ hγα
  obtain ⟨u, _, _, hu_pos, _, _, hQu, _, _⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hprim
  have hu0 : u ≠ 0 := fun h ↦ (hu_pos 0).ne' (congrFun h 0)
  have hmul : (Matrix.scalar (Fin 3) (Matrix.perronRoot Q) - Q) *ᵥ u = 0 := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, hQu]
  have hdet : (Matrix.scalar (Fin 3) (Matrix.perronRoot Q) - Q).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨u, hu0, hmul⟩
  have hroot : Q.charpoly.eval (Matrix.perronRoot Q) = 0 := by
    rw [Matrix.eval_charpoly, hdet]
  by_contra! hlt
  have hpos := lyapunovDelayMatrix_charpoly_eval_pos_of_lt
    hα hGb hA hβ hU hUi hlam hρ hN hM hγ hlt
  linarith

/-- **Lemma 3, Part (b)**: whenever `λ < 1` (together with the standing
positivity and nonnegativity conditions), there exists `γ_max > 0` such that for every
`γ ∈ Set.Ioo 0 γ_max`, `γ * α < 1` and `perronRoot (Q(γ)) < 1`. -/
theorem exists_stepsize_isPrimitive_and_perronRoot_lt_one
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ} {N M : ℕ}
    (hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hlam_lt : lam < 1) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ γ_max > 0, ∀ γ ∈ Set.Ioo 0 γ_max, γ * α < 1 ∧
      Matrix.perronRoot
        (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ) < 1 := by
  set a₁ := delayCoeff1 Gnorm Gbar Unorm UinvNorm M
  set a₂ := delayCoeff2 Abar β UinvNorm ρ N
  set a₃ := delayCoeff3 Gbar Abar β UinvNorm ρ N M
  set a₄ := delayCoeff4 Abar Cbar β Unorm N M
  set a₅ := delayCoeff5 Abar β N M
  set a₆ := delayCoeff6 lam ρ M
  have ha₁ : 0 ≤ a₁ := delayCoeff1_nonneg hG hGb hU.le hUi.le M
  obtain ⟨ha₂, ha₃, ha₄, ha₅, ha₆⟩ :=
    delayCoeff_pos_nonneg Cbar hGb hA hβ hU hUi hlam hρ hN hM
  set δ := 1 - lam
  have hδ_pos : 0 < δ := by linarith
  set K := Real.sqrt (4 * (a₂ + a₃) * a₄ / α) + 1
  have hK_pos : 0 < K := by positivity
  set γ_max : ℝ := min (min 1 (1 / α)) (min (α / (2 * (a₁ + 1)))
    (min (δ / (4 * (ρ / (M : ℝ) + 1)))
      (min (δ ^ 2 / (16 * (a₅ + a₆))) (δ / (4 * K)))))
  have hγ_max_pos : 0 < γ_max := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    positivity
  refine ⟨γ_max, hγ_max_pos, fun γ ⟨hγ_pos, hγ_lt⟩ ↦ ?_⟩
  have hγ_le1 : γ ≤ 1 := (hγ_lt.trans_le (min_le_left _ _ |>.trans (min_le_left _ _))).le
  have hγ_lt_invα : γ < 1 / α :=
    hγ_lt.trans_le (min_le_left _ _ |>.trans (min_le_right _ _))
  have hγα : γ * α < 1 := (lt_div_iff₀ hα).mp hγ_lt_invα
  have hγ_lt_a₁ : γ < α / (2 * (a₁ + 1)) :=
    hγ_lt.trans_le (min_le_right _ _ |>.trans (min_le_left _ _))
  have hγ_lt_ρ : γ < δ / (4 * (ρ / (M : ℝ) + 1)) :=
    hγ_lt.trans_le (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hγ_lt_a₅ : γ < δ ^ 2 / (16 * (a₅ + a₆)) :=
    hγ_lt.trans_le (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
      (min_le_right _ _ |>.trans (min_le_left _ _))))
  have hγ_lt_K : γ < δ / (4 * K) :=
    hγ_lt.trans_le (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
      (min_le_right _ _ |>.trans (min_le_right _ _))))
  have hT1 : γ * α / 4 +
      lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 0 < 1 := by
    have h1 : γ * (2 * (a₁ + 1)) < α := (lt_div_iff₀ (by positivity)).mp hγ_lt_a₁
    have h2 : γ * a₁ < α / 2 := by nlinarith
    have h3 : γ ^ 2 * a₁ < γ * α / 2 := by nlinarith
    rw [lyapunovDelayMatrix_zero_zero]
    change γ * α / 4 + ((1 - γ * α) + γ ^ 2 * a₁) < 1
    linarith [mul_pos hγ_pos hα]
  have hterm1 : γ * ρ / (M : ℝ) < δ / 4 := by
    have h1 : γ * (4 * (ρ / (M : ℝ) + 1)) < δ := (lt_div_iff₀ (by positivity)).mp hγ_lt_ρ
    have h2 : 4 * (γ * ρ / (M : ℝ)) + 4 * γ = γ * (4 * (ρ / (M : ℝ) + 1)) := by ring
    linarith only [h1, h2, hγ_pos]
  have hterm2 : Real.sqrt (γ * (γ * a₅ + a₆)) < δ / 4 := by
    have h1 : γ * (16 * (a₅ + a₆)) < δ ^ 2 := (lt_div_iff₀ (by positivity)).mp hγ_lt_a₅
    have h2 : γ * (γ * a₅ + a₆) ≤ γ * (a₅ + a₆) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_of_le_one_left ha₅.le hγ_le1]) hγ_pos.le
    have h3 : γ * (γ * a₅ + a₆) < (δ / 4) ^ 2 := by linarith
    exact (Real.sqrt_lt' (by positivity)).mpr h3
  have hterm3 : γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) < δ / 4 := by
    have h1 : γ * (4 * K) < δ := (lt_div_iff₀ (by positivity)).mp hγ_lt_K
    have hle : Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) ≤ K := by
      have harg : 4 * (a₂ + γ * a₃) * a₄ / α ≤ 4 * (a₂ + a₃) * a₄ / α := by
        have hsum : a₂ + γ * a₃ ≤ a₂ + a₃ := by nlinarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) ha₄.le)
          hα.le
      exact (Real.sqrt_le_sqrt harg).trans (le_add_of_nonneg_right zero_le_one)
    have hmul : γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) ≤ γ * K :=
      mul_le_mul_of_nonneg_left hle hγ_pos.le
    linarith
  have hT2 : sigmaBar Abar β lam ρ N M γ +
      γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) < 1 := by
    rw [sigmaBar_def]
    change (lam + γ * ρ / (M : ℝ) + Real.sqrt (γ * (γ * a₅ + a₆))) +
      γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) < 1
    linarith
  have hσ_lt : sigmaStar α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ < 1 := by
    rw [sigmaStar_def]; exact max_lt hT1 hT2
  have hle := perronRoot_lyapunovDelayMatrix_le_sigmaStar (Cbar := Cbar)
    hα hG hGb hA hβ hU hUi hlam hρ hN hM hγ_pos hγα.le
  exact ⟨hγα, hle.trans_lt hσ_lt⟩

/-- **Lemma 3, Part (b) (stepsize existence)**: whenever `λ < 1`, there
exists `γ_max > 0` such that `perronRoot (Q(γ)) < 1` for all `γ ∈ Set.Ioo 0 γ_max`. -/
theorem exists_stepsize_perronRoot_lt_one
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ : ℝ} {N M : ℕ}
    (hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hlam : 0 ≤ lam) (hlam_lt : lam < 1) (hρ : 0 ≤ ρ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ γ_max > 0, ∀ γ ∈ Set.Ioo 0 γ_max,
      Matrix.perronRoot
        (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ) < 1 := by
  obtain ⟨γ_max, hpos, h⟩ := exists_stepsize_isPrimitive_and_perronRoot_lt_one
    hα hG hGb hA hβ hU hUi hlam hlam_lt hρ hN hM
  exact ⟨γ_max, hpos, fun γ hγ ↦ (h γ hγ).2⟩

private lemma perronRoot_le_one_sub_of_params
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm ρ c K₁ K₂ K₄ K₅ K₂₃₄ cγ cσ : ℝ}
    (hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hβ : 0 < β)
    (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hK₁_eq : K₁ = Unorm * UinvNorm * Gbar * (Gnorm + 2 * Gbar))
    (hK₂_eq : K₂ = UinvNorm * (ρ + Abar * Real.sqrt β))
    (hK₄_eq : K₄ = 8 * β * Abar * Unorm * max Abar (Real.sqrt β * Cbar))
    (hK₅_eq : K₅ = 4 * β * Abar ^ 2)
    (hK₂₃₄_eq : K₂₃₄ = 4 * (1 + Gbar) * K₂ * K₄ / α)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₄ : 0 ≤ K₄) (hK₅ : 0 ≤ K₅)
    (hcγ_pos : 0 < cγ) (hcγ_le1 : cγ ≤ 1) (hcγ_invα : cγ ≤ 1 / (2 * α))
    (hcγ_K₁ : cγ ≤ α / (4 * (K₁ + 1))) (hcγ_ρ : cγ ≤ c / (6 * (ρ + 1)))
    (hcγ_K₅ : cγ ≤ c ^ 2 / (36 * (K₅ + 2 * ρ + 1)))
    (hcγ_K₂₃₄ : cγ ≤ c ^ 2 / (36 * (K₂₃₄ + 1)))
    (hcσ1 : cσ ≤ cγ * α / 2) (hcσ2 : cσ ≤ c / 2)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlam_le : lam ≤ 1 - c / (N : ℝ)) :
    let R : ℝ := max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2)
    0 < cγ / R ∧ (cγ / R) * α < 1 ∧
      Matrix.perronRoot
        (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M (cγ / R)) ≤
        1 - cσ / R := by
  set R : ℝ := max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2)
  set γ : ℝ := cγ / R
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN2_le_R : (N : ℝ) ^ 2 ≤ R := le_max_left _ _
  have hM2_le_R : (M : ℝ) ^ 2 ≤ R := le_max_right _ _
  have hR1 : 1 ≤ R := le_trans (by nlinarith only [hN1]) hN2_le_R
  have hR_pos : 0 < R := by positivity
  have hN_le_N2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
  have hN_le_R : (N : ℝ) ≤ R := hN_le_N2.trans hN2_le_R
  have hMN_le_R : (M : ℝ) * (N : ℝ) ≤ R := by
    rcases le_total (M : ℝ) (N : ℝ) with hMN | hNM
    · exact (mul_le_mul_of_nonneg_right hMN (by positivity)).trans
        (by nlinarith only [hN2_le_R, hN1])
    · exact (mul_le_mul_of_nonneg_left hNM (by positivity)).trans
        (by nlinarith only [hM2_le_R, hM1])
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hN_le_N2
      _ = (N : ℝ) := Real.sqrt_sq (by positivity)
  have hsqrtN1_le : Real.sqrt ((N : ℝ) + 1) ≤ 2 * (N : ℝ) := by
    have hsq : (N : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith only [hN1]
    calc Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt ((2 * (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * (N : ℝ) := Real.sqrt_sq (by positivity)
  have hM_div : ((M : ℝ) + 1) / (M : ℝ) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hM1])
  have hγ_pos : 0 < γ := div_pos hcγ_pos hR_pos
  have hγα : γ * α < 1 := by
    have h0 : cγ * (2 * α) ≤ 1 := (le_div_iff₀ (by positivity)).mp hcγ_invα
    have h1 : 2 * (cγ * α) ≤ 1 := by
      have hid : 2 * (cγ * α) = cγ * (2 * α) := by ring
      linarith only [h0, hid]
    have h2 : γ * α ≤ cγ * α :=
      mul_le_mul_of_nonneg_right (div_le_self hcγ_pos.le hR1) hα.le
    linarith only [h1, h2]
  set a₁ := delayCoeff1 Gnorm Gbar Unorm UinvNorm M
  have ha₁_le : a₁ ≤ K₁ * R := by
    dsimp only [a₁]
    rw [delayCoeff1_def]
    have hlin : Gnorm + 2 * Gbar * (M : ℝ) ≤ (Gnorm + 2 * Gbar) * (M : ℝ) := by
      nlinarith only [hM1, hG]
    have hmul : Unorm * UinvNorm * Gbar * (M : ℝ) * (Gnorm + 2 * Gbar * (M : ℝ)) ≤
        K₁ * (M : ℝ) ^ 2 := by
      have hnn : 0 ≤ Unorm * UinvNorm * Gbar * (M : ℝ) := by positivity
      calc Unorm * UinvNorm * Gbar * (M : ℝ) * (Gnorm + 2 * Gbar * (M : ℝ))
          ≤ Unorm * UinvNorm * Gbar * (M : ℝ) * ((Gnorm + 2 * Gbar) * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hlin hnn
        _ = K₁ * (M : ℝ) ^ 2 := by rw [hK₁_eq]; ring
    exact hmul.trans (mul_le_mul_of_nonneg_left hM2_le_R hK₁)
  have hT1 : γ * α / 4 +
      lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ 0 0 ≤
      1 - cσ / R := by
    have hcγK₁ : cγ * K₁ ≤ α / 4 := by
      have h1 : cγ * (4 * (K₁ + 1)) ≤ α := (le_div_iff₀ (by positivity)).mp hcγ_K₁
      have h2 : 4 * (cγ * K₁) + 4 * cγ = cγ * (4 * (K₁ + 1)) := by ring
      linarith only [h1, h2, hcγ_pos]
    have hγ2_a₁ : γ ^ 2 * a₁ ≤ γ * α / 4 := by
      calc γ ^ 2 * a₁ = (cγ / R) * (cγ / R) * a₁ := by simp only [γ, sq]
        _ ≤ (cγ / R) * (cγ / R) * (K₁ * R) :=
            mul_le_mul_of_nonneg_left ha₁_le (by positivity)
        _ = (cγ / R) * (cγ * K₁) := by field_simp
        _ ≤ (cγ / R) * (α / 4) := mul_le_mul_of_nonneg_left hcγK₁ (by positivity)
        _ = γ * α / 4 := by simp only [γ]; ring
    have hdiv : cσ / R ≤ γ * α / 2 := by
      calc cσ / R ≤ (cγ * α / 2) / R := div_le_div_of_nonneg_right hcσ1 hR_pos.le
        _ = γ * α / 2 := by simp only [γ]; ring
    rw [lyapunovDelayMatrix_zero_zero]
    change γ * α / 4 + ((1 - γ * α) + γ ^ 2 * a₁) ≤ 1 - cσ / R
    linarith only [hγ2_a₁, hdiv]
  have hterm1 : γ * ρ / (M : ℝ) ≤ c / (6 * (N : ℝ)) := by
    have hcγρ : cγ * ρ ≤ c / 6 := by
      have h1 : cγ * (6 * (ρ + 1)) ≤ c := (le_div_iff₀ (by positivity)).mp hcγ_ρ
      have h2 : 6 * (cγ * ρ) + 6 * cγ = cγ * (6 * (ρ + 1)) := by ring
      linarith only [h1, h2, hcγ_pos]
    have hN_le_RM : (N : ℝ) ≤ R * (M : ℝ) := by nlinarith only [hN_le_R, hM1]
    calc γ * ρ / (M : ℝ) = (cγ * ρ) / (R * (M : ℝ)) := by simp only [γ]; ring
      _ ≤ (cγ * ρ) / (N : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hcγ_pos.le hρ) (by positivity) hN_le_RM
      _ ≤ (c / 6) / (N : ℝ) := div_le_div_of_nonneg_right hcγρ (by positivity)
      _ = c / (6 * (N : ℝ)) := by ring
  set a₅ := delayCoeff5 Abar β N M
  have ha₅_le : a₅ ≤ K₅ * (N : ℝ) := by
    dsimp only [a₅]
    rw [delayCoeff5_def]
    calc 2 * β * Abar ^ 2 * ((M : ℝ) + 1) * Real.sqrt (N : ℝ) / (M : ℝ)
        = (2 * β * Abar ^ 2) * (((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (N : ℝ) := by ring
      _ ≤ (2 * β * Abar ^ 2) * 2 * (N : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_div (by positivity)) hsqrtN_le
            (Real.sqrt_nonneg _) (by positivity)
      _ = K₅ * (N : ℝ) := by rw [hK₅_eq]; ring
  set a₆ := delayCoeff6 lam ρ M
  have ha₆_le : a₆ ≤ 2 * ρ := by
    dsimp only [a₆]
    rw [delayCoeff6_def]
    have hlam_le1 : lam ≤ 1 := hlam_le.trans (sub_le_self 1 (by positivity))
    calc ρ * (1 + lam) / (M : ℝ) ≤ ρ * 2 / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hlam_le1]) hρ)
            zero_lt_one hM1
      _ = 2 * ρ := by ring
  have hterm2 : Real.sqrt (γ * (γ * a₅ + a₆)) ≤ c / (6 * (N : ℝ)) := by
    have hN3_le : (N : ℝ) ^ 3 ≤ R ^ 2 := by
      have h1 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
        nlinarith only [hN1, pow_nonneg (zero_le_one.trans hN1) 3]
      have h2 : (N : ℝ) ^ 4 ≤ R ^ 2 := by nlinarith only [hN2_le_R, hN1]
      exact h1.trans h2
    have hγ2_a₅ : γ ^ 2 * a₅ * (N : ℝ) ^ 2 ≤ cγ * K₅ := by
      calc γ ^ 2 * a₅ * (N : ℝ) ^ 2
          ≤ (cγ / R) ^ 2 * (K₅ * (N : ℝ)) * (N : ℝ) ^ 2 := by gcongr
        _ = cγ ^ 2 * K₅ * ((N : ℝ) ^ 3 / R ^ 2) := by ring
        _ ≤ cγ ^ 2 * K₅ * 1 := by gcongr; exact (div_le_one (by positivity)).mpr hN3_le
        _ = cγ * (cγ * K₅) := by ring
        _ ≤ 1 * (cγ * K₅) := mul_le_mul_of_nonneg_right hcγ_le1 (mul_nonneg hcγ_pos.le hK₅)
        _ = cγ * K₅ := one_mul _
    have hγ_a₆ : γ * a₆ * (N : ℝ) ^ 2 ≤ cγ * (2 * ρ) := by
      calc γ * a₆ * (N : ℝ) ^ 2 ≤ (cγ / R) * (2 * ρ) * (N : ℝ) ^ 2 := by gcongr
        _ = cγ * (2 * ρ) * ((N : ℝ) ^ 2 / R) := by ring
        _ ≤ cγ * (2 * ρ) * 1 := by gcongr; exact (div_le_one hR_pos).mpr hN2_le_R
        _ = cγ * (2 * ρ) := mul_one _
    have hprod_le : γ * (γ * a₅ + a₆) * (N : ℝ) ^ 2 ≤ c ^ 2 / 36 := by
      have h1 : cγ * (36 * (K₅ + 2 * ρ + 1)) ≤ c ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hcγ_K₅
      have h2 : γ * (γ * a₅ + a₆) * (N : ℝ) ^ 2 =
          γ ^ 2 * a₅ * (N : ℝ) ^ 2 + γ * a₆ * (N : ℝ) ^ 2 := by ring
      have h3 : 36 * (cγ * K₅ + cγ * (2 * ρ)) + 36 * cγ =
          cγ * (36 * (K₅ + 2 * ρ + 1)) := by ring
      linarith only [h1, h2, h3, hγ2_a₅, hγ_a₆, hcγ_pos]
    have hsq_le : γ * (γ * a₅ + a₆) ≤ (c / (6 * (N : ℝ))) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h36 : γ * (γ * a₅ + a₆) * (6 * (N : ℝ)) ^ 2 =
          36 * (γ * (γ * a₅ + a₆) * (N : ℝ) ^ 2) := by ring
      linarith only [hprod_le, h36]
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  set a₂ := delayCoeff2 Abar β UinvNorm ρ N
  have ha₂_le : a₂ ≤ K₂ * (N : ℝ) := by
    dsimp only [a₂]
    rw [delayCoeff2_def, Real.sqrt_mul hβ.le]
    have hmul : Real.sqrt (N : ℝ) * (ρ + Abar * (Real.sqrt β * Real.sqrt (N : ℝ))) =
        ρ * Real.sqrt (N : ℝ) + Abar * Real.sqrt β * (N : ℝ) := by
      calc Real.sqrt (N : ℝ) * (ρ + Abar * (Real.sqrt β * Real.sqrt (N : ℝ)))
          = ρ * Real.sqrt (N : ℝ) +
              Abar * Real.sqrt β * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = ρ * Real.sqrt (N : ℝ) + Abar * Real.sqrt β * (N : ℝ) := by
              rw [Real.mul_self_sqrt (by positivity)]
    have hbound : ρ * Real.sqrt (N : ℝ) + Abar * Real.sqrt β * (N : ℝ) ≤
        (ρ + Abar * Real.sqrt β) * (N : ℝ) := by
      nlinarith only [hsqrtN_le, hρ]
    calc UinvNorm * Real.sqrt (N : ℝ) * (ρ + Abar * (Real.sqrt β * Real.sqrt (N : ℝ)))
        = UinvNorm * (Real.sqrt (N : ℝ) * (ρ + Abar * (Real.sqrt β * Real.sqrt (N : ℝ)))) := by
            ring
      _ ≤ UinvNorm * ((ρ + Abar * Real.sqrt β) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (hmul ▸ hbound) hUi.le
      _ = K₂ * (N : ℝ) := by rw [hK₂_eq]; ring
  set a₃ := delayCoeff3 Gbar Abar β UinvNorm ρ N M
  have ha₃_le : a₃ ≤ Gbar * K₂ * R := by
    dsimp only [a₃]
    rw [delayCoeff3_def]
    have ha₃_eq : UinvNorm * Gbar * (M : ℝ) * Real.sqrt (N : ℝ) *
        (ρ + Abar * Real.sqrt (β * (N : ℝ))) = Gbar * (M : ℝ) * a₂ := by
      dsimp only [a₂]; rw [delayCoeff2_def]; ring
    rw [ha₃_eq]
    calc Gbar * (M : ℝ) * a₂ ≤ Gbar * (M : ℝ) * (K₂ * (N : ℝ)) := by gcongr
      _ = Gbar * K₂ * ((M : ℝ) * (N : ℝ)) := by ring
      _ ≤ Gbar * K₂ * R := by gcongr
  have hγa₃_le : γ * a₃ ≤ Gbar * K₂ * (N : ℝ) := by
    calc γ * a₃ ≤ (cγ / R) * (Gbar * K₂ * R) := by gcongr
      _ = cγ * (Gbar * K₂) := by field_simp
      _ ≤ 1 * (Gbar * K₂) := mul_le_mul_of_nonneg_right hcγ_le1 (mul_nonneg hGb hK₂)
      _ = Gbar * K₂ * 1 := by ring
      _ ≤ Gbar * K₂ * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 (mul_nonneg hGb hK₂)
  set a₄ := delayCoeff4 Abar Cbar β Unorm N M
  have ha₄_le : a₄ ≤ K₄ * (N : ℝ) := by
    dsimp only [a₄]
    rw [delayCoeff4_def]
    calc (2 * β * Abar * Real.sqrt ((N : ℝ) + 1) * ((M : ℝ) + 1) / (M : ℝ)) *
          Unorm * max Abar (Real.sqrt β * Cbar)
        = (2 * β * Abar * Unorm * max Abar (Real.sqrt β * Cbar)) *
            Real.sqrt ((N : ℝ) + 1) * (((M : ℝ) + 1) / (M : ℝ)) := by ring
      _ ≤ (2 * β * Abar * Unorm * max Abar (Real.sqrt β * Cbar)) *
            (2 * (N : ℝ)) * 2 := by
            have hmax_nn : 0 ≤ max Abar (Real.sqrt β * Cbar) := le_trans hA.le (le_max_left _ _)
            have hpre : 0 ≤ 2 * β * Abar * Unorm * max Abar (Real.sqrt β * Cbar) := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrtN1_le hpre) hM_div
              (by positivity) (by positivity)
      _ = K₄ * (N : ℝ) := by rw [hK₄_eq]; ring
  have hterm3 : γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) ≤ c / (6 * (N : ℝ)) := by
    have harg_le : 4 * (a₂ + γ * a₃) * a₄ / α ≤ K₂₃₄ * (N : ℝ) ^ 2 := by
      have ha23 : a₂ + γ * a₃ ≤ (1 + Gbar) * K₂ * (N : ℝ) := by
        have hid : (1 + Gbar) * K₂ * (N : ℝ) = K₂ * (N : ℝ) + Gbar * K₂ * (N : ℝ) := by ring
        linarith only [ha₂_le, hγa₃_le, hid]
      have ha23_nn : 0 ≤ a₂ + γ * a₃ :=
        add_nonneg (delayCoeff2_pos hA hβ hUi hρ hN).le
          (mul_nonneg hγ_pos.le (delayCoeff3_nonneg β hGb hA.le hUi.le hρ N M))
      have ha₄_nn : 0 ≤ a₄ := (delayCoeff4_pos hA hβ hU hM).le
      have hnum : 4 * (a₂ + γ * a₃) * a₄ ≤ 4 * ((1 + Gbar) * K₂ * (N : ℝ)) * (K₄ * (N : ℝ)) := by
        gcongr
      calc 4 * (a₂ + γ * a₃) * a₄ / α
          ≤ (4 * ((1 + Gbar) * K₂ * (N : ℝ)) * (K₄ * (N : ℝ))) / α :=
              div_le_div_of_nonneg_right hnum hα.le
        _ = K₂₃₄ * (N : ℝ) ^ 2 := by rw [hK₂₃₄_eq]; ring
    have hN4_le : (N : ℝ) ^ 4 ≤ R ^ 2 := by nlinarith only [hN2_le_R, hN1]
    have hprod_le : γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α) * (N : ℝ) ^ 2 ≤ c ^ 2 / 36 := by
      have hK₂₃₄ : 0 ≤ K₂₃₄ := by
        rw [hK₂₃₄_eq]
        exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hK₂) hK₄) hα.le
      have h1 : cγ * (36 * (K₂₃₄ + 1)) ≤ c ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hcγ_K₂₃₄
      have h2 : 36 * (cγ * K₂₃₄) + 36 * cγ = cγ * (36 * (K₂₃₄ + 1)) := by ring
      have h3 : cγ * K₂₃₄ ≤ c ^ 2 / 36 := by linarith only [h1, h2, hcγ_pos]
      calc γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α) * (N : ℝ) ^ 2
          ≤ (cγ / R) ^ 2 * (K₂₃₄ * (N : ℝ) ^ 2) * (N : ℝ) ^ 2 := by gcongr
        _ = cγ ^ 2 * K₂₃₄ * ((N : ℝ) ^ 4 / R ^ 2) := by ring
        _ ≤ cγ ^ 2 * K₂₃₄ * 1 := by gcongr; exact (div_le_one (by positivity)).mpr hN4_le
        _ = cγ * (cγ * K₂₃₄) := by ring
        _ ≤ 1 * (cγ * K₂₃₄) := mul_le_mul_of_nonneg_right hcγ_le1 (mul_nonneg hcγ_pos.le hK₂₃₄)
        _ = cγ * K₂₃₄ := one_mul _
        _ ≤ c ^ 2 / 36 := h3
    have hsq_le : γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α) ≤ (c / (6 * (N : ℝ))) ^ 2 := by
      rw [div_pow c (6 * (N : ℝ)) 2, le_div_iff₀ (by positivity)]
      have h36 : γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α) * (6 * (N : ℝ)) ^ 2 =
          36 * (γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α) * (N : ℝ) ^ 2) := by ring
      linarith only [hprod_le, h36]
    have hsqrt_le : Real.sqrt (γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α)) ≤ c / (6 * (N : ℝ)) :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_eq : Real.sqrt (γ ^ 2 * (4 * (a₂ + γ * a₃) * a₄ / α)) =
        γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) := by
      rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ_pos.le]
    linarith only [hsqrt_le, hsqrt_eq]
  have hT2 : sigmaBar Abar β lam ρ N M γ +
      γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) ≤ 1 - cσ / R := by
    have hc_div : c / (2 * R) ≤ c / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by linarith only [hN_le_R])
    have hdiv : cσ / R ≤ c / (2 * (N : ℝ)) := by
      calc cσ / R ≤ (c / 2) / R := div_le_div_of_nonneg_right hcσ2 hR_pos.le
        _ = c / (2 * R) := by ring
        _ ≤ c / (2 * (N : ℝ)) := hc_div
    rw [sigmaBar_def]
    have hid : 1 - c / (N : ℝ) + c / (6 * (N : ℝ)) + c / (6 * (N : ℝ)) +
        c / (6 * (N : ℝ)) = 1 - c / (2 * (N : ℝ)) := by ring
    have hsum : lam + γ * ρ / (M : ℝ) + Real.sqrt (γ * (γ * a₅ + a₆)) +
        γ * Real.sqrt (4 * (a₂ + γ * a₃) * a₄ / α) ≤ 1 - c / (2 * (N : ℝ)) := by
      linarith only [hlam_le, hterm1, hterm2, hterm3, hid]
    linarith only [hsum, hdiv]
  have hσ_le : sigmaStar α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ ≤ 1 - cσ / R := by
    rw [sigmaStar_def]; exact max_le hT1 hT2
  have hρ_le := perronRoot_lyapunovDelayMatrix_le_sigmaStar (Cbar := Cbar)
    hα hG hGb hA hβ hU hUi hlam hρ hN hM hγ_pos hγα.le
  change 0 < γ ∧ γ * α < 1 ∧
    Matrix.perronRoot
      (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ) ≤ 1 - cσ / R
  exact ⟨hγ_pos, hγα, hρ_le.trans hσ_le⟩

/-- Capped variant of `perronRoot_le_one_sub_of_geometric` ensuring `cγ ≤ γCap`. -/
theorem perronRoot_le_one_sub_of_geometric_cap
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm ρ c γCap : ℝ}
    (hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hC : 0 ≤ Cbar)
    (hβ : 0 < β) (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hγCap : 0 < γCap) :
    ∃ cγ cσ : ℝ, 0 < cγ ∧ 0 < cσ ∧ cγ ≤ γCap ∧
      ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 - c / (N : ℝ) →
        let γ := cγ / max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2)
        0 < γ ∧ γ * α < 1 ∧
          Matrix.perronRoot
            (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ) ≤
            1 - cσ / max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2) := by
  set K₁ := Unorm * UinvNorm * Gbar * (Gnorm + 2 * Gbar)
  set K₂ := UinvNorm * (ρ + Abar * Real.sqrt β)
  set K₄ := 8 * β * Abar * Unorm * max Abar (Real.sqrt β * Cbar)
  set K₅ := 4 * β * Abar ^ 2
  set K₂₃₄ := 4 * (1 + Gbar) * K₂ * K₄ / α
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hmax_nn : 0 ≤ max Abar (Real.sqrt β * Cbar) :=
    le_max_of_le_right (mul_nonneg (Real.sqrt_nonneg β) hC)
  have hK₄ : 0 ≤ K₄ := by
    have hpre : 0 ≤ 8 * β * Abar * Unorm := by positivity
    exact mul_nonneg hpre hmax_nn
  have hK₅ : 0 ≤ K₅ := by positivity
  set cγ : ℝ := min γCap (min 1 (min (1 / (2 * α)) (min (α / (4 * (K₁ + 1)))
    (min (c / (6 * (ρ + 1))) (min (c ^ 2 / (36 * (K₅ + 2 * ρ + 1)))
      (c ^ 2 / (36 * (K₂₃₄ + 1))))))))
  have hcγ_pos : 0 < cγ := by positivity
  have hcγ_cap : cγ ≤ γCap := min_le_left _ _
  have hcγ_le1 : cγ ≤ 1 := min_le_right _ _ |>.trans (min_le_left _ _)
  have hcγ_invα : cγ ≤ 1 / (2 * α) :=
    min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _))
  have hcγ_K₁ : cγ ≤ α / (4 * (K₁ + 1)) :=
    min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
      (min_le_left _ _)))
  have hcγ_ρ : cγ ≤ c / (6 * (ρ + 1)) :=
    min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
      (min_le_right _ _ |>.trans (min_le_left _ _))))
  have hcγ_K₅ : cγ ≤ c ^ 2 / (36 * (K₅ + 2 * ρ + 1)) :=
    min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
      (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))))
  have hcγ_K₂₃₄ : cγ ≤ c ^ 2 / (36 * (K₂₃₄ + 1)) :=
    min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
      (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _)))))
  set cσ : ℝ := min (cγ * α / 2) (c / 2)
  have hcσ_pos : 0 < cσ := lt_min (by positivity) (by positivity)
  refine ⟨cγ, cσ, hcγ_pos, hcσ_pos, hcγ_cap, fun N M hN hM lam hlam hlam_le ↦ ?_⟩
  exact perronRoot_le_one_sub_of_params hα hG hGb hA hβ hU hUi hρ hc
    rfl rfl rfl rfl rfl hK₁ hK₂ hK₄ hK₅
    hcγ_pos hcγ_le1 hcγ_invα hcγ_K₁ hcγ_ρ hcγ_K₅ hcγ_K₂₃₄
    (min_le_left _ _) (min_le_right _ _) hN hM hlam hlam_le

/-- **Lemma 3, Part (c)**: for fixed problem parameters and geometric graph
connectivity `λ ≤ 1 - c / N`, choosing `γ = cγ / max(N^2, M^2)` yields `0 < γ`, `γ * α < 1`,
and `perronRoot (Q(γ)) ≤ 1 - cσ / max(N^2, M^2)` uniformly over all `N, M ≥ 1`. -/
theorem perronRoot_le_one_sub_of_geometric
    {α Gnorm Gbar Abar Cbar β Unorm UinvNorm ρ c : ℝ}
    (hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar) (hA : 0 < Abar) (hC : 0 ≤ Cbar)
    (hβ : 0 < β) (hU : 0 < Unorm) (hUi : 0 < UinvNorm) (hρ : 0 ≤ ρ) (hc : 0 < c) :
    ∃ cγ cσ : ℝ, 0 < cγ ∧ 0 < cσ ∧
      ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 - c / (N : ℝ) →
        let γ := cγ / max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2)
        0 < γ ∧ γ * α < 1 ∧
          Matrix.perronRoot
            (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm lam ρ N M γ) ≤
            1 - cσ / max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2) := by
  obtain ⟨cγ, cσ, hcγ_pos, hcσ_pos, _, h⟩ :=
    perronRoot_le_one_sub_of_geometric_cap (γCap := 1)
      hα hG hGb hA hC hβ hU hUi hρ hc zero_lt_one
  exact ⟨cγ, cσ, hcγ_pos, hcσ_pos, h⟩

end Papers.arxiv_1806_00877

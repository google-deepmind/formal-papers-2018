module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and new
   synergetic formula generating infinite set of $\zeta$-cooperative three-parametric
   invariants", arXiv:1810.01697 (v1), https://arxiv.org/abs/1810.01697. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01697.SecondaryHybridFormulas

/-!
# Second Variant of Secondary Hybrid Formula and Ternary Hybrid Formula (Sections 5–6)

This module formalizes Sections 5 and 6 of Jan Moser, `arXiv:1810.01697v1`:

- Eq. `(5.2)` (`betaProd_eq_of_echf1`): solving for $\prod_{r=1}^k \tilde{Z}_\mu^2(\beta_r^k)$
  from ECHF1 (`(2.9)`) at $k_1 = k_2 = k$.
- Repaired Theorem 2 (`theorem2_secondaryHybrid`, eq. `(5.4)`), Remark 6 (`theorem2_degenerate_eq`),
  and Remark 7 (`theorem2_invariant`), fixing the denominator typo $\alpha_0^{3, k_3} - \pi L$
  to $\alpha_0^{4, k_4} - \pi L$.
- Repaired Exact Ternary Complete Hybrid Formula (`exactTernaryCompleteHybridFormula`, eq. `(6.1)`),
  eliminating $(1 + \Delta_4)^{1/\Delta_4} / (1 + \Delta_3)^{1/\Delta_3}$ between `(4.4)` and
  `(5.4)`.

## Main declarations

- `Papers.arxiv_1810_01697.betaProd_eq_of_echf1`
- `Papers.arxiv_1810_01697.theorem2Invariant`,
  `Papers.arxiv_1810_01697.theorem2_secondaryHybrid`,
  `Papers.arxiv_1810_01697.theorem2_degenerate_eq`,
  `Papers.arxiv_1810_01697.theorem2_invariant`
- `Papers.arxiv_1810_01697.exactTernaryCompleteHybridFormula`

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, Section 5 eqs. `(5.1)`–`(5.4)` and Remarks 6–7, Section 6
  eq. `(6.1)`).

## Formalization notes

- Eqs. `(5.4)` (`main.tex:668`) and `(6.1)` (`main.tex:723`) both print
  $\alpha_0^{3, k_3} - \pi L$ in the denominator instead of $\alpha_0^{4, k_4} - \pi L$;
  `theorem2_secondaryHybrid` and `exactTernaryCompleteHybridFormula` formalize the repaired
  statements (see `Counterexamples.lean` and `README.md` `## Formalization Notes`).
- Eq. `(5.4)` (`main.tex:662`) assumes $\Delta_3 \ne \Delta_4$; `theorem2_secondaryHybrid`
  generalizes eq. `(5.4)` to all $\Delta_3, \Delta_4 > 0$, while `theorem2_degenerate_eq`
  records the Remark 6 collapse to $1 = 1$ at $\Delta_3 = \Delta_4$.
-/

public section

open Filter MeasureTheory Real RiemannZeta Set

namespace Papers.arxiv_1810_01697

/-! ### 1. Reverse Secondary Crossbreeding and Theorem 2 (Section 5) -/

/-- Reverse crossbreeding elimination formula `(5.2)`: setting $k_1 = k_2 = k$ in `(2.9)` yields
$$\prod_{r=1}^k \tilde{Z}_\mu^2(\beta_r^k) =
  \left\{\prod_{r=1}^k \tilde{Z}_\mu^2(\alpha_r^{2, k})\right\}\cos^2(\alpha_0^{2, k}) +
  \left\{\prod_{r=1}^k \tilde{Z}_\mu^2(\alpha_r^{1, k})\right\}\sin^2(\alpha_0^{1, k}).$$ -/
theorem betaProd_eq_of_echf1 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k : ℕ, 1 ≤ k → k ≤ k₀ →
          (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r)) =
            (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (alpha2 μ U L k r)) *
                (Real.cos (alpha2 μ U L k 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (alpha1 μ U L k r)) *
                (Real.sin (alpha1 μ U L k 0)) ^ 2 := by
  obtain ⟨L₁, hL₁, h1⟩ := lemma1_sinSq hμ k₀
  obtain ⟨L₂, hL₂, hechf1⟩ := exactCompleteHybridFormula1 hμ k₀
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun L hL U hU k hk1 hk0 ↦ ?_⟩
  obtain ⟨_, _, hpts, _⟩ := h1 L ((le_max_left L₁ L₂).trans hL) U hU k hk1 hk0
  have hPb_pos : 0 < ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r) :=
    Finset.prod_pos fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      exact (hpts r hr.1 hr.2).2.2.2
  have h_eq := hechf1 L ((le_max_right L₁ L₂).trans hL) U hU k k hk1 hk0 hk1 hk0
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h_eq
  have hmul := congrArg (fun x : ℝ ↦
    x * ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r)) h_eq
  rw [one_mul, add_mul] at hmul
  rw [mul_right_comm _ _ (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r)),
    div_mul_cancel₀ _ hPb_pos.ne',
    mul_right_comm _ _ (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r)),
    div_mul_cancel₀ _ hPb_pos.ne'] at hmul
  exact hmul.symm

/-- The repaired left-hand side invariant of Theorem 2 (eq. `(5.4)` and Remark 7), with
denominator $\alpha_0^{4, k_4} - \pi L$. -/
noncomputable def theorem2Invariant (μ : ℝ → ℝ) (U : ℝ) (L k₃ k₄ : ℕ) (Δ₃ Δ₄ : ℝ) : ℝ :=
  ((alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) /
      (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L)) *
    ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
        ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
            (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
          (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
            (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (1 / Δ₃) *
    ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
        ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
            (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
          (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
            (Real.sin (alpha1 μ U L k₄ 0)) ^ 2)) ^ (-(1 / Δ₄))

/-- Definitional expansion of `theorem2Invariant`. -/
theorem theorem2Invariant_def (μ : ℝ → ℝ) (U : ℝ) (L k₃ k₄ : ℕ) (Δ₃ Δ₄ : ℝ) :
    theorem2Invariant μ U L k₃ k₄ Δ₃ Δ₄ =
      ((alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) /
          (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L)) *
        ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
            ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
                (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
                (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (1 / Δ₃) *
        ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
            ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
                (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
                (Real.sin (alpha1 μ U L k₄ 0)) ^ 2)) ^ (-(1 / Δ₄)) := by
  rfl

/-- Pointwise evaluation of `theorem2Invariant`. -/
@[simp]
theorem theorem2Invariant_apply (μ : ℝ → ℝ) (U : ℝ) (L k₃ k₄ : ℕ) (Δ₃ Δ₄ : ℝ) :
    theorem2Invariant μ U L k₃ k₄ Δ₃ Δ₄ =
      ((alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) /
          (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L)) *
        ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
            ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
                (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
                (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (1 / Δ₃) *
        ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
            ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
                (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
                (Real.sin (alpha1 μ U L k₄ 0)) ^ 2)) ^ (-(1 / Δ₄)) := by
  rfl

/-- Repaired Theorem 2 (eq. `(5.4)`, generalized to all $\Delta_3, \Delta_4 > 0$, fixing the
denominator $\alpha_0^{3, k_3} - \pi L$ to $\alpha_0^{4, k_4} - \pi L$):
$$\frac{\alpha_0^{3, k_3} - \pi L}{\alpha_0^{4, k_4} - \pi L}
  \left(\frac{\prod_{r=1}^{k_3} \tilde{Z}_\mu^2(\alpha_r^{3, k_3})}{
    [\prod_{r=1}^{k_3} \tilde{Z}_\mu^2(\alpha_r^{2, k_3})]\cos^2(\alpha_0^{2, k_3}) +
    [\prod_{r=1}^{k_3} \tilde{Z}_\mu^2(\alpha_r^{1, k_3})]\sin^2(\alpha_0^{1, k_3})}
  \right)^{1/\Delta_3}
  \left(\frac{\prod_{r=1}^{k_4} \tilde{Z}_\mu^2(\alpha_r^{4, k_4})}{
    [\prod_{r=1}^{k_4} \tilde{Z}_\mu^2(\alpha_r^{2, k_4})]\cos^2(\alpha_0^{2, k_4}) +
    [\prod_{r=1}^{k_4} \tilde{Z}_\mu^2(\alpha_r^{1, k_4})]\sin^2(\alpha_0^{1, k_4})}
  \right)^{-1/\Delta_4} = \frac{(1 + \Delta_4)^{1/\Delta_4}}{(1 + \Delta_3)^{1/\Delta_3}}.$$ -/
theorem theorem2_secondaryHybrid {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₃ k₄ : ℕ, 1 ≤ k₃ → k₃ ≤ k₀ → 1 ≤ k₄ → k₄ ≤ k₀ →
          ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ →
            ((alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) /
                (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L)) *
              ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
                  ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
                      (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
                    (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
                      (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (1 / Δ₃) *
              ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
                  ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
                      (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
                    (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
                      (Real.sin (alpha1 μ U L k₄ 0)) ^ 2)) ^ (-(1 / Δ₄)) =
              (1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃) := by
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, hechf2⟩ := exactCompleteHybridFormula2 hμ k₀
  obtain ⟨L₃, hL₃, hbeta⟩ := betaProd_eq_of_echf1 hμ k₀
  let L₀ := max L₁ (max L₂ L₃)
  refine ⟨L₀, lt_of_lt_of_le hL₁ (le_max_left L₁ _),
    fun L hL U hU k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 {Δ₃ Δ₄} hΔ₃ hΔ₄ ↦ ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left L₁ _).trans hL
  have hL2 : L₂ ≤ L := ((le_max_left L₂ L₃).trans (le_max_right L₁ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_right L₂ L₃).trans (le_max_right L₁ _)).trans hL
  obtain ⟨_, ha₃_pos, hpts₃, _⟩ := h3 L hL1 U hU k₃ hk₃1 hk₃0 Δ₃ hΔ₃
  obtain ⟨_, ha₄_pos, hpts₄, _⟩ := h3 L hL1 U hU k₄ hk₄1 hk₄0 Δ₄ hΔ₄
  have hPb3_pos : 0 < ∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (betaPt μ U L k₃ r) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃ r hr.1 hr.2).2.2.2
  have hPb4_pos : 0 < ∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄ r hr.1 hr.2).2.2.2
  have hP3_pos : 0 < ∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃ r hr.1 hr.2).2.2.1
  have hP4_pos : 0 < ∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄ r hr.1 hr.2).2.2.1
  have hb3 := (hbeta L hL3 U hU k₃ hk₃1 hk₃0).symm
  have hb4 := (hbeta L hL3 U hU k₄ hk₄1 hk₄0).symm
  have h2 := hechf2 L hL2 U hU k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 Δ₃ Δ₄ hΔ₃ hΔ₄
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h2
  rw [hb3, hb4]
  have hC3_ne : (1 + Δ₃) ^ (1 / Δ₃) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hQ4_pos : 0 < (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
      (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r)) := div_pos hP4_pos hPb4_pos
  have hQ4_ne : ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
      (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r))) ^ (1 / Δ₄) ≠ 0 :=
    (Real.rpow_pos_of_pos hQ4_pos _).ne'
  rw [Real.rpow_neg hQ4_pos.le]
  field_simp [ha₄_pos.ne', hC3_ne, hQ4_ne]
  calc
    (alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) *
          ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
              (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (betaPt μ U L k₃ r))) ^ (1 / Δ₃) *
          (1 + Δ₃) ^ (1 / Δ₃)
        = (1 + Δ₃) ^ (1 / Δ₃) * (alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) *
            ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
              (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (betaPt μ U L k₃ r))) ^ (1 / Δ₃) := by ring
    _ = (1 + Δ₄) ^ (1 / Δ₄) * (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L) *
          ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
            (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r))) ^ (1 / Δ₄) := h2
    _ = (1 + Δ₄) ^ (1 / Δ₄) *
          ((alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L) *
            ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
              (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r))) ^ (1 / Δ₄)) := by ring
    _ = (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L) *
          ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
            (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r))) ^ (1 / Δ₄) *
          (1 + Δ₄) ^ (1 / Δ₄) := by ring

/-- Degenerate case $\Delta_3 = \Delta_4$ (Remark 6): at $\Delta_3 = \Delta_4 = \Delta > 0$,
`theorem2Invariant` reduces identically to $1 = (1 + \Delta)^{1/\Delta} / (1 + \Delta)^{1/\Delta}$;
when in addition $k_3 = k_4$, this collapse is a direct syntactic identity $1 = 1$. -/
theorem theorem2_degenerate_eq {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₃ k₄ : ℕ, 1 ≤ k₃ → k₃ ≤ k₀ → 1 ≤ k₄ → k₄ ≤ k₀ → ∀ Δ : ℝ, 0 < Δ →
          theorem2Invariant μ U L k₃ k₄ Δ Δ = 1 ∧
            (1 + Δ) ^ (1 / Δ) / (1 + Δ) ^ (1 / Δ) = 1 ∧
            (k₃ = k₄ →
              ((alphaPow μ U L k₃ 0 Δ - Real.pi * L) /
                  (alphaPow μ U L k₃ 0 Δ - Real.pi * L)) *
                ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ)) /
                    ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
                        (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
                      (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
                        (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (1 / Δ) *
                ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ)) /
                    ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
                        (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
                      (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
                        (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (-(1 / Δ)) = 1) := by
  obtain ⟨L₀, hL₀, h2⟩ := theorem2_secondaryHybrid hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 Δ hΔ ↦ ?_⟩
  have hC_ne : (1 + Δ) ^ (1 / Δ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hdiv : (1 + Δ) ^ (1 / Δ) / (1 + Δ) ^ (1 / Δ) = 1 := div_self hC_ne
  have hmain := h2 L hL U hU k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 hΔ hΔ
  rw [theorem2Invariant_apply]
  refine ⟨hmain.trans hdiv, hdiv, fun hk_eq ↦ ?_⟩
  subst hk_eq
  simpa only [theorem2Invariant_apply] using hmain.trans hdiv

/-- Three-parametric invariance of Theorem 2 (Remark 7): for all $\Delta_3, \Delta_4 > 0$,
`theorem2Invariant μ U L k₃ k₄ Δ₃ Δ₄` is invariant under arbitrary sampling of
$U \in (0, \pi / 2)$, $L \ge L_0$, and $\{k_3, k_4\} \subset \{1, \dots, k_0\}$. -/
theorem theorem2_invariant {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L₁ L₂ : ℕ, L₀ ≤ L₁ → L₀ ≤ L₂ →
        ∀ U₁ U₂ : ℝ, U₁ ∈ Set.Ioo 0 (Real.pi / 2) → U₂ ∈ Set.Ioo 0 (Real.pi / 2) →
          ∀ k₃ k₄ k₃' k₄' : ℕ,
            1 ≤ k₃ → k₃ ≤ k₀ → 1 ≤ k₄ → k₄ ≤ k₀ →
            1 ≤ k₃' → k₃' ≤ k₀ → 1 ≤ k₄' → k₄' ≤ k₀ →
            ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ →
              theorem2Invariant μ U₁ L₁ k₃ k₄ Δ₃ Δ₄ =
                theorem2Invariant μ U₂ L₂ k₃' k₄' Δ₃ Δ₄ := by
  obtain ⟨L₀, hL₀, h2⟩ := theorem2_secondaryHybrid hμ k₀
  refine ⟨L₀, hL₀, fun L₁ L₂ hL₁ hL₂ U₁ U₂ hU₁ hU₂ k₃ k₄ k₃' k₄'
      hk₃1 hk₃0 hk₄1 hk₄0 hk₃1' hk₃0' hk₄1' hk₄0' {Δ₃ Δ₄} hΔ₃ hΔ₄ ↦ ?_⟩
  rw [theorem2Invariant_apply, theorem2Invariant_apply,
    h2 L₁ hL₁ U₁ hU₁ k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 hΔ₃ hΔ₄,
    h2 L₂ hL₂ U₂ hU₂ k₃' k₄' hk₃1' hk₃0' hk₄1' hk₄0' hΔ₃ hΔ₄]

/-! ### 2. Exact Ternary Complete Hybrid Formula (Section 6, Eq. (6.1)) -/

/-- Repaired Exact Ternary Complete Hybrid Formula (eq. `(6.1)`, fixing the right-hand
denominator $\alpha_0^{3, k_3} - \pi L$ to $\alpha_0^{4, k_4} - \pi L$): eliminating
$(1 + \Delta_4)^{1/\Delta_4} / (1 + \Delta_3)^{1/\Delta_3}$ between Theorems 1 (`(4.4)`) and
2 (`(5.4)`) for $\Delta_3, \Delta_4 > 0$, $\Delta_3 \ne \Delta_4$, and
$1 \le k_1, k_2, k_3, k_4 \le k_0$. -/
theorem exactTernaryCompleteHybridFormula {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₁ k₂ k₃ k₄ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
          1 ≤ k₃ → k₃ ≤ k₀ → 1 ≤ k₄ → k₄ ≤ k₀ →
          ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
            (∏ r ∈ Finset.Icc 1 k₂,
                tildeZSq μ (alpha2 μ U L k₂ r) *
                  (tildeZSq μ (alphaPow μ U L k₂ r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
                  (tildeZSq μ (alphaPow μ U L k₂ r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) /
                ((alphaPow μ U L k₂ 0 Δ₄ - Real.pi * L) /
                    (alphaPow μ U L k₂ 0 Δ₃ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
              (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
            (∏ r ∈ Finset.Icc 1 k₁,
                tildeZSq μ (alpha1 μ U L k₁ r) *
                  (tildeZSq μ (alphaPow μ U L k₁ r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
                  (tildeZSq μ (alphaPow μ U L k₁ r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) /
                ((alphaPow μ U L k₁ 0 Δ₄ - Real.pi * L) /
                    (alphaPow μ U L k₁ 0 Δ₃ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
              (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 =
              ((alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) /
                  (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
                ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
                    ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
                        (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
                      (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
                        (Real.sin (alpha1 μ U L k₃ 0)) ^ 2)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
                ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
                    ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
                        (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
                      (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
                        (Real.sin (alpha1 μ U L k₄ 0)) ^ 2)) ^ (-Δ₃ / (Δ₃ - Δ₄)) := by
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, hthm1⟩ := theorem1_secondaryHybrid hμ k₀
  obtain ⟨L₃, hL₃, hthm2⟩ := theorem2_secondaryHybrid hμ k₀
  obtain ⟨L₄, hL₄, hbeta⟩ := betaProd_eq_of_echf1 hμ k₀
  let L₀ := max (max L₁ L₂) (max L₃ L₄)
  refine ⟨L₀, lt_of_lt_of_le hL₁ ((le_max_left L₁ L₂).trans (le_max_left _ _)),
    fun L hL U hU k₁ k₂ k₃ k₄ hk₁1 hk₁0 hk₂1 hk₂0 hk₃1 hk₃0 hk₄1 hk₄0 {Δ₃ Δ₄} hΔ₃ hΔ₄ hne ↦ ?_⟩
  have hL1 : L₁ ≤ L := ((le_max_left L₁ L₂).trans (le_max_left _ _)).trans hL
  have hL2 : L₂ ≤ L := ((le_max_right L₁ L₂).trans (le_max_left _ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_left L₃ L₄).trans (le_max_right _ _)).trans hL
  have hL4 : L₄ ≤ L := ((le_max_right L₃ L₄).trans (le_max_right _ _)).trans hL
  obtain ⟨_, ha₃_pos, hpts₃, _⟩ := h3 L hL1 U hU k₃ hk₃1 hk₃0 Δ₃ hΔ₃
  obtain ⟨_, ha₄_pos, hpts₄, _⟩ := h3 L hL1 U hU k₄ hk₄1 hk₄0 Δ₄ hΔ₄
  have hPb3_pos : 0 < ∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (betaPt μ U L k₃ r) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃ r hr.1 hr.2).2.2.2
  have hPb4_pos : 0 < ∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (betaPt μ U L k₄ r) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄ r hr.1 hr.2).2.2.2
  have hP3_pos : 0 < ∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃ r hr.1 hr.2).2.2.1
  have hP4_pos : 0 < ∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄ r hr.1 hr.2).2.2.1
  have hD3_pos : 0 <
      (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
          (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
        (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
          (Real.sin (alpha1 μ U L k₃ 0)) ^ 2 := by
    rw [← hbeta L hL4 U hU k₃ hk₃1 hk₃0]; exact hPb3_pos
  have hD4_pos : 0 <
      (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
          (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
        (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
          (Real.sin (alpha1 μ U L k₄ 0)) ^ 2 := by
    rw [← hbeta L hL4 U hU k₄ hk₄1 hk₄0]; exact hPb4_pos
  have h1 := hthm1 L hL2 U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 hΔ₃ hΔ₄ hne
  have h2 := hthm2 L hL3 U hU k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 hΔ₃ hΔ₄
  have hpow := congrArg (fun x : ℝ ↦ x ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄))) h2
  have hQ3_nn : 0 ≤ (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alphaPow μ U L k₃ r Δ₃)) /
      ((∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha2 μ U L k₃ r)) *
          (Real.cos (alpha2 μ U L k₃ 0)) ^ 2 +
        (∏ r ∈ Finset.Icc 1 k₃, tildeZSq μ (alpha1 μ U L k₃ r)) *
          (Real.sin (alpha1 μ U L k₃ 0)) ^ 2) := div_nonneg hP3_pos.le hD3_pos.le
  have hQ4_nn : 0 ≤ (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alphaPow μ U L k₄ r Δ₄)) /
      ((∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha2 μ U L k₄ r)) *
          (Real.cos (alpha2 μ U L k₄ 0)) ^ 2 +
        (∏ r ∈ Finset.Icc 1 k₄, tildeZSq μ (alpha1 μ U L k₄ r)) *
          (Real.sin (alpha1 μ U L k₄ 0)) ^ 2) := div_nonneg hP4_pos.le hD4_pos.le
  have ha_div_nn : 0 ≤ (alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) /
      (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L) := div_nonneg ha₃_pos.le ha₄_pos.le
  have hQ3r_nn : (0 : ℝ) ≤ (_ ^ (1 / Δ₃)) := Real.rpow_nonneg hQ3_nn _
  have hQ4r_nn : (0 : ℝ) ≤ (_ ^ (-(1 / Δ₄))) := Real.rpow_nonneg hQ4_nn _
  have hexp3 : (1 / Δ₃) * ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) = Δ₄ / (Δ₃ - Δ₄) := by
    field_simp [hΔ₃.ne', sub_ne_zero.mpr hne]
  have hexp4 : (-(1 / Δ₄)) * ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) = -Δ₃ / (Δ₃ - Δ₄) := by
    field_simp [hΔ₄.ne', sub_ne_zero.mpr hne]
  rw [Real.mul_rpow (mul_nonneg ha_div_nn hQ3r_nn) hQ4r_nn,
    Real.mul_rpow ha_div_nn hQ3r_nn, ← Real.rpow_mul hQ3_nn, ← Real.rpow_mul hQ4_nn,
    hexp3, hexp4] at hpow
  exact h1.trans hpow.symm

end Papers.arxiv_1810_01697

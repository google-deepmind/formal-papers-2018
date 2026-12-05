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

public import Papers.arxiv_1810_01697.ExactHybridFormulas

/-!
# First Variant of Secondary Hybrid Formula, Theorem 1, and Eqs. (1.1)–(1.5)

This module formalizes Section 4 and the exact parts of Section 1 (`(1.1)`, `(1.4)`–`(1.5)`,
Remarks 1–2, 4–5) of Jan Moser, `arXiv:1810.01697v1`:

- Eq. `(4.2)` (`betaProd_eq_of_echf2`): solving for $\prod_{r=1}^k \tilde{Z}_\mu^2(\beta_r^k)$
  from ECHF2 when $\Delta_3 \ne \Delta_4$.
- Theorem 1 (`theorem1_secondaryHybrid`, eq. `(4.4)`) and Remark 4 (`theorem1_invariant`): the
  two-parametric continuum family of three-parametric invariants.
- Repaired eq. `(1.1)` (`exactSecondaryFormula_oneThird_oneFifth`, $\Delta_3 = 1/3$,
  $\Delta_4 = 1/5$) and Remark 2 (`exactSecondaryFormula_invariant`).
- Eqs. `(1.4)`–`(1.5)` (`nodes_mem_disconnectedSet`): localization of all nodes inside
  $\Delta(\pi L, U, \bar{k})$.

## Main declarations

- `Papers.arxiv_1810_01697.betaProd_eq_of_echf2`
- `Papers.arxiv_1810_01697.theorem1Invariant`,
  `Papers.arxiv_1810_01697.theorem1_secondaryHybrid`,
  `Papers.arxiv_1810_01697.theorem1_invariant`
- `Papers.arxiv_1810_01697.exactSecondaryInvariant`,
  `Papers.arxiv_1810_01697.exactSecondaryFormula_oneThird_oneFifth`,
  `Papers.arxiv_1810_01697.exactSecondaryFormula_invariant`
- `Papers.arxiv_1810_01697.nodes_mem_disconnectedSet`

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, Section 1 eqs. `(1.1)`–`(1.5)` and Remarks 1–2, Section 4
  eqs. `(4.1)`–`(4.4)` and Remarks 4–5).

## Formalization notes

- Eq. `(1.1)` (`main.tex:281`) prints $\cos^2(\alpha_0^{1, k_1})$ in the second summand instead
  of $\sin^2(\alpha_0^{1, k_1})$; `exactSecondaryFormula_oneThird_oneFifth` proves the repaired
  statement (see `Counterexamples.lean` and `README.md` `## Formalization Notes`).
-/

public section

open Filter MeasureTheory Real RiemannZeta Set

namespace Papers.arxiv_1810_01697

/-! ### 1. Solving for the Common $\beta$-Product in Section 4 (Eq. (4.2)) -/

private lemma prod_rpow_pos {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, 0 < g i)
    (p : ℝ) : (∏ i ∈ s, (g i) ^ p) = (∏ i ∈ s, g i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
      have hgi : 0 < g i := hg i (Finset.mem_insert_self i s)
      have hgs : ∀ j ∈ s, 0 < g j := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
      have hps : 0 < ∏ j ∈ s, g j := Finset.prod_pos hgs
      rw [Finset.prod_insert his, Finset.prod_insert his, Real.mul_rpow hgi.le hps.le, ih hgs]

/-- Crossbreeding elimination formula `(4.2)` expressing $\prod_{r=1}^k \tilde{Z}_\mu^2(\beta_r^k)$
in terms of $\alpha_r^{3, k}$ and $\alpha_r^{4, k}$ for $\Delta_3 \ne \Delta_4$. -/
theorem betaProd_eq_of_echf2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k : ℕ, 1 ≤ k → k ≤ k₀ → ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
          (∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r)) =
            (((1 + Δ₃) ^ (1 / Δ₃) / (1 + Δ₄) ^ (1 / Δ₄)) ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃))) *
              (((alphaPow μ U L k 0 Δ₃ - Real.pi * L) /
                  (alphaPow μ U L k 0 Δ₄ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃))) *
              ((∏ r ∈ Finset.Icc 1 k, tildeZSq μ (alphaPow μ U L k r Δ₃)) ^
                (Δ₄ / (Δ₄ - Δ₃))) *
              ((∏ r ∈ Finset.Icc 1 k, tildeZSq μ (alphaPow μ U L k r Δ₄)) ^
                (-(Δ₃ / (Δ₄ - Δ₃)))) := by
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, h2⟩ := exactCompleteHybridFormula2 hμ k₀
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun L hL U hU k hk1 hk0 {Δ₃ Δ₄} hΔ₃ hΔ₄ hne ↦ ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left L₁ L₂).trans hL
  have hL2 : L₂ ≤ L := (le_max_right L₁ L₂).trans hL
  obtain ⟨_, ha₃_pos, hpts₃, _⟩ := h3 L hL1 U hU k hk1 hk0 Δ₃ hΔ₃
  obtain ⟨_, ha₄_pos, hpts₄, _⟩ := h3 L hL1 U hU k hk1 hk0 Δ₄ hΔ₄
  have hechf := h2 L hL2 U hU k k hk1 hk0 hk1 hk0 Δ₃ Δ₄ hΔ₃ hΔ₄
  set Pb : ℝ := ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (betaPt μ U L k r)
  set P₃ : ℝ := ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (alphaPow μ U L k r Δ₃)
  set P₄ : ℝ := ∏ r ∈ Finset.Icc 1 k, tildeZSq μ (alphaPow μ U L k r Δ₄)
  set a₃ : ℝ := alphaPow μ U L k 0 Δ₃ - Real.pi * L
  set a₄ : ℝ := alphaPow μ U L k 0 Δ₄ - Real.pi * L
  set C₃ : ℝ := (1 + Δ₃) ^ (1 / Δ₃)
  set C₄ : ℝ := (1 + Δ₄) ^ (1 / Δ₄)
  have hPb_pos : 0 < Pb := Finset.prod_pos fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    exact (hpts₃ r hr.1 hr.2).2.2.2
  have hP₃_pos : 0 < P₃ := Finset.prod_pos fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    exact (hpts₃ r hr.1 hr.2).2.2.1
  have hP₄_pos : 0 < P₄ := Finset.prod_pos fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    exact (hpts₄ r hr.1 hr.2).2.2.1
  have hC₃_pos : 0 < C₃ := Real.rpow_pos_of_pos (by linarith) _
  have hC₄_pos : 0 < C₄ := Real.rpow_pos_of_pos (by linarith) _
  have hechf' :
      C₃ * a₃ * (P₃ ^ (1 / Δ₃) / Pb ^ (1 / Δ₃)) =
        C₄ * a₄ * (P₄ ^ (1 / Δ₄) / Pb ^ (1 / Δ₄)) := by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at hechf
    change C₃ * a₃ * (P₃ / Pb) ^ (1 / Δ₃) = C₄ * a₄ * (P₄ / Pb) ^ (1 / Δ₄) at hechf
    rwa [Real.div_rpow hP₃_pos.le hPb_pos.le, Real.div_rpow hP₄_pos.le hPb_pos.le] at hechf
  have hdiff_ne : Δ₄ - Δ₃ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hPb3_ne : Pb ^ (1 / Δ₃) ≠ 0 := (Real.rpow_pos_of_pos hPb_pos _).ne'
  have hPb4_ne : Pb ^ (1 / Δ₄) ≠ 0 := (Real.rpow_pos_of_pos hPb_pos _).ne'
  have hP4_ne : P₄ ^ (1 / Δ₄) ≠ 0 := (Real.rpow_pos_of_pos hP₄_pos _).ne'
  have hechf_mul :
      C₃ * a₃ * P₃ ^ (1 / Δ₃) * Pb ^ (1 / Δ₄) = C₄ * a₄ * P₄ ^ (1 / Δ₄) * Pb ^ (1 / Δ₃) := by
    have h := hechf'
    field_simp [hPb3_ne, hPb4_ne] at h
    linear_combination h
  have hPb_pow_eq :
      Pb ^ ((Δ₄ - Δ₃) / (Δ₃ * Δ₄)) =
        (C₃ / C₄) * (a₃ / a₄) * P₃ ^ (1 / Δ₃) * P₄ ^ (-(1 / Δ₄)) := by
    have hsub_exp : (1 / Δ₃ - 1 / Δ₄ : ℝ) = (Δ₄ - Δ₃) / (Δ₃ * Δ₄) := by
      field_simp [hΔ₃.ne', hΔ₄.ne']
    rw [← hsub_exp, Real.rpow_sub hPb_pos, Real.rpow_neg hP₄_pos.le]
    field_simp [hC₄_pos.ne', ha₄_pos.ne', hPb3_ne, hPb4_ne, hP4_ne]
    linear_combination -hechf_mul
  have hpow := congrArg (fun x : ℝ ↦ x ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃))) hPb_pow_eq
  have hexp_pb : ((Δ₄ - Δ₃) / (Δ₃ * Δ₄)) * ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) = 1 := by
    field_simp [hΔ₃.ne', hΔ₄.ne', hdiff_ne]
  have hexp_p3 : (1 / Δ₃) * ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) = Δ₄ / (Δ₄ - Δ₃) := by
    field_simp [hΔ₃.ne', hdiff_ne]
  have hexp_p4 : (-(1 / Δ₄)) * ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) = -(Δ₃ / (Δ₄ - Δ₃)) := by
    field_simp [hΔ₄.ne', hdiff_ne]
  have h1_nn : 0 ≤ (C₃ / C₄) * (a₃ / a₄) :=
    mul_nonneg (div_nonneg hC₃_pos.le hC₄_pos.le) (div_nonneg ha₃_pos.le ha₄_pos.le)
  have hP3r_nn : 0 ≤ P₃ ^ (1 / Δ₃) := (Real.rpow_pos_of_pos hP₃_pos _).le
  have hP4r_nn : 0 ≤ P₄ ^ (-(1 / Δ₄)) := (Real.rpow_pos_of_pos hP₄_pos _).le
  rw [← Real.rpow_mul hPb_pos.le, hexp_pb, Real.rpow_one,
    Real.mul_rpow (mul_nonneg h1_nn hP3r_nn) hP4r_nn,
    Real.mul_rpow h1_nn hP3r_nn,
    Real.mul_rpow (div_nonneg hC₃_pos.le hC₄_pos.le) (div_nonneg ha₃_pos.le ha₄_pos.le),
    ← Real.rpow_mul hP₃_pos.le, ← Real.rpow_mul hP₄_pos.le, hexp_p3, hexp_p4] at hpow
  exact hpow

/-! ### 2. Theorem 1 (Eq. (4.4)) and Three-Parametric Invariance (Remark 4) -/

/-- The left-hand side invariant of Theorem 1 (eq. `(4.4)` and Remark 4). -/
noncomputable def theorem1Invariant (μ : ℝ → ℝ) (U : ℝ) (L k₁ k₂ : ℕ) (Δ₃ Δ₄ : ℝ) : ℝ :=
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
    (Real.sin (alpha1 μ U L k₁ 0)) ^ 2

/-- Definitional expansion of `theorem1Invariant`. -/
theorem theorem1Invariant_def (μ : ℝ → ℝ) (U : ℝ) (L k₁ k₂ : ℕ) (Δ₃ Δ₄ : ℝ) :
    theorem1Invariant μ U L k₁ k₂ Δ₃ Δ₄ =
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
        (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 := by
  rfl

/-- Pointwise evaluation of `theorem1Invariant`. -/
@[simp]
theorem theorem1Invariant_apply (μ : ℝ → ℝ) (U : ℝ) (L k₁ k₂ : ℕ) (Δ₃ Δ₄ : ℝ) :
    theorem1Invariant μ U L k₁ k₂ Δ₃ Δ₄ =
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
        (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 := by
  rfl

private lemma theorem1_term_factor {P_f P_b P₃ P₄ a₃ a₄ C₃ C₄ Δ₃ Δ₄ : ℝ}
    (hP₃ : 0 < P₃) (hP₄ : 0 < P₄)
    (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hne : Δ₃ ≠ Δ₄)
    (hbeta : P_b =
      (C₃ / C₄) ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) *
        (a₃ / a₄) ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) *
        P₃ ^ (Δ₄ / (Δ₄ - Δ₃)) *
        P₄ ^ (-(Δ₃ / (Δ₄ - Δ₃)))) :
    (P_f * P₃ ^ (Δ₄ / (Δ₃ - Δ₄)) * P₄ ^ (-Δ₃ / (Δ₃ - Δ₄))) /
        ((a₄ / a₃) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄))) =
      (C₄ / C₃) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) * (P_f / P_b) := by
  have hsub : Δ₄ - Δ₃ = -(Δ₃ - Δ₄) := by ring
  have h1 : (C₃ / C₄) ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) = (C₄ / C₃) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) := by
    rw [hsub, div_neg, Real.rpow_neg (div_nonneg hC₃.le hC₄.le),
      ← Real.inv_rpow (div_nonneg hC₃.le hC₄.le), inv_div]
  have h2 : (a₃ / a₄) ^ ((Δ₃ * Δ₄) / (Δ₄ - Δ₃)) = (a₄ / a₃) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) := by
    rw [hsub, div_neg, Real.rpow_neg (div_nonneg ha₃.le ha₄.le),
      ← Real.inv_rpow (div_nonneg ha₃.le ha₄.le), inv_div]
  have h3 : P₃ ^ (Δ₄ / (Δ₄ - Δ₃)) = (P₃ ^ (Δ₄ / (Δ₃ - Δ₄)))⁻¹ := by
    rw [hsub, div_neg, Real.rpow_neg hP₃.le]
  have h4 : P₄ ^ (-(Δ₃ / (Δ₄ - Δ₃))) = (P₄ ^ (-Δ₃ / (Δ₃ - Δ₄)))⁻¹ := by
    rw [show -(Δ₃ / (Δ₄ - Δ₃)) = -(-Δ₃ / (Δ₃ - Δ₄)) by
      field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring, Real.rpow_neg hP₄.le]
  rw [hbeta, h1, h2, h3, h4]
  have hC_ne : (C₄ / C₃) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hC₄ hC₃) _).ne'
  have ha_ne : (a₄ / a₃) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos ha₄ ha₃) _).ne'
  have hP3_ne : P₃ ^ (Δ₄ / (Δ₃ - Δ₄)) ≠ 0 := (Real.rpow_pos_of_pos hP₃ _).ne'
  have hP4_ne : P₄ ^ (-Δ₃ / (Δ₃ - Δ₄)) ≠ 0 := (Real.rpow_pos_of_pos hP₄ _).ne'
  field_simp [hC_ne, ha_ne, hP3_ne, hP4_ne]

/-- Theorem 1 (eq. `(4.4)`): exact secondary complete hybrid formula generated by
$\{\sin^2 t, \cos^2 t, (t - \pi L)^{\Delta_3}, (t - \pi L)^{\Delta_4}\}$ for
$\Delta_3, \Delta_4 > 0$, $\Delta_3 \ne \Delta_4$, $U \in (0, \pi / 2)$, and $L \ge L_0$. -/
theorem theorem1_secondaryHybrid {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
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
              ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) := by
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, h1⟩ := exactCompleteHybridFormula1 hμ k₀
  obtain ⟨L₃, hL₃, hbeta⟩ := betaProd_eq_of_echf2 hμ k₀
  let L₀ := max L₁ (max L₂ L₃)
  refine ⟨L₀, lt_of_lt_of_le hL₁ (le_max_left L₁ _),
    fun L hL U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 {Δ₃ Δ₄} hΔ₃ hΔ₄ hne ↦ ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left L₁ _).trans hL
  have hL2 : L₂ ≤ L := ((le_max_left L₂ L₃).trans (le_max_right L₁ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_right L₂ L₃).trans (le_max_right L₁ _)).trans hL
  obtain ⟨_, ha₃_pos2, hpts₃2, _⟩ := h3 L hL1 U hU k₂ hk₂1 hk₂0 Δ₃ hΔ₃
  obtain ⟨_, ha₄_pos2, hpts₄2, _⟩ := h3 L hL1 U hU k₂ hk₂1 hk₂0 Δ₄ hΔ₄
  obtain ⟨_, ha₃_pos1, hpts₃1, _⟩ := h3 L hL1 U hU k₁ hk₁1 hk₁0 Δ₃ hΔ₃
  obtain ⟨_, ha₄_pos1, hpts₄1, _⟩ := h3 L hL1 U hU k₁ hk₁1 hk₁0 Δ₄ hΔ₄
  have hC₃ : 0 < (1 + Δ₃) ^ (1 / Δ₃) := Real.rpow_pos_of_pos (by linarith) _
  have hC₄ : 0 < (1 + Δ₄) ^ (1 / Δ₄) := Real.rpow_pos_of_pos (by linarith) _
  have hP32_pos : 0 < ∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alphaPow μ U L k₂ r Δ₃) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃2 r hr.1 hr.2).2.2.1
  have hP42_pos : 0 < ∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alphaPow μ U L k₂ r Δ₄) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄2 r hr.1 hr.2).2.2.1
  have hP31_pos : 0 < ∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alphaPow μ U L k₁ r Δ₃) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃1 r hr.1 hr.2).2.2.1
  have hP41_pos : 0 < ∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alphaPow μ U L k₁ r Δ₄) :=
    Finset.prod_pos fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄1 r hr.1 hr.2).2.2.1
  have hprod_split2 :
      (∏ r ∈ Finset.Icc 1 k₂,
        tildeZSq μ (alpha2 μ U L k₂ r) *
          (tildeZSq μ (alphaPow μ U L k₂ r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
          (tildeZSq μ (alphaPow μ U L k₂ r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) =
        (∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alpha2 μ U L k₂ r)) *
          (∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alphaPow μ U L k₂ r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
          (∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alphaPow μ U L k₂ r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_rpow_pos _ _ (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃2 r hr.1 hr.2).2.2.1),
      prod_rpow_pos _ _ (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄2 r hr.1 hr.2).2.2.1)]
  have hprod_split1 :
      (∏ r ∈ Finset.Icc 1 k₁,
        tildeZSq μ (alpha1 μ U L k₁ r) *
          (tildeZSq μ (alphaPow μ U L k₁ r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
          (tildeZSq μ (alphaPow μ U L k₁ r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) =
        (∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alpha1 μ U L k₁ r)) *
          (∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alphaPow μ U L k₁ r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
          (∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alphaPow μ U L k₁ r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_rpow_pos _ _ (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₃1 r hr.1 hr.2).2.2.1),
      prod_rpow_pos _ _ (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact (hpts₄1 r hr.1 hr.2).2.2.1)]
  have hterm2 := theorem1_term_factor (P_f := ∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alpha2 μ U L k₂ r))
    hP32_pos hP42_pos ha₃_pos2 ha₄_pos2 hC₃ hC₄ hne
    (hbeta L hL3 U hU k₂ hk₂1 hk₂0 hΔ₃ hΔ₄ hne)
  have hterm1 := theorem1_term_factor (P_f := ∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alpha1 μ U L k₁ r))
    hP31_pos hP41_pos ha₃_pos1 ha₄_pos1 hC₃ hC₄ hne
    (hbeta L hL3 U hU k₁ hk₁1 hk₁0 hΔ₃ hΔ₄ hne)
  have hechf1 := h1 L hL2 U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at hechf1
  rw [hprod_split2, hprod_split1, hterm2, hterm1]
  calc
    ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^ (Δ₃ * Δ₄ / (Δ₃ - Δ₄)) *
          ((∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alpha2 μ U L k₂ r)) /
            ∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (betaPt μ U L k₂ r)) *
          Real.cos (alpha2 μ U L k₂ 0) ^ 2 +
        ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^ (Δ₃ * Δ₄ / (Δ₃ - Δ₄)) *
          ((∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alpha1 μ U L k₁ r)) /
            ∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (betaPt μ U L k₁ r)) *
          Real.sin (alpha1 μ U L k₁ 0) ^ 2
        = ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^ (Δ₃ * Δ₄ / (Δ₃ - Δ₄)) *
          (((∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (alpha2 μ U L k₂ r)) /
              ∏ r ∈ Finset.Icc 1 k₂, tildeZSq μ (betaPt μ U L k₂ r)) *
              Real.cos (alpha2 μ U L k₂ 0) ^ 2 +
            ((∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (alpha1 μ U L k₁ r)) /
              ∏ r ∈ Finset.Icc 1 k₁, tildeZSq μ (betaPt μ U L k₁ r)) *
              Real.sin (alpha1 μ U L k₁ 0) ^ 2) := by ring
    _ = ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^ (Δ₃ * Δ₄ / (Δ₃ - Δ₄)) := by
          rw [hechf1, mul_one]

/-- Three-parametric invariance (Remark 4): for any admissible $\Delta_3 \ne \Delta_4 > 0$,
`theorem1Invariant μ U L k₁ k₂ Δ₃ Δ₄` is invariant under arbitrary sampling of
$U \in (0, \pi / 2)$, $L \ge L_0$, and $\{k_1, k_2\} \subset \{1, \dots, k_0\}$. -/
theorem theorem1_invariant {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L₁ L₂ : ℕ, L₀ ≤ L₁ → L₀ ≤ L₂ →
        ∀ U₁ U₂ : ℝ, U₁ ∈ Set.Ioo 0 (Real.pi / 2) → U₂ ∈ Set.Ioo 0 (Real.pi / 2) →
          ∀ k₁ k₂ k₁' k₂' : ℕ,
            1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
            1 ≤ k₁' → k₁' ≤ k₀ → 1 ≤ k₂' → k₂' ≤ k₀ →
            ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
              theorem1Invariant μ U₁ L₁ k₁ k₂ Δ₃ Δ₄ =
                theorem1Invariant μ U₂ L₂ k₁' k₂' Δ₃ Δ₄ := by
  obtain ⟨L₀, hL₀, hthm1⟩ := theorem1_secondaryHybrid hμ k₀
  refine ⟨L₀, hL₀, fun L₁ L₂ hL₁ hL₂ U₁ U₂ hU₁ hU₂ k₁ k₂ k₁' k₂'
      hk₁1 hk₁0 hk₂1 hk₂0 hk₁1' hk₁0' hk₂1' hk₂0' {Δ₃ Δ₄} hΔ₃ hΔ₄ hne ↦ ?_⟩
  rw [theorem1Invariant_apply, theorem1Invariant_apply,
    hthm1 L₁ hL₁ U₁ hU₁ k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 hΔ₃ hΔ₄ hne,
    hthm1 L₂ hL₂ U₂ hU₂ k₁' k₂' hk₁1' hk₁0' hk₂1' hk₂0' hΔ₃ hΔ₄ hne]

/-! ### 3. Repaired Eq. (1.1), Remark 2, and Disconnected Set Localization (1.4)–(1.5) -/

/-- The left-hand side of the repaired eq. `(1.1)` ($\Delta_3 = 1/3$, $\Delta_4 = 1/5$). -/
noncomputable def exactSecondaryInvariant (μ : ℝ → ℝ) (U : ℝ) (L k₁ k₂ : ℕ) : ℝ :=
  ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
      (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
    (∏ r ∈ Finset.Icc 1 k₂,
      |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
        |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
        |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5) *
    (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
  ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
      (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
    (∏ r ∈ Finset.Icc 1 k₁,
      |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
        |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
        |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) *
    (Real.sin (alpha1 μ U L k₁ 0)) ^ 2

/-- Definitional expansion of `exactSecondaryInvariant`. -/
theorem exactSecondaryInvariant_def (μ : ℝ → ℝ) (U : ℝ) (L k₁ k₂ : ℕ) :
    exactSecondaryInvariant μ U L k₁ k₂ =
      ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₂,
          |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5) *
        (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
      ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₁,
          |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) *
        (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 := by
  rfl

/-- Pointwise evaluation of `exactSecondaryInvariant`. -/
@[simp]
theorem exactSecondaryInvariant_apply (μ : ℝ → ℝ) (U : ℝ) (L k₁ k₂ : ℕ) :
    exactSecondaryInvariant μ U L k₁ k₂ =
      ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₂,
          |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5) *
        (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
      ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₁,
          |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) *
        (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 := by
  rfl

private lemma exactSecondary_factor_rew {μ : ℝ → ℝ} {t₁ t₃ t₄ : ℝ}
    (hω₁ : 0 < omega μ t₁) (hω₃ : 0 < omega μ t₃) (hω₄ : 0 < omega μ t₄) :
    tildeZSq μ t₁ * (tildeZSq μ t₃) ^ ((1 / 5 : ℝ) / ((1 / 3 : ℝ) - 1 / 5)) *
        (tildeZSq μ t₄) ^ (-(1 / 3 : ℝ) / ((1 / 3 : ℝ) - 1 / 5)) =
      |tildeZ μ t₁| ^ 2 * |tildeZ μ t₃| ^ 3 / |tildeZ μ t₄| ^ 5 := by
  have hexp3 : ((1 / 5 : ℝ) / ((1 / 3 : ℝ) - 1 / 5)) = 3 / 2 := by norm_num
  have hexp4 : (-(1 / 3 : ℝ) / ((1 / 3 : ℝ) - 1 / 5)) = -5 / 2 := by norm_num
  rw [hexp3, hexp4, tildeZSq_eq_abs_tildeZ_sq hω₁, tildeZSq_eq_abs_tildeZ_sq hω₃,
    tildeZSq_eq_abs_tildeZ_sq hω₄]
  have hm3 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hm4 : ((2 : ℕ) : ℝ) * (-5 / 2 : ℝ) = -((5 : ℕ) : ℝ) := by norm_num
  have hr3 : (|tildeZ μ t₃| ^ 2) ^ (3 / 2 : ℝ) = |tildeZ μ t₃| ^ 3 := by
    rw [← Real.rpow_natCast |tildeZ μ t₃| 2, ← Real.rpow_mul (abs_nonneg _), hm3,
      Real.rpow_natCast]
  have hr4 : (|tildeZ μ t₄| ^ 2) ^ (-5 / 2 : ℝ) = (|tildeZ μ t₄| ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast |tildeZ μ t₄| 2, ← Real.rpow_mul (abs_nonneg _), hm4,
      Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
  rw [hr3, hr4, div_eq_mul_inv]

/-- Repaired exact secondary complete hybrid formula (eq. `(1.1)`, Remark 5):
at $\Delta_3 = 1/3$ and $\Delta_4 = 1/5$ (with $\sin^2(\alpha_0^{1, k_1})$ in the second
summand),
$$\left(\frac{\alpha_0^{3, k_2} - \pi L}{\alpha_0^{4, k_2} - \pi L}\right)^{1/2}
  \left\{\prod_{r=1}^{k_2} \frac{\lvert\tilde{Z}_\mu(\alpha_r^{2, k_2})\rvert^2
    \lvert\tilde{Z}_\mu(\alpha_r^{3, k_2})\rvert^3}{\lvert\tilde{Z}_\mu(\alpha_r^{4, k_2})\rvert^5}
  \right\} \cos^2(\alpha_0^{2, k_2}) +
\left(\frac{\alpha_0^{3, k_1} - \pi L}{\alpha_0^{4, k_1} - \pi L}\right)^{1/2}
  \left\{\prod_{r=1}^{k_1} \frac{\lvert\tilde{Z}_\mu(\alpha_r^{1, k_1})\rvert^2
    \lvert\tilde{Z}_\mu(\alpha_r^{3, k_1})\rvert^3}{\lvert\tilde{Z}_\mu(\alpha_r^{4, k_1})\rvert^5}
  \right\} \sin^2(\alpha_0^{1, k_1}) = \frac{81}{250} \sqrt{10}.$$ -/
theorem exactSecondaryFormula_oneThird_oneFifth {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
          ((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
              (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
            (∏ r ∈ Finset.Icc 1 k₂,
              |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
                |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
                |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5) *
            (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
          ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
              (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
            (∏ r ∈ Finset.Icc 1 k₁,
              |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
                |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
                |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) *
            (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 =
            (81 / 250 : ℝ) * Real.sqrt 10 := by
  obtain ⟨L₁, hL₁, hsetup⟩ := exists_L0_exact_setup hμ k₀
  obtain ⟨L₂, hL₂, hthm1⟩ := theorem1_secondaryHybrid hμ k₀
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun L hL U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 ↦ ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left L₁ L₂).trans hL
  have hL2 : L₂ ≤ L := (le_max_right L₁ L₂).trans hL
  have hΔ₃ : (0 : ℝ) < 1 / 3 := by norm_num
  have hΔ₄ : (0 : ℝ) < 1 / 5 := by norm_num
  have hne : (1 / 3 : ℝ) ≠ 1 / 5 := by norm_num
  have hlt : Real.pi * L < Real.pi * L + U := by linarith [hU.1]
  have hf1 := (hsetup L hL1 U hU).2.2 k₁ hk₁1 hk₁0 sinSqWeight (isZetaAdmissibleOn_sinSqWeight hlt)
  have hf2 := (hsetup L hL1 U hU).2.2 k₂ hk₂1 hk₂0 cosSqWeight (isZetaAdmissibleOn_cosSqWeight hlt)
  have hf31 := (hsetup L hL1 U hU).2.2 k₁ hk₁1 hk₁0 (shiftedPowWeight (Real.pi * L) (1 / 3))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₃)
  have hf41 := (hsetup L hL1 U hU).2.2 k₁ hk₁1 hk₁0 (shiftedPowWeight (Real.pi * L) (1 / 5))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₄)
  have hf32 := (hsetup L hL1 U hU).2.2 k₂ hk₂1 hk₂0 (shiftedPowWeight (Real.pi * L) (1 / 3))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₃)
  have hf42 := (hsetup L hL1 U hU).2.2 k₂ hk₂1 hk₂0 (shiftedPowWeight (Real.pi * L) (1 / 5))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₄)
  have ha32_pos : 0 < alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L := by
    rw [alphaPow_apply]; exact sub_pos.mpr hf32.1.1
  have ha42_pos : 0 < alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L := by
    rw [alphaPow_apply]; exact sub_pos.mpr hf42.1.1
  have ha31_pos : 0 < alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L := by
    rw [alphaPow_apply]; exact sub_pos.mpr hf31.1.1
  have ha41_pos : 0 < alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L := by
    rw [alphaPow_apply]; exact sub_pos.mpr hf41.1.1
  have h1 := hthm1 L hL2 U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 hΔ₃ hΔ₄ hne
  have hexp_half : ((1 / 3 : ℝ) * (1 / 5)) / ((1 / 3 : ℝ) - 1 / 5) = 1 / 2 := by norm_num
  have hdiv2 :
      ((alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L) /
          (alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L)) ^
          (((1 / 3 : ℝ) * (1 / 5)) / ((1 / 3 : ℝ) - 1 / 5)) =
        (((alphaPow μ U L k₂ 0 (1 / 3) - Real.pi * L) /
            (alphaPow μ U L k₂ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [hexp_half, ← Real.inv_rpow (div_nonneg ha32_pos.le ha42_pos.le), inv_div]
  have hdiv1 :
      ((alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L) /
          (alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L)) ^
          (((1 / 3 : ℝ) * (1 / 5)) / ((1 / 3 : ℝ) - 1 / 5)) =
        (((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
            (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [hexp_half, ← Real.inv_rpow (div_nonneg ha31_pos.le ha41_pos.le), inv_div]
  have hprod2 :
      (∏ r ∈ Finset.Icc 1 k₂,
        tildeZSq μ (alpha2 μ U L k₂ r) *
          (tildeZSq μ (alphaPow μ U L k₂ r (1 / 3))) ^ ((1 / 5 : ℝ) / ((1 / 3 : ℝ) - 1 / 5)) *
          (tildeZSq μ (alphaPow μ U L k₂ r (1 / 5))) ^
            (-(1 / 3 : ℝ) / ((1 / 3 : ℝ) - 1 / 5))) =
        ∏ r ∈ Finset.Icc 1 k₂,
          |tildeZ μ (alpha2 μ U L k₂ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₂ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₂ r (1 / 5))| ^ 5 := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    exact exactSecondary_factor_rew
      (by rw [alpha2_apply]; exact (hf2.2.2.1 r hr.1 hr.2).2.2.1)
      (by rw [alphaPow_apply]; exact (hf32.2.2.1 r hr.1 hr.2).2.2.1)
      (by rw [alphaPow_apply]; exact (hf42.2.2.1 r hr.1 hr.2).2.2.1)
  have hprod1 :
      (∏ r ∈ Finset.Icc 1 k₁,
        tildeZSq μ (alpha1 μ U L k₁ r) *
          (tildeZSq μ (alphaPow μ U L k₁ r (1 / 3))) ^ ((1 / 5 : ℝ) / ((1 / 3 : ℝ) - 1 / 5)) *
          (tildeZSq μ (alphaPow μ U L k₁ r (1 / 5))) ^
            (-(1 / 3 : ℝ) / ((1 / 3 : ℝ) - 1 / 5))) =
        ∏ r ∈ Finset.Icc 1 k₁,
          |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5 := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    exact exactSecondary_factor_rew
      (by rw [alpha1_apply]; exact (hf1.2.2.1 r hr.1 hr.2).2.2.1)
      (by rw [alphaPow_apply]; exact (hf31.2.2.1 r hr.1 hr.2).2.2.1)
      (by rw [alphaPow_apply]; exact (hf41.2.2.1 r hr.1 hr.2).2.2.1)
  have hrhs :
      ((1 + (1 / 5 : ℝ)) ^ (1 / (1 / 5 : ℝ)) / (1 + (1 / 3 : ℝ)) ^ (1 / (1 / 3 : ℝ))) ^
          (((1 / 3 : ℝ) * (1 / 5)) / ((1 / 3 : ℝ) - 1 / 5)) =
        (81 / 250 : ℝ) * Real.sqrt 10 := by
    rw [hexp_half, show (1 / (1 / 5 : ℝ) : ℝ) = (5 : ℕ) by norm_num,
      show (1 / (1 / 3 : ℝ) : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast,
      show (1 + (1 / 5 : ℝ)) ^ 5 / (1 + (1 / 3 : ℝ)) ^ 3 = (81 / 250 : ℝ) ^ 2 * 10 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  rw [hprod2, hprod1, hdiv2, hdiv1, hrhs, div_inv_eq_mul, div_inv_eq_mul] at h1
  simpa only [mul_comm _ (_ ^ (1 / 2 : ℝ)), mul_assoc] using h1

/-- Three-parametric invariance (Remark 2): `exactSecondaryInvariant μ U L k₁ k₂` evaluates to
$\frac{81}{250}\sqrt{10}$ independently of $U \in (0, \pi / 2)$, $L \ge L_0$, and
$\{k_1, k_2\} \subset \{1, \dots, k_0\}$. -/
theorem exactSecondaryFormula_invariant {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L₁ L₂ : ℕ, L₀ ≤ L₁ → L₀ ≤ L₂ →
        ∀ U₁ U₂ : ℝ, U₁ ∈ Set.Ioo 0 (Real.pi / 2) → U₂ ∈ Set.Ioo 0 (Real.pi / 2) →
          ∀ k₁ k₂ k₁' k₂' : ℕ,
            1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
            1 ≤ k₁' → k₁' ≤ k₀ → 1 ≤ k₂' → k₂' ≤ k₀ →
            exactSecondaryInvariant μ U₁ L₁ k₁ k₂ =
              exactSecondaryInvariant μ U₂ L₂ k₁' k₂' := by
  obtain ⟨L₀, hL₀, h11⟩ := exactSecondaryFormula_oneThird_oneFifth hμ k₀
  refine ⟨L₀, hL₀, fun L₁ L₂ hL₁ hL₂ U₁ U₂ hU₁ hU₂ k₁ k₂ k₁' k₂'
      hk₁1 hk₁0 hk₂1 hk₂0 hk₁1' hk₁0' hk₂1' hk₂0' ↦ ?_⟩
  rw [exactSecondaryInvariant_apply, exactSecondaryInvariant_apply,
    h11 L₁ hL₁ U₁ hU₁ k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0,
    h11 L₂ hL₂ U₂ hU₂ k₁' k₂' hk₁1' hk₁0' hk₂1' hk₂0']

/-- Localization of all nodes `(1.4)` inside the $\zeta$-disconnected set
$\Delta(\pi L, U, \bar{k})$ of eq. `(1.5)` ($\bar{k} = \max(k_1, k_2) \le k_0$). -/
theorem nodes_mem_disconnectedSet {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
          alpha1 μ U L k₁ 0 ∈ disconnectedSet μ L U (max k₁ k₂) ∧
          alpha2 μ U L k₂ 0 ∈ disconnectedSet μ L U (max k₁ k₂) ∧
          (∀ Δ : ℝ, 0 < Δ →
            alphaPow μ U L k₁ 0 Δ ∈ disconnectedSet μ L U (max k₁ k₂) ∧
            alphaPow μ U L k₂ 0 Δ ∈ disconnectedSet μ L U (max k₁ k₂)) ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ k₁ →
            alpha1 μ U L k₁ r ∈ disconnectedSet μ L U (max k₁ k₂) ∧
            betaPt μ U L k₁ r ∈ disconnectedSet μ L U (max k₁ k₂) ∧
            ∀ Δ : ℝ, 0 < Δ →
              alphaPow μ U L k₁ r Δ ∈ disconnectedSet μ L U (max k₁ k₂)) ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ k₂ →
            alpha2 μ U L k₂ r ∈ disconnectedSet μ L U (max k₁ k₂) ∧
            betaPt μ U L k₂ r ∈ disconnectedSet μ L U (max k₁ k₂) ∧
            ∀ Δ : ℝ, 0 < Δ →
              alphaPow μ U L k₂ r Δ ∈ disconnectedSet μ L U (max k₁ k₂)) := by
  obtain ⟨L₀, hL₀, hsetup⟩ := exists_L0_exact_setup hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 ↦ ?_⟩
  have hlt : Real.pi * L < Real.pi * L + U := by linarith [hU.1]
  have hf1 := (hsetup L hL U hU).2.2 k₁ hk₁1 hk₁0 sinSqWeight (isZetaAdmissibleOn_sinSqWeight hlt)
  have hf2 := (hsetup L hL U hU).2.2 k₂ hk₂1 hk₂0 cosSqWeight (isZetaAdmissibleOn_cosSqWeight hlt)
  have ha10 : alpha1 μ U L k₁ 0 ∈ disconnectedSet μ L U (max k₁ k₂) := by
    rw [mem_disconnectedSet]
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [disconnectedComponent_def, jacobsLadderRevIter_zero, jacobsLadderRevIter_zero,
      alpha1_apply]
    exact ⟨hf1.1.1.le, hf1.1.2.le⟩
  have ha20 : alpha2 μ U L k₂ 0 ∈ disconnectedSet μ L U (max k₁ k₂) := by
    rw [mem_disconnectedSet]
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [disconnectedComponent_def, jacobsLadderRevIter_zero, jacobsLadderRevIter_zero,
      alpha2_apply]
    exact ⟨hf2.1.1.le, hf2.1.2.le⟩
  refine ⟨ha10, ha20, fun Δ hΔ ↦ ?_, fun r hr1 hrk ↦ ?_, fun r hr2 hrk ↦ ?_⟩
  · have hfp1 := (hsetup L hL U hU).2.2 k₁ hk₁1 hk₁0 (shiftedPowWeight (Real.pi * L) Δ)
      (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ)
    have hfp2 := (hsetup L hL U hU).2.2 k₂ hk₂1 hk₂0 (shiftedPowWeight (Real.pi * L) Δ)
      (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ)
    constructor <;> rw [mem_disconnectedSet] <;> refine ⟨0, Nat.zero_le _, ?_⟩ <;>
      rw [disconnectedComponent_def, jacobsLadderRevIter_zero, jacobsLadderRevIter_zero,
        alphaPow_apply]
    · exact ⟨hfp1.1.1.le, hfp1.1.2.le⟩
    · exact ⟨hfp2.1.1.le, hfp2.1.2.le⟩
  · obtain ⟨ha, hb, _⟩ := hf1.2.2.1 r hr1 hrk
    refine ⟨?_, ?_, fun Δ hΔ ↦ ?_⟩
    · rw [mem_disconnectedSet]
      refine ⟨r, hrk.trans (le_max_left k₁ k₂), ?_⟩
      rw [disconnectedComponent_def, alpha1_apply]
      exact ⟨ha.1.le, ha.2.le⟩
    · rw [mem_disconnectedSet]
      refine ⟨r, hrk.trans (le_max_left k₁ k₂), ?_⟩
      rw [disconnectedComponent_def]
      exact ⟨hb.1.le, hb.2.le⟩
    · have hfp := (hsetup L hL U hU).2.2 k₁ hk₁1 hk₁0 (shiftedPowWeight (Real.pi * L) Δ)
        (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ)
      rw [mem_disconnectedSet]
      refine ⟨r, hrk.trans (le_max_left k₁ k₂), ?_⟩
      rw [disconnectedComponent_def, alphaPow_apply]
      have har := (hfp.2.2.1 r hr1 hrk).1
      exact ⟨har.1.le, har.2.le⟩
  · obtain ⟨ha, hb, _⟩ := hf2.2.2.1 r hr2 hrk
    refine ⟨?_, ?_, fun Δ hΔ ↦ ?_⟩
    · rw [mem_disconnectedSet]
      refine ⟨r, hrk.trans (le_max_right k₁ k₂), ?_⟩
      rw [disconnectedComponent_def, alpha2_apply]
      exact ⟨ha.1.le, ha.2.le⟩
    · rw [mem_disconnectedSet]
      refine ⟨r, hrk.trans (le_max_right k₁ k₂), ?_⟩
      rw [disconnectedComponent_def]
      exact ⟨hb.1.le, hb.2.le⟩
    · have hfp := (hsetup L hL U hU).2.2 k₂ hk₂1 hk₂0 (shiftedPowWeight (Real.pi * L) Δ)
        (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ)
      rw [mem_disconnectedSet]
      refine ⟨r, hrk.trans (le_max_right k₁ k₂), ?_⟩
      rw [disconnectedComponent_def, alphaPow_apply]
      have har := (hfp.2.2.1 r hr2 hrk).1
      exact ⟨har.1.le, har.2.le⟩

end Papers.arxiv_1810_01697

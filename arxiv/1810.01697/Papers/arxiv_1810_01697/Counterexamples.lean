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

public import Papers.arxiv_1810_01697.AsymptoticHybridFormula
public import Papers.arxiv_1810_01697.TernaryHybridFormulas

/-!
# Statement-Discrepancy Counterexamples and Intended-Domain Non-Vacuity

This module proves explicit disproofs for the compiled statement discrepancies in
`arXiv:1810.01697v1` and establishes joint intended-domain non-vacuity on
`RiemannZeta.standardLadderCutoff`:

1. `printed_eq_1_1_false`, `printed_eq_1_1_counterexample`: the printed eq. `(1.1)`
   (`main.tex:281`) writes $\cos^2(\alpha_0^{1, k_1})$ in the second summand instead of
   $\sin^2(\alpha_0^{1, k_1})$, making the LHS strictly larger than $\frac{81}{250}\sqrt{10}$
   whenever $U \in (0, \pi / 4]$ and $L \ge L_0$.
2. `printed_eq_5_4_false`, `printed_eq_5_4_counterexample`: the printed eq. `(5.4)`
   (`main.tex:668`) writes $(\alpha_0^{3, k_3} - \pi L) / (\alpha_0^{3, k_3} - \pi L)$ (`= 1`)
   instead of $\alpha_0^{4, k_4} - \pi L$ in the denominator, which fails at $k_3 = k_4 = 1$
   on $\{(\Delta_3, \Delta_4) = (1, 2), (1, 3)\}$ via strict monotonicity of $\varphi_1$.
3. `printed_eq_6_1_false`, `printed_eq_6_1_counterexample`: the printed eq. `(6.1)`
   (`main.tex:723`) carries the identical denominator typo, which fails on the same parameters.
4. `intended_domain_joint_nonvacuity`: verifies on `RiemannZeta.standardLadderCutoff`,
   $k_0 = 2$, $U = \pi / 4$, $(k_1, k_2, k_3, k_4) = (1, 2, 1, 2)$, and
   $(\Delta_3, \Delta_4) = (1/3, 1/5)$ that component disjointness (`0, 1, 2`), node localization,
   $\tilde{Z}^2 > 0$, critical-line nonvanishing, `(4.4)`, repaired `(1.1)`, repaired `(5.4)`,
   and `(1.6)` set-distance divergence hold simultaneously.

## Main declarations

- `Papers.arxiv_1810_01697.printed_eq_1_1_false`
- `Papers.arxiv_1810_01697.printed_eq_1_1_counterexample`
- `Papers.arxiv_1810_01697.printed_eq_5_4_false`
- `Papers.arxiv_1810_01697.printed_eq_5_4_counterexample`
- `Papers.arxiv_1810_01697.printed_eq_6_1_false`
- `Papers.arxiv_1810_01697.printed_eq_6_1_counterexample`
- `Papers.arxiv_1810_01697.intended_domain_joint_nonvacuity`

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, eqs. `(1.1)` at line 281, `(5.4)` at line 668, and `(6.1)`
  at line 723).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real RiemannZeta Set

namespace Papers.arxiv_1810_01697

/-! ### 1. Disproof of Printed Eq. (1.1) -/

private lemma sin_sq_lt_cos_sq_of_mem_pi_mul_add {L : ℕ} {t U : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi * L) (Real.pi * L + U)) (hU : U ≤ Real.pi / 4) :
    (Real.sin t) ^ 2 < (Real.cos t) ^ 2 := by
  let x := t - Real.pi * L
  have hx_pos : 0 < x := sub_pos.mpr ht.1
  have hx_lt : x < Real.pi / 4 := (sub_lt_iff_lt_add'.mpr ht.2).trans_le hU
  have hx_pi : x < Real.pi := hx_lt.trans (by linarith [Real.pi_pos])
  have ht_eq : t = x + (L : ℝ) * Real.pi := by dsimp only [x]; ring
  have hsin_sq : (Real.sin t) ^ 2 = (Real.sin x) ^ 2 := by
    rw [ht_eq, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm L 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hcos_sq : (Real.cos t) ^ 2 = (Real.cos x) ^ 2 := by
    rw [ht_eq, Real.cos_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm L 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_pi
  have hsin_lt : Real.sin x < Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx_lt
  have hcos_gt : Real.cos (Real.pi / 4) < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx_pos.le, hx_pi.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx_lt
  have hsc : Real.sin x < Real.cos x := by
    linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
  rw [hsin_sq, hcos_sq]
  nlinarith

/-- Disproof of the printed form of eq. `(1.1)` (`main.tex:281`): replacing
$\sin^2(\alpha_0^{1, k_1})$ by $\cos^2(\alpha_0^{1, k_1})$ makes the left-hand side strictly
greater than $\frac{81}{250}\sqrt{10}$ for all $U \in (0, \pi / 4]$, $L \ge L_0$, and
$1 \le k_1, k_2 \le k_0$. -/
theorem printed_eq_1_1_false {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioc 0 (Real.pi / 4) →
        ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
          (81 / 250 : ℝ) * Real.sqrt 10 <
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
              (Real.cos (alpha1 μ U L k₁ 0)) ^ 2 := by
  obtain ⟨L₁, hL₁, hsetup⟩ := exists_L0_exact_setup hμ k₀
  obtain ⟨L₂, hL₂, h11⟩ := exactSecondaryFormula_oneThird_oneFifth hμ k₀
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun L hL U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 ↦ ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left L₁ L₂).trans hL
  have hL2 : L₂ ≤ L := (le_max_right L₁ L₂).trans hL
  have hU_full : U ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hU.1, by linarith [hU.2, Real.pi_pos]⟩
  have hlt : Real.pi * L < Real.pi * L + U := by linarith [hU.1]
  have hΔ₃ : (0 : ℝ) < 1 / 3 := by norm_num
  have hΔ₄ : (0 : ℝ) < 1 / 5 := by norm_num
  have hf1 := (hsetup L hL1 U hU_full).2.2 k₁ hk₁1 hk₁0 sinSqWeight
    (isZetaAdmissibleOn_sinSqWeight hlt)
  have hf31 := (hsetup L hL1 U hU_full).2.2 k₁ hk₁1 hk₁0
    (shiftedPowWeight (Real.pi * L) (1 / 3))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₃)
  have hf41 := (hsetup L hL1 U hU_full).2.2 k₁ hk₁1 hk₁0
    (shiftedPowWeight (Real.pi * L) (1 / 5))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt hΔ₄)
  have ha31_pos : 0 < alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L := by
    rw [alphaPow_apply]; exact sub_pos.mpr hf31.1.1
  have ha41_pos : 0 < alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L := by
    rw [alphaPow_apply]; exact sub_pos.mpr hf41.1.1
  have hprod1_pos :
      0 < ∏ r ∈ Finset.Icc 1 k₁,
        |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
          |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
          |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5 := by
    refine Finset.prod_pos fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hZ1 : 0 < |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 := by
      rw [alpha1_apply, ← tildeZSq_eq_abs_tildeZ_sq (hf1.2.2.1 r hr.1 hr.2).2.2.1]
      exact (hf1.2.2.1 r hr.1 hr.2).2.2.2.2.1
    have hZ3 : 0 < |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 := by
      have hsq : 0 < |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 2 := by
        rw [alphaPow_apply, ← tildeZSq_eq_abs_tildeZ_sq (hf31.2.2.1 r hr.1 hr.2).2.2.1]
        exact (hf31.2.2.1 r hr.1 hr.2).2.2.2.2.1
      exact pow_pos (sq_pos_iff.mp hsq |> abs_pos.mpr ∘ abs_ne_zero.mp) 3
    have hZ4 : 0 < |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5 := by
      have hsq : 0 < |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 2 := by
        rw [alphaPow_apply, ← tildeZSq_eq_abs_tildeZ_sq (hf41.2.2.1 r hr.1 hr.2).2.2.1]
        exact (hf41.2.2.1 r hr.1 hr.2).2.2.2.2.1
      exact pow_pos (sq_pos_iff.mp hsq |> abs_pos.mpr ∘ abs_ne_zero.mp) 5
    exact div_pos (mul_pos hZ1 hZ3) hZ4
  have hM1_pos :
      0 < ((alphaPow μ U L k₁ 0 (1 / 3) - Real.pi * L) /
          (alphaPow μ U L k₁ 0 (1 / 5) - Real.pi * L)) ^ (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 k₁,
          |tildeZ μ (alpha1 μ U L k₁ r)| ^ 2 *
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 3))| ^ 3 /
            |tildeZ μ (alphaPow μ U L k₁ r (1 / 5))| ^ 5) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos ha31_pos ha41_pos) _) hprod1_pos
  have ha10_mem : alpha1 μ U L k₁ 0 ∈ Set.Ioo (Real.pi * L) (Real.pi * L + U) := by
    rw [alpha1_apply]; exact hf1.1
  have hsin_lt_cos := sin_sq_lt_cos_sq_of_mem_pi_mul_add ha10_mem hU.2
  have heq := h11 L hL2 U hU_full k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0
  linarith [mul_lt_mul_of_pos_left hsin_lt_cos hM1_pos]

/-- Concrete canonical witness refuting printed eq. `(1.1)` on
`RiemannZeta.standardLadderCutoff`, $U = \pi / 4$, and $(k_1, k_2) = (1, 2)$. -/
theorem printed_eq_1_1_counterexample :
    ∃ L : ℕ, 0 < L ∧
      ((alphaPow standardLadderCutoff (Real.pi / 4) L 2 0 (1 / 3) - Real.pi * L) /
          (alphaPow standardLadderCutoff (Real.pi / 4) L 2 0 (1 / 5) - Real.pi * L)) ^
          (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 2,
          |tildeZ standardLadderCutoff (alpha2 standardLadderCutoff (Real.pi / 4) L 2 r)| ^ 2 *
            |tildeZ standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 2 r (1 / 3))| ^ 3 /
            |tildeZ standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 2 r (1 / 5))| ^ 5) *
        (Real.cos (alpha2 standardLadderCutoff (Real.pi / 4) L 2 0)) ^ 2 +
      ((alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 (1 / 3) - Real.pi * L) /
          (alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 (1 / 5) - Real.pi * L)) ^
          (1 / 2 : ℝ) *
        (∏ r ∈ Finset.Icc 1 1,
          |tildeZ standardLadderCutoff (alpha1 standardLadderCutoff (Real.pi / 4) L 1 r)| ^ 2 *
            |tildeZ standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r (1 / 3))| ^ 3 /
            |tildeZ standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r (1 / 5))| ^ 5) *
        (Real.cos (alpha1 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 ≠
        (81 / 250 : ℝ) * Real.sqrt 10 := by
  obtain ⟨L₀, hL₀, hfalse⟩ := printed_eq_1_1_false isAdmissibleLadderCutoff_standard 2
  refine ⟨L₀, hL₀, ?_⟩
  have hlt := hfalse L₀ le_rfl (Real.pi / 4) ⟨by positivity, le_rfl⟩ 1 2
    le_rfl (by omega) (by omega) le_rfl
  exact hlt.ne'

/-! ### 2. Disproofs of Printed Eqs. (5.4) and (6.1) -/

private lemma no_equal_alphaPow_one_two_three {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ¬ (alphaPow μ U L 1 0 1 = alphaPow μ U L 1 0 2 ∧
          alphaPow μ U L 1 0 1 = alphaPow μ U L 1 0 3) := by
  have hU_nn : ∀ᶠ _ : ℝ in atTop, 0 ≤ Real.pi / 2 := Eventually.of_forall fun _ ↦ by positivity
  have hU_lo : (fun _ : ℝ ↦ Real.pi / 2) =o[atTop] fun T : ℝ ↦ T / Real.log T :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_div_log_atTop))
  obtain ⟨T₀, _, hT₀_mono, _, _, hT₀_spec⟩ := zetaFactorization_tildeZSq_exact hμ 1 hU_nn hU_lo
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, h5⟩ := shiftedPow_factorization_eq hμ k₀
  obtain ⟨L_T, hL_T⟩ := exists_nat_gt (T₀ / Real.pi)
  let L₀ := max (max L₁ L₂) (max L_T 1)
  refine ⟨L₀, lt_of_lt_of_le Nat.zero_lt_one ((le_max_right L_T 1).trans (le_max_right _ _)),
    fun L hL U hU ⟨h12, h13⟩ ↦ ?_⟩
  have hL1 : L₁ ≤ L := ((le_max_left L₁ L₂).trans (le_max_left _ _)).trans hL
  have hL2 : L₂ ≤ L := ((le_max_right L₁ L₂).trans (le_max_left _ _)).trans hL
  have hLT : L_T ≤ L := ((le_max_left L_T 1).trans (le_max_right _ _)).trans hL
  have hTL : T₀ ≤ Real.pi * (L : ℝ) := by
    have h1 : T₀ / Real.pi < (L : ℝ) := hL_T.trans_le (by exact_mod_cast hLT)
    exact ((div_lt_iff₀ Real.pi_pos).mp h1).le.trans_eq (mul_comm _ _)
  obtain ⟨_, hgap_lt, _⟩ := hT₀_spec (Real.pi * L) hTL U hU.1 hU.2.le
  have hgap0 : Real.pi * L + U < jacobsLadderRevIter μ 1 (Real.pi * L) := by
    simpa only [jacobsLadderRevIter_zero] using hgap_lt 0 zero_lt_one
  have hmem_Ici : ∀ {Δ : ℝ}, 0 < Δ → alphaPow μ U L 1 1 Δ ∈ Set.Ici T₀ := fun {Δ} hΔ ↦ by
    obtain ⟨_, _, hpts, _⟩ := h3 L hL1 U hU 1 le_rfl hk₀ Δ hΔ
    have h11 := (hpts 1 le_rfl le_rfl).1
    exact Set.mem_Ici.mpr (hTL.trans (by linarith [hU.1, h11.1, hgap0]))
  have hstep : ∀ Δ : ℝ, alphaPow μ U L 1 0 Δ = jacobsLadder μ (alphaPow μ U L 1 1 Δ) := fun Δ ↦ by
    rw [alphaPow_apply, alphaPow_apply, zetaFactorizationAlpha_def, zetaFactorizationAlpha_def]
    simp only [Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply, Function.iterate_one]
  have hseed12 : alphaPow μ U L 1 1 1 = alphaPow μ U L 1 1 2 :=
    hT₀_mono.injOn (hmem_Ici (by norm_num)) (hmem_Ici (by norm_num))
      (by rwa [← hstep 1, ← hstep 2])
  have hseed13 : alphaPow μ U L 1 1 1 = alphaPow μ U L 1 1 3 :=
    hT₀_mono.injOn (hmem_Ici (by norm_num)) (hmem_Ici (by norm_num))
      (by rwa [← hstep 1, ← hstep 3])
  have heq1 := h5 L hL2 U hU 1 le_rfl hk₀ 1 (by norm_num)
  have heq2 := h5 L hL2 U hU 1 le_rfl hk₀ 2 (by norm_num)
  have heq3 := h5 L hL2 U hU 1 le_rfl hk₀ 3 (by norm_num)
  rw [Finset.Icc_self, Finset.prod_singleton] at heq1 heq2 heq3
  rw [← h12, ← hseed12] at heq2
  rw [← h13, ← hseed13] at heq3
  obtain ⟨_, ha1_pos, hpts1, _⟩ := h3 L hL1 U hU 1 le_rfl hk₀ 1 (by norm_num)
  have hb_pos : 0 < tildeZSq μ (betaPt μ U L 1 1) := (hpts1 1 le_rfl le_rfl).2.2.2
  have ha_pos : 0 < tildeZSq μ (alphaPow μ U L 1 1 1) := (hpts1 1 le_rfl le_rfl).2.2.1
  let x := alphaPow μ U L 1 0 1 - Real.pi * L
  let q := tildeZSq μ (alphaPow μ U L 1 1 1) / tildeZSq μ (betaPt μ U L 1 1)
  have hx_pos : 0 < x := ha1_pos
  have hq_pos : 0 < q := div_pos ha_pos hb_pos
  have hf1 : 2 * x * q = U := by
    simpa only [Real.rpow_one, show (1 + (1 : ℝ)) = 2 by norm_num] using heq1
  have hf2 : 3 * x ^ 2 * q = U ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      Nat.cast_ofNat, show (1 + (2 : ℝ)) = 3 by norm_num] at heq2
    exact heq2
  have hf3 : 4 * x ^ 3 * q = U ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      Nat.cast_ofNat, show (1 + (3 : ℝ)) = 4 by norm_num] at heq3
    exact heq3
  have hx_eq : 3 * x = 2 * U := by
    apply mul_right_cancel₀ (mul_ne_zero hx_pos.ne' hq_pos.ne')
    calc
      3 * x * (x * q) = 3 * x ^ 2 * q := by ring
      _ = U ^ 2 := hf2
      _ = U * (2 * x * q) := by rw [hf1, ← sq]
      _ = 2 * U * (x * q) := by ring
  have hq_eq : 4 * q = 3 := by
    apply mul_right_cancel₀ hx_pos.ne'
    calc
      4 * q * x = 2 * (2 * x * q) := by ring
      _ = 2 * U := by rw [hf1]
      _ = 3 * x := hx_eq.symm
  have hcontr : 8 * U ^ 3 = 9 * U ^ 3 := by
    calc
      8 * U ^ 3 = (2 * U) ^ 3 := by ring
      _ = (3 * x) ^ 3 := by rw [← hx_eq]
      _ = 9 * (3 * x ^ 3) := by ring
      _ = 9 * ((4 * q) * x ^ 3) := by rw [hq_eq]
      _ = 9 * (4 * x ^ 3 * q) := by ring
      _ = 9 * U ^ 3 := by rw [hf3]
  linarith [pow_pos hU.1 3]

/-- Disproof of the printed form of Theorem 2 / eq. `(5.4)` (`main.tex:668`): replacing the
denominator $\alpha_0^{4, k_4} - \pi L$ by $\alpha_0^{3, k_3} - \pi L$ turns the leading ratio
into $1$, which fails at $k_3 = k_4 = 1$ on at least one of $(\Delta_3, \Delta_4) = (1, 2)$ or
$(1, 3)$. -/
theorem printed_eq_5_4_false {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ¬ (∀ Δ₃ Δ₄ : ℝ, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
          ((alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
              (alphaPow μ U L 1 0 Δ₃ - Real.pi * L)) *
            ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₃)) /
                ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
                    (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
                  (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
                    (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (1 / Δ₃) *
            ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₄)) /
                ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
                    (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
                  (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
                    (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (-(1 / Δ₄)) =
            (1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) := by
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, hthm2⟩ := theorem2_secondaryHybrid hμ k₀
  obtain ⟨L₃, hL₃, hnoeq⟩ := no_equal_alphaPow_one_two_three hμ k₀ hk₀
  refine ⟨max L₁ (max L₂ L₃), lt_of_lt_of_le hL₁ (le_max_left L₁ _), fun L hL U hU hprint ↦ ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left L₁ _).trans hL
  have hL2 : L₂ ≤ L := ((le_max_left L₂ L₃).trans (le_max_right L₁ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_right L₂ L₃).trans (le_max_right L₁ _)).trans hL
  have hratio : ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
      alphaPow μ U L 1 0 Δ₃ = alphaPow μ U L 1 0 Δ₄ := fun {Δ₃ Δ₄} hΔ₃ hΔ₄ hne ↦ by
    obtain ⟨_, ha₃_pos, _⟩ := h3 L hL1 U hU 1 le_rfl hk₀ Δ₃ hΔ₃
    obtain ⟨_, ha₄_pos, _⟩ := h3 L hL1 U hU 1 le_rfl hk₀ Δ₄ hΔ₄
    have hp := hprint Δ₃ Δ₄ hΔ₃ hΔ₄ hne
    have ht := hthm2 L hL2 U hU 1 1 le_rfl hk₀ le_rfl hk₀ hΔ₃ hΔ₄
    have hrhs_pos : 0 < (1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃) :=
      div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
    have hdiv_self : (alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
        (alphaPow μ U L 1 0 Δ₃ - Real.pi * L) = 1 := div_self ha₃_pos.ne'
    rw [hdiv_self, one_mul] at hp
    let F : ℝ :=
      ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₃)) /
          ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
              (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
            (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
              (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (1 / Δ₃) *
        ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₄)) /
          ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
              (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
            (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
              (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (-(1 / Δ₄))
    have hF_eq : F = (1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃) := by
      simpa only [F, mul_assoc] using hp
    have hF_ne : F ≠ 0 := hF_eq.symm ▸ hrhs_pos.ne'
    have hmul : ((alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
        (alphaPow μ U L 1 0 Δ₄ - Real.pi * L)) * F = 1 * F := by
      calc
        ((alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
            (alphaPow μ U L 1 0 Δ₄ - Real.pi * L)) * F
            = (1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃) := by
              simpa only [F, mul_assoc] using ht
        _ = 1 * F := by rw [one_mul, hF_eq]
    have hq1 : (alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
        (alphaPow μ U L 1 0 Δ₄ - Real.pi * L) = 1 := mul_right_cancel₀ hF_ne hmul
    have hsub : alphaPow μ U L 1 0 Δ₃ - Real.pi * L = alphaPow μ U L 1 0 Δ₄ - Real.pi * L := by
      rwa [div_eq_one_iff_eq ha₄_pos.ne'] at hq1
    linarith
  exact hnoeq L hL3 U hU
    ⟨hratio (by norm_num) (by norm_num) (by norm_num),
      hratio (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete canonical witness refuting printed eq. `(5.4)` on `RiemannZeta.standardLadderCutoff`,
$U = \pi / 4$, and $k_3 = k_4 = 1$. -/
theorem printed_eq_5_4_counterexample :
    ∃ L : ℕ, 0 < L ∧ ∃ Δ₃ Δ₄ : ℝ, 0 < Δ₃ ∧ 0 < Δ₄ ∧ Δ₃ ≠ Δ₄ ∧
      ((alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₃ - Real.pi * L) /
          (alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₃ - Real.pi * L)) *
        ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
              (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₃)) /
            ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                  (alpha2 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                (Real.cos (alpha2 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                  (alpha1 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                (Real.sin (alpha1 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2)) ^ (1 / Δ₃) *
        ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
              (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₄)) /
            ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                  (alpha2 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                (Real.cos (alpha2 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 +
              (∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                  (alpha1 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                (Real.sin (alpha1 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2)) ^
          (-(1 / Δ₄)) ≠
        (1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃) := by
  obtain ⟨L₀, hL₀, hfalse⟩ := printed_eq_5_4_false isAdmissibleLadderCutoff_standard 1 le_rfl
  have hnot := hfalse L₀ le_rfl (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  push Not at hnot
  obtain ⟨Δ₃, Δ₄, hΔ₃, hΔ₄, hne, hneq⟩ := hnot
  exact ⟨L₀, hL₀, Δ₃, Δ₄, hΔ₃, hΔ₄, hne, hneq⟩

/-- Disproof of the printed form of eq. `(6.1)` (`main.tex:723`): replacing the denominator
$\alpha_0^{4, k_4} - \pi L$ by $\alpha_0^{3, k_3} - \pi L$ in the ternary hybrid formula turns
the prefactor into $1$, which fails at $k_1 = k_2 = k_3 = k_4 = 1$ on at least one of
$(\Delta_3, \Delta_4) = (1, 2)$ or $(1, 3)$. -/
theorem printed_eq_6_1_false {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ¬ (∀ Δ₃ Δ₄ : ℝ, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
          (∏ r ∈ Finset.Icc 1 1,
              tildeZSq μ (alpha2 μ U L 1 r) *
                (tildeZSq μ (alphaPow μ U L 1 r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
                (tildeZSq μ (alphaPow μ U L 1 r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) /
              ((alphaPow μ U L 1 0 Δ₄ - Real.pi * L) /
                  (alphaPow μ U L 1 0 Δ₃ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
            (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
          (∏ r ∈ Finset.Icc 1 1,
              tildeZSq μ (alpha1 μ U L 1 r) *
                (tildeZSq μ (alphaPow μ U L 1 r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
                (tildeZSq μ (alphaPow μ U L 1 r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) /
              ((alphaPow μ U L 1 0 Δ₄ - Real.pi * L) /
                  (alphaPow μ U L 1 0 Δ₃ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
            (Real.sin (alpha1 μ U L 1 0)) ^ 2 =
            ((alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
                (alphaPow μ U L 1 0 Δ₃ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
              ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₃)) /
                  ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
                      (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
                    (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
                      (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
              ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₄)) /
                  ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
                      (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
                    (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
                      (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (-Δ₃ / (Δ₃ - Δ₄))) := by
  obtain ⟨L₁, hL₁, h3⟩ := lemma3_shiftedPow hμ k₀
  obtain ⟨L₂, hL₂, h1⟩ := theorem1_secondaryHybrid hμ k₀
  obtain ⟨L₃, hL₃, h6⟩ := exactTernaryCompleteHybridFormula hμ k₀
  obtain ⟨L₄, hL₄, hnoeq⟩ := no_equal_alphaPow_one_two_three hμ k₀ hk₀
  let L₀ := max (max L₁ L₂) (max L₃ L₄)
  refine ⟨L₀, lt_of_lt_of_le hL₁ ((le_max_left L₁ L₂).trans (le_max_left _ _)),
    fun L hL U hU hprint ↦ ?_⟩
  have hL1 : L₁ ≤ L := ((le_max_left L₁ L₂).trans (le_max_left _ _)).trans hL
  have hL2 : L₂ ≤ L := ((le_max_right L₁ L₂).trans (le_max_left _ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_left L₃ L₄).trans (le_max_right _ _)).trans hL
  have hL4 : L₄ ≤ L := ((le_max_right L₃ L₄).trans (le_max_right _ _)).trans hL
  have hratio : ∀ {Δ₃ Δ₄ : ℝ}, 0 < Δ₃ → 0 < Δ₄ → Δ₃ ≠ Δ₄ →
      alphaPow μ U L 1 0 Δ₃ = alphaPow μ U L 1 0 Δ₄ := fun {Δ₃ Δ₄} hΔ₃ hΔ₄ hne ↦ by
    obtain ⟨_, ha₃_pos, _⟩ := h3 L hL1 U hU 1 le_rfl hk₀ Δ₃ hΔ₃
    obtain ⟨_, ha₄_pos, _⟩ := h3 L hL1 U hU 1 le_rfl hk₀ Δ₄ hΔ₄
    have hp := hprint Δ₃ Δ₄ hΔ₃ hΔ₄ hne
    have ht1 := h1 L hL2 U hU 1 1 le_rfl hk₀ le_rfl hk₀ hΔ₃ hΔ₄ hne
    have ht6 := h6 L hL3 U hU 1 1 1 1 le_rfl hk₀ le_rfl hk₀ le_rfl hk₀ le_rfl hk₀ hΔ₃ hΔ₄ hne
    have hdiv_self : (alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
        (alphaPow μ U L 1 0 Δ₃ - Real.pi * L) = 1 := div_self ha₃_pos.ne'
    rw [hdiv_self, Real.one_rpow, one_mul] at hp
    let G : ℝ :=
      ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₃)) /
          ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
              (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
            (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
              (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
        ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alphaPow μ U L 1 r Δ₄)) /
          ((∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha2 μ U L 1 r)) *
              (Real.cos (alpha2 μ U L 1 0)) ^ 2 +
            (∏ r ∈ Finset.Icc 1 1, tildeZSq μ (alpha1 μ U L 1 r)) *
              (Real.sin (alpha1 μ U L 1 0)) ^ 2)) ^ (-Δ₃ / (Δ₃ - Δ₄))
    have hG_pos : 0 < G := by
      have hLHS_pos : 0 < ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^
          ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) :=
        Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_pos_of_pos (by linarith) _)) _
      have hG_eq : G = ((1 + Δ₄) ^ (1 / Δ₄) / (1 + Δ₃) ^ (1 / Δ₃)) ^
          ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) := by
        simpa only [G, mul_assoc] using hp.symm.trans ht1
      exact hG_eq.symm ▸ hLHS_pos
    have hmul : ((alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
        (alphaPow μ U L 1 0 Δ₄ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) * G = 1 * G := by
      rw [one_mul]
      calc
        ((alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
            (alphaPow μ U L 1 0 Δ₄ - Real.pi * L)) ^ ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) * G
            = _ := by simpa only [G, mul_assoc] using ht6.symm
        _ = G := by simpa only [G, mul_assoc] using hp
    have hpow1 := mul_right_cancel₀ hG_pos.ne' hmul
    have hexp_ne : (Δ₃ * Δ₄) / (Δ₃ - Δ₄) ≠ 0 :=
      div_ne_zero (mul_ne_zero hΔ₃.ne' hΔ₄.ne') (sub_ne_zero.mpr hne)
    have hq_pos : 0 < (alphaPow μ U L 1 0 Δ₃ - Real.pi * L) /
        (alphaPow μ U L 1 0 Δ₄ - Real.pi * L) := div_pos ha₃_pos ha₄_pos
    have hpow_inv := congrArg (fun x : ℝ ↦ x ^ (((Δ₃ * Δ₄) / (Δ₃ - Δ₄))⁻¹)) hpow1
    rw [← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hexp_ne, Real.rpow_one,
      Real.one_rpow] at hpow_inv
    have hsub : alphaPow μ U L 1 0 Δ₃ - Real.pi * L = alphaPow μ U L 1 0 Δ₄ - Real.pi * L := by
      rwa [div_eq_one_iff_eq ha₄_pos.ne'] at hpow_inv
    linarith
  exact hnoeq L hL4 U hU
    ⟨hratio (by norm_num) (by norm_num) (by norm_num),
      hratio (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete canonical witness refuting printed eq. `(6.1)` on `RiemannZeta.standardLadderCutoff`,
$U = \pi / 4$, and $k_1 = k_2 = k_3 = k_4 = 1$. -/
theorem printed_eq_6_1_counterexample :
    ∃ L : ℕ, 0 < L ∧ ∃ Δ₃ Δ₄ : ℝ, 0 < Δ₃ ∧ 0 < Δ₄ ∧ Δ₃ ≠ Δ₄ ∧
      (∏ r ∈ Finset.Icc 1 1,
          tildeZSq standardLadderCutoff (alpha2 standardLadderCutoff (Real.pi / 4) L 1 r) *
            (tildeZSq standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
            (tildeZSq standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) /
          ((alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₄ - Real.pi * L) /
              (alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₃ - Real.pi * L)) ^
            ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
        (Real.cos (alpha2 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 +
      (∏ r ∈ Finset.Icc 1 1,
          tildeZSq standardLadderCutoff (alpha1 standardLadderCutoff (Real.pi / 4) L 1 r) *
            (tildeZSq standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₃)) ^ (Δ₄ / (Δ₃ - Δ₄)) *
            (tildeZSq standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₄)) ^ (-Δ₃ / (Δ₃ - Δ₄))) /
          ((alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₄ - Real.pi * L) /
              (alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₃ - Real.pi * L)) ^
            ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
        (Real.sin (alpha1 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 ≠
        ((alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₃ - Real.pi * L) /
            (alphaPow standardLadderCutoff (Real.pi / 4) L 1 0 Δ₃ - Real.pi * L)) ^
          ((Δ₃ * Δ₄) / (Δ₃ - Δ₄)) *
          ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₃)) /
              ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                    (alpha2 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                  (Real.cos (alpha2 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 +
                (∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                    (alpha1 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                  (Real.sin (alpha1 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2)) ^
            (Δ₄ / (Δ₃ - Δ₄)) *
          ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                (alphaPow standardLadderCutoff (Real.pi / 4) L 1 r Δ₄)) /
              ((∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                    (alpha2 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                  (Real.cos (alpha2 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2 +
                (∏ r ∈ Finset.Icc 1 1, tildeZSq standardLadderCutoff
                    (alpha1 standardLadderCutoff (Real.pi / 4) L 1 r)) *
                  (Real.sin (alpha1 standardLadderCutoff (Real.pi / 4) L 1 0)) ^ 2)) ^
            (-Δ₃ / (Δ₃ - Δ₄)) := by
  obtain ⟨L₀, hL₀, hfalse⟩ := printed_eq_6_1_false isAdmissibleLadderCutoff_standard 1 le_rfl
  have hnot := hfalse L₀ le_rfl (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  push Not at hnot
  obtain ⟨Δ₃, Δ₄, hΔ₃, hΔ₄, hne, hneq⟩ := hnot
  exact ⟨L₀, hL₀, Δ₃, Δ₄, hΔ₃, hΔ₄, hne, hneq⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity -/

/-- Joint intended-domain non-vacuity on `RiemannZeta.standardLadderCutoff`, $k_0 = 2$,
$U = \pi / 4$, $(k_1, k_2, k_3, k_4) = (1, 2, 1, 2)$, and $(\Delta_3, \Delta_4) = (1/3, 1/5)$:
pairwise disjointness of components `0, 1, 2`, node localization in `disconnectedSet`, strict
$\tilde{Z}^2$-positivity, critical-line nonvanishing, `theorem1Invariant` (`(4.4)`),
`exactSecondaryInvariant` (repaired `(1.1)`), `theorem2Invariant` (repaired `(5.4)`), and
set-distance divergence `(1.6)` hold simultaneously on this non-degenerate intended instance. -/
theorem intended_domain_joint_nonvacuity :
    ∃ L : ℕ, 0 < L ∧
      Disjoint (disconnectedComponent standardLadderCutoff L (Real.pi / 4) 0)
        (disconnectedComponent standardLadderCutoff L (Real.pi / 4) 1) ∧
      Disjoint (disconnectedComponent standardLadderCutoff L (Real.pi / 4) 1)
        (disconnectedComponent standardLadderCutoff L (Real.pi / 4) 2) ∧
      alphaPow standardLadderCutoff (Real.pi / 4) L 2 1 (1 / 3) ∈
        disconnectedSet standardLadderCutoff L (Real.pi / 4) 2 ∧
      0 < tildeZSq standardLadderCutoff
        (alphaPow standardLadderCutoff (Real.pi / 4) L 2 1 (1 / 3)) ∧
      riemannZeta ((1 / 2 : ℂ) +
        (alphaPow standardLadderCutoff (Real.pi / 4) L 2 1 (1 / 3) : ℂ) * Complex.I) ≠ 0 ∧
      theorem1Invariant standardLadderCutoff (Real.pi / 4) L 1 2 (1 / 3) (1 / 5) =
        (81 / 250 : ℝ) * Real.sqrt 10 ∧
      exactSecondaryInvariant standardLadderCutoff (Real.pi / 4) L 1 2 =
        (81 / 250 : ℝ) * Real.sqrt 10 ∧
      theorem2Invariant standardLadderCutoff (Real.pi / 4) L 1 2 (1 / 3) (1 / 5) =
        (1 + (1 / 5 : ℝ)) ^ (1 / (1 / 5 : ℝ)) / (1 + (1 / 3 : ℝ)) ^ (1 / (1 / 3 : ℝ)) ∧
      Tendsto (fun M : ℕ ↦ sInf { d : ℝ |
          ∃ x ∈ disconnectedComponent standardLadderCutoff M (Real.pi / 4) 0,
          ∃ y ∈ disconnectedComponent standardLadderCutoff M (Real.pi / 4) 1, d = |x - y| })
        atTop atTop := by
  have hμ := isAdmissibleLadderCutoff_standard
  have hU : (Real.pi / 4 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨L₁, hL₁, hsetup⟩ := exists_L0_exact_setup hμ 2
  obtain ⟨L₂, hL₂, hthm1⟩ := theorem1_secondaryHybrid hμ 2
  obtain ⟨L₃, hL₃, h11⟩ := exactSecondaryFormula_oneThird_oneFifth hμ 2
  obtain ⟨L₄, hL₄, hthm2⟩ := theorem2_secondaryHybrid hμ 2
  obtain ⟨L₅, hL₅, hmem⟩ := nodes_mem_disconnectedSet hμ 2
  let L := max (max L₁ L₂) (max L₃ (max L₄ L₅))
  have hL_pos : 0 < L := lt_of_lt_of_le hL₁ ((le_max_left L₁ L₂).trans (le_max_left _ _))
  have hL1 : L₁ ≤ L := (le_max_left L₁ L₂).trans (le_max_left _ _)
  have hL2 : L₂ ≤ L := (le_max_right L₁ L₂).trans (le_max_left _ _)
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL4 : L₄ ≤ L := ((le_max_left L₄ L₅).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL5 : L₅ ≤ L := ((le_max_right L₄ L₅).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hdisj := (hsetup L hL1 (Real.pi / 4) hU).1
  have hlt : Real.pi * L < Real.pi * L + Real.pi / 4 := by linarith [hU.1]
  have hf3 := (hsetup L hL1 (Real.pi / 4) hU).2.2 2 (by omega) le_rfl
    (shiftedPowWeight (Real.pi * L) (1 / 3))
    (isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L) hlt (by norm_num))
  have hpt := hf3.2.2.1 1 le_rfl (by omega)
  have hthm1_L := hthm1 L hL2 (Real.pi / 4) hU 1 2 le_rfl (by omega) (by omega) le_rfl
    (Δ₃ := 1 / 3) (Δ₄ := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hrhs :
      ((1 + (1 / 5 : ℝ)) ^ (1 / (1 / 5 : ℝ)) / (1 + (1 / 3 : ℝ)) ^ (1 / (1 / 3 : ℝ))) ^
          (((1 / 3 : ℝ) * (1 / 5)) / ((1 / 3 : ℝ) - 1 / 5)) =
        (81 / 250 : ℝ) * Real.sqrt 10 := by
    rw [show ((1 / 3 : ℝ) * (1 / 5)) / ((1 / 3 : ℝ) - 1 / 5) = 1 / 2 by norm_num,
      show (1 / (1 / 5 : ℝ) : ℝ) = (5 : ℕ) by norm_num,
      show (1 / (1 / 3 : ℝ) : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast,
      show (1 + (1 / 5 : ℝ)) ^ 5 / (1 + (1 / 3 : ℝ)) ^ 3 = (81 / 250 : ℝ) ^ 2 * 10 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  refine ⟨L, hL_pos, hdisj 0 1 (by omega) (by omega) (by omega),
    hdisj 1 2 (by omega) (by omega) (by omega),
    ((hmem L hL5 (Real.pi / 4) hU 1 2 le_rfl (by omega) (by omega) le_rfl).2.2.2.2 1
      le_rfl (by omega)).2.2 (1 / 3) (by norm_num),
    by rw [alphaPow_apply]; exact hpt.2.2.2.2.1,
    by rw [alphaPow_apply]; exact hpt.2.2.2.2.2.2.1,
    by rw [theorem1Invariant_apply]; exact hthm1_L.trans hrhs,
    by
      rw [exactSecondaryInvariant_apply]
      exact h11 L hL3 (Real.pi / 4) hU 1 2 le_rfl (by omega) (by omega) le_rfl,
    by
      rw [theorem2Invariant_apply]
      exact hthm2 L hL4 (Real.pi / 4) hU 1 2 le_rfl (by omega) (by omega) le_rfl
        (Δ₃ := 1 / 3) (Δ₄ := 1 / 5) (by norm_num) (by norm_num),
    tendsto_disconnectedComponent_sInf_atTop hμ 0 hU⟩

end Papers.arxiv_1810_01697

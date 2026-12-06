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

public import Papers.arxiv_1806_00125.Defs
public import Papers.arxiv_1806_00125.NonlinearRecurrences

import Papers.arxiv_1806_00125.ErrorBounds
import Papers.arxiv_1806_00125.Perturbation

/-!
# Two-Regime Convergence Analysis for A-CIAG

Regime-wise Step-3 convergence analysis for the Accelerated Curvature-Aided Incremental Aggregated
Gradient (`A-CIAG`) method on arbitrary real Hilbert spaces `H`.

All iteration counters use 0-based `ℕ` indexing (`n : ℕ` corresponds to `n + 1` in the 1-based
indexing of `arXiv:1806.00125`, so `h 0` is the initial optimality gap `h^{(1)}`). All proofs run
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because reversing the geometrically weighted delayed double sum in the `A-CIAG` damping estimate
introduces the compensating weight factor `(ρ ^ (K - 1))⁻¹`, the proof splits cleanly into three
regimes:
1. Vanishing gradient tracking error (`K = 0` or quadratic objectives).
2. Small initial curvature parameter (`L_H * √(h 0) / (μ * √μ) ≤ 1 / 120`), handled directly via
   the `K`-free gradient error bound and the sharp quadratic error coefficient.
3. Large initial curvature parameter (`1 / 120 < L_H * √(h 0) / (μ * √μ)` with `1 ≤ K`), where
   the third step-size inequality controls `(1 - √(μ γ)) ^ (K - 1)` tightly enough that the sharp
   damping coefficients absorb the `(ρ ^ (K - 1))⁻¹` factor from the weighted double-sum reordering.

## Main declarations

* `aciag_convergence_of_zero_err`: convergence under identically vanishing gradient tracking error.
* `aciag_convergence_small_init`: convergence in the small initial curvature regime
  `L_H * √(h 0) / (μ * √μ) ≤ 1 / 120`.
* `aciag_convergence_large_init`: convergence in the large initial curvature regime
  `1 / 120 < L_H * √(h 0) / (μ * √μ)` under the three step-size inequalities.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), with 0-based `n : ℕ` corresponding
to 1-based `n + 1`:

* Appendix F (Eq. (93), unnumbered display at lines 2105–2121, Eq. (96), lines 2047–2262):
  `aciag_convergence_of_zero_err`, `aciag_convergence_small_init`,
  `aciag_convergence_large_init`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the weighted double-sum
reordering discrepancy in Appendix F (unnumbered display at lines 2105–2121), repaired here
without strengthening any hypothesis of Theorem 2.
-/

public section

noncomputable section

open InnerProductSpace Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1806_00125

/-! ### 1. Private algebraic, damping, and weighted Fubini helpers -/

private lemma one_sub_mul_le_pow_priv {s : ℝ} (hs1 : s ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * s ≤ (1 - s) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 - (n : ℝ) * s) * (1 - s) ≤ (1 - s) ^ n * (1 - s) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg s, Nat.cast_nonneg (α := ℝ) n]

private lemma sqrt_div_eq_sqrt_mul_div_priv {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) :
    Real.sqrt (γ / μ) = Real.sqrt (μ * γ) / μ := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hμ.le)).1 ?_
  rw [Real.sq_sqrt (div_nonneg hγ0 hμ.le), div_pow, Real.sq_sqrt (mul_nonneg hμ.le hγ0)]
  field_simp [hμ.ne']

private lemma sqrt_mul_sqrt_div_eq_priv {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) :
    Real.sqrt (μ * γ) * Real.sqrt (γ / μ) = γ := by
  rw [sqrt_div_eq_sqrt_mul_div_priv hμ hγ0, ← mul_div_assoc, ← sq,
    Real.sq_sqrt (mul_nonneg hμ.le hγ0), mul_div_cancel_left₀ γ hμ.ne']

private lemma rpow_three_halves_eq_priv {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  calc x ^ (3 / 2 : ℝ)
      = x ^ ((1 : ℝ) + 1 / 2) := by norm_num
    _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)
    _ = x * Real.sqrt x := by rw [Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_five_halves_eq_priv {x : ℝ} (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  calc x ^ (5 / 2 : ℝ)
      = x ^ ((2 : ℝ) + 1 / 2) := by norm_num
    _ = x ^ (2 : ℝ) * x ^ (1 / 2 : ℝ) := Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)
    _ = x ^ 2 * Real.sqrt x := by rw [Real.rpow_two, Real.sqrt_eq_rpow]

private lemma windowMax_subset_priv {R : ℕ → ℝ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    windowMax R lo₁ hi₁ h₁ ≤ windowMax R lo₂ hi₂ h₂ := by
  rw [windowMax_le_iff h₁]
  intro q hq₁ hq₂
  exact le_windowMax h₂ ⟨hlo.trans hq₁, hq₂.trans hhi⟩

private lemma ce2_mul_cfree_sq_le_priv {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ^ 2 ≤ 1 / 2) :
    (s + 1 / (1 - s ^ 2)) *
        (8 * ((1 + (1 - s) / (1 + s)) ^ 2 + ((1 - s) / (1 + s)) ^ 2)) ^ 2 ≤ 1600 := by
  have h1s : 0 < 1 + s := by linarith
  have h1s2 : 0 < 1 - s ^ 2 := by linarith
  have hden : 0 < (1 - s ^ 2) * (1 + s) ^ 4 := by positivity
  have hrew :
      (s + 1 / (1 - s ^ 2)) *
          (8 * ((1 + (1 - s) / (1 + s)) ^ 2 + ((1 - s) / (1 + s)) ^ 2)) ^ 2 =
        64 * (1 + s - s ^ 3) * (5 - 2 * s + s ^ 2) ^ 2 / ((1 - s ^ 2) * (1 + s) ^ 4) := by
    field_simp [h1s.ne', h1s2.ne']
    ring
  rw [hrew, div_le_iff₀ hden]
  have hpoly :
      1600 * ((1 - s ^ 2) * (1 + s) ^ 4) - 64 * (1 + s - s ^ 3) * (5 - 2 * s + s ^ 2) ^ 2 =
        64 * s * (95 + 131 * s + 15 * s ^ 2 - 142 * s ^ 3 - 87 * s ^ 4 - 29 * s ^ 5 + s ^ 6) := by
    ring
  have hs3 : s ^ 3 ≤ s / 2 := by nlinarith
  have hs4 : s ^ 4 ≤ 1 / 4 := by nlinarith
  have hs5 : s ^ 5 ≤ s / 4 := by nlinarith
  have hinner :
      0 ≤ 95 + 131 * s + 15 * s ^ 2 - 142 * s ^ 3 - 87 * s ^ 4 - 29 * s ^ 5 + s ^ 6 := by
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 3)]
  have hprod :
      0 ≤ 64 * s *
        (95 + 131 * s + 15 * s ^ 2 - 142 * s ^ 3 - 87 * s ^ 4 - 29 * s ^ 5 + s ^ 6) :=
    mul_nonneg (by positivity) hinner
  linarith

private lemma ce2_mul_alpha_sq_le_priv {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (s + 1 / (1 - s ^ 2)) * ((1 - s) / (1 + s)) ^ 2 ≤ 1 / (1 + s) ^ 3 := by
  have h1s : 0 < 1 + s := by linarith
  have h1ms : 0 < 1 - s := by linarith
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hid :
      (s + 1 / (1 - s ^ 2)) * ((1 - s) / (1 + s)) ^ 2 =
        (1 - s ^ 2 - s ^ 3 + s ^ 4) / (1 + s) ^ 3 := by
    field_simp [h1s.ne', h1s2.ne']
    ring
  rw [hid]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdiff : 1 - (1 - s ^ 2 - s ^ 3 + s ^ 4) = s ^ 2 * (1 + s - s ^ 2) := by ring
  have hpos : 0 ≤ 1 + s - s ^ 2 := by nlinarith
  nlinarith [sq_nonneg s]

private lemma damping_factor_ineq_priv {K : ℕ} {s u : ℝ} (hK : 1 ≤ K) (hs0 : 0 < s)
    (hs2 : s ^ 2 ≤ 1 / 2) (hu : (K : ℝ) ^ 2 / 120 < u)
    (hx : s ^ 2 * (18 * u + 1296 * u ^ 2 + 1) < 1) :
    12 * u + 432 * ((s + 1 / (1 - s ^ 2)) * ((1 - s) / (1 + s)) ^ 2) * u ^ 2 ≤
      (1 - s) ^ (K - 1) * (18 * u + 1296 * u ^ 2) := by
  have hs1 : s < 1 := by nlinarith
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hu0 : 0 < u := lt_trans (by positivity) hu
  set cα : ℝ := (s + 1 / (1 - s ^ 2)) * ((1 - s) / (1 + s)) ^ 2
  have hcα_cub : cα ≤ 1 / (1 + s) ^ 3 := ce2_mul_alpha_sq_le_priv hs0.le hs1
  have h1s_ge1 : (1 : ℝ) ≤ (1 + s) ^ 3 := by nlinarith
  have hcα_le1 : cα ≤ 1 := hcα_cub.trans (div_le_one_of_le₀ h1s_ge1 (by positivity))
  by_cases hK1 : K = 1
  · subst hK1
    simp only [Nat.sub_self, pow_zero, one_mul]
    nlinarith [sq_nonneg u]
  · by_cases hK2 : K = 2
    · subst hK2
      norm_num at hu ⊢
      have hdenom : (25 / 9 : ℝ) < 18 * u + 1296 * u ^ 2 + 1 := by nlinarith
      have hs_lt : s < 3 / 5 := by nlinarith
      by_cases hs_third : s ≤ 1 / 3
      · nlinarith [sq_nonneg u]
      · have hcub_gt : (2 : ℝ) < (1 + s) ^ 3 := by nlinarith
        have hcα_half : cα ≤ 1 / 2 :=
          hcα_cub.trans (one_div_le_one_div_of_le (by norm_num) hcub_gt.le)
        nlinarith [sq_nonneg u]
    · by_cases hK3 : K = 3
      · subst hK3
        norm_num at hu ⊢
        have hdenom : (9 : ℝ) < 18 * u + 1296 * u ^ 2 + 1 := by nlinarith
        have hs_lt : s < 1 / 3 := by nlinarith
        have hpow : (4 / 9 : ℝ) ≤ (1 - s) ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      · have hK4 : 4 ≤ K := by omega
        have hKR4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
        have hu_low : (2 / 15 : ℝ) < u := by nlinarith
        have h36 : 36 * s * u < 1 := by
          have hsq : (36 * s * u) ^ 2 < 1 := by nlinarith
          nlinarith
        have hprod_lt : (K : ℝ) ^ 2 * s < 10 / 3 := by
          have h36u : 3 * (K : ℝ) ^ 2 / 10 < 36 * u := by linarith
          nlinarith
        have hcast_sub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub hK, Nat.cast_one]
        have hKs_le : ((K - 1 : ℕ) : ℝ) * s ≤ 5 / 8 := by
          rw [hcast_sub]
          have hquad : 0 ≤ (15 * (K : ℝ) - 20) * ((K : ℝ) - 4) := by nlinarith
          have hmul1 : 3 * (K : ℝ) ^ 2 * (((K : ℝ) - 1) * s) < 10 * ((K : ℝ) - 1) := by
            have h1 : 3 * (K : ℝ) ^ 2 * (((K : ℝ) - 1) * s) =
                3 * ((K : ℝ) - 1) * ((K : ℝ) ^ 2 * s) := by ring
            rw [h1]
            nlinarith
          nlinarith
        have hpow_ge : (3 / 8 : ℝ) ≤ (1 - s) ^ (K - 1) := by
          have hbern := one_sub_mul_le_pow_priv hs1.le (K - 1)
          linarith
        nlinarith [sq_nonneg u]

private lemma fubini_delayed_sum_le_priv {K : ℕ} {ρ : ℝ} {D : ℕ → ℝ}
    (hK : 1 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD0 : ∀ r : ℕ, 0 ≤ D r) (k : ℕ) :
    ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) ≤
      ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * ((ρ ^ (K - 1))⁻¹ * (K : ℝ) * D r) := by
  have hinner : ∀ ℓ ∈ Finset.Icc 0 k,
      ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) =
        ∑ r ∈ Finset.Icc 0 k, if ℓ - K + 1 ≤ r ∧ r ≤ ℓ then D r else 0 := fun ℓ hℓ ↦ by
    have hℓk : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩, by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
    · intro r hr
      obtain ⟨_, hr1, hr2⟩ := Finset.mem_filter.1 hr
      refine ⟨r - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega
    · intro j _
      rfl
  calc
    ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)
      = ∑ ℓ ∈ Finset.Icc 0 k, ∑ r ∈ Finset.Icc 0 k,
          if ℓ - K + 1 ≤ r ∧ r ≤ ℓ then ρ ^ (k - ℓ) * D r else 0 := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [hinner ℓ hℓ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ r ∈ Finset.Icc 0 k, ∑ ℓ ∈ Finset.Icc 0 k,
          if ℓ - K + 1 ≤ r ∧ r ≤ ℓ then ρ ^ (k - ℓ) * D r else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * ((ρ ^ (K - 1))⁻¹ * (K : ℝ) * D r) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrk : r ≤ k := (Finset.mem_Icc.1 hr).2
        rw [← Finset.sum_filter]
        set S := (Finset.Icc 0 k).filter (fun ℓ ↦ ℓ - K + 1 ≤ r ∧ r ≤ ℓ)
        set B : ℝ := ρ ^ (k - r) * (ρ ^ (K - 1))⁻¹ * D r
        have hB0 : 0 ≤ B := by
          have h1 : 0 ≤ ρ ^ (k - r) := pow_nonneg hρ0.le _
          have h2 : 0 ≤ (ρ ^ (K - 1))⁻¹ := inv_nonneg.2 (pow_nonneg hρ0.le _)
          exact mul_nonneg (mul_nonneg h1 h2) (hD0 r)
        have hsub : S ⊆ Finset.Icc r (r + K - 1) := fun ℓ hℓ ↦ by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hℓ
          exact Finset.mem_Icc.2 ⟨h2, by omega⟩
        have hterm : ∀ ℓ ∈ S, ρ ^ (k - ℓ) * D r ≤ B := fun ℓ hℓ ↦ by
          obtain ⟨hℓI, h1, h2⟩ := Finset.mem_filter.1 hℓ
          have hℓk : ℓ ≤ k := (Finset.mem_Icc.1 hℓI).2
          have hdiff : ℓ - r ≤ K - 1 := by omega
          have hpow_le : ρ ^ (K - 1) ≤ ρ ^ (ℓ - r) := pow_le_pow_of_le_one hρ0.le hρ1 hdiff
          have hsplit : ρ ^ (k - r) = ρ ^ (k - ℓ) * ρ ^ (ℓ - r) := by
            rw [← pow_add]
            congr 1
            omega
          have hρ_le : ρ ^ (k - ℓ) ≤ ρ ^ (k - r) * (ρ ^ (K - 1))⁻¹ := by
            rw [le_mul_inv_iff₀ (pow_pos hρ0 (K - 1)), hsplit]
            exact mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hρ0.le _)
          exact mul_le_mul_of_nonneg_right hρ_le (hD0 r)
        calc
          ∑ ℓ ∈ S, ρ ^ (k - ℓ) * D r
            ≤ ∑ _ℓ ∈ S, B := Finset.sum_le_sum hterm
          _ ≤ ∑ _ℓ ∈ Finset.Icc r (r + K - 1), B :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hB0
          _ = ((Finset.Icc r (r + K - 1)).card : ℝ) * B := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ρ ^ (k - r) * ((ρ ^ (K - 1))⁻¹ * (K : ℝ) * D r) := by
              have hcard : (Finset.Icc r (r + K - 1)).card = K := by
                rw [Nat.card_Icc]
                omega
              rw [hcard]
              dsimp only [B]
              ring

/-! ### 2. Three-regime convergence proofs for A-CIAG -/

section Regimes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma aciagFuncGap_nonneg_priv {m : ℕ} {μ L : ℝ} {f : Fin m → H → ℝ} (hμ : 0 < μ)
    (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    0 ≤ aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) k := by
  rw [aciagFuncGap_def]
  exact sub_nonneg.2 (apply_optMinimizer_le hμ hL hconv hsmooth _)

private lemma aciag_step_params_priv {μ L γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L)) :
    0 < L ∧ L * γ ≤ 1 / 2 ∧ μ * γ ≤ 1 / 2 ∧ 0 < 1 - μ * γ ∧
      0 < Real.sqrt (μ * γ) ∧ Real.sqrt (μ * γ) ^ 2 = μ * γ ∧
      0 < 1 - Real.sqrt (μ * γ) ∧ 1 - Real.sqrt (μ * γ) < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hLγ : L * γ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hγ hL.le
    have hrhs : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hμγ_half : μ * γ ≤ 1 / 2 := by nlinarith
  have h1μγ : 0 < 1 - μ * γ := by linarith
  have hs_pos : 0 < Real.sqrt (μ * γ) := Real.sqrt_pos.2 (mul_pos hμ hγ0)
  have hs_sq : Real.sqrt (μ * γ) ^ 2 = μ * γ := Real.sq_sqrt (mul_pos hμ hγ0).le
  have hρ_pos : 0 < 1 - Real.sqrt (μ * γ) := by nlinarith
  have hρ_lt : 1 - Real.sqrt (μ * γ) < 1 := by linarith
  exact ⟨hL, hLγ, hμγ_half, h1μγ, hs_pos, hs_sq, hρ_pos, hρ_lt⟩

private lemma aciagFuncGap_succ_le_of_term_le_priv {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} {g : ℕ → ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ))) (θ₀ : H) (k : ℕ)
    (hbound : ∀ ℓ ∈ Finset.Icc 0 k,
      Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) ℓ) *
          ‖aciagGradError f τ γ α θ₀ ℓ‖ +
        (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
        (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
          ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 ≤ g ℓ) :
    aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) (k + 1) ≤
      (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
          (2 * aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0) +
        ∑ ℓ ∈ Finset.Icc 0 k, (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) * g ℓ := by
  obtain ⟨hL, _, _, _, _, _, hρ_pos, _⟩ := aciag_step_params_priv hμ hμL hγ0 hγ
  have hsh := aciagFuncGap_succ_le_sharp hμ hL hconv hsmooth hγ0 hγ hα τ θ₀ k
  have hsum := Finset.sum_le_sum fun ℓ hℓ ↦
    mul_le_mul_of_nonneg_left (hbound ℓ hℓ) (pow_nonneg hρ_pos.le (k - ℓ))
  linarith

/-- Accelerated convergence of `A-CIAG` when the gradient tracking error vanishes at every step
(covering zero delay `K = 0` and quadratic objectives), giving exact geometric decay at rate
`1 - √(μ γ)` and an exact-initialization majorant sequence with asymptotic rate `1 - √(μ γ)`. -/
theorem aciag_convergence_of_zero_err {m K : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (θ₀ : H) (herr : ∀ ℓ : ℕ, aciagGradError f τ γ α θ₀ ℓ = 0) :
    let h := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f))
    let ρ := 1 - Real.sqrt (μ * γ)
    0 < ρ ∧ ρ < 1 ∧
      (∀ n : ℕ, h n ≤ ρ ^ n * (2 * h 0)) ∧
      (∀ n : ℕ, h n ≤ ρ ^ natCeilDiv n (2 * K + 2) * (2 * h 0)) ∧
      ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
        Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop (nhds ρ) := by
  intro h ρ
  obtain ⟨hL, _, _, h1μγ_pos, hs_pos, _, hρ_pos, hρ_lt⟩ :=
    aciag_step_params_priv hμ hμL hγ0 hγ
  have hh_nn : ∀ n, 0 ≤ h n := fun n ↦ aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ n
  have hgeom : ∀ n : ℕ, h n ≤ ρ ^ n * (2 * h 0) := by
    intro n
    cases n with
    | zero =>
      rw [pow_zero, one_mul]
      linarith [hh_nn 0]
    | succ k =>
      have hbd := aciagFuncGap_succ_le_of_term_le_priv (g := fun _ ↦ 0)
        hμ hμL hconv hsmooth hγ0 hγ hα θ₀ k fun ℓ _ ↦ by
        rw [herr ℓ, norm_zero]
        have hdamp_nn :
            0 ≤ (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
              ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 := by positivity
        linarith
      simpa only [mul_zero, Finset.sum_const_zero, add_zero] using hbd
  have hrec : ∀ k : ℕ,
      h (k + 1) ≤
        ρ ^ (k + 1) * (2 * h 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              ((∑ j : Fin 0, (Fin.elim0 j : ℝ) *
                  windowMax (fun q ↦ h q ^ (Fin.elim0 j : ℝ)) (ℓ - (2 * K + 1)) ℓ) +
                (windowMax (fun _ ↦ (0 : ℝ)) 0 k - 0) * (0 : ℝ)) := fun k ↦ by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Finset.sum_const_zero]
    exact hgeom (k + 1)
  have hδ_lt : ρ + ∑ j : Fin 0, (Fin.elim0 j : ℝ) * (2 * h 0) ^ ((Fin.elim0 j : ℝ) - 1) < 1 := by
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hρ_lt
  have hrun := aciag_nonlinear_recurrence_with_init_zero_lo (J := 0) (M := 2 * K + 1)
    (p := ρ) (b := 2) (fBar := 0) (s := Fin.elim0) (η := Fin.elim0) (f := fun _ ↦ 0)
    (R := h) (D := fun _ ↦ 0)
    hρ_pos (by norm_num) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    monotone_const hh_nn (fun _ ↦ le_rfl) hrec le_rfl hδ_lt
  exact ⟨hρ_pos, hρ_lt, hgeom, by simpa using hrun.1, hrun.2⟩

/-- Regime-1 convergence of `A-CIAG` when `L_H * √(h 0) / (μ * √μ) ≤ 1 / 120`: using the `K`-free
gradient error bound and sharp quadratic error coefficient, the delayed recurrence closes directly
for every `0 < γ ≤ 1 / (2 * L)` without needing the extrapolation damping term. -/
theorem aciag_convergence_small_init {m K : ℕ} {μ L γ α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ))) (θ₀ : H)
    (hr : (∑ i : Fin m, L_Hi i) *
      Real.sqrt (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0) /
        (μ * Real.sqrt μ) ≤ 1 / 120) :
    let h := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f))
    (∃ δ₀, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ n : ℕ, h n ≤ δ₀ ^ natCeilDiv n (2 * K + 2) * (2 * h 0)) ∧
      ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
        Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop
          (nhds (1 - Real.sqrt (μ * γ))) := by
  intro h
  obtain ⟨hL, _, hμγ_half, h1μγ_pos, hs_pos, hs_sq, hρ_pos, _⟩ :=
    aciag_step_params_priv hμ hμL hγ0 hγ
  set L_H : ℝ := ∑ i : Fin m, L_Hi i
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  set s : ℝ := Real.sqrt (μ * γ)
  set ρ : ℝ := 1 - s
  have hh_nn : ∀ n, 0 ≤ h n := fun n ↦ aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ n
  set Cfree : ℝ := 8 * ((1 + α) ^ 2 + α ^ 2)
  set ce2 : ℝ := s + 1 / (1 - s ^ 2)
  have hCfree_nn : 0 ≤ Cfree := by positivity
  have hce2_nn : 0 ≤ ce2 := by
    have h1 : 0 < 1 - s ^ 2 := by linarith
    positivity
  have hce2_eq : ce2 * Real.sqrt (γ / μ) = γ + Real.sqrt (γ / μ) / (1 - μ * γ) := by
    dsimp only [ce2]
    rw [add_mul, sqrt_mul_sqrt_div_eq_priv hμ hγ0.le, hs_sq, one_div_mul_eq_div]
  have hα_nn : 0 ≤ α := by
    rw [hα]
    exact div_nonneg hρ_pos.le (by linarith)
  have hα_le1 : α ≤ 1 := by
    rw [hα, div_le_one (by linarith)]
    linarith
  have hCfree_le : Cfree ≤ 40 := by
    dsimp only [Cfree]
    nlinarith
  have hce2_Cfree : ce2 * Cfree ^ 2 ≤ 1600 := by
    dsimp only [ce2, Cfree]
    rw [hα]
    exact ce2_mul_cfree_sq_le_priv hs_pos.le (by linarith)
  let sVec : Fin 2 → ℝ := fun j ↦
    match j with
    | 0 => Real.sqrt (2 * γ) * (Cfree * L_H / μ)
    | 1 => ce2 * Real.sqrt (γ / μ) * (Cfree * L_H / μ) ^ 2
  let ηVec : Fin 2 → ℝ := fun j ↦
    match j with
    | 0 => 3 / 2
    | 1 => 2
  have hsVec_nn : ∀ j : Fin 2, 0 ≤ sVec j := fun j ↦ by
    fin_cases j <;> dsimp only [sVec] <;> positivity
  have hηVec_gt : ∀ j : Fin 2, 1 < ηVec j := fun j ↦ by
    fin_cases j <;> dsimp only [ηVec] <;> norm_num
  have hrec : ∀ k : ℕ,
      h (k + 1) ≤
        ρ ^ (k + 1) * (2 * h 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              ((∑ j : Fin 2,
                  sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ) +
                (windowMax (fun _ ↦ (0 : ℝ)) 0 k - 0) * (0 : ℝ)) := fun k ↦ by
    refine aciagFuncGap_succ_le_of_term_le_priv hμ hμL hconv hsmooth hγ0 hγ hα θ₀ k fun ℓ _ ↦ ?_
    simp only [Fin.sum_univ_two, mul_zero, add_zero]
    set W : ℝ := windowMax h (ℓ - (2 * K + 1)) ℓ
    have hW_nn : 0 ≤ W := windowMax_nonneg _ (hh_nn ℓ)
    have hhℓ_le : h ℓ ≤ W := le_windowMax _ ⟨Nat.sub_le _ _, le_rfl⟩
    have herr_le : ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤ Cfree * L_H / μ * W := by
      have h8 : ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
          8 * L_H / μ * ((1 + α) ^ 2 + α ^ 2) * windowMax h (ℓ - (K + 1)) ℓ :=
        norm_aciagGradError_le_eight_mul_windowMax hτ hμ hL hconv hsmooth hH γ α θ₀ ℓ
      have hsub : windowMax h (ℓ - (K + 1)) ℓ ≤ W :=
        windowMax_subset_priv (Nat.sub_le ℓ (K + 1)) (Nat.sub_le ℓ (2 * K + 1)) (by omega) le_rfl
      have hcoeff_eq : 8 * L_H / μ * ((1 + α) ^ 2 + α ^ 2) = Cfree * L_H / μ := by
        dsimp only [Cfree]
        ring
      rw [hcoeff_eq] at h8
      exact h8.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have ht1 :
        Real.sqrt (2 * γ * h ℓ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
          sVec 0 * windowMax (fun q ↦ h q ^ ηVec 0) (ℓ - (2 * K + 1)) ℓ := by
      have hW32 : W ^ (3 / 2 : ℝ) =
          windowMax (fun q ↦ h q ^ (3 / 2 : ℝ)) (ℓ - (2 * K + 1)) ℓ :=
        rpow_windowMax_eq _ (fun q _ _ ↦ hh_nn q) (by norm_num)
      calc Real.sqrt (2 * γ * h ℓ) * ‖aciagGradError f τ γ α θ₀ ℓ‖
          = Real.sqrt (2 * γ) * Real.sqrt (h ℓ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ := by
            rw [Real.sqrt_mul (by positivity)]
        _ ≤ Real.sqrt (2 * γ) * Real.sqrt W * (Cfree * L_H / μ * W) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhℓ_le) (Real.sqrt_nonneg _))
              herr_le (norm_nonneg _) (by positivity)
        _ = Real.sqrt (2 * γ) * (Cfree * L_H / μ) * (W * Real.sqrt W) := by ring
        _ = sVec 0 * W ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_eq_priv hW_nn]
        _ = sVec 0 * windowMax (fun q ↦ h q ^ ηVec 0) (ℓ - (2 * K + 1)) ℓ := by rw [hW32]
    have ht2 :
        (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 ≤
          sVec 1 * windowMax (fun q ↦ h q ^ ηVec 1) (ℓ - (2 * K + 1)) ℓ := by
      have hW2 : W ^ (2 : ℝ) = windowMax (fun q ↦ h q ^ (2 : ℝ)) (ℓ - (2 * K + 1)) ℓ :=
        rpow_windowMax_eq _ (fun q _ _ ↦ hh_nn q) (by norm_num)
      have herr_sq : ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 ≤ (Cfree * L_H / μ) ^ 2 * W ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) herr_le 2
        simpa only [mul_pow] using hp
      calc (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2
          = ce2 * Real.sqrt (γ / μ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 := by rw [hce2_eq]
        _ ≤ ce2 * Real.sqrt (γ / μ) * ((Cfree * L_H / μ) ^ 2 * W ^ 2) :=
            mul_le_mul_of_nonneg_left herr_sq (by positivity)
        _ = sVec 1 * W ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            dsimp only [sVec]
            ring
        _ = sVec 1 * windowMax (fun q ↦ h q ^ ηVec 1) (ℓ - (2 * K + 1)) ℓ := by rw [hW2]
    have hdamp_nn :
        0 ≤ (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
          ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 := by positivity
    dsimp only [h] at ht1 ht2 ⊢
    linarith
  set r : ℝ := L_H * Real.sqrt (h 0) / (μ * Real.sqrt μ)
  have hr_nn : 0 ≤ r := by positivity
  have hδ_lt : ρ + ∑ j : Fin 2, sVec j * (2 * h 0) ^ (ηVec j - 1) < 1 := by
    rw [Fin.sum_univ_two]
    have hexp0 : ηVec 0 - 1 = (1 / 2 : ℝ) := by dsimp only [ηVec]; norm_num
    have hexp1 : ηVec 1 - 1 = (1 : ℝ) := by dsimp only [ηVec]; norm_num
    rw [hexp0, hexp1, ← Real.sqrt_eq_rpow, Real.rpow_one]
    have hterm0_eq : sVec 0 * Real.sqrt (2 * h 0) = 2 * Cfree * r * s := by
      dsimp only [sVec, r, s]
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, Real.sqrt_mul hμ.le]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
      field_simp [hμ.ne', hμ_ne]
      rw [hsq2]
      ring
    have hterm1_eq : sVec 1 * (2 * h 0) = 2 * (ce2 * Cfree ^ 2) * r ^ 2 * s := by
      dsimp only [sVec, r, s]
      rw [sqrt_div_eq_sqrt_mul_div_priv hμ hγ0.le]
      have hr2 : (L_H * Real.sqrt (h 0) / (μ * Real.sqrt μ)) ^ 2 = L_H ^ 2 * h 0 / μ ^ 3 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (hh_nn 0), Real.sq_sqrt hμ.le]
        ring
      rw [hr2]
      field_simp [hμ.ne']
    have hterm0_le : sVec 0 * Real.sqrt (2 * h 0) ≤ 80 * r * s := by
      rw [hterm0_eq]
      have h1 : 2 * Cfree ≤ 80 := by linarith
      have h2 : 0 ≤ r * s := mul_nonneg hr_nn hs_pos.le
      calc 2 * Cfree * r * s = (2 * Cfree) * (r * s) := by ring
        _ ≤ 80 * (r * s) := mul_le_mul_of_nonneg_right h1 h2
        _ = 80 * r * s := by ring
    have hterm1_le : sVec 1 * (2 * h 0) ≤ 3200 * r ^ 2 * s := by
      rw [hterm1_eq]
      have h1 : 2 * (ce2 * Cfree ^ 2) ≤ 3200 := by linarith
      have h2 : 0 ≤ r ^ 2 * s := mul_nonneg (sq_nonneg r) hs_pos.le
      calc 2 * (ce2 * Cfree ^ 2) * r ^ 2 * s = (2 * (ce2 * Cfree ^ 2)) * (r ^ 2 * s) := by ring
        _ ≤ 3200 * (r ^ 2 * s) := mul_le_mul_of_nonneg_right h1 h2
        _ = 3200 * r ^ 2 * s := by ring
    have hr_sq : r ^ 2 ≤ (1 / 120 : ℝ) ^ 2 := by
      have hm := mul_le_mul hr hr hr_nn (by norm_num)
      simpa only [sq] using hm
    have hquad_le : 80 * r + 3200 * r ^ 2 ≤ 8 / 9 := by linarith
    have hsum_le : sVec 0 * Real.sqrt (2 * h 0) + sVec 1 * (2 * h 0) ≤
        (80 * r + 3200 * r ^ 2) * s := by linarith
    have hstrict : (80 * r + 3200 * r ^ 2) * s < 1 * s :=
      mul_lt_mul_of_pos_right (by linarith) hs_pos
    dsimp only [ρ]
    linarith
  have hrun := aciag_nonlinear_recurrence_with_init_zero_lo (J := 2) (M := 2 * K + 1)
    (p := ρ) (b := 2) (fBar := 0) (s := sVec) (η := ηVec) (f := fun _ ↦ 0)
    (R := h) (D := fun _ ↦ 0)
    hρ_pos (by norm_num) hsVec_nn hηVec_gt monotone_const hh_nn (fun _ ↦ le_rfl) hrec le_rfl hδ_lt
  have hδ_nn : 0 ≤ ρ + ∑ j : Fin 2, sVec j * (2 * h 0) ^ (ηVec j - 1) := by
    refine add_nonneg hρ_pos.le (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (hsVec_nn j) (Real.rpow_nonneg (by linarith [hh_nn 0]) _)
  exact ⟨⟨ρ + ∑ j : Fin 2, sVec j * (2 * h 0) ^ (ηVec j - 1), hδ_nn, hδ_lt, hrun.1⟩, hrun.2⟩

private lemma aciag_large_init_damping_priv {K : ℕ} {μ L_H γ α h₀ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hγ0 : 0 < γ) (hμγ_half : μ * γ ≤ 1 / 2)
    (hh₀ : 0 ≤ h₀) (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (hr : 1 / 120 < L_H * Real.sqrt h₀ / (μ * Real.sqrt μ))
    (hstep3 :
      γ * (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
        1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ) < 1) :
    let s := Real.sqrt (μ * γ)
    let ρ := 1 - s
    let ce2 := s + 1 / (1 - s ^ 2)
    (ρ ^ (K - 1))⁻¹ *
      (γ * (K : ℝ) ^ 2 * L_H * Real.sqrt (9 / 2) * Real.sqrt (max (2 * h₀) 0) +
        γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 4 * L_H ^ 2 / (μ * Real.sqrt μ)) * max (2 * h₀) 0) ≤
      (μ / 4) * ((1 - μ * γ) / Real.sqrt μ) := by
  intro s ρ ce2
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hμ hγ0)
  have hs_sq : s ^ 2 = μ * γ := Real.sq_sqrt (mul_pos hμ hγ0).le
  have hs2_half : s ^ 2 ≤ 1 / 2 := hs_sq.le.trans hμγ_half
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; nlinarith
  set u : ℝ := (K : ℝ) ^ 2 * (L_H * Real.sqrt h₀ / (μ * Real.sqrt μ))
  have hK_sq : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  have hu_gt : (K : ℝ) ^ 2 / 120 < u := by
    calc (K : ℝ) ^ 2 / 120 = (K : ℝ) ^ 2 * (1 / 120) := by ring
      _ < u := mul_lt_mul_of_pos_left hr hK_sq
  have hμs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hu2 : ((K : ℝ) ^ 2 * (L_H * Real.sqrt h₀ / (μ * Real.sqrt μ))) ^ 2 =
      (K : ℝ) ^ 4 * L_H ^ 2 * h₀ / μ ^ 3 := by
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hh₀, Real.sq_sqrt hμ.le]
    ring
  have hx_lt : s ^ 2 * (18 * u + 1296 * u ^ 2 + 1) < 1 := by
    have h324 : Real.sqrt 324 = 18 := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1 ?_
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hh0_rpow : h₀ ^ (1 / 2 : ℝ) = Real.sqrt h₀ := (Real.sqrt_eq_rpow h₀).symm
    have hlhs_eq :
        s ^ 2 * (18 * u + 1296 * u ^ 2 + 1) =
          γ * (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
            1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ) := by
      rw [hs_sq, h324, hh0_rpow]
      dsimp only [u]
      rw [hu2]
      field_simp [hμ.ne', hμs_pos.ne']
    rw [hlhs_eq]
    exact hstep3
  have hdamp_core := damping_factor_ineq_priv hK hs_pos hs2_half hu_gt hx_lt
  have hce2_α : ce2 * α ^ 2 = (s + 1 / (1 - s ^ 2)) * ((1 - s) / (1 + s)) ^ 2 := by
    dsimp only [ce2]
    rw [hα]
  have hmul_x :
      s ^ 2 * (12 * u + 432 * (ce2 * α ^ 2) * u ^ 2) ≤ (1 - s ^ 2) * ρ ^ (K - 1) := by
    rw [hce2_α]
    have h1 : s ^ 2 * (12 * u + 432 *
          ((s + 1 / (1 - s ^ 2)) * ((1 - s) / (1 + s)) ^ 2) * u ^ 2) ≤
        s ^ 2 * (ρ ^ (K - 1) * (18 * u + 1296 * u ^ 2)) :=
      mul_le_mul_of_nonneg_left hdamp_core (sq_nonneg s)
    have h2 : s ^ 2 * (18 * u + 1296 * u ^ 2) ≤ 1 - s ^ 2 := by linarith
    have hpow_nn : 0 ≤ ρ ^ (K - 1) := pow_nonneg hρ_pos.le _
    have h3 : s ^ 2 * (ρ ^ (K - 1) * (18 * u + 1296 * u ^ 2)) ≤ (1 - s ^ 2) * ρ ^ (K - 1) := by
      calc s ^ 2 * (ρ ^ (K - 1) * (18 * u + 1296 * u ^ 2))
          = (s ^ 2 * (18 * u + 1296 * u ^ 2)) * ρ ^ (K - 1) := by ring
        _ ≤ (1 - s ^ 2) * ρ ^ (K - 1) := mul_le_mul_of_nonneg_right h2 hpow_nn
    exact h1.trans h3
  rw [max_eq_left (by linarith), inv_mul_le_iff₀ (pow_pos hρ_pos (K - 1))]
  have h92 : Real.sqrt (9 / 2) * Real.sqrt (2 * h₀) = 3 * Real.sqrt h₀ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith), Real.sq_sqrt hh₀]
    ring
  have hident :
      (4 / Real.sqrt μ) *
        (γ * (K : ℝ) ^ 2 * L_H * Real.sqrt (9 / 2) * Real.sqrt (2 * h₀) +
          γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 4 * L_H ^ 2 / (μ * Real.sqrt μ)) * (2 * h₀)) =
      s ^ 2 * (12 * u + 432 * (ce2 * α ^ 2) * u ^ 2) := by
    have hmul_assoc :
        γ * (K : ℝ) ^ 2 * L_H * Real.sqrt (9 / 2) * Real.sqrt (2 * h₀) =
          γ * (K : ℝ) ^ 2 * L_H * (Real.sqrt (9 / 2) * Real.sqrt (2 * h₀)) := by ring
    rw [hmul_assoc, h92, hs_sq]
    dsimp only [u]
    rw [hu2]
    have hsq_μ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    field_simp [hμ.ne', hμs_pos.ne']
    have hrhs_rw :
        Real.sqrt μ * L_H *
            (Real.sqrt h₀ * μ ^ 2 * 12 +
              Real.sqrt μ * (K : ℝ) ^ 2 * L_H * ce2 * α ^ 2 * h₀ * 432) =
          12 * L_H * Real.sqrt μ * Real.sqrt h₀ * μ ^ 2 +
            432 * L_H ^ 2 * (K : ℝ) ^ 2 * ce2 * α ^ 2 * h₀ * Real.sqrt μ ^ 2 := by ring
    rw [hrhs_rw, hsq_μ]
    ring
  have hident_rhs :
      (4 / Real.sqrt μ) * (ρ ^ (K - 1) * (μ / 4 * ((1 - μ * γ) / Real.sqrt μ))) =
        (1 - s ^ 2) * ρ ^ (K - 1) := by
    rw [hs_sq]
    field_simp [hμs_pos.ne']
    rw [Real.sq_sqrt hμ.le]
  have hscaled :
      (4 / Real.sqrt μ) *
        (γ * (K : ℝ) ^ 2 * L_H * Real.sqrt (9 / 2) * Real.sqrt (2 * h₀) +
          γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 4 * L_H ^ 2 / (μ * Real.sqrt μ)) * (2 * h₀)) ≤
      (4 / Real.sqrt μ) * (ρ ^ (K - 1) * (μ / 4 * ((1 - μ * γ) / Real.sqrt μ))) := by
    rw [hident, hident_rhs]
    exact hmul_x
  exact le_of_mul_le_mul_left hscaled (by positivity)

private lemma aciag_large_init_delta_lt_priv {K : ℕ} {μ L L_H γ h₀ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ)
    (hstep1 :
      γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) *
        ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
          (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)) < Real.sqrt μ)
    (hstep2 :
      γ ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2) *
        ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
          (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3) < 2 * μ) :
    let sVec : Fin 4 → ℝ := fun j ↦
      match j with
      | 0 => Real.sqrt (2 * γ) * (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ))
      | 1 => Real.sqrt (2 * γ) * (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2)
      | 2 =>
        3 * Real.sqrt (γ / μ) * (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2)
      | 3 =>
        3 * Real.sqrt (γ / μ) * (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4)
    let ηVec : Fin 4 → ℝ := fun j ↦
      match j with
      | 0 => 3 / 2
      | 1 => 5 / 2
      | 2 => 2
      | 3 => 4
    (1 - Real.sqrt (μ * γ)) + ∑ j : Fin 4, sVec j * (2 * h₀) ^ (ηVec j - 1) < 1 := by
  intro sVec ηVec
  set s : ℝ := Real.sqrt (μ * γ)
  rw [Fin.sum_univ_four]
  have he0 : ηVec 0 - 1 = (1 / 2 : ℝ) := by dsimp only [ηVec]; norm_num
  have he1 : ηVec 1 - 1 = (3 / 2 : ℝ) := by dsimp only [ηVec]; norm_num
  have he2 : ηVec 2 - 1 = (1 : ℝ) := by dsimp only [ηVec]; norm_num
  have he3 : ηVec 3 - 1 = (3 : ℝ) := by dsimp only [ηVec]; norm_num
  rw [he0, he1, he2, he3, Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hpair1 :
      sVec 0 * (2 * h₀) ^ (1 / 2 : ℝ) + sVec 1 * (2 * h₀) ^ (3 / 2 : ℝ) < s / 2 := by
    have h18 : Real.sqrt (2 * γ) * (3 / 2 : ℝ) = Real.sqrt 18 * Real.sqrt γ / 2 := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hγ0.le]
      ring
    have hfac1 :
        sVec 0 * (2 * h₀) ^ (1 / 2 : ℝ) + sVec 1 * (2 * h₀) ^ (3 / 2 : ℝ) =
          (Real.sqrt γ / 2) *
            (γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) *
              ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
                (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ))) := by
      dsimp only [sVec]
      calc Real.sqrt (2 * γ) * (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ)) *
              (2 * h₀) ^ (1 / 2 : ℝ) +
            Real.sqrt (2 * γ) * (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2) *
              (2 * h₀) ^ (3 / 2 : ℝ)
          = (Real.sqrt (2 * γ) * (3 / 2 : ℝ)) * (γ ^ 2 * (K : ℝ) ^ 2 * L_H) *
              ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
                (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)) := by ring
        _ = (Real.sqrt γ / 2) *
              (γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) *
                ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
                  (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ))) := by
            rw [h18]; ring
    rw [hfac1]
    have hmul := mul_lt_mul_of_pos_left hstep1 (by positivity : 0 < Real.sqrt γ / 2)
    have hrhs : Real.sqrt γ / 2 * Real.sqrt μ = s / 2 := by
      dsimp only [s]
      rw [Real.sqrt_mul hμ.le]
      ring
    linarith
  have hpair2 :
      sVec 2 * (2 * h₀) + sVec 3 * (2 * h₀) ^ 3 < s / 2 := by
    have hfac2 :
        sVec 2 * (2 * h₀) + sVec 3 * (2 * h₀) ^ 3 =
          (Real.sqrt (γ / μ) / 4) *
            (γ ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2) *
              ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
                (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3)) := by
      dsimp only [sVec]
      ring
    rw [hfac2]
    have hmul := mul_lt_mul_of_pos_left hstep2
      (div_pos (Real.sqrt_pos.2 (div_pos hγ0 hμ)) (by norm_num : (0 : ℝ) < 4))
    have hrhs : Real.sqrt (γ / μ) / 4 * (2 * μ) = s / 2 := by
      rw [sqrt_div_eq_sqrt_mul_div_priv hμ hγ0.le]
      dsimp only [s]
      field_simp [hμ.ne']
      norm_num
    linarith
  linarith

/-- Regime-2 convergence of `A-CIAG` when `1 ≤ K` and `1 / 120 < L_H * √(h 0) / (μ * √μ)`:
combines the sharp perturbation bound, the exact `(ρ ^ (K - 1))⁻¹`-weighted Fubini reordering, and
the algebraic damping inequality under the three step-size inequalities. -/
theorem aciag_convergence_large_init {m K : ℕ} {μ L γ α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hK : 1 ≤ K) (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ))) (θ₀ : H)
    (hr : 1 / 120 < (∑ i : Fin m, L_Hi i) *
      Real.sqrt (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0) /
        (μ * Real.sqrt μ))
    (hstep1 :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) *
        ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
          (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)) < Real.sqrt μ)
    (hstep2 :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      γ ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2) *
        ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
          (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3) < 2 * μ)
    (hstep3 :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      γ * (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
        1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ) < 1) :
    let h := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f))
    (∃ δ₀, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ n : ℕ, h n ≤ δ₀ ^ natCeilDiv n (2 * K + 2) * (2 * h 0)) ∧
      ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
        Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop
          (nhds (1 - Real.sqrt (μ * γ))) := by
  intro h
  obtain ⟨hL, _, hμγ_half, h1μγ_pos, hs_pos, hs_sq, hρ_pos, hρ_lt⟩ :=
    aciag_step_params_priv hμ hμL hγ0 hγ
  set L_H : ℝ := ∑ i : Fin m, L_Hi i
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  set s : ℝ := Real.sqrt (μ * γ)
  set ρ : ℝ := 1 - s
  have hρ_le1 : ρ ≤ 1 := hρ_lt.le
  have hα_nn : 0 ≤ α := by
    rw [hα]
    exact div_nonneg hρ_pos.le (by linarith)
  have hα_le1 : α ≤ 1 := by
    rw [hα, div_le_one (by linarith)]
    linarith
  have hh_nn : ∀ n, 0 ≤ h n := fun n ↦ aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ n
  set ce2 : ℝ := s + 1 / (1 - s ^ 2)
  have hce2_nn : 0 ≤ ce2 := by
    have h1 : 0 < 1 - s ^ 2 := by linarith
    positivity
  have hce2_le3 : ce2 ≤ 3 := by
    dsimp only [ce2]
    have hinv : 1 / (1 - s ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    nlinarith
  have hce2_eq : ce2 * Real.sqrt (γ / μ) = γ + Real.sqrt (γ / μ) / (1 - μ * γ) := by
    dsimp only [ce2]
    rw [add_mul, sqrt_mul_sqrt_div_eq_priv hμ hγ0.le, hs_sq, one_div_mul_eq_div]
  let D : ℕ → ℝ := fun r ↦
    ‖aciagIter f τ γ α θ₀ r - aciagExtrap f τ γ α θ₀ r‖ ^ 2 / Real.sqrt γ
  have hD_nn : ∀ r : ℕ, 0 ≤ D r := fun r ↦ by
    dsimp only [D]
    positivity
  let fBar : ℝ := (μ / 4) * ((1 - μ * γ) / Real.sqrt μ)
  let fDamp : ℝ → ℝ := fun v ↦
    (ρ ^ (K - 1))⁻¹ *
      (γ * (K : ℝ) ^ 2 * L_H * Real.sqrt (9 / 2) * Real.sqrt (max v 0) +
        γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 4 * L_H ^ 2 / (μ * Real.sqrt μ)) * max v 0)
  have hfDamp_mono : Monotone fDamp := fun v w hvw ↦ by
    dsimp only [fDamp]
    have hmax : max v 0 ≤ max w 0 := max_le_max hvw le_rfl
    have hsqrt : Real.sqrt (max v 0) ≤ Real.sqrt (max w 0) := Real.sqrt_le_sqrt hmax
    have h1 : 0 ≤ (ρ ^ (K - 1))⁻¹ := inv_nonneg.2 (pow_nonneg hρ_pos.le _)
    have h2 : 0 ≤ γ * (K : ℝ) ^ 2 * L_H * Real.sqrt (9 / 2) := by positivity
    have h3 : 0 ≤ γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 4 * L_H ^ 2 / (μ * Real.sqrt μ)) := by
      positivity
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hsqrt h2) (mul_le_mul_of_nonneg_left hmax h3)) h1
  let sVec : Fin 4 → ℝ := fun j ↦
    match j with
    | 0 => Real.sqrt (2 * γ) * (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ))
    | 1 => Real.sqrt (2 * γ) * (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2)
    | 2 => 3 * Real.sqrt (γ / μ) * (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2)
    | 3 => 3 * Real.sqrt (γ / μ) * (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4)
  let ηVec : Fin 4 → ℝ := fun j ↦
    match j with
    | 0 => 3 / 2
    | 1 => 5 / 2
    | 2 => 2
    | 3 => 4
  have hsVec_nn : ∀ j : Fin 4, 0 ≤ sVec j := fun j ↦ by
    fin_cases j <;> dsimp only [sVec] <;> positivity
  have hηVec_gt : ∀ j : Fin 4, 1 < ηVec j := fun j ↦ by
    fin_cases j <;> dsimp only [ηVec] <;> norm_num
  have hrec : ∀ k : ℕ,
      h (k + 1) ≤
        ρ ^ (k + 1) * (2 * h 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              ((∑ j : Fin 4,
                  sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ) +
                (windowMax (fun q ↦ fDamp (h q)) 0 k - fBar) * D ℓ) := fun k ↦ by
    have hsh := aciagFuncGap_succ_le_sharp hμ hL hconv hsmooth hγ0 hγ hα τ θ₀ k
    set V : ℝ := windowMax h 0 k
    have hV_nn : 0 ≤ V := windowMax_nonneg (Nat.zero_le k) (hh_nn k)
    have hfV_le : fDamp V ≤ windowMax (fun q ↦ fDamp (h q)) 0 k := by
      obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ :=
        Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.2 (Nat.zero_le k)) h
      have hV_eq : V = h q₀ := by
        dsimp only [V]
        rw [windowMax_def, hq₀_eq]
      rw [hV_eq]
      exact le_windowMax (R := fun q ↦ fDamp (h q)) (Nat.zero_le k) (Finset.mem_Icc.1 hq₀_mem)
    set C : ℝ :=
      γ * (K : ℝ) * L_H * Real.sqrt (9 / 2) * Real.sqrt V +
        γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 3 * L_H ^ 2 / (μ * Real.sqrt μ)) * V
    have hC_nn : 0 ≤ C := by positivity
    have hper : ∀ ℓ ∈ Finset.Icc 0 k,
        Real.sqrt (2 * γ * h ℓ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ +
          (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
          (μ / 4) * ((1 - μ * γ) / s) *
            ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 ≤
        (∑ j : Fin 4, sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ) +
          C * (∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) - fBar * D ℓ := fun ℓ hℓ ↦ by
      have hℓk : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
      set W : ℝ := windowMax h (ℓ - (2 * K + 1)) ℓ
      have hW_nn : 0 ≤ W := windowMax_nonneg _ (hh_nn ℓ)
      have hhℓ_W : h ℓ ≤ W := le_windowMax _ ⟨Nat.sub_le _ _, le_rfl⟩
      have hhℓ_V : h ℓ ≤ V := le_windowMax (Nat.zero_le k) ⟨Nat.zero_le _, hℓk⟩
      have he1 := norm_aciagGradError_le_funcGap_widened hτ hμ hL hconv hsmooth hH
        hα_nn hα_le1 γ θ₀ ℓ
      have he2 := norm_aciagGradError_sq_le_funcGap_widened hτ hμ hL hconv hsmooth hH
        hα_nn hα_le1 γ θ₀ ℓ
      have hW1_le : windowMax h (ℓ - (K + 1)) ℓ ≤ W :=
        windowMax_subset_priv (Nat.sub_le ℓ (K + 1)) (Nat.sub_le ℓ (2 * K + 1)) (by omega) le_rfl
      have hW2_eq : windowMax (fun q ↦ h q ^ 2) (ℓ - (2 * K + 1)) ℓ = W ^ 2 := by
        rw [← Real.rpow_two, rpow_windowMax_eq _ (fun q _ _ ↦ hh_nn q) (by norm_num)]
        exact windowMax_congr _ _ rfl rfl fun q _ _ ↦ (Real.rpow_two (h q)).symm
      have hW1sq_le :
          windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) ℓ ≤
            windowMax (fun q ↦ h q ^ (2 : ℝ)) (ℓ - (2 * K + 1)) ℓ := by
        refine (windowMax_subset_priv (Nat.sub_le ℓ (K + 1)) (Nat.sub_le ℓ (2 * K + 1))
          (by omega) le_rfl).trans_eq ?_
        exact windowMax_congr _ _ rfl rfl fun q _ _ ↦ (Real.rpow_two (h q)).symm
      have hW4_eq :
          windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) ℓ =
            windowMax (fun q ↦ h q ^ (4 : ℝ)) (ℓ - (2 * K + 1)) ℓ :=
        windowMax_congr _ _ rfl rfl fun q _ _ ↦ (Real.rpow_natCast (h q) 4).symm
      have hsqrt_γ_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.2 hγ0).ne'
      have hlin_sum :
          Real.sqrt (2 * γ * h ℓ) *
            (3 * (K : ℝ) * L_H / 2 *
              ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) ≤
          γ * (K : ℝ) * L_H * Real.sqrt (9 / 2) * Real.sqrt V *
            ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
        have hsqrt_eq : Real.sqrt (2 * γ) * (3 / 2 : ℝ) = Real.sqrt γ * Real.sqrt (9 / 2) := by
          refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ0.le,
            Real.sq_sqrt (by norm_num)]
          ring
        have hsum_D :
            Real.sqrt γ *
              ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 =
            γ * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [D]
          have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
          field_simp [hsqrt_γ_ne]
          rw [hsqγ]
          ring
        rw [Real.sqrt_mul (by positivity)]
        calc Real.sqrt (2 * γ) * Real.sqrt (h ℓ) *
              (3 * (K : ℝ) * L_H / 2 *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                  ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2)
            = (Real.sqrt (2 * γ) * (3 / 2 : ℝ)) * (K : ℝ) * L_H * Real.sqrt (h ℓ) *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                  ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 := by ring
          _ = (K : ℝ) * L_H * Real.sqrt (9 / 2) * Real.sqrt (h ℓ) *
                (Real.sqrt γ * ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                  ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) := by
              rw [hsqrt_eq]; ring
          _ = γ * (K : ℝ) * L_H * Real.sqrt (9 / 2) * Real.sqrt (h ℓ) *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
              rw [hsum_D]; ring
          _ ≤ γ * (K : ℝ) * L_H * Real.sqrt (9 / 2) * Real.sqrt V *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
              have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) :=
                Finset.sum_nonneg fun j _ ↦ hD_nn (j + 1)
              have hpref : 0 ≤ γ * (K : ℝ) * L_H * Real.sqrt (9 / 2) := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhℓ_V) hpref) hsum_nn
      have hlin_w1 :
          Real.sqrt (2 * γ * h ℓ) *
            (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ) *
              windowMax h (ℓ - (K + 1)) ℓ) ≤
          sVec 0 * windowMax (fun q ↦ h q ^ ηVec 0) (ℓ - (2 * K + 1)) ℓ := by
        rw [Real.sqrt_mul (by positivity)]
        have hW32 : W ^ (3 / 2 : ℝ) =
            windowMax (fun q ↦ h q ^ (3 / 2 : ℝ)) (ℓ - (2 * K + 1)) ℓ :=
          rpow_windowMax_eq _ (fun q _ _ ↦ hh_nn q) (by norm_num)
        have hprod : Real.sqrt (h ℓ) * windowMax h (ℓ - (K + 1)) ℓ ≤ W * Real.sqrt W := by
          have h1 := mul_le_mul (Real.sqrt_le_sqrt hhℓ_W) hW1_le
            (windowMax_nonneg _ (hh_nn ℓ)) (Real.sqrt_nonneg _)
          linarith
        calc Real.sqrt (2 * γ) * Real.sqrt (h ℓ) *
              (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ) *
                windowMax h (ℓ - (K + 1)) ℓ)
            = sVec 0 * (Real.sqrt (h ℓ) * windowMax h (ℓ - (K + 1)) ℓ) := by
              dsimp only [sVec]
              ring
          _ ≤ sVec 0 * (W * Real.sqrt W) := mul_le_mul_of_nonneg_left hprod (hsVec_nn 0)
          _ = sVec 0 * windowMax (fun q ↦ h q ^ ηVec 0) (ℓ - (2 * K + 1)) ℓ := by
              rw [← rpow_three_halves_eq_priv hW_nn, hW32]
      have hlin_w2 :
          Real.sqrt (2 * γ * h ℓ) *
            (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2 *
              windowMax (fun q ↦ h q ^ 2) (ℓ - (2 * K + 1)) ℓ) ≤
          sVec 1 * windowMax (fun q ↦ h q ^ ηVec 1) (ℓ - (2 * K + 1)) ℓ := by
        rw [Real.sqrt_mul (by positivity), hW2_eq]
        have hW52 : W ^ (5 / 2 : ℝ) =
            windowMax (fun q ↦ h q ^ (5 / 2 : ℝ)) (ℓ - (2 * K + 1)) ℓ :=
          rpow_windowMax_eq _ (fun q _ _ ↦ hh_nn q) (by norm_num)
        have hprod : Real.sqrt (h ℓ) * W ^ 2 ≤ W ^ 2 * Real.sqrt W := by
          have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhℓ_W) (sq_nonneg W)
          linarith
        calc Real.sqrt (2 * γ) * Real.sqrt (h ℓ) *
              (γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2 * W ^ 2)
            = sVec 1 * (Real.sqrt (h ℓ) * W ^ 2) := by
              dsimp only [sVec]
              ring
          _ ≤ sVec 1 * (W ^ 2 * Real.sqrt W) := mul_le_mul_of_nonneg_left hprod (hsVec_nn 1)
          _ = sVec 1 * windowMax (fun q ↦ h q ^ ηVec 1) (ℓ - (2 * K + 1)) ℓ := by
              rw [← rpow_five_halves_eq_priv hW_nn, hW52]
      have hlin_all :
          Real.sqrt (2 * γ * h ℓ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
            γ * (K : ℝ) * L_H * Real.sqrt (9 / 2) * Real.sqrt V *
                (∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) +
              sVec 0 * windowMax (fun q ↦ h q ^ ηVec 0) (ℓ - (2 * K + 1)) ℓ +
              sVec 1 * windowMax (fun q ↦ h q ^ ηVec 1) (ℓ - (2 * K + 1)) ℓ := by
        have hm := mul_le_mul_of_nonneg_left he1 (Real.sqrt_nonneg (2 * γ * h ℓ))
        rw [mul_add, mul_add] at hm
        exact hm.trans (add_le_add (add_le_add hlin_sum hlin_w1) hlin_w2)
      have hquad_sum :
          ce2 * Real.sqrt (γ / μ) *
            (27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
              ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4) ≤
          γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 3 * L_H ^ 2 / (μ * Real.sqrt μ)) * V *
            ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
        have hterm4 :
            ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
              ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4 ≤
            (8 * α ^ 2 / μ * V * Real.sqrt γ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < ℓ := (Finset.mem_Ico.1 hj).2
          have hdisp := norm_aciagIter_sub_aciagExtrap_sq_le_mul_funcGap hμ hL hconv hsmooth
            τ γ α θ₀ (j + 1)
          have h1 : h (j + 1) ≤ V := le_windowMax (Nat.zero_le k) ⟨Nat.zero_le _, by omega⟩
          have h2 : h (j + 1 - 1) ≤ V := le_windowMax (Nat.zero_le k) ⟨Nat.zero_le _, by omega⟩
          have hsq_le :
              ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 ≤
                8 * α ^ 2 / μ * V := by
            have hsum_v : h (j + 1) + h (j + 1 - 1) ≤ 2 * V := by linarith
            calc ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2
                ≤ α ^ 2 * (4 / μ) * (h (j + 1) + h (j + 1 - 1)) := hdisp
              _ ≤ α ^ 2 * (4 / μ) * (2 * V) :=
                  mul_le_mul_of_nonneg_left hsum_v (by positivity)
              _ = 8 * α ^ 2 / μ * V := by ring
          have h4_eq :
              ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4 =
                ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 *
                  ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 := by ring
          have hD_eq :
              Real.sqrt γ * D (j + 1) =
                ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 := by
            dsimp only [D]
            exact mul_div_cancel₀ _ hsqrt_γ_ne
          rw [h4_eq, mul_assoc, hD_eq]
          exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        have hsqrt_id :
            Real.sqrt (γ / μ) * Real.sqrt γ = γ / Real.sqrt μ := by
          rw [Real.sqrt_div hγ0.le, div_mul_eq_mul_div, Real.mul_self_sqrt hγ0.le]
        calc ce2 * Real.sqrt (γ / μ) *
              (27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
                  ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4)
            ≤ ce2 * Real.sqrt (γ / μ) *
                (27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
                  ((8 * α ^ 2 / μ * V * Real.sqrt γ) *
                    ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hterm4 (by positivity)) (by positivity)
          _ = 54 * ce2 * α ^ 2 * (K : ℝ) ^ 3 * L_H ^ 2 / μ *
                (Real.sqrt (γ / μ) * Real.sqrt γ) * V *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by ring
          _ = γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 3 * L_H ^ 2 / (μ * Real.sqrt μ)) * V *
                ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
              rw [hsqrt_id]
              ring
      have hquad_w1 :
          ce2 * Real.sqrt (γ / μ) *
            (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
              windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) ℓ) ≤
          sVec 2 * windowMax (fun q ↦ h q ^ ηVec 2) (ℓ - (2 * K + 1)) ℓ := by
        have hfac : ce2 * Real.sqrt (γ / μ) ≤ 3 * Real.sqrt (γ / μ) :=
          mul_le_mul_of_nonneg_right hce2_le3 (Real.sqrt_nonneg _)
        have hnn1 :
            0 ≤ γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
              windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) ℓ := by
          have hwm := windowMax_nonneg (R := fun q ↦ h q ^ 2) (Nat.sub_le ℓ (K + 1)) (sq_nonneg _)
          positivity
        calc ce2 * Real.sqrt (γ / μ) *
              (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
                windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) ℓ)
            ≤ 3 * Real.sqrt (γ / μ) *
                (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
                  windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) ℓ) :=
              mul_le_mul_of_nonneg_right hfac hnn1
          _ = sVec 2 * windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) ℓ := by
              dsimp only [sVec]
              ring
          _ ≤ sVec 2 * windowMax (fun q ↦ h q ^ ηVec 2) (ℓ - (2 * K + 1)) ℓ :=
              mul_le_mul_of_nonneg_left hW1sq_le (hsVec_nn 2)
      have hquad_w2 :
          ce2 * Real.sqrt (γ / μ) *
            (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
              windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) ℓ) ≤
          sVec 3 * windowMax (fun q ↦ h q ^ ηVec 3) (ℓ - (2 * K + 1)) ℓ := by
        have hfac : ce2 * Real.sqrt (γ / μ) ≤ 3 * Real.sqrt (γ / μ) :=
          mul_le_mul_of_nonneg_right hce2_le3 (Real.sqrt_nonneg _)
        have hnn2 :
            0 ≤ γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
              windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) ℓ := by
          have hwm := windowMax_nonneg (R := fun q ↦ h q ^ 4) (Nat.sub_le ℓ (2 * K + 1))
            (by positivity)
          positivity
        calc ce2 * Real.sqrt (γ / μ) *
              (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
                windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) ℓ)
            ≤ 3 * Real.sqrt (γ / μ) *
                (γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
                  windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) ℓ) :=
              mul_le_mul_of_nonneg_right hfac hnn2
          _ = sVec 3 * windowMax (fun q ↦ h q ^ ηVec 3) (ℓ - (2 * K + 1)) ℓ := by
              rw [hW4_eq]
              dsimp only [sVec, ηVec]
              ring
      have hquad_all :
          (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 ≤
            γ * (54 * ce2 * α ^ 2 * (K : ℝ) ^ 3 * L_H ^ 2 / (μ * Real.sqrt μ)) * V *
                (∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) +
              sVec 2 * windowMax (fun q ↦ h q ^ ηVec 2) (ℓ - (2 * K + 1)) ℓ +
              sVec 3 * windowMax (fun q ↦ h q ^ ηVec 3) (ℓ - (2 * K + 1)) ℓ := by
        rw [← hce2_eq]
        have hm := mul_le_mul_of_nonneg_left he2
          (mul_nonneg hce2_nn (Real.sqrt_nonneg (γ / μ)))
        rw [mul_add, mul_add] at hm
        exact hm.trans (add_le_add (add_le_add hquad_sum hquad_w1) hquad_w2)
      have hdamp_eq :
          (μ / 4) * ((1 - μ * γ) / s) *
              ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 =
            fBar * D ℓ := by
        dsimp only [fBar, D, s]
        rw [Real.sqrt_mul hμ.le]
        ring
      rw [Fin.sum_univ_four, hdamp_eq]
      dsimp only [C]
      linarith
    have hsum_per :
        ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) *
            (Real.sqrt (2 * γ * h ℓ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ +
              (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
              (μ / 4) * ((1 - μ * γ) / s) *
                ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2) ≤
        ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) *
            ((∑ j : Fin 4, sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ) +
              C * (∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) - fBar * D ℓ) :=
      Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left (hper ℓ hℓ) (pow_nonneg hρ_pos.le _)
    have hfub :
        ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) * (C * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) ≤
        ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * (fDamp V * D r) := by
      have hlhs :
          ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * (C * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) =
            C * ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      have hrhs :
          C * ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * ((ρ ^ (K - 1))⁻¹ * (K : ℝ) * D r) =
            ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * (fDamp V * D r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [fDamp, C]
        rw [max_eq_left hV_nn]
        ring
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left (fubini_delayed_sum_le_priv hK hρ_pos hρ_le1 hD_nn k) hC_nn
    have hsplit_lhs :
        ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) *
            ((∑ j : Fin 4, sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ) +
              C * (∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1)) - fBar * D ℓ) =
        (∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              (∑ j : Fin 4, sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ)) +
          (∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) * (C * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, D (j + 1))) -
          (∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * (fBar * D ℓ)) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsplit_rhs :
        ∑ ℓ ∈ Finset.Icc 0 k,
          ρ ^ (k - ℓ) *
            ((∑ j : Fin 4, sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ) +
              (windowMax (fun q ↦ fDamp (h q)) 0 k - fBar) * D ℓ) =
        (∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              (∑ j : Fin 4, sVec j * windowMax (fun q ↦ h q ^ ηVec j) (ℓ - (2 * K + 1)) ℓ)) +
          (∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * (windowMax (fun q ↦ fDamp (h q)) 0 k * D ℓ)) -
          (∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * (fBar * D ℓ)) := by
      simp only [sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hV_wm :
        ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * (fDamp V * D r) ≤
          ∑ r ∈ Finset.Icc 0 k, ρ ^ (k - r) * (windowMax (fun q ↦ fDamp (h q)) 0 k * D r) :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfV_le (hD_nn r))
          (pow_nonneg hρ_pos.le _)
    dsimp only [h, ρ, s] at hsum_per hsplit_lhs hsplit_rhs hfub hV_wm ⊢
    linarith [hsh, hsum_per, hsplit_lhs, hsplit_rhs, hfub, hV_wm]
  have hfBar : fDamp (2 * h 0) ≤ fBar :=
    aciag_large_init_damping_priv hK hμ hγ0 hμγ_half (hh_nn 0) hα hr hstep3
  have hδ_lt : ρ + ∑ j : Fin 4, sVec j * (2 * h 0) ^ (ηVec j - 1) < 1 :=
    aciag_large_init_delta_lt_priv hμ hγ0 hstep1 hstep2
  have hrun := aciag_nonlinear_recurrence_with_init_zero_lo (J := 4) (M := 2 * K + 1)
    (p := ρ) (b := 2) (fBar := fBar) (s := sVec) (η := ηVec) (f := fDamp) (R := h) (D := D)
    hρ_pos (by norm_num) hsVec_nn hηVec_gt hfDamp_mono hh_nn hD_nn hrec hfBar hδ_lt
  have hδ_nn : 0 ≤ ρ + ∑ j : Fin 4, sVec j * (2 * h 0) ^ (ηVec j - 1) := by
    refine add_nonneg hρ_pos.le (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (hsVec_nn j) (Real.rpow_nonneg (by linarith [hh_nn 0]) _)
  exact ⟨⟨ρ + ∑ j : Fin 4, sVec j * (2 * h 0) ^ (ηVec j - 1), hδ_nn, hδ_lt, hrun.1⟩, hrun.2⟩

end Regimes

end Papers.arxiv_1806_00125

end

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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonlinear Delayed Recurrence Inequalities for Incremental Optimization

This module formalizes the two-phase linear convergence analysis for nonnegative sequences governed
by delayed superlinear recurrence inequalities arising in curvature-aided incremental gradient
methods (`arXiv:1806.00125`). Under an initial-value smallness condition, such sequences enjoy a
global block-geometric decay bound together with a strictly positive majorant sequence whose
consecutive ratios converge asymptotically to the linear contraction factor `p`.

All sequences use 0-based `ℕ` indexing (`R n` corresponds to `R^{(n+1)}` in the 1-based notation of
the paper, so `R 0` corresponds to `R^{(1)}`). Finite-window maxima are represented on manifestly
nonempty closed intervals via `windowMax`.

## Main declarations

- Ceiling division and discrete window maxima:
  `natCeilDiv`, `natCeilDiv_def`, `natCeilDiv_zero`,
  `natCeilDiv_one`, `natCeilDiv_le_iff`,
  `lt_natCeilDiv_iff`, `natCeilDiv_eq_nat_ceil`,
  `natCeilDiv_mono`, `windowMax`, `windowMax_def`,
  `windowMax_self`, `windowMax_congr`,
  `windowMax_min_left`, `le_windowMax`,
  `windowMax_nonneg`, `windowMax_le_iff`,
  `windowMax_mono`, `rpow_windowMax_eq`.
- Direct delayed superlinear recurrence bounds and asymptotic ratio convergence:
  `ciag_nonlinear_recurrence_bound`,
  `ciag_nonlinear_recurrence_asymptotic`,
  `ciag_nonlinear_recurrence`.
- Convolved delayed superlinear recurrence auxiliary system, block decay, and asymptotic rate:
  `aciagAuxSeq`, `aciagAuxSeq_def`, `aciagAuxSeq_zero`, `aciagAuxSeq_one`,
  `aciagAuxSeq_add_two`, `aciagAuxSeq_succ_eq_sum`, `aciagAuxSeq_ge_and_le_zero_lo`,
  `aciagAuxSeq_ge_and_le`, `aciag_nonlinear_recurrence`,
  `aciag_nonlinear_recurrence_exact_divisor`, `aciag_nonlinear_recurrence_with_init_zero_lo`,
  `aciag_nonlinear_recurrence_with_init`.

## Source correspondence

Corresponds to `ciag_journal_Final.tex` (`arXiv:1806.00125v2`):
- Proposition 5 (Eqs. (48)–(50) and Appendix C): `ciag_nonlinear_recurrence_bound`,
  `ciag_nonlinear_recurrence_asymptotic`, `ciag_nonlinear_recurrence`.
- Proposition 6 (Eqs. (54)–(56) and Appendix G, Eqs. (100)–(101)): `aciagAuxSeq`,
  `aciagAuxSeq_succ_eq_sum`, `aciagAuxSeq_ge_and_le_zero_lo`, `aciagAuxSeq_ge_and_le`,
  `aciag_nonlinear_recurrence`, `aciag_nonlinear_recurrence_exact_divisor`,
  `aciag_nonlinear_recurrence_with_init_zero_lo`, `aciag_nonlinear_recurrence_with_init`.

## Formalization notes

1. **Proposition 5(a) (line 1110)**: The 1-based statement writes
   $R^{(k)} \le \delta^{\lceil k / M \rceil} R^{(1)}$ for all $k \ge 1$, which at $k = 1$ yields
   $R^{(1)} \le \delta R^{(1)}$ and fails whenever $R^{(1)} > 0$ and $\delta < 1$. Appendix C
   (Eq. (68), line 1692) derives the intended exponent $\lceil (k - 1) / M \rceil$, formalized here
   in 0-based indexing ($n = k - 1$) as `natCeilDiv n M`.
2. **Appendix G proof of Proposition 6 (lines 2269, 2281, 2354)**: With exact initial matching
   $\bar{R}^{(1)} = R^{(1)}$, the delayed window $[(\ell - M)_{++}, \ell]$ spans up to $M + 1$
   indices, so $q = 1$ remains in the window at $\ell = M + 1$ and the claimed divisor-$M$ bound
   $\bar{R}^{(k+1)} \le \delta^{\lceil k / M \rceil} (b \bar{R}^{(1)})$ fails at $k = M + 1$
   (e.g., $M = 1$, $p = s_1 = 1/4$, $\eta_1 = 2$, $b = R^{(1)} = 1$). Here `aciagAuxSeq_ge_and_le`
   proves the sharp divisor `M + 1` bound for the exact-initialization auxiliary sequence, while
   `aciag_nonlinear_recurrence_exact_divisor` recovers the verbatim divisor `M` bound for `0 < M`,
   `0 ≤ p`, and `0 < δ < 1` by allowing a scaled initial value `Rbar 0 ≥ R 0`.
-/

@[expose] public section

namespace Papers.arxiv_1806_00125

/-! ### Ceiling division and discrete window maxima -/

/-- Natural-number ceiling division `⌈a / M⌉`, defined on `ℕ` by `(a + M - 1) / M`. -/
def natCeilDiv (a M : ℕ) : ℕ :=
  (a + M - 1) / M

theorem natCeilDiv_def (a M : ℕ) : natCeilDiv a M = (a + M - 1) / M :=
  rfl

@[simp, grind =]
theorem natCeilDiv_zero (M : ℕ) : natCeilDiv 0 M = 0 := by
  rcases M with _ | M
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

@[simp, grind =]
theorem natCeilDiv_one (a : ℕ) : natCeilDiv a 1 = a := by
  simp [natCeilDiv_def]

/-- Characterization of `natCeilDiv a M ≤ z` as `a ≤ z * M` for positive divisor `M`. -/
theorem natCeilDiv_le_iff {a M z : ℕ} (hM : 0 < M) :
    natCeilDiv a M ≤ z ↔ a ≤ z * M := by
  rw [natCeilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hM, Nat.succ_mul]
  omega

/-- Characterization of `z < natCeilDiv a M` as `z * M < a` for positive divisor `M`. -/
theorem lt_natCeilDiv_iff {a M z : ℕ} (hM : 0 < M) :
    z < natCeilDiv a M ↔ z * M < a := by
  rw [← not_le, natCeilDiv_le_iff hM, not_le]

/-- Agreement of `natCeilDiv a M` with `⌈(a : ℝ) / (M : ℝ)⌉₊` for positive `M`. -/
theorem natCeilDiv_eq_nat_ceil {a M : ℕ} (hM : 0 < M) :
    natCeilDiv a M = ⌈(a : ℝ) / (M : ℝ)⌉₊ := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  apply le_antisymm
  · rw [natCeilDiv_le_iff hM]
    have hceil : (a : ℝ) / (M : ℝ) ≤ (⌈(a : ℝ) / (M : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : (a : ℝ) ≤ (⌈(a : ℝ) / (M : ℝ)⌉₊ : ℝ) * (M : ℝ) :=
      (div_le_iff₀ hMR).mp hceil
    exact_mod_cast hmul
  · rw [Nat.ceil_le, div_le_iff₀ hMR]
    exact_mod_cast (natCeilDiv_le_iff hM).mp le_rfl

/-- Monotonicity of `natCeilDiv` in its numerator. -/
theorem natCeilDiv_mono {a b M : ℕ} (hab : a ≤ b) :
    natCeilDiv a M ≤ natCeilDiv b M :=
  Nat.div_le_div_right (by omega)

private lemma natCeilDiv_succ_pos {n M : ℕ} (hM : 0 < M) :
    1 ≤ natCeilDiv (n + 1) M :=
  (lt_natCeilDiv_iff hM).mpr (by omega)

private lemma natCeilDiv_succ_le_add_one {n q M : ℕ} (hM : 0 < M) (hq : n + 1 - M ≤ q) :
    natCeilDiv (n + 1) M ≤ natCeilDiv q M + 1 := by
  rw [natCeilDiv_le_iff hM, Nat.succ_mul]
  have hq_le : q ≤ natCeilDiv q M * M := (natCeilDiv_le_iff hM).mp le_rfl
  omega

private lemma tendsto_natCeilDiv_window_atTop {M : ℕ} (hM : 0 < M) :
    Filter.Tendsto (fun n ↦ natCeilDiv (n + 1 - M) M) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨B * M + M, fun n hn ↦ ?_⟩
  exact Nat.le_of_lt ((lt_natCeilDiv_iff hM).mpr (by omega))

/-- Maximum of a real sequence `R` over the nonempty discrete interval `[lo, hi]`. -/
def windowMax (R : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi := by omega) : ℝ :=
  (Finset.Icc lo hi).sup' (Finset.nonempty_Icc.2 h) R

theorem windowMax_def (R : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    windowMax R lo hi h = (Finset.Icc lo hi).sup' (Finset.nonempty_Icc.2 h) R :=
  rfl

@[simp, grind =]
theorem windowMax_self (R : ℕ → ℝ) (n : ℕ) (h : n ≤ n := le_refl n) :
    windowMax R n n h = R n := by
  simp [windowMax_def]

/-- Congruence rule for `windowMax` over equal interval endpoints and pointwise equal sequences. -/
theorem windowMax_congr {R₁ R₂ : ℕ → ℝ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) (hlo : lo₁ = lo₂) (hhi : hi₁ = hi₂)
    (hR : ∀ q, lo₁ ≤ q → q ≤ hi₁ → R₁ q = R₂ q) :
    windowMax R₁ lo₁ hi₁ h₁ = windowMax R₂ lo₂ hi₂ h₂ := by
  subst hlo hhi
  exact Finset.sup'_congr _ rfl fun q hq ↦
    hR q (Finset.mem_Icc.1 hq).1 (Finset.mem_Icc.1 hq).2

/-- Simplification of `windowMax R (min ℓ k) k` when `ℓ ≤ k`. -/
theorem windowMax_min_left (R : ℕ → ℝ) {ℓ k : ℕ} (hℓ : ℓ ≤ k) :
    windowMax R (min ℓ k) k = windowMax R ℓ k hℓ :=
  windowMax_congr _ hℓ (Nat.min_eq_left hℓ) rfl fun _ _ _ ↦ rfl

/-- Any value `R q` for `q ∈ [lo, hi]` is bounded above by `windowMax R lo hi`. -/
theorem le_windowMax {R : ℕ → ℝ} {lo hi q : ℕ} (h : lo ≤ hi) (hq : lo ≤ q ∧ q ≤ hi) :
    R q ≤ windowMax R lo hi h :=
  Finset.le_sup' R (Finset.mem_Icc.2 hq)

/-- Nonnegativity of `windowMax R lo hi` whenever the endpoint value `R hi` is nonnegative. -/
theorem windowMax_nonneg {R : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi) (hR : 0 ≤ R hi) :
    0 ≤ windowMax R lo hi h :=
  hR.trans (le_windowMax h ⟨h, le_rfl⟩)

/-- Upper-bound characterization of `windowMax R lo hi ≤ c`. -/
theorem windowMax_le_iff {R : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi) {c : ℝ} :
    windowMax R lo hi h ≤ c ↔ ∀ q, lo ≤ q → q ≤ hi → R q ≤ c := by
  simp only [windowMax_def, Finset.sup'_le_iff, Finset.mem_Icc, and_imp]

/-- Pointwise monotonicity of `windowMax` with respect to the underlying sequence. -/
theorem windowMax_mono {R₁ R₂ : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi)
    (hR : ∀ q, lo ≤ q → q ≤ hi → R₁ q ≤ R₂ q) :
    windowMax R₁ lo hi h ≤ windowMax R₂ lo hi h := by
  rw [windowMax_le_iff]
  intro q hlo hhi
  exact (hR q hlo hhi).trans (le_windowMax h ⟨hlo, hhi⟩)

/-- Commutation of nonnegative real powers with `windowMax` on nonnegative sequences. -/
theorem rpow_windowMax_eq {R : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi) {η : ℝ}
    (hR : ∀ q, lo ≤ q → q ≤ hi → 0 ≤ R q) (hη : 0 ≤ η) :
    windowMax R lo hi h ^ η = windowMax (fun q ↦ R q ^ η) lo hi h := by
  apply le_antisymm
  · obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.2 h) R
    rw [windowMax_def, hq₀_eq]
    exact le_windowMax (R := fun q ↦ R q ^ η) h (Finset.mem_Icc.1 hq₀_mem)
  · rw [windowMax_le_iff]
    intro q hlo hhi
    exact Real.rpow_le_rpow (hR q hlo hhi) (le_windowMax h ⟨hlo, hhi⟩) hη

/-! ### Shared block-decay and asymptotic-ratio engines -/

private lemma rpow_eq_rpow_sub_one_mul {x η : ℝ} (hx : 0 ≤ x) (hη : 1 < η) :
    x ^ η = x ^ (η - 1) * x := by
  calc
    x ^ η = x ^ ((η - 1) + 1) := by ring_nf
    _ = x ^ (η - 1) * x ^ (1 : ℝ) := Real.rpow_add_of_nonneg hx (by linarith) zero_le_one
    _ = x ^ (η - 1) * x := by rw [Real.rpow_one]

private lemma rpow_pow_comm {x y : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x ^ m) ^ y = (x ^ y) ^ m := by
  calc
    (x ^ m) ^ y = (x ^ (m : ℝ)) ^ y := by rw [Real.rpow_natCast]
    _ = x ^ ((m : ℝ) * y) := by rw [← Real.rpow_mul hx]
    _ = x ^ (y * (m : ℝ)) := by rw [mul_comm]
    _ = (x ^ y) ^ (m : ℝ) := by rw [Real.rpow_mul hx]
    _ = (x ^ y) ^ m := by rw [Real.rpow_natCast]

private lemma window_step_decay_bound
    {J M' n : ℕ} {p δ C : ℝ} {w η : Fin J → ℝ} {R : ℕ → ℝ}
    (hM' : 0 < M') (hp0 : 0 ≤ p) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (hw : ∀ j : Fin J, 0 ≤ w j) (hη : ∀ j : Fin J, 1 < η j)
    (hcond : p + ∑ j : Fin J, w j * C ^ (η j - 1) ≤ δ)
    (hR_nonneg : ∀ q, n + 1 - M' ≤ q → q ≤ n → 0 ≤ R q)
    (hIH : ∀ q, n + 1 - M' ≤ q → q ≤ n → R q ≤ δ ^ natCeilDiv q M' * C)
    (hstep : R (n + 1) ≤
      p * R n + ∑ j : Fin J, w j * windowMax (fun q ↦ R q ^ η j) (n + 1 - M') n) :
    R (n + 1) ≤ δ ^ natCeilDiv (n + 1) M' * C := by
  set c := natCeilDiv (n + 1) M' - 1
  have hc_pos : 1 ≤ natCeilDiv (n + 1) M' := natCeilDiv_succ_pos hM'
  have hc_succ : c + 1 = natCeilDiv (n + 1) M' := by omega
  have hδc_nonneg : 0 ≤ δ ^ c := pow_nonneg hδ0 c
  have hδc_le_one : δ ^ c ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hq_bound : ∀ q, n + 1 - M' ≤ q → q ≤ n → R q ≤ δ ^ c * C := fun q hq_lo hq_hi ↦ by
    have hceil_step := natCeilDiv_succ_le_add_one hM' hq_lo
    exact (hIH q hq_lo hq_hi).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ0 hδ1 (by omega)) hC)
  have hRn : p * R n ≤ δ ^ c * (p * C) := by
    have := mul_le_mul_of_nonneg_left (hq_bound n (by omega) le_rfl) hp0
    linarith
  have hsum :
      ∑ j : Fin J, w j * windowMax (fun q ↦ R q ^ η j) (n + 1 - M') n ≤
        ∑ j : Fin J, δ ^ c * (w j * C ^ (η j - 1) * C) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hwm : windowMax (fun q ↦ R q ^ η j) (n + 1 - M') n ≤ (δ ^ c * C) ^ η j := by
      rw [windowMax_le_iff]
      intro q hq_lo hq_hi
      exact Real.rpow_le_rpow (hR_nonneg q hq_lo hq_hi) (hq_bound q hq_lo hq_hi)
        (by linarith [hη j])
    have hrpow_split : (δ ^ c * C) ^ η j ≤ δ ^ c * (C ^ (η j - 1) * C) := by
      rw [Real.mul_rpow hδc_nonneg hC, rpow_eq_rpow_sub_one_mul hC (hη j)]
      have hδc_rpow : (δ ^ c) ^ η j ≤ δ ^ c := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' hδc_nonneg hδc_le_one zero_le_one (hη j).le
      exact mul_le_mul_of_nonneg_right hδc_rpow (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (hwm.trans hrpow_split) (hw j)
    linarith
  have hfactor :
      δ ^ c * (p * C) + ∑ j : Fin J, δ ^ c * (w j * C ^ (η j - 1) * C) =
        δ ^ c * ((p + ∑ j : Fin J, w j * C ^ (η j - 1)) * C) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  calc
    R (n + 1) ≤ p * R n + ∑ j : Fin J, w j * windowMax (fun q ↦ R q ^ η j) (n + 1 - M') n := hstep
    _ ≤ δ ^ c * (p * C) + ∑ j : Fin J, δ ^ c * (w j * C ^ (η j - 1) * C) := add_le_add hRn hsum
    _ = δ ^ c * ((p + ∑ j : Fin J, w j * C ^ (η j - 1)) * C) := hfactor
    _ ≤ δ ^ c * (δ * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcond hC) hδc_nonneg
    _ = δ ^ (c + 1) * C := by rw [pow_succ]; ring
    _ = δ ^ natCeilDiv (n + 1) M' * C := by rw [hc_succ]

private lemma tendsto_ratio_of_eventually_window_eq
    {J M' : ℕ} {p δ C : ℝ} {w η : Fin J → ℝ} {Rbar : ℕ → ℝ}
    (hM' : 0 < M') (hp : 0 < p) (hp1 : p < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hC : 0 ≤ C)
    (hw : ∀ j : Fin J, 0 ≤ w j) (hη : ∀ j : Fin J, 1 < η j)
    (hpos : ∀ n, 0 < Rbar n)
    (hstep_lo : ∀ n, p * Rbar n ≤ Rbar (n + 1))
    (hbound : ∀ n, Rbar n ≤ δ ^ natCeilDiv n M' * C)
    (heq : ∀ n, 1 ≤ n →
      Rbar (n + 1) =
        p * Rbar n + ∑ j : Fin J, w j * windowMax (fun q ↦ Rbar q ^ η j) (n + 1 - M') n) :
    Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  have hpow_step : ∀ q d, p ^ d * Rbar q ≤ Rbar (q + d) := fun q d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        p ^ (d + 1) * Rbar q = p * (p ^ d * Rbar q) := by rw [pow_succ']; ring
        _ ≤ p * Rbar (q + d) := mul_le_mul_of_nonneg_left ih hp.le
        _ ≤ Rbar (q + d + 1) := hstep_lo (q + d)
  have hratio_window : ∀ n q, n + 1 - M' ≤ q → q ≤ n → Rbar q / Rbar n ≤ (p ^ M')⁻¹ := by
    intro n q hq_lo hq_hi
    rw [div_le_iff₀ (hpos n), inv_mul_eq_div, le_div_iff₀ (pow_pos hp M'), mul_comm]
    calc
      p ^ M' * Rbar q ≤ p ^ (n - q) * Rbar q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hp1.le (by omega)) (hpos q).le
      _ ≤ Rbar (q + (n - q)) := hpow_step q (n - q)
      _ = Rbar n := by congr 1; omega
  let U : ℕ → ℝ := fun n ↦
    p + ∑ j : Fin J,
      w j * (p ^ M')⁻¹ * C ^ (η j - 1) * (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M'
  have hU_tendsto : Filter.Tendsto U Filter.atTop (nhds p) := by
    suffices hsum_zero :
        Filter.Tendsto
          (fun n ↦ ∑ j : Fin J,
            w j * (p ^ M')⁻¹ * C ^ (η j - 1) * (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M')
          Filter.atTop (nhds 0) by
      simpa [U] using tendsto_const_nhds.add hsum_zero
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin J)))]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hr0 : 0 ≤ δ ^ (η j - 1) := Real.rpow_nonneg hδ0 _
    have hr1 : δ ^ (η j - 1) < 1 := Real.rpow_lt_one hδ0 hδ1 (by linarith [hη j])
    have hgeom :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_natCeilDiv_window_atTop hM')
    simpa using hgeom.const_mul (w j * (p ^ M')⁻¹ * C ^ (η j - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tendsto ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ (le_div_iff₀ (hpos n)).mpr (hstep_lo n)⟩
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos := hpos n
    have hsum_div :
        (∑ j : Fin J, w j * windowMax (fun q ↦ Rbar q ^ η j) (n + 1 - M') n) / Rbar n =
          ∑ j : Fin J, w j * windowMax (fun q ↦ Rbar q ^ η j) (n + 1 - M') n / Rbar n := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [heq n hn, add_div, mul_div_cancel_right₀ p hn_pos.ne', hsum_div]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    have hwm_div :
        windowMax (fun q ↦ Rbar q ^ η j) (n + 1 - M') n / Rbar n ≤
          (p ^ M')⁻¹ * C ^ (η j - 1) * (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M' := by
      rw [div_le_iff₀ hn_pos, windowMax_le_iff]
      intro q hq_lo hq_hi
      have hq_pos := hpos q
      have hq_le_n : Rbar q ≤ (p ^ M')⁻¹ * Rbar n :=
        (div_le_iff₀ hn_pos).mp (hratio_window n q hq_lo hq_hi)
      have hRbar_q_decay : Rbar q ≤ δ ^ natCeilDiv (n + 1 - M') M' * C :=
        (hbound q).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hδ0 hδ1.le (natCeilDiv_mono hq_lo)) hC)
      have hrpow_decay :
          Rbar q ^ (η j - 1) ≤
            C ^ (η j - 1) * (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M' := by
        calc
          Rbar q ^ (η j - 1) ≤ (δ ^ natCeilDiv (n + 1 - M') M' * C) ^ (η j - 1) :=
            Real.rpow_le_rpow hq_pos.le hRbar_q_decay (by linarith [hη j])
          _ = (δ ^ natCeilDiv (n + 1 - M') M') ^ (η j - 1) * C ^ (η j - 1) :=
            Real.mul_rpow (pow_nonneg hδ0 _) hC
          _ = C ^ (η j - 1) * (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M' := by
            rw [rpow_pow_comm hδ0, mul_comm]
      rw [rpow_eq_rpow_sub_one_mul hq_pos.le (hη j), mul_comm (Rbar q ^ (η j - 1))]
      calc
        Rbar q * Rbar q ^ (η j - 1) ≤
            ((p ^ M')⁻¹ * Rbar n) *
              (C ^ (η j - 1) * (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M') :=
          mul_le_mul hq_le_n hrpow_decay (Real.rpow_nonneg hq_pos.le _) (by positivity)
        _ = (p ^ M')⁻¹ * C ^ (η j - 1) *
              (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M' * Rbar n := by ring
    calc
      w j * windowMax (fun q ↦ Rbar q ^ η j) (n + 1 - M') n / Rbar n =
          w j * (windowMax (fun q ↦ Rbar q ^ η j) (n + 1 - M') n / Rbar n) :=
        mul_div_assoc _ _ _
      _ ≤ w j * ((p ^ M')⁻¹ * C ^ (η j - 1) *
            (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M') :=
        mul_le_mul_of_nonneg_left hwm_div (hw j)
      _ = w j * (p ^ M')⁻¹ * C ^ (η j - 1) *
            (δ ^ (η j - 1)) ^ natCeilDiv (n + 1 - M') M' := by ring

private lemma exists_zero_init_pos_tail_geom {p : ℝ} {R : ℕ → ℝ}
    (hp : 0 < p) (hR_zero : ∀ n, R n = 0) :
    ∃ Rbar : ℕ → ℝ,
      Rbar 0 = R 0 ∧
        (∀ n, R n ≤ Rbar n) ∧
          (∀ n ≥ 1, 0 < Rbar n) ∧
            Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  let Rbar : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => p ^ m
  refine ⟨Rbar, (hR_zero 0).symm, ?_, ?_, ?_⟩
  · rintro (_ | m)
    · simp [Rbar, hR_zero 0]
    · simp [Rbar, hR_zero (m + 1), pow_nonneg hp.le m]
  · rintro (_ | m) hm
    · omega
    · exact pow_pos hp m
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpm : p ^ m ≠ 0 := (pow_pos hp m).ne'
    change p = p ^ (m + 1) / p ^ m
    rw [pow_succ, mul_div_cancel_left₀ _ hpm]

private lemma tendsto_quad_half_ratio {a : ℝ} (ha : a ≠ 0) :
    Filter.Tendsto
      (fun n ↦
        (match n + 1 with | 0 => 0 | m + 1 => a * (1 / 2 : ℝ) ^ (m * m)) /
          (match n with | 0 => 0 | m + 1 => a * (1 / 2 : ℝ) ^ (m * m)))
      Filter.atTop (nhds 0) := by
  have hratio : ∀ m : ℕ,
      a * (1 / 2 : ℝ) ^ ((m + 1) * (m + 1)) / (a * (1 / 2 : ℝ) ^ (m * m)) =
        (1 / 2 : ℝ) ^ (2 * m + 1) := fun m ↦ by
    have hpow_ne : (1 / 2 : ℝ) ^ (m * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hexp : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
    rw [mul_div_mul_left _ _ ha, hexp, pow_add, mul_div_cancel_left₀ _ hpow_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change 0 ≤ a * (1 / 2 : ℝ) ^ ((m + 1) * (m + 1)) / (a * (1 / 2 : ℝ) ^ (m * m))
    rw [hratio m]
    positivity
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change
      a * (1 / 2 : ℝ) ^ ((m + 1) * (m + 1)) / (a * (1 / 2 : ℝ) ^ (m * m)) ≤
        (1 / 2 : ℝ) ^ (m + 1)
    rw [hratio m]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-! ### Direct delayed superlinear recurrence -/

private noncomputable def ciagTightAuxSeq (p : ℝ) {J : ℕ} (q η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) :
    ℕ → ℝ
  | 0 => r₀
  | n + 1 =>
    p * ciagTightAuxSeq p q η M r₀ n +
      ∑ j : Fin J,
        q j *
          windowMax
            (fun k' ↦ if k' ≤ n then ciagTightAuxSeq p q η M r₀ k' ^ η j else 0)
            (min (n + 1 - M) n) n

private lemma ciagTightAuxSeq_zero (p : ℝ) {J : ℕ} (q η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) :
    ciagTightAuxSeq p q η M r₀ 0 = r₀ := by
  rw [ciagTightAuxSeq]

private lemma ciagTightAuxSeq_succ (p : ℝ) {J M : ℕ} (hM : 0 < M) (q η : Fin J → ℝ)
    (r₀ : ℝ) (n : ℕ) :
    ciagTightAuxSeq p q η M r₀ (n + 1) =
      p * ciagTightAuxSeq p q η M r₀ n +
        ∑ j : Fin J,
          q j * windowMax (fun k' ↦ ciagTightAuxSeq p q η M r₀ k' ^ η j) (n + 1 - M) n := by
  rw [ciagTightAuxSeq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact windowMax_congr _ _ (Nat.min_eq_left (by omega)) rfl fun k' _ hk' ↦ by simp [hk']

/-- Global block-geometric decay for a nonnegative sequence satisfying a delayed superlinear
recurrence inequality under an initial-value smallness condition. -/
theorem ciag_nonlinear_recurrence_bound
    {J M : ℕ} {p δ : ℝ} {q η : Fin J → ℝ} {R : ℕ → ℝ}
    (hM : 0 < M) (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ1 : δ < 1)
    (hq : ∀ j : Fin J, 0 ≤ q j) (hη : ∀ j : Fin J, 1 < η j)
    (hR0 : ∀ n, 0 ≤ R n)
    (hrec : ∀ n,
      R (n + 1) ≤
        p * R n + ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) (n + 1 - M) n)
    (hcond : p + ∑ j : Fin J, q j * R 0 ^ (η j - 1) ≤ δ) (n : ℕ) :
    R n ≤ δ ^ natCeilDiv n M * R 0 := by
  have hδ0 : 0 ≤ δ := hp0.trans hpδ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · exact window_step_decay_bound hM hp0 hδ0 hδ1.le (hR0 0) hq hη hcond
        (fun k' _ _ ↦ hR0 k')
        (fun k' _ hk' ↦ ih k' (Nat.lt_succ_of_le hk'))
        (hrec n)

private lemma exists_superlinear_majorant_of_p_zero
    {J M : ℕ} {δ : ℝ} {q η : Fin J → ℝ} {R : ℕ → ℝ}
    (hJ : 0 < J) (hM : 0 < M) (hδ1 : δ < 1)
    (hq : ∀ j : Fin J, 0 ≤ q j) (hη : ∀ j : Fin J, 1 < η j)
    (hR0 : ∀ n, 0 ≤ R n) (hR0_pos : 0 < R 0)
    (hrec0 : ∀ n, R (n + 1) ≤ ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) (n + 1 - M) n)
    (hcond0 : ∑ j : Fin J, q j * R 0 ^ (η j - 1) ≤ δ) :
    ∃ Rbar : ℕ → ℝ,
      Rbar 0 = R 0 ∧
        (∀ n, R n ≤ Rbar n) ∧
          (∀ n ≥ 1, 0 < Rbar n) ∧
            Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds 0) := by
  let η₀ : ℝ := (Finset.univ : Finset (Fin J)).inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ η
  have hη₀_gt1 : 1 < η₀ := (Finset.lt_inf'_iff _).2 fun j _ ↦ hη j
  have hη₀_pos : 0 < η₀ := zero_lt_one.trans hη₀_gt1
  have hη₀_le : ∀ j : Fin J, η₀ ≤ η j := fun j ↦ Finset.inf'_le η (Finset.mem_univ j)
  let α : ℝ := η₀ ^ (1 / (M : ℝ))
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hα_gt1 : 1 < α := Real.one_lt_rpow hη₀_gt1 (by positivity)
  have hαM : α ^ M = η₀ := by
    rw [← Real.rpow_natCast α M, ← Real.rpow_mul hη₀_pos.le, one_div_mul_cancel hMR_pos.ne',
      Real.rpow_one]
  let δ' : ℝ := max δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by norm_num) (le_max_right δ (1 / 2))
  have hδ'_lt1 : δ' < 1 := max_lt hδ1 (by norm_num)
  have hδ_le_δ' : δ ≤ δ' := le_max_left δ (1 / 2)
  let β : ℝ := δ' ^ (1 / η₀)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hδ'_pos _
  have hβ_lt1 : β < 1 := Real.rpow_lt_one hδ'_pos.le hδ'_lt1 (by positivity)
  let Rbar : ℕ → ℝ := fun n ↦ R 0 * β ^ (α ^ n - 1)
  have hRbar0 : Rbar 0 = R 0 := by simp [Rbar]
  have hRbar_pos : ∀ n, 0 < Rbar n := fun n ↦
    mul_pos hR0_pos (Real.rpow_pos_of_pos hβ_pos _)
  have hRbar_anti : ∀ {a b : ℕ}, a ≤ b → Rbar b ≤ Rbar a := by
    intro a b hab
    refine mul_le_mul_of_nonneg_left ?_ hR0_pos.le
    exact Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_lt1.le
      (sub_le_sub_right (pow_le_pow_right₀ hα_gt1.le hab) 1)
  have hR_le : ∀ n, R n ≤ Rbar n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · exact hRbar0.ge
      · set m₀ := n + 1 - M
        set u := α ^ m₀ - 1
        have hu_nonneg : 0 ≤ u := sub_nonneg.mpr (one_le_pow₀ hα_gt1.le)
        have hβu_pos : 0 < β ^ u := Real.rpow_pos_of_pos hβ_pos u
        have hβu_le1 : β ^ u ≤ 1 := Real.rpow_le_one hβ_pos.le hβ_lt1.le hu_nonneg
        have hβu_η₀ : (β ^ u) ^ η₀ = δ' ^ u := by
          rw [← Real.rpow_mul hβ_pos.le, ← Real.rpow_mul hδ'_pos.le]
          congr 1
          field_simp [hη₀_pos.ne']
        have hsum_le :
            ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) m₀ n ≤
              ∑ j : Fin J, q j * R 0 ^ (η j - 1) * (R 0 * δ' ^ u) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hwm : windowMax (fun k' ↦ R k' ^ η j) m₀ n ≤ (R 0 * β ^ u) ^ η j := by
            rw [windowMax_le_iff]
            intro k' hk'_lo hk'_hi
            have hk'_le : R k' ≤ R 0 * β ^ u :=
              (ih k' (Nat.lt_succ_of_le hk'_hi)).trans (hRbar_anti hk'_lo)
            exact Real.rpow_le_rpow (hR0 k') hk'_le (by linarith [hη j])
          have hrpow_le : (R 0 * β ^ u) ^ η j ≤ R 0 ^ (η j - 1) * (R 0 * δ' ^ u) := by
            rw [Real.mul_rpow hR0_pos.le hβu_pos.le, rpow_eq_rpow_sub_one_mul hR0_pos.le (hη j),
              mul_assoc]
            have hβ_le : (β ^ u) ^ η j ≤ δ' ^ u := by
              rw [← hβu_η₀]
              exact Real.rpow_le_rpow_of_exponent_ge hβu_pos hβu_le1 (hη₀_le j)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hβ_le hR0_pos.le) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left (hwm.trans hrpow_le) (hq j)
          linarith
        have hexp_cmp : (1 / η₀) * (α ^ (n + 1) - 1) ≤ α ^ m₀ := by
          rw [one_div_mul_eq_div, div_le_iff₀ hη₀_pos]
          by_cases hMn : M ≤ n + 1
          · have hsplit : α ^ (n + 1) = α ^ m₀ * η₀ := by
              have hm : n + 1 = m₀ + M := by omega
              rw [hm, pow_add, hαM]
            linarith
          · have hm0 : m₀ = 0 := by omega
            have hpow_le : α ^ (n + 1) ≤ η₀ := by
              rw [← hαM]
              exact pow_le_pow_right₀ hα_gt1.le (by omega)
            simp only [hm0, pow_zero, one_mul]
            linarith
        have hδ'_step : δ' * δ' ^ u ≤ β ^ (α ^ (n + 1) - 1) := by
          have h1u : δ' * δ' ^ u = δ' ^ (α ^ m₀) := by
            calc
              δ' * δ' ^ u = δ' ^ (1 : ℝ) * δ' ^ u := by rw [Real.rpow_one]
              _ = δ' ^ (1 + u) := (Real.rpow_add hδ'_pos 1 u).symm
              _ = δ' ^ (α ^ m₀) := by simp [u]
          have hβ_rw : β ^ (α ^ (n + 1) - 1) = δ' ^ ((1 / η₀) * (α ^ (n + 1) - 1)) := by
            rw [← Real.rpow_mul hδ'_pos.le]
          rw [h1u, hβ_rw]
          exact Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_lt1.le hexp_cmp
        calc
          R (n + 1) ≤ ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) m₀ n := hrec0 n
          _ ≤ ∑ j : Fin J, q j * R 0 ^ (η j - 1) * (R 0 * δ' ^ u) := hsum_le
          _ = (∑ j : Fin J, q j * R 0 ^ (η j - 1)) * (R 0 * δ' ^ u) := by rw [← Finset.sum_mul]
          _ ≤ δ' * (R 0 * δ' ^ u) :=
            mul_le_mul_of_nonneg_right (hcond0.trans hδ_le_δ') (by positivity)
          _ = R 0 * (δ' * δ' ^ u) := by ring
          _ ≤ R 0 * β ^ (α ^ (n + 1) - 1) := mul_le_mul_of_nonneg_left hδ'_step hR0_pos.le
  refine ⟨Rbar, hRbar0, hR_le, fun n _ ↦ hRbar_pos n, ?_⟩
  let c : ℝ := α - 1
  have hc_pos : 0 < c := sub_pos.mpr hα_gt1
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * c ≤ α ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hα_eq : α = 1 + c := by simp [c]
      have hmul : (1 + (n : ℝ) * c) * (1 + c) ≤ α ^ (n + 1) := by
        rw [pow_succ, ← hα_eq]
        exact mul_le_mul_of_nonneg_right ih (by positivity)
      have hnonneg : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
      push_cast
      nlinarith
  let γ : ℝ := β ^ (c ^ 2)
  have hγ_nonneg : 0 ≤ γ := Real.rpow_nonneg hβ_pos.le _
  have hγ_lt1 : γ < 1 := Real.rpow_lt_one hβ_pos.le hβ_lt1 (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_nonneg hγ_lt1) ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg (hRbar_pos (n + 1)).le (hRbar_pos n).le
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hratio : Rbar (n + 1) / Rbar n = β ^ (α ^ n * c) := by
      dsimp only [Rbar]
      rw [mul_div_mul_left _ _ hR0_pos.ne', ← Real.rpow_sub hβ_pos]
      congr 1
      rw [pow_succ]
      ring
    have hexp_ge : (n : ℝ) * c ^ 2 ≤ α ^ n * c := by
      have h1 := mul_le_mul_of_nonneg_right (hbern n) hc_pos.le
      nlinarith
    have hγ_pow : β ^ ((n : ℝ) * c ^ 2) = γ ^ n := by
      dsimp only [γ]
      rw [mul_comm, Real.rpow_mul hβ_pos.le, Real.rpow_natCast]
    rw [hratio, ← hγ_pow]
    exact Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_lt1.le hexp_ge

/-- Existence of a strictly positive majorant sequence with `Rbar 0 = R 0` whose consecutive ratios
converge to `p`, for any nonnegative sequence satisfying a delayed superlinear recurrence
inequality under an initial-value smallness condition. -/
theorem ciag_nonlinear_recurrence_asymptotic
    {J M : ℕ} {p δ : ℝ} {q η : Fin J → ℝ} {R : ℕ → ℝ}
    (hM : 0 < M) (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ1 : δ < 1)
    (hq : ∀ j : Fin J, 0 ≤ q j) (hη : ∀ j : Fin J, 1 < η j)
    (hR0 : ∀ n, 0 ≤ R n)
    (hrec : ∀ n,
      R (n + 1) ≤
        p * R n + ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) (n + 1 - M) n)
    (hcond : p + ∑ j : Fin J, q j * R 0 ^ (η j - 1) ≤ δ) :
    ∃ Rbar : ℕ → ℝ,
      Rbar 0 = R 0 ∧
        (∀ n, R n ≤ Rbar n) ∧
          (∀ n ≥ 1, 0 < Rbar n) ∧
            Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  have hbound := ciag_nonlinear_recurrence_bound hM hp0 hpδ hδ1 hq hη hR0 hrec hcond
  have hδ0 : 0 ≤ δ := hp0.trans hpδ
  rcases (hR0 0).eq_or_lt with hR0_zero | hR0_pos
  · have hR_zero : ∀ n, R n = 0 := fun n ↦ by
      have hb := hbound n
      rw [← hR0_zero, mul_zero] at hb
      exact le_antisymm hb (hR0 n)
    rcases hp0.eq_or_lt with rfl | hp_pos
    · let Rbar : ℕ → ℝ := fun n ↦
        match n with
        | 0 => 0
        | m + 1 => (1 / 2 : ℝ) ^ (m * m)
      refine ⟨Rbar, hR0_zero, ?_, ?_, ?_⟩
      · rintro (_ | m)
        · simp [Rbar, hR_zero 0]
        · simp [Rbar, hR_zero (m + 1)]
      · rintro (_ | m) hm
        · omega
        · exact pow_pos (by norm_num) (m * m)
      · have ht := tendsto_quad_half_ratio one_ne_zero
        simpa [Rbar, one_mul] using ht
    · exact exists_zero_init_pos_tail_geom hp_pos hR_zero
  · rcases hp0.eq_or_lt with rfl | hp_pos
    · rcases Nat.eq_zero_or_pos J with rfl | hJ_pos
      · have hR_succ_zero : ∀ n, R (n + 1) = 0 := fun n ↦ by
          have hr := hrec n
          simp only [zero_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hr
          exact le_antisymm hr (hR0 (n + 1))
        let Rbar : ℕ → ℝ := fun n ↦
          match n with
          | 0 => R 0
          | m + 1 => R 0 * (1 / 2 : ℝ) ^ (m * m)
        refine ⟨Rbar, rfl, ?_, ?_, ?_⟩
        · rintro (_ | m)
          · exact le_rfl
          · rw [hR_succ_zero m]
            exact mul_nonneg hR0_pos.le (pow_nonneg (by norm_num) _)
        · rintro (_ | m) hm
          · omega
          · exact mul_pos hR0_pos (pow_pos (by norm_num) _)
        · have ht := tendsto_quad_half_ratio hR0_pos.ne'
          refine ht.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
          rfl
      · refine exists_superlinear_majorant_of_p_zero hJ_pos hM hδ1 hq hη hR0 hR0_pos
          (fun n ↦ by simpa using hrec n) (by simpa using hcond)
    · let Rbar := ciagTightAuxSeq p q η M (R 0)
      have hRbar0 : Rbar 0 = R 0 := ciagTightAuxSeq_zero p q η M (R 0)
      have hstep_and_pos : ∀ n, 0 < Rbar n ∧ (∀ m < n, p * Rbar m ≤ Rbar (m + 1)) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          rcases n with _ | n
          · exact ⟨hRbar0.symm ▸ hR0_pos, fun _ hm ↦ by omega⟩
          · have hprev := (ih n (Nat.lt_succ_self n)).1
            have hsum_nonneg :
                0 ≤ ∑ j : Fin J, q j * windowMax (fun k' ↦ Rbar k' ^ η j) (n + 1 - M) n := by
              refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) ?_
              exact windowMax_nonneg _ (Real.rpow_nonneg hprev.le _)
            have hlo : p * Rbar n ≤ Rbar (n + 1) := by
              dsimp only [Rbar]
              rw [ciagTightAuxSeq_succ p hM q η (R 0) n]
              linarith
            refine ⟨lt_of_lt_of_le (mul_pos hp_pos hprev) hlo, fun m hm ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
            · exact (ih n (Nat.lt_succ_self n)).2 m hlt
            · exact hlo
      have hRbar_pos : ∀ n, 0 < Rbar n := fun n ↦ (hstep_and_pos n).1
      have hRbar_step_lo : ∀ n, p * Rbar n ≤ Rbar (n + 1) := fun n ↦
        (hstep_and_pos (n + 1)).2 n (Nat.lt_succ_self n)
      have hR_le_Rbar : ∀ n, R n ≤ Rbar n := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          rcases n with _ | n
          · exact hRbar0.ge
          · calc
              R (n + 1) ≤
                  p * R n + ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) (n + 1 - M) n :=
                hrec n
              _ ≤ p * Rbar n +
                    ∑ j : Fin J, q j * windowMax (fun k' ↦ Rbar k' ^ η j) (n + 1 - M) n := by
                refine add_le_add (mul_le_mul_of_nonneg_left (ih n (Nat.lt_succ_self n)) hp0) ?_
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hq j)
                refine windowMax_mono _ fun k' _ hk' ↦ ?_
                exact Real.rpow_le_rpow (hR0 k') (ih k' (Nat.lt_succ_of_le hk'))
                  (by linarith [hη j])
              _ = Rbar (n + 1) := (ciagTightAuxSeq_succ p hM q η (R 0) n).symm
      have hRbar_bound : ∀ n, Rbar n ≤ δ ^ natCeilDiv n M * R 0 := by
        intro n
        have hbnd :=
          ciag_nonlinear_recurrence_bound hM hp0 hpδ hδ1 hq hη (fun m ↦ (hRbar_pos m).le)
            (fun m ↦ (ciagTightAuxSeq_succ p hM q η (R 0) m).le) (by rw [hRbar0]; exact hcond) n
        rwa [hRbar0] at hbnd
      refine ⟨Rbar, hRbar0, hR_le_Rbar, fun n _ ↦ hRbar_pos n, ?_⟩
      exact tendsto_ratio_of_eventually_window_eq hM hp_pos (hpδ.trans_lt hδ1) hδ0 hδ1 hR0_pos.le
        hq hη hRbar_pos hRbar_step_lo hRbar_bound
        (fun n _ ↦ ciagTightAuxSeq_succ p hM q η (R 0) n)

/-- Combined two-phase linear convergence theorem for delayed superlinear recurrence inequalities:
global block-geometric decay at rate `δ` per `M` steps together with asymptotic linear rate `p`
along a strictly positive majorant sequence. -/
theorem ciag_nonlinear_recurrence
    {J M : ℕ} {p δ : ℝ} {q η : Fin J → ℝ} {R : ℕ → ℝ}
    (hM : 0 < M) (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ1 : δ < 1)
    (hq : ∀ j : Fin J, 0 ≤ q j) (hη : ∀ j : Fin J, 1 < η j)
    (hR0 : ∀ n, 0 ≤ R n)
    (hrec : ∀ n,
      R (n + 1) ≤
        p * R n + ∑ j : Fin J, q j * windowMax (fun k' ↦ R k' ^ η j) (n + 1 - M) n)
    (hcond : p + ∑ j : Fin J, q j * R 0 ^ (η j - 1) ≤ δ) :
    (∀ n, R n ≤ δ ^ natCeilDiv n M * R 0) ∧
      ∃ Rbar : ℕ → ℝ,
        Rbar 0 = R 0 ∧
          (∀ n, R n ≤ Rbar n) ∧
            (∀ n ≥ 1, 0 < Rbar n) ∧
              Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) :=
  ⟨ciag_nonlinear_recurrence_bound hM hp0 hpδ hδ1 hq hη hR0 hrec hcond,
    ciag_nonlinear_recurrence_asymptotic hM hp0 hpδ hδ1 hq hη hR0 hrec hcond⟩

/-! ### Convolved delayed superlinear recurrence auxiliary system -/

/-- Explicit tight auxiliary sequence associated with a convolved delayed superlinear recurrence
with initial amplification factor `b`, contraction factor `p`, weights `s`, exponents `η`, delay
parameter `M`, and initial value `r₀`. -/
noncomputable def aciagAuxSeq (p b : ℝ) {J : ℕ} (s η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | 1 => p * (b * r₀) + ∑ j : Fin J, s j * r₀ ^ η j
  | k + 2 =>
    p * aciagAuxSeq p b s η M r₀ (k + 1) +
      ∑ j : Fin J,
        s j *
          windowMax
            (fun q ↦ if q ≤ k + 1 then aciagAuxSeq p b s η M r₀ q ^ η j else 0)
            (k + 1 - M) (k + 1)

@[simp, grind =]
theorem aciagAuxSeq_zero (p b : ℝ) {J : ℕ} (s η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) :
    aciagAuxSeq p b s η M r₀ 0 = r₀ := by
  rw [aciagAuxSeq]

@[simp, grind =]
theorem aciagAuxSeq_one (p b : ℝ) {J : ℕ} (s η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) :
    aciagAuxSeq p b s η M r₀ 1 = p * (b * r₀) + ∑ j : Fin J, s j * r₀ ^ η j := by
  rw [aciagAuxSeq]

@[simp, grind =]
theorem aciagAuxSeq_add_two (p b : ℝ) {J : ℕ} (s η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) (k : ℕ) :
    aciagAuxSeq p b s η M r₀ (k + 2) =
      p * aciagAuxSeq p b s η M r₀ (k + 1) +
        ∑ j : Fin J,
          s j * windowMax (fun q ↦ aciagAuxSeq p b s η M r₀ q ^ η j) (k + 1 - M) (k + 1) := by
  rw [aciagAuxSeq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact windowMax_congr _ _ rfl rfl fun q _ hq ↦ by simp [hq]

theorem aciagAuxSeq_def (p b : ℝ) {J : ℕ} (s η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) (n : ℕ) :
    aciagAuxSeq p b s η M r₀ n =
      match n with
      | 0 => r₀
      | 1 => p * (b * r₀) + ∑ j : Fin J, s j * r₀ ^ η j
      | k + 2 =>
        p * aciagAuxSeq p b s η M r₀ (k + 1) +
          ∑ j : Fin J,
            s j * windowMax (fun q ↦ aciagAuxSeq p b s η M r₀ q ^ η j) (k + 1 - M) (k + 1) := by
  rcases n with _ | _ | k <;> simp

/-- Convolution representation of `aciagAuxSeq` expressing iterate `k + 1` as a geometric sum of
past delayed window maxima. -/
theorem aciagAuxSeq_succ_eq_sum (p b : ℝ) {J : ℕ} (s η : Fin J → ℝ) (M : ℕ) (r₀ : ℝ) (k : ℕ) :
    aciagAuxSeq p b s η M r₀ (k + 1) =
      p ^ (k + 1) * (b * r₀) +
        ∑ ℓ ∈ Finset.Icc 0 k,
          p ^ (k - ℓ) *
            ∑ j : Fin J,
              s j * windowMax (fun q ↦ aciagAuxSeq p b s η M r₀ q ^ η j) (ℓ - M) ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [aciagAuxSeq_add_two, ih, Finset.sum_Icc_succ_top (Nat.zero_le (k + 1))]
    have hpow_mul :
        p * ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ∑ j : Fin J,
                s j * windowMax (fun q ↦ aciagAuxSeq p b s η M r₀ q ^ η j) (ℓ - M) ℓ =
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k + 1 - ℓ) *
              ∑ j : Fin J,
                s j * windowMax (fun q ↦ aciagAuxSeq p b s η M r₀ q ^ η j) (ℓ - M) ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ_le : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
      have hsub : k + 1 - ℓ = k - ℓ + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [mul_add, hpow_mul, Nat.sub_self, pow_zero, one_mul]
    ring

private lemma aciagAuxSeq_nonneg {p b r₀ : ℝ} {J : ℕ} {s η : Fin J → ℝ} {M : ℕ}
    (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hs : ∀ j : Fin J, 0 ≤ s j) (hr₀ : 0 ≤ r₀) :
    ∀ n, 0 ≤ aciagAuxSeq p b s η M r₀ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simpa using hr₀
    · rw [aciagAuxSeq_one]
      refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (hs j) (Real.rpow_nonneg hr₀ _)
    · rw [aciagAuxSeq_add_two]
      have hk1 := ih (k + 1) (Nat.lt_succ_self (k + 1))
      refine add_nonneg (mul_nonneg hp0 hk1) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) ?_)
      exact windowMax_nonneg _ (Real.rpow_nonneg hk1 _)

private lemma aciagAuxSeq_block_decay {p b r₀ : ℝ} {J : ℕ} {s η : Fin J → ℝ} {M : ℕ}
    (hp0 : 0 ≤ p) (hb : 1 ≤ b) (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hr₀ : 0 ≤ r₀) (hδ : p + ∑ j : Fin J, s j * (b * r₀) ^ (η j - 1) < 1) (n : ℕ) :
    let δ := p + ∑ j : Fin J, s j * (b * r₀) ^ (η j - 1)
    aciagAuxSeq p b s η M r₀ n ≤ δ ^ natCeilDiv n (M + 1) * (b * r₀) := by
  intro δ
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hC : 0 ≤ b * r₀ := mul_nonneg hb0 hr₀
  have hδ0 : 0 ≤ δ :=
    add_nonneg hp0 (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (Real.rpow_nonneg hC _))
  have hnonneg := aciagAuxSeq_nonneg (M := M) (η := η) hp0 hb0 hs hr₀
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [aciagAuxSeq_zero, natCeilDiv_zero, pow_zero, one_mul]
      nlinarith
    · have hceil1 : natCeilDiv 1 (M + 1) = 1 :=
        le_antisymm ((natCeilDiv_le_iff (Nat.succ_pos M)).2 (by omega))
          (natCeilDiv_succ_pos (Nat.succ_pos M))
      rw [aciagAuxSeq_one, hceil1, pow_one]
      have hsum : ∑ j : Fin J, s j * r₀ ^ η j ≤
          ∑ j : Fin J, s j * ((b * r₀) ^ (η j - 1) * (b * r₀)) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hs j)
        rw [← rpow_eq_rpow_sub_one_mul hC (hη j)]
        exact Real.rpow_le_rpow hr₀ (by nlinarith) (by linarith [hη j])
      calc
        p * (b * r₀) + ∑ j : Fin J, s j * r₀ ^ η j ≤
            p * (b * r₀) + ∑ j : Fin J, s j * ((b * r₀) ^ (η j - 1) * (b * r₀)) :=
          add_le_add le_rfl hsum
        _ = δ * (b * r₀) := by
          dsimp only [δ]
          rw [add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hstep :
          aciagAuxSeq p b s η M r₀ (k + 1 + 1) ≤
            p * aciagAuxSeq p b s η M r₀ (k + 1) +
              ∑ j : Fin J,
                s j *
                  windowMax (fun q ↦ aciagAuxSeq p b s η M r₀ q ^ η j)
                    (k + 1 + 1 - (M + 1)) (k + 1) := by
        have hsub : k + 1 + 1 - (M + 1) = k + 1 - M := by omega
        exact (aciagAuxSeq_add_two p b s η M r₀ k).trans_le (by simp [hsub])
      exact window_step_decay_bound (Nat.succ_pos M) hp0 hδ0 hδ.le hC hs hη le_rfl
        (fun q _ _ ↦ hnonneg q)
        (fun q _ hq ↦ ih q (Nat.lt_succ_of_le hq))
        hstep

/-- Dominance and block-geometric decay of `aciagAuxSeq` for any nonnegative sequence `R`
satisfying a convolved delayed superlinear recurrence inequality with global monotone damping term
`(windowMax (fun q ↦ f (R q)) 0 k - fBar) * D ℓ`, valid for all `0 ≤ p`, `0 ≤ R 0`, and `M : ℕ`. -/
theorem aciagAuxSeq_ge_and_le_zero_lo
    {J M : ℕ} {p b fBar : ℝ} {s η : Fin J → ℝ} {f : ℝ → ℝ} {R D : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hb : 1 ≤ b)
    (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hf : Monotone f) (hR0 : ∀ n, 0 ≤ R n) (hD0 : ∀ ℓ, 0 ≤ D ℓ)
    (hrec : ∀ k,
      R (k + 1) ≤
        p ^ (k + 1) * (b * R 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                (windowMax (fun q ↦ f (R q)) 0 k - fBar) * D ℓ))
    (hfBar : f (b * R 0) ≤ fBar)
    (hδ : p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) < 1) :
    let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
    aciagAuxSeq p b s η M (R 0) 0 = R 0 ∧
      (∀ n, R n ≤ aciagAuxSeq p b s η M (R 0) n) ∧
        (∀ k,
          aciagAuxSeq p b s η M (R 0) (k + 1) ≤
            δ ^ natCeilDiv (k + 1) (M + 1) * (b * R 0)) ∧
          (∀ n, R n ≤ δ ^ natCeilDiv n (M + 1) * (b * R 0)) := by
  intro δ
  let Rbar := aciagAuxSeq p b s η M (R 0)
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hC : 0 ≤ b * R 0 := mul_nonneg hb0 (hR0 0)
  have hδ0 : 0 ≤ δ :=
    add_nonneg hp0 (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (Real.rpow_nonneg hC _))
  have hRbar_decay : ∀ n, Rbar n ≤ δ ^ natCeilDiv n (M + 1) * (b * R 0) :=
    aciagAuxSeq_block_decay hp0 hb hs hη (hR0 0) hδ
  have hRbar_top : ∀ n, Rbar n ≤ b * R 0 := fun n ↦
    (hRbar_decay n).trans (by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hδ0 hδ.le) hC)
  have hdom : ∀ n, R n ≤ Rbar n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | k
      · simp [Rbar]
      · refine (hrec k).trans ?_
        dsimp only [Rbar]
        rw [aciagAuxSeq_succ_eq_sum]
        refine add_le_add le_rfl (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
        have hℓ_le : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
        have h1 :
            ∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ ≤
              ∑ j : Fin J, s j * windowMax (fun q ↦ Rbar q ^ η j) (ℓ - M) ℓ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hs j)
          refine windowMax_mono _ fun q _ hq_hi ↦ ?_
          exact Real.rpow_le_rpow (hR0 q) (ih q (Nat.lt_succ_of_le (hq_hi.trans hℓ_le)))
            (by linarith [hη j])
        have h2 : (windowMax (fun q ↦ f (R q)) 0 k - fBar) * D ℓ ≤ 0 := by
          refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (hD0 ℓ)
          rw [windowMax_le_iff]
          intro q _ hq_hi
          have hRq_le : R q ≤ b * R 0 :=
            (ih q (Nat.lt_succ_of_le hq_hi)).trans (hRbar_top q)
          exact (hf hRq_le).trans hfBar
        linarith
  exact ⟨aciagAuxSeq_zero p b s η M (R 0), hdom, fun k ↦ hRbar_decay (k + 1),
    fun n ↦ (hdom n).trans (hRbar_decay n)⟩

/-- Dominance and block-geometric decay of `aciagAuxSeq` for any nonnegative sequence `R`
satisfying a convolved delayed superlinear recurrence inequality with monotone damping term
`(windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ` (where `min ℓ k = ℓ` for every
`ℓ ∈ Finset.Icc 0 k` via `windowMax_min_left`), valid for all `0 ≤ p`, `0 ≤ R 0`, and `M : ℕ`. -/
theorem aciagAuxSeq_ge_and_le
    {J M : ℕ} {p b fBar : ℝ} {s η : Fin J → ℝ} {f : ℝ → ℝ} {R D : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hb : 1 ≤ b)
    (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hf : Monotone f) (hR0 : ∀ n, 0 ≤ R n) (hD0 : ∀ ℓ, 0 ≤ D ℓ)
    (hrec : ∀ k,
      R (k + 1) ≤
        p ^ (k + 1) * (b * R 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                (windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ))
    (hfBar : f (b * R 0) ≤ fBar)
    (hδ : p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) < 1) :
    let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
    aciagAuxSeq p b s η M (R 0) 0 = R 0 ∧
      (∀ n, R n ≤ aciagAuxSeq p b s η M (R 0) n) ∧
        (∀ k,
          aciagAuxSeq p b s η M (R 0) (k + 1) ≤
            δ ^ natCeilDiv (k + 1) (M + 1) * (b * R 0)) ∧
          (∀ n, R n ≤ δ ^ natCeilDiv n (M + 1) * (b * R 0)) := by
  refine aciagAuxSeq_ge_and_le_zero_lo hp0 hb hs hη hf hR0 hD0 (fun k ↦ (hrec k).trans ?_)
    hfBar hδ
  refine add_le_add le_rfl (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_
    (pow_nonneg hp0 _))
  have hwm : windowMax (fun q ↦ f (R q)) (min ℓ k) k ≤ windowMax (fun q ↦ f (R q)) 0 k := by
    rw [windowMax_le_iff]
    intro q _ hq_hi
    exact le_windowMax (R := fun q ↦ f (R q)) _ ⟨Nat.zero_le q, hq_hi⟩
  have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right hwm fBar) (hD0 ℓ)
  linarith

private lemma aciagAuxSeq_pos_and_tendsto
    {J M : ℕ} {p b r₀ : ℝ} {s η : Fin J → ℝ}
    (hp : 0 < p) (hb : 1 ≤ b) (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hr₀ : 0 < r₀) (hδ : p + ∑ j : Fin J, s j * (b * r₀) ^ (η j - 1) < 1) :
    (∀ n, 0 < aciagAuxSeq p b s η M r₀ n) ∧
      Filter.Tendsto
        (fun n ↦ aciagAuxSeq p b s η M r₀ (n + 1) / aciagAuxSeq p b s η M r₀ n)
        Filter.atTop (nhds p) := by
  let Rbar := aciagAuxSeq p b s η M r₀
  let δ := p + ∑ j : Fin J, s j * (b * r₀) ^ (η j - 1)
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hC : 0 ≤ b * r₀ := mul_nonneg hb0 hr₀.le
  have hsum_δ_nonneg : 0 ≤ ∑ j : Fin J, s j * (b * r₀) ^ (η j - 1) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (Real.rpow_nonneg hC _)
  have hpδ : p ≤ δ := le_add_of_nonneg_right hsum_δ_nonneg
  have hδ0 : 0 ≤ δ := hp.le.trans hpδ
  have hnonneg := aciagAuxSeq_nonneg (M := M) (η := η) hp.le hb0 hs hr₀.le
  have hstep_lo : ∀ n, p * Rbar n ≤ Rbar (n + 1) := by
    rintro (_ | k)
    · dsimp only [Rbar]
      rw [aciagAuxSeq_zero, aciagAuxSeq_one]
      have hpb : p * r₀ ≤ p * (b * r₀) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hp.le
      have hsum0 : 0 ≤ ∑ j : Fin J, s j * r₀ ^ η j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (Real.rpow_nonneg hr₀.le _)
      linarith
    · dsimp only [Rbar]
      rw [aciagAuxSeq_add_two]
      have hsum0 :
          0 ≤ ∑ j : Fin J, s j * windowMax (fun q ↦ Rbar q ^ η j) (k + 1 - M) (k + 1) := by
        refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) ?_
        exact windowMax_nonneg _ (Real.rpow_nonneg (hnonneg (k + 1)) _)
      linarith
  have hpos : ∀ n, 0 < Rbar n := by
    intro n
    induction n with
    | zero => simpa [Rbar] using hr₀
    | succ n ih => exact lt_of_lt_of_le (mul_pos hp ih) (hstep_lo n)
  have hdecay : ∀ n, Rbar n ≤ δ ^ natCeilDiv n (M + 1) * (b * r₀) :=
    aciagAuxSeq_block_decay hp.le hb hs hη hr₀.le hδ
  refine ⟨hpos, tendsto_ratio_of_eventually_window_eq (Nat.succ_pos M) hp (hpδ.trans_lt hδ)
    hδ0 hδ hC hs hη hpos hstep_lo hdecay fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : k + 1 + 1 - (M + 1) = k + 1 - M := by omega
  simp [hsub]

/-- Existence of a strictly positive majorant sequence satisfying global block-geometric decay with
window divisor `M + 1` and asymptotic linear convergence rate `p > 0` for a convolved delayed
superlinear recurrence inequality (with `min ℓ k = ℓ` on `Finset.Icc 0 k`). -/
theorem aciag_nonlinear_recurrence
    {J M : ℕ} {p b fBar : ℝ} {s η : Fin J → ℝ} {f : ℝ → ℝ} {R D : ℕ → ℝ}
    (hp : 0 < p) (hb : 1 ≤ b)
    (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hf : Monotone f) (hR0 : ∀ n, 0 ≤ R n) (hD0 : ∀ ℓ, 0 ≤ D ℓ)
    (hrec : ∀ k,
      R (k + 1) ≤
        p ^ (k + 1) * (b * R 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                (windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ))
    (hfBar : f (b * R 0) ≤ fBar)
    (hδ : p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) < 1) :
    let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
    ∃ Rbar : ℕ → ℝ,
      (∀ n, R n ≤ Rbar n) ∧
        (∀ k, Rbar (k + 1) ≤ δ ^ natCeilDiv (k + 1) (M + 1) * (b * Rbar 0)) ∧
          (∀ n, 0 < Rbar n) ∧
            Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  intro δ
  have hmain := aciagAuxSeq_ge_and_le hp.le hb hs hη hf hR0 hD0 hrec hfBar hδ
  rcases (hR0 0).eq_or_lt with hR0_zero | hR0_pos
  · have hR_zero : ∀ n, R n = 0 := fun n ↦ by
      have hbnd := hmain.2.2.2 n
      rw [← hR0_zero, mul_zero, mul_zero] at hbnd
      exact le_antisymm hbnd (hR0 n)
    have hδ_eq : δ = p := by
      dsimp only [δ]
      rw [← hR0_zero, mul_zero]
      have hsum0 : ∑ j : Fin J, s j * (0 : ℝ) ^ (η j - 1) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Real.zero_rpow (by linarith [hη j]), mul_zero]
      rw [hsum0, add_zero]
    have hp1 : p < 1 := hδ_eq ▸ hδ
    let Rbar : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 1
      | k + 1 => p ^ (k + 1) * b
    have hRbar_pos : ∀ n, 0 < Rbar n := by
      rintro (_ | k)
      · exact zero_lt_one
      · exact mul_pos (pow_pos hp (k + 1)) (zero_lt_one.trans_le hb)
    refine ⟨Rbar, fun n ↦ by rw [hR_zero n]; exact (hRbar_pos n).le, ?_, hRbar_pos, ?_⟩
    · intro k
      dsimp only [Rbar]
      rw [hδ_eq, mul_one]
      have hceil_le : natCeilDiv (k + 1) (M + 1) ≤ k + 1 :=
        (natCeilDiv_le_iff (Nat.succ_pos M)).2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hp.le hp1.le hceil_le) (zero_le_one.trans hb)
    · refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hden : p ^ (m + 1) * b ≠ 0 :=
        (mul_pos (pow_pos hp (m + 1)) (zero_lt_one.trans_le hb)).ne'
      change p = p ^ (m + 2) * b / (p ^ (m + 1) * b)
      have hnum : p ^ (m + 2) * b = (p ^ (m + 1) * b) * p := by rw [pow_succ]; ring
      rw [hnum, mul_div_cancel_left₀ _ hden]
  · obtain ⟨hpos, htendsto⟩ := aciagAuxSeq_pos_and_tendsto (M := M) hp hb hs hη hR0_pos hδ
    refine ⟨aciagAuxSeq p b s η M (R 0), hmain.2.1, ?_, hpos, htendsto⟩
    intro k
    simpa [δ] using hmain.2.2.1 k

/-- Exact-divisor form of the convolved delayed superlinear recurrence theorem (`0 < M`, `0 ≤ p`,
`0 < δ`): choosing a suitably scaled initial value `Rbar 0 ≥ R 0` yields block-geometric decay with
exact divisor `M`, `Rbar (k + 1) ≤ δ ^ natCeilDiv (k + 1) M * (b * Rbar 0)`, alongside dominance
`R n ≤ Rbar n`, positivity `0 < Rbar n`, and asymptotic rate `p`. (Strict positivity `0 < δ` is
necessary for a positive majorant since `δ = 0` forces `Rbar (k + 1) = 0` for all `k`.) -/
theorem aciag_nonlinear_recurrence_exact_divisor
    {J M : ℕ} {p b fBar : ℝ} {s η : Fin J → ℝ} {f : ℝ → ℝ} {R D : ℕ → ℝ}
    (hM : 0 < M) (hp : 0 ≤ p) (hb : 1 ≤ b)
    (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hf : Monotone f) (hR0 : ∀ n, 0 ≤ R n) (hD0 : ∀ ℓ, 0 ≤ D ℓ)
    (hrec : ∀ k,
      R (k + 1) ≤
        p ^ (k + 1) * (b * R 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                (windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ))
    (hfBar : f (b * R 0) ≤ fBar)
    (hδ_pos : 0 < p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1))
    (hδ : p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) < 1) :
    let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
    ∃ Rbar : ℕ → ℝ,
      (∀ n, R n ≤ Rbar n) ∧
        (∀ k, Rbar (k + 1) ≤ δ ^ natCeilDiv (k + 1) M * (b * Rbar 0)) ∧
          (∀ n, 0 < Rbar n) ∧
            Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  intro δ
  have hmain := aciagAuxSeq_ge_and_le hp hb hs hη hf hR0 hD0 hrec hfBar hδ
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hsum_nn : 0 ≤ ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (Real.rpow_nonneg (mul_nonneg hb0.le (hR0 0)) _)
  have hpδ : p ≤ δ := le_add_of_nonneg_right hsum_nn
  rcases (hR0 0).eq_or_lt with hR0_zero | hR0_pos
  · have hR_zero : ∀ n, R n = 0 := fun n ↦ by
      have hbnd := hmain.2.2.2 n
      rw [← hR0_zero, mul_zero, mul_zero] at hbnd
      exact le_antisymm hbnd (hR0 n)
    have hδ_eq : δ = p := by
      dsimp only [δ]
      rw [← hR0_zero, mul_zero]
      have hsum0 : ∑ j : Fin J, s j * (0 : ℝ) ^ (η j - 1) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Real.zero_rpow (by linarith [hη j]), mul_zero]
      rw [hsum0, add_zero]
    have hp_pos : 0 < p := hδ_eq ▸ hδ_pos
    have hp1 : p < 1 := hδ_eq ▸ hδ
    let Rbar : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 1
      | k + 1 => p ^ (k + 1) * b
    have hRbar_pos : ∀ n, 0 < Rbar n := by
      rintro (_ | k)
      · exact zero_lt_one
      · exact mul_pos (pow_pos hp_pos (k + 1)) hb0
    refine ⟨Rbar, fun n ↦ by rw [hR_zero n]; exact (hRbar_pos n).le, ?_, hRbar_pos, ?_⟩
    · intro k
      dsimp only [Rbar]
      rw [hδ_eq, mul_one]
      have hceil_le : natCeilDiv (k + 1) M ≤ k + 1 :=
        (natCeilDiv_le_iff hM).2 (Nat.le_mul_of_pos_right _ hM)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hp hp1.le hceil_le) hb0.le
    · refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hden : p ^ (m + 1) * b ≠ 0 := (mul_pos (pow_pos hp_pos (m + 1)) hb0).ne'
      change p = p ^ (m + 2) * b / (p ^ (m + 1) * b)
      have hnum : p ^ (m + 2) * b = (p ^ (m + 1) * b) * p := by rw [pow_succ]; ring
      rw [hnum, mul_div_cancel_left₀ _ hden]
  · by_cases hcase : M = 1 ∧ p = δ
    · rcases hcase with ⟨rfl, hpδ_eq⟩
      have hp_pos : 0 < p := hpδ_eq.symm ▸ hδ_pos
      obtain ⟨hpos, htendsto⟩ := aciagAuxSeq_pos_and_tendsto (M := 1) hp_pos hb hs hη hR0_pos hδ
      let Rbar := aciagAuxSeq p b s η 1 (R 0)
      have hsum0 : ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) = 0 := by linarith
      have hs0 : ∀ j : Fin J, s j = 0 := by
        intro j
        have hterm0 : s j * (b * R 0) ^ (η j - 1) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            mul_nonneg (hs i) (Real.rpow_nonneg (mul_pos hb0 hR0_pos).le _)).1
            hsum0 j (Finset.mem_univ j)
        exact (mul_eq_zero.1 hterm0).resolve_right
          (Real.rpow_pos_of_pos (mul_pos hb0 hR0_pos) _).ne'
      refine ⟨Rbar, hmain.2.1, ?_, hpos, htendsto⟩
      intro k
      dsimp only [Rbar]
      rw [aciagAuxSeq_succ_eq_sum, aciagAuxSeq_zero, natCeilDiv_one, ← hpδ_eq]
      have hzero :
          ∑ ℓ ∈ Finset.Icc 0 k,
              p ^ (k - ℓ) *
                ∑ j : Fin J,
                  s j * windowMax (fun q ↦ aciagAuxSeq p b s η 1 (R 0) q ^ η j) (ℓ - 1) ℓ = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        simp [hs0]
      rw [hzero, add_zero]
    · have hexists_asymp :
          ∃ Rbar : ℕ → ℝ,
            (∀ n, R n ≤ Rbar n) ∧ (∀ n, 0 < Rbar n) ∧
              Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
        rcases hp.eq_or_lt with rfl | hp_pos
        · have hJ : 0 < J := by
            by_contra hJ0
            have hJe : J = 0 := by omega
            subst hJe
            simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero,
              lt_self_iff_false] at hδ_pos
          have hrec0 : ∀ k, R (k + 1) ≤
              ∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (k + 1 - (M + 1)) k := by
            intro k
            have hk := hrec k
            rw [zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add] at hk
            have hsum_single :
                ∑ ℓ ∈ Finset.Icc 0 k,
                  (0 : ℝ) ^ (k - ℓ) *
                    ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                      (windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ) =
                (∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (k - M) k) +
                  (windowMax (fun q ↦ f (R q)) (min k k) k - fBar) * D k := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro ℓ hℓ hℓk
                have hle : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
                have hne : k - ℓ ≠ 0 := by omega
                rw [zero_pow hne, zero_mul]
              · intro hnot
                exact absurd (Finset.mem_Icc.2 ⟨Nat.zero_le k, le_rfl⟩) hnot
            rw [hsum_single] at hk
            have hRk_le : R k ≤ b * R 0 := by
              have hbnd := hmain.2.2.2 k
              have hpow : δ ^ natCeilDiv k (M + 1) ≤ 1 :=
                pow_le_one₀ hδ_pos.le hδ.le
              have hmul := mul_le_mul_of_nonneg_right hpow (mul_nonneg hb0.le hR0_pos.le)
              linarith
            have hdamp_np : (windowMax (fun q ↦ f (R q)) (min k k) k - fBar) * D k ≤ 0 := by
              have hwm : windowMax (fun q ↦ f (R q)) (min k k) k = f (R k) := by
                simp [windowMax_self]
              rw [hwm]
              exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((hf hRk_le).trans hfBar)) (hD0 k)
            have hsub : k + 1 - (M + 1) = k - M := by omega
            simpa only [hsub] using hk.trans (by linarith)
          have hcond0 : ∑ j : Fin J, s j * R 0 ^ (η j - 1) ≤ δ := by
            dsimp only [δ]
            rw [zero_add]
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hs j)
            exact Real.rpow_le_rpow hR0_pos.le (by nlinarith) (by linarith [hη j])
          obtain ⟨Rbar, hRb0, hR_le, hpos1, htendsto⟩ :=
            exists_superlinear_majorant_of_p_zero hJ (Nat.succ_pos M) hδ hs hη hR0 hR0_pos
              hrec0 hcond0
          refine ⟨Rbar, hR_le, fun n ↦ ?_, htendsto⟩
          cases n with
          | zero => rw [hRb0]; exact hR0_pos
          | succ m => exact hpos1 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        · obtain ⟨hpos, htendsto⟩ := aciagAuxSeq_pos_and_tendsto (M := M) hp_pos hb hs hη hR0_pos hδ
          exact ⟨aciagAuxSeq p b s η M (R 0), hmain.2.1, hpos, htendsto⟩
      obtain ⟨Rbar, hRbar_ge, hpos, htendsto⟩ := hexists_asymp
      have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
      let r : ℝ := δ ^ (1 / (M : ℝ))
      have hp_lt_r : p < r := by
        dsimp only [r]
        by_cases hM1 : M = 1
        · subst hM1
          have hne : p ≠ δ := fun h ↦ hcase ⟨rfl, h⟩
          simpa using lt_of_le_of_ne hpδ hne
        · have hM2 : (1 : ℝ) < (M : ℝ) := by
            have : 1 < M := by omega
            exact_mod_cast this
          have hinv_lt : 1 / (M : ℝ) < 1 := (div_lt_one hM_pos_real).2 hM2
          have hδ_lt_r : δ < δ ^ (1 / (M : ℝ)) := by
            simpa using Real.rpow_lt_rpow_of_exponent_gt hδ_pos hδ hinv_lt
          exact lt_of_le_of_lt hpδ hδ_lt_r
      let q : ℝ := (p + r) / 2
      have hp_lt_q : p < q := by dsimp only [q]; linarith
      have hq_le_r : q ≤ r := by dsimp only [q]; linarith
      have hq_pos : 0 < q := lt_of_le_of_lt hp hp_lt_q
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htendsto.eventually (Iio_mem_nhds hp_lt_q))
      have hstep_tail : ∀ t : ℕ, Rbar (N + t) ≤ q ^ t * Rbar N := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have hlt : Rbar (N + t + 1) / Rbar (N + t) < q := hN (N + t) (Nat.le_add_right N t)
          have hle : Rbar (N + t + 1) ≤ q * Rbar (N + t) :=
            ((div_lt_iff₀ (hpos (N + t))).1 hlt).le
          calc Rbar (N + (t + 1))
              = Rbar (N + t + 1) := by ring_nf
            _ ≤ q * Rbar (N + t) := hle
            _ ≤ q * (q ^ t * Rbar N) := mul_le_mul_of_nonneg_left ih hq_pos.le
            _ = q ^ (t + 1) * Rbar N := by rw [pow_succ']; ring
      have hceil_le_real : ∀ a : ℕ, (natCeilDiv a M : ℝ) ≤ (a : ℝ) / (M : ℝ) + 1 := by
        intro a
        have hnat : natCeilDiv a M ≤ a / M + 1 := by
          rw [natCeilDiv_le_iff hM]
          have hlt := Nat.lt_mul_div_succ a hM
          rw [mul_comm] at hlt
          exact hlt.le
        have hcast : (natCeilDiv a M : ℝ) ≤ ((a / M : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        have hdiv : ((a / M : ℕ) : ℝ) ≤ (a : ℝ) / (M : ℝ) := Nat.cast_div_le
        linarith
      let C_tail : ℝ := Rbar N / (δ ^ ((N : ℝ) / (M : ℝ) + 1) * (b * R 0))
      let C_fin : ℝ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩
        (fun n ↦ Rbar n / (δ ^ natCeilDiv n M * (b * R 0)))
      let C : ℝ := max 1 (max C_tail C_fin)
      have hC_ge1 : 1 ≤ C := le_max_left _ _
      have hC_tail : C_tail ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hC_fin : C_fin ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      let Hbar : ℕ → ℝ := fun n ↦
        match n with
        | 0 => C * R 0
        | k + 1 => Rbar (k + 1)
      have hHbar_pos : ∀ n, 0 < Hbar n := by
        rintro (_ | k)
        · exact mul_pos (zero_lt_one.trans_le hC_ge1) hR0_pos
        · exact hpos (k + 1)
      refine ⟨Hbar, ?_, ?_, hHbar_pos, ?_⟩
      · rintro (_ | k)
        · dsimp only [Hbar]
          nlinarith
        · exact hRbar_ge (k + 1)
      · intro k
        change Rbar (k + 1) ≤ δ ^ natCeilDiv (k + 1) M * (b * (C * R 0))
        by_cases hkN : k + 1 ≤ N
        · have hmem : k + 1 ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
          have hleC : Rbar (k + 1) / (δ ^ natCeilDiv (k + 1) M * (b * R 0)) ≤ C :=
            (Finset.le_sup' (f := fun n ↦ Rbar n / (δ ^ natCeilDiv n M * (b * R 0))) hmem).trans
              hC_fin
          have hden_pos : 0 < δ ^ natCeilDiv (k + 1) M * (b * R 0) :=
            mul_pos (pow_pos hδ_pos _) (mul_pos hb0 hR0_pos)
          have hmul := (div_le_iff₀ hden_pos).1 hleC
          linarith
        · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show N ≤ k + 1 by omega)
          have hexp :
              (natCeilDiv (N + t) M : ℝ) ≤ ((N : ℝ) / (M : ℝ) + 1) + (t : ℝ) / (M : ℝ) := by
            have h1 := hceil_le_real (N + t)
            push_cast at h1
            linarith [add_div (N : ℝ) (t : ℝ) (M : ℝ)]
          have hδ_ge :
              δ ^ ((N : ℝ) / (M : ℝ) + 1) * r ^ t ≤ δ ^ natCeilDiv (N + t) M := by
            have hrpow : δ ^ ((N : ℝ) / (M : ℝ) + 1) * r ^ t =
                δ ^ (((N : ℝ) / (M : ℝ) + 1) + (t : ℝ) / (M : ℝ)) := by
              rw [Real.rpow_add hδ_pos ((N : ℝ) / (M : ℝ) + 1) ((t : ℝ) / (M : ℝ))]
              congr 1
              dsimp only [r]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
              congr 1
              ring
            rw [hrpow, ← Real.rpow_natCast δ (natCeilDiv (N + t) M)]
            exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ.le hexp
          have hdenN_pos : 0 < δ ^ ((N : ℝ) / (M : ℝ) + 1) * (b * R 0) :=
            mul_pos (Real.rpow_pos_of_pos hδ_pos _) (mul_pos hb0 hR0_pos)
          have hRN_le : Rbar N ≤ C * (δ ^ ((N : ℝ) / (M : ℝ) + 1) * (b * R 0)) :=
            (div_le_iff₀ hdenN_pos).1 hC_tail
          have hq_pow : q ^ t ≤ r ^ t := pow_le_pow_left₀ hq_pos.le hq_le_r t
          rw [ht]
          calc Rbar (N + t)
              ≤ q ^ t * Rbar N := hstep_tail t
            _ ≤ r ^ t * (C * (δ ^ ((N : ℝ) / (M : ℝ) + 1) * (b * R 0))) :=
                mul_le_mul hq_pow hRN_le (hpos N).le (pow_nonneg (hq_pos.le.trans hq_le_r) t)
            _ = (δ ^ ((N : ℝ) / (M : ℝ) + 1) * r ^ t) * (b * (C * R 0)) := by ring
            _ ≤ δ ^ natCeilDiv (N + t) M * (b * (C * R 0)) :=
                mul_le_mul_of_nonneg_right hδ_ge
                  (mul_nonneg hb0.le (mul_nonneg (zero_le_one.trans hC_ge1) hR0_pos.le))
      · refine htendsto.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rfl

/-- Two-phase convergence theorem with global damping window `[0, k]`, exact initial-value matching
`Rbar 0 = R 0`, and strictly positive tail `Rbar n > 0` for `n ≥ 1` (`0 < p`). -/
theorem aciag_nonlinear_recurrence_with_init_zero_lo
    {J M : ℕ} {p b fBar : ℝ} {s η : Fin J → ℝ} {f : ℝ → ℝ} {R D : ℕ → ℝ}
    (hp : 0 < p) (hb : 1 ≤ b)
    (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hf : Monotone f) (hR0 : ∀ n, 0 ≤ R n) (hD0 : ∀ ℓ, 0 ≤ D ℓ)
    (hrec : ∀ k,
      R (k + 1) ≤
        p ^ (k + 1) * (b * R 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                (windowMax (fun q ↦ f (R q)) 0 k - fBar) * D ℓ))
    (hfBar : f (b * R 0) ≤ fBar)
    (hδ : p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) < 1) :
    let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
    (∀ n, R n ≤ δ ^ natCeilDiv n (M + 1) * (b * R 0)) ∧
      ∃ Rbar : ℕ → ℝ,
        Rbar 0 = R 0 ∧
          (∀ n, R n ≤ Rbar n) ∧
            (∀ n ≥ 1, 0 < Rbar n) ∧
              Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  intro δ
  have hmain := aciagAuxSeq_ge_and_le_zero_lo hp.le hb hs hη hf hR0 hD0 hrec hfBar hδ
  refine ⟨hmain.2.2.2, ?_⟩
  rcases (hR0 0).eq_or_lt with hR0_zero | hR0_pos
  · have hR_zero : ∀ n, R n = 0 := fun n ↦ by
      have hbnd := hmain.2.2.2 n
      rw [← hR0_zero, mul_zero, mul_zero] at hbnd
      exact le_antisymm hbnd (hR0 n)
    exact exists_zero_init_pos_tail_geom hp hR_zero
  · obtain ⟨hpos, htendsto⟩ := aciagAuxSeq_pos_and_tendsto (M := M) hp hb hs hη hR0_pos hδ
    exact ⟨aciagAuxSeq p b s η M (R 0), aciagAuxSeq_zero p b s η M (R 0),
      hmain.2.1, fun n _ ↦ hpos n, htendsto⟩

/-- Two-phase convergence theorem with exact initial-value matching `Rbar 0 = R 0` and strictly
positive tail `Rbar n > 0` for `n ≥ 1` for a convolved delayed superlinear recurrence inequality
with `0 < p` (where `min ℓ k = ℓ` on `Finset.Icc 0 k`). -/
theorem aciag_nonlinear_recurrence_with_init
    {J M : ℕ} {p b fBar : ℝ} {s η : Fin J → ℝ} {f : ℝ → ℝ} {R D : ℕ → ℝ}
    (hp : 0 < p) (hb : 1 ≤ b)
    (hs : ∀ j : Fin J, 0 ≤ s j) (hη : ∀ j : Fin J, 1 < η j)
    (hf : Monotone f) (hR0 : ∀ n, 0 ≤ R n) (hD0 : ∀ ℓ, 0 ≤ D ℓ)
    (hrec : ∀ k,
      R (k + 1) ≤
        p ^ (k + 1) * (b * R 0) +
          ∑ ℓ ∈ Finset.Icc 0 k,
            p ^ (k - ℓ) *
              ((∑ j : Fin J, s j * windowMax (fun q ↦ R q ^ η j) (ℓ - M) ℓ) +
                (windowMax (fun q ↦ f (R q)) (min ℓ k) k - fBar) * D ℓ))
    (hfBar : f (b * R 0) ≤ fBar)
    (hδ : p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1) < 1) :
    let δ := p + ∑ j : Fin J, s j * (b * R 0) ^ (η j - 1)
    (∀ n, R n ≤ δ ^ natCeilDiv n (M + 1) * (b * R 0)) ∧
      ∃ Rbar : ℕ → ℝ,
        Rbar 0 = R 0 ∧
          (∀ n, R n ≤ Rbar n) ∧
            (∀ n ≥ 1, 0 < Rbar n) ∧
              Filter.Tendsto (fun n ↦ Rbar (n + 1) / Rbar n) Filter.atTop (nhds p) := by
  refine aciag_nonlinear_recurrence_with_init_zero_lo hp hb hs hη hf hR0 hD0
    (fun k ↦ (hrec k).trans ?_) hfBar hδ
  refine add_le_add le_rfl (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_
    (pow_nonneg hp.le _))
  have hwm : windowMax (fun q ↦ f (R q)) (min ℓ k) k ≤ windowMax (fun q ↦ f (R q)) 0 k := by
    rw [windowMax_le_iff]
    intro q _ hq_hi
    exact le_windowMax (R := fun q ↦ f (R q)) _ ⟨Nat.zero_le q, hq_hi⟩
  have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right hwm fBar) (hD0 ℓ)
  linarith

end Papers.arxiv_1806_00125

end
